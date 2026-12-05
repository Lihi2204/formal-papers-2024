module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_03964.WeighingMatrices

/-!
# Orthonormal Bases, Mutually Unbiased Bases, Almost Perfect MUBs, and Sparsity

Formalizes row inner products, complex and real orthonormal basis matrices (with canonical bridges
to `Matrix.unitaryGroup`, `EuclideanSpace`, and `OrthonormalBasis`), mutually unbiased bases (MUBs),
cross-basis magnitude sets $\Delta$, $\beta$-approximate MUBs ($\beta$-AMUBs), Almost Perfect MUBs
(APMUBs and APRMUBs), and basis vector sparsity, corresponding to Section 2 (Definition 2) and
Section 4.1 (Definition 7) of `arXiv:2402.03964v1` under standard Lean axioms.

## Main declarations

- **Orthonormal bases**:
  `Papers.arxiv_2402_03964.complexRowInner`,
  `Papers.arxiv_2402_03964.realRowInner`,
  `Papers.arxiv_2402_03964.IsComplexOrthonormalBasis`,
  `Papers.arxiv_2402_03964.isComplexOrthonormalBasis_iff_mem_unitaryGroup`,
  `Papers.arxiv_2402_03964.IsComplexOrthonormalBasis.toOrthonormalBasis`,
  `Papers.arxiv_2402_03964.IsRealOrthonormalBasis`,
  `Papers.arxiv_2402_03964.isRealOrthonormalBasis_iff_mem_unitaryGroup`,
  `Papers.arxiv_2402_03964.IsRealOrthonormalBasis.toOrthonormalBasis`.
- **MUBs, $\beta$-AMUBs, APMUBs & sparsity**:
  `Papers.arxiv_2402_03964.AreMutuallyUnbiasedBases`,
  `Papers.arxiv_2402_03964.IsMUBFamily`,
  `Papers.arxiv_2402_03964.AreRealMutuallyUnbiasedBases`,
  `Papers.arxiv_2402_03964.IsRealMUBFamily`,
  `Papers.arxiv_2402_03964.crossInnerMagnitudes`,
  `Papers.arxiv_2402_03964.realCrossInnerMagnitudes`,
  `Papers.arxiv_2402_03964.IsBetaAMUBFamily`,
  `Papers.arxiv_2402_03964.IsRealBetaAMUBFamily`,
  `Papers.arxiv_2402_03964.IsAPMUBFamily`,
  `Papers.arxiv_2402_03964.IsAPRMUBFamily`,
  `Papers.arxiv_2402_03964.vectorSparsity`,
  `Papers.arxiv_2402_03964.vectorSparsity_eq_one_sub_div`,
  `Papers.arxiv_2402_03964.HasBasisSparsity`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v1`):
  - Section 2, Definition 2 (lines 140–153): `complexRowInner`, `realRowInner`,
    `IsComplexOrthonormalBasis`, `IsRealOrthonormalBasis`, `AreMutuallyUnbiasedBases`,
    `IsMUBFamily`, `AreRealMutuallyUnbiasedBases`, `IsRealMUBFamily`, `crossInnerMagnitudes`,
    `realCrossInnerMagnitudes`.
  - Section 4.1, Definition 7 (, lines 415–435) and Section 4.2 sparsity
    (line 521): `IsBetaAMUBFamily`, `IsRealBetaAMUBFamily`, `IsAPMUBFamily`, `IsAPRMUBFamily`,
    `vectorSparsity`, `vectorSparsity_eq_one_sub_div`, `HasBasisSparsity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Row Inner Products and Orthonormal Basis Matrices -/

section OrthonormalBases

private lemma map_ofReal_mul {n : Type*} [Fintype n] (M₁ M₂ : Matrix n n ℝ) :
    M₁.map Complex.ofReal * M₂.map Complex.ofReal = (M₁ * M₂).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma conjTranspose_map_ofReal {n : Type*} (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable {n : Type*} [Fintype n]

/-- The sesquilinear inner product `⟨u | v⟩ = ∑ x : n, star (u x) * v x` of two complex vectors
`u v : n → ℂ` (conjugate-linear in the first argument, matching `EuclideanSpace ℂ n`). -/
def complexRowInner (u v : n → ℂ) : ℂ := ∑ x : n, star (u x) * v x

lemma complexRowInner_def (u v : n → ℂ) :
    complexRowInner u v = ∑ x : n, star (u x) * v x := by
  rfl

@[simp, grind =]
lemma complexRowInner_apply (u v : n → ℂ) :
    complexRowInner u v = ∑ x : n, star (u x) * v x := by
  rfl

/-- `complexRowInner u v` coincides with the standard `InnerProductSpace` inner product on
`EuclideanSpace ℂ n`. -/
theorem complexRowInner_eq_euclideanInner (u v : n → ℂ) :
    complexRowInner u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
  rw [PiLp.inner_apply, complexRowInner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [mul_comm]

lemma star_complexRowInner (u v : n → ℂ) : star (complexRowInner u v) = complexRowInner v u := by
  simp [complexRowInner_apply, mul_comm]

lemma norm_complexRowInner_comm (u v : n → ℂ) :
    ‖complexRowInner u v‖ = ‖complexRowInner v u‖ := by
  rw [← star_complexRowInner, norm_star]

/-- The Euclidean inner product `⟨u | v⟩ = ∑ x : n, u x * v x` of two real vectors `u v : n → ℝ`. -/
def realRowInner (u v : n → ℝ) : ℝ := ∑ x : n, u x * v x

lemma realRowInner_def (u v : n → ℝ) : realRowInner u v = ∑ x : n, u x * v x := by
  rfl

@[simp, grind =]
lemma realRowInner_apply (u v : n → ℝ) : realRowInner u v = ∑ x : n, u x * v x := by
  rfl

/-- `realRowInner u v` coincides with the standard `InnerProductSpace` inner product on
`EuclideanSpace ℝ n`. -/
theorem realRowInner_eq_euclideanInner (u v : n → ℝ) :
    realRowInner u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [PiLp.inner_apply, realRowInner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [mul_comm]

lemma realRowInner_comm (u v : n → ℝ) : realRowInner u v = realRowInner v u := by
  simp [realRowInner_apply, mul_comm]

lemma complexRowInner_ofReal (u v : n → ℝ) :
    complexRowInner (fun x ↦ (u x : ℂ)) (fun x ↦ (v x : ℂ)) = (realRowInner u v : ℂ) := by
  simp [complexRowInner_apply, realRowInner_apply]

lemma norm_complexRowInner_ofReal (u v : n → ℝ) :
    ‖complexRowInner (fun x ↦ (u x : ℂ)) (fun x ↦ (v x : ℂ))‖ = |realRowInner u v| := by
  rw [complexRowInner_ofReal, Complex.norm_real, Real.norm_eq_abs]

lemma norm_complexRowInner_map_ofReal (M₁ M₂ : Matrix n n ℝ) (i j : n) :
    ‖complexRowInner ((M₁.map Complex.ofReal) i) ((M₂.map Complex.ofReal) j)‖ =
      |realRowInner (M₁ i) (M₂ j)| :=
  norm_complexRowInner_ofReal (M₁ i) (M₂ j)

lemma conjTranspose_mul_apply_eq_complexRowInner (M₁ M₂ : Matrix n n ℂ) (i j : n) :
    (M₁ᴴ * M₂) i j = complexRowInner (fun x ↦ M₁ x i) (fun x ↦ M₂ x j) := by
  simp [Matrix.mul_apply, complexRowInner_apply]

lemma mul_conjTranspose_apply_eq_complexRowInner (M₁ M₂ : Matrix n n ℂ) (i j : n) :
    (M₁ * M₂ᴴ) i j = star (complexRowInner (M₁ i) (M₂ j)) := by
  simp [Matrix.mul_apply, complexRowInner_apply, mul_comm]

lemma norm_mul_conjTranspose_apply (M₁ M₂ : Matrix n n ℂ) (i j : n) :
    ‖(M₁ * M₂ᴴ) i j‖ = ‖complexRowInner (M₁ i) (M₂ j)‖ := by
  rw [mul_conjTranspose_apply_eq_complexRowInner, norm_star]

lemma mul_transpose_apply_eq_realRowInner (M₁ M₂ : Matrix n n ℝ) (i j : n) :
    (M₁ * M₂ᵀ) i j = realRowInner (M₁ i) (M₂ j) := by
  simp [Matrix.mul_apply, realRowInner_apply]

variable [DecidableEq n]

/-- A square complex matrix `M : Matrix n n ℂ` represents an *orthonormal basis* of `ℂ^n`
if it is unitary: `M * Mᴴ = 1 ∧ Mᴴ * M = 1`. -/
def IsComplexOrthonormalBasis (M : Matrix n n ℂ) : Prop :=
  M * Mᴴ = 1 ∧ Mᴴ * M = 1

lemma isComplexOrthonormalBasis_def (M : Matrix n n ℂ) :
    IsComplexOrthonormalBasis M ↔ M * Mᴴ = 1 ∧ Mᴴ * M = 1 := Iff.rfl

@[simp, grind =]
lemma isComplexOrthonormalBasis_iff {M : Matrix n n ℂ} :
    IsComplexOrthonormalBasis M ↔ M * Mᴴ = 1 ∧ Mᴴ * M = 1 := Iff.rfl

/-- `IsComplexOrthonormalBasis M` is equivalent to membership in `Matrix.unitaryGroup n ℂ`. -/
theorem isComplexOrthonormalBasis_iff_mem_unitaryGroup {M : Matrix n n ℂ} :
    IsComplexOrthonormalBasis M ↔ M ∈ Matrix.unitaryGroup n ℂ := by
  rw [isComplexOrthonormalBasis_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩⟩

lemma IsComplexOrthonormalBasis.mul_conjTranspose {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) : M * Mᴴ = 1 := (isComplexOrthonormalBasis_iff.mp h).1

lemma IsComplexOrthonormalBasis.conjTranspose_mul {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) : Mᴴ * M = 1 := (isComplexOrthonormalBasis_iff.mp h).2

lemma IsComplexOrthonormalBasis.complexRowInner_self {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) (i : n) :
    complexRowInner (M i) (M i) = 1 := by
  have h1 : (M * Mᴴ) i i = (1 : Matrix n n ℂ) i i := by rw [h.mul_conjTranspose]
  rw [mul_conjTranspose_apply_eq_complexRowInner, one_apply_eq] at h1
  simpa using congr_arg star h1

lemma IsComplexOrthonormalBasis.complexRowInner_eq_zero_of_ne {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) {i j : n} (hij : i ≠ j) :
    complexRowInner (M i) (M j) = 0 := by
  have h0 : (M * Mᴴ) i j = (1 : Matrix n n ℂ) i j := by rw [h.mul_conjTranspose]
  rw [mul_conjTranspose_apply_eq_complexRowInner, one_apply_ne hij] at h0
  simpa using congr_arg star h0

/-- Rows of a complex orthonormal basis matrix form an `OrthonormalBasis` of
`EuclideanSpace ℂ n`. -/
noncomputable def IsComplexOrthonormalBasis.toOrthonormalBasis {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (v := fun i ↦ WithLp.toLp 2 (M i))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      rw [← complexRowInner_eq_euclideanInner]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact h.complexRowInner_self i
      · simp only [hij, ↓reduceIte]; exact h.complexRowInner_eq_zero_of_ne hij)
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hi : ∀ i : n, complexRowInner (M i) x.ofLp = 0 := fun i ↦ by
        rw [complexRowInner_eq_euclideanInner]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx
      ext k
      have hsum : ∑ i : n, complexRowInner (M i) x.ofLp * M i k = x k := by
        calc
          ∑ i : n, complexRowInner (M i) x.ofLp * M i k
            = ∑ i : n, ∑ j : n, x j * (Mᴴ j i * M i k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [complexRowInner_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [conjTranspose_apply]; ring
          _ = ∑ j : n, x j * (Mᴴ * M) j k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
          _ = ∑ j : n, x j * (1 : Matrix n n ℂ) j k := by rw [h.conjTranspose_mul]
          _ = x k := by simp [Matrix.one_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [hi i, zero_mul]] at hsum
      exact hsum.symm)

@[simp]
theorem IsComplexOrthonormalBasis.toOrthonormalBasis_apply {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) (i : n) :
    h.toOrthonormalBasis i = WithLp.toLp 2 (M i) := by
  simp [toOrthonormalBasis]

lemma IsComplexOrthonormalBasis.conjTranspose {M : Matrix n n ℂ}
    (h : IsComplexOrthonormalBasis M) : IsComplexOrthonormalBasis Mᴴ := by
  rw [isComplexOrthonormalBasis_iff]
  exact ⟨by simpa using h.conjTranspose_mul, by simpa using h.mul_conjTranspose⟩

lemma IsComplexWeighingMatrix.isComplexOrthonormalBasis {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) : IsComplexOrthonormalBasis W :=
  isComplexOrthonormalBasis_iff.mpr ⟨h.mul_conjTranspose, h.conjTranspose_mul⟩

/-- A square real matrix `M : Matrix n n ℝ` represents an *orthonormal basis* of `ℝ^n`
if it is orthogonal: `M * Mᵀ = 1 ∧ Mᵀ * M = 1`. -/
def IsRealOrthonormalBasis (M : Matrix n n ℝ) : Prop :=
  M * Mᵀ = 1 ∧ Mᵀ * M = 1

lemma isRealOrthonormalBasis_def (M : Matrix n n ℝ) :
    IsRealOrthonormalBasis M ↔ M * Mᵀ = 1 ∧ Mᵀ * M = 1 := Iff.rfl

@[simp, grind =]
lemma isRealOrthonormalBasis_iff {M : Matrix n n ℝ} :
    IsRealOrthonormalBasis M ↔ M * Mᵀ = 1 ∧ Mᵀ * M = 1 := Iff.rfl

/-- `IsRealOrthonormalBasis M` is equivalent to membership in `Matrix.unitaryGroup n ℝ`. -/
theorem isRealOrthonormalBasis_iff_mem_unitaryGroup {M : Matrix n n ℝ} :
    IsRealOrthonormalBasis M ↔ M ∈ Matrix.unitaryGroup n ℝ := by
  have hstar : star M = Mᵀ := by ext i j; simp
  rw [isRealOrthonormalBasis_iff, Matrix.mem_unitaryGroup_iff, hstar]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩⟩

lemma IsRealOrthonormalBasis.mul_transpose {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) : M * Mᵀ = 1 := (isRealOrthonormalBasis_iff.mp h).1

lemma IsRealOrthonormalBasis.transpose_mul {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) : Mᵀ * M = 1 := (isRealOrthonormalBasis_iff.mp h).2

lemma IsRealOrthonormalBasis.realRowInner_self {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) (i : n) :
    realRowInner (M i) (M i) = 1 := by
  have h1 : (M * Mᵀ) i i = (1 : Matrix n n ℝ) i i := by rw [h.mul_transpose]
  rwa [mul_transpose_apply_eq_realRowInner, one_apply_eq] at h1

lemma IsRealOrthonormalBasis.realRowInner_eq_zero_of_ne {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) {i j : n} (hij : i ≠ j) :
    realRowInner (M i) (M j) = 0 := by
  have h0 : (M * Mᵀ) i j = (1 : Matrix n n ℝ) i j := by rw [h.mul_transpose]
  rwa [mul_transpose_apply_eq_realRowInner, one_apply_ne hij] at h0

/-- Rows of a real orthonormal basis matrix form an `OrthonormalBasis` of
`EuclideanSpace ℝ n`. -/
noncomputable def IsRealOrthonormalBasis.toOrthonormalBasis {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (v := fun i ↦ WithLp.toLp 2 (M i))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      rw [← realRowInner_eq_euclideanInner]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact h.realRowInner_self i
      · simp only [hij, ↓reduceIte]; exact h.realRowInner_eq_zero_of_ne hij)
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hi : ∀ i : n, realRowInner (M i) x.ofLp = 0 := fun i ↦ by
        rw [realRowInner_eq_euclideanInner]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx
      ext k
      have hsum : ∑ i : n, realRowInner (M i) x.ofLp * M i k = x k := by
        calc
          ∑ i : n, realRowInner (M i) x.ofLp * M i k
            = ∑ i : n, ∑ j : n, x j * (Mᵀ j i * M i k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [realRowInner_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [transpose_apply]; ring
          _ = ∑ j : n, x j * (Mᵀ * M) j k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
          _ = ∑ j : n, x j * (1 : Matrix n n ℝ) j k := by rw [h.transpose_mul]
          _ = x k := by simp [Matrix.one_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [hi i, zero_mul]] at hsum
      exact hsum.symm)

@[simp]
theorem IsRealOrthonormalBasis.toOrthonormalBasis_apply {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) (i : n) :
    h.toOrthonormalBasis i = WithLp.toLp 2 (M i) := by
  simp [toOrthonormalBasis]

lemma IsRealOrthonormalBasis.transpose {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) : IsRealOrthonormalBasis Mᵀ :=
  isRealOrthonormalBasis_iff.mpr ⟨by simpa using h.transpose_mul, by simpa using h.mul_transpose⟩

/-- Embedding a real orthonormal basis matrix into `ℂ` yields a complex orthonormal basis matrix. -/
theorem IsRealOrthonormalBasis.toComplex {M : Matrix n n ℝ}
    (h : IsRealOrthonormalBasis M) : IsComplexOrthonormalBasis (M.map Complex.ofReal) := by
  rw [isComplexOrthonormalBasis_iff]
  exact ⟨by rw [conjTranspose_map_ofReal, map_ofReal_mul, h.mul_transpose, map_ofReal_one],
    by rw [conjTranspose_map_ofReal, map_ofReal_mul, h.transpose_mul, map_ofReal_one]⟩

lemma IsRealWeighingMatrix.isRealOrthonormalBasis {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) : IsRealOrthonormalBasis W :=
  isRealOrthonormalBasis_iff.mpr ⟨h.mul_transpose, h.transpose_mul⟩

end OrthonormalBases

/-! ### 2. Mutually Unbiased Bases, $\Delta$, $\beta$-AMUBs, APMUBs, and Sparsity -/

section MutuallyUnbiasedBases

variable {ι n : Type*} [Fintype n]

/-- Two complex orthonormal basis matrices `M₁, M₂ : Matrix n n ℂ` are *mutually unbiased bases*
if every pair of row vectors `M₁ i` and `M₂ j` satisfies
`‖complexRowInner (M₁ i) (M₂ j)‖ = 1 / Real.sqrt (Fintype.card n)`. -/
def AreMutuallyUnbiasedBases [DecidableEq n] (M₁ M₂ : Matrix n n ℂ) : Prop :=
  IsComplexOrthonormalBasis M₁ ∧ IsComplexOrthonormalBasis M₂ ∧
    ∀ i j : n, ‖complexRowInner (M₁ i) (M₂ j)‖ = 1 / Real.sqrt (Fintype.card n)

lemma areMutuallyUnbiasedBases_def [DecidableEq n] (M₁ M₂ : Matrix n n ℂ) :
    AreMutuallyUnbiasedBases M₁ M₂ ↔
      IsComplexOrthonormalBasis M₁ ∧ IsComplexOrthonormalBasis M₂ ∧
        ∀ i j : n, ‖complexRowInner (M₁ i) (M₂ j)‖ = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma areMutuallyUnbiasedBases_iff [DecidableEq n] {M₁ M₂ : Matrix n n ℂ} :
    AreMutuallyUnbiasedBases M₁ M₂ ↔
      IsComplexOrthonormalBasis M₁ ∧ IsComplexOrthonormalBasis M₂ ∧
        ∀ i j : n, ‖complexRowInner (M₁ i) (M₂ j)‖ = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

lemma AreMutuallyUnbiasedBases.symm [DecidableEq n] {M₁ M₂ : Matrix n n ℂ}
    (h : AreMutuallyUnbiasedBases M₁ M₂) : AreMutuallyUnbiasedBases M₂ M₁ := by
  rw [areMutuallyUnbiasedBases_iff] at h ⊢
  exact ⟨h.2.1, h.1, fun i j ↦ by rw [norm_complexRowInner_comm, h.2.2 j i]⟩

/-- An indexed family `M : ι → Matrix n n ℂ` of complex matrices is a family of *mutually unbiased
bases* if every `M l` is a complex orthonormal basis matrix and every pair of distinct bases
`l ≠ m` is mutually unbiased. -/
def IsMUBFamily [DecidableEq n] (M : ι → Matrix n n ℂ) : Prop :=
  (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      ‖complexRowInner (M l i) (M m j)‖ = 1 / Real.sqrt (Fintype.card n)

lemma isMUBFamily_def [DecidableEq n] (M : ι → Matrix n n ℂ) :
    IsMUBFamily M ↔
      (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isMUBFamily_iff [DecidableEq n] {M : ι → Matrix n n ℂ} :
    IsMUBFamily M ↔
      (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

lemma IsMUBFamily.areMutuallyUnbiasedBases [DecidableEq n] {M : ι → Matrix n n ℂ}
    (h : IsMUBFamily M) {l m : ι} (hlm : l ≠ m) :
    AreMutuallyUnbiasedBases (M l) (M m) := by
  rw [isMUBFamily_iff] at h
  exact areMutuallyUnbiasedBases_iff.mpr ⟨h.1 l, h.1 m, h.2 l m hlm⟩

/-- Two real orthonormal basis matrices `M₁, M₂ : Matrix n n ℝ` are *real mutually unbiased bases*
if every pair of row vectors `M₁ i` and `M₂ j` satisfies
`|realRowInner (M₁ i) (M₂ j)| = 1 / Real.sqrt (Fintype.card n)`. -/
def AreRealMutuallyUnbiasedBases [DecidableEq n] (M₁ M₂ : Matrix n n ℝ) : Prop :=
  IsRealOrthonormalBasis M₁ ∧ IsRealOrthonormalBasis M₂ ∧
    ∀ i j : n, |realRowInner (M₁ i) (M₂ j)| = 1 / Real.sqrt (Fintype.card n)

lemma areRealMutuallyUnbiasedBases_def [DecidableEq n] (M₁ M₂ : Matrix n n ℝ) :
    AreRealMutuallyUnbiasedBases M₁ M₂ ↔
      IsRealOrthonormalBasis M₁ ∧ IsRealOrthonormalBasis M₂ ∧
        ∀ i j : n, |realRowInner (M₁ i) (M₂ j)| = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma areRealMutuallyUnbiasedBases_iff [DecidableEq n] {M₁ M₂ : Matrix n n ℝ} :
    AreRealMutuallyUnbiasedBases M₁ M₂ ↔
      IsRealOrthonormalBasis M₁ ∧ IsRealOrthonormalBasis M₂ ∧
        ∀ i j : n, |realRowInner (M₁ i) (M₂ j)| = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

lemma AreRealMutuallyUnbiasedBases.toComplex [DecidableEq n] {M₁ M₂ : Matrix n n ℝ}
    (h : AreRealMutuallyUnbiasedBases M₁ M₂) :
    AreMutuallyUnbiasedBases (M₁.map Complex.ofReal) (M₂.map Complex.ofReal) := by
  rw [areRealMutuallyUnbiasedBases_iff] at h
  exact areMutuallyUnbiasedBases_iff.mpr ⟨h.1.toComplex, h.2.1.toComplex, fun i j ↦ by
    rw [norm_complexRowInner_map_ofReal, h.2.2 i j]⟩

/-- An indexed family `M : ι → Matrix n n ℝ` of real matrices is a family of *real mutually unbiased
bases* if every `M l` is a real orthonormal basis matrix and every pair of distinct bases `l ≠ m`
is mutually unbiased. -/
def IsRealMUBFamily [DecidableEq n] (M : ι → Matrix n n ℝ) : Prop :=
  (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      |realRowInner (M l i) (M m j)| = 1 / Real.sqrt (Fintype.card n)

lemma isRealMUBFamily_def [DecidableEq n] (M : ι → Matrix n n ℝ) :
    IsRealMUBFamily M ↔
      (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isRealMUBFamily_iff [DecidableEq n] {M : ι → Matrix n n ℝ} :
    IsRealMUBFamily M ↔
      (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| = 1 / Real.sqrt (Fintype.card n) := Iff.rfl

/-- Embedding a real MUB family entrywise into `ℂ` yields a complex MUB family. -/
theorem IsRealMUBFamily.toComplex [DecidableEq n] {M : ι → Matrix n n ℝ}
    (h : IsRealMUBFamily M) : IsMUBFamily (fun l ↦ (M l).map Complex.ofReal) := by
  rw [isRealMUBFamily_iff] at h
  exact isMUBFamily_iff.mpr ⟨fun l ↦ (h.1 l).toComplex, fun l m hlm i j ↦ by
    rw [norm_complexRowInner_map_ofReal (M l) (M m) i j, h.2 l m hlm i j]⟩

/-- The set $\Delta$ of cross-basis inner product magnitudes `‖complexRowInner (M l i) (M m j)‖`
for `l ≠ m` across an indexed family `M : ι → Matrix n n ℂ`. -/
def crossInnerMagnitudes (M : ι → Matrix n n ℂ) : Set ℝ :=
  {x : ℝ | ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = ‖complexRowInner (M l i) (M m j)‖}

lemma crossInnerMagnitudes_def (M : ι → Matrix n n ℂ) :
    crossInnerMagnitudes M =
      {x : ℝ | ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = ‖complexRowInner (M l i) (M m j)‖} := by
  rfl

@[simp, grind =]
lemma mem_crossInnerMagnitudes_iff {M : ι → Matrix n n ℂ} {x : ℝ} :
    x ∈ crossInnerMagnitudes M ↔
      ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = ‖complexRowInner (M l i) (M m j)‖ := Iff.rfl

/-- The set $\Delta$ of cross-basis inner product magnitudes `|realRowInner (M l i) (M m j)|`
for `l ≠ m` across an indexed family `M : ι → Matrix n n ℝ`. -/
def realCrossInnerMagnitudes (M : ι → Matrix n n ℝ) : Set ℝ :=
  {x : ℝ | ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = |realRowInner (M l i) (M m j)|}

lemma realCrossInnerMagnitudes_def (M : ι → Matrix n n ℝ) :
    realCrossInnerMagnitudes M =
      {x : ℝ | ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = |realRowInner (M l i) (M m j)|} := by
  rfl

@[simp, grind =]
lemma mem_realCrossInnerMagnitudes_iff {M : ι → Matrix n n ℝ} {x : ℝ} :
    x ∈ realCrossInnerMagnitudes M ↔
      ∃ l m : ι, l ≠ m ∧ ∃ i j : n, x = |realRowInner (M l i) (M m j)| := Iff.rfl

@[simp]
lemma crossInnerMagnitudes_ofReal (M : ι → Matrix n n ℝ) :
    crossInnerMagnitudes (fun l ↦ (M l).map Complex.ofReal) = realCrossInnerMagnitudes M := by
  ext x
  simp only [mem_crossInnerMagnitudes_iff, mem_realCrossInnerMagnitudes_iff,
    norm_complexRowInner_map_ofReal]

/-- An indexed family `M : ι → Matrix n n ℂ` of complex matrices is a *$\beta$-approximate MUB
family* if every `M l` is a complex orthonormal basis matrix and every cross-basis inner product
has norm at most `β / Real.sqrt (Fintype.card n)`. -/
def IsBetaAMUBFamily [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℂ) : Prop :=
  (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      ‖complexRowInner (M l i) (M m j)‖ ≤ β / Real.sqrt (Fintype.card n)

lemma isBetaAMUBFamily_def [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℂ) :
    IsBetaAMUBFamily β M ↔
      (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ ≤ β / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isBetaAMUBFamily_iff [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℂ} :
    IsBetaAMUBFamily β M ↔
      (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ ≤ β / Real.sqrt (Fintype.card n) := Iff.rfl

/-- An indexed family `M : ι → Matrix n n ℝ` of real matrices is a *real $\beta$-approximate MUB
family* if every `M l` is a real orthonormal basis matrix and every cross-basis inner product has
absolute value at most `β / Real.sqrt (Fintype.card n)`. -/
def IsRealBetaAMUBFamily [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℝ) : Prop :=
  (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      |realRowInner (M l i) (M m j)| ≤ β / Real.sqrt (Fintype.card n)

lemma isRealBetaAMUBFamily_def [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℝ) :
    IsRealBetaAMUBFamily β M ↔
      (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| ≤ β / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isRealBetaAMUBFamily_iff [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℝ} :
    IsRealBetaAMUBFamily β M ↔
      (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| ≤ β / Real.sqrt (Fintype.card n) := Iff.rfl

/-- Embedding a real $\beta$-approximate MUB family entrywise into `ℂ` yields a complex
$\beta$-approximate MUB family. -/
theorem IsRealBetaAMUBFamily.toComplex [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsRealBetaAMUBFamily β M) : IsBetaAMUBFamily β (fun l ↦ (M l).map Complex.ofReal) := by
  rw [isRealBetaAMUBFamily_iff] at h
  exact isBetaAMUBFamily_iff.mpr ⟨fun l ↦ (h.1 l).toComplex, fun l m hlm i j ↦ by
    rw [norm_complexRowInner_map_ofReal (M l) (M m) i j]
    exact h.2 l m hlm i j⟩

/-- An indexed family `M : ι → Matrix n n ℂ` of complex matrices is an *Almost Perfect MUB family*
with parameter `β : ℝ` if `0 < β`, `β ≤ 2`, every `M l` is a complex orthonormal basis matrix, and
every cross-basis inner product magnitude belongs to `{0, β / Real.sqrt (Fintype.card n)}`. -/
def IsAPMUBFamily [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℂ) : Prop :=
  0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      ‖complexRowInner (M l i) (M m j)‖ = 0 ∨
        ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n)

lemma isAPMUBFamily_def [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℂ) :
    IsAPMUBFamily β M ↔
      0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ = 0 ∨
            ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isAPMUBFamily_iff [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℂ} :
    IsAPMUBFamily β M ↔
      0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsComplexOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          ‖complexRowInner (M l i) (M m j)‖ = 0 ∨
            ‖complexRowInner (M l i) (M m j)‖ = β / Real.sqrt (Fintype.card n) := Iff.rfl

/-- Every Almost Perfect MUB family with parameter `β` is a `β`-approximate MUB family. -/
theorem IsAPMUBFamily.isBetaAMUBFamily [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℂ}
    (h : IsAPMUBFamily β M) : IsBetaAMUBFamily β M := by
  rw [isAPMUBFamily_iff] at h
  refine isBetaAMUBFamily_iff.mpr ⟨h.2.2.1, fun l m hlm i j ↦ ?_⟩
  rcases h.2.2.2 l m hlm i j with h0 | hβ
  · rw [h0]; exact div_nonneg h.1.le (Real.sqrt_nonneg _)
  · exact hβ.le

/-- The cross-basis inner-product magnitudes of an Almost Perfect MUB family lie in
`{0, β / Real.sqrt (Fintype.card n)}`. -/
theorem IsAPMUBFamily.crossInnerMagnitudes_subset [DecidableEq n] {β : ℝ}
    {M : ι → Matrix n n ℂ} (h : IsAPMUBFamily β M) :
    crossInnerMagnitudes M ⊆ {0, β / Real.sqrt (Fintype.card n)} := by
  rw [isAPMUBFamily_iff] at h
  rintro x ⟨l, m, hlm, i, j, rfl⟩
  exact h.2.2.2 l m hlm i j

/-- Every exact MUB family is an Almost Perfect MUB family with `β = 1`. -/
theorem IsMUBFamily.isAPMUBFamily_one [DecidableEq n] {M : ι → Matrix n n ℂ}
    (h : IsMUBFamily M) : IsAPMUBFamily 1 M := by
  rw [isMUBFamily_iff] at h
  exact isAPMUBFamily_iff.mpr ⟨zero_lt_one, by norm_num, h.1,
    fun l m hlm i j ↦ Or.inr (h.2 l m hlm i j)⟩

/-- An indexed family `M : ι → Matrix n n ℝ` of real matrices is an *Almost Perfect Real MUB
family* with parameter `β : ℝ` if `0 < β`, `β ≤ 2`, every `M l` is a real orthonormal basis matrix,
and every cross-basis inner product magnitude belongs to `{0, β / Real.sqrt (Fintype.card n)}`. -/
def IsAPRMUBFamily [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℝ) : Prop :=
  0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
    ∀ l m : ι, l ≠ m → ∀ i j : n,
      |realRowInner (M l i) (M m j)| = 0 ∨
        |realRowInner (M l i) (M m j)| = β / Real.sqrt (Fintype.card n)

lemma isAPRMUBFamily_def [DecidableEq n] (β : ℝ) (M : ι → Matrix n n ℝ) :
    IsAPRMUBFamily β M ↔
      0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| = 0 ∨
            |realRowInner (M l i) (M m j)| = β / Real.sqrt (Fintype.card n) := Iff.rfl

@[simp, grind =]
lemma isAPRMUBFamily_iff [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℝ} :
    IsAPRMUBFamily β M ↔
      0 < β ∧ β ≤ 2 ∧ (∀ l : ι, IsRealOrthonormalBasis (M l)) ∧
        ∀ l m : ι, l ≠ m → ∀ i j : n,
          |realRowInner (M l i) (M m j)| = 0 ∨
            |realRowInner (M l i) (M m j)| = β / Real.sqrt (Fintype.card n) := Iff.rfl

/-- Every Almost Perfect Real MUB family with parameter `β` is a real `β`-approximate MUB family. -/
theorem IsAPRMUBFamily.isRealBetaAMUBFamily [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) : IsRealBetaAMUBFamily β M := by
  rw [isAPRMUBFamily_iff] at h
  refine isRealBetaAMUBFamily_iff.mpr ⟨h.2.2.1, fun l m hlm i j ↦ ?_⟩
  rcases h.2.2.2 l m hlm i j with h0 | hβ
  · rw [h0]; exact div_nonneg h.1.le (Real.sqrt_nonneg _)
  · exact hβ.le

/-- The cross-basis inner-product magnitudes of an Almost Perfect Real MUB family lie in
`{0, β / Real.sqrt (Fintype.card n)}`. -/
theorem IsAPRMUBFamily.realCrossInnerMagnitudes_subset [DecidableEq n] {β : ℝ}
    {M : ι → Matrix n n ℝ} (h : IsAPRMUBFamily β M) :
    realCrossInnerMagnitudes M ⊆ {0, β / Real.sqrt (Fintype.card n)} := by
  rw [isAPRMUBFamily_iff] at h
  rintro x ⟨l, m, hlm, i, j, rfl⟩
  exact h.2.2.2 l m hlm i j

/-- Embedding an Almost Perfect Real MUB family entrywise into `ℂ` yields a complex Almost Perfect
MUB family with the same parameter `β`. -/
theorem IsAPRMUBFamily.toComplex [DecidableEq n] {β : ℝ} {M : ι → Matrix n n ℝ}
    (h : IsAPRMUBFamily β M) : IsAPMUBFamily β (fun l ↦ (M l).map Complex.ofReal) := by
  rw [isAPRMUBFamily_iff] at h
  exact isAPMUBFamily_iff.mpr ⟨h.1, h.2.1, fun l ↦ (h.2.2.1 l).toComplex, fun l m hlm i j ↦ by
    rw [norm_complexRowInner_map_ofReal (M l) (M m) i j]
    exact h.2.2.2 l m hlm i j⟩

/-- Every exact real MUB family is an Almost Perfect Real MUB family with `β = 1`. -/
theorem IsRealMUBFamily.isAPRMUBFamily_one [DecidableEq n] {M : ι → Matrix n n ℝ}
    (h : IsRealMUBFamily M) : IsAPRMUBFamily 1 M := by
  rw [isRealMUBFamily_iff] at h
  exact isAPRMUBFamily_iff.mpr ⟨zero_lt_one, by norm_num, h.1,
    fun l m hlm i j ↦ Or.inr (h.2 l m hlm i j)⟩

/-- The *sparsity* `ε = #(zero entries) / d` of a vector `v : n → R`, defined as the fraction of
coordinates `x : n` at which `v x = 0`. -/
noncomputable def vectorSparsity {R : Type*} [Zero R] (v : n → R) : ℝ :=
  ((by classical exact #(Finset.univ.filter (fun x ↦ v x = 0)) : ℕ) : ℝ) /
    (Fintype.card n : ℝ)

lemma vectorSparsity_def {R : Type*} [Zero R] (v : n → R) :
    vectorSparsity v =
      ((by classical exact #(Finset.univ.filter (fun x ↦ v x = 0)) : ℕ) : ℝ) /
        (Fintype.card n : ℝ) := by
  rfl

private lemma vectorSparsity_eq_div {R : Type*} [Zero R] [DecidableEq R] (v : n → R) :
    vectorSparsity v =
      (#(Finset.univ.filter (fun x ↦ v x = 0)) : ℝ) / (Fintype.card n : ℝ) := by
  unfold vectorSparsity
  congr!

@[simp, grind =]
lemma vectorSparsity_apply {R : Type*} [Zero R] [DecidableEq R] (v : n → R) :
    vectorSparsity v =
      (#(Finset.univ.filter (fun x ↦ v x = 0)) : ℝ) / (Fintype.card n : ℝ) :=
  vectorSparsity_eq_div v

/-- If `v : n → R` has `k` non-zero entries and `0 < Fintype.card n`, then
`vectorSparsity v = 1 - (k : ℝ) / (Fintype.card n : ℝ)`. -/
theorem vectorSparsity_eq_one_sub_div {R : Type*} [Zero R] [DecidableEq R] {v : n → R} {k : ℕ}
    (hk : #(Finset.univ.filter (fun x ↦ v x ≠ 0)) = k) (hn : 0 < Fintype.card n) :
    vectorSparsity v = 1 - (k : ℝ) / (Fintype.card n : ℝ) := by
  rw [vectorSparsity_apply]
  have hadd : #(Finset.univ.filter (fun x ↦ v x = 0)) +
      #(Finset.univ.filter (fun x ↦ v x ≠ 0)) = Fintype.card n := by
    simpa using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
        (p := fun x ↦ v x = 0)
  rw [hk] at hadd
  have hzero : (#(Finset.univ.filter (fun x ↦ v x = 0)) : ℝ) =
      (Fintype.card n : ℝ) - (k : ℝ) := by
    have hadd_real : (#(Finset.univ.filter (fun x ↦ v x = 0)) : ℝ) + (k : ℝ) =
        (Fintype.card n : ℝ) := by exact_mod_cast hadd
    linarith
  have hn_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hzero, sub_div, div_self hn_ne]

/-- An indexed family `M : ι → Matrix n n R` of matrices has *basis sparsity* `ε : ℝ`
if every row vector `M l i` of every matrix `M l` has `vectorSparsity (M l i) = ε`. -/
def HasBasisSparsity {R : Type*} [Zero R] (ε : ℝ) (M : ι → Matrix n n R) : Prop :=
  ∀ l : ι, ∀ i : n, vectorSparsity (M l i) = ε

lemma hasBasisSparsity_def {R : Type*} [Zero R] (ε : ℝ) (M : ι → Matrix n n R) :
    HasBasisSparsity ε M ↔ ∀ l : ι, ∀ i : n, vectorSparsity (M l i) = ε := Iff.rfl

@[simp, grind =]
lemma hasBasisSparsity_iff {R : Type*} [Zero R] {ε : ℝ} {M : ι → Matrix n n R} :
    HasBasisSparsity ε M ↔ ∀ l : ι, ∀ i : n, vectorSparsity (M l i) = ε := Iff.rfl

lemma vectorSparsity_ofReal (v : n → ℝ) :
    vectorSparsity (fun x ↦ (v x : ℂ)) = vectorSparsity v := by
  classical
  have hfilter : Finset.univ.filter (fun x ↦ (v x : ℂ) = 0) =
      Finset.univ.filter (fun x ↦ v x = 0) := by ext x; simp
  rw [vectorSparsity_apply, vectorSparsity_apply, hfilter]

lemma HasBasisSparsity.toComplex {ε : ℝ} {M : ι → Matrix n n ℝ}
    (h : HasBasisSparsity ε M) :
    HasBasisSparsity ε (fun l ↦ (M l).map Complex.ofReal) := by
  rw [hasBasisSparsity_iff] at h ⊢
  intro l i
  simpa [map_apply, vectorSparsity_ofReal] using h l i

end MutuallyUnbiasedBases

end Papers.arxiv_2402_03964
