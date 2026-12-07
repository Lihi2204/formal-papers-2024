module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v1, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Shared Definitions: Matrix Coordinate Polynomials, Multisets, and Step Matrices

Coordinate polynomial evaluations, multiset multiplicities and unions on `Fin r →o Fin n`,
generalized submatrix permanent scaling, monomial-exponent-marginal bridges, cumulative prefix-sum
matrices, and real step test matrices for `arXiv:2406.00963` (`arXiv:2406.00963v1`).

## Main declarations

* Coordinate evaluation & totally nonnegative polynomials: `indeterminateMatrix`, `evalMatrix`,
  `evalMatrix_det_submatrix`, `evalMatrix_permanent_submatrix`, `IsTotallyNonnegPoly`,
  `isTotallyNonnegPoly_det_submatrix`, `isTotallyNonnegPoly_det_submatrix_monotone`,
  `isTotallyNonnegPoly_permanent_submatrix`
* Ordered multisets (`Fin r →o Fin n`): `multisetMultiplicity`, `sum_multisetMultiplicity`,
  `card_filter_le_eq_sum_Iic`, `M_le_iff_lt_sum_Iic`, `orderHom_ext_multisetMultiplicity`,
  `multisetOfCounts`, `ofFinset`, `multisetUnion`, `multisetSeqUnion`
* Generalized submatrices: `isTotallyNonneg_submatrix_monotone`,
  `permanent_submatrix_diagonal_mul_mul_diagonal`
* Monomials, marginals & prefix sums: `permMonomial`, `expMonomial`, `expMatrixOfPerm`,
  `permMonomial_eq_expMonomial`, `HasMarginals`, `hasMarginals_expMatrixOfPerm`,
  `eq_size_of_hasMarginals`, `eq_of_hasMarginals`, `prefixSum`, `prefixSum_injective`
* Step test matrices: `stepMatrix`, `isTotallyNonneg_stepMatrix_of_one_le`,
  `isTotallyNonneg_stepMatrix_of_row_top`, `isTotallyNonneg_stepMatrix_of_col_top`,
  `evalMatrix_expMonomial_stepMatrix`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v1`):
  - `\label{eq:poly}`, `\label{eq:tnnpoly}` -> `indeterminateMatrix`, `evalMatrix`,
    `IsTotallyNonnegPoly`
  - `\label{eq:MO}`, `\label{eq:ST0}` -> `multisetMultiplicity`,
    `multisetOfCounts`, `ofFinset`, `multisetUnion`, `multisetSeqUnion`
  - `\label{eq:permmon}`, `\label{eq:CtoMO}` -> `permMonomial`,
    `expMonomial`, `expMatrixOfPerm`, `HasMarginals`
  - `\label{eq:cstar}` -> `prefixSum`, `prefixSum_injective`
  - `\label{eq:eklt}` -> `stepMatrix`, `isTotallyNonneg_stepMatrix_of_one_le`,
    `isTotallyNonneg_stepMatrix_of_row_top`, `isTotallyNonneg_stepMatrix_of_col_top`,
    `evalMatrix_expMonomial_stepMatrix`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Matrix coordinate ring evaluation and totally nonnegative polynomials -/

/-- The `n × n` matrix of coordinate indeterminates `(X (i, j))` over `R`. -/
noncomputable def indeterminateMatrix (R : Type*) [CommSemiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)
theorem indeterminateMatrix_def (R : Type*) [CommSemiring R] (n : ℕ) :
    indeterminateMatrix R n = Matrix.of fun i j ↦ MvPolynomial.X (i, j) := by rfl
@[simp, grind =] theorem indeterminateMatrix_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (i j : Fin n) : indeterminateMatrix R n i j = MvPolynomial.X (i, j) := by rfl

section CoordinateEval
variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {n k : ℕ}

/-- Algebra homomorphism evaluating a polynomial in `n × n` matrix indeterminates at `A`. -/
noncomputable def evalMatrix (A : Matrix (Fin n) (Fin n) S) :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] S :=
  MvPolynomial.aeval fun p : Fin n × Fin n ↦ A p.1 p.2
theorem evalMatrix_def (A : Matrix (Fin n) (Fin n) S) :
    evalMatrix (R := R) A = MvPolynomial.aeval fun p : Fin n × Fin n ↦ A p.1 p.2 := by rfl
@[simp, grind =] theorem evalMatrix_X (A : Matrix (Fin n) (Fin n) S) (p : Fin n × Fin n) :
    evalMatrix (R := R) A (MvPolynomial.X p) = A p.1 p.2 := by simp [evalMatrix]
@[grind =] theorem evalMatrix_C (A : Matrix (Fin n) (Fin n) S) (c : R) :
    evalMatrix A (MvPolynomial.C c) = algebraMap R S c := MvPolynomial.aeval_C _ c

/-- Evaluation of a single multivariate monomial at the entries of `A`. -/
theorem evalMatrix_monomial (A : Matrix (Fin n) (Fin n) S) (s : (Fin n × Fin n) →₀ ℕ) (c : R) :
    evalMatrix A (MvPolynomial.monomial s c) =
      algebraMap R S c * s.prod fun p m ↦ A p.1 p.2 ^ m := MvPolynomial.aeval_monomial _ s c

/-- Evaluating a submatrix permanent of `indeterminateMatrix R n` at `A` gives the permanent
of `A.submatrix f g`. -/
@[simp] theorem evalMatrix_permanent_submatrix (A : Matrix (Fin n) (Fin n) S)
    (f g : Fin k → Fin n) :
    evalMatrix (R := R) A (((indeterminateMatrix R n).submatrix f g).permanent) =
      (A.submatrix f g).permanent := by simp [Matrix.permanent, indeterminateMatrix]
end CoordinateEval

/-- Evaluating a submatrix determinant of `indeterminateMatrix R n` at `A` gives the determinant
of `A.submatrix f g`. -/
@[simp] theorem evalMatrix_det_submatrix {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n k : ℕ} (A : Matrix (Fin n) (Fin n) S) (f g : Fin k → Fin n) :
    evalMatrix (R := R) A (((indeterminateMatrix R n).submatrix f g).det) =
      (A.submatrix f g).det := by
  rw [AlgHom.map_det]; congr 1; ext i j; simp [indeterminateMatrix]

private lemma det_submatrix_nonneg_of_monotone {R : Type*} [CommRing R] [PartialOrder R]
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg)
    {f g : Fin k → Fin n} (hf : Monotone f) (hg : Monotone g) : 0 ≤ (A.submatrix f g).det := by
  classical
  by_cases hfi : Function.Injective f
  · by_cases hgi : Function.Injective g
    · exact hA (hf.strictMono_of_injective hfi) (hg.strictMono_of_injective hgi)
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hgi
      rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hab])]
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hfi
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])]

section TotallyNonnegPoly
variable {R : Type*} [CommSemiring R] [Algebra R ℝ] {n k : ℕ}

/-- A polynomial in `n × n` matrix entries over an `ℝ`-algebra `R` is **totally nonnegative**
if it evaluates nonnegatively on every real totally nonnegative `n × n` matrix. -/
def IsTotallyNonnegPoly (f : MvPolynomial (Fin n × Fin n) R) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyNonneg → 0 ≤ evalMatrix A f
theorem isTotallyNonnegPoly_def (f : MvPolynomial (Fin n × Fin n) R) :
    IsTotallyNonnegPoly f ↔
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyNonneg → 0 ≤ evalMatrix A f := Iff.rfl
@[simp, grind =] theorem isTotallyNonnegPoly_iff (f : MvPolynomial (Fin n × Fin n) R) :
    IsTotallyNonnegPoly f ↔
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyNonneg → 0 ≤ evalMatrix A f := Iff.rfl

/-- The zero polynomial is totally nonnegative. -/
theorem isTotallyNonnegPoly_zero : IsTotallyNonnegPoly (0 : MvPolynomial (Fin n × Fin n) R) :=
  fun _ _ ↦ by simp

/-- The constant polynomial `1` is totally nonnegative. -/
theorem isTotallyNonnegPoly_one : IsTotallyNonnegPoly (1 : MvPolynomial (Fin n × Fin n) R) :=
  fun _ _ ↦ by simp

/-- Constant polynomial `C c` is totally nonnegative iff `0 ≤ algebraMap R ℝ c`. -/
theorem isTotallyNonnegPoly_C_iff (c : R) :
    IsTotallyNonnegPoly (MvPolynomial.C c : MvPolynomial (Fin n × Fin n) R) ↔
      0 ≤ algebraMap R ℝ c :=
  ⟨fun h ↦ by simpa using h 0 Matrix.IsTotallyNonneg.zero, fun hc _ _ ↦ by simpa using hc⟩

/-- A nonnegative scalar constant gives a totally nonnegative polynomial. -/
theorem isTotallyNonnegPoly_C_of_nonneg [Preorder R] [PosSMulMono R ℝ] {c : R} (hc : 0 ≤ c) :
    IsTotallyNonnegPoly (MvPolynomial.C c : MvPolynomial (Fin n × Fin n) R) := by
  rw [isTotallyNonnegPoly_C_iff, Algebra.algebraMap_eq_smul_one]; exact smul_nonneg hc zero_le_one

/-- Every matrix coordinate variable `X p` is a totally nonnegative polynomial. -/
theorem isTotallyNonnegPoly_X (p : Fin n × Fin n) :
    IsTotallyNonnegPoly (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R) :=
  fun _ hA ↦ by simpa using hA.nonneg p.1 p.2

/-- Totally nonnegative polynomials are closed under addition. -/
theorem IsTotallyNonnegPoly.add {f g : MvPolynomial (Fin n × Fin n) R}
    (hf : IsTotallyNonnegPoly f) (hg : IsTotallyNonnegPoly g) : IsTotallyNonnegPoly (f + g) :=
  fun A hA ↦ by rw [map_add]; exact add_nonneg (hf A hA) (hg A hA)

/-- Totally nonnegative polynomials are closed under multiplication. -/
theorem IsTotallyNonnegPoly.mul {f g : MvPolynomial (Fin n × Fin n) R}
    (hf : IsTotallyNonnegPoly f) (hg : IsTotallyNonnegPoly g) : IsTotallyNonnegPoly (f * g) :=
  fun A hA ↦ by rw [map_mul]; exact mul_nonneg (hf A hA) (hg A hA)

/-- Totally nonnegative polynomials are closed under natural powers. -/
theorem IsTotallyNonnegPoly.pow {f : MvPolynomial (Fin n × Fin n) R}
    (hf : IsTotallyNonnegPoly f) (m : ℕ) : IsTotallyNonnegPoly (f ^ m) :=
  fun A hA ↦ by rw [map_pow]; exact pow_nonneg (hf A hA) m

/-- Totally nonnegative polynomials are closed under finite sums. -/
theorem IsTotallyNonnegPoly.sum {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial (Fin n × Fin n) R} (hf : ∀ i ∈ s, IsTotallyNonnegPoly (f i)) :
    IsTotallyNonnegPoly (∑ i ∈ s, f i) :=
  fun A hA ↦ by rw [map_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi A hA

/-- Totally nonnegative polynomials are closed under finite products. -/
theorem IsTotallyNonnegPoly.prod {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial (Fin n × Fin n) R} (hf : ∀ i ∈ s, IsTotallyNonnegPoly (f i)) :
    IsTotallyNonnegPoly (∏ i ∈ s, f i) :=
  fun A hA ↦ by rw [map_prod]; exact Finset.prod_nonneg fun i hi ↦ hf i hi A hA

/-- Every submatrix permanent polynomial is totally nonnegative. -/
theorem isTotallyNonnegPoly_permanent_submatrix (f g : Fin k → Fin n) :
    IsTotallyNonnegPoly (((indeterminateMatrix R n).submatrix f g).permanent) :=
  fun A hA ↦ by
    rw [evalMatrix_permanent_submatrix, Matrix.permanent]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hA.nonneg _ _
end TotallyNonnegPoly

/-- Every minor polynomial with strictly increasing row and column indices is totally
nonnegative. -/
theorem isTotallyNonnegPoly_det_submatrix {R : Type*} [CommRing R] [Algebra R ℝ] {n k : ℕ}
    {f g : Fin k → Fin n} (hf : StrictMono f) (hg : StrictMono g) :
    IsTotallyNonnegPoly (((indeterminateMatrix R n).submatrix f g).det) :=
  fun A hA ↦ by rw [evalMatrix_det_submatrix]; exact hA hf hg

/-- Every generalized minor polynomial with nondecreasing row and column indices is totally
nonnegative. -/
theorem isTotallyNonnegPoly_det_submatrix_monotone {R : Type*} [CommRing R] [Algebra R ℝ]
    {n k : ℕ} {f g : Fin k → Fin n} (hf : Monotone f) (hg : Monotone g) :
    IsTotallyNonnegPoly (((indeterminateMatrix R n).submatrix f g).det) :=
  fun A hA ↦ by rw [evalMatrix_det_submatrix]; exact det_submatrix_nonneg_of_monotone hA hf hg

/-! ### 2. Ordered `r`-element multisets, multiplicities, reconstruction, and multiset union -/

section Multisets
variable {r n : ℕ}

/-- Multiplicity of `i : Fin n` in an `r`-element multiset `M : Fin r →o Fin n`. -/
def multisetMultiplicity (M : Fin r →o Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin r ↦ M k = i).card
theorem multisetMultiplicity_def (M : Fin r →o Fin n) (i : Fin n) :
    multisetMultiplicity M i = (Finset.univ.filter fun k : Fin r ↦ M k = i).card := by rfl

/-- The multiplicities of an `r`-element multiset `M : Fin r →o Fin n` sum to `r`. -/
@[simp] theorem sum_multisetMultiplicity (M : Fin r →o Fin n) :
    ∑ i : Fin n, multisetMultiplicity M i = r := by
  simp only [multisetMultiplicity]
  simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
    (t := (Finset.univ : Finset (Fin n))) (f := M) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Number of positions `k` with `M k ≤ i` equals the cumulative multiplicity up to `i`. -/
theorem card_filter_le_eq_sum_Iic (M : Fin r →o Fin n) (i : Fin n) :
    (Finset.univ.filter fun k : Fin r ↦ M k ≤ i).card =
      ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i' := by
  simp only [multisetMultiplicity]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2))]
  congr 1; ext k; simp

/-- For `M : Fin r →o Fin n`, `M k ≤ i` holds iff `k.val` is strictly smaller than the cumulative
multiplicity up to `i`. -/
theorem M_le_iff_lt_sum_Iic (M : Fin r →o Fin n) (k : Fin r) (i : Fin n) :
    M k ≤ i ↔ k.val < ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i' := by
  rw [← card_filter_le_eq_sum_Iic]; refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hcard := Finset.card_le_card (s := Finset.Iic k)
      (t := Finset.univ.filter fun k' : Fin r ↦ M k' ≤ i) fun k' hk' ↦ by
        simp only [Finset.mem_Iic] at hk'; simp [(M.monotone hk').trans hle]
    rw [Fin.card_Iic] at hcard; omega
  · by_contra hnot; have hgt : i < M k := lt_of_not_ge hnot
    have hcard := Finset.card_le_card
      (s := Finset.univ.filter fun k' : Fin r ↦ M k' ≤ i) (t := Finset.Iio k) fun k' hk' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        rw [Finset.mem_Iio]; by_contra hkge
        exact not_lt_of_ge (M.monotone (le_of_not_gt hkge)) (hk'.trans_lt hgt)
    rw [Fin.card_Iio] at hcard; omega

/-- Two `r`-element multisets are equal iff their multiplicities agree everywhere. -/
theorem orderHom_ext_multisetMultiplicity {M₁ M₂ : Fin r →o Fin n} :
    M₁ = M₂ ↔ ∀ i : Fin n, multisetMultiplicity M₁ i = multisetMultiplicity M₂ i := by
  refine ⟨by rintro rfl _; rfl, fun h ↦ OrderHom.ext _ _ (funext fun k ↦ le_antisymm ?_ ?_)⟩
  · rw [M_le_iff_lt_sum_Iic, Finset.sum_congr rfl fun i' _ ↦ h i', ← M_le_iff_lt_sum_Iic]
  · rw [M_le_iff_lt_sum_Iic, ← Finset.sum_congr rfl fun i' _ ↦ h i', ← M_le_iff_lt_sum_Iic]

private lemma upperFilter_nonempty (α : Fin n → ℕ) (hα : ∑ i : Fin n, α i = r) (k : Fin r) :
    (Finset.univ.filter fun i : Fin n ↦ k.val < ∑ i' ∈ Finset.Iic i, α i').Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hα; have hk := k.isLt; omega
  · let top : Fin n := ⟨n - 1, by omega⟩
    have hIic : Finset.Iic top = Finset.univ := by ext i; simp [top, Fin.le_def]; omega
    exact ⟨top, by simp [hIic, hα, k.isLt]⟩

/-- Canonical multiset `Fin r →o Fin n` reconstructed from counts `α` summing to `r`. -/
def multisetOfCounts (α : Fin n → ℕ) (hα : ∑ i : Fin n, α i = r) : Fin r →o Fin n where
  toFun k := (Finset.univ.filter fun i : Fin n ↦
    k.val < ∑ i' ∈ Finset.Iic i, α i').min' (upperFilter_nonempty α hα k)
  monotone' k₁ k₂ hk := by
    refine Finset.min'_le _ _ ?_
    have hmem := Finset.min'_mem
      (Finset.univ.filter fun i : Fin n ↦ k₂.val < ∑ i' ∈ Finset.Iic i, α i')
      (upperFilter_nonempty α hα k₂)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    exact Nat.lt_of_le_of_lt hk hmem

/-- Threshold characterization of `multisetOfCounts α hα`. -/
theorem multisetOfCounts_le_iff (α : Fin n → ℕ) (hα : ∑ i : Fin n, α i = r) (k : Fin r)
    (i : Fin n) : multisetOfCounts α hα k ≤ i ↔ k.val < ∑ i' ∈ Finset.Iic i, α i' := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ Finset.min'_le _ i (by simp [hlt])⟩
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun j : Fin n ↦ k.val < ∑ i' ∈ Finset.Iic j, α i')
    (upperFilter_nonempty α hα k)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.trans_le (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hle))

private lemma card_filter_val_lt {m : ℕ} (hm : m ≤ r) :
    (Finset.univ.filter fun k : Fin r ↦ k.val < m).card = m := by
  have hmap : ((Finset.univ.filter fun k : Fin r ↦ k.val < m).map
      ⟨Fin.val, Fin.val_injective⟩) = Finset.range m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨_, hk, hxk⟩ ↦ hxk ▸ hk, fun hx ↦ ⟨⟨x, hx.trans_le hm⟩, hx, rfl⟩⟩
  simpa using congrArg Finset.card hmap

private lemma eq_of_sum_Iic_eq {f g : Fin n → ℕ}
    (h : ∀ i : Fin n, ∑ i' ∈ Finset.Iic i, f i' = ∑ i' ∈ Finset.Iic i, g i') : f = g := by
  ext ⟨v, hv⟩; cases v with
  | zero =>
    have hIic : Finset.Iic (⟨0, hv⟩ : Fin n) = {⟨0, hv⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    simpa [hIic] using h ⟨0, hv⟩
  | succ m =>
    let cur : Fin n := ⟨m + 1, hv⟩; let prev : Fin n := ⟨m, by omega⟩
    have hmem : cur ∉ Finset.Iic prev := by simp [cur, prev, Fin.le_def]
    have hins : Finset.Iic cur = insert cur (Finset.Iic prev) := by
      ext j; simp [cur, prev, Fin.ext_iff, Fin.le_def]; omega
    have hcur := h cur
    rw [hins, Finset.sum_insert hmem, Finset.sum_insert hmem, h prev] at hcur
    exact Nat.add_right_cancel hcur

@[simp, grind =] theorem multisetMultiplicity_multisetOfCounts (α : Fin n → ℕ)
    (hα : ∑ i : Fin n, α i = r) (i : Fin n) :
    multisetMultiplicity (multisetOfCounts α hα) i = α i := by
  refine congrFun (eq_of_sum_Iic_eq fun j ↦ ?_) i; rw [← card_filter_le_eq_sum_Iic]
  have hfilter : (Finset.univ.filter fun k : Fin r ↦ multisetOfCounts α hα k ≤ j) =
      Finset.univ.filter fun k : Fin r ↦ k.val < ∑ i' ∈ Finset.Iic j, α i' := by
    ext k; simp [multisetOfCounts_le_iff]
  rw [hfilter, card_filter_val_lt (hα ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _))]

@[simp, grind =] theorem multisetOfCounts_multisetMultiplicity (M : Fin r →o Fin n) :
    multisetOfCounts (multisetMultiplicity M) (sum_multisetMultiplicity M) = M :=
  orderHom_ext_multisetMultiplicity.mpr fun i ↦ multisetMultiplicity_multisetOfCounts _ _ i
end Multisets

/-- View a subset `I : Finset (Fin n)` as an ordered multiset `Fin I.card →o Fin n`. -/
def ofFinset {n : ℕ} (I : Finset (Fin n)) : Fin I.card →o Fin n :=
  (I.orderEmbOfFin rfl).toOrderHom
theorem ofFinset_def {n : ℕ} (I : Finset (Fin n)) :
    ofFinset I = (I.orderEmbOfFin rfl).toOrderHom := by rfl
@[simp, grind =] theorem ofFinset_apply {n : ℕ} (I : Finset (Fin n)) (k : Fin I.card) :
    ofFinset I k = I.orderEmbOfFin rfl k := by rfl

@[simp, grind =] theorem multisetMultiplicity_ofFinset {n : ℕ} (I : Finset (Fin n))
    (i : Fin n) : multisetMultiplicity (ofFinset I) i = if i ∈ I then 1 else 0 := by
  simp only [multisetMultiplicity, ofFinset_apply]; split_ifs with hi
  · obtain ⟨k₀, rfl⟩ : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hsing : (Finset.univ.filter fun k : Fin I.card ↦
        I.orderEmbOfFin rfl k = I.orderEmbOfFin rfl k₀) = {k₀} := by
      ext k; simp [(I.orderEmbOfFin rfl).injective.eq_iff]
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ hk ↦ hi (hk ▸ Finset.orderEmbOfFin_mem I rfl k)

/-- Multiset union of `M` and `O`, adding multiplicities pointwise. -/
def multisetUnion {r₁ r₂ n : ℕ} (M : Fin r₁ →o Fin n) (O : Fin r₂ →o Fin n) :
    Fin (r₁ + r₂) →o Fin n :=
  multisetOfCounts (fun i ↦ multisetMultiplicity M i + multisetMultiplicity O i)
    (by simp [Finset.sum_add_distrib])
theorem multisetUnion_def {r₁ r₂ n : ℕ} (M : Fin r₁ →o Fin n) (O : Fin r₂ →o Fin n) :
    multisetUnion M O =
      multisetOfCounts (fun i ↦ multisetMultiplicity M i + multisetMultiplicity O i)
        (by simp [Finset.sum_add_distrib]) := by rfl
@[simp, grind =] theorem multisetMultiplicity_multisetUnion {r₁ r₂ n : ℕ}
    (M : Fin r₁ →o Fin n) (O : Fin r₂ →o Fin n) (i : Fin n) :
    multisetMultiplicity (multisetUnion M O) i =
      multisetMultiplicity M i + multisetMultiplicity O i := by simp [multisetUnion]

/-- Multiset union of a finite sequence of multisets `I : ∀ a : Fin m, Fin (k a) →o Fin n`. -/
def multisetSeqUnion {m n : ℕ} (k : Fin m → ℕ) (I : ∀ a : Fin m, Fin (k a) →o Fin n) :
    Fin (∑ a : Fin m, k a) →o Fin n :=
  multisetOfCounts (fun i ↦ ∑ a : Fin m, multisetMultiplicity (I a) i)
    (by rw [Finset.sum_comm]; simp)
theorem multisetSeqUnion_def {m n : ℕ} (k : Fin m → ℕ)
    (I : ∀ a : Fin m, Fin (k a) →o Fin n) :
    multisetSeqUnion k I =
      multisetOfCounts (fun i ↦ ∑ a : Fin m, multisetMultiplicity (I a) i)
        (by rw [Finset.sum_comm]; simp) := by rfl
@[simp, grind =] theorem multisetMultiplicity_multisetSeqUnion {m n : ℕ} (k : Fin m → ℕ)
    (I : ∀ a : Fin m, Fin (k a) →o Fin n) (i : Fin n) :
    multisetMultiplicity (multisetSeqUnion k I) i =
      ∑ a : Fin m, multisetMultiplicity (I a) i := by simp [multisetSeqUnion]

/-! ### 3. Generalized submatrices, total nonnegativity preservation, and diagonal scaling -/

/-- Generalized submatrices indexed by nondecreasing multisets preserve total nonnegativity. -/
theorem isTotallyNonneg_submatrix_monotone {R : Type*} [CommRing R] [PartialOrder R]
    {n r : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg)
    (M O : Fin r →o Fin n) : (A.submatrix M O).IsTotallyNonneg :=
  fun _ _ _ hrows hcols ↦ by
    simpa [Matrix.submatrix_submatrix] using
      det_submatrix_nonneg_of_monotone hA (M.monotone.comp hrows.monotone)
        (O.monotone.comp hcols.monotone)

private lemma prod_comp_orderHom_eq_prod_pow {R : Type*} [CommMonoid R] {r n : ℕ}
    (f : Fin n → R) (M : Fin r →o Fin n) :
    (∏ a : Fin r, f (M a)) = ∏ i : Fin n, f i ^ multisetMultiplicity M i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := M) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∀ a ∈ Finset.univ.filter (fun k : Fin r ↦ M k = i), f (M a) = f i := by
    intro a ha; simp only [Finset.mem_filter] at ha; rw [ha.2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, multisetMultiplicity]

/-- Two-sided diagonal scaling multiplies the permanent of `A.submatrix M O` by the row and
column diagonal entries raised to the multiplicities of `M` and `O`. -/
theorem permanent_submatrix_diagonal_mul_mul_diagonal {R : Type*} [CommSemiring R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d₁ d₂ : Fin n → R) (M O : Fin r →o Fin n) :
    ((Matrix.diagonal d₁ * A * Matrix.diagonal d₂).submatrix M O).permanent =
      (∏ i : Fin n, d₁ i ^ multisetMultiplicity M i) *
        (∏ j : Fin n, d₂ j ^ multisetMultiplicity O j) * (A.submatrix M O).permanent := by
  rw [Matrix.permanent, Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hentry (a : Fin r) :
      ((Matrix.diagonal d₁ * A * Matrix.diagonal d₂).submatrix M O) (σ a) a =
        (d₁ (M (σ a)) * d₂ (O a)) * A (M (σ a)) (O a) := by
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  simp only [hentry, Finset.prod_mul_distrib, Matrix.submatrix_apply]
  rw [Equiv.prod_comp σ (fun a ↦ d₁ (M a)), prod_comp_orderHom_eq_prod_pow d₁ M,
    prod_comp_orderHom_eq_prod_pow d₂ O]

/-! ### 4. Monomials, exponent matrices, marginals, and prefix sums -/

/-- Monomial `(x_{M, O})^{v, w} = ∏ k, X (M (v k), O (w k))`. -/
noncomputable def permMonomial (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) : MvPolynomial (Fin n × Fin n) R :=
  ∏ k : Fin r, MvPolynomial.X (M (v k), O (w k))
theorem permMonomial_def (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    permMonomial R M O v w = ∏ k : Fin r, MvPolynomial.X (M (v k), O (w k)) := by rfl
@[simp, grind =] theorem evalMatrix_permMonomial {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {n r : ℕ} (A : Matrix (Fin n) (Fin n) S)
    (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    evalMatrix A (permMonomial R M O v w) = ∏ k : Fin r, A (M (v k)) (O (w k)) := by
  simp [permMonomial]

/-- Permanent of a generalized submatrix of `indeterminateMatrix R n` expanded in
`permMonomial`. -/
theorem permanent_indeterminateMatrix_submatrix (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) :
    ((indeterminateMatrix R n).submatrix M O).permanent =
      ∑ σ : Equiv.Perm (Fin r), permMonomial R M O σ 1 := by simp [Matrix.permanent, permMonomial]

/-- Monomial `∏ i, ∏ j, X (i, j) ^ C i j` associated to an exponent matrix `C`. -/
noncomputable def expMonomial (R : Type*) [CommSemiring R] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) : MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun p : Fin n × Fin n ↦ C p.1 p.2) 1
theorem expMonomial_def (R : Type*) [CommSemiring R] {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    expMonomial R C = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun p : Fin n × Fin n ↦ C p.1 p.2) 1 := by rfl

/-- Product expansion `expMonomial R C = ∏ i, ∏ j, X (i, j) ^ C i j`. -/
theorem expMonomial_eq_prod (R : Type*) [CommSemiring R] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) :
    expMonomial R C = ∏ i : Fin n, ∏ j : Fin n, MvPolynomial.X (i, j) ^ C i j := by
  rw [expMonomial, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]; rfl

@[simp, grind =] theorem expMonomial_zero (R : Type*) [CommSemiring R] {n : ℕ} :
    expMonomial R (0 : Matrix (Fin n) (Fin n) ℕ) = 1 := by simp [expMonomial_eq_prod]

/-- Adding exponent matrices multiplies the corresponding monomials. -/
theorem expMonomial_add (R : Type*) [CommSemiring R] {n : ℕ}
    (C D : Matrix (Fin n) (Fin n) ℕ) :
    expMonomial R (C + D) = expMonomial R C * expMonomial R D := by
  simp only [expMonomial_eq_prod, Matrix.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Summing a finite family of exponent matrices multiplies the corresponding monomials. -/
theorem expMonomial_sum {ι : Type*} (R : Type*) [CommSemiring R] {n : ℕ}
    (s : Finset ι) (C : ι → Matrix (Fin n) (Fin n) ℕ) :
    expMonomial R (∑ a ∈ s, C a) = ∏ a ∈ s, expMonomial R (C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, expMonomial_add, Finset.prod_insert ha, ih]

/-- Over a nontrivial commutative semiring, distinct exponent matrices determine distinct
monomials. -/
theorem expMonomial_injective (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ} :
    Function.Injective (expMonomial R (n := n)) := by
  intro C D h; ext i j
  exact congrFun (Finsupp.equivFunOnFinite.symm.injective
    (MvPolynomial.monomial_left_injective (one_ne_zero : (1 : R) ≠ 0) h)) (i, j)

@[simp, grind =] theorem evalMatrix_expMonomial {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {n : ℕ} (A : Matrix (Fin n) (Fin n) S)
    (C : Matrix (Fin n) (Fin n) ℕ) :
    evalMatrix A (expMonomial R C) = ∏ i : Fin n, ∏ j : Fin n, A i j ^ C i j := by
  simp [expMonomial_eq_prod]

/-- Exponent matrix of `(x_{M, O})^{v, w}`, counting `k` with `M (v k) = i ∧ O (w k) = j`. -/
def expMatrixOfPerm {n r : ℕ} (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ (Finset.univ.filter fun k : Fin r ↦ M (v k) = i ∧ O (w k) = j).card
theorem expMatrixOfPerm_def {n r : ℕ} (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    expMatrixOfPerm M O v w = Matrix.of fun i j ↦
      (Finset.univ.filter fun k : Fin r ↦ M (v k) = i ∧ O (w k) = j).card := by rfl
@[simp, grind =] theorem expMatrixOfPerm_apply {n r : ℕ} (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) (i j : Fin n) :
    expMatrixOfPerm M O v w i j =
      (Finset.univ.filter fun k : Fin r ↦ M (v k) = i ∧ O (w k) = j).card := by rfl

/-- `permMonomial R M O v w` equals `expMonomial R (expMatrixOfPerm M O v w)`. -/
theorem permMonomial_eq_expMonomial (R : Type*) [CommSemiring R] {n r : ℕ}
    (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    permMonomial R M O v w = expMonomial R (expMatrixOfPerm M O v w) := by
  rw [permMonomial, expMonomial_eq_prod, ← Fintype.prod_prod_type
    (fun p : Fin n × Fin n ↦ (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R) ^
      expMatrixOfPerm M O v w p.1 p.2)]
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun k : Fin r ↦ (M (v k), O (w k)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin r ↦ (M (v k), O (w k)) = p),
      (MvPolynomial.X (M (v k), O (w k)) : MvPolynomial (Fin n × Fin n) R) =
        MvPolynomial.X p := by intro k hk; simp only [Finset.mem_filter] at hk; rw [hk.2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, expMatrixOfPerm_apply]; congr 2

section MarginalsAndPrefixSum
variable {n r : ℕ}

/-- `C` has row and column marginals equal to the multiplicities of `M` and `O`. -/
def HasMarginals (M O : Fin r →o Fin n) (C : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, C i j = multisetMultiplicity M i) ∧
    (∀ j : Fin n, ∑ i : Fin n, C i j = multisetMultiplicity O j)
theorem hasMarginals_def (M O : Fin r →o Fin n) (C : Matrix (Fin n) (Fin n) ℕ) :
    HasMarginals M O C ↔
      (∀ i : Fin n, ∑ j : Fin n, C i j = multisetMultiplicity M i) ∧
        (∀ j : Fin n, ∑ i : Fin n, C i j = multisetMultiplicity O j) := Iff.rfl
@[simp, grind =] theorem hasMarginals_iff (M O : Fin r →o Fin n)
    (C : Matrix (Fin n) (Fin n) ℕ) :
    HasMarginals M O C ↔
      (∀ i : Fin n, ∑ j : Fin n, C i j = multisetMultiplicity M i) ∧
        (∀ j : Fin n, ∑ i : Fin n, C i j = multisetMultiplicity O j) := Iff.rfl

private lemma card_filter_comp_perm (f : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) (i : Fin n) :
    (Finset.univ.filter fun k : Fin r ↦ f (σ k) = i).card =
      (Finset.univ.filter fun k : Fin r ↦ f k = i).card := by
  have hmap : (Finset.univ.filter fun k : Fin r ↦ f (σ k) = i).map σ.toEmbedding =
      Finset.univ.filter fun k : Fin r ↦ f k = i := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, hak⟩ ↦ hak ▸ ha, fun hk ↦ ⟨σ.symm k, by simpa using hk, by simp⟩⟩
  rw [← hmap, Finset.card_map]

/-- Every permutation exponent matrix `expMatrixOfPerm M O v w` has marginals `(M, O)`. -/
theorem hasMarginals_expMatrixOfPerm (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    HasMarginals M O (expMatrixOfPerm M O v w) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [expMatrixOfPerm_apply]
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hj ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hj (h1.2.symm.trans h2.2))]
    have hunion : (Finset.univ.biUnion fun j : Fin n ↦
        Finset.univ.filter fun k : Fin r ↦ M (v k) = i ∧ O (w k) = j) =
        Finset.univ.filter fun k : Fin r ↦ M (v k) = i := by ext k; simp
    rw [hunion, card_filter_comp_perm, multisetMultiplicity]
  · simp only [expMatrixOfPerm_apply]
    rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hi ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hi (h1.1.symm.trans h2.1))]
    have hunion : (Finset.univ.biUnion fun i : Fin n ↦
        Finset.univ.filter fun k : Fin r ↦ M (v k) = i ∧ O (w k) = j) =
        Finset.univ.filter fun k : Fin r ↦ O (w k) = j := by ext k; simp
    rw [hunion, card_filter_comp_perm, multisetMultiplicity]

/-- The total sum of entries of an exponent matrix `C` with marginals `(M, O)` equals `r`. -/
theorem sum_entries_of_hasMarginals {M O : Fin r →o Fin n} {C : Matrix (Fin n) (Fin n) ℕ}
    (h : HasMarginals M O C) : ∑ i : Fin n, ∑ j : Fin n, C i j = r := by simp [h.1]

/-- If `C` has marginals `(M₁, O₁)` of size `r₁` and `(M₂, O₂)` of size `r₂`, then `r₁ = r₂`. -/
theorem eq_size_of_hasMarginals {r₁ r₂ : ℕ} {M₁ O₁ : Fin r₁ →o Fin n}
    {M₂ O₂ : Fin r₂ →o Fin n} {C : Matrix (Fin n) (Fin n) ℕ}
    (h₁ : HasMarginals M₁ O₁ C) (h₂ : HasMarginals M₂ O₂ C) : r₁ = r₂ :=
  (sum_entries_of_hasMarginals h₁).symm.trans (sum_entries_of_hasMarginals h₂)

/-- An exponent matrix `C` uniquely determines its row and column multiset marginals `(M, O)`. -/
theorem eq_of_hasMarginals {M₁ O₁ M₂ O₂ : Fin r →o Fin n} {C : Matrix (Fin n) (Fin n) ℕ}
    (h₁ : HasMarginals M₁ O₁ C) (h₂ : HasMarginals M₂ O₂ C) : M₁ = M₂ ∧ O₁ = O₂ :=
  ⟨orderHom_ext_multisetMultiplicity.mpr fun i ↦ (h₁.1 i).symm.trans (h₂.1 i),
   orderHom_ext_multisetMultiplicity.mpr fun j ↦ (h₁.2 j).symm.trans (h₂.2 j)⟩

/-- Upper-left cumulative sum matrix `C^*` with entries
`(C^*)_{i, j} = ∑_{i' ≤ i} ∑_{j' ≤ j} C_{i', j'}`. -/
def prefixSum (C : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ ∑ i' ∈ Finset.Iic i, ∑ j' ∈ Finset.Iic j, C i' j'
theorem prefixSum_def (C : Matrix (Fin n) (Fin n) ℕ) :
    prefixSum C = Matrix.of fun i j ↦ ∑ i' ∈ Finset.Iic i, ∑ j' ∈ Finset.Iic j, C i' j' := by
  rfl
@[simp, grind =] theorem prefixSum_apply (C : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    prefixSum C i j = ∑ i' ∈ Finset.Iic i, ∑ j' ∈ Finset.Iic j, C i' j' := by rfl
@[simp, grind =] theorem prefixSum_zero :
    prefixSum (0 : Matrix (Fin n) (Fin n) ℕ) = 0 := by ext i j; simp

/-- `prefixSum` is additive in the exponent matrix. -/
theorem prefixSum_add (C D : Matrix (Fin n) (Fin n) ℕ) :
    prefixSum (C + D) = prefixSum C + prefixSum D := by ext i j; simp [Finset.sum_add_distrib]

/-- `prefixSum` commutes with finite sums of exponent matrices. -/
theorem prefixSum_sum {ι : Type*} (s : Finset ι) (C : ι → Matrix (Fin n) (Fin n) ℕ) :
    prefixSum (∑ a ∈ s, C a) = ∑ a ∈ s, prefixSum (C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, prefixSum_add, Finset.sum_insert ha, ih]

/-- Two natural-number matrices with equal upper-left cumulative sums are equal. -/
theorem prefixSum_injective : Function.Injective (prefixSum (n := n)) := by
  intro C D h
  have hrow (j : Fin n) :
      (fun i : Fin n ↦ ∑ j' ∈ Finset.Iic j, C i j') =
        fun i : Fin n ↦ ∑ j' ∈ Finset.Iic j, D i j' :=
    eq_of_sum_Iic_eq fun i ↦ by simpa [prefixSum_apply] using congrFun (congrFun h i) j
  ext i j; exact congrFun (eq_of_sum_Iic_eq fun j' ↦ congrFun (hrow j') i) j
end MarginalsAndPrefixSum

/-! ### 5. Step test matrices `E^{k, l}(t)` -/

section StepMatrices
variable {n : ℕ}

/-- The `n × n` real step matrix `E^{k, l}(t)` equal to `t` on `i ≤ k ∧ j ≤ l` and `1`
elsewhere. -/
def stepMatrix (k l : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ k ∧ j ≤ l then t else 1
theorem stepMatrix_def (k l : Fin n) (t : ℝ) :
    stepMatrix k l t = Matrix.of fun i j ↦ if i ≤ k ∧ j ≤ l then t else 1 := by rfl
@[simp, grind =] theorem stepMatrix_apply (k l : Fin n) (t : ℝ) (i j : Fin n) :
    stepMatrix k l t i j = if i ≤ k ∧ j ≤ l then t else 1 := by rfl

/-- Transposing `stepMatrix k l t` swaps the row and column cutoffs `k` and `l`. -/
@[simp] theorem stepMatrix_transpose (k l : Fin n) (t : ℝ) :
    (stepMatrix k l t)ᵀ = stepMatrix l k t := by ext i j; simp [and_comm]

/-- For `1 ≤ t`, `stepMatrix k l t` is totally nonnegative for all `k, l`. -/
theorem isTotallyNonneg_stepMatrix_of_one_le (k l : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    (stepMatrix k l t).IsTotallyNonneg := by
  intro m rows cols hrows hcols; match m with
  | 0 => simp
  | 1 =>
    rw [Matrix.det_fin_one]; simp only [Matrix.submatrix_apply, stepMatrix_apply]
    split_ifs <;> linarith
  | 2 =>
    have hr10 : rows 1 ≤ k → rows 0 ≤ k := (hrows (show (0 : Fin 2) < 1 by decide)).le.trans
    have hc10 : cols 1 ≤ l → cols 0 ≤ l := (hcols (show (0 : Fin 2) < 1 by decide)).le.trans
    by_cases hr1 : rows 1 ≤ k
    · have hr0 : rows 0 ≤ k := hr10 hr1
      rw [Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
        (by ext b; simp [hr0, hr1])]
    · by_cases hr0 : rows 0 ≤ k
      · by_cases hc1 : cols 1 ≤ l
        · have hc0 : cols 0 ≤ l := hc10 hc1
          rw [Matrix.det_zero_of_column_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
            (fun a ↦ by simp [hc0, hc1])]
        · by_cases hc0 : cols 0 ≤ l
          · have hdet : ((stepMatrix k l t).submatrix rows cols).det = t * 1 - 1 * 1 := by
              rw [Matrix.det_fin_two]; simp [hr0, hr1, hc0, hc1]
            rw [hdet]; linarith
          · rw [Matrix.det_zero_of_column_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
              (fun a ↦ by simp [hc0, hc1])]
      · rw [Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
          (by ext b; simp [hr0, hr1])]
  | m + 3 =>
    let a₀ : Fin (m + 3) := ⟨0, by omega⟩; let a₁ : Fin (m + 3) := ⟨1, by omega⟩
    let a₂ : Fin (m + 3) := ⟨2, by omega⟩
    by_cases h1 : rows a₁ ≤ k
    · have h0 : rows a₀ ≤ k := (hrows (by simp [a₀, a₁])).le.trans h1
      rw [Matrix.det_zero_of_row_eq (i := a₀) (j := a₁) (by simp [a₀, a₁])
        (by ext b; simp [h0, h1])]
    · have h2 : ¬ rows a₂ ≤ k := fun h2le ↦
        h1 ((hrows (Fin.mk_lt_mk.mpr (by omega))).le.trans h2le)
      rw [Matrix.det_zero_of_row_eq (i := a₁) (j := a₂) (by simp [a₁, a₂])
        (by ext b; simp [h1, h2])]

/-- When `k` is the top row index (`∀ i, i ≤ k`) and `0 ≤ t`, `stepMatrix k l t` is totally
nonnegative. -/
theorem isTotallyNonneg_stepMatrix_of_row_top {k : Fin n} (hk : ∀ i : Fin n, i ≤ k)
    (l : Fin n) {t : ℝ} (ht : 0 ≤ t) : (stepMatrix k l t).IsTotallyNonneg := by
  intro m rows cols _ _; match m with
  | 0 => simp
  | 1 =>
    rw [Matrix.det_fin_one]; simp only [Matrix.submatrix_apply, stepMatrix_apply]
    split_ifs <;> linarith
  | m + 2 =>
    let a₀ : Fin (m + 2) := ⟨0, by omega⟩; let a₁ : Fin (m + 2) := ⟨1, by omega⟩
    rw [Matrix.det_zero_of_row_eq (i := a₀) (j := a₁) (by simp [a₀, a₁])
      (by ext b; simp [hk (rows a₀), hk (rows a₁)])]

/-- When `l` is the top column index (`∀ j, j ≤ l`) and `0 ≤ t`, `stepMatrix k l t` is totally
nonnegative. -/
theorem isTotallyNonneg_stepMatrix_of_col_top (k : Fin n) {l : Fin n}
    (hl : ∀ j : Fin n, j ≤ l) {t : ℝ} (ht : 0 ≤ t) : (stepMatrix k l t).IsTotallyNonneg := by
  rw [← Matrix.isTotallyNonneg_transpose_iff, stepMatrix_transpose]
  exact isTotallyNonneg_stepMatrix_of_row_top hl k ht
end StepMatrices

/-- Evaluating `expMonomial R C` at `stepMatrix k l t` produces `t ^ prefixSum C k l`. -/
theorem evalMatrix_expMonomial_stepMatrix {R : Type*} [CommSemiring R] [Algebra R ℝ] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) (k l : Fin n) (t : ℝ) :
    evalMatrix (stepMatrix k l t) (expMonomial R C) = t ^ prefixSum C k l := by
  rw [evalMatrix_expMonomial, prefixSum_apply]
  have hpow (i j : Fin n) : (stepMatrix k l t i j) ^ C i j =
      if i ≤ k ∧ j ≤ l then t ^ C i j else 1 := by rw [stepMatrix_apply]; split_ifs <;> simp
  simp only [hpow]
  have hinner (i : Fin n) :
      (∏ j : Fin n, if i ≤ k ∧ j ≤ l then t ^ C i j else 1) =
        if i ≤ k then t ^ (∑ j ∈ Finset.Iic l, C i j) else 1 := by
    by_cases hi : i ≤ k
    · simp only [hi, true_and, ↓reduceIte, ← Finset.prod_filter]
      have hIic : (Finset.univ.filter fun j : Fin n ↦ j ≤ l) = Finset.Iic l := by ext j; simp
      rw [hIic, Finset.prod_pow_eq_pow_sum]
    · simp [hi]
  simp only [hinner, ← Finset.prod_filter]
  have hIic : (Finset.univ.filter fun i : Fin n ↦ i ≤ k) = Finset.Iic k := by ext i; simp
  rw [hIic, Finset.prod_pow_eq_pow_sum]

end Papers.arxiv_2406_00963
