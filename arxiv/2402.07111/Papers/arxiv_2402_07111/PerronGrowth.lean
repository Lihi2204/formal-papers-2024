module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_07111.BranchingMatrix
public import Papers.arxiv_2402_07111.BinomialCoupling
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive

/-!
# Block Decomposition and Perron–Frobenius Growth Rate in the `(m, α)`-Model

This module establishes the decomposable block structure of the `(m, α)`-case mean offspring
matrix `\mathbb{M}`, primitivity of its upper-left block `\mathbb{\hat M}`, the upper bound
`r < 2` on the Perron–Frobenius growth rate, extension of left and right Perron eigenvectors
to `\mathbb{M}` with rank-one power convergence `(r⁻¹ ^ t) • \mathbb{M}^t → u ⬝ vᵀ`, and
monotonicity of `r(m, α)` in the inflow `m` and division rate `α`.

## Main declarations

* `Papers.arxiv_2402_07111.splitFinEquiv`,
  `Papers.arxiv_2402_07111.hatMeanMatrixMA`, and
  `Papers.arxiv_2402_07111.starMeanMatrixMA`: block decomposition `Fin (n - m) ⊕ Fin m ≃ Fin n`
  and submatrices `\mathbb{\hat M}`, `\mathbb{M}^*`.
* `Papers.arxiv_2402_07111.meanMatrixMA_submatrix_eq_fromBlocks`,
  `Papers.arxiv_2402_07111.meanMatrixMA_pow_submatrix_eq_fromBlocks`,
  `Papers.arxiv_2402_07111.meanMatrixMA_pow_apply_lt_lt`,
  `Papers.arxiv_2402_07111.meanMatrixMA_pow_apply_lt_ge`, and
  `Papers.arxiv_2402_07111.meanMatrixMA_pow_apply_ge`: block-matrix power identities.
* `Papers.arxiv_2402_07111.hatMeanMatrixMA_isIrreducible`,
  `Papers.arxiv_2402_07111.hatMeanMatrixMA_isPrimitive`,
  `Papers.arxiv_2402_07111.perronRateMA`,
  `Papers.arxiv_2402_07111.perronRateMA_pos`,
  `Papers.arxiv_2402_07111.perronRateMA_symm_prob`, and
  `Papers.arxiv_2402_07111.perronRateMA_lt_two`: primitivity of `\mathbb{\hat M}` and properties
  of the Perron growth rate `r(m, α)`.
* `Papers.arxiv_2402_07111.prop_linn_exists`,
  `Papers.arxiv_2402_07111.prop_linn`, and
  `Papers.arxiv_2402_07111.example_hatMeanMatrixMA_not_pos`: eigenvector extension and
  asymptotic projection (Proposition `\ref{linn}`), plus the `(100, 15, 1/2, 2)` zero-entry
  witness.
* `Papers.arxiv_2402_07111.perronRateMA_antitone_inflow`,
  `Papers.arxiv_2402_07111.perronRateMA_mono_alpha`, and
  `Papers.arxiv_2402_07111.prop_cou`: monotonicity of `r(m, α)` in `m` and `α`
  (Proposition `\ref{cou}`).

## Source correspondence

Formalizes `\label{tuv}`, Proposition `\ref{linn}`, and Proposition `\ref{cou}` of
`arXiv:2402.07111`.

## Formalization Notes

* In the proof of Proposition `\ref{linn}` (lines 561–563 of `arXiv:2402.07111v1`), the paper
  states that all entries of `\mathbb{\hat M}` are positive. Since `M_{ij} = 0` for `j > i + m`,
  `\mathbb{\hat M}` has zero entries whenever `2m + 1 < n` (for example at `(n, m, p, α) = (100,
  15, 1/2, 2)`, witnessed by `example_hatMeanMatrixMA_not_pos`). Nevertheless `\mathbb{\hat M}` is
  primitive (`hatMeanMatrixMA_isPrimitive`), so the conclusions of Proposition `\ref{linn}` hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology unitInterval

namespace Papers.arxiv_2402_07111
/-! ### Block Decomposition and Proposition `\ref{linn}` -/

section BlockDecompositionAndLinn

/-- Equivalence `Fin (n - m) ⊕ Fin m ≃ Fin n` when `m ≤ n`, splitting `Fin n` into the
non-absorbing rows `{0, ..., n - m - 1}` and the absorbing rows `{n - m, ..., n - 1}`. -/
def splitFinEquiv (n m : ℕ) (hmn : m ≤ n) : Fin (n - m) ⊕ Fin m ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))

lemma splitFinEquiv_def (n m : ℕ) (hmn : m ≤ n) :
    splitFinEquiv n m hmn = finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn)) :=
  rfl

@[simp, grind =]
lemma splitFinEquiv_inl (n m : ℕ) (hmn : m ≤ n) (i : Fin (n - m)) :
    splitFinEquiv n m hmn (.inl i) = Fin.castLE (Nat.sub_le n m) i := by
  ext; simp [splitFinEquiv_def]

@[simp, grind =]
lemma splitFinEquiv_inr (n m : ℕ) (hmn : m ≤ n) (j : Fin m) :
    splitFinEquiv n m hmn (.inr j) = ⟨n - m + j.1, by omega⟩ := by
  ext; simp [splitFinEquiv_def]

lemma splitFinEquiv_symm_of_lt {n m : ℕ} (hmn : m ≤ n) {k : Fin n} (hk : k.1 < n - m) :
    (splitFinEquiv n m hmn).symm k = .inl ⟨k.1, hk⟩ := by
  apply (splitFinEquiv n m hmn).injective; simp

lemma splitFinEquiv_symm_of_ge {n m : ℕ} (hmn : m ≤ n) {k : Fin n} (hk : n - m ≤ k.1) :
    (splitFinEquiv n m hmn).symm k = .inr ⟨k.1 - (n - m), by omega⟩ := by
  apply (splitFinEquiv n m hmn).injective
  simp [Fin.ext_iff]; omega

/-- Upper-left square block `\mathbb{\hat M}` of size `(n - m) × (n - m)` in the `(m, α)`-case. -/
noncomputable def hatMeanMatrixMA (n m : ℕ) (p : I) (α : ℝ) :
    Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  fun i j ↦ meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) (Fin.castLE (Nat.sub_le n m) j)

lemma hatMeanMatrixMA_def (n m : ℕ) (p : I) (α : ℝ) :
    hatMeanMatrixMA n m p α =
      fun i j ↦ meanMatrixMA n m p α
        (Fin.castLE (Nat.sub_le n m) i) (Fin.castLE (Nat.sub_le n m) j) :=
  rfl

@[simp, grind =]
lemma hatMeanMatrixMA_apply (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n - m)) :
    hatMeanMatrixMA n m p α i j =
      meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) (Fin.castLE (Nat.sub_le n m) j) :=
  rfl

/-- Every entry of `hatMeanMatrixMA n m p α` is nonnegative. -/
theorem hatMeanMatrixMA_nonneg (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n - m)) :
    0 ≤ hatMeanMatrixMA n m p α i j :=
  meanMatrixMA_nonneg n m p α _ _

/-- Symmetry of `hatMeanMatrixMA` in `p` around `p = 1/2`. -/
theorem hatMeanMatrixMA_symm_prob (n m : ℕ) (p : I) (α : ℝ) :
    hatMeanMatrixMA n m (unitInterval.symm p) α = hatMeanMatrixMA n m p α := by
  ext i j
  rw [hatMeanMatrixMA_apply, hatMeanMatrixMA_apply, meanMatrixMA_symm_prob]

/-- Upper-right rectangular block `\mathbb{M}^*` of size `(n - m) × m` in the `(m, α)`-case. -/
noncomputable def starMeanMatrixMA (n m : ℕ) (p : I) (α : ℝ) :
    Matrix (Fin (n - m)) (Fin m) ℝ :=
  fun i j ↦ if h : n - m + j.1 < n then
    meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) ⟨n - m + j.1, h⟩
  else 0

lemma starMeanMatrixMA_def (n m : ℕ) (p : I) (α : ℝ) :
    starMeanMatrixMA n m p α =
      fun i j ↦ if h : n - m + j.1 < n then
        meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) ⟨n - m + j.1, h⟩
      else 0 :=
  rfl

lemma starMeanMatrixMA_apply (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n - m)) (j : Fin m) :
    starMeanMatrixMA n m p α i j =
      if h : n - m + j.1 < n then
        meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) ⟨n - m + j.1, h⟩
      else 0 :=
  rfl

lemma starMeanMatrixMA_apply_of_le (n m : ℕ) (p : I) (α : ℝ) (hmn : m ≤ n)
    (i : Fin (n - m)) (j : Fin m) :
    starMeanMatrixMA n m p α i j =
      meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) ⟨n - m + j.1, by omega⟩ :=
  dite_eq_left (by omega)

/-- Every entry of `starMeanMatrixMA n m p α` is nonnegative. -/
theorem starMeanMatrixMA_nonneg (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n - m)) (j : Fin m) :
    0 ≤ starMeanMatrixMA n m p α i j := by
  rw [starMeanMatrixMA_apply]
  split_ifs
  · exact meanMatrixMA_nonneg n m p α _ _
  · exact le_rfl

/-- Block-matrix decomposition `\mathbb{M} = [[ \mathbb{\hat M}, \mathbb{M}^* ], [ 0, 0 ]]` in
the `(m, α)`-case for `0 ≤ α` and `m ≤ n`. -/
theorem meanMatrixMA_submatrix_eq_fromBlocks (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α)
    (hmn : m ≤ n) :
    (meanMatrixMA n m p α).submatrix (splitFinEquiv n m hmn) (splitFinEquiv n m hmn) =
      Matrix.fromBlocks (hatMeanMatrixMA n m p α) (starMeanMatrixMA n m p α) 0 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [hatMeanMatrixMA_apply]
  · simp [starMeanMatrixMA_apply_of_le n m p α hmn]
  · simp only [Matrix.submatrix_apply, splitFinEquiv_inr, splitFinEquiv_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact meanMatrixMA_of_ge p hα (by simp)
  · simp only [Matrix.submatrix_apply, splitFinEquiv_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    exact meanMatrixMA_of_ge p hα (by simp)

private lemma fromBlocks_upper_pow {α₁ α₂ R : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq α₁]
    [DecidableEq α₂] [Semiring R] (A : Matrix α₁ α₁ R) (B : Matrix α₁ α₂ R)
    {t : ℕ} (ht : 1 ≤ t) :
    (Matrix.fromBlocks A B (0 : Matrix α₂ α₁ R) (0 : Matrix α₂ α₂ R)) ^ t =
      Matrix.fromBlocks (A ^ t) (A ^ (t - 1) * B) 0 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ]

private lemma submatrix_equiv_pow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Semiring R] (M : Matrix β β R) (e : α ≃ β) (t : ℕ) :
    (M.submatrix e e) ^ t = (M ^ t).submatrix e e := by
  induction t with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.apply_eq_iff_eq]
  | succ t ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e fun k ↦ (M ^ t) (e i) k * M k (e j)

/-- Exact block-power formula for `\mathbb{M}^t` (`t ≥ 1`) in the `(m, α)`-case: top-left block
`\mathbb{\hat M}^t`, top-right block `\mathbb{\hat M}^{t - 1} \mathbb{M}^*`, and zero bottom
rows. -/
theorem meanMatrixMA_pow_submatrix_eq_fromBlocks (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α)
    (hmn : m ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    (meanMatrixMA n m p α ^ t).submatrix (splitFinEquiv n m hmn) (splitFinEquiv n m hmn) =
      Matrix.fromBlocks (hatMeanMatrixMA n m p α ^ t)
        (hatMeanMatrixMA n m p α ^ (t - 1) * starMeanMatrixMA n m p α) 0 0 := by
  rw [← submatrix_equiv_pow, meanMatrixMA_submatrix_eq_fromBlocks n m p hα hmn,
    fromBlocks_upper_pow _ _ ht]

/-- Entry `(i, j)` of `(meanMatrixMA n m p α) ^ t` for `i, j < n - m` and `t ≥ 1`. -/
theorem meanMatrixMA_pow_apply_lt_lt (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) (hmn : m ≤ n)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin n} (hi : i.1 < n - m) (hj : j.1 < n - m) :
    (meanMatrixMA n m p α ^ t) i j =
      (hatMeanMatrixMA n m p α ^ t) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  have h := congrFun (congrFun (meanMatrixMA_pow_submatrix_eq_fromBlocks n m p hα hmn ht)
    (.inl ⟨i.1, hi⟩)) (.inl ⟨j.1, hj⟩)
  simpa using h

/-- Entry `(i, j)` of `(meanMatrixMA n m p α) ^ t` for `i < n - m ≤ j` and `t ≥ 1`. -/
theorem meanMatrixMA_pow_apply_lt_ge (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) (hmn : m ≤ n)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin n} (hi : i.1 < n - m) (hj : n - m ≤ j.1) :
    (meanMatrixMA n m p α ^ t) i j =
      (hatMeanMatrixMA n m p α ^ (t - 1) * starMeanMatrixMA n m p α)
        ⟨i.1, hi⟩ ⟨j.1 - (n - m), by omega⟩ := by
  have h := congrFun (congrFun (meanMatrixMA_pow_submatrix_eq_fromBlocks n m p hα hmn ht)
    (.inl ⟨i.1, hi⟩)) (.inr ⟨j.1 - (n - m), by omega⟩)
  have hjj : (⟨n - m + (j.1 - (n - m)), by omega⟩ : Fin n) = j := by ext; simp only; omega
  simpa [hjj] using h

/-- For `n - m ≤ i` and `t ≥ 1`, row `i` of `(meanMatrixMA n m p α) ^ t` is identically `0`. -/
theorem meanMatrixMA_pow_apply_ge (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) (hmn : m ≤ n)
    {t : ℕ} (ht : 1 ≤ t) {i j : Fin n} (hi : n - m ≤ i.1) :
    (meanMatrixMA n m p α ^ t) i j = 0 := by
  have hii : (⟨n - m + (i.1 - (n - m)), by omega⟩ : Fin n) = i := by ext; simp only; omega
  by_cases hj : j.1 < n - m
  · have h := congrFun (congrFun (meanMatrixMA_pow_submatrix_eq_fromBlocks n m p hα hmn ht)
      (.inr ⟨i.1 - (n - m), by omega⟩)) (.inl ⟨j.1, hj⟩)
    simpa [hii] using h
  · have hj' : n - m ≤ j.1 := not_lt.mp hj
    have h := congrFun (congrFun (meanMatrixMA_pow_submatrix_eq_fromBlocks n m p hα hmn ht)
      (.inr ⟨i.1 - (n - m), by omega⟩)) (.inr ⟨j.1 - (n - m), by omega⟩)
    have hjj : (⟨n - m + (j.1 - (n - m)), by omega⟩ : Fin n) = j := by ext; simp only; omega
    simpa [hii, hjj] using h

private lemma meanMatrixMA_pos_of_lt_of_le {n m : ℕ} {p : I} (hm : 0 < m)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α)
    {i j : Fin n} (hi : i.1 < n - m) (hji : j.1 ≤ i.1 + m) :
    0 < meanMatrixMA n m p α i j := by
  have him_lt : i.1 + m < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_nn : 0 ≤ ((i.1 + m : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hdiv_lt : ((i.1 + m : ℕ) : ℝ) / (n : ℝ) < 1 :=
    (div_lt_one hn_pos).mpr (by exact_mod_cast him_lt)
  have hb_pos : 0 < 1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one hdiv_nn hdiv_lt hα)
  have hq_nn : 0 ≤ if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0 := by
    split_ifs
    · exact Real.rpow_nonneg hdiv_nn α
    · exact le_rfl
  have hbw_pos : 0 < binomWeight (i.1 + m) j.1 (p : ℝ) := binomWeight_pos hji hp₀ hp₁
  have hbw_symm_nn : 0 ≤ binomWeight (i.1 + m) j.1 (1 - (p : ℝ)) :=
    binomWeight_nonneg (sub_nonneg.mpr hp₁.le) (by linarith)
  rw [meanMatrixMA_of_lt p hα.le hi]
  exact add_pos_of_nonneg_of_pos hq_nn
    (mul_pos hb_pos (add_pos_of_pos_of_nonneg hbw_pos hbw_symm_nn))

/-- For `0 < m`, `0 < p < 1`, and `0 < α`, every entry `(i, j)` of `\mathbb{\hat M}` with
`j ≤ i + m` is strictly positive. -/
theorem hatMeanMatrixMA_pos_of_le {n m : ℕ} {p : I} (hm : 0 < m)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α)
    {i j : Fin (n - m)} (hji : j.1 ≤ i.1 + m) :
    0 < hatMeanMatrixMA n m p α i j := by
  rw [hatMeanMatrixMA_apply]
  exact meanMatrixMA_pos_of_lt_of_le hm hp₀ hp₁ hα i.2 hji

/-- For `0 < m < n`, `0 < p < 1`, and `0 < α`, the upper-left block `\mathbb{\hat M}` is
irreducible. -/
theorem hatMeanMatrixMA_isIrreducible {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    (hatMeanMatrixMA n m p α).IsIrreducible := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  rw [Matrix.isIrreducible_iff_forall_hasAccess (hatMeanMatrixMA_nonneg n m p α)]
  have hstep : ∀ d : ℕ, ∀ i j : Fin (n - m), j.1 - i.1 ≤ d →
      Matrix.HasAccess (hatMeanMatrixMA n m p α) i j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd
      by_cases hji : j.1 ≤ i.1 + m
      · exact Matrix.hasAccess_of_pos (hatMeanMatrixMA_pos_of_le hm hp₀ hp₁ hα hji)
      · have hij : i.1 + m < j.1 := not_le.mp hji
        let i' : Fin (n - m) := ⟨i.1 + m, by omega⟩
        have h1 : Matrix.HasAccess (hatMeanMatrixMA n m p α) i i' :=
          Matrix.hasAccess_of_pos (hatMeanMatrixMA_pos_of_le hm hp₀ hp₁ hα (le_rfl))
        have hd' : j.1 - i'.1 < d := by simp only [i']; omega
        have h2 : Matrix.HasAccess (hatMeanMatrixMA n m p α) i' j :=
          ih (j.1 - i'.1) hd' i' j le_rfl
        exact h1.trans (hatMeanMatrixMA_nonneg n m p α) h2
  intro i j
  exact hstep (j.1 - i.1) i j le_rfl

/-- For `0 < m < n`, `0 < p < 1`, and `0 < α`, the upper-left block `\mathbb{\hat M}` is
primitive (`Matrix.IsPrimitive`), even when `2m + 1 < n` creates zero entries above the `m`-th
superdiagonal. -/
theorem hatMeanMatrixMA_isPrimitive {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    (hatMeanMatrixMA n m p α).IsPrimitive := by
  have hirr := hatMeanMatrixMA_isIrreducible hm hmn hp₀ hp₁ hα
  let i₀ : Fin (n - m) := ⟨0, Nat.sub_pos_of_lt hmn⟩
  exact Matrix.isPrimitive_of_isIrreducible_of_pos_diag hirr
    ⟨i₀, hatMeanMatrixMA_pos_of_le hm hp₀ hp₁ hα (Nat.le_add_right 0 m)⟩

/-- Perron–Frobenius growth rate `r = \mathrm{perronRoot}(\mathbb{\hat M})` in the `(m, α)`-case. -/
noncomputable def perronRateMA (n m : ℕ) (p : I) (α : ℝ) : ℝ :=
  Matrix.perronRoot (hatMeanMatrixMA n m p α)

lemma perronRateMA_def (n m : ℕ) (p : I) (α : ℝ) :
    perronRateMA n m p α = Matrix.perronRoot (hatMeanMatrixMA n m p α) :=
  rfl

/-- `perronRateMA n m p α` is always nonnegative. -/
theorem perronRateMA_nonneg (n m : ℕ) (p : I) (α : ℝ) :
    0 ≤ perronRateMA n m p α :=
  Matrix.perronRoot_nonneg _

/-- For `0 < m < n`, `0 < p < 1`, and `0 < α`, the Perron growth rate `r` is strictly positive. -/
theorem perronRateMA_pos {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    0 < perronRateMA n m p α := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  exact Matrix.perronRoot_pos_of_isIrreducible (hatMeanMatrixMA_isIrreducible hm hmn hp₀ hp₁ hα)

/-- Symmetry of the Perron growth rate in `p` around `p = 1/2`. -/
theorem perronRateMA_symm_prob (n m : ℕ) (p : I) (α : ℝ) :
    perronRateMA n m (unitInterval.symm p) α = perronRateMA n m p α := by
  rw [perronRateMA_def, perronRateMA_def, hatMeanMatrixMA_symm_prob]

/-- Upper bound `r < 2` on the Perron growth rate for `0 < m < n` and `0 ≤ α`, reflecting that
each cell produces at most two offspring. -/
theorem perronRateMA_lt_two {n m : ℕ} (p : I) (hm : 0 < m) (hmn : m < n) {α : ℝ} (hα : 0 ≤ α) :
    perronRateMA n m p α < 2 := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  rw [perronRateMA_def]
  have hrow : ∀ i : Fin (n - m), ∑ j : Fin (n - m), (hatMeanMatrixMA n m p α ^ 1) i j < 2 := by
    intro i
    rw [pow_one]
    have him_lt : i.1 + m < n := by omega
    have him_pos : 0 < i.1 + m := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hm hmn)
    have hrpow_pos : 0 < (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr him_pos) hn_pos) α
    have hsum_le :
        ∑ j : Fin (n - m), hatMeanMatrixMA n m p α i j ≤
          ∑ j : Fin n, meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := by
      have hsub :
          ∑ j : Fin (n - m), hatMeanMatrixMA n m p α i j =
            ∑ j ∈ Finset.univ.map ⟨Fin.castLE (Nat.sub_le n m),
              Fin.castLE_injective (Nat.sub_le n m)⟩,
              meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := by
        rw [Finset.sum_map]; rfl
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
        meanMatrixMA_nonneg n m p α _ j
    have hfull_eq :
        ∑ j : Fin n, meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j =
          2 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α := by
      have hi_lt : (Fin.castLE (Nat.sub_le n m) i).1 < n - m := i.2
      simp_rw [meanMatrixMA_of_lt p hα hi_lt, Fin.val_castLE]
      rw [Finset.sum_add_distrib]
      have hfirst :
          ∑ j : Fin n, (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) =
            (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α := by
        rw [Finset.sum_eq_single ⟨i.1 + m, him_lt⟩]
        · simp
        · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hbw_sum (r : ℝ) :
          ∑ j : Fin n, binomWeight (i.1 + m) j.1 r = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ binomWeight (i.1 + m) k r)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt him_lt))]
        · exact sum_binomWeight (i.1 + m) r
        · intro j _ hj
          have hgt : i.1 + m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
          exact binomWeight_of_gt hgt r
      have hsecond :
          ∑ j : Fin n, (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
            (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) =
            (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) * 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hbw_sum, hbw_sum]
        norm_num
      rw [hfirst, hsecond]
      ring
    linarith
  simpa using Matrix.perronRoot_lt_of_pow_rowSum_lt (hatMeanMatrixMA_nonneg n m p α)
    Nat.one_pos hrow

private noncomputable def extendRightEigen (n m : ℕ) (u_hat : Fin (n - m) → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.1 < n - m then u_hat ⟨i.1, h⟩ else 0

private noncomputable def extendLeftEigen (n m : ℕ) (p : I) (α r : ℝ)
    (v_hat : Fin (n - m) → ℝ) : Fin n → ℝ :=
  fun j ↦ if h : j.1 < n - m then v_hat ⟨j.1, h⟩ else
    r⁻¹ * (v_hat ᵥ* starMeanMatrixMA n m p α) ⟨j.1 - (n - m), by omega⟩

private lemma extend_eigen_relations {n m : ℕ} {p : I} {α r : ℝ} (hα : 0 ≤ α)
    (hmn : m < n) (hr : 0 < r) {u_hat v_hat : Fin (n - m) → ℝ}
    (hAu : hatMeanMatrixMA n m p α *ᵥ u_hat = r • u_hat)
    (hvA : v_hat ᵥ* hatMeanMatrixMA n m p α = r • v_hat) (hvu : v_hat ⬝ᵥ u_hat = 1) :
    let u := extendRightEigen n m u_hat
    let v := extendLeftEigen n m p α r v_hat
    meanMatrixMA n m p α *ᵥ u = r • u ∧
      v ᵥ* meanMatrixMA n m p α = r • v ∧
      v ⬝ᵥ u = 1 := by
  intro u v
  refine ⟨?_, ?_, ?_⟩
  · ext i
    by_cases hi : i.1 < n - m
    · have hsum_split :
          (meanMatrixMA n m p α *ᵥ u) i =
            (hatMeanMatrixMA n m p α *ᵥ u_hat) ⟨i.1, hi⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp (splitFinEquiv n m hmn.le), Fintype.sum_sum_type]
        have hright_zero :
            ∑ j : Fin m, meanMatrixMA n m p α i (splitFinEquiv n m hmn.le (.inr j)) *
              u (splitFinEquiv n m hmn.le (.inr j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [u, extendRightEigen]
        rw [hright_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hi_eq : Fin.castLE (Nat.sub_le n m) ⟨i.1, hi⟩ = i := Fin.ext rfl
        have hj_lt : (Fin.castLE (Nat.sub_le n m) j).1 < n - m := j.2
        simp only [u, extendRightEigen, splitFinEquiv_inl, hatMeanMatrixMA_apply, hi_eq]
        rw [dite_eq_left hj_lt]
        rfl
      rw [hsum_split, hAu]
      simp [u, extendRightEigen, hi]
    · have hge : n - m ≤ i.1 := not_lt.mp hi
      have hzero : (meanMatrixMA n m p α *ᵥ u) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [meanMatrixMA_of_ge p hα hge, zero_mul]
      rw [hzero]
      simp [u, extendRightEigen, hi]
  · ext j
    have hsum_split :
        (v ᵥ* meanMatrixMA n m p α) j =
          ∑ i : Fin (n - m),
            v_hat i * meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j := by
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp (splitFinEquiv n m hmn.le), Fintype.sum_sum_type]
      have hbot_zero :
          ∑ i : Fin m, v (splitFinEquiv n m hmn.le (.inr i)) *
            meanMatrixMA n m p α (splitFinEquiv n m hmn.le (.inr i)) j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [meanMatrixMA_of_ge p hα (by simp), mul_zero]
      rw [hbot_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, extendLeftEigen]
    rw [hsum_split]
    by_cases hj : j.1 < n - m
    · have heq :
          (∑ i : Fin (n - m),
            v_hat i * meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j) =
          (v_hat ᵥ* hatMeanMatrixMA n m p α) ⟨j.1, hj⟩ := by
        simp only [Matrix.vecMul, dotProduct, hatMeanMatrixMA_apply]
        rfl
      rw [heq, hvA]
      simp [v, extendLeftEigen, hj]
    · have hge : n - m ≤ j.1 := not_lt.mp hj
      have hj' : j.1 - (n - m) < m := by omega
      have hjj : (⟨n - m + (j.1 - (n - m)), by omega⟩ : Fin n) = j := by ext; simp only; omega
      have heq :
          (∑ i : Fin (n - m),
            v_hat i * meanMatrixMA n m p α (Fin.castLE (Nat.sub_le n m) i) j) =
          (v_hat ᵥ* starMeanMatrixMA n m p α) ⟨j.1 - (n - m), hj'⟩ := by
        simp only [Matrix.vecMul, dotProduct, starMeanMatrixMA_apply_of_le n m p α hmn.le, hjj]
      rw [heq]
      simp [v, extendLeftEigen, hj, mul_inv_cancel_left₀ hr.ne']
  · simp only [dotProduct]
    rw [← Equiv.sum_comp (splitFinEquiv n m hmn.le), Fintype.sum_sum_type]
    have hbot_zero :
        ∑ i : Fin m, v (splitFinEquiv n m hmn.le (.inr i)) *
          u (splitFinEquiv n m hmn.le (.inr i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [u, extendRightEigen]
    rw [hbot_zero, add_zero]
    calc
      ∑ i : Fin (n - m),
          v (splitFinEquiv n m hmn.le (.inl i)) * u (splitFinEquiv n m hmn.le (.inl i))
        = ∑ i : Fin (n - m), v_hat i * u_hat i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [v, u, extendLeftEigen, extendRightEigen]
      _ = v_hat ⬝ᵥ u_hat := rfl
      _ = 1 := hvu

private lemma tendsto_meanMatrixMA_of_hat {n m : ℕ} {p : I} {α r : ℝ} (hα : 0 ≤ α) (hmn : m ≤ n)
    {u_hat v_hat : Fin (n - m) → ℝ}
    (hlim : Tendsto (fun t : ℕ ↦ (r⁻¹ ^ t) • hatMeanMatrixMA n m p α ^ t) atTop
      (𝓝 (Matrix.vecMulVec u_hat v_hat))) :
    Tendsto (fun t : ℕ ↦ (r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) atTop
      (𝓝 (Matrix.vecMulVec (extendRightEigen n m u_hat) (extendLeftEigen n m p α r v_hat))) := by
  let u := extendRightEigen n m u_hat
  let v := extendLeftEigen n m p α r v_hat
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hentry (a b : Fin (n - m)) :
      Tendsto (fun t : ℕ ↦ r⁻¹ ^ t * (hatMeanMatrixMA n m p α ^ t) a b) atTop
        (𝓝 (u_hat a * v_hat b)) := by
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim a) b
    simpa [Matrix.vecMulVec_apply, smul_eq_mul] using h
  by_cases hi : i.1 < n - m
  · by_cases hj : j.1 < n - m
    · have hev :
          ∀ᶠ t : ℕ in atTop,
            ((r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) i j =
              r⁻¹ ^ t * (hatMeanMatrixMA n m p α ^ t) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        filter_upwards [eventually_ge_atTop 1] with t ht
        simp [meanMatrixMA_pow_apply_lt_lt n m p hα hmn ht hi hj]
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      simpa only [u, v, Matrix.vecMulVec_apply, extendRightEigen, extendLeftEigen, hi, hj,
        dite_true] using hentry ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hj_ge : n - m ≤ j.1 := not_lt.mp hj
      let j' : Fin m := ⟨j.1 - (n - m), by omega⟩
      have hev :
          ∀ᶠ t : ℕ in atTop,
            ((r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) i j =
              r⁻¹ * ∑ k : Fin (n - m),
                (r⁻¹ ^ (t - 1) * (hatMeanMatrixMA n m p α ^ (t - 1)) ⟨i.1, hi⟩ k) *
                  starMeanMatrixMA n m p α k j' := by
        filter_upwards [eventually_ge_atTop 1] with t ht
        simp only [Matrix.smul_apply, smul_eq_mul,
          meanMatrixMA_pow_apply_lt_ge n m p hα hmn ht hi hj_ge, Matrix.mul_apply]
        have hpow : r⁻¹ ^ t = r⁻¹ * r⁻¹ ^ (t - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
          simp [pow_succ']
        rw [hpow, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum_lim :
          Tendsto (fun t : ℕ ↦
            r⁻¹ * ∑ k : Fin (n - m),
              (r⁻¹ ^ (t - 1) * (hatMeanMatrixMA n m p α ^ (t - 1)) ⟨i.1, hi⟩ k) *
                starMeanMatrixMA n m p α k j') atTop
            (𝓝 (r⁻¹ * ∑ k : Fin (n - m),
              (u_hat ⟨i.1, hi⟩ * v_hat k) * starMeanMatrixMA n m p α k j')) := by
        refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ ↦ ?_)
        exact ((hentry ⟨i.1, hi⟩ k).comp (tendsto_sub_atTop_nat 1)).mul tendsto_const_nhds
      have htarget :
          r⁻¹ * ∑ k : Fin (n - m),
              (u_hat ⟨i.1, hi⟩ * v_hat k) * starMeanMatrixMA n m p α k j' =
            Matrix.vecMulVec u v i j := by
        simp only [Matrix.vecMulVec_apply, u, v, extendRightEigen, extendLeftEigen, hi, hj,
          dite_true, dite_false, Matrix.vecMul, dotProduct, j']
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [htarget] at hsum_lim
      exact Tendsto.congr' (EventuallyEq.symm hev) hsum_lim
  · have hi_ge : n - m ≤ i.1 := not_lt.mp hi
    have hev : ∀ᶠ t : ℕ in atTop, ((r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) i j = 0 := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      simp [meanMatrixMA_pow_apply_ge n m p hα hmn ht hi_ge]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simp [Matrix.vecMulVec_apply, extendRightEigen, hi]

/-- Existence and full Perron–Frobenius projection form of Proposition `\ref{linn}` for `0 < m < n`,
`0 < p < 1`, and `0 < α`: produces strictly positive eigenvectors `u_hat, v_hat` of `\hat M` and
extended eigenvectors `u, v` of `M` (`v` strictly positive on all of `Fin n`) satisfying
`v ⬝ᵥ u = 1` and `(r⁻¹ ^ t) • M ^ t → vecMulVec u v`. -/
theorem prop_linn_exists {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    let r := perronRateMA n m p α
    ∃ u_hat v_hat : Fin (n - m) → ℝ, ∃ u v : Fin n → ℝ,
      0 < r ∧ (∀ i, 0 < u_hat i) ∧ (∀ i, 0 < v_hat i) ∧
      v_hat ⬝ᵥ u_hat = 1 ∧
      hatMeanMatrixMA n m p α *ᵥ u_hat = r • u_hat ∧
      v_hat ᵥ* hatMeanMatrixMA n m p α = r • v_hat ∧
      (∀ (i : Fin n) (hi : i.1 < n - m), u i = u_hat ⟨i.1, hi⟩) ∧
      (∀ (i : Fin n), n - m ≤ i.1 → u i = 0) ∧
      (∀ (i : Fin n) (hi : i.1 < n - m), v i = v_hat ⟨i.1, hi⟩) ∧
      (∀ (i : Fin n) (_ : n - m ≤ i.1),
        v i = r⁻¹ * (v_hat ᵥ* starMeanMatrixMA n m p α) ⟨i.1 - (n - m), by omega⟩) ∧
      (∀ j : Fin n, 0 < v j) ∧
      v ⬝ᵥ u = 1 ∧
      meanMatrixMA n m p α *ᵥ u = r • u ∧
      v ᵥ* meanMatrixMA n m p α = r • v ∧
      Tendsto (fun t : ℕ ↦ (r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) atTop
        (𝓝 (Matrix.vecMulVec u v)) := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  have hprim := hatMeanMatrixMA_isPrimitive hm hmn hp₀ hp₁ hα
  obtain ⟨u_hat, v_hat, hr, hu_hat, hv_hat, hvu, hAu, hvA, hlim⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hprim
  rw [← perronRateMA_def] at hr hAu hvA hlim
  let r := perronRateMA n m p α
  let u := extendRightEigen n m u_hat
  let v := extendLeftEigen n m p α r v_hat
  obtain ⟨hMu, hvM, hvu_ext⟩ := extend_eigen_relations hα.le hmn hr hAu hvA hvu
  have hv_pos : ∀ j : Fin n, 0 < v j := by
    intro j
    by_cases hj : j.1 < n - m
    · simpa [v, extendLeftEigen, hj] using hv_hat ⟨j.1, hj⟩
    · simp only [v, extendLeftEigen, hj, dite_false]
      refine mul_pos (inv_pos.mpr hr) ?_
      let i₀ : Fin (n - m) := ⟨n - m - 1, Nat.sub_lt (Nat.sub_pos_of_lt hmn) one_pos⟩
      have hterm_pos :
          0 < v_hat i₀ * starMeanMatrixMA n m p α i₀ ⟨j.1 - (n - m), by omega⟩ := by
        refine mul_pos (hv_hat i₀) ?_
        rw [starMeanMatrixMA_apply_of_le n m p α hmn.le]
        exact meanMatrixMA_pos_of_lt_of_le hm hp₀ hp₁ hα i₀.2 (by simp [i₀]; omega)
      exact Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (hv_hat i).le (starMeanMatrixMA_nonneg n m p α i _))
        ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  refine ⟨u_hat, v_hat, u, v, hr, hu_hat, hv_hat, hvu, hAu, hvA, ?_, ?_, ?_, ?_,
    hv_pos, hvu_ext, hMu, hvM, tendsto_meanMatrixMA_of_hat hα.le hmn.le hlim⟩
  · intro i hi; simp [u, extendRightEigen, hi]
  · intro i hi; simp [u, extendRightEigen, not_lt.mpr hi]
  · intro i hi; simp [v, extendLeftEigen, hi]
  · intro i hi; dsimp only [v, extendLeftEigen]; rw [dite_eq_right (not_lt.mpr hi)]

/-- **Proposition `\ref{linn}`**: for any eigenvectors `u_hat, v_hat : Fin (n - m) → ℝ` of
`\mathbb{\hat M}` satisfying `\mathbb{\hat M} u_hat = r u_hat`, `v_hat \mathbb{\hat M} = r v_hat`,
and `v_hat ⬝ᵥ u_hat = 1` (with `r = perronRateMA n m p α`), extending `u_hat` by `0` and `v_hat`
by `r⁻¹ (v_hat \mathbb{M}^*)` yields eigenvectors `u, v` of `\mathbb{M}` with `v ⬝ᵥ u = 1` and
`(r⁻¹ ^ t) • \mathbb{M}^t → u ⬝ vᵀ`. -/
theorem prop_linn {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α)
    {u_hat v_hat : Fin (n - m) → ℝ}
    (hAu : hatMeanMatrixMA n m p α *ᵥ u_hat = perronRateMA n m p α • u_hat)
    (hvA : v_hat ᵥ* hatMeanMatrixMA n m p α = perronRateMA n m p α • v_hat)
    (hvu : v_hat ⬝ᵥ u_hat = 1) :
    let r := perronRateMA n m p α
    let u : Fin n → ℝ := fun i ↦ if h : i.1 < n - m then u_hat ⟨i.1, h⟩ else 0
    let v : Fin n → ℝ := fun j ↦ if h : j.1 < n - m then v_hat ⟨j.1, h⟩ else
      r⁻¹ * (v_hat ᵥ* starMeanMatrixMA n m p α) ⟨j.1 - (n - m), by omega⟩
    meanMatrixMA n m p α *ᵥ u = r • u ∧
      v ᵥ* meanMatrixMA n m p α = r • v ∧
      v ⬝ᵥ u = 1 ∧
      Tendsto (fun t : ℕ ↦ (r⁻¹ ^ t) • meanMatrixMA n m p α ^ t) atTop
        (𝓝 (Matrix.vecMulVec u v)) := by
  have _ : Nonempty (Fin (n - m)) := ⟨⟨0, Nat.sub_pos_of_lt hmn⟩⟩
  have hirr := hatMeanMatrixMA_isIrreducible hm hmn hp₀ hp₁ hα
  obtain ⟨u₀, v₀, u_ext₀, v_ext₀, hr, hu₀, hv₀, hvu₀, hAu₀, hvA₀,
      hu_lt, hu_ge, hv_lt, hv_ge, _, _, _, _, hlim₀⟩ :=
    prop_linn_exists hm hmn hp₀ hp₁ hα
  obtain ⟨c₁, hc₁⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hu₀ hAu₀ hAu
  have hT_v0 : (hatMeanMatrixMA n m p α)ᵀ *ᵥ v₀ = perronRateMA n m p α • v₀ := by
    rwa [Matrix.mulVec_transpose]
  have hT_v : (hatMeanMatrixMA n m p α)ᵀ *ᵥ v_hat = perronRateMA n m p α • v_hat := by
    rwa [Matrix.mulVec_transpose]
  obtain ⟨c₂, hc₂⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul hv₀ hT_v0 hT_v
  have hc_prod : c₁ * c₂ = 1 := by
    have hdot : v_hat ⬝ᵥ u_hat = (c₂ * c₁) * (v₀ ⬝ᵥ u₀) := by
      rw [hc₁, hc₂, _root_.smul_dotProduct, _root_.dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hvu, hvu₀, mul_one] at hdot
    linarith
  have hu_ext₀_eq : u_ext₀ = extendRightEigen n m u₀ := by
    ext i
    by_cases hi : i.1 < n - m
    · simp [hu_lt i hi, extendRightEigen, hi]
    · simp [hu_ge i (not_lt.mp hi), extendRightEigen, hi]
  have hv_ext₀_eq : v_ext₀ = extendLeftEigen n m p α (perronRateMA n m p α) v₀ := by
    ext j
    by_cases hj : j.1 < n - m
    · simp [hv_lt j hj, extendLeftEigen, hj]
    · have hj_ge := not_lt.mp hj
      rw [hv_ge j hj_ge]
      simp [extendLeftEigen, hj]
  have hvec_eq :
      Matrix.vecMulVec (extendRightEigen n m u_hat)
          (extendLeftEigen n m p α (perronRateMA n m p α) v_hat) =
        Matrix.vecMulVec u_ext₀ v_ext₀ := by
    rw [hu_ext₀_eq, hv_ext₀_eq]
    ext i j
    have hu_el : extendRightEigen n m u_hat i = c₁ * extendRightEigen n m u₀ i := by
      by_cases hi : i.1 < n - m
      · simp [extendRightEigen, hi, hc₁]
      · simp [extendRightEigen, hi]
    have hv_el :
        extendLeftEigen n m p α (perronRateMA n m p α) v_hat j =
          c₂ * extendLeftEigen n m p α (perronRateMA n m p α) v₀ j := by
      by_cases hj : j.1 < n - m
      · simp [extendLeftEigen, hj, hc₂]
      · simp only [extendLeftEigen, hj, dite_false, hc₂, Matrix.smul_vecMul, Pi.smul_apply,
          smul_eq_mul]
        ring
    simp only [Matrix.vecMulVec_apply, hu_el, hv_el]
    calc
      c₁ * extendRightEigen n m u₀ i * (c₂ * extendLeftEigen n m p α (perronRateMA n m p α) v₀ j)
        = (c₁ * c₂) * (extendRightEigen n m u₀ i *
            extendLeftEigen n m p α (perronRateMA n m p α) v₀ j) := by ring
      _ = extendRightEigen n m u₀ i * extendLeftEigen n m p α (perronRateMA n m p α) v₀ j := by
          rw [hc_prod, one_mul]
  obtain ⟨hMu, hvM, hvu_ext⟩ := extend_eigen_relations hα.le hmn hr hAu hvA hvu
  refine ⟨hMu, hvM, hvu_ext, ?_⟩
  change Tendsto (fun t : ℕ ↦ ((perronRateMA n m p α)⁻¹ ^ t) • meanMatrixMA n m p α ^ t) atTop
    (𝓝 (Matrix.vecMulVec (extendRightEigen n m u_hat)
      (extendLeftEigen n m p α (perronRateMA n m p α) v_hat)))
  rw [hvec_eq]
  exact hlim₀

/-- Concrete intended-domain witness at `(n, m, p, α) = (100, 15, 1/2, 2)`: `\mathbb{\hat M}`
is not entrywise strictly positive (its `(0, 84)` entry is `0` since `84 > 0 + 15`), yet
`\mathbb{\hat M}` is still primitive. -/
theorem example_hatMeanMatrixMA_not_pos :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    hatMeanMatrixMA 100 15 pHalf 2 ⟨0, by decide⟩ ⟨84, by decide⟩ = 0 ∧
      (hatMeanMatrixMA 100 15 pHalf 2).IsPrimitive := by
  intro pHalf
  refine ⟨?_, ?_⟩
  · rw [hatMeanMatrixMA_apply]
    exact meanMatrixMA_of_lt_col pHalf (by norm_num) (by decide)
  · exact hatMeanMatrixMA_isPrimitive (by decide) (by decide) (by norm_num [pHalf])
      (by norm_num [pHalf]) (by norm_num)

end BlockDecompositionAndLinn

/-! ### Monotonicity of `perronRateMA` in `m` and `α` (Proposition `\ref{cou}`) -/

section GrowthRateMonotonicity

private def extendZero (n : ℕ) (f : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then f ⟨j, h⟩ else 0

private lemma extendZero_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    0 ≤ extendZero n f j := by
  rw [extendZero]; split_ifs; exacts [hf _, le_rfl]

private lemma extendZero_antitone {n : ℕ} {f : Fin n → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) {a b : ℕ} (hab : a ≤ b) :
    extendZero n f b ≤ extendZero n f a := by
  rw [extendZero, extendZero]
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    rw [dite_eq_left hb, dite_eq_left ha]
    exact hf_anti (Fin.mk_le_mk.mpr hab)
  · rw [dite_eq_right hb]
    split_ifs
    · exact hf_nn _
    · exact le_rfl

private noncomputable def maStepVal (n : ℕ) (p : I) (α : ℝ) (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  (1 - divProbMA n α k) * extendZero n f k +
    divProbMA n α k * symBinomExpect k (p : ℝ) (extendZero n f)

private lemma mulVec_meanMatrixMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    (f : Fin n → ℝ) {i : Fin n} (hi : i.1 < n - m) :
    (meanMatrixMA n m p α *ᵥ f) i = maStepVal n p α f (i.1 + m) := by
  have him_lt : i.1 + m < n := by omega
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [meanMatrixMA_of_lt p hα hi, add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ j : Fin n, (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) * f j =
        (1 - divProbMA n α (i.1 + m)) * extendZero n f (i.1 + m) := by
    rw [Finset.sum_eq_single ⟨i.1 + m, him_lt⟩]
    · simp [divProbMA_of_le (le_of_lt him_lt), extendZero, him_lt]
    · intro j _ hj; have hne : j.1 ≠ i.1 + m := fun h ↦ hj (Fin.ext h); simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hbw_sum (r : ℝ) :
      ∑ j : Fin n, binomWeight (i.1 + m) j.1 r * f j =
        binomExpect (i.1 + m) r (extendZero n f) := by
    have hcongr :
        ∑ j : Fin n, binomWeight (i.1 + m) j.1 r * f j =
          ∑ j : Fin n, binomWeight (i.1 + m) j.1 r * extendZero n f j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [extendZero, j.2]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ binomWeight (i.1 + m) j r * extendZero n f j),
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt him_lt))]
    · rw [binomExpect_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [binomWeight_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    · intro j _ hj
      have hgt : i.1 + m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      rw [binomWeight_of_gt hgt, zero_mul]
  have h2 :
      ∑ j : Fin n,
        (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
          (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) * f j =
        divProbMA n α (i.1 + m) * symBinomExpect (i.1 + m) (p : ℝ) (extendZero n f) := by
    have hmul :
        ∑ j : Fin n,
          (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
            (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) *
            f j =
          (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
            ((∑ j : Fin n, binomWeight (i.1 + m) j.1 (p : ℝ) * f j) +
             (∑ j : Fin n, binomWeight (i.1 + m) j.1 (1 - (p : ℝ)) * f j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, hbw_sum, hbw_sum, divProbMA_of_le (le_of_lt him_lt), symBinomExpect_def]
  rw [h1, h2, maStepVal]

private lemma mulVec_meanMatrixMA_of_ge {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    (f : Fin n → ℝ) {i : Fin n} (hi : n - m ≤ i.1) :
    (meanMatrixMA n m p α *ᵥ f) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [meanMatrixMA_of_ge p hα hi, zero_mul]

private lemma maStepVal_antitone {n : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α) {f : Fin n → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) {k k' : ℕ} (hkk' : k ≤ k') (hk'n : k' ≤ n) :
    maStepVal n p α f k' ≤ maStepVal n p α f k := by
  rw [maStepVal, maStepVal]
  set b := divProbMA n α k
  set b' := divProbMA n α k'
  have hb'_nn : 0 ≤ b' := divProbMA_nonneg hα k'
  have hb'_le : b' ≤ 1 := divProbMA_le_one n α k'
  have hb'b : b' ≤ b := by
    change divProbMA n α k' ≤ divProbMA n α k
    rw [divProbMA_of_le (hkk'.trans hk'n), divProbMA_of_le hk'n, sub_le_sub_iff_left]
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := by omega
      have hk'0 : k' = 0 := by omega
      subst hk0; subst hk'0; exact le_rfl
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hkk') hn_pos.le) hα
  have hg_le : extendZero n f k' ≤ extendZero n f k :=
    extendZero_antitone hf_nn hf_anti hkk'
  have hsym_le : symBinomExpect k' (p : ℝ) (extendZero n f) ≤
      symBinomExpect k (p : ℝ) (extendZero n f) :=
    symBinomExpect_antitone_trials p.2.1 p.2.2 hkk'
      fun a b hab _ ↦ extendZero_antitone hf_nn hf_anti hab
  have hge_eval : extendZero n f k ≤ symBinomExpect k (p : ℝ) (extendZero n f) :=
    symBinomExpect_ge_eval p.2.1 p.2.2
      (fun j hj ↦ extendZero_antitone hf_nn hf_anti hj) (extendZero_nonneg hf_nn k)
  have h1 : (1 - b') * extendZero n f k' ≤ (1 - b') * extendZero n f k :=
    mul_le_mul_of_nonneg_left hg_le (sub_nonneg.mpr hb'_le)
  have h2 : b' * symBinomExpect k' (p : ℝ) (extendZero n f) ≤
      b' * symBinomExpect k (p : ℝ) (extendZero n f) :=
    mul_le_mul_of_nonneg_left hsym_le hb'_nn
  have h3 : (b - b') * extendZero n f k ≤ (b - b') * symBinomExpect k (p : ℝ) (extendZero n f) :=
    mul_le_mul_of_nonneg_left hge_eval (sub_nonneg.mpr hb'b)
  linarith

private lemma maStepVal_mono_alpha {n : ℕ} (p : I) {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α ≤ α')
    {f : Fin n → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) {k : ℕ} (hkn : k ≤ n) :
    maStepVal n p α f k ≤ maStepVal n p α' f k := by
  rw [maStepVal, maStepVal]
  set b := divProbMA n α k
  set b' := divProbMA n α' k
  have hbb' : b ≤ b' := by
    change divProbMA n α k ≤ divProbMA n α' k
    rw [divProbMA_of_le hkn, divProbMA_of_le hkn, sub_le_sub_iff_left]
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero, div_zero]
      exact Real.rpow_le_rpow_of_exponent_ge' le_rfl zero_le_one hα hαα'
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hdiv_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
      exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hdiv_le hα hαα'
  have hge_eval : extendZero n f k ≤ symBinomExpect k (p : ℝ) (extendZero n f) :=
    symBinomExpect_ge_eval p.2.1 p.2.2
      (fun j hj ↦ extendZero_antitone hf_nn hf_anti hj) (extendZero_nonneg hf_nn k)
  have hdiff : (b' - b) * extendZero n f k ≤
      (b' - b) * symBinomExpect k (p : ℝ) (extendZero n f) :=
    mul_le_mul_of_nonneg_left hge_eval (sub_nonneg.mpr hbb')
  linarith

/-- `meanMatrixMA n m p α *ᵥ f` is entrywise nonnegative whenever `f` is nonnegative. -/
theorem mulVec_meanMatrixMA_nonneg (n m : ℕ) (p : I) (α : ℝ) {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    0 ≤ (meanMatrixMA n m p α *ᵥ f) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (meanMatrixMA_nonneg n m p α i j) (hf j)

/-- `meanMatrixMA n m p α *ᵥ f` is antitone on `Fin n` whenever `0 ≤ α` and `f` is nonnegative and
antitone. -/
theorem mulVec_meanMatrixMA_antitone (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) {f : Fin n → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) :
    Antitone (meanMatrixMA n m p α *ᵥ f) := by
  intro i j hij
  by_cases hj : j.1 < n - m
  · have hi : i.1 < n - m := lt_of_le_of_lt hij hj
    rw [mulVec_meanMatrixMA_of_lt p hα f hi, mulVec_meanMatrixMA_of_lt p hα f hj]
    exact maStepVal_antitone p hα hf_nn hf_anti (Nat.add_le_add_right hij m) (by omega)
  · rw [mulVec_meanMatrixMA_of_ge p hα f (not_lt.mp hj)]
    exact mulVec_meanMatrixMA_nonneg n m p α hf_nn i

/-- One-step inflow monotonicity: on any nonnegative antitone vector `f`,
`meanMatrixMA n (m + 1) p α *ᵥ f ≤ meanMatrixMA n m p α *ᵥ f`. -/
theorem mulVec_meanMatrixMA_succ_le (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) {f : Fin n → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) (i : Fin n) :
    (meanMatrixMA n (m + 1) p α *ᵥ f) i ≤ (meanMatrixMA n m p α *ᵥ f) i := by
  by_cases hi : i.1 < n - (m + 1)
  · have him : i.1 < n - m := by omega
    rw [mulVec_meanMatrixMA_of_lt p hα f hi, mulVec_meanMatrixMA_of_lt p hα f him]
    exact maStepVal_antitone p hα hf_nn hf_anti (by omega) (by omega)
  · rw [mulVec_meanMatrixMA_of_ge p hα f (not_lt.mp hi)]
    exact mulVec_meanMatrixMA_nonneg n m p α hf_nn i

/-- One-step division-rate monotonicity: on any nonnegative antitone vector `f`,
`meanMatrixMA n m p α *ᵥ f ≤ meanMatrixMA n m p α' *ᵥ f` for `0 ≤ α ≤ α'`. -/
theorem mulVec_meanMatrixMA_le_of_alpha_le (n m : ℕ) (p : I) {α α' : ℝ} (hα : 0 ≤ α)
    (hαα' : α ≤ α') {f : Fin n → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) (i : Fin n) :
    (meanMatrixMA n m p α *ᵥ f) i ≤ (meanMatrixMA n m p α' *ᵥ f) i := by
  by_cases hi : i.1 < n - m
  · rw [mulVec_meanMatrixMA_of_lt p hα f hi, mulVec_meanMatrixMA_of_lt p (hα.trans hαα') f hi]
    exact maStepVal_mono_alpha p hα hαα' hf_nn hf_anti (by omega)
  · have hge := not_lt.mp hi
    rw [mulVec_meanMatrixMA_of_ge p hα f hge, mulVec_meanMatrixMA_of_ge p (hα.trans hαα') f hge]

private lemma pow_mulVec_one_le_of_step {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (hM₁_nn : ∀ i j, 0 ≤ M₁ i j) (hM₂_nn : ∀ i j, 0 ≤ M₂ i j)
    (hM₁_anti : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) → Antitone f → Antitone (M₁ *ᵥ f))
    (hstep : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) → Antitone f → ∀ i, (M₁ *ᵥ f) i ≤ (M₂ *ᵥ f) i)
    (t : ℕ) (i : Fin n) :
    ((M₁ ^ t) *ᵥ 1) i ≤ ((M₂ ^ t) *ᵥ 1) i := by
  have hgen :
      ∀ s : ℕ,
        (∀ j : Fin n, 0 ≤ ((M₁ ^ s) *ᵥ (1 : Fin n → ℝ)) j) ∧
        Antitone ((M₁ ^ s) *ᵥ (1 : Fin n → ℝ)) ∧
        ∀ j : Fin n, ((M₁ ^ s) *ᵥ (1 : Fin n → ℝ)) j ≤ ((M₂ ^ s) *ᵥ (1 : Fin n → ℝ)) j := by
    intro s
    induction s with
    | zero => exact ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ le_rfl⟩
    | succ s ih =>
      rcases ih with ⟨hnn, hanti, hle⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM₁_nn j k) (hnn k)
      · rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact hM₁_anti _ hnn hanti
      · intro j
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (hstep _ hnn hanti j).trans (Matrix.mulVec_mono hM₂_nn hle j)
  exact (hgen t).2.2 i

/-- Power-level inflow comparison: for all `t : ℕ` and `i : Fin n`,
`((meanMatrixMA n (m + 1) p α ^ t) *ᵥ 1) i ≤ ((meanMatrixMA n m p α ^ t) *ᵥ 1) i`. -/
theorem pow_mulVec_meanMatrixMA_succ_le (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α) (t : ℕ)
    (i : Fin n) :
    ((meanMatrixMA n (m + 1) p α ^ t) *ᵥ 1) i ≤ ((meanMatrixMA n m p α ^ t) *ᵥ 1) i :=
  pow_mulVec_one_le_of_step (meanMatrixMA n (m + 1) p α) (meanMatrixMA n m p α)
    (meanMatrixMA_nonneg n (m + 1) p α) (meanMatrixMA_nonneg n m p α)
    (fun _ hnn hanti ↦ mulVec_meanMatrixMA_antitone n (m + 1) p hα hnn hanti)
    (fun _ hnn hanti ↦ mulVec_meanMatrixMA_succ_le n m p hα hnn hanti) t i

/-- Power-level division-rate comparison: for `0 ≤ α ≤ α'`, all `t : ℕ`, and `i : Fin n`,
`((meanMatrixMA n m p α ^ t) *ᵥ 1) i ≤ ((meanMatrixMA n m p α' ^ t) *ᵥ 1) i`. -/
theorem pow_mulVec_meanMatrixMA_le_of_alpha_le (n m : ℕ) (p : I) {α α' : ℝ} (hα : 0 ≤ α)
    (hαα' : α ≤ α') (t : ℕ) (i : Fin n) :
    ((meanMatrixMA n m p α ^ t) *ᵥ 1) i ≤ ((meanMatrixMA n m p α' ^ t) *ᵥ 1) i :=
  pow_mulVec_one_le_of_step (meanMatrixMA n m p α) (meanMatrixMA n m p α')
    (meanMatrixMA_nonneg n m p α) (meanMatrixMA_nonneg n m p α')
    (fun _ hnn hanti ↦ mulVec_meanMatrixMA_antitone n m p hα hnn hanti)
    (fun _ hnn hanti ↦ mulVec_meanMatrixMA_le_of_alpha_le n m p hα hαα' hnn hanti) t i

private lemma perronRateMA_le_of_pow_mulVec_one_le {n m₁ m₂ : ℕ} {p : I} {α₁ α₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₁n : m₁ < n) (hm₂ : 0 < m₂) (hm₂n : m₂ < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hle : ∀ (t : ℕ) (i : Fin n),
      ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i ≤ ((meanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) i) :
    perronRateMA n m₁ p α₁ ≤ perronRateMA n m₂ p α₂ := by
  have _ : Nonempty (Fin (n - m₁)) := ⟨⟨0, Nat.sub_pos_of_lt hm₁n⟩⟩
  have _ : Nonempty (Fin (n - m₂)) := ⟨⟨0, Nat.sub_pos_of_lt hm₂n⟩⟩
  have hprim₁ := hatMeanMatrixMA_isPrimitive hm₁ hm₁n hp₀ hp₁ hα₁
  have hprim₂ := hatMeanMatrixMA_isPrimitive hm₂ hm₂n hp₀ hp₁ hα₂
  obtain ⟨c₁, hc₁, hbound₁⟩ := hprim₁.exists_mulVec_pow_sum_between (u := 1) fun _ ↦ one_pos
  obtain ⟨c₂, hc₂, hbound₂⟩ := hprim₂.exists_mulVec_pow_sum_between (u := 1) fun _ ↦ one_pos
  set r₁ := perronRateMA n m₁ p α₁
  set r₂ := perronRateMA n m₂ p α₂
  have hr₂_pos : 0 < r₂ := perronRateMA_pos hm₂ hm₂n hp₀ hp₁ hα₂
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun k : Fin (n - m₂) ↦ (starMeanMatrixMA n m₂ p α₂ *ᵥ 1) k
  have hB_nn : 0 ≤ B := by
    obtain ⟨k₀⟩ := ‹Nonempty (Fin (n - m₂))›
    have hk₀ : 0 ≤ (starMeanMatrixMA n m₂ p α₂ *ᵥ 1) k₀ := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ starMeanMatrixMA_nonneg n m₂ p α₂ k₀ j
    exact hk₀.trans (Finset.le_sup' (f := fun k ↦ (starMeanMatrixMA n m₂ p α₂ *ᵥ 1) k)
      (Finset.mem_univ k₀))
  have hpow_le : ∀ t ≥ 1, r₁ ^ t ≤ (c₁ * c₂ * (1 + B * r₂⁻¹)) * r₂ ^ t := by
    intro t ht
    have hlow₁ :
        c₁⁻¹ * r₁ ^ t ≤ ∑ i : Fin n, ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i := by
      have h1 := (hbound₁ t).1
      rw [← perronRateMA_def] at h1
      refine h1.trans ?_
      have hsub_row : ∀ i : Fin (n - m₁),
          ((hatMeanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i ≤
            ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) (Fin.castLE (Nat.sub_le n m₁) i) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        have hmap :
            ∑ j : Fin (n - m₁), (hatMeanMatrixMA n m₁ p α₁ ^ t) i j =
              ∑ j ∈ Finset.univ.map ⟨Fin.castLE (Nat.sub_le n m₁),
                Fin.castLE_injective (Nat.sub_le n m₁)⟩,
                (meanMatrixMA n m₁ p α₁ ^ t) (Fin.castLE (Nat.sub_le n m₁) i) j := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ ↦
            (meanMatrixMA_pow_apply_lt_lt n m₁ p hα₁.le hm₁n.le ht
              (i := Fin.castLE (Nat.sub_le n m₁) i) (j := Fin.castLE (Nat.sub_le n m₁) j)
              i.2 j.2).symm
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
          Matrix.pow_apply_nonneg (meanMatrixMA_nonneg n m₁ p α₁) t _ j
      calc
        ∑ i : Fin (n - m₁), ((hatMeanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i
          ≤ ∑ i : Fin (n - m₁),
              ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) (Fin.castLE (Nat.sub_le n m₁) i) :=
            Finset.sum_le_sum fun i _ ↦ hsub_row i
        _ = ∑ i ∈ Finset.univ.map ⟨Fin.castLE (Nat.sub_le n m₁),
              Fin.castLE_injective (Nat.sub_le n m₁)⟩,
              ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ i : Fin n, ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
              simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
              exact Finset.sum_nonneg fun j _ ↦
                Matrix.pow_apply_nonneg (meanMatrixMA_nonneg n m₁ p α₁) t i j
    have hmid :
        ∑ i : Fin n, ((meanMatrixMA n m₁ p α₁ ^ t) *ᵥ 1) i ≤
          ∑ i : Fin n, ((meanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) i :=
      Finset.sum_le_sum fun i _ ↦ hle t i
    have hup₂ :
        ∑ i : Fin n, ((meanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) i ≤
          (c₂ * (1 + B * r₂⁻¹)) * r₂ ^ t := by
      rw [← Equiv.sum_comp (splitFinEquiv n m₂ hm₂n.le), Fintype.sum_sum_type]
      have hbot_zero :
          ∑ i : Fin m₂, ((meanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1)
            (splitFinEquiv n m₂ hm₂n.le (.inr i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [meanMatrixMA_pow_apply_ge n m₂ p hα₂.le hm₂n.le ht (by simp), zero_mul]
      rw [hbot_zero, add_zero]
      have htop_row : ∀ i : Fin (n - m₂),
          ((meanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) (splitFinEquiv n m₂ hm₂n.le (.inl i)) =
            ((hatMeanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) i +
              ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1) * starMeanMatrixMA n m₂ p α₂) *ᵥ 1) i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, splitFinEquiv_inl]
        rw [← Equiv.sum_comp (splitFinEquiv n m₂ hm₂n.le), Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [splitFinEquiv_inl]
          exact meanMatrixMA_pow_apply_lt_lt n m₂ p hα₂.le hm₂n.le ht
            (i := Fin.castLE (Nat.sub_le n m₂) i) (j := Fin.castLE (Nat.sub_le n m₂) j) i.2 j.2
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [splitFinEquiv_inr]
          have hj_ge : n - m₂ ≤ n - m₂ + j.1 := Nat.le_add_right _ _
          have hsub : (n - m₂ + j.1) - (n - m₂) = j.1 := Nat.add_sub_cancel_left _ _
          have hpow_entry := meanMatrixMA_pow_apply_lt_ge n m₂ p hα₂.le hm₂n.le ht i.2
            (i := Fin.castLE (Nat.sub_le n m₂) i) (j := ⟨n - m₂ + j.1, by omega⟩) hj_ge
          simpa [hsub] using hpow_entry
      simp_rw [htop_row, Finset.sum_add_distrib]
      have hstar_le :
          ∀ i : Fin (n - m₂),
            ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1) * starMeanMatrixMA n m₂ p α₂) *ᵥ 1) i ≤
              B * ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1)) *ᵥ 1) i := by
        intro i
        rw [← Matrix.mulVec_mulVec]
        have hvec_le :
            starMeanMatrixMA n m₂ p α₂ *ᵥ (1 : Fin m₂ → ℝ) ≤ B • (1 : Fin (n - m₂) → ℝ) :=
          fun k ↦ by
            simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
              Finset.le_sup' (f := fun x ↦ (starMeanMatrixMA n m₂ p α₂ *ᵥ 1) x)
                (Finset.mem_univ k)
        simpa [Matrix.mulVec_smul] using Matrix.mulVec_mono
          (Matrix.pow_apply_nonneg (hatMeanMatrixMA_nonneg n m₂ p α₂) (t - 1)) hvec_le i
      have hsum_star :
          ∑ i : Fin (n - m₂),
            ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1) * starMeanMatrixMA n m₂ p α₂) *ᵥ 1) i ≤
              B * ∑ i : Fin (n - m₂), ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1)) *ᵥ 1) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hstar_le i
      have h2t := (hbound₂ t).2
      have h2t1 := (hbound₂ (t - 1)).2
      rw [← perronRateMA_def] at h2t h2t1
      have hr2_pow : r₂ ^ (t - 1) = r₂⁻¹ * r₂ ^ t := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
        rw [add_tsub_cancel_right, pow_succ', inv_mul_cancel_left₀ hr₂_pos.ne']
      calc
        (∑ i : Fin (n - m₂), ((hatMeanMatrixMA n m₂ p α₂ ^ t) *ᵥ 1) i) +
            ∑ i : Fin (n - m₂),
              ((hatMeanMatrixMA n m₂ p α₂ ^ (t - 1) * starMeanMatrixMA n m₂ p α₂) *ᵥ 1) i
          ≤ c₂ * r₂ ^ t + B * (c₂ * r₂ ^ (t - 1)) :=
            add_le_add h2t (hsum_star.trans (mul_le_mul_of_nonneg_left h2t1 hB_nn))
        _ = (c₂ * (1 + B * r₂⁻¹)) * r₂ ^ t := by rw [hr2_pow]; ring
    have hcomb : c₁⁻¹ * r₁ ^ t ≤ (c₂ * (1 + B * r₂⁻¹)) * r₂ ^ t :=
      hlow₁.trans (hmid.trans hup₂)
    have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
    have hmul := mul_le_mul_of_nonneg_left hcomb hc₁_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hc₁_pos.ne', one_mul] at hmul
    simpa [mul_assoc] using hmul
  by_contra hlt
  push Not at hlt
  have hratio : 1 < r₁ / r₂ := (one_lt_div hr₂_pos).mpr hlt
  have htend : Tendsto (fun t : ℕ ↦ (r₁ / r₂) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨t, htK, ht1⟩ :=
    ((htend.eventually_gt_atTop (c₁ * c₂ * (1 + B * r₂⁻¹))).and (eventually_ge_atTop 1)).exists
  have hpow_div : (r₁ / r₂) ^ t ≤ c₁ * c₂ * (1 + B * r₂⁻¹) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hr₂_pos t)).mpr (hpow_le t ht1)
  linarith

/-- Monotonicity of the Perron–Frobenius growth rate in the protein inflow `m`:
`perronRateMA n (m + 1) p α ≤ perronRateMA n m p α` for `0 < m`, `m + 1 < n`, `0 < p < 1`,
and `0 < α`. -/
theorem perronRateMA_antitone_inflow {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m + 1 < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    perronRateMA n (m + 1) p α ≤ perronRateMA n m p α :=
  perronRateMA_le_of_pow_mulVec_one_le (Nat.succ_pos m) hmn hm (Nat.lt_of_succ_lt hmn)
    hp₀ hp₁ hα hα (pow_mulVec_meanMatrixMA_succ_le n m p hα.le)

/-- Monotonicity of the Perron–Frobenius growth rate in the division rate `α`:
`perronRateMA n m p α ≤ perronRateMA n m p (α + ε)` for `0 < m < n`, `0 < p < 1`, `0 < α`,
and `0 < ε`. -/
theorem perronRateMA_mono_alpha {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    perronRateMA n m p α ≤ perronRateMA n m p (α + ε) :=
  perronRateMA_le_of_pow_mulVec_one_le hm hmn hm hmn hp₀ hp₁ hα (by linarith)
    (pow_mulVec_meanMatrixMA_le_of_alpha_le n m p hα.le (by linarith))

/-- **Proposition `\ref{cou}`**: for fixed `(n, p)` with `0 < p < 1`, the Perron–Frobenius growth
rate `r(m, α)` satisfies `r(m + 1, α) ≤ r(m, α)` and `r(m, α) ≤ r(m, α + ε)` for `ε > 0`. -/
theorem prop_cou {n m : ℕ} {p : I} (hm : 0 < m) (hmn : m + 1 < n)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    perronRateMA n (m + 1) p α ≤ perronRateMA n m p α ∧
      perronRateMA n m p α ≤ perronRateMA n m p (α + ε) :=
  ⟨perronRateMA_antitone_inflow hm hmn hp₀ hp₁ hα,
    perronRateMA_mono_alpha hm (Nat.lt_of_succ_lt hmn) hp₀ hp₁ hα hε⟩

end GrowthRateMonotonicity


end Papers.arxiv_2402_07111
