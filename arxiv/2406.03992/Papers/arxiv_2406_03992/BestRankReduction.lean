module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oskar Kędzierski, "Generalized Wedderburn
   Rank Reduction", arXiv:2406.03992, https://arxiv.org/abs/2406.03992. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RectangularSVD
public import Papers.arxiv_2406_03992.GeneralizedWedderburn

/-!
# SVD Best Rank Reduction, Cancellation, and Counterexamples

This module formalizes Section 7 (`best_rank.tex`) of Oskar Kędzierski, *Generalized Wedderburn
Rank Reduction* (`arXiv:2406.03992v1`) under standard Lean axioms:

1. **SVD submatrices and rank-1 expansion (`best_rank.tex`)**:
   - `svdLeftSubmatrix`, `svdRightSubmatrix`, and `svdRankOneTerm` (with `_def` and `_apply` API),
     column orthonormality `svdLeftSubmatrix_conjTranspose_mul_self` and
     `svdRightSubmatrix_conjTranspose_mul_self`, and the truncated rank-1 SVD sum
     `svd_eq_sum_rankOneTerm`.
   - **Lemma 7.1**: `svd_wedderburn_term` and `genWedderburn_svd`, proving that
     reducing `A` by $(V_I, U_I)$ removes $\sum_{i \in I} \sigma_i u_i v_i^*$ and leaves
     $\sum_{i \in [r] \setminus I} \sigma_i u_i v_i^*$.
   - **Corollary 7.2**: `svd_wedderburn_term_of_range_eq` and
     `genWedderburn_eq_svd_of_range_eq`, extending Lemma 7.1 to any matrices $X, Y$ with
     $\mathcal{C}(X) = \mathcal{C}(V_I)$ and $\mathcal{C}(Y) = \mathcal{C}(U_I)$.
2. **Cancellation remarks and counterexamples (`best_rank.tex`)**:
   - **Remark 7.3**: `mul_pinv_conjTranspose_mul_eq_of_full_row_rank`,
     `genWedderburn_eq_one_left_of_full_row_rank`, `pinv_conjTranspose_mul_mul_eq_of_full_row_rank`,
     and `genWedderburn_eq_one_right_of_full_row_rank`.
   - **Example 7.4**: `ex74A`, `ex74Y`, and `example_cancel_fails_without_full_rank`, showing on
     the exact $3 \times 3$ matrices of the paper that cancellation and column-space invariance fail
     when $Y$ does not have full row rank.
   - **Example 7.5**: `example_genWedderburn_not_determined_by_range_X`,
     `example_genWedderburn_not_determined_by_range_Y`,
     `example_genWedderburn_not_determined_by_range_Y_conjTranspose`, and
     `example_genWedderburn_range_noninvariance`, showing that the generalized Wedderburn reduction
     is determined neither by $(\mathcal{C}(X), \mathcal{C}(Y))$ nor by
     $(\mathcal{C}(X), \mathcal{C}(Y^*))$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_03992

open Matrix
open scoped ComplexOrder

/-! ### Part 1: SVD Submatrices, Lemma 7.1, and Corollary 7.2 -/

section SVDSubmatrices

section SubmatrixDefs

variable {𝕜 : Type*} {m n : ℕ}

/-- The submatrix $U_I \in \mathbb{K}^{m \times |I|}$ formed by the left singular vectors indexed by
`I : Finset (Fin (min m n))`. -/
def svdLeftSubmatrix (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n))) :
    Matrix (Fin m) I 𝕜 :=
  Matrix.of fun row j ↦ D.U row (Fin.castLE (min_le_left m n) j.1)

/-- Definitional expansion of `svdLeftSubmatrix`. -/
theorem svdLeftSubmatrix_def (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n))) :
    svdLeftSubmatrix D I =
      Matrix.of fun row j ↦ D.U row (Fin.castLE (min_le_left m n) j.1) := by rfl

/-- Entrywise evaluation of `svdLeftSubmatrix`. -/
@[simp] theorem svdLeftSubmatrix_apply (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n)))
    (row : Fin m) (j : I) :
    svdLeftSubmatrix D I row j = D.U row (Fin.castLE (min_le_left m n) j.1) := by rfl

/-- The submatrix $V_I \in \mathbb{K}^{n \times |I|}$ formed by the right singular vectors indexed
by `I : Finset (Fin (min m n))`. -/
def svdRightSubmatrix (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n))) :
    Matrix (Fin n) I 𝕜 :=
  Matrix.of fun row j ↦ D.V row (Fin.castLE (min_le_right m n) j.1)

/-- Definitional expansion of `svdRightSubmatrix`. -/
theorem svdRightSubmatrix_def (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n))) :
    svdRightSubmatrix D I =
      Matrix.of fun row j ↦ D.V row (Fin.castLE (min_le_right m n) j.1) := by rfl

/-- Entrywise evaluation of `svdRightSubmatrix`. -/
@[simp] theorem svdRightSubmatrix_apply (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n)))
    (row : Fin n) (j : I) :
    svdRightSubmatrix D I row j = D.V row (Fin.castLE (min_le_right m n) j.1) := by rfl

end SubmatrixDefs

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- The rank-1 SVD summand $\sigma_i u_i v_i^* \in \mathbb{K}^{m \times n}$ associated with index
`i : Fin (min m n)`. -/
def svdRankOneTerm (D : UnitarySVD 𝕜 m n) (i : Fin (min m n)) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  (D.σ i : 𝕜) • vecMulVec (fun row ↦ D.U row (Fin.castLE (min_le_left m n) i))
    (star fun col ↦ D.V col (Fin.castLE (min_le_right m n) i))

/-- Definitional expansion of `svdRankOneTerm`. -/
theorem svdRankOneTerm_def (D : UnitarySVD 𝕜 m n) (i : Fin (min m n)) :
    svdRankOneTerm D i =
      (D.σ i : 𝕜) • vecMulVec (fun row ↦ D.U row (Fin.castLE (min_le_left m n) i))
        (star fun col ↦ D.V col (Fin.castLE (min_le_right m n) i)) := by rfl

/-- Entrywise evaluation of `svdRankOneTerm`. -/
@[simp] theorem svdRankOneTerm_apply (D : UnitarySVD 𝕜 m n) (i : Fin (min m n))
    (row : Fin m) (col : Fin n) :
    svdRankOneTerm D i row col =
      (D.σ i : 𝕜) * (D.U row (Fin.castLE (min_le_left m n) i) *
        star (D.V col (Fin.castLE (min_le_right m n) i))) := by rfl

/-- The columns of $U_I$ are orthonormal: $U_I^* U_I = I_{|I|}$. -/
theorem svdLeftSubmatrix_conjTranspose_mul_self {D : UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A) (I : Finset (Fin (min m n))) :
    (svdLeftSubmatrix D I)ᴴ * svdLeftSubmatrix D I = 1 := by
  ext a b
  have hU := congrFun (congrFun hD.conjTranspose_mul_left
    (Fin.castLE (min_le_left m n) a.1)) (Fin.castLE (min_le_left m n) b.1)
  have heq : (Fin.castLE (min_le_left m n) a.1 = Fin.castLE (min_le_left m n) b.1) ↔ a = b := by
    refine ⟨fun h ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin m ↦ (x : ℕ)) h)),
      fun h ↦ by subst h; rfl⟩
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, svdLeftSubmatrix_apply,
    Matrix.one_apply, heq] using hU

/-- The columns of $V_I$ are orthonormal: $V_I^* V_I = I_{|I|}$. -/
theorem svdRightSubmatrix_conjTranspose_mul_self {D : UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A) (I : Finset (Fin (min m n))) :
    (svdRightSubmatrix D I)ᴴ * svdRightSubmatrix D I = 1 := by
  ext a b
  have hV := congrFun (congrFun hD.conjTranspose_mul_right
    (Fin.castLE (min_le_right m n) a.1)) (Fin.castLE (min_le_right m n) b.1)
  have heq : (Fin.castLE (min_le_right m n) a.1 = Fin.castLE (min_le_right m n) b.1) ↔ a = b := by
    refine ⟨fun h ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin n ↦ (x : ℕ)) h)),
      fun h ↦ by subst h; rfl⟩
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, svdRightSubmatrix_apply,
    Matrix.one_apply, heq] using hV

/-- Truncated rank-1 SVD expansion: $A = \sum_{i < \mathrm{rank}(A)} \sigma_i u_i v_i^*$. -/
theorem svd_eq_sum_rankOneTerm {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) :
    A = ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ (i : ℕ) < A.rank),
      svdRankOneTerm D i := by
  ext row col
  have hA : A row col = D.eval row col := congrFun (congrFun hD.eq_eval row) col
  rw [hA, UnitarySVD.eval_apply, Matrix.sum_apply]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (min m n) ↦ (i : ℕ) < A.rank))
    (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [svdRankOneTerm_apply]
    ring
  · intro k _ hk
    have hge : A.rank ≤ (k : ℕ) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hk
    have hσ : D.σ k = 0 := (hD.sigma_eq_zero_iff k).mpr hge
    simp [hσ]

private lemma pinv_eq_conjTranspose_of_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] {Q : Matrix α β 𝕜} (hQ : Qᴴ * Q = 1) :
    Q.pinv = Qᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  · rw [hQ, Matrix.one_mul]
  · exact isHermitian_mul_conjTranspose_self Q
  · rw [hQ]
    exact isHermitian_one

private lemma mul_svdRightSubmatrix {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) (I : Finset (Fin (min m n))) :
    A * svdRightSubmatrix D I =
      svdLeftSubmatrix D I * diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) := by
  ext row j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, svdLeftSubmatrix_apply]
  have hcol := congrFun (hD.mulVec_col_V j.1) row
  simpa only [Matrix.mulVec, dotProduct, svdRightSubmatrix_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hcol

private lemma svdLeftSubmatrix_conjTranspose_mul {D : UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A) (I : Finset (Fin (min m n))) :
    (svdLeftSubmatrix D I)ᴴ * A =
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) * (svdRightSubmatrix D I)ᴴ := by
  ext j col
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.conjTranspose_apply, svdRightSubmatrix_apply]
  have hcol := congrArg star (congrFun (hD.conjTranspose_mulVec_col_U j.1) col)
  have hstar_sum :
      star ((Aᴴ *ᵥ fun i ↦ D.U i (Fin.castLE (min_le_left m n) j.1)) col) =
        ∑ i : Fin m, (svdLeftSubmatrix D I)ᴴ j i * A i col := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply,
      svdLeftSubmatrix_apply, star_star]
  have hstar_rhs :
      star (((D.σ j.1 : 𝕜) • fun l ↦ D.V l (Fin.castLE (min_le_right m n) j.1)) col) =
        (D.σ j.1 : 𝕜) * star (D.V col (Fin.castLE (min_le_right m n) j.1)) := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  rw [hstar_sum, hstar_rhs] at hcol
  exact hcol

private lemma svdLeftSubmatrix_conjTranspose_mul_mul_svdRightSubmatrix
    {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A)
    (I : Finset (Fin (min m n))) :
    (svdLeftSubmatrix D I)ᴴ * A * svdRightSubmatrix D I =
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) := by
  rw [Matrix.mul_assoc, mul_svdRightSubmatrix hD I, ← Matrix.mul_assoc,
    svdLeftSubmatrix_conjTranspose_mul_self hD I, Matrix.one_mul]

private lemma svdLeftSubmatrix_mul_diagonal_mul_svdRightSubmatrix_conjTranspose
    (D : UnitarySVD 𝕜 m n) (I : Finset (Fin (min m n))) :
    svdLeftSubmatrix D I * diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) *
      (svdRightSubmatrix D I)ᴴ = ∑ i ∈ I, svdRankOneTerm D i := by
  ext row col
  rw [Matrix.mul_apply, Matrix.sum_apply, ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, svdLeftSubmatrix_apply, Matrix.conjTranspose_apply,
    svdRightSubmatrix_apply, svdRankOneTerm_apply]
  ring

private lemma isUnit_svdDiagonal {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) {I : Finset (Fin (min m n))}
    (hI : ∀ i ∈ I, (i : ℕ) < A.rank) :
    IsUnit (diagonal (fun j : I ↦ (D.σ j.1 : 𝕜))) := by
  have hne : ∀ j : I, (D.σ j.1 : 𝕜) ≠ 0 := by
    intro j
    have hpos : 0 < D.σ j.1 := (hD.sigma_pos_iff_lt_rank j.1).mpr (hI j.1 j.2)
    exact_mod_cast hpos.ne'
  refine ⟨⟨diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)),
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (hne a)]
    · simp [hab]
  · rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (hne a)]
    · simp [hab]

private lemma pinv_svdDiagonal {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) {I : Finset (Fin (min m n))}
    (hI : ∀ i ∈ I, (i : ℕ) < A.rank) :
    (diagonal (fun j : I ↦ (D.σ j.1 : 𝕜))).pinv =
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)⁻¹) := by
  have hne : ∀ j : I, (D.σ j.1 : 𝕜) ≠ 0 := by
    intro j
    have hpos : 0 < D.σ j.1 := (hD.sigma_pos_iff_lt_rank j.1).mpr (hI j.1 j.2)
    exact_mod_cast hpos.ne'
  have hmul : diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) *
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (hne a)]
    · simp [hab]
  have hmul' : diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)⁻¹) *
      diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (hne a)]
    · simp [hab]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul, Matrix.one_mul]
  · rw [hmul', Matrix.one_mul]
  · rw [hmul]; exact isHermitian_one
  · rw [hmul']; exact isHermitian_one

/-- **Lemma 7.1, rank-reduction term.**
For a unitary SVD $A = U \Sigma V^*$ and a subset $I \subseteq \{0, \dots, \mathrm{rank}(A) - 1\}$,
setting $X = V_I$ and $Y = U_I$ yields
$$(AX)(Y^*AX)^+(Y^*A) = \sum_{i \in I} \sigma_i u_i v_i^*.$$ -/
theorem svd_wedderburn_term {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) {I : Finset (Fin (min m n))}
    (hI : ∀ i ∈ I, (i : ℕ) < A.rank) :
    (A * svdRightSubmatrix D I) *
        ((svdLeftSubmatrix D I)ᴴ * A * svdRightSubmatrix D I).pinv *
        ((svdLeftSubmatrix D I)ᴴ * A) =
      ∑ i ∈ I, svdRankOneTerm D i := by
  let B : Matrix I I 𝕜 := diagonal (fun j : I ↦ (D.σ j.1 : 𝕜))
  have hAV : A * svdRightSubmatrix D I = svdLeftSubmatrix D I * B :=
    mul_svdRightSubmatrix hD I
  have hUA : (svdLeftSubmatrix D I)ᴴ * A = B * (svdRightSubmatrix D I)ᴴ :=
    svdLeftSubmatrix_conjTranspose_mul hD I
  have hUAV : (svdLeftSubmatrix D I)ᴴ * A * svdRightSubmatrix D I = B :=
    svdLeftSubmatrix_conjTranspose_mul_mul_svdRightSubmatrix hD I
  have hBpinv : B.pinv = diagonal (fun j : I ↦ (D.σ j.1 : 𝕜)⁻¹) :=
    pinv_svdDiagonal hD hI
  have hBmul : B * B.pinv = 1 := by
    rw [hBpinv, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < D.σ a.1 := (hD.sigma_pos_iff_lt_rank a.1).mpr (hI a.1 a.2)
      have hne : (D.σ a.1 : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
      simp [mul_inv_cancel₀ hne]
    · simp [hab]
  calc (A * svdRightSubmatrix D I) *
        ((svdLeftSubmatrix D I)ᴴ * A * svdRightSubmatrix D I).pinv *
        ((svdLeftSubmatrix D I)ᴴ * A)
      = (svdLeftSubmatrix D I * B) * B.pinv * (B * (svdRightSubmatrix D I)ᴴ) := by
          rw [hUAV, hAV, hUA]
    _ = svdLeftSubmatrix D I * (B * B.pinv) * B * (svdRightSubmatrix D I)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = svdLeftSubmatrix D I * B * (svdRightSubmatrix D I)ᴴ := by rw [hBmul, Matrix.mul_one]
    _ = ∑ i ∈ I, svdRankOneTerm D i :=
          svdLeftSubmatrix_mul_diagonal_mul_svdRightSubmatrix_conjTranspose D I

/-- **Lemma 7.1, generalized Wedderburn reduction.**
For a unitary SVD $A = U \Sigma V^*$ and $I \subseteq \{0, \dots, \mathrm{rank}(A) - 1\}$,
reducing $A$ by $(V_I, U_I)$ leaves precisely the complementary SVD sum:
$$A - (AV_I)(U_I^*AV_I)^+(U_I^*A) = \sum_{i \in [r] \setminus I} \sigma_i u_i v_i^*.$$ -/
theorem genWedderburn_svd {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD A) {I : Finset (Fin (min m n))}
    (hI : ∀ i ∈ I, (i : ℕ) < A.rank) :
    genWedderburn A (svdRightSubmatrix D I) (svdLeftSubmatrix D I) =
      ∑ i ∈ (Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.rank) \ I,
        svdRankOneTerm D i := by
  let S : Finset (Fin (min m n)) :=
    Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.rank
  have hsub : I ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
  rw [genWedderburn_def, svd_wedderburn_term hD hI]
  conv_lhs => rw [svd_eq_sum_rankOneTerm hD]
  have hsplit : ∑ i ∈ S \ I, svdRankOneTerm D i + ∑ i ∈ I, svdRankOneTerm D i =
      ∑ i ∈ S, svdRankOneTerm D i := Finset.sum_sdiff hsub
  exact sub_eq_of_eq_add hsplit.symm

/-- **Corollary 7.2, rank-reduction term.**
If $\mathcal{C}(X) = \mathcal{C}(V_I)$ and $\mathcal{C}(Y) = \mathcal{C}(U_I)$ for
$I \subseteq \{0, \dots, \mathrm{rank}(A) - 1\}$, then
$$(AX)(Y^*AX)^+(Y^*A) = \sum_{i \in I} \sigma_i u_i v_i^*.$$ -/
theorem svd_wedderburn_term_of_range_eq {p q : Type*} [Fintype p] [Fintype q]
    {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A)
    {I : Finset (Fin (min m n))} (hI : ∀ i ∈ I, (i : ℕ) < A.rank)
    {X : Matrix (Fin n) p 𝕜} {Y : Matrix (Fin m) q 𝕜}
    (hX : LinearMap.range X.mulVecLin = LinearMap.range (svdRightSubmatrix D I).mulVecLin)
    (hY : LinearMap.range Y.mulVecLin = LinearMap.range (svdLeftSubmatrix D I).mulVecLin) :
    (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) = ∑ i ∈ I, svdRankOneTerm D i := by
  let U_I : Matrix (Fin m) I 𝕜 := svdLeftSubmatrix D I
  let V_I : Matrix (Fin n) I 𝕜 := svdRightSubmatrix D I
  let M : Matrix I p 𝕜 := V_Iᴴ * X
  let N : Matrix I q 𝕜 := U_Iᴴ * Y
  let B : Matrix I I 𝕜 := diagonal (fun j : I ↦ (D.σ j.1 : 𝕜))
  have hUU : U_Iᴴ * U_I = 1 := svdLeftSubmatrix_conjTranspose_mul_self hD I
  have hVV : V_Iᴴ * V_I = 1 := svdRightSubmatrix_conjTranspose_mul_self hD I
  have hUpinv : U_I.pinv = U_Iᴴ := pinv_eq_conjTranspose_of_conjTranspose_mul_self hUU
  have hVpinv : V_I.pinv = V_Iᴴ := pinv_eq_conjTranspose_of_conjTranspose_mul_self hVV
  have hVM : V_I * M = X := by
    have hproj : (V_I * V_I.pinv) * X = X :=
      (range_mulVecLin_le_iff_mul_pinv_mul_eq V_I X).mp hX.le
    simpa only [M, hVpinv, Matrix.mul_assoc] using hproj
  have hUN : U_I * N = Y := by
    have hproj : (U_I * U_I.pinv) * Y = Y :=
      (range_mulVecLin_le_iff_mul_pinv_mul_eq U_I Y).mp hY.le
    simpa only [N, hUpinv, Matrix.mul_assoc] using hproj
  have hUrank : U_I.rank = Fintype.card I :=
    (isUnit_conjTranspose_mul_self_iff_rank_eq_card U_I).mp (by rw [hUU]; exact isUnit_one)
  have hVrank : V_I.rank = Fintype.card I :=
    (isUnit_conjTranspose_mul_self_iff_rank_eq_card V_I).mp (by rw [hVV]; exact isUnit_one)
  have hMrank : M.rank = Fintype.card I := by
    refine le_antisymm M.rank_le_card_height ?_
    have hXrank : X.rank = Fintype.card I := by
      change Module.finrank 𝕜 (LinearMap.range X.mulVecLin) = Fintype.card I
      rw [hX]
      exact hVrank
    calc Fintype.card I = X.rank := hXrank.symm
      _ = (V_I * M).rank := by rw [hVM]
      _ ≤ M.rank := rank_mul_le_right V_I M
  have hNrank : N.rank = Fintype.card I := by
    refine le_antisymm N.rank_le_card_height ?_
    have hYrank : Y.rank = Fintype.card I := by
      change Module.finrank 𝕜 (LinearMap.range Y.mulVecLin) = Fintype.card I
      rw [hY]
      exact hUrank
    calc Fintype.card I = Y.rank := hYrank.symm
      _ = (U_I * N).rank := by rw [hUN]
      _ ≤ N.rank := rank_mul_le_right U_I N
  have hNHrank : Nᴴ.rank = Fintype.card I := by
    rw [rank_conjTranspose_of_field, hNrank]
  have hBunit : IsUnit B := isUnit_svdDiagonal hD hI
  have hBrank : B.rank = Fintype.card I := by
    refine (isUnit_conjTranspose_mul_self_iff_rank_eq_card B).mp ?_
    have hBH : IsUnit Bᴴ := by
      rcases hBunit with ⟨u, hu⟩
      refine ⟨⟨Bᴴ, (↑u⁻¹ : Matrix I I 𝕜)ᴴ, ?_, ?_⟩, rfl⟩
      · rw [← conjTranspose_mul, ← hu, Units.inv_mul, conjTranspose_one]
      · rw [← conjTranspose_mul, ← hu, Units.mul_inv, conjTranspose_one]
    exact hBH.mul hBunit
  have hBMrank : (B * M).rank = Fintype.card I := by
    refine le_antisymm ((rank_mul_le_left B M).trans_eq hBrank) ?_
    have hsyl := rank_add_rank_le_card_add_rank_mul B M
    omega
  have hNBMrank : (Nᴴ * B * M).rank = B.rank := by
    rw [hBrank]
    refine le_antisymm ((rank_mul_le_left (Nᴴ * B) M).trans
      ((rank_mul_le_right Nᴴ B).trans_eq hBrank)) ?_
    have hsyl : Nᴴ.rank + (B * M).rank ≤ Fintype.card I + (Nᴴ * B * M).rank := by
      simpa only [Matrix.mul_assoc] using rank_add_rank_le_card_add_rank_mul Nᴴ (B * M)
    omega
  have hBdecomp : B = (B * M) * (Nᴴ * B * M).pinv * (Nᴴ * B) :=
    eq_mul_pinv_mul_of_rank_eq hNBMrank
  have hAV : A * V_I = U_I * B := mul_svdRightSubmatrix hD I
  have hUA : U_Iᴴ * A = B * V_Iᴴ := svdLeftSubmatrix_conjTranspose_mul hD I
  have hAX : A * X = U_I * (B * M) := by
    rw [← hVM, ← Matrix.mul_assoc, hAV, Matrix.mul_assoc]
  have hYA : Yᴴ * A = (Nᴴ * B) * V_Iᴴ := by
    rw [← hUN, conjTranspose_mul, Matrix.mul_assoc, hUA, Matrix.mul_assoc]
  have hYAX : Yᴴ * A * X = Nᴴ * B * M := by
    rw [Matrix.mul_assoc, hAX, ← hUN, conjTranspose_mul]
    calc Nᴴ * U_Iᴴ * (U_I * (B * M))
        = Nᴴ * (U_Iᴴ * U_I) * (B * M) := by simp only [Matrix.mul_assoc]
      _ = Nᴴ * B * M := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc]
  calc (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)
      = (U_I * (B * M)) * (Nᴴ * B * M).pinv * ((Nᴴ * B) * V_Iᴴ) := by
          rw [hAX, hYAX, hYA]
    _ = U_I * ((B * M) * (Nᴴ * B * M).pinv * (Nᴴ * B)) * V_Iᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U_I * B * V_Iᴴ := by rw [← hBdecomp]
    _ = ∑ i ∈ I, svdRankOneTerm D i :=
          svdLeftSubmatrix_mul_diagonal_mul_svdRightSubmatrix_conjTranspose D I

/-- **Corollary 7.2.**
If $\mathcal{C}(X) = \mathcal{C}(V_I)$ and $\mathcal{C}(Y) = \mathcal{C}(U_I)$ for
$I \subseteq \{0, \dots, \mathrm{rank}(A) - 1\}$, then the generalized Wedderburn reduction of
$A$ by $(X, Y)$ coincides with removing the $I$-indexed SVD components:
$$A - (AX)(Y^*AX)^+(Y^*A) = \sum_{i \in [r] \setminus I} \sigma_i u_i v_i^*.$$ -/
theorem genWedderburn_eq_svd_of_range_eq {p q : Type*} [Fintype p] [Fintype q]
    {D : UnitarySVD 𝕜 m n} {A : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD A)
    {I : Finset (Fin (min m n))} (hI : ∀ i ∈ I, (i : ℕ) < A.rank)
    {X : Matrix (Fin n) p 𝕜} {Y : Matrix (Fin m) q 𝕜}
    (hX : LinearMap.range X.mulVecLin = LinearMap.range (svdRightSubmatrix D I).mulVecLin)
    (hY : LinearMap.range Y.mulVecLin = LinearMap.range (svdLeftSubmatrix D I).mulVecLin) :
    genWedderburn A X Y =
      ∑ i ∈ (Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.rank) \ I,
        svdRankOneTerm D i := by
  let S : Finset (Fin (min m n)) :=
    Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < A.rank
  have hsub : I ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
  rw [genWedderburn_def, svd_wedderburn_term_of_range_eq hD hI hX hY]
  conv_lhs => rw [svd_eq_sum_rankOneTerm hD]
  have hsplit : ∑ i ∈ S \ I, svdRankOneTerm D i + ∑ i ∈ I, svdRankOneTerm D i =
      ∑ i ∈ S, svdRankOneTerm D i := Finset.sum_sdiff hsub
  exact sub_eq_of_eq_add hsplit.symm

end SVDSubmatrices

/-! ### Part 2: Cancellation Remark (Remark 7.3) and Counterexamples (Examples 7.4–7.5) -/

section CancellationRemark

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

private lemma pinv_conjTranspose_mul_conjTranspose_of_rank_eq [DecidableEq m]
    {Y : Matrix m q R} (hY : Y.rank = Fintype.card m) :
    Yᴴ.pinv * Yᴴ = 1 := by
  have hYH : Yᴴ.rank = Fintype.card m := by
    rw [rank_conjTranspose_of_field, hY]
  have hUnit : IsUnit (Yᴴᴴ * Yᴴ) :=
    (isUnit_conjTranspose_mul_self_iff_rank_eq_card Yᴴ).mpr hYH
  have hInj : Function.Injective Yᴴ.mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective Yᴴ).mp hUnit
  rw [pinv_eq_of_mulVec_injective hInj, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Yᴴᴴ * Yᴴ) (isUnit_iff_isUnit_det (Yᴴᴴ * Yᴴ) |>.mp hUnit)

/-- **Remark 7.3, first cancellation identity.**
If $\mathrm{rank}(AX) = \mathrm{rank}(A)$ and $Y^*$ has full column rank
($\mathrm{rank}(Y) = m$), then
$$AX(Y^*AX)^+ = A(Y^*A)^+.$$ -/
theorem mul_pinv_conjTranspose_mul_eq_of_full_row_rank
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (hAX : (A * X).rank = A.rank) (hY : Y.rank = Fintype.card m) :
    A * X * (Yᴴ * A * X).pinv = A * (Yᴴ * A).pinv := by
  classical
  have hRangeAX : LinearMap.range (A * X).mulVecLin = LinearMap.range A.mulVecLin :=
    range_mulVecLin_mul_eq_of_rank_eq hAX
  have hRangeYAX : LinearMap.range (Yᴴ * A * X).mulVecLin = LinearMap.range (Yᴴ * A).mulVecLin := by
    rw [Matrix.mul_assoc, mulVecLin_mul Yᴴ (A * X), mulVecLin_mul Yᴴ A, LinearMap.range_comp,
      LinearMap.range_comp, hRangeAX]
  have hProj : (Yᴴ * A * X) * (Yᴴ * A * X).pinv = (Yᴴ * A) * (Yᴴ * A).pinv :=
    (range_mulVecLin_eq_iff_mul_pinv_eq (Yᴴ * A * X) (Yᴴ * A)).mp hRangeYAX
  have hLeft : Yᴴ.pinv * Yᴴ = 1 := pinv_conjTranspose_mul_conjTranspose_of_rank_eq hY
  have hMul := congrArg (Yᴴ.pinv * ·) hProj
  simpa only [← Matrix.mul_assoc, hLeft, Matrix.one_mul] using hMul

/-- **Remark 7.3, consequence for generalized Wedderburn reduction (left cancellation).**
Under $\mathrm{rank}(AX) = \mathrm{rank}(A)$ and $\mathrm{rank}(Y) = m$, the generalized
Wedderburn reduction by $(X, Y)$ coincides with reduction by $(I_n, Y)$. -/
theorem genWedderburn_eq_one_left_of_full_row_rank [DecidableEq n]
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (hAX : (A * X).rank = A.rank) (hY : Y.rank = Fintype.card m) :
    genWedderburn A X Y = genWedderburn A (1 : Matrix n n R) Y := by
  rw [genWedderburn_def, genWedderburn_def, Matrix.mul_one, Matrix.mul_one,
    mul_pinv_conjTranspose_mul_eq_of_full_row_rank hAX hY]

/-- **Remark 7.3, second cancellation identity.**
If $\mathrm{rank}(Y^*A) = \mathrm{rank}(A)$ and $X$ has full row rank ($\mathrm{rank}(X) = n$),
then
$$(Y^*AX)^+(Y^*A) = (AX)^+ A.$$ -/
theorem pinv_conjTranspose_mul_mul_eq_of_full_row_rank
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (hYA : (Yᴴ * A).rank = A.rank) (hX : X.rank = Fintype.card n) :
    (Yᴴ * A * X).pinv * (Yᴴ * A) = (A * X).pinv * A := by
  have hAY : (Aᴴ * Y).rank = Aᴴ.rank := by
    have h1 : (Aᴴ * Y).rank = (Yᴴ * A)ᴴ.rank := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h1, rank_conjTranspose_of_field, rank_conjTranspose_of_field, hYA]
  have hDual := mul_pinv_conjTranspose_mul_eq_of_full_row_rank hAY hX
  have hConj := congrArg conjTranspose hDual
  simp only [conjTranspose_mul, ← pinv_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc] at hConj
  simpa only [Matrix.mul_assoc] using hConj

/-- **Remark 7.3, consequence for generalized Wedderburn reduction (right cancellation).**
Under $\mathrm{rank}(Y^*A) = \mathrm{rank}(A)$ and $\mathrm{rank}(X) = n$, the generalized
Wedderburn reduction by $(X, Y)$ coincides with reduction by $(X, I_m)$. -/
theorem genWedderburn_eq_one_right_of_full_row_rank [DecidableEq m]
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (hYA : (Yᴴ * A).rank = A.rank) (hX : X.rank = Fintype.card n) :
    genWedderburn A X Y = genWedderburn A X (1 : Matrix m m R) := by
  rw [genWedderburn_def, genWedderburn_def, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_assoc (A * X), pinv_conjTranspose_mul_mul_eq_of_full_row_rank hYA hX,
    ← Matrix.mul_assoc]

end CancellationRemark

section Examples74And75

/-- The invertible $3 \times 3$ matrix $A$ of Example 7.4. -/
def ex74A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1; 2, 3, 2; 1, 1, 2]

/-- Definitional expansion of `ex74A`. -/
theorem ex74A_def : ex74A = !![(1 : ℝ), 2, 1; 2, 3, 2; 1, 1, 2] := by rfl

/-- The rank-2 matrix $Y \in \mathbb{R}^{3 \times 3}$ of Example 7.4. -/
def ex74Y : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 4, 1; 2, 5, 1; 3, 6, 1]

/-- Definitional expansion of `ex74Y`. -/
theorem ex74Y_def : ex74Y = !![(1 : ℝ), 4, 1; 2, 5, 1; 3, 6, 1] := by rfl

private def ex74AInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-4, 3, -1; 2, -1, 0; 1, -1, 1]

private def ex74G1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![40 / 1683, 4 / 1683, -4 / 561;
     -1169 / 1683, 388 / 1683, 173 / 561;
     1279 / 1683, -377 / 1683, -184 / 561]

private def ex74G2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-5426 / 38511, 1741 / 38511, 2389 / 38511;
     -25295 / 38511, 7882 / 38511, 11059 / 38511;
     34138 / 38511, -10400 / 38511, -14846 / 38511]

private def ex74ProjY : Matrix (Fin 3) (Fin 3) ℝ :=
  !![10 / 11, 1 / 11, -3 / 11;
     1 / 11, 10 / 11, 3 / 11;
     -3 / 11, 3 / 11, 2 / 11]

private def ex74Proj1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![32 / 153, 44 / 153, 44 / 153;
     44 / 153, 137 / 153, -16 / 153;
     44 / 153, -16 / 153, 137 / 153]

private def ex74Proj2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![797 / 3501, 1352 / 3501, 572 / 3501;
     1352 / 3501, 2825 / 3501, -286 / 3501;
     572 / 3501, -286 / 3501, 3380 / 3501]

private lemma ex74A_mul_inv : ex74A * ex74AInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74A, ex74AInv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74AInv_mul : ex74AInv * ex74A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74A, ex74AInv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma isUnit_ex74A : IsUnit ex74A :=
  ⟨⟨ex74A, ex74AInv, ex74A_mul_inv, ex74AInv_mul⟩, rfl⟩

private lemma rank_ex74A : ex74A.rank = 3 := by
  refine le_antisymm (by simpa using ex74A.rank_le_card_height) ?_
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := h1.symm
    _ = (ex74A * ex74AInv).rank := by rw [ex74A_mul_inv]
    _ ≤ ex74A.rank := rank_mul_le_left ex74A ex74AInv

private lemma rank_ex74A_mul_ex74A : (ex74A * ex74A).rank = 3 := by
  refine le_antisymm (by simpa using (ex74A * ex74A).rank_le_card_height) ?_
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hinv : (ex74A * ex74A) * (ex74AInv * ex74AInv) = 1 := by
    calc (ex74A * ex74A) * (ex74AInv * ex74AInv)
        = ex74A * (ex74A * ex74AInv) * ex74AInv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ex74A_mul_inv, Matrix.mul_one, ex74A_mul_inv]
  calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := h1.symm
    _ = ((ex74A * ex74A) * (ex74AInv * ex74AInv)).rank := by rw [hinv]
    _ ≤ (ex74A * ex74A).rank := rank_mul_le_left _ _

private lemma rank_ex74Y : ex74Y.rank = 2 := by
  let L : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 2, 1; 3, 1]
  let R : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 3, 1]
  let P : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 1, 0; 2, -1, 0]
  let Q : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 1]
  have hLR : ex74Y = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Y, L, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hPQ : P * ex74Y * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Y, P, Q, Matrix.mul_apply, Fin.sum_univ_three]
  refine le_antisymm ?_ ?_
  · calc ex74Y.rank = (L * R).rank := by rw [hLR]
      _ ≤ L.rank := rank_mul_le_left L R
      _ ≤ 2 := by simpa using L.rank_le_card_width
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := h1.symm
      _ = (P * ex74Y * Q).rank := by rw [hPQ]
      _ ≤ (P * ex74Y).rank := rank_mul_le_left (P * ex74Y) Q
      _ ≤ ex74Y.rank := rank_mul_le_right P ex74Y

private lemma range_ex74A_eq_range_one :
    LinearMap.range ex74A.mulVecLin =
      LinearMap.range (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin := by
  have htop1 : LinearMap.range ex74A.mulVecLin = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ⟨ex74AInv *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ex74A_mul_inv, one_mulVec]
  have htop2 : LinearMap.range (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop1, htop2]

private lemma ex74M1_eq :
    ex74Yᴴ * ex74A = !![8, 11, 11; 20, 29, 26; 4, 6, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74Y, ex74A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]

private lemma ex74M2_eq :
    ex74Yᴴ * ex74A * ex74A = !![41, 60, 52; 104, 153, 130; 21, 31, 26] := by
  rw [ex74M1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74A, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74M1_mul_G1 : (ex74Yᴴ * ex74A) * ex74G1 = ex74ProjY := by
  rw [ex74M1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74G1, ex74ProjY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74G1_mul_M1 : ex74G1 * (ex74Yᴴ * ex74A) = ex74Proj1 := by
  rw [ex74M1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74G1, ex74Proj1, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74_pinv_M1 : (ex74Yᴴ * ex74A).pinv = ex74G1 := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [ex74M1_mul_G1, ex74M1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74ProjY, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [ex74G1_mul_M1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Proj1, ex74G1, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [ex74M1_mul_G1, IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74ProjY, Matrix.conjTranspose_apply]
  · rw [ex74G1_mul_M1, IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Proj1, Matrix.conjTranspose_apply]

private lemma ex74M2_mul_G2 : (ex74Yᴴ * ex74A * ex74A) * ex74G2 = ex74ProjY := by
  rw [ex74M2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74G2, ex74ProjY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74G2_mul_M2 : ex74G2 * (ex74Yᴴ * ex74A * ex74A) = ex74Proj2 := by
  rw [ex74M2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74G2, ex74Proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74_pinv_M2 : (ex74Yᴴ * ex74A * ex74A).pinv = ex74G2 := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [ex74M2_mul_G2, ex74M2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74ProjY, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [ex74G2_mul_M2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Proj2, ex74G2, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [ex74M2_mul_G2, IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74ProjY, Matrix.conjTranspose_apply]
  · rw [ex74G2_mul_M2, IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ex74Proj2, Matrix.conjTranspose_apply]

private lemma ex74A_sq_eq :
    ex74A * ex74A = !![6, 9, 7; 10, 15, 12; 5, 7, 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex74A, Matrix.mul_apply, Fin.sum_univ_three]

private lemma ex74_cancel_ne :
    ex74A * ex74A * (ex74Yᴴ * ex74A * ex74A).pinv ≠ ex74A * (ex74Yᴴ * ex74A).pinv := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [ex74_pinv_M2, ex74_pinv_M1, ex74A_sq_eq] at h00
  norm_num [ex74A, ex74G1, ex74G2, Matrix.mul_apply, Fin.sum_univ_three] at h00

private lemma ex74_genWedderburn_ne :
    genWedderburn ex74A ex74A ex74Y ≠
      genWedderburn ex74A (1 : Matrix (Fin 3) (Fin 3) ℝ) ex74Y := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [genWedderburn_def, genWedderburn_def, Matrix.mul_one, Matrix.mul_one,
    ex74_pinv_M2, ex74_pinv_M1, Matrix.mul_assoc ex74A ex74G1, ex74G1_mul_M1,
    ex74A_sq_eq, ex74M1_eq] at h00
  norm_num [ex74A, ex74G2, ex74Proj1, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at h00

/-- **Example 7.4 (`best_rank.tex`).**
For $A = X = \begin{bmatrix} 1 & 2 & 1 \\ 2 & 3 & 2 \\ 1 & 1 & 2 \end{bmatrix}$ and
$Y = \begin{bmatrix} 1 & 4 & 1 \\ 2 & 5 & 1 \\ 3 & 6 & 1 \end{bmatrix}$ over $\mathbb{R}$,
we have $\mathrm{rank}(A) = \mathrm{rank}(AX) = 3$, $\mathrm{rank}(Y) = 2$ (not full row rank),
and $\mathcal{C}(X) = \mathcal{C}(I_3)$, yet
$$AX(Y^*AX)^+ \neq A(Y^*A)^+ \quad\text{and}\quad
  \mathrm{genWedderburn}(A, X, Y) \neq \mathrm{genWedderburn}(A, I_3, Y).$$ -/
theorem example_cancel_fails_without_full_rank :
    let A := ex74A
    let Y := ex74Y
    let X := ex74A
    A.rank = 3 ∧ (A * X).rank = 3 ∧ Y.rank = 2 ∧
      LinearMap.range X.mulVecLin =
        LinearMap.range (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin ∧
      A * X * (Yᴴ * A * X).pinv ≠ A * (Yᴴ * A).pinv ∧
      genWedderburn A X Y ≠ genWedderburn A (1 : Matrix (Fin 3) (Fin 3) ℝ) Y :=
  ⟨rank_ex74A, rank_ex74A_mul_ex74A, rank_ex74Y, range_ex74A_eq_range_one,
    ex74_cancel_ne, ex74_genWedderburn_ne⟩

/-- **Example 7.5, column-space non-invariance in $X$ (`best_rank.tex`).**
There exist $3 \times 3$ real matrices $A, X, X', Y$ with $\mathcal{C}(X) = \mathcal{C}(X')$
such that the generalized Wedderburn reductions of $A$ by $(X, Y)$ and $(X', Y)$ differ. -/
theorem example_genWedderburn_not_determined_by_range_X :
    ∃ A X X' Y : Matrix (Fin 3) (Fin 3) ℝ,
      LinearMap.range X.mulVecLin = LinearMap.range X'.mulVecLin ∧
        genWedderburn A X Y ≠ genWedderburn A X' Y :=
  ⟨ex74A, ex74A, 1, ex74Y, range_ex74A_eq_range_one, ex74_genWedderburn_ne⟩

/-- **Example 7.5, column-space non-invariance in $Y$ (`best_rank.tex`).**
By conjugate-transpose symmetry of `genWedderburn`, there exist $3 \times 3$ real matrices
$A, X, Y, Y'$ with $\mathcal{C}(Y) = \mathcal{C}(Y')$ such that the generalized Wedderburn
reductions of $A$ by $(X, Y)$ and $(X, Y')$ differ. -/
theorem example_genWedderburn_not_determined_by_range_Y :
    ∃ A X Y Y' : Matrix (Fin 3) (Fin 3) ℝ,
      LinearMap.range Y.mulVecLin = LinearMap.range Y'.mulVecLin ∧
        genWedderburn A X Y ≠ genWedderburn A X Y' := by
  refine ⟨ex74Aᴴ, ex74Y, ex74A, 1, range_ex74A_eq_range_one, ?_⟩
  intro h
  have hct := congrArg conjTranspose h
  rw [genWedderburn_conjTranspose, genWedderburn_conjTranspose, conjTranspose_conjTranspose] at hct
  exact ex74_genWedderburn_ne hct

private lemma ex75_genWedderburn_Y_conjTranspose_ne :
    genWedderburn ex74A (1 : Matrix (Fin 3) (Fin 3) ℝ) (ex74Aᴴ * ex74Y) ≠
      genWedderburn ex74A (1 : Matrix (Fin 3) (Fin 3) ℝ) ex74Y := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hY' : (ex74Aᴴ * ex74Y)ᴴ = ex74Yᴴ * ex74A := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [genWedderburn_def, genWedderburn_def, hY'] at h00
  simp only [Matrix.mul_one] at h00
  rw [Matrix.mul_assoc ex74A (ex74Yᴴ * ex74A * ex74A).pinv, ex74_pinv_M2, ex74G2_mul_M2,
    Matrix.mul_assoc ex74A (ex74Yᴴ * ex74A).pinv, ex74_pinv_M1, ex74G1_mul_M1] at h00
  norm_num [ex74A, ex74Proj1, ex74Proj2, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at h00

/-- **Example 7.5, row-space ($\mathcal{C}(Y^*)$) non-invariance in $Y$ (`best_rank.tex`).**
There exist $3 \times 3$ real matrices $A, X, Y, Y'$ with $\mathcal{C}(Y^*) = \mathcal{C}((Y')^*)$
such that the generalized Wedderburn reductions of $A$ by $(X, Y)$ and $(X, Y')$ differ. -/
theorem example_genWedderburn_not_determined_by_range_Y_conjTranspose :
    ∃ A X Y Y' : Matrix (Fin 3) (Fin 3) ℝ,
      LinearMap.range Yᴴ.mulVecLin = LinearMap.range Y'ᴴ.mulVecLin ∧
        genWedderburn A X Y ≠ genWedderburn A X Y' := by
  refine ⟨ex74A, 1, ex74Aᴴ * ex74Y, ex74Y, ?_, ex75_genWedderburn_Y_conjTranspose_ne⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, mulVecLin_mul, LinearMap.range_comp,
    range_ex74A_eq_range_one]
  have htop : LinearMap.range (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ ⟨v, by simp⟩
  rw [htop, Submodule.map_top]

/-- **Example 7.5, invertible-factor formulation (`best_rank.tex`).**
With invertible $3 \times 3$ matrices $A, X, G$ and rank-2 $Y$ (respectively invertible $A', Y', G'$
and rank-2 $X'$), all four perturbations $X \mapsto XG$, $X \mapsto GX$, $Y \mapsto G^*Y$, and
$Y' \mapsto Y'G'$ change the generalized Wedderburn reduction while preserving the corresponding
column or row spaces. -/
theorem example_genWedderburn_range_noninvariance :
    (∃ A X G Y : Matrix (Fin 3) (Fin 3) ℝ,
        IsUnit A ∧ IsUnit X ∧ IsUnit G ∧ Y.rank = 2 ∧
          genWedderburn A (X * G) Y ≠ genWedderburn A X Y ∧
          genWedderburn A (G * X) Y ≠ genWedderburn A X Y ∧
          genWedderburn A X (Gᴴ * Y) ≠ genWedderburn A X Y) ∧
    (∃ A Y G X : Matrix (Fin 3) (Fin 3) ℝ,
        IsUnit A ∧ IsUnit Y ∧ IsUnit G ∧ X.rank = 2 ∧
          genWedderburn A X (Y * G) ≠ genWedderburn A X Y) := by
  refine ⟨⟨ex74A, 1, ex74A, ex74Y, isUnit_ex74A, isUnit_one, isUnit_ex74A, rank_ex74Y, ?_, ?_, ?_⟩,
    ⟨ex74Aᴴ, 1, ex74A, ex74Y, ?_, isUnit_one, isUnit_ex74A, rank_ex74Y, ?_⟩⟩
  · simpa only [Matrix.one_mul] using ex74_genWedderburn_ne
  · simpa only [Matrix.mul_one] using ex74_genWedderburn_ne
  · exact ex75_genWedderburn_Y_conjTranspose_ne
  · refine ⟨⟨ex74Aᴴ, ex74AInvᴴ, ?_, ?_⟩, rfl⟩
    · rw [← conjTranspose_mul, ex74AInv_mul, conjTranspose_one]
    · rw [← conjTranspose_mul, ex74A_mul_inv, conjTranspose_one]
  · rw [Matrix.one_mul]
    intro h
    have hct := congrArg conjTranspose h
    rw [genWedderburn_conjTranspose, genWedderburn_conjTranspose,
      conjTranspose_conjTranspose] at hct
    exact ex74_genWedderburn_ne hct

end Examples74And75

end Papers.arxiv_2406_03992
