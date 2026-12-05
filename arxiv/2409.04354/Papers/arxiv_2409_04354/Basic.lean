module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, John Urschel, "On the
   Frobenius norm of the inverse of a non-negative matrix", arXiv:2409.04354 (v1),
   https://arxiv.org/abs/2409.04354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Positivity

/-!
# Basic Definitions, Norm Bridges, and Section 1 Proposition (`arXiv:2409.04354`)

Foundational definitions, matrix norm inequalities, Hadamard and $S$-matrix characterizations,
Section 1 Cauchy--Schwarz lower bound on $\|A^{-1}\|_F$, $[0, 1]^n$ quadratic maximization helper,
and explicit combinatorial witnesses from Section 1 of Elsa Frankel and John Urschel,
*On the Frobenius Norm of the Inverse of a Non-Negative Matrix*
(`arXiv:2409.04354v1`).

## Main declarations

* **Norm and Frobenius bridges (`Papers.arxiv_2409_04354`)**:
  `frobenius_norm_sq_eq_sum_sq`, `maxNorm_le_frobenius_norm`,
  `frobenius_norm_le_card_mul_maxNorm`, `maxNorm_pos_of_ne_zero`,
  `isUnit_smul_and_inv`, `exists_abs_apply_eq_maxNorm`.
* **Real Hadamard and $S$-matrix predicates (`Papers.arxiv_2409_04354`)**:
  `isHadamard_real_iff`, `IsSMatrix`, `isSMatrix_iff`,
  `IsSMatrix.nonneg`, `IsSMatrix.isUnit`, `IsSMatrix.odd_card`,
  `IsSMatrix.maxNorm_eq_one`, `IsSMatrix.frobenius_norm_inv`.
* **Section 1 Proposition and quadratic maximization (`Papers.arxiv_2409_04354`)**:
  `inv_maxNorm_le_frobenius_norm_inv`, `sum_sq_sub_sq_sum_le_max_binary`.
* **Concrete witnesses (`Papers.arxiv_2409_04354`)**:
  `isSMatrix_one_fin1`, `isSMatrix_complement_fin3`,
  `not_isSMatrix_one_fin2`, `isHadamard_fin2_witness`.

## Source correspondence

* `arXiv:2409.04354v1`:
  - Section 1, paragraph 1 (line 156): Frobenius norm, max norm, norm comparison inequalities,
    real Hadamard matrices, and combinatorial $S$-matrices (`maxNorm_le_frobenius_norm`,
    `frobenius_norm_le_card_mul_maxNorm`, `isHadamard_real_iff`, `IsSMatrix`).
  - Section 1, Proposition 1.1 (lines 158--166): Cauchy--Schwarz lower bound
    $\|A^{-1}\|_F \ge \|A\|_{\max}^{-1}$ with equality characterization
    (`inv_maxNorm_le_frobenius_norm_inv`).
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Norm and Frobenius bridges -/

section NormBridges

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Comparison $\|A\|_{\max} \le \|A\|_F$ between the entrywise max norm and the Frobenius norm
(source Section 1, line 156). -/
theorem maxNorm_le_frobenius_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    Matrix.maxNorm A ≤ ‖A‖ := by
  rw [Matrix.maxNorm_le_iff (norm_nonneg A)]
  intro i j
  rw [← Real.norm_eq_abs]
  exact Matrix.norm_apply_le_frobenius_norm A i j

/-- Upper bound $\|A\|_F \le |\iota| \|A\|_{\max}$ relating the Frobenius norm and the entrywise
max norm on square matrices (source Section 1, line 156). -/
theorem frobenius_norm_le_card_mul_maxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * Matrix.maxNorm A := by
  have hmax_nn : 0 ≤ Matrix.maxNorm A := Matrix.maxNorm_nonneg A
  have hsq : ‖A‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * Matrix.maxNorm A) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    calc
      ∑ i : ι, ∑ j : ι, A i j ^ 2
        ≤ ∑ _i : ι, ∑ _j : ι, Matrix.maxNorm A ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (A i j), Matrix.abs_apply_le_maxNorm A i j])
            (Matrix.abs_apply_le_maxNorm A i j)
      _ = ((Fintype.card ι : ℝ) * Matrix.maxNorm A) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact (sq_le_sq₀ (norm_nonneg A) (by positivity)).mp hsq

/-- A nonzero finite matrix has strictly positive entrywise max norm. -/
theorem maxNorm_pos_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : A ≠ 0) : 0 < Matrix.maxNorm A :=
  lt_of_le_of_ne (Matrix.maxNorm_nonneg A) fun h ↦
    hA ((Matrix.maxNorm_eq_zero_iff A).mp h.symm)

/-- Scaling an invertible real square matrix by a nonzero scalar preserves invertibility and
rescales the inverse by `c⁻¹`. -/
theorem isUnit_smul_and_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsUnit (c • A) ∧ (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A hdet]
  have hmul' : (c⁻¹ • A⁻¹) * (c • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]
  exact ⟨⟨⟨c • A, c⁻¹ • A⁻¹, hmul, hmul'⟩, rfl⟩, Matrix.inv_eq_right_inv hmul⟩

/-- On nonempty finite index types, the entrywise max norm is attained at some entry `(i, j)`. -/
theorem exists_abs_apply_eq_maxNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    ∃ i j, |A i j| = Matrix.maxNorm A := by
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × κ))
    (fun p ↦ |A p.1 p.2|) Finset.univ_nonempty
  refine ⟨i, j, le_antisymm (Matrix.abs_apply_le_maxNorm A i j) ?_⟩
  rw [Matrix.maxNorm_le_iff (abs_nonneg (A i j))]
  exact fun i' j' ↦ hmax (i', j') (Finset.mem_univ _)

end NormBridges

/-! ### Real Hadamard matrices and combinatorial S-matrices -/

section HadamardAndSMatrix

/-- Characterization of real Hadamard matrices as `±1` square matrices satisfying
`Aᵀ * A = n • 1` (source Section 1, line 156). -/
theorem isHadamard_real_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.IsHadamard ↔
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ Aᵀ * A = (Fintype.card ι : ℝ) • 1 := by
  constructor
  · intro hA
    refine ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j), ?_⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul
  · rintro ⟨hentry, hmul⟩
    have hu : ∀ i j, A i j ∈ unitary ℝ := fun i j ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hentry i j)
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨hu, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have hcard : IsRegular (Fintype.card ι : ℝ) :=
        (Ne.isUnit (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).isRegular
      have hAT : Aᵀ.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose
        (fun i j ↦ hu j i)
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
          using hmul)
        hcard
      exact hAT.transpose

/-- A combinatorial $S$-matrix over a finite index type `ι` with $n = |\iota|$: a `{0, 1}`-valued
square matrix satisfying $A^T A = \frac{n + 1}{4}(I + \mathbf{1}\mathbf{1}^T)$
(source Section 1, line 156). -/
@[mk_iff]
structure IsSMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop where
  /-- Every entry of `A` is either `0` or `1`. -/
  apply_eq_zero_or_one (i j : ι) : A i j = 0 ∨ A i j = 1
  /-- Gram relation `Aᵀ * A = ((card ι + 1) / 4) • (1 + vecMulVec 1 1)`. -/
  transpose_mul_self :
    Aᵀ * A = ((Fintype.card ι + 1 : ℝ) / 4) • (1 + Matrix.vecMulVec (1 : ι → ℝ) 1)

/-- Every entry of a combinatorial $S$-matrix is nonnegative. -/
theorem IsSMatrix.nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsSMatrix A) (i j : ι) : 0 ≤ A i j := by
  rcases hA.apply_eq_zero_or_one i j with h | h <;> simp [h]

private noncomputable def sMatrixGramInv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ :=
  (4 / (Fintype.card ι + 1 : ℝ)) •
    (1 - (Fintype.card ι + 1 : ℝ)⁻¹ • Matrix.vecMulVec (1 : ι → ℝ) 1)

private lemma sMatrix_gram_mul_inv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (((Fintype.card ι + 1 : ℝ) / 4) • (1 + Matrix.vecMulVec (1 : ι → ℝ) 1)) *
      sMatrixGramInv ι = 1 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : n + 1 ≠ 0 := by positivity
  set J : Matrix ι ι ℝ := Matrix.vecMulVec (1 : ι → ℝ) 1
  have hJJ : J * J = n • J := by
    rw [Matrix.vecMulVec_mul_vecMulVec, _root_.one_dotProduct_one, Matrix.vecMulVec_smul]
  have hprod : (1 + J) * (1 - (n + 1)⁻¹ • J) = 1 := by
    calc
      (1 + J) * (1 - (n + 1)⁻¹ • J)
        = (1 + J) * 1 - (1 + J) * ((n + 1)⁻¹ • J) := Matrix.mul_sub _ _ _
      _ = 1 + J - (n + 1)⁻¹ • ((1 + J) * J) := by rw [Matrix.mul_one, Matrix.mul_smul]
      _ = 1 + J - (n + 1)⁻¹ • (J + n • J) := by rw [Matrix.add_mul, Matrix.one_mul, hJJ]
      _ = 1 + (1 - (n + 1)⁻¹ - (n + 1)⁻¹ * n) • J := by
          simp only [smul_add, smul_smul, sub_smul, one_smul]
          abel
      _ = 1 := by
          have hcoeff : 1 - (n + 1)⁻¹ - (n + 1)⁻¹ * n = 0 := by
            field_simp
            ring
          rw [hcoeff, zero_smul, add_zero]
  rw [sMatrixGramInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]
  have hscalar : (n + 1) / 4 * (4 / (n + 1)) = 1 := by field_simp
  rw [hscalar, one_smul]

/-- Every combinatorial $S$-matrix on a finite index type is invertible. -/
theorem IsSMatrix.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsSMatrix A) : IsUnit A := by
  have hmul : (sMatrixGramInv ι * Aᵀ) * A = 1 := by
    rw [Matrix.mul_assoc, hA.transpose_mul_self]
    have hcomm : sMatrixGramInv ι * (((Fintype.card ι + 1 : ℝ) / 4) •
        ((1 : Matrix ι ι ℝ) + Matrix.vecMulVec (1 : ι → ℝ) 1)) = 1 := by
      have h := sMatrix_gram_mul_inv ι
      have hsymm1 : (((Fintype.card ι + 1 : ℝ) / 4) •
          ((1 : Matrix ι ι ℝ) + Matrix.vecMulVec (1 : ι → ℝ) 1))ᵀ =
          ((Fintype.card ι + 1 : ℝ) / 4) •
            ((1 : Matrix ι ι ℝ) + Matrix.vecMulVec (1 : ι → ℝ) 1) := by
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_vecMulVec]
      have hsymm2 : (sMatrixGramInv ι)ᵀ = sMatrixGramInv ι := by
        rw [sMatrixGramInv, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_smul, Matrix.transpose_vecMulVec]
      have hT := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, hsymm1, hsymm2, Matrix.transpose_one] at hT
      exact hT
    exact hcomm
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_left_inverse hmul)

/-- Any combinatorial $S$-matrix on a nonempty index type has odd dimension. -/
theorem IsSMatrix.odd_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsSMatrix A) : Odd (Fintype.card ι) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hdiag := congrFun (congrFun hA.transpose_mul_self j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, smul_eq_mul] at hdiag
  let k : ℕ := (Finset.univ.filter fun i : ι ↦ A i j = 1).card
  have hsum : (∑ i : ι, A i j * A i j) = k := by
    have hterm : ∀ i : ι, A i j * A i j = if A i j = 1 then 1 else 0 := fun i ↦ by
      rcases hA.apply_eq_zero_or_one i j with h | h <;> simp [h]
    simp_rw [hterm, Finset.sum_boole]
    rfl
  rw [hsum] at hdiag
  have hk2 : 2 * k = Fintype.card ι + 1 := by
    have hR : (2 * k : ℝ) = (Fintype.card ι + 1 : ℝ) := by
      linarith
    exact_mod_cast hR
  refine ⟨k - 1, ?_⟩
  omega

/-- Every combinatorial $S$-matrix on a nonempty finite index type has entrywise max norm `1`. -/
theorem IsSMatrix.maxNorm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsSMatrix A) : Matrix.maxNorm A = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxNorm_le_iff zero_le_one]
    intro i j
    rcases hA.apply_eq_zero_or_one i j with h | h <;> simp [h]
  · obtain ⟨j⟩ := ‹Nonempty ι›
    have hdiag := congrFun (congrFun hA.transpose_mul_self j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, smul_eq_mul] at hdiag
    have hpos : (0 : ℝ) < ∑ i : ι, A i j * A i j := by
      rw [hdiag]
      positivity
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have h1 : A i j = 1 := by
      rcases hA.apply_eq_zero_or_one i j with h | h
      · exact absurd (by simp [h]) hi
      · exact h
    calc
      (1 : ℝ) = |A i j| := by simp [h1]
      _ ≤ Matrix.maxNorm A := Matrix.abs_apply_le_maxNorm A i j

/-- Frobenius norm of the inverse of a combinatorial $S$-matrix on a nonempty finite index type
with $n = |\iota|$: $\|A^{-1}\|_F = \frac{2n}{n+1}$. -/
theorem IsSMatrix.frobenius_norm_inv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsSMatrix A) :
    ‖A⁻¹‖ = (2 * Fintype.card ι : ℝ) / (Fintype.card ι + 1) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : 0 < n + 1 := by positivity
  have hgram_inv : (Aᵀ * A)⁻¹ = sMatrixGramInv ι := by
    rw [hA.transpose_mul_self]
    exact Matrix.inv_eq_right_inv (sMatrix_gram_mul_inv ι)
  have hnorm_sq : ‖A⁻¹‖ ^ 2 = (Aᵀ * A)⁻¹.trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm,
      Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev]
  have htrace : (sMatrixGramInv ι).trace = (2 * n / (n + 1)) ^ 2 := by
    rw [sMatrixGramInv, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_smul, Matrix.trace_vecMulVec, _root_.one_dotProduct_one, smul_eq_mul,
      smul_eq_mul]
    change 4 / (n + 1) * (n - (n + 1)⁻¹ * n) = (2 * n / (n + 1)) ^ 2
    field_simp
    ring
  have hsq : ‖A⁻¹‖ ^ 2 = ((2 * Fintype.card ι : ℝ) / (Fintype.card ι + 1)) ^ 2 := by
    rw [hnorm_sq, hgram_inv, htrace]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end HadamardAndSMatrix

/-! ### Section 1 Proposition and quadratic maximization helper -/

section SectionOneProp

private lemma isHadamard_norm_inv {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHadamard) :
    IsUnit H ∧ Matrix.maxNorm H = 1 ∧ ‖H⁻¹‖ = 1 := by
  rw [isHadamard_real_iff] at hH
  rcases hH with ⟨hpm, hgram⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hleft : ((n : ℝ)⁻¹ • Hᵀ) * H = 1 := by
    rw [Matrix.smul_mul, hgram, Fintype.card_fin, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hunit : IsUnit H :=
    (Matrix.isUnit_iff_isUnit_det H).mpr (Matrix.isUnit_det_of_left_inverse hleft)
  have hinv : H⁻¹ = (n : ℝ)⁻¹ • Hᵀ := Matrix.inv_eq_left_inv hleft
  have hmax : Matrix.maxNorm H = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.maxNorm_le_iff zero_le_one]
      intro i j
      rcases hpm i j with h | h <;> simp [h]
    · let i0 : Fin n := ⟨0, hn⟩
      have h0 : |H i0 i0| = 1 := by rcases hpm i0 i0 with h | h <;> simp [h]
      exact h0 ▸ Matrix.abs_apply_le_maxNorm H i0 i0
  have hnormH_sq : ‖H‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hsq1 : ∀ i j : Fin n, H i j ^ 2 = 1 := fun i j ↦ by
      rcases hpm i j with h | h <;> simp [h]
    simp_rw [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hnormH : ‖H‖ = n := (sq_eq_sq₀ (norm_nonneg H) hn_pos.le).mp hnormH_sq
  have hnormInv : ‖H⁻¹‖ = 1 := by
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), frobenius_norm_transpose,
      hnormH, inv_mul_cancel₀ hn_pos.ne']
  exact ⟨hunit, hmax, hnormInv⟩

/-- For any nonsingular `n × n` real matrix `A`, $\|A^{-1}\|_F \ge \|A\|_{\max}^{-1}$, with
equality if and only if $A$ is a nonzero scalar multiple of a Hadamard matrix
(source Section 1, lines 158--166). -/
theorem inv_maxNorm_le_frobenius_norm_inv (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) :
    (Matrix.maxNorm A)⁻¹ ≤ ‖A⁻¹‖ ∧
      (‖A⁻¹‖ = (Matrix.maxNorm A)⁻¹ ↔
        ∃ c : ℝ, c ≠ 0 ∧ ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHadamard ∧ A = c • H) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) ℝ) := inferInstance
    have hmax0 : Matrix.maxNorm A = 0 := by
      rw [Subsingleton.elim A 0, Matrix.maxNorm_zero]
    have hinv0 : ‖A⁻¹‖ = 0 := by
      rw [Subsingleton.elim A⁻¹ 0, norm_zero]
    refine ⟨by rw [hmax0, hinv0, _root_.inv_zero],
      ⟨fun _ ↦ ⟨1, one_ne_zero, 1, ?_, Subsingleton.elim _ _⟩,
      fun _ ↦ by rw [hmax0, hinv0, _root_.inv_zero]⟩⟩
    rw [isHadamard_real_iff]
    exact ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hAne : A ≠ 0 := by
      rintro rfl
      have h01 : (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa only [hA.unit_spec, Matrix.zero_mul] using hA.unit.mul_inv
      let i0 : Fin n := ⟨0, hn⟩
      have h01e := congrFun (congrFun h01 i0) i0
      simp at h01e
    have hm_pos : 0 < Matrix.maxNorm A := maxNorm_pos_of_ne_zero hAne
    set m : ℝ := Matrix.maxNorm A
    set A₀ : Matrix (Fin n) (Fin n) ℝ := m⁻¹ • A
    have hm0 : Matrix.maxNorm A₀ = 1 := by
      rw [Matrix.maxNorm_smul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_cancel₀ hm_pos.ne']
    obtain ⟨hA₀_unit, hA₀_inv⟩ := isUnit_smul_and_inv (inv_ne_zero hm_pos.ne') hA
    rw [inv_inv] at hA₀_inv
    have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀_unit
    have hinner : ⟪A₀ᵀ, A₀⁻¹⟫_ℝ = n := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, Matrix.mul_nonsing_inv A₀ hA₀_det, Matrix.trace_one,
        Fintype.card_fin]
    have hA₀_norm : ‖A₀‖ ≤ n := by
      simpa only [Fintype.card_fin, hm0, mul_one] using frobenius_norm_le_card_mul_maxNorm A₀
    have hA₀_inv_norm : ‖A₀⁻¹‖ = m * ‖A⁻¹‖ := by
      rw [hA₀_inv, norm_smul, Real.norm_of_nonneg hm_pos.le]
    have hcs : (n : ℝ) ≤ ‖A₀ᵀ‖ * ‖A₀⁻¹‖ := hinner ▸ real_inner_le_norm A₀ᵀ A₀⁻¹
    have hchain : (n : ℝ) ≤ n * (m * ‖A⁻¹‖) := by
      calc
        (n : ℝ) ≤ ‖A₀‖ * ‖A₀⁻¹‖ := by simpa only [frobenius_norm_transpose] using hcs
        _ ≤ n * ‖A₀⁻¹‖ := mul_le_mul_of_nonneg_right hA₀_norm (norm_nonneg _)
        _ = n * (m * ‖A⁻¹‖) := by rw [hA₀_inv_norm]
    have hmul_ge : 1 ≤ m * ‖A⁻¹‖ := by nlinarith
    have hineq : m⁻¹ ≤ ‖A⁻¹‖ := by rwa [inv_le_iff_one_le_mul₀ hm_pos, mul_comm]
    refine ⟨hineq, ⟨fun heq ↦ ?_, ?_⟩⟩
    · refine ⟨m, hm_pos.ne', A₀, ?_, ?_⟩
      · have hA₀_inv_one : ‖A₀⁻¹‖ = 1 := by rw [hA₀_inv_norm, heq, mul_inv_cancel₀ hm_pos.ne']
        have hnormA₀_eq : ‖A₀‖ = n := by
          have hge : (n : ℝ) ≤ ‖A₀‖ := by
            simpa only [frobenius_norm_transpose, hA₀_inv_one, mul_one] using hcs
          exact le_antisymm hA₀_norm hge
        have hpm : ∀ i j : Fin n, A₀ i j = 1 ∨ A₀ i j = -1 := by
          have hdiff_sum : ∑ i : Fin n, ∑ j : Fin n, (1 - A₀ i j ^ 2) = 0 := by
            have hsq : ‖A₀‖ ^ 2 = (n : ℝ) ^ 2 := by rw [hnormA₀_eq]
            rw [frobenius_norm_sq_eq_sum_sq] at hsq
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            linarith [hsq]
          have hdiff_nn : ∀ i j : Fin n, 0 ≤ 1 - A₀ i j ^ 2 := fun i j ↦ by
            have hij : |A₀ i j| ≤ 1 := hm0 ▸ Matrix.abs_apply_le_maxNorm A₀ i j
            nlinarith [sq_abs (A₀ i j), abs_nonneg (A₀ i j)]
          have hrow_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
              ∑ j : Fin n, (1 - A₀ i j ^ 2) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ hdiff_nn i j).mp hdiff_sum
          intro i j
          have hcol_zero : 1 - A₀ i j ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hdiff_nn i j').mp
              (hrow_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
          exact sq_eq_one_iff.mp (by linarith)
        have hdiff_sum : ∑ i : Fin n, ∑ j : Fin n, (A₀ j i - (n : ℝ) * A₀⁻¹ i j) ^ 2 = 0 := by
          have h1 := frobenius_norm_sq_eq_sum_sq A₀ᵀ
          have h2 := frobenius_norm_sq_eq_sum_sq A₀⁻¹
          have h3 := frobenius_real_inner_eq_sum_mul A₀ᵀ A₀⁻¹
          rw [frobenius_norm_transpose, hnormA₀_eq] at h1
          rw [hA₀_inv_one, one_pow] at h2
          rw [hinner] at h3
          have hexp : ∑ i : Fin n, ∑ j : Fin n, (A₀ j i - (n : ℝ) * A₀⁻¹ i j) ^ 2 =
              (∑ i : Fin n, ∑ j : Fin n, A₀ᵀ i j ^ 2) -
                2 * (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A₀ᵀ i j * A₀⁻¹ i j) +
                (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, A₀⁻¹ i j ^ 2) := by
            simp_rw [Matrix.transpose_apply, sub_sq, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          rw [hexp, ← h1, ← h2, ← h3]
          ring
        have hcollinear : A₀ᵀ = (n : ℝ) • A₀⁻¹ := by
          have hrow0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
              ∑ j : Fin n, (A₀ j i - (n : ℝ) * A₀⁻¹ i j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hdiff_sum
          ext i j
          have hcol0 : (A₀ j i - (n : ℝ) * A₀⁻¹ i j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp
              (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
          simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero] using
            sq_eq_zero_iff.mp hcol0
        have hgram : A₀ᵀ * A₀ = (n : ℝ) • 1 := by
          calc
            A₀ᵀ * A₀ = ((n : ℝ) • A₀⁻¹) * A₀ := by rw [hcollinear]
            _ = (n : ℝ) • (A₀⁻¹ * A₀) := Matrix.smul_mul _ _ _
            _ = (n : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul A₀ hA₀_det]
        rw [isHadamard_real_iff, Fintype.card_fin]
        exact ⟨hpm, hgram⟩
      · simp only [A₀, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    · rintro ⟨c, hc, H, hH, hAeq⟩
      obtain ⟨hH_unit, hH_max, hH_normInv⟩ := isHadamard_norm_inv hn hH
      obtain ⟨_, hinv⟩ := isUnit_smul_and_inv hc hH_unit
      dsimp only [m]
      rw [hAeq, hinv, norm_smul, Real.norm_eq_abs, hH_normInv, mul_one, Matrix.maxNorm_smul,
        hH_max, mul_one, abs_inv]

/-- Coordinate-convexity maximization on $[0, 1]^n$: for $b < a$, the quadratic form
$a \sum_j x_j^2 - b (\sum_j x_j)^2$ on $[0, 1]^n$ attains a larger or equal value at some binary
vector $y \in \{0, 1\}^n$, with strict inequality whenever $x \notin \{0, 1\}^n$. -/
theorem sum_sq_sub_sq_sum_le_max_binary {n : ℕ} (a b : ℝ) (hab : b < a) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ y : Fin n → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧
      a * (∑ j, x j ^ 2) - b * (∑ j, x j) ^ 2 ≤ a * (∑ j, y j ^ 2) - b * (∑ j, y j) ^ 2 ∧
      ((∃ j, x j ≠ 0 ∧ x j ≠ 1) →
        a * (∑ j, x j ^ 2) - b * (∑ j, x j) ^ 2 < a * (∑ j, y j ^ 2) - b * (∑ j, y j) ^ 2) := by
  let q : (Fin n → ℝ) → ℝ := fun z ↦ a * (∑ j, z j ^ 2) - b * (∑ j, z j) ^ 2
  have hstep : ∀ (z : Fin n → ℝ) (j : Fin n), 0 ≤ z j → z j ≤ 1 → z j ≠ 0 → z j ≠ 1 →
      q z < max (q (Function.update z j 0)) (q (Function.update z j 1)) := by
    intro z j h0 h1 hne0 hne1
    let S : ℝ := ∑ k ∈ Finset.univ.erase j, z k
    let Q : ℝ := ∑ k ∈ Finset.univ.erase j, z k ^ 2
    have hz_sum : ∑ k, z k = z j + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hz_sq : ∑ k, z k ^ 2 = z j ^ 2 + Q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hy0_sum : ∑ k, Function.update z j 0 k = S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hy0_sq : ∑ k, Function.update z j 0 k ^ 2 = Q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
        zero_pow two_ne_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hy1_sum : ∑ k, Function.update z j 1 k = 1 + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hy1_sq : ∑ k, Function.update z j 1 k ^ 2 = 1 + Q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, one_pow]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hq_id : q z = (1 - z j) * q (Function.update z j 0) + z j * q (Function.update z j 1) -
        (a - b) * z j * (1 - z j) := by
      simp only [q, hz_sum, hz_sq, hy0_sum, hy0_sq, hy1_sum, hy1_sq]
      ring
    have hgap : 0 < (a - b) * z j * (1 - z j) := by
      have ht0 : 0 < z j := lt_of_le_of_ne h0 hne0.symm
      have ht1 : 0 < 1 - z j := sub_pos.mpr (lt_of_le_of_ne h1 hne1)
      have hab_pos : 0 < a - b := sub_pos.mpr hab
      positivity
    have hconv : (1 - z j) * q (Function.update z j 0) + z j * q (Function.update z j 1) ≤
        max (q (Function.update z j 0)) (q (Function.update z j 1)) := by
      have h1sub : 0 ≤ 1 - z j := sub_nonneg.mpr h1
      calc
        (1 - z j) * q (Function.update z j 0) + z j * q (Function.update z j 1)
          ≤ (1 - z j) * max (q (Function.update z j 0)) (q (Function.update z j 1)) +
              z j * max (q (Function.update z j 0)) (q (Function.update z j 1)) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max (q (Function.update z j 0)) (q (Function.update z j 1)) := by ring
    linarith
  have hind : ∀ (m : ℕ) (z : Fin n → ℝ),
      (Finset.univ.filter fun j ↦ z j ≠ 0 ∧ z j ≠ 1).card = m → (∀ j, 0 ≤ z j ∧ z j ≤ 1) →
      ∃ y : Fin n → ℝ, (∀ j, y j = 0 ∨ y j = 1) ∧ q z ≤ q y ∧
        ((∃ j, z j ≠ 0 ∧ z j ≠ 1) → q z < q y) := by
    intro m
    induction m with
    | zero =>
      intro z hcard hz
      refine ⟨z, fun j ↦ ?_, le_rfl, fun ⟨j, hj⟩ ↦ ?_⟩
      · by_contra hnot
        rw [not_or] at hnot
        have hmem : j ∈ Finset.univ.filter (fun j ↦ z j ≠ 0 ∧ z j ≠ 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
        have hpos : 0 < (Finset.univ.filter fun j ↦ z j ≠ 0 ∧ z j ≠ 1).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      · have hmem : j ∈ Finset.univ.filter (fun j ↦ z j ≠ 0 ∧ z j ≠ 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hpos : 0 < (Finset.univ.filter fun j ↦ z j ≠ 0 ∧ z j ≠ 1).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
    | succ m ih =>
      intro z hcard hz
      have hne : (Finset.univ.filter fun j ↦ z j ≠ 0 ∧ z j ≠ 1).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hjmem⟩ := hne
      obtain ⟨_, hne0, hne1⟩ := Finset.mem_filter.mp hjmem
      have hlt := hstep z j (hz j).1 (hz j).2 hne0 hne1
      let z' : Fin n → ℝ := if q (Function.update z j 0) ≤ q (Function.update z j 1)
        then Function.update z j 1 else Function.update z j 0
      have hqz' : q z < q z' := by
        dsimp only [z']
        split_ifs with hle
        · rwa [max_eq_right hle] at hlt
        · rwa [max_eq_left (le_of_not_ge hle)] at hlt
      have hz' : ∀ k, 0 ≤ z' k ∧ z' k ≤ 1 := fun k ↦ by
        dsimp only [z']
        split_ifs <;> by_cases hk : k = j
        · subst hk; simp
        · rw [Function.update_of_ne hk]; exact hz k
        · subst hk; simp
        · rw [Function.update_of_ne hk]; exact hz k
      have hfilt : (Finset.univ.filter fun k ↦ z' k ≠ 0 ∧ z' k ≠ 1) =
          (Finset.univ.filter fun k ↦ z k ≠ 0 ∧ z k ≠ 1).erase j := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hk : k = j
        · subst hk
          have hbin : z' k = 0 ∨ z' k = 1 := by
            dsimp only [z']
            split_ifs <;> simp
          rcases hbin with h | h <;> simp [h]
        · have hupd : z' k = z k := by
            dsimp only [z']
            split_ifs <;> exact Function.update_of_ne hk _ z
          rw [hupd]
          tauto
      have hcard' : (Finset.univ.filter fun k ↦ z' k ≠ 0 ∧ z' k ≠ 1).card = m := by
        rw [hfilt, Finset.card_erase_of_mem hjmem, hcard, Nat.add_sub_cancel]
      obtain ⟨y, hy_bin, hy_le, _⟩ := ih z' hcard' hz'
      exact ⟨y, hy_bin, le_trans hqz'.le hy_le, fun _ ↦ lt_of_lt_of_le hqz' hy_le⟩
  exact hind _ x rfl hx

end SectionOneProp

/-! ### Concrete combinatorial witnesses -/

section Witnesses

/-- The `1 × 1` identity matrix is a combinatorial $S$-matrix. -/
theorem isSMatrix_one_fin1 : IsSMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i; fin_cases j; simp
  · ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.transpose_one, Matrix.one_apply_eq, Fintype.card_fin, Nat.cast_one,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
      smul_eq_mul]
    norm_num

/-- The `3 × 3` complement of the identity matrix (`0` on the diagonal, `1` off-diagonal) is a
combinatorial $S$-matrix. -/
theorem isSMatrix_complement_fin3 :
    IsSMatrix (Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else 1) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases h : i = j <;> simp [h]
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.one_apply, Fintype.card_fin,
        Fin.sum_univ_three, smul_eq_mul]
      norm_num

/-- The `2 × 2` identity matrix is not a combinatorial $S$-matrix (since dimension `2` is even). -/
theorem not_isSMatrix_one_fin2 : ¬ IsSMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hodd : Odd (Fintype.card (Fin 2)) := h.odd_card
  rw [Fintype.card_fin] at hodd
  exact (Nat.not_odd_iff_even.mpr (by decide)) hodd

/-- Concrete `2 × 2` Hadamard witness `H` together with equality $\| (3 H)^{-1} \|_F =
\| 3 H \|_{\max}^{-1}$ in the Section 1 Proposition. -/
theorem isHadamard_fin2_witness :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
      H.IsHadamard ∧ ‖((3 : ℝ) • H)⁻¹‖ = (Matrix.maxNorm ((3 : ℝ) • H))⁻¹ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have hH : H.IsHadamard := by
    rw [isHadamard_real_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [H]
    · ext i j
      fin_cases i <;> fin_cases j <;>
      · simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
          Matrix.one_apply, Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
        norm_num
  have hH_unit : IsUnit H := (isHadamard_norm_inv (by decide) hH).1
  have h3H_unit : IsUnit ((3 : ℝ) • H) :=
    (isUnit_smul_and_inv (c := (3 : ℝ)) (by norm_num) hH_unit).1
  refine ⟨H, hH, ?_⟩
  exact (inv_maxNorm_le_frobenius_norm_inv 2 ((3 : ℝ) • H) h3H_unit).2.mpr
    ⟨3, by norm_num, H, hH, rfl⟩

end Witnesses

end Papers.arxiv_2409_04354
