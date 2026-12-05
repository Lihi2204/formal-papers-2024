module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avram Sidi, "Analogue of the Cauchy-Schwarz
   inequality for determinants: a simple proof", arXiv:2403.19691 (v1),
   https://arxiv.org/abs/2403.19691. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2403_19691.RectUnitary

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Analogue of the Cauchy–Schwarz Inequality for Determinants

This module formalizes the determinant analogue of the Cauchy–Schwarz inequality for complex
matrices $A, B \in \mathbb{C}^{m \times n}$, both in unweighted form
$|\det(A^* B)|^2 \le \det(A^* A)\det(B^* B)$ and in weighted form
$|\det(A^* M B)|^2 \le \det(A^* M A)\det(B^* M B)$ for any Hermitian positive-definite matrix
$M \in \mathbb{C}^{m \times m}$, together with the complete equality case analysis across all
dimension and rank regimes and concrete $3 \times 3$ and $3 \times 2$ complex witnesses.

## Main declarations

* `Papers.arxiv_2403_19691.cauchySchwarz_det`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_re`: unweighted determinant Cauchy–Schwarz
  inequality in complex-order and real-part forms.
* `Papers.arxiv_2403_19691.cauchySchwarz_det_eq_of_lt`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_eq_of_eq`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_eq_of_rank_lt`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_eq_iff_of_rank_eq`: equality cases for the
  unweighted inequality ($m < n$, $m = n$, $\mathrm{rank}(A) < n$ or $\mathrm{rank}(B) < n$, and
  the column-span criterion when $\mathrm{rank}(A) = \mathrm{rank}(B) = n$).
* `Papers.arxiv_2403_19691.theorem_one`: combined unweighted determinant Cauchy–Schwarz
  inequality and equality characterization.
* `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef_re`: Hermitian positive-definite weighted
  determinant Cauchy–Schwarz inequality in complex-order and real-part forms.
* `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef_eq_of_lt`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef_eq_of_eq`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef_eq_of_rank_lt`,
  `Papers.arxiv_2403_19691.cauchySchwarz_det_posDef_eq_iff_of_rank_eq`: equality cases for the
  weighted inequality.
* `Papers.arxiv_2403_19691.theorem_two`: combined Hermitian positive-definite weighted
  determinant Cauchy–Schwarz inequality and equality characterization.
* `Papers.arxiv_2403_19691.witnessMatrixM`, `Papers.arxiv_2403_19691.witnessMatrixA`,
  `Papers.arxiv_2403_19691.witnessMatrixBStrict`,
  `Papers.arxiv_2403_19691.witnessMatrixBEqual`,
  `Papers.arxiv_2403_19691.witnessMatrixM_posDef`,
  `Papers.arxiv_2403_19691.witnessMatrixA_rank`,
  `Papers.arxiv_2403_19691.witnessMatrixBStrict_rank`,
  `Papers.arxiv_2403_19691.witnessMatrixBEqual_rank`,
  `Papers.arxiv_2403_19691.witness_strict_ineq`, `Papers.arxiv_2403_19691.witness_eq`:
  concrete non-diagonal $3 \times 3$ Hermitian positive-definite and $3 \times 2$ full-rank
  complex witnesses for strict inequality and equality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.19691v1`):
* Theorem 2 (Eq. (7)): `cauchySchwarz_det`, `cauchySchwarz_det_re`,
  `cauchySchwarz_det_eq_of_lt` (case (1)), `cauchySchwarz_det_eq_of_eq` (case (2)),
  `cauchySchwarz_det_eq_of_rank_lt` (case (3)(a)), `cauchySchwarz_det_eq_iff_of_rank_eq`
  (case (3)(b)), and `theorem_one`.
* Theorem 3 (Eq. (8)): `cauchySchwarz_det_posDef`, `cauchySchwarz_det_posDef_re`,
  `cauchySchwarz_det_posDef_eq_of_lt` (case (1)), `cauchySchwarz_det_posDef_eq_of_eq` (case (2)),
  `cauchySchwarz_det_posDef_eq_of_rank_lt` (case (3)(a)),
  `cauchySchwarz_det_posDef_eq_iff_of_rank_eq` (case (3)(b)), and `theorem_two`.
* Concrete $3 \times 3$ Hermitian positive-definite and $3 \times 2$ full-rank complex witnesses:
  `witnessMatrixM`, `witnessMatrixA`, `witnessMatrixBStrict`, `witnessMatrixBEqual`,
  `witnessMatrixM_posDef`, `witnessMatrixA_rank`, `witnessMatrixBStrict_rank`,
  `witnessMatrixBEqual_rank`, `witness_strict_ineq`, `witness_eq`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2403_19691

/-! ### Private Helpers -/

private lemma det_conjTranspose_mul_self_im {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ((Xᴴ * X).det).im = 0 := by
  have hdet : 0 ≤ (Xᴴ * X).det := (Matrix.posSemidef_conjTranspose_mul_self X).det_nonneg
  exact (Complex.nonneg_iff.mp hdet).2.symm

private lemma re_le_of_complex_le_of_im_zero {r : ℝ} {z w : ℂ} (hz : z.im = 0)
    (hw : w.im = 0) (hle : (r : ℂ) ≤ z * w) :
    r ≤ z.re * w.re := by
  have hre := (Complex.le_def.mp hle).1
  simpa [Complex.mul_re, hz, hw] using hre

private lemma gram_qr_identities {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hA : A.rank = n) (hB : B.rank = n) :
    ∃ (Q_A Q_B : Matrix (Fin m) (Fin n) ℂ) (c : ℝ),
      0 < c ∧ Q_Aᴴ * Q_A = 1 ∧ Q_Bᴴ * Q_B = 1 ∧
        Submodule.span ℂ (Set.range Q_A.col) = Submodule.span ℂ (Set.range A.col) ∧
        Submodule.span ℂ (Set.range Q_B.col) = Submodule.span ℂ (Set.range B.col) ∧
        ‖(Aᴴ * B).det‖ ^ 2 = c * ‖(Q_Aᴴ * Q_B).det‖ ^ 2 ∧
        (Aᴴ * A).det * (Bᴴ * B).det = (c : ℂ) := by
  obtain ⟨Q_A, R_A, hQA, hRA_det, rfl, hspanA⟩ :=
    Matrix.exists_isometry_mul_of_rank_eq_card (A := A) (by simpa using hA)
  obtain ⟨Q_B, R_B, hQB, hRB_det, rfl, hspanB⟩ :=
    Matrix.exists_isometry_mul_of_rank_eq_card (A := B) (by simpa using hB)
  refine ⟨Q_A, Q_B, ‖R_A.det‖ ^ 2 * ‖R_B.det‖ ^ 2, ?_, hQA, hQB, hspanA, hspanB, ?_, ?_⟩
  · exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hRA_det.ne_zero))
      (sq_pos_of_pos (norm_pos_iff.mpr hRB_det.ne_zero))
  · have hmul : (Q_A * R_A)ᴴ * (Q_B * R_B) = R_Aᴴ * (Q_Aᴴ * Q_B) * R_B := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul,
      RCLike.star_def, Complex.norm_conj]
    ring
  · have hAA : ((Q_A * R_A)ᴴ * (Q_A * R_A)).det = ((‖R_A.det‖ ^ 2 : ℝ) : ℂ) := by
      have hprod : (Q_A * R_A)ᴴ * (Q_A * R_A) = R_Aᴴ * R_A := by
        calc
          (Q_A * R_A)ᴴ * (Q_A * R_A) = R_Aᴴ * (Q_Aᴴ * Q_A) * R_A := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = R_Aᴴ * R_A := by rw [hQA, Matrix.mul_one]
      rw [hprod, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    have hBB : ((Q_B * R_B)ᴴ * (Q_B * R_B)).det = ((‖R_B.det‖ ^ 2 : ℝ) : ℂ) := by
      have hprod : (Q_B * R_B)ᴴ * (Q_B * R_B) = R_Bᴴ * R_B := by
        calc
          (Q_B * R_B)ᴴ * (Q_B * R_B) = R_Bᴴ * (Q_Bᴴ * Q_B) * R_B := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = R_Bᴴ * R_B := by rw [hQB, Matrix.mul_one]
      rw [hprod, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hAA, hBB, ← Complex.ofReal_mul]

private lemma exists_hermitian_sq_of_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosDef) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, Sᴴ = S ∧ S * S = M ∧ Function.Injective S.mulVec := by
  let U : Matrix (Fin m) (Fin m) ℂ := hM.isHermitian.eigenvectorUnitary
  let d : Fin m → ℝ := fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let S : Matrix (Fin m) (Fin m) ℂ := U * D * Uᴴ
  have hD : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hSH : Sᴴ = S := by
    calc
      Sᴴ = (U * D * Uᴴ)ᴴ := rfl
      _ = Uᴴᴴ * Dᴴ * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [Matrix.conjTranspose_conjTranspose, hD]
  have hUU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.prop
  have hDD : D * D = Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ)) := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_pos i).le]
    · rfl
  have hSS : S * S = M := by
    calc
      S * S = (U * D * Uᴴ) * (U * D * Uᴴ) := rfl
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M := by
        rw [hDD]
        exact hM.isHermitian.spectral_theorem.symm
  have hS_inj : Function.Injective S.mulVec := by
    change Function.Injective S.mulVecLin
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hpos := hM.dotProduct_mulVec_pos hx0
    have hzero : star x ⬝ᵥ (M *ᵥ x) = 0 := by
      calc
        star x ⬝ᵥ (M *ᵥ x) = star x ⬝ᵥ ((S * S) *ᵥ x) := by rw [hSS]
        _ = star x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [show S *ᵥ x = 0 from hx]
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨S, hSH, hSS, hS_inj⟩

private lemma weighted_gram_eq_of_hermitian_sq {m n : ℕ} {S M : Matrix (Fin m) (Fin m) ℂ}
    (hSH : Sᴴ = S) (hSS : S * S = M) (X Y : Matrix (Fin m) (Fin n) ℂ) :
    Xᴴ * M * Y = (S * X)ᴴ * (S * Y) := by
  calc
    Xᴴ * M * Y = Xᴴ * (S * S) * Y := by rw [hSS]
    _ = Xᴴ * (Sᴴ * S) * Y := by rw [hSH]
    _ = (S * X)ᴴ * (S * Y) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma exists_hermitian_sq_gram_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, Function.Injective S.mulVec ∧
      Aᴴ * M * B = (S * A)ᴴ * (S * B) ∧
      Aᴴ * M * A = (S * A)ᴴ * (S * A) ∧
      Bᴴ * M * B = (S * B)ᴴ * (S * B) := by
  obtain ⟨S, hSH, hSS, hS_inj⟩ := exists_hermitian_sq_of_posDef hM
  exact ⟨S, hS_inj,
    weighted_gram_eq_of_hermitian_sq hSH hSS A B,
    weighted_gram_eq_of_hermitian_sq hSH hSS A A,
    weighted_gram_eq_of_hermitian_sq hSH hSS B B⟩

private lemma rank_mul_left_of_inj {m n : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : Function.Injective S.mulVec) (X : Matrix (Fin m) (Fin n) ℂ) :
    (S * X).rank = X.rank :=
  Matrix.rank_mul_eq_right_of_rank_eq_card S X
    ((Matrix.rank_eq_card_iff_mulVec_injective S).mpr hS)

private lemma span_col_mul_left_iff_of_inj {m n : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : Function.Injective S.mulVec) (A B : Matrix (Fin m) (Fin n) ℂ) :
    Submodule.span ℂ (Set.range (S * A).col) = Submodule.span ℂ (Set.range (S * B).col) ↔
      Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) := by
  have hmap : ∀ X : Matrix (Fin m) (Fin n) ℂ,
      Submodule.span ℂ (Set.range (S * X).col) =
        Submodule.map S.mulVecLin (Submodule.span ℂ (Set.range X.col)) := by
    intro X
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [hmap A, hmap B]
  exact (Submodule.map_injective_of_injective hS).eq_iff

/-! ### Unweighted Determinant Cauchy–Schwarz Inequality -/

/-- **Rank-deficient equality case for the unweighted determinant Cauchy–Schwarz inequality**:
if $\mathrm{rank}(A) < n$ or $\mathrm{rank}(B) < n$, then equality holds with both sides vanishing
($\det(A^* B) = 0$ and $\det(A^* A) \det(B^* B) = 0$). -/
theorem cauchySchwarz_det_eq_of_rank_lt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hrank : A.rank < n ∨ B.rank < n) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ∧
      (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det * (Bᴴ * B).det = 0 := by
  obtain ⟨hAB, hAABB⟩ :=
    Matrix.det_conjTranspose_mul_eq_zero_of_rank_lt (A := A) (B := B) (by simpa using hrank)
  refine ⟨?_, hAB, hAABB⟩
  simp [hAB, hAABB]

/-- **Underdetermined equality case for the unweighted determinant Cauchy–Schwarz inequality**:
if $m < n$, then equality holds with all three determinants $\det(A^* B)$, $\det(A^* A)$, and
$\det(B^* B)$ vanishing. -/
theorem cauchySchwarz_det_eq_of_lt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hmn : m < n) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ∧
      (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det = 0 ∧ (Bᴴ * B).det = 0 := by
  obtain ⟨hAB, hAA, hBB⟩ :=
    Matrix.det_conjTranspose_mul_eq_zero_of_card_lt A B (by simpa using hmn)
  refine ⟨?_, hAB, hAA, hBB⟩
  simp [hAB, hAA, hBB]

/-- **Square-matrix equality case for the unweighted determinant Cauchy–Schwarz inequality**:
if $m = n$, then $|\det(A^* B)|^2 = \det(A^* A) \det(B^* B)$. -/
theorem cauchySchwarz_det_eq_of_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hmn : m = n) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det :=
  Matrix.norm_det_conjTranspose_mul_sq_eq_of_card_eq_complex A B (by simpa using hmn)

/-- **Determinant Cauchy–Schwarz inequality (unweighted)**: for any matrices
$A, B \in \mathbb{C}^{m \times n}$, $|\det(A^* B)|^2 \le \det(A^* A) \det(B^* B)$. -/
theorem cauchySchwarz_det {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * A).det * (Bᴴ * B).det := by
  rcases lt_or_eq_of_le A.rank_le_card_width with hAlt | hAeq
  · obtain ⟨heq, _⟩ := cauchySchwarz_det_eq_of_rank_lt A B (Or.inl (by simpa using hAlt))
    exact heq.le
  · rcases lt_or_eq_of_le B.rank_le_card_width with hBlt | hBeq
    · obtain ⟨heq, _⟩ := cauchySchwarz_det_eq_of_rank_lt A B (Or.inr (by simpa using hBlt))
      exact heq.le
    · obtain ⟨Q_A, Q_B, c, hc_pos, hQA, hQB, _, _, hLHS, hRHS⟩ :=
        gram_qr_identities A B (by simpa using hAeq) (by simpa using hBeq)
      have hcontr : ‖(Q_Aᴴ * Q_B).det‖ ^ 2 ≤ 1 := by
        have h1 := (lemma_one Q_A Q_B hQA hQB).1
        nlinarith [norm_nonneg (Q_Aᴴ * Q_B).det]
      have hle_real : ‖(Aᴴ * B).det‖ ^ 2 ≤ c := by
        rw [hLHS]
        calc
          c * ‖(Q_Aᴴ * Q_B).det‖ ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hcontr hc_pos.le
          _ = c := mul_one c
      rw [hRHS, ← Complex.ofReal_pow, Complex.le_def]
      exact ⟨hle_real, rfl⟩

/-- **Determinant Cauchy–Schwarz inequality (unweighted, real-part form)**: for any matrices
$A, B \in \mathbb{C}^{m \times n}$,
$|\det(A^* B)|^2 \le \mathrm{Re}(\det(A^* A)) \mathrm{Re}(\det(B^* B))$. -/
theorem cauchySchwarz_det_re {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    ‖(Aᴴ * B).det‖ ^ 2 ≤ Complex.re (Aᴴ * A).det * Complex.re (Bᴴ * B).det :=
  re_le_of_complex_le_of_im_zero (det_conjTranspose_mul_self_im A)
    (det_conjTranspose_mul_self_im B) (by simpa using cauchySchwarz_det A B)

/-- **Full-column-rank equality criterion for the unweighted determinant Cauchy–Schwarz
inequality**: when $\mathrm{rank}(A) = \mathrm{rank}(B) = n$, equality holds in
$|\det(A^* B)|^2 \le \det(A^* A) \det(B^* B)$ if and only if the columns of $A$ and the columns
of $B$ span the same subspace of $\mathbb{C}^m$. -/
theorem cauchySchwarz_det_eq_iff_of_rank_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hA : A.rank = n) (hB : B.rank = n) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ↔
      Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) := by
  obtain ⟨Q_A, Q_B, c, hc_pos, hQA, hQB, hspanA, hspanB, hLHS, hRHS⟩ :=
    gram_qr_identities A B hA hB
  rw [← Complex.ofReal_pow, hLHS, hRHS, Complex.ofReal_inj, ← hspanA, ← hspanB,
    ← (lemma_one Q_A Q_B hQA hQB).2]
  constructor
  · intro heq
    have hsq : ‖(Q_Aᴴ * Q_B).det‖ ^ 2 = 1 :=
      mul_left_cancel₀ hc_pos.ne' (heq.trans (mul_one c).symm)
    nlinarith [norm_nonneg (Q_Aᴴ * Q_B).det]
  · intro heq
    rw [heq, one_pow, mul_one]

/-- Combined unweighted determinant Cauchy–Schwarz inequality and complete equality case
characterization across all dimension and rank regimes for $A, B \in \mathbb{C}^{m \times n}$. -/
theorem theorem_one {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * A).det * (Bᴴ * B).det ∧
      (m < n →
        (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ∧
          (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det = 0 ∧ (Bᴴ * B).det = 0) ∧
      (m = n →
        (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det) ∧
      (n < m → A.rank < n ∨ B.rank < n →
        (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ∧
          (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det * (Bᴴ * B).det = 0) ∧
      (n < m → A.rank = n → B.rank = n →
        ((‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ↔
          Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col))) :=
  ⟨cauchySchwarz_det A B,
    cauchySchwarz_det_eq_of_lt A B,
    cauchySchwarz_det_eq_of_eq A B,
    fun _ hrank ↦ cauchySchwarz_det_eq_of_rank_lt A B hrank,
    fun _ hA hB ↦ cauchySchwarz_det_eq_iff_of_rank_eq A B hA hB⟩

/-! ### Hermitian Positive-Definite Weighted Determinant Cauchy–Schwarz Inequality -/

/-- **Determinant Cauchy–Schwarz inequality (weighted)**: for any Hermitian positive-definite
matrix $M \in \mathbb{C}^{m \times m}$ and any $A, B \in \mathbb{C}^{m \times n}$,
$|\det(A^* M B)|^2 \le \det(A^* M A) \det(B^* M B)$. -/
theorem cauchySchwarz_det_posDef {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * M * A).det * (Bᴴ * M * B).det := by
  obtain ⟨S, _, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB]
  exact cauchySchwarz_det (S * A) (S * B)

/-- **Determinant Cauchy–Schwarz inequality (weighted, real-part form)**: for any Hermitian
positive-definite matrix $M \in \mathbb{C}^{m \times m}$ and any $A, B \in \mathbb{C}^{m \times n}$,
$|\det(A^* M B)|^2 \le \mathrm{Re}(\det(A^* M A)) \mathrm{Re}(\det(B^* M B))$. -/
theorem cauchySchwarz_det_posDef_re {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) :
    ‖(Aᴴ * M * B).det‖ ^ 2 ≤
      Complex.re (Aᴴ * M * A).det * Complex.re (Bᴴ * M * B).det := by
  obtain ⟨S, _, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB]
  exact cauchySchwarz_det_re (S * A) (S * B)

/-- **Underdetermined equality case for the weighted determinant Cauchy–Schwarz inequality**:
if $M \in \mathbb{C}^{m \times m}$ is Hermitian positive definite and $m < n$, then equality holds
with $\det(A^* M B) = 0$, $\det(A^* M A) = 0$, and $\det(B^* M B) = 0$. -/
theorem cauchySchwarz_det_posDef_eq_of_lt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (hmn : m < n) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ∧
      (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det = 0 ∧ (Bᴴ * M * B).det = 0 := by
  obtain ⟨S, _, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB]
  exact cauchySchwarz_det_eq_of_lt (S * A) (S * B) hmn

/-- **Square-matrix equality case for the weighted determinant Cauchy–Schwarz inequality**:
if $M \in \mathbb{C}^{m \times m}$ is Hermitian positive definite and $m = n$, then
$|\det(A^* M B)|^2 = \det(A^* M A) \det(B^* M B)$. -/
theorem cauchySchwarz_det_posDef_eq_of_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (hmn : m = n) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det := by
  obtain ⟨S, _, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB]
  exact cauchySchwarz_det_eq_of_eq (S * A) (S * B) hmn

/-- **Rank-deficient equality case for the weighted determinant Cauchy–Schwarz inequality**:
if $M \in \mathbb{C}^{m \times m}$ is Hermitian positive definite and $\mathrm{rank}(A) < n$ or
$\mathrm{rank}(B) < n$, then equality holds with both sides vanishing ($\det(A^* M B) = 0$ and
$\det(A^* M A) \det(B^* M B) = 0$). -/
theorem cauchySchwarz_det_posDef_eq_of_rank_lt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (hrank : A.rank < n ∨ B.rank < n) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ∧
      (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det * (Bᴴ * M * B).det = 0 := by
  obtain ⟨S, hS_inj, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB]
  have hrank' : (S * A).rank < n ∨ (S * B).rank < n := by
    rwa [rank_mul_left_of_inj hS_inj A, rank_mul_left_of_inj hS_inj B]
  exact cauchySchwarz_det_eq_of_rank_lt (S * A) (S * B) hrank'

/-- **Full-column-rank equality criterion for the weighted determinant Cauchy–Schwarz
inequality**: when $M \in \mathbb{C}^{m \times m}$ is Hermitian positive definite and
$\mathrm{rank}(A) = \mathrm{rank}(B) = n$, equality holds in
$|\det(A^* M B)|^2 \le \det(A^* M A) \det(B^* M B)$ if and only if the columns of $A$ and the
columns of $B$ span the same subspace of $\mathbb{C}^m$. -/
theorem cauchySchwarz_det_posDef_eq_iff_of_rank_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) (hA : A.rank = n) (hB : B.rank = n) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ↔
      Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) := by
  obtain ⟨S, hS_inj, hAB, hAA, hBB⟩ := exists_hermitian_sq_gram_eq A B hM
  rw [hAB, hAA, hBB, ← span_col_mul_left_iff_of_inj hS_inj A B]
  exact cauchySchwarz_det_eq_iff_of_rank_eq (S * A) (S * B)
    ((rank_mul_left_of_inj hS_inj A).trans hA)
    ((rank_mul_left_of_inj hS_inj B).trans hB)

/-- Combined Hermitian positive-definite weighted determinant Cauchy–Schwarz inequality and
complete equality case characterization across all dimension and rank regimes for
$A, B \in \mathbb{C}^{m \times n}$ and Hermitian positive-definite
$M \in \mathbb{C}^{m \times m}$. -/
theorem theorem_two {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.PosDef) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * M * A).det * (Bᴴ * M * B).det ∧
      (m < n →
        (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ∧
          (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det = 0 ∧ (Bᴴ * M * B).det = 0) ∧
      (m = n →
        (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det) ∧
      (n < m → A.rank < n ∨ B.rank < n →
        (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ∧
          (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det * (Bᴴ * M * B).det = 0) ∧
      (n < m → A.rank = n → B.rank = n →
        ((‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ↔
          Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col))) :=
  ⟨cauchySchwarz_det_posDef A B M hM,
    cauchySchwarz_det_posDef_eq_of_lt A B M hM,
    cauchySchwarz_det_posDef_eq_of_eq A B M hM,
    fun _ hrank ↦ cauchySchwarz_det_posDef_eq_of_rank_lt A B M hM hrank,
    fun _ hA hB ↦ cauchySchwarz_det_posDef_eq_iff_of_rank_eq A B M hM hA hB⟩

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-diagonal $3 \times 3$ complex Hermitian positive-definite witness matrix
$M = \begin{pmatrix} 2 & i & 0 \\ -i & 2 & 0 \\ 0 & 0 & 3 \end{pmatrix}$. -/
def witnessMatrixM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => Complex.I
    | 1, 0 => -Complex.I
    | 1, 1 => 2
    | 2, 2 => 3
    | _, _ => 0

/-- Full-rank $3 \times 2$ complex witness matrix
$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def witnessMatrixA : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Full-rank $3 \times 2$ complex witness matrix
$B_{\mathrm{strict}} = \begin{pmatrix} 1 & 0 \\ 0 & i \\ 0 & 1 \end{pmatrix}$, whose columns
span a different $2$-dimensional subspace of $\mathbb{C}^3$ from `witnessMatrixA`. -/
def witnessMatrixBStrict : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => Complex.I
    | 2, 1 => 1
    | _, _ => 0

/-- Full-rank $3 \times 2$ complex witness matrix
$B_{\mathrm{eq}} = \begin{pmatrix} 1 & i \\ 2 & 1 + i \\ 0 & 0 \end{pmatrix}$, whose columns
span the same $2$-dimensional subspace of $\mathbb{C}^3$ as `witnessMatrixA`. -/
def witnessMatrixBEqual : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => 2
    | 1, 1 => 1 + Complex.I
    | _, _ => 0

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2⟩

private lemma eq_zero_of_norm_sq_le_zero {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 0) : z = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

/-- Verification that `witnessMatrixM` is Hermitian positive definite. -/
theorem witnessMatrixM_posDef : witnessMatrixM.PosDef := by
  have hM_herm : witnessMatrixM.IsHermitian := by
    ext i j
    revert i j
    simp only [forall_fin_three]
    simp [witnessMatrixM]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessMatrixM *ᵥ x) =
      ((‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [dotProduct, Matrix.mulVec, witnessMatrixM, Fin.sum_univ_three, Complex.normSq]
      ring
    · simp [dotProduct, Matrix.mulVec, witnessMatrixM, Fin.sum_univ_three]
      ring
  have hpos_re :
      0 < ‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hs : 0 ≤ ‖x 0 + Complex.I * x 1‖ ^ 2 := sq_nonneg _
    have h0 : x 0 = 0 := eq_zero_of_norm_sq_le_zero
      (by linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖])
    have h1 : x 1 = 0 := eq_zero_of_norm_sq_le_zero
      (by linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖])
    have h2 : x 2 = 0 := eq_zero_of_norm_sq_le_zero
      (by linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖])
    apply hx
    ext i
    revert i
    rw [forall_fin_three]
    exact ⟨h0, h1, h2⟩
  rw [hquad]
  exact Complex.zero_lt_real.mpr hpos_re

private lemma rank_eq_two_of_gram_det_ne_zero {X : Matrix (Fin 3) (Fin 2) ℂ}
    (hdet : (Xᴴ * X).det ≠ 0) : X.rank = 2 := by
  have hinj : Function.Injective X.mulVec := by
    intro x y hxy
    have hunit : IsUnit (Xᴴ * X) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    apply Matrix.mulVec_injective_of_isUnit hunit
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  exact (Matrix.rank_eq_card_iff_mulVec_injective X).mpr hinj

private lemma det_conjTranspose_mul_fin3_fin2 (X Y : Matrix (Fin 3) (Fin 2) ℂ) :
    (Xᴴ * Y).det =
      (star (X 0 0) * Y 0 0 + star (X 1 0) * Y 1 0 + star (X 2 0) * Y 2 0) *
          (star (X 0 1) * Y 0 1 + star (X 1 1) * Y 1 1 + star (X 2 1) * Y 2 1) -
        (star (X 0 0) * Y 0 1 + star (X 1 0) * Y 1 1 + star (X 2 0) * Y 2 1) *
          (star (X 0 1) * Y 0 0 + star (X 1 1) * Y 1 0 + star (X 2 1) * Y 2 0) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.isValue]

private lemma witness_gram_AA : (witnessMatrixAᴴ * witnessMatrixA).det = 1 := by
  rw [det_conjTranspose_mul_fin3_fin2]
  simp [witnessMatrixA]

private lemma witness_gram_BStrict :
    (witnessMatrixBStrictᴴ * witnessMatrixBStrict).det = 2 := by
  rw [det_conjTranspose_mul_fin3_fin2]
  (apply Complex.ext <;> simp [witnessMatrixBStrict]); norm_num

private lemma witness_gram_BEqual :
    (witnessMatrixBEqualᴴ * witnessMatrixBEqual).det = 2 := by
  rw [det_conjTranspose_mul_fin3_fin2]
  apply Complex.ext <;> simp [witnessMatrixBEqual] <;> norm_num

private lemma witness_weighted_AMA :
    (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixA).det = 3 := by
  rw [Matrix.mul_assoc, det_conjTranspose_mul_fin3_fin2]
  (apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, witnessMatrixA, witnessMatrixM]); norm_num

/-- Verification that `witnessMatrixA` has full column rank $2$. -/
theorem witnessMatrixA_rank : witnessMatrixA.rank = 2 :=
  rank_eq_two_of_gram_det_ne_zero (witness_gram_AA ▸ one_ne_zero)

/-- Verification that `witnessMatrixBStrict` has full column rank $2$. -/
theorem witnessMatrixBStrict_rank : witnessMatrixBStrict.rank = 2 :=
  rank_eq_two_of_gram_det_ne_zero (witness_gram_BStrict ▸ two_ne_zero)

/-- Verification that `witnessMatrixBEqual` has full column rank $2$. -/
theorem witnessMatrixBEqual_rank : witnessMatrixBEqual.rank = 2 :=
  rank_eq_two_of_gram_det_ne_zero (witness_gram_BEqual ▸ two_ne_zero)

/-- Strict inequality witness for both unweighted ($1 < 2$) and $M$-weighted ($9 < 27$)
determinant Cauchy–Schwarz inequalities on full-rank $3 \times 2$ matrices with distinct column
spans. -/
theorem witness_strict_ineq :
    (‖(witnessMatrixAᴴ * witnessMatrixBStrict).det‖ ^ 2 : ℂ) <
        (witnessMatrixAᴴ * witnessMatrixA).det *
          (witnessMatrixBStrictᴴ * witnessMatrixBStrict).det ∧
      (‖(witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBStrict).det‖ ^ 2 : ℂ) <
        (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixA).det *
          (witnessMatrixBStrictᴴ * witnessMatrixM * witnessMatrixBStrict).det := by
  have hAB : (witnessMatrixAᴴ * witnessMatrixBStrict).det = Complex.I := by
    rw [det_conjTranspose_mul_fin3_fin2]
    simp [witnessMatrixA, witnessMatrixBStrict]
  have hBMB : (witnessMatrixBStrictᴴ * witnessMatrixM * witnessMatrixBStrict).det = 9 := by
    rw [Matrix.mul_assoc, det_conjTranspose_mul_fin3_fin2]
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, witnessMatrixBStrict, witnessMatrixM]); norm_num
  have hAMB : (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBStrict).det = 3 * Complex.I := by
    rw [Matrix.mul_assoc, det_conjTranspose_mul_fin3_fin2]
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, witnessMatrixA, witnessMatrixM,
        witnessMatrixBStrict]); norm_num
  refine ⟨?_, ?_⟩
  · rw [hAB, witness_gram_AA, witness_gram_BStrict, Complex.norm_I]
    norm_num [Complex.lt_def]
  · rw [hAMB, witness_weighted_AMA, hBMB, norm_mul, Complex.norm_I]
    norm_num [Complex.lt_def]

/-- Equality witness for both unweighted ($2 = 2$) and $M$-weighted ($18 = 18$) determinant
Cauchy–Schwarz inequalities, together with equality of column spans deduced from the weighted
equality criterion. -/
theorem witness_eq :
    (‖(witnessMatrixAᴴ * witnessMatrixBEqual).det‖ ^ 2 : ℂ) =
        (witnessMatrixAᴴ * witnessMatrixA).det *
          (witnessMatrixBEqualᴴ * witnessMatrixBEqual).det ∧
      (‖(witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBEqual).det‖ ^ 2 : ℂ) =
        (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixA).det *
          (witnessMatrixBEqualᴴ * witnessMatrixM * witnessMatrixBEqual).det ∧
      Submodule.span ℂ (Set.range witnessMatrixA.col) =
        Submodule.span ℂ (Set.range witnessMatrixBEqual.col) := by
  have hAB : (witnessMatrixAᴴ * witnessMatrixBEqual).det = 1 - Complex.I := by
    rw [det_conjTranspose_mul_fin3_fin2]
    (apply Complex.ext <;> simp [witnessMatrixA, witnessMatrixBEqual]); norm_num
  have hBMB : (witnessMatrixBEqualᴴ * witnessMatrixM * witnessMatrixBEqual).det = 6 := by
    rw [Matrix.mul_assoc, det_conjTranspose_mul_fin3_fin2]
    apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, witnessMatrixBEqual, witnessMatrixM] <;>
      norm_num
  have hAMB :
      (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBEqual).det = 3 - 3 * Complex.I := by
    rw [Matrix.mul_assoc, det_conjTranspose_mul_fin3_fin2]
    apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, witnessMatrixA, witnessMatrixM,
        witnessMatrixBEqual] <;>
      norm_num
  have hunweighted :
      (‖(witnessMatrixAᴴ * witnessMatrixBEqual).det‖ ^ 2 : ℂ) =
        (witnessMatrixAᴴ * witnessMatrixA).det *
          (witnessMatrixBEqualᴴ * witnessMatrixBEqual).det := by
    have hnorm1 : ‖(witnessMatrixAᴴ * witnessMatrixBEqual).det‖ ^ 2 = 2 := by
      rw [hAB, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    rw [← Complex.ofReal_pow, hnorm1, witness_gram_AA, witness_gram_BEqual]
    norm_num
  have hweighted :
      (‖(witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBEqual).det‖ ^ 2 : ℂ) =
        (witnessMatrixAᴴ * witnessMatrixM * witnessMatrixA).det *
          (witnessMatrixBEqualᴴ * witnessMatrixM * witnessMatrixBEqual).det := by
    have hnorm2 : ‖(witnessMatrixAᴴ * witnessMatrixM * witnessMatrixBEqual).det‖ ^ 2 = 18 := by
      rw [hAMB, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    rw [← Complex.ofReal_pow, hnorm2, witness_weighted_AMA, hBMB]
    norm_num
  have hspan :
      Submodule.span ℂ (Set.range witnessMatrixA.col) =
        Submodule.span ℂ (Set.range witnessMatrixBEqual.col) :=
    (theorem_two witnessMatrixA witnessMatrixBEqual witnessMatrixM
      witnessMatrixM_posDef).2.2.2.2 (by decide) witnessMatrixA_rank
      witnessMatrixBEqual_rank |>.mp hweighted
  exact ⟨hunweighted, hweighted, hspan⟩

end Papers.arxiv_2403_19691
