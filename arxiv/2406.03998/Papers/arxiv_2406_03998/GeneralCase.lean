module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Remm,
   "Déterminant d'une matrice carrée", arXiv:2406.03998,
   https://arxiv.org/abs/2406.03998v1 (2024). Original paper copyright (c) 2024
   Elisabeth Remm, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.CompoundAdjugate
public import Papers.arxiv_2406_03998.CofactorPreliminaries

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion

/-!
# General Compound Matrices, Codimension-One and Codimension-Two Minors, and Matrix Groups

Formalization (under standard Lean axioms) of Section 3 (*"Cas général"*, `main.tex` lines 566–678)
of Elisabeth Remm, *"Déterminant d'une matrice carrée"* (`arXiv:2406.03998v1`).

## Main declarations

* `Papers.arxiv_2406_03998.mCompound`, `Papers.arxiv_2406_03998.mCompound_def`,
  `Papers.arxiv_2406_03998.mCompound_apply`, `Papers.arxiv_2406_03998.mCompound_one`,
  `Papers.arxiv_2406_03998.mCompound_mul`, `Papers.arxiv_2406_03998.mCompound_transpose`,
  `Papers.arxiv_2406_03998.mCompound_smul`, `Papers.arxiv_2406_03998.mCompoundTilde`,
  `Papers.arxiv_2406_03998.mCompoundTilde_def`, `Papers.arxiv_2406_03998.mCompoundTilde_apply`,
  `Papers.arxiv_2406_03998.mCompound_mul_mCompoundTilde`,
  `Papers.arxiv_2406_03998.mCompoundTilde_mul_mCompound`: order-`p` compound matrix `m_p(a)`,
  compound adjugate `m̃_p(a)`, and two-sided adjugate identities `m_p(a) m̃_p(a) = det(a) I`.
* `Papers.arxiv_2406_03998.mCodimOne`, `Papers.arxiv_2406_03998.mCodimOne_def`,
  `Papers.arxiv_2406_03998.mCodimOne_apply`, `Papers.arxiv_2406_03998.mCodimOne_one`,
  `Papers.arxiv_2406_03998.mCodimOne_mul`, `Papers.arxiv_2406_03998.mCodimOne_transpose`,
  `Papers.arxiv_2406_03998.adjugate_eq_mCodimOne`, `Papers.arxiv_2406_03998.det_mCodimOne`,
  `Papers.arxiv_2406_03998.mCodimOne_eq_zero_iff_rank_add_two_le`,
  `Papers.arxiv_2406_03998.rank_mCodimOne_eq_cofactor_rank`,
  `Papers.arxiv_2406_03998.rank_mCodimOne_eq_one_of_rank_add_one_eq`,
  `Papers.arxiv_2406_03998.span_cols_mCodimOne_eq_ker`,
  `Papers.arxiv_2406_03998.phiCodimOneHom`, `Papers.arxiv_2406_03998.coe_phiCodimOneHom`,
  `Papers.arxiv_2406_03998.mCodimOne_mCodimOne`,
  `Papers.arxiv_2406_03998.phiCodimOneHom_phiCodimOneHom`,
  `Papers.arxiv_2406_03998.phiCodimOneHomSL`, `Papers.arxiv_2406_03998.phiCodimOneHomSO`,
  `Papers.arxiv_2406_03998.phiCodimOneHomSL_involutive`,
  `Papers.arxiv_2406_03998.phiCodimOneHomSO_involutive`: Subsection 3.1 codimension-one compound
  `m_{n-1}(a)`, singular rank and kernel-spanning properties, and group homomorphisms on `GL`,
  `SL`, and `SO`.
* `Papers.arxiv_2406_03998.det_eq_sum_minorTwo_top_rows`,
  `Papers.arxiv_2406_03998.mCompoundTwo_mul_mCompoundTilde`,
  `Papers.arxiv_2406_03998.det_mCompound_two`, `Papers.arxiv_2406_03998.phiTwoHom`,
  `Papers.arxiv_2406_03998.phiTwoHomSL`, `Papers.arxiv_2406_03998.phiTwoHomSO`,
  `Papers.arxiv_2406_03998.mCompound_two_three_sq`,
  `Papers.arxiv_2406_03998.phiTwoHomSL_three_involutive`,
  `Papers.arxiv_2406_03998.phiTwoHomSO_three_involutive`: Subsection 3.2 top-two-row Laplace
  expansion, order-`2` compound identity and determinant, and `n = 3` involutivity.
* `Papers.arxiv_2406_03998.det_eq_sum_minor_top_rows`,
  `Papers.arxiv_2406_03998.det_mCompound`, `Papers.arxiv_2406_03998.isUnit_mCompound_iff`,
  `Papers.arxiv_2406_03998.phiCompoundHom`, `Papers.arxiv_2406_03998.coe_phiCompoundHom`,
  `Papers.arxiv_2406_03998.phiCompoundHomSL`, `Papers.arxiv_2406_03998.phiCompoundHomSO`,
  `Papers.arxiv_2406_03998.mem_ker_phiCompoundHom_iff`: Subsection 3.3 top-`p`-row Laplace
  expansion, general compound determinant and invertibility, and exact kernel on `GL(n, R)`.

## Source correspondence

* `main.tex`, Section 3 (*"Cas général"*, lines 566–678):
  - General compound matrix and compound adjugate (`main.tex` lines 567–585):
    `mCompound`, `mCompoundTilde`, `mCompound_mul_mCompoundTilde`,
    `mCompoundTilde_mul_mCompound`.
  - Subsection 3.1 (*"Mineurs d'ordre $n-1$"*, `main.tex` lines 586–631):
    `mCodimOne`, `adjugate_eq_mCodimOne`, `det_mCodimOne`, `mCodimOne_eq_zero_iff_rank_add_two_le`,
    `rank_mCodimOne_eq_one_of_rank_add_one_eq`, `span_cols_mCodimOne_eq_ker`, `phiCodimOneHom`,
    `mCodimOne_mCodimOne`, `phiCodimOneHom_phiCodimOneHom`, `phiCodimOneHomSL`, `phiCodimOneHomSO`,
    `phiCodimOneHomSL_involutive`, `phiCodimOneHomSO_involutive`.
  - Subsection 3.2 (*"Mineurs d'ordre $n-2$"*, `main.tex` lines 633–666):
    `det_eq_sum_minorTwo_top_rows`, `mCompoundTwo_mul_mCompoundTilde`, `det_mCompound_two`,
    `phiTwoHom`, `phiTwoHomSL`, `phiTwoHomSO`, `mCompound_two_three_sq`,
    `phiTwoHomSL_three_involutive`, `phiTwoHomSO_three_involutive`.
  - Subsection 3.3 (*"Cas général"*, `main.tex` lines 668–677):
    `det_eq_sum_minor_top_rows`, `det_mCompound`, `isUnit_mCompound_iff`,
    `phiCompoundHom`, `phiCompoundHomSL`, `phiCompoundHomSO`, `mem_ker_phiCompoundHom_iff`.

## Formalization Notes

* `main.tex` line 592 states that for `rank(a) = n - 1`, the columns of `m_{n-1}(a)` span
  `ker(a)`; because `a.adjugate = D * J * (mCodimOne hn a)ᵀ * J * D`, the columns of `m_{n-1}(a)`
  span `ker(aᵀ * D * J)` (`span_cols_mCodimOne_eq_ker`).
* `main.tex` line 628 prints `(det(a))^{n-1} a` for `φ_{n-1} ∘ φ_{n-1}(a)`; the exponent is
  `n - 2` (`mCodimOne_mCodimOne`, `phiCodimOneHom_phiCodimOneHom`).
* `main.tex` line 672 omits the parity shift `p * (p - 1) / 2` in the top-`p`-row Laplace sign;
  formalized with the exact sign `(-1) ^ ((∑ s ∈ S, s) + p * (p - 1) / 2)`
  (`det_eq_sum_minor_top_rows`).
* `main.tex` line 676 prints `(det(a))^p` for `det(m_p(a))`; the exponent is `Nat.choose (n - 1)
  (p - 1)` (`det_mCompound`).
* `main.tex` line 677 claims `φ_p : GL(n, K) → GL(N, K)` is injective; its exact kernel is scalar
  matrices `c • 1` with `c ^ p = 1` (`mem_ker_phiCompoundHom_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03998

open Matrix

/-! ### 1. General order-`p` compound matrix and compound adjugate -/

section GeneralCompound

variable {R : Type*} [CommRing R]

/-- The order-`p` compound matrix `m_p(a)` of `a : Matrix (Fin n) (Fin n) R`, whose entries are the
`p × p` minors of `a` ordered lexicographically (`main.tex` lines 567–576). -/
noncomputable def mCompound (p : ℕ) {n : ℕ} (a : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  lexCompound p a

/-- Definitional equation for `mCompound`. -/
theorem mCompound_def (p : ℕ) {n : ℕ} (a : Matrix (Fin n) (Fin n) R) :
    mCompound p a = lexCompound p a :=
  rfl

/-- Entrywise evaluation of `mCompound`. -/
@[simp, grind =]
theorem mCompound_apply (p : ℕ) {n : ℕ} (a : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose p)) :
    mCompound p a r c = lexCompound p a r c :=
  rfl

/-- `mCompound p 1 = 1`. -/
@[simp]
theorem mCompound_one (p n : ℕ) :
    mCompound p (1 : Matrix (Fin n) (Fin n) R) = 1 :=
  lexCompound_one p n

/-- Multiplicativity (Binet–Cauchy formula) of `mCompound`. -/
theorem mCompound_mul (p : ℕ) {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) :
    mCompound p (a * b) = mCompound p a * mCompound p b :=
  lexCompound_mul p a b

/-- Transpose equivariance of `mCompound`. -/
@[simp]
theorem mCompound_transpose (p : ℕ) {n : ℕ} (a : Matrix (Fin n) (Fin n) R) :
    mCompound p aᵀ = (mCompound p a)ᵀ :=
  lexCompound_transpose p a

/-- Scalar multiplication law `m_p(c • a) = c ^ p • m_p(a)`. -/
theorem mCompound_smul (p : ℕ) {n : ℕ} (c : R) (a : Matrix (Fin n) (Fin n) R) :
    mCompound p (c • a) = c ^ p • mCompound p a :=
  lexCompound_smul p c a

/-- The order-`p` compound adjugate `m̃_p(a)` for `p ≤ n`, obtained by conjugating the transposed
complementary compound matrix by alternating unshuffle signs (`main.tex` lines 577–579). -/
noncomputable def mCompoundTilde (p : ℕ) {n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  lexCompoundAdjugate p hp a

/-- Definitional equation for `mCompoundTilde`. -/
theorem mCompoundTilde_def (p : ℕ) {n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCompoundTilde p hp a = lexCompoundAdjugate p hp a :=
  rfl

/-- Entrywise evaluation of `mCompoundTilde`. -/
@[simp, grind =]
theorem mCompoundTilde_apply (p : ℕ) {n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose p)) :
    mCompoundTilde p hp a r c = lexCompoundAdjugate p hp a r c :=
  rfl

/-- Right compound adjugate identity `m_p(a) * m̃_p(a) = a.det • 1` (`main.tex` lines 581–585). -/
theorem mCompound_mul_mCompoundTilde {p n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCompound p a * mCompoundTilde p hp a = a.det • 1 :=
  lexCompound_mul_lexCompoundAdjugate hp a

/-- Left compound adjugate identity `m̃_p(a) * m_p(a) = a.det • 1`. -/
theorem mCompoundTilde_mul_mCompound {p n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCompoundTilde p hp a * mCompound p a = a.det • 1 :=
  lexCompoundAdjugate_mul_lexCompound hp a

end GeneralCompound

/-! ### 2. Subsection 3.1: Minors of order `n - 1` -/

section CodimOne

variable {R : Type*} [CommRing R]

/-- The codimension-one compound matrix `m_{n-1}(a)` for `1 ≤ n`, reindexed on `Fin n`
(`main.tex` line 587). -/
noncomputable def mCodimOne {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  lexCodimOneCompound hn a

/-- Definitional equation for `mCodimOne`. -/
theorem mCodimOne_def {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCodimOne hn a = lexCodimOneCompound hn a :=
  rfl

/-- Entrywise evaluation of `mCodimOne`. -/
@[simp, grind =]
theorem mCodimOne_apply {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    mCodimOne hn a i j = lexCodimOneCompound hn a i j :=
  rfl

/-- `mCodimOne hn 1 = 1`. -/
@[simp]
theorem mCodimOne_one {n : ℕ} (hn : 1 ≤ n) :
    mCodimOne hn (1 : Matrix (Fin n) (Fin n) R) = 1 :=
  lexCodimOneCompound_one hn

/-- Multiplicativity of `mCodimOne` (`main.tex` lines 613–621). -/
theorem mCodimOne_mul {n : ℕ} (hn : 1 ≤ n) (a b : Matrix (Fin n) (Fin n) R) :
    mCodimOne hn (a * b) = mCodimOne hn a * mCodimOne hn b :=
  lexCodimOneCompound_mul hn a b

/-- Transpose equivariance of `mCodimOne`. -/
@[simp]
theorem mCodimOne_transpose {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCodimOne hn aᵀ = (mCodimOne hn a)ᵀ :=
  lexCodimOneCompound_transpose hn a

/-- Classical adjugate formula in terms of `mCodimOne` (`main.tex` line 588). -/
theorem adjugate_eq_mCodimOne {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    a.adjugate = Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) *
      revMatrix n R * (mCodimOne hn a)ᵀ * revMatrix n R *
      Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) :=
  adjugate_eq_lexCodimOneCompound hn a

/-- Determinant of the codimension-one compound matrix: `(m_{n-1}(a)).det = a.det ^ (n - 1)`
(`main.tex` line 590). -/
theorem det_mCodimOne {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    (mCodimOne hn a).det = a.det ^ (n - 1) :=
  det_lexCodimOneCompound hn a

private lemma mCodimOne_eq_conj_cofactor {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCodimOne hn a = revMatrix n R *
      Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) * a.cofactor *
      Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) * revMatrix n R := by
  set D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  set J : Matrix (Fin n) (Fin n) R := revMatrix n R
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := R) with i
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hJ2 : J * J = 1 := revMatrix_mul_self n R
  have hcof : a.cofactor = D * J * mCodimOne hn a * J * D := by
    have hadj := adjugate_eq_mCodimOne hn a
    have htr := congrArg Matrix.transpose hadj
    rw [← cofactor_transpose_eq_adjugate, transpose_transpose] at htr
    simpa only [D, J, transpose_mul, diagonal_transpose, transpose_revMatrix,
      transpose_transpose, Matrix.mul_assoc] using htr
  calc mCodimOne hn a
      = (J * (D * D) * J) * mCodimOne hn a * (J * (D * D) * J) := by
          rw [hD2, Matrix.mul_one, hJ2, Matrix.one_mul, Matrix.mul_one]
    _ = J * D * (D * J * mCodimOne hn a * J * D) * D * J := by
          simp only [Matrix.mul_assoc]
    _ = J * D * a.cofactor * D * J := by rw [← hcof]

private lemma mCodimOne_entry_eq_cofactor {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    mCodimOne hn a i j =
      ((-1 : R) ^ (i.rev : ℕ)) * ((-1 : R) ^ (j.rev : ℕ)) * a.cofactor i.rev j.rev := by
  rw [mCodimOne_eq_conj_cofactor]
  simp only [Matrix.mul_diagonal, mul_revMatrix_apply]
  rw [Matrix.mul_assoc, revMatrix_mul_apply, Matrix.diagonal_mul]
  ring

/-- The group homomorphism `φ_{n-1} : GL (Fin n) R →* GL (Fin n) R` induced by `mCodimOne`
(`main.tex` line 627). -/
noncomputable def phiCodimOneHom {n : ℕ} (hn : 1 ≤ n) : GL (Fin n) R →* GL (Fin n) R where
  toFun g :=
    { val := mCodimOne hn (g : Matrix (Fin n) (Fin n) R)
      inv := mCodimOne hn (↑g⁻¹ : Matrix (Fin n) (Fin n) R)
      val_inv := by rw [← mCodimOne_mul, Units.mul_inv, mCodimOne_one]
      inv_val := by rw [← mCodimOne_mul, Units.inv_mul, mCodimOne_one] }
  map_one' := Units.ext (mCodimOne_one hn)
  map_mul' g h := Units.ext (mCodimOne_mul hn _ _)

/-- Coercion of `phiCodimOneHom hn g` to a matrix is `mCodimOne hn g`. -/
@[simp]
theorem coe_phiCodimOneHom {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin n) R) :
    (phiCodimOneHom hn g : Matrix (Fin n) (Fin n) R) =
      mCodimOne hn (g : Matrix (Fin n) (Fin n) R) :=
  rfl

/-- Double codimension-one compound identity `m_{n-1}(m_{n-1}(a)) = a.det ^ (n - 2) • a` for
`2 ≤ n`, repairing the `n - 1` exponent misprint in `main.tex` line 628. -/
theorem mCodimOne_mCodimOne {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (a : Matrix (Fin n) (Fin n) R) :
    mCodimOne hn (mCodimOne hn a) = a.det ^ (n - 2) • a :=
  lexCodimOneCompound_lexCodimOneCompound hn hn2 a

/-- Iterating `φ_{n-1}` twice on `GL (Fin n) R` yields `(det g) ^ (n - 2) • g` (`2 ≤ n`). -/
theorem phiCodimOneHom_phiCodimOneHom {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) (g : GL (Fin n) R) :
    ((phiCodimOneHom hn (phiCodimOneHom hn g) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (g : Matrix (Fin n) (Fin n) R).det ^ (n - 2) • (g : Matrix (Fin n) (Fin n) R) :=
  mCodimOne_mCodimOne hn hn2 (g : Matrix (Fin n) (Fin n) R)

/-- Restriction of `φ_{n-1}` to `SpecialLinearGroup (Fin n) R` (`main.tex` line 629). -/
noncomputable def phiCodimOneHomSL {n : ℕ} (hn : 1 ≤ n) :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin n) R where
  toFun g := ⟨mCodimOne hn (g : Matrix (Fin n) (Fin n) R), by rw [det_mCodimOne, g.2, one_pow]⟩
  map_one' := Subtype.ext (mCodimOne_one hn)
  map_mul' g h := Subtype.ext (mCodimOne_mul hn _ _)

attribute [local instance] starRingOfComm in
/-- Restriction of `φ_{n-1}` to `specialOrthogonalGroup (Fin n) R` (`main.tex` line 629). -/
noncomputable def phiCodimOneHomSO {n : ℕ} (hn : 1 ≤ n) :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin n) R where
  toFun g := ⟨mCodimOne hn (g : Matrix (Fin n) (Fin n) R), by
    have hA := g.2
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hA ⊢
    exact ⟨by rw [← mCodimOne_transpose, ← mCodimOne_mul, hA.1, mCodimOne_one],
      by rw [det_mCodimOne, hA.2, one_pow]⟩⟩
  map_one' := Subtype.ext (mCodimOne_one hn)
  map_mul' g h := Subtype.ext (mCodimOne_mul hn _ _)

/-- For `2 ≤ n`, `φ_{n-1}` is an involution on `SpecialLinearGroup (Fin n) R`
(`main.tex` line 629). -/
theorem phiCodimOneHomSL_involutive {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (g : SpecialLinearGroup (Fin n) R) :
    phiCodimOneHomSL hn (phiCodimOneHomSL hn g) = g := by
  apply Subtype.ext
  change mCodimOne hn (mCodimOne hn (g : Matrix (Fin n) (Fin n) R)) = _
  rw [mCodimOne_mCodimOne hn hn2, g.2, one_pow, one_smul]

/-- For `2 ≤ n`, `φ_{n-1}` is an involution on `specialOrthogonalGroup (Fin n) R`
(`main.tex` line 629). -/
theorem phiCodimOneHomSO_involutive {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (g : specialOrthogonalGroup (Fin n) R) :
    phiCodimOneHomSO hn (phiCodimOneHomSO hn g) = g := by
  apply Subtype.ext
  change mCodimOne hn (mCodimOne hn (g : Matrix (Fin n) (Fin n) R)) = _
  rw [mCodimOne_mCodimOne hn hn2, (mem_specialOrthogonalGroup_iff.mp g.2).2, one_pow, one_smul]

end CodimOne

section CodimOneField

variable {K : Type*} [Field K]

private lemma rank_mul_eq_of_unit_pair {n : ℕ} (U V M : Matrix (Fin n) (Fin n) K)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    (U * M).rank = M.rank ∧ (M * U).rank = M.rank := by
  let eU : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := U.mulVecLin
      invFun := V.mulVecLin
      left_inv := fun v ↦ by simp only [mulVecLin_apply, mulVec_mulVec, hVU, one_mulVec]
      right_inv := fun v ↦ by simp only [mulVecLin_apply, mulVec_mulVec, hUV, one_mulVec]
      map_add' := U.mulVecLin.map_add'
      map_smul' := U.mulVecLin.map_smul' }
  refine ⟨?_, ?_⟩
  · have hrange :
        LinearMap.range (U * M).mulVecLin =
          (LinearMap.range M.mulVecLin).map eU.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨M *ᵥ x, ⟨x, rfl⟩, by dsimp [eU]; rw [← hx, mulVec_mulVec]⟩,
        fun ⟨z, ⟨x, hx⟩, hy⟩ ↦ ⟨x, by dsimp [eU] at hy; rw [← mulVec_mulVec, hx, hy]⟩⟩
    rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq, ← Matrix.rank]
  · have hrange : LinearMap.range (M * U).mulVecLin = LinearMap.range M.mulVecLin := by
      ext y
      simp only [LinearMap.mem_range, mulVecLin_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨U *ᵥ x, by rw [← hx, mulVec_mulVec]⟩,
        fun ⟨x, hx⟩ ↦ ⟨V *ᵥ x, by
          rw [mulVec_mulVec x (M * U) V, Matrix.mul_assoc, hUV, Matrix.mul_one, hx]⟩⟩
    rw [Matrix.rank, hrange, ← Matrix.rank]

private lemma inv_conj_inv_eq_one (n : ℕ) (R : Type*) [CommRing R] :
    (revMatrix n R * Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ))) *
      (Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) * revMatrix n R) = 1 ∧
    (Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) * revMatrix n R) *
      (revMatrix n R * Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ))) = 1 := by
  set D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  set J : Matrix (Fin n) (Fin n) R := revMatrix n R
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := R) with i
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hJ2 : J * J = 1 := revMatrix_mul_self n R
  refine ⟨?_, ?_⟩
  · calc J * D * (D * J) = J * (D * D) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD2, Matrix.mul_one, hJ2]
  · calc D * J * (J * D) = D * (J * J) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ2, Matrix.mul_one, hD2]

/-- Over a field, `(mCodimOne hn a).rank = a.cofactor.rank` for every `a`. -/
theorem rank_mCodimOne_eq_cofactor_rank {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) K) :
    (mCodimOne hn a).rank = a.cofactor.rank := by
  obtain ⟨hUV, hVU⟩ := inv_conj_inv_eq_one n K
  rw [mCodimOne_eq_conj_cofactor]
  have h1 := (rank_mul_eq_of_unit_pair
    (revMatrix n K * Matrix.diagonal fun i : Fin n ↦ (-1 : K) ^ (i : ℕ))
    (Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K)
    (a.cofactor * (Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K))
    hUV hVU).1
  have h2 := (rank_mul_eq_of_unit_pair
    (Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K)
    (revMatrix n K * Matrix.diagonal fun i : Fin n ↦ (-1 : K) ^ (i : ℕ))
    a.cofactor hVU hUV).2
  simpa only [Matrix.mul_assoc] using h1.trans h2

/-- Over a field, when `1 ≤ n`, `mCodimOne hn a = 0` if and only if `a.rank + 2 ≤ n`
(`main.tex` line 592). -/
theorem mCodimOne_eq_zero_iff_rank_add_two_le {n : ℕ} (hn : 1 ≤ n)
    (a : Matrix (Fin n) (Fin n) K) :
    mCodimOne hn a = 0 ↔ a.rank + 2 ≤ n := by
  rw [← cofactor_eq_zero_iff_rank_add_two_le hn, mCodimOne_eq_conj_cofactor]
  obtain ⟨_, hVU⟩ := inv_conj_inv_eq_one n K
  set U := revMatrix n K * Matrix.diagonal fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)
  set V := Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h' : U * (a.cofactor * V) = 0 := by simpa only [U, V, Matrix.mul_assoc] using h
  calc a.cofactor
      = (V * U) * a.cofactor * (V * U) := by rw [hVU, Matrix.one_mul, Matrix.mul_one]
    _ = V * (U * (a.cofactor * V)) * U := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h', Matrix.mul_zero, Matrix.zero_mul]

/-- Over a field, when `1 ≤ n` and `a.rank + 1 = n`, `mCodimOne hn a` has rank `1`
(`main.tex` line 592). -/
theorem rank_mCodimOne_eq_one_of_rank_add_one_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Matrix (Fin n) (Fin n) K} (ha : a.rank + 1 = n) :
    (mCodimOne hn a).rank = 1 := by
  rw [rank_mCodimOne_eq_cofactor_rank, rank_cofactor_eq_one_of_rank_add_one_eq ha]

/-- Over a field, when `1 ≤ n` and `a.rank + 1 = n`, the columns of `mCodimOne hn a` span the
`1`-dimensional right kernel of `aᵀ * D * J` (`D = diag((-1)^i)`, `J = revMatrix n K`), refining
the statement in `main.tex` line 592 via `a.adjugate = D * J * (mCodimOne hn a)ᵀ * J * D`. -/
theorem span_cols_mCodimOne_eq_ker {n : ℕ} (hn : 1 ≤ n) {a : Matrix (Fin n) (Fin n) K}
    (ha : a.rank + 1 = n) :
    Submodule.span K (Set.range (mCodimOne hn a).col) =
      LinearMap.ker (aᵀ * Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) *
        revMatrix n K).mulVecLin := by
  obtain ⟨hUV, hVU⟩ := inv_conj_inv_eq_one n K
  let U : Matrix (Fin n) (Fin n) K :=
    revMatrix n K * Matrix.diagonal fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)
  let V : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K
  have haT : aᵀ.rank + 1 = n := by rwa [Matrix.rank_transpose]
  have hspanT := span_rows_cofactor_eq_ker haT
  have hcol_rel (j : Fin n) :
      (mCodimOne hn a).col j = ((-1 : K) ^ (j.rev : ℕ)) • (U *ᵥ aᵀ.cofactor j.rev) := by
    ext i
    rw [col_apply, mCodimOne_entry_eq_cofactor, Pi.smul_apply, smul_eq_mul]
    have hUi :
        (U *ᵥ aᵀ.cofactor j.rev) i = ((-1 : K) ^ (i.rev : ℕ)) * a.cofactor i.rev j.rev := by
      rw [mulVec, dotProduct, Fintype.sum_eq_single i.rev]
      · simp only [U, Matrix.mul_diagonal, revMatrix_apply, ite_true, one_mul,
          cofactor_apply, ← adjugate_transpose, transpose_apply]
      · intro k hk
        have hne : i.rev ≠ k := fun heq ↦ hk heq.symm
        simp only [U, Matrix.mul_diagonal, revMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
    rw [hUi]
    ring
  have hrange :
      Submodule.span K (Set.range (mCodimOne hn a).col) =
        (Submodule.span K (Set.range fun i : Fin n ↦ aᵀ.cofactor i)).map U.mulVecLin := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      rw [hcol_rel j]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨aᵀ.cofactor j.rev, ⟨j.rev, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hunit : ((-1 : K) ^ (k : ℕ)) * ((-1 : K) ^ (k : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hrew :
          U *ᵥ aᵀ.cofactor k = ((-1 : K) ^ (k : ℕ)) • (mCodimOne hn a).col k.rev := by
        rw [hcol_rel k.rev, Fin.rev_rev, smul_smul, hunit, one_smul]
      change U *ᵥ aᵀ.cofactor k ∈ _
      rw [hrew]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.rev, rfl⟩)
  rw [hrange, hspanT]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun ⟨w, hw, hUw⟩ ↦ ?_, fun hv ↦ ⟨V *ᵥ v, ?_, ?_⟩⟩
  · change ((aᵀ * Matrix.diagonal fun i : Fin n ↦ (-1 : K) ^ (i : ℕ)) * revMatrix n K) *ᵥ v = 0
    rw [Matrix.mul_assoc, ← hUw, ← mulVec_mulVec (U *ᵥ w) aᵀ V, mulVec_mulVec w V U, hVU,
      one_mulVec, hw]
  · rw [mulVec_mulVec v aᵀ V, ← Matrix.mul_assoc]
    exact hv
  · rw [mulVec_mulVec v U V, hUV, one_mulVec]

end CodimOneField

/-! ### 3. Top-`p`-row Laplace expansions and order-`2` compound -/

section TopRowsLaplace

variable {R : Type*} [CommRing R]

/-- **Laplace expansion along the top `p` rows** (`p ≤ n`, `main.tex` lines 671–673), with the
exact unshuffle sign `(-1) ^ ((∑ s ∈ S, s) + p * (p - 1) / 2)`. -/
theorem det_eq_sum_minor_top_rows {p n : ℕ} (hp : p ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    let I₀ : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hp)
    have hI₀c : I₀ᶜ.card = n - p := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_fin]
    a.det = ∑ S : Set.powersetCard (Fin n) p,
      (-1 : R) ^ ((∑ s ∈ S.val, (s : ℕ)) + p * (p - 1) / 2) *
        (a.submatrix (Fin.castLE hp) (S.val.orderEmbOfFin S.prop)).det *
        (a.submatrix (I₀ᶜ.orderEmbOfFin hI₀c)
          (S.valᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det := by
  intro I₀ hI₀c
  have hI₀ : I₀.card = p := by simp [I₀]
  have hinit : ∀ i : Fin n, i ∈ I₀ ↔ i.val < p := by
    intro i
    simp only [I₀, Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  have hemb : (I₀.orderEmbOfFin hI₀ : Fin p → Fin n) = Fin.castLE hp :=
    (Finset.orderEmbOfFin_unique hI₀ (fun k ↦ (hinit _).mpr k.isLt)
      (Fin.strictMono_castLE hp)).symm
  rw [det_eq_rowMinorSum_of_forall_mem_iff_lt a I₀ hI₀ hinit, rowMinorSum_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsign :
      ((Set.powersetCard.sign S : ℤ) : R) =
        (-1 : R) ^ ((∑ s ∈ S.val, (s : ℕ)) + p * (p - 1) / 2) := by
    rw [Set.powersetCard.sign_eq_neg_one_pow_sum S,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) p, Finset.sum_range_id]
    push_cast
    rfl
  rw [Units.smul_def, zsmul_eq_mul, hsign, ← mul_assoc, hemb]

/-- **Laplace expansion along the top two rows** (`2 ≤ n`, `main.tex` lines 636–638). -/
theorem det_eq_sum_minorTwo_top_rows {n : ℕ} (hn2 : 2 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    let I₀ : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hn2)
    have hI₀c : I₀ᶜ.card = n - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_fin]
    a.det = ∑ S : Set.powersetCard (Fin n) 2,
      (-1 : R) ^ ((S.val.orderEmbOfFin S.prop 0 : ℕ) +
        (S.val.orderEmbOfFin S.prop 1 : ℕ) + 1) *
        (a.submatrix (Fin.castLE hn2) (S.val.orderEmbOfFin S.prop)).det *
        (a.submatrix (I₀ᶜ.orderEmbOfFin hI₀c)
          (S.valᶜ.orderEmbOfFin (k := n - 2)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det := by
  intro I₀ hI₀c
  rw [det_eq_sum_minor_top_rows hn2 a]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsum :
      ∑ s ∈ S.val, (s : ℕ) =
        (S.val.orderEmbOfFin S.prop 0 : ℕ) + (S.val.orderEmbOfFin S.prop 1 : ℕ) := by
    rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm S (fun i : Fin n ↦ (i : ℕ)),
      Fin.sum_univ_two]
    simp only [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [hsum]

end TopRowsLaplace

section OrderTwoCompound

variable {R : Type*} [CommRing R]

/-- Order-`2` compound adjugate identity `m_2(a) * m̃_2(a) = a.det • 1` (`2 ≤ n`,
`main.tex` line 640). -/
theorem mCompoundTwo_mul_mCompoundTilde {n : ℕ} (hn2 : 2 ≤ n) (a : Matrix (Fin n) (Fin n) R) :
    mCompound 2 a * mCompoundTilde 2 hn2 a = a.det • 1 :=
  mCompound_mul_mCompoundTilde hn2 a

/-- Determinant of the order-`2` compound matrix: `(m_2(a)).det = a.det ^ (n - 1)`
(`main.tex` line 647). -/
theorem det_mCompound_two {n : ℕ} (a : Matrix (Fin n) (Fin n) R) :
    (mCompound 2 a).det = a.det ^ (n - 1) := by
  rw [mCompound_def, det_lexCompound (by decide : 1 ≤ 2) a, Nat.choose_one_right]

/-- The group homomorphism `φ_2 : GL (Fin n) R →* GL (Fin (n.choose 2)) R`
(`main.tex` lines 654–661). -/
noncomputable def phiTwoHom (n : ℕ) : GL (Fin n) R →* GL (Fin (n.choose 2)) R :=
  GeneralLinearGroup.lexCompoundHom 2

/-- Restriction of `φ_2` to `SpecialLinearGroup (Fin n) R` (`main.tex` line 662). -/
noncomputable def phiTwoHomSL (n : ℕ) :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin (n.choose 2)) R :=
  SpecialLinearGroup.lexCompoundHom 2

/-- Restriction of `φ_2` to `specialOrthogonalGroup (Fin n) R` (`main.tex` line 662). -/
noncomputable def phiTwoHomSO (n : ℕ) :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin (n.choose 2)) R :=
  SpecialOrthogonalGroup.lexCompoundHom 2

/-- For `n = 3`, iterating `m_2` twice (under `3 = Nat.choose 3 2`) yields `a.det • a`
(`main.tex` lines 664–666). -/
theorem mCompound_two_three_sq (a : Matrix (Fin 3) (Fin 3) R) :
    let e : Fin 3 ≃ Fin (Nat.choose 3 2) := finCongr (by decide)
    (mCompound 2 ((mCompound 2 a).submatrix e e)).submatrix e e = a.det • a := by
  intro e
  change mCodimOne (by decide : 1 ≤ 3) (mCodimOne (by decide : 1 ≤ 3) a) = a.det • a
  have h2 := mCodimOne_mCodimOne (by decide : 1 ≤ 3) (by decide : 2 ≤ 3) a
  simpa using h2

/-- For `n = 3`, `φ_2` on `SL(3, R)` is an involution (`main.tex` lines 664–666). -/
theorem phiTwoHomSL_three_involutive (g : SpecialLinearGroup (Fin 3) R) :
    let e : Fin 3 ≃ Fin (Nat.choose 3 2) := finCongr (by decide)
    (phiTwoHomSL (R := R) 3
      ⟨(phiTwoHomSL (R := R) 3 g : Matrix _ _ R).submatrix e e, by
        rw [det_submatrix_equiv_self, (phiTwoHomSL (R := R) 3 g).2]⟩ :
      Matrix _ _ R).submatrix e e = (g : Matrix (Fin 3) (Fin 3) R) := by
  intro e
  have hsq := mCompound_two_three_sq (g : Matrix (Fin 3) (Fin 3) R)
  dsimp only at hsq
  rw [g.2, one_smul] at hsq
  exact hsq

/-- For `n = 3`, `φ_2` on `SO(3, R)` is an involution (`main.tex` lines 664–666). -/
theorem phiTwoHomSO_three_involutive (g : specialOrthogonalGroup (Fin 3) R) :
    let e : Fin 3 ≃ Fin (Nat.choose 3 2) := finCongr (by decide)
    (phiTwoHom (R := R) 3
      { val := (phiTwoHomSO (R := R) 3 g).1.submatrix e e
        inv := (phiTwoHomSO (R := R) 3 g⁻¹).1.submatrix e e
        val_inv := by
          ext i j
          simp only [Matrix.mul_apply, submatrix_apply]
          rw [e.sum_comp (fun k ↦
            (phiTwoHomSO (R := R) 3 g).1 (e i) k * (phiTwoHomSO (R := R) 3 g⁻¹).1 k (e j))]
          change ((phiTwoHomSO (R := R) 3 g).1 * (phiTwoHomSO (R := R) 3 g⁻¹).1) (e i) (e j) = _
          rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, OneMemClass.coe_one,
            Matrix.one_apply, Matrix.one_apply]
          simp [e.injective.eq_iff]
        inv_val := by
          ext i j
          simp only [Matrix.mul_apply, submatrix_apply]
          rw [e.sum_comp (fun k ↦
            (phiTwoHomSO (R := R) 3 g⁻¹).1 (e i) k * (phiTwoHomSO (R := R) 3 g).1 k (e j))]
          change ((phiTwoHomSO (R := R) 3 g⁻¹).1 * (phiTwoHomSO (R := R) 3 g).1) (e i) (e j) = _
          rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one,
            Matrix.one_apply, Matrix.one_apply]
          simp [e.injective.eq_iff] } :
      Matrix _ _ R).submatrix e e = (g : Matrix (Fin 3) (Fin 3) R) := by
  intro e
  have hsq := mCompound_two_three_sq (g : Matrix (Fin 3) (Fin 3) R)
  dsimp only at hsq
  rw [(mem_specialOrthogonalGroup_iff.mp g.2).2, one_smul] at hsq
  exact hsq

end OrderTwoCompound

/-! ### 4. General order-`p` determinant, invertibility, and group homomorphisms -/

section GeneralGroupHom

variable {R : Type*} [CommRing R]

/-- **Sylvester–Franke determinant law** for `1 ≤ p`:
`(m_p(a)).det = a.det ^ (n - 1).choose (p - 1)`, repairing the exponent `p` misprint in
`main.tex` line 676. -/
theorem det_mCompound {p n : ℕ} (hp : 1 ≤ p) (a : Matrix (Fin n) (Fin n) R) :
    (mCompound p a).det = a.det ^ (n - 1).choose (p - 1) :=
  det_lexCompound hp a

/-- For `1 ≤ p ≤ n`, `m_p(a)` is invertible if and only if `a` is invertible
(`main.tex` line 676). -/
theorem isUnit_mCompound_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (a : Matrix (Fin n) (Fin n) R) :
    IsUnit (mCompound p a) ↔ IsUnit a :=
  isUnit_lexCompound_iff hp hpn a

/-- The group homomorphism `φ_p : GL (Fin n) R →* GL (Fin (n.choose p)) R`
(`main.tex` line 677). -/
noncomputable def phiCompoundHom (p n : ℕ) : GL (Fin n) R →* GL (Fin (n.choose p)) R :=
  GeneralLinearGroup.lexCompoundHom p

/-- Coercion of `phiCompoundHom p n g` to a matrix is `mCompound p g`. -/
@[simp]
theorem coe_phiCompoundHom (p n : ℕ) (g : GL (Fin n) R) :
    (phiCompoundHom p n g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      mCompound p (g : Matrix (Fin n) (Fin n) R) :=
  rfl

/-- Restriction of `φ_p` to `SpecialLinearGroup (Fin n) R`. -/
noncomputable def phiCompoundHomSL (p n : ℕ) :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin (n.choose p)) R :=
  SpecialLinearGroup.lexCompoundHom p

/-- Restriction of `φ_p` to `specialOrthogonalGroup (Fin n) R`. -/
noncomputable def phiCompoundHomSO (p n : ℕ) :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin (n.choose p)) R :=
  SpecialOrthogonalGroup.lexCompoundHom p

/-- **Exact kernel of `φ_p` on `GL (Fin n) R`** (`1 ≤ p`, `p + 1 ≤ n`):
`g ∈ (phiCompoundHom p n).ker` if and only if `g = c • 1` for some `c : R` with `c ^ p = 1`,
repairing the injectivity claim in `main.tex` line 677. -/
theorem mem_ker_phiCompoundHom_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n)
    (g : GL (Fin n) R) :
    g ∈ (phiCompoundHom (R := R) p n).ker ↔
      ∃ c : R, c ^ p = 1 ∧ (g : Matrix (Fin n) (Fin n) R) = c • 1 :=
  GeneralLinearGroup.mem_ker_lexCompoundHom_iff hp hpn g

end GeneralGroupHom

end Papers.arxiv_2406_03998
