/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Matteo Nerini, Shanpu Shen,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM
   Communications: Circuit-Based Modeling and Optimization", arXiv:2405.07297 (v2),
   https://arxiv.org/abs/2405.07297v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07297.Defs
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Cayley

/-!
# Wideband BD-RIS SISO-OFDM System Model and Scattering-Admittance Relations

This module formalizes the wideband beyond-diagonal reconfigurable intelligent surface (BD-RIS)
SISO-OFDM signal and channel model, the proof of Proposition 1 via stride permutations and unitary
circulant diagonalization, and the unitary/symmetry properties of lossless reciprocal scattering
matrices obtained from purely imaginary symmetric admittance matrices via the Cayley transform.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Block-circulant channel extraction**: `extractCirculant_add`,
  `extractCirculant_blockCirculant`, `extractCirculant_tapBlockCirculant`.
- **Stride permutation identities and cascaded block-circulant decomposition**:
  `stridePerm_mul_transpose`, `transpose_stridePerm_mul`, `mul_stridePerm_apply`,
  `transpose_stridePerm_mul_apply`, `conj_stridePerm_apply`, `extractCirculant_mul_three`.
- **DFT expansion and circulant diagonalization**: `sisoOfdmFreqChannel_eq_sum`,
  `dftMatrix_mul_circulant_mul_conjTranspose`, `dftCirculantEigenvalue_zeroPadSeq`,
  `dftMatrix_mul_extractCirculant_blockCirculant`,
  `dftMatrix_mul_extractCirculant_blockCirculant_diag`,
  `dftMatrix_mul_extractCirculant_tapBlockCirculant_diag`.
- **Frequency-domain channel diagonalization (Proposition 1) and OFDM signal model**:
  `sisoOfdmFreqChannel_blockCirculant_eq_diagonal`, `isDiag_sisoOfdmFreqChannel_blockCirculant`,
  `sisoOfdmFreqChannel_blockCirculant_eq_diagonal_dftEigenvalue`,
  `sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal`,
  `isDiag_sisoOfdmFreqChannel_tapBlockCirculant`,
  `sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal_of_le`,
  `freqDomainReceived_timeDomainReceived`,
  `freqDomainReceived_timeDomainReceived_apply_of_diagonal`,
  `freqDomainReceived_timeDomainReceived_blockCirculant_apply`,
  `dftMatrix_mul_smul_one_mul_conjTranspose`, `exists_multiTap_bdris_freq_selective`.
- **Scattering-admittance Cayley relations**: `isUnit_admittance_shift_of_isSymm`,
  `isUnit_pureImag_add_admittance_shift_of_isSymm`, `scatteringOfAdmittance_pureImag_eq_cayley`,
  `scatteringOfAdmittance_mem_unitaryGroup`, `scatteringOfAdmittance_isSymm`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2405.07297v2`):
  - Section I (`\label{eq:circulant_mtx}`, eq. (1)): `extractCirculant_blockCirculant`.
  - Section II (`\label{sc:System}`, eqs. (2)–(8)):
    - eqs. (2)–(5): `freqDomainReceived_timeDomainReceived`, `extractCirculant_tapBlockCirculant`,
      `dftMatrix_mul_smul_one_mul_conjTranspose`.
    - Proposition 1, eqs. (6)–(7), and bullets (lines 205–231):
      `sisoOfdmFreqChannel_blockCirculant_eq_diagonal`,
      `isDiag_sisoOfdmFreqChannel_blockCirculant`,
      `sisoOfdmFreqChannel_blockCirculant_eq_diagonal_dftEigenvalue`,
      `sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal`,
      `isDiag_sisoOfdmFreqChannel_tapBlockCirculant`,
      `sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal_of_le`,
      `freqDomainReceived_timeDomainReceived_apply_of_diagonal`,
      `exists_multiTap_bdris_freq_selective`.
    - eq. (8): `isUnit_admittance_shift_of_isSymm`,
      `isUnit_pureImag_add_admittance_shift_of_isSymm`,
      `scatteringOfAdmittance_pureImag_eq_cayley`, `scatteringOfAdmittance_mem_unitaryGroup`,
      `scatteringOfAdmittance_isSymm`.
  - Appendix (`Proof of Proposition 1`, eqs. (39)–(46)):
    - eqs. (39)–(42): `stridePerm_mul_transpose`, `transpose_stridePerm_mul`,
      `mul_stridePerm_apply`, `transpose_stridePerm_mul_apply`, `conj_stridePerm_apply`,
      `extractCirculant_mul_three`.
    - eqs. (43)–(46): `sisoOfdmFreqChannel_eq_sum`,
      `dftMatrix_mul_circulant_mul_conjTranspose`, `dftCirculantEigenvalue_zeroPadSeq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2405_07297

/-! ### Block-Circulant Channel Extraction -/

/-- Extracting a scalar matrix slice commutes with matrix addition. -/
@[simp]
theorem extractCirculant_add {N : ℕ} {α β R : Type*} [Add R]
    (A B : Matrix (Fin N × α) (Fin N × β) R) (i : α) (j : β) :
    extractCirculant (A + B) i j = extractCirculant A i j + extractCirculant B i j := by
  ext p q
  simp only [extractCirculant_apply, Matrix.add_apply]

/-- Extracting the `(i, j)` scalar slice of a block-circulant matrix yields the scalar circulant
matrix determined by the `(i, j)` entries of its blocks. -/
theorem extractCirculant_blockCirculant {N : ℕ} {α β R : Type*}
    (B : Fin N → Matrix α β R) (i : α) (j : β) :
    extractCirculant (Matrix.blockCirculant B) i j = Matrix.circulant (fun k ↦ B k i j) := by
  ext p q
  rw [extractCirculant_apply, Matrix.blockCirculant_apply, Matrix.circulant_apply]

/-- Extracting the `(i, j)` scalar slice of a zero-padded tap block-circulant matrix yields the
scalar circulant matrix of the zero-padded scalar tap sequence. -/
theorem extractCirculant_tapBlockCirculant {D N : ℕ} {α β R : Type*} [Zero R]
    (h : Fin D → Matrix α β R) (i : α) (j : β) :
    extractCirculant (tapBlockCirculant N h) i j =
      Matrix.circulant (zeroPadSeq N (fun k ↦ h k i j)) := by
  rw [tapBlockCirculant_def, extractCirculant_blockCirculant]
  congr 1
  funext m
  by_cases hm : (m : ℕ) < D
  · rw [zeroPadSeq_apply_of_lt h hm, zeroPadSeq_apply_of_lt (fun k ↦ h k i j) hm]
  · have hge : D ≤ (m : ℕ) := Nat.le_of_not_lt hm
    rw [zeroPadSeq_apply_of_ge h hge, zeroPadSeq_apply_of_ge (fun k ↦ h k i j) hge,
      Matrix.zero_apply]

/-! ### Stride Permutation Identities and Cascaded Block-Circulant Decomposition -/

/-- Right-orthogonality of the stride permutation matrix:
`stridePerm N M * (stridePerm N M)ᵀ = 1`. -/
theorem stridePerm_mul_transpose (N M : ℕ) :
    stridePerm N M * (stridePerm N M)ᵀ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  trans ∑ q : Fin M × Fin N, if q = (p₁.2, p₁.1) then stridePerm N M p₂ q else 0
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply, stridePerm_apply]
    by_cases hq : q = (p₁.2, p₁.1)
    · subst hq; simp [stridePerm_apply]
    · have hne : ¬ (p₁.1 = q.2 ∧ p₁.2 = q.1) := by
        intro ⟨h1, h2⟩
        exact hq (Prod.ext h2.symm h1.symm)
      simp [hq, hne]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, stridePerm_apply]
    by_cases hp : p₁ = p₂
    · subst hp; simp
    · have hne : ¬ (p₂.1 = p₁.1 ∧ p₂.2 = p₁.2) := by
        intro ⟨h1, h2⟩
        exact hp (Prod.ext h1.symm h2.symm)
      simp [hp, hne]

/-- Left-orthogonality of the stride permutation matrix:
`(stridePerm N M)ᵀ * stridePerm N M = 1`. -/
theorem transpose_stridePerm_mul (N M : ℕ) :
    (stridePerm N M)ᵀ * stridePerm N M = 1 := by
  ext q₁ q₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  trans ∑ p : Fin N × Fin M, if p = (q₁.2, q₁.1) then stridePerm N M p q₂ else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply, stridePerm_apply]
    by_cases hp : p = (q₁.2, q₁.1)
    · subst hp; simp [stridePerm_apply]
    · have hne : ¬ (p.1 = q₁.2 ∧ p.2 = q₁.1) := by
        intro ⟨h1, h2⟩
        exact hp (Prod.ext h1 h2)
      simp [hp, hne]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, stridePerm_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · have hne : ¬ (q₁.2 = q₂.2 ∧ q₁.1 = q₂.1) := by
        intro ⟨h1, h2⟩
        exact hq (Prod.ext h2 h1)
      simp [hq, hne]

/-- Right-multiplication by the stride permutation permutes the column indices of an
`(N × 1) × (N × M)` matrix into `M` contiguous `N × N` slices. -/
theorem mul_stridePerm_apply {N M : ℕ}
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (p q : Fin N) (i : Fin M) :
    (HbarRI * stridePerm N M) (p, ()) (i, q) = extractCirculant HbarRI () i p q := by
  rw [Matrix.mul_apply, extractCirculant_apply]
  trans ∑ r : Fin N × Fin M, if r = (q, i) then HbarRI (p, ()) r else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [stridePerm_apply]
    by_cases hr : r = (q, i)
    · subst hr; simp
    · have hne : ¬ (r.1 = q ∧ r.2 = i) := by
        intro ⟨h1, h2⟩
        exact hr (Prod.ext h1 h2)
      simp [hr, hne]
  · simp

/-- Left-multiplication by the transposed stride permutation permutes the row indices of an
`(N × M) × (N × 1)` matrix into `M` stacked `N × N` slices. -/
theorem transpose_stridePerm_mul_apply {N M : ℕ}
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ)
    (j : Fin M) (p q : Fin N) :
    ((stridePerm N M)ᵀ * HbarIT) (j, p) (q, ()) = extractCirculant HbarIT j () p q := by
  rw [Matrix.mul_apply, extractCirculant_apply]
  trans ∑ r : Fin N × Fin M, if r = (p, j) then HbarIT r (q, ()) else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, stridePerm_apply]
    by_cases hr : r = (p, j)
    · subst hr; simp
    · have hne : ¬ (r.1 = p ∧ r.2 = j) := by
        intro ⟨h1, h2⟩
        exact hr (Prod.ext h1 h2)
      simp [hr, hne]
  · simp

/-- Conjugating an `(N × M) × (N × M)` matrix by the stride permutation groups its entries into an
`M × M` block matrix whose `(i, j)` block is the extracted `N × N` slice. -/
theorem conj_stridePerm_apply {N M : ℕ}
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (i j : Fin M) (p q : Fin N) :
    ((stridePerm N M)ᵀ * Thetabar * stridePerm N M) (i, p) (j, q) =
      extractCirculant Thetabar i j p q := by
  rw [Matrix.mul_apply]
  trans ∑ r : Fin N × Fin M, if r = (q, j) then ((stridePerm N M)ᵀ * Thetabar) (i, p) r else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [stridePerm_apply]
    by_cases hr : r = (q, j)
    · subst hr; simp
    · have hne : ¬ (r.1 = q ∧ r.2 = j) := by
        intro ⟨h1, h2⟩
        exact hr (Prod.ext h1 h2)
      simp [hr, hne]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, extractCirculant_apply]
    trans ∑ s : Fin N × Fin M, if s = (p, i) then Thetabar s (q, j) else 0
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.transpose_apply, stridePerm_apply]
      by_cases hs : s = (p, i)
      · subst hs; simp
      · have hne : ¬ (s.1 = p ∧ s.2 = i) := by
          intro ⟨h1, h2⟩
          exact hs (Prod.ext h1 h2)
        simp [hs, hne]
    · simp

/-- Cascading three block matrices of dimensions `(N × 1) × (N × M)`, `(N × M) × (N × M)`, and
`(N × M) × (N × 1)` decomposes as the double sum of products of extracted `N × N` slices. -/
theorem extractCirculant_mul_three {N M : ℕ}
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ) :
    extractCirculant (HbarRI * Thetabar * HbarIT) () () =
      ∑ i : Fin M, ∑ j : Fin M,
        extractCirculant HbarRI () i * extractCirculant Thetabar i j *
          extractCirculant HbarIT j () := by
  have hG : stridePerm N M * (stridePerm N M)ᵀ = 1 := stridePerm_mul_transpose N M
  have hprod :
      HbarRI * Thetabar * HbarIT =
        (HbarRI * stridePerm N M) * ((stridePerm N M)ᵀ * Thetabar * stridePerm N M) *
          ((stridePerm N M)ᵀ * HbarIT) := by
    calc HbarRI * Thetabar * HbarIT
        = HbarRI * (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) * Thetabar *
            ((1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) * HbarIT) := by
          simp only [Matrix.mul_one, Matrix.one_mul]
      _ = HbarRI * (stridePerm N M * (stridePerm N M)ᵀ) * Thetabar *
            ((stridePerm N M * (stridePerm N M)ᵀ) * HbarIT) := by rw [hG]
      _ = (HbarRI * stridePerm N M) * ((stridePerm N M)ᵀ * Thetabar * stridePerm N M) *
            ((stridePerm N M)ᵀ * HbarIT) := by simp only [Matrix.mul_assoc]
  ext p q
  have hRHS :
      (∑ i : Fin M, ∑ j : Fin M,
        extractCirculant HbarRI () i * extractCirculant Thetabar i j *
          extractCirculant HbarIT j ()) p q =
        ∑ j : Fin M, ∑ i : Fin M, ∑ x : Fin N,
          (∑ u : Fin N,
            extractCirculant HbarRI () i p u * extractCirculant Thetabar i j u x) *
            extractCirculant HbarIT j () x q := by
      simp only [Matrix.sum_apply, Matrix.mul_apply]
      exact Finset.sum_comm
  rw [extractCirculant_apply, hprod, Matrix.mul_apply, Fintype.sum_prod_type, hRHS]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ x : Fin N,
        ((HbarRI * stridePerm N M) * ((stridePerm N M)ᵀ * Thetabar * stridePerm N M))
          (p, ()) (j, x) * ((stridePerm N M)ᵀ * HbarIT) (j, x) (q, ())
      = ∑ x : Fin N,
          (∑ i : Fin M, ∑ u : Fin N,
            (HbarRI * stridePerm N M) (p, ()) (i, u) *
              ((stridePerm N M)ᵀ * Thetabar * stridePerm N M) (i, u) (j, x)) *
            ((stridePerm N M)ᵀ * HbarIT) (j, x) (q, ()) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
    _ = ∑ x : Fin N, ∑ i : Fin M,
          (∑ u : Fin N,
            extractCirculant HbarRI () i p u * extractCirculant Thetabar i j u x) *
            extractCirculant HbarIT j () x q := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, transpose_stridePerm_mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_stridePerm_apply, conj_stridePerm_apply]
    _ = ∑ i : Fin M, ∑ x : Fin N,
          (∑ u : Fin N,
            extractCirculant HbarRI () i p u * extractCirculant Thetabar i j u x) *
            extractCirculant HbarIT j () x q := Finset.sum_comm

/-! ### DFT Expansion and Circulant Diagonalization -/

/-- Unitary DFT expansion of the frequency-domain SISO-OFDM channel into the sum of the direct
link and the `M × M` cascaded RIS frequency-domain path products. -/
theorem sisoOfdmFreqChannel_eq_sum {N M : ℕ} [NeZero N]
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ) :
    sisoOfdmFreqChannel HbarRT HbarRI Thetabar HbarIT =
      Matrix.dftMatrix N * extractCirculant HbarRT () () * (Matrix.dftMatrix N)ᴴ +
        ∑ i : Fin M, ∑ j : Fin M,
          (Matrix.dftMatrix N * extractCirculant HbarRI () i * (Matrix.dftMatrix N)ᴴ) *
            (Matrix.dftMatrix N * extractCirculant Thetabar i j * (Matrix.dftMatrix N)ᴴ) *
            (Matrix.dftMatrix N * extractCirculant HbarIT j () * (Matrix.dftMatrix N)ᴴ) := by
  have hF : (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N = 1 :=
    Matrix.dftMatrix_conjTranspose_mul_self N
  rw [sisoOfdmFreqChannel_def, extractCirculant_add, extractCirculant_mul_three]
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc Matrix.dftMatrix N *
          (extractCirculant HbarRI () i * extractCirculant Thetabar i j *
            extractCirculant HbarIT j ()) *
          (Matrix.dftMatrix N)ᴴ
      = Matrix.dftMatrix N * extractCirculant HbarRI () i * 1 *
          extractCirculant Thetabar i j * 1 * extractCirculant HbarIT j () *
          (Matrix.dftMatrix N)ᴴ := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.dftMatrix N * extractCirculant HbarRI () i *
          ((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) *
          extractCirculant Thetabar i j *
          ((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) *
          extractCirculant HbarIT j () * (Matrix.dftMatrix N)ᴴ := by
        rw [hF]
    _ = (Matrix.dftMatrix N * extractCirculant HbarRI () i * (Matrix.dftMatrix N)ᴴ) *
          (Matrix.dftMatrix N * extractCirculant Thetabar i j * (Matrix.dftMatrix N)ᴴ) *
          (Matrix.dftMatrix N * extractCirculant HbarIT j () * (Matrix.dftMatrix N)ᴴ) := by
        simp only [Matrix.mul_assoc]

/-- Unitary diagonalization of a column-circulant matrix `Matrix.circulant c` by `Matrix.dftMatrix`:
`dftMatrix N * Matrix.circulant c * (dftMatrix N)ᴴ = diagonal (dftCirculantEigenvalue c)`. -/
theorem dftMatrix_mul_circulant_mul_conjTranspose {N : ℕ} [NeZero N] (c : Fin N → ℂ) :
    Matrix.dftMatrix N * Matrix.circulant c * (Matrix.dftMatrix N)ᴴ =
      Matrix.diagonal (Matrix.dftCirculantEigenvalue c) := by
  have h := congrArg Matrix.transpose
    (Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix c)
  have hFhT : ((Matrix.dftMatrix N)ᴴ)ᵀ = (Matrix.dftMatrix N)ᴴ := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    exact congrArg star (congrFun (congrFun (Matrix.transpose_dftMatrix N) a) b).symm
  have hdiagT :
      (Matrix.diagonal (Matrix.dftCirculantEigenvalue c))ᵀ =
        Matrix.diagonal (Matrix.dftCirculantEigenvalue c) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.transpose_apply, hab, eq_comm]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_dftMatrix,
    Matrix.transpose_rowCirculant, hFhT, hdiagT, ← Matrix.mul_assoc] at h
  exact h

/-- DFT circulant eigenvalue of a zero-padded `D`-tap sequence (`D ≤ N`) reduces to the `D`-term
Fourier transform sum. -/
theorem dftCirculantEigenvalue_zeroPadSeq {D N : ℕ} (hD : D ≤ N) (h : Fin D → ℂ) (n : Fin N) :
    Matrix.dftCirculantEigenvalue (zeroPadSeq N h) n =
      ∑ k : Fin D,
        h k * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) := by
  rw [Matrix.dftCirculantEigenvalue_def]
  let S : Finset (Fin N) := Finset.univ.image (Fin.castLE hD)
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin N)), j ∉ S →
      zeroPadSeq N h j *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (N : ℂ)) = 0 := by
    intro j _ hj
    have hnot : ¬ ((j : ℕ) < D) := by
      intro hlt
      apply hj
      refine Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, ?_⟩
      ext
      rfl
    rw [zeroPadSeq_apply_of_ge h (Nat.le_of_not_lt hnot), zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((Fin.castLE hD k : Fin N) : ℕ) < D := by simp
    rw [zeroPadSeq_apply_of_lt h hk]
    have hfin : (⟨(Fin.castLE hD k : ℕ), hk⟩ : Fin D) = k := by
      ext; rfl
    rw [hfin]
    rfl
  · intro a _ b _ hab
    exact Fin.castLE_injective hD hab

/-- Unitary DFT diagonalization of an extracted scalar slice of a block-circulant matrix. -/
theorem dftMatrix_mul_extractCirculant_blockCirculant {N : ℕ} [NeZero N] {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (i : α) (j : β) :
    Matrix.dftMatrix N * extractCirculant (Matrix.blockCirculant B) i j *
        (Matrix.dftMatrix N)ᴴ =
      Matrix.diagonal (Matrix.dftCirculantEigenvalue (fun k ↦ B k i j)) := by
  rw [extractCirculant_blockCirculant]
  exact dftMatrix_mul_circulant_mul_conjTranspose (fun k ↦ B k i j)

/-- Diagonal entries of the DFT-transformed scalar slice of a block-circulant matrix equal the
corresponding DFT circulant eigenvalues. -/
theorem dftMatrix_mul_extractCirculant_blockCirculant_diag {N : ℕ} [NeZero N] {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (i : α) (j : β) (n : Fin N) :
    (Matrix.dftMatrix N * extractCirculant (Matrix.blockCirculant B) i j *
        (Matrix.dftMatrix N)ᴴ) n n =
      Matrix.dftCirculantEigenvalue (fun k ↦ B k i j) n := by
  rw [dftMatrix_mul_extractCirculant_blockCirculant, Matrix.diagonal_apply_eq]

/-- Diagonal entries of the DFT-transformed scalar slice of a tap block-circulant matrix equal
the DFT circulant eigenvalues of the zero-padded tap sequence. -/
theorem dftMatrix_mul_extractCirculant_tapBlockCirculant_diag {D N : ℕ} [NeZero N] {α β : Type*}
    (h : Fin D → Matrix α β ℂ) (i : α) (j : β) (n : Fin N) :
    (Matrix.dftMatrix N * extractCirculant (tapBlockCirculant N h) i j *
        (Matrix.dftMatrix N)ᴴ) n n =
      Matrix.dftCirculantEigenvalue (zeroPadSeq N (fun k ↦ h k i j)) n := by
  rw [extractCirculant_tapBlockCirculant, dftMatrix_mul_circulant_mul_conjTranspose,
    Matrix.diagonal_apply_eq]

/-! ### Frequency-Domain Channel Diagonalization and OFDM Signal Model -/

/-- Eigenvalue form of the frequency-domain SISO-OFDM channel diagonalization in terms of
`Matrix.dftCirculantEigenvalue`. -/
theorem sisoOfdmFreqChannel_blockCirculant_eq_diagonal_dftEigenvalue {N M : ℕ} [NeZero N]
    (B_RT : Fin N → Matrix Unit Unit ℂ)
    (B_RI : Fin N → Matrix Unit (Fin M) ℂ)
    (B_Theta : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (B_IT : Fin N → Matrix (Fin M) Unit ℂ) :
    sisoOfdmFreqChannel (Matrix.blockCirculant B_RT) (Matrix.blockCirculant B_RI)
        (Matrix.blockCirculant B_Theta) (Matrix.blockCirculant B_IT) =
      Matrix.diagonal (fun n ↦ subcarrierChannel
        (Matrix.dftCirculantEigenvalue (fun k ↦ B_RT k () ()) n)
        (fun i ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_RI k () i) n)
        (Matrix.of fun i j ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_Theta k i j) n)
        (fun j ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_IT k j ()) n)) := by
  rw [sisoOfdmFreqChannel_eq_sum]
  simp only [dftMatrix_mul_extractCirculant_blockCirculant, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, subcarrierChannel_def, dotProduct, Matrix.mulVec,
    Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Finset.mul_sum, mul_assoc]
  · simp [hpq]

/-- For block-circulant time-domain channels, the frequency-domain BD-RIS-aided SISO-OFDM
channel matrix is diagonal with diagonal entries given by the narrowband subcarrier channel
formula evaluated on the DFT-transformed scalar channel slices. -/
theorem sisoOfdmFreqChannel_blockCirculant_eq_diagonal {N M : ℕ} [NeZero N]
    (B_RT : Fin N → Matrix Unit Unit ℂ)
    (B_RI : Fin N → Matrix Unit (Fin M) ℂ)
    (B_Theta : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (B_IT : Fin N → Matrix (Fin M) Unit ℂ) :
    sisoOfdmFreqChannel (Matrix.blockCirculant B_RT) (Matrix.blockCirculant B_RI)
        (Matrix.blockCirculant B_Theta) (Matrix.blockCirculant B_IT) =
      Matrix.diagonal (fun n ↦ subcarrierChannel
        ((Matrix.dftMatrix N * extractCirculant (Matrix.blockCirculant B_RT) () () *
          (Matrix.dftMatrix N)ᴴ) n n)
        (fun i ↦ (Matrix.dftMatrix N * extractCirculant (Matrix.blockCirculant B_RI) () i *
          (Matrix.dftMatrix N)ᴴ) n n)
        (Matrix.of fun i j ↦ (Matrix.dftMatrix N *
          extractCirculant (Matrix.blockCirculant B_Theta) i j * (Matrix.dftMatrix N)ᴴ) n n)
        (fun j ↦ (Matrix.dftMatrix N * extractCirculant (Matrix.blockCirculant B_IT) j () *
          (Matrix.dftMatrix N)ᴴ) n n)) := by
  rw [sisoOfdmFreqChannel_blockCirculant_eq_diagonal_dftEigenvalue]
  congr 1
  funext n
  simp only [dftMatrix_mul_extractCirculant_blockCirculant_diag]

/-- The frequency-domain BD-RIS-aided SISO-OFDM channel matrix of block-circulant time-domain
channels is diagonal. -/
theorem isDiag_sisoOfdmFreqChannel_blockCirculant {N M : ℕ} [NeZero N]
    (B_RT : Fin N → Matrix Unit Unit ℂ)
    (B_RI : Fin N → Matrix Unit (Fin M) ℂ)
    (B_Theta : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (B_IT : Fin N → Matrix (Fin M) Unit ℂ) :
    (sisoOfdmFreqChannel (Matrix.blockCirculant B_RT) (Matrix.blockCirculant B_RI)
      (Matrix.blockCirculant B_Theta) (Matrix.blockCirculant B_IT)).IsDiag := by
  rw [sisoOfdmFreqChannel_blockCirculant_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- Specialization of the frequency-domain SISO-OFDM channel diagonalization to zero-padded
finite-tap impulse responses. -/
theorem sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal
    {N M D_RT D_RI D_I D_IT : ℕ} [NeZero N]
    (hbarRT : Fin D_RT → Matrix Unit Unit ℂ)
    (hbarRI : Fin D_RI → Matrix Unit (Fin M) ℂ)
    (Thetabar : Fin D_I → Matrix (Fin M) (Fin M) ℂ)
    (hbarIT : Fin D_IT → Matrix (Fin M) Unit ℂ) :
    sisoOfdmFreqChannel (tapBlockCirculant N hbarRT) (tapBlockCirculant N hbarRI)
        (tapBlockCirculant N Thetabar) (tapBlockCirculant N hbarIT) =
      Matrix.diagonal (fun n ↦ subcarrierChannel
        ((Matrix.dftMatrix N * extractCirculant (tapBlockCirculant N hbarRT) () () *
          (Matrix.dftMatrix N)ᴴ) n n)
        (fun i ↦ (Matrix.dftMatrix N * extractCirculant (tapBlockCirculant N hbarRI) () i *
          (Matrix.dftMatrix N)ᴴ) n n)
        (Matrix.of fun i j ↦ (Matrix.dftMatrix N *
          extractCirculant (tapBlockCirculant N Thetabar) i j * (Matrix.dftMatrix N)ᴴ) n n)
        (fun j ↦ (Matrix.dftMatrix N * extractCirculant (tapBlockCirculant N hbarIT) j () *
          (Matrix.dftMatrix N)ᴴ) n n)) := by
  simp only [tapBlockCirculant_def]
  exact sisoOfdmFreqChannel_blockCirculant_eq_diagonal _ _ _ _

/-- The frequency-domain SISO-OFDM channel matrix of zero-padded tap block-circulant channels is
diagonal. -/
theorem isDiag_sisoOfdmFreqChannel_tapBlockCirculant
    {N M D_RT D_RI D_I D_IT : ℕ} [NeZero N]
    (hbarRT : Fin D_RT → Matrix Unit Unit ℂ)
    (hbarRI : Fin D_RI → Matrix Unit (Fin M) ℂ)
    (Thetabar : Fin D_I → Matrix (Fin M) (Fin M) ℂ)
    (hbarIT : Fin D_IT → Matrix (Fin M) Unit ℂ) :
    (sisoOfdmFreqChannel (tapBlockCirculant N hbarRT) (tapBlockCirculant N hbarRI)
      (tapBlockCirculant N Thetabar) (tapBlockCirculant N hbarIT)).IsDiag := by
  rw [sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- Explicit Fourier-tap specialization of the frequency-domain SISO-OFDM channel diagonalization
when all tap lengths are bounded by the number of subcarriers `N`. -/
theorem sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal_of_le
    {N M D_RT D_RI D_I D_IT : ℕ} [NeZero N]
    (hRT : D_RT ≤ N) (hRI : D_RI ≤ N) (hI : D_I ≤ N) (hIT : D_IT ≤ N)
    (hbarRT : Fin D_RT → Matrix Unit Unit ℂ)
    (hbarRI : Fin D_RI → Matrix Unit (Fin M) ℂ)
    (Thetabar : Fin D_I → Matrix (Fin M) (Fin M) ℂ)
    (hbarIT : Fin D_IT → Matrix (Fin M) Unit ℂ) :
    sisoOfdmFreqChannel (tapBlockCirculant N hbarRT) (tapBlockCirculant N hbarRI)
        (tapBlockCirculant N Thetabar) (tapBlockCirculant N hbarIT) =
      Matrix.diagonal (fun n : Fin N ↦ subcarrierChannel
        (∑ k : Fin D_RT, hbarRT k () () *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)))
        (fun i ↦ ∑ k : Fin D_RI, hbarRI k () i *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)))
        (Matrix.of fun i j ↦ ∑ k : Fin D_I, Thetabar k i j *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)))
        (fun j ↦ ∑ k : Fin D_IT, hbarIT k j () *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)))) := by
  rw [sisoOfdmFreqChannel_tapBlockCirculant_eq_diagonal]
  congr 1
  funext n
  simp only [dftMatrix_mul_extractCirculant_tapBlockCirculant_diag]
  rw [subcarrierChannel_def, subcarrierChannel_def, dftCirculantEigenvalue_zeroPadSeq hRT]
  congr 1
  congr 1
  · funext i
    exact dftCirculantEigenvalue_zeroPadSeq hRI (fun k ↦ hbarRI k () i) n
  · congr 1
    · ext i j
      simp only [Matrix.of_apply]
      exact dftCirculantEigenvalue_zeroPadSeq hI (fun k ↦ Thetabar k i j) n
    · funext j
      exact dftCirculantEigenvalue_zeroPadSeq hIT (fun k ↦ hbarIT k j ()) n

/-- End-to-end discrete-frequency OFDM input-output equation relating the frequency-domain
received vector to the effective frequency-domain channel matrix applied to the frequency-domain
symbol vector plus DFT-transformed noise. -/
theorem freqDomainReceived_timeDomainReceived {N M : ℕ}
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ)
    (s : Fin N → ℂ) (zbar : Fin N × Unit → ℂ) :
    freqDomainReceived (timeDomainReceived HbarRT HbarRI Thetabar HbarIT
        (fun p ↦ timeDomainSymbol s p.1) zbar) =
      sisoOfdmFreqChannel HbarRT HbarRI Thetabar HbarIT *ᵥ s + freqDomainReceived zbar := by
  rw [freqDomainReceived_def, freqDomainReceived_def, sisoOfdmFreqChannel_def]
  have hsplit :
      (fun p : Fin N ↦ timeDomainReceived HbarRT HbarRI Thetabar HbarIT
          (fun r ↦ timeDomainSymbol s r.1) zbar (p, ())) =
        extractCirculant (HbarRT + HbarRI * Thetabar * HbarIT) () () *ᵥ timeDomainSymbol s +
          fun p : Fin N ↦ zbar (p, ()) := by
    ext p
    simp only [timeDomainReceived_def, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_unique, extractCirculant_apply]
  rw [hsplit, Matrix.mulVec_add, timeDomainSymbol_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Subcarrier-wise parallel narrowband input-output relation whenever the frequency-domain SISO
channel matrix is diagonal. -/
theorem freqDomainReceived_timeDomainReceived_apply_of_diagonal {N M : ℕ}
    {HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ}
    {HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ}
    {Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    {HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ}
    {h : Fin N → ℂ}
    (hH : sisoOfdmFreqChannel HbarRT HbarRI Thetabar HbarIT = Matrix.diagonal h)
    (s : Fin N → ℂ) (zbar : Fin N × Unit → ℂ) (n : Fin N) :
    freqDomainReceived (timeDomainReceived HbarRT HbarRI Thetabar HbarIT
        (fun p ↦ timeDomainSymbol s p.1) zbar) n =
      h n * s n + freqDomainReceived zbar n := by
  rw [freqDomainReceived_timeDomainReceived, hH, Pi.add_apply, Matrix.mulVec_diagonal]

/-- Subcarrier-wise parallel narrowband input-output relation for block-circulant time-domain
channels. -/
theorem freqDomainReceived_timeDomainReceived_blockCirculant_apply {N M : ℕ} [NeZero N]
    (B_RT : Fin N → Matrix Unit Unit ℂ)
    (B_RI : Fin N → Matrix Unit (Fin M) ℂ)
    (B_Theta : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (B_IT : Fin N → Matrix (Fin M) Unit ℂ)
    (s : Fin N → ℂ) (zbar : Fin N × Unit → ℂ) (n : Fin N) :
    freqDomainReceived (timeDomainReceived (Matrix.blockCirculant B_RT)
        (Matrix.blockCirculant B_RI) (Matrix.blockCirculant B_Theta)
        (Matrix.blockCirculant B_IT) (fun p ↦ timeDomainSymbol s p.1) zbar) n =
      subcarrierChannel
        (Matrix.dftCirculantEigenvalue (fun k ↦ B_RT k () ()) n)
        (fun i ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_RI k () i) n)
        (Matrix.of fun i j ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_Theta k i j) n)
        (fun j ↦ Matrix.dftCirculantEigenvalue (fun k ↦ B_IT k j ()) n) * s n +
        freqDomainReceived zbar n :=
  freqDomainReceived_timeDomainReceived_apply_of_diagonal
    (sisoOfdmFreqChannel_blockCirculant_eq_diagonal_dftEigenvalue B_RT B_RI B_Theta B_IT)
    s zbar n

/-- Unitary invariance of isotropic AWGN covariance under the normalized DFT matrix. -/
theorem dftMatrix_mul_smul_one_mul_conjTranspose (N : ℕ) [NeZero N] (sigmaSq : ℝ) :
    Matrix.dftMatrix N * ((sigmaSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
        (Matrix.dftMatrix N)ᴴ =
      (sigmaSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.dftMatrix_mul_conjTranspose_self]

/-- Existence of a two-subcarrier, two-element, two-tap BD-RIS impulse response whose
frequency-domain scattering matrix at the first subcarrier is non-diagonal and differs from the
scattering matrix at the second subcarrier. -/
theorem exists_multiTap_bdris_freq_selective :
    ∃ Thetabar : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      let HTheta := tapBlockCirculant 2 Thetabar
      let Theta : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦
        Matrix.of fun i j ↦
          (Matrix.dftMatrix 2 * extractCirculant HTheta i j * (Matrix.dftMatrix 2)ᴴ) n n
      ¬ (Theta 0).IsDiag ∧ Theta 0 ≠ Theta 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  refine ⟨fun _ ↦ B, ?_⟩
  dsimp only
  have hdiag : ∀ (n i j : Fin 2),
      (Matrix.dftMatrix 2 * extractCirculant (tapBlockCirculant 2 (fun _ : Fin 2 ↦ B)) i j *
        (Matrix.dftMatrix 2)ᴴ) n n =
        B i j + B i j * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / 2) := by
    intro n i j
    rw [dftMatrix_mul_extractCirculant_tapBlockCirculant_diag,
      dftCirculantEigenvalue_zeroPadSeq (le_refl 2), Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one]
  have h01 :
      (Matrix.of fun i j ↦
        (Matrix.dftMatrix 2 * extractCirculant (tapBlockCirculant 2 (fun _ : Fin 2 ↦ B)) i j *
          (Matrix.dftMatrix 2)ᴴ) 0 0) 0 1 = 2 := by
    rw [Matrix.of_apply, hdiag 0 0 1]
    simp [B]
    ring
  have h11 :
      (Matrix.of fun i j ↦
        (Matrix.dftMatrix 2 * extractCirculant (tapBlockCirculant 2 (fun _ : Fin 2 ↦ B)) i j *
          (Matrix.dftMatrix 2)ᴴ) 1 1) 0 1 = 0 := by
    rw [Matrix.of_apply, hdiag 1 0 1]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) / 2) = -1 := by
      have harg : -2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) / 2 = -(Real.pi * Complex.I) := by
        simp; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]
    simp [B]
  constructor
  · intro hd
    have hzero := hd (by decide : (0 : Fin 2) ≠ 1)
    dsimp only at hzero
    rw [h01] at hzero
    norm_num at hzero
  · intro heq
    have h01' := congrFun (congrFun heq 0) 1
    rw [h01, h11] at h01'
    norm_num at h01'

/-! ### Scattering-Admittance Properties via Cayley Transform -/

private lemma isHermitian_ofReal_smul_of_isSymm {n : Type*}
    {B : Matrix n n ℝ} (hB : B.IsSymm) (c : ℝ) :
    ((c : ℂ) • B.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  have hij : B j i = B i j := congrFun (congrFun hB.eq i) j
  rw [hij]
  ring

private lemma isSymm_ofReal_smul_of_isSymm {n : Type*}
    {B : Matrix n n ℝ} (hB : B.IsSymm) (c : ℂ) :
    (c • B.map Complex.ofReal).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hij : B j i = B i j := congrFun (congrFun hB.eq i) j
  rw [hij]

/-- For nonzero characteristic admittance `Y0` and real symmetric susceptance `B`, the shifted
admittance matrix `Y0 • 1 + I • B` is invertible. -/
theorem isUnit_admittance_shift_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    IsUnit ((Y0 : ℂ) • (1 : Matrix n n ℂ) + Complex.I • B.map Complex.ofReal) := by
  let A : Matrix n n ℂ := ((-Y0⁻¹ : ℝ) : ℂ) • B.map Complex.ofReal
  have hA : A.IsHermitian := isHermitian_ofReal_smul_of_isSymm hB (-Y0⁻¹)
  have hunit_det : IsUnit (Matrix.det (1 - Complex.I • A)) := hA.isUnit_det_one_sub_I_smul
  have hY0C : (Y0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0
  have hfac :
      (Y0 : ℂ) • (1 : Matrix n n ℂ) + Complex.I • B.map Complex.ofReal =
        (Y0 : ℂ) • (1 - Complex.I • A) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp [hY0C]
    ring
  rw [hfac]
  refine ⟨⟨(Y0 : ℂ) • (1 - Complex.I • A), (Y0 : ℂ)⁻¹ • (1 - Complex.I • A)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hY0C, one_smul,
      Matrix.mul_nonsing_inv _ hunit_det]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hY0C, one_smul,
      Matrix.nonsing_inv_mul _ hunit_det]

/-- Commuted addition order of `isUnit_admittance_shift_of_isSymm`: `I • B + Y0 • 1` is
invertible. -/
theorem isUnit_pureImag_add_admittance_shift_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    IsUnit (Complex.I • B.map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [add_comm]
  exact isUnit_admittance_shift_of_isSymm hY0 hB

/-- For nonzero characteristic admittance `Y0` and real symmetric susceptance `B`, the scattering
matrix of the purely imaginary admittance `I • B` equals the Cayley transform of
`(-Y0⁻¹) • B`. -/
theorem scatteringOfAdmittance_pureImag_eq_cayley {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    scatteringOfAdmittance (Y0 : ℂ) (Complex.I • B.map Complex.ofReal) =
      Matrix.cayley (((-Y0⁻¹ : ℝ) : ℂ) • B.map Complex.ofReal) := by
  let A : Matrix n n ℂ := ((-Y0⁻¹ : ℝ) : ℂ) • B.map Complex.ofReal
  have hA : A.IsHermitian := isHermitian_ofReal_smul_of_isSymm hB (-Y0⁻¹)
  have hunit_det : IsUnit (Matrix.det (1 - Complex.I • A)) := hA.isUnit_det_one_sub_I_smul
  have hY0C : (Y0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0
  have hplus :
      (Y0 : ℂ) • (1 : Matrix n n ℂ) + Complex.I • B.map Complex.ofReal =
        (Y0 : ℂ) • (1 - Complex.I • A) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp [hY0C]
    ring
  have hminus :
      (Y0 : ℂ) • (1 : Matrix n n ℂ) - Complex.I • B.map Complex.ofReal =
        (Y0 : ℂ) • (1 + Complex.I • A) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp [hY0C]
    ring
  have hinv_smul :
      ((Y0 : ℂ) • (1 - Complex.I • A))⁻¹ = (Y0 : ℂ)⁻¹ • (1 - Complex.I • A)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hY0C, one_smul,
      Matrix.nonsing_inv_mul _ hunit_det]
  rw [scatteringOfAdmittance_def, hplus, hminus, hinv_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hY0C, one_smul, ← Matrix.cayley_eq_inv_mul]

/-- The scattering matrix associated with a purely imaginary symmetric admittance matrix and
nonzero real characteristic admittance is unitary (lossless). -/
theorem scatteringOfAdmittance_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    scatteringOfAdmittance (Y0 : ℂ) (Complex.I • B.map Complex.ofReal) ∈
      Matrix.unitaryGroup n ℂ := by
  rw [scatteringOfAdmittance_pureImag_eq_cayley hY0 hB]
  exact (isHermitian_ofReal_smul_of_isSymm hB (-Y0⁻¹)).cayley_mem_unitaryGroup

/-- The scattering matrix associated with a purely imaginary symmetric admittance matrix and
nonzero real characteristic admittance is complex symmetric (reciprocal). -/
theorem scatteringOfAdmittance_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (scatteringOfAdmittance (Y0 : ℂ) (Complex.I • B.map Complex.ofReal)).IsSymm := by
  let A : Matrix n n ℂ := ((-Y0⁻¹ : ℝ) : ℂ) • B.map Complex.ofReal
  have hA_herm : A.IsHermitian := isHermitian_ofReal_smul_of_isSymm hB (-Y0⁻¹)
  have hA_symm : A.IsSymm := isSymm_ofReal_smul_of_isSymm hB ((-Y0⁻¹ : ℝ) : ℂ)
  have hunit_det : IsUnit (Matrix.det (1 - Complex.I • A)) := hA_herm.isUnit_det_one_sub_I_smul
  have hsubT : (1 - Complex.I • A)ᵀ = 1 - Complex.I • A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hA_symm.eq]
  have haddT : (1 + Complex.I • A)ᵀ = 1 + Complex.I • A := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hA_symm.eq]
  have hinvT : ((1 - Complex.I • A)⁻¹)ᵀ = (1 - Complex.I • A)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc (1 - Complex.I • A) * ((1 - Complex.I • A)⁻¹)ᵀ
        = ((1 - Complex.I • A)ᵀ) * ((1 - Complex.I • A)⁻¹)ᵀ := by rw [hsubT]
      _ = ((1 - Complex.I • A)⁻¹ * (1 - Complex.I • A))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix n n ℂ)ᵀ := by rw [Matrix.nonsing_inv_mul _ hunit_det]
      _ = 1 := Matrix.transpose_one
  rw [scatteringOfAdmittance_pureImag_eq_cayley hY0 hB]
  calc (Matrix.cayley A)ᵀ
      = ((1 + Complex.I • A) * (1 - Complex.I • A)⁻¹)ᵀ := by rw [Matrix.cayley_def]
    _ = ((1 - Complex.I • A)⁻¹)ᵀ * (1 + Complex.I • A)ᵀ := Matrix.transpose_mul _ _
    _ = (1 - Complex.I • A)⁻¹ * (1 + Complex.I • A) := by rw [hinvT, haddT]
    _ = Matrix.cayley A := (Matrix.cayley_eq_inv_mul A).symm

end Papers.arxiv_2405_07297
