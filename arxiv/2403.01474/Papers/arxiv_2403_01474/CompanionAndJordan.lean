module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Jephian C. -H. Lin,
   "Confluent Vandermonde matrix and related topics", arXiv:2403.01474,
   https://arxiv.org/abs/2403.01474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2403_01474.ConfluentVandermonde
public import Papers.arxiv_2403_01474.LUFactorization
public import Papers.arxiv_2403_01474.PartialFractionsAndHermite

import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Companion Matrices, Jordan Canonical Form, and Integer Eigenvector Realizations

This module formalizes Section 7 of Chi-Kwong Li and Jephian C.-H. Lin,
*"Confluent Vandermonde matrix and related topics"* (`arXiv:2403.01474`), under standard Lean
axioms: lower-triangular Jordan normal form of the companion matrix via confluent Vandermonde
matrices, the Hasse-derivative multiplication-by-$X$ rule, the change-of-basis endomorphism
interpretation on polynomials of bounded degree, and Gilbert's integer companion matrices.

## Main declarations

* `Papers.arxiv_2403_01474.lowerJordanBlock`,
  `Papers.arxiv_2403_01474.lowerJordanNormalMatrix`,
  `Papers.arxiv_2403_01474.isSimilar_lowerJordanNormalMatrix_jordanNormalMatrix`: lower-triangular
  Jordan blocks $J_{\lambda, m}$, block-diagonal Jordan matrix $J_\Lambda$, and similarity to
  `Matrix.jordanNormalMatrix`.
* `Papers.arxiv_2403_01474.nodalCompanion`,
  `Papers.arxiv_2403_01474.charpoly_nodalCompanion`,
  `Papers.arxiv_2403_01474.minpoly_nodalCompanion`: companion matrix $C_\Lambda$ of the monic
  nodal polynomial `nodalPoly lam m`, built on `Matrix.companion`, with characteristic and minimal
  polynomials.
* `Papers.arxiv_2403_01474.eval_hasseDeriv_zero_X_mul`,
  `Papers.arxiv_2403_01474.eval_hasseDeriv_X_mul_of_pos`,
  `Papers.arxiv_2403_01474.confluentEval_X_mul`: Hasse derivative rule for $x f(x)$ and the
  matrix identity $\mathrm{eval}_\Lambda(x f(x)) = J_\Lambda \mathrm{eval}_\Lambda(f(x))$.
* `Papers.arxiv_2403_01474.confluentVandermonde_mul_nodalCompanion`,
  `Papers.arxiv_2403_01474.confluentVandermonde_mul_nodalCompanion_mul_inv`,
  `Papers.arxiv_2403_01474.vandermonde_mul_nodalCompanion_ones_mul_inv`,
  `Papers.arxiv_2403_01474.companion_isSimilar_lowerJordanNormalMatrix_of_isAlgClosed`,
  `Papers.arxiv_2403_01474.jordan_example_five`: intertwining $V_\Lambda C_\Lambda = J_\Lambda
  V_\Lambda$, Jordan canonical form $V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$, distinct
  root diagonalization, algebraically closed field specialization, and the $5 \times 5$ example.
* `Papers.arxiv_2403_01474.monomialBasis`, `Papers.arxiv_2403_01474.hermiteBasis`,
  `Papers.arxiv_2403_01474.mulXModNodalEnd`,
  `Papers.arxiv_2403_01474.toMatrix_monomialBasis_mulXModNodalEnd`,
  `Papers.arxiv_2403_01474.toMatrix_hermiteBasis_mulXModNodalEnd`,
  `Papers.arxiv_2403_01474.monomialBasis_toMatrix_hermiteBasis`,
  `Papers.arxiv_2403_01474.hermiteBasis_toMatrix_monomialBasis`: endomorphism
  $f(x) \mapsto x f(x) \bmod p(x)$ on `Polynomial.degreeLT F d` and change-of-basis matrices.
* `Papers.arxiv_2403_01474.det_confluentVandermonde_int_single`,
  `Papers.arxiv_2403_01474.det_confluentVandermonde_int_consecutive`,
  `Papers.arxiv_2403_01474.gilbert_int_companion_conjugation_single`,
  `Papers.arxiv_2403_01474.gilbert_int_companion_conjugation`,
  `Papers.arxiv_2403_01474.gilbert_int_witness_23`: Gilbert's integer companion matrix theorem
  and concrete integer and rational witnesses.

## Source correspondence

* Section 7 (`arXiv:2403.01474`, Jordan blocks and companion matrices): `lowerJordanBlock`,
  `lowerJordanNormalMatrix`, `lowerJordanNormalMatrix_eq_transpose_jordanNormalMatrix`,
  `isSimilar_lowerJordanNormalMatrix_jordanNormalMatrix`, `nodalCompanion`,
  `charpoly_nodalCompanion`, `minpoly_nodalCompanion`, `jordan_example_five`.
* Section 7 (`arXiv:2403.01474`, Proposition 7.2): `eval_hasseDeriv_zero_X_mul`,
  `eval_hasseDeriv_X_mul_of_pos`, `confluentEval_X_mul`.
* Section 7 (`arXiv:2403.01474`, Jordan form of $C_\Lambda$ and change-of-basis interpretation):
  `nodalCompanion_col_eq_polyCoeffVec_castSucc`, `nodalCompanion_col_eq_polyCoeffVec_last`,
  `confluentVandermonde_mul_nodalCompanion`, `confluentVandermonde_mul_nodalCompanion_mul_inv`,
  `nodalCompanion_isSimilar_lowerJordanNormalMatrix`, `nodalCompanion_isSimilar_jordanNormalMatrix`,
  `vandermonde_mul_nodalCompanion_ones_mul_inv`,
  `companion_isSimilar_lowerJordanNormalMatrix_of_isAlgClosed`,
  `monomialBasis`, `hermiteBasis`, `mulXModNodalEnd`,
  `toMatrix_monomialBasis_mulXModNodalEnd`, `toMatrix_hermiteBasis_mulXModNodalEnd`,
  `monomialBasis_toMatrix_hermiteBasis`, `hermiteBasis_toMatrix_monomialBasis`.
* Section 7 (`arXiv:2403.01474`, Gilbert's integer companion matrices):
  `det_confluentVandermonde_int_single`, `det_confluentVandermonde_int_consecutive`,
  `isUnit_confluentVandermonde_int_of_natAbs_eq_one`, `gilbert_int_companion_conjugation_single`,
  `gilbert_int_companion_conjugation`, `gilbert_int_witness_23`, `companion_jordan_witness_136`.
-/

public section

namespace Papers.arxiv_2403_01474

open Polynomial Matrix PaperLib

/-! ### Lower-triangular Jordan blocks and nodal companion matrices -/

/-- The $m \times m$ lower-triangular Jordan block $J_{\lambda, m}$ with eigenvalue `lam` on the
diagonal and `1` on the first subdiagonal, defined as `(Matrix.upperJordanBlock m lam)ᵀ`. -/
def lowerJordanBlock {R : Type*} [Semiring R] (m : ℕ) (lam : R) : Matrix (Fin m) (Fin m) R :=
  (Matrix.upperJordanBlock m lam)ᵀ

/-- Definitional unfolding of `lowerJordanBlock`. -/
theorem lowerJordanBlock_def {R : Type*} [Semiring R] (m : ℕ) (lam : R) :
    lowerJordanBlock m lam = (Matrix.upperJordanBlock m lam)ᵀ :=
  (rfl)

/-- Entrywise formula for `lowerJordanBlock`. -/
@[simp, grind =]
theorem lowerJordanBlock_apply {R : Type*} [Semiring R] (m : ℕ) (lam : R) (i j : Fin m) :
    lowerJordanBlock m lam i j =
      if i = j then lam else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [lowerJordanBlock_def, Matrix.transpose_apply, Matrix.upperJordanBlock_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- A $1 \times 1$ lower-triangular Jordan block is the scalar diagonal matrix. -/
@[simp]
theorem lowerJordanBlock_one {R : Type*} [Semiring R] (lam : R) :
    lowerJordanBlock 1 lam = Matrix.diagonal (fun _ : Fin 1 ↦ lam) := by
  rw [lowerJordanBlock_def, Matrix.upperJordanBlock_one, Matrix.diagonal_transpose]

/-- The block-diagonal lower-triangular Jordan matrix $J_\Lambda$ built from `lowerJordanBlock`
blocks via `Matrix.sigmaBlockDiag`. -/
def lowerJordanNormalMatrix {R : Type*} [Semiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.sigmaBlockDiag m hd (fun i ↦ lowerJordanBlock (m i) (lam i))

/-- Definitional unfolding of `lowerJordanNormalMatrix`. -/
theorem lowerJordanNormalMatrix_def {R : Type*} [Semiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    lowerJordanNormalMatrix lam m hd =
      Matrix.sigmaBlockDiag m hd (fun i ↦ lowerJordanBlock (m i) (lam i)) :=
  (rfl)

/-- Evaluating `lowerJordanNormalMatrix` within block `k` recovers
`lowerJordanBlock (m k) (lam k) i j`. -/
@[simp]
theorem lowerJordanNormalMatrix_apply_same {R : Type*} [Semiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (k : Fin q) (i j : Fin (m k)) :
    lowerJordanNormalMatrix lam m hd (confluentIndexEquiv m hd ⟨k, i⟩)
        (confluentIndexEquiv m hd ⟨k, j⟩) =
      lowerJordanBlock (m k) (lam k) i j := by
  rw [lowerJordanNormalMatrix_def]
  exact Matrix.sigmaBlockDiag_apply_same m hd (fun i ↦ lowerJordanBlock (m i) (lam i)) k i j

/-- Evaluating `lowerJordanNormalMatrix` across distinct blocks `k₁ ≠ k₂` gives `0`. -/
@[simp]
theorem lowerJordanNormalMatrix_apply_ne {R : Type*} [Semiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) {k₁ k₂ : Fin q} (hk : k₁ ≠ k₂)
    (i : Fin (m k₁)) (j : Fin (m k₂)) :
    lowerJordanNormalMatrix lam m hd (confluentIndexEquiv m hd ⟨k₁, i⟩)
        (confluentIndexEquiv m hd ⟨k₂, j⟩) =
      0 := by
  rw [lowerJordanNormalMatrix_def]
  exact Matrix.sigmaBlockDiag_apply_ne m hd (fun i ↦ lowerJordanBlock (m i) (lam i)) hk i j

/-- `lowerJordanNormalMatrix lam m hd` equals the transpose of `Matrix.jordanNormalMatrix`. -/
theorem lowerJordanNormalMatrix_eq_transpose_jordanNormalMatrix {R : Type*} [Semiring R]
    {q d : ℕ} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    lowerJordanNormalMatrix lam m hd = (Matrix.jordanNormalMatrix m lam hd)ᵀ := by
  ext a b
  obtain ⟨⟨k₁, i⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective a
  obtain ⟨⟨k₂, j⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective b
  have hca : confluentIndexEquiv m hd ⟨k₁, i⟩ = Fin.cast hd (finSigmaFinEquiv ⟨k₁, i⟩) := (rfl)
  have hcb : confluentIndexEquiv m hd ⟨k₂, j⟩ = Fin.cast hd (finSigmaFinEquiv ⟨k₂, j⟩) := (rfl)
  by_cases hk : k₁ = k₂
  · subst hk
    rw [lowerJordanNormalMatrix_apply_same, Matrix.transpose_apply, hcb, hca,
      Matrix.jordanNormalMatrix_apply_same, lowerJordanBlock_apply, Matrix.upperJordanBlock_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · rw [lowerJordanNormalMatrix_apply_ne _ _ _ hk, Matrix.transpose_apply, hcb, hca,
      Matrix.jordanNormalMatrix_apply_ne _ _ _ (Ne.symm hk)]

/-- When every multiplicity is `1`, `lowerJordanNormalMatrix` reduces to `Matrix.diagonal`. -/
theorem lowerJordanNormalMatrix_ones_eq_diagonal {R : Type*} [Semiring R] {d : ℕ}
    (lam : Fin d → R) (hd : ∑ _ : Fin d, 1 = d := by simp) :
    lowerJordanNormalMatrix lam (fun _ ↦ 1) hd = Matrix.diagonal lam := by
  ext s t
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv (fun _ : Fin d ↦ 1) hd).surjective s
  obtain ⟨⟨j, u⟩, rfl⟩ := (confluentIndexEquiv (fun _ : Fin d ↦ 1) hd).surjective t
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hu0 : u.val = 0 := Nat.lt_one_iff.mp u.isLt
  have hri : confluentIndexEquiv (fun _ : Fin d ↦ 1) hd ⟨i, r⟩ = i := by
    apply Fin.ext
    rw [val_confluentIndexEquiv, hr0, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Fin.card_Iio]
  have huj : confluentIndexEquiv (fun _ : Fin d ↦ 1) hd ⟨j, u⟩ = j := by
    apply Fin.ext
    rw [val_confluentIndexEquiv, hu0, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Fin.card_Iio]
  by_cases hij : i = j
  · subst hij
    have hru : r = u := Fin.ext (hr0.trans hu0.symm)
    subst hru
    rw [lowerJordanNormalMatrix_apply_same, lowerJordanBlock_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hri, Matrix.diagonal_apply_eq]
  · rw [lowerJordanNormalMatrix_apply_ne _ _ _ hij, hri, huj, Matrix.diagonal_apply_ne _ hij]

private theorem reversal_mul_lowerJordanBlock_mul_reversal {R : Type*} [Semiring R]
    (n : ℕ) (lam : R) :
    Matrix.reversal n R * lowerJordanBlock n lam * Matrix.reversal n R =
      Matrix.upperJordanBlock n lam := by
  have hdiag : Matrix.reversal n R * Matrix.scalar (Fin n) lam * Matrix.reversal n R =
      Matrix.scalar (Fin n) lam := by
    rw [Matrix.reversal_mul_mul_reversal]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.rev_inj]
  have hshift :
      Matrix.reversal n R * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)ᵀ *
          Matrix.reversal n R =
        TauCeti.superdiagonalShift n := by
    calc
      Matrix.reversal n R * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)ᵀ *
          Matrix.reversal n R
        = Matrix.reversal n R *
            (Matrix.reversal n R *
              (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) *
              Matrix.reversal n R) *
            Matrix.reversal n R := by
          rw [Matrix.reversal_mul_superdiagonalShift_mul_reversal]
      _ = (Matrix.reversal n R * Matrix.reversal n R) *
            (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) *
            (Matrix.reversal n R * Matrix.reversal n R) := by
          simp only [Matrix.mul_assoc]
      _ = TauCeti.superdiagonalShift n := by
          rw [Matrix.reversal_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hdecomp : lowerJordanBlock n lam =
      Matrix.scalar (Fin n) lam + (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)ᵀ := by
    rw [lowerJordanBlock_def, Matrix.upperJordanBlock_def, Matrix.transpose_add,
      Matrix.scalar_apply, Matrix.diagonal_transpose]
  rw [hdecomp, Matrix.mul_add, Matrix.add_mul, hdiag, hshift, ← Matrix.upperJordanBlock_def]

/-- `lowerJordanNormalMatrix lam m hd` is similar to `Matrix.jordanNormalMatrix m lam hd` over
any semiring. -/
theorem isSimilar_lowerJordanNormalMatrix_jordanNormalMatrix {R : Type*} [Semiring R]
    {q d : ℕ} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    Matrix.IsSimilar (lowerJordanNormalMatrix lam m hd) (Matrix.jordanNormalMatrix m lam hd) := by
  let P : Matrix (Fin d) (Fin d) R := Matrix.sigmaBlockDiag m hd (fun i ↦ Matrix.reversal (m i) R)
  have hPP : P * P = 1 := by
    dsimp only [P]
    rw [← Matrix.sigmaBlockDiag_mul]
    have h1 : (fun i ↦ Matrix.reversal (m i) R * Matrix.reversal (m i) R) = 1 :=
      funext fun i ↦ Matrix.reversal_mul_self (m i) R
    rw [h1, Matrix.sigmaBlockDiag_one]
  refine ⟨⟨P, P, hPP, hPP⟩, ?_⟩
  change P * lowerJordanNormalMatrix lam m hd * P = Matrix.jordanNormalMatrix m lam hd
  dsimp only [P]
  rw [lowerJordanNormalMatrix_def, Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_mul,
    ← Matrix.sigmaBlockDiag_mul]
  refine congrArg (Matrix.sigmaBlockDiag m hd) (funext fun i ↦ ?_)
  exact reversal_mul_lowerJordanBlock_mul_reversal (m i) (lam i)

/-- The companion matrix $C_\Lambda$ of the monic nodal polynomial `nodalPoly lam m`, built on
`Matrix.companion`. -/
noncomputable def nodalCompanion {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (_hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.companion d (nodalPoly lam m)

/-- Definitional unfolding of `nodalCompanion`. -/
theorem nodalCompanion_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    nodalCompanion lam m hd = Matrix.companion d (nodalPoly lam m) :=
  (rfl)

/-- Entrywise formula for `nodalCompanion`. -/
@[simp, grind =]
theorem nodalCompanion_apply {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (i j : Fin d) :
    nodalCompanion lam m hd i j =
      if j.1 + 1 < d then (if i.1 = j.1 + 1 then 1 else 0) else -(nodalPoly lam m).coeff i.1 := by
  rw [nodalCompanion_def, Matrix.companion_apply]

/-- Over any nontrivial commutative ring, the characteristic polynomial of `nodalCompanion lam m hd`
is `nodalPoly lam m`. -/
theorem charpoly_nodalCompanion {R : Type*} [CommRing R] [Nontrivial R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (nodalCompanion lam m hd).charpoly = nodalPoly lam m := by
  rw [nodalCompanion_def]
  exact Matrix.charpoly_companion (monic_nodalPoly lam m)
    ((degree_nodalPoly lam m).trans (congrArg Nat.cast hd))

/-- Over any field, for positive total multiplicity `0 < d`, the minimal polynomial of
`nodalCompanion lam m hd` is `nodalPoly lam m`. -/
theorem minpoly_nodalCompanion {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hdpos : 0 < d) :
    minpoly F (nodalCompanion lam m hd) = nodalPoly lam m := by
  obtain ⟨d₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
  rw [nodalCompanion_def]
  exact Matrix.minpoly_companion (monic_nodalPoly lam m)
    ((degree_nodalPoly lam m).trans (congrArg Nat.cast hd))

/-! ### Hasse derivative multiplication rule (`Proposition 7.2`) -/

/-- For any commutative ring `R`, `lam : R`, and `f : R[X]`,
$\mathcal{D}^{(0)}(x f(x))|_{x = \lambda} = \lambda \mathcal{D}^{(0)}(f(x))|_{x = \lambda}$. -/
theorem eval_hasseDeriv_zero_X_mul {R : Type*} [CommRing R] (lam : R) (f : R[X]) :
    (Polynomial.hasseDeriv 0 (Polynomial.X * f)).eval lam =
      lam * (Polynomial.hasseDeriv 0 f).eval lam := by
  simp

/-- For any commutative ring `R`, `lam : R`, `f : R[X]`, and `r ≥ 1`,
$\mathcal{D}^{(r)}(x f(x))|_{x = \lambda} = \mathcal{D}^{(r-1)}(f(x))|_{x = \lambda} +
\lambda \mathcal{D}^{(r)}(f(x))|_{x = \lambda}$. -/
theorem eval_hasseDeriv_X_mul_of_pos {R : Type*} [CommRing R] (lam : R) (f : R[X]) {r : ℕ}
    (hr : 1 ≤ r) :
    (Polynomial.hasseDeriv r (Polynomial.X * f)).eval lam =
      (Polynomial.hasseDeriv (r - 1) f).eval lam +
        lam * (Polynomial.hasseDeriv r f).eval lam := by
  have hsplit : Polynomial.X * f =
      (Polynomial.X - Polynomial.C lam) ^ 1 * f + Polynomial.C lam * f := by
    rw [pow_one]
    ring
  rw [hsplit, map_add, Polynomial.eval_add, eval_hasseDeriv_X_sub_C_pow_mul_of_le f lam hr,
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- Matrix-vector form of the Hasse derivative multiplication rule:
$\mathrm{eval}_\Lambda(x f(x)) = J_\Lambda \mathrm{eval}_\Lambda(f(x))$. -/
theorem confluentEval_X_mul {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (f : R[X]) :
    confluentEval lam m hd (Polynomial.X * f) =
      lowerJordanNormalMatrix lam m hd *ᵥ confluentEval lam m hd f := by
  ext s
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  rw [confluentEval_apply_block, Matrix.mulVec, dotProduct,
    ← (confluentIndexEquiv m hd).sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp_rw [lowerJordanNormalMatrix_apply_same, confluentEval_apply_block, lowerJordanBlock_apply]
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · have hm_pos : 0 < m i := lt_of_le_of_lt (Nat.zero_le _) r.isLt
      let r0 : Fin (m i) := ⟨0, hm_pos⟩
      have hr' : r = r0 := Fin.ext hr0
      subst hr'
      rw [eval_hasseDeriv_zero_X_mul, Polynomial.hasseDeriv_zero, LinearMap.id_apply, mul_comm,
        Finset.sum_eq_single r0]
      · simp [r0, mul_comm]
      · intro k _ hkne
        simp [r0, hkne.symm]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    · have hpred_lt : r.val - 1 < m i := Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt
      let rprev : Fin (m i) := ⟨r.val - 1, hpred_lt⟩
      have hne_prev : r ≠ rprev := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp [rprev] at hv
        omega
      rw [eval_hasseDeriv_X_mul_of_pos (lam i) f hrpos, Finset.sum_eq_add rprev r hne_prev.symm]
      · have hr_prev : r.val = rprev.val + 1 := by dsimp [rprev]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne_prev h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hr_prev).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
      · intro k _ hk_and
        have hkne : r ≠ k := hk_and.2.symm
        have hk_succ : r.val ≠ k.val + 1 := fun h ↦ hk_and.1 (Fin.ext (by dsimp [rprev]; omega))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hkne h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hk_succ h).elim), zero_mul]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
  · intro j _ hji
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [lowerJordanNormalMatrix_apply_ne lam m hd hji.symm, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- Concrete witness over `ℝ` (`r = 1`, `f(x) = x`, `λ = 1`) for the real-case remark in the
proof of Proposition 7.2 (`vch.tex:757`): `(r!)⁻¹ * (d^r/dx^r)(x f(x))|_{x=λ}` equals `2`, and
matches `(r!)⁻¹ * (r * (d^(r-1)/dx^(r-1)) f(λ) + λ * (d^r/dx^r) f(λ))`, whereas the printed
right-hand side using `(d^r/dx^r)(x f(x))` evaluates to `3 ≠ 2`. -/
theorem errata_sec7_prodrule_real_proof_counterexample :
    let f : ℝ[X] := Polynomial.X
    let lam : ℝ := 1
    let r : ℕ := 1
    ((r.factorial : ℝ)⁻¹ * (Polynomial.derivative^[r] (Polynomial.X * f)).eval lam = 2) ∧
      ((r.factorial : ℝ)⁻¹ *
          ((r.choose 1 : ℝ) * (Polynomial.derivative^[r - 1] f).eval lam +
            lam * (Polynomial.derivative^[r] f).eval lam) = 2) ∧
      ((r.factorial : ℝ)⁻¹ *
          ((r.choose 1 : ℝ) * (Polynomial.derivative^[r - 1] f).eval lam +
            lam * (Polynomial.derivative^[r] (Polynomial.X * f)).eval lam) = 3) ∧
      (((r.factorial : ℝ)⁻¹ *
          ((r.choose 1 : ℝ) * (Polynomial.derivative^[r - 1] f).eval lam +
            lam * (Polynomial.derivative^[r] (Polynomial.X * f)).eval lam)) ≠
        (r.factorial : ℝ)⁻¹ * (Polynomial.derivative^[r] (Polynomial.X * f)).eval lam) := by
  have hder : Polynomial.derivative ((Polynomial.X : ℝ[X]) * Polynomial.X) =
      2 * Polynomial.X := by
    rw [← sq, Polynomial.derivative_X_pow]
    simp [map_ofNat]
  dsimp only
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, Function.iterate_one, Function.iterate_zero,
    id_eq, Nat.sub_self, Nat.choose_self, one_mul, Polynomial.derivative_X, Polynomial.eval_one,
    Polynomial.eval_X, hder, Polynomial.eval_mul, Polynomial.eval_ofNat]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Jordan canonical form of the companion matrix -/

/-- Each non-final column `j` (`j.1 + 1 < d`) of `nodalCompanion lam m hd` is the coefficient vector
of $X \cdot X^j$. -/
theorem nodalCompanion_col_eq_polyCoeffVec_castSucc {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    {j : Fin d} (hj : j.1 + 1 < d) :
    (fun i : Fin d ↦ nodalCompanion lam m hd i j) =
      polyCoeffVec d (Polynomial.X * Polynomial.X ^ j.1) := by
  ext i
  rw [nodalCompanion_apply, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), polyCoeffVec_apply,
    ← pow_succ', Polynomial.coeff_X_pow]

/-- The final column `j` (`j.1 + 1 = d`) of `nodalCompanion lam m hd` is the coefficient vector
of $X \cdot X^j - p(X)$, where $p(X) = \mathrm{nodalPoly}\ \lambda\ m$. -/
theorem nodalCompanion_col_eq_polyCoeffVec_last {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    {j : Fin d} (hj : j.1 + 1 = d) :
    (fun i : Fin d ↦ nodalCompanion lam m hd i j) =
      polyCoeffVec d (Polynomial.X * Polynomial.X ^ j.1 - nodalPoly lam m) := by
  ext i
  have hj' : ¬ j.1 + 1 < d := by omega
  have hi : i.1 ≠ j.1 + 1 := by have := i.isLt; omega
  rw [nodalCompanion_apply, ite_eq_right_iff.mpr (fun h ↦ (hj' h).elim), polyCoeffVec_apply,
    Polynomial.coeff_sub, ← pow_succ', Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), zero_sub]

private theorem degree_X_pow_sub_nodalPoly_lt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (Polynomial.X ^ d - nodalPoly lam m).degree < (d : WithBot ℕ) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (Polynomial.X ^ d - nodalPoly lam m : R[X]) 0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe d
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ← hd, ← natDegree_nodalPoly lam m,
        ← Polynomial.leadingCoeff, (monic_nodalPoly lam m).leadingCoeff, sub_self]
    · have h1 : k ≠ d := hgt.ne'
      have h2 : (nodalPoly lam m).natDegree < k := by
        rw [natDegree_nodalPoly lam m, hd]; exact hgt
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), Polynomial.coeff_eq_zero_of_natDegree_lt h2,
        sub_zero]

/-- Fundamental intertwining identity $V_\Lambda C_\Lambda = J_\Lambda V_\Lambda$ over any
commutative ring. -/
theorem confluentVandermonde_mul_nodalCompanion {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentVandermonde lam m hd * nodalCompanion lam m hd =
      lowerJordanNormalMatrix lam m hd * confluentVandermonde lam m hd := by
  ext s j
  have hlhs : (confluentVandermonde lam m hd * nodalCompanion lam m hd) s j =
      (confluentVandermonde lam m hd *ᵥ (fun i ↦ nodalCompanion lam m hd i j)) s := rfl
  have hrhs : (lowerJordanNormalMatrix lam m hd * confluentVandermonde lam m hd) s j =
      (lowerJordanNormalMatrix lam m hd *ᵥ
        (confluentVandermonde lam m hd *ᵥ polyCoeffVec d ((Polynomial.X : R[X]) ^ j.1))) s := by
    rw [Matrix.mulVec_mulVec, polyCoeffVec_X_pow]
    simp [Matrix.mulVec_single]
  have hdegj : ((Polynomial.X : R[X]) ^ j.1).degree < (d : WithBot ℕ) := by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · rw [Subsingleton.elim ((Polynomial.X : R[X]) ^ j.1) 0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr j.isLt
  rw [hlhs, hrhs, confluentVandermonde_mulVec_polyCoeffVec lam m hd hdegj]
  by_cases hj : j.1 + 1 < d
  · have hdeg_succ : (Polynomial.X * (Polynomial.X : R[X]) ^ j.1).degree < (d : WithBot ℕ) := by
      rw [← pow_succ']
      rcases subsingleton_or_nontrivial R with hsub | hnt
      · rw [Subsingleton.elim ((Polynomial.X : R[X]) ^ (j.1 + 1)) 0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_X_pow]
        exact Nat.cast_lt.mpr hj
    rw [nodalCompanion_col_eq_polyCoeffVec_castSucc lam m hd hj,
      confluentVandermonde_mulVec_polyCoeffVec lam m hd hdeg_succ, confluentEval_X_mul]
  · have hj_eq : j.1 + 1 = d := by have := j.isLt; omega
    have hdeg_last :
        (Polynomial.X * (Polynomial.X : R[X]) ^ j.1 - nodalPoly lam m).degree <
          (d : WithBot ℕ) := by
      rw [← pow_succ', hj_eq]
      exact degree_X_pow_sub_nodalPoly_lt lam m hd
    rw [nodalCompanion_col_eq_polyCoeffVec_last lam m hd hj_eq,
      confluentVandermonde_mulVec_polyCoeffVec lam m hd hdeg_last,
      confluentEval_sub, confluentEval_nodalPoly, sub_zero, confluentEval_X_mul]

/-- Jordan canonical form $V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$ over any commutative
ring in which `confluentVandermonde lam m hd` is invertible. -/
theorem confluentVandermonde_mul_nodalCompanion_mul_inv_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) :
    confluentVandermonde lam m hd * nodalCompanion lam m hd *
        (confluentVandermonde lam m hd)⁻¹ =
      lowerJordanNormalMatrix lam m hd := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  rw [confluentVandermonde_mul_nodalCompanion, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Jordan canonical form $V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$ over a field with
pairwise distinct nodes `lam : Fin q → F`. -/
theorem confluentVandermonde_mul_nodalCompanion_mul_inv {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    confluentVandermonde lam m hd * nodalCompanion lam m hd *
        (confluentVandermonde lam m hd)⁻¹ =
      lowerJordanNormalMatrix lam m hd :=
  confluentVandermonde_mul_nodalCompanion_mul_inv_of_isUnit lam m hd
    (isUnit_confluentVandermonde hlam m hd)

/-- Over any commutative ring where `confluentVandermonde lam m hd` is invertible,
`nodalCompanion lam m hd` is similar to `lowerJordanNormalMatrix lam m hd`. -/
theorem nodalCompanion_isSimilar_lowerJordanNormalMatrix_of_isUnit {R : Type*} [CommRing R]
    {q d : ℕ} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) :
    Matrix.IsSimilar (nodalCompanion lam m hd) (lowerJordanNormalMatrix lam m hd) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  refine ⟨⟨confluentVandermonde lam m hd, (confluentVandermonde lam m hd)⁻¹,
    Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩, ?_⟩
  exact confluentVandermonde_mul_nodalCompanion_mul_inv_of_isUnit lam m hd hV

/-- Over a field with distinct nodes, `nodalCompanion lam m hd` is similar to
`lowerJordanNormalMatrix lam m hd`. -/
theorem nodalCompanion_isSimilar_lowerJordanNormalMatrix {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    Matrix.IsSimilar (nodalCompanion lam m hd) (lowerJordanNormalMatrix lam m hd) :=
  nodalCompanion_isSimilar_lowerJordanNormalMatrix_of_isUnit lam m hd
    (isUnit_confluentVandermonde hlam m hd)

/-- Over a field with distinct nodes, `nodalCompanion lam m hd` is similar to the upper-triangular
Jordan matrix `Matrix.jordanNormalMatrix m lam hd`. -/
theorem nodalCompanion_isSimilar_jordanNormalMatrix {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    Matrix.IsSimilar (nodalCompanion lam m hd) (Matrix.jordanNormalMatrix m lam hd) :=
  (nodalCompanion_isSimilar_lowerJordanNormalMatrix lam m hd hlam).trans
    (isSimilar_lowerJordanNormalMatrix_jordanNormalMatrix lam m hd)

/-- Diagonalization of the companion matrix when all roots `lam : Fin d → F` are distinct:
$V_\Lambda C_\Lambda V_\Lambda^{-1} = \mathrm{diag}(\lambda_0, \ldots, \lambda_{d-1})$. -/
theorem vandermonde_mul_nodalCompanion_ones_mul_inv {F : Type*} [Field F] {d : ℕ}
    (lam : Fin d → F) (hlam : Function.Injective lam) (hd : ∑ _ : Fin d, 1 = d := by simp) :
    Matrix.vandermonde lam * nodalCompanion lam (fun _ ↦ 1) hd * (Matrix.vandermonde lam)⁻¹ =
      Matrix.diagonal lam := by
  rw [← confluentVandermonde_ones_eq_vandermonde lam hd,
    confluentVandermonde_mul_nodalCompanion_mul_inv lam (fun _ ↦ 1) hd hlam,
    lowerJordanNormalMatrix_ones_eq_diagonal lam hd]

/-- Over an algebraically closed field `F`, any monic polynomial `p : F[X]` of degree `d` has
`Matrix.companion d p` conjugated by `confluentVandermonde lam m hd` to `lowerJordanNormalMatrix`
with one Jordan block for each distinct root `lam i` and positive block sizes `0 < m i`. -/
theorem companion_isSimilar_lowerJordanNormalMatrix_of_isAlgClosed {F : Type*} [Field F]
    [IsAlgClosed F] {d : ℕ} {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree = d) :
    ∃ (q : ℕ) (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d),
      Function.Injective lam ∧ (∀ i, 0 < m i) ∧ nodalPoly lam m = p ∧
        confluentVandermonde lam m hd * Matrix.companion d p *
            (confluentVandermonde lam m hd)⁻¹ =
          lowerJordanNormalMatrix lam m hd := by
  classical
  let S : Finset F := p.roots.toFinset
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lam : Fin S.card → F := fun i ↦ (e i).1
  let m : Fin S.card → ℕ := fun i ↦ p.roots.count (lam i)
  have hlam : Function.Injective lam := fun i j h ↦ e.injective (Subtype.ext h)
  have hm_pos : ∀ i, 0 < m i := fun i ↦ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (e i).2)
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hd : ∑ i, m i = d := by
    calc
      ∑ i, m i = ∑ a : S, p.roots.count a.1 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ a ∈ S, p.roots.count a := Finset.sum_coe_sort S fun a ↦ p.roots.count a
      _ = p.roots.card := Multiset.toFinset_sum_count_eq p.roots
      _ = p.natDegree := Polynomial.splits_iff_card_roots.mp hsplits
      _ = d := hdeg
  have hnod : nodalPoly lam m = p := by
    calc
      nodalPoly lam m = ∏ i : Fin S.card, (Polynomial.X - Polynomial.C (lam i)) ^ (m i) := rfl
      _ = ∏ a : S, (Polynomial.X - Polynomial.C a.1) ^ (p.roots.count a.1) :=
        Fintype.prod_equiv e _ _ fun _ ↦ rfl
      _ = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (p.roots.count a) :=
        Finset.prod_coe_sort S fun a ↦ (Polynomial.X - Polynomial.C a) ^ (p.roots.count a)
      _ = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
        (Finset.prod_multiset_map_count p.roots _).symm
      _ = p := (hsplits.eq_prod_roots_of_monic hp).symm
  refine ⟨S.card, lam, m, hd, hlam, hm_pos, hnod, ?_⟩
  have hcomp : Matrix.companion d p = nodalCompanion lam m hd := by
    rw [nodalCompanion_def, hnod]
  rw [hcomp]
  exact confluentVandermonde_mul_nodalCompanion_mul_inv lam m hd hlam

/-- Worked $5 \times 5$ Jordan canonical form (`Example 7.1`): for
$\Lambda = \{\lambda_1, \lambda_2^{(2)}, \lambda_3^{(2)}\}$ with distinct nodes over a field `F`
and $p(x) = (x - \lambda_1)(x - \lambda_2)^2(x - \lambda_3)^2$,
$V_\Lambda C_\Lambda V_\Lambda^{-1}$ equals the direct sum of $[\lambda_1]$,
$\begin{bmatrix}\lambda_2 & 0 \\ 1 & \lambda_2\end{bmatrix}$, and
$\begin{bmatrix}\lambda_3 & 0 \\ 1 & \lambda_3\end{bmatrix}$. -/
theorem jordan_example_five {F : Type*} [Field F] {lam₁ lam₂ lam₃ : F}
    (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) :
    let p : F[X] :=
      (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) ^ 2 *
        (Polynomial.X - Polynomial.C lam₃) ^ 2
    confluentVandermonde (d := 5) ![lam₁, lam₂, lam₃] ![1, 2, 2] (by decide) *
        Matrix.companion 5 p *
        (confluentVandermonde (d := 5) ![lam₁, lam₂, lam₃] ![1, 2, 2] (by decide))⁻¹ =
      Matrix.of fun i : Fin 5 ↦
        match i with
        | 0 => ![lam₁, 0, 0, 0, 0]
        | 1 => ![0, lam₂, 0, 0, 0]
        | 2 => ![0, 1, lam₂, 0, 0]
        | 3 => ![0, 0, 0, lam₃, 0]
        | 4 => ![0, 0, 0, 1, lam₃] := by
  dsimp only
  have hnod : nodalPoly ![lam₁, lam₂, lam₃] ![1, 2, 2] =
      (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) ^ 2 *
        (Polynomial.X - Polynomial.C lam₃) ^ 2 := by
    rw [nodalPoly_def, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, pow_one, mul_assoc]
  have hlam : Function.Injective ![lam₁, lam₂, lam₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hij
    · rfl
    · exact absurd hij h₁₂
    · exact absurd hij h₁₃
    · exact absurd hij.symm h₁₂
    · rfl
    · exact absurd hij h₂₃
    · exact absurd hij.symm h₁₃
    · exact absurd hij.symm h₂₃
    · rfl
  rw [← hnod, ← nodalCompanion_def _ _ (by decide),
    confluentVandermonde_mul_nodalCompanion_mul_inv ![lam₁, lam₂, lam₃] ![1, 2, 2] (by decide) hlam]
  ext a b
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide)).surjective a
  obtain ⟨⟨j, s⟩, rfl⟩ := (confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide)).surjective b
  have eidx : ∀ (k : Fin 3) (t : Fin (![1, 2, 2] k)),
      confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨k, t⟩ =
        if k = 0 then 0 else if k = 1 then (if t.1 = 0 then 1 else 2)
        else (if t.1 = 0 then 3 else 4) := by
    intro k t
    fin_cases k <;> fin_cases t <;> decide
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals
    first
    | (rw [lowerJordanNormalMatrix_apply_same, lowerJordanBlock_apply, eidx, eidx]
       fin_cases r <;> fin_cases s <;> dsimp only <;> simp)
    | (rw [lowerJordanNormalMatrix_apply_ne _ _ _ (by decide), eidx, eidx]
       fin_cases r <;> fin_cases s <;> dsimp only <;> simp)

/-! ### Change-of-basis and multiplication-modulo-$p$ endomorphism on `Polynomial.degreeLT F d` -/

/-- The standard monomial basis $\mathcal{E}_d = \{1, X, \ldots, X^{d-1}\}$ of
`Polynomial.degreeLT F d`. -/
noncomputable def monomialBasis (F : Type*) [Field F] (d : ℕ) :
    Module.Basis (Fin d) F (Polynomial.degreeLT F d) :=
  Module.Basis.ofEquivFun (Polynomial.degreeLTEquiv F d)

/-- Definitional unfolding of `monomialBasis`. -/
theorem monomialBasis_def (F : Type*) [Field F] (d : ℕ) :
    monomialBasis F d = Module.Basis.ofEquivFun (Polynomial.degreeLTEquiv F d) :=
  (rfl)

/-- Applying `monomialBasis F d` at `j` produces the polynomial $X^j$ in `degreeLT F d`. -/
@[simp]
theorem monomialBasis_apply_coe (F : Type*) [Field F] (d : ℕ) (j : Fin d) :
    ((monomialBasis F d j : Polynomial.degreeLT F d) : F[X]) = Polynomial.X ^ j.1 := by
  rw [monomialBasis_def, Module.Basis.coe_ofEquivFun]
  ext k
  rw [degreeLTEquiv_symm_apply_coe, coeff_polyOfCoeffVec, Polynomial.coeff_X_pow]
  split_ifs with hk hkj hkj
  · have heq : (⟨k, hk⟩ : Fin d) = j := Fin.ext hkj
    rw [heq, Pi.single_eq_same]
  · have hne : (⟨k, hk⟩ : Fin d) ≠ j := fun h ↦ hkj (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hne]
  · exact (hk (hkj ▸ j.isLt)).elim
  · rfl

/-- The representation of `f : Polynomial.degreeLT F d` in `monomialBasis F d` is
`polyCoeffVec d f.1`. -/
@[simp]
theorem monomialBasis_repr_apply (F : Type*) [Field F] (d : ℕ)
    (f : Polynomial.degreeLT F d) (i : Fin d) :
    (monomialBasis F d).repr f i = f.1.coeff i.1 := by
  rw [monomialBasis_def, Module.Basis.ofEquivFun_repr_apply, degreeLTEquiv_apply_eq_polyCoeffVec,
    polyCoeffVec_apply]

/-- The Hermite interpolation basis $\mathcal{H}_\Lambda$ of `Polynomial.degreeLT F d` induced by
`confluentEvalDegreeLTEquiv` for distinct nodes `lam : Fin q → F`. -/
noncomputable def hermiteBasis {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    Module.Basis (Fin d) F (Polynomial.degreeLT F d) :=
  Module.Basis.ofEquivFun (confluentEvalDegreeLTEquiv hlam m hd)

/-- Definitional unfolding of `hermiteBasis`. -/
theorem hermiteBasis_def {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    hermiteBasis hlam m hd = Module.Basis.ofEquivFun (confluentEvalDegreeLTEquiv hlam m hd) :=
  (rfl)

/-- Applying `hermiteBasis` at block index `confluentIndexEquiv m hd ⟨j, r⟩` yields the Hermite
interpolation basis polynomial `hermiteBasisPoly lam m hd j r`. -/
@[simp]
theorem hermiteBasis_apply_coe {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (j : Fin q) (r : Fin (m j)) :
    ((hermiteBasis hlam m hd (confluentIndexEquiv m hd ⟨j, r⟩) : Polynomial.degreeLT F d) : F[X]) =
      hermiteBasisPoly lam m hd j r := by
  rw [hermiteBasis_def, Module.Basis.coe_ofEquivFun]
  let lhs : Polynomial.degreeLT F d :=
    (confluentEvalDegreeLTEquiv hlam m hd).symm
      (Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1)
  let rhs : Polynomial.degreeLT F d :=
    ⟨hermiteBasisPoly lam m hd j r,
      Polynomial.mem_degreeLT.mpr (degree_hermiteBasisPoly_lt lam m hd j r)⟩
  have h1 : confluentEval lam m hd lhs.1 = Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1 := by
    have ha := (confluentEvalDegreeLTEquiv hlam m hd).apply_symm_apply
      (Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1)
    simpa [lhs] using ha
  have h2 : confluentEval lam m hd rhs.1 = Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1 :=
    confluentEval_hermiteBasisPoly lam m hd hlam j r
  exact congrArg Subtype.val
    ((existsUnique_degreeLT_confluentEval_eq lam m hd hlam _).unique h1 h2)

/-- The representation of `f : Polynomial.degreeLT F d` in `hermiteBasis hlam m hd` is
`confluentEval lam m hd f.1`. -/
@[simp]
theorem hermiteBasis_repr_apply {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (f : Polynomial.degreeLT F d) (s : Fin d) :
    (hermiteBasis hlam m hd).repr f s = confluentEval lam m hd f.1 s := by
  rw [hermiteBasis_def, Module.Basis.ofEquivFun_repr_apply, confluentEvalDegreeLTEquiv_apply]

/-- The $F$-linear endomorphism $\phi : \mathcal{P}_{d-1} \to \mathcal{P}_{d-1}$ given by
$\phi(f(x)) = x f(x) \bmod p(x)$ for $p(x) = \mathrm{nodalPoly}\ \lambda\ m$. -/
noncomputable def mulXModNodalEnd {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    Module.End F (Polynomial.degreeLT F d) where
  toFun f := ⟨(Polynomial.X * f.1) %ₘ nodalPoly lam m, Polynomial.mem_degreeLT.mpr (by
    have hpdeg : (nodalPoly lam m).degree = (d : WithBot ℕ) := by
      rw [degree_nodalPoly, hd]
    rw [← hpdeg]
    exact Polynomial.degree_modByMonic_lt _ (monic_nodalPoly lam m))⟩
  map_add' f g := Subtype.ext (by
    simp only [Submodule.coe_add, mul_add, Polynomial.add_modByMonic])
  map_smul' c f := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, mul_smul_comm, Polynomial.smul_modByMonic])

/-- Evaluating `mulXModNodalEnd lam m hd` on `f` computes `(X * f.1) %ₘ nodalPoly lam m`. -/
@[simp]
theorem mulXModNodalEnd_apply_coe {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (f : Polynomial.degreeLT F d) :
    ((mulXModNodalEnd lam m hd f : Polynomial.degreeLT F d) : F[X]) =
      (Polynomial.X * f.1) %ₘ nodalPoly lam m :=
  (rfl)

/-- The matrix of $\phi(f(x)) = x f(x) \bmod p(x)$ with respect to the monomial basis
$\mathcal{E}_d$ is the companion matrix $C_\Lambda$. -/
theorem toMatrix_monomialBasis_mulXModNodalEnd {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    LinearMap.toMatrix (monomialBasis F d) (monomialBasis F d) (mulXModNodalEnd lam m hd) =
      nodalCompanion lam m hd := by
  ext i j
  rw [LinearMap.toMatrix_apply, monomialBasis_repr_apply, mulXModNodalEnd_apply_coe,
    monomialBasis_apply_coe, nodalCompanion_apply]
  have hp_deg : (nodalPoly lam m).degree = (d : WithBot ℕ) := by
    rw [degree_nodalPoly, hd]
  by_cases hj : j.1 + 1 < d
  · have hdeg_lt : (Polynomial.X * (Polynomial.X : F[X]) ^ j.1).degree <
        (nodalPoly lam m).degree := by
      rw [← pow_succ', hp_deg, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hj
    rw [(Polynomial.modByMonic_eq_self_iff (monic_nodalPoly lam m)).mpr hdeg_lt,
      ← pow_succ', Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
  · have hj_eq : j.1 + 1 = d := by have := j.isLt; omega
    have hrem : (Polynomial.X * (Polynomial.X : F[X]) ^ j.1) %ₘ nodalPoly lam m =
        Polynomial.X ^ d - nodalPoly lam m := by
      have hdiv : (Polynomial.X ^ d - nodalPoly lam m) + nodalPoly lam m * 1 =
          Polynomial.X * (Polynomial.X : F[X]) ^ j.1 := by
        rw [← pow_succ', hj_eq]
        ring
      have hdeg_lt : (Polynomial.X ^ d - nodalPoly lam m).degree < (nodalPoly lam m).degree := by
        rw [hp_deg]
        exact degree_X_pow_sub_nodalPoly_lt lam m hd
      exact (Polynomial.div_modByMonic_unique 1 (Polynomial.X ^ d - nodalPoly lam m)
        (monic_nodalPoly lam m) ⟨hdiv, hdeg_lt⟩).2
    rw [hrem, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ (i.isLt.ne h).elim), zero_sub,
      ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]

/-- Reducing a polynomial modulo `nodalPoly lam m` preserves its confluent evaluation vector. -/
theorem confluentEval_modByMonic_nodalPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (g : F[X]) :
    confluentEval lam m hd (g %ₘ nodalPoly lam m) = confluentEval lam m hd g := by
  rw [← smodEq_span_nodalPoly_iff_confluentEval_eq hlam m hd]
  exact SModEq.sub_mem.mpr (Ideal.mem_span_singleton.mpr
    (Polynomial.dvd_modByMonic_sub g (nodalPoly lam m)))

/-- The matrix of $\phi(f(x)) = x f(x) \bmod p(x)$ with respect to the Hermite basis
$\mathcal{H}_\Lambda$ is the lower-triangular Jordan matrix $J_\Lambda$. -/
theorem toMatrix_hermiteBasis_mulXModNodalEnd {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    LinearMap.toMatrix (hermiteBasis hlam m hd) (hermiteBasis hlam m hd)
        (mulXModNodalEnd lam m hd) =
      lowerJordanNormalMatrix lam m hd := by
  ext a b
  obtain ⟨⟨j, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective b
  rw [LinearMap.toMatrix_apply, hermiteBasis_repr_apply, mulXModNodalEnd_apply_coe,
    confluentEval_modByMonic_nodalPoly lam m hd hlam, confluentEval_X_mul,
    hermiteBasis_apply_coe, confluentEval_hermiteBasisPoly lam m hd hlam]
  simp [Matrix.mulVec_single]

/-- The change-of-basis matrix from the Hermite basis $\mathcal{H}_\Lambda$ to the monomial basis
$\mathcal{E}_d$ is $H_\Lambda = V_\Lambda^{-1}$. -/
theorem monomialBasis_toMatrix_hermiteBasis {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (monomialBasis F d).toMatrix (hermiteBasis hlam m hd) = hermiteMatrix lam m hd := by
  ext i s
  obtain ⟨⟨j, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  rw [Module.Basis.toMatrix_apply, monomialBasis_repr_apply, hermiteBasis_apply_coe]
  rw [← polyCoeffVec_apply d, polyCoeffVec_hermiteBasisPoly]

/-- The change-of-basis matrix from the monomial basis $\mathcal{E}_d$ to the Hermite basis
$\mathcal{H}_\Lambda$ is the confluent Vandermonde matrix $V_\Lambda$. -/
theorem hermiteBasis_toMatrix_monomialBasis {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (hermiteBasis hlam m hd).toMatrix (monomialBasis F d) = confluentVandermonde lam m hd := by
  ext s j
  rw [Module.Basis.toMatrix_apply, hermiteBasis_repr_apply, monomialBasis_apply_coe]
  have hdeg : ((Polynomial.X : F[X]) ^ j.1).degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr j.isLt
  rw [← confluentVandermonde_mulVec_polyCoeffVec lam m hd hdeg, polyCoeffVec_X_pow]
  simp [Matrix.mulVec_single]

/-! ### Gilbert's integer companion matrices -/

/-- When $\Lambda$ consists of a single integer eigenvalue ($q = 1$), $\det(V_\Lambda) = 1$ and
$V_\Lambda$ is unimodular over $\mathbb{Z}$. -/
theorem det_confluentVandermonde_int_single {d : ℕ}
    (lam : Fin 1 → ℤ) (m : Fin 1 → ℕ) (hd : ∑ i, m i = d) :
    (confluentVandermonde lam m hd).det = 1 ∧ IsUnit (confluentVandermonde lam m hd) := by
  have hdet : (confluentVandermonde lam m hd).det = 1 := by
    rw [det_confluentVandermonde, Fin.prod_univ_one]
    have hI : (Finset.Ioi (0 : Fin 1)) = ∅ := by decide
    rw [hI, Finset.prod_empty]
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one)⟩

/-- When $\Lambda$ consists of two integer eigenvalues $\lambda_0, \lambda_1$ with
$\lambda_1 - \lambda_0 = 1$, $\det(V_\Lambda) = 1$ and $V_\Lambda$ is unimodular over
$\mathbb{Z}$. -/
theorem det_confluentVandermonde_int_consecutive {d : ℕ}
    (lam : Fin 2 → ℤ) (hdiff : lam 1 - lam 0 = 1) (m : Fin 2 → ℕ) (hd : ∑ i, m i = d) :
    (confluentVandermonde lam m hd).det = 1 ∧ IsUnit (confluentVandermonde lam m hd) := by
  have hdet : (confluentVandermonde lam m hd).det = 1 := by
    have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    rw [det_confluentVandermonde, Fin.prod_univ_two, h0, h1, Finset.prod_singleton,
      Finset.prod_empty, mul_one, hdiff, one_pow]
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one)⟩

/-- When $\Lambda$ consists of two integer eigenvalues with $|\lambda_1 - \lambda_0| = 1$, the
integer confluent Vandermonde matrix $V_\Lambda$ is invertible over $\mathbb{Z}$. -/
theorem isUnit_confluentVandermonde_int_of_natAbs_eq_one {d : ℕ}
    (lam : Fin 2 → ℤ) (hdiff : (lam 1 - lam 0).natAbs = 1) (m : Fin 2 → ℕ) (hd : ∑ i, m i = d) :
    IsUnit (confluentVandermonde lam m hd) := by
  refine isUnit_confluentVandermonde_of_pairwise_isUnit_sub (fun i j hij ↦ ?_) m hd
  fin_cases i <;> fin_cases j <;> simp at hij
  exact Int.isUnit_iff_natAbs_eq.mpr hdiff

/-- Gilbert's theorem over $\mathbb{Z}$ (single eigenvalue, $q = 1$): all four matrices
$V_\Lambda$, $C_\Lambda$, $V_\Lambda^{-1}$, and $J_\Lambda$ have integer entries, satisfy
$V_\Lambda V_\Lambda^{-1} = I$, $V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$, and give
integer left and right generalized eigenvector intertwinings. -/
theorem gilbert_int_companion_conjugation_single {d : ℕ}
    (lam : Fin 1 → ℤ) (m : Fin 1 → ℕ) (hd : ∑ i, m i = d) :
    let V : Matrix (Fin d) (Fin d) ℤ := confluentVandermonde lam m hd
    let C : Matrix (Fin d) (Fin d) ℤ := nodalCompanion lam m hd
    let J : Matrix (Fin d) (Fin d) ℤ := lowerJordanNormalMatrix lam m hd
    V * V⁻¹ = 1 ∧ V⁻¹ * V = 1 ∧ V * C * V⁻¹ = J ∧ V * C = J * V ∧ C * V⁻¹ = V⁻¹ * J ∧
      Matrix.IsSimilar C J := by
  dsimp only
  have hunit := (det_confluentVandermonde_int_single lam m hd).2
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hVV : confluentVandermonde lam m hd * (confluentVandermonde lam m hd)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hV'V : (confluentVandermonde lam m hd)⁻¹ * confluentVandermonde lam m hd = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hVC := confluentVandermonde_mul_nodalCompanion lam m hd
  have hconj := confluentVandermonde_mul_nodalCompanion_mul_inv_of_isUnit lam m hd hunit
  have hright : nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹ =
      (confluentVandermonde lam m hd)⁻¹ * lowerJordanNormalMatrix lam m hd := by
    calc
      nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹
        = (confluentVandermonde lam m hd)⁻¹ * confluentVandermonde lam m hd *
            (nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹) := by
          rw [hV'V, Matrix.one_mul]
      _ = (confluentVandermonde lam m hd)⁻¹ *
            (confluentVandermonde lam m hd * nodalCompanion lam m hd *
              (confluentVandermonde lam m hd)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (confluentVandermonde lam m hd)⁻¹ * lowerJordanNormalMatrix lam m hd := by
          rw [hconj]
  exact ⟨hVV, hV'V, hconj, hVC, hright,
    nodalCompanion_isSimilar_lowerJordanNormalMatrix_of_isUnit lam m hd hunit⟩

/-- Gilbert's theorem over $\mathbb{Z}$: when $\Lambda$ has two integer eigenvalues with
$|\lambda_1 - \lambda_0| = 1$, all four matrices $V_\Lambda$, $C_\Lambda$, $V_\Lambda^{-1}$, and
$J_\Lambda$ have integer entries, satisfy $V_\Lambda V_\Lambda^{-1} = I$,
$V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$, and give integer left and right generalized
eigenvector intertwinings $V_\Lambda C_\Lambda = J_\Lambda V_\Lambda$ and
$C_\Lambda V_\Lambda^{-1} = V_\Lambda^{-1} J_\Lambda$. -/
theorem gilbert_int_companion_conjugation {d : ℕ}
    (lam : Fin 2 → ℤ) (hdiff : (lam 1 - lam 0).natAbs = 1) (m : Fin 2 → ℕ) (hd : ∑ i, m i = d) :
    let V : Matrix (Fin d) (Fin d) ℤ := confluentVandermonde lam m hd
    let C : Matrix (Fin d) (Fin d) ℤ := nodalCompanion lam m hd
    let J : Matrix (Fin d) (Fin d) ℤ := lowerJordanNormalMatrix lam m hd
    V * V⁻¹ = 1 ∧ V⁻¹ * V = 1 ∧ V * C * V⁻¹ = J ∧ V * C = J * V ∧ C * V⁻¹ = V⁻¹ * J ∧
      Matrix.IsSimilar C J := by
  dsimp only
  have hunit := isUnit_confluentVandermonde_int_of_natAbs_eq_one lam hdiff m hd
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hVV : confluentVandermonde lam m hd * (confluentVandermonde lam m hd)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hV'V : (confluentVandermonde lam m hd)⁻¹ * confluentVandermonde lam m hd = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hVC := confluentVandermonde_mul_nodalCompanion lam m hd
  have hconj := confluentVandermonde_mul_nodalCompanion_mul_inv_of_isUnit lam m hd hunit
  have hright : nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹ =
      (confluentVandermonde lam m hd)⁻¹ * lowerJordanNormalMatrix lam m hd := by
    calc
      nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹
        = (confluentVandermonde lam m hd)⁻¹ * confluentVandermonde lam m hd *
            (nodalCompanion lam m hd * (confluentVandermonde lam m hd)⁻¹) := by
          rw [hV'V, Matrix.one_mul]
      _ = (confluentVandermonde lam m hd)⁻¹ *
            (confluentVandermonde lam m hd * nodalCompanion lam m hd *
              (confluentVandermonde lam m hd)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (confluentVandermonde lam m hd)⁻¹ * lowerJordanNormalMatrix lam m hd := by
          rw [hconj]
  exact ⟨hVV, hV'V, hconj, hVC, hright,
    nodalCompanion_isSimilar_lowerJordanNormalMatrix_of_isUnit lam m hd hunit⟩

/-- Concrete $4 \times 4$ non-degenerate witness over $\mathbb{Z}$ for Gilbert's theorem on
$\Lambda = \{2^{(2)}, 3^{(2)}\}$. -/
theorem gilbert_int_witness_23 :
    (confluentVandermonde (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide)).det = 1 ∧
      confluentVandermonde (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide) *
          (confluentVandermonde (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide))⁻¹ = 1 ∧
      confluentVandermonde (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide) *
          nodalCompanion (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide) *
          (confluentVandermonde (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide))⁻¹ =
        lowerJordanNormalMatrix (d := 4) ![(2 : ℤ), 3] ![2, 2] (by decide) := by
  have h1 := det_confluentVandermonde_int_consecutive (d := 4) ![(2 : ℤ), 3] (by norm_num)
    ![2, 2] (by decide)
  have h2 := gilbert_int_companion_conjugation (d := 4) ![(2 : ℤ), 3] (by norm_num)
    ![2, 2] (by decide)
  exact ⟨h1.1, h2.1, h2.2.2.1⟩

/-- Joint non-vacuity witness over $\mathbb{Q}$ for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$
verifying injectivity of nodes, characteristic and minimal polynomial agreement with
`nodalPoly`, Jordan canonical form conjugation, and the basis matrix identities. -/
theorem companion_jordan_witness_136 :
    let lam : Fin 3 → ℚ := ![1, 3, 6]
    let m : Fin 3 → ℕ := ![1, 2, 2]
    have hd : ∑ i, m i = 5 := by decide
    have hlam : Function.Injective lam := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    (nodalCompanion lam m hd).charpoly = nodalPoly lam m ∧
      minpoly ℚ (nodalCompanion lam m hd) = nodalPoly lam m ∧
      confluentVandermonde lam m hd * nodalCompanion lam m hd *
          (confluentVandermonde lam m hd)⁻¹ =
        lowerJordanNormalMatrix lam m hd ∧
      LinearMap.toMatrix (monomialBasis ℚ 5) (monomialBasis ℚ 5) (mulXModNodalEnd lam m hd) =
        nodalCompanion lam m hd ∧
      LinearMap.toMatrix (hermiteBasis hlam m hd) (hermiteBasis hlam m hd)
          (mulXModNodalEnd lam m hd) =
        lowerJordanNormalMatrix lam m hd := by
  let lam : Fin 3 → ℚ := ![1, 3, 6]
  let m : Fin 3 → ℕ := ![1, 2, 2]
  have hd : ∑ i, m i = 5 := by decide
  have hlam : Function.Injective lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  exact ⟨charpoly_nodalCompanion lam m hd, minpoly_nodalCompanion lam m hd (by decide),
    confluentVandermonde_mul_nodalCompanion_mul_inv lam m hd hlam,
    toMatrix_monomialBasis_mulXModNodalEnd lam m hd,
    toMatrix_hermiteBasis_mulXModNodalEnd hlam m hd⟩

end Papers.arxiv_2403_01474
