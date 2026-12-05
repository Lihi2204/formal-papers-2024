module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Skew-Diagonal Matrices, Flip-Transpose, and Finite Unitary Groups

This module formalizes the matrix-theoretic and unitary-group preliminaries from Section 3 of
Xingzhong Xu, *On Oliver's $p$-group conjecture for Sylow subgroups of unitary groups*
(`arXiv:2412.02195v1`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2412_02195.frobeniusConj`: the involutive field automorphism
  `x ↦ x ^ (p ^ f)` of `GaloisField p (f * 2)` ($\mathbb{F}_{q^2}$ with $q = p^f$).
* `Papers.arxiv_2412_02195.instStarRingGaloisFieldMulTwo`: scoped `StarRing` instance on
  `GaloisField p (f * 2)` given by `frobeniusConj p f`, identifying Mathlib's
  `Matrix.unitaryGroup (Fin n) (GaloisField p (f * 2))` and
  `unitarySubgroup (GL (Fin n) (GaloisField p (f * 2)))` with $\mathrm{U}_n(\mathbb{F}_q)$.
* `Papers.arxiv_2412_02195.skewDiagMatrix`: the $m \times m$ skew-diagonal matrix $Q_m$ with
  $1$ on the bottom-left to top-right diagonal and $0$ elsewhere.
* `Papers.arxiv_2412_02195.flipTranspose`: reflection $B^F$ of an $m \times m$ matrix $B$ across
  its skew-diagonal, $(B^F)_{i, j} = B_{m - 1 - j, m - 1 - i}$.
* `Papers.arxiv_2412_02195.IsPersymmetric`, `Papers.arxiv_2412_02195.IsSkewPersymmetric`,
  `Papers.arxiv_2412_02195.IsConjSkewPersymmetric`, and
  `Papers.arxiv_2412_02195.IsAlphaConjSkewPersymmetric`: persymmetry, skew-persymmetry,
  conjugate-skew-persymmetry ($\overline{P}^F = -P$), and $\alpha$-conjugate-skew-persymmetry
  ($P + \overline{P}^F = -Q_m \overline{\alpha}^T \alpha$).
* `Papers.arxiv_2412_02195.IsLowerUnitriangular`: lower triangular matrices with $1$ on the
  main diagonal.
* `Papers.arxiv_2412_02195.antiDiagUnitaryGroup`: the anti-diagonal unitary group
  $\Gamma_n(Q_n, \mathbb{F}_{q^2}) = \{A \in \mathrm{GL}_n(\mathbb{F}_{q^2}) \mid
  \overline{A}^T Q_n A = Q_n\}$.

## Main Results

* `Papers.arxiv_2412_02195.skewDiagMatrix_mul_self`,
  `Papers.arxiv_2412_02195.isPersymmetric_iff_skewDiag_mul_isSymm`,
  `Papers.arxiv_2412_02195.isPersymmetric_iff_mul_skewDiag_isSymm`,
  `Papers.arxiv_2412_02195.isSkewPersymmetric_iff_skewDiag_mul_isSkewSymm`,
  `Papers.arxiv_2412_02195.isSkewPersymmetric_iff_mul_skewDiag_isSkewSymm`,
  `Papers.arxiv_2412_02195.skewDiag_mul_transpose_mul_skewDiag`,
  `Papers.arxiv_2412_02195.flipTranspose_mul`, and
  `Papers.arxiv_2412_02195.flipTranspose_inv`: Proposition 3.1 (items (1)–(5)).
* `Papers.arxiv_2412_02195.natCard_lowerUnitriangular` and
  `Papers.arxiv_2412_02195.natCard_isConjSkewPersymmetric`: exact cardinalities of lower
  unitriangular matrices ($|K|^{m(m-1)/2}$) and conjugate-skew-persymmetric matrices ($q^{m^2}$).
* `Papers.arxiv_2412_02195.nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup`: existence of an
  invertible matrix $B \in \mathrm{GL}_n(\mathbb{F}_{q^2})$ with $\overline{B}^T Q_n B = I_n$,
  inducing a group isomorphism $\Gamma_n(Q_n, \mathbb{F}_{q^2}) \simeq* \mathrm{U}_n(\mathbb{F}_q)$
  via $A \mapsto B^{-1} A B$.
* `Papers.arxiv_2412_02195.natCard_unitaryGroup` and
  `Papers.arxiv_2412_02195.natCard_antiDiagUnitaryGroup`: exact group order
  $|\mathrm{U}_n(\mathbb{F}_q)| = q^{n(n-1)/2} \prod_{i=1}^n (q^i - (-1)^i)$.
-/

@[expose] public section

namespace Papers.arxiv_2412_02195

open Matrix

/-! ### Frobenius Conjugation on `GaloisField p (f * 2)` -/

section FrobeniusConj

/-- The involutive Frobenius automorphism `x ↦ x ^ (p ^ f)` of `GaloisField p (f * 2)`
($\mathbb{F}_{q^2}$ with $q = p^f$). -/
noncomputable def frobeniusConj (p f : ℕ) [Fact p.Prime] :
    GaloisField p (f * 2) ≃+* GaloisField p (f * 2) :=
  iterateFrobeniusEquiv (GaloisField p (f * 2)) p f

/-- Evaluation of `frobeniusConj p f` at `x` is `x ^ (p ^ f)`. -/
@[simp]
theorem frobeniusConj_apply (p f : ℕ) [Fact p.Prime] (x : GaloisField p (f * 2)) :
    frobeniusConj p f x = x ^ (p ^ f) :=
  iterateFrobeniusEquiv_def (GaloisField p (f * 2)) p f x

/-- `frobeniusConj p f` is an involution on `GaloisField p (f * 2)`. -/
theorem frobeniusConj_involutive (p f : ℕ) [Fact p.Prime] :
    Function.Involutive (frobeniusConj p f) := by
  by_cases hf : f = 0
  · subst hf
    intro x
    rw [frobeniusConj_apply, frobeniusConj_apply, pow_zero, pow_one, pow_one]
  · have hcard : Nat.card (GaloisField p (f * 2)) = p ^ (f * 2) :=
      GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)
    exact TauCeti.FiniteField.iterateFrobenius_involutive hcard

/-- Applying `frobeniusConj p f` twice returns the original element. -/
theorem frobeniusConj_frobeniusConj (p f : ℕ) [Fact p.Prime] (x : GaloisField p (f * 2)) :
    frobeniusConj p f (frobeniusConj p f x) = x :=
  frobeniusConj_involutive p f x

/-- The inverse ring equivalence of `frobeniusConj p f` is `frobeniusConj p f` itself. -/
@[simp]
theorem frobeniusConj_symm (p f : ℕ) [Fact p.Prime] :
    (frobeniusConj p f).symm = frobeniusConj p f := by
  ext x
  exact (frobeniusConj p f).symm_apply_eq.mpr (frobeniusConj_frobeniusConj p f x).symm

/-- Scoped `StarRing` structure on `GaloisField p (f * 2)` given by Frobenius conjugation
`x ↦ x ^ (p ^ f)`, identifying Mathlib's `Matrix.unitaryGroup (Fin n) (GaloisField p (f * 2))`
with $\mathrm{U}_n(\mathbb{F}_q)$. -/
noncomputable scoped instance instStarRingGaloisFieldMulTwo
    (p f : ℕ) [Fact p.Prime] : StarRing (GaloisField p (f * 2)) where
  star := frobeniusConj p f
  star_involutive := frobeniusConj_involutive p f
  star_mul x y := by
    change frobeniusConj p f (x * y) = frobeniusConj p f y * frobeniusConj p f x
    rw [map_mul]
    exact mul_comm _ _
  star_add x y := map_add _ x y

/-- Under `instStarRingGaloisFieldMulTwo`, `star` on `GaloisField p (f * 2)` is
`frobeniusConj p f`. -/
@[simp]
theorem star_galoisFieldMulTwo_eq (p f : ℕ) [Fact p.Prime] (x : GaloisField p (f * 2)) :
    star x = frobeniusConj p f x :=
  rfl

/-- Under `instStarRingGaloisFieldMulTwo`, `star` of a matrix over `GaloisField p (f * 2)` is its
conjugate transpose `(A.map (frobeniusConj p f))ᵀ`. -/
theorem star_matrix_galoisFieldMulTwo_eq {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (GaloisField p (f * 2))) :
    star A = (A.map (frobeniusConj p f))ᵀ := by
  ext i j
  simp

/-- A matrix `A` over `GaloisField p (f * 2)` lies in Mathlib's `Matrix.unitaryGroup` iff
`(A.map (frobeniusConj p f))ᵀ * A = 1`. -/
theorem mem_unitaryGroup_galoisField_iff {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (GaloisField p (f * 2))) :
    A ∈ Matrix.unitaryGroup (Fin n) (GaloisField p (f * 2)) ↔
      (A.map (frobeniusConj p f))ᵀ * A = 1 := by
  rw [Matrix.mem_unitaryGroup_iff', star_matrix_galoisFieldMulTwo_eq]

/-- An element `g : GL (Fin n) (GaloisField p (f * 2))` lies in `unitarySubgroup` iff
`(g.1.map (frobeniusConj p f))ᵀ * g.1 = 1`. -/
theorem mem_unitarySubgroup_galoisField_iff {n : ℕ} (p f : ℕ) [Fact p.Prime]
    (g : GL (Fin n) (GaloisField p (f * 2))) :
    g ∈ unitarySubgroup (GL (Fin n) (GaloisField p (f * 2))) ↔
      (g.1.map (frobeniusConj p f))ᵀ * g.1 = 1 := by
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_galoisField_iff]

end FrobeniusConj

/-! ### Skew-Diagonal Matrix $Q_m$ and Flip-Transpose $B^F$ (Proposition 3.1) -/

section FlipTranspose

/-- The $m \times m$ skew-diagonal matrix $Q_m$ with $1$ on the bottom-left to top-right
diagonal (`j = i.rev`) and $0$ elsewhere. -/
def skewDiagMatrix (m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

/-- Entry formula for `skewDiagMatrix`. -/
@[simp]
theorem skewDiagMatrix_apply (m : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin m) :
    skewDiagMatrix m R i j = if j = i.rev then 1 else 0 :=
  rfl

/-- Left multiplication by `skewDiagMatrix m R` reverses the row index. -/
@[simp]
theorem skewDiagMatrix_mul_apply {m : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (skewDiagMatrix m R * B) i j = B i.rev j := by
  simp [Matrix.mul_apply, skewDiagMatrix_apply]

/-- Right multiplication by `skewDiagMatrix m R` reverses the column index. -/
@[simp]
theorem mul_skewDiagMatrix_apply {m : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (B * skewDiagMatrix m R) i j = B i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp
  · intro k _ hk
    simp [show j ≠ k.rev from fun h ↦ hk (by rw [h, Fin.rev_rev])]
  · intro hj
    exact absurd (Finset.mem_univ j.rev) hj

/-- **Proposition 3.1(1)**: $Q_m^2 = \mathbbm{1}$. -/
@[simp]
theorem skewDiagMatrix_mul_self (m : ℕ) (R : Type*) [Semiring R] :
    skewDiagMatrix m R * skewDiagMatrix m R = 1 := by
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- $Q_m$ is symmetric ($Q_m^T = Q_m$). -/
@[simp]
theorem skewDiagMatrix_transpose (m : ℕ) (R : Type*) [Zero R] [One R] :
    (skewDiagMatrix m R)ᵀ = skewDiagMatrix m R := by
  ext i j
  simp only [Matrix.transpose_apply, skewDiagMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1, Fin.rev_rev]) h2
  · exact absurd (by rw [h2, Fin.rev_rev]) h1
  · rfl

/-- Applying a `0`- and `1`-preserving map entrywise fixes `skewDiagMatrix`. -/
@[simp]
theorem skewDiagMatrix_map (m : ℕ) {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F) :
    (skewDiagMatrix m R).map f = skewDiagMatrix m S := by
  ext i j
  simp only [Matrix.map_apply, skewDiagMatrix_apply]
  split_ifs <;> simp

/-- `skewDiagMatrix m R` is invertible with unit determinant. -/
theorem isUnit_det_skewDiagMatrix (m : ℕ) (R : Type*) [CommRing R] :
    IsUnit (skewDiagMatrix m R).det := by
  refine isUnit_iff_exists_inv.mpr ⟨(skewDiagMatrix m R).det, ?_⟩
  rw [← Matrix.det_mul, skewDiagMatrix_mul_self, Matrix.det_one]

/-- The flip-transpose $B^F$ of an $m \times m$ matrix $B$, obtained by reflecting $B$ across its
skew-diagonal: $(B^F)_{i, j} = B_{j.\mathrm{rev}, i.\mathrm{rev}}$. -/
def flipTranspose {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ B j.rev i.rev

/-- Entry formula for `flipTranspose`. -/
@[simp]
theorem flipTranspose_apply {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    flipTranspose B i j = B j.rev i.rev :=
  rfl

/-- Flip-transpose is an involution: $(B^F)^F = B$. -/
@[simp]
theorem flipTranspose_involutive {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) :
    flipTranspose (flipTranspose B) = B := by
  ext i j; simp

/-- Flip-transpose of the zero matrix is zero. -/
@[simp]
theorem flipTranspose_zero (m : ℕ) (R : Type*) [Zero R] :
    flipTranspose (0 : Matrix (Fin m) (Fin m) R) = 0 := by
  ext i j; simp

/-- Flip-transpose of the identity matrix is the identity matrix. -/
@[simp]
theorem flipTranspose_one (m : ℕ) (R : Type*) [Zero R] [One R] :
    flipTranspose (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.rev_inj, eq_comm]

/-- Flip-transpose preserves matrix addition. -/
@[simp]
theorem flipTranspose_add {m : ℕ} {R : Type*} [Add R] (B C : Matrix (Fin m) (Fin m) R) :
    flipTranspose (B + C) = flipTranspose B + flipTranspose C := by
  ext i j; simp

/-- Flip-transpose preserves negation. -/
@[simp]
theorem flipTranspose_neg {m : ℕ} {R : Type*} [Neg R] (B : Matrix (Fin m) (Fin m) R) :
    flipTranspose (-B) = -flipTranspose B := by
  ext i j; simp

/-- Flip-transpose preserves subtraction. -/
@[simp]
theorem flipTranspose_sub {m : ℕ} {R : Type*} [Sub R] (B C : Matrix (Fin m) (Fin m) R) :
    flipTranspose (B - C) = flipTranspose B - flipTranspose C := by
  ext i j; simp

/-- Flip-transpose commutes with scalar multiplication. -/
@[simp]
theorem flipTranspose_smul {m : ℕ} {R S : Type*} [SMul R S] (c : R)
    (B : Matrix (Fin m) (Fin m) S) :
    flipTranspose (c • B) = c • flipTranspose B := by
  ext i j; simp

/-- Flip-transpose commutes with ordinary transpose. -/
theorem flipTranspose_transpose {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) :
    flipTranspose Bᵀ = (flipTranspose B)ᵀ := by
  ext i j; simp

/-- Flip-transpose commutes with entrywise maps. -/
theorem flipTranspose_map {m : ℕ} {R S : Type*} (B : Matrix (Fin m) (Fin m) R) (f : R → S) :
    flipTranspose (B.map f) = (flipTranspose B).map f := by
  ext i j; simp

/-- A square matrix $B$ is persymmetric when $B^F = B$. -/
def IsPersymmetric {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) : Prop :=
  flipTranspose B = B

/-- Definition lemma for `IsPersymmetric`. -/
theorem isPersymmetric_def {m : ℕ} {R : Type*} (B : Matrix (Fin m) (Fin m) R) :
    IsPersymmetric B ↔ flipTranspose B = B :=
  Iff.rfl

/-- A square matrix $B$ is skew-persymmetric when $B^F = -B$. -/
def IsSkewPersymmetric {m : ℕ} {R : Type*} [Neg R] (B : Matrix (Fin m) (Fin m) R) : Prop :=
  flipTranspose B = -B

/-- Definition lemma for `IsSkewPersymmetric`. -/
theorem isSkewPersymmetric_def {m : ℕ} {R : Type*} [Neg R] (B : Matrix (Fin m) (Fin m) R) :
    IsSkewPersymmetric B ↔ flipTranspose B = -B :=
  Iff.rfl

/-- **Proposition 3.1(2a)**: $B$ is persymmetric iff $Q_m B$ is symmetric. -/
theorem isPersymmetric_iff_skewDiag_mul_isSymm {m : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin m) R) :
    IsPersymmetric B ↔ (skewDiagMatrix m R * B).IsSymm :=
  ⟨fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i.rev) j,
   fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i.rev) j⟩

/-- **Proposition 3.1(2b)**: $B$ is persymmetric iff $B Q_m$ is symmetric. -/
theorem isPersymmetric_iff_mul_skewDiag_isSymm {m : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin m) R) :
    IsPersymmetric B ↔ (B * skewDiagMatrix m R).IsSymm :=
  ⟨fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i) j.rev,
   fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i) j.rev⟩

/-- **Proposition 3.1(2c)**: $B$ is skew-persymmetric iff $Q_m B$ is skew-symmetric. -/
theorem isSkewPersymmetric_iff_skewDiag_mul_isSkewSymm {m : ℕ} {R : Type*} [Ring R]
    (B : Matrix (Fin m) (Fin m) R) :
    IsSkewPersymmetric B ↔ (skewDiagMatrix m R * B)ᵀ = -(skewDiagMatrix m R * B) :=
  ⟨fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i.rev) j,
   fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i.rev) j⟩

/-- **Proposition 3.1(2d)**: $B$ is skew-persymmetric iff $B Q_m$ is skew-symmetric. -/
theorem isSkewPersymmetric_iff_mul_skewDiag_isSkewSymm {m : ℕ} {R : Type*} [Ring R]
    (B : Matrix (Fin m) (Fin m) R) :
    IsSkewPersymmetric B ↔ (B * skewDiagMatrix m R)ᵀ = -(B * skewDiagMatrix m R) :=
  ⟨fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i) j.rev,
   fun h ↦ by ext i j; simpa using congr_fun (congr_fun h i) j.rev⟩

/-- **Proposition 3.1(3)**: $Q_m B^T Q_m = B^F$. -/
theorem skewDiag_mul_transpose_mul_skewDiag {m : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin m) R) :
    skewDiagMatrix m R * Bᵀ * skewDiagMatrix m R = flipTranspose B := by
  ext i j; simp

/-- **Proposition 3.1(4)**: $(B C)^F = C^F B^F$ over any commutative semiring. -/
theorem flipTranspose_mul {m : ℕ} {R : Type*} [CommSemiring R]
    (B C : Matrix (Fin m) (Fin m) R) :
    flipTranspose (B * C) = flipTranspose C * flipTranspose B := by
  ext i j
  simp only [flipTranspose_apply, Matrix.mul_apply]
  rw [← Fin.rev_bijective.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Proposition 3.1(5)**: $(B^F)^{-1} = (B^{-1})^F$ for invertible matrices $B$ over a
commutative ring. -/
theorem flipTranspose_inv {m : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin m) (Fin m) R} (hB : IsUnit B.det) :
    (flipTranspose B)⁻¹ = flipTranspose B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← flipTranspose_mul, Matrix.nonsing_inv_mul B hB, flipTranspose_one]

/-- Unit-level version of **Proposition 3.1(5)** for `g : GL (Fin m) R`. -/
theorem flipTranspose_units_inv {m : ℕ} {R : Type*} [CommRing R] (g : GL (Fin m) R) :
    flipTranspose (g⁻¹ : GL (Fin m) R).1 * flipTranspose g.1 = 1 ∧
      flipTranspose g.1 * flipTranspose (g⁻¹ : GL (Fin m) R).1 = 1 :=
  ⟨by rw [← flipTranspose_mul, Units.mul_inv, flipTranspose_one],
   by rw [← flipTranspose_mul, Units.inv_mul, flipTranspose_one]⟩

end FlipTranspose

/-! ### Lower Unitriangular and Conjugate-Skew-Persymmetric Matrices -/

section UnitriangularAndConjSkewPersymm

/-- A square matrix is lower unitriangular when it is lower triangular and every diagonal entry
is equal to `1`. -/
def IsLowerUnitriangular {m R : Type*} [LT m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  M.IsLowerTriangular ∧ ∀ i, M i i = 1

/-- Definition lemma for `IsLowerUnitriangular`. -/
theorem isLowerUnitriangular_def {m R : Type*} [LT m] [Zero R] [One R] (M : Matrix m m R) :
    IsLowerUnitriangular M ↔ M.IsLowerTriangular ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- A matrix is lower unitriangular iff its transpose is upper unitriangular. -/
theorem isLowerUnitriangular_iff_transpose_isUpperUnitriangular {m R : Type*} [LT m]
    [Zero R] [One R] (M : Matrix m m R) :
    IsLowerUnitriangular M ↔ Mᵀ.IsUpperUnitriangular := by
  rw [isLowerUnitriangular_def, Matrix.isUpperUnitriangular_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 hij, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 hij, h2⟩⟩

/-- The identity matrix is lower unitriangular. -/
@[simp]
theorem isLowerUnitriangular_one {m R : Type*} [Preorder m] [DecidableEq m] [Zero R] [One R] :
    IsLowerUnitriangular (1 : Matrix m m R) := by
  rw [isLowerUnitriangular_iff_transpose_isUpperUnitriangular, Matrix.transpose_one]
  exact Matrix.isUpperUnitriangular_one

/-- The determinant of a lower unitriangular matrix is `1`. -/
theorem IsLowerUnitriangular.det_eq_one {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : IsLowerUnitriangular M) : M.det = 1 := by
  rw [← Matrix.det_transpose]
  exact ((isLowerUnitriangular_iff_transpose_isUpperUnitriangular M).mp hM).det_eq_one

/-- A lower unitriangular matrix has unit determinant. -/
theorem IsLowerUnitriangular.isUnit_det {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]
    {M : Matrix m m R} (hM : IsLowerUnitriangular M) : IsUnit M.det := by
  rw [hM.det_eq_one]
  exact isUnit_one

/-- Flip-transpose preserves lower unitriangularity. -/
theorem IsLowerUnitriangular.flipTranspose {m : ℕ} {R : Type*} [Zero R] [One R]
    {D : Matrix (Fin m) (Fin m) R} (hD : IsLowerUnitriangular D) :
    IsLowerUnitriangular (flipTranspose D) :=
  ⟨fun _ _ hij ↦ hD.1 (Fin.rev_lt_rev.mpr hij), fun i ↦ hD.2 i.rev⟩

/-- Equivalence between lower unitriangular $m \times m$ matrices over $K$ and assignments to the
strictly lower-triangular coordinates `j < i`. -/
private def lowerUnitriangularEquiv (m : ℕ) (K : Type*) [Zero K] [One K] :
    {D : Matrix (Fin m) (Fin m) K // IsLowerUnitriangular D} ≃
      ({p : Fin m × Fin m // p.2 < p.1} → K) where
  toFun D p := D.1 p.1.1 p.1.2
  invFun f :=
    ⟨Matrix.of fun i j ↦ if hij : j < i then f ⟨(i, j), hij⟩ else if i = j then 1 else 0,
      ⟨fun i j (hij : i < j) ↦ by
        have hij' : i.1 < j.1 := hij
        simp only [Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; exact Nat.lt_asymm hij' h1
        · subst h2; exact absurd hij' (Nat.lt_irrefl _)
        · rfl,
       fun i ↦ by simp⟩⟩
  left_inv D := by
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · subst h2; exact (D.2.2 i).symm
    · exact (D.2.1 (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm
  right_inv f := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]

/-- Exact number of strictly lower-triangular positions `(i, j)` in `Fin m × Fin m`. -/
private theorem card_strictLowerIndices (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.2 < p.1} = m * (m - 1) / 2 := by
  rw [Fintype.card_subtype]
  have huniv : (Finset.univ : Finset (Fin m × Fin m)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [huniv, Finset.card_filter, Finset.sum_product]
  have hrow : ∀ i : Fin m, (∑ j : Fin m, if j < i then 1 else 0) = i.1 := by
    intro i
    rw [← Finset.card_filter]
    refine (Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range i.1)
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ x), Finset.sum_range_id]

/-- The number of $m \times m$ lower unitriangular matrices over a finite field $K$ is
$|K|^{m(m-1)/2}$. -/
theorem natCard_lowerUnitriangular (m : ℕ) (K : Type*) [Field K] :
    Nat.card {D : Matrix (Fin m) (Fin m) K // IsLowerUnitriangular D} =
      (Nat.card K) ^ (m * (m - 1) / 2) := by
  rw [Nat.card_congr (lowerUnitriangularEquiv m K), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {p : Fin m × Fin m // p.2 < p.1}), card_strictLowerIndices]

/-- An $m \times m$ matrix $P$ over $\mathbb{F}_{q^2}$ is conjugate-skew-persymmetric when
$\overline{P}^F = -P$. -/
def IsConjSkewPersymmetric (p f : ℕ) [Fact p.Prime] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) : Prop :=
  flipTranspose (P.map (frobeniusConj p f)) = -P

/-- Definition lemma for `IsConjSkewPersymmetric`. -/
theorem isConjSkewPersymmetric_def (p f : ℕ) [Fact p.Prime] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    IsConjSkewPersymmetric p f P ↔ flipTranspose (P.map (frobeniusConj p f)) = -P :=
  Iff.rfl

/-- For a $1 \times m$ row vector $\alpha$, an $m \times m$ matrix $P$ over $\mathbb{F}_{q^2}$ is
$\alpha$-conjugate-skew-persymmetric when $P + \overline{P}^F = -Q_m \overline{\alpha}^T \alpha$. -/
def IsAlphaConjSkewPersymmetric (p f : ℕ) [Fact p.Prime] {m : ℕ}
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
    (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) : Prop :=
  P + flipTranspose (P.map (frobeniusConj p f)) =
    -(skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α)

/-- Definition lemma for `IsAlphaConjSkewPersymmetric`. -/
theorem isAlphaConjSkewPersymmetric_def (p f : ℕ) [Fact p.Prime] {m : ℕ}
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
    (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    IsAlphaConjSkewPersymmetric p f α P ↔
      P + flipTranspose (P.map (frobeniusConj p f)) =
        -(skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α) :=
  Iff.rfl

/-- `0`-conjugate-skew-persymmetry coincides with conjugate-skew-persymmetry. -/
@[simp]
theorem isAlphaConjSkewPersymmetric_zero_iff (p f : ℕ) [Fact p.Prime] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    IsAlphaConjSkewPersymmetric p f 0 P ↔ IsConjSkewPersymmetric p f P := by
  simp [isAlphaConjSkewPersymmetric_def, isConjSkewPersymmetric_def, add_eq_zero_iff_eq_neg']

/-- For every $1 \times m$ vector $\alpha$ over $\mathbb{F}_{q^2}$ ($q = p^f$, $f \ne 0$), there
exists an $\alpha$-conjugate-skew-persymmetric $m \times m$ matrix $P$. -/
theorem exists_isAlphaConjSkewPersymmetric (m p f : ℕ) [Fact p.Prime] (hf : f ≠ 0)
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    ∃ P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)),
      IsAlphaConjSkewPersymmetric p f α P := by
  have hcard : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
    (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  let R : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) :=
    -(skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α)
  have hR_apply : ∀ i j : Fin m, R i j = -(frobeniusConj p f (α 0 i.rev) * α 0 j) := fun i j ↦ by
    simp [R, Matrix.mul_apply]
  have hR_symm : ∀ i j : Fin m, frobeniusConj p f (R j.rev i.rev) = R i j := fun i j ↦ by
    rw [hR_apply, hR_apply, Fin.rev_rev, map_neg, map_mul, frobeniusConj_frobeniusConj]
    exact congrArg Neg.neg (mul_comm _ _)
  have hR_diag : ∀ i : Fin m, (R i i.rev) ^ (p ^ f) = R i i.rev := fun i ↦ by
    have h := hR_symm i i.rev
    rwa [Fin.rev_rev, frobeniusConj_apply] at h
  choose d hd using fun i : Fin m ↦
    TauCeti.FiniteField.exists_pow_add_self_eq (K := GaloisField p (f * 2)) hcard (hR_diag i)
  let P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) :=
    Matrix.of fun i j ↦ if j = i.rev then d i else if j < i.rev then 0 else R i j
  refine ⟨P, ?_⟩
  rw [isAlphaConjSkewPersymmetric_def]
  change P + flipTranspose (P.map (frobeniusConj p f)) = R
  ext i j
  simp only [P, Matrix.add_apply, flipTranspose_apply, Matrix.map_apply, Matrix.of_apply,
    Fin.rev_rev]
  rcases lt_trichotomy j i.rev with hlt | heq | hgt
  · simp [hlt, hlt.ne, ne_of_gt hlt, not_lt.mpr hlt.le, hR_symm i j]
  · subst heq
    simp only [Fin.rev_rev, ↓reduceIte]
    rw [frobeniusConj_apply, add_comm]
    exact hd i
  · simp only [hgt.ne', not_lt.mpr hgt.le, ne_of_lt hgt, hgt, ↓reduceIte, map_zero, add_zero]

/-- Equivalence decomposing conjugate-skew-persymmetric $m \times m$ matrices into $m$ trace-zero
skew-diagonal entries and $m(m-1)/2$ free entries strictly above the skew-diagonal. -/
private noncomputable def conjSkewPersymmetricEquiv (m p f : ℕ) [Fact p.Prime] :
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) // IsConjSkewPersymmetric p f P} ≃
      (Fin m → {b : GaloisField p (f * 2) // b ^ (p ^ f) + b = 0}) ×
        ({u : Fin m × Fin m // u.2 < u.1.rev} → GaloisField p (f * 2)) where
  toFun P :=
    (fun i ↦ ⟨P.1 i i.rev, by
      have h := congr_fun (congr_fun P.2 i) i.rev
      simp only [flipTranspose_apply, Matrix.map_apply, Fin.rev_rev, Matrix.neg_apply] at h
      rw [← frobeniusConj_apply, h, neg_add_cancel]⟩,
     fun u ↦ P.1 u.1.1 u.1.2)
  invFun fg :=
    ⟨Matrix.of fun i j ↦
      if h1 : j = i.rev then (fg.1 i).1
      else if h2 : j < i.rev then fg.2 ⟨(i, j), h2⟩
      else -(frobeniusConj p f (fg.2 ⟨(j.rev, i.rev), by
        rw [Fin.rev_rev]; exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)⟩)),
     by
      ext i j
      simp only [flipTranspose_apply, Matrix.map_apply, Matrix.of_apply, Matrix.neg_apply,
        Fin.rev_rev]
      rcases lt_trichotomy j i.rev with hlt | heq | hgt
      · simp only [hlt, hlt.ne, ne_of_gt hlt, not_lt.mpr hlt.le, ↓reduceDIte, map_neg,
          frobeniusConj_frobeniusConj]
      · subst heq
        have h0 : frobeniusConj p f (fg.1 i).1 = -(fg.1 i).1 := by
          have := (fg.1 i).2
          rwa [← frobeniusConj_apply, add_eq_zero_iff_eq_neg] at this
        simp [h0]
      · simp only [hgt.ne', not_lt.mpr hgt.le, ne_of_lt hgt, hgt, ↓reduceDIte, neg_neg]⟩
  left_inv P := by
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; rfl
    · rfl
    · have h := congr_fun (congr_fun P.2 j.rev) i.rev
      simp only [flipTranspose_apply, Matrix.map_apply, Fin.rev_rev, Matrix.neg_apply] at h
      have h' := congrArg (frobeniusConj p f) h
      simp only [frobeniusConj_frobeniusConj, map_neg] at h'
      exact h'.symm
  right_inv fg := by
    ext
    · rename_i i; simp
    · rename_i u; simp [u.2.ne, u.2]

/-- Exact number of positions strictly above the skew-diagonal in `Fin m × Fin m`. -/
private theorem card_aboveSkewDiagIndices (m : ℕ) :
    Fintype.card {u : Fin m × Fin m // u.2 < u.1.rev} = m * (m - 1) / 2 := by
  rw [← card_strictLowerIndices m]
  exact Fintype.card_congr
    { toFun := fun u ↦ ⟨(u.1.1.rev, u.1.2), u.2⟩
      invFun := fun p ↦ ⟨(p.1.1.rev, p.1.2), by simpa using p.2⟩
      left_inv := fun u ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }

/-- The number of conjugate-skew-persymmetric $m \times m$ matrices over $\mathbb{F}_{q^2}$
($q = p^f$, $f \ne 0$) is $q^{m^2}$. -/
theorem natCard_isConjSkewPersymmetric (m p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    Nat.card {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) //
      IsConjSkewPersymmetric p f P} = (p ^ f) ^ (m ^ 2) := by
  have hcard : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
    (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  have htrace : Nat.card {b : GaloisField p (f * 2) // b ^ (p ^ f) + b = 0} = p ^ f :=
    TauCeti.FiniteField.natCard_pow_add_self_eq hcard
      (zero_pow (pow_pos (Fact.out : p.Prime).pos f).ne')
  rw [Nat.card_congr (conjSkewPersymmetricEquiv m p f), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    htrace, hcard]
  simp only [Nat.card_eq_fintype_card, card_aboveSkewDiagIndices, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  congr 1
  have hm : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  calc f * m + f * 2 * (m * (m - 1) / 2) = f * (m + 2 * (m * (m - 1) / 2)) := by ring
    _ = f * (m + m * (m - 1)) := by rw [hm]
    _ = f * m ^ 2 := by
          cases m with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; ring

end UnitriangularAndConjSkewPersymm

/-! ### Anti-Diagonal Unitary Group and Order Formula -/

section AntiDiagUnitaryAndOrder

/-- The anti-diagonal unitary group
$\Gamma_n(Q_n, \mathbb{F}_{q^2}) =
  \{A \in \mathrm{GL}_n(\mathbb{F}_{q^2}) \mid \overline{A}^T Q_n A = Q_n\}$. -/
def antiDiagUnitaryGroup (n p f : ℕ) [Fact p.Prime] :
    Subgroup (GL (Fin n) (GaloisField p (f * 2))) where
  carrier := {g | (g.1.map (frobeniusConj p f))ᵀ *
    skewDiagMatrix n (GaloisField p (f * 2)) * g.1 =
    skewDiagMatrix n (GaloisField p (f * 2))}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul] at ha hb ⊢
    calc (b.1.map (frobeniusConj p f))ᵀ * (a.1.map (frobeniusConj p f))ᵀ *
            skewDiagMatrix n (GaloisField p (f * 2)) * (a.1 * b.1)
        = (b.1.map (frobeniusConj p f))ᵀ *
            ((a.1.map (frobeniusConj p f))ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * a.1) *
            b.1 := by simp only [Matrix.mul_assoc]
      _ = (b.1.map (frobeniusConj p f))ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * b.1 := by
            rw [ha]
      _ = skewDiagMatrix n (GaloisField p (f * 2)) := hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hinv : ((a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1.map (frobeniusConj p f))ᵀ *
        (a.1.map (frobeniusConj p f))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
    calc (((a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1).map (frobeniusConj p f))ᵀ *
            skewDiagMatrix n (GaloisField p (f * 2)) *
            (a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1
        = (((a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1).map (frobeniusConj p f))ᵀ *
            ((a.1.map (frobeniusConj p f))ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * a.1) *
            (a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1 := by rw [ha]
      _ = ((((a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1).map (frobeniusConj p f))ᵀ *
            (a.1.map (frobeniusConj p f))ᵀ) * skewDiagMatrix n (GaloisField p (f * 2)) *
            (a.1 * (a⁻¹ : GL (Fin n) (GaloisField p (f * 2))).1) := by
            simp only [Matrix.mul_assoc]
      _ = skewDiagMatrix n (GaloisField p (f * 2)) := by
            rw [hinv, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Membership lemma for `antiDiagUnitaryGroup`. -/
theorem mem_antiDiagUnitaryGroup_iff {n p f : ℕ} [Fact p.Prime]
    (g : GL (Fin n) (GaloisField p (f * 2))) :
    g ∈ antiDiagUnitaryGroup n p f ↔
      (g.1.map (frobeniusConj p f))ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * g.1 =
        skewDiagMatrix n (GaloisField p (f * 2)) :=
  Iff.rfl

/-- Surjectivity of the norm map `x ↦ x * frobeniusConj p f x` onto the nonzero elements of
$\mathbb{F}_q$ inside $\mathbb{F}_{q^2}$ ($q = p^f$, $f \ne 0$). -/
private theorem exists_mul_frobeniusConj_eq (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0)
    {c : GaloisField p (f * 2)} (hc0 : c ≠ 0) (hc : frobeniusConj p f c = c) :
    ∃ u : GaloisField p (f * 2), u ≠ 0 ∧ u * frobeniusConj p f u = c := by
  classical
  let _ := Fintype.ofFinite (GaloisField p (f * 2))
  have hcardK : Fintype.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 := by
    rw [← Nat.card_eq_fintype_card,
      GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero), pow_mul]
  set q := p ^ f
  have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  have hcardUnits : Fintype.card (GaloisField p (f * 2))ˣ = (q + 1) * (q - 1) := by
    rw [Fintype.card_units, hcardK]
    zify [hq.le, show 1 ≤ q ^ 2 by nlinarith]
    ring
  let N : (GaloisField p (f * 2))ˣ →* (GaloisField p (f * 2))ˣ := powMonoidHom (q + 1)
  let _ := Fintype.ofFinite N.ker
  let _ := Fintype.ofFinite N.range
  have hinj_val : Function.Injective (fun u : N.ker ↦ (u.1 : GaloisField p (f * 2))) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  have hinj_rng : Function.Injective (fun y : N.range ↦ (y.1 : GaloisField p (f * 2))) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  have hker : Nat.card N.ker ≤ q + 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsub : (Finset.univ.image (fun u : N.ker ↦ (u.1 : GaloisField p (f * 2)))) ⊆
        (Polynomial.X ^ (q + 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : GaloisField p (f * 2)))]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      exact congrArg Units.val (show (u.1 : (GaloisField p (f * 2))ˣ) ^ (q + 1) = 1 from u.2)
    calc Fintype.card N.ker
        = (Finset.univ.image (fun u : N.ker ↦ (u.1 : GaloisField p (f * 2)))).card := by
            rw [Finset.card_image_of_injective _ hinj_val, Finset.card_univ]
      _ ≤ (Polynomial.X ^ (q + 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset.card :=
            Finset.card_le_card hsub
      _ ≤ (Polynomial.X ^ (q + 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.card :=
            Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ (q + 1) - Polynomial.C (1 : GaloisField p (f * 2))).natDegree :=
            Polynomial.card_roots' _
      _ = q + 1 := Polynomial.natDegree_X_pow_sub_C (1 : GaloisField p (f * 2))
  have hrange_sub : (Finset.univ.image (fun y : N.range ↦ (y.1 : GaloisField p (f * 2)))) ⊆
      (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨y, u, rfl⟩, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : GaloisField p (f * 2)))]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, N, powMonoidHom_apply,
      Units.val_pow_eq_pow_val, ← pow_mul]
    rw [show (q + 1) * (q - 1) = Fintype.card (GaloisField p (f * 2))ˣ from hcardUnits.symm,
      ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hrange_le : Nat.card N.range ≤ q - 1 := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card N.range
        = (Finset.univ.image (fun y : N.range ↦ (y.1 : GaloisField p (f * 2)))).card := by
            rw [Finset.card_image_of_injective _ hinj_rng, Finset.card_univ]
      _ ≤ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset.card :=
            Finset.card_le_card hrange_sub
      _ ≤ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.card :=
            Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).natDegree :=
            Polynomial.card_roots' _
      _ = q - 1 := Polynomial.natDegree_X_pow_sub_C (1 : GaloisField p (f * 2))
  have hmul_card : Nat.card N.ker * Nat.card N.range = (q + 1) * (q - 1) := by
    rw [Subgroup.card_ker_mul_card_range, Nat.card_eq_fintype_card, hcardUnits]
  have hrange_eq : Nat.card N.range = q - 1 := by
    have hpos : 0 < Nat.card N.range := Nat.card_pos
    nlinarith
  have hroots_eq : Finset.univ.image (fun y : N.range ↦ (y.1 : GaloisField p (f * 2))) =
      (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hrange_sub ?_
    rw [Finset.card_image_of_injective _ hinj_rng, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hrange_eq]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq
        (Polynomial.natDegree_X_pow_sub_C (1 : GaloisField p (f * 2))))
  have hc_root : c ∈
      (Polynomial.X ^ (q - 1) - Polynomial.C (1 : GaloisField p (f * 2))).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : GaloisField p (f * 2)))]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    apply mul_right_cancel₀ hc0
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← frobeniusConj_apply]
    exact hc
  rw [← hroots_eq, Finset.mem_image] at hc_root
  rcases hc_root with ⟨⟨y, u, rfl⟩, -, hyc⟩
  refine ⟨(u : GaloisField p (f * 2)), u.ne_zero, ?_⟩
  rw [frobeniusConj_apply, ← pow_succ']
  exact_mod_cast hyc

/-- **Existence of conjugating matrix $B \in \mathrm{GL}_n(\mathbb{F}_{q^2})$**: for every
$n \in \mathbb{N}$ and $q = p^f$ ($f \ne 0$), there exists $B \in \mathrm{GL}_n(\mathbb{F}_{q^2})$
such that $\overline{B}^T Q_n B = I_n$. -/
theorem exists_gl_conj_skewDiag_eq_one (n p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    ∃ B : GL (Fin n) (GaloisField p (f * 2)),
      (B.1.map (frobeniusConj p f))ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * B.1 = 1 := by
  have hcard : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
    (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  obtain ⟨v, hv⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hcard (one_pow (p ^ f))
  have hv' : v + frobeniusConj p f v = 1 := by rw [frobeniusConj_apply, add_comm]; exact hv
  have hneg1 : (-1 : GaloisField p (f * 2)) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hfix_neg1 : frobeniusConj p f (-1) = -1 := by simp
  obtain ⟨l, -, hl⟩ := exists_mul_frobeniusConj_eq p f hf hneg1 hfix_neg1
  let σ := frobeniusConj p f
  let B₀ : Matrix (Fin n) (Fin n) (GaloisField p (f * 2)) := Matrix.of fun i j ↦
    if i = j then (if i ≤ i.rev then 1 else -(l * σ v))
    else if j = i.rev then (if i < i.rev then l else v)
    else 0
  have hB₀ : (B₀.map σ)ᵀ * skewDiagMatrix n (GaloisField p (f * 2)) * B₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin n,
        ((B₀.map σ)ᵀ * skewDiagMatrix n (GaloisField p (f * 2))) i k * B₀ k j =
          σ (B₀ k.rev i) * B₀ k j := fun k ↦ by simp [mul_skewDiagMatrix_apply]
    simp_rw [hterm]
    have hsupport : ∀ k : Fin n, k ≠ i → k ≠ i.rev → σ (B₀ k.rev i) * B₀ k j = 0 := by
      intro k hki hkirev
      have h1 : B₀ k.rev i = 0 := by
        simp only [B₀, Matrix.of_apply]
        have hkrev_i : ¬ k.rev = i := fun h ↦ hkirev (by rw [← Fin.rev_rev k, h])
        have hi_krev : ¬ i = k.rev.rev := fun h ↦ hki (by rw [Fin.rev_rev] at h; exact h.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkrev_i),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi_krev)]
      simp [h1]
    by_cases hmid : i = i.rev
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [B₀, ← hmid, σ]
        · have h1 : B₀ i j = 0 := by
            simp only [B₀, Matrix.of_apply]
            have hjrev : ¬ j = i.rev := fun h ↦ hij (by rw [← hmid] at h; exact h.symm)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hjrev)]
          simp [h1, hij]
      · intro k _ hki; exact hsupport k hki (by rwa [← hmid])
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_add i i.rev hmid]
      · rcases lt_trichotomy i i.rev with hlt | heq | hgt
        · by_cases hij : i = j
          · subst hij
            have h1 : B₀ i i = 1 := by simp [B₀, hlt.le]
            have h2 : B₀ i.rev i = v := by simp [B₀, Ne.symm hmid, not_lt.mpr hlt.le]
            simp only [Fin.rev_rev]
            rw [h1, h2]
            simp only [↓reduceIte, map_one, one_mul, mul_one]
            rw [add_comm]; exact hv'
          · by_cases hjrev : j = i.rev
            · subst hjrev
              have h1 : B₀ i i = 1 := by simp [B₀, hlt.le]
              have h2 : B₀ i.rev i.rev = -(l * σ v) := by simp [B₀, not_le.mpr hlt]
              have h3 : B₀ i.rev i = v := by simp [B₀, Ne.symm hmid, not_lt.mpr hlt.le]
              have h4 : B₀ i i.rev = l := by simp [B₀, hmid, hlt]
              simp only [Fin.rev_rev]
              rw [h1, h2, h3, h4]
              simp only [hij, ↓reduceIte, map_one, one_mul]; ring
            · have h2 : B₀ i.rev j = 0 := by
                simp only [B₀, Matrix.of_apply]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjrev),
                  ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h.symm) hij)]
              have h4 : B₀ i j = 0 := by
                simp only [B₀, Matrix.of_apply]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hjrev)]
              simp [hij, h2, h4]
        · exact absurd heq hmid
        · by_cases hij : i = j
          · subst hij
            have h1 : B₀ i i = -(l * σ v) := by simp [B₀, not_le.mpr hgt]
            have h2 : B₀ i.rev i = l := by simp [B₀, Ne.symm hmid, hgt]
            simp only [Fin.rev_rev]
            rw [h1, h2]
            simp only [↓reduceIte, map_neg, map_mul, σ, frobeniusConj_frobeniusConj]
            linear_combination hv' - (v + frobeniusConj p f v) * hl
          · by_cases hjrev : j = i.rev
            · subst hjrev
              have h1 : B₀ i i = -(l * σ v) := by simp [B₀, not_le.mpr hgt]
              have h2 : B₀ i.rev i.rev = 1 := by simp [B₀, hgt.le]
              have h3 : B₀ i.rev i = l := by simp [B₀, Ne.symm hmid, hgt]
              have h4 : B₀ i i.rev = v := by simp [B₀, hmid, not_lt.mpr hgt.le]
              simp only [Fin.rev_rev]
              rw [h1, h2, h3, h4]
              simp only [hij, ↓reduceIte, mul_one, map_neg, map_mul, σ,
                frobeniusConj_frobeniusConj]; ring
            · have h2 : B₀ i.rev j = 0 := by
                simp only [B₀, Matrix.of_apply]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjrev),
                  ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h.symm) hij)]
              have h4 : B₀ i j = 0 := by
                simp only [B₀, Matrix.of_apply]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hjrev)]
              simp [hij, h2, h4]
      · intro k _ ⟨hki, hkirev⟩; exact hsupport k hki hkirev
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro hirev; exact absurd (Finset.mem_univ i.rev) hirev
  have hdet : IsUnit B₀.det := by
    refine isUnit_iff_exists_inv.mpr
      ⟨((B₀.map σ)ᵀ * skewDiagMatrix n (GaloisField p (f * 2))).det, ?_⟩
    have hd : ((B₀.map σ)ᵀ * skewDiagMatrix n (GaloisField p (f * 2))).det * B₀.det = 1 := by
      rw [← Matrix.det_mul, hB₀, Matrix.det_one]
    exact mul_comm B₀.det _ ▸ hd
  exact ⟨Matrix.GeneralLinearGroup.mk'' B₀ hdet, hB₀⟩

/-- **Group isomorphism $\Gamma_n(Q_n, \mathbb{F}_{q^2}) \simeq* \mathrm{U}_n(\mathbb{F}_q)$**:
conjugation $A \mapsto B^{-1} A B$ by any $B \in \mathrm{GL}_n(\mathbb{F}_{q^2})$ with
$\overline{B}^T Q_n B = I_n$ induces a group isomorphism from `antiDiagUnitaryGroup n p f` onto
`unitarySubgroup (GL (Fin n) (GaloisField p (f * 2)))`. -/
theorem nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup (n p f : ℕ) [Fact p.Prime]
    (hf : f ≠ 0) :
    Nonempty (antiDiagUnitaryGroup n p f ≃*
      unitarySubgroup (GL (Fin n) (GaloisField p (f * 2)))) := by
  let K : Type := GaloisField p (f * 2)
  let σ := frobeniusConj p f
  let Q := skewDiagMatrix n K
  obtain ⟨B, hB⟩ := exists_gl_conj_skewDiag_eq_one n p f hf
  have hQ : ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * (B⁻¹ : GL (Fin n) K).1 = Q := by
    have hBinv : ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * (B.1.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
    calc ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * (B⁻¹ : GL (Fin n) K).1
        = ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * (1 * (B⁻¹ : GL (Fin n) K).1) := by rw [Matrix.one_mul]
      _ = ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ *
            (((B.1.map σ)ᵀ * Q * B.1) * (B⁻¹ : GL (Fin n) K).1) := by rw [hB]
      _ = (((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * (B.1.map σ)ᵀ) * Q *
            (B.1 * (B⁻¹ : GL (Fin n) K).1) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hBinv, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  refine ⟨
    { toFun := fun A ↦ ⟨B⁻¹ * A.1 * B, by
        have hA : (A.1.1.map σ)ᵀ * Q * A.1.1 = Q := (mem_antiDiagUnitaryGroup_iff A.1).mp A.2
        rw [mem_unitarySubgroup_galoisField_iff]
        simp only [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        have s1 : ((B⁻¹ : GL (Fin n) K).1.map σ)ᵀ * ((B⁻¹ : GL (Fin n) K).1 * (A.1.1 * B.1)) =
            Q * (A.1.1 * B.1) := by rw [← Matrix.mul_assoc _ (B⁻¹ : GL (Fin n) K).1, hQ]
        rw [s1, ← Matrix.mul_assoc (A.1.1.map σ)ᵀ Q,
          ← Matrix.mul_assoc ((A.1.1.map σ)ᵀ * Q) A.1.1, hA]
        simpa [Matrix.mul_assoc] using hB⟩
      invFun := fun U ↦ ⟨B * U.1 * B⁻¹, by
        have hU : (U.1.1.map σ)ᵀ * U.1.1 = 1 :=
          (mem_unitarySubgroup_galoisField_iff p f U.1).mp U.2
        rw [mem_antiDiagUnitaryGroup_iff]
        simp only [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        have s1 : (B.1.map σ)ᵀ * (Q * (B.1 * (U.1.1 * (B⁻¹ : GL (Fin n) K).1))) =
            U.1.1 * (B⁻¹ : GL (Fin n) K).1 := by
          rw [← Matrix.mul_assoc (B.1.map σ)ᵀ Q,
            ← Matrix.mul_assoc ((B.1.map σ)ᵀ * Q) B.1, hB, Matrix.one_mul]
        rw [s1, ← Matrix.mul_assoc (U.1.1.map σ)ᵀ, hU, Matrix.one_mul]
        exact hQ⟩
      left_inv := fun A ↦ Subtype.ext (by group)
      right_inv := fun U ↦ Subtype.ext (by group)
      map_mul' := fun A₁ A₂ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }⟩

/-- Vectors in $(\mathbb{F}_{q^2})^m$ of Hermitian norm $c$. -/
private abbrev HermitianSphere (m p f : ℕ) [Fact p.Prime] (c : GaloisField p (f * 2)) :=
  {v : Fin m → GaloisField p (f * 2) // ∑ i : Fin m, v i * frobeniusConj p f (v i) = c}

private theorem single_zero_norm_eq_one (k p f : ℕ) [Fact p.Prime] :
    ∑ i : Fin (k + 1),
      (Pi.single 0 1 : Fin (k + 1) → GaloisField p (f * 2)) i *
        frobeniusConj p f ((Pi.single 0 1 : Fin (k + 1) → GaloisField p (f * 2)) i) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Exact cardinality of the Hermitian norm fiber
$\{v \in (\mathbb{F}_{q^2})^m \mid \sum_i v_i^{q+1} = c\}$
for $m \ge 1$ and $c \in \mathbb{F}_q$. -/
private theorem natCard_hermitianSphere (m p f : ℕ) [Fact p.Prime]
    [DecidableEq (GaloisField p (f * 2))] (hf : f ≠ 0) (hm : 1 ≤ m)
    {c : GaloisField p (f * 2)} (hc : frobeniusConj p f c = c) :
    Nat.card (HermitianSphere m p f c) =
      (p ^ f) ^ (m - 1) *
        if c = 0 then
          if m % 2 = 0 then (p ^ f) ^ m + (p ^ f - 1) else (p ^ f) ^ m - (p ^ f - 1)
        else
          if m % 2 = 0 then (p ^ f) ^ m - 1 else (p ^ f) ^ m + 1 := by
  classical
  let K : Type := GaloisField p (f * 2)
  let _ := Fintype.ofFinite K
  have hcardK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  set q := p ^ f
  have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  have hq_pos : 0 < q := by omega
  have hnorm_card : ∀ a : K, frobeniusConj p f a = a →
      (Finset.univ.filter fun x : K ↦ x * frobeniusConj p f x = a).card =
        if a = 0 then 1 else q + 1 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      have hset : (Finset.univ.filter fun x : K ↦ x * frobeniusConj p f x = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero,
          Finset.mem_singleton, map_eq_zero_iff _ (frobeniusConj p f).injective, or_self]
      rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
      obtain ⟨u, hu0, hu⟩ := exists_mul_frobeniusConj_eq p f hf ha0 ha
      have hbij : (Finset.univ.filter fun x : K ↦ x * frobeniusConj p f x = a).card =
          (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1).card := by
        refine Finset.card_bij (fun x _ ↦ x * u⁻¹)
          (fun x hx ↦ by
            have hx' : x * frobeniusConj p f x = u * frobeniusConj p f u :=
              (Finset.mem_filter.mp hx).2.trans hu.symm
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [pow_succ', ← frobeniusConj_apply, map_mul, map_inv₀]
            calc x * u⁻¹ * (frobeniusConj p f x * (frobeniusConj p f u)⁻¹)
                = (x * frobeniusConj p f x) * (u * frobeniusConj p f u)⁻¹ := by
                    rw [mul_inv]; ring
              _ = 1 := by rw [hx', mul_inv_cancel₀ (mul_ne_zero hu0
                    ((map_ne_zero_iff _ (frobeniusConj p f).injective).mpr hu0))])
          (fun _ _ _ _ h ↦ mul_right_cancel₀ (inv_ne_zero hu0) h)
          (fun z hz ↦ by
            have hz' : z * frobeniusConj p f z = 1 := by
              rw [frobeniusConj_apply, ← pow_succ']
              exact (Finset.mem_filter.mp hz).2
            refine ⟨z * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hu0]⟩
            rw [map_mul]
            calc z * u * (frobeniusConj p f z * frobeniusConj p f u)
                = (z * frobeniusConj p f z) * (u * frobeniusConj p f u) := by ring
              _ = a := by rw [hz', hu, one_mul])
      rw [hbij]
      have hroots_sub : (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1) ⊆
          (Polynomial.X ^ (q + 1) - Polynomial.C (1 : K)).roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : K))]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact (Finset.mem_filter.mp hz).2
      have hle : (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1).card ≤ q + 1 :=
        (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_C (1 : K))))
      have hdvd : q + 1 ∣ Fintype.card Kˣ := by
        rw [Fintype.card_units, hcardK]
        refine ⟨q - 1, ?_⟩
        zify [hq.le, show 1 ≤ q ^ 2 by nlinarith]
        ring
      have hge : q + 1 ≤ (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1).card := by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
        have hord : orderOf g = Fintype.card Kˣ := by
          rw [← Nat.card_eq_fintype_card]
          exact orderOf_eq_card_of_forall_mem_zpowers hg
        rcases hdvd with ⟨d, hd⟩
        have hgd : (g ^ d) ^ (q + 1) = 1 := by
          calc (g ^ d) ^ (q + 1) = g ^ (d * (q + 1)) := (pow_mul g d (q + 1)).symm
            _ = g ^ ((q + 1) * d) := congrArg (g ^ ·) (mul_comm d (q + 1))
            _ = g ^ Fintype.card Kˣ := congrArg (g ^ ·) hd.symm
            _ = 1 := by rw [← hord, pow_orderOf_eq_one g]
        have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hd
          exact Fintype.card_ne_zero hd
        have hord_gd : orderOf (g ^ d) = q + 1 := by
          rw [orderOf_pow, hord, hd, Nat.gcd_eq_right (dvd_mul_left d (q + 1)),
            Nat.mul_div_cancel (q + 1) hd_pos]
        have hsub_zpow : (Subgroup.zpowers (g ^ d) : Set Kˣ).toFinset ⊆
            Finset.univ.filter fun z : Kˣ ↦ z ^ (q + 1) = 1 := by
          intro z hz
          rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hz
          rcases hz with ⟨k, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          calc ((g ^ d) ^ k) ^ (q + 1)
              = ((g ^ d) ^ k) ^ ((q + 1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
            _ = (g ^ d) ^ (k * ((q + 1 : ℕ) : ℤ)) := (zpow_mul (g ^ d) k (q + 1 : ℕ)).symm
            _ = (g ^ d) ^ (((q + 1 : ℕ) : ℤ) * k) :=
                  congrArg ((g ^ d) ^ ·) (mul_comm k ((q + 1 : ℕ) : ℤ))
            _ = ((g ^ d) ^ ((q + 1 : ℕ) : ℤ)) ^ k := zpow_mul (g ^ d) (q + 1 : ℕ) k
            _ = ((g ^ d) ^ (q + 1)) ^ k := by rw [zpow_natCast]
            _ = 1 := by rw [hgd, one_zpow]
        have h1 : (Finset.univ.filter fun z : Kˣ ↦ z ^ (q + 1) = 1).card ≤
            (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1).card :=
          Finset.card_le_card_of_injOn Units.val
            (fun z hz ↦ by
              rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
              have hz2 : z ^ (q + 1) = 1 := hz.2
              exact ⟨Finset.mem_univ _, congrArg Units.val hz2⟩)
            (fun _ _ _ _ h ↦ Units.ext h)
        calc q + 1 = orderOf (g ^ d) := hord_gd.symm
          _ = Fintype.card (Subgroup.zpowers (g ^ d)) := Fintype.card_zpowers.symm
          _ = (Subgroup.zpowers (g ^ d) : Set Kˣ).toFinset.card := (Set.toFinset_card _).symm
          _ ≤ (Finset.univ.filter fun z : Kˣ ↦ z ^ (q + 1) = 1).card :=
                Finset.card_le_card hsub_zpow
          _ ≤ (Finset.univ.filter fun z : K ↦ z ^ (q + 1) = 1).card := h1
      exact le_antisymm hle hge
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
      have hequiv : HermitianSphere 1 p f c ≃ {x : K // x * frobeniusConj p f x = c} :=
        { toFun := fun v ↦ ⟨v.1 0, by simpa using v.2⟩
          invFun := fun x ↦ ⟨fun _ ↦ x.1, by simpa using x.2⟩
          left_inv := fun v ↦ by ext i; fin_cases i; rfl
          right_inv := fun x ↦ by ext; rfl }
      rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype, hnorm_card c hc]
      simp only [q] at hq
      simp only [q, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.one_mod, one_ne_zero, ↓reduceIte]
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]; exact (Nat.sub_sub_self hq.le).symm
      · simp [hc0]
  | succ k hk ih =>
      simp only [q] at ih ⊢
      have hequiv : HermitianSphere (k + 1) p f c ≃
          Σ x : K, HermitianSphere k p f (c - x * frobeniusConj p f x) :=
        { toFun := fun v ↦ ⟨v.1 0, ⟨Fin.tail v.1, by
            have h := v.2; rw [Fin.sum_univ_succ] at h; exact eq_sub_of_add_eq' h⟩⟩
          invFun := fun p ↦ ⟨Fin.cons p.1 p.2.1, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact add_eq_of_eq_sub' p.2.2⟩
          left_inv := fun v ↦ by ext i; exact Fin.cons_self_tail v.1 ▸ rfl
          right_inv := fun ⟨x, w⟩ ↦ by ext <;> simp }
      rw [Nat.card_congr hequiv, Nat.card_sigma]
      have hfix_norm : ∀ x : K, frobeniusConj p f (c - x * frobeniusConj p f x) =
          c - x * frobeniusConj p f x := fun x ↦ by
        simp only [map_sub, map_mul, frobeniusConj_frobeniusConj, hc]
        ring
      have h0_val : Nat.card (HermitianSphere k p f 0) =
          q ^ (k - 1) * if k % 2 = 0 then q ^ k + (q - 1) else q ^ k - (q - 1) := by
        rw [ih (map_zero (frobeniusConj p f)), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have h1_val : Nat.card (HermitianSphere k p f 1) =
          q ^ (k - 1) * if k % 2 = 0 then q ^ k - 1 else q ^ k + 1 := by
        rw [ih (map_one (frobeniusConj p f)), ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
      have hsplit : ∑ x : K, Nat.card (HermitianSphere k p f (c - x * frobeniusConj p f x)) =
          (Finset.univ.filter fun x : K ↦ x * frobeniusConj p f x = c).card *
            Nat.card (HermitianSphere k p f 0) +
          (Finset.univ.filter fun x : K ↦ ¬(x * frobeniusConj p f x = c)).card *
            Nat.card (HermitianSphere k p f 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : K ↦ x * frobeniusConj p f x = c)]
        congr 1
        · rw [Finset.sum_eq_card_nsmul (fun x hx ↦ by
              rw [(Finset.mem_filter.mp hx).2, sub_self]), smul_eq_mul]
        · rw [Finset.sum_eq_card_nsmul (fun x hx ↦ by
              have hxc : c - x * frobeniusConj p f x ≠ 0 :=
                sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hx).2)
              rw [ih (hfix_norm x), ite_eq_right_iff.mpr (fun h ↦ absurd h hxc), ← h1_val]),
            smul_eq_mul]
      have hcompl := Finset.card_filter_add_card_filter_not
        (fun x : K ↦ x * frobeniusConj p f x = c) (s := Finset.univ)
      rw [Finset.card_univ, hcardK, hnorm_card c hc] at hcompl
      have hnot_card : (Finset.univ.filter fun x : K ↦ ¬(x * frobeniusConj p f x = c)).card =
          q ^ 2 - (if c = 0 then 1 else q + 1) := by omega
      rw [hsplit, hnorm_card c hc, hnot_card, h0_val, h1_val]
      have heven : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
      have hqk_ge : q - 1 ≤ q ^ k := by
        have h1 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq_pos hk
        rw [pow_one] at h1; omega
      have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
      have hq_le_qsq : q + 1 ≤ q ^ 2 := by nlinarith
      have hpow1 : (p ^ f : ℤ) ^ (k - 1) * (p ^ f : ℤ) = (p ^ f : ℤ) ^ k := by
        norm_cast; rw [← pow_succ, Nat.sub_add_cancel hk]
      have hpow2 : (p ^ f : ℤ) ^ 2 * (p ^ f : ℤ) ^ k = (p ^ f : ℤ) * (p ^ f : ℤ) ^ (k + 1) := by
        rw [pow_succ', pow_one, mul_assoc, ← pow_succ']
      have hnot_even : ¬ (k + 1) % 2 = 0 ↔ k % 2 = 0 := by omega
      have hqk1_ge : q - 1 ≤ q ^ (k + 1) := le_trans hqk_ge (Nat.pow_le_pow_right hq_pos (by omega))
      have hqk1_pos : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq_pos
      simp only [q] at hq hqk_ge hqk_pos hq_le_qsq hqk1_ge hqk1_pos ⊢
      by_cases hc0 : c = 0 <;> by_cases hk_even : k % 2 = 0
      · simp only [hc0, ↓reduceIte, hk_even, hnot_even.mpr hk_even, Nat.add_sub_cancel]
        zify [hq.le, hqk_ge, hqk_pos, hqk1_ge, show 1 ≤ (p ^ f) ^ 2 by nlinarith]
        calc (1 : ℤ) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k + ((p ^ f : ℤ) - 1))) +
              ((p ^ f : ℤ) ^ 2 - 1) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k - 1))
            = (p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ 2 * (p ^ f : ℤ) ^ k -
                (p ^ f : ℤ) * ((p ^ f : ℤ) - 1)) := by ring
          _ = (p ^ f : ℤ) ^ k * ((p ^ f : ℤ) ^ (k + 1) - ((p ^ f : ℤ) - 1)) := by
              rw [hpow2]; linear_combination ((p ^ f : ℤ) ^ (k + 1) - ((p ^ f : ℤ) - 1)) * hpow1
      · simp only [hc0, ↓reduceIte, hk_even, heven.mpr hk_even, Nat.add_sub_cancel]
        zify [hq.le, hqk_ge, hqk_pos, show 1 ≤ (p ^ f) ^ 2 by nlinarith]
        calc (1 : ℤ) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k - ((p ^ f : ℤ) - 1))) +
              ((p ^ f : ℤ) ^ 2 - 1) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k + 1))
            = (p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ 2 * (p ^ f : ℤ) ^ k +
                (p ^ f : ℤ) * ((p ^ f : ℤ) - 1)) := by ring
          _ = (p ^ f : ℤ) ^ k * ((p ^ f : ℤ) ^ (k + 1) + ((p ^ f : ℤ) - 1)) := by
              rw [hpow2]; linear_combination ((p ^ f : ℤ) ^ (k + 1) + ((p ^ f : ℤ) - 1)) * hpow1
      · simp only [hc0, ↓reduceIte, hk_even, hnot_even.mpr hk_even, Nat.add_sub_cancel]
        zify [hq.le, hqk_ge, hqk_pos, hq_le_qsq]
        calc ((p ^ f : ℤ) + 1) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k + ((p ^ f : ℤ) - 1))) +
              ((p ^ f : ℤ) ^ 2 - ((p ^ f : ℤ) + 1)) *
                ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k - 1))
            = (p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ 2 * (p ^ f : ℤ) ^ k + (p ^ f : ℤ)) := by ring
          _ = (p ^ f : ℤ) ^ k * ((p ^ f : ℤ) ^ (k + 1) + 1) := by
              rw [hpow2]; linear_combination ((p ^ f : ℤ) ^ (k + 1) + 1) * hpow1
      · simp only [hc0, ↓reduceIte, hk_even, heven.mpr hk_even, Nat.add_sub_cancel]
        zify [hq.le, hqk_ge, hqk_pos, hq_le_qsq, hqk1_pos]
        calc ((p ^ f : ℤ) + 1) * ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k - ((p ^ f : ℤ) - 1))) +
              ((p ^ f : ℤ) ^ 2 - ((p ^ f : ℤ) + 1)) *
                ((p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ k + 1))
            = (p ^ f : ℤ) ^ (k - 1) * ((p ^ f : ℤ) ^ 2 * (p ^ f : ℤ) ^ k - (p ^ f : ℤ)) := by ring
          _ = (p ^ f : ℤ) ^ k * ((p ^ f : ℤ) ^ (k + 1) - 1) := by
              rw [hpow2]; linear_combination ((p ^ f : ℤ) ^ (k + 1) - 1) * hpow1

/-- Transitivity of `Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2))` on the unit
Hermitian sphere via Gram-Schmidt orthonormalization. -/
private theorem exists_unitary_mulVec_single_zero (n p f : ℕ) [Fact p.Prime] (hf : f ≠ 0)
    (v : HermitianSphere (n + 1) p f 1) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2)),
      U.1 *ᵥ Pi.single 0 1 = v.1 := by
  let K : Type := GaloisField p (f * 2)
  let σ := frobeniusConj p f
  let ip : (Fin (n + 1) → K) → (Fin (n + 1) → K) → K :=
    fun x y ↦ ∑ i : Fin (n + 1), σ (x i) * y i
  have hip_symm : ∀ x y, σ (ip x y) = ip y x := fun x y ↦ by
    simp only [ip, map_sum, map_mul, frobeniusConj_frobeniusConj, mul_comm, σ]
  have hip_self_fix : ∀ x, σ (ip x x) = ip x x := fun x ↦ hip_symm x x
  have hip_smul : ∀ (c : K) (x y : Fin (n + 1) → K), ip x (c • y) = c * ip x y := fun c x y ↦ by
    simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hv_norm : ip v.1 v.1 = 1 := by simpa [ip, mul_comm, σ] using v.2
  have hstep : ∀ k : ℕ, k < n →
      ∀ u : Fin (k + 1) → (Fin (n + 1) → K),
        (∀ a b : Fin (k + 1), ip (u a) (u b) = if a = b then 1 else 0) →
        ∃ w : Fin (n + 1) → K, ip w w = 1 ∧ ∀ a : Fin (k + 1), ip (u a) w = 0 := by
    intro k hk u hu
    let L : (Fin (n + 1) → K) →ₗ[K] (Fin (k + 1) → K) :=
      { toFun := fun w a ↦ ip (u a) w
        map_add' := fun w₁ w₂ ↦ by ext a; simp [ip, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by ext a; exact hip_smul c (u a) w }
    have hker_nontriv : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hle : n + 1 ≤ k + 1 := calc
        n + 1 = Module.finrank K (Fin (n + 1) → K) :=
          ((Module.finrank_pi (R := K)).trans (by simp)).symm
        _ ≤ Module.finrank K (Fin (k + 1) → K) :=
          LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        _ = k + 1 := (Module.finrank_pi (R := K)).trans (by simp)
      omega
    obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
    have hw₀_orth : ∀ a : Fin (k + 1), ip (u a) w₀ = 0 := fun a ↦ congr_fun hw₀_ker a
    have hproj_orth : ∀ e : Fin (n + 1) → K,
        let z := e - ∑ a : Fin (k + 1), ip (u a) e • u a
        ∀ b : Fin (k + 1), ip (u b) z = 0 := by
      intro e z b
      dsimp only [z]
      have hlin : ip (u b) (e - ∑ a : Fin (k + 1), ip (u a) e • u a) =
          ip (u b) e - ∑ a : Fin (k + 1), ip (u a) e * ip (u b) (u a) := by
        simp only [ip, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin, Finset.sum_eq_single b]
      · simp [hu b b]
      · intro a _ hab; simp [hu b a, Ne.symm hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hex_noniso : ∃ y : Fin (n + 1) → K, ip y y ≠ 0 ∧ ∀ a : Fin (k + 1), ip (u a) y = 0 := by
      by_cases hw₀_iso : ip w₀ w₀ ≠ 0
      · exact ⟨w₀, hw₀_iso, hw₀_orth⟩
      · push Not at hw₀_iso
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw₀_ne
        let e : Fin (n + 1) → K := Pi.single i₀ 1
        let z : Fin (n + 1) → K := e - ∑ a : Fin (k + 1), ip (u a) e • u a
        have hz_orth : ∀ a, ip (u a) z = 0 := hproj_orth e
        have hw₀z : ip w₀ z ≠ 0 := by
          have hlin : ip w₀ z = ip w₀ e - ∑ a : Fin (k + 1), ip (u a) e * ip w₀ (u a) := by
            simp only [z, ip, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
              Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          have horth' : ∀ a, ip w₀ (u a) = 0 := fun a ↦ by
            rw [← hip_symm, hw₀_orth a, map_zero]
          have hw₀e : ip w₀ e = σ (w₀ i₀) := by simp [ip, e, Pi.single_apply]
          rw [hlin, hw₀e]
          simp only [horth', mul_zero, Finset.sum_const_zero, sub_zero, ne_eq, map_eq_zero]
          exact hi₀
        by_cases hz_iso : ip z z ≠ 0
        · exact ⟨z, hz_iso, hz_orth⟩
        · push Not at hz_iso
          let z' : Fin (n + 1) → K := (ip w₀ z)⁻¹ • z
          have hz'_orth : ∀ a, ip (u a) z' = 0 := fun a ↦ by
            rw [hip_smul, hz_orth a, mul_zero]
          have hw₀z' : ip w₀ z' = 1 := by rw [hip_smul, inv_mul_cancel₀ hw₀z]
          have hz'w₀ : ip z' w₀ = 1 := by rw [← hip_symm, hw₀z', map_one]
          have hz'_iso : ip z' z' = 0 := by
            rw [hip_smul, ← hip_symm z z', hip_smul, hz_iso, mul_zero, map_zero, mul_zero]
          have hip_comb : ∀ α : K, ip (α • w₀ + z') (α • w₀ + z') = σ α + α := by
            intro α
            calc ip (α • w₀ + z') (α • w₀ + z')
                = σ α * α * ip w₀ w₀ + σ α * ip w₀ z' + α * ip z' w₀ + ip z' z' := by
                    simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
                      Finset.mul_sum]
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = σ α + α := by rw [hw₀_iso, hw₀z', hz'w₀, hz'_iso]; ring
          have horth_comb : ∀ α : K, ∀ a : Fin (k + 1), ip (u a) (α • w₀ + z') = 0 := by
            intro α a
            have hlin : ip (u a) (α • w₀ + z') = α * ip (u a) w₀ + ip (u a) z' := by
              simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hlin, hw₀_orth a, hz'_orth a, mul_zero, add_zero]
          by_cases hp2 : (2 : K) = 0
          · have hcard : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
              (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
            obtain ⟨α, hα⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hcard (one_pow (p ^ f))
            have hα' : σ α + α = 1 := by rwa [← frobeniusConj_apply] at hα
            exact ⟨α • w₀ + z', by rw [hip_comb α, hα']; exact one_ne_zero, horth_comb α⟩
          · exact ⟨(1 : K) • w₀ + z',
              by rw [hip_comb 1, map_one, one_add_one_eq_two]; exact hp2, horth_comb 1⟩
    rcases hex_noniso with ⟨y, hy_ne, hy_orth⟩
    obtain ⟨μ, hμ0, hμ⟩ := exists_mul_frobeniusConj_eq p f hf hy_ne (hip_self_fix y)
    refine ⟨μ⁻¹ • y, ?_, fun a ↦ by rw [hip_smul, hy_orth a, mul_zero]⟩
    calc ip (μ⁻¹ • y) (μ⁻¹ • y) = μ⁻¹ * ip (μ⁻¹ • y) y := hip_smul _ _ _
      _ = μ⁻¹ * σ (ip y (μ⁻¹ • y)) := by rw [hip_symm]
      _ = μ⁻¹ * σ (μ⁻¹ * ip y y) := by rw [hip_smul]
      _ = (μ * σ μ)⁻¹ * ip y y := by rw [map_mul, map_inv₀, hip_self_fix, mul_inv]; ring
      _ = 1 := by rw [hμ, inv_mul_cancel₀ hy_ne]
  have hbuild : ∀ k : ℕ, k ≤ n →
      ∃ u : Fin (k + 1) → (Fin (n + 1) → K),
        u 0 = v.1 ∧ ∀ a b : Fin (k + 1), ip (u a) (u b) = if a = b then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨fun _ ↦ v.1, rfl, fun a b ↦ ?_⟩
        fin_cases a; fin_cases b; simpa using hv_norm
    | succ k ih =>
        intro hk
        obtain ⟨u, hu0, hu⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨w, hw1, hworth⟩ := hstep k hk u hu
        refine ⟨Fin.snoc u w, by simp [Fin.snoc, hu0], fun a b ↦ ?_⟩
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [hw1]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last b').symm, ↓reduceIte]
          rw [← hip_symm, hworth b', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last a', ↓reduceIte]
          exact hworth a'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]; exact hu a' b'
  obtain ⟨u, hu0, hu⟩ := hbuild n (le_refl n)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j ↦ u j i
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin (n + 1)) K := by
    rw [mem_unitaryGroup_galoisField_iff]
    ext a b
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact hu a b
  refine ⟨⟨U, hU_mem⟩, ?_⟩
  ext i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congr_fun hu0 i

/-- Left action of `Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2))` on the unit
Hermitian sphere `HermitianSphere (n + 1) p f 1`. -/
private noncomputable instance instMulActionUnitaryHermitianSphere (n p f : ℕ) [Fact p.Prime] :
    MulAction (Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2)))
      (HermitianSphere (n + 1) p f 1) where
  smul U v := ⟨U.1 *ᵥ v.1, by
    have hU := (mem_unitaryGroup_galoisField_iff p f U.1).mp U.2
    have hsum : ∑ i : Fin (n + 1), (U.1 *ᵥ v.1) i * frobeniusConj p f ((U.1 *ᵥ v.1) i) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          frobeniusConj p f (v.1 a) * ((U.1.map (frobeniusConj p f))ᵀ * U.1) a b * v.1 b := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hU]
    have hdiag : ∀ a : Fin (n + 1),
        ∑ b : Fin (n + 1), frobeniusConj p f (v.1 a) * (1 : Matrix _ _ _) a b * v.1 b =
          v.1 a * frobeniusConj p f (v.1 a) := fun a ↦ by
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag]
    exact v.2⟩
  one_smul v := Subtype.ext (one_mulVec v.1)
  mul_smul U₁ U₂ v := Subtype.ext (mulVec_mulVec v.1 U₁.1 U₂.1).symm

private theorem stabilizer_single_zero_col0 {n p f : ℕ} [Fact p.Prime]
    (U : MulAction.stabilizer (Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2)))
      (⟨Pi.single 0 1, single_zero_norm_eq_one n p f⟩ : HermitianSphere (n + 1) p f 1))
    (i : Fin (n + 1)) : U.1.1 i 0 = if i = 0 then 1 else 0 := by
  have h : (U.1.1 *ᵥ (Pi.single 0 1 : Fin (n + 1) → GaloisField p (f * 2))) i =
      (Pi.single 0 1 : Fin (n + 1) → GaloisField p (f * 2)) i :=
    congr_fun (congr_arg Subtype.val U.2) i
  simpa [mulVec, Pi.single_apply] using h

private theorem stabilizer_single_zero_row0 {n p f : ℕ} [Fact p.Prime]
    (U : MulAction.stabilizer (Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2)))
      (⟨Pi.single 0 1, single_zero_norm_eq_one n p f⟩ : HermitianSphere (n + 1) p f 1))
    (j : Fin n) : U.1.1 0 j.succ = 0 := by
  have hU := (mem_unitaryGroup_galoisField_iff p f U.1.1).mp U.1.2
  have h0j := congr_fun (congr_fun hU 0) j.succ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Fin.sum_univ_succ, stabilizer_single_zero_col0 U, ↓reduceIte, Fin.succ_ne_zero,
    map_one, map_zero, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.one_apply, (Fin.succ_ne_zero j).symm] at h0j
  exact h0j

/-- Stabilizer isomorphism for the first standard basis vector in
`Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2))`. -/
private noncomputable def unitaryStabilizerMulEquiv (n p f : ℕ) [Fact p.Prime] :
    MulAction.stabilizer (Matrix.unitaryGroup (Fin (n + 1)) (GaloisField p (f * 2)))
      (⟨Pi.single 0 1, single_zero_norm_eq_one n p f⟩ : HermitianSphere (n + 1) p f 1) ≃*
      Matrix.unitaryGroup (Fin n) (GaloisField p (f * 2)) where
  toFun U := ⟨U.1.1.submatrix Fin.succ Fin.succ, by
    have hU := (mem_unitaryGroup_galoisField_iff p f U.1.1).mp U.1.2
    rw [mem_unitaryGroup_galoisField_iff]
    ext a b
    have hab := congr_fun (congr_fun hU a.succ) b.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_succ, stabilizer_single_zero_row0 U, map_zero,
      zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at hab
    simpa [Matrix.mul_apply, Matrix.one_apply] using hab⟩
  invFun V :=
    ⟨⟨Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ V.1 i' j') j) i, by
      have hV := (mem_unitaryGroup_galoisField_iff p f V.1).mp V.2
      have hpf : p ^ f ≠ 0 := pow_ne_zero f (Fact.out : p.Prime).ne_zero
      rw [mem_unitaryGroup_galoisField_iff]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, zero_pow hpf, (Fin.succ_ne_zero j').symm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, zero_pow hpf, Fin.succ_ne_zero i']
      · have hab := congr_fun (congr_fun hV i') j'
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using hab⟩, by
      refine Subtype.ext (funext fun i ↦ ?_)
      dsimp [HSMul.hSMul, SMul.smul]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [mulVec, dotProduct, Pi.single_apply]⟩
  left_inv U := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa using (stabilizer_single_zero_col0 U 0).symm
    · simpa using (stabilizer_single_zero_row0 U j').symm
    · simpa using (stabilizer_single_zero_col0 U i'.succ).symm
    · simp
  right_inv V := by ext a b; simp
  map_mul' U₁ U₂ := by
    ext a b
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ,
      stabilizer_single_zero_col0 U₁ a.succ]
/-- **Exact order of the finite unitary group $\mathrm{U}_n(\mathbb{F}_q)$** ($q = p^f$, $f \ne 0$):
$$|\mathrm{U}_n(\mathbb{F}_q)| = q^{n(n-1)/2} \prod_{i=1}^n (q^i - (-1)^i).$$ -/
theorem natCard_unitaryGroup (n p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    Nat.card (Matrix.unitaryGroup (Fin n) (GaloisField p (f * 2))) =
      (p ^ f) ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 n, (if i % 2 = 0 then (p ^ f) ^ i - 1 else (p ^ f) ^ i + 1) := by
  induction n with
  | zero =>
      have huniq : Unique (Matrix.unitaryGroup (Fin 0) (GaloisField p (f * 2))) :=
        { default := 1, uniq := fun U ↦ by ext i; exact Fin.elim0 i }
      simp
  | succ k ih =>
      let G := Matrix.unitaryGroup (Fin (k + 1)) (GaloisField p (f * 2))
      let S := HermitianSphere (k + 1) p f 1
      have hpre : MulAction.IsPretransitive G S :=
        ⟨fun v₁ v₂ ↦ by
          obtain ⟨U₁, hU₁⟩ := exists_unitary_mulVec_single_zero k p f hf v₁
          obtain ⟨U₂, hU₂⟩ := exists_unitary_mulVec_single_zero k p f hf v₂
          refine ⟨U₂ * U₁⁻¹, ?_⟩
          have h1 : (U₁⁻¹).1 *ᵥ v₁.1 = Pi.single 0 1 := by
            rw [← hU₁, mulVec_mulVec]
            have hmul : (U₁⁻¹).1 * U₁.1 = 1 := congr_arg Subtype.val (inv_mul_cancel U₁)
            rw [hmul, one_mulVec]
          exact Subtype.ext (by
            change (U₂.1 * (U₁⁻¹).1) *ᵥ v₁.1 = v₂.1
            rw [← mulVec_mulVec, h1, hU₂])⟩
      let e₀ : S := ⟨Pi.single 0 1, single_zero_norm_eq_one k p f⟩
      have horb : MulAction.orbit G e₀ = Set.univ := MulAction.orbit_eq_univ G e₀
      have hcard_S : Nat.card S = (p ^ f) ^ k *
          (if (k + 1) % 2 = 0 then (p ^ f) ^ (k + 1) - 1 else (p ^ f) ^ (k + 1) + 1) := by
        classical
        rw [natCard_hermitianSphere (k + 1) p f hf (by omega) (map_one (frobeniusConj p f)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), Nat.add_sub_cancel]
      have hstab : Nat.card (MulAction.stabilizer G e₀) =
          Nat.card (Matrix.unitaryGroup (Fin k) (GaloisField p (f * 2))) :=
        Nat.card_congr (unitaryStabilizerMulEquiv k p f).toEquiv
      have hcard_G : Nat.card G = Nat.card S *
          Nat.card (Matrix.unitaryGroup (Fin k) (GaloisField p (f * 2))) := by
        have h2 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G e₀)
        rw [horb, Nat.card_coe_set_eq, Set.ncard_univ] at h2
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G e₀),
          ← h2, hstab]
      rw [hcard_G, hcard_S, ih]
      have hexp : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
        rcases k with _ | k
        · simp
        · have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * 2 + (k + 1) * k := by ring
          rw [Nat.add_sub_cancel, h2]; omega
      rw [Finset.prod_Icc_succ_top (by omega), Nat.add_sub_cancel, ← hexp, pow_add]; ring

/-- **Exact order of the anti-diagonal unitary group $\Gamma_n(Q_n, \mathbb{F}_{q^2})$**
($q = p^f$, $f \ne 0$): $|\Gamma_n(Q_n, \mathbb{F}_{q^2})| = |\mathrm{U}_n(\mathbb{F}_q)|$. -/
theorem natCard_antiDiagUnitaryGroup (n p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    Nat.card (antiDiagUnitaryGroup n p f) =
      (p ^ f) ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 n, (if i % 2 = 0 then (p ^ f) ^ i - 1 else (p ^ f) ^ i + 1) := by
  obtain ⟨e⟩ := nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup n p f hf
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (unitarySubgroupUnitsEquiv
    (M := Matrix (Fin n) (Fin n) (GaloisField p (f * 2)))).toEquiv, natCard_unitaryGroup n p f hf]

end AntiDiagUnitaryAndOrder
end Papers.arxiv_2412_02195
