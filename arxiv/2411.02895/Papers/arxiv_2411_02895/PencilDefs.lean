module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Pencils, Normal Rank, Regularity, and Regularized Formulations

Defines linear matrix pencils $A - \lambda B$, their characteristic determinant polynomials
$\det(A - X B) \in \mathbb{K}[X]$, pencil regularity, normal rank
$\mathrm{nrank}(A - \lambda B) = \max_{\alpha,\beta} \mathrm{rank}(\alpha A - \beta B)$,
finite regular eigenvalues, infinite eigenvalues, algebraic multiplicity at infinity,
eigenvector predicates, the augmented (`AGEP`) and projected (`PGEP`) regularized pencils,
and the shift-and-invert matrix $(A - \sigma B)^{-1} B$, together with full API lemmas.

## Main declarations

* `evalPencil`, `evalPencil_def`, `evalPencil_apply`: matrix pencil evaluation $A - \lambda B$.
* `pencilPolyMat`, `pencilDetPoly`, `IsRegularPencil`: polynomial matrix $A - X B$, characteristic
  determinant polynomial $\det(A - X B)$, and pencil regularity ($\det(A - X B) \not\equiv 0$),
  with infinite-field characterizations `isRegularPencil_iff_exists_det_ne_zero` and
  `isRegularPencil_iff_exists_isUnit`.
* `normalRank`, `normalRank_eq_sSup_evalPencil`, `isRegularPencil_iff_normalRank_eq`:
  normal rank and affine rank maximization over infinite fields.
* `IsFiniteRegularEigenvalue`, `IsInfiniteEigenvalue`, `infAlgMult`,
  `infAlgMult_eq_card_sub_natDegree`: finite regular eigenvalues, infinite eigenvalues, and
  algebraic multiplicity at infinity.
* `IsRightEigenvector`, `IsLeftEigenvector`, `isLeftEigenvector_iff_vecMul`: right and left
  pencil eigenvectors.
* `augmentedA`, `augmentedB`, `projectedA`, `projectedB`, `shiftAndInvert`: augmented (`AGEP`),
  projected (`PGEP`), and shift-and-invert operators.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18):
  - Section 1 (`\label{eq:GEP}`, lines 148--155): `evalPencil`, `IsRegularPencil`, `normalRank`,
    `IsFiniteRegularEigenvalue`, `IsInfiniteEigenvalue`, `normalRank_eq_sSup_evalPencil`.
  - Section 2 (`\label{eq:AGEP}`, lines 244--306): `IsRightEigenvector`,
    `IsLeftEigenvector`, `augmentedA`, `augmentedB`, `projectedA`, `projectedB`, `infAlgMult`.
  - Section 3 (line 643): `shiftAndInvert`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix Polynomial

section PencilEval

variable {m n 𝕜 : Type*} [Ring 𝕜]

/-- Evaluates the linear matrix pencil $A - \lambda B$ at scalar $\lambda \in \mathbb{K}$. -/
def evalPencil (A B : Matrix m n 𝕜) (lam : 𝕜) : Matrix m n 𝕜 :=
  A - lam • B

/-- Definitional expansion of `evalPencil`. -/
theorem evalPencil_def (A B : Matrix m n 𝕜) (lam : 𝕜) :
    evalPencil A B lam = A - lam • B :=
  rfl

/-- Entrywise evaluation of `evalPencil`. -/
@[simp]
theorem evalPencil_apply (A B : Matrix m n 𝕜) (lam : 𝕜) (i : m) (j : n) :
    evalPencil A B lam i j = A i j - lam * B i j := by
  simp [evalPencil]

/-- Evaluating a pencil at `0` recovers `A`. -/
@[simp]
theorem evalPencil_zero (A B : Matrix m n 𝕜) : evalPencil A B 0 = A := by
  simp [evalPencil]

/-- Reindexing rows and columns commutes with `evalPencil`. -/
theorem reindex_evalPencil {m' n' : Type*} (A B : Matrix m n 𝕜) (lam : 𝕜)
    (em : m ≃ m') (en : n ≃ n') :
    (evalPencil A B lam).reindex em en = evalPencil (A.reindex em en) (B.reindex em en) lam := by
  ext i j
  simp [evalPencil]

end PencilEval

section PencilEvalComm

variable {m n 𝕜 : Type*} [CommRing 𝕜]

/-- Conjugate transposition of a linear matrix pencil over a commutative star ring. -/
theorem evalPencil_conjTranspose [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) :
    (evalPencil A B lam)ᴴ = evalPencil Aᴴ Bᴴ (star lam) := by
  ext i j
  simp [evalPencil]

/-- Transposition of a linear matrix pencil over a commutative ring. -/
theorem evalPencil_transpose
    (A B : Matrix m n 𝕜) (lam : 𝕜) :
    (evalPencil A B lam)ᵀ = evalPencil Aᵀ Bᵀ lam := by
  ext i j
  simp [evalPencil]

/-- Left and right matrix multiplication distribute over `evalPencil`. -/
theorem mul_evalPencil_mul {p q : Type*} [Fintype m] [Fintype n]
    (P : Matrix p m 𝕜) (A B : Matrix m n 𝕜) (Q : Matrix n q 𝕜) (lam : 𝕜) :
    P * evalPencil A B lam * Q = evalPencil (P * A * Q) (P * B * Q) lam := by
  simp [evalPencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end PencilEvalComm

section PencilPoly

variable {n 𝕜 : Type*} [CommRing 𝕜]

/-- The polynomial matrix $A - X B \in M_{n \times n}(\mathbb{K}[X])$. -/
noncomputable def pencilPolyMat (A B : Matrix n n 𝕜) : Matrix n n 𝕜[X] :=
  A.map Polynomial.C - (Polynomial.X : 𝕜[X]) • B.map Polynomial.C

/-- Definitional expansion of `pencilPolyMat`. -/
theorem pencilPolyMat_def (A B : Matrix n n 𝕜) :
    pencilPolyMat A B = A.map Polynomial.C - (Polynomial.X : 𝕜[X]) • B.map Polynomial.C :=
  rfl

/-- Entrywise evaluation of `pencilPolyMat`. -/
@[simp]
theorem pencilPolyMat_apply (A B : Matrix n n 𝕜) (i j : n) :
    pencilPolyMat A B i j = Polynomial.C (A i j) - Polynomial.X * Polynomial.C (B i j) := by
  simp [pencilPolyMat]

/-- Specializing `pencilPolyMat A B` at `lam : 𝕜` gives `evalPencil A B lam`. -/
@[simp]
theorem map_eval_pencilPolyMat (A B : Matrix n n 𝕜) (lam : 𝕜) :
    (pencilPolyMat A B).map (Polynomial.eval lam) = evalPencil A B lam := by
  ext i j
  simp [pencilPolyMat, evalPencil]
  ring

/-- Left and right matrix multiplication distribute over `pencilPolyMat`. -/
theorem mul_pencilPolyMat_mul [Fintype n] (P A B Q : Matrix n n 𝕜) :
    P.map Polynomial.C * pencilPolyMat A B * Q.map Polynomial.C =
      pencilPolyMat (P * A * Q) (P * B * Q) := by
  classical
  simp only [pencilPolyMat_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  simp [RingHom.mapMatrix_apply]

/-- `pencilPolyMat` commutes with block matrix formation. -/
theorem pencilPolyMat_fromBlocks {m : Type*} (A₁₁ B₁₁ : Matrix n n 𝕜)
    (A₁₂ B₁₂ : Matrix n m 𝕜) (A₂₁ B₂₁ : Matrix m n 𝕜) (A₂₂ B₂₂ : Matrix m m 𝕜) :
    pencilPolyMat (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) =
      fromBlocks (pencilPolyMat A₁₁ B₁₁)
        (A₁₂.map Polynomial.C - (Polynomial.X : 𝕜[X]) • B₁₂.map Polynomial.C)
        (A₂₁.map Polynomial.C - (Polynomial.X : 𝕜[X]) • B₂₁.map Polynomial.C)
        (pencilPolyMat A₂₂ B₂₂) := by
  ext i j
  cases i <;> cases j <;> simp [pencilPolyMat_apply]

private lemma natDegree_pencilPolyMat_entry_le (A B : Matrix n n 𝕜) (i j : n) :
    (pencilPolyMat A B i j).natDegree ≤ 1 := by
  rw [pencilPolyMat_apply]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])

private lemma natDegree_prod_pencilPolyMat_le (A B : Matrix n n 𝕜) (s : Finset n)
    (σ : Equiv.Perm n) :
    (∏ i ∈ s, pencilPolyMat A B (σ i) i).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ s, (pencilPolyMat A B (σ i) i).natDegree
      ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ ↦ natDegree_pencilPolyMat_entry_le A B (σ i) i
    _ = s.card := by simp

private lemma reflect_prod_pencilPolyMat (A B : Matrix n n 𝕜) (s : Finset n)
    (σ : Equiv.Perm n) :
    (∏ i ∈ s, pencilPolyMat A B (σ i) i).reflect s.card =
      (-1 : 𝕜[X]) ^ s.card * ∏ i ∈ s, pencilPolyMat B A (σ i) i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdeg1 : (pencilPolyMat A B (σ a) a).natDegree ≤ 1 :=
      natDegree_pencilPolyMat_entry_le A B (σ a) a
    have hdegs : (∏ i ∈ s, pencilPolyMat A B (σ i) i).natDegree ≤ s.card :=
      natDegree_prod_pencilPolyMat_le A B s σ
    have href1 : (pencilPolyMat A B (σ a) a).reflect 1 =
        (-1 : 𝕜[X]) * pencilPolyMat B A (σ a) a := by
      have hexp : pencilPolyMat A B (σ a) a =
          Polynomial.C (A (σ a) a) - Polynomial.C (B (σ a) a) * Polynomial.X := by
        rw [pencilPolyMat_apply, mul_comm Polynomial.X]
      have hrhs : pencilPolyMat B A (σ a) a =
          Polynomial.C (B (σ a) a) - Polynomial.C (A (σ a) a) * Polynomial.X := by
        rw [pencilPolyMat_apply, mul_comm Polynomial.X]
      ext k
      rw [Polynomial.coeff_reflect, hexp, hrhs]
      rcases k with _ | _ | k
      · rw [Polynomial.revAt_zero]
        simp
      · rw [Polynomial.revAt_le (by omega)]
        simp
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        simp
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm s.card 1, Polynomial.reflect_mul _ _ hdeg1 hdegs, href1, ih]
    ring

variable [Fintype n] [DecidableEq n]

/-- Characteristic determinant polynomial $\det(A - X B) \in \mathbb{K}[X]$ of a square pencil. -/
noncomputable def pencilDetPoly (A B : Matrix n n 𝕜) : 𝕜[X] :=
  (pencilPolyMat A B).det

/-- Definitional expansion of `pencilDetPoly`. -/
theorem pencilDetPoly_def (A B : Matrix n n 𝕜) :
    pencilDetPoly A B = (pencilPolyMat A B).det :=
  rfl

/-- Evaluating `pencilDetPoly A B` at `lam` gives `det (evalPencil A B lam)`. -/
@[simp]
theorem pencilDetPoly_eval (A B : Matrix n n 𝕜) (lam : 𝕜) :
    (pencilDetPoly A B).eval lam = (evalPencil A B lam).det := by
  rw [pencilDetPoly_def, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom lam) (pencilPolyMat A B)]
  congr 1
  ext i j
  simp [pencilPolyMat_apply, evalPencil_apply]
  ring

/-- Reflecting `pencilDetPoly A B` at degree `|n|` recovers `(-1)^|n| * pencilDetPoly B A`. -/
theorem reflect_pencilDetPoly (A B : Matrix n n 𝕜) :
    (pencilDetPoly A B).reflect (Fintype.card n) =
      (-1 : 𝕜[X]) ^ Fintype.card n * pencilDetPoly B A := by
  rw [pencilDetPoly_def, pencilDetPoly_def, Matrix.det_apply, Matrix.det_apply]
  have hsum_refl : ∀ (s : Finset (Equiv.Perm n)) (f : Equiv.Perm n → 𝕜[X]),
      (∑ x ∈ s, f x).reflect (Fintype.card n) = ∑ x ∈ s, (f x).reflect (Fintype.card n) := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]
  rw [hsum_refl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hzsmul : ∀ (z : ℤ) (p : 𝕜[X]),
      (z • p).reflect (Fintype.card n) = z • p.reflect (Fintype.card n) := by
    intro z p
    ext k
    simp only [zsmul_eq_mul, ← map_intCast (Polynomial.C : 𝕜 →+* 𝕜[X]) z,
      Polynomial.coeff_reflect, Polynomial.coeff_C_mul]
  have heq : (∏ i : n, pencilPolyMat A B (σ i) i).reflect (Fintype.card n) =
      (-1 : 𝕜[X]) ^ Fintype.card n * ∏ i : n, pencilPolyMat B A (σ i) i := by
    rw [← Finset.card_univ]
    exact reflect_prod_pencilPolyMat A B Finset.univ σ
  rw [Units.smul_def, Units.smul_def, hzsmul, heq, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Degree of `pencilDetPoly A B` is at most the matrix dimension `Fintype.card n`. -/
theorem natDegree_pencilDetPoly_le (A B : Matrix n n 𝕜) :
    (pencilDetPoly A B).natDegree ≤ Fintype.card n := by
  rw [pencilDetPoly_def, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun σ _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (((Equiv.Perm.sign σ : ℤ) : 𝕜[X])).natDegree = 0 := Polynomial.natDegree_intCast _
  rw [h1, zero_add, ← Finset.card_univ]
  exact natDegree_prod_pencilPolyMat_le A B Finset.univ σ

/-- Multiplying a pencil on left and right by square matrices scales `pencilDetPoly`. -/
theorem pencilDetPoly_mul_left_right (P A B Q : Matrix n n 𝕜) :
    pencilDetPoly (P * A * Q) (P * B * Q) =
      Polynomial.C (P.det * Q.det) * pencilDetPoly A B := by
  rw [pencilDetPoly_def, ← mul_pencilPolyMat_mul, Matrix.det_mul, Matrix.det_mul,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
    pencilDetPoly_def, map_mul]
  ring

/-- Reindexing a square pencil preserves `pencilDetPoly`. -/
theorem pencilDetPoly_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix n n 𝕜) (e : n ≃ m) :
    pencilDetPoly (A.reindex e e) (B.reindex e e) = pencilDetPoly A B := by
  have hmat : pencilPolyMat (A.reindex e e) (B.reindex e e) = (pencilPolyMat A B).reindex e e := by
    apply Matrix.ext
    intro i j
    simp only [pencilPolyMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [pencilDetPoly_def, hmat, Matrix.det_reindex_self, pencilDetPoly_def]

/-- A square pencil $A - \lambda B$ is regular when $\det(A - X B) \not\equiv 0$ as a
polynomial in $\mathbb{K}[X]$. -/
def IsRegularPencil (A B : Matrix n n 𝕜) : Prop :=
  pencilDetPoly A B ≠ 0

/-- Definitional expansion of `IsRegularPencil`. -/
theorem isRegularPencil_def (A B : Matrix n n 𝕜) :
    IsRegularPencil A B ↔ pencilDetPoly A B ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsRegularPencil`. -/
@[simp]
theorem isRegularPencil_iff (A B : Matrix n n 𝕜) :
    IsRegularPencil A B ↔ pencilDetPoly A B ≠ 0 :=
  Iff.rfl

/-- Reindexing preserves regularity of a square pencil. -/
theorem isRegularPencil_reindex_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix n n 𝕜) (e : n ≃ m) :
    IsRegularPencil (A.reindex e e) (B.reindex e e) ↔ IsRegularPencil A B := by
  rw [isRegularPencil_def, isRegularPencil_def, pencilDetPoly_reindex]

/-- Reversing the pencil preserves regularity over any commutative ring. -/
theorem isRegularPencil_swap_iff (A B : Matrix n n 𝕜) :
    IsRegularPencil B A ↔ IsRegularPencil A B := by
  rw [isRegularPencil_iff, isRegularPencil_iff]
  have hunit : IsUnit ((-1 : 𝕜[X]) ^ Fintype.card n) := (isUnit_one.neg).pow _
  rw [ne_eq, ne_eq, ← hunit.mul_right_eq_zero, ← reflect_pencilDetPoly A B,
    Polynomial.reflect_eq_zero_iff]

end PencilPoly

section RegularityField

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]

private lemma rank_eq_card_iff_det_ne_zero (M : Matrix n n 𝕜) :
    M.rank = Fintype.card n ↔ M.det ≠ 0 := by
  refine ⟨fun h hdet ↦ ?_, fun h ↦ Matrix.rank_of_det_ne_zero h⟩
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective M).mp h
  exact hv (hinj (by simpa using hMv))

/-- Over an infinite field, `IsRegularPencil A B` iff `(evalPencil A B σ).det ≠ 0` at some `σ`. -/
theorem isRegularPencil_iff_exists_det_ne_zero [Infinite 𝕜] (A B : Matrix n n 𝕜) :
    IsRegularPencil A B ↔ ∃ σ : 𝕜, (evalPencil A B σ).det ≠ 0 := by
  rw [isRegularPencil_iff]
  constructor
  · intro hne
    by_contra hzero
    push Not at hzero
    have hroots : ∀ σ : 𝕜, Polynomial.IsRoot (pencilDetPoly A B) σ := fun σ ↦ by
      rw [Polynomial.IsRoot, pencilDetPoly_eval, hzero σ]
    exact hne (Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_univ_iff.mpr ‹Infinite 𝕜›).mono fun σ _ ↦ hroots σ))
  · rintro ⟨σ, hσ⟩ h0
    apply hσ
    rw [← pencilDetPoly_eval, h0, Polynomial.eval_zero]

/-- Over an infinite field, `IsRegularPencil A B` iff `evalPencil A B σ` is a unit at some `σ`. -/
theorem isRegularPencil_iff_exists_isUnit [Infinite 𝕜] (A B : Matrix n n 𝕜) :
    IsRegularPencil A B ↔ ∃ σ : 𝕜, IsUnit (evalPencil A B σ) := by
  rw [isRegularPencil_iff_exists_det_ne_zero]
  refine exists_congr fun σ ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Congruence by invertible square matrices preserves `IsRegularPencil`. -/
theorem isRegularPencil_mul_left_right_iff {P Q A B : Matrix n n 𝕜}
    (hP : IsUnit P) (hQ : IsUnit Q) :
    IsRegularPencil (P * A * Q) (P * B * Q) ↔ IsRegularPencil A B := by
  rw [isRegularPencil_iff, isRegularPencil_iff, pencilDetPoly_mul_left_right]
  have hP0 : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hQ0 : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).mp hQ).ne_zero
  simp [hP0, hQ0]

end RegularityField

section NormalRankAndSpectrum

variable {m n 𝕜 : Type*} [Fintype n] [Field 𝕜]

/-- The normal rank $\mathrm{nrank}(A - \lambda B) = \max_{\alpha,\beta \in \mathbb{K}}
\mathrm{rank}(\alpha A - \beta B)$ of a matrix pencil $A - \lambda B$. -/
noncomputable def normalRank (A B : Matrix m n 𝕜) : ℕ :=
  sSup {r : ℕ | ∃ α β : 𝕜, (α • A - β • B).rank = r}

/-- Definitional expansion of `normalRank`. -/
theorem normalRank_def (A B : Matrix m n 𝕜) :
    normalRank A B = sSup {r : ℕ | ∃ α β : 𝕜, (α • A - β • B).rank = r} :=
  rfl

private lemma normalRank_set_bddAbove (A B : Matrix m n 𝕜) :
    BddAbove {r : ℕ | ∃ α β : 𝕜, (α • A - β • B).rank = r} :=
  ⟨Fintype.card n, by rintro _ ⟨α, β, rfl⟩; exact Matrix.rank_le_card_width _⟩

/-- Every pencil combination $\alpha A - \beta B$ has rank at most `normalRank A B`. -/
theorem rank_sub_le_normalRank (A B : Matrix m n 𝕜) (α β : 𝕜) :
    (α • A - β • B).rank ≤ normalRank A B :=
  le_csSup (normalRank_set_bddAbove A B) ⟨α, β, rfl⟩

/-- Every affine evaluation $A - \lambda B$ has rank at most `normalRank A B`. -/
theorem rank_evalPencil_le_normalRank (A B : Matrix m n 𝕜) (lam : 𝕜) :
    (evalPencil A B lam).rank ≤ normalRank A B := by
  simpa [evalPencil] using rank_sub_le_normalRank A B 1 lam

/-- The rank of `B` is at most `normalRank A B`. -/
theorem rank_snd_le_normalRank (A B : Matrix m n 𝕜) :
    B.rank ≤ normalRank A B := by
  have h := rank_sub_le_normalRank A B 0 (-1)
  simpa [neg_smul, zero_smul, sub_neg_eq_add, zero_add] using h

/-- `normalRank A B` does not exceed the number of columns. -/
theorem normalRank_le_card_cols (A B : Matrix m n 𝕜) :
    normalRank A B ≤ Fintype.card n := by
  refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
  rintro _ ⟨α, β, rfl⟩
  exact Matrix.rank_le_card_width _

/-- `normalRank A B` does not exceed the number of rows. -/
theorem normalRank_le_card_rows [Fintype m] (A B : Matrix m n 𝕜) :
    normalRank A B ≤ Fintype.card m := by
  refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
  rintro _ ⟨α, β, rfl⟩
  exact Matrix.rank_le_card_height _

/-- The normal rank is attained by some scalar pair $(\alpha, \beta)$. -/
theorem exists_pair_rank_eq_normalRank (A B : Matrix m n 𝕜) :
    ∃ α β : 𝕜, (α • A - β • B).rank = normalRank A B := by
  have hmem : normalRank A B ∈ {r : ℕ | ∃ α β : 𝕜, (α • A - β • B).rank = r} :=
    Nat.sSup_mem (s := {r : ℕ | ∃ α β : 𝕜, (α • A - β • B).rank = r})
      ⟨0, ⟨0, 0, by simp⟩⟩ (normalRank_set_bddAbove A B)
  exact hmem

private lemma rank_smul_eq_of_ne_zero {r : 𝕜} (hr : r ≠ 0) (M : Matrix m n 𝕜) :
    (r • M).rank = M.rank := by
  classical
  have hle₁ : (r • M).rank ≤ M.rank := by
    rw [Matrix.rank, Matrix.rank]
    have hsub : LinearMap.range (r • M).mulVecLin ≤ LinearMap.range M.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨r • x, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Submodule.finrank_mono hsub
  have hle₂ : M.rank ≤ (r • M).rank := by
    rw [Matrix.rank, Matrix.rank]
    have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range (r • M).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨r⁻¹ • x, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        smul_eq_mul, Pi.smul_apply]
      calc
        (∑ j : n, r * M i j * (r⁻¹ * x j)) = ∑ j : n, (r * r⁻¹) * (M i j * x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : n, M i j * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_inv_cancel₀ hr, one_mul]
    exact Submodule.finrank_mono hsub
  exact le_antisymm hle₁ hle₂

/-- Over an infinite field, `normalRank A B` equals the supremum of `(evalPencil A B σ).rank`
over affine shifts $\sigma \in \mathbb{K}$. -/
theorem normalRank_eq_sSup_evalPencil [Finite m] [Infinite 𝕜] (A B : Matrix m n 𝕜) :
    normalRank A B = sSup {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r} := by
  have hbdd : BddAbove {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r} :=
    ⟨Fintype.card n, by rintro _ ⟨σ, rfl⟩; exact Matrix.rank_le_card_width _⟩
  refine le_antisymm ?_ (csSup_le ⟨(evalPencil A B 0).rank, ⟨0, rfl⟩⟩ ?_)
  · obtain ⟨α, β, hαβ⟩ := exists_pair_rank_eq_normalRank A B
    rw [← hαβ]
    rcases eq_or_ne (α • A - β • B).rank 0 with hr0 | hrpos
    · rw [hr0]; exact Nat.zero_le _
    · by_cases hα : α = 0
      · subst hα
        simp only [zero_smul, zero_sub] at hαβ hrpos ⊢
        have hneg : -(β • B) = (-β) • B := by ext i j; simp
        have hB : (-(β • B)).rank = B.rank := by
          have hne : -β ≠ 0 := fun hb ↦ hrpos (by simp [hneg, hb])
          rw [hneg, rank_smul_eq_of_ne_zero hne B]
        rw [hB]
        set k := B.rank
        have hk : k ≤ B.rank := le_rfl
        obtain ⟨rIdx, cIdx, hdet⟩ :=
          (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := B) (p := k)).mp hk
        classical
        let p : 𝕜[X] := pencilDetPoly (B.submatrix rIdx cIdx) (-(A.submatrix rIdx cIdx))
        have hp0 : p ≠ 0 := by
          intro hzero
          apply hdet
          have hv := congr_arg (Polynomial.eval (0 : 𝕜)) hzero
          simpa [p, pencilDetPoly_eval] using hv
        have hfin : (p.roots.toFinset : Set 𝕜).Finite := Finset.finite_toSet _
        have hinf : (Set.univ \ ({0} ∪ (p.roots.toFinset : Set 𝕜))).Infinite :=
          (Set.infinite_univ_iff.mpr ‹Infinite 𝕜›).sdiff
            ((Set.finite_singleton (0 : 𝕜)).union hfin)
        obtain ⟨t, ht⟩ := hinf.nonempty
        have ht0 : t ≠ 0 := fun h ↦ ht.2 (Or.inl h)
        have htp : p.eval t ≠ 0 := by
          intro hev
          have hmem : t ∈ p.roots := (Polynomial.mem_roots hp0).mpr hev
          exact ht.2 (Or.inr (Multiset.mem_toFinset.mpr hmem))
        have hdet_t : ((evalPencil (B.submatrix rIdx cIdx)
            (-(A.submatrix rIdx cIdx)) t)).det ≠ 0 := by
          simpa [p, pencilDetPoly_eval] using htp
        have hr_le : k ≤ (B + t • A).rank := by
          rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
          refine ⟨rIdx, cIdx, ?_⟩
          convert hdet_t using 2
          ext i j
          simp [evalPencil_apply, sub_eq_add_neg]
        have heq_t : B + t • A = t • evalPencil A B (-t⁻¹) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, evalPencil_apply]
          field_simp [ht0]
          ring
        rw [heq_t, rank_smul_eq_of_ne_zero ht0] at hr_le
        exact hr_le.trans (le_csSup hbdd ⟨-t⁻¹, rfl⟩)
      · have hid : α • A - β • B = α • evalPencil A B (α⁻¹ * β) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, evalPencil_apply]
          field_simp [hα]
        rw [hid, rank_smul_eq_of_ne_zero hα]
        exact le_csSup hbdd ⟨α⁻¹ * β, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    exact rank_evalPencil_le_normalRank A B σ

/-- Over an infinite field, there exists an affine shift $\sigma \in \mathbb{K}$ attaining
`normalRank A B`. -/
theorem exists_shift_rank_eq_normalRank [Finite m] [Infinite 𝕜] (A B : Matrix m n 𝕜) :
    ∃ σ : 𝕜, (evalPencil A B σ).rank = normalRank A B := by
  have hbdd : BddAbove {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r} :=
    ⟨Fintype.card n, by rintro _ ⟨σ, rfl⟩; exact Matrix.rank_le_card_width _⟩
  rw [normalRank_eq_sSup_evalPencil]
  have hmem : sSup {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r} ∈
      {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r} :=
    Nat.sSup_mem (s := {r : ℕ | ∃ σ : 𝕜, (evalPencil A B σ).rank = r})
      ⟨(evalPencil A B 0).rank, ⟨0, rfl⟩⟩ hbdd
  exact hmem

/-- Over an infinite field, a square pencil is regular iff its normal rank equals `|n|`. -/
theorem isRegularPencil_iff_normalRank_eq [Infinite 𝕜] [DecidableEq n] (A B : Matrix n n 𝕜) :
    IsRegularPencil A B ↔ normalRank A B = Fintype.card n := by
  rw [isRegularPencil_iff_exists_det_ne_zero]
  constructor
  · rintro ⟨σ, hσ⟩
    have hrank : (evalPencil A B σ).rank = Fintype.card n :=
      (rank_eq_card_iff_det_ne_zero _).mpr hσ
    exact le_antisymm (normalRank_le_card_cols A B) (hrank ▸ rank_evalPencil_le_normalRank A B σ)
  · intro hnr
    obtain ⟨σ, hσ⟩ := exists_shift_rank_eq_normalRank A B
    rw [hnr] at hσ
    exact ⟨σ, (rank_eq_card_iff_det_ne_zero _).mp hσ⟩

/-- Scalar $\lambda_0 \in \mathbb{K}$ is a finite regular eigenvalue of $A - \lambda B$ when
$\mathrm{rank}(A - \lambda_0 B) < \mathrm{nrank}(A - \lambda B)$. -/
def IsFiniteRegularEigenvalue (A B : Matrix m n 𝕜) (lam : 𝕜) : Prop :=
  (evalPencil A B lam).rank < normalRank A B

/-- Definitional expansion of `IsFiniteRegularEigenvalue`. -/
theorem isFiniteRegularEigenvalue_def (A B : Matrix m n 𝕜) (lam : 𝕜) :
    IsFiniteRegularEigenvalue A B lam ↔ (evalPencil A B lam).rank < normalRank A B :=
  Iff.rfl

/-- Characterization of `IsFiniteRegularEigenvalue`. -/
@[simp]
theorem isFiniteRegularEigenvalue_iff (A B : Matrix m n 𝕜) (lam : 𝕜) :
    IsFiniteRegularEigenvalue A B lam ↔ (evalPencil A B lam).rank < normalRank A B :=
  Iff.rfl

/-- Infinity is an eigenvalue of $A - \lambda B$ when
$\mathrm{rank}(B) < \mathrm{nrank}(A - \lambda B)$. -/
def IsInfiniteEigenvalue (A B : Matrix m n 𝕜) : Prop :=
  B.rank < normalRank A B

/-- Definitional expansion of `IsInfiniteEigenvalue`. -/
theorem isInfiniteEigenvalue_def (A B : Matrix m n 𝕜) :
    IsInfiniteEigenvalue A B ↔ B.rank < normalRank A B :=
  Iff.rfl

/-- Characterization of `IsInfiniteEigenvalue`. -/
@[simp]
theorem isInfiniteEigenvalue_iff (A B : Matrix m n 𝕜) :
    IsInfiniteEigenvalue A B ↔ B.rank < normalRank A B :=
  Iff.rfl

/-- For a regular square pencil over an infinite field, `lam` is a finite regular eigenvalue
iff `det (evalPencil A B lam) = 0`. -/
theorem isFiniteRegularEigenvalue_iff_det_eq_zero [Infinite 𝕜] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hreg : IsRegularPencil A B) (lam : 𝕜) :
    IsFiniteRegularEigenvalue A B lam ↔ (evalPencil A B lam).det = 0 := by
  rw [isFiniteRegularEigenvalue_iff, (isRegularPencil_iff_normalRank_eq A B).mp hreg]
  constructor
  · intro hlt
    by_contra hdet
    have hrank := (rank_eq_card_iff_det_ne_zero (evalPencil A B lam)).mpr hdet
    omega
  · intro hdet
    have hne : (evalPencil A B lam).rank ≠ Fintype.card n := by
      intro hEq
      exact (rank_eq_card_iff_det_ne_zero (evalPencil A B lam)).mp hEq hdet
    have hle := Matrix.rank_le_card_width (evalPencil A B lam)
    omega

/-- For a regular square pencil over an infinite field,
infinity is an eigenvalue iff `B.det = 0`. -/
theorem isInfiniteEigenvalue_iff_det_eq_zero [Infinite 𝕜] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hreg : IsRegularPencil A B) :
    IsInfiniteEigenvalue A B ↔ B.det = 0 := by
  rw [isInfiniteEigenvalue_iff, (isRegularPencil_iff_normalRank_eq A B).mp hreg]
  constructor
  · intro hlt
    by_contra hdet
    have hrank := (rank_eq_card_iff_det_ne_zero B).mpr hdet
    omega
  · intro hdet
    have hne : B.rank ≠ Fintype.card n := fun hEq ↦ (rank_eq_card_iff_det_ne_zero B).mp hEq hdet
    have hle := Matrix.rank_le_card_width B
    omega

/-- Algebraic multiplicity of $\infty$ as an eigenvalue of a square pencil $A - \lambda B$,
defined as the multiplicity of $0$ as a root of the reversed characteristic polynomial
$\det(B - \mu A)$. -/
noncomputable def infAlgMult [DecidableEq n] (A B : Matrix n n 𝕜) : ℕ :=
  (pencilDetPoly B A).rootMultiplicity 0

/-- Definitional expansion of `infAlgMult`. -/
theorem infAlgMult_def [DecidableEq n] (A B : Matrix n n 𝕜) :
    infAlgMult A B = (pencilDetPoly B A).rootMultiplicity 0 :=
  rfl

private lemma natTrailingDegree_reflect_eq {p : 𝕜[X]} {N : ℕ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ N) :
    (p.reflect N).natTrailingDegree = N - p.natDegree := by
  have hne : p.reflect N ≠ 0 := by rwa [ne_eq, Polynomial.reflect_eq_zero_iff]
  rw [Polynomial.natTrailingDegree_eq_support_min' hne]
  refine le_antisymm ?_ ?_
  · refine Finset.min'_le _ _ ?_
    rw [Polynomial.mem_support_iff, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.sub_le N _), Nat.sub_sub_self hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · rw [Finset.le_min'_iff]
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_reflect] at hk
    by_contra! hlt
    have hle : k ≤ N := hlt.le.trans (Nat.sub_le N _)
    rw [Polynomial.revAt_le hle] at hk
    exact hk (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

/-- For any regular square pencil $A - \lambda B$ of size $|n|$, the algebraic multiplicity of
$\infty$ equals $|n| - \deg_\lambda \det(A - \lambda B)$. -/
theorem infAlgMult_eq_card_sub_natDegree [DecidableEq n] {A B : Matrix n n 𝕜}
    (hreg : IsRegularPencil A B) :
    infAlgMult A B = Fintype.card n - (pencilDetPoly A B).natDegree := by
  have hp0 : pencilDetPoly A B ≠ 0 := (isRegularPencil_iff A B).mp hreg
  have hC : (-1 : 𝕜[X]) ^ Fintype.card n = Polynomial.C ((-1 : 𝕜) ^ Fintype.card n) := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  have hrefl : pencilDetPoly B A = Polynomial.C ((-1 : 𝕜) ^ Fintype.card n) *
      (pencilDetPoly A B).reflect (Fintype.card n) := by
    have hmul : (-1 : 𝕜[X]) ^ Fintype.card n * (-1 : 𝕜[X]) ^ Fintype.card n = 1 := by
      rw [← mul_pow]
      simp
    have heq := congr_arg (((-1 : 𝕜[X]) ^ Fintype.card n) * ·) (reflect_pencilDetPoly A B)
    rw [← mul_assoc, hmul, one_mul, hC] at heq
    exact heq.symm
  have hpow : ((-1 : 𝕜) ^ Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [infAlgMult_def, hrefl, Polynomial.rootMultiplicity_C_mul hpow,
    Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact natTrailingDegree_reflect_eq hp0 (natDegree_pencilDetPoly_le A B)

end NormalRankAndSpectrum

section EigenvectorsAndRegularizations

/-- Right eigenvector predicate for a linear pencil $A - \lambda B$: $x \ne 0$ and
$(A - \lambda B) x = 0$. -/
def IsRightEigenvector {m n 𝕜 : Type*} [Fintype n] [Ring 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (x : n → 𝕜) : Prop :=
  x ≠ 0 ∧ evalPencil A B lam *ᵥ x = 0

/-- Definitional expansion of `IsRightEigenvector`. -/
theorem isRightEigenvector_def {m n 𝕜 : Type*} [Fintype n] [Ring 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (x : n → 𝕜) :
    IsRightEigenvector A B lam x ↔ x ≠ 0 ∧ evalPencil A B lam *ᵥ x = 0 :=
  Iff.rfl

/-- Characterization of `IsRightEigenvector`. -/
@[simp]
theorem isRightEigenvector_iff {m n 𝕜 : Type*} [Fintype n] [Ring 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (x : n → 𝕜) :
    IsRightEigenvector A B lam x ↔ x ≠ 0 ∧ evalPencil A B lam *ᵥ x = 0 :=
  Iff.rfl

/-- Left eigenvector predicate for a linear pencil $A - \lambda B$: $y \ne 0$ and
$(A - \lambda B)^* y = 0$ (equivalently $y^* (A - \lambda B) = 0$). -/
def IsLeftEigenvector {m n 𝕜 : Type*} [Fintype m] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (y : m → 𝕜) : Prop :=
  y ≠ 0 ∧ (evalPencil A B lam)ᴴ *ᵥ y = 0

/-- Definitional expansion of `IsLeftEigenvector`. -/
theorem isLeftEigenvector_def {m n 𝕜 : Type*} [Fintype m] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (y : m → 𝕜) :
    IsLeftEigenvector A B lam y ↔ y ≠ 0 ∧ (evalPencil A B lam)ᴴ *ᵥ y = 0 :=
  Iff.rfl

/-- Characterization of `IsLeftEigenvector`. -/
@[simp]
theorem isLeftEigenvector_iff {m n 𝕜 : Type*} [Fintype m] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (y : m → 𝕜) :
    IsLeftEigenvector A B lam y ↔ y ≠ 0 ∧ (evalPencil A B lam)ᴴ *ᵥ y = 0 :=
  Iff.rfl

/-- Equivalent row-vector characterization `yᴴ (A - λ B) = 0` of `IsLeftEigenvector`. -/
theorem isLeftEigenvector_iff_vecMul {m n 𝕜 : Type*} [Fintype m] [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (lam : 𝕜) (y : m → 𝕜) :
    IsLeftEigenvector A B lam y ↔ y ≠ 0 ∧ star y ᵥ* evalPencil A B lam = 0 := by
  rw [isLeftEigenvector_iff, and_congr_right_iff]
  intro _
  have heq : (evalPencil A B lam)ᴴ *ᵥ y = star (star y ᵥ* evalPencil A B lam) := by
    ext j
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq, star_eq_zero]

/-- For a regular square pencil over an infinite field, `lam` is a finite regular eigenvalue
iff there exists a right eigenvector. -/
theorem isFiniteRegularEigenvalue_iff_exists_rightEigenvector {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Field 𝕜] [Infinite 𝕜] {A B : Matrix n n 𝕜} (hreg : IsRegularPencil A B)
    (lam : 𝕜) :
    IsFiniteRegularEigenvalue A B lam ↔ ∃ x : n → 𝕜, IsRightEigenvector A B lam x := by
  rw [isFiniteRegularEigenvalue_iff_det_eq_zero hreg]
  simp only [isRightEigenvector_iff]
  exact (Matrix.exists_mulVec_eq_zero_iff).symm

/-- For a regular square pencil over an infinite field, `lam` is a finite regular eigenvalue
iff there exists a left eigenvector. -/
theorem isFiniteRegularEigenvalue_iff_exists_leftEigenvector {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Field 𝕜] [Infinite 𝕜] [StarRing 𝕜] {A B : Matrix n n 𝕜}
    (hreg : IsRegularPencil A B) (lam : 𝕜) :
    IsFiniteRegularEigenvalue A B lam ↔ ∃ y : n → 𝕜, IsLeftEigenvector A B lam y := by
  rw [isFiniteRegularEigenvalue_iff_det_eq_zero hreg]
  simp only [isLeftEigenvector_iff]
  have hdet : (evalPencil A B lam).det = 0 ↔ (evalPencil A B lam)ᴴ.det = 0 := by
    rw [Matrix.det_conjTranspose, star_eq_zero]
  rw [hdet]
  exact (Matrix.exists_mulVec_eq_zero_iff).symm

/-- The augmented matrix `fromBlocks A G Fᴴ 0` of the regularized pencil (`AGEP`). -/
def augmentedA {m n p q 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (A : Matrix m n 𝕜) (F : Matrix n p 𝕜) (G : Matrix m q 𝕜) : Matrix (m ⊕ p) (n ⊕ q) 𝕜 :=
  Matrix.fromBlocks A G Fᴴ 0

/-- Definitional expansion of `augmentedA`. -/
theorem augmentedA_def {m n p q 𝕜 : Type*} [Zero 𝕜] [Star 𝕜]
    (A : Matrix m n 𝕜) (F : Matrix n p 𝕜) (G : Matrix m q 𝕜) :
    augmentedA A F G = Matrix.fromBlocks A G Fᴴ 0 :=
  rfl

/-- The augmented $B$-matrix `fromBlocks B 0 0 0` of the regularized pencil (`AGEP`). -/
def augmentedB {m n p q 𝕜 : Type*} [Zero 𝕜]
    (B : Matrix m n 𝕜) : Matrix (m ⊕ p) (n ⊕ q) 𝕜 :=
  Matrix.fromBlocks B 0 0 0

/-- Definitional expansion of `augmentedB`. -/
theorem augmentedB_def {m n p q 𝕜 : Type*} [Zero 𝕜] (B : Matrix m n 𝕜) :
    augmentedB (p := p) (q := q) B = Matrix.fromBlocks B 0 0 0 :=
  rfl

/-- Evaluating the augmented pencil yields `fromBlocks (A - λ B) G Fᴴ 0`. -/
@[simp]
theorem evalPencil_augmented {m n p q 𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜]
    (A B : Matrix m n 𝕜) (F : Matrix n p 𝕜) (G : Matrix m q 𝕜) (lam : 𝕜) :
    evalPencil (augmentedA A F G) (augmentedB B) lam =
      Matrix.fromBlocks (evalPencil A B lam) G Fᴴ 0 := by
  ext i j
  cases i <;> cases j <;> simp [evalPencil_def, augmentedA_def, augmentedB_def]

/-- The projected matrix $G_\perp^* A F_\perp$ of the projected pencil (`PGEP`). -/
def projectedA {m n k l 𝕜 : Type*} [Fintype m] [Fintype n] [Semiring 𝕜] [Star 𝕜]
    (A : Matrix m n 𝕜) (F_perp : Matrix n l 𝕜) (G_perp : Matrix m k 𝕜) : Matrix k l 𝕜 :=
  G_perpᴴ * A * F_perp

/-- Definitional expansion of `projectedA`. -/
theorem projectedA_def {m n k l 𝕜 : Type*} [Fintype m] [Fintype n] [Semiring 𝕜] [Star 𝕜]
    (A : Matrix m n 𝕜) (F_perp : Matrix n l 𝕜) (G_perp : Matrix m k 𝕜) :
    projectedA A F_perp G_perp = G_perpᴴ * A * F_perp :=
  rfl

/-- The projected matrix $G_\perp^* B F_\perp$ of the projected pencil (`PGEP`). -/
def projectedB {m n k l 𝕜 : Type*} [Fintype m] [Fintype n] [Semiring 𝕜] [Star 𝕜]
    (B : Matrix m n 𝕜) (F_perp : Matrix n l 𝕜) (G_perp : Matrix m k 𝕜) : Matrix k l 𝕜 :=
  G_perpᴴ * B * F_perp

/-- Definitional expansion of `projectedB`. -/
theorem projectedB_def {m n k l 𝕜 : Type*} [Fintype m] [Fintype n] [Semiring 𝕜] [Star 𝕜]
    (B : Matrix m n 𝕜) (F_perp : Matrix n l 𝕜) (G_perp : Matrix m k 𝕜) :
    projectedB B F_perp G_perp = G_perpᴴ * B * F_perp :=
  rfl

/-- Evaluating the projected pencil yields $G_\perp^* (A - \lambda B) F_\perp$. -/
@[simp]
theorem evalPencil_projected {m n k l 𝕜 : Type*} [Fintype m] [Fintype n]
    [CommRing 𝕜] [StarRing 𝕜] (A B : Matrix m n 𝕜) (F_perp : Matrix n l 𝕜)
    (G_perp : Matrix m k 𝕜) (lam : 𝕜) :
    evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) lam =
      G_perpᴴ * evalPencil A B lam * F_perp := by
  rw [projectedA_def, projectedB_def, mul_evalPencil_mul]

/-- The shift-and-invert matrix $(A - \sigma B)^{-1} B$ with shift $\sigma \in \mathbb{K}$. -/
noncomputable def shiftAndInvert {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A B : Matrix n n 𝕜) (σ : 𝕜) : Matrix n n 𝕜 :=
  (evalPencil A B σ)⁻¹ * B

/-- Definitional expansion of `shiftAndInvert`. -/
theorem shiftAndInvert_def {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A B : Matrix n n 𝕜) (σ : 𝕜) :
    shiftAndInvert A B σ = (evalPencil A B σ)⁻¹ * B :=
  rfl

end EigenvectorsAndRegularizations

end Papers.arxiv_2411_02895
