module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaliy Bondarenko, Anatoliy Petravchuk,
   Maryna Styopochkina, "Polynomial similarity of pairs of matrices", arXiv:2408.04244,
   https://arxiv.org/abs/2408.04244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Free-Algebra Block Matrix Evaluation and Eigenvalue-One Matrix Pairs

This module develops block matrix evaluation over the two-generator free associative algebra
`FreeAlgebra K (Fin 2)` together with the spectral class $E_1(K)$ of matrices whose characteristic
polynomial equals $(X - 1)^n$ and its unipotent $3 \times 3$ wildness-defining pair.

## Main declarations

- `Papers.arxiv_2408_04244.evalFreeAlgIn`, `Papers.arxiv_2408_04244.evalFreeAlgRect`,
  `Papers.arxiv_2408_04244.evalFreeAlgFin`: block evaluation of matrices over
  `FreeAlgebra K (Fin 2)` at a pair of square matrices `(M, N)`, in square (`m × n`),
  rectangular (`(m₁ × n) × (m₂ × n)`), and `Fin (m * n)` forms, with compatibility under matrix
  multiplication, `Matrix.fromBlocks`, and nested composition (`evalFreeAlgIn_comp`).
- `Papers.arxiv_2408_04244.HasAllEigenvaluesOne`, `Papers.arxiv_2408_04244.IsEigenvalueOnePair`:
  predicates characterizing matrices and matrix pairs with characteristic polynomial
  `(X - 1) ^ Fintype.card n`, along with their unipotent
  (`hasAllEigenvaluesOne_iff_isNilpotent_sub_one`) and algebraic-closure root
  (`hasAllEigenvaluesOne_iff_algebraicClosure_isRoot`) characterizations over a field.
- `Papers.arxiv_2408_04244.eq_one_of_hasAllEigenvaluesOne_smul_conj`: scalar-conjugation rigidity
  `c = 1` whenever `N₁ = c • (↑Z⁻¹ * N₂ * ↑Z)` for nonempty-size matrices `N₁, N₂` in $E_1(K)$.
- `Papers.arxiv_2408_04244.unipotentWDefP`, `Papers.arxiv_2408_04244.unipotentWDefQ`,
  `Papers.arxiv_2408_04244.isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef`,
  `Papers.arxiv_2408_04244.exists_conj_of_conj_evalFreeAlgIn_unipotentWDef`,
  `Papers.arxiv_2408_04244.exists_noncommuting_isEigenvalueOnePair`: the $3 \times 3$ unipotent
  block pair $(P, Q)$ over `FreeAlgebra K (Fin 2)`, its membership in $E_1(K)$ upon evaluation,
  simultaneous conjugation recovery from block conjugation, and non-commuting $2 \times 2$
  witnesses in $E_1(K)$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (lines 162–167) and Section 3 (lines 220–260): free-algebra matrix evaluation
  `Papers.arxiv_2408_04244.evalFreeAlgIn`, `Papers.arxiv_2408_04244.evalFreeAlgRect`,
  `Papers.arxiv_2408_04244.evalFreeAlgFin`, and `Papers.arxiv_2408_04244.evalFreeAlgIn_comp`.
- Section 3 (lines 200–202): the class $E_1(K)$ (`Papers.arxiv_2408_04244.HasAllEigenvaluesOne`,
  `Papers.arxiv_2408_04244.IsEigenvalueOnePair`,
  `Papers.arxiv_2408_04244.hasAllEigenvaluesOne_iff_isNilpotent_sub_one`,
  `Papers.arxiv_2408_04244.hasAllEigenvaluesOne_iff_algebraicClosure_isRoot`,
  `Papers.arxiv_2408_04244.exists_noncommuting_isEigenvalueOnePair`).
- Section 3 (lines 202–217): the $3 \times 3$ unipotent $w$-defining pair $(P, Q)$
  (`Papers.arxiv_2408_04244.unipotentWDefP`, `Papers.arxiv_2408_04244.unipotentWDefQ`,
  `Papers.arxiv_2408_04244.isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef`,
  `Papers.arxiv_2408_04244.exists_conj_of_conj_evalFreeAlgIn_unipotentWDef`).
- Section 3 (lines 523–525): scalar-conjugation rigidity on $E_1(K)$
  (`Papers.arxiv_2408_04244.eq_one_of_hasAllEigenvaluesOne_smul_conj`).
-/

public section

namespace Papers.arxiv_2408_04244

open Matrix

/-! ### Free-Algebra Block Matrix Evaluation -/

section EvalFreeAlgIn

variable {m k n K A : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [CommSemiring K] [Semiring A] [Algebra K A]

/-- Evaluates an `m × m` matrix over `FreeAlgebra K (Fin 2)` at a pair of `n × n` matrices `(M, N)`
over a `K`-algebra `A`, producing an `(m × n) × (m × n)` block matrix as a `K`-algebra
homomorphism. -/
noncomputable def evalFreeAlgIn (M N : Matrix n n A) :
    Matrix m m (FreeAlgebra K (Fin 2)) →ₐ[K] Matrix (m × n) (m × n) A :=
  (Matrix.compAlgEquiv m n A K).toAlgHom.comp ((FreeAlgebra.lift K ![M, N]).mapMatrix)

/-- Explicit composition formula defining `Matrix.evalFreeAlgIn`. -/
theorem evalFreeAlgIn_def (M N : Matrix n n A) :
    evalFreeAlgIn (m := m) M N =
      (Matrix.compAlgEquiv m n A K).toAlgHom.comp ((FreeAlgebra.lift K ![M, N]).mapMatrix) := by
  rfl

@[simp, grind =]
theorem evalFreeAlgIn_apply (M N : Matrix n n A) (C : Matrix m m (FreeAlgebra K (Fin 2)))
    (i j : m) (r s : n) :
    evalFreeAlgIn M N C (i, r) (j, s) = FreeAlgebra.lift K ![M, N] (C i j) r s := by rfl

@[simp]
theorem comp_symm_evalFreeAlgIn (M N : Matrix n n A) (C : Matrix m m (FreeAlgebra K (Fin 2))) :
    (Matrix.comp m m n n A).symm (evalFreeAlgIn M N C) = C.map (FreeAlgebra.lift K ![M, N]) := by
  rfl

/-- Evaluating `1` over `FreeAlgebra K (Fin 2)` yields the `(m × n) × (m × n)` identity matrix. -/
theorem evalFreeAlgIn_one (M N : Matrix n n A) :
    evalFreeAlgIn M N (1 : Matrix m m (FreeAlgebra K (Fin 2))) = 1 :=
  map_one (evalFreeAlgIn M N)

/-- Evaluating `0` over `FreeAlgebra K (Fin 2)` yields the `(m × n) × (m × n)` zero matrix. -/
theorem evalFreeAlgIn_zero (M N : Matrix n n A) :
    evalFreeAlgIn M N (0 : Matrix m m (FreeAlgebra K (Fin 2))) = 0 :=
  map_zero (evalFreeAlgIn M N)

/-- Evaluating a scalar matrix from `K` over `FreeAlgebra K (Fin 2)` yields the corresponding
scalar matrix over `A`. -/
theorem evalFreeAlgIn_algebraMap (M N : Matrix n n A) (c : K) :
    evalFreeAlgIn M N (algebraMap K (Matrix m m (FreeAlgebra K (Fin 2))) c) =
      algebraMap K (Matrix (m × n) (m × n) A) c :=
  AlgHom.commutes (evalFreeAlgIn M N) c

@[simp]
theorem evalFreeAlgIn_single (M N : Matrix n n A) (i j : m) (x : FreeAlgebra K (Fin 2)) :
    evalFreeAlgIn M N (single i j x) =
      Matrix.comp m m n n A (single i j (FreeAlgebra.lift K ![M, N] x)) := by
  ext ⟨i', r⟩ ⟨j', s⟩
  simp only [evalFreeAlgIn_apply, comp_apply]
  obtain hi | rfl := ne_or_eq i i'
  · simp [single_apply_of_row_ne hi]
  obtain hj | rfl := ne_or_eq j j'
  · simp [single_apply_of_col_ne _ _ hj]
  simp

/-- Evaluating a single-block entry `1` places the `n × n` identity block at `(i, j)`. -/
theorem evalFreeAlgIn_single_one (M N : Matrix n n A) (i j : m) :
    evalFreeAlgIn M N (single i j (1 : FreeAlgebra K (Fin 2))) =
      Matrix.comp m m n n A (single i j 1) := by simp

/-- Evaluating a single-block scalar entry `algebraMap K (FreeAlgebra K (Fin 2)) c` places the
scalar `n × n` block `algebraMap K (Matrix n n A) c` at `(i, j)`. -/
theorem evalFreeAlgIn_single_algebraMap (M N : Matrix n n A) (i j : m) (c : K) :
    evalFreeAlgIn M N (single i j (algebraMap K (FreeAlgebra K (Fin 2)) c)) =
      Matrix.comp m m n n A (single i j (algebraMap K (Matrix n n A) c)) := by
  simp [AlgHom.commutes]

/-- Evaluating a single-block entry `FreeAlgebra.ι K 0` places the block `M` at `(i, j)`. -/
theorem evalFreeAlgIn_single_ι_zero (M N : Matrix n n A) (i j : m) :
    evalFreeAlgIn M N (single i j (FreeAlgebra.ι K 0)) = Matrix.comp m m n n A (single i j M) := by
  simp

/-- Evaluating a single-block entry `FreeAlgebra.ι K 1` places the block `N` at `(i, j)`. -/
theorem evalFreeAlgIn_single_ι_one (M N : Matrix n n A) (i j : m) :
    evalFreeAlgIn M N (single i j (FreeAlgebra.ι K 1)) = Matrix.comp m m n n A (single i j N) := by
  simp

/-- Associativity of nested free-algebra block matrix evaluation: evaluating `evalFreeAlgIn P Q C`
at `(M, N)` agrees with evaluating `C` at `(evalFreeAlgIn M N P, evalFreeAlgIn M N Q)` up to
reindexing by `(Equiv.prodAssoc m k n).symm`. -/
theorem evalFreeAlgIn_comp [Fintype k] [DecidableEq k] (M N : Matrix n n A)
    (P Q : Matrix k k (FreeAlgebra K (Fin 2))) (C : Matrix m m (FreeAlgebra K (Fin 2))) :
    evalFreeAlgIn M N (evalFreeAlgIn P Q C) =
      Matrix.reindexAlgEquiv K A (Equiv.prodAssoc m k n).symm
        (evalFreeAlgIn (evalFreeAlgIn M N P) (evalFreeAlgIn M N Q) C) := by
  have hlift :
      (evalFreeAlgIn M N).comp (FreeAlgebra.lift K ![P, Q]) =
        FreeAlgebra.lift K ![evalFreeAlgIn M N P, evalFreeAlgIn M N Q] := by
    ext r; fin_cases r <;> simp
  ext ⟨⟨i₁, j₁⟩, l₁⟩ ⟨⟨i₂, j₂⟩, l₂⟩
  simpa [evalFreeAlgIn_apply] using
    congr_fun (congr_fun (DFunLike.congr_fun hlift (C i₁ i₂)) (j₁, l₁)) (j₂, l₂)

end EvalFreeAlgIn

section EvalFreeAlgRect

variable {m m₁ m₂ m₃ n₁ n₂ n K A : Type*} [Fintype n] [DecidableEq n]
  [CommSemiring K] [Semiring A] [Algebra K A]

/-- Evaluates a rectangular `m₁ × m₂` matrix over `FreeAlgebra K (Fin 2)` at a pair of `n × n`
matrices `(M, N)`, producing an `(m₁ × n) × (m₂ × n)` block matrix. -/
noncomputable def evalFreeAlgRect (M N : Matrix n n A)
    (C : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) : Matrix (m₁ × n) (m₂ × n) A :=
  Matrix.comp m₁ m₂ n n A (C.map (FreeAlgebra.lift K ![M, N]))

/-- Explicit block-composition formula defining `Matrix.evalFreeAlgRect`. -/
theorem evalFreeAlgRect_def (M N : Matrix n n A) (C : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N C = Matrix.comp m₁ m₂ n n A (C.map (FreeAlgebra.lift K ![M, N])) := by rfl

@[simp, grind =]
theorem evalFreeAlgRect_apply (M N : Matrix n n A) (C : Matrix m₁ m₂ (FreeAlgebra K (Fin 2)))
    (i : m₁) (j : m₂) (r s : n) :
    evalFreeAlgRect M N C (i, r) (j, s) = FreeAlgebra.lift K ![M, N] (C i j) r s := by rfl

@[simp]
theorem evalFreeAlgRect_eq_evalFreeAlgIn [Fintype m] [DecidableEq m]
    (M N : Matrix n n A) (C : Matrix m m (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N C = evalFreeAlgIn M N C := by rfl

@[simp]
theorem evalFreeAlgRect_zero (M N : Matrix n n A) :
    evalFreeAlgRect M N (0 : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) = 0 := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp

@[simp]
theorem evalFreeAlgRect_add (M N : Matrix n n A)
    (C₁ C₂ : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N (C₁ + C₂) = evalFreeAlgRect M N C₁ + evalFreeAlgRect M N C₂ := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp

@[simp]
theorem evalFreeAlgRect_smul (M N : Matrix n n A) (c : K)
    (C : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N (c • C) = c • evalFreeAlgRect M N C := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp

@[simp]
theorem evalFreeAlgRect_mul [Fintype m₂] (M N : Matrix n n A)
    (C₁ : Matrix m₁ m₂ (FreeAlgebra K (Fin 2))) (C₂ : Matrix m₂ m₃ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N (C₁ * C₂) = evalFreeAlgRect M N C₁ * evalFreeAlgRect M N C₂ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [evalFreeAlgRect_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply]
  simp_rw [map_mul, Matrix.mul_apply]
  exact .symm <| Fintype.sum_prod_type _

@[simp]
theorem evalFreeAlgRect_fromBlocks (M N : Matrix n n A)
    (C₁₁ : Matrix m₁ n₁ (FreeAlgebra K (Fin 2))) (C₁₂ : Matrix m₁ n₂ (FreeAlgebra K (Fin 2)))
    (C₂₁ : Matrix m₂ n₁ (FreeAlgebra K (Fin 2))) (C₂₂ : Matrix m₂ n₂ (FreeAlgebra K (Fin 2))) :
    evalFreeAlgRect M N (fromBlocks C₁₁ C₁₂ C₂₁ C₂₂) =
      reindex (Equiv.sumProdDistrib m₁ m₂ n).symm (Equiv.sumProdDistrib n₁ n₂ n).symm
        (fromBlocks (evalFreeAlgRect M N C₁₁) (evalFreeAlgRect M N C₁₂)
          (evalFreeAlgRect M N C₂₁) (evalFreeAlgRect M N C₂₂)) := by
  ext ⟨i | i, r⟩ ⟨j | j, s⟩ <;> rfl

/-- Reindexing `evalFreeAlgRect M N (fromBlocks C₁₁ C₁₂ C₂₁ C₂₂)` along `Equiv.sumProdDistrib`
recovers the `2 × 2` block matrix of rectangular evaluations. -/
theorem reindex_evalFreeAlgRect_fromBlocks (M N : Matrix n n A)
    (C₁₁ : Matrix m₁ n₁ (FreeAlgebra K (Fin 2))) (C₁₂ : Matrix m₁ n₂ (FreeAlgebra K (Fin 2)))
    (C₂₁ : Matrix m₂ n₁ (FreeAlgebra K (Fin 2))) (C₂₂ : Matrix m₂ n₂ (FreeAlgebra K (Fin 2))) :
    reindex (Equiv.sumProdDistrib m₁ m₂ n) (Equiv.sumProdDistrib n₁ n₂ n)
        (evalFreeAlgRect M N (fromBlocks C₁₁ C₁₂ C₂₁ C₂₂)) =
      fromBlocks (evalFreeAlgRect M N C₁₁) (evalFreeAlgRect M N C₁₂)
        (evalFreeAlgRect M N C₂₁) (evalFreeAlgRect M N C₂₂) := by
  ext (⟨i, r⟩ | ⟨i, r⟩) (⟨j, s⟩ | ⟨j, s⟩) <;> rfl

end EvalFreeAlgRect

section EvalFreeAlgFin

variable {m n : ℕ} {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- Specialization of `Matrix.evalFreeAlgIn` to `Fin`-indexed square matrices, reindexing
`Fin m × Fin n` to `Fin (m * n)` via `finProdFinEquiv`. -/
noncomputable def evalFreeAlgFin (M N : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2)) →ₐ[K] Matrix (Fin (m * n)) (Fin (m * n)) A :=
  (Matrix.reindexAlgEquiv K A finProdFinEquiv).toAlgHom.comp (evalFreeAlgIn M N)

/-- Explicit composition formula defining `Matrix.evalFreeAlgFin`. -/
theorem evalFreeAlgFin_def (M N : Matrix (Fin n) (Fin n) A) :
    evalFreeAlgFin (m := m) M N =
      (Matrix.reindexAlgEquiv K A finProdFinEquiv).toAlgHom.comp (evalFreeAlgIn M N) := by rfl

@[simp]
theorem evalFreeAlgFin_eq_reindex (M N : Matrix (Fin n) (Fin n) A)
    (C : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin 2))) :
    evalFreeAlgFin M N C = reindex finProdFinEquiv finProdFinEquiv (evalFreeAlgIn M N C) := by rfl

end EvalFreeAlgFin

/-! ### Matrices and Matrix Pairs with All Eigenvalues Equal to `1` -/

section EigenvalueOne

section CommRing

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing K]

/-- Predicate on a square matrix `M` over a commutative ring `K` asserting that its characteristic
polynomial equals `(X - 1) ^ Fintype.card n`. -/
def HasAllEigenvaluesOne (M : Matrix n n K) : Prop :=
  M.charpoly = (Polynomial.X - 1) ^ Fintype.card n

/-- Unfolding characterization of `Matrix.HasAllEigenvaluesOne`. -/
theorem hasAllEigenvaluesOne_def {M : Matrix n n K} :
    HasAllEigenvaluesOne M ↔ M.charpoly = (Polynomial.X - 1) ^ Fintype.card n := by rfl

/-- Predicate on a pair of `n × n` matrices over `K` asserting that both components have
characteristic polynomial `(X - 1) ^ Fintype.card n`. -/
def IsEigenvalueOnePair (P : Matrix n n K × Matrix n n K) : Prop :=
  HasAllEigenvaluesOne P.1 ∧ HasAllEigenvaluesOne P.2

/-- Unfolding characterization of `Matrix.IsEigenvalueOnePair`. -/
theorem isEigenvalueOnePair_def {P : Matrix n n K × Matrix n n K} :
    IsEigenvalueOnePair P = (HasAllEigenvaluesOne P.1 ∧ HasAllEigenvaluesOne P.2) := by rfl

@[simp, grind =]
theorem isEigenvalueOnePair_iff {P : Matrix n n K × Matrix n n K} :
    IsEigenvalueOnePair P ↔ HasAllEigenvaluesOne P.1 ∧ HasAllEigenvaluesOne P.2 := by rfl

/-- The identity matrix has all eigenvalues equal to `1`. -/
@[simp]
theorem HasAllEigenvaluesOne.one : HasAllEigenvaluesOne (1 : Matrix n n K) :=
  Matrix.charpoly_one

/-- Upper block-triangular matrices preserve `Matrix.HasAllEigenvaluesOne`. -/
theorem HasAllEigenvaluesOne.fromBlocks_zero₂₁ {M₁₁ : Matrix m m K} (M₁₂ : Matrix m n K)
    {M₂₂ : Matrix n n K} (h₁₁ : HasAllEigenvaluesOne M₁₁) (h₂₂ : HasAllEigenvaluesOne M₂₂) :
    HasAllEigenvaluesOne (fromBlocks M₁₁ M₁₂ 0 M₂₂) := by
  rw [hasAllEigenvaluesOne_def, charpoly_fromBlocks_zero₂₁, h₁₁, h₂₂, ← pow_add, ← Fintype.card_sum]

/-- Lower block-triangular matrices preserve `Matrix.HasAllEigenvaluesOne`. -/
theorem HasAllEigenvaluesOne.fromBlocks_zero₁₂ {M₁₁ : Matrix m m K} (M₂₁ : Matrix n m K)
    {M₂₂ : Matrix n n K} (h₁₁ : HasAllEigenvaluesOne M₁₁) (h₂₂ : HasAllEigenvaluesOne M₂₂) :
    HasAllEigenvaluesOne (fromBlocks M₁₁ 0 M₂₁ M₂₂) := by
  rw [hasAllEigenvaluesOne_def, charpoly_fromBlocks_zero₁₂, h₁₁, h₂₂, ← pow_add, ← Fintype.card_sum]

/-- Reindexing rows and columns by the same equivalence preserves `Matrix.HasAllEigenvaluesOne`
in both directions. -/
theorem hasAllEigenvaluesOne_reindex_iff (e : m ≃ n) (M : Matrix m m K) :
    HasAllEigenvaluesOne (reindex e e M) ↔ HasAllEigenvaluesOne M := by
  rw [hasAllEigenvaluesOne_def, hasAllEigenvaluesOne_def, charpoly_reindex, Fintype.card_congr e]

@[simp]
theorem hasAllEigenvaluesOne_submatrix_equiv_iff (e : n ≃ m) (M : Matrix m m K) :
    HasAllEigenvaluesOne (M.submatrix e e) ↔ HasAllEigenvaluesOne M :=
  hasAllEigenvaluesOne_reindex_iff e.symm M

/-- Reindexing rows and columns by the same equivalence preserves `Matrix.HasAllEigenvaluesOne`. -/
theorem HasAllEigenvaluesOne.reindex {M : Matrix m m K} (hM : HasAllEigenvaluesOne M) (e : m ≃ n) :
    HasAllEigenvaluesOne (Matrix.reindex e e M) :=
  (hasAllEigenvaluesOne_reindex_iff e M).mpr hM

/-- Conjugating a square matrix `M` as `↑X⁻¹ * M * ↑X` by a unit `X : (Matrix n n K)ˣ` preserves
`Matrix.HasAllEigenvaluesOne`. -/
theorem hasAllEigenvaluesOne_units_conj'_iff (X : (Matrix n n K)ˣ) (M : Matrix n n K) :
    HasAllEigenvaluesOne (X⁻¹.val * M * X.val) ↔ HasAllEigenvaluesOne M := by
  rw [hasAllEigenvaluesOne_def, hasAllEigenvaluesOne_def, charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]

/-- Conjugating a square matrix `M` as `↑X * M * ↑X⁻¹` by a unit `X : (Matrix n n K)ˣ` preserves
`Matrix.HasAllEigenvaluesOne`. -/
theorem hasAllEigenvaluesOne_units_conj_iff (X : (Matrix n n K)ˣ) (M : Matrix n n K) :
    HasAllEigenvaluesOne (X.val * M * X⁻¹.val) ↔ HasAllEigenvaluesOne M :=
  hasAllEigenvaluesOne_units_conj'_iff X⁻¹ M

@[simp]
theorem hasAllEigenvaluesOne_inv_mul_self_iff (X : (Matrix n n K)ˣ) (M : Matrix n n K) :
    HasAllEigenvaluesOne ((X : Matrix n n K)⁻¹ * M * (X : Matrix n n K)) ↔
      HasAllEigenvaluesOne M := by
  rw [← coe_units_inv, hasAllEigenvaluesOne_units_conj'_iff]

@[simp]
theorem hasAllEigenvaluesOne_mul_inv_self_iff (X : (Matrix n n K)ˣ) (M : Matrix n n K) :
    HasAllEigenvaluesOne ((X : Matrix n n K) * M * (X : Matrix n n K)⁻¹) ↔
      HasAllEigenvaluesOne M := by
  rw [← coe_units_inv, hasAllEigenvaluesOne_units_conj_iff]

/-- Conjugation `↑X⁻¹ * M * ↑X` by an invertible matrix preserves `Matrix.HasAllEigenvaluesOne`. -/
theorem HasAllEigenvaluesOne.units_conj' {M : Matrix n n K} (hM : HasAllEigenvaluesOne M)
    (X : (Matrix n n K)ˣ) : HasAllEigenvaluesOne (X⁻¹.val * M * X.val) :=
  (hasAllEigenvaluesOne_units_conj'_iff X M).mpr hM

/-- Conjugation `↑X * M * ↑X⁻¹` by an invertible matrix preserves `Matrix.HasAllEigenvaluesOne`. -/
theorem HasAllEigenvaluesOne.units_conj {M : Matrix n n K} (hM : HasAllEigenvaluesOne M)
    (X : (Matrix n n K)ˣ) : HasAllEigenvaluesOne (X.val * M * X⁻¹.val) :=
  (hasAllEigenvaluesOne_units_conj_iff X M).mpr hM

end CommRing

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- Over a field `K`, a square matrix `M` has characteristic polynomial
`(X - 1) ^ Fintype.card n` if and only if `M - 1` is nilpotent. -/
theorem hasAllEigenvaluesOne_iff_isNilpotent_sub_one [Field K] {M : Matrix n n K} :
    HasAllEigenvaluesOne M ↔ IsNilpotent (M - 1) := by
  constructor
  · intro hM
    refine ⟨Fintype.card n, ?_⟩
    have hch := Matrix.aeval_self_charpoly M
    rw [hM, map_pow, map_sub, Polynomial.aeval_X, map_one] at hch
    exact hch
  · intro hNil
    have hchar_sub : (M - 1).charpoly = Polynomial.X ^ Fintype.card n :=
      sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hNil).eq_zero
    let φ : Polynomial K →+* Polynomial K :=
      (Polynomial.aeval (Polynomial.X - 1 : Polynomial K)).toRingHom
    have hcharmat : (M - 1).charmatrix.map φ = M.charmatrix := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [φ, sub_sub_sub_cancel_right]
      · simp [φ, hij]
    have hdet : φ (M - 1).charpoly = M.charpoly := by
      rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply, hcharmat, Matrix.charpoly]
    rw [hasAllEigenvaluesOne_def, ← hdet, hchar_sub, map_pow]
    simp [φ]

/-- Over a field `K`, a square matrix `M` has characteristic polynomial
`(X - 1) ^ Fintype.card n` if and only if every root of `M.charpoly` in `AlgebraicClosure K`
equals `1`. -/
theorem hasAllEigenvaluesOne_iff_algebraicClosure_isRoot [Field K] {M : Matrix n n K} :
    HasAllEigenvaluesOne M ↔
      ∀ μ : AlgebraicClosure K,
        Polynomial.IsRoot (M.charpoly.map (algebraMap K (AlgebraicClosure K))) μ → μ = 1 := by
  let ι := algebraMap K (AlgebraicClosure K)
  constructor
  · intro hM μ hμ
    rw [Polynomial.IsRoot.def, hM, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at hμ
    by_cases hn : Fintype.card n = 0
    · rw [hn, pow_zero] at hμ; exact (one_ne_zero hμ).elim
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ)
  · intro hroots
    set p : Polynomial (AlgebraicClosure K) := M.charpoly.map ι
    have hp_monic : p.Monic := M.charpoly_monic.map ι
    have hp_deg : p.natDegree = Fintype.card n := by
      rw [M.charpoly_monic.natDegree_map ι, M.charpoly_natDegree_eq_dim]
    have hp_splits : p.Splits := IsAlgClosed.splits p
    have hp_roots : p.roots = Multiset.replicate (Fintype.card n) 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨?_, fun μ hμ ↦ hroots μ ((Polynomial.mem_roots hp_monic.ne_zero).mp hμ)⟩
      rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
    have hp_eq : p = Polynomial.map ι ((Polynomial.X - 1 : Polynomial K) ^ Fintype.card n) := by
      rw [hp_splits.eq_prod_roots_of_monic hp_monic, hp_roots]; simp
    exact Polynomial.map_injective ι ι.injective hp_eq

/-- Scalar-conjugation rigidity on $E_1(K)$: if `N₁` and `N₂` are nonempty-size matrices whose
eigenvalues all equal `1` and `N₁ = c • (↑Z⁻¹ * N₂ * ↑Z)` for an invertible matrix `Z` and scalar
`c : K`, then `c = 1`. -/
theorem eq_one_of_hasAllEigenvaluesOne_smul_conj [Nonempty n] [Field K] {N₁ N₂ : Matrix n n K}
    {Z : (Matrix n n K)ˣ} {c : K} (hN₁ : HasAllEigenvaluesOne N₁) (hN₂ : HasAllEigenvaluesOne N₂)
    (h : N₁ = c • (Z⁻¹.val * N₂ * Z.val)) : c = 1 := by
  have hcard : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hdet₂ : (1 - N₂).det = 0 := by
    have heval := N₂.eval_charpoly 1
    rw [hN₂, map_one, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_pow hcard] at heval
    exact heval.symm
  have hscalar : Matrix.scalar n c = c • (1 : Matrix n n K) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have hmat : Matrix.scalar n c - N₁ = c • (Z⁻¹.val * (1 - N₂) * Z.val) := by
    rw [h, hscalar, ← smul_sub]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  have heval₁ := N₁.eval_charpoly c
  rw [hN₁, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    hmat, det_smul, det_mul, det_mul, hdet₂, mul_zero, zero_mul, mul_zero] at heval₁
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero heval₁)

end Field

end EigenvalueOne

/-! ### The $3 \times 3$ Unipotent $w$-Defining Pair $(P, Q)$ over `FreeAlgebra K (Fin 2)` -/

section UnipotentWDef

/-- First component `P` of the $3 \times 3$ unipotent wildness-defining pair over
`FreeAlgebra K (Fin 2)`, equal to the upper unitriangular Jordan block with ones on the diagonal
and superdiagonal. -/
noncomputable def unipotentWDefP (K : Type*) [CommSemiring K] :
    Matrix (Fin 3) (Fin 3) (FreeAlgebra K (Fin 2)) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 2 => 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.unipotentWDefP`. -/
theorem unipotentWDefP_def (K : Type*) [CommSemiring K] :
    unipotentWDefP K =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 2 => 1
        | _, _ => 0 := by rfl

/-- Decomposition of `Matrix.unipotentWDefP` as `1 + E₀₁ + E₁₂`. -/
theorem unipotentWDefP_eq_one_add_single (K : Type*) [CommSemiring K] :
    unipotentWDefP K = 1 + single 0 1 1 + single 1 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentWDefP]

/-- Second component `Q` of the $3 \times 3$ unipotent wildness-defining pair over
`FreeAlgebra K (Fin 2)`, placing the free generators `FreeAlgebra.ι K 0` and `FreeAlgebra.ι K 1`
on the superdiagonal above the identity diagonal. -/
noncomputable def unipotentWDefQ (K : Type*) [CommSemiring K] :
    Matrix (Fin 3) (Fin 3) (FreeAlgebra K (Fin 2)) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 => 1
    | 0, 1 => FreeAlgebra.ι K 0
    | 1, 2 => FreeAlgebra.ι K 1
    | _, _ => 0

/-- Explicit entrywise formula defining `Matrix.unipotentWDefQ`. -/
theorem unipotentWDefQ_def (K : Type*) [CommSemiring K] :
    unipotentWDefQ K =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 | 1, 1 | 2, 2 => 1
        | 0, 1 => FreeAlgebra.ι K 0
        | 1, 2 => FreeAlgebra.ι K 1
        | _, _ => 0 := by rfl

/-- Decomposition of `Matrix.unipotentWDefQ` as `1 + X E₀₁ + Y E₁₂`. -/
theorem unipotentWDefQ_eq_one_add_single (K : Type*) [CommSemiring K] :
    unipotentWDefQ K =
      1 + single 0 1 (FreeAlgebra.ι K 0) + single 1 2 (FreeAlgebra.ι K 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentWDefQ]

private lemma superdiag_fin_three_cube_eq_zero {R : Type*} [Semiring R] (x y : R) :
    (single (0 : Fin 3) (1 : Fin 3) x + single (1 : Fin 3) (2 : Fin 3) y) ^ 3 = 0 := by
  have hsq :
      (single (0 : Fin 3) (1 : Fin 3) x + single (1 : Fin 3) (2 : Fin 3) y) ^ 2 =
        single (0 : Fin 3) (2 : Fin 3) (x * y) := by
    rw [sq, add_mul, mul_add, mul_add]; simp
  rw [pow_succ _ 2, hsq, mul_add]; simp

private def finThreeProdEquiv (n : Type*) : Fin 3 × n ≃ n ⊕ (n ⊕ n) where
  toFun p :=
    match p.1 with
    | ⟨0, _⟩ => Sum.inl p.2
    | ⟨1, _⟩ => Sum.inr (Sum.inl p.2)
    | ⟨2, _⟩ => Sum.inr (Sum.inr p.2)
  invFun
    | Sum.inl r => (0, r)
    | Sum.inr (Sum.inl r) => (1, r)
    | Sum.inr (Sum.inr r) => (2, r)
  left_inv := fun ⟨i, r⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by rcases x with r | (r | r) <;> rfl

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Evaluating the $3 \times 3$ unipotent pair `(unipotentWDefP K, unipotentWDefQ K)` at any pair
of `n × n` matrices `(M, N)` over a field `K` yields a pair in $E_1(K)$. -/
theorem isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef (M N : Matrix n n K) :
    IsEigenvalueOnePair
      (evalFreeAlgIn M N (unipotentWDefP K), evalFreeAlgIn M N (unipotentWDefQ K)) := by
  rw [isEigenvalueOnePair_iff, hasAllEigenvaluesOne_iff_isNilpotent_sub_one,
    hasAllEigenvaluesOne_iff_isNilpotent_sub_one]
  let φ := evalFreeAlgIn (m := Fin 3) (K := K) M N
  refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩⟩
  · change (φ (unipotentWDefP K) - 1) ^ 3 = 0
    rw [← map_one φ, ← map_sub, ← map_pow, unipotentWDefP_eq_one_add_single,
      add_assoc, add_sub_cancel_left, superdiag_fin_three_cube_eq_zero, map_zero]
  · change (φ (unipotentWDefQ K) - 1) ^ 3 = 0
    rw [← map_one φ, ← map_sub, ← map_pow, unipotentWDefQ_eq_one_add_single,
      add_assoc, add_sub_cancel_left, superdiag_fin_three_cube_eq_zero, map_zero]

/-- The $3 \times 3$ unipotent pair `(unipotentWDefP K, unipotentWDefQ K)` is wildness-defining for
simultaneous similarity: if its evaluations at `(M₁, N₁)` and `(M₂, N₂)` are simultaneously
conjugate by an invertible block matrix `S`, then `(M₁, N₁)` and `(M₂, N₂)` are simultaneously
conjugate by an invertible `n × n` matrix `X`. -/
theorem exists_conj_of_conj_evalFreeAlgIn_unipotentWDef {M₁ N₁ M₂ N₂ : Matrix n n K}
    {S : (Matrix (Fin 3 × n) (Fin 3 × n) K)ˣ}
    (hP : evalFreeAlgIn M₂ N₂ (unipotentWDefP K) =
      S⁻¹.val * evalFreeAlgIn M₁ N₁ (unipotentWDefP K) * S.val)
    (hQ : evalFreeAlgIn M₂ N₂ (unipotentWDefQ K) =
      S⁻¹.val * evalFreeAlgIn M₁ N₁ (unipotentWDefQ K) * S.val) :
    ∃ X : (Matrix n n K)ˣ,
      M₂ = X⁻¹.val * M₁ * X.val ∧ N₂ = X⁻¹.val * N₁ * X.val := by
  let e := Matrix.compAlgEquiv (Fin 3) n K K
  let B : Matrix (Fin 3) (Fin 3) (Matrix n n K) := e.symm S.val
  have hcomm_sub {A₁ A₂ : Matrix (Fin 3 × n) (Fin 3 × n) K} (h : A₂ = S⁻¹.val * A₁ * S.val) :
      (A₁ - 1) * S.val = S.val * (A₂ - 1) := by
    have hmul : S.val * A₂ = A₁ * S.val := by
      rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hmul]
  let U : Matrix (Fin 3) (Fin 3) (Matrix n n K) :=
    single 0 1 (1 : Matrix n n K) + single 1 2 (1 : Matrix n n K)
  have heP (M N : Matrix n n K) : e.symm (evalFreeAlgIn M N (unipotentWDefP K) - 1) = U := by
    let φ := evalFreeAlgIn (m := Fin 3) (K := K) M N
    change e.symm (φ (unipotentWDefP K) - 1) = U
    rw [← map_one φ, ← map_sub, unipotentWDefP_eq_one_add_single, add_assoc,
      add_sub_cancel_left, map_add, evalFreeAlgIn_single_one, evalFreeAlgIn_single_one, map_add]
    exact congr_arg₂ (· + ·) (e.symm_apply_apply _) (e.symm_apply_apply _)
  have heQ (M N : Matrix n n K) :
      e.symm (evalFreeAlgIn M N (unipotentWDefQ K) - 1) =
        single (0 : Fin 3) 1 M + single (1 : Fin 3) 2 N := by
    let φ := evalFreeAlgIn (m := Fin 3) (K := K) M N
    change e.symm (φ (unipotentWDefQ K) - 1) = single 0 1 M + single 1 2 N
    rw [← map_one φ, ← map_sub, unipotentWDefQ_eq_one_add_single, add_assoc,
      add_sub_cancel_left, map_add, evalFreeAlgIn_single_ι_zero, evalFreeAlgIn_single_ι_one,
      map_add]
    exact congr_arg₂ (· + ·) (e.symm_apply_apply _) (e.symm_apply_apply _)
  have hUB : U * B = B * U := by
    have h := congr_arg e.symm (hcomm_sub hP); rwa [map_mul, map_mul, heP, heP] at h
  have hVB :
      (single (0 : Fin 3) 1 M₁ + single (1 : Fin 3) 2 N₁) * B =
        B * (single (0 : Fin 3) 1 M₂ + single (1 : Fin 3) 2 N₂) := by
    have h := congr_arg e.symm (hcomm_sub hQ); rwa [map_mul, map_mul, heQ, heQ] at h
  have hB10 : B 1 0 = 0 := by simpa [U, add_mul, mul_add] using congr_arg (fun M ↦ M 0 0) hUB
  have hB20 : B 2 0 = 0 := by simpa [U, add_mul, mul_add] using congr_arg (fun M ↦ M 1 0) hUB
  have hB11 : B 1 1 = B 0 0 := by simpa [U, add_mul, mul_add] using congr_arg (fun M ↦ M 0 1) hUB
  have hB22 : B 2 2 = B 1 1 := by simpa [U, add_mul, mul_add] using congr_arg (fun M ↦ M 1 2) hUB
  have hM : M₁ * B 0 0 = B 0 0 * M₂ := by
    simpa [add_mul, mul_add, hB11] using congr_arg (fun M ↦ M 0 1) hVB
  have hN : N₁ * B 0 0 = B 0 0 * N₂ := by
    simpa [add_mul, mul_add, hB22, hB11] using congr_arg (fun M ↦ M 1 2) hVB
  let S' : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) K :=
    Matrix.reindexAlgEquiv K K (finThreeProdEquiv n) S.val
  have hS'_unit : IsUnit S' :=
    (Matrix.reindexAlgEquiv K K (finThreeProdEquiv n)).toRingHom.isUnit_map S.isUnit
  let S'₁₂ : Matrix n (n ⊕ n) K := Matrix.of fun r j ↦ S' (Sum.inl r) (Sum.inr j)
  let S'₂₂ : Matrix (n ⊕ n) (n ⊕ n) K := Matrix.of fun i j ↦ S' (Sum.inr i) (Sum.inr j)
  have hS'_blocks : S' = fromBlocks (B 0 0) S'₁₂ 0 S'₂₂ := by
    ext (r | (r | r)) (s | s) <;> first | rfl | exact congr_fun (congr_fun hB10 r) s |
      exact congr_fun (congr_fun hB20 r) s
  rw [hS'_blocks, Matrix.isUnit_fromBlocks_zero₂₁] at hS'_unit
  let X : (Matrix n n K)ˣ := hS'_unit.1.unit
  have hX : X.val = B 0 0 := rfl
  refine ⟨X, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hX, hM, ← Matrix.mul_assoc, ← hX, Units.inv_mul, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hX, hN, ← Matrix.mul_assoc, ← hX, Units.inv_mul, Matrix.one_mul]

end Field

/-- Non-vacuity of `Matrix.IsEigenvalueOnePair`: over every field `K`, the `2 × 2` unipotent
transvections `1 + E₀₁` and `1 + E₁₀` form a non-commuting pair in $E_1(K)$. -/
theorem exists_noncommuting_isEigenvalueOnePair (K : Type*) [Field K] :
    ∃ P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K,
      IsEigenvalueOnePair P ∧ P.1 * P.2 ≠ P.2 * P.1 := by
  let A : Matrix (Fin 2) (Fin 2) K := 1 + single 0 1 1
  let B : Matrix (Fin 2) (Fin 2) K := 1 + single 1 0 1
  refine ⟨(A, B), ?_, ?_⟩
  · rw [isEigenvalueOnePair_iff, hasAllEigenvaluesOne_iff_isNilpotent_sub_one,
      hasAllEigenvaluesOne_iff_isNilpotent_sub_one]
    refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩ <;> simp [A, B, sq]
  · intro hcomm
    have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_arg (fun M ↦ M 0 0) hcomm
    simp [A, B, add_mul, mul_add] at h00

end UnipotentWDef

end Papers.arxiv_2408_04244
