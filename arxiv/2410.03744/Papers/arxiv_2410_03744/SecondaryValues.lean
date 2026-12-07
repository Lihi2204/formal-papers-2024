module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import Mathlib.LinearAlgebra.Matrix.Block

import Papers.arxiv_2410_03744.ConjugateIdentities
import Papers.arxiv_2410_03744.SecondaryPolyFormula
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Secondary Values, Theorem T2, and the Centroid Proposition

Formalization of Section 4.4 ("Secondary values") and the Centroid Proposition of Petr Blaschke's
*Coval description of the boundary of a numerical range and the secondary values of a matrix*
(`arXiv:2410.03744v3`). The Section 5 "Missing case of Theorem T2" analysis lives in
`Papers/arxiv_2410_03744/MissingCaseT2.lean`.

## Main declarations

- `Papers.arxiv_2410_03744.IsSecondaryValue`: secondary-value predicate
  $\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) = 0$, together with conjugate-choice
  independence.
- `Papers.arxiv_2410_03744.blockUpperMatrix`,
  `Papers.arxiv_2410_03744.eval_secondaryPoly_blockUpperMatrix`,
  `Papers.arxiv_2410_03744.theorem_T2_part1`,
  `Papers.arxiv_2410_03744.theorem_T2_part2`:
  resolvent secondary-polynomial recursion for block upper-triangular matrices and `Theorem T2`.
- `Papers.arxiv_2410_03744.secondaryValue_centroid_eq`,
  `Papers.arxiv_2410_03744.secondaryValue_roots_centroid_mem_numericalRange`,
  `Papers.arxiv_2410_03744.secondaryValue_centroid_mem_numericalRange`,
  `Papers.arxiv_2410_03744.secondaryValue_centroid_normal_disproof`:
  trace formula for the secondary-value centroid, proof that the centroid lies in $W(A)$ for
  non-normal matrices of order $n \ge 3$, and counterexample at $A = 0 \in M_3(\mathbb{C})$ when
  $t_1(A) = 0$.

## Source correspondence

- `covalnumrange3rev.tex` §4.4 (`\label{antipoleeq}`, centroid proposition,
  L1954–2063).

## Formalization Notes

- The centroid proposition in §4.4 (L2008–2013) omits the hypothesis $t_1(A) \ne 0$ (i.e., $A$ is
  not normal); for $A = 0 \in M_3(\mathbb{C})$ the secondary polynomial vanishes identically.
  Formalized in `secondaryValue_centroid_normal_disproof` and repaired with `¬ IsStarNormal A` in
  `secondaryValue_centroid_mem_numericalRange`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial
open scoped ComplexOrder

/-! ### Secondary Values (`\label{antipoleeq}`, L1954–1959) -/

section SecondaryValueDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex number `x` is a secondary value of `A` if it is a root of the secondary polynomial
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) = 0$. -/
def IsSecondaryValue (A : Matrix n n ℂ) (x : ℂ) : Prop :=
  (secondaryPoly A (conjugateMatrix A)).eval x = 0

/-- Definitional expansion of `IsSecondaryValue`. -/
theorem isSecondaryValue_def (A : Matrix n n ℂ) (x : ℂ) :
    IsSecondaryValue A x = ((secondaryPoly A (conjugateMatrix A)).eval x = 0) := by
  rfl

/-- Polynomial-evaluation equivalence for `IsSecondaryValue`. -/
theorem isSecondaryValue_eval_iff (A : Matrix n n ℂ) (x : ℂ) :
    IsSecondaryValue A x ↔ (secondaryPoly A (conjugateMatrix A)).eval x = 0 :=
  Iff.rfl

/-- Trace-form simplification of `IsSecondaryValue`. -/
@[simp]
theorem isSecondaryValue_iff (A : Matrix n n ℂ) (x : ℂ) :
    IsSecondaryValue A x ↔
      ((x • (1 : Matrix n n ℂ) - A).adjugate * (Aᴴ - conjugateMatrix A)).trace = 0 := by
  rw [isSecondaryValue_def, eval_secondaryPoly]

/-- `IsSecondaryValue A x` is equivalent to `(secondaryPoly A Abar).eval x = 0` for any
conjugate matrix `Abar` of `A`. -/
theorem isSecondaryValue_iff_of_isConjugateMatrix {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    IsSecondaryValue A x ↔ (secondaryPoly A Abar).eval x = 0 := by
  rw [isSecondaryValue_eval_iff, secondaryPoly_indep (isConjugateMatrix_conjugateMatrix A) hconj]

/-- `IsSecondaryValue A x` holds if and only if `(secondaryPoly A Abar).eval x = 0` for all
matrices `Abar` satisfying `IsConjugateMatrix A Abar`. -/
theorem isSecondaryValue_iff_forall_isConjugateMatrix (A : Matrix n n ℂ) (x : ℂ) :
    IsSecondaryValue A x ↔
      ∀ Abar : Matrix n n ℂ, IsConjugateMatrix A Abar → (secondaryPoly A Abar).eval x = 0 :=
  ⟨fun hx _ hconj ↦ (isSecondaryValue_iff_of_isConjugateMatrix hconj x).mp hx,
    fun h ↦ h (conjugateMatrix A) (isConjugateMatrix_conjugateMatrix A)⟩

end SecondaryValueDef

/-! ### Block Upper-Triangular Matrices and `Theorem T2` (L1960–2004) -/

section TheoremT2

/-- Block upper-triangular matrix
$\begin{pmatrix} \lambda & b^* \\ 0 & D \end{pmatrix}$ on `Fin 1 ⊕ m`. -/
def blockUpperMatrix {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) :
    Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ :=
  Matrix.fromBlocks (!![lam]) (Matrix.of fun _ j ↦ star (b j)) 0 D

/-- Definitional expansion of `blockUpperMatrix`. -/
theorem blockUpperMatrix_def {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) :
    blockUpperMatrix lam b D =
      Matrix.fromBlocks (!![lam]) (Matrix.of fun _ j ↦ star (b j)) 0 D := by
  rfl

@[simp]
theorem blockUpperMatrix_inl_inl {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ)
    (i j : Fin 1) :
    blockUpperMatrix lam b D (Sum.inl i) (Sum.inl j) = lam := by
  rw [blockUpperMatrix_def, Matrix.fromBlocks_apply₁₁, Fin.eq_zero i, Fin.eq_zero j]
  rfl

@[simp]
theorem blockUpperMatrix_inl_inr {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ)
    (i : Fin 1) (j : m) :
    blockUpperMatrix lam b D (Sum.inl i) (Sum.inr j) = star (b j) := by
  rw [blockUpperMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

@[simp]
theorem blockUpperMatrix_inr_inl {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ)
    (i : m) (j : Fin 1) :
    blockUpperMatrix lam b D (Sum.inr i) (Sum.inl j) = 0 := by
  rw [blockUpperMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp]
theorem blockUpperMatrix_inr_inr {m : Type*} (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ)
    (i j : m) :
    blockUpperMatrix lam b D (Sum.inr i) (Sum.inr j) = D i j := by
  rw [blockUpperMatrix_def, Matrix.fromBlocks_apply₂₂]

private lemma isConjugateMatrix_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : n ≃ m) {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    IsConjugateMatrix (reindex e e A) (reindex e e Abar) := by
  classical
  let φ := reindexAlgEquiv ℂ ℂ e
  rw [isConjugateMatrix_iff] at hconj ⊢
  refine ⟨hconj.1.map φ.toRingHom, fun v μ hv ↦ ?_⟩
  have hmulVec (M : Matrix n n ℂ) (w : m → ℂ) (i : n) :
      (M *ᵥ (w ∘ e)) i = (reindex e e M *ᵥ w) (e i) := by
    rw [mulVec, dotProduct, mulVec, dotProduct,
      ← e.sum_comp fun y ↦ (reindex e e M) (e i) y * w y]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [reindex_apply]
  have hv' : A *ᵥ (v ∘ e) = μ • (v ∘ e) := by
    ext i; rw [hmulVec A v i]; exact congrFun hv (e i)
  have hbar' := hconj.2 (v ∘ e) μ hv'
  ext j
  have hj := congrFun hbar' (e.symm j)
  rw [hmulVec Abar v (e.symm j), e.apply_symm_apply] at hj
  simpa using hj

private lemma trace_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : n ≃ m) (M : Matrix n n ℂ) : (reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
  exact e.symm.sum_comp fun i ↦ M i i

private lemma reindex_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    (e : n ≃ m) : reindex e e (1 : Matrix n n ℂ) = 1 := by
  ext i j; simp [reindex_apply, Matrix.one_apply]

private lemma reindex_mul {m n : Type*} [Fintype m] [Fintype n]
    (e : n ≃ m) (M N : Matrix n n ℂ) :
    reindex e e (M * N) = reindex e e M * reindex e e N := by
  classical
  exact (reindexAlgEquiv ℂ ℂ e).map_mul M N

private lemma reindex_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : n ≃ m) (M : Matrix n n ℂ) (k : ℕ) :
    reindex e e (M ^ k) = (reindex e e M) ^ k :=
  (reindexAlgEquiv ℂ ℂ e).map_pow M k

private lemma reindex_aeval {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : n ≃ m) (M : Matrix n n ℂ) (p : Polynomial ℂ) :
    reindex e e (Polynomial.aeval M p) = Polynomial.aeval (reindex e e M) p := by
  change (reindexAlgEquiv ℂ ℂ e).toAlgHom (Polynomial.aeval M p) =
    Polynomial.aeval ((reindexAlgEquiv ℂ ℂ e).toAlgHom M) p
  exact (Polynomial.aeval_algHom_apply (reindexAlgEquiv ℂ ℂ e).toAlgHom M p).symm

private lemma isUpperTriangular_conj_aeval {m : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder m] {M U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ)
    (hT : (star U * M * U).IsUpperTriangular) (p : Polynomial ℂ) :
    (star U * Polynomial.aeval M p * U).IsUpperTriangular := by
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUr : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  let e : Matrix m m ℂ ≃ₐ[ℂ] Matrix m m ℂ :=
    { toFun := fun N ↦ star U * N * U
      invFun := fun N ↦ U * N * star U
      left_inv := fun N ↦ by
        calc U * (star U * N * U) * star U
            = (U * star U) * N * (U * star U) := by simp only [Matrix.mul_assoc]
          _ = N := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun N ↦ by
        calc star U * (U * N * star U) * U
            = (star U * U) * N * (star U * U) := by simp only [Matrix.mul_assoc]
          _ = N := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun N₁ N₂ ↦ by
        calc star U * (N₁ * N₂) * U
            = (star U * N₁) * (U * star U) * (N₂ * U) := by
              rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (star U * N₁ * U) * (star U * N₂ * U) := by simp only [Matrix.mul_assoc]
      map_add' := fun N₁ N₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUU] }
  rw [show star U * Polynomial.aeval M p * U = e.toAlgHom (Polynomial.aeval M p) from rfl,
    ← Polynomial.aeval_algHom_apply e.toAlgHom M p]
  change Polynomial.aeval (star U * M * U) p ∈ Matrix.blockTriangularSubalgebra ℂ ℂ id
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hT)
    (Polynomial.aeval_mem_adjoin_singleton ℂ (star U * M * U))

private lemma fin_one_mat_eq_smul_one (c : ℂ) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℂ) = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]

private lemma star_dotProduct_mulVec_comm {m : Type*} [Fintype m] (M : Matrix m m ℂ)
    (u v : m → ℂ) :
    star (star (M *ᵥ u) ⬝ᵥ v) = star v ⬝ᵥ M *ᵥ u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_self_ne_zero {m : Type*} [Fintype m] {c : m → ℂ} (hc : c ≠ 0) :
    star c ⬝ᵥ c ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hsum : star c ⬝ᵥ c = ((∑ j : m, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [hsum, Complex.ofReal_ne_zero]
  have hpos : 0 < ∑ j : m, ‖c j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact hpos.ne'

private lemma trace_adjugate_x_sub_blockUpper_mul_conjTranspose {m : Type*} [Fintype m]
    [DecidableEq m] (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) {x : ℂ}
    (hxl : x ≠ lam) (hxD : D.charpoly.eval x ≠ 0) :
    let A := blockUpperMatrix lam b D
    ((x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A).adjugate * Aᴴ).trace =
      (x • (1 : Matrix m m ℂ) - D).det * star lam +
        (star b ⬝ᵥ (x • (1 : Matrix m m ℂ) - D).adjugate *ᵥ b) +
        (x - lam) * ((x • (1 : Matrix m m ℂ) - D).adjugate * Dᴴ).trace := by
  intro A
  let R : Matrix (Fin 1) m ℂ := Matrix.of fun _ j ↦ star (b j)
  let M : Matrix m m ℂ := x • (1 : Matrix m m ℂ) - D
  let K : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ :=
    x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A
  have hK_eq : K = Matrix.fromBlocks ((x - lam) • 1) (-R) 0 M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [K, A, M, Fin.eq_zero i, Fin.eq_zero j]
    · simp [K, A, R]
    · simp [K, A]
    · by_cases hij : i = j <;> simp [K, A, M, hij]
  have hM_det : M.det ≠ 0 := by
    rwa [show M.det = D.charpoly.eval x by
      rw [Matrix.eval_charpoly]; congr 1; ext i j
      by_cases hij : i = j <;> simp [M, hij]]
  have hK_det : K.det = (x - lam) * M.det := by
    rw [hK_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
      pow_one, mul_one]
  have hK_unit : IsUnit K.det := (hK_det ▸ mul_ne_zero (sub_ne_zero.mpr hxl) hM_det).isUnit
  let X : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ :=
    Matrix.fromBlocks (M.det • 1) (R * M.adjugate) 0 ((x - lam) • M.adjugate)
  have hKX : K * X = K.det • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) := by
    rw [hK_det, hK_eq, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    congr 1
    · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_smul, add_neg_cancel]; simp
    · simp
    · rw [Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  have hadj : K.adjugate = X := by
    have h1 : K⁻¹ * (K * K.adjugate) = K⁻¹ * (K * X) := by rw [Matrix.mul_adjugate, hKX]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul K hK_unit,
      Matrix.one_mul, Matrix.one_mul] at h1
  have hAstar : Aᴴ = Matrix.fromBlocks (star lam • 1) 0 Rᴴ Dᴴ := by
    rw [show A = Matrix.fromBlocks (!![lam]) R 0 D from blockUpperMatrix_def lam b D,
      Matrix.fromBlocks_conjTranspose]
    congr 1
    · ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
    · simp
  rw [show (x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A).adjugate * Aᴴ = X * Aᴴ from
      by rw [← hadj], hAstar, Matrix.fromBlocks_multiply]
  simp only [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.diag_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add]
  have h00_a : ((M.det • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (star lam • 1)) 0 0 =
      M.det * star lam := by
    simp [mul_comm]
  have h00_b : ((R * M.adjugate) * Rᴴ) 0 0 = star b ⬝ᵥ M.adjugate *ᵥ b := by
    simp only [Matrix.mul_apply, R, conjTranspose_apply, Matrix.of_apply, star_star, dotProduct,
      mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr2 : ∑ i : m, (((x - lam) • M.adjugate) * Dᴴ) i i =
      (x - lam) * ∑ i : m, (M.adjugate * Dᴴ) i i := by
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  have htr_rhs : ((x • (1 : Matrix m m ℂ) - D).adjugate * Dᴴ).trace =
      ∑ i : m, (M.adjugate * Dᴴ) i i := rfl
  rw [h00_a, h00_b, htr2, ← htr_rhs]

private lemma trace_adjugate_x_sub_reindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : n ≃ m) (M Mbar : Matrix n n ℂ) (x : ℂ) :
    ((x • (1 : Matrix n n ℂ) - M).adjugate * Mbar).trace =
      ((x • (1 : Matrix m m ℂ) - reindex e e M).adjugate * reindex e e Mbar).trace := by
  rw [← trace_reindex e]
  congr 1
  rw [reindex_mul, ← Matrix.adjugate_reindex]
  congr 2
  ext i j; by_cases hij : i = j <;> simp [reindex_apply, hij]

private lemma trace_adjugate_x_sub_blockUpper_mul_conjugateMatrix {m : Type*} [Fintype m]
    [DecidableEq m] (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) {x : ℂ}
    (hxl : x ≠ lam) (hxD : D.charpoly.eval x ≠ 0) :
    let A := blockUpperMatrix lam b D
    ((x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A).adjugate * conjugateMatrix A).trace =
      (x • (1 : Matrix m m ℂ) - D).det * star lam +
        (x - lam) * ((x • (1 : Matrix m m ℂ) - D).adjugate * conjugateMatrix D).trace := by
  intro A
  set N := Fintype.card m
  let e : m ≃ Fin N := Fintype.equivFin m
  let D' : Matrix (Fin N) (Fin N) ℂ := reindex e e D
  let Dbar' : Matrix (Fin N) (Fin N) ℂ := reindex e e (conjugateMatrix D)
  obtain ⟨U, hU, hTD⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular D'
  have hTDbar : (star U * Dbar' * U).IsUpperTriangular := by
    have hDbar' : Dbar' = Polynomial.aeval D' (conjugatePoly D) := by
      dsimp only [Dbar', D']
      rw [conjugateMatrix_def, reindex_aeval]
    rw [hDbar']
    exact isUpperTriangular_conj_aeval hU hTD _
  let E1 : Fin 1 ⊕ m ≃ Fin 1 ⊕ Fin N := Equiv.sumCongr (Equiv.refl (Fin 1)) e
  let E : Fin 1 ⊕ m ≃ Fin (1 + N) := E1.trans finSumFinEquiv
  let A' : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin N) ℂ := reindex E1 E1 A
  let A_fin : Matrix (Fin (1 + N)) (Fin (1 + N)) ℂ := reindex E E A
  let Abar_fin : Matrix (Fin (1 + N)) (Fin (1 + N)) ℂ := reindex E E (conjugateMatrix A)
  let V0 : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin N) ℂ := Matrix.fromBlocks 1 0 0 U
  let W : Matrix (Fin (1 + N)) (Fin (1 + N)) ℂ :=
    reindex finSumFinEquiv finSumFinEquiv V0
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hW_mem : W ∈ unitaryGroup (Fin (1 + N)) ℂ := by
    rw [mem_unitaryGroup_iff]
    have hV0_star : star V0 = Matrix.fromBlocks 1 0 0 (star U) := by
      rw [star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]; simp [star_eq_conjTranspose]
    have hV0_right : V0 * star V0 = 1 := by
      rw [hV0_star, Matrix.fromBlocks_multiply]
      simp [hU_right, ← Matrix.fromBlocks_one]
    have hWstar : star W = reindex finSumFinEquiv finSumFinEquiv (star V0) := by
      ext i j; simp [W, star_eq_conjTranspose, reindex_apply]
    rw [hWstar, ← reindex_mul, hV0_right, reindex_one]
  let Rb : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ j ↦ star (b (e.symm j))
  have hA'_eq : A' = Matrix.fromBlocks (!![lam]) Rb 0 D' := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [A', E1, A, Fin.eq_zero i, Fin.eq_zero j, reindex_apply]
    · simp [A', E1, A, Rb, reindex_apply]
    · simp [A', E1, A, reindex_apply]
    · simp [A', E1, D', A, reindex_apply]
  have hT_blk : star V0 * A' * V0 =
      Matrix.fromBlocks (!![lam]) (Rb * U) 0 (star U * D' * U) := by
    have hV0star : star V0 = Matrix.fromBlocks 1 0 0 (star U) := by
      rw [star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]; simp [star_eq_conjTranspose]
    rw [hV0star, hA'_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hW_conj : star W * A_fin * W =
      reindex finSumFinEquiv finSumFinEquiv (star V0 * A' * V0) := by
    have hWstar : star W = reindex finSumFinEquiv finSumFinEquiv (star V0) := by
      ext i j; simp [W, star_eq_conjTranspose, reindex_apply]
    have hA_fin_eq : A_fin = reindex finSumFinEquiv finSumFinEquiv A' := by
      ext i j; simp [A_fin, A', E, E1, reindex_apply]
    rw [hWstar, hA_fin_eq, ← reindex_mul, ← reindex_mul]
  have hTA : (star W * A_fin * W).IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    rw [hW_conj, reindex_apply, submatrix_apply, hT_blk]
    rcases hj : finSumFinEquiv.symm j with c1 | c2 <;>
      rcases hi : finSumFinEquiv.symm i with a1 | a2
    · have hij : j = i := finSumFinEquiv.symm.injective (hj ▸ hi ▸ by
        simp [Fin.eq_zero c1, Fin.eq_zero a1])
      exact absurd hij hji'.ne
    · simp
    · have hj' : j = finSumFinEquiv (Sum.inr c2) := finSumFinEquiv.symm_apply_eq.mp hj
      have hi' : i = finSumFinEquiv (Sum.inl a1) := finSumFinEquiv.symm_apply_eq.mp hi
      have h1 : finSumFinEquiv (Sum.inr c2) < finSumFinEquiv (Sum.inl a1) := by
        rwa [← hj', ← hi']
      rw [Fin.lt_def] at h1
      simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
        Fin.val_castAdd] at h1
      have ha1 : (a1 : ℕ) < 1 := a1.isLt
      omega
    · have h1 : finSumFinEquiv (Sum.inr c2 : Fin 1 ⊕ Fin N) <
          finSumFinEquiv (Sum.inr a2 : Fin 1 ⊕ Fin N) := by
        rw [← hj, ← hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hji'
      rw [Fin.lt_def] at h1
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, add_lt_add_iff_left] at h1
      rw [Matrix.fromBlocks_apply₂₂]
      exact hTD (Fin.lt_def.mpr h1)
  have hTAbar : (star W * Abar_fin * W).IsUpperTriangular := by
    have hAbar_fin : Abar_fin = Polynomial.aeval A_fin (conjugatePoly A) := by
      dsimp only [Abar_fin, A_fin]
      rw [conjugateMatrix_def, reindex_aeval]
    rw [hAbar_fin]
    exact isUpperTriangular_conj_aeval hW_mem hTA _
  have hD'_char : D'.charpoly.eval x ≠ 0 := by
    rwa [show D'.charpoly = D.charpoly from Matrix.charpoly_reindex e D]
  have hA_det : (x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A).det =
      (x - lam) * (x • (1 : Matrix m m ℂ) - D).det := by
    have hblk : x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A =
        Matrix.fromBlocks (!![x - lam]) (-(Matrix.of fun _ j ↦ star (b j))) 0
          (x • (1 : Matrix m m ℂ) - D) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [A, Fin.eq_zero i, Fin.eq_zero j]
      · simp [A]
      · simp [A]
      · by_cases hij : i = j <;> simp [A, hij]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]; rfl
  have hA_fin_char : A_fin.charpoly.eval x ≠ 0 := by
    rw [Matrix.charpoly_reindex E A, Matrix.eval_charpoly]
    have hsub : x • (1 : Matrix (Fin 1 ⊕ m) (Fin 1 ⊕ m) ℂ) - A = scalar (Fin 1 ⊕ m) x - A := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hsub, hA_det]
    refine mul_ne_zero (sub_ne_zero.mpr hxl) ?_
    rwa [show (x • (1 : Matrix m m ℂ) - D).det = D.charpoly.eval x by
      rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]]
  have hsum_A := trace_adjugate_mul_isConjugateMatrix_eq_sum
    (isConjugateMatrix_reindex E (isConjugateMatrix_conjugateMatrix A))
    hW_mem hTA hTAbar hA_fin_char
  have hsum_D := trace_adjugate_mul_isConjugateMatrix_eq_sum
    (isConjugateMatrix_reindex e (isConjugateMatrix_conjugateMatrix D)) hU hTD hTDbar hD'_char
  have hdiag0 : (star W * A_fin * W) 0 0 = lam := by
    rw [hW_conj, reindex_apply, submatrix_apply, hT_blk]
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + N)) = Sum.inl 0 :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    rw [h0]; simp
  have hdiag_succ (j : Fin N) :
      (star W * A_fin * W) (Fin.natAdd 1 j) (Fin.natAdd 1 j) = (star U * D' * U) j j := by
    rw [hW_conj, reindex_apply, submatrix_apply, hT_blk]
    have hj : finSumFinEquiv.symm (Fin.natAdd 1 j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    rw [hj]; simp
  have hsum_split :
      (∑ i : Fin (1 + N),
        star ((star W * A_fin * W) i i) / (x - (star W * A_fin * W) i i)) =
      star lam / (x - lam) +
        ∑ j : Fin N, star ((star U * D' * U) j j) / (x - (star U * D' * U) j j) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]
    congr 1
    · rw [show Fin.castAdd N (0 : Fin 1) = (0 : Fin (1 + N)) from rfl, hdiag0]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiag_succ j]
  have hdet_Afin : (x • (1 : Matrix (Fin (1 + N)) (Fin (1 + N)) ℂ) - A_fin).det =
      (x - lam) * (x • (1 : Matrix m m ℂ) - D).det := by
    rw [← hA_det, ← det_reindex_self E]
    congr 1; ext i j; by_cases hij : i = j <;> simp [A_fin, reindex_apply, hij]
  have hdet_D' : (x • (1 : Matrix (Fin N) (Fin N) ℂ) - D').det =
      (x • (1 : Matrix m m ℂ) - D).det := by
    rw [← det_reindex_self e]
    congr 1; ext i j; by_cases hij : i = j <;> simp [D', reindex_apply, hij]
  rw [trace_adjugate_x_sub_reindex E A (conjugateMatrix A) x,
    trace_adjugate_x_sub_reindex e D (conjugateMatrix D) x]
  change ((x • (1 : Matrix (Fin (1 + N)) (Fin (1 + N)) ℂ) - A_fin).adjugate * Abar_fin).trace =
    (x • (1 : Matrix m m ℂ) - D).det * star lam +
      (x - lam) * ((x • (1 : Matrix (Fin N) (Fin N) ℂ) - D').adjugate * Dbar').trace
  rw [hsum_A, hsum_D, hsum_split, hdet_Afin, hdet_D']
  dsimp only [D']
  have hxl_ne : x - lam ≠ 0 := sub_ne_zero.mpr hxl
  field_simp [hxl_ne]

/-- **Resolvent recursion for the secondary polynomial (L1976)** of a block upper-triangular
matrix `blockUpperMatrix lam b D`:
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) =
b^* \mathrm{adj}(xI - D) b + (x - \lambda)\,\mathrm{tr}(\mathrm{adj}(xI - D)(D^* - \bar{D}))$. -/
theorem eval_secondaryPoly_blockUpperMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) (x : ℂ) :
    (secondaryPoly (blockUpperMatrix lam b D)
        (conjugateMatrix (blockUpperMatrix lam b D))).eval x =
      (star b ⬝ᵥ (x • (1 : Matrix m m ℂ) - D).adjugate *ᵥ b) +
        (x - lam) * (secondaryPoly D (conjugateMatrix D)).eval x := by
  let P : Polynomial ℂ := secondaryPoly (blockUpperMatrix lam b D)
    (conjugateMatrix (blockUpperMatrix lam b D))
  let Q : Polynomial ℂ :=
    (∑ i : m, ∑ j : m, Polynomial.C (star (b i) * b j) * D.charmatrix.adjugate i j) +
      (Polynomial.X - Polynomial.C lam) * secondaryPoly D (conjugateMatrix D)
  have hQ_eval (y : ℂ) : Q.eval y =
      (star b ⬝ᵥ (y • (1 : Matrix m m ℂ) - D).adjugate *ᵥ b) +
        (y - lam) * (secondaryPoly D (conjugateMatrix D)).eval y := by
    have hev_cm : (Polynomial.evalRingHom y).mapMatrix D.charmatrix =
        y • (1 : Matrix m m ℂ) - D := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    have hadj_eval (i j : m) :
        (y • (1 : Matrix m m ℂ) - D).adjugate i j = (D.charmatrix.adjugate i j).eval y := by
      have h := congrArg (fun M : Matrix m m ℂ ↦ M i j)
        (hev_cm ▸ RingHom.map_adjugate (Polynomial.evalRingHom y) D.charmatrix)
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h.symm
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, dotProduct,
      mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hadj_eval i j]; ring
  have hPQ : P = Q := by
    by_contra hne
    let S : Finset ℂ := insert lam (D.charpoly.roots.toFinset ∪ (P - Q).roots.toFinset)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
    have hyl : y ≠ lam := fun h ↦ hy (Finset.mem_insert_self _ _ |> fun hm ↦ h ▸ hm)
    have hyD : D.charpoly.eval y ≠ 0 := fun h ↦ hy <|
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots D.charpoly_monic.ne_zero).mpr h)))
    have hyPQ : (P - Q).eval y ≠ 0 := fun h ↦ hy <|
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr h)))
    have heq : P.eval y = Q.eval y := by
      rw [hQ_eval y]
      dsimp only [P]
      rw [eval_secondaryPoly, eval_secondaryPoly, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.mul_sub, Matrix.trace_sub,
        trace_adjugate_x_sub_blockUpper_mul_conjTranspose lam b D hyl hyD,
        trace_adjugate_x_sub_blockUpper_mul_conjugateMatrix lam b D hyl hyD]
      ring
    exact hyPQ (by rw [Polynomial.eval_sub, heq, sub_self])
  simpa [P, hQ_eval x] using congrArg (Polynomial.eval x) hPQ

/-- **Theorem T2, Part 1 (L1966)**: in `blockUpperMatrix lam b D`, if `b = 0`, then `lam` is a
secondary value. -/
theorem theorem_T2_part1 {m : Type*} [Fintype m] [DecidableEq m]
    (lam : ℂ) {b : m → ℂ} (hb : b = 0) (D : Matrix m m ℂ) :
    IsSecondaryValue (blockUpperMatrix lam b D) lam := by
  rw [isSecondaryValue_eval_iff, eval_secondaryPoly_blockUpperMatrix, hb]
  simp

/-- **Theorem T2, Part 2 (L1967)**: in `blockUpperMatrix lam b D`, if `lam ∉ D.numericalRange` and
`lam` is a secondary value, then `b = 0`. -/
theorem theorem_T2_part2 {m : Type*} [Fintype m] [DecidableEq m]
    {lam : ℂ} {b : m → ℂ} {D : Matrix m m ℂ}
    (hnot : lam ∉ D.numericalRange)
    (hsec : IsSecondaryValue (blockUpperMatrix lam b D) lam) :
    b = 0 := by
  by_contra hb
  let M : Matrix m m ℂ := lam • (1 : Matrix m m ℂ) - D
  have hM_det : M.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hDv : D *ᵥ v = lam • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    exact hnot (Matrix.mem_numericalRange_of_mulVec_eq_smul hDv hv0)
  let c : m → ℂ := M⁻¹ *ᵥ b
  have hMb : M *ᵥ c = b := by
    dsimp only [c]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det.isUnit, one_mulVec]
  have hc0 : c ≠ 0 := fun hc ↦ hb (by rw [← hMb, hc, mulVec_zero])
  have hadj_b : M.adjugate *ᵥ b = M.det • c := by
    rw [← hMb, mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec]
  rw [isSecondaryValue_eval_iff, eval_secondaryPoly_blockUpperMatrix, sub_self, zero_mul,
    add_zero] at hsec
  change star b ⬝ᵥ M.adjugate *ᵥ b = 0 at hsec
  rw [hadj_b, dotProduct_smul, smul_eq_mul, ← hMb] at hsec
  have hdot : star (M *ᵥ c) ⬝ᵥ c = 0 := (mul_eq_zero.mp hsec).resolve_left hM_det
  have hstar : star c ⬝ᵥ M *ᵥ c = 0 := by
    rw [← star_dotProduct_mulVec_comm, hdot, star_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_eq_zero] at hstar
  have hray : (star c ⬝ᵥ D *ᵥ c) / (star c ⬝ᵥ c) = lam := by
    rw [div_eq_iff (dotProduct_self_ne_zero hc0), hstar]
  exact hnot ((mem_numericalRange_iff_rayleighQuotient D lam).mpr ⟨c, hc0, hray⟩)

end TheoremT2

/-! ### Centroid of Secondary Values and Normal Erratum (L2008–2063) -/

section CentroidProposition

private lemma secondaryPoly_coeff_sub_three {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℂ} (hn : 3 ≤ Fintype.card n) (hconj : IsConjugateMatrix A Abar) :
    (secondaryPoly A Abar).coeff (Fintype.card n - 3) =
      -nonNormalityTrace 1 A Abar * A.trace + nonNormalityTrace 2 A Abar := by
  set N := Fintype.card n
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rw [secondaryPoly_eq_sum hconj, ← Polynomial.lcoeff_apply, map_sum]
  have h1_mem : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h2_mem : 2 ∈ (Finset.Ico 1 N).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Ico.mpr ⟨by decide, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h2_mem]
  have hrest : ∑ j ∈ ((Finset.Ico 1 N).erase 1).erase 2,
      (Polynomial.lcoeff ℂ (N - 3)) (∑ k ∈ Finset.range (N - j),
        Polynomial.C (nonNormalityTrace j A Abar * (-1 : ℂ) ^ k * elemSymm A k) *
          Polynomial.X ^ (N - 1 - j - k)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    have hj' := Finset.mem_erase.mp hj
    have hj'' := Finset.mem_erase.mp hj'.2
    have hj_ge := (Finset.mem_Ico.mp hj''.2).1
    have hj_lt := (Finset.mem_Ico.mp hj''.2).2
    have hk_lt := Finset.mem_range.mp hk
    exact ite_eq_right_iff.mpr (by omega)
  have h1_term : (Polynomial.lcoeff ℂ (N - 3)) (∑ k ∈ Finset.range (N - 1),
      Polynomial.C (nonNormalityTrace 1 A Abar * (-1 : ℂ) ^ k * elemSymm A k) *
        Polynomial.X ^ (N - 1 - 1 - k)) = -nonNormalityTrace 1 A Abar * A.trace := by
    rw [map_sum, Finset.sum_eq_single 1]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, pow_one, elemSymm_one]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; ring
    · intro k hk hk1
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr (by rw [Finset.mem_range] at hk; omega)
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  have h2_term : (Polynomial.lcoeff ℂ (N - 3)) (∑ k ∈ Finset.range (N - 2),
      Polynomial.C (nonNormalityTrace 2 A Abar * (-1 : ℂ) ^ k * elemSymm A k) *
        Polynomial.X ^ (N - 1 - 2 - k)) = nonNormalityTrace 2 A Abar := by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, pow_zero, mul_one,
        elemSymm_zero]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    · intro k hk hk0
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr (by rw [Finset.mem_range] at hk; omega)
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  rw [hrest, add_zero, h1_term, h2_term]

private lemma sum_roots_eq_of_splits {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    P.coeff (P.natDegree - 1) = -P.leadingCoeff * P.roots.sum := by
  have hc := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
    (Nat.sub_le P.natDegree 1)
  rw [show P.natDegree - (P.natDegree - 1) = 1 by omega, pow_one] at hc
  simp only [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map,
    Function.comp_def, Multiset.prod_singleton, Multiset.map_id'] at hc
  rw [hc]; ring

private lemma roots_sum_secondaryPoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℂ} (hn : 3 ≤ Fintype.card n) (hnot : ¬ IsStarNormal A)
    (hconj : IsConjugateMatrix A Abar) :
    (secondaryPoly A Abar).roots.sum =
      A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar := by
  have hP_deg : (secondaryPoly A Abar).natDegree = Fintype.card n - 2 :=
    secondaryPoly_natDegree_eq (by omega) hconj hnot
  have hP_lc : (secondaryPoly A Abar).leadingCoeff = nonNormalityTrace 1 A Abar := by
    rw [Polynomial.leadingCoeff, hP_deg, secondaryPoly_coeff_top (by omega) hconj,
      nonNormalityTrace_one_eq_normalityDepartureSq hconj]
  have ht1_ne : nonNormalityTrace 1 A Abar ≠ 0 :=
    mt (nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj).mp hnot
  have hvieta := sum_roots_eq_of_splits (P := secondaryPoly A Abar) (by omega)
  rw [hP_deg, hP_lc, show Fintype.card n - 2 - 1 = Fintype.card n - 3 by omega,
    secondaryPoly_coeff_sub_three hn hconj] at hvieta
  apply mul_left_cancel₀ (neg_ne_zero.mpr ht1_ne)
  calc
    -nonNormalityTrace 1 A Abar * (secondaryPoly A Abar).roots.sum
        = -nonNormalityTrace 1 A Abar * A.trace + nonNormalityTrace 2 A Abar := hvieta.symm
    _ = -nonNormalityTrace 1 A Abar *
          (A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar) := by
        field_simp [ht1_ne]; ring

/-- **Centroid trace formula (L2017)**: for any non-normal complex matrix $A$ of size $n \ge 3$
with secondary values $\chi_1, \dots, \chi_{n-2}$,
$\frac{1}{n-2}\sum_{j=1}^{n-2} \chi_j =
\frac{1}{n-2}\left(\mathrm{tr}(A) - \frac{t_2(A)}{t_1(A)}\right)$. -/
theorem secondaryValue_centroid_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℂ} (hn : 3 ≤ Fintype.card n) (hnot : ¬ IsStarNormal A)
    (hconj : IsConjugateMatrix A Abar)
    {χ : Fin (Fintype.card n - 2) → ℂ}
    (hχ : (secondaryPoly A (conjugateMatrix A)).roots = Finset.univ.val.map χ) :
    (∑ j : Fin (Fintype.card n - 2), χ j) / (Fintype.card n - 2 : ℂ) =
      (A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar) /
        (Fintype.card n - 2 : ℂ) := by
  have hsum : ∑ j : Fin (Fintype.card n - 2), χ j = (secondaryPoly A Abar).roots.sum := by
    rw [secondaryPoly_indep hconj (isConjugateMatrix_conjugateMatrix A), hχ,
      ← Finset.sum_eq_multiset_sum]
  rw [hsum, roots_sum_secondaryPoly_eq hn hnot hconj]

private def centroidVec {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ) (j k l : Fin N) : Fin N → ℂ :=
  Pi.single j (T k l) + Pi.single k (-T j l) + Pi.single l (T j k)

private lemma single_dotProduct {N : ℕ} (i : Fin N) (a : ℂ) (f : Fin N → ℂ) :
    Pi.single i a ⬝ᵥ f = a * f i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private lemma centroidVec_dot_self {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    {j k l : Fin N} (hjk : j < k) (hkl : k < l) :
    star (centroidVec T j k l) ⬝ᵥ centroidVec T j k l =
      ((‖T k l‖ ^ 2 + ‖T j l‖ ^ 2 + ‖T j k‖ ^ 2 : ℝ) : ℂ) := by
  have hjl : j < l := hjk.trans hkl
  have hst : star (centroidVec T j k l) =
      Pi.single j (star (T k l)) + Pi.single k (-star (T j l)) + Pi.single l (star (T j k)) := by
    simp only [centroidVec, star_add, Pi.star_single, star_neg]
  rw [hst, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  simp only [centroidVec, Pi.add_apply, Pi.single_apply, hjk.ne, hjk.ne', hjl.ne, hjl.ne',
    hkl.ne, hkl.ne', ↓reduceIte, add_zero, zero_add, neg_mul_neg, complex_star_mul_self]
  push_cast; ring

private lemma centroidVec_dot_mulVec {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsUpperTriangular) {j k l : Fin N} (hjk : j < k) (hkl : k < l) :
    star (centroidVec T j k l) ⬝ᵥ T *ᵥ centroidVec T j k l =
      T j j * ((‖T k l‖ ^ 2 : ℝ) : ℂ) + T k k * ((‖T j l‖ ^ 2 : ℝ) : ℂ) +
        T l l * ((‖T j k‖ ^ 2 : ℝ) : ℂ) - T j k * T k l * star (T j l) := by
  have hjl : j < l := hjk.trans hkl
  have hst : star (centroidVec T j k l) =
      Pi.single j (star (T k l)) + Pi.single k (-star (T j l)) + Pi.single l (star (T j k)) := by
    simp only [centroidVec, star_add, Pi.star_single, star_neg]
  have hmulVec (r : Fin N) :
      (T *ᵥ centroidVec T j k l) r = T r j * T k l - T r k * T j l + T r l * T j k := by
    simp only [centroidVec, mulVec_add, mulVec_single, Pi.add_apply, Pi.smul_apply,
      op_smul_eq_mul, Matrix.col_apply]
    ring
  rw [hst, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct,
    hmulVec j, hmulVec k, hmulVec l, hT hjk, hT hjl, hT hkl]
  calc
    star (T k l) * (T j j * T k l - T j k * T j l + T j l * T j k) +
        -star (T j l) * (0 * T k l - T k k * T j l + T k l * T j k) +
        star (T j k) * (0 * T k l - 0 * T j l + T l l * T j k)
        = T j j * (star (T k l) * T k l) + T k k * (star (T j l) * T j l) +
            T l l * (star (T j k) * T j k) - T j k * T k l * star (T j l) := by ring
    _ = _ := by simp only [complex_star_mul_self]

private lemma sum_triple_split {N : ℕ} (w : Fin N → ℂ) (f : Fin N → Fin N → ℂ) :
    let S₃ : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
    let S₂ : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    ∑ t ∈ S₃, (w t.1 * f t.2.1 t.2.2 + w t.2.1 * f t.1 t.2.2 + w t.2.2 * f t.1 t.2.1) =
      (∑ i : Fin N, w i) * (∑ p ∈ S₂, f p.1 p.2) -
        ∑ p ∈ S₂, (w p.1 + w p.2) * f p.1 p.2 := by
  intro S₃ S₂
  have hS₃ (g : Fin N → Fin N → Fin N → ℂ) :
      ∑ t ∈ S₃, g t.1 t.2.1 t.2.2 =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, if a < b ∧ b < c then g a b c else 0 := by
    simp only [S₃, Finset.sum_filter, Fintype.sum_prod_type]
  have hS₂ (g : Fin N → Fin N → ℂ) :
      ∑ p ∈ S₂, g p.1 p.2 = ∑ a : Fin N, ∑ b : Fin N, if a < b then g a b else 0 := by
    simp only [S₂, Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∑ t ∈ S₃, w t.1 * f t.2.1 t.2.2 =
      ∑ i : Fin N, ∑ p ∈ S₂, if i < p.1 then w i * f p.1 p.2 else 0 := by
    rw [hS₃ (fun a b c ↦ w a * f b c)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS₂ (fun a b ↦ if i < a then w i * f a b else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : i < a <;> by_cases h2 : a < b <;> simp [h1, h2]
  have h2 : ∑ t ∈ S₃, w t.2.1 * f t.1 t.2.2 =
      ∑ i : Fin N, ∑ p ∈ S₂, if p.1 < i ∧ i < p.2 then w i * f p.1 p.2 else 0 := by
    rw [hS₃ (fun a b c ↦ w b * f a c), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS₂ (fun a b ↦ if a < i ∧ i < b then w i * f a b else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a < i <;> by_cases hb : i < b
    · simp [ha, hb, ha.trans hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have h3 : ∑ t ∈ S₃, w t.2.2 * f t.1 t.2.1 =
      ∑ i : Fin N, ∑ p ∈ S₂, if p.2 < i then w i * f p.1 p.2 else 0 := by
    rw [hS₃ (fun a b c ↦ w c * f a b)]
    simp_rw [Finset.sum_comm (s := Finset.univ) (f := fun b c ↦
      if _ < b ∧ b < c then w c * f _ b else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS₂ (fun a b ↦ if b < i then w i * f a b else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : a < b <;> by_cases h2 : b < i <;> simp [h1, h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := S₂)]
  have hpart (p : Fin N × Fin N) (hp : p ∈ S₂) :
      (∑ i : Fin N, ((if i < p.1 then w i * f p.1 p.2 else 0) +
        (if p.1 < i ∧ i < p.2 then w i * f p.1 p.2 else 0) +
        (if p.2 < i then w i * f p.1 p.2 else 0))) =
      ((∑ i : Fin N, w i) - (w p.1 + w p.2)) * f p.1 p.2 := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hsplit (i : Fin N) :
        (if i < p.1 then w i * f p.1 p.2 else 0) +
          (if p.1 < i ∧ i < p.2 then w i * f p.1 p.2 else 0) +
          (if p.2 < i then w i * f p.1 p.2 else 0) =
        (w i - (if i = p.1 then w i else 0) - (if i = p.2 then w i else 0)) * f p.1 p.2 := by
      rcases lt_trichotomy i p.1 with hlt1 | rfl | hgt1
      · have h2 : i < p.2 := hlt1.trans hlt
        simp [hlt1, hlt1.ne, hlt1.not_gt, h2.ne, h2.not_gt]
      · simp [hlt.ne, hlt.not_gt]
      · rcases lt_trichotomy i p.2 with hlt2 | rfl | hgt2
        · simp [hgt1, hgt1.ne', hgt1.not_gt, hlt2, hlt2.ne, hlt2.not_gt]
        · simp [hlt, hlt.ne', hlt.not_gt]
        · simp [hgt1, hgt1.ne', hgt1.not_gt, hgt2, hgt2.ne', hgt2.not_gt]
    simp_rw [hsplit, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, sub_sub]
  rw [Finset.sum_congr rfl hpart]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma nonNormalityTrace_one_upperTriangular {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsUpperTriangular) :
    nonNormalityTrace 1 T (conjugateMatrix T) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
  have hconj := isConjugateMatrix_conjugateMatrix T
  have hcp : T.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (T i i)) := by
    simpa using Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular
      (A := T) (U := 1) (one_mem _) (by simpa using hT)
  have hroots : T.charpoly.roots = Finset.univ.val.map (fun i : Fin N ↦ T i i) := by
    rw [hcp, Finset.prod_eq_multiset_prod, show (Finset.univ.val.map fun i : Fin N ↦
        Polynomial.X - Polynomial.C (T i i)) =
        (Finset.univ.val.map fun i : Fin N ↦ T i i).map
          (fun z ↦ Polynomial.X - Polynomial.C z) by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [nonNormalityTrace_def, pow_one, Matrix.mul_sub, Matrix.trace_sub,
    trace_mul_isConjugateMatrix hconj, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  have hTT : (T * Tᴴ).trace = ∑ i : Fin N, ∑ j : Fin N, ((‖T i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [conjTranspose_apply, complex_mul_star_self]
  have hsq : ∑ x : Fin N, ((fun lam ↦ lam * star lam) ∘ fun i ↦ T i i) x =
      ∑ i : Fin N, ((‖T i i‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ complex_mul_star_self (T i i)
  rw [hTT, hsq,
    show (∑ i : Fin N, ∑ j : Fin N, ((‖T i j‖ ^ 2 : ℝ) : ℂ)) =
      ∑ p : Fin N × Fin N, ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) from
      (Fintype.sum_prod_type fun p : Fin N × Fin N ↦ ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ)).symm]
  have hsplit : ∑ p : Fin N × Fin N, ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ)) +
      ∑ i : Fin N, ((‖T i i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only
    have hrow (i : Fin N) : ∑ j : Fin N, ((‖T i j‖ ^ 2 : ℝ) : ℂ) =
        (∑ j : Fin N, if i < j then ((‖T i j‖ ^ 2 : ℝ) : ℂ) else 0) +
          ((‖T i i‖ ^ 2 : ℝ) : ℂ) := by
      have hite (j : Fin N) : ((‖T i j‖ ^ 2 : ℝ) : ℂ) =
          (if i < j then ((‖T i j‖ ^ 2 : ℝ) : ℂ) else 0) +
          (if j = i then ((‖T i i‖ ^ 2 : ℝ) : ℂ) else 0) := by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hij.ne']
        · simp
        · simp [hji.not_gt, hji.ne, hT hji]
      rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib]
  rw [hsplit, add_sub_cancel_right]

private lemma nonNormalityTrace_two_upperTriangular {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsUpperTriangular) :
    nonNormalityTrace 2 T (conjugateMatrix T) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (T p.1 p.1 + T p.2 p.2) * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        T t.1 t.2.1 * T t.2.1 t.2.2 * star (T t.1 t.2.2) := by
  have hconj := isConjugateMatrix_conjugateMatrix T
  have hcp : T.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (T i i)) := by
    simpa using Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular
      (A := T) (U := 1) (one_mem _) (by simpa using hT)
  have hroots : T.charpoly.roots = Finset.univ.val.map (fun i : Fin N ↦ T i i) := by
    rw [hcp, Finset.prod_eq_multiset_prod, show (Finset.univ.val.map fun i : Fin N ↦
        Polynomial.X - Polynomial.C (T i i)) =
        (Finset.univ.val.map fun i : Fin N ↦ T i i).map
          (fun z ↦ Polynomial.X - Polynomial.C z) by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
    trace_pow_mul_isConjugateMatrix hconj 2, hroots, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]
  let g : Fin N → Fin N → Fin N → ℂ := fun j k l ↦ T j k * T k l * star (T j l)
  have hTT : (T ^ 2 * Tᴴ).trace = ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, g j k l := by
    rw [Matrix.trace, pow_two]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  have hg_split (j k l : Fin N) : g j k l =
      (if j = k ∧ k = l then g j k l else 0) + (if j = k ∧ k < l then g j k l else 0) +
      (if j < k ∧ k = l then g j k l else 0) + (if j < k ∧ k < l then g j k l else 0) := by
    rcases lt_trichotomy j k with hjk | hjkeq | hkj <;>
      rcases lt_trichotomy k l with hkl | hkleq | hlk
    · simp [hjk, hjk.ne, hkl, hkl.ne]
    · subst hkleq; simp [hjk, hjk.ne]
    · simp [g, hT hlk, hjk.ne, hlk.ne', hlk.not_gt]
    · subst hjkeq; simp [hkl, hkl.ne]
    · subst hjkeq; subst hkleq; simp
    · subst hjkeq; simp [g, hT hlk, hlk.ne', hlk.not_gt]
    · simp [g, hT hkj, hkj.ne', hkj.not_gt]
    · subst hkleq; simp [g, hT hkj, hkj.ne', hkj.not_gt]
    · simp [g, hT hkj, hkj.ne', hkj.not_gt]
  have hS_eq : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j = k ∧ k = l then g j k l else 0) =
      ∑ x : Fin N, ((fun lam ↦ lam ^ 2 * star lam) ∘ fun i ↦ T i i) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [g, pow_two]
      · intro l _ hlj
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hlj
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hkj
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hS_12 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j = k ∧ k < l then g j k l else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        T p.1 p.1 * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hjl : j < l
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hjl⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hjl h]
        dsimp only [g]; rw [mul_assoc, complex_mul_star_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hjl,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjl]
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hkj
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hS_23 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j < k ∧ k = l then g j k l else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        T p.2 p.2 * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · by_cases hjk : j < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hjk, rfl⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
        dsimp only [g]
        rw [mul_right_comm, complex_mul_star_self, mul_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    · intro l _ hlk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hlk
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have hS_3 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j < k ∧ k < l then g j k l else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        g t.1 t.2.1 t.2.2 := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit_sum : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, g j k l =
      (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if j = k ∧ k = l then g j k l else 0) +
      (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if j = k ∧ k < l then g j k l else 0) +
      (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if j < k ∧ k = l then g j k l else 0) +
      (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if j < k ∧ k < l then g j k l else 0) := by
    calc
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, g j k l
          = ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ((if j = k ∧ k = l then g j k l else 0) +
              (if j = k ∧ k < l then g j k l else 0) +
              (if j < k ∧ k = l then g j k l else 0) +
              (if j < k ∧ k < l then g j k l else 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun l _ ↦ hg_split j k l
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hTT, hsplit_sum, hS_eq, hS_12, hS_23, hS_3]
  have hcomb : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      T p.1 p.1 * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        T p.2 p.2 * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (T p.1 p.1 + T p.2 p.2) * ((‖T p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [← hcomb]; ring

private lemma nonNormalityTrace_eq_of_schur {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {U : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ}
    (hU : U ∈ unitaryGroup (Fin (Fintype.card n)) ℂ) (k : ℕ) :
    let e := Fintype.equivFin n
    let T := star U * reindex e e A * U
    nonNormalityTrace k A (conjugateMatrix A) = nonNormalityTrace k T (conjugateMatrix T) := by
  intro e T
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hpow : star U * (reindex e e A) ^ k * U = T ^ k := by
    induction k with
    | zero => simp [hU_left]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [T, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
  have hT_star : Tᴴ = star U * (reindex e e A)ᴴ * U := by
    simp [T, star_eq_conjTranspose, Matrix.mul_assoc]
  have htr_AH : (A ^ k * Aᴴ).trace = (T ^ k * Tᴴ).trace := by
    calc
      (A ^ k * Aᴴ).trace = (reindex e e (A ^ k * Aᴴ)).trace := (trace_reindex e _).symm
      _ = ((reindex e e A) ^ k * (reindex e e A)ᴴ).trace := by
            congr 1
            rw [reindex_mul, reindex_pow]
            congr 1
      _ = (star U * ((reindex e e A) ^ k * (reindex e e A)ᴴ) * U).trace := by
            rw [trace_mul_cycle, hU_right, Matrix.one_mul]
      _ = (T ^ k * Tᴴ).trace := by
            congr 1
            calc
              star U * ((reindex e e A) ^ k * (reindex e e A)ᴴ) * U
                  = (star U * (reindex e e A) ^ k * U) *
                      (star U * (reindex e e A)ᴴ * U) := by
                    simp only [Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
              _ = T ^ k * Tᴴ := by rw [hpow, hT_star]
  have hcp : T.charpoly = A.charpoly := by
    rw [← Matrix.charpoly_reindex e A]
    dsimp only [T]
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU_right, Matrix.mul_one]
  rw [nonNormalityTrace_def, nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_sub, Matrix.trace_sub, htr_AH,
    trace_pow_mul_isConjugateMatrix (isConjugateMatrix_conjugateMatrix A) k,
    trace_pow_mul_isConjugateMatrix (isConjugateMatrix_conjugateMatrix T) k, hcp]

private lemma numericalRange_reindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : n ≃ m) (A : Matrix n n ℂ) :
    (reindex e e A).numericalRange = A.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff_rayleighQuotient]
  have hnum (u : m → ℂ) : star u ⬝ᵥ reindex e e A *ᵥ u = star (u ∘ e) ⬝ᵥ A *ᵥ (u ∘ e) := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [reindex_apply]
  have hden (u : m → ℂ) : star u ⬝ᵥ u = star (u ∘ e) ⬝ᵥ (u ∘ e) := by
    simp only [dotProduct, Pi.star_apply]; rw [← e.sum_comp]; rfl
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u ∘ e, fun h0 ↦ hu (funext fun j ↦ by simpa using congrFun h0 (e.symm j)), ?_⟩
    rw [hnum u, hden u]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u ∘ e.symm, fun h0 ↦ hu (funext fun i ↦ by simpa using congrFun h0 (e i)), ?_⟩
    have hcomp : (u ∘ e.symm) ∘ e = u := funext fun i ↦ by simp
    rw [hnum, hden, hcomp]

/-- **Centroid of secondary values lies in the numerical range (L2008–2063)**:
for any non-normal complex matrix $A$ of order $n \ge 3$, the centroid of the roots of
`secondaryPoly A (conjugateMatrix A)` belongs to $A.\mathrm{numericalRange}$. -/
theorem secondaryValue_roots_centroid_mem_numericalRange {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hn : 3 ≤ Fintype.card n) (hnot : ¬ IsStarNormal A) :
    (secondaryPoly A (conjugateMatrix A)).roots.sum / (Fintype.card n - 2 : ℂ) ∈
      A.numericalRange := by
  set N := Fintype.card n
  let e : n ≃ Fin N := Fintype.equivFin n
  let A' : Matrix (Fin N) (Fin N) ℂ := reindex e e A
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A'
  let T : Matrix (Fin N) (Fin N) ℂ := star U * A' * U
  have hT' : T.IsUpperTriangular := hT
  have hW_T : T.numericalRange = A.numericalRange := by
    rw [← numericalRange_reindex e A, ← Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A']
    simp [T, star_eq_conjTranspose]
  have hT_not_norm : ¬ IsStarNormal T := fun hnorm ↦ hnot <| by
    have hdep : T.normalityDepartureSq = 0 :=
      (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal T).mpr hnorm
    rw [show T = star U * A' * U from rfl, Matrix.normalityDepartureSq_conj_unitary hU,
      Matrix.normalityDepartureSq_reindex] at hdep
    exact (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hdep
  have ht1_pos : 0 < T.normalityDepartureSq :=
    lt_of_le_of_ne (Matrix.normalityDepartureSq_nonneg T)
      (Ne.symm (mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal T).mp hT_not_norm))
  have ht1_eq : nonNormalityTrace 1 T (conjugateMatrix T) = (T.normalityDepartureSq : ℂ) :=
    nonNormalityTrace_one_eq_normalityDepartureSq (isConjugateMatrix_conjugateMatrix T)
  let S₃ : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  have hsum_norm : ∑ t ∈ S₃,
      star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2 =
      ((N - 2 : ℕ) : ℂ) * nonNormalityTrace 1 T (conjugateMatrix T) := by
    have hsplit := sum_triple_split (fun _ : Fin N ↦ (1 : ℂ))
      (fun a b ↦ ((‖T a b‖ ^ 2 : ℝ) : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      show (1 : ℂ) + 1 = 2 by norm_num] at hsplit
    have hcong : ∑ t ∈ S₃,
        star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2 =
        ∑ t ∈ S₃, ((1 : ℂ) * ((‖T t.2.1 t.2.2‖ ^ 2 : ℝ) : ℂ) +
          1 * ((‖T t.1 t.2.2‖ ^ 2 : ℝ) : ℂ) + 1 * ((‖T t.1 t.2.1‖ ^ 2 : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt := (Finset.mem_filter.mp ht).2
      rw [centroidVec_dot_self T hlt.1 hlt.2]; push_cast; ring
    rw [hcong, hsplit, ← Finset.mul_sum, ← nonNormalityTrace_one_upperTriangular hT',
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hsum_ray : ∑ t ∈ S₃,
      star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ T *ᵥ centroidVec T t.1 t.2.1 t.2.2 =
      T.trace * nonNormalityTrace 1 T (conjugateMatrix T) -
        nonNormalityTrace 2 T (conjugateMatrix T) := by
    have hsplit := sum_triple_split (fun i : Fin N ↦ T i i)
      (fun a b ↦ ((‖T a b‖ ^ 2 : ℝ) : ℂ))
    have hcong : ∑ t ∈ S₃,
        star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ T *ᵥ centroidVec T t.1 t.2.1 t.2.2 =
        ∑ t ∈ S₃, (T t.1 t.1 * ((‖T t.2.1 t.2.2‖ ^ 2 : ℝ) : ℂ) +
          T t.2.1 t.2.1 * ((‖T t.1 t.2.2‖ ^ 2 : ℝ) : ℂ) +
          T t.2.2 t.2.2 * ((‖T t.1 t.2.1‖ ^ 2 : ℝ) : ℂ)) -
        ∑ t ∈ S₃, T t.1 t.2.1 * T t.2.1 t.2.2 * star (T t.1 t.2.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt := (Finset.mem_filter.mp ht).2
      exact centroidVec_dot_mulVec hT' hlt.1 hlt.2
    rw [hcong, hsplit, ← nonNormalityTrace_one_upperTriangular hT',
      nonNormalityTrace_two_upperTriangular hT']
    rw [show ∑ i : Fin N, T i i = T.trace by simp [Matrix.trace]]
    dsimp only [S₃]
    ring
  let denomR : ℝ := ((N - 2 : ℕ) : ℝ) * T.normalityDepartureSq
  have hdenom_pos : 0 < denomR := mul_pos (Nat.cast_pos.mpr (by omega)) ht1_pos
  let w : Fin N × Fin N × Fin N → ℝ := fun t ↦
    (star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2).re / denomR
  have hw_nonneg : ∀ t ∈ S₃, 0 ≤ w t := fun t ht ↦ by
    have hlt := (Finset.mem_filter.mp ht).2
    dsimp only [w]
    rw [centroidVec_dot_self T hlt.1 hlt.2, Complex.ofReal_re]
    exact div_nonneg (by positivity) hdenom_pos.le
  have hw_sum : ∑ t ∈ S₃, w t = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, ← Complex.re_sum, hsum_norm, ht1_eq, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact div_self hdenom_pos.ne'
  let z : Fin N × Fin N × Fin N → ℂ := fun t ↦
    if centroidVec T t.1 t.2.1 t.2.2 = 0 then T ⟨0, by omega⟩ ⟨0, by omega⟩
    else (star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ T *ᵥ centroidVec T t.1 t.2.1 t.2.2) /
      (star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2)
  have hz_mem : ∀ t ∈ S₃, z t ∈ T.numericalRange := fun t _ ↦ by
    dsimp only [z]
    split_ifs with h0
    · exact Matrix.diag_mem_numericalRange T ⟨0, by omega⟩
    · exact (mem_numericalRange_iff_rayleighQuotient T _).mpr ⟨_, h0, rfl⟩
  have hmem_T : ∑ t ∈ S₃, w t • z t ∈ T.numericalRange :=
    (Matrix.convex_numericalRange T).sum_mem hw_nonneg hw_sum hz_mem
  have hterm (t : Fin N × Fin N × Fin N) (ht : t ∈ S₃) :
      w t • z t = (star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ T *ᵥ centroidVec T t.1 t.2.1 t.2.2) /
        (denomR : ℂ) := by
    have hlt := (Finset.mem_filter.mp ht).2
    have hdot_real : star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2 =
        (((star (centroidVec T t.1 t.2.1 t.2.2) ⬝ᵥ centroidVec T t.1 t.2.1 t.2.2).re : ℝ) : ℂ) := by
      rw [centroidVec_dot_self T hlt.1 hlt.2, Complex.ofReal_re]
    rw [Complex.real_smul]
    dsimp only [w, z]
    split_ifs with h0
    · simp [h0]
    · rw [Complex.ofReal_div, ← hdot_real]
      field_simp [dotProduct_self_ne_zero h0, hdenom_pos.ne']
  have hsum_eq : ∑ t ∈ S₃, w t • z t =
      (secondaryPoly A (conjugateMatrix A)).roots.sum / (Fintype.card n - 2 : ℂ) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_ray]
    have htr_eq : T.trace = A.trace := by
      rw [show T = star U * A' * U from rfl, trace_mul_cycle, mem_unitaryGroup_iff.mp hU,
        Matrix.one_mul, trace_reindex]
    have ht1_eq' : nonNormalityTrace 1 T (conjugateMatrix T) =
        nonNormalityTrace 1 A (conjugateMatrix A) := (nonNormalityTrace_eq_of_schur A hU 1).symm
    have ht2_eq' : nonNormalityTrace 2 T (conjugateMatrix T) =
        nonNormalityTrace 2 A (conjugateMatrix A) := (nonNormalityTrace_eq_of_schur A hU 2).symm
    have hdenom_eq : (denomR : ℂ) =
        (Fintype.card n - 2 : ℂ) * nonNormalityTrace 1 A (conjugateMatrix A) := by
      rw [← ht1_eq', ht1_eq]
      dsimp only [denomR]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_sub (by omega)]
      push_cast; rfl
    have ht1_ne : nonNormalityTrace 1 A (conjugateMatrix A) ≠ 0 :=
      mt (nonNormalityTrace_one_eq_zero_iff_isStarNormal
        (isConjugateMatrix_conjugateMatrix A)).mp hnot
    have hN2 : (Fintype.card n - 2 : ℂ) ≠ 0 := by
      rw [show (Fintype.card n - 2 : ℂ) = ((Fintype.card n - 2 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [htr_eq, ht1_eq', ht2_eq', hdenom_eq,
      roots_sum_secondaryPoly_eq hn hnot (isConjugateMatrix_conjugateMatrix A)]
    field_simp [ht1_ne, hN2]
  rw [← hW_T, ← hsum_eq]
  exact hmem_T

/-- **Centroid Proposition (L2008–2013, repaired with `¬ IsStarNormal A`)**: for any non-normal
matrix $A \in M_n(\mathbb{C})$ with $n \ge 3$ and any enumeration $\chi_1, \dots, \chi_{n-2}$ of
the roots of `secondaryPoly A (conjugateMatrix A)`, the centroid
$\frac{1}{n-2}\sum_{j=1}^{n-2} \chi_j$ belongs to $W(A)$. -/
theorem secondaryValue_centroid_mem_numericalRange {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hn : 3 ≤ Fintype.card n) (hnot : ¬ IsStarNormal A)
    {χ : Fin (Fintype.card n - 2) → ℂ}
    (hχ : (secondaryPoly A (conjugateMatrix A)).roots = Finset.univ.val.map χ) :
    (∑ j : Fin (Fintype.card n - 2), χ j) / (Fintype.card n - 2 : ℂ) ∈ A.numericalRange := by
  have hsum : ∑ j : Fin (Fintype.card n - 2), χ j =
      (secondaryPoly A (conjugateMatrix A)).roots.sum := by
    rw [hχ, ← Finset.sum_eq_multiset_sum]
  rw [hsum]
  exact secondaryValue_roots_centroid_mem_numericalRange hn hnot

/-- **Case-1 erratum disproof for the Centroid Proposition (L2008–2013)**:
without the non-normality assumption $t_1(A) \ne 0$, the zero matrix $A = 0 \in M_3(\mathbb{C})$
has $t_1(A) = 0$ and vanishing secondary polynomial, so every $\chi_1 \in \mathbb{C}$ (e.g.
$\chi_1 = 1$) satisfies `IsSecondaryValue 0 χ₁`, while its centroid $1 \notin W(0) = \{0\}$. -/
theorem secondaryValue_centroid_normal_disproof :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (χ : Fin (Fintype.card (Fin 3) - 2) → ℂ),
      IsStarNormal A ∧
      nonNormalityTrace 1 A (conjugateMatrix A) = 0 ∧
      secondaryPoly A (conjugateMatrix A) = 0 ∧
      (∀ j : Fin (Fintype.card (Fin 3) - 2), IsSecondaryValue A (χ j)) ∧
      (∑ j : Fin (Fintype.card (Fin 3) - 2), χ j) / (Fintype.card (Fin 3) - 2 : ℂ) ∉
        A.numericalRange := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := 0
  let χ : Fin (Fintype.card (Fin 3) - 2) → ℂ := fun _ ↦ 1
  have hnorm : IsStarNormal A := inferInstance
  have hconj := isConjugateMatrix_conjugateMatrix A
  have ht1 : nonNormalityTrace 1 A (conjugateMatrix A) = 0 :=
    (nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj).mpr hnorm
  have hsec0 : secondaryPoly A (conjugateMatrix A) = 0 :=
    secondaryPoly_eq_zero_of_isStarNormal hnorm hconj
  refine ⟨A, χ, hnorm, ht1, hsec0, fun j ↦ ?_, ?_⟩
  · rw [isSecondaryValue_eval_iff, hsec0, Polynomial.eval_zero]
  · intro hmem
    rw [mem_numericalRange_iff_rayleighQuotient] at hmem
    obtain ⟨u, _, hu⟩ := hmem
    simp only [A, Matrix.zero_mulVec, dotProduct_zero, zero_div] at hu
    have hsum : (∑ j : Fin (Fintype.card (Fin 3) - 2), χ j) /
        (Fintype.card (Fin 3) - 2 : ℂ) = 1 := by
      simp only [χ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    rw [hsum] at hu
    exact zero_ne_one hu

end CentroidProposition

end Papers.arxiv_2410_03744
