module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearRestriction.KLinearKakeya
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2401_02100.LexIndex

import PaperLib.Analysis.Matrix.OrderedSchur
import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multiplicative and Additive Compounds and Parallelotope Volumes

This module formalizes Section 2.1 (`main.tex`, lines 193–435) of
Ofir and Margaliot, building the theory of the lexicographically ordered multiplicative compound
`compoundLex`, $k$-parallelotope volumes, the polynomial expansion defining the $k$-additive
compound `additiveCompoundLex`, linear time-varying and time-invariant differential equations,
and spectral properties and Hurwitz stability.

## Main declarations

* `Papers.arxiv_2401_02100.compoundLex_mul`, `compoundLex_inv`,
  `charpoly_compoundLex_complex`: Cauchy–Binet functoriality, invertibility, and multiplicative
  eigenvalue formula for `compoundLex`.
* `Papers.arxiv_2401_02100.kParallelepipedVol_eq_norm_compoundLex`: parallelotope volume formula
  `\eqref{eq:volupp}` and its `k = n` specialization.
* `Papers.arxiv_2401_02100.compoundPolyCoeff`, `additiveCompoundLex`,
  `compoundLex_one_add_smul_eq_sum`, `hasDerivAt_compoundLex_one_add_smul`: polynomial expansion
  `\eqref{eq:expans}` and Definition 2.
* `Papers.arxiv_2401_02100.additiveCompoundLex_add`, `additiveCompoundLex_conj`,
  `additiveCompoundLex_mul_cols`, `hasDerivAt_compoundLex_of_mul`,
  `charpoly_additiveCompoundLex_complex`, `isHurwitzStable_additiveCompoundLex_iff`:
  algebraic, ODE, and spectral theory of `additiveCompoundLex`.

## Source correspondence

Corresponds to `main.tex` lines 193–435:
* Section 2.1 (L193–266): multiplicative compound properties and eigenvalues.
* Section 2.1.1 (L268–435): parallelotopes `\eqref{eq:volupp}`, polynomial expansion
  `\eqref{eq:expans}`, Definition 2 `additiveCompoundLex`, ODE evolution `\eqref{eq:ddtvt}` and
  `\eqref{eq:expkk}`, conjugation `\eqref{eq:TATM1}`, column action `\eqref{eq:effect_k_add}`,
  and additive spectral/Hurwitz characterization.
-/

public section

namespace Papers.arxiv_2401_02100

open PaperLib
open scoped Matrix Kronecker InnerProductSpace Polynomial

/-! ### 1. Multiplicative compound properties (Section 2.1) -/

section CompoundLexProperties

variable {R : Type*} [CommRing R]

/-- Entrywise application of a ring homomorphism commutes with `compoundLex`. -/
theorem map_compoundLex {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    (compoundLex k A).map φ = compoundLex k (A.map φ) := by
  ext r c
  rw [Matrix.map_apply, compoundLex_apply, compoundLex_apply, RingHom.map_det]
  rfl

/-- In degree `0`, every entry of `compoundLex 0 A` equals `1`. -/
theorem compoundLex_zero_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r : Fin (m.choose 0)) (c : Fin (n.choose 0)) :
    compoundLex 0 A r c = 1 := by
  rw [compoundLex_apply, Matrix.det_isEmpty]

/-- In degree `0`, `compoundLex 0 A = 1` for every square matrix `A`. -/
@[simp]
theorem compoundLex_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    compoundLex 0 A = 1 := by
  rw [compoundLex_def, Matrix.compound_zero, Matrix.submatrix_one_equiv]

/-- The `k`-multiplicative compound of the `n × n` identity matrix is the identity matrix. -/
@[simp]
theorem compoundLex_one (k n : ℕ) :
    compoundLex k (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [compoundLex_def, Matrix.compound_one, Matrix.submatrix_one_equiv]

/-- **Cauchy–Binet theorem (`\eqref{eq:cbin}`).** For `A : Matrix (Fin l) (Fin m) R` and
`B : Matrix (Fin m) (Fin n) R`, `compoundLex k (A * B) = compoundLex k A * compoundLex k B`. -/
theorem compoundLex_mul (k : ℕ) {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    compoundLex k (A * B) = compoundLex k A * compoundLex k B := by
  rw [compoundLex_def, Matrix.compound_mul, compoundLex_def, compoundLex_def,
    Matrix.submatrix_mul_equiv]

/-- Compound matrices commute with transposition: `(Aᵀ)^{(k)} = (A^{(k)})ᵀ`. -/
@[simp]
theorem compoundLex_transpose (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    compoundLex k Aᵀ = (compoundLex k A)ᵀ := by
  rw [compoundLex_def, Matrix.compound_transpose, compoundLex_def, Matrix.transpose_submatrix]

/-- Scaling a matrix by `c` scales `compoundLex k A` by `c ^ k`. -/
theorem compoundLex_smul (k : ℕ) {m n : ℕ} (c : R) (A : Matrix (Fin m) (Fin n) R) :
    compoundLex k (c • A) = (c ^ k) • compoundLex k A := by
  refine Matrix.ext fun r c' ↦ ?_
  rw [compoundLex_def, Matrix.compound_smul, compoundLex_def, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.submatrix_apply]

private lemma indQZero_one_symm_zero (n : ℕ) (r : Fin (n.choose 1)) :
    (indQZero n 1).symm r 0 = Fin.cast (Nat.choose_one_right n) r := by
  have h := indQ_one n ((indQZero n 1).symm r)
  rw [indQ_def, Equiv.apply_symm_apply] at h
  ext
  exact (Nat.succ.inj h).symm

/-- For `k = 1`, `compoundLex 1 A` equals `A` under the canonical cast `Fin (n.choose 1) ≃ Fin n`.
-/
theorem compoundLex_one_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    compoundLex 1 A =
      A.submatrix (Fin.cast (Nat.choose_one_right m)) (Fin.cast (Nat.choose_one_right n)) := by
  ext r c
  rw [compoundLex_apply, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.submatrix_apply,
    indQZero_one_symm_zero, indQZero_one_symm_zero]

/-- Entrywise `k = 1` identity `compoundLex 1 A i' j' = A i j`. -/
theorem compoundLex_one_order_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    compoundLex 1 A (Fin.cast (Nat.choose_one_right m).symm i)
      (Fin.cast (Nat.choose_one_right n).symm j) = A i j := by
  rw [compoundLex_one_order]
  simp

/-- In top degree `k = n`, `compoundLex n A = A.det • 1` on `Fin (n.choose n)`. -/
theorem compoundLex_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    compoundLex n A = A.det • 1 := by
  rw [compoundLex_def, Matrix.compound_self]
  refine Matrix.ext fun r c ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    (lexCompoundEquiv n n).injective.eq_iff]

/-- Entrywise top-degree identity: the `(0, 0)` entry of `compoundLex n A` is `A.det`. -/
theorem compoundLex_self_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    compoundLex n A ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
      ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩ = A.det := by
  rw [compoundLex_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The `k`-multiplicative compound of a diagonal matrix is diagonal with entries given by
`k`-fold products of the diagonal entries in lexicographical order. -/
theorem compoundLex_diagonal (k : ℕ) {n : ℕ} (d : Fin n → R) :
    compoundLex k (Matrix.diagonal d) =
      Matrix.diagonal fun r ↦ ∏ i : Fin k, d ((indQZero n k).symm r i) := by
  ext r c
  rw [compoundLex_apply]
  by_cases hrc : r = c
  · subst hrc
    have hsub : (Matrix.diagonal d).submatrix ((indQZero n k).symm r) ((indQZero n k).symm r) =
        Matrix.diagonal (fun i ↦ d ((indQZero n k).symm r i)) := by
      ext i j
      simp [Matrix.diagonal_apply, ((indQZero n k).symm r).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hrc]
    let α : Fin k ↪o Fin n := (indQZero n k).symm r
    let β : Fin k ↪o Fin n := (indQZero n k).symm c
    have hne : α ≠ β := fun h ↦ hrc ((indQZero n k).symm.injective h)
    have hrange_ne : Finset.univ.image (α : Fin k → Fin n) ≠
        Finset.univ.image (β : Fin k → Fin n) := by
      intro himg
      have hsub : (Set.powersetCard.ofFinEmbEquiv α : Set.powersetCard (Fin n) k) =
          Set.powersetCard.ofFinEmbEquiv β := by
        ext x
        simpa [Set.powersetCard.ofFinEmbEquiv] using Finset.ext_iff.mp himg x
      exact hne (Set.powersetCard.ofFinEmbEquiv.injective hsub)
    have hcard_eq : (Finset.univ.image (α : Fin k → Fin n)).card =
        (Finset.univ.image (β : Fin k → Fin n)).card := by
      rw [Finset.card_image_of_injective _ α.injective,
        Finset.card_image_of_injective _ β.injective]
    have hnot_sub : ¬ (Finset.univ.image (α : Fin k → Fin n) ⊆
        Finset.univ.image (β : Fin k → Fin n)) := by
      intro hsub
      exact hrange_ne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
    obtain ⟨x, hxα, hxβ⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxα
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
    have hij : α i ≠ β j := fun heq ↦ hxβ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    exact Matrix.diagonal_apply_ne d hij

/-- **Sylvester–Franke determinant identity** for `compoundLex`: for `1 ≤ k`,
`(compoundLex k A).det = A.det ^ (n - 1).choose (k - 1)`. -/
theorem det_compoundLex {k n : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) R) :
    (compoundLex k A).det = A.det ^ (n - 1).choose (k - 1) := by
  rw [compoundLex_def, Matrix.det_submatrix_equiv_self, Matrix.det_compound hk]

/-- If `A` is invertible (`IsUnit A`), then `compoundLex k A` is invertible for every `k : ℕ`. -/
theorem isUnit_compoundLex_of_isUnit (k : ℕ) {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) : IsUnit (compoundLex k A) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [compoundLex_zero]
    exact isUnit_one
  · rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    rw [det_compoundLex hk]
    exact hA.pow _

/-- For `1 ≤ k ≤ n`, `compoundLex k A` is a matrix unit if and only if `A` is a matrix unit. -/
theorem isUnit_compoundLex_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (compoundLex k A) ↔ IsUnit A := by
  have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_compoundLex hk,
    isUnit_pow_iff hpos.ne']

/-- For invertible `A`, `(A⁻¹)^{(k)} = (A^{(k)})⁻¹`. -/
theorem compoundLex_inv (k : ℕ) {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) :
    compoundLex k A⁻¹ = (compoundLex k A)⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : compoundLex k A * compoundLex k A⁻¹ = 1 := by
    rw [← compoundLex_mul, Matrix.mul_nonsing_inv A hdet, compoundLex_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma indQZero_three_two_symm {r : Fin (Nat.choose 3 2)} {α : Fin 2 ↪o Fin 3}
    (hq : indQ 3 2 α = (r : ℕ) + 1) :
    (indQZero 3 2).symm r = α := by
  apply (indQZero 3 2).injective
  rw [(indQZero 3 2).apply_symm_apply]
  rw [indQ_def] at hq
  exact Fin.ext (by omega)

/-- Concrete `3 × 2` example from Section 2.1 (`main.tex`, lines 204–232). -/
theorem compoundLex_three_two_witness (A : Matrix (Fin 3) (Fin 2) R) :
    compoundLex 2 A ⟨0, by decide⟩ ⟨0, by decide⟩ = A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      compoundLex 2 A ⟨1, by decide⟩ ⟨0, by decide⟩ = A 0 0 * A 2 1 - A 0 1 * A 2 0 ∧
      compoundLex 2 A ⟨2, by decide⟩ ⟨0, by decide⟩ = A 1 0 * A 2 1 - A 1 1 * A 2 0 := by
  let α₀ : Fin 2 ↪o Fin 3 :=
    ⟨⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  let α₁ : Fin 2 ↪o Fin 3 :=
    ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  let α₂ : Fin 2 ↪o Fin 3 :=
    ⟨⟨![1, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  have hα0 : (indQZero 3 2).symm ⟨0, by decide⟩ = α₀ := indQZero_three_two_symm
    (by change indQ 3 (0 + 2) α₀ = 1; rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₀]; decide)
  have hα1 : (indQZero 3 2).symm ⟨1, by decide⟩ = α₁ := indQZero_three_two_symm
    (by change indQ 3 (0 + 2) α₁ = 2; rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₁]; decide)
  have hα2 : (indQZero 3 2).symm ⟨2, by decide⟩ = α₂ := indQZero_three_two_symm
    (by change indQ 3 (0 + 2) α₂ = 3; rw [indQ_eq_sum, Fin.sum_univ_one]; simp only [α₂]; decide)
  have hβ0 : ∀ c : Fin (Nat.choose 2 2),
      (indQZero 2 2).symm c = (RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2) := by
    intro c
    apply (indQZero 2 2).injective
    rw [(indQZero 2 2).apply_symm_apply]
    have hlt1 := c.isLt
    have hlt2 := ((indQZero 2 2) (RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2)).isLt
    have hc : Nat.choose 2 2 = 1 := by decide
    exact Fin.ext (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [compoundLex_apply, hα0, hβ0, Matrix.det_fin_two]; rfl
  · rw [compoundLex_apply, hα1, hβ0, Matrix.det_fin_two]; rfl
  · rw [compoundLex_apply, hα2, hβ0, Matrix.det_fin_two]; rfl

private lemma submatrix_det_eq_zero_of_isUpperTriangular_of_lt {k n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular)
    {α β : Fin k ↪o Fin n} (hlt : toLex (β : Fin k → Fin n) < toLex (α : Fin k → Fin n)) :
    (T.submatrix α β).det = 0 := by
  classical
  obtain ⟨i₀, hi₀_eq, hi₀_lt⟩ := hlt
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hzero : ∏ j : Fin k, T (α (σ j)) (β j) = 0 by simp [hzero]
  by_contra hprod
  have hle : ∀ j : Fin k, (α (σ j) : ℕ) ≤ (β j : ℕ) := by
    intro j
    have hj : T (α (σ j)) (β j) ≠ 0 :=
      fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    by_contra hgt
    push Not at hgt
    exact hj (hT (Fin.lt_def.mpr hgt))
  have hmap : ∀ j ∈ Finset.Iic i₀, σ j ∈ Finset.Iio i₀ := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    rw [Finset.mem_Iio]
    have h1 : α (σ j) < α i₀ :=
      lt_of_le_of_lt (Fin.le_def.mpr (hle j)) (lt_of_le_of_lt (β.monotone hj) hi₀_lt)
    exact α.lt_iff_lt.mp h1
  have hcard : (Finset.Iic i₀).card ≤ (Finset.Iio i₀).card :=
    Finset.card_le_card_of_injOn σ (fun j hj ↦ Finset.mem_coe.mpr (hmap j hj))
      (fun a _ b _ hab ↦ σ.injective hab)
  rw [Fin.card_Iic, Fin.card_Iio] at hcard
  omega

/-- If `T : Matrix (Fin n) (Fin n) R` is upper triangular, then `compoundLex k T` is upper
triangular in the lexicographical order. -/
theorem isUpperTriangular_compoundLex_of_isUpperTriangular (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (compoundLex k T).IsUpperTriangular := by
  intro r c hcr
  change c < r at hcr
  rw [compoundLex_apply]
  exact submatrix_det_eq_zero_of_isUpperTriangular_of_lt hT ((indQZero_lt_iff n k _ _).mp
    (by simpa only [Equiv.apply_symm_apply] using hcr))

/-- On an upper-triangular matrix `T`, the diagonal entries of `compoundLex k T` are the `k`-fold
products of diagonal entries of `T`. -/
theorem compoundLex_diag_of_isUpperTriangular (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsUpperTriangular) (r : Fin (n.choose k)) :
    compoundLex k T r r = ∏ i : Fin k, T ((indQZero n k).symm r i) ((indQZero n k).symm r i) := by
  let α : Fin k ↪o Fin n := (indQZero n k).symm r
  have hup : (T.submatrix α α).IsUpperTriangular := fun i j hij ↦ hT (α.strictMono hij)
  rw [compoundLex_apply, Matrix.det_of_isUpperTriangular hup]
  rfl

/-- Characteristic polynomial of `compoundLex k T` for an upper-triangular matrix `T`. -/
theorem charpoly_compoundLex_of_isUpperTriangular (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsUpperTriangular) :
    (compoundLex k T).charpoly =
      ∏ r : Fin (n.choose k),
        (Polynomial.X - Polynomial.C (∏ i : Fin k,
          T ((indQZero n k).symm r i) ((indQZero n k).symm r i))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _
    (isUpperTriangular_compoundLex_of_isUpperTriangular k hT)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [compoundLex_diag_of_isUpperTriangular k hT r]

/-- **Multiplicative spectral property (Section 2.1, lines 253–256).** If `A : Matrix (Fin n)
(Fin n) ℂ` has eigenvalues `lam : Fin n → ℂ` (counting multiplicity), then the characteristic
polynomial of `compoundLex k A` factors into linear terms `X - C (∏ i, lam (α i))` over all
increasing `k`-tuples `α ∈ Q(n, k)`. -/
theorem charpoly_compoundLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (compoundLex k A).charpoly =
      ∏ r : Fin (n.choose k),
        (Polynomial.X - Polynomial.C (∏ i : Fin k, lam ((indQZero n k).symm r i))) := by
  obtain ⟨U, hU, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hlam
  let T := star U * A * U
  have hconj : compoundLex k T = compoundLex k (star U) * compoundLex k A * compoundLex k U := by
    simp [T, compoundLex_mul]
  have hunit_mul : compoundLex k U * compoundLex k (star U) = 1 := by
    rw [← compoundLex_mul, Matrix.mem_unitaryGroup_iff.mp hU, compoundLex_one]
  have hchar : (compoundLex k A).charpoly = (compoundLex k T).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm _ (compoundLex k U), ← Matrix.mul_assoc, hunit_mul,
      Matrix.one_mul]
  rw [hchar, charpoly_compoundLex_of_isUpperTriangular k htri]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hdiag ((indQZero n k).symm r i)]
  simp

/-- Eigenvalues of `compoundLex k A` over `ℂ` as a multiset of `k`-fold eigenvalue products. -/
theorem roots_charpoly_compoundLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (compoundLex k A).charpoly.roots =
      Finset.univ.val.map fun r ↦ ∏ i : Fin k, lam ((indQZero n k).symm r i) := by
  rw [charpoly_compoundLex_complex k A hlam, Finset.prod_eq_multiset_prod]
  have hmap :
      (Finset.univ.val.map fun r : Fin (n.choose k) ↦
        Polynomial.X - Polynomial.C (∏ i : Fin k, lam ((indQZero n k).symm r i))) =
      (Finset.univ.val.map fun r : Fin (n.choose k) ↦
        ∏ i : Fin k, lam ((indQZero n k).symm r i)).map
        fun a ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Real matrix specialization of the multiplicative spectral property via `A.map (algebraMap ℝ ℂ)`.
-/
theorem roots_charpoly_compoundLex_real (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℂ}
    (hlam : (List.ofFn lam : Multiset ℂ) = (A.map (algebraMap ℝ ℂ)).charpoly.roots) :
    ((compoundLex k A).map (algebraMap ℝ ℂ)).charpoly.roots =
      Finset.univ.val.map fun r ↦ ∏ i : Fin k, lam ((indQZero n k).symm r i) := by
  rw [map_compoundLex]
  exact roots_charpoly_compoundLex_complex k (A.map (algebraMap ℝ ℂ)) hlam

end CompoundLexProperties

/-! ### 2. $k$-Compounds and $k$-Parallelotope Volume (Section 2.1.1) -/

section ParallelotopeVolume

/-- Explicit description of Mathlib's `parallelepiped a` matching `\mathcal{P}(a^1, \dots, a^k)`.
-/
theorem parallelepiped_eq_setOf {k n : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin n)) :
    parallelepiped a =
      {x : EuclideanSpace ℝ (Fin n) |
        ∃ r : Fin k → ℝ, (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, r i • a i} := by
  ext x
  simp [mem_parallelepiped_iff, Set.mem_Icc, Pi.le_def, ← forall_and]

private lemma coe_indQZero_self_symm {k : ℕ}
    (c : Fin (k.choose k)) :
    ((indQZero k k).symm c : Fin k → Fin k) = id := by
  let α : Fin k ↪o Fin k := (indQZero k k).symm c
  have hcard1 : (Set.powersetCard.ofFinEmbEquiv α : Finset (Fin k)).card = Fintype.card (Fin k) :=
    (Set.powersetCard.mem_iff.mp (Set.powersetCard.ofFinEmbEquiv α).2).trans
      (Fintype.card_fin k).symm
  have hcard2 : (Set.powersetCard.ofFinEmbEquiv
      (RelEmbedding.refl (· ≤ ·) : Fin k ↪o Fin k) : Finset (Fin k)).card =
      Fintype.card (Fin k) :=
    (Set.powersetCard.mem_iff.mp (Set.powersetCard.ofFinEmbEquiv
      (RelEmbedding.refl (· ≤ ·) : Fin k ↪o Fin k)).2).trans (Fintype.card_fin k).symm
  have hsub : Set.powersetCard.ofFinEmbEquiv α =
      Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl (· ≤ ·) : Fin k ↪o Fin k) := by
    apply Subtype.ext
    rw [Finset.eq_univ_of_card _ hcard1, Finset.eq_univ_of_card _ hcard2]
  have hα := Set.powersetCard.ofFinEmbEquiv.injective hsub
  change (α : Fin k → Fin k) = id
  rw [hα]
  rfl

/-- **Parallelotope volume formula (`\eqref{eq:volupp}`).** For any `k` vectors
`a : Fin k → EuclideanSpace ℝ (Fin n)` with column matrix `V := Matrix.of fun i j ↦ a j i`,
`MeasureTheory.kParallelepipedVol a = |V^{(k)}|_2`. -/
theorem kParallelepipedVol_eq_norm_compoundLex {k n : ℕ}
    (a : Fin k → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.kParallelepipedVol a =
      ‖WithLp.toLp 2 (fun r : Fin (n.choose k) ↦
        compoundLex k (Matrix.of fun i j ↦ a j i) r
          ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩)‖ := by
  let V : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ a j i
  have hgram : (Matrix.of fun i j : Fin k ↦ ⟪a i, a j⟫_ℝ) = Vᵀ * V := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, V, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcb : (Vᵀ * V).det =
      ∑ r : Fin (n.choose k),
        (compoundLex k V r ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩) ^ 2 := by
    rw [Matrix.det_mul_eq_sum_fin_orderEmb, ← (indQZero n k).symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have htr : (Vᵀ.submatrix id ((indQZero n k).symm r)).det =
        (V.submatrix ((indQZero n k).symm r) id).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    rw [htr, ← sq, compoundLex_apply, coe_indQZero_self_symm]
  rw [MeasureTheory.kParallelepipedVol_def, hgram, hcb, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow]
  rfl

/-- If two columns of `V : Matrix (Fin n) (Fin k) R` are equal, then `compoundLex k V = 0`. -/
theorem compoundLex_eq_zero_of_col_eq {R : Type*} [CommRing R] {k n : ℕ}
    {V : Matrix (Fin n) (Fin k) R} {i j : Fin k} (hij : i ≠ j) (hcol : ∀ r, V r i = V r j) :
    compoundLex k V = 0 := by
  refine Matrix.ext fun r c ↦ ?_
  rw [compoundLex_apply, Matrix.zero_apply, coe_indQZero_self_symm]
  exact Matrix.det_zero_of_column_eq hij fun p ↦ hcol _

/-- If two generators `a i = a j` (`i ≠ j`) coincide, the `k`-parallelotope has zero volume. -/
theorem kParallelepipedVol_eq_zero_of_eq {k n : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin n))
    {i j : Fin k} (hij : i ≠ j) (ha : a i = a j) :
    MeasureTheory.kParallelepipedVol a = 0 := by
  rw [kParallelepipedVol_eq_norm_compoundLex]
  have hcol : compoundLex k (Matrix.of fun r c ↦ a c r) = 0 :=
    compoundLex_eq_zero_of_col_eq hij fun r ↦ by simp only [Matrix.of_apply, ha]
  have hzero : (fun r ↦ compoundLex k (Matrix.of fun r c ↦ a c r) r
      ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩) = 0 := by
    funext r
    rw [hcol, Matrix.zero_apply]
    rfl
  rw [hzero, WithLp.toLp_zero, norm_zero]

/-- For `k = n`, `\eqref{eq:volupp}` reduces to `|det [a^1 \dots a^n]|`. -/
theorem kParallelepipedVol_self_eq_abs_det {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.kParallelepipedVol a = |(Matrix.of fun i j ↦ a j i).det| := by
  rw [kParallelepipedVol_eq_norm_compoundLex, PiLp.norm_eq_of_L2]
  have h1 : (Finset.univ : Finset (Fin (n.choose n))) =
      {⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hr := r.isLt
    have hc : n.choose n = 1 := Nat.choose_self n
    exact Fin.ext (by omega)
  rw [h1, Finset.sum_singleton]
  simp only [compoundLex_self_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Full-dimensional Lebesgue volume of `parallelepiped a` via `TauCeti.volume_parallelepiped`
and `\eqref{eq:volupp}`. -/
theorem volume_parallelepiped_eq_norm_compoundLex {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.volume (parallelepiped a) =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun r : Fin (n.choose n) ↦
        compoundLex n (Matrix.of fun i j ↦ a j i) r
          ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩)‖ := by
  rw [← kParallelepipedVol_eq_norm_compoundLex, TauCeti.volume_parallelepiped a (by simp),
    MeasureTheory.kParallelepipedVol_def]
  refine congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ENNReal.ofReal (Real.sqrt M.det)) ?_
  ext i j
  simp [Matrix.gram]

end ParallelotopeVolume

/-! ### 3. Polynomial expansion and Definition 2 of the additive compound -/

section AdditiveCompoundDef

variable {R : Type*} [CommRing R]

/-- The `j`-th matrix coefficient `L_j` in the polynomial expansion of `(I_n + ε B)^{(k)}`
(`\eqref{eq:expans}`). -/
noncomputable def compoundPolyCoeff (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) R :=
  Matrix.of fun r c ↦
    (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C) r c).coeff j

/-- Definitional expansion of `Papers.arxiv_2401_02100.compoundPolyCoeff`. -/
theorem compoundPolyCoeff_def (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    compoundPolyCoeff k B j = Matrix.of fun r c ↦
      (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C) r c).coeff j := by
  rfl

/-- Entrywise formula for `compoundPolyCoeff k B j`. -/
@[simp, grind =]
theorem compoundPolyCoeff_apply (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (j : ℕ)
    (r c : Fin (n.choose k)) :
    compoundPolyCoeff k B j r c =
      (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C) r c).coeff j := by
  rfl

private lemma natDegree_compoundLex_one_add_X_smul_le (k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose k)) :
    (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C) r c).natDegree ≤ k := by
  rw [compoundLex_apply, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ((((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C).submatrix
        ((indQZero n k).symm r) ((indQZero n k).symm c)) (σ i) i).natDegree ≤ 1 := by
    intro i _
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    have hX : ∀ a : R, (Polynomial.X * Polynomial.C a).natDegree ≤ 1 := fun a ↦
      (Polynomial.natDegree_mul_le).trans
        (by simpa using add_le_add Polynomial.natDegree_X_le (Polynomial.natDegree_C a).le)
    split_ifs
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hX _))
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hX _))
  calc
    ∑ i : Fin k, _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum hle
    _ = k := by simp

/-- Polynomial expansion over `R[X]`: `(I_n + X B)^{(k)} = ∑ j ≤ k, X^j • L_j`. -/
theorem compoundLex_one_add_X_smul_eq_sum (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C) =
      ∑ j ∈ Finset.range (k + 1),
        (Polynomial.X : R[X]) ^ j • (compoundPolyCoeff k B j).map Polynomial.C := by
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.sum_apply]
  set p := compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
    (Polynomial.X : R[X]) • B.map Polynomial.C) r c
  have hdeg : p.natDegree ≤ k := natDegree_compoundLex_one_add_X_smul_le k B r c
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (p := p)]
  have hzero : ∀ j, p.natDegree + 1 ≤ j →
      Polynomial.C (p.coeff j) * (Polynomial.X : R[X]) ^ j = 0 :=
    fun j hj ↦ by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) (fun j _ hj ↦ by
    simp only [Finset.mem_range, not_lt] at hj
    exact hzero j hj)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, compoundPolyCoeff_apply, mul_comm]
  rfl

/-- **Polynomial expansion (`\eqref{eq:expans}`).** For every `ε : R`,
`(I_n + ε B)^{(k)} = ∑ j ∈ Finset.range (k + 1), ε ^ j • compoundPolyCoeff k B j`. -/
theorem compoundLex_one_add_smul_eq_sum (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (ε : R) :
    compoundLex k (1 + ε • B) =
      ∑ j ∈ Finset.range (k + 1), ε ^ j • compoundPolyCoeff k B j := by
  let ev : R[X] →+* R := Polynomial.evalRingHom ε
  have hev : ∀ p : R[X], ev p = p.eval ε := fun _ ↦ rfl
  have hmat : ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C).map ev = 1 + ε • B := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul, hev, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    · simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
        Matrix.smul_apply, smul_eq_mul, hev, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
  calc
    compoundLex k (1 + ε • B)
      = (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
          (Polynomial.X : R[X]) • B.map Polynomial.C)).map ev := by rw [map_compoundLex, hmat]
    _ = (∑ j ∈ Finset.range (k + 1),
          (Polynomial.X : R[X]) ^ j • (compoundPolyCoeff k B j).map Polynomial.C).map ev := by
        rw [compoundLex_one_add_X_smul_eq_sum]
    _ = ∑ j ∈ Finset.range (k + 1), ε ^ j • compoundPolyCoeff k B j := by
        refine Matrix.ext fun r c ↦ ?_
        rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]
        change ev.toAddMonoidHom _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ev _ = _
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hev, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- The constant-term matrix `L_0` in `\eqref{eq:expans}` is the identity matrix `I_r`. -/
@[simp]
theorem compoundPolyCoeff_zero (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    compoundPolyCoeff k B 0 = 1 := by
  have h := compoundLex_one_add_smul_eq_sum k B 0
  rw [zero_smul, add_zero, compoundLex_one, Finset.sum_range_succ', pow_zero, one_smul] at h
  have htail : ∑ j ∈ Finset.range k, (0 : R) ^ (j + 1) • compoundPolyCoeff k B (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero j), zero_smul]
  rw [htail, zero_add] at h
  exact h.symm

/-- **Definition 2 (Additive compound).** The `k`-additive compound `B^{[k]}` of a square matrix
`B : Matrix (Fin n) (Fin n) R` is the linear coefficient `L_1` in the expansion `\eqref{eq:expans}`
of `(I_n + ε B)^{(k)}`. -/
noncomputable def additiveCompoundLex (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose k)) (Fin (n.choose k)) R :=
  compoundPolyCoeff k B 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.additiveCompoundLex`. -/
theorem additiveCompoundLex_def (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k B = compoundPolyCoeff k B 1 := by
  rfl

/-- Entrywise characterization of `additiveCompoundLex k B`. -/
@[simp, grind =]
theorem additiveCompoundLex_apply (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n.choose k)) :
    additiveCompoundLex k B r c =
      (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C) r c).coeff 1 := by
  rfl

private lemma coeff_one_prod_C_add_C_mul_X {k : ℕ} (a b : Fin k → R) :
    (∏ i : Fin k, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 1 =
      ∑ j : Fin k, b j * ∏ i ∈ Finset.univ.erase j, a i := by
  have hgen : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 1 =
        ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
      simp
    | @insert x s hx ih =>
      have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [Finset.prod_insert hx, Polynomial.coeff_mul, hant, Finset.sum_pair (by decide)]
      have h0 : (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 0 =
          ∏ i ∈ s, a i := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        simp
      have hx0 : (Polynomial.C (a x) + Polynomial.C (b x) * Polynomial.X).coeff 0 = a x := by
        simp
      have hx1 : (Polynomial.C (a x) + Polynomial.C (b x) * Polynomial.X).coeff 1 = b x := by
        simp
      rw [hx0, hx1, h0, ih, add_comm, Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjx : j ≠ x := fun heq ↦ hx (heq ▸ hj)
      rw [Finset.erase_insert_of_ne hjx.symm,
        Finset.prod_insert (fun hmem ↦ hx (Finset.erase_subset _ _ hmem))]
      ring
  exact hgen Finset.univ

private lemma coeff_one_det_add_X_smul {k : ℕ} (M₀ M₁ : Matrix (Fin k) (Fin k) R) :
    ((M₀.map Polynomial.C + (Polynomial.X : R[X]) • M₁.map Polynomial.C).det).coeff 1 =
      ∑ j : Fin k, (M₀.updateCol j (fun i ↦ M₁ i j)).det := by
  classical
  rw [Matrix.det_apply]
  change (Polynomial.lcoeff R 1)
    (∑ σ : Equiv.Perm (Fin k),
      Equiv.Perm.sign σ • ∏ i : Fin k,
        (M₀.map Polynomial.C + (Polynomial.X : R[X]) • M₁.map Polynomial.C) (σ i) i) = _
  rw [map_sum (Polynomial.lcoeff R 1)]
  have hterm (σ : Equiv.Perm (Fin k)) :
      (Polynomial.lcoeff R 1)
        (Equiv.Perm.sign σ • ∏ i : Fin k,
          (M₀.map Polynomial.C + (Polynomial.X : R[X]) • M₁.map Polynomial.C) (σ i) i) =
        (Equiv.Perm.sign σ : R) *
          ∑ j : Fin k, M₁ (σ j) j * ∏ i ∈ Finset.univ.erase j, M₀ (σ i) i := by
    change ((Equiv.Perm.sign σ • ∏ i : Fin k,
      (M₀.map Polynomial.C + (Polynomial.X : R[X]) • M₁.map Polynomial.C) (σ i) i)).coeff 1 = _
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    congr 1
    have hprod : (∏ i : Fin k,
          (M₀.map Polynomial.C + (Polynomial.X : R[X]) • M₁.map Polynomial.C) (σ i) i) =
        ∏ i : Fin k, (Polynomial.C (M₀ (σ i) i) + Polynomial.C (M₁ (σ i) i) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hprod, coeff_one_prod_C_add_C_mul_X]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  have hprod : ∏ i : Fin k, (M₀.updateCol j (fun r ↦ M₁ r j)) (σ i) i =
      M₁ (σ j) j * ∏ i ∈ Finset.univ.erase j, M₀ (σ i) i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact Matrix.updateCol_ne (Finset.mem_erase.mp hi).1
  exact hprod.symm

/-- Explicit column-replacement determinant formula for entries of `additiveCompoundLex k B`. -/
theorem additiveCompoundLex_apply_eq_sum_updateCol (k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose k)) :
    additiveCompoundLex k B r c =
      ∑ j : Fin k,
        (((1 : Matrix (Fin n) (Fin n) R).submatrix ((indQZero n k).symm r)
          ((indQZero n k).symm c)).updateCol j
            (fun i ↦ B ((indQZero n k).symm r i) ((indQZero n k).symm c j))).det := by
  let α := (indQZero n k).symm r
  let β := (indQZero n k).symm c
  have hmat : ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C).submatrix α β =
      ((1 : Matrix (Fin n) (Fin n) R).submatrix α β).map Polynomial.C +
        (Polynomial.X : R[X]) • (B.submatrix α β).map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : α i = β j <;>
      simp [Matrix.submatrix_apply, Matrix.one_apply, hij]
  rw [additiveCompoundLex_apply, compoundLex_apply, hmat, coeff_one_det_add_X_smul]
  rfl

/-- In order `k = 0`, `additiveCompoundLex 0 B = 0`. -/
@[simp]
theorem additiveCompoundLex_zero_order {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex 0 B = 0 := by
  refine Matrix.ext fun r c ↦ ?_
  rw [additiveCompoundLex_apply, compoundLex_zero_apply, Matrix.zero_apply, Polynomial.coeff_one]
  simp

/-- Derivative characterization of `additiveCompoundLex`: `ε ↦ (I_n + ε B)^{(k)}` has
derivative `B^{[k]}` at `ε = 0`. -/
theorem hasDerivAt_compoundLex_one_add_smul (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ compoundLex k (1 + ε • B)) (additiveCompoundLex k B) 0 := by
  have hfun : (fun ε : ℝ ↦ compoundLex k (1 + ε • B)) =
      fun ε : ℝ ↦ ∑ j ∈ Finset.range (k + 1), ε ^ j • compoundPolyCoeff k B j :=
    funext (compoundLex_one_add_smul_eq_sum k B)
  rw [hfun]
  refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ?_
  have hentry : (fun ε : ℝ ↦ (∑ j ∈ Finset.range (k + 1), ε ^ j • compoundPolyCoeff k B j) r c) =
      fun ε : ℝ ↦ ∑ j ∈ Finset.range (k + 1), ε ^ j * compoundPolyCoeff k B j r c := by
    funext ε; simp [Matrix.sum_apply, smul_eq_mul]
  rw [hentry]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun ε : ℝ ↦ ε ^ j * compoundPolyCoeff k B j r c)
        (if j = 1 then additiveCompoundLex k B r c else 0) 0 := by
    intro j _
    rcases j with _ | _ | j
    · simpa using hasDerivAt_const (0 : ℝ) (compoundPolyCoeff k B 0 r c)
    · simpa [additiveCompoundLex_def] using
        (hasDerivAt_id (0 : ℝ)).mul_const (compoundPolyCoeff k B 1 r c)
    · have hp : HasDerivAt (fun ε : ℝ ↦ ε ^ (j + 2)) (((j + 2 : ℕ) : ℝ) * (0 : ℝ) ^ (j + 1)) 0 :=
        hasDerivAt_pow (j + 2) (0 : ℝ)
      simpa using hp.mul_const (compoundPolyCoeff k B (j + 2) r c)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [additiveCompoundLex_zero_order, Matrix.zero_apply]; simp
  · simp [Nat.lt_succ_of_le hk]

/-- In order `k = 1`, `additiveCompoundLex 1 B` equals `B` (under `Fin.cast`). -/
theorem additiveCompoundLex_one_order {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex 1 B =
      B.submatrix (Fin.cast (Nat.choose_one_right n)) (Fin.cast (Nat.choose_one_right n)) := by
  refine Matrix.ext fun r c ↦ ?_
  rw [additiveCompoundLex_apply, compoundLex_one_order, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_one, Nat.one_ne_zero,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_add]
  · have hcast : Fin.cast (Nat.choose_one_right n) r ≠ Fin.cast (Nat.choose_one_right n) c :=
      fun h ↦ hrc (Fin.cast_injective _ h)
    simp only [hcast, ↓reduceIte, zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]

private lemma coeff_one_det_one_add_X_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • B.map Polynomial.C).det.coeff 1 = B.trace := by
  have h1 := coeff_one_det_add_X_smul (1 : Matrix (Fin n) (Fin n) R) B
  have hmap : (1 : Matrix (Fin n) (Fin n) R).map Polynomial.C =
      (1 : Matrix (Fin n) (Fin n) R[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap] at h1
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ((1 : Matrix (Fin n) (Fin n) R).updateCol j (fun i ↦ B i j)) =
      ((1 : Matrix (Fin n) (Fin n) R).updateCol j fun k ↦
        ∑ i, B i j • (1 : Matrix (Fin n) (Fin n) R) k i) := by
    refine Matrix.ext fun r c ↦ ?_
    by_cases hc : c = j
    · subst hc
      simp only [Matrix.updateCol_self, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      simp
    · simp only [Matrix.updateCol_ne hc]
  rw [hcol, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]
  rfl

/-- In top order `k = n`, `additiveCompoundLex n B = B.trace • 1`. -/
theorem additiveCompoundLex_self {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex n B = B.trace • 1 := by
  refine Matrix.ext fun r c ↦ ?_
  rw [additiveCompoundLex_apply, compoundLex_self, Matrix.smul_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    simp [coeff_one_det_one_add_X_smul]
  · simp [hrc]

/-- For `k = n`, the `(0, 0)` entry of `additiveCompoundLex n B` is `B.trace`. -/
theorem additiveCompoundLex_self_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex n B ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
      ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩ = B.trace := by
  rw [additiveCompoundLex_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The `k`-additive compound of a diagonal matrix is diagonal with entries equal to the `k`-fold
sums of the diagonal entries in lexicographical order. -/
theorem additiveCompoundLex_diagonal (k : ℕ) {n : ℕ} (d : Fin n → R) :
    additiveCompoundLex k (Matrix.diagonal d) =
      Matrix.diagonal fun r ↦ ∑ i : Fin k, d ((indQZero n k).symm r i) := by
  have hmat : (1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • (Matrix.diagonal d).map Polynomial.C =
      Matrix.diagonal (fun i ↦ Polynomial.C (1 : R) + Polynomial.C (d i) * Polynomial.X) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, mul_comm, map_one]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
        Matrix.map_apply, Matrix.diagonal_apply_ne _ hij, map_zero, smul_zero]
  refine Matrix.ext fun r c ↦ ?_
  rw [additiveCompoundLex_apply, hmat, compoundLex_diagonal]
  by_cases hrc : r = c
  · subst hrc
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have hcoeff := coeff_one_prod_C_add_C_mul_X
      (fun _ : Fin k ↦ (1 : R)) (fun i : Fin k ↦ d ((indQZero n k).symm r i))
    simpa using hcoeff
  · rw [Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ hrc, Polynomial.coeff_zero]

end AdditiveCompoundDef

/-! ### 4. Properties of the additive compound, ODEs, and Hurwitz stability (Section 2.1.1) -/

section AdditiveCompoundProperties

variable {R : Type*} [CommRing R]

/-- Entrywise application of a ring homomorphism commutes with `additiveCompoundLex`. -/
theorem map_additiveCompoundLex {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) :
    (additiveCompoundLex k B).map φ = additiveCompoundLex k (B.map φ) := by
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.map_apply, additiveCompoundLex_apply, additiveCompoundLex_apply,
    ← Polynomial.coeff_map]
  have hmap : Polynomial.map φ
      (compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C) r c) =
      compoundLex k (((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • B.map Polynomial.C).map (Polynomial.mapRingHom φ)) r c := by
    rw [← map_compoundLex]
    rfl
  rw [hmap]
  congr 3
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.map_add, Polynomial.map_mul]
  · simp [hij, Polynomial.map_mul]

/-- **Additivity (`(A + B)^{[k]} = A^{[k]} + B^{[k]}`).** -/
theorem additiveCompoundLex_add (k : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (A + B) = additiveCompoundLex k A + additiveCompoundLex k B := by
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.add_apply, additiveCompoundLex_apply_eq_sum_updateCol,
    additiveCompoundLex_apply_eq_sum_updateCol, additiveCompoundLex_apply_eq_sum_updateCol,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun i ↦ (A + B) ((indQZero n k).symm r i) ((indQZero n k).symm c j)) =
      (fun i ↦ A ((indQZero n k).symm r i) ((indQZero n k).symm c j)) +
        (fun i ↦ B ((indQZero n k).symm r i) ((indQZero n k).symm c j)) := rfl
  rw [hcol, Matrix.det_updateCol_add]

/-- Scaling a matrix by `c` scales `additiveCompoundLex k A` by `c`. -/
theorem additiveCompoundLex_smul (k : ℕ) {n : ℕ} (c : R) (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (c • A) = c • additiveCompoundLex k A := by
  refine Matrix.ext fun r c' ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, additiveCompoundLex_apply_eq_sum_updateCol,
    additiveCompoundLex_apply_eq_sum_updateCol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun i ↦ (c • A) ((indQZero n k).symm r i) ((indQZero n k).symm c' j)) =
      c • (fun i ↦ A ((indQZero n k).symm r i) ((indQZero n k).symm c' j)) := rfl
  rw [hcol, Matrix.det_updateCol_smul]

/-- The `k`-additive compound of `0` is `0`. -/
@[simp]
theorem additiveCompoundLex_zero (k n : ℕ) :
    additiveCompoundLex k (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simpa using additiveCompoundLex_smul k (0 : R) (0 : Matrix (Fin n) (Fin n) R)

/-- The `k`-additive compound of `-A` is `-A^{[k]}`. -/
@[simp]
theorem additiveCompoundLex_neg (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (-A) = -additiveCompoundLex k A := by
  simpa using additiveCompoundLex_smul k (-1 : R) A

/-- Linearity over matrix subtraction: `(A - B)^{[k]} = A^{[k]} - B^{[k]}`. -/
theorem additiveCompoundLex_sub (k : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (A - B) = additiveCompoundLex k A - additiveCompoundLex k B := by
  rw [sub_eq_add_neg, additiveCompoundLex_add, additiveCompoundLex_neg, ← sub_eq_add_neg]

/-- Additive compounds commute with transposition: `(Aᵀ)^{[k]} = (A^{[k]})ᵀ`. -/
@[simp]
theorem additiveCompoundLex_transpose (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k Aᵀ = (additiveCompoundLex k A)ᵀ := by
  refine Matrix.ext fun r c ↦ ?_
  have hmat : (1 : Matrix (Fin n) (Fin n) R[X]) + (Polynomial.X : R[X]) • Aᵀ.map Polynomial.C =
      ((1 : Matrix (Fin n) (Fin n) R[X]) + (Polynomial.X : R[X]) • A.map Polynomial.C)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [Matrix.transpose_apply, additiveCompoundLex_apply, additiveCompoundLex_apply, hmat,
    compoundLex_transpose, Matrix.transpose_apply]

/-- **Similarity covariance (`\eqref{eq:TATM1}`).** For an invertible matrix `T`,
`(T A T⁻¹)^{[k]} = T^{(k)} A^{[k]} (T^{(k)})⁻¹`. -/
theorem additiveCompoundLex_conj (k : ℕ) {n : ℕ} {T : Matrix (Fin n) (Fin n) R} (hT : IsUnit T)
    (A : Matrix (Fin n) (Fin n) R) :
    additiveCompoundLex k (T * A * T⁻¹) =
      compoundLex k T * additiveCompoundLex k A * (compoundLex k T)⁻¹ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTT' : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hmat : (1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • (T * A * T⁻¹).map Polynomial.C =
      T.map Polynomial.C *
        ((1 : Matrix (Fin n) (Fin n) R[X]) + (Polynomial.X : R[X]) • A.map Polynomial.C) *
        T⁻¹.map Polynomial.C := by
    have h1 : T.map (Polynomial.C : R →+* R[X]) * T⁻¹.map Polynomial.C = 1 := by
      rw [← Matrix.map_mul, hTT',
        Matrix.map_one (Polynomial.C : R →+* R[X]) (map_zero _) (map_one _)]
    have h2 : T.map (Polynomial.C : R →+* R[X]) * ((Polynomial.X : R[X]) • A.map Polynomial.C) *
        T⁻¹.map Polynomial.C = (Polynomial.X : R[X]) • (T * A * T⁻¹).map Polynomial.C := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, h2]
  rw [← compoundLex_inv k hT]
  refine Matrix.ext fun r c ↦ ?_
  rw [additiveCompoundLex_apply, hmat, compoundLex_mul, compoundLex_mul, ← map_compoundLex,
    ← map_compoundLex]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  change (Polynomial.lcoeff R 1) _ = _
  rw [map_sum (Polynomial.lcoeff R 1)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum (Polynomial.lcoeff R 1)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (Polynomial.C (compoundLex k T r v) *
      compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
        (Polynomial.X : R[X]) • A.map Polynomial.C) v u *
      Polynomial.C (compoundLex k T⁻¹ u c)).coeff 1 = _
  rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm _ (Polynomial.C _), Polynomial.coeff_C_mul,
    ← additiveCompoundLex_apply]
  ring

/-- **Column action of `additiveCompoundLex` (`\eqref{eq:effect_k_add}`).** For any
`A : Matrix (Fin n) (Fin n) R` and `X : Matrix (Fin n) (Fin m) R`,
`A^{[k]} * X^{(k)} = ∑ j : Fin k, ...`. -/
theorem additiveCompoundLex_mul_compoundLex (k : ℕ) {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin n) (Fin m) R) :
    additiveCompoundLex k A * compoundLex k X =
      Matrix.of fun r c ↦ ∑ j : Fin k,
        (((X.submatrix ((indQZero n k).symm r) ((indQZero m k).symm c)).updateCol j
          fun i ↦ (A * X) ((indQZero n k).symm r i) ((indQZero m k).symm c j)).det) := by
  have hmat : ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • A.map Polynomial.C) * X.map Polynomial.C =
      X.map Polynomial.C + (Polynomial.X : R[X]) • (A * X).map Polynomial.C := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.map_mul]
  refine Matrix.ext fun r c ↦ ?_
  have hmul := congrArg (fun M ↦ (M r c).coeff 1)
    (congrArg (compoundLex k) hmat)
  rw [compoundLex_mul, ← map_compoundLex] at hmul
  have hlhs : ((compoundLex k ((1 : Matrix (Fin n) (Fin n) R[X]) +
      (Polynomial.X : R[X]) • A.map Polynomial.C) *
      (compoundLex k X).map Polynomial.C) r c).coeff 1 =
      (additiveCompoundLex k A * compoundLex k X) r c := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (Polynomial.lcoeff R 1) _ = _
    rw [map_sum (Polynomial.lcoeff R 1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.map_apply]
    change (_ * Polynomial.C (compoundLex k X u c)).coeff 1 = _
    rw [mul_comm, Polynomial.coeff_C_mul, mul_comm]
    rfl
  rw [hlhs] at hmul
  rw [hmul, Matrix.of_apply, compoundLex_apply]
  have hsub : (X.map Polynomial.C + (Polynomial.X : R[X]) • (A * X).map Polynomial.C).submatrix
      ((indQZero n k).symm r) ((indQZero m k).symm c) =
      (X.submatrix ((indQZero n k).symm r) ((indQZero m k).symm c)).map Polynomial.C +
        (Polynomial.X : R[X]) •
          ((A * X).submatrix ((indQZero n k).symm r) ((indQZero m k).symm c)).map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
  rw [hsub, coeff_one_det_add_X_smul]
  rfl

/-- Vector-column form of `\eqref{eq:effect_k_add}` for `x : Fin k → (Fin n → R)`. -/
theorem additiveCompoundLex_mul_cols (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin k → (Fin n → R)) :
    additiveCompoundLex k A * compoundLex k (Matrix.of fun i j ↦ x j i) =
      ∑ j : Fin k, compoundLex k (Matrix.of fun i l ↦ if l = j then (A *ᵥ x j) i else x l i) := by
  classical
  rw [additiveCompoundLex_mul_compoundLex]
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compoundLex_apply, coe_indQZero_self_symm]
  refine congrArg Matrix.det (Matrix.ext fun i l ↦ ?_)
  by_cases hlj : l = j
  · subst hlj
    simp only [Matrix.updateCol_self, Matrix.submatrix_apply, Matrix.of_apply, id_eq, ↓reduceIte,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp only [Matrix.updateCol_ne hlj, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hlj,
      ↓reduceIte]

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun τ ↦ ∏ i ∈ s, f i τ) (∑ j ∈ s, f' j * ∏ i ∈ s.erase j, f i t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert x s hx ih =>
    have hx' := hf x (Finset.mem_insert_self x s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun τ ↦ ∏ i ∈ insert x s, f i τ) = fun τ ↦ f x τ * ∏ i ∈ s, f i τ := by
      funext τ; exact Finset.prod_insert hx
    rw [hprod]
    refine (hx'.mul ih').congr_deriv ?_
    rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
    ring_nf
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjx : j ≠ x := fun h ↦ hx (h ▸ hj)
    rw [Finset.erase_insert_of_ne hjx.symm,
      Finset.prod_insert (fun hmem ↦ hx (Finset.erase_subset _ _ hmem))]
    ring

private lemma hasDerivAt_det_of_entries {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {M' : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) :
    HasDerivAt (fun s ↦ (M s).det)
      (∑ j : Fin k, ((M t).updateCol j fun i ↦ M' i j).det) t := by
  classical
  have hdet : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, M s (σ i) i := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      HasDerivAt (fun s ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, M s (σ i) i)
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin k, M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t (σ i) i) t := by
    intro σ _
    exact (hasDerivAt_finset_prod Finset.univ (fun i s ↦ M s (σ i) i) (fun i ↦ M' (σ i) i) t
      (fun i _ ↦ hM (σ i) i)).const_mul _
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (Matrix.updateCol_ne (Finset.mem_erase.mp hi).1).symm

/-- Entrywise derivative of `s ↦ compoundLex k (Φ s)` for any differentiable matrix path `Φ`. -/
theorem hasDerivAt_compoundLex_of_entries (k : ℕ) {m n : ℕ} {Φ : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {Φ' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hΦ : ∀ i j, HasDerivAt (fun s ↦ Φ s i j) (Φ' i j) t) :
    HasDerivAt (fun s ↦ compoundLex k (Φ s))
      (Matrix.of fun r c ↦ ∑ j : Fin k,
        (((Φ t).submatrix ((indQZero m k).symm r) ((indQZero n k).symm c)).updateCol j
          fun i ↦ Φ' ((indQZero m k).symm r i) ((indQZero n k).symm c j)).det) t := by
  refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ?_
  simp_rw [compoundLex_apply]
  rw [Matrix.of_apply]
  exact hasDerivAt_det_of_entries fun i j ↦ hΦ _ _

/-- **LTV matrix compound differential equation (`\eqref{eq:expkk}`).** If `Φ : ℝ → Matrix (Fin n)
(Fin n) ℝ` satisfies `Φ'(t) = A(t) Φ(t)` entrywise at `t`, then `(Φ(t))^{(k)}` satisfies
`d/dt (Φ(t))^{(k)} = (A(t))^{[k]} (Φ(t))^{(k)}` at `t`. -/
theorem hasDerivAt_compoundLex_of_mul (k : ℕ) {n : ℕ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hΦ : ∀ i j, HasDerivAt (fun s ↦ Φ s i j) ((A * Φ t) i j) t) :
    HasDerivAt (fun s ↦ compoundLex k (Φ s))
      (additiveCompoundLex k A * compoundLex k (Φ t)) t := by
  rw [additiveCompoundLex_mul_compoundLex]
  exact hasDerivAt_compoundLex_of_entries k hΦ

/-- **LTV parallelotope evolution (`\eqref{eq:ddtvt}`, L397).** If each generator
`x j : ℝ → Fin n → ℝ` solves `ẋ^j(t) = A(t) x^j(t)` at `t`, then
`v(t) := [x^1(t) \dots x^k(t)]^{(k)}` solves `v̇(t) = (A(t))^{[k]} v(t)` at `t`. -/
theorem hasDerivAt_compoundLex_cols (k : ℕ) {n : ℕ} {x : Fin k → ℝ → Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hx : ∀ j i, HasDerivAt (fun s ↦ x j s i) ((A *ᵥ x j t) i) t) :
    HasDerivAt (fun s ↦ compoundLex k (Matrix.of fun i j ↦ x j s i))
      (additiveCompoundLex k A * compoundLex k (Matrix.of fun i j ↦ x j t i)) t := by
  rw [additiveCompoundLex_mul_compoundLex]
  exact hasDerivAt_compoundLex_of_entries k
    (Φ := fun s ↦ Matrix.of fun i j ↦ x j s i)
    (Φ' := Matrix.of fun i j ↦ (A *ᵥ x j t) i) (fun i j ↦ hx j i)

/-- **LTI matrix exponential derivative (L406).** For `A : Matrix (Fin n) (Fin n) ℝ`,
`d/dt (exp (t • A))^{(k)} = A^{[k]} (exp (t • A))^{(k)}`. -/
theorem hasDerivAt_compoundLex_exp_smul (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ compoundLex k (NormedSpace.exp (s • A)))
      (additiveCompoundLex k A * compoundLex k (NormedSpace.exp (t • A))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  exact hasDerivAt_compoundLex_of_mul k fun i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i) j

/-- **LTI multiplicative-additive exponential identity:** `(exp (t • A))^{(k)} = exp (t • A^{[k]})`.
-/
theorem compoundLex_exp_smul (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    compoundLex k (NormedSpace.exp (t • A)) =
      NormedSpace.exp (t • additiveCompoundLex k A) := by
  open scoped Matrix.Norms.Operator in
  have hsol := TauCeti.eq_dysonSeriesLeft_mul
    (p := fun _ : ℝ ↦ additiveCompoundLex k A) continuous_const
    (hasDerivAt_compoundLex_exp_smul k A) t
  rw [TauCeti.dysonSeriesLeft_const, zero_smul, NormedSpace.exp_zero, compoundLex_one,
    Matrix.mul_one] at hsol
  exact hsol

/-- If `T : Matrix (Fin n) (Fin n) R` is upper triangular, then `additiveCompoundLex k T` is
upper triangular in the lexicographical order. -/
theorem isUpperTriangular_additiveCompoundLex_of_isUpperTriangular (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (additiveCompoundLex k T).IsUpperTriangular := by
  intro r c hcr
  change c < r at hcr
  have hlt : toLex (((indQZero n k).symm c : Fin k → Fin n)) <
      toLex (((indQZero n k).symm r : Fin k → Fin n)) :=
    (indQZero_lt_iff n k _ _).mp (by simpa only [Equiv.apply_symm_apply] using hcr)
  rw [additiveCompoundLex_apply_eq_sum_updateCol]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let α := (indQZero n k).symm r
  let β := (indQZero n k).symm c
  let M : Matrix (Fin k) (Fin k) R :=
    ((1 : Matrix (Fin n) (Fin n) R).submatrix α β).updateCol j (fun i ↦ T (α i) (β j))
  obtain ⟨i₀, hi₀_eq, hi₀_lt⟩ := hlt
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hzero : ∏ i : Fin k, M (σ i) i = 0 by rw [hzero, smul_zero]
  by_contra hprod
  have hle : ∀ i : Fin k, (α (σ i) : ℕ) ≤ (β i : ℕ) := by
    intro i
    have hi : M (σ i) i ≠ 0 :=
      fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    by_contra hgt
    push Not at hgt
    by_cases hij : i = j
    · subst hij
      have h0 : M (σ i) i = 0 := by
        dsimp only [M]
        rw [Matrix.updateCol_self]
        exact hT (Fin.lt_def.mpr hgt)
      exact hi h0
    · have h0 : M (σ i) i = 0 := by
        dsimp only [M]
        rw [Matrix.updateCol_ne hij, Matrix.submatrix_apply, Matrix.one_apply]
        have hne : α (σ i) ≠ β i := fun h ↦ by omega
        simp [hne]
      exact hi h0
  have hmap : ∀ i ∈ Finset.Iic i₀, σ i ∈ Finset.Iio i₀ := by
    intro i hi
    rw [Finset.mem_Iic] at hi
    rw [Finset.mem_Iio]
    have h1 : α (σ i) < α i₀ :=
      lt_of_le_of_lt (Fin.le_def.mpr (hle i)) (lt_of_le_of_lt (β.monotone hi) hi₀_lt)
    exact α.lt_iff_lt.mp h1
  have hcard : (Finset.Iic i₀).card ≤ (Finset.Iio i₀).card :=
    Finset.card_le_card_of_injOn σ (fun i hi ↦ Finset.mem_coe.mpr (hmap i hi))
      (fun a _ b _ hab ↦ σ.injective hab)
  rw [Fin.card_Iic, Fin.card_Iio] at hcard
  omega

/-- On an upper-triangular matrix `T`, the diagonal entries of `additiveCompoundLex k T` are the
`k`-fold sums of diagonal entries of `T`. -/
theorem additiveCompoundLex_diag_of_isUpperTriangular (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (r : Fin (n.choose k)) :
    additiveCompoundLex k T r r =
      ∑ i : Fin k, T ((indQZero n k).symm r i) ((indQZero n k).symm r i) := by
  let α : Fin k ↪o Fin n := (indQZero n k).symm r
  rw [additiveCompoundLex_apply_eq_sum_updateCol]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let M : Matrix (Fin k) (Fin k) R :=
    ((1 : Matrix (Fin n) (Fin n) R).submatrix α α).updateCol j (fun i ↦ T (α i) (α j))
  have hup : M.IsUpperTriangular := by
    intro i l hil
    change l < i at hil
    by_cases hlj : l = j
    · subst hlj
      dsimp only [M]
      rw [Matrix.updateCol_self]
      exact hT (α.strictMono hil)
    · dsimp only [M]
      rw [Matrix.updateCol_ne hlj, Matrix.submatrix_apply, Matrix.one_apply]
      have hne : α i ≠ α l := fun h ↦ hil.ne (α.injective h).symm
      simp [hne]
  rw [Matrix.det_of_isUpperTriangular hup,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hself : M j j = T (α j) (α j) := by dsimp only [M]; rw [Matrix.updateCol_self]
  have hrest : ∏ i ∈ Finset.univ.erase j, M i i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    dsimp only [M]
    rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1, Matrix.submatrix_apply, Matrix.one_apply_eq]
  rw [hself, hrest, mul_one]

/-- Characteristic polynomial of `additiveCompoundLex k T` for an upper-triangular matrix `T`. -/
theorem charpoly_additiveCompoundLex_of_isUpperTriangular (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (additiveCompoundLex k T).charpoly =
      ∏ r : Fin (n.choose k),
        (Polynomial.X - Polynomial.C (∑ i : Fin k,
          T ((indQZero n k).symm r i) ((indQZero n k).symm r i))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _
    (isUpperTriangular_additiveCompoundLex_of_isUpperTriangular k hT)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [additiveCompoundLex_diag_of_isUpperTriangular k hT r]

/-- **Additive spectral property (Section 2.1.1, lines 427–432).** If `A : Matrix (Fin n) (Fin n) ℂ`
has eigenvalues `lam : Fin n → ℂ` (counting multiplicity), then the characteristic polynomial of
`additiveCompoundLex k A` factors into `X - C (∑ i, lam (α i))` over all `α ∈ Q(n, k)`. -/
theorem charpoly_additiveCompoundLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (additiveCompoundLex k A).charpoly =
      ∏ r : Fin (n.choose k),
        (Polynomial.X - Polynomial.C (∑ i : Fin k, lam ((indQZero n k).symm r i))) := by
  obtain ⟨U, hU, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hlam
  let T := star U * A * U
  have hmul_unit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hstar_unit : IsUnit (star U) :=
    ⟨⟨star U, U, hmul_unit, Matrix.mem_unitaryGroup_iff.mp hU⟩, rfl⟩
  have hT_eq : T = star U * A * (star U)⁻¹ := by
    have hs : (star U)⁻¹ = U := Matrix.inv_eq_right_inv hmul_unit
    rw [hs]
  have hconj : additiveCompoundLex k T =
      compoundLex k (star U) * additiveCompoundLex k A * (compoundLex k (star U))⁻¹ := by
    rw [hT_eq, additiveCompoundLex_conj k hstar_unit]
  have hchar : (additiveCompoundLex k A).charpoly = (additiveCompoundLex k T).charpoly := by
    have hu : IsUnit (compoundLex k (star U)) := isUnit_compoundLex_of_isUnit k hstar_unit
    have hdet : IsUnit (compoundLex k (star U)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hconj, Matrix.charpoly_mul_comm _ (compoundLex k (star U))⁻¹, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hchar, charpoly_additiveCompoundLex_of_isUpperTriangular k htri]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdiag ((indQZero n k).symm r i)]
  simp

/-- Eigenvalues of `additiveCompoundLex k A` over `ℂ` as a multiset of `k`-fold eigenvalue sums. -/
theorem roots_charpoly_additiveCompoundLex_complex (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {lam : Fin n → ℂ} (hlam : (List.ofFn lam : Multiset ℂ) = A.charpoly.roots) :
    (additiveCompoundLex k A).charpoly.roots =
      Finset.univ.val.map fun r ↦ ∑ i : Fin k, lam ((indQZero n k).symm r i) := by
  rw [charpoly_additiveCompoundLex_complex k A hlam, Finset.prod_eq_multiset_prod]
  have hmap :
      (Finset.univ.val.map fun r : Fin (n.choose k) ↦
        Polynomial.X - Polynomial.C (∑ i : Fin k, lam ((indQZero n k).symm r i))) =
      (Finset.univ.val.map fun r : Fin (n.choose k) ↦
        ∑ i : Fin k, lam ((indQZero n k).symm r i)).map
        fun a ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Hurwitz criterion for `additiveCompoundLex` (L433).** For `A : Matrix (Fin n) (Fin n) ℝ`
with complex eigenvalues `lam : Fin n → ℂ`, `A^{[k]}` is Hurwitz stable if and only if every
`k`-fold sum `∑ i, lam (α i)` has strictly negative real part. -/
theorem isHurwitzStable_additiveCompoundLex_iff (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℂ}
    (hlam : (List.ofFn lam : Multiset ℂ) = (A.map (algebraMap ℝ ℂ)).charpoly.roots) :
    (additiveCompoundLex k A).IsHurwitzStable ↔
      ∀ r : Fin (n.choose k), (∑ i : Fin k, lam ((indQZero n k).symm r i)).re < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  have hcp : ((additiveCompoundLex k A).charpoly).map (algebraMap ℝ ℂ) =
      ∏ r : Fin (n.choose k),
        (Polynomial.X - Polynomial.C (∑ i : Fin k, lam ((indQZero n k).symm r i))) := by
    rw [← Matrix.charpoly_map, map_additiveCompoundLex,
      charpoly_additiveCompoundLex_complex k _ hlam]
  constructor
  · intro hhur r
    refine hhur (∑ i : Fin k, lam ((indQZero n k).symm r i)) ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r)
      (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
  · intro hneg z hz
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcp, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hz
    obtain ⟨r, -, hr⟩ := hz
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
    rw [hr]
    exact hneg r

/-- **Exponential decay of `k`-parallelotope volume (L433–434).** If `A^{[k]}` is Hurwitz stable,
then along any `k` solutions `x j` of `ẋ^j = A x^j`, the `k`-parallelotope volume decays
exponentially for `t ≥ 0`. -/
theorem kParallelepipedVol_exp_decay_of_isHurwitzStable (k : ℕ) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hH : (additiveCompoundLex k A).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (x : Fin k → ℝ → Fin n → ℝ),
        (∀ j t, HasDerivAt (x j) (A *ᵥ x j t) t) →
        ∀ t : ℝ, 0 ≤ t →
          MeasureTheory.kParallelepipedVol (fun j ↦ WithLp.toLp 2 (x j t)) ≤
            K * Real.exp (-α * t) *
              MeasureTheory.kParallelepipedVol (fun j ↦ WithLp.toLp 2 (x j 0)) := by
  obtain ⟨K₀, α, hK₀, hα, hdec⟩ := hH.exists_exp_decay
  let c : ℝ := Real.sqrt (n.choose k : ℝ) + 1
  refine ⟨c * K₀, α, mul_pos (by positivity) hK₀, hα, fun x hx t ht ↦ ?_⟩
  let v : ℝ → Fin (n.choose k) → ℝ := fun s r ↦
    compoundLex k (Matrix.of fun i j ↦ x j s i) r
      ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
  have hv_ode : ∀ s : ℝ, HasDerivAt v ((additiveCompoundLex k A) *ᵥ v s) s := by
    intro s
    have hmat := hasDerivAt_compoundLex_cols k (A := A) (t := s)
      (fun j i ↦ hasDerivAt_pi.mp (hx j s) i)
    refine (hasDerivAt_pi.mpr fun r ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hmat r)
        ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩).congr_deriv ?_
    ext r
    simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hnorm_bound : ∀ s : ℝ,
      MeasureTheory.kParallelepipedVol (fun j ↦ WithLp.toLp 2 (x j s)) =
        ‖WithLp.toLp 2 (v s)‖ := fun s ↦ kParallelepipedVol_eq_norm_compoundLex _
  rw [hnorm_bound t, hnorm_bound 0]
  have hsup_le_l2 : ‖v 0‖ ≤ ‖WithLp.toLp 2 (v 0)‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro r
    simpa [PiLp.toLp_apply] using PiLp.norm_apply_le (WithLp.toLp 2 (v 0)) r
  have hl2_le_sup : ‖WithLp.toLp 2 (v t)‖ ≤ c * ‖v t‖ := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ r : Fin (n.choose k), ‖(WithLp.toLp 2 (v t)).ofLp r‖ ^ 2 ≤
        (n.choose k : ℝ) * ‖v t‖ ^ 2 := by
      calc
        ∑ r : Fin (n.choose k), ‖(WithLp.toLp 2 (v t)).ofLp r‖ ^ 2
          ≤ ∑ _r : Fin (n.choose k), ‖v t‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr : ‖v t r‖ ≤ ‖v t‖ := norm_le_pi_norm (v t) r
            exact pow_le_pow_left₀ (norm_nonneg _) hr 2
        _ = (n.choose k : ℝ) * ‖v t‖ ^ 2 := by simp
    calc
      Real.sqrt (∑ r : Fin (n.choose k), ‖(WithLp.toLp 2 (v t)).ofLp r‖ ^ 2)
        ≤ Real.sqrt ((n.choose k : ℝ) * ‖v t‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (n.choose k : ℝ) * ‖v t‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ c * ‖v t‖ := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (norm_nonneg _)
  calc
    ‖WithLp.toLp 2 (v t)‖ ≤ c * ‖v t‖ := hl2_le_sup
    _ ≤ c * (K₀ * Real.exp (-α * t) * ‖v 0‖) :=
      mul_le_mul_of_nonneg_left (hdec t ht v hv_ode) (by positivity)
    _ ≤ c * (K₀ * Real.exp (-α * t) * ‖WithLp.toLp 2 (v 0)‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsup_le_l2 (mul_nonneg hK₀.le (Real.exp_nonneg _)))
        (by positivity)
    _ = c * K₀ * Real.exp (-α * t) * ‖WithLp.toLp 2 (v 0)‖ := by ring

end AdditiveCompoundProperties

end Papers.arxiv_2401_02100
