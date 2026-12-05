module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.LCD
public import Papers.arxiv_2411_09829.ScalarProducts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Transpose Formulas and Left LCD Criteria for Twisted Generator Matrices

Over an associative or commutative ring `R` and field `F` equipped with a ring automorphism
`θ : R ≃+* R` (or `θ : F ≃+* F`), this module formalizes Section 3 (`lines 639–675`) of
`arXiv:2411.09829v1` inside `namespace Papers.«arxiv-2411.09829»`:

* **Transpose of `y * G` (`Lemma 3.2`, `main.tex:641-644`)**: over a commutative ring `R`,
  `(y * G)^t = (φ⁻¹(G))^t · y^t` (`Matrix.transpose_vecStarMul`), together with its
  `∘`-product form `Matrix.rowAutAddEquiv_transpose_vecStarMul` and a counterexample over
  `GaloisField 2 2` (`Matrix.lemma_3_2_counterexample`) showing that the printed formula
  `(y * G)^t = φ(G)^t * φ⁻¹(y^t)` does not hold when `n ≥ 2` and `θ ≠ id`.
* **Necessary and sufficient left `*-LCD` criteria (`Theorem 3.3`, `\label{thm:LCD}`,
  `main.tex:654-657`)**: exact disjointness characterization
  `Matrix.isLeftStarLCD_starRowSpan_iff` for `starRowSpan θ G = F^k * G` over a field `F`, its
  classical specialization `Matrix.isLeftStarLCD_starRowSpan_refl_iff` recovering Massey's Gram
  invertibility criterion `IsUnit (G * Gᵀ)` when `θ = RingEquiv.refl F`, and counterexamples
  over `GaloisField 2 2` (`Matrix.theorem_3_3_forward_counterexample` and
  `Matrix.theorem_3_3_converse_counterexample`) showing that neither implication in
  `Submodule.IsLeftStarLCD θ (starRowSpan θ G) ↔ IsUnit (autStarMul θ G (rowAutAddEquiv θ G)ᵀ)`
  holds in general for nontrivial automorphisms.
* **Analogues for the remaining orthogonals and right linear codes (`Remarks 3.4`,
  `main.tex:667-671`, and `line 675`)**: characterizations for `IsLeftCircLCD`, `IsRightStarLCD`,
  and `IsRightCircLCD`, right linear codes `H R^k` (`Matrix.colSpan`, `Matrix.colStarSpan`,
  `Matrix.colCircSpan`) with classical criterion `IsUnit (Hᵀ * H)`, and the Euclidean dual
  image identities `rightStarOrth θ C = colAutAddEquiv θ '' C.euclideanDual` and
  `rightCircOrth θ C = (colAutAddEquiv θ).symm '' C.euclideanDual`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* Transpose formulas and Lemma 3.2 counterexample (`namespace Matrix`):
  `Matrix.transpose_vecStarMul`, `Matrix.transpose_autStarMul_rowVecAddEquiv`,
  `Matrix.rowAutAddEquiv_transpose_vecStarMul`, `Matrix.lemma_3_2_counterexample`.
* Left `*-LCD` characterizations and Theorem 3.3 counterexamples (`namespace Matrix`):
  `Matrix.isLeftStarLCD_starRowSpan_iff`, `Matrix.isLeftStarLCD_starRowSpan_refl_iff`,
  `Matrix.theorem_3_3_forward_counterexample`, `Matrix.theorem_3_3_converse_counterexample`.
* Analogues for `∘` / right orthogonals and right linear codes (`namespace Matrix`):
  `Matrix.isLeftCircLCD_circRowSpan_iff`, `Matrix.isRightStarLCD_starRowSpan_iff`,
  `Matrix.isRightCircLCD_circRowSpan_iff`, `Matrix.colSpan`, `Matrix.colStarSpan`,
  `Matrix.colCircSpan`, `Matrix.isRightDotLCD_colSpan_iff_isUnit`,
  `Matrix.rightStarOrth_coe_eq_image_euclideanDual`,
  `Matrix.rightCircOrth_coe_eq_symm_image_euclideanDual`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 3,
lines 641–675):
* Lemma 3.2 (`lines 641–644`): `Matrix.transpose_vecStarMul`,
  `Matrix.transpose_autStarMul_rowVecAddEquiv`, `Matrix.rowAutAddEquiv_transpose_vecStarMul`,
  `Matrix.lemma_3_2_counterexample`.
* Theorem 3.3 (`\label{thm:LCD}`, `lines 654–657`): `Matrix.isLeftStarLCD_starRowSpan_iff`,
  `Matrix.isLeftStarLCD_starRowSpan_refl_iff`, `Matrix.theorem_3_3_forward_counterexample`,
  `Matrix.theorem_3_3_converse_counterexample`.
* Remarks 3.4 (`lines 667–671`): `Matrix.isLeftCircLCD_circRowSpan_iff`,
  `Matrix.isRightStarLCD_starRowSpan_iff`, `Matrix.isRightCircLCD_circRowSpan_iff`,
  `Matrix.colSpan`, `Matrix.colStarSpan`, `Matrix.colCircSpan`,
  `Matrix.isRightDotLCD_colSpan_iff_isUnit`.
* Dual-code image remark (`line 675`): `Matrix.rightStarOrth_coe_eq_image_euclideanDual`,
  `Matrix.rightCircOrth_coe_eq_symm_image_euclideanDual`.

-/

@[expose] public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Transpose of `y * G` (Lemma 3.2) -/

section TransposeVecStarMul

variable {k n : ℕ} {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the column transpose of `vecStarMul θ y G` equals
`((rowAutAddEquiv θ).symm G)ᵀ * (rowVecAddEquiv y)ᵀ`. -/
theorem transpose_vecStarMul (θ : R ≃+* R) (y : Fin k → R) (G : Matrix (Fin k) (Fin n) R) :
    (rowVecAddEquiv (vecStarMul θ y G))ᵀ =
      ((rowAutAddEquiv θ).symm G)ᵀ * (rowVecAddEquiv y)ᵀ := by
  ext i j
  rw [Fin.eq_zero j, transpose_apply, rowVecAddEquiv_apply, vecStarMul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [transpose_apply, rowAutAddEquiv_symm_apply, transpose_apply, rowVecAddEquiv_apply, mul_comm]

/-- Matrix-row version of `Matrix.transpose_vecStarMul`. -/
theorem transpose_autStarMul_rowVecAddEquiv (θ : R ≃+* R) (y : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) :
    (autStarMul θ (rowVecAddEquiv y) G)ᵀ =
      ((rowAutAddEquiv θ).symm G)ᵀ * (rowVecAddEquiv y)ᵀ := by
  rw [← rowVecAddEquiv_vecStarMul, transpose_vecStarMul]

/-- `*`-product form of `Matrix.transpose_vecStarMul`: applying `rowAutAddEquiv θ` to `(y * G)ᵀ`
yields `autStarMul θ (rowAutAddEquiv θ ((rowAutAddEquiv θ).symm G)ᵀ)
(rowAutAddEquiv θ (rowVecAddEquiv y)ᵀ)`. -/
theorem rowAutAddEquiv_transpose_vecStarMul (θ : R ≃+* R) (y : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) :
    rowAutAddEquiv θ (rowVecAddEquiv (vecStarMul θ y G))ᵀ =
      autStarMul θ (rowAutAddEquiv θ ((rowAutAddEquiv θ).symm G)ᵀ)
        (rowAutAddEquiv θ (rowVecAddEquiv y)ᵀ) := by
  rw [transpose_vecStarMul, rowAutAddEquiv_mul]

/-- `∘`-product form of `Matrix.transpose_vecStarMul`: applying `(rowAutAddEquiv θ).symm` to
`(y * G)ᵀ` yields `autCircMul θ ((rowAutAddEquiv θ).symm ((rowAutAddEquiv θ).symm G)ᵀ)
((rowAutAddEquiv θ).symm (rowVecAddEquiv y)ᵀ)`. -/
theorem rowAutAddEquiv_symm_transpose_vecStarMul (θ : R ≃+* R) (y : Fin k → R)
    (G : Matrix (Fin k) (Fin n) R) :
    (rowAutAddEquiv θ).symm (rowVecAddEquiv (vecStarMul θ y G))ᵀ =
      autCircMul θ ((rowAutAddEquiv θ).symm ((rowAutAddEquiv θ).symm G)ᵀ)
        ((rowAutAddEquiv θ).symm (rowVecAddEquiv y)ᵀ) := by
  rw [transpose_vecStarMul, rowAutAddEquiv_symm_mul]

/-- Counterexample over `𝔽₄` (`GaloisField 2 2`) with Frobenius `θ` showing that
`φ(G)^t * φ⁻¹(y^t)` does not in general equal `(y * G)^t` when `n ≥ 2`. -/
theorem lemma_3_2_counterexample :
    let θ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ (y : Fin 1 → GaloisField 2 2) (G : Matrix (Fin 1) (Fin 2) (GaloisField 2 2)),
      autStarMul θ (rowAutAddEquiv θ G)ᵀ ((rowAutAddEquiv θ).symm (rowVecAddEquiv y)ᵀ) ≠
        (autStarMul θ (rowVecAddEquiv y) G)ᵀ := by
  intro θ
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  let y : Fin 1 → GaloisField 2 2 := ![ω]
  let G : Matrix (Fin 1) (Fin 2) (GaloisField 2 2) := Matrix.of ![![1, 1]]
  refine ⟨y, G, fun heq ↦ ?_⟩
  have h10 := congrArg (fun M ↦ M 1 0) heq
  simp only [autStarMul_apply, Fin.sum_univ_one, transpose_apply, rowAutAddEquiv_apply,
    rowAutAddEquiv_symm_apply, rowVecAddEquiv_apply, y, G, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, neg_zero, sub_zero, zpow_zero, zpow_one,
    cons_val_zero, cons_val_one] at h10
  change 1 * θ ω = ω * 1 at h10
  rw [frobeniusEquiv_def] at h10
  exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω + h10 - ω ^ 2 * h2)

end TransposeVecStarMul

/-! ### Left `*-LCD` characterizations and Theorem 3.3 counterexamples -/

section LeftStarLCDCriteria

variable {k n : ℕ} {F : Type*} [Field F]

/-- Over a field `F`, `starRowSpan θ G = F^k * G` is left `θ`-`*`-LCD if and only if the untwisted
row space `((rowAutAddEquiv θ).symm G).generatedBy` is disjoint from the Euclidean dual of the
`F`-span of its `(colAutAddEquiv θ).symm` image. -/
theorem isLeftStarLCD_starRowSpan_iff (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    Submodule.IsLeftStarLCD θ (starRowSpan θ G) ↔
      Disjoint ((rowAutAddEquiv θ).symm G).generatedBy
        (Submodule.span F
          ((colAutAddEquiv θ).symm ''
            (((rowAutAddEquiv θ).symm G).generatedBy : Set (Fin n → F)))).euclideanDual := by
  rw [Submodule.isLeftStarLCD_def, starRowSpan_eq_generatedBy,
    leftStarOrthSubmodule_eq_euclideanDual_span]

/-- Classical specialization (`θ = RingEquiv.refl F`) of `Matrix.isLeftStarLCD_starRowSpan_iff`:
when `G` has linearly independent rows, `starRowSpan (RingEquiv.refl F) G` is left `*`-LCD if and
only if the `k × k` Gram matrix `G * Gᵀ` is invertible. -/
theorem isLeftStarLCD_starRowSpan_refl_iff {G : Matrix (Fin k) (Fin n) F}
    (hG : LinearIndependent F G.row) :
    Submodule.IsLeftStarLCD (RingEquiv.refl F) (starRowSpan (RingEquiv.refl F) G) ↔
      IsUnit (G * Gᵀ) := by
  rw [Submodule.isLeftStarLCD_refl_iff, starRowSpan_refl_eq_generatedBy,
    generatedBy_isLCD_iff_isUnit_mul_transpose hG]

/-- Counterexample over `𝔽₄` (`GaloisField 2 2`) with Frobenius `θ` showing that
`Submodule.IsLeftStarLCD θ (starRowSpan θ G)` does not imply invertibility of `G * φ(G)ᵀ`:
for `G = ![![1, 1]] : Matrix (Fin 1) (Fin 2) 𝔽₄`, `starRowSpan θ G` is left `θ`-`*`-LCD` while
`G * φ(G)ᵀ = 0`. -/
theorem theorem_3_3_forward_counterexample :
    let θ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ G : Matrix (Fin 1) (Fin 2) (GaloisField 2 2),
      LinearIndependent (GaloisField 2 2) G.row ∧
      Submodule.IsLeftStarLCD θ (starRowSpan θ G) ∧
      ¬ IsUnit (autStarMul θ G (rowAutAddEquiv θ G)ᵀ) := by
  intro θ
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  let G : Matrix (Fin 1) (Fin 2) (GaloisField 2 2) := Matrix.of ![![1, 1]]
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [← Matrix.vecMul_injective_iff]
    intro u v huv
    ext i
    rw [Fin.eq_zero i]
    have h0 := congrFun huv 0
    simpa [G, vecMul, dotProduct] using h0
  · rw [Submodule.isLeftStarLCD_iff_forall]
    intro x hx horth
    obtain ⟨u, rfl⟩ := mem_starRowSpan.mp hx
    have h1 := horth (vecStarMul θ ![ω] G) (mem_starRowSpan.mpr ⟨![ω], rfl⟩)
    rw [autStarDot_eq_sum, Fin.sum_univ_two] at h1
    simp only [vecStarMul_apply, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, neg_zero, zpow_zero, zpow_neg, zpow_one, G, Matrix.of_apply,
      cons_val_zero, cons_val_one, map_one, mul_one] at h1
    change u 0 * ω + u 0 * (θ.symm ω) = 0 at h1
    have hinv_ω : θ.symm ω = ω ^ 2 := by
      have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
      apply (θ : GaloisField 2 2 ≃+* GaloisField 2 2).injective
      rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def]
      linear_combination -ω * h3
    rw [hinv_ω] at h1
    have hu0 : u 0 = 0 := by linear_combination u 0 * hω - h1
    ext j
    fin_cases j <;> simp [vecStarMul_apply, hu0]
  · have hzero : autStarMul θ G (rowAutAddEquiv θ G)ᵀ = 0 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, autStarMul_apply, Fin.sum_univ_two]
      simp only [transpose_apply, rowAutAddEquiv_apply, G, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_self, zero_sub, zpow_zero, zpow_neg,
        zpow_one, cons_val_zero, cons_val_one, map_one, mul_one, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero 1
    rw [hzero]
    exact not_isUnit_zero

/-- Counterexample over `𝔽₄` (`GaloisField 2 2`) with Frobenius `θ` showing that invertibility of
`G * φ(G)ᵀ` does not imply `Submodule.IsLeftStarLCD θ (starRowSpan θ G)`:
for `G = ![![1, ω, 1], ![0, 1, 0]] : Matrix (Fin 2) (Fin 3) 𝔽₄`, `G * φ(G)ᵀ` has determinant `1`
and is invertible in `Matrix (Fin 2) (Fin 2) 𝔽₄`, while `(1, 0, 1)` lies in both
`starRowSpan θ G` and its left `*`-orthogonal. -/
theorem theorem_3_3_converse_counterexample :
    let θ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ G : Matrix (Fin 2) (Fin 3) (GaloisField 2 2),
      LinearIndependent (GaloisField 2 2) G.row ∧
      IsUnit (autStarMul θ G (rowAutAddEquiv θ G)ᵀ) ∧
      ¬ Submodule.IsLeftStarLCD θ (starRowSpan θ G) := by
  intro θ
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hθ2 : θ ^ (2 : ℤ) = 1 := by
    ext z; exact TauCeti.FiniteField.frobeniusEquiv_involutive hcard z
  have hθm1 : θ ^ (-1 : ℤ) = θ := by
    calc θ ^ (-1 : ℤ) = θ ^ (-1 : ℤ) * 1 := (mul_one _).symm
      _ = θ ^ (-1 : ℤ) * θ ^ (2 : ℤ) := by rw [hθ2]
      _ = θ ^ ((-1 : ℤ) + 2) := (zpow_add θ (-1) 2).symm
      _ = θ := by norm_num
  have hθm2 : θ ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, hθ2, inv_one]
  let G : Matrix (Fin 2) (Fin 3) (GaloisField 2 2) :=
    Matrix.of ![![1, ω, 1], ![0, 1, 0]]
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [← Matrix.vecMul_injective_iff]
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [G, vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      cons_val_zero, cons_val_one, mul_zero, add_zero, mul_one] at h0 h1
    ext i
    fin_cases i
    · simpa using h0
    · simp only [Fin.mk_one, Fin.isValue] at h1 ⊢
      linear_combination h1 - h0 * ω
  · have hgram : autStarMul θ G (rowAutAddEquiv θ G)ᵀ =
        Matrix.of ![![1, ω], ![ω, 1]] := by
      ext i j
      rw [autStarMul_apply, Fin.sum_univ_three]
      simp only [transpose_apply, rowAutAddEquiv_apply, G, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, cons_val', cons_val_zero, cons_val_fin_one,
          CharP.cast_eq_zero, sub_self, zpow_ofNat, pow_zero, RingAut.one_apply, mul_one,
          cons_val_one, zero_sub, Int.reduceNeg, hθm1, hθm2, cons_val, map_one,
          Nat.succ_eq_add_one, Nat.reduceAdd, add_eq_right]
        rw [frobeniusEquiv_def]
        linear_combination h3 + h2
      · simp [hθm1, hθm2]
      · simp [hθm1]
      · simp [hθm1]
    have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
    rw [isUnit_iff_isUnit_det, hgram, det_fin_two]
    simp only [Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one, mul_one]
    have hdet : 1 - ω * ω = ω := by
      linear_combination -hω + h2
    rw [hdet, isUnit_iff_ne_zero]
    exact hω0
  · rw [Submodule.isLeftStarLCD_iff_forall]
    intro hLCD
    let w : Fin 3 → GaloisField 2 2 := vecStarMul θ ![1, ω] G
    have hw_eq : w = ![1, 0, 1] := by
      ext j
      dsimp only [w]
      rw [vecStarMul_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero,
        hθm1, G, Matrix.of_apply, cons_val_zero, cons_val_one]
      fin_cases j
      · simp
      · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, RingAut.one_apply,
          one_mul, map_one, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd]
        exact CharTwo.add_self_eq_zero _
      · simp
    have hw_orth : ∀ c ∈ starRowSpan θ G, autStarDot θ w c = 0 := by
      intro c hc
      obtain ⟨v, rfl⟩ := mem_starRowSpan.mp hc
      rw [hw_eq, autStarDot_eq_sum, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, neg_zero, zpow_zero, hθm1, hθm2, cons_val_zero, cons_val_one,
        cons_val, one_mul, zero_mul, add_zero]
      have hc02 : vecStarMul θ v G 0 = vecStarMul θ v G 2 := by
        rw [vecStarMul_apply, vecStarMul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [G]
      rw [hc02]
      exact CharTwo.add_self_eq_zero _
    have hw0 := hLCD w (mem_starRowSpan.mpr ⟨![1, ω], rfl⟩) hw_orth
    rw [hw_eq] at hw0
    exact one_ne_zero (α := GaloisField 2 2) (congrFun hw0 0)

end LeftStarLCDCriteria

/-! ### Remaining orthogonals, right linear codes, and dual-code image identities -/

section RemainingOrthogonalsAndRightCodes

variable {k n : ℕ} {R : Type*} [Ring R]

/-- Right linear code `H R^k = {H *ᵥ v | v : Fin k → R}` generated by the columns of an `n × k`
matrix `H` over an arbitrary ring `R`. -/
def colSpan (H : Matrix (Fin n) (Fin k) R) : Set (Fin n → R) :=
  {x | ∃ v : Fin k → R, H *ᵥ v = x}

theorem colSpan_def (H : Matrix (Fin n) (Fin k) R) :
    colSpan H = {x | ∃ v : Fin k → R, H *ᵥ v = x} := rfl

@[simp, grind =] theorem mem_colSpan {H : Matrix (Fin n) (Fin k) R} {x : Fin n → R} :
    x ∈ colSpan H ↔ ∃ v : Fin k → R, H *ᵥ v = x := Iff.rfl

/-- Right `*`-generated code `H * R^k =
{colVecAddEquiv.symm (autStarMul θ H (colVecAddEquiv v)) | v}` associated with a ring
automorphism `θ : R ≃+* R` and `H : Matrix (Fin n) (Fin k) R`. -/
def colStarSpan (θ : R ≃+* R) (H : Matrix (Fin n) (Fin k) R) : Set (Fin n → R) :=
  {x | ∃ v : Fin k → R, colVecAddEquiv.symm (autStarMul θ H (colVecAddEquiv v)) = x}

/-- Right `∘`-generated code `H ∘ R^k =
{colVecAddEquiv.symm (autCircMul θ H (colVecAddEquiv v)) | v}` associated with a ring
automorphism `θ : R ≃+* R` and `H : Matrix (Fin n) (Fin k) R`. -/
def colCircSpan (θ : R ≃+* R) (H : Matrix (Fin n) (Fin k) R) : Set (Fin n → R) :=
  {x | ∃ v : Fin k → R, colVecAddEquiv.symm (autCircMul θ H (colVecAddEquiv v)) = x}

/-- A right linear code `colSpan H` is classically right-LCD
(`colSpan H ∩ rightDotOrth (colSpan H) = {0}`) over a field `F` with linearly independent
columns if and only if `Hᵀ * H` is invertible. -/
theorem isRightDotLCD_colSpan_iff_isUnit {F : Type*} [Field F] {H : Matrix (Fin n) (Fin k) F}
    (hH : LinearIndependent F H.col) :
    (colSpan H ∩ rightDotOrth (colSpan H) = {0}) ↔ IsUnit (Hᵀ * H) := by
  have hcol : colSpan H = (Hᵀ.generatedBy : Set (Fin n → F)) := by
    ext x
    simp only [mem_colSpan, SetLike.mem_coe, mem_generatedBy_iff, vecMul_transpose]
  have hrow : LinearIndependent F Hᵀ.row := by
    simpa [Matrix.row_transpose] using hH
  rw [hcol, ← coe_euclideanDual_eq_rightDotOrth, ← Submodule.coe_inf,
    ← Submodule.bot_coe (R := F), SetLike.coe_set_eq, ← Submodule.isLCD_iff_inf_eq_bot,
    generatedBy_isLCD_iff_isUnit_mul_transpose hrow, transpose_transpose]

section FieldOrthogonalCriteria

variable {F : Type*} [Field F]

/-- Characterization of `Submodule.IsLeftCircLCD θ (circRowSpan θ G)` over a field `F`. -/
theorem isLeftCircLCD_circRowSpan_iff (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    Submodule.IsLeftCircLCD θ (circRowSpan θ G) ↔
      Disjoint (rowAutAddEquiv θ G).generatedBy
        (Submodule.span F
          (colAutAddEquiv θ ''
            ((rowAutAddEquiv θ G).generatedBy : Set (Fin n → F)))).euclideanDual := by
  rw [Submodule.isLeftCircLCD_def, circRowSpan_eq_generatedBy,
    leftCircOrthSubmodule_eq_euclideanDual_span]

/-- Characterization of `Submodule.IsRightStarLCD θ (starRowSpan θ G)` over a field `F`. -/
theorem isRightStarLCD_starRowSpan_iff (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    Submodule.IsRightStarLCD θ (starRowSpan θ G) ↔
      (((rowAutAddEquiv θ).symm G).generatedBy : Set (Fin n → F)) ∩
        (colAutAddEquiv θ ''
          (((rowAutAddEquiv θ).symm G).generatedBy.euclideanDual : Set (Fin n → F))) = {0} := by
  rw [Submodule.isRightStarLCD_def, starRowSpan_eq_generatedBy,
    rightStarOrth_eq_image_rightDotOrth, coe_euclideanDual_eq_rightDotOrth]

/-- Characterization of `Submodule.IsRightCircLCD θ (circRowSpan θ G)` over a field `F`. -/
theorem isRightCircLCD_circRowSpan_iff (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) F) :
    Submodule.IsRightCircLCD θ (circRowSpan θ G) ↔
      ((rowAutAddEquiv θ G).generatedBy : Set (Fin n → F)) ∩
        ((colAutAddEquiv θ).symm ''
          ((rowAutAddEquiv θ G).generatedBy.euclideanDual : Set (Fin n → F))) = {0} := by
  rw [Submodule.isRightCircLCD_def, circRowSpan_eq_generatedBy,
    rightCircOrth_eq_symm_image_rightDotOrth, coe_euclideanDual_eq_rightDotOrth]

/-- Over a commutative field `F`, the right `*`-orthogonal of a linear code `C` equals
`colAutAddEquiv θ '' C.euclideanDual` (`C^{*⊥} = φ(C^⊥)`). -/
theorem rightStarOrth_coe_eq_image_euclideanDual (θ : F ≃+* F) (C : Submodule F (Fin n → F)) :
    rightStarOrth θ (C : Set (Fin n → F)) =
      colAutAddEquiv θ '' (C.euclideanDual : Set (Fin n → F)) := by
  rw [rightStarOrth_eq_image_rightDotOrth, coe_euclideanDual_eq_rightDotOrth]

/-- Over a commutative field `F`, the right `∘`-orthogonal of a linear code `C` equals
`(colAutAddEquiv θ).symm '' C.euclideanDual` (`C^{∘⊥} = φ⁻¹(C^⊥)`). -/
theorem rightCircOrth_coe_eq_symm_image_euclideanDual (θ : F ≃+* F)
    (C : Submodule F (Fin n → F)) :
    rightCircOrth θ (C : Set (Fin n → F)) =
      (colAutAddEquiv θ).symm '' (C.euclideanDual : Set (Fin n → F)) := by
  rw [rightCircOrth_eq_symm_image_rightDotOrth, coe_euclideanDual_eq_rightDotOrth]

end FieldOrthogonalCriteria

end RemainingOrthogonalsAndRightCodes

end Matrix

end Papers.arxiv_2411_09829
