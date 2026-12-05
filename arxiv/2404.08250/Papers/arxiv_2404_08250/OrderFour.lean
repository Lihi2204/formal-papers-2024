module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Atul Gaur, "A Systematic Construction Approach for All $4\times 4$ Involutory MDS
   Matrices", arXiv:2404.08250, https://arxiv.org/abs/2404.08250, DOI:
   https://doi.org/10.1007/s12190-024-02142-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Papers.arxiv_2404_08250.EvenOrder

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Systematic Construction of All $4 \times 4$ Involutory MDS Matrices (`arXiv:2404.08250`, §§4–5)

This module formalizes Sections 4 and 5 of Yogesh Kumar, P. R. Mishra, Susanta Samanta, and
Atul Gaur, *A Systematic Construction Approach for All $4 \times 4$ Involutory MDS Matrices*
(`arXiv:2404.08250`).

## Main definitions

* `Papers.arxiv_2404_08250.mdsInvolutorySet`: the set $\mathcal{M}_4$ of all $4 \times 4$
  involutory MDS matrices (`main.tex:401`).
* `Papers.arxiv_2404_08250.normDiag`, `Papers.arxiv_2404_08250.normDiagSet`: the normalized
  diagonal matrices $\mathcal{D}_4 = \{\mathrm{Diag}(1, b_1, b_2, b_3) \mid b_i \in F^\times\}$
  (`main.tex:401, 1117`).
* `Papers.arxiv_2404_08250.diagConjRel`, `Papers.arxiv_2404_08250.diagConjClass`: the diagonal
  similarity equivalence relation $M \sim M'$ and equivalence classes $[R]$ (`main.tex:401, 647`).
* `Papers.arxiv_2404_08250.repC`, `repP`, `repMatrix`, `repSet`, `repMDSSet`: the 5-parameter
  representative form $R(p, q, r, c, d)$ and representative space $\mathcal{R}_4$
  (`main.tex:406-428`).
* `Papers.arxiv_2404_08250.charTwoSqrt`: the unique square root in a perfect field of
  characteristic 2 (in particular, every finite field $\mathbb{F}_{2^m}$).
* `Papers.arxiv_2404_08250.algSearchSpace`, `algOutput`: mathematical specification of
  Algorithm 1 (`main.tex:1130-1157`).

## Main results

* `Papers.arxiv_2404_08250.proposition_2`, `proposition_2_pow_two`: the unnumbered Proposition
  (`main.tex:436-471`), showing $|\mathcal{R}_4| = (|F| - 1)^5 = (2^m - 1)^5$.
* `Papers.arxiv_2404_08250.remark_1`: Remark 1 (`main.tex:538-540`), `(2^m - 1)^5 < 2^(8*m)`.
* `Papers.arxiv_2404_08250.theorem_4`: Theorem 4 (`\label{thm:4}`, `main.tex:546-619`), all
  entries of `C` and `P` are nonzero for any $4 \times 4$ involutory MDS matrix.
* `Papers.arxiv_2404_08250.corollary_1`: Corollary 1 (`\label{cor:1}`, `main.tex:623-641`),
  `r ≠ p * q` and `d ≠ 1` for MDS matrices in $\mathcal{R}_4$.
* `Papers.arxiv_2404_08250.theorem_5`: Theorem 5 (`\label{thm:5}`, `main.tex:646-845`), unique
  diagonal matrix `D ∈ D_4` for `M ∈ [R]`.
* `Papers.arxiv_2404_08250.existsUnique_rep_diag_of_mem_mdsInvolutorySet`,
  `mdsInvolutorySet_eq_biUnion`, `repProdDiagEquiv`, `card_mdsInvolutorySet`: complete unique
  factorization of $\mathcal{M}_4$ as $(\mathcal{R}_4 \cap \mathcal{M}_4) \times \mathcal{D}_4$
  (`main.tex:431, 650-845`).
* `Papers.arxiv_2404_08250.remark_2`: Remark 2 (`main.tex:1126-1128`), verifying the MDS property
  of a $4 \times 4$ involutory matrix only requires checking $1 \times 1$ and $2 \times 2$
  submatrices.
* `Papers.arxiv_2404_08250.algorithm1_correct`: soundness, completeness, and duplicate-freeness
  of Algorithm 1 (`main.tex:1130-1157`).
-/

public section

namespace Papers.arxiv_2404_08250

open scoped Matrix

/-! ### Helper evaluations of `finTwoEquiv 2` and characteristic-2 square roots -/

section Helpers

private lemma finTwoEquiv_two_inl_zero : finTwoEquiv 2 (Sum.inl 0) = 0 :=
  Fin.ext (by rw [finTwoEquiv_inl]; rfl)

private lemma finTwoEquiv_two_inl_one : finTwoEquiv 2 (Sum.inl 1) = 1 :=
  Fin.ext (by rw [finTwoEquiv_inl]; rfl)

private lemma finTwoEquiv_two_inr_zero : finTwoEquiv 2 (Sum.inr 0) = 2 :=
  Fin.ext (by rw [finTwoEquiv_inr]; rfl)

private lemma finTwoEquiv_two_inr_one : finTwoEquiv 2 (Sum.inr 1) = 3 :=
  Fin.ext (by rw [finTwoEquiv_inr]; rfl)

private lemma finTwoEquiv_two_symm_zero : (finTwoEquiv 2).symm 0 = Sum.inl 0 := by
  exact (finTwoEquiv 2).symm_apply_eq.mpr finTwoEquiv_two_inl_zero.symm

private lemma finTwoEquiv_two_symm_one : (finTwoEquiv 2).symm 1 = Sum.inl 1 := by
  exact (finTwoEquiv 2).symm_apply_eq.mpr finTwoEquiv_two_inl_one.symm

private lemma finTwoEquiv_two_symm_two : (finTwoEquiv 2).symm 2 = Sum.inr 0 := by
  exact (finTwoEquiv 2).symm_apply_eq.mpr finTwoEquiv_two_inr_zero.symm

private lemma finTwoEquiv_two_symm_three : (finTwoEquiv 2).symm 3 = Sum.inr 1 := by
  exact (finTwoEquiv 2).symm_apply_eq.mpr finTwoEquiv_two_inr_one.symm

/-- Unique square root in a perfect field of characteristic 2 (such as any finite field
$\mathbb{F}_{2^m}$), given by the inverse Frobenius automorphism. -/
noncomputable def charTwoSqrt {F : Type*} [Field F] [CharP F 2] [PerfectField F] (x : F) : F :=
  have : ExpChar F 2 := (expChar_prime_iff (R := F) Nat.prime_two).mpr ‹CharP F 2›
  have : PerfectRing F 2 := PerfectField.toPerfectRing (K := F) 2
  (frobeniusEquiv F 2).symm x

@[simp]
theorem charTwoSqrt_sq {F : Type*} [Field F] [CharP F 2] [PerfectField F] (x : F) :
    charTwoSqrt x ^ 2 = x := by
  unfold charTwoSqrt
  have : ExpChar F 2 := (expChar_prime_iff (R := F) Nat.prime_two).mpr ‹CharP F 2›
  have : PerfectRing F 2 := PerfectField.toPerfectRing (K := F) 2
  exact frobeniusEquiv_symm_pow_p F 2 x

@[simp]
theorem charTwoSqrt_pow_two {F : Type*} [Field F] [CharP F 2] [PerfectField F] (x : F) :
    charTwoSqrt (x ^ 2) = x := by
  unfold charTwoSqrt
  have : ExpChar F 2 := (expChar_prime_iff (R := F) Nat.prime_two).mpr ‹CharP F 2›
  have : PerfectRing F 2 := PerfectField.toPerfectRing (K := F) 2
  exact frobeniusEquiv_symm_pow F 2 x

/-- Characterization of `charTwoSqrt x = y` as `y ^ 2 = x` in a perfect field of characteristic 2.
-/
theorem charTwoSqrt_eq_iff {F : Type*} [Field F] [CharP F 2] [PerfectField F] {x y : F} :
    charTwoSqrt x = y ↔ y ^ 2 = x := by
  constructor
  · rintro rfl
    exact charTwoSqrt_sq x
  · rintro rfl
    exact charTwoSqrt_pow_two y

/-- In characteristic 2, squaring is injective on any field. -/
private lemma sq_injective_charTwo {F : Type*} [Field F] [CharP F 2] {x y : F} (h : x ^ 2 = y ^ 2) :
    x = y :=
  CharTwo.sq_inj.mp h

end Helpers

/-! ### Spaces $\mathcal{M}_4$, $\mathcal{D}_4$, equivalence relation, and $\mathcal{R}_4$ -/

section OrderFourDefs

/-- The set $\mathcal{M}_4$ of all $4 \times 4$ involutory MDS matrices over `F`
(`main.tex:401`). -/
def mdsInvolutorySet (F : Type*) [Field F] : Set (Matrix (Fin 4) (Fin 4) F) :=
  {M | IsInvolutory M ∧ IsMDSMatrix M}

/-- Membership characterization for `mdsInvolutorySet`. -/
theorem mem_mdsInvolutorySet_iff {F : Type*} [Field F] {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ mdsInvolutorySet F ↔ IsInvolutory M ∧ IsMDSMatrix M := by
  rfl

/-- Normalized $4 \times 4$ diagonal matrix $\mathrm{Diag}(1, b_1, b_2, b_3)$ (`main.tex:401`). -/
def normDiag {F : Type*} [Field F] (b₁ b₂ b₃ : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.diagonal ![1, b₁, b₂, b₃]

/-- The set $\mathcal{D}_4 = \{\mathrm{Diag}(1, b_1, b_2, b_3) \mid b_1, b_2, b_3 \in F^\times\}$
(`main.tex:401, 1117`). -/
def normDiagSet (F : Type*) [Field F] : Set (Matrix (Fin 4) (Fin 4) F) :=
  {D | ∃ b₁ b₂ b₃ : Fˣ, D = normDiag (b₁ : F) (b₂ : F) (b₃ : F)}

section NormDiagAPI

variable {F : Type*} [Field F]

/-- Membership characterization for `normDiagSet`. -/
theorem mem_normDiagSet_iff {D : Matrix (Fin 4) (Fin 4) F} :
    D ∈ normDiagSet F ↔ ∃ b₁ b₂ b₃ : Fˣ, D = normDiag (b₁ : F) (b₂ : F) (b₃ : F) := by
  rfl

/-- Entry `(1, 1)` of `normDiag b₁ b₂ b₃` is `b₁`. -/
theorem normDiag_apply_one (b₁ b₂ b₃ : F) : normDiag b₁ b₂ b₃ 1 1 = b₁ := by
  simp [normDiag]

/-- Entrywise formula for conjugation by `normDiag b₁ b₂ b₃`. -/
theorem inv_normDiag_mul_mul_normDiag_apply {b₁ b₂ b₃ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hb₃ : b₃ ≠ 0) (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4) :
    ((normDiag b₁ b₂ b₃)⁻¹ * M * normDiag b₁ b₂ b₃) i j =
      (![1, b₁, b₂, b₃] i)⁻¹ * M i j * ![1, b₁, b₂, b₃] j := by
  rw [normDiag]
  exact inv_diagonal_mul_mul_diagonal_apply
    (by intro k; fin_cases k <;> simp [hb₁, hb₂, hb₃]) M i j

/-- `normDiag b₁ b₂ b₃` is diagonal. -/
theorem isDiag_normDiag (b₁ b₂ b₃ : F) : (normDiag b₁ b₂ b₃).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `normDiag b₁ b₂ b₃` is nonsingular when `b₁, b₂, b₃` are nonzero. -/
theorem isUnit_normDiag {b₁ b₂ b₃ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    IsUnit (normDiag b₁ b₂ b₃) := by
  rw [normDiag, isUnit_diagonal_iff]
  intro i
  fin_cases i <;> simp [hb₁, hb₂, hb₃]

/-- Inverse of `normDiag b₁ b₂ b₃`. -/
theorem inv_normDiag {b₁ b₂ b₃ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    (normDiag b₁ b₂ b₃)⁻¹ = normDiag b₁⁻¹ b₂⁻¹ b₃⁻¹ := by
  rw [normDiag, inv_diagonal_eq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [normDiag]
  · intro i
    fin_cases i <;> simp [hb₁, hb₂, hb₃]

/-- Block decomposition of `normDiag b₁ b₂ b₃`. -/
theorem normDiag_eq_blockMatrix (b₁ b₂ b₃ : F) :
    normDiag b₁ b₂ b₃ =
      blockMatrix (Matrix.diagonal ![1, b₁]) 0 0 (Matrix.diagonal ![b₂, b₃]) := by
  rw [blockMatrix_diagonal, normDiag]
  congr 1
  ext i
  obtain ⟨x, rfl⟩ := (finTwoEquiv 2).surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases x with j | j <;> fin_cases j
  · change (![1, b₁, b₂, b₃] (finTwoEquiv 2 (Sum.inl 0))) = 1
    rw [finTwoEquiv_two_inl_zero]; rfl
  · change (![1, b₁, b₂, b₃] (finTwoEquiv 2 (Sum.inl 1))) = b₁
    rw [finTwoEquiv_two_inl_one]; rfl
  · change (![1, b₁, b₂, b₃] (finTwoEquiv 2 (Sum.inr 0))) = b₂
    rw [finTwoEquiv_two_inr_zero]; rfl
  · change (![1, b₁, b₂, b₃] (finTwoEquiv 2 (Sum.inr 1))) = b₃
    rw [finTwoEquiv_two_inr_one]; rfl

/-- Injectivity of `normDiag` on `(b₁, b₂, b₃)`. -/
theorem normDiag_injective :
    Function.Injective (fun t : F × F × F ↦ normDiag t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  have h1 : a₁ = b₁ := by simpa [normDiag] using congrFun (congrFun h 1) 1
  have h2 : a₂ = b₂ := by simpa [normDiag] using congrFun (congrFun h 2) 2
  have h3 : a₃ = b₃ := by simpa [normDiag] using congrFun (congrFun h 3) 3
  simp [h1, h2, h3]

end NormDiagAPI

/-- Cardinality of $\mathcal{D}_4$ over a finite field `F` is `(|F| - 1) ^ 3` (`main.tex:1165`). -/
theorem card_normDiagSet (F : Type*) [Field F] [Finite F] :
    Nat.card (normDiagSet F) = (Nat.card F - 1) ^ 3 := by
  classical
  have := Fintype.ofFinite F
  let φ : Fˣ × Fˣ × Fˣ → normDiagSet F :=
    fun t ↦ ⟨normDiag (t.1 : F) (t.2.1 : F) (t.2.2 : F), ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
      have hval : normDiag (a₁ : F) (a₂ : F) (a₃ : F) = normDiag (b₁ : F) (b₂ : F) (b₃ : F) :=
        congrArg Subtype.val h
      have heq := normDiag_injective (a₁ := ((a₁ : F), (a₂ : F), (a₃ : F)))
        (a₂ := ((b₁ : F), (b₂ : F), (b₃ : F))) hval
      simp only [Prod.mk.injEq, Units.val_inj] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
    · rintro ⟨D, b₁, b₂, b₃, rfl⟩
      exact ⟨⟨b₁, b₂, b₃⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
  simp [Nat.card_eq_fintype_card, Fintype.card_units, pow_three]

section DiagConjAPI

variable {F : Type*} [Field F]

/-- Diagonal-similarity equivalence relation on $4 \times 4$ matrices (`main.tex:401`):
`M` and `M'` are related iff `M = D⁻¹ * M' * D` for some `D ∈ normDiagSet F`. -/
def diagConjRel (M M' : Matrix (Fin 4) (Fin 4) F) : Prop :=
  ∃ D ∈ normDiagSet F, M = D⁻¹ * M' * D

/-- `diagConjRel` is an equivalence relation (`main.tex:401`). -/
theorem equivalence_diagConjRel : Equivalence (diagConjRel (F := F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M
    refine ⟨normDiag 1 1 1, ⟨1, 1, 1, rfl⟩, ?_⟩
    have h1 : normDiag (1 : F) 1 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [normDiag]
    have hinv1 : (1 : Matrix (Fin 4) (Fin 4) F)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [h1, hinv1, Matrix.one_mul, Matrix.mul_one]
  · rintro M M' ⟨D, ⟨b₁, b₂, b₃, rfl⟩, rfl⟩
    refine ⟨normDiag (b₁⁻¹ : Fˣ) (b₂⁻¹ : Fˣ) (b₃⁻¹ : Fˣ), ⟨b₁⁻¹, b₂⁻¹, b₃⁻¹, rfl⟩, ?_⟩
    have hD :
        normDiag (b₁ : F) (b₂ : F) (b₃ : F) * normDiag (b₁⁻¹ : F) (b₂⁻¹ : F) (b₃⁻¹ : F) = 1 := by
      rw [← inv_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero]
      exact Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero))
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      inv_normDiag (inv_ne_zero b₁.ne_zero) (inv_ne_zero b₂.ne_zero) (inv_ne_zero b₃.ne_zero),
      inv_inv, inv_inv, inv_inv, inv_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (normDiag (b₁ : F) (b₂ : F) (b₃ : F))
      (normDiag (b₁⁻¹ : F) (b₂⁻¹ : F) (b₃⁻¹ : F)), hD, Matrix.one_mul, Matrix.mul_one]
  · rintro M₁ M₂ M₃ ⟨D₁, ⟨a₁, a₂, a₃, rfl⟩, rfl⟩ ⟨D₂, ⟨b₁, b₂, b₃, rfl⟩, rfl⟩
    refine ⟨normDiag ((b₁ * a₁ : Fˣ) : F) ((b₂ * a₂ : Fˣ) : F) ((b₃ * a₃ : Fˣ) : F),
      ⟨b₁ * a₁, b₂ * a₂, b₃ * a₃, rfl⟩, ?_⟩
    have hmul :
        normDiag (b₁ : F) (b₂ : F) (b₃ : F) * normDiag (a₁ : F) (a₂ : F) (a₃ : F) =
          normDiag ((b₁ * a₁ : Fˣ) : F) ((b₂ * a₂ : Fˣ) : F) ((b₃ * a₃ : Fˣ) : F) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [normDiag, Matrix.mul_diagonal]
    have hmul_inv :
        (normDiag ((b₁ * a₁ : Fˣ) : F) ((b₂ * a₂ : Fˣ) : F) ((b₃ * a₃ : Fˣ) : F))⁻¹ =
          (normDiag (a₁ : F) (a₂ : F) (a₃ : F))⁻¹ * (normDiag (b₁ : F) (b₂ : F) (b₃ : F))⁻¹ := by
      rw [inv_normDiag (b₁ * a₁).ne_zero (b₂ * a₂).ne_zero (b₃ * a₃).ne_zero,
        inv_normDiag a₁.ne_zero a₂.ne_zero a₃.ne_zero,
        inv_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [normDiag, Matrix.mul_diagonal, mul_inv_rev]
    rw [hmul_inv, ← hmul]
    simp only [Matrix.mul_assoc]

/-- The equivalence class `[R]` of a $4 \times 4$ matrix `R` under `diagConjRel`
(`main.tex:401, 647`). -/
def diagConjClass (R : Matrix (Fin 4) (Fin 4) F) : Set (Matrix (Fin 4) (Fin 4) F) :=
  {M | diagConjRel M R}

/-- Every nonsingular diagonal similarity `D⁻¹ * M' * D` is realized by a normalized diagonal
matrix in `normDiagSet F`. -/
theorem diagConjRel_iff_exists_diag (M M' : Matrix (Fin 4) (Fin 4) F) :
    diagConjRel M M' ↔
      ∃ D : Matrix (Fin 4) (Fin 4) F, D.IsDiag ∧ IsUnit D ∧ M = D⁻¹ * M' * D := by
  constructor
  · rintro ⟨D, ⟨b₁, b₂, b₃, rfl⟩, hM⟩
    exact ⟨normDiag b₁ b₂ b₃, isDiag_normDiag _ _ _,
      isUnit_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero, hM⟩
  · rintro ⟨D, hDiag, hUnit, rfl⟩
    have hD_eq : Matrix.diagonal D.diag = D := hDiag.diagonal_diag
    have hd : ∀ i, D.diag i ≠ 0 := by
      rw [← isUnit_diagonal_iff, hD_eq]
      exact hUnit
    let b₁ : Fˣ := Units.mk0 (D.diag 1 * (D.diag 0)⁻¹) (mul_ne_zero (hd 1) (inv_ne_zero (hd 0)))
    let b₂ : Fˣ := Units.mk0 (D.diag 2 * (D.diag 0)⁻¹) (mul_ne_zero (hd 2) (inv_ne_zero (hd 0)))
    let b₃ : Fˣ := Units.mk0 (D.diag 3 * (D.diag 0)⁻¹) (mul_ne_zero (hd 3) (inv_ne_zero (hd 0)))
    refine ⟨normDiag b₁ b₂ b₃, ⟨b₁, b₂, b₃, rfl⟩, ?_⟩
    rw [← hD_eq, inv_diagonal_eq hd, inv_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, normDiag, b₁, b₂, b₃, Units.val_mk0]
    have h0 : D 0 0 ≠ 0 := hd 0
    have h1 : D 1 1 ≠ 0 := hd 1
    have h2 : D 2 2 ≠ 0 := hd 2
    have h3 : D 3 3 ≠ 0 := hd 3
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- The $2 \times 2$ block $C(p, q, r, c) = c \begin{pmatrix} pq + r & p \\ q & 1 \end{pmatrix}$
(`main.tex:413-417`). -/
def repC (p q r c : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c * (p * q + r)
    | 0, 1 => c * p
    | 1, 0 => c * q
    | 1, 1 => c

/-- Entry `(0, 0)` of `repC p q r c`. -/
theorem repC_zero_zero (p q r c : F) : repC p q r c 0 0 = c * (p * q + r) := by rfl

/-- Entry `(0, 1)` of `repC p q r c`. -/
theorem repC_zero_one (p q r c : F) : repC p q r c 0 1 = c * p := by rfl

/-- Entry `(1, 0)` of `repC p q r c`. -/
theorem repC_one_zero (p q r c : F) : repC p q r c 1 0 = c * q := by rfl

/-- Entry `(1, 1)` of `repC p q r c`. -/
theorem repC_one_one (p q r c : F) : repC p q r c 1 1 = c := by rfl

/-- The $2 \times 2$ block $P(d) = \begin{pmatrix} d + 1 & d \\ d & d + 1 \end{pmatrix}$
(`main.tex:418-421`). -/
def repP (d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ if i = j then d + 1 else d

/-- Diagonal entries of `repP d` equal `d + 1`. -/
theorem repP_apply_diag (d : F) (i : Fin 2) : repP d i i = d + 1 := by
  simp [repP]

/-- Off-diagonal entries of `repP d` equal `d`. -/
theorem repP_apply_offDiag (d : F) {i j : Fin 2} (h : i ≠ j) : repP d i j = d := by
  simp [repP, h]

/-- The representative $4 \times 4$ involutory matrix form $R(p, q, r, c, d)$
(`main.tex:406-424`). -/
def repMatrix (p q r c d : F) : Matrix (Fin 4) (Fin 4) F :=
  involutoryBlockForm (repP d) (repC p q r c)

/-- Block-form expansion of `repMatrix p q r c d`. -/
theorem repMatrix_eq_involutoryBlockForm (p q r c d : F) :
    repMatrix p q r c d = involutoryBlockForm (repP d) (repC p q r c) := by
  rfl

end DiagConjAPI

/-- The representative matrix space $\mathcal{R}_4$ (`main.tex:428`). -/
def repSet (F : Type*) [Field F] : Set (Matrix (Fin 4) (Fin 4) F) :=
  {R | ∃ p q r c d : Fˣ, R = repMatrix (p : F) (q : F) (r : F) (c : F) (d : F)}

/-- Membership characterization for `repSet`. -/
theorem mem_repSet_iff {F : Type*} [Field F] {R : Matrix (Fin 4) (Fin 4) F} :
    R ∈ repSet F ↔ ∃ p q r c d : Fˣ, R = repMatrix (p : F) (q : F) (r : F) (c : F) (d : F) := by
  rfl

/-- The subset of MDS matrices in $\mathcal{R}_4$ (the involutory MDS class representatives). -/
def repMDSSet (F : Type*) [Field F] : Set (Matrix (Fin 4) (Fin 4) F) :=
  {R ∈ repSet F | IsMDSMatrix R}

/-- Membership characterization for `repMDSSet`. -/
theorem mem_repMDSSet_iff {F : Type*} [Field F] {R : Matrix (Fin 4) (Fin 4) F} :
    R ∈ repMDSSet F ↔ R ∈ repSet F ∧ IsMDSMatrix R := by
  rfl

section RepProperties

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
/-- Determinant of `repC p q r c` is `c ^ 2 * r`. -/
theorem det_repC (p q r c : F) : (repC p q r c).det = c ^ 2 * r := by
  rw [Matrix.det_fin_two]
  simp only [repC, Matrix.of_apply]
  have hsub : c * (p * q + r) * c - c * p * (c * q) - c ^ 2 * r = 0 := by ring
  exact sub_eq_zero.mp hsub

/-- Determinant of `repP d` in characteristic 2 is `1`. -/
theorem det_repP (d : F) : (repP d).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [repP, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
  have h : (d + 1) * (d + 1) - d * d - 1 = 2 * d := by ring
  rw [CharTwo.two_eq_zero, zero_mul] at h
  exact sub_eq_zero.mp h

omit [CharP F 2] in
/-- `repC p q r c` is nonsingular when `r ≠ 0` and `c ≠ 0`. -/
theorem isUnit_repC {p q r c : F} (hr : r ≠ 0) (hc : c ≠ 0) : IsUnit (repC p q r c) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_repC, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero 2 hc) hr

/-- `repP d` is always nonsingular in characteristic 2. -/
theorem isUnit_repP (d : F) : IsUnit (repP d) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_repP]
  exact isUnit_one

/-- Every row sum of `repP d` equals `1` in characteristic 2 (`main.tex:426`). -/
theorem rowSum_repP (d : F) (i : Fin 2) : ∑ j : Fin 2, repP d i j = 1 := by
  fin_cases i
  · simp only [repP, Fin.sum_univ_two, Matrix.of_apply]
    change (if (0 : Fin 2) = 0 then d + 1 else d) + (if (0 : Fin 2) = 1 then d + 1 else d) = 1
    simp only [↓reduceIte, Fin.reduceEq]
    rw [add_comm d 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [repP, Fin.sum_univ_two, Matrix.of_apply]
    change (if (1 : Fin 2) = 0 then d + 1 else d) + (if (1 : Fin 2) = 1 then d + 1 else d) = 1
    simp only [↓reduceIte, Fin.reduceEq]
    exact CharTwo.add_cancel_left d 1

/-- Every column sum of `repP d` equals `1` in characteristic 2 (`main.tex:426`). -/
theorem colSum_repP (d : F) (j : Fin 2) : ∑ i : Fin 2, repP d i j = 1 := by
  fin_cases j
  · simp only [repP, Fin.sum_univ_two, Matrix.of_apply]
    change (if (0 : Fin 2) = 0 then d + 1 else d) + (if (1 : Fin 2) = 0 then d + 1 else d) = 1
    simp only [↓reduceIte, Fin.reduceEq]
    rw [add_comm d 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [repP, Fin.sum_univ_two, Matrix.of_apply]
    change (if (0 : Fin 2) = 1 then d + 1 else d) + (if (1 : Fin 2) = 1 then d + 1 else d) = 1
    simp only [↓reduceIte, Fin.reduceEq]
    exact CharTwo.add_cancel_left d 1

/-- Every matrix `repMatrix p q r c d` is involutory in characteristic 2. -/
theorem isInvolutory_repMatrix (p q r c d : F) : IsInvolutory (repMatrix p q r c d) :=
  isInvolutory_involutoryBlockForm (repP d) (repC p q r c)

/-- Every matrix in `repSet F` is involutory in characteristic 2. -/
theorem isInvolutory_of_mem_repSet {R : Matrix (Fin 4) (Fin 4) F} (hR : R ∈ repSet F) :
    IsInvolutory R := by
  rcases hR with ⟨p, q, r, c, d, rfl⟩
  exact isInvolutory_repMatrix _ _ _ _ _

/-- Every row sum and every column sum of `repMatrix p q r c d` equals `1` (by Theorem 6). -/
theorem rowColSum_repMatrix {p q r c d : F} (hr : r ≠ 0) (hc : c ≠ 0) :
    (∀ i, ∑ j, repMatrix p q r c d i j = 1) ∧ (∀ j, ∑ i, repMatrix p q r c d i j = 1) :=
  (theorem_6 (isUnit_repC hr hc)).mpr ⟨rowSum_repP d, colSum_repP d⟩

omit [CharP F 2] in
/-- Injectivity of the parameterization `(p, q, r, c, d) ↦ repMatrix p q r c d` on `(Fˣ)^5`
(`main.tex:440-470`). -/
theorem repMatrix_injective :
    Function.Injective
      (fun t : Fˣ × Fˣ × Fˣ × Fˣ × Fˣ ↦
        repMatrix (t.1 : F) (t.2.1 : F) (t.2.2.1 : F) (t.2.2.2.1 : F) (t.2.2.2.2 : F)) := by
  rintro ⟨p₁, q₁, r₁, c₁, d₁⟩ ⟨p₂, q₂, r₂, c₂, d₂⟩ h
  have hPC := (involutoryBlockForm_eq_iff (isUnit_repC r₁.ne_zero c₁.ne_zero)).mp h
  rcases hPC with ⟨hP, hC⟩
  have hc : (c₁ : F) = (c₂ : F) := by
    simpa [repC] using congrFun (congrFun hC 1) 1
  have hp : (p₁ : F) = (p₂ : F) := by
    have h01 : (c₁ : F) * (p₁ : F) = (c₂ : F) * (p₂ : F) := by
      simpa [repC] using congrFun (congrFun hC 0) 1
    rw [hc] at h01
    exact mul_left_cancel₀ c₂.ne_zero h01
  have hq : (q₁ : F) = (q₂ : F) := by
    have h10 : (c₁ : F) * (q₁ : F) = (c₂ : F) * (q₂ : F) := by
      simpa [repC] using congrFun (congrFun hC 1) 0
    rw [hc] at h10
    exact mul_left_cancel₀ c₂.ne_zero h10
  have hr : (r₁ : F) = (r₂ : F) := by
    have h00 : (c₁ : F) * ((p₁ : F) * (q₁ : F) + (r₁ : F)) =
        (c₂ : F) * ((p₂ : F) * (q₂ : F) + (r₂ : F)) := by
      simpa [repC] using congrFun (congrFun hC 0) 0
    rw [hc, hp, hq] at h00
    exact add_left_cancel (mul_left_cancel₀ c₂.ne_zero h00)
  have hd : (d₁ : F) = (d₂ : F) := by
    simpa [repP] using congrFun (congrFun hP 0) 1
  simp only [Prod.mk.injEq, ← Units.val_inj]
  exact ⟨hp, hq, hr, hc, hd⟩

end RepProperties

/-- **Proposition 2** (unnumbered Proposition, `main.tex:436-471`):
the cardinality of $\mathcal{R}_4$ over a finite field `F` is `(|F| - 1)^5`. -/
theorem proposition_2 (F : Type*) [Field F] [Finite F] :
    Nat.card (repSet F) = (Nat.card F - 1) ^ 5 := by
  classical
  have := Fintype.ofFinite F
  let φ : Fˣ × Fˣ × Fˣ × Fˣ × Fˣ → repSet F :=
    fun t ↦
      ⟨repMatrix (t.1 : F) (t.2.1 : F) (t.2.2.1 : F) (t.2.2.2.1 : F) (t.2.2.2.2 : F),
        ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ h
      exact repMatrix_injective (congrArg Subtype.val h)
    · rintro ⟨R, p, q, r, c, d, rfl⟩
      exact ⟨⟨p, q, r, c, d⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_units]
  ring

/-- Explicit `(2 ^ m - 1) ^ 5` form of Proposition 2 (`main.tex:436-438`) over a field of order
`2 ^ m`. -/
theorem proposition_2_pow_two (F : Type*) [Field F] [Finite F]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) :
    Nat.card (repSet F) = (2 ^ m - 1) ^ 5 := by
  rw [proposition_2 F, hcard]

/-- **Remark 1** (`main.tex:538-540`): for every `m ≥ 1`, the representative search space
`(2^m - 1)^5` is strictly smaller than the `2^(8*m)` search space of [Yang2021]. -/
theorem remark_1 {m : ℕ} (hm : 1 ≤ m) : (2 ^ m - 1) ^ 5 < 2 ^ (8 * m) := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have h1 : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt hpos (by norm_num)
  have h2 : (2 ^ m - 1) ^ 5 < (2 ^ m) ^ 5 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : (2 ^ m) ^ 5 ≤ 2 ^ (8 * m) := by
    rw [← pow_mul, mul_comm m 5]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le h2 h3

end OrderFourDefs

/-! ### Theorem 4 and Corollary 1: Nonzero entries of `C` and `P` -/

section Theorem4

variable {F : Type*} [Field F] [CharP F 2]

private lemma det_submatrix_P_sq_mul_det (P C : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    ((involutoryBlockForm P C).submatrix
      ![finTwoEquiv 2 (Sum.inl i), finTwoEquiv 2 (Sum.inr (1 - j))]
      ![finTwoEquiv 2 (Sum.inl (1 - i)), finTwoEquiv 2 (Sum.inr j)]).det =
    P i j ^ 2 * C.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    involutoryBlockForm_eq_blockMatrix, blockMatrix_eq_reindex_fromBlocks, Matrix.reindex_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sub_zero, sub_self, Matrix.one_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, add_zero, Matrix.mul_apply, Fin.sum_univ_two]
  · have h :
        (P 0 0 * C 0 1 + P 0 1 * C 1 1) * (C 1 0 * P 0 0 + C 1 1 * P 1 0) -
          ((P 0 0 * C 0 0 + P 0 1 * C 1 0) * P 0 0 + (P 0 0 * C 0 1 + P 0 1 * C 1 1) * P 1 0) *
            C 1 1 - P 0 0 ^ 2 * (C 0 0 * C 1 1 - C 0 1 * C 1 0) =
        (2 : F) * (P 0 0 ^ 2 * (C 0 1 * C 1 0 - C 0 0 * C 1 1)) := by ring
    rw [CharTwo.two_eq_zero (R := F), zero_mul] at h
    exact sub_eq_zero.mp h
  · ring
  · ring
  · have h :
        (P 1 0 * C 0 0 + P 1 1 * C 1 0) * (C 0 0 * P 0 1 + C 0 1 * P 1 1) -
          ((P 1 0 * C 0 0 + P 1 1 * C 1 0) * P 0 1 + (P 1 0 * C 0 1 + P 1 1 * C 1 1) * P 1 1) *
            C 0 0 - P 1 1 ^ 2 * (C 0 0 * C 1 1 - C 0 1 * C 1 0) =
        (2 : F) * (P 1 1 ^ 2 * (C 0 1 * C 1 0 - C 0 0 * C 1 1)) := by ring
    rw [CharTwo.two_eq_zero (R := F), zero_mul] at h
    exact sub_eq_zero.mp h

private lemma injective_pair_fin4 {a b : Fin 4} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → Fin 4) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Theorem 4** (`\label{thm:4}`, `main.tex:546-619`):
for any $4 \times 4$ involutory MDS matrix `M = involutoryBlockForm P C` over a field of
characteristic 2, all entries of `C` and `P` are nonzero. -/
theorem theorem_4 {P C : Matrix (Fin 2) (Fin 2) F}
    (hMDS : IsMDSMatrix (involutoryBlockForm P C)) :
    (∀ i j, C i j ≠ 0) ∧ (∀ i j, P i j ≠ 0) := by
  have hC_nz : ∀ i j, C i j ≠ 0 := by
    intro i j
    have hentry : C i j = involutoryBlockForm P C
        (finTwoEquiv 2 (Sum.inr i)) (finTwoEquiv 2 (Sum.inl j)) := by
      calc
        C i j = toBlock₂₁ (involutoryBlockForm P C) i j := by
          rw [toBlock₂₁_involutoryBlockForm]
        _ = involutoryBlockForm P C (finTwoEquiv 2 (Sum.inr i)) (finTwoEquiv 2 (Sum.inl j)) :=
          toBlock₂₁_apply _ i j
    rw [hentry]
    exact hMDS.entry_ne_zero _ _
  have hP_nz : ∀ i j, P i j ≠ 0 := by
    intro i j h0
    have hdet : P i j ^ 2 * C.det ≠ 0 := by
      rw [← det_submatrix_P_sq_mul_det P C i j]
      refine hMDS.det_submatrix_ne_zero (injective_pair_fin4 ?_) (injective_pair_fin4 ?_)
      · intro h; cases (finTwoEquiv 2).injective h
      · intro h; cases (finTwoEquiv 2).injective h
    rw [h0, zero_pow (by norm_num), zero_mul] at hdet
    exact hdet rfl
  exact ⟨hC_nz, hP_nz⟩

/-- **Corollary 1** (`\label{cor:1}`, `main.tex:623-641`):
if `R = repMatrix p q r c d` is an MDS matrix over a field of characteristic 2, then `r ≠ p * q`
and `d ≠ 1`. -/
theorem corollary_1 {p q r c d : F} (hMDS : IsMDSMatrix (repMatrix p q r c d)) :
    r ≠ p * q ∧ d ≠ 1 := by
  have ⟨hC, hP⟩ := theorem_4 hMDS
  have hC00 : c * (p * q + r) ≠ 0 := by simpa [repC] using hC 0 0
  have hP00 : d + 1 ≠ 0 := by simpa [repP] using hP 0 0
  refine ⟨?_, ?_⟩
  · intro hr
    apply hC00
    rw [hr, CharTwo.add_self_eq_zero, mul_zero]
  · intro hd
    apply hP00
    rw [hd, CharTwo.add_self_eq_zero]

end Theorem4

/-! ### Theorem 5 and complete unique factorization of $\mathcal{M}_4$ -/

section Theorem5

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
/-- Conjugating `involutoryBlockForm P C` by `blockMatrix B₁ 0 0 B₂` transforms the blocks to
`B₁ * P * B₂⁻¹` and `B₂ * C * B₁⁻¹` (`main.tex:724-780`). -/
theorem blockDiag_conj_involutoryBlockForm
    {B₁ B₂ P C : Matrix (Fin 2) (Fin 2) F} (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂) :
    blockMatrix B₁ 0 0 B₂ * involutoryBlockForm P C * blockMatrix B₁⁻¹ 0 0 B₂⁻¹ =
      involutoryBlockForm (B₁ * P * B₂⁻¹) (B₂ * C * B₁⁻¹) := by
  have h1 : B₁ * B₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det B₁).mp hB₁)
  have h1' : B₁⁻¹ * B₁ = 1 :=
    Matrix.nonsing_inv_mul B₁ ((Matrix.isUnit_iff_isUnit_det B₁).mp hB₁)
  have h2 : B₂ * B₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B₂ ((Matrix.isUnit_iff_isUnit_det B₂).mp hB₂)
  have h2' : B₂⁻¹ * B₂ = 1 :=
    Matrix.nonsing_inv_mul B₂ ((Matrix.isUnit_iff_isUnit_det B₂).mp hB₂)
  rw [involutoryBlockForm_eq_blockMatrix, involutoryBlockForm_eq_blockMatrix]
  simp only [blockMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    blockMatrix_inj, mul_add, add_mul, Matrix.mul_one, h1, h2]
  refine ⟨?_, ?_, trivial, ?_⟩
  · congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B₂⁻¹ B₂, h2', Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B₁⁻¹ B₁, h1', Matrix.one_mul, ← Matrix.mul_assoc B₂⁻¹ B₂, h2',
      Matrix.one_mul]
  · congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B₁⁻¹ B₁, h1', Matrix.one_mul]

/-- Explicit closed-form diagonal entries `(b₁, b₂, b₃)` from Equation (828) (`main.tex:826-830`)
computed from the `P`-block of an involutory MDS matrix `M`. -/
noncomputable def diagParamsOfP [PerfectField F] (P : Matrix (Fin 2) (Fin 2) F) : F × F × F :=
  let b₁ := charTwoSqrt (P 0 0 * P 0 1 / (P 1 0 * P 1 1))
  (b₁, P 0 0 + b₁ * P 1 0, P 0 1 + b₁ * P 1 1)

/-- Evaluates `diagParamsOfP P` given the characteristic-2 square root `b₁`. -/
theorem diagParamsOfP_eq_of_sqrt [PerfectField F] {P : Matrix (Fin 2) (Fin 2) F} {b₁ : F}
    (hb₁ : charTwoSqrt (P 0 0 * P 0 1 / (P 1 0 * P 1 1)) = b₁) :
    diagParamsOfP P = (b₁, P 0 0 + b₁ * P 1 0, P 0 1 + b₁ * P 1 1) := by
  simp [diagParamsOfP, hb₁]

omit [CharP F 2] in
/-- **Theorem 5** (`\label{thm:5}`, `main.tex:646-648`):
if `M` lies in the equivalence class `[R]` of a $4 \times 4$ involutory MDS representative
`R ∈ R_4`, then there exists a unique normalized diagonal matrix `D ∈ D_4` such that
`D⁻¹ * R * D = M`. -/
theorem theorem_5 {R M : Matrix (Fin 4) (Fin 4) F}
    (hMDS : IsMDSMatrix R) (hM : M ∈ diagConjClass R) :
    ∃! D, D ∈ normDiagSet F ∧ D⁻¹ * R * D = M := by
  rcases hM with ⟨D, hD, hEq⟩
  refine ⟨D, ⟨hD, hEq.symm⟩, ?_⟩
  rintro D' ⟨hD', hEq'⟩
  rcases hD with ⟨a₁, a₂, a₃, rfl⟩
  rcases hD' with ⟨b₁, b₂, b₃, rfl⟩
  have heq :
      (normDiag (b₁ : F) (b₂ : F) (b₃ : F))⁻¹ * R * normDiag (b₁ : F) (b₂ : F) (b₃ : F) =
        (normDiag (a₁ : F) (a₂ : F) (a₃ : F))⁻¹ * R * normDiag (a₁ : F) (a₂ : F) (a₃ : F) :=
    hEq'.trans hEq
  have hcol : ∀ j : Fin 4,
      (![(1 : F), (b₁ : F), (b₂ : F), (b₃ : F)] j) =
        (![(1 : F), (a₁ : F), (a₂ : F), (a₃ : F)] j) := by
    intro j
    have h0j := congrFun (congrFun heq 0) j
    simp only [normDiag] at h0j
    rw [inv_diagonal_mul_mul_diagonal_apply (by intro i; fin_cases i <;> simp),
      inv_diagonal_mul_mul_diagonal_apply (by intro i; fin_cases i <;> simp)] at h0j
    simp only [Matrix.cons_val_zero, inv_one, one_mul] at h0j
    exact mul_left_cancel₀ (hMDS.entry_ne_zero 0 j) h0j
  have h1 : (b₁ : F) = (a₁ : F) := by simpa using hcol 1
  have h2 : (b₂ : F) = (a₂ : F) := by simpa using hcol 2
  have h3 : (b₃ : F) = (a₃ : F) := by simpa using hcol 3
  rw [h1, h2, h3]

/-- **Full structural theorem from the proof of Theorem 5** (`main.tex:650-845`):
over any perfect field of characteristic 2 (in particular every finite field $\mathbb{F}_{2^m}$),
every $4 \times 4$ involutory MDS matrix `M ∈ M_4` is represented by a **unique** pair
`(R, D) ∈ (R_4 ∩ M_4) × D_4` with `D⁻¹ * R * D = M`. -/
theorem existsUnique_rep_diag_of_mem_mdsInvolutorySet [PerfectField F]
    {M : Matrix (Fin 4) (Fin 4) F} (hM : M ∈ mdsInvolutorySet F) :
    ∃! p : repMDSSet F × normDiagSet F, p.2.1⁻¹ * p.1.1 * p.2.1 = M := by
  rcases hM with ⟨hInv, hMDS⟩
  have hL : InBlockNonsing (n := 2) M := hMDS.inBlockNonsing
  obtain ⟨P, C, hP_unit, hC_unit, rfl⟩ := (theorem_3 (n := 2) hL).mp hInv
  obtain ⟨hC_nz, hP_nz⟩ := theorem_4 hMDS
  have hP00 := hP_nz 0 0
  have hP01 := hP_nz 0 1
  have hP10 := hP_nz 1 0
  have hP11 := hP_nz 1 1
  have hC00 := hC_nz 0 0
  have hC01 := hC_nz 0 1
  have hC10 := hC_nz 1 0
  have hC11 := hC_nz 1 1
  have hdetP : P 0 0 * P 1 1 + P 0 1 * P 1 0 ≠ 0 := by
    have hdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
    rw [Matrix.det_fin_two, sub_eq_add_neg, CharTwo.neg_eq] at hdet
    exact hdet
  have hdetC : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp hC_unit).ne_zero
  let b₁ : F := (diagParamsOfP P).1
  let b₂ : F := (diagParamsOfP P).2.1
  let b₃ : F := (diagParamsOfP P).2.2
  have hb₂_eq : b₂ = P 0 0 + b₁ * P 1 0 := rfl
  have hb₃_eq : b₃ = P 0 1 + b₁ * P 1 1 := rfl
  have hb₁_sq : b₁ ^ 2 = P 0 0 * P 0 1 / (P 1 0 * P 1 1) := charTwoSqrt_sq _
  have hb₁ : b₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hb₁_sq
    exact (div_ne_zero (mul_ne_zero hP00 hP01) (mul_ne_zero hP10 hP11)) hb₁_sq.symm
  have hb₂ : b₂ ≠ 0 := by
    intro h0
    have hlin : P 0 0 = b₁ * P 1 0 := CharTwo.add_eq_zero.mp h0
    have hsq : P 0 0 ^ 2 = b₁ ^ 2 * P 1 0 ^ 2 := by rw [hlin, mul_pow]
    rw [hb₁_sq] at hsq
    have hcross : P 0 0 * P 1 1 = P 0 1 * P 1 0 := by
      have hmul := congrArg (fun x ↦ x * (P 1 0 * P 1 1)) hsq
      field_simp at hmul
      rw [hmul, mul_comm]
    exact hdetP (by rw [hcross, CharTwo.add_self_eq_zero])
  have hb₃ : b₃ ≠ 0 := by
    intro h0
    have hlin : P 0 1 = b₁ * P 1 1 := CharTwo.add_eq_zero.mp h0
    have hsq : P 0 1 ^ 2 = b₁ ^ 2 * P 1 1 ^ 2 := by rw [hlin, mul_pow]
    rw [hb₁_sq] at hsq
    have hcross : P 0 0 * P 1 1 = P 0 1 * P 1 0 := by
      have hmul := congrArg (fun x ↦ x * (P 1 0 * P 1 1)) hsq
      field_simp at hmul
      rw [mul_comm (P 0 0), ← hmul, mul_comm]
    exact hdetP (by rw [hcross, CharTwo.add_self_eq_zero])
  let B₁ : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![1, b₁]
  let B₂ : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![b₂, b₃]
  have hB₁_unit : IsUnit B₁ := by
    rw [isUnit_diagonal_iff]
    intro i
    fin_cases i <;> simp [hb₁]
  have hB₂_unit : IsUnit B₂ := by
    rw [isUnit_diagonal_iff]
    intro i
    fin_cases i <;> simp [hb₂, hb₃]
  have hB₁_inv : B₁⁻¹ = Matrix.diagonal ![1, b₁⁻¹] := by
    rw [inv_diagonal_eq (by intro i; fin_cases i <;> simp [hb₁])]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hB₂_inv : B₂⁻¹ = Matrix.diagonal ![b₂⁻¹, b₃⁻¹] := by
    rw [inv_diagonal_eq (by intro i; fin_cases i <;> simp [hb₂, hb₃])]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  let P₁ : Matrix (Fin 2) (Fin 2) F := B₁ * P * B₂⁻¹
  let C₁ : Matrix (Fin 2) (Fin 2) F := B₂ * C * B₁⁻¹
  let d : F := P 0 1 * b₃⁻¹
  have hd_nz : d ≠ 0 := mul_ne_zero hP01 (inv_ne_zero hb₃)
  have hrow0 : P 0 0 * b₂⁻¹ + P 0 1 * b₃⁻¹ = 1 := by
    have hnum : P 0 0 * b₃ + b₂ * P 0 1 = b₂ * b₃ := by
      have halg :
          P 0 0 * b₃ + b₂ * P 0 1 - b₂ * b₃ = P 0 0 * P 0 1 - b₁ ^ 2 * P 1 0 * P 1 1 := by
        rw [hb₂_eq, hb₃_eq]
        ring
      have hterm : P 0 0 * P 0 1 - b₁ ^ 2 * P 1 0 * P 1 1 = 0 := by
        rw [hb₁_sq]
        field_simp
        ring
      rw [hterm] at halg
      exact sub_eq_zero.mp halg
    field_simp
    exact hnum
  have hP₁_eq : P₁ = repP d := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [P₁, B₁, B₂, hB₂_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repP,
        Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, one_mul, ↓reduceIte, d]
      have h1 : P 0 0 * b₂⁻¹ + (P 0 1 * b₃⁻¹ + 1) = 0 := by
        rw [← add_assoc, hrow0, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp h1
    · simp [P₁, B₁, B₂, hB₂_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repP, d]
    · simp only [P₁, B₁, B₂, hB₂_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repP,
        Matrix.of_apply, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceEq, ↓reduceIte, d]
      have hcol0 : P 0 0 * b₂⁻¹ + b₁ * P 1 0 * b₂⁻¹ = 1 := by
        rw [← add_mul]
        exact mul_inv_cancel₀ hb₂
      have hsum : b₁ * P 1 0 * b₂⁻¹ + P 0 1 * b₃⁻¹ = 0 := by
        have h1 :
            b₁ * P 1 0 * b₂⁻¹ + P 0 1 * b₃⁻¹ =
              (P 0 0 * b₂⁻¹ + b₁ * P 1 0 * b₂⁻¹) + (P 0 0 * b₂⁻¹ + P 0 1 * b₃⁻¹) -
                (P 0 0 * b₂⁻¹ + P 0 0 * b₂⁻¹) := by ring
        rw [hcol0, hrow0, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, sub_zero] at h1
        exact h1
      exact CharTwo.add_eq_zero.mp hsum
    · simp only [P₁, B₁, B₂, hB₂_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repP,
        Matrix.of_apply, Fin.mk_one, Matrix.cons_val_one, ↓reduceIte, d]
      have hcol1 : P 0 1 * b₃⁻¹ + b₁ * P 1 1 * b₃⁻¹ = 1 := by
        rw [← add_mul]
        exact mul_inv_cancel₀ hb₃
      have h1 : b₁ * P 1 1 * b₃⁻¹ + (P 0 1 * b₃⁻¹ + 1) = 0 := by
        have hre : b₁ * P 1 1 * b₃⁻¹ + (P 0 1 * b₃⁻¹ + 1) =
            (P 0 1 * b₃⁻¹ + b₁ * P 1 1 * b₃⁻¹) + 1 := by ring
        rw [hre, hcol1, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp h1
  let c : F := b₃ * C 1 1 * b₁⁻¹
  let p : F := b₂ * C 0 1 * b₁⁻¹ * c⁻¹
  let q : F := b₃ * C 1 0 * c⁻¹
  let r : F := p * q + b₂ * C 0 0 * c⁻¹
  have hc_nz : c ≠ 0 := mul_ne_zero (mul_ne_zero hb₃ hC11) (inv_ne_zero hb₁)
  have hp_nz : p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb₂ hC01) (inv_ne_zero hb₁)) (inv_ne_zero hc_nz)
  have hq_nz : q ≠ 0 := mul_ne_zero (mul_ne_zero hb₃ hC10) (inv_ne_zero hc_nz)
  have hC₁_eq : C₁ = repC p q r c := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [C₁, B₂, hB₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repC, Matrix.of_apply,
        Fin.zero_eta, Matrix.cons_val_zero, mul_one, r, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]
      field_simp [hc_nz]
    · simp only [C₁, B₂, hB₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repC, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, p]
      field_simp [hc_nz]
    · simp only [C₁, B₂, hB₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repC, Matrix.of_apply,
        Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, q]
      field_simp [hc_nz]
    · simp [C₁, B₂, hB₁_inv, Matrix.diagonal_mul, Matrix.mul_diagonal, repC, c]
  have hr_nz : r ≠ 0 := by
    have hdetC₁ : C₁.det = b₂ * b₃ * b₁⁻¹ * C.det := by
      rw [show C₁ = B₂ * C * B₁⁻¹ from rfl, hB₁_inv, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_diagonal]
      simp [Fin.prod_univ_two]
      ring
    have hdet_eq : c ^ 2 * r = b₂ * b₃ * b₁⁻¹ * C.det := by
      rw [← det_repC p q r c, ← hC₁_eq, hdetC₁]
    intro hr0
    rw [hr0, mul_zero] at hdet_eq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb₂ hb₃) (inv_ne_zero hb₁)) hdetC hdet_eq.symm
  let D : Matrix (Fin 4) (Fin 4) F := normDiag b₁ b₂ b₃
  have hD_mem : D ∈ normDiagSet F :=
    ⟨Units.mk0 b₁ hb₁, Units.mk0 b₂ hb₂, Units.mk0 b₃ hb₃, rfl⟩
  let R : Matrix (Fin 4) (Fin 4) F := repMatrix p q r c d
  have hR_rep : R ∈ repSet F :=
    ⟨Units.mk0 p hp_nz, Units.mk0 q hq_nz, Units.mk0 r hr_nz, Units.mk0 c hc_nz,
      Units.mk0 d hd_nz, rfl⟩
  have hD_inv : D⁻¹ = blockMatrix B₁⁻¹ 0 0 B₂⁻¹ := by
    rw [show D = normDiag b₁ b₂ b₃ from rfl, inv_normDiag hb₁ hb₂ hb₃,
      normDiag_eq_blockMatrix, hB₁_inv, hB₂_inv]
  have hDMD : D * involutoryBlockForm P C * D⁻¹ = R := by
    rw [hD_inv, show D = blockMatrix B₁ 0 0 B₂ from normDiag_eq_blockMatrix b₁ b₂ b₃,
      blockDiag_conj_involutoryBlockForm hB₁_unit hB₂_unit]
    exact congrArg₂ involutoryBlockForm hP₁_eq hC₁_eq
  have hD_unit : IsUnit D := isUnit_normDiag hb₁ hb₂ hb₃
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hDRD : D⁻¹ * R * D = involutoryBlockForm P C := by
    rw [← hDMD]
    simp only [Matrix.mul_assoc]
    rw [hDinvD, Matrix.mul_one, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  have hR_mds : IsMDSMatrix R := by
    have hDinv_diag : D⁻¹.IsDiag := by
      rw [show D = normDiag b₁ b₂ b₃ from rfl, inv_normDiag hb₁ hb₂ hb₃]
      exact isDiag_normDiag _ _ _
    have hDinv_unit : IsUnit D⁻¹ := ⟨⟨D⁻¹, D, hDinvD, hDDinv⟩, rfl⟩
    have hDinv_inv : (D⁻¹)⁻¹ = D := Matrix.inv_eq_right_inv hDinvD
    have hconj := (lemma_1 hInv hMDS hDinv_diag hDinv_unit).2
    rwa [hDinv_inv, hDMD] at hconj
  refine ⟨⟨⟨R, hR_rep, hR_mds⟩, ⟨D, hD_mem⟩⟩, hDRD, ?_⟩
  rintro ⟨⟨R', hR'_rep, hR'_mds⟩, ⟨D', hD'_mem⟩⟩ hEq'
  -- Uniqueness: D' * M * D'⁻¹ = R' forces D' = D, hence R' = R.
  rcases hD'_mem with ⟨u₁, u₂, u₃, rfl⟩
  rcases hR'_rep with ⟨p', q', r', c', d', rfl⟩
  have hD'_unit : IsUnit (normDiag (u₁ : F) (u₂ : F) (u₃ : F)) :=
    isUnit_normDiag u₁.ne_zero u₂.ne_zero u₃.ne_zero
  have hD'_det : IsUnit (normDiag (u₁ : F) (u₂ : F) (u₃ : F)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hD'_unit
  have hD'MD' :
      normDiag (u₁ : F) (u₂ : F) (u₃ : F) * involutoryBlockForm P C *
          (normDiag (u₁ : F) (u₂ : F) (u₃ : F))⁻¹ =
        repMatrix (p' : F) (q' : F) (r' : F) (c' : F) (d' : F) := by
    rw [← hEq']
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hD'_det, Matrix.mul_one,
      ← Matrix.mul_assoc (normDiag (u₁ : F) (u₂ : F) (u₃ : F)),
      Matrix.mul_nonsing_inv _ hD'_det, Matrix.one_mul]
  let B₁' : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![1, (u₁ : F)]
  let B₂' : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![(u₂ : F), (u₃ : F)]
  have hB₁'_unit : IsUnit B₁' := by
    rw [isUnit_diagonal_iff]; intro i; fin_cases i <;> simp
  have hB₂'_unit : IsUnit B₂' := by
    rw [isUnit_diagonal_iff]; intro i; fin_cases i <;> simp
  have hB₁'_inv : B₁'⁻¹ = Matrix.diagonal ![1, (u₁ : F)⁻¹] := by
    rw [inv_diagonal_eq (by intro i; fin_cases i <;> simp)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB₂'_inv : B₂'⁻¹ = Matrix.diagonal ![(u₂ : F)⁻¹, (u₃ : F)⁻¹] := by
    rw [inv_diagonal_eq (by intro i; fin_cases i <;> simp)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hconj' :
      involutoryBlockForm (B₁' * P * B₂'⁻¹) (B₂' * C * B₁'⁻¹) =
        involutoryBlockForm (repP (d' : F)) (repC (p' : F) (q' : F) (r' : F) (c' : F)) := by
    rw [← blockDiag_conj_involutoryBlockForm hB₁'_unit hB₂'_unit]
    have hD'inv_blk : (normDiag (u₁ : F) (u₂ : F) (u₃ : F))⁻¹ = blockMatrix B₁'⁻¹ 0 0 B₂'⁻¹ := by
      rw [inv_normDiag u₁.ne_zero u₂.ne_zero u₃.ne_zero, normDiag_eq_blockMatrix, hB₁'_inv,
        hB₂'_inv]
    rw [← normDiag_eq_blockMatrix, ← hD'inv_blk]
    exact hD'MD'
  have hC'_unit : IsUnit (B₂' * C * B₁'⁻¹) := by
    have hB₁'_inv_u : IsUnit B₁'⁻¹ := by
      rw [hB₁'_inv, isUnit_diagonal_iff]; intro i; fin_cases i <;> simp
    exact (hB₂'_unit.mul hC_unit).mul hB₁'_inv_u
  have hP'_eq : B₁' * P * B₂'⁻¹ = repP (d' : F) :=
    ((involutoryBlockForm_eq_iff hC'_unit).mp hconj').1
  have hrow0' : P 0 0 * (u₂ : F)⁻¹ + P 0 1 * (u₃ : F)⁻¹ = 1 := by
    have h := rowSum_repP (d' : F) 0
    rw [← hP'_eq, Fin.sum_univ_two] at h
    simpa [B₁', hB₂'_inv, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have hcol0' : P 0 0 * (u₂ : F)⁻¹ + (u₁ : F) * P 1 0 * (u₂ : F)⁻¹ = 1 := by
    have h := colSum_repP (d' : F) 0
    rw [← hP'_eq, Fin.sum_univ_two] at h
    simpa [B₁', hB₂'_inv, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have hcol1' : P 0 1 * (u₃ : F)⁻¹ + (u₁ : F) * P 1 1 * (u₃ : F)⁻¹ = 1 := by
    have h := colSum_repP (d' : F) 1
    rw [← hP'_eq, Fin.sum_univ_two] at h
    simpa [B₁', hB₂'_inv, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have hu₂_eq : (u₂ : F) = P 0 0 + (u₁ : F) * P 1 0 := by
    have h := congrArg (fun x ↦ x * (u₂ : F)) hcol0'
    field_simp [u₂.ne_zero] at h
    exact h.symm
  have hu₃_eq : (u₃ : F) = P 0 1 + (u₁ : F) * P 1 1 := by
    have h := congrArg (fun x ↦ x * (u₃ : F)) hcol1'
    field_simp [u₃.ne_zero] at h
    exact h.symm
  have hu₁_sq : (u₁ : F) ^ 2 = b₁ ^ 2 := by
    have hnum' : P 0 0 * (u₃ : F) + (u₂ : F) * P 0 1 = (u₂ : F) * (u₃ : F) := by
      have h := congrArg (fun x ↦ x * ((u₂ : F) * (u₃ : F))) hrow0'
      field_simp [u₂.ne_zero, u₃.ne_zero] at h
      exact h
    have halg' :
        P 0 0 * (u₃ : F) + (u₂ : F) * P 0 1 - (u₂ : F) * (u₃ : F) =
          P 0 0 * P 0 1 - (u₁ : F) ^ 2 * P 1 0 * P 1 1 := by
      rw [hu₂_eq, hu₃_eq]
      ring
    rw [hnum', sub_self] at halg'
    have hprod : (u₁ : F) ^ 2 * (P 1 0 * P 1 1) = P 0 0 * P 0 1 := by
      have hsub := (sub_eq_zero.mp halg'.symm).symm
      rwa [mul_assoc] at hsub
    rw [hb₁_sq]
    exact eq_div_of_mul_eq (mul_ne_zero hP10 hP11) hprod
  have hu₁ : (u₁ : F) = b₁ := sq_injective_charTwo hu₁_sq
  have hu₂ : (u₂ : F) = b₂ := by rw [hu₂_eq, hu₁, hb₂_eq]
  have hu₃ : (u₃ : F) = b₃ := by rw [hu₃_eq, hu₁, hb₃_eq]
  have hD'_eq : normDiag (u₁ : F) (u₂ : F) (u₃ : F) = D := by rw [hu₁, hu₂, hu₃]
  have hR'_eq : repMatrix (p' : F) (q' : F) (r' : F) (c' : F) (d' : F) = R := by
    rw [← hD'MD', hD'_eq, hDMD]
  ext : 1
  · exact Subtype.ext hR'_eq
  · exact Subtype.ext hD'_eq

/-- The union decomposition of $\mathcal{M}_4$ (`main.tex:431`):
every $4 \times 4$ involutory MDS matrix is `D⁻¹ * R * D` for an MDS representative `R ∈ R_4` and
normalized diagonal `D ∈ D_4`. -/
theorem mdsInvolutorySet_eq_biUnion [PerfectField F] :
    mdsInvolutorySet F =
      ⋃ R ∈ repMDSSet F, {M | ∃ D ∈ normDiagSet F, M = D⁻¹ * R * D} := by
  ext M
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hM
    obtain ⟨⟨⟨R, hR⟩, ⟨D, hD⟩⟩, hEq, _⟩ := existsUnique_rep_diag_of_mem_mdsInvolutorySet hM
    exact ⟨R, hR, D, hD, hEq.symm⟩
  · rintro ⟨R, ⟨hR_rep, hR_mds⟩, D, ⟨b₁, b₂, b₃, rfl⟩, rfl⟩
    exact lemma_1 (isInvolutory_of_mem_repSet hR_rep) hR_mds (isDiag_normDiag _ _ _)
      (isUnit_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero)

end Theorem5

/-- Canonical bijection `(repMDSSet F × normDiagSet F) ≃ mdsInvolutorySet F`
sending `(R, D) ↦ D⁻¹ * R * D`. -/
noncomputable def repProdDiagEquiv (F : Type*) [Field F] [CharP F 2] [PerfectField F] :
    repMDSSet F × normDiagSet F ≃ mdsInvolutorySet F :=
  Equiv.ofBijective
    (fun p ↦
      ⟨p.2.1⁻¹ * p.1.1 * p.2.1, by
        rcases p with ⟨⟨R, hR_rep, hR_mds⟩, ⟨D, b₁, b₂, b₃, rfl⟩⟩
        exact lemma_1 (isInvolutory_of_mem_repSet hR_rep) hR_mds (isDiag_normDiag _ _ _)
          (isUnit_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero)⟩)
    ⟨fun p₁ p₂ h ↦ by
      have hval : p₁.2.1⁻¹ * p₁.1.1 * p₁.2.1 = p₂.2.1⁻¹ * p₂.1.1 * p₂.2.1 :=
        congrArg Subtype.val h
      have hM : p₂.2.1⁻¹ * p₂.1.1 * p₂.2.1 ∈ mdsInvolutorySet F := by
        rcases p₂ with ⟨⟨R, hR_rep, hR_mds⟩, ⟨D, b₁, b₂, b₃, rfl⟩⟩
        exact lemma_1 (isInvolutory_of_mem_repSet hR_rep) hR_mds (isDiag_normDiag _ _ _)
          (isUnit_normDiag b₁.ne_zero b₂.ne_zero b₃.ne_zero)
      obtain ⟨p₀, hp₀, huniq⟩ := existsUnique_rep_diag_of_mem_mdsInvolutorySet hM
      exact (huniq p₁ hval).trans (huniq p₂ rfl).symm,
    fun ⟨M, hM⟩ ↦ by
      obtain ⟨p₀, hp₀, _⟩ := existsUnique_rep_diag_of_mem_mdsInvolutorySet hM
      exact ⟨p₀, Subtype.ext hp₀⟩⟩

/-- Exact cardinality formula (`main.tex:1165-1172`): over any finite field `F` of characteristic 2,
$|\mathcal{M}_4| = (|F| - 1)^3 \cdot |\mathcal{R}_4 \cap \mathcal{M}_4|$. -/
theorem card_mdsInvolutorySet (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card (mdsInvolutorySet F) = (Nat.card F - 1) ^ 3 * Nat.card (repMDSSet F) := by
  have := Fintype.ofFinite F
  rw [← Nat.card_congr (repProdDiagEquiv F), Nat.card_prod, card_normDiagSet F, mul_comm]

/-! ### Remark 2 (3×3 submatrices of 4×4 involutory matrices) and Algorithm 1 -/

section Remark2AndAlgorithm1

variable {F : Type*} [Field F] [CharP F 2]

private lemma exists_succAbove_perm_of_inj {f : Fin 3 → Fin 4} (hf : Function.Injective f) :
    ∃ (r : Fin 4) (e : Equiv.Perm (Fin 3)), f = r.succAbove ∘ e := by
  have hcard : (Finset.univ.image f)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hf, Finset.card_fin, Fintype.card_fin]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hf_ne : ∀ i : Fin 3, f i ≠ r := by
    intro i hfi
    have hmem : r ∈ (Finset.univ.image f)ᶜ := by rw [hr]; exact Finset.mem_singleton_self r
    rw [Finset.mem_compl] at hmem
    exact hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfi⟩)
  let g : Fin 3 → Fin 3 := fun i ↦ (finSuccAboveEquiv r).symm ⟨f i, hf_ne i⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    have h1 := congrArg (fun x ↦ ((finSuccAboveEquiv r x : {x : Fin 4 // x ≠ r}) : Fin 4)) hij
    simp only [g, Equiv.apply_symm_apply] at h1
    exact hf h1
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨r, e, funext fun i ↦ ?_⟩
  have h1 : (finSuccAboveEquiv r (e i) : {x : Fin 4 // x ≠ r}) = ⟨f i, hf_ne i⟩ := by
    simp [e, g]
  simpa [finSuccAboveEquiv_apply] using (congrArg Subtype.val h1).symm

/-- **Remark 2** (3×3 minor criterion, `main.tex:1126-1128`):
if `R` is a $4 \times 4$ involutory matrix over a field of characteristic 2 with all entries
nonzero, then every $3 \times 3$ submatrix of `R` is nonsingular. -/
theorem det_submatrix_three_ne_zero_of_isInvolutory {R : Matrix (Fin 4) (Fin 4) F}
    (hInv : IsInvolutory R) (hEntry : ∀ i j, R i j ≠ 0)
    {f g : Fin 3 → Fin 4} (hf : Function.Injective f) (hg : Function.Injective g) :
    (R.submatrix f g).det ≠ 0 := by
  obtain ⟨r, e₁, rfl⟩ := exists_succAbove_perm_of_inj hf
  obtain ⟨c, e₂, rfl⟩ := exists_succAbove_perm_of_inj hg
  have hsub :
      R.submatrix (r.succAbove ∘ e₁) (c.succAbove ∘ e₂) =
        ((R.submatrix r.succAbove c.succAbove).submatrix id (e₂ * e₁⁻¹)).submatrix e₁ e₁ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute' (e₂ * e₁⁻¹)]
  have hadj : R.adjugate c r = (-1 : F) ^ ((r : ℕ) + (c : ℕ)) *
      (R.submatrix r.succAbove c.succAbove).det :=
    Matrix.adjugate_fin_succ_eq_det_submatrix R c r
  rw [hInv.adjugate_eq_self] at hadj
  have hdet_rc : (R.submatrix r.succAbove c.succAbove).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hadj
    exact hEntry c r hadj
  have hsign : ((Equiv.Perm.sign (e₂ * e₁⁻¹) : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂ * e₁⁻¹)) with h1 | h1 <;> simp [h1]
  exact mul_ne_zero hsign hdet_rc

/-- **Remark 2** (`main.tex:1126-1128`):
a $4 \times 4$ involutory matrix `R` over a field of characteristic 2 is MDS if and only if all of
its $1 \times 1$ and $2 \times 2$ submatrices are nonsingular. -/
theorem remark_2 {R : Matrix (Fin 4) (Fin 4) F} (hInv : IsInvolutory R) :
    IsMDSMatrix R ↔
      (∀ i j, R i j ≠ 0) ∧
        (∀ f g : Fin 2 → Fin 4, Function.Injective f → Function.Injective g →
          (R.submatrix f g).det ≠ 0) := by
  rw [fact_1]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun f g hf hg ↦ h 2 f g hf hg⟩
    simpa [Matrix.det_fin_one] using h 1 (fun _ ↦ i) (fun _ ↦ j)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  · rintro ⟨h1, h2⟩ s f g hf hg
    have hs : s ≤ 4 := by
      simpa using Fintype.card_le_of_injective f hf
    interval_cases s
    · simp
    · simpa [Matrix.det_fin_one] using h1 (f 0) (g 0)
    · exact h2 f g hf hg
    · exact det_submatrix_three_ne_zero_of_isInvolutory hInv h1 hf hg
    · let ef : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      let eg : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
      have hsub : R.submatrix f g = (R.submatrix id (eg * ef⁻¹)).submatrix ef ef := by
        ext i j
        simp [Matrix.submatrix_apply, ef, eg]
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute' (eg * ef⁻¹),
        hInv.det_eq_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (eg * ef⁻¹)) with h1' | h1' <;> simp [h1']

/-- Ordered-pair version of Remark 2 (`main.tex:1126-1128`): checking a $4 \times 4$ involutory
matrix is MDS reduces to checking its 16 entries and 36 ordered $2 \times 2$ minors. -/
theorem isMDSMatrix_four_iff_ordered_minors {R : Matrix (Fin 4) (Fin 4) F}
    (hInv : IsInvolutory R) :
    IsMDSMatrix R ↔
      (∀ i j : Fin 4, R i j ≠ 0) ∧
        (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
          R i₁ j₁ * R i₂ j₂ + R i₁ j₂ * R i₂ j₁ ≠ 0) := by
  rw [remark_2 hInv]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h2 i₁ i₂ j₁ j₂ hi hj
    have hdet := h2 ![i₁, i₂] ![j₁, j₂] (injective_pair_fin4 hi.ne) (injective_pair_fin4 hj.ne)
    rw [Matrix.det_fin_two, sub_eq_add_neg, CharTwo.neg_eq] at hdet
    simpa using hdet
  · intro hord f g hf hg
    rw [Matrix.det_fin_two, sub_eq_add_neg, CharTwo.neg_eq]
    simp only [Matrix.submatrix_apply]
    have hne_f : f 0 ≠ f 1 := fun h ↦ by cases hf h
    have hne_g : g 0 ≠ g 1 := fun h ↦ by cases hg h
    rcases lt_or_gt_of_ne hne_f with hfi | hfi <;> rcases lt_or_gt_of_ne hne_g with hgj | hgj
    · exact hord (f 0) (f 1) (g 0) (g 1) hfi hgj
    · have h := hord (f 0) (f 1) (g 1) (g 0) hfi hgj
      simpa [add_comm] using h
    · have h := hord (f 1) (f 0) (g 0) (g 1) hfi hgj
      simpa [add_comm, mul_comm] using h
    · have h := hord (f 1) (f 0) (g 1) (g 0) hfi hgj
      simpa [mul_comm] using h

end Remark2AndAlgorithm1

/-- Search domain of Algorithm 1 (`main.tex:1135`):
`p, q, r, c ∈ Fˣ` and `d ∈ Fˣ \ {1}`. -/
def algSearchSpace (F : Type*) [Field F] : Set (Fˣ × Fˣ × Fˣ × Fˣ × Fˣ) :=
  {t | (t.2.2.2.2 : F) ≠ 1}

/-- The parameter-to-representative map of Algorithm 1 (`main.tex:1136-1147`). -/
def algRepOfTuple {F : Type*} [Field F] (t : Fˣ × Fˣ × Fˣ × Fˣ × Fˣ) : Matrix (Fin 4) (Fin 4) F :=
  repMatrix (t.1 : F) (t.2.1 : F) (t.2.2.1 : F) (t.2.2.2.1 : F) (t.2.2.2.2 : F)

/-- The filtered representative tuples of Algorithm 1 (`main.tex:1148-1154`). -/
def algValidTuples (F : Type*) [Field F] : Set (Fˣ × Fˣ × Fˣ × Fˣ × Fˣ) :=
  {t ∈ algSearchSpace F | IsMDSMatrix (algRepOfTuple t)}

/-- The set of matrices printed by Algorithm 1 (`main.tex:1130-1157`). -/
def algOutput (F : Type*) [Field F] : Set (Matrix (Fin 4) (Fin 4) F) :=
  {M | ∃ t ∈ algValidTuples F, ∃ D ∈ normDiagSet F, M = D⁻¹ * algRepOfTuple t * D}

/-- **Correctness of Algorithm 1** (`main.tex:1130-1157`):
over any perfect field of characteristic 2 (in particular every finite field $\mathbb{F}_{2^m}$),
Algorithm 1 outputs precisely the set $\mathcal{M}_4$ of all $4 \times 4$ involutory MDS matrices,
and prints each matrix exactly once (zero duplicates). -/
theorem algorithm1_correct {F : Type*} [Field F] [CharP F 2] [PerfectField F] :
    algOutput F = mdsInvolutorySet F ∧
      Function.Injective
        (fun x : algValidTuples F × normDiagSet F ↦
          x.2.1⁻¹ * algRepOfTuple x.1.1 * x.2.1) := by
  have hrep_eq : algRepOfTuple '' algValidTuples F = repMDSSet F := by
    ext R
    constructor
    · rintro ⟨t, ⟨_, hmds⟩, rfl⟩
      exact ⟨⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, rfl⟩, hmds⟩
    · rintro ⟨⟨p, q, r, c, d, rfl⟩, hmds⟩
      refine ⟨(p, q, r, c, d), ⟨?_, hmds⟩, rfl⟩
      exact (corollary_1 hmds).2
  constructor
  · rw [mdsInvolutorySet_eq_biUnion]
    ext M
    simp only [algOutput, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, D, hD, rfl⟩
      refine ⟨algRepOfTuple t, ?_, D, hD, rfl⟩
      rw [← hrep_eq]
      exact ⟨t, ht, rfl⟩
    · rintro ⟨R, hR, D, hD, rfl⟩
      rw [← hrep_eq] at hR
      rcases hR with ⟨t, ht, rfl⟩
      exact ⟨t, ht, D, hD, rfl⟩
  · rintro ⟨⟨t₁, ht₁⟩, ⟨D₁, hD₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨D₂, hD₂⟩⟩ heq
    have hR₁ : algRepOfTuple t₁ ∈ repMDSSet F := by
      rw [← hrep_eq]; exact ⟨t₁, ht₁, rfl⟩
    have hR₂ : algRepOfTuple t₂ ∈ repMDSSet F := by
      rw [← hrep_eq]; exact ⟨t₂, ht₂, rfl⟩
    have hpair :
        (⟨⟨algRepOfTuple t₁, hR₁⟩, ⟨D₁, hD₁⟩⟩ : repMDSSet F × normDiagSet F) =
          ⟨⟨algRepOfTuple t₂, hR₂⟩, ⟨D₂, hD₂⟩⟩ :=
      (repProdDiagEquiv F).injective (Subtype.ext heq)
    have hR_eq : algRepOfTuple t₁ = algRepOfTuple t₂ :=
      congrArg (fun p ↦ p.1.1) hpair
    have hD_eq : D₁ = D₂ :=
      congrArg (fun p ↦ p.2.1) hpair
    have ht_eq : t₁ = t₂ := repMatrix_injective hR_eq
    exact Prod.ext (Subtype.ext ht_eq) (Subtype.ext hD_eq)

end Papers.arxiv_2404_08250
