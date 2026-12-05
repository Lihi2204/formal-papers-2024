module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import PaperLib.Geometry.HyperplaneArrangement.FiniteField
public import PaperLib.Geometry.HyperplaneArrangement.SubsetLevel
public import PaperLib.Geometry.HyperplaneArrangement.Zaslavsky
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binomial Polynomials, Arrangement Preliminaries, and Level Benchmark

Background definitions, binomial polynomials in `ℚ[X]`, Section 2 arrangement theorems
(deletion–restriction, Athanasiadis's finite-field theorem, Zaslavsky's region count, and
parallel-addition region-level recurrence), and the two-dimensional level benchmark from
`arXiv:2411.03756` (Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter
Arrangements Via Levels of Regions*).

## Main declarations

- **Binomial polynomials over `ℚ`**: `choosePoly`, `halfSubOneChoosePoly`,
  `choosePoly_eval_nat`, `choosePoly_eval_neg_one`, `halfSubOneChoosePoly_eval_neg_one`,
  `poly_eq_of_forall_prime_ge`.
- **Rational characteristic polynomial and Section 2 theorems**: `charPolyRat`,
  `charPolyRat_eq_sub_restrictAlong`, `athanasiadis_finite_field_formula`,
  `athanasiadis_finite_field_formula_prime_power_card_counterexample`,
  `zaslavsky_region_count`, `parallel_insert_regionLevelCount`.
- **Two-dimensional level benchmark**: `exampleLevelTwoArr`, `charPolySet_exampleLevelTwoArr`,
  `regionCount_exampleLevelTwoArr`, `subsetLevel_exampleDeltaZero`,
  `subsetLevel_exampleDeltaOne`, `subsetLevel_exampleDeltaTwo`,
  `regionLevelCount_exampleLevelTwoArr`, `regionLevelCount_exampleLevelTwoArr_zero`,
  `regionLevelCount_exampleLevelTwoArr_one`, `regionLevelCount_exampleLevelTwoArr_two`.

## Source correspondence

- `main.tex` Section 2:
  Definition 2.1, Lemma 2.2, Theorem 2.3,
  Theorem 2.4, Definition 2.5, and Example 2.6.

## Formalization notes

- Theorem 2.3 (`\label{thm:terao}`, line 185) states that for a rational arrangement $\mathcal{A}$
  in $\mathbb{R}^n$ and a "sufficiently large prime power $q$", $\chi_{\mathcal{A}}(q)$ equals
  the number of points in $\mathbb{F}_q^n$ outside $\bigcup_{H \in \mathcal{A}} H$. As shown in
  `HyperplaneArrangement.not_exists_card_threshold_charPolySet_eval` (recorded in
  `README.md#formalization-notes`),
  the condition must be sufficiently large **characteristic** $\mathrm{char}(\mathbb{F}_q)$, not
  cardinality $q$.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Binomial polynomials in `ℚ[X]` and prime-evaluation uniqueness -/

/-- The `k`-th binomial polynomial `\binom{t}{k} = t(t-1)\cdots(t-k+1) / k!` in `ℚ[X]`. -/
noncomputable def choosePoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k

lemma choosePoly_def (k : ℕ) :
    choosePoly k = Polynomial.C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k := by rfl

@[simp]
theorem choosePoly_zero : choosePoly 0 = 1 := by
  simp [choosePoly_def]

@[simp]
theorem choosePoly_one : choosePoly 1 = Polynomial.X := by
  simp [choosePoly_def]

/-- Evaluation of `choosePoly k` at `x : ℚ`. -/
theorem choosePoly_eval (k : ℕ) (x : ℚ) :
    (choosePoly k).eval x = (k.factorial : ℚ)⁻¹ * ∏ j ∈ Finset.range k, (x - (j : ℚ)) := by
  rw [choosePoly_def, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_prod_range]

/-- Evaluating `choosePoly k` at a natural number `n` yields `(Nat.choose n k : ℚ)`. -/
@[simp]
theorem choosePoly_eval_nat (n k : ℕ) :
    (choosePoly k).eval (n : ℚ) = (Nat.choose n k : ℚ) := by
  rw [choosePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- Evaluating `choosePoly k` at `-1` yields `(-1 : ℚ) ^ k`. -/
@[simp]
theorem choosePoly_eval_neg_one (k : ℕ) :
    (choosePoly k).eval (-1 : ℚ) = (-1 : ℚ) ^ k := by
  rw [choosePoly_eval]
  have hprod : ∏ j ∈ Finset.range k, ((-1 : ℚ) - (j : ℚ)) = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
  rw [hprod]
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- The shifted half-argument binomial polynomial `\binom{(t-1)/2}{k}` in `ℚ[X]`. -/
noncomputable def halfSubOneChoosePoly (k : ℕ) : Polynomial ℚ :=
  (choosePoly k).comp (Polynomial.C (2 : ℚ)⁻¹ * (Polynomial.X - 1))

lemma halfSubOneChoosePoly_def (k : ℕ) :
    halfSubOneChoosePoly k =
      (choosePoly k).comp (Polynomial.C (2 : ℚ)⁻¹ * (Polynomial.X - 1)) := by rfl

@[simp]
theorem halfSubOneChoosePoly_zero : halfSubOneChoosePoly 0 = 1 := by
  simp [halfSubOneChoosePoly_def]

@[simp]
theorem halfSubOneChoosePoly_one :
    halfSubOneChoosePoly 1 = Polynomial.C (2 : ℚ)⁻¹ * (Polynomial.X - 1) := by
  simp [halfSubOneChoosePoly_def]

/-- Evaluating `halfSubOneChoosePoly k` at `x : ℚ`. -/
theorem halfSubOneChoosePoly_eval (k : ℕ) (x : ℚ) :
    (halfSubOneChoosePoly k).eval x = (choosePoly k).eval (2⁻¹ * (x - 1)) := by
  simp [halfSubOneChoosePoly_def, Polynomial.eval_comp]

/-- Evaluating `halfSubOneChoosePoly k` at `-1` yields `(-1 : ℚ) ^ k`. -/
@[simp]
theorem halfSubOneChoosePoly_eval_neg_one (k : ℕ) :
    (halfSubOneChoosePoly k).eval (-1 : ℚ) = (-1 : ℚ) ^ k := by
  rw [halfSubOneChoosePoly_eval]
  have hhalf : (2 : ℚ)⁻¹ * ((-1 : ℚ) - 1) = -1 := by norm_num
  rw [hhalf, choosePoly_eval_neg_one]

/-- Two polynomials in `ℚ[X]` that agree on all sufficiently large prime integers are equal. -/
theorem poly_eq_of_forall_prime_ge (P Q : Polynomial ℚ) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N ≤ p → P.eval (p : ℚ) = Q.eval (p : ℚ)) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine Set.infinite_of_forall_exists_gt fun x ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt x
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (max N m)
  refine ⟨(p : ℚ), ?_, ?_⟩
  · exact h p hp ((le_max_left N m).trans hmp)
  · exact lt_of_lt_of_le hm (Nat.cast_le.mpr ((le_max_right N m).trans hmp))

/-! ### 2. Rational characteristic polynomial and Section 2 arrangement results -/

section Section2

variable {n : ℕ}

/-- Characteristic polynomial of a finite real affine arrangement on `EuclideanSpace ℝ (Fin n)`
viewed in `ℚ[X]`. -/
noncomputable def charPolyRat
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Polynomial ℚ :=
  Polynomial.map (algebraMap ℤ ℚ) (charPolySet A)

lemma charPolyRat_def (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    charPolyRat A = Polynomial.map (algebraMap ℤ ℚ) (charPolySet A) := by rfl

@[simp]
theorem charPolyRat_eval (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) (x : ℚ) :
    (charPolyRat A).eval x = Polynomial.eval₂ (algebraMap ℤ ℚ) x (charPolySet A) := by
  rw [charPolyRat_def, Polynomial.eval_map]

@[simp]
theorem charPolyRat_empty :
    charPolyRat (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) =
      Polynomial.X ^ n := by
  rw [charPolyRat_def, charPolySet_empty, finrank_euclideanSpace_fin, Polynomial.map_pow,
    Polynomial.map_X]

/-- Rational-coefficient deletion–restriction identity along an affine isomorphism
`e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m)` (Lemma 2.2). -/
theorem charPolyRat_eq_sub_restrictAlong
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {m : ℕ} {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (hH₀ : H₀ ∈ A)
    (e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) :
    charPolyRat A = charPolyRat (A.erase H₀) - charPolyRat (restrictAlong A H₀ e) := by
  rw [charPolyRat_def, charPolySet_eq_sub_restrictAlong hH₀ e, Polynomial.map_sub]
  rfl

/-- Athanasiadis's finite-field evaluation theorem for rational arrangements in `ℝⁿ` under
sufficiently large field characteristic (repaired form of Theorem 2.3). -/
theorem athanasiadis_finite_field_formula
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsRationalArrangement A) :
    ∃ P₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      P₀ ≤ ringChar F →
      (charPolySet A).eval (Fintype.card F : ℤ) = (Nat.card (modComplement F A) : ℤ) :=
  exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge hA

/-- Counterexample to the literal prime-power cardinality formulation of Theorem 2.3: there
exists a rational arrangement `A` in `ℝ¹` for which no cardinality
threshold `Q₀` guarantees `\chi_A(|F|) = |F¹ \ ⋃ H_F|` for all finite fields `F` with `|F| ≥ Q₀`,
as finite fields of characteristic `2` and arbitrarily large order collapse `{x₁ = 0}` and
`{x₁ = 2}`. -/
theorem athanasiadis_finite_field_formula_prime_power_card_counterexample :
    ∃ A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1))),
      IsRationalArrangement A ∧
      ¬ ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
        Q₀ ≤ Fintype.card F →
        (charPolySet A).eval (Fintype.card F : ℤ) = (Nat.card (modComplement F A) : ℤ) :=
  ⟨twoPointOneArr, isRationalArrangement_twoPointOneArr,
    not_exists_card_threshold_charPolySet_eval⟩

/-- Zaslavsky's theorem on `EuclideanSpace ℝ (Fin n)` (Theorem 2.4). -/
theorem zaslavsky_region_count
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    (regionCount A : ℤ) = (-1 : ℤ) ^ n * (charPolySet A).eval (-1) := by
  simpa [finrank_euclideanSpace_fin] using regionCount_cast_eq_neg_one_pow_mul_eval_neg_one A

/-- Ehrenborg's parallel-addition recurrence for region level counts on `EuclideanSpace ℝ (Fin n)`.
-/
theorem parallel_insert_regionLevelCount
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {m : ℕ} {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hH₀ : H₀ ∉ A) (hH₁ : H₁ ∈ A) (hpar : H₀.Parallel H₁)
    (e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    regionLevelCount (insert H₀ A) k =
      regionLevelCount A k + regionLevelCount (restrictAlong (insert H₀ A) H₀ e) k :=
  regionLevelCount_insert_of_parallel hH₀ ⟨H₁, hH₁, hpar⟩ e k

end Section2

/-! ### 3. Two-dimensional region-level benchmark (Example 2.6) -/

private noncomputable def coordForm2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  intLinearForm (Pi.single i 1)

private lemma coordForm2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordForm2 i x = x i := by
  rw [coordForm2, intLinearForm_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma coordForm2_ne_zero (i : Fin 2) : coordForm2 i ≠ 0 := by
  rw [coordForm2, intLinearForm_ne_zero_iff]
  fin_cases i <;> decide

/-- The four lines `H₁ : x₀ = 0`, `H₂ : x₁ = 0`, `H₃ : x₀ + x₁ = 1`, and `H₄ : x₁ = 1` in `ℝ²`
from Example 2.6. -/
noncomputable def exampleLevelLine (k : Fin 4) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)) :=
  match k with
  | 0 => mkOfIntEq (by decide : (![1, 0] : Fin 2 → ℤ) ≠ 0) 0
  | 1 => mkOfIntEq (by decide : (![0, 1] : Fin 2 → ℤ) ≠ 0) 0
  | 2 => mkOfIntEq (by decide : (![1, 1] : Fin 2 → ℤ) ≠ 0) 1
  | 3 => mkOfIntEq (by decide : (![0, 1] : Fin 2 → ℤ) ≠ 0) 1

/-- The four-line planar arrangement `𝒜 = {H₁, H₂, H₃, H₄}` of Example 2.6. -/
noncomputable def exampleLevelTwoArr :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Finset.univ.image exampleLevelLine

private lemma isRationalArrangement_exampleLevelTwoArr :
    IsRationalArrangement exampleLevelTwoArr := by
  classical
  rw [isRationalArrangement_iff]
  intro H hH
  rcases Finset.mem_image.mp hH with ⟨k, -, rfl⟩
  fin_cases k
  · exact isRationalHyperplane_mkOfIntEq (by decide : (![1, 0] : Fin 2 → ℤ) ≠ 0) 0
  · exact isRationalHyperplane_mkOfIntEq (by decide : (![0, 1] : Fin 2 → ℤ) ≠ 0) 0
  · exact isRationalHyperplane_mkOfIntEq (by decide : (![1, 1] : Fin 2 → ℤ) ≠ 0) 1
  · exact isRationalHyperplane_mkOfIntEq (by decide : (![0, 1] : Fin 2 → ℤ) ≠ 0) 1

private lemma modComplement_exampleLevelTwoArr_iff
    (F : Type*) [Field F] (x : Fin 2 → F) :
    x ∈ modComplement F exampleLevelTwoArr ↔
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 + x 1 ≠ 1 ∧ x 1 ≠ 1 := by
  classical
  have hg0 : IsUnit ((intEqGcd (![1, 0] : Fin 2 → ℤ) 0 : ℕ) : F) := by
    have : intEqGcd (![1, 0] : Fin 2 → ℤ) 0 = 1 := by rw [intEqGcd_def]; decide
    rw [this]; simp
  have hg1 : IsUnit ((intEqGcd (![0, 1] : Fin 2 → ℤ) 0 : ℕ) : F) := by
    have : intEqGcd (![0, 1] : Fin 2 → ℤ) 0 = 1 := by rw [intEqGcd_def]; decide
    rw [this]; simp
  have hg2 : IsUnit ((intEqGcd (![1, 1] : Fin 2 → ℤ) 1 : ℕ) : F) := by
    have : intEqGcd (![1, 1] : Fin 2 → ℤ) 1 = 1 := by rw [intEqGcd_def]; decide
    rw [this]; simp
  have hg3 : IsUnit ((intEqGcd (![0, 1] : Fin 2 → ℤ) 1 : ℕ) : F) := by
    have : intEqGcd (![0, 1] : Fin 2 → ℤ) 1 = 1 := by rw [intEqGcd_def]; decide
    rw [this]; simp
  have h0 : modHyperplane F (exampleLevelLine 0) = {y : Fin 2 → F | y 0 = 0} := by
    ext y; dsimp [exampleLevelLine]
    rw [mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ _) hg0]
    simp [Fin.sum_univ_two]
  have h1 : modHyperplane F (exampleLevelLine 1) = {y : Fin 2 → F | y 1 = 0} := by
    ext y; dsimp [exampleLevelLine]
    rw [mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ _) hg1]
    simp [Fin.sum_univ_two]
  have h2 : modHyperplane F (exampleLevelLine 2) = {y : Fin 2 → F | y 0 + y 1 = 1} := by
    ext y; dsimp [exampleLevelLine]
    rw [mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ _) hg2]
    simp [Fin.sum_univ_two]
  have h3 : modHyperplane F (exampleLevelLine 3) = {y : Fin 2 → F | y 1 = 1} := by
    ext y; dsimp [exampleLevelLine]
    rw [mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ _) hg3]
    simp [Fin.sum_univ_two]
  rw [mem_modComplement_iff]
  simp only [exampleLevelTwoArr, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro h
    have h0'' : x ∉ modHyperplane F (exampleLevelLine 0) := h _ 0 rfl
    have h1'' : x ∉ modHyperplane F (exampleLevelLine 1) := h _ 1 rfl
    have h2'' : x ∉ modHyperplane F (exampleLevelLine 2) := h _ 2 rfl
    have h3'' : x ∉ modHyperplane F (exampleLevelLine 3) := h _ 3 rfl
    rw [h0] at h0''; rw [h1] at h1''; rw [h2] at h2''; rw [h3] at h3''
    exact ⟨h0'', h1'', h2'', h3''⟩
  · rintro ⟨hx0, hx1, hx01, hx11⟩ H k rfl
    fin_cases k <;> dsimp
    · rw [h0]; exact hx0
    · rw [h1]; exact hx1
    · rw [h2]; exact hx01
    · rw [h3]; exact hx11

private lemma card_modComplement_exampleLevelTwoArr
    (F : Type) [Field F] [Fintype F] (hcard : 2 ≤ Fintype.card F) :
    Nat.card (modComplement F exampleLevelTwoArr) = (Fintype.card F - 2) ^ 2 := by
  classical
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  rw [natCard_modComplement_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun x : Fin 2 → F ↦ x ∈ modComplement F exampleLevelTwoArr) =
        ((Finset.univ.erase (0 : F)).erase (1 : F)).biUnion fun y ↦
          (((Finset.univ.erase (0 : F)).erase (1 - y)).image fun x₀ ↦ ![x₀, y]) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      modComplement_exampleLevelTwoArr_iff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image]
    refine ⟨fun ⟨hx0, hx1, hx01, hx11⟩ ↦ ⟨x 1, ⟨hx11, hx1⟩, x 0,
      ⟨fun h ↦ hx01 (by linear_combination h), hx0⟩, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> rfl
    · rintro ⟨y, ⟨hy1, hy0⟩, x₀, ⟨hx01, hx00⟩, rfl⟩
      exact ⟨hx00, hy0, fun h ↦ hx01 (by simp at h; linear_combination h), hy1⟩
  rw [hfilter, Finset.card_biUnion]
  · have hinner : ∀ y ∈ (Finset.univ.erase (0 : F)).erase (1 : F),
        (((Finset.univ.erase (0 : F)).erase (1 - y)).image fun x₀ ↦ ![x₀, y]).card =
          Fintype.card F - 2 := by
      intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      rw [Finset.card_image_of_injective _ (fun a b h ↦ congrFun h 0),
        Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · omega
      · exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hy.1), Finset.mem_univ _⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, sq]
    have hsub : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
    rw [hsub]
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, _, hEq⟩
    exact hne (congrFun hEq 1).symm

/-- Characteristic polynomial `\chi_{\mathcal{A}}(t) = t^2 - 4t + 4` of Example 2.6. -/
theorem charPolySet_exampleLevelTwoArr :
    charPolySet exampleLevelTwoArr = Polynomial.X ^ 2 - 4 * Polynomial.X + 4 := by
  refine charPolySet_eq_of_forall_prime_ge isRationalArrangement_exampleLevelTwoArr
    (N₀ := 3) fun p _ h3 ↦ ?_
  have hp2 : 2 ≤ p := by omega
  have hcard : 2 ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using hp2
  rw [card_modComplement_exampleLevelTwoArr (ZMod p) hcard, ZMod.card]
  zify [hp2]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Total number of regions `r(\mathcal{A}) = 9` in Example 2.6. -/
theorem regionCount_exampleLevelTwoArr :
    regionCount exampleLevelTwoArr = 9 := by
  have h := zaslavsky_region_count exampleLevelTwoArr
  rw [charPolySet_exampleLevelTwoArr] at h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat] at h
  omega

/-- The bounded triangular region `\Delta_0 = \{x_0 > 0,\, x_1 > 0,\, x_0 + x_1 < 1\}` in
Example 2.6 has level `0`. -/
theorem subsetLevel_exampleDeltaZero :
    subsetLevel {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} = 0 := by
  rw [subsetLevel_eq_zero_iff_isBounded, isBounded_iff_forall_norm_le]
  refine ⟨2, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx1, hx01⟩
  have h0 : ‖x 0‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith
  have h1 : ‖x 1‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos hx1]; linarith
  have h0sq : ‖x 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x 0)]
  have h1sq : ‖x 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x 1)]
  have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith [norm_nonneg x]

private noncomputable def deltaOneForm : Fin 4 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ
  | 0 => coordForm2 0
  | 1 => coordForm2 1
  | 2 => -coordForm2 1
  | 3 => coordForm2 0 + coordForm2 1

private def deltaOneThreshold : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => -1
  | 3 => 1

private lemma mem_openPolyhedron_deltaOne_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openPolyhedron deltaOneForm deltaOneThreshold ↔
      0 < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1 := by
  rw [mem_openPolyhedron_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff]
  dsimp [deltaOneForm, deltaOneThreshold]
  simp only [coordForm2_apply, and_true]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, h4⟩⟩

/-- The horizontal half-strip `\Delta_1 = \{x_0 > 0,\, 0 < x_1 < 1,\, x_0 + x_1 > 1\}` in
Example 2.6 has level `1`. -/
theorem subsetLevel_exampleDeltaOne :
    subsetLevel
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1} = 1 := by
  have hpoly : (openPolyhedron deltaOneForm deltaOneThreshold : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1} :=
    Set.ext mem_openPolyhedron_deltaOne_iff
  have hne : (openPolyhedron deltaOneForm deltaOneThreshold).Nonempty := by
    rw [hpoly]
    refine ⟨WithLp.toLp 2 ![2, 2⁻¹], ?_⟩
    change (0 : ℝ) < 2 ∧ (0 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1 ∧ (1 : ℝ) < 2 + 2⁻¹
    norm_num
  have hlev := subsetLevel_openPolyhedron deltaOneForm deltaOneThreshold hne
  rw [hpoly] at hlev
  rw [hlev]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hspan : Submodule.span ℝ (polyhedronRecCone deltaOneForm) = Submodule.span ℝ {e1} := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem e1 _).mpr ?_)
    · rw [mem_polyhedronRecCone_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
        Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff] at hv
      dsimp [deltaOneForm] at hv
      simp only [coordForm2_apply, and_true] at hv
      have hv1 : v 1 = 0 := by linarith
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [e1, hv1]
    · apply Submodule.subset_span
      rw [mem_polyhedronRecCone_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
        Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff]
      dsimp [deltaOneForm]
      simp [e1, coordForm2_apply]
  rw [hspan, finrank_span_singleton]
  intro h0
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
  simp [e1] at this

/-- The open quadrant `\Delta_2 = \{x_0 > 0,\, x_1 > 1\}` in Example 2.6 has
level `2`. -/
theorem subsetLevel_exampleDeltaTwo :
    subsetLevel {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 1 < x 1} = 2 := by
  have h := subsetLevel_eq_finrank_of_isOpen_addCone
    (X := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 1 < x 1})
    ⟨WithLp.toLp 2 ![1, 2], by change (0 : ℝ) < 1 ∧ (1 : ℝ) < 2; norm_num⟩
    (isOpen_lt continuous_const ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) |>.inter
      (isOpen_lt continuous_const ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))))
    (fun x hx y hy t ht ↦ ⟨by change 0 < x 0 + t * y 0; nlinarith [hx.1, hy.1],
      by change 1 < x 1 + t * y 1; nlinarith [hx.2, hy.2]⟩)
  simpa [finrank_euclideanSpace_fin] using h

private lemma mem_exampleLevelLine_iff (k : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ exampleLevelLine k ↔
      match k with
      | 0 => x 0 = 0
      | 1 => x 1 = 0
      | 2 => x 0 + x 1 = 1
      | 3 => x 1 = 1 := by
  fin_cases k <;> dsimp [exampleLevelLine] <;> rw [mem_mkOfIntEq_iff, Fin.sum_univ_two] <;> simp

private lemma mem_setAffineComplement_exampleLevelTwoArr_iff
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ setAffineComplement exampleLevelTwoArr ↔
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 + x 1 ≠ 1 ∧ x 1 ≠ 1 := by
  classical
  rw [mem_setAffineComplement_iff]
  simp only [exampleLevelTwoArr, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := h _ 0 rfl; rwa [mem_exampleLevelLine_iff 0] at h0
    · have h1 := h _ 1 rfl; rwa [mem_exampleLevelLine_iff 1] at h1
    · have h2 := h _ 2 rfl; rwa [mem_exampleLevelLine_iff 2] at h2
    · have h3 := h _ 3 rfl; rwa [mem_exampleLevelLine_iff 3] at h3
  · rintro ⟨hx0, hx1, hx01, hx11⟩ H k rfl
    rw [mem_exampleLevelLine_iff]
    fin_cases k <;> assumption

private lemma region_linear_sign_invariant
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))}
    {R : Region A} {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2))} (hHA : H ∈ A)
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) (hH : ∀ z, z ∈ H ↔ f z = c)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R) (hy : y ∈ R) :
    (f x < c ∧ f y < c) ∨ (c < f x ∧ c < f y) := by
  have hxne : f x ≠ c :=
    (hH x).not.mp (mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hx) H hHA)
  have hyne : f y ≠ c :=
    (hH y).not.mp (mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hy) H hHA)
  rcases lt_or_gt_of_ne hxne with hxlt | hxgt <;> rcases lt_or_gt_of_ne hyne with hylt | hygt
  · exact Or.inl ⟨hxlt, hylt⟩
  · exfalso
    let t : ℝ := (c - f x) / (f y - f x)
    have hden : 0 < f y - f x := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hden]; linarith
    have hzR : (1 - t) • x + t • y ∈ R := R.convex hx hy ht1 ht0 (by ring)
    have hfz : f ((1 - t) • x + t • y) = c := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [t]; field_simp [hden.ne']; ring
    exact mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hzR) H hHA
      ((hH _).mpr hfz)
  · exfalso
    let t : ℝ := (c - f y) / (f x - f y)
    have hden : 0 < f x - f y := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hden]; linarith
    have hzR : (1 - t) • y + t • x ∈ R := R.convex hy hx ht1 ht0 (by ring)
    have hfz : f ((1 - t) • y + t • x) = c := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [t]; field_simp [hden.ne']; ring
    exact mem_setAffineComplement_iff.mp (R.subset_setAffineComplement hzR) H hHA
      ((hH _).mpr hfz)
  · exact Or.inr ⟨hxgt, hygt⟩

private lemma convex_gt_form2 (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | c < f x} := by
  intro x hx y hy a b ha hb hab
  change c < f (a • x + b • y)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have h1 : a * c < a * f x := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * f y := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_lt_form2 (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | f x < c} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | f x < c} =
      {x : EuclideanSpace ℝ (Fin 2) | -c < (-f) x} := by
    ext x; simp [neg_lt_neg_iff]
  rw [heq]
  exact convex_gt_form2 (-f) (-c)

private def exampleLevelChamber (i : Fin 9) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match i with
  | 0 => {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
  | 1 => {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1}
  | 2 => {x | x 0 < 0 ∧ 0 < x 1 ∧ x 1 < 1}
  | 3 => {x | 0 < x 0 ∧ 1 < x 1}
  | 4 => {x | x 0 < 0 ∧ 1 < x 0 + x 1 ∧ 1 < x 1}
  | 5 => {x | x 0 + x 1 < 1 ∧ 1 < x 1}
  | 6 => {x | x 0 < 0 ∧ x 1 < 0}
  | 7 => {x | 0 < x 0 ∧ x 1 < 0 ∧ x 0 + x 1 < 1}
  | 8 => {x | x 1 < 0 ∧ 1 < x 0 + x 1}

private noncomputable def exampleLevelPt (i : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => WithLp.toLp 2 ![4⁻¹, 2⁻¹]
  | 1 => WithLp.toLp 2 ![2, 2⁻¹]
  | 2 => WithLp.toLp 2 ![-1, 2⁻¹]
  | 3 => WithLp.toLp 2 ![1, 2]
  | 4 => WithLp.toLp 2 ![-2⁻¹, 2]
  | 5 => WithLp.toLp 2 ![-2, 2]
  | 6 => WithLp.toLp 2 ![-1, -1]
  | 7 => WithLp.toLp 2 ![2⁻¹, -1]
  | 8 => WithLp.toLp 2 ![3, -1]

private lemma exampleLevelPt_mem_chamber (i : Fin 9) :
    exampleLevelPt i ∈ exampleLevelChamber i := by
  fin_cases i <;> dsimp [exampleLevelPt, exampleLevelChamber]
  · change (0 : ℝ) < 4⁻¹ ∧ (0 : ℝ) < 2⁻¹ ∧ (4⁻¹ : ℝ) + 2⁻¹ < 1; norm_num
  · change (0 : ℝ) < 2 ∧ (0 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1 ∧ (1 : ℝ) < 2 + 2⁻¹; norm_num
  · change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1; norm_num
  · change (0 : ℝ) < 1 ∧ (1 : ℝ) < 2; norm_num
  · change (-2⁻¹ : ℝ) < 0 ∧ (1 : ℝ) < -2⁻¹ + 2 ∧ (1 : ℝ) < 2; norm_num
  · change (-2 : ℝ) + 2 < 1 ∧ (1 : ℝ) < 2; norm_num
  · change (-1 : ℝ) < 0 ∧ (-1 : ℝ) < 0; norm_num
  · change (0 : ℝ) < 2⁻¹ ∧ (-1 : ℝ) < 0 ∧ (2⁻¹ : ℝ) + -1 < 1; norm_num
  · change (-1 : ℝ) < 0 ∧ (1 : ℝ) < 3 + -1; norm_num

private lemma exampleLevelChamber_subset_complement (i : Fin 9) :
    exampleLevelChamber i ⊆ setAffineComplement exampleLevelTwoArr := by
  intro x hx
  rw [mem_setAffineComplement_exampleLevelTwoArr_iff]
  fin_cases i <;> dsimp [exampleLevelChamber] at hx
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma exampleLevelPt_mem_complement (i : Fin 9) :
    exampleLevelPt i ∈ setAffineComplement exampleLevelTwoArr :=
  exampleLevelChamber_subset_complement i (exampleLevelPt_mem_chamber i)

private lemma convex_exampleLevelChamber (i : Fin 9) :
    Convex ℝ (exampleLevelChamber i) := by
  have hx0_gt : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} := by
    simpa [coordForm2_apply] using convex_gt_form2 (coordForm2 0) 0
  have hx0_lt : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0} := by
    simpa [coordForm2_apply] using convex_lt_form2 (coordForm2 0) 0
  have hx1_gt0 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
    simpa [coordForm2_apply] using convex_gt_form2 (coordForm2 1) 0
  have hx1_lt0 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} := by
    simpa [coordForm2_apply] using convex_lt_form2 (coordForm2 1) 0
  have hx1_lt1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 1 < 1} := by
    simpa [coordForm2_apply] using convex_lt_form2 (coordForm2 1) 1
  have hx1_gt1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 < x 1} := by
    simpa [coordForm2_apply] using convex_gt_form2 (coordForm2 1) 1
  have hsum_lt : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 < 1} := by
    simpa [coordForm2_apply] using convex_lt_form2 (coordForm2 0 + coordForm2 1) 1
  have hsum_gt : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 < x 0 + x 1} := by
    simpa [coordForm2_apply] using convex_gt_form2 (coordForm2 0 + coordForm2 1) 1
  fin_cases i <;> dsimp [exampleLevelChamber]
  · exact hx0_gt.inter (hx1_gt0.inter hsum_lt)
  · exact hx0_gt.inter (hx1_gt0.inter (hx1_lt1.inter hsum_gt))
  · exact hx0_lt.inter (hx1_gt0.inter hx1_lt1)
  · exact hx0_gt.inter hx1_gt1
  · exact hx0_lt.inter (hsum_gt.inter hx1_gt1)
  · exact hsum_lt.inter hx1_gt1
  · exact hx0_lt.inter hx1_lt0
  · exact hx0_gt.inter (hx1_lt0.inter hsum_lt)
  · exact hx1_lt0.inter hsum_gt

private lemma coe_regionOfPoint_exampleLevelPt (i : Fin 9) :
    (regionOfPoint (exampleLevelPt_mem_complement i) : Set (EuclideanSpace ℝ (Fin 2))) =
      exampleLevelChamber i := by
  classical
  let p := exampleLevelPt i
  let R := regionOfPoint (exampleLevelPt_mem_complement i)
  have hpR : p ∈ R := mem_regionOfPoint_self (exampleLevelPt_mem_complement i)
  have hmem : ∀ k : Fin 4, exampleLevelLine k ∈ exampleLevelTwoArr := fun k ↦
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have inv0 : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ R →
      (p 0 < 0 ∧ y 0 < 0) ∨ (0 < p 0 ∧ 0 < y 0) := fun hy ↦ by
    simpa [coordForm2_apply] using region_linear_sign_invariant (hmem 0) (coordForm2 0) 0
      (fun z ↦ by rw [mem_exampleLevelLine_iff 0, coordForm2_apply]) hpR hy
  have inv1 : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ R →
      (p 1 < 0 ∧ y 1 < 0) ∨ (0 < p 1 ∧ 0 < y 1) := fun hy ↦ by
    simpa [coordForm2_apply] using region_linear_sign_invariant (hmem 1) (coordForm2 1) 0
      (fun z ↦ by rw [mem_exampleLevelLine_iff 1, coordForm2_apply]) hpR hy
  have inv2 : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ R →
      (p 0 + p 1 < 1 ∧ y 0 + y 1 < 1) ∨ (1 < p 0 + p 1 ∧ 1 < y 0 + y 1) := fun hy ↦ by
    simpa [LinearMap.add_apply, coordForm2_apply] using region_linear_sign_invariant
      (hmem 2) (coordForm2 0 + coordForm2 1) 1
      (fun z ↦ by
        rw [mem_exampleLevelLine_iff 2, LinearMap.add_apply, coordForm2_apply, coordForm2_apply])
      hpR hy
  have inv3 : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ R →
      (p 1 < 1 ∧ y 1 < 1) ∨ (1 < p 1 ∧ 1 < y 1) := fun hy ↦ by
    simpa [coordForm2_apply] using region_linear_sign_invariant (hmem 3) (coordForm2 1) 1
      (fun z ↦ by rw [mem_exampleLevelLine_iff 3, coordForm2_apply]) hpR hy
  refine subset_antisymm (fun y hy ↦ ?_) ?_
  · have h0 := inv0 hy; have h1 := inv1 hy; have h2 := inv2 hy; have h3 := inv3 hy
    fin_cases i <;> dsimp [p, exampleLevelPt, exampleLevelChamber] at h0 h1 h2 h3 ⊢
    · exact ⟨by rcases h0 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h1 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h2 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h1 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h3 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h2 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h1 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h3 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h3 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h2 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h3 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith⟩
    · exact ⟨by rcases h2 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h3 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h1 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact ⟨by rcases h0 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith,
        by rcases h1 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h2 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact ⟨by rcases h1 with ⟨_, h⟩ | ⟨_, _⟩ <;> linarith,
        by rcases h2 with ⟨_, _⟩ | ⟨_, h⟩ <;> linarith⟩
  · rw [coe_regionOfPoint]
    exact (convex_exampleLevelChamber i).isPreconnected.subset_connectedComponentIn
      (exampleLevelPt_mem_chamber i) (exampleLevelChamber_subset_complement i)

private lemma regionOfPoint_exampleLevelPt_injective :
    Function.Injective fun i : Fin 9 ↦ regionOfPoint (exampleLevelPt_mem_complement i) := by
  intro i j hEq
  dsimp only at hEq
  have hmem : exampleLevelPt i ∈
      (regionOfPoint (exampleLevelPt_mem_complement j) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hEq]
    exact mem_regionOfPoint_self (exampleLevelPt_mem_complement i)
  rw [coe_regionOfPoint_exampleLevelPt j] at hmem
  fin_cases i <;> fin_cases j <;> first | rfl |
    (dsimp [exampleLevelPt, exampleLevelChamber] at hmem; norm_num at hmem)

private lemma span_pair_eq_top_of_det_ne_zero
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    Submodule.span ℝ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let c₁ : ℝ := (v₂ 1 * x 0 - v₂ 0 * x 1) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
  let c₂ : ℝ := (-v₁ 1 * x 0 + v₁ 0 * x 1) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
  have hxeq : x = c₁ • v₁ + c₂ • v₂ := by
    ext i
    fin_cases i
    · change x 0 = c₁ * v₁ 0 + c₂ * v₂ 0
      dsimp [c₁, c₂]
      symm
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    · change x 1 = c₁ * v₁ 1 + c₂ * v₂ 1
      dsimp [c₁, c₂]
      symm
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
  rw [hxeq]
  exact (Submodule.span ℝ {v₁, v₂}).add_mem
    ((Submodule.span ℝ {v₁, v₂}).smul_mem c₁ (Submodule.subset_span (Set.mem_insert _ _)))
    ((Submodule.span ℝ {v₁, v₂}).smul_mem c₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma subsetLevel_eq_two_of_two_rays {X : Set (EuclideanSpace ℝ (Fin 2))}
    {x₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : ∀ t : ℝ, 0 ≤ t → x₀ + t • v₁ ∈ X)
    (hv₂ : ∀ t : ℝ, 0 ≤ t → x₀ + t • v₂ ∈ X)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    subsetLevel X = 2 := by
  refine le_antisymm ?_ ?_
  · simpa [finrank_euclideanSpace_fin] using subsetLevel_le_finrank X
  · have hray : ∀ v ∈ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ X := by
      rintro v (rfl | rfl) t ht
      · exact hv₁ t ht
      · exact hv₂ t ht
    have hle := finrank_span_le_subsetLevel_of_ray hray
    rwa [span_pair_eq_top_of_det_ne_zero hdet, finrank_top, finrank_euclideanSpace_fin] at hle

private lemma subsetLevel_exampleLevelChamber_two :
    subsetLevel (exampleLevelChamber 2) = 1 := by
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e1] at h0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e1}
  have hdimW : finrank ℝ W = 1 := finrank_span_singleton he1_ne
  refine le_antisymm ?_ ?_
  · have hbound : HasLevelBound W 1 (exampleLevelChamber 2) :=
        hasLevelBound_iff.mpr ⟨zero_lt_one, fun x hx ↦ by
      have hw : (x 0) • e1 ∈ W := W.smul_mem (x 0) (Submodule.subset_span rfl)
      have hsq : ‖x - (x 0) • e1‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0 : (x - (x 0) • e1) 0 = 0 := by simp [e1]
        have h1 : (x - (x 0) • e1) 1 = x 1 := by simp [e1]
        rw [h0, h1]
        dsimp [exampleLevelChamber] at hx
        nlinarith [hx.2.1, hx.2.2]
      exact (infDist_le_norm_sub hw).trans (by nlinarith [norm_nonneg (x - (x 0) • e1)])⟩
    rw [← hdimW]
    exact subsetLevel_le_of_hasLevelBound hbound
  · have hray : ∀ v ∈ ({e1} : Set (EuclideanSpace ℝ (Fin 2))), ∀ t : ℝ, 0 ≤ t →
        exampleLevelPt 2 + t • (-v) ∈ exampleLevelChamber 2 := fun v hv t ht ↦ by
      rcases Set.mem_singleton_iff.mp hv with rfl
      dsimp [exampleLevelPt, exampleLevelChamber, e1]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    let me1 : EuclideanSpace ℝ (Fin 2) := -e1
    have hme1_ne : me1 ≠ 0 := neg_ne_zero.mpr he1_ne
    have hdim_me1 : finrank ℝ (Submodule.span ℝ {me1}) = 1 := finrank_span_singleton hme1_ne
    rw [← hdim_me1]
    refine finrank_span_le_subsetLevel_of_ray (x₀ := exampleLevelPt 2) fun v hv t ht ↦ ?_
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact hray e1 rfl t ht

private lemma regionLevel_exampleLevelPt (i : Fin 9) :
    regionLevel (regionOfPoint (exampleLevelPt_mem_complement i)) =
      match i with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | _ => 2 := by
  rw [regionLevel_eq_subsetLevel, coe_regionOfPoint_exampleLevelPt]
  fin_cases i
  · exact subsetLevel_exampleDeltaZero
  · exact subsetLevel_exampleDeltaOne
  · exact subsetLevel_exampleLevelChamber_two
  · exact subsetLevel_exampleDeltaTwo
  · refine subsetLevel_eq_two_of_two_rays (x₀ := exampleLevelPt 4)
      (v₁ := WithLp.toLp 2 ![0, 1]) (v₂ := WithLp.toLp 2 ![-1, 2])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by change (0 : ℝ) * 2 - 1 * (-1) ≠ 0; norm_num)
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine subsetLevel_eq_two_of_two_rays (x₀ := exampleLevelPt 5)
      (v₁ := WithLp.toLp 2 ![-1, 0]) (v₂ := WithLp.toLp 2 ![-2, 1])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by change (-1 : ℝ) * 1 - 0 * (-2) ≠ 0; norm_num)
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith
  · refine subsetLevel_eq_two_of_two_rays (x₀ := exampleLevelPt 6)
      (v₁ := WithLp.toLp 2 ![-1, 0]) (v₂ := WithLp.toLp 2 ![0, -1])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by change (-1 : ℝ) * (-1) - 0 * 0 ≠ 0; norm_num)
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith
  · refine subsetLevel_eq_two_of_two_rays (x₀ := exampleLevelPt 7)
      (v₁ := WithLp.toLp 2 ![0, -1]) (v₂ := WithLp.toLp 2 ![1, -2])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by change (0 : ℝ) * (-2) - (-1) * 1 ≠ 0; norm_num)
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine subsetLevel_eq_two_of_two_rays (x₀ := exampleLevelPt 8)
      (v₁ := WithLp.toLp 2 ![1, 0]) (v₂ := WithLp.toLp 2 ![2, -1])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by change (1 : ℝ) * (-1) - 0 * 2 ≠ 0; norm_num)
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith
    · dsimp [exampleLevelPt, exampleLevelChamber]; refine ⟨?_, ?_⟩ <;> linarith

private lemma card_le_regionLevelCount {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))}
    {m k : ℕ} (f : Fin m → Region A) (hf_inj : Function.Injective f)
    (hf_lvl : ∀ j, regionLevel (f j) = k) :
    m ≤ regionLevelCount A k := by
  classical
  let g : Fin m → {R : Region A // regionLevel R = k} := fun j ↦ ⟨f j, hf_lvl j⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ hf_inj (congrArg Subtype.val h)
  rw [regionLevelCount_def, Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective g hg_inj

/-- Region level counts of Example 2.6: `r_0 = 1`, `r_1 = 2`, `r_2 = 6`, and
`r_k = 0` for `k ≥ 3`. -/
theorem regionLevelCount_exampleLevelTwoArr (k : ℕ) :
    regionLevelCount exampleLevelTwoArr k =
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 6 else 0 := by
  have h0_ge : 1 ≤ regionLevelCount exampleLevelTwoArr 0 :=
    card_le_regionLevelCount (fun _ : Fin 1 ↦ regionOfPoint (exampleLevelPt_mem_complement 0))
      (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ regionLevel_exampleLevelPt 0)
  have h1_ge : 2 ≤ regionLevelCount exampleLevelTwoArr 1 :=
    card_le_regionLevelCount
      (fun j : Fin 2 ↦ regionOfPoint (exampleLevelPt_mem_complement ⟨j.val + 1, by omega⟩))
      (fun a b h ↦ by
        have h' := regionOfPoint_exampleLevelPt_injective h
        exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))
      (fun j ↦ by
        fin_cases j
        · exact regionLevel_exampleLevelPt 1
        · exact regionLevel_exampleLevelPt 2)
  have h2_ge : 6 ≤ regionLevelCount exampleLevelTwoArr 2 :=
    card_le_regionLevelCount
      (fun j : Fin 6 ↦ regionOfPoint (exampleLevelPt_mem_complement ⟨j.val + 3, by omega⟩))
      (fun a b h ↦ by
        have h' := regionOfPoint_exampleLevelPt_injective h
        exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega))
      (fun j ↦ by
        fin_cases j
        · exact regionLevel_exampleLevelPt 3
        · exact regionLevel_exampleLevelPt 4
        · exact regionLevel_exampleLevelPt 5
        · exact regionLevel_exampleLevelPt 6
        · exact regionLevel_exampleLevelPt 7
        · exact regionLevel_exampleLevelPt 8)
  have hsum := sum_regionLevelCount exampleLevelTwoArr
  rw [finrank_euclideanSpace_fin, regionCount_exampleLevelTwoArr] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have hr0 : regionLevelCount exampleLevelTwoArr 0 = 1 := by omega
  have hr1 : regionLevelCount exampleLevelTwoArr 1 = 2 := by omega
  have hr2 : regionLevelCount exampleLevelTwoArr 2 = 6 := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hr0
  · rcases eq_or_ne k 1 with rfl | hk1
    · simpa using hr1
    · rcases eq_or_ne k 2 with rfl | hk2
      · simpa using hr2
      · have hgt : 2 < k := by omega
        have hzero : regionLevelCount exampleLevelTwoArr k = 0 :=
          regionLevelCount_eq_zero_of_gt exampleLevelTwoArr
            (by rw [finrank_euclideanSpace_fin]; exact hgt)
        simp [hk0, hk1, hk2, hzero]

/-- Example 2.6 has `1` region of level `0`. -/
theorem regionLevelCount_exampleLevelTwoArr_zero :
    regionLevelCount exampleLevelTwoArr 0 = 1 := by
  simp [regionLevelCount_exampleLevelTwoArr]

/-- Example 2.6 has `2` regions of level `1`. -/
theorem regionLevelCount_exampleLevelTwoArr_one :
    regionLevelCount exampleLevelTwoArr 1 = 2 := by
  simp [regionLevelCount_exampleLevelTwoArr]

/-- Example 2.6 has `6` regions of level `2`. -/
theorem regionLevelCount_exampleLevelTwoArr_two :
    regionLevelCount exampleLevelTwoArr 2 = 6 := by
  simp [regionLevelCount_exampleLevelTwoArr]

end Papers.arxiv_2411_03756
