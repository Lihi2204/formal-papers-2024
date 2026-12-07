module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, "The structure of
   Gram matrices of sum of squares polynomials with restricted harmonic support",
   arXiv:2407.20200, https://arxiv.org/abs/2407.20200v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20200.GramStructure

import Mathlib.Topology.Algebra.Monoid

/-!
# Worked Examples and Sharpness Counterexamples for `arXiv:2407.20200`

This module formalizes Example 1 (`output.tex:202-208`), Example 2 (`output.tex:327-349`),
and the sharpness counterexamples for Theorem 1 (`d₁ = 2, d₂ = 2`) and Corollary 1 (`d = 4, k = 2`)
(`output.tex:238-247`) of Mitchell Tong Harris, *The structure of Gram matrices of sum of squares
polynomials with restricted harmonic support* (`arXiv:2407.20200`):

1. **Worked Example 1 (`example_symTensorProd_gram`)**: explicit `4 × 4` product `A \tot B`
   of Gram matrices for `p = x⁴ + 4 x² y² + 3 y⁴` and `q = x²`.
2. **Worked Example 2**: explicit `5 × 5` entries of
   `A \tot B` (`example_thmcomputation_gram`), `𝒯_4(A \tot B)`
   (`example_thmcomputation_transvectant_one`), and `𝒯_4^2(A \tot B) = 0`
   (`example_thmcomputation_transvectant_two`).
3. **Sharpness Counterexamples (`erratum_counterexample_k_two`, `erratum_counterexample_thm1`)**:
   for `p(x₀, x₁) = (x₀² + x₁²)² (x₀ - x₁)⁴`, proves `p ∈ H_{2, 0} ‖x‖⁸ ⊕ H_{2, 2} ‖x‖⁶ ⊕
   H_{2, 4} ‖x‖⁴`, `IsSumEvenPowers 2 2 ((X 0 ^ 2 + X 1 ^ 2) ^ 2)`, `IsSumSq p`, and that
   **every** positive semidefinite Gram matrix `Q` of `p` satisfies `𝒯_4^2(Q) ≠ 0` (requiring
   `d₂ + 1 = k + 1 = 3` irreducible `SL(2)` components rather than `⌈d₂/2⌉ + 1 = ⌈k/2⌉ + 1 = 2`).

## Main declarations

- `Papers.arxiv_2407_20200.example_symTensorProd_gram`
- `Papers.arxiv_2407_20200.exampleAMatrix`, `Papers.arxiv_2407_20200.exampleBMatrix`,
  `Papers.arxiv_2407_20200.exampleExpectedGram`,
  `Papers.arxiv_2407_20200.exampleExpectedTransvectant`
- `Papers.arxiv_2407_20200.example_thmcomputation_gram`
- `Papers.arxiv_2407_20200.example_thmcomputation_transvectant_one`
- `Papers.arxiv_2407_20200.example_thmcomputation_transvectant_two`
- `Papers.arxiv_2407_20200.erratum_counterexample_k_two`
- `Papers.arxiv_2407_20200.erratum_counterexample_thm1`

## Source correspondence

Corresponds to `output.tex`:
- Section 3.2 (Example 1, lines 202–208): `example_symTensorProd_gram`.
- Section 4 (Example 2, lines 327–349) and Theorem 1 / Corollary 1 (lines 238–247):
  `example_thmcomputation_gram`, `example_thmcomputation_transvectant_one`,
  `example_thmcomputation_transvectant_two`, `erratum_counterexample_k_two`,
  `erratum_counterexample_thm1`.

## Formalization Notes

See `README.md#formalization-notes`, `erratum_counterexample_k_two`, and
`erratum_counterexample_thm1`.
-/

public section

open MvPolynomial Matrix Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2407_20200

section ExamplesAndCounterexample

private lemma binIndex_add_eq' {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1)) (r₂ : Fin (d₂ + 1)) :
    (binIndex d₁ r₁).1 + (binIndex d₂ r₂).1 =
      (binIndex (d₁ + d₂) ⟨r₁.1 + r₂.1, by omega⟩).1 := by
  ext i
  fin_cases i
  · simp only [Finsupp.coe_add, Pi.add_apply, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      binIndex_apply_zero]
    omega
  · simp only [Finsupp.coe_add, Pi.add_apply, show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
      binIndex_apply_one]

/-- Matrix `A` of Example 2 (`output.tex:330`), the unscaled canonical Gram matrix of
`(x₁² + x₂²)³`. -/
@[expose] noncomputable def exampleAMatrix : Matrix (HomIndex 2 3) (HomIndex 2 3) ℝ :=
  canonicalGramUnscaled 2 3 ((X 0 ^ 2 + X 1 ^ 2) ^ 3)

/-- Definitional formula for `exampleAMatrix`. -/
theorem exampleAMatrix_def :
    exampleAMatrix = canonicalGramUnscaled 2 3 ((X 0 ^ 2 + X 1 ^ 2) ^ 3) := rfl

/-- Matrix `B` of Example 2 (`output.tex:330`), the unscaled canonical Gram matrix of
`2x₁² - 2x₁x₂ + 5x₂²`. -/
@[expose] noncomputable def exampleBMatrix : Matrix (HomIndex 2 1) (HomIndex 2 1) ℝ :=
  canonicalGramUnscaled 2 1 (2 * X 0 ^ 2 - 2 * X 0 * X 1 + 5 * X 1 ^ 2)

/-- Definitional formula for `exampleBMatrix`. -/
theorem exampleBMatrix_def :
    exampleBMatrix =
      canonicalGramUnscaled 2 1 (2 * X 0 ^ 2 - 2 * X 0 * X 1 + 5 * X 1 ^ 2) := rfl

/-- Expected `5 × 5` symmetric tensor product `A \tot B` from Example 2 (`output.tex:330`). -/
@[expose] noncomputable def exampleExpectedGram : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2, -1, 6 / 5, -3 / 5, 0;
     -1, 43 / 5, -12 / 5, 21 / 5, -3 / 5;
     6 / 5, -12 / 5, 63 / 5, -12 / 5, 3;
     -3 / 5, 21 / 5, -12 / 5, 11, -1;
     0, -3 / 5, 3, -1, 5]

/-- Definitional formula for `exampleExpectedGram`. -/
theorem exampleExpectedGram_def :
    exampleExpectedGram =
      !![2, -1, 6 / 5, -3 / 5, 0;
         -1, 43 / 5, -12 / 5, 21 / 5, -3 / 5;
         6 / 5, -12 / 5, 63 / 5, -12 / 5, 3;
         -3 / 5, 21 / 5, -12 / 5, 11, -1;
         0, -3 / 5, 3, -1, 5] := rfl

/-- Expected `3 × 3` matrix `𝒯_4(A \tot B)` from Example 2 (`output.tex:342`). -/
@[expose] noncomputable def exampleExpectedTransvectant : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-27 / 40, -4 / 40, -7 / 40;
     -4 / 40, -28 / 40, -4 / 40;
     -7 / 40, -4 / 40, -15 / 40]

/-- Definitional formula for `exampleExpectedTransvectant`. -/
theorem exampleExpectedTransvectant_def :
    exampleExpectedTransvectant =
      !![-27 / 40, -4 / 40, -7 / 40;
         -4 / 40, -28 / 40, -4 / 40;
         -7 / 40, -4 / 40, -15 / 40] := rfl

private lemma exampleAMatrix_apply (a b : Fin 4) :
    exampleAMatrix (binIndex 3 a) (binIndex 3 b) =
      (((X 0 ^ 2 + X 1 ^ 2) ^ 3 : MvPolynomial (Fin 2) ℝ).coeff
          (binIndex 6 ⟨a.1 + b.1, by omega⟩).1) *
        ((3).choose a.1 : ℝ) * ((3).choose b.1 : ℝ) /
        ((6).choose (a.1 + b.1) : ℝ) := by
  simp only [exampleAMatrix, canonicalGramUnscaled_apply, binIndex_add_eq', binIndex_multinomial]

private lemma exampleBMatrix_apply (a b : Fin 2) :
    exampleBMatrix (binIndex 1 a) (binIndex 1 b) =
      ((2 * X 0 ^ 2 - 2 * X 0 * X 1 + 5 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
          (binIndex 2 ⟨a.1 + b.1, by omega⟩).1) *
        ((1).choose a.1 : ℝ) * ((1).choose b.1 : ℝ) /
        ((2).choose (a.1 + b.1) : ℝ) := by
  simp only [exampleBMatrix, canonicalGramUnscaled_apply, binIndex_add_eq', binIndex_multinomial]

private lemma symTensorProd_three_one_apply
    (A : Matrix (HomIndex 2 3) (HomIndex 2 3) ℝ)
    (B : Matrix (HomIndex 2 1) (HomIndex 2 1) ℝ) (i j : Fin 5) :
    symTensorProd A B (binIndex 4 i) (binIndex 4 j) =
      ∑ a₁ : Fin 4, ∑ a₂ : Fin 2, ∑ b₁ : Fin 4, ∑ b₂ : Fin 2,
        if a₁.1 + a₂.1 = i.1 ∧ b₁.1 + b₂.1 = j.1 then
          A (binIndex 3 a₁) (binIndex 3 b₁) * B (binIndex 1 a₂) (binIndex 1 b₂)
        else 0 := by
  simp only [symTensorProd_apply]
  rw [← Fintype.sum_equiv (binIndexEquiv 3) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [← Fintype.sum_equiv (binIndexEquiv 3) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have h1 : (binIndex 3 a₁).1 + (binIndex 1 a₂).1 = (binIndex 4 i).1 ↔ a₁.1 + a₂.1 = i.1 := by
    rw [binIndex_add_eq']
    constructor
    · intro h
      have h' := DFunLike.congr_fun h 1
      simp only [binIndex_apply_one] at h'
      exact h'
    · intro h
      exact congrArg Subtype.val
        (congrArg (binIndex 4) (Fin.ext h : (⟨a₁.1 + a₂.1, by omega⟩ : Fin 5) = i))
  have h2 : (binIndex 3 b₁).1 + (binIndex 1 b₂).1 = (binIndex 4 j).1 ↔ b₁.1 + b₂.1 = j.1 := by
    rw [binIndex_add_eq']
    constructor
    · intro h
      have h' := DFunLike.congr_fun h 1
      simp only [binIndex_apply_one] at h'
      exact h'
    · intro h
      exact congrArg Subtype.val
        (congrArg (binIndex 4) (Fin.ext h : (⟨b₁.1 + b₂.1, by omega⟩ : Fin 5) = j))
  simp only [binIndexEquiv_apply, h1, h2]

private lemma binMonomial_eq (d : ℕ) (r : Fin (d + 1)) (c : ℝ) :
    monomial (binIndex d r).1 c = C c * X 0 ^ (d - r.1) * X 1 ^ r.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp [mul_assoc]

/-- **Example 1 (`output.tex:202-208`)**: explicit `4 × 4` symmetric tensor product `A \tot B`
for `A = [[1, 0, 1], [0, 2, 0], [1, 0, 3]]` (Gram matrix of `x⁴ + 4 x² y² + 3 y⁴`) and
`B = [[1, 0], [0, 0]]` (Gram matrix of `x²`), giving a Gram matrix of
`x⁶ + 4 x⁴ y² + 3 x² y⁴ = (x⁴ + 4 x² y² + 3 y⁴) * x²`. -/
theorem example_symTensorProd_gram :
    let A : Matrix (HomIndex 2 2) (HomIndex 2 2) ℝ :=
      Matrix.of fun α β ↦
        !![1, 0, 1; 0, 2, 0; 1, 0, 3] ((binIndexEquiv 2).symm α) ((binIndexEquiv 2).symm β)
    let B : Matrix (HomIndex 2 1) (HomIndex 2 1) ℝ :=
      Matrix.of fun α β ↦
        !![1, 0; 0, 0] ((binIndexEquiv 1).symm α) ((binIndexEquiv 1).symm β)
    let expected : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 1, 0; 0, 2, 0, 0; 1, 0, 3, 0; 0, 0, 0, 0]
    homGramPoly A = X 0 ^ 4 + 4 * X 0 ^ 2 * X 1 ^ 2 + 3 * X 1 ^ 4 ∧
    homGramPoly B = X 0 ^ 2 ∧
    (∀ i j : Fin 4, symTensorProd A B (binIndex 3 i) (binIndex 3 j) = expected i j) ∧
    homGramPoly (symTensorProd A B) =
      X 0 ^ 6 + 4 * X 0 ^ 4 * X 1 ^ 2 + 3 * X 0 ^ 2 * X 1 ^ 4 := by
  intro A B expected
  have hsymm2 (r : Fin 3) : (binIndexEquiv 2).symm (binIndex 2 r) = r :=
    (binIndexEquiv 2).symm_apply_apply r
  have hsymm1 (r : Fin 2) : (binIndexEquiv 1).symm (binIndex 1 r) = r :=
    (binIndexEquiv 1).symm_apply_apply r
  have hA : homGramPoly A = X 0 ^ 4 + 4 * X 0 ^ 2 * X 1 ^ 2 + 3 * X 1 ^ 4 := by
    rw [homGramPoly_def, ← Fintype.sum_equiv (binIndexEquiv 2) _ _ fun _ ↦ rfl]
    have hinner (r : Fin 3) :
        (∑ β : HomIndex 2 2,
            C (A (binIndexEquiv 2 r) β) * monomial ((binIndexEquiv 2 r).1 + β.1) 1) =
          ∑ s : Fin 3,
            C (A (binIndex 2 r) (binIndex 2 s)) *
              monomial ((binIndex 2 r).1 + (binIndex 2 s).1) 1 := by
      rw [← Fintype.sum_equiv (binIndexEquiv 2) _ _ fun _ ↦ rfl]
      rfl
    simp_rw [hinner, Fin.sum_univ_three]
    rw [Fin.sum_univ_three]
    simp [A, hsymm2, binIndex_add_eq', binMonomial_eq, map_ofNat]
    ring
  have hB : homGramPoly B = X 0 ^ 2 := by
    rw [homGramPoly_def, ← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
    have hinner (r : Fin 2) :
        (∑ β : HomIndex 2 1,
            C (B (binIndexEquiv 1 r) β) * monomial ((binIndexEquiv 1 r).1 + β.1) 1) =
          ∑ s : Fin 2,
            C (B (binIndex 1 r) (binIndex 1 s)) *
              monomial ((binIndex 1 r).1 + (binIndex 1 s).1) 1 := by
      rw [← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
      rfl
    simp_rw [hinner, Fin.sum_univ_two]
    rw [Fin.sum_univ_two]
    simp [B, hsymm1, binIndex_add_eq', binMonomial_eq]
  refine ⟨hA, hB, ?_, ?_⟩
  · intro i j
    simp only [symTensorProd_apply]
    rw [← Fintype.sum_equiv (binIndexEquiv 2) _ _ fun _ ↦ rfl]
    have hs₁ (a₁ : Fin 3) :
        (∑ α₂ : HomIndex 2 1, ∑ β₁ : HomIndex 2 2, ∑ β₂ : HomIndex 2 1,
            if (binIndexEquiv 2 a₁).1 + α₂.1 = (binIndex 3 i).1 ∧
                β₁.1 + β₂.1 = (binIndex 3 j).1 then
              A (binIndexEquiv 2 a₁) β₁ * B α₂ β₂
            else 0) =
          ∑ a₂ : Fin 2, ∑ b₁ : Fin 3, ∑ b₂ : Fin 2,
            if (binIndex 2 a₁).1 + (binIndex 1 a₂).1 = (binIndex 3 i).1 ∧
                (binIndex 2 b₁).1 + (binIndex 1 b₂).1 = (binIndex 3 j).1 then
              A (binIndex 2 a₁) (binIndex 2 b₁) * B (binIndex 1 a₂) (binIndex 1 b₂)
            else 0 := by
      rw [← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [← Fintype.sum_equiv (binIndexEquiv 2) _ _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [← Fintype.sum_equiv (binIndexEquiv 1) _ _ fun _ ↦ rfl]
      rfl
    simp_rw [hs₁]
    have hcond (a₁ b₁ : Fin 3) (a₂ b₂ : Fin 2) :
        ((binIndex 2 a₁).1 + (binIndex 1 a₂).1 = (binIndex 3 i).1 ∧
          (binIndex 2 b₁).1 + (binIndex 1 b₂).1 = (binIndex 3 j).1) ↔
          (a₁.1 + a₂.1 = i.1 ∧ b₁.1 + b₂.1 = j.1) := by
      rw [binIndex_add_eq', binIndex_add_eq']
      constructor
      · rintro ⟨ha, hb⟩
        have ha' := DFunLike.congr_fun ha 1
        have hb' := DFunLike.congr_fun hb 1
        simp only [binIndex_apply_one] at ha' hb'
        exact ⟨ha', hb'⟩
      · rintro ⟨ha, hb⟩
        exact ⟨congrArg Subtype.val
            (congrArg (binIndex 3) (Fin.ext ha : (⟨a₁.1 + a₂.1, by omega⟩ : Fin 4) = i)),
          congrArg Subtype.val
            (congrArg (binIndex 3) (Fin.ext hb : (⟨b₁.1 + b₂.1, by omega⟩ : Fin 4) = j))⟩
    simp_rw [hcond]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, A, B, expected, hsymm2, hsymm1]
  · rw [homGramPoly_symTensorProd, hA, hB]
    ring

/-- **Example 2 (`output.tex:330`)**: verification of the
explicit `5 × 5` entries of `A \tot B` in the unscaled monomial basis. -/
theorem example_thmcomputation_gram (i j : Fin 5) :
    symTensorProd exampleAMatrix exampleBMatrix (binIndex 4 i) (binIndex 4 j) =
      exampleExpectedGram i j := by
  have hA_poly :
      ((X 0 ^ 2 + X 1 ^ 2) ^ 3 : MvPolynomial (Fin 2) ℝ) =
        monomial (binIndex 6 0).1 1 + monomial (binIndex 6 2).1 3 +
          monomial (binIndex 6 4).1 3 + monomial (binIndex 6 6).1 1 := by
    simp [binMonomial_eq, map_ofNat]
    ring
  have hB_poly :
      (2 * X 0 ^ 2 - 2 * X 0 * X 1 + 5 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        monomial (binIndex 2 0).1 2 + monomial (binIndex 2 1).1 (-2) +
          monomial (binIndex 2 2).1 5 := by
    simp [binMonomial_eq, map_neg, map_ofNat]
    ring
  have hne6 : ∀ a b : Fin 7, a ≠ b → (binIndex 6 a).1 ≠ (binIndex 6 b).1 :=
    fun a b hab h ↦ hab ((binIndexEquiv 6).injective (Subtype.ext h))
  have hne2 : ∀ a b : Fin 3, a ≠ b → (binIndex 2 a).1 ≠ (binIndex 2 b).1 :=
    fun a b hab h ↦ hab ((binIndexEquiv 2).injective (Subtype.ext h))
  have hA_val (a b : Fin 4) :
      exampleAMatrix (binIndex 3 a) (binIndex 3 b) =
        (if a.1 + b.1 = 0 ∨ a.1 + b.1 = 6 then (1 : ℝ)
         else if a.1 + b.1 = 2 ∨ a.1 + b.1 = 4 then (3 : ℝ)
         else 0) * ((3).choose a.1 : ℝ) * ((3).choose b.1 : ℝ) /
          ((6).choose (a.1 + b.1) : ℝ) := by
    rw [exampleAMatrix_apply, hA_poly]
    fin_cases a <;> fin_cases b <;>
      simp [coeff_monomial, hne6]
  have hB_val (a b : Fin 2) :
      exampleBMatrix (binIndex 1 a) (binIndex 1 b) =
        (if a.1 + b.1 = 0 then (2 : ℝ)
         else if a.1 + b.1 = 1 then (-2 : ℝ)
         else (5 : ℝ)) * ((1).choose a.1 : ℝ) * ((1).choose b.1 : ℝ) /
          ((2).choose (a.1 + b.1) : ℝ) := by
    rw [exampleBMatrix_apply, hB_poly]
    fin_cases a <;> fin_cases b <;>
      simp [coeff_monomial, hne2]
  have hc62 : ((6).choose 2 : ℝ) = 15 := by norm_num [Nat.choose]
  have hc64 : ((6).choose 4 : ℝ) = 15 := by norm_num [Nat.choose]
  rw [symTensorProd_three_one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two,
      hA_val, hB_val, exampleExpectedGram, hc62, hc64] <;>
    norm_num

/-- **Example 2 (`output.tex:342`)**: verification that
`𝒯_4(A \tot B) = -\frac{1}{40} [[27, 4, 7], [4, 28, 4], [7, 4, 15]]`. -/
theorem example_thmcomputation_transvectant_one (i j : Fin 3) :
    matrixTransvectant 4 (symTensorProd exampleAMatrix exampleBMatrix)
      (binIndex 2 i) (binIndex 2 j) = exampleExpectedTransvectant i j := by
  simp only [matrixTransvectant_def, show 2 ≤ 4 by decide,
    ↓reduceDIte, Matrix.of_apply]
  have hi : (binIndexEquiv 2).symm (binIndex 2 i) = i := (binIndexEquiv 2).symm_apply_apply i
  have hj : (binIndexEquiv 2).symm (binIndex 2 j) = j := (binIndexEquiv 2).symm_apply_apply j
  simp only [hi, hj, example_thmcomputation_gram]
  fin_cases i <;> fin_cases j <;>
    simp [exampleExpectedGram, exampleExpectedTransvectant, transvectantDiag1_def,
      transvectantDiag2_def, transvectantDiag3_def] <;>
    norm_num

/-- **Example 2 (`output.tex:346`)**: verification that
`𝒯_4^2(A \tot B) = 0`. -/
theorem example_thmcomputation_transvectant_two :
    iterMatrixTransvectant 4 2 (symTensorProd exampleAMatrix exampleBMatrix) = 0 := by
  ext α β
  let i : Fin 1 := (binIndexEquiv 0).symm α
  let j : Fin 1 := (binIndexEquiv 0).symm β
  have hα : binIndex 0 i = α := (binIndexEquiv 0).apply_symm_apply α
  have hβ : binIndex 0 j = β := (binIndexEquiv 0).apply_symm_apply β
  rw [← hα, ← hβ, iterMatrixTransvectant_succ, iterMatrixTransvectant_succ,
    iterMatrixTransvectant_zero]
  simp only [castBinaryMatrix_def, cast_eq, Matrix.zero_apply]
  rw [matrixTransvectant_def]
  simp only [show 2 ≤ 2 by decide, ↓reduceDIte, Matrix.of_apply]
  have heq0 (r : Fin 1) : (binIndexEquiv 0).symm (binIndex 0 r) = r :=
    (binIndexEquiv 0).symm_apply_apply r
  simp only [heq0]
  have hi0 : i = 0 := Subsingleton.elim i 0
  have hj0 : j = 0 := Subsingleton.elim j 0
  rw [hi0, hj0]
  rw [example_thmcomputation_transvectant_one, example_thmcomputation_transvectant_one,
    example_thmcomputation_transvectant_one]
  simp [exampleExpectedTransvectant, transvectantDiag1_def, transvectantDiag2_def,
    transvectantDiag3_def]
  norm_num

/-- **Sharpness / Counterexample to the `⌈k/2⌉ + 1` count (`output.tex:238-246`)**: for `d = 4`
and `k = 2`, the polynomial `p = (X₀² + X₁²)² (X₀ - X₁)⁴` lies in
`H_{2, 0} ‖x‖⁸ ⊕ H_{2, 2} ‖x‖⁶ ⊕ H_{2, 4} ‖x‖⁴` and is a sum of squares, yet **every** positive
semidefinite Gram matrix `Q` of `p` has `𝒯_4^2(Q) ≠ 0` (requiring `k + 1 = 3` components rather
than `⌈k/2⌉ + 1 = 2`). -/
private noncomputable def counterexamplePoly : MvPolynomial (Fin 2) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2) ^ 2 * (X 0 - X 1) ^ 4

private lemma counterexamplePoly_mem_harmonic :
    counterexamplePoly ∈ (⨆ j ≤ 2, harmonicComponentSpace 2 4 j) := by
  let h₂ : MvPolynomial (Fin 2) ℝ := X 0 * X 1
  let h₄ : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 - C 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4
  have hh₂_harm : h₂ ∈ harmonicSubmodule (Fin 2) ℝ 2 := by
    rw [mem_harmonicSubmodule_iff]
    refine ⟨?_, ?_⟩
    · simpa only [h₂, one_add_one_eq_two] using
        (isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ (1 : Fin 2))
    · simp only [h₂, laplacian_apply, Fin.sum_univ_two, pderiv_mul, pderiv_X]
      norm_num
  have hh₄_harm : h₄ ∈ harmonicSubmodule (Fin 2) ℝ 4 := by
    rw [mem_harmonicSubmodule_iff]
    refine ⟨?_, ?_⟩
    · simp only [h₄]
      refine IsHomogeneous.add (IsHomogeneous.sub ?_ ?_) ?_
      · simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow 4
      · have hc : (C (6 : ℝ) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 :=
          isHomogeneous_C (Fin 2) 6
        have hx0 : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow 2
        have hx1 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 2
        simpa using (hc.mul hx0).mul hx1
      · simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 4
    · have hp6 : ∀ i : Fin 2, pderiv i (6 : MvPolynomial (Fin 2) ℝ) = 0 :=
        fun i ↦ by rw [← map_ofNat C 6, pderiv_C]
      have hp4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) ℝ) = 0 :=
        fun i ↦ by rw [← map_ofNat C 4, pderiv_C]
      have hp2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 :=
        fun i ↦ by rw [← map_ofNat C 2, pderiv_C]
      simp [h₄, laplacian_apply, Fin.sum_univ_two, pderiv_X, hp6, hp4, hp2, map_ofNat]
      ring
  have hp_decomp :
      counterexamplePoly = ((3 / 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ)) * normSq (Fin 2) ℝ ^ 4 +
        (((-4 : ℝ) • h₂) * normSq (Fin 2) ℝ ^ 3 +
          ((-1 / 2 : ℝ) • h₄) * normSq (Fin 2) ℝ ^ 2) := by
    have hc32 : (C (3 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 1 + C (1 / 2 : ℝ) := by
      have h : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h, map_add, map_one]
    have hc12 : (C (-1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) = -C (1 / 2 : ℝ) := by
      have h : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
      rw [h, map_neg]
    have hcm4 : (C (-4 : ℝ) : MvPolynomial (Fin 2) ℝ) = -4 := by
      have h : (-4 : ℝ) = -(4 : ℝ) := by norm_num
      rw [h, map_neg, map_ofNat]
    have hc_half : (2 : MvPolynomial (Fin 2) ℝ) * C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    simp only [counterexamplePoly, h₂, h₄, normSq_def, Fin.sum_univ_two, Algebra.smul_def,
      algebraMap_eq, hc32, hc12, hcm4, map_ofNat]
    linear_combination
      -(4 * X 0 ^ 2 * X 1 ^ 6 + 8 * X 0 ^ 4 * X 1 ^ 4 + 4 * X 0 ^ 6 * X 1 ^ 2) * hc_half
  have h0_mem : ((3 / 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ)) * normSq (Fin 2) ℝ ^ 4 ∈
      harmonicComponentSpace 2 4 0 := by
    refine ⟨(3 / 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ), ?_, ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      rw [mem_harmonicSubmodule_iff]
      exact ⟨isHomogeneous_one (Fin 2) ℝ, by simp [laplacian_apply]⟩
    · simp [LinearMap.mulLeft_apply, mul_comm]
  have h1_mem : ((-4 : ℝ) • h₂) * normSq (Fin 2) ℝ ^ 3 ∈
      harmonicComponentSpace 2 4 1 := by
    refine ⟨(-4 : ℝ) • h₂, Submodule.smul_mem _ _ hh₂_harm, ?_⟩
    simp [LinearMap.mulLeft_apply, mul_comm]
  have h2_mem : ((-1 / 2 : ℝ) • h₄) * normSq (Fin 2) ℝ ^ 2 ∈
      harmonicComponentSpace 2 4 2 := by
    refine ⟨(-1 / 2 : ℝ) • h₄, Submodule.smul_mem _ _ hh₄_harm, ?_⟩
    simp [LinearMap.mulLeft_apply, mul_comm]
  rw [hp_decomp]
  exact Submodule.add_mem _
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide : 0 ≤ 2) h0_mem))
    (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide : 1 ≤ 2) h1_mem))
      (Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (by decide : 2 ≤ 2) h2_mem)))

private lemma counterexamplePoly_isSumSq : IsSumSq counterexamplePoly := by
  have hp_sos : counterexamplePoly = ((X 0 ^ 2 + X 1 ^ 2) * (X 0 - X 1) ^ 2) ^ 2 := by
    simp only [counterexamplePoly]
    ring
  rw [hp_sos, sq]
  exact IsSumSq.mul_self _

private def counterexampleW : Fin 5 → ℝ := ![2, 1, 0, -1, -2]

private noncomputable def counterexampleZ (s : ℝ) : Fin 5 → ℝ :=
  ![((1 + s) ^ 4 - 1) / s,
    ((1 + s) ^ 3 * (1 - s) - 1) / s,
    ((1 + s) ^ 2 * (1 - s) ^ 2 - 1) / s,
    ((1 + s) * (1 - s) ^ 3 - 1) / s,
    ((1 - s) ^ 4 - 1) / s]

private noncomputable def counterexampleZ' (s : ℝ) : Fin 5 → ℝ :=
  ![4 + 6 * s + 4 * s ^ 2 + s ^ 3,
    2 - 2 * s ^ 2 - s ^ 3,
    -2 * s + s ^ 3,
    -2 + 2 * s ^ 2 - s ^ 3,
    -4 + 6 * s - 4 * s ^ 2 + s ^ 3]

private lemma counterexampleZ_eq_Z' {s : ℝ} (hs : s ≠ 0) :
    counterexampleZ s = counterexampleZ' s := by
  ext a
  dsimp only [counterexampleZ, counterexampleZ']
  fin_cases a <;> simp <;> field_simp [hs] <;> ring

private lemma counterexampleZ_fac {s : ℝ} (hs : s ≠ 0) (a : Fin 5) :
    (1 + s) ^ (4 - a.1) * (1 - s) ^ a.1 = 1 + s * counterexampleZ s a := by
  dsimp only [counterexampleZ]
  fin_cases a <;> simp <;> field_simp [hs] <;> ring

private lemma counterexampleZ'_tendsto (a : Fin 5) :
    Tendsto (fun k : ℕ ↦ counterexampleZ' (1 / ((k : ℝ) + 1)) a)
      atTop (𝓝 (2 * counterexampleW a)) := by
  have hs0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs2 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa using hs0.pow 2
  have hs3 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 3) atTop (𝓝 0) := by
    simpa using hs0.pow 3
  dsimp only [counterexampleZ', counterexampleW]
  fin_cases a
  · simp only [one_div, inv_pow, neg_mul, Fin.zero_eta, Fin.isValue, cons_val_zero]
    convert ((tendsto_const_nhds (x := (4 : ℝ))).add (hs0.const_mul 6)).add
      ((hs2.const_mul 4).add hs3) using 1
    · ext k; field_simp; ring
    · congr 1; norm_num
  · simp only [one_div, inv_pow, neg_mul, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero,
      mul_one]
    convert ((tendsto_const_nhds (x := (2 : ℝ))).sub (hs2.const_mul 2)).sub hs3 using 1
    · ext k; field_simp
    · congr 1; norm_num
  · simp only [one_div, inv_pow, neg_mul, Fin.reduceFinMk, cons_val, mul_zero]
    convert (hs0.const_mul (-2)).add hs3 using 1
    · ext k; field_simp
    · congr 1; norm_num
  · simp only [one_div, inv_pow, neg_mul, Fin.reduceFinMk, cons_val, mul_neg, mul_one]
    convert ((tendsto_const_nhds (x := (-2 : ℝ))).add (hs2.const_mul 2)).sub hs3 using 1
    · ext k; field_simp
    · congr 1; norm_num
  · simp only [one_div, inv_pow, neg_mul, Fin.reduceFinMk, cons_val, mul_neg]
    convert (((tendsto_const_nhds (x := (-4 : ℝ))).add (hs0.const_mul 6)).sub
      (hs2.const_mul 4)).add hs3 using 1
    · ext k; field_simp
    · congr 1; norm_num

private lemma counterexample_tendsto_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma counterexample_psd_null_row
    {Q : Matrix (HomIndex 2 4) (HomIndex 2 4) ℝ} (hQ_psd : Q.PosSemidef)
    (hQ_symm : ∀ a b : Fin 5, Q (binIndex 4 a) (binIndex 4 b) = Q (binIndex 4 b) (binIndex 4 a))
    {v : Fin 5 → ℝ}
    (hv : (∑ a : Fin 5, ∑ b : Fin 5, v a * Q (binIndex 4 a) (binIndex 4 b) * v b) = 0)
    (a₀ : Fin 5) :
    (∑ b : Fin 5, Q (binIndex 4 a₀) (binIndex 4 b) * v b) = 0 := by
  have hquad (w : Fin 5 → ℝ) :
      0 ≤ ∑ a : Fin 5, ∑ b : Fin 5, w a * Q (binIndex 4 a) (binIndex 4 b) * w b := by
    have hsum_apply (s : Finset (Fin 5)) (x : HomIndex 2 4) :
        (∑ a ∈ s, Finsupp.single (binIndex 4 a) (w a)) x =
          ∑ a ∈ s, (Finsupp.single (binIndex 4 a) (w a)) x := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [ha]
    let u : HomIndex 2 4 →₀ ℝ := ∑ a : Fin 5, Finsupp.single (binIndex 4 a) (w a)
    have hu_apply (a : Fin 5) : u (binIndex 4 a) = w a := by
      dsimp only [u]
      rw [hsum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : binIndex 4 b ≠ binIndex 4 a :=
          fun h ↦ hba ((binIndexEquiv 4).injective h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    have h := hQ_psd.2 u
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
    simp only [star_trivial] at h
    rw [← Fintype.sum_equiv (binIndexEquiv 4) _ _ fun _ ↦ rfl] at h
    have h'' : 0 ≤ ∑ x : Fin 5, ∑ y : Fin 5,
        u (binIndex 4 x) * Q (binIndex 4 x) (binIndex 4 y) * u (binIndex 4 y) := by
      refine le_trans h (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [← Fintype.sum_equiv (binIndexEquiv 4) _ _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [binIndexEquiv_apply, mul_assoc]
    simpa only [hu_apply] using h''
  by_contra hne
  let row : ℝ := ∑ b : Fin 5, Q (binIndex 4 a₀) (binIndex 4 b) * v b
  let diag : ℝ := Q (binIndex 4 a₀) (binIndex 4 a₀)
  let t : ℝ := -(diag + 1) / (2 * row)
  have hq := hquad (fun a ↦ (if a = a₀ then (1 : ℝ) else 0) + t * v a)
  have hexp :
      (∑ a : Fin 5, ∑ b : Fin 5,
          ((if a = a₀ then (1 : ℝ) else 0) + t * v a) *
            Q (binIndex 4 a) (binIndex 4 b) *
            ((if b = a₀ then (1 : ℝ) else 0) + t * v b)) =
        diag + 2 * t * row +
          t ^ 2 * (∑ a : Fin 5, ∑ b : Fin 5, v a * Q (binIndex 4 a) (binIndex 4 b) * v b) := by
    simp only [diag, row, Fin.sum_univ_five]
    have hs01 := hQ_symm 0 1; have hs02 := hQ_symm 0 2; have hs03 := hQ_symm 0 3
    have hs04 := hQ_symm 0 4; have hs12 := hQ_symm 1 2; have hs13 := hQ_symm 1 3
    have hs14 := hQ_symm 1 4; have hs23 := hQ_symm 2 3; have hs24 := hQ_symm 2 4
    have hs34 := hQ_symm 3 4
    fin_cases a₀ <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        zero_ne_one, one_ne_zero, ↓reduceIte, zero_add] <;>
      rw [hs01, hs02, hs03, hs04, hs12, hs13, hs14, hs23, hs24, hs34] <;> ring
  rw [hexp, hv, mul_zero, add_zero] at hq
  have hrow_ne : row ≠ 0 := hne
  have ht_mul : 2 * t * row = -(diag + 1) := by
    dsimp [t]
    field_simp [hrow_ne]
  linarith

private lemma counterexample_no_transvectant_two_zero
    (Q : Matrix (HomIndex 2 4) (HomIndex 2 4) ℝ)
    (hQ_psd : Q.PosSemidef) (hQ_gram : homGramPoly Q = counterexamplePoly) :
    iterMatrixTransvectant 4 2 Q ≠ 0 := by
  intro hT2_zero
  have hQ_symm : ∀ a b : Fin 5,
      Q (binIndex 4 a) (binIndex 4 b) = Q (binIndex 4 b) (binIndex 4 a) := by
    intro a b
    have := congrFun (congrFun hQ_psd.isHermitian (binIndex 4 b)) (binIndex 4 a)
    simpa only [conjTranspose_apply, star_trivial] using this
  have hp_exp :
      counterexamplePoly = monomial (binIndex 8 0).1 1 + monomial (binIndex 8 1).1 (-4) +
        monomial (binIndex 8 2).1 8 + monomial (binIndex 8 3).1 (-12) +
        monomial (binIndex 8 4).1 14 + monomial (binIndex 8 5).1 (-12) +
        monomial (binIndex 8 6).1 8 + monomial (binIndex 8 7).1 (-4) +
        monomial (binIndex 8 8).1 1 := by
    simp [counterexamplePoly, binMonomial_eq, map_neg, map_ofNat]
    ring
  have hne8 : ∀ a b : Fin 9, a ≠ b → (binIndex 8 a).1 ≠ (binIndex 8 b).1 :=
    fun a b hab h ↦ hab ((binIndexEquiv 8).injective (Subtype.ext h))
  have hgram_coeff (r : Fin 9) :
      (homGramPoly Q).coeff (binIndex 8 r).1 =
        ∑ a : Fin 5, ∑ b : Fin 5,
          if a.1 + b.1 = r.1 then Q (binIndex 4 a) (binIndex 4 b) else 0 := by
    simp only [homGramPoly_def, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [← Fintype.sum_equiv (binIndexEquiv 4) _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fintype.sum_equiv (binIndexEquiv 4) _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hidx : (binIndex 4 a).1 + (binIndex 4 b).1 = (binIndex 8 r).1 ↔ a.1 + b.1 = r.1 := by
      rw [binIndex_add_eq']
      constructor
      · intro h
        have h' := DFunLike.congr_fun h 1
        simp only [binIndex_apply_one] at h'
        exact h'
      · intro h
        exact congrArg Subtype.val
          (congrArg (binIndex 8) (Fin.ext h : (⟨a.1 + b.1, by omega⟩ : Fin 9) = r))
    simp only [binIndexEquiv_apply, hidx]
  have hcoeff (r : Fin 9) :
      (∑ a : Fin 5, ∑ b : Fin 5,
        if a.1 + b.1 = r.1 then Q (binIndex 4 a) (binIndex 4 b) else 0) =
      counterexamplePoly.coeff (binIndex 8 r).1 := by
    rw [← hgram_coeff r, hQ_gram]
  have hQ00 : Q (binIndex 4 0) (binIndex 4 0) = 1 := by
    have h0 := hcoeff 0; rw [hp_exp] at h0
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h0; linarith
  have hQ01 : Q (binIndex 4 0) (binIndex 4 1) = -2 := by
    have h1 := hcoeff 1; rw [hp_exp] at h1
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h1
    have hs := hQ_symm 0 1; linarith
  have hQ02_11 : 2 * Q (binIndex 4 0) (binIndex 4 2) + Q (binIndex 4 1) (binIndex 4 1) = 8 := by
    have h2 := hcoeff 2; rw [hp_exp] at h2
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h2
    have hs := hQ_symm 0 2; linarith
  have hQ03_12 : Q (binIndex 4 0) (binIndex 4 3) + Q (binIndex 4 1) (binIndex 4 2) = -6 := by
    have h3 := hcoeff 3; rw [hp_exp] at h3
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h3
    have hs03 := hQ_symm 0 3; have hs12 := hQ_symm 1 2; linarith
  have hQ04_13_22 :
      2 * Q (binIndex 4 0) (binIndex 4 4) + 2 * Q (binIndex 4 1) (binIndex 4 3) +
        Q (binIndex 4 2) (binIndex 4 2) = 14 := by
    have h4 := hcoeff 4; rw [hp_exp] at h4
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h4
    have hs04 := hQ_symm 0 4; have hs13 := hQ_symm 1 3; linarith
  have hQ14_23 : Q (binIndex 4 1) (binIndex 4 4) + Q (binIndex 4 2) (binIndex 4 3) = -6 := by
    have h5 := hcoeff 5; rw [hp_exp] at h5
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h5
    have hs14 := hQ_symm 1 4; have hs23 := hQ_symm 2 3; linarith
  have hQ24_33 : 2 * Q (binIndex 4 2) (binIndex 4 4) + Q (binIndex 4 3) (binIndex 4 3) = 8 := by
    have h6 := hcoeff 6; rw [hp_exp] at h6
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h6
    have hs := hQ_symm 2 4; linarith
  have hQ34 : Q (binIndex 4 3) (binIndex 4 4) = -2 := by
    have h7 := hcoeff 7; rw [hp_exp] at h7
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h7
    have hs := hQ_symm 3 4; linarith
  have hQ44 : Q (binIndex 4 4) (binIndex 4 4) = 1 := by
    have h8 := hcoeff 8; rw [hp_exp] at h8
    simp [Fin.sum_univ_five, coeff_monomial, hne8] at h8; linarith
  have hT2_entry :
      iterMatrixTransvectant 4 2 Q (binIndex 0 0) (binIndex 0 0) = 0 := by
    rw [hT2_zero, Matrix.zero_apply]
  rw [iterMatrixTransvectant_succ, iterMatrixTransvectant_succ] at hT2_entry
  simp only [iterMatrixTransvectant_zero, castBinaryMatrix_def, cast_eq,
    matrixTransvectant_def, show 2 ≤ 4 by decide,
    show 2 ≤ 2 by decide, ↓reduceDIte, Matrix.of_apply] at hT2_entry
  have heq0 (r : Fin 1) : (binIndexEquiv 0).symm (binIndex 0 r) = r :=
    (binIndexEquiv 0).symm_apply_apply r
  have heq2 (r : Fin 3) : (binIndexEquiv 2).symm (binIndex 2 r) = r :=
    (binIndexEquiv 2).symm_apply_apply r
  simp only [heq0, heq2, transvectantDiag1_def, transvectantDiag2_def,
    transvectantDiag3_def] at hT2_entry
  norm_num at hT2_entry
  have hlin_T2 :
      12 * Q (binIndex 4 0) (binIndex 4 4) - 3 * Q (binIndex 4 1) (binIndex 4 3) +
        Q (binIndex 4 2) (binIndex 4 2) = 0 := by
    have hs13 := hQ_symm 1 3; have hs04 := hQ_symm 0 4; have hs24 := hQ_symm 2 4; linarith
  have hv₁_zero :
      (∑ a : Fin 5, ∑ b : Fin 5,
        (1 : ℝ) * Q (binIndex 4 a) (binIndex 4 b) * (1 : ℝ)) = 0 := by
    simp only [Fin.sum_univ_five, one_mul, mul_one]
    have hs01 := hQ_symm 0 1; have hs02 := hQ_symm 0 2; have hs03 := hQ_symm 0 3
    have hs04 := hQ_symm 0 4; have hs12 := hQ_symm 1 2; have hs13 := hQ_symm 1 3
    have hs14 := hQ_symm 1 4; have hs23 := hQ_symm 2 3; have hs24 := hQ_symm 2 4
    have hs34 := hQ_symm 3 4
    linarith
  have hn1_0 := counterexample_psd_null_row hQ_psd hQ_symm hv₁_zero 0
  have hn1_1 := counterexample_psd_null_row hQ_psd hQ_symm hv₁_zero 1
  have hn1_2 := counterexample_psd_null_row hQ_psd hQ_symm hv₁_zero 2
  have hn1_3 := counterexample_psd_null_row hQ_psd hQ_symm hv₁_zero 3
  have hn1_4 := counterexample_psd_null_row hQ_psd hQ_symm hv₁_zero 4
  simp only [Fin.sum_univ_five, mul_one] at hn1_0 hn1_1 hn1_2 hn1_3 hn1_4
  have hw_lim :
      Tendsto (fun k : ℕ ↦
        let s : ℝ := 1 / ((k : ℝ) + 1)
        ∑ a : Fin 5, ∑ b : Fin 5,
          counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ s b)
      atTop (𝓝 (∑ a : Fin 5, ∑ b : Fin 5,
        (2 * counterexampleW a) * Q (binIndex 4 a) (binIndex 4 b) * (2 * counterexampleW b))) := by
    have h_ev :
        ∀ᶠ k : ℕ in atTop,
          (let s : ℝ := 1 / ((k : ℝ) + 1)
           ∑ a : Fin 5, ∑ b : Fin 5,
             counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ s b) =
          (let s : ℝ := 1 / ((k : ℝ) + 1)
           ∑ a : Fin 5, ∑ b : Fin 5,
             counterexampleZ' s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ' s b) := by
      refine Eventually.of_forall fun k ↦ ?_
      have hs : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only
      rw [counterexampleZ_eq_Z' hs]
    rw [tendsto_congr' h_ev]
    refine counterexample_tendsto_sum Finset.univ
      (fun a k ↦ ∑ b : Fin 5,
        counterexampleZ' (1 / ((k : ℝ) + 1)) a * Q (binIndex 4 a) (binIndex 4 b) *
          counterexampleZ' (1 / ((k : ℝ) + 1)) b)
      (fun a ↦ ∑ b : Fin 5,
        (2 * counterexampleW a) * Q (binIndex 4 a) (binIndex 4 b) * (2 * counterexampleW b))
      fun a _ ↦ counterexample_tendsto_sum Finset.univ
        (fun b k ↦ counterexampleZ' (1 / ((k : ℝ) + 1)) a * Q (binIndex 4 a) (binIndex 4 b) *
          counterexampleZ' (1 / ((k : ℝ) + 1)) b)
        (fun b ↦
          (2 * counterexampleW a) * Q (binIndex 4 a) (binIndex 4 b) * (2 * counterexampleW b))
        fun b _ ↦ ((counterexampleZ'_tendsto a).mul tendsto_const_nhds).mul
          (counterexampleZ'_tendsto b)
  have hw_lim_zero :
      Tendsto (fun k : ℕ ↦
        let s : ℝ := 1 / ((k : ℝ) + 1)
        ∑ a : Fin 5, ∑ b : Fin 5,
          counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ s b)
      atTop (𝓝 0) := by
    have h_id (k : ℕ) :
        (let s : ℝ := 1 / ((k : ℝ) + 1)
         ∑ a : Fin 5, ∑ b : Fin 5,
           counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ s b) =
        16 * (1 / ((k : ℝ) + 1)) ^ 2 * (2 + 2 * (1 / ((k : ℝ) + 1)) ^ 2) ^ 2 := by
      set s : ℝ := 1 / ((k : ℝ) + 1)
      have hs : s ≠ 0 := by positivity
      have hev_p := congrArg (eval ![1 + s, 1 - s]) hQ_gram
      rw [eval_homGramPoly] at hev_p
      simp only [dotProduct, mulVec, ← Fintype.sum_equiv (binIndexEquiv 4) _ _ fun _ ↦ rfl,
        monomialLift_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        binIndexEquiv_apply, binIndex_apply_zero, binIndex_apply_one,
        counterexamplePoly, map_mul, map_add, map_sub, map_pow, eval_X] at hev_p
      have hcol_zero (b : Fin 5) :
          (∑ a : Fin 5, Q (binIndex 4 a) (binIndex 4 b)) = 0 := by
        simp only [Fin.sum_univ_five]
        have hs01 := hQ_symm 0 1; have hs02 := hQ_symm 0 2; have hs03 := hQ_symm 0 3
        have hs04 := hQ_symm 0 4; have hs12 := hQ_symm 1 2; have hs13 := hQ_symm 1 3
        have hs14 := hQ_symm 1 4; have hs23 := hQ_symm 2 3; have hs24 := hQ_symm 2 4
        have hs34 := hQ_symm 3 4
        fin_cases b <;> simp <;> linarith
      have hrow_zero (a : Fin 5) :
          (∑ b : Fin 5, Q (binIndex 4 a) (binIndex 4 b)) = 0 := by
        simp only [Fin.sum_univ_five]
        fin_cases a <;> simp <;> linarith
      have h1_left :
          (∑ a : Fin 5, ∑ b : Fin 5,
            ((1 + s) ^ (4 - a.1) * (1 - s) ^ a.1) *
              (Q (binIndex 4 a) (binIndex 4 b) *
                ((1 + s) ^ (4 - b.1) * (1 - s) ^ b.1))) =
          s ^ 2 * (∑ a : Fin 5, ∑ b : Fin 5,
            counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleZ s b) := by
        simp_rw [counterexampleZ_fac hs]
        have hterm (a b : Fin 5) :
            (1 + s * counterexampleZ s a) *
              (Q (binIndex 4 a) (binIndex 4 b) * (1 + s * counterexampleZ s b)) =
              Q (binIndex 4 a) (binIndex 4 b) +
              s * (counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b)) +
              s * (counterexampleZ s b * Q (binIndex 4 a) (binIndex 4 b)) +
              s ^ 2 * (counterexampleZ s a * Q (binIndex 4 a) (binIndex 4 b) *
                counterexampleZ s b) := by
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs_all : (∑ a : Fin 5, ∑ b : Fin 5, Q (binIndex 4 a) (binIndex 4 b)) = 0 := by
          simpa only [one_mul, mul_one] using hv₁_zero
        have hs_row :
            (∑ a : Fin 5,
              counterexampleZ s a * ∑ b : Fin 5, Q (binIndex 4 a) (binIndex 4 b)) = 0 := by
          simp_rw [hrow_zero, mul_zero, Finset.sum_const_zero]
        have hs_col :
            (∑ a : Fin 5, ∑ b : Fin 5,
              counterexampleZ s b * Q (binIndex 4 a) (binIndex 4 b)) = 0 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hcol_zero, mul_zero, Finset.sum_const_zero]
        simp_rw [← Finset.mul_sum]
        rw [hs_all, hs_row, hs_col]
        ring
      have h1_right :
          ((1 + s) ^ 2 + (1 - s) ^ 2) ^ 2 * (1 + s - (1 - s)) ^ 4 =
            s ^ 2 * (16 * s ^ 2 * (2 + 2 * s ^ 2) ^ 2) := by
        ring
      simp_rw [Finset.mul_sum] at hev_p
      rw [hev_p, h1_right] at h1_left
      exact (mul_left_cancel₀ (pow_ne_zero 2 hs) h1_left).symm
    simp_rw [h_id]
    have hs0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.mul (hs0.pow 2)).mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hs0.pow 2))).pow 2)
  have hw_zero :
      (∑ a : Fin 5, ∑ b : Fin 5,
        counterexampleW a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleW b) = 0 := by
    have h4 := tendsto_nhds_unique hw_lim hw_lim_zero
    have h4' :
        (∑ a : Fin 5, ∑ b : Fin 5,
            (2 * counterexampleW a) * Q (binIndex 4 a) (binIndex 4 b) *
              (2 * counterexampleW b)) =
          4 * (∑ a : Fin 5, ∑ b : Fin 5,
            counterexampleW a * Q (binIndex 4 a) (binIndex 4 b) * counterexampleW b) := by
      simp only [Fin.sum_univ_five]
      ring
    rw [h4'] at h4
    linarith
  have hnw_0 := counterexample_psd_null_row hQ_psd hQ_symm hw_zero 0
  have hnw_1 := counterexample_psd_null_row hQ_psd hQ_symm hw_zero 1
  have hnw_3 := counterexample_psd_null_row hQ_psd hQ_symm hw_zero 3
  have hnw_4 := counterexample_psd_null_row hQ_psd hQ_symm hw_zero 4
  dsimp only [counterexampleW] at hnw_0 hnw_1 hnw_3 hnw_4
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hnw_0 hnw_1 hnw_3 hnw_4
  norm_num at hnw_0 hnw_1 hnw_3 hnw_4
  have hs01 := hQ_symm 0 1; have hs02 := hQ_symm 0 2; have hs03 := hQ_symm 0 3
  have hs04 := hQ_symm 0 4; have hs12 := hQ_symm 1 2; have hs13 := hQ_symm 1 3
  have hs14 := hQ_symm 1 4; have hs23 := hQ_symm 2 3; have hs24 := hQ_symm 2 4
  have hs34 := hQ_symm 3 4
  linarith

/-- **Sharpness / Counterexample to the `⌈k/2⌉ + 1` count (`output.tex:238-246`)**: for `d = 4`
and `k = 2`, the polynomial `p = (X₀² + X₁²)² (X₀ - X₁)⁴` lies in
`H_{2, 0} ‖x‖⁸ ⊕ H_{2, 2} ‖x‖⁶ ⊕ H_{2, 4} ‖x‖⁴` and is a sum of squares, yet **every** positive
semidefinite Gram matrix `Q` of `p` has `𝒯_4^2(Q) ≠ 0` (requiring `k + 1 = 3` components rather
than `⌈k/2⌉ + 1 = 2`). -/
theorem erratum_counterexample_k_two :
    let p : MvPolynomial (Fin 2) ℝ :=
      (X 0 ^ 2 + X 1 ^ 2) ^ 2 * (X 0 - X 1) ^ 4
    p ∈ (⨆ j ≤ 2, harmonicComponentSpace 2 4 j) ∧
    IsSumSq p ∧
    ∀ Q : Matrix (HomIndex 2 4) (HomIndex 2 4) ℝ,
      Q.PosSemidef → homGramPoly Q = p → iterMatrixTransvectant 4 2 Q ≠ 0 :=
  ⟨counterexamplePoly_mem_harmonic, counterexamplePoly_isSumSq,
   counterexample_no_transvectant_two_zero⟩

/-- **Sharpness / Counterexample to the `⌈d₂/2⌉ + 1` count in Theorem 1
(`output.tex:238-241`)**: for `d₁ = 2`, `d₂ = 2`, `q₁ = (X₀² + X₁²)²`, and
`q₂ = (X₀ - X₁)⁴`, `q₁` is a sum of fourth powers of real linear forms, `q₂ ∈ F(2, 4)`, and
`q₁ * q₂` is a sum of squares, yet **every** positive semidefinite Gram matrix `Q` of `q₁ * q₂`
has `𝒯_4^2(Q) ≠ 0` (requiring `d₂ + 1 = 3` components rather than `⌈d₂/2⌉ + 1 = 2`). -/
theorem erratum_counterexample_thm1 :
    let q₁ : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
    let q₂ : MvPolynomial (Fin 2) ℝ := (X 0 - X 1) ^ 4
    IsSumEvenPowers 2 2 q₁ ∧
    q₂.IsHomogeneous (2 * 2) ∧
    IsSumSq (q₁ * q₂) ∧
    ∀ Q : Matrix (HomIndex 2 (2 + 2)) (HomIndex 2 (2 + 2)) ℝ,
      Q.PosSemidef → homGramPoly Q = q₁ * q₂ → iterMatrixTransvectant (2 + 2) 2 Q ≠ 0 := by
  refine ⟨?_, ?_, counterexamplePoly_isSumSq, counterexample_no_transvectant_two_zero⟩
  · have hnorm : ((X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ^ 2) = normSq (Fin 2) ℝ ^ 2 := by
      simp [normSq_def, Fin.sum_univ_two]
    rw [hnorm]
    exact normSq_pow_isSumEvenPowers 2
  · have hlin : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      (isHomogeneous_X ℝ (0 : Fin 2)).sub (isHomogeneous_X ℝ (1 : Fin 2))
    simpa [show 2 * 2 = 4 * 1 from rfl] using hlin.pow 4

end ExamplesAndCounterexample

end Papers.arxiv_2407_20200
