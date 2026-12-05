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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2407_20200.Preliminaries

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Canonical Gram Matrices and Symmetric Tensor Products of Matrices

This module formalizes Section 3 of Mitchell Tong Harris, *The structure of Gram matrices of sum
of squares polynomials with restricted harmonic support* (`arXiv:2407.20200`):

1. **Canonical Gram matrices (`G[p]`)**: `canonicalGramUnscaled n d p` and
   `canonicalGramScaled n d p`, their linearity, symmetry, congruence relation via `scaleDiag`,
   validity `homGramPoly (canonicalGramUnscaled n d p) = p` for `p ∈ F(n, 2d)`, equivariance on
   powers of linear forms, rank-one factorization on `(cᵀ x)^{2d}` (Proposition 1), and positive
   semidefiniteness for sums of even powers of linear forms.
2. **Symmetric tensor product of matrices (`A \tot B`)**: `symTensorProd A B`, its polynomial
   multiplication property `homGramPoly (A \tot B) = homGramPoly A * homGramPoly B`
   (Proposition 3), commutativity and bilinearity (Proposition 4), and preservation of positive
   semidefiniteness via `A \tot B = P (A ⊗ₖ B) Pᵀ` (Lemma 1).

## Main declarations

- `Papers.arxiv_2407_20200.canonicalGramUnscaled`,
  `Papers.arxiv_2407_20200.canonicalGramScaled`,
  `Papers.arxiv_2407_20200.canonicalGramUnscaled_eq_scaleDiag_mul`,
  `Papers.arxiv_2407_20200.homGramPoly_canonicalGramUnscaled`
- `Papers.arxiv_2407_20200.canonicalGramScaled_linearForm_pow`,
  `Papers.arxiv_2407_20200.canonicalGramUnscaled_linearForm_pow`,
  `Papers.arxiv_2407_20200.IsSumEvenPowers`,
  `Papers.arxiv_2407_20200.posSemidef_canonicalGramUnscaled_of_isSumEvenPowers`,
  `Papers.arxiv_2407_20200.posSemidef_canonicalGramScaled_of_isSumEvenPowers`
- `Papers.arxiv_2407_20200.symTensorProd`,
  `Papers.arxiv_2407_20200.homGramPoly_symTensorProd`,
  `Papers.arxiv_2407_20200.eval_homGramPoly_symTensorProd`,
  `Papers.arxiv_2407_20200.symTensorProd_comm`,
  `Papers.arxiv_2407_20200.symTensorProd_add_right`,
  `Papers.arxiv_2407_20200.symTensorProd_add_left`,
  `Papers.arxiv_2407_20200.posSemidef_symTensorProd`

## Source correspondence

Corresponds to `output.tex`, Section :
- Section 3.1 (Canonical Gram matrix `G[p]`, ):
  `canonicalGramUnscaled`, `canonicalGramScaled`, `homGramPoly_canonicalGramUnscaled`,
  `canonicalGramScaled_linearForm_pow`, `canonicalGramUnscaled_linearForm_pow`,
  `posSemidef_canonicalGramUnscaled_of_isSumEvenPowers`.
- Section 3.2 (Symmetric tensor product `A \tot B`, ,
  , ):
  `symTensorProd`, `homGramPoly_symTensorProd`, `eval_homGramPoly_symTensorProd`,
  `symTensorProd_comm`, `symTensorProd_add_right`, `posSemidef_symTensorProd`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial Matrix
open scoped BigOperators Kronecker

namespace Papers.arxiv_2407_20200

/-! ### 1. Canonical Gram Matrix `G[p]` -/

section CanonicalGram

/-- The canonical Gram matrix `G[p]` in the unscaled monomial basis for `p ∈ F(n, 2d)`, with
`(α, β)` entry `p.coeff (α + β) * α! * β! / (α + β)!`. -/
noncomputable def canonicalGramUnscaled (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  Matrix.of fun α β ↦
    p.coeff (α.1 + β.1) * (Finsupp.multinomial α.1 : ℝ) * (Finsupp.multinomial β.1 : ℝ) /
      (Finsupp.multinomial (α.1 + β.1) : ℝ)

/-- Definitional formula for `canonicalGramUnscaled`. -/
theorem canonicalGramUnscaled_def (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    canonicalGramUnscaled n d p =
      Matrix.of fun α β ↦
        p.coeff (α.1 + β.1) * (Finsupp.multinomial α.1 : ℝ) * (Finsupp.multinomial β.1 : ℝ) /
          (Finsupp.multinomial (α.1 + β.1) : ℝ) := rfl

/-- Entry `(α, β)` of `canonicalGramUnscaled n d p`. -/
@[simp, grind =] lemma canonicalGramUnscaled_apply (n d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (α β : HomIndex n d) :
    canonicalGramUnscaled n d p α β =
      p.coeff (α.1 + β.1) * (Finsupp.multinomial α.1 : ℝ) * (Finsupp.multinomial β.1 : ℝ) /
        (Finsupp.multinomial (α.1 + β.1) : ℝ) := rfl

/-- The canonical Gram matrix `G[p]` in the scaled monomial basis for `p ∈ F(n, 2d)`, with
`(α, β)` entry `p.coeff (α + β) * √(α! * β!) / (α + β)!`. -/
noncomputable def canonicalGramScaled (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  Matrix.of fun α β ↦
    p.coeff (α.1 + β.1) * Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
      Real.sqrt (Finsupp.multinomial β.1 : ℝ) / (Finsupp.multinomial (α.1 + β.1) : ℝ)

/-- Definitional formula for `canonicalGramScaled`. -/
theorem canonicalGramScaled_def (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    canonicalGramScaled n d p =
      Matrix.of fun α β ↦
        p.coeff (α.1 + β.1) * Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
          Real.sqrt (Finsupp.multinomial β.1 : ℝ) / (Finsupp.multinomial (α.1 + β.1) : ℝ) := rfl

/-- Entry `(α, β)` of `canonicalGramScaled n d p`. -/
@[simp, grind =] lemma canonicalGramScaled_apply (n d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (α β : HomIndex n d) :
    canonicalGramScaled n d p α β =
      p.coeff (α.1 + β.1) * Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
        Real.sqrt (Finsupp.multinomial β.1 : ℝ) / (Finsupp.multinomial (α.1 + β.1) : ℝ) := rfl

/-- Basis-change relation between `canonicalGramUnscaled` and `canonicalGramScaled`. -/
theorem canonicalGramUnscaled_eq_scaleDiag_mul (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    canonicalGramUnscaled n d p =
      scaleDiag n d * canonicalGramScaled n d p * scaleDiag n d := by
  ext α β
  simp only [canonicalGramUnscaled_apply, canonicalGramScaled_apply, scaleDiag_def,
    diagonal_mul, mul_diagonal]
  have hα : Real.sqrt (Finsupp.multinomial α.1 : ℝ) * Real.sqrt (Finsupp.multinomial α.1 : ℝ) =
      (Finsupp.multinomial α.1 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hβ : Real.sqrt (Finsupp.multinomial β.1 : ℝ) * Real.sqrt (Finsupp.multinomial β.1 : ℝ) =
      (Finsupp.multinomial β.1 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc p.coeff (α.1 + β.1) * (Finsupp.multinomial α.1 : ℝ) * (Finsupp.multinomial β.1 : ℝ) /
        (Finsupp.multinomial (α.1 + β.1) : ℝ)
      = p.coeff (α.1 + β.1) *
          (Real.sqrt (Finsupp.multinomial α.1 : ℝ) * Real.sqrt (Finsupp.multinomial α.1 : ℝ)) *
          (Real.sqrt (Finsupp.multinomial β.1 : ℝ) * Real.sqrt (Finsupp.multinomial β.1 : ℝ)) /
          (Finsupp.multinomial (α.1 + β.1) : ℝ) := by rw [hα, hβ]
    _ = Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
          (p.coeff (α.1 + β.1) * Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
            Real.sqrt (Finsupp.multinomial β.1 : ℝ) / (Finsupp.multinomial (α.1 + β.1) : ℝ)) *
          Real.sqrt (Finsupp.multinomial β.1 : ℝ) := by ring

/-- `canonicalGramUnscaled n d 0 = 0`. -/
@[simp] theorem canonicalGramUnscaled_zero (n d : ℕ) :
    canonicalGramUnscaled n d 0 = 0 := by
  ext α β; simp

/-- `canonicalGramUnscaled n d` is additive in `p`. -/
@[simp] theorem canonicalGramUnscaled_add (n d : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    canonicalGramUnscaled n d (p + q) =
      canonicalGramUnscaled n d p + canonicalGramUnscaled n d q := by
  ext α β
  simp only [canonicalGramUnscaled_apply, Matrix.add_apply]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

/-- `canonicalGramUnscaled n d` respects scalar multiplication. -/
@[simp] theorem canonicalGramUnscaled_smul (n d : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    canonicalGramUnscaled n d (c • p) = c • canonicalGramUnscaled n d p := by
  ext α β
  simp only [canonicalGramUnscaled_apply, Matrix.smul_apply, smul_eq_mul]
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- `canonicalGramUnscaled n d` commutes with finite sums. -/
theorem canonicalGramUnscaled_sum {ι : Type*} (n d : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    canonicalGramUnscaled n d (∑ i ∈ s, f i) = ∑ i ∈ s, canonicalGramUnscaled n d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, canonicalGramUnscaled_add, ih, Finset.sum_insert ha]

/-- `canonicalGramUnscaled n d p` is symmetric. -/
theorem canonicalGramUnscaled_isSymm (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (canonicalGramUnscaled n d p).IsSymm := by
  ext α β
  simp only [transpose_apply, canonicalGramUnscaled_apply, add_comm β.1 α.1]
  ring

/-- `canonicalGramScaled n d p` is symmetric. -/
theorem canonicalGramScaled_isSymm (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (canonicalGramScaled n d p).IsSymm := by
  ext α β
  simp only [transpose_apply, canonicalGramScaled_apply, add_comm β.1 α.1]
  ring

private lemma multinomial_spec_fintype {n : ℕ} (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, Nat.factorial (α i)) * Finsupp.multinomial α = Nat.factorial α.degree := by
  classical
  have hspec := Nat.multinomial_spec (s := α.support) (f := α)
  rw [← Finsupp.multinomial_eq] at hspec
  have hprod : ∏ i : Fin n, Nat.factorial (α i) = ∏ i ∈ α.support, Nat.factorial (α i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]
  have hdeg : ∑ i ∈ α.support, α i = α.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
  rw [← hprod, hdeg] at hspec
  exact hspec

private lemma multinomial_fintype_eq {n : ℕ} (α : Fin n →₀ ℕ) :
    Nat.multinomial Finset.univ α = Finsupp.multinomial α := by
  have hpos : 0 < ∏ i : Fin n, Nat.factorial (α i) :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [multinomial_spec_fintype, Nat.multinomial_spec, Finsupp.degree_eq_sum]

private lemma multinomial_mul_choose_two_mul {n d : ℕ} (α β : HomIndex n d) :
    Finsupp.multinomial α.1 * Finsupp.multinomial β.1 * (2 * d).choose d =
      Finsupp.multinomial (α.1 + β.1) * ∏ i : Fin n, ((α.1 + β.1) i).choose (α.1 i) := by
  have hα := multinomial_spec_fintype α.1
  have hβ := multinomial_spec_fintype β.1
  have hγ := multinomial_spec_fintype (α.1 + β.1)
  have hγdeg : (α.1 + β.1).degree = 2 * d := by rw [map_add, α.2, β.2, two_mul]
  rw [α.2] at hα
  rw [β.2] at hβ
  rw [hγdeg] at hγ
  have hpos : 0 < (∏ i : Fin n, Nat.factorial (α.1 i)) *
      (∏ i : Fin n, Nat.factorial (β.1 i)) * (Nat.factorial d * Nat.factorial d) := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) (Nat.mul_pos (Nat.factorial_pos d) (Nat.factorial_pos d))
    · exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
    · exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hchoose_d :
      (2 * d).choose d * (Nat.factorial d * Nat.factorial d) = Nat.factorial (2 * d) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial d d
    rwa [← two_mul, mul_assoc] at h
  have hchoose_prod :
      (∏ i : Fin n, ((α.1 + β.1) i).choose (α.1 i)) *
        ((∏ i : Fin n, Nat.factorial (α.1 i)) * (∏ i : Fin n, Nat.factorial (β.1 i))) =
      ∏ i : Fin n, Nat.factorial ((α.1 + β.1) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h := Nat.add_choose_mul_factorial_mul_factorial (α.1 i) (β.1 i)
    rw [← Nat.choose_symm_add] at h
    linarith
  calc (Finsupp.multinomial α.1 * Finsupp.multinomial β.1 * (2 * d).choose d) *
          ((∏ i : Fin n, Nat.factorial (α.1 i)) *
            (∏ i : Fin n, Nat.factorial (β.1 i)) * (Nat.factorial d * Nat.factorial d))
      = ((∏ i : Fin n, Nat.factorial (α.1 i)) * Finsupp.multinomial α.1) *
          ((∏ i : Fin n, Nat.factorial (β.1 i)) * Finsupp.multinomial β.1) *
          ((2 * d).choose d * (Nat.factorial d * Nat.factorial d)) := by ring
    _ = Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d) := by rw [hα, hβ, hchoose_d]
    _ = ((∏ i : Fin n, Nat.factorial ((α.1 + β.1) i)) * Finsupp.multinomial (α.1 + β.1)) *
          (Nat.factorial d * Nat.factorial d) := by rw [hγ]; ring
    _ = (Finsupp.multinomial (α.1 + β.1) * ∏ i : Fin n, ((α.1 + β.1) i).choose (α.1 i)) *
          ((∏ i : Fin n, Nat.factorial (α.1 i)) *
            (∏ i : Fin n, Nat.factorial (β.1 i)) * (Nat.factorial d * Nat.factorial d)) := by
          rw [← hchoose_prod]; ring

private lemma sum_prod_choose_eq_choose :
    ∀ {n m d : ℕ} (γ : Fin n →₀ ℕ), γ.degree = m →
      ∑ α : HomIndex n d, (∏ i : Fin n, (γ i).choose (α.1 i)) = m.choose d
  | 0, m, d, γ, hγ => by
    have hγ0 : γ = 0 := Subsingleton.elim _ _
    subst hγ0
    rw [Finsupp.degree_eq_sum] at hγ
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hγ
    subst hγ
    rcases d with _ | d
    · have huniv :
          (Finset.univ : Finset (HomIndex 0 0)) = {⟨0, by simp [Finsupp.degree_eq_sum]⟩} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Subsingleton.elim _ _)
      simp [huniv]
    · have hemp : IsEmpty (HomIndex 0 (d + 1)) := ⟨fun α ↦ by
        have h := α.2
        have h0 : α.1 = 0 := Subsingleton.elim _ _
        rw [h0, Finsupp.degree_eq_sum] at h
        simp at h⟩
      simp
  | n + 1, m, d, γ, hγ => by
    classical
    let tail : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ γ i.succ
    have htail_apply (i : Fin n) : tail i = γ i.succ :=
      Finsupp.equivFunOnFinite_symm_apply_apply (fun j : Fin n ↦ γ j.succ) i
    have hm_split : γ 0 + tail.degree = m := by
      rw [← hγ, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      simp [htail_apply]
    let e : (Σ k : Fin (d + 1), HomIndex n (d - k.1)) ≃ HomIndex (n + 1) d :=
      { toFun := fun ⟨k, β⟩ ↦
          ⟨Finsupp.equivFunOnFinite.symm (Fin.cons k.1 (fun i : Fin n ↦ β.1 i)), by
            rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ,
              ← Finsupp.degree_eq_sum, β.2]
            omega⟩
        invFun := fun α ↦
          ⟨⟨α.1 0, by
              have h := α.2
              rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h
              omega⟩,
            ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ α.1 i.succ, by
              have h := α.2
              rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h
              rw [Finsupp.degree_eq_sum]
              simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
              omega⟩⟩
        left_inv := fun ⟨k, β⟩ ↦
          Sigma.ext (Fin.ext (by simp))
            (heq_of_eq (Subtype.ext (Finsupp.ext fun i ↦ by simp)))
        right_inv := fun α ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    have hsum_eq :
        ∑ p : (Σ k : Fin (d + 1), HomIndex n (d - k.1)),
          (γ 0).choose p.1.1 * ∏ i : Fin n, (tail i).choose (p.2.1 i) =
        ∑ α : HomIndex (n + 1) d, ∏ i : Fin (n + 1), (γ i).choose (α.1 i) :=
      Fintype.sum_equiv e _ _ fun p ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ,
          Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ, htail_apply]
    have hinner_sum (k : Fin (d + 1)) :
        ∑ β : HomIndex n (d - k.1), (γ 0).choose k.1 * ∏ i : Fin n, (tail i).choose (β.1 i) =
          (γ 0).choose k.1 * tail.degree.choose (d - k.1) := by
      rw [← Finset.mul_sum, sum_prod_choose_eq_choose (d := d - k.1) tail rfl]
    rw [← hsum_eq, Fintype.sum_sigma]
    simp_rw [hinner_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (γ 0).choose k * tail.degree.choose (d - k)),
      ← hm_split, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (γ 0).choose x * tail.degree.choose y) d]

private lemma sum_multinomial_pair_eq {n d : ℕ} (γ : HomIndex n (2 * d)) :
    ∑ α : HomIndex n d, ∑ β : HomIndex n d,
      (if α.1 + β.1 = γ.1 then Finsupp.multinomial α.1 * Finsupp.multinomial β.1 else 0) =
    Finsupp.multinomial γ.1 := by
  classical
  have hchoose_pos : 0 < (2 * d).choose d := Nat.choose_pos (by omega)
  refine Nat.eq_of_mul_eq_mul_right hchoose_pos ?_
  rw [Finset.sum_mul]
  have hinner (α : HomIndex n d) :
      (∑ β : HomIndex n d,
        if α.1 + β.1 = γ.1 then Finsupp.multinomial α.1 * Finsupp.multinomial β.1 else 0) *
        (2 * d).choose d =
      Finsupp.multinomial γ.1 * ∏ i : Fin n, (γ.1 i).choose (α.1 i) := by
    by_cases hle : α.1 ≤ γ.1
    · have hβ₀deg : (γ.1 - α.1).degree = d := by
        have hsum : ∑ i : Fin n, (γ.1 - α.1) i = (∑ i : Fin n, γ.1 i) - (∑ i : Fin n, α.1 i) := by
          rw [← Finset.sum_tsub_distrib _ fun i _ ↦ hle i]
          rfl
        rw [Finsupp.degree_eq_sum, hsum, ← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum,
          γ.2, α.2]
        omega
      let β₀ : HomIndex n d := ⟨γ.1 - α.1, hβ₀deg⟩
      have huniq : ∀ β : HomIndex n d, α.1 + β.1 = γ.1 ↔ β = β₀ := fun β ↦ by
        constructor
        · intro h
          ext i
          have hi := DFunLike.congr_fun h i
          simp only [Finsupp.coe_add, Pi.add_apply] at hi
          simp only [β₀, Finsupp.tsub_apply]
          omega
        · rintro rfl
          exact add_tsub_cancel_of_le hle
      rw [Finset.sum_eq_single β₀]
      · have hcond : α.1 + β₀.1 = γ.1 := (huniq β₀).mpr rfl
        simp only [hcond, ↓reduceIte]
        have hmul := multinomial_mul_choose_two_mul α β₀
        rwa [hcond] at hmul
      · intro β _ hne
        have hcond : ¬ (α.1 + β.1 = γ.1) := fun h ↦ hne ((huniq β).mp h)
        simp only [hcond, ↓reduceIte]
      · intro h; exact False.elim (h (Finset.mem_univ β₀))
    · have hex : ∃ i : Fin n, γ.1 i < α.1 i := by
        by_contra! h
        exact hle h
      obtain ⟨i₀, hi₀⟩ := hex
      have hnoβ : ∀ β : HomIndex n d, ¬ (α.1 + β.1 = γ.1) := fun β h ↦ by
        have hi := DFunLike.congr_fun h i₀
        simp only [Finsupp.coe_add, Pi.add_apply] at hi
        omega
      have hzero :
          (∑ β : HomIndex n d,
            if α.1 + β.1 = γ.1 then Finsupp.multinomial α.1 * Finsupp.multinomial β.1 else 0) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by simp only [hnoβ β, ↓reduceIte]
      rw [hzero, zero_mul,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀), mul_zero]
  simp_rw [hinner, ← Finset.mul_sum, sum_prod_choose_eq_choose γ.1 γ.2]

/-- **Canonical Gram Matrix Reconstruction**: for every homogeneous polynomial `p ∈ F(n, 2d)`,
`canonicalGramUnscaled n d p` is a valid Gram matrix of `p`. -/
theorem homGramPoly_canonicalGramUnscaled {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (2 * d)) :
    homGramPoly (canonicalGramUnscaled n d p) = p := by
  classical
  ext γ
  rw [homGramPoly_def, coeff_sum]
  simp_rw [coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases hγ : γ.degree = 2 * d
  · let γ' : HomIndex n (2 * d) := ⟨γ, hγ⟩
    have hmult_ne : (Finsupp.multinomial γ'.1 : ℝ) ≠ 0 := by
      rw [Finsupp.multinomial_eq]
      exact_mod_cast (Nat.multinomial_pos (s := γ'.1.support) (f := γ'.1)).ne'
    have hterm (α β : HomIndex n d) :
        (if α.1 + β.1 = γ then canonicalGramUnscaled n d p α β else 0) =
          (p.coeff γ / (Finsupp.multinomial γ'.1 : ℝ)) *
            ((if α.1 + β.1 = γ'.1 then
              Finsupp.multinomial α.1 * Finsupp.multinomial β.1 else 0 : ℕ) : ℝ) := by
      split_ifs with h
      · subst h
        simp only [canonicalGramUnscaled_apply, Nat.cast_mul, γ']
        ring
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_nat := congrArg (fun k : ℕ ↦ (k : ℝ)) (sum_multinomial_pair_eq γ')
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero] at hsum_nat ⊢
    rw [hsum_nat]
    exact div_mul_cancel₀ _ hmult_ne
  · have hp_zero : p.coeff γ = 0 := by
      by_contra hne
      rw [Finsupp.degree_eq_weight_one] at hγ
      exact hγ (hp hne)
    rw [hp_zero]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    split_ifs with h
    · subst h
      simp [hp_zero]
    · rfl

/-- Coefficients of `(∑ i, cᵢ Xᵢ)^m` via multinomial expansion. -/
theorem coeff_linearForm_pow {n m : ℕ} (c : Fin n → ℝ) (γ : Fin n →₀ ℕ) :
    ((∑ i : Fin n, C (c i) * X i) ^ m).coeff γ =
      if γ.degree = m then
        (Finsupp.multinomial γ : ℝ) * ∏ i : Fin n, c i ^ γ i
      else 0 := by
  classical
  have hexp :
      (∑ i : Fin n, C (c i) * X i) ^ m =
        ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
          C ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin n, c i ^ k i) *
            monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_natCast, map_prod]
    have hprod : ∏ i : Fin n, (C (c i) * X i) ^ k i =
        (∏ i : Fin n, C (c i ^ k i)) * monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow]
      congr 1
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), C_1, one_mul]
      rfl
    rw [hprod, mul_assoc]
  rw [hexp, coeff_sum]
  simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  by_cases hγ : γ.degree = m
  · have hmem : (γ : Fin n → ℕ) ∈ (Finset.univ : Finset (Fin n)).piAntidiag m := by
      rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum]
      exact ⟨hγ, fun _ _ ↦ Finset.mem_univ _⟩
    simp only [hγ, ↓reduceIte]
    rw [Finset.sum_eq_single (γ : Fin n → ℕ)]
    · have hsymm : Finsupp.equivFunOnFinite.symm (γ : Fin n → ℕ) = γ :=
        Finsupp.equivFunOnFinite.symm_apply_apply γ
      simp only [hsymm, ↓reduceIte, multinomial_fintype_eq]
    · intro k _ hne
      have hne' : Finsupp.equivFunOnFinite.symm k ≠ γ := fun h ↦ by
        apply hne
        have h1 : Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm k) =
            Finsupp.equivFunOnFinite γ := congrArg Finsupp.equivFunOnFinite h
        simp only [Equiv.apply_symm_apply] at h1
        exact h1
      simp only [hne', ↓reduceIte]
    · intro hnot; exact False.elim (hnot hmem)
  · simp only [hγ, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_piAntidiag] at hk
    have hne : Finsupp.equivFunOnFinite.symm k ≠ γ := fun h ↦ by
      apply hγ
      rw [← h, Finsupp.degree_eq_sum]
      exact hk.1
    simp only [hne, ↓reduceIte]

/-- **Proposition 1**: in the scaled monomial basis, the
canonical Gram matrix of `(cᵀ x)^{2d}` is the rank-one outer product
`\tilde{c}^{[d]} \tilde{c}^{[d]ᵀ}`. -/
theorem canonicalGramScaled_linearForm_pow (n d : ℕ) (c : Fin n → ℝ) :
    canonicalGramScaled n d ((∑ i : Fin n, C (c i) * X i) ^ (2 * d)) =
      vecMulVec (scaledMonomialLift n d c) (scaledMonomialLift n d c) := by
  ext α β
  have hdeg : (α.1 + β.1).degree = 2 * d := by rw [map_add, α.2, β.2, two_mul]
  have hmult_ne : (Finsupp.multinomial (α.1 + β.1) : ℝ) ≠ 0 := by
    rw [Finsupp.multinomial_eq]
    exact_mod_cast (Nat.multinomial_pos (s := (α.1 + β.1).support) (f := α.1 + β.1)).ne'
  have hprod : ∏ i : Fin n, c i ^ (α.1 + β.1) i =
      (∏ i : Fin n, c i ^ α.1 i) * (∏ i : Fin n, c i ^ β.1 i) := by
    simpa [monomialLift_apply] using (monomialLift_mul_monomialLift c α β).symm
  simp only [canonicalGramScaled_apply, coeff_linearForm_pow, hdeg, ↓reduceIte, vecMulVec_apply,
    scaledMonomialLift_apply, monomialLift_apply, hprod]
  calc (Finsupp.multinomial (α.1 + β.1) : ℝ) *
        ((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
        Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
        Real.sqrt (Finsupp.multinomial β.1 : ℝ) /
        (Finsupp.multinomial (α.1 + β.1) : ℝ)
      = ((Finsupp.multinomial (α.1 + β.1) : ℝ) *
          (((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
            Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
            Real.sqrt (Finsupp.multinomial β.1 : ℝ))) /
          (Finsupp.multinomial (α.1 + β.1) : ℝ) := by ring
    _ = ((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
          Real.sqrt (Finsupp.multinomial α.1 : ℝ) *
          Real.sqrt (Finsupp.multinomial β.1 : ℝ) := mul_div_cancel_left₀ _ hmult_ne
    _ = Real.sqrt (Finsupp.multinomial α.1 : ℝ) * (∏ i, c i ^ α.1 i) *
          (Real.sqrt (Finsupp.multinomial β.1 : ℝ) * (∏ i, c i ^ β.1 i)) := by ring

/-- **Proposition 1 (unscaled basis)**: in the unscaled monomial basis, `G[(cᵀ x)^{2d}]` is the
rank-one outer product `w wᵀ` with `w_α = α! c^α`. -/
theorem canonicalGramUnscaled_linearForm_pow (n d : ℕ) (c : Fin n → ℝ) :
    canonicalGramUnscaled n d ((∑ i : Fin n, C (c i) * X i) ^ (2 * d)) =
      vecMulVec
        (fun α : HomIndex n d ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift n d c α)
        (fun α : HomIndex n d ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift n d c α) := by
  ext α β
  have hdeg : (α.1 + β.1).degree = 2 * d := by rw [map_add, α.2, β.2, two_mul]
  have hmult_ne : (Finsupp.multinomial (α.1 + β.1) : ℝ) ≠ 0 := by
    rw [Finsupp.multinomial_eq]
    exact_mod_cast (Nat.multinomial_pos (s := (α.1 + β.1).support) (f := α.1 + β.1)).ne'
  have hprod : ∏ i : Fin n, c i ^ (α.1 + β.1) i =
      (∏ i : Fin n, c i ^ α.1 i) * (∏ i : Fin n, c i ^ β.1 i) := by
    simpa [monomialLift_apply] using (monomialLift_mul_monomialLift c α β).symm
  simp only [canonicalGramUnscaled_apply, coeff_linearForm_pow, hdeg, ↓reduceIte, vecMulVec_apply,
    monomialLift_apply, hprod]
  calc (Finsupp.multinomial (α.1 + β.1) : ℝ) *
        ((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
        (Finsupp.multinomial α.1 : ℝ) *
        (Finsupp.multinomial β.1 : ℝ) /
        (Finsupp.multinomial (α.1 + β.1) : ℝ)
      = ((Finsupp.multinomial (α.1 + β.1) : ℝ) *
          (((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
            (Finsupp.multinomial α.1 : ℝ) *
            (Finsupp.multinomial β.1 : ℝ))) /
          (Finsupp.multinomial (α.1 + β.1) : ℝ) := by ring
    _ = ((∏ i, c i ^ α.1 i) * (∏ i, c i ^ β.1 i)) *
          (Finsupp.multinomial α.1 : ℝ) *
          (Finsupp.multinomial β.1 : ℝ) := mul_div_cancel_left₀ _ hmult_ne
    _ = (Finsupp.multinomial α.1 : ℝ) * (∏ i, c i ^ α.1 i) *
          ((Finsupp.multinomial β.1 : ℝ) * (∏ i, c i ^ β.1 i)) := by ring

/-- A form `p ∈ F(n, 2d)` is a *sum of even powers of real linear forms* if
`p = ∑ k, (∑ i, c_{k, i} X_i)^{2d}` for finitely many vectors `c_k ∈ ℝⁿ`. -/
def IsSumEvenPowers (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin n → ℝ),
    p = ∑ k : Fin m, (∑ i : Fin n, C (c k i) * X i) ^ (2 * d)

/-- Definitional formula for `IsSumEvenPowers`. -/
theorem isSumEvenPowers_def (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsSumEvenPowers n d p =
      (∃ (m : ℕ) (c : Fin m → Fin n → ℝ),
        p = ∑ k : Fin m, (∑ i : Fin n, C (c k i) * X i) ^ (2 * d)) := rfl

/-- Every sum of `2d`-th powers of real linear forms is homogeneous of degree `2 * d`. -/
theorem IsSumEvenPowers.isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumEvenPowers n d p) : p.IsHomogeneous (2 * d) := by
  obtain ⟨_, c, rfl⟩ := hp
  refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  have hlin : (∑ i : Fin n, C (c k i) * X i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (c k i) i
  simpa using hlin.pow (2 * d)

private lemma posSemidef_sum_matrices {ι m : Type*} {s : Finset ι}
    {A : ι → Matrix m m ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- If `p` is a sum of `2d`-th powers of real linear forms, then `canonicalGramUnscaled n d p`
is positive semidefinite. -/
theorem posSemidef_canonicalGramUnscaled_of_isSumEvenPowers {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSumEvenPowers n d p) :
    (canonicalGramUnscaled n d p).PosSemidef := by
  obtain ⟨_, c, rfl⟩ := hp
  rw [canonicalGramUnscaled_sum]
  refine posSemidef_sum_matrices fun k _ ↦ ?_
  rw [canonicalGramUnscaled_linearForm_pow]
  have hstar :
      star (fun α : HomIndex n d ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift n d (c k) α) =
        fun α : HomIndex n d ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift n d (c k) α :=
    funext fun _ ↦ star_trivial _
  rw [← hstar]
  exact posSemidef_vecMulVec_self_star _

/-- If `p` is a sum of `2d`-th powers of real linear forms, then `canonicalGramScaled n d p`
is positive semidefinite. -/
theorem posSemidef_canonicalGramScaled_of_isSumEvenPowers {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSumEvenPowers n d p) :
    (canonicalGramScaled n d p).PosSemidef := by
  obtain ⟨_, c, rfl⟩ := hp
  have hsum :
      canonicalGramScaled n d (∑ k, (∑ i : Fin n, C (c k i) * X i) ^ (2 * d)) =
        ∑ k, canonicalGramScaled n d ((∑ i : Fin n, C (c k i) * X i) ^ (2 * d)) := by
    ext α β
    simp [canonicalGramScaled_apply, Matrix.sum_apply, Finset.sum_mul, Finset.sum_div]
  rw [hsum]
  refine posSemidef_sum_matrices fun k _ ↦ ?_
  rw [canonicalGramScaled_linearForm_pow]
  have hstar : star (scaledMonomialLift n d (c k)) = scaledMonomialLift n d (c k) :=
    funext fun _ ↦ star_trivial _
  rw [← hstar]
  exact posSemidef_vecMulVec_self_star _

end CanonicalGram

/-! ### 2. Symmetric Tensor Product of Matrices `A \tot B` -/

section SymTensorProd

private lemma finset_sum_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) : ∑ a : α, ∑ b : β, f a b = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

/-- The symmetric tensor product `A \tot B` of Gram matrices `A` (degree `d₁`) and `B`
(degree `d₂`), indexed by multi-indices of degree `d₁ + d₂` (Section 3.2, Definition 2):
`(A \tot B)_{γ, δ} = ∑_{α₁ + α₂ = γ, β₁ + β₂ = δ} A_{α₁, β₁} B_{α₂, β₂}`. -/
noncomputable def symTensorProd {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    Matrix (HomIndex n (d₁ + d₂)) (HomIndex n (d₁ + d₂)) ℝ :=
  Matrix.of fun γ δ ↦
    ∑ α₁ : HomIndex n d₁, ∑ α₂ : HomIndex n d₂, ∑ β₁ : HomIndex n d₁, ∑ β₂ : HomIndex n d₂,
      if α₁.1 + α₂.1 = γ.1 ∧ β₁.1 + β₂.1 = δ.1 then A α₁ β₁ * B α₂ β₂ else 0

/-- Definitional formula for `symTensorProd`. -/
theorem symTensorProd_def {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd A B =
      Matrix.of fun γ δ ↦
        ∑ α₁ : HomIndex n d₁, ∑ α₂ : HomIndex n d₂, ∑ β₁ : HomIndex n d₁, ∑ β₂ : HomIndex n d₂,
          if α₁.1 + α₂.1 = γ.1 ∧ β₁.1 + β₂.1 = δ.1 then A α₁ β₁ * B α₂ β₂ else 0 := rfl

/-- Entry `(γ, δ)` of `symTensorProd A B`. -/
@[simp, grind =] lemma symTensorProd_apply {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ)
    (γ δ : HomIndex n (d₁ + d₂)) :
    symTensorProd A B γ δ =
      ∑ α₁ : HomIndex n d₁, ∑ α₂ : HomIndex n d₂, ∑ β₁ : HomIndex n d₁, ∑ β₂ : HomIndex n d₂,
        if α₁.1 + α₂.1 = γ.1 ∧ β₁.1 + β₂.1 = δ.1 then A α₁ β₁ * B α₂ β₂ else 0 := rfl

private lemma sum_quad_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 :
      (∑ p : α × β, ∑ q : γ × δ, f p.1 p.2 q.1 q.2) =
        ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d := by
    rw [Fintype.sum_prod_type (f := fun p : α × β ↦ ∑ q : γ × δ, f p.1 p.2 q.1 q.2)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact Fintype.sum_prod_type (f := fun q : γ × δ ↦ f a b q.1 q.2)
  have h2 :
      (∑ q : γ × δ, ∑ p : α × β, f p.1 p.2 q.1 q.2) =
        ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
    rw [Fintype.sum_prod_type (f := fun q : γ × δ ↦ ∑ p : α × β, f p.1 p.2 q.1 q.2)]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    exact Fintype.sum_prod_type (f := fun p : α × β ↦ f p.1 p.2 c d)
  rw [← h1, ← h2, Finset.sum_comm]

/-- `symTensorProd A B` is symmetric whenever `A` and `B` are symmetric. -/
theorem symTensorProd_isSymm {n d₁ d₂ : ℕ}
    {A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ}
    {B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (symTensorProd A B).IsSymm := by
  ext γ δ
  simp only [transpose_apply, symTensorProd_apply]
  rw [sum_quad_swap]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦
    Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
  have hA' : A β₁ α₁ = A α₁ β₁ := congrFun (congrFun hA α₁) β₁
  have hB' : B β₂ α₂ = B α₂ β₂ := congrFun (congrFun hB α₂) β₂
  by_cases h : α₁.1 + α₂.1 = δ.1 ∧ β₁.1 + β₂.1 = γ.1
  · simp only [h, hA', hB']
  · have h' : ¬ (β₁.1 + β₂.1 = γ.1 ∧ α₁.1 + α₂.1 = δ.1) := fun h'' ↦ h ⟨h''.2, h''.1⟩
    simp only [h, h', ↓reduceIte]

/-- **Proposition 3**: the Gram polynomial of `A \tot B`
is the product of the Gram polynomials of `A` and `B`. -/
theorem homGramPoly_symTensorProd {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    homGramPoly (symTensorProd A B) = homGramPoly A * homGramPoly B := by
  have hlhs :
      homGramPoly (symTensorProd A B) =
        ∑ α₁ : HomIndex n d₁, ∑ α₂ : HomIndex n d₂, ∑ β₁ : HomIndex n d₁, ∑ β₂ : HomIndex n d₂,
          C (A α₁ β₁ * B α₂ β₂) * monomial ((α₁.1 + β₁.1) + (α₂.1 + β₂.1)) 1 := by
    rw [homGramPoly_def]
    simp_rw [symTensorProd_apply, map_sum, Finset.sum_mul]
    rw [finset_sum_comm]
    simp_rw [finset_sum_comm (α := HomIndex n (d₁ + d₂)) (β := HomIndex n d₁)]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [finset_sum_comm]
    simp_rw [finset_sum_comm (α := HomIndex n (d₁ + d₂)) (β := HomIndex n d₂)]
    refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
    rw [finset_sum_comm]
    simp_rw [finset_sum_comm (α := HomIndex n (d₁ + d₂)) (β := HomIndex n d₁)]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [finset_sum_comm]
    simp_rw [finset_sum_comm (α := HomIndex n (d₁ + d₂)) (β := HomIndex n d₂)]
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    let γ₀ : HomIndex n (d₁ + d₂) := ⟨α₁.1 + α₂.1, by simp [α₁.2, α₂.2]⟩
    let δ₀ : HomIndex n (d₁ + d₂) := ⟨β₁.1 + β₂.1, by simp [β₁.2, β₂.2]⟩
    rw [Finset.sum_eq_single γ₀]
    · rw [Finset.sum_eq_single δ₀]
      · simp only [γ₀, δ₀, and_self, ↓reduceIte]
        congr 2
        ac_rfl
      · intro δ _ hδ
        have hne : ¬ (α₁.1 + α₂.1 = γ₀.1 ∧ β₁.1 + β₂.1 = δ.1) :=
          fun h ↦ hδ (Subtype.ext h.2.symm)
        simp only [hne, ↓reduceIte, map_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ δ₀))
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun δ _ ↦ ?_
      have hne : ¬ (α₁.1 + α₂.1 = γ.1 ∧ β₁.1 + β₂.1 = δ.1) :=
        fun h ↦ hγ (Subtype.ext h.1.symm)
      simp only [hne, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ γ₀))
  rw [hlhs, homGramPoly_def, homGramPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
  calc C (A α₁ β₁ * B α₂ β₂) * monomial ((α₁.1 + β₁.1) + (α₂.1 + β₂.1)) 1
      = (C (A α₁ β₁) * C (B α₂ β₂)) *
          (monomial (α₁.1 + β₁.1) 1 * monomial (α₂.1 + β₂.1) 1) := by
        rw [map_mul, monomial_mul_monomial, mul_one]
    _ = C (A α₁ β₁) * monomial (α₁.1 + β₁.1) 1 *
          (C (B α₂ β₂) * monomial (α₂.1 + β₂.1) 1) := by ring

/-- Pointwise evaluation form of Proposition 3:
`x^{[d₁ + d₂]ᵀ} (A \tot B) x^{[d₁ + d₂]} = (x^{[d₁]ᵀ} A x^{[d₁]}) (x^{[d₂]ᵀ} B x^{[d₂]})`. -/
theorem eval_homGramPoly_symTensorProd {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) (x : Fin n → ℝ) :
    eval x (homGramPoly (symTensorProd A B)) =
      eval x (homGramPoly A) * eval x (homGramPoly B) := by
  rw [homGramPoly_symTensorProd, map_mul]

/-- **Proposition 4(1)**: `A \tot B` is commutative up to the canonical
reindexing `d₁ + d₂ = d₂ + d₁`. -/
theorem symTensorProd_comm {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ)
    (γ δ : HomIndex n (d₁ + d₂)) :
    symTensorProd A B γ δ =
      symTensorProd B A ⟨γ.1, Nat.add_comm d₁ d₂ ▸ γ.2⟩
        ⟨δ.1, Nat.add_comm d₁ d₂ ▸ δ.2⟩ := by
  simp only [symTensorProd_apply]
  rw [finset_sum_comm]
  refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [finset_sum_comm]
  refine Finset.sum_congr rfl fun β₂ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
  have h1 : α₁.1 + α₂.1 = γ.1 ↔ α₂.1 + α₁.1 = γ.1 := by rw [add_comm α₁.1 α₂.1]
  have h2 : β₁.1 + β₂.1 = δ.1 ↔ β₂.1 + β₁.1 = δ.1 := by rw [add_comm β₁.1 β₂.1]
  by_cases h : α₁.1 + α₂.1 = γ.1 ∧ β₁.1 + β₂.1 = δ.1
  · have h' : α₂.1 + α₁.1 = γ.1 ∧ β₂.1 + β₁.1 = δ.1 := ⟨h1.mp h.1, h2.mp h.2⟩
    simp only [h, h', mul_comm]
  · have h' : ¬ (α₂.1 + α₁.1 = γ.1 ∧ β₂.1 + β₁.1 = δ.1) := fun h'' ↦ h ⟨h1.mpr h''.1, h2.mpr h''.2⟩
    simp only [h, h', ↓reduceIte]

/-- **Proposition 4(2)**: `A \tot (B + C) = A \tot B + A \tot C`. -/
theorem symTensorProd_add_right {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B C : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd A (B + C) = symTensorProd A B + symTensorProd A C := by
  ext γ δ
  simp only [symTensorProd_apply, Matrix.add_apply, mul_add, ite_add_zero,
    Finset.sum_add_distrib]

/-- Left additivity `(A + B) \tot C = A \tot C + B \tot C`. -/
theorem symTensorProd_add_left {n d₁ d₂ : ℕ}
    (A B : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (C : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd (A + B) C = symTensorProd A C + symTensorProd B C := by
  ext γ δ
  simp only [symTensorProd_apply, Matrix.add_apply, add_mul, ite_add_zero,
    Finset.sum_add_distrib]

/-- Left scalar compatibility `(c • A) \tot B = c • (A \tot B)`. -/
theorem symTensorProd_smul_left {n d₁ d₂ : ℕ} (c : ℝ)
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd (c • A) B = c • symTensorProd A B := by
  ext γ δ
  simp only [symTensorProd_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_ite, mul_zero,
    Finset.mul_sum]

/-- Right scalar compatibility `A \tot (c • B) = c • (A \tot B)`. -/
theorem symTensorProd_smul_right {n d₁ d₂ : ℕ} (c : ℝ)
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd A (c • B) = c • symTensorProd A B := by
  ext γ δ
  simp only [symTensorProd_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_ite,
    mul_zero, Finset.mul_sum]

/-- The symmetrizing summation projection matrix `P` mapping pairs `(α₁, α₂)` of multi-indices of
degrees `(d₁, d₂)` to `α₁ + α₂` of degree `d₁ + d₂`. -/
noncomputable def symSumProj (n d₁ d₂ : ℕ) :
    Matrix (HomIndex n (d₁ + d₂)) (HomIndex n d₁ × HomIndex n d₂) ℝ :=
  Matrix.of fun γ p ↦ if p.1.1 + p.2.1 = γ.1 then 1 else 0

/-- Congruence representation `A \tot B = P (A ⊗ₖ B) Pᵀ`. -/
theorem symTensorProd_eq_proj_mul_kronecker {n d₁ d₂ : ℕ}
    (A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ)
    (B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ) :
    symTensorProd A B = symSumProj n d₁ d₂ * (A ⊗ₖ B) * (symSumProj n d₁ d₂)ᵀ := by
  ext γ δ
  simp only [symTensorProd_apply, symSumProj, Matrix.mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [sum_quad_swap]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦
    Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
  by_cases h1 : α₁.1 + α₂.1 = γ.1
  · by_cases h2 : β₁.1 + β₂.1 = δ.1
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- **Lemma 1**: if `A` and `B` are positive semidefinite, then
their symmetric tensor product `A \tot B` is positive semidefinite. -/
theorem posSemidef_symTensorProd {n d₁ d₂ : ℕ}
    {A : Matrix (HomIndex n d₁) (HomIndex n d₁) ℝ}
    {B : Matrix (HomIndex n d₂) (HomIndex n d₂) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (symTensorProd A B).PosSemidef := by
  rw [symTensorProd_eq_proj_mul_kronecker]
  have hkron : (A ⊗ₖ B).PosSemidef := hA.kronecker hB
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hkron.mul_mul_conjTranspose_same (symSumProj n d₁ d₂)

end SymTensorProd

end Papers.arxiv_2407_20200
