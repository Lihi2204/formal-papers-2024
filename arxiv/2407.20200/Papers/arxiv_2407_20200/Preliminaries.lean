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

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogeneous Polynomials, Induced Matrix Actions, Gram Matrices, and Harmonic Decomposition

This module formalizes the foundational definitions and properties from Section 2 of
Mitchell Tong Harris, *The structure of Gram matrices of sum of squares polynomials with
restricted harmonic support* (`arXiv:2407.20200`), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers:

1. **Monomial bases and induced matrices**: the canonical multi-index type `HomIndex n d` of
   degree-`d` exponents in `n` variables, the unscaled monomial lift `monomialLift n d x`, the
   multinomial-scaled monomial lift `scaledMonomialLift n d x`, the diagonal scaling matrix
   `scaleDiag n d`, and the induced matrix `inducedMatrix n d A` satisfying
   `A^{[d]} x^{[d]} = (A x)^{[d]}`.
2. **Homogeneous Gram matrices and sums of squares**: `homGramPoly Q` representing
   `x^{[d]}ᵀ Q x^{[d]}`, congruence equivariance `linearSubst A (homGramPoly Q) =
   homGramPoly (A^{[d]}ᵀ * Q * A^{[d]})`, preservation of positive semidefiniteness, and the
   equivalence between `IsSumSq p`, `IsHomogeneousSOS n d p`, and existence of a positive
   semidefinite Gram matrix `Q` for homogeneous forms `p` of degree `2 * d`.
3. **Harmonic decomposition and orthogonal invariance**: the decomposition of `F(n, 2d)` into
   harmonic subspaces `H_{n, 2j} ‖x‖^{2(d - j)}` and invariance of `H_{n, k}` under `O(n, ℝ)`.

## Main declarations

- `Papers.arxiv_2407_20200.HomIndex`, `Papers.arxiv_2407_20200.card_homIndex`
- `Papers.arxiv_2407_20200.monomialLift`, `Papers.arxiv_2407_20200.scaledMonomialLift`,
  `Papers.arxiv_2407_20200.scaleDiag`, `Papers.arxiv_2407_20200.scaledMonomialLift_eq_mulVec`
- `Papers.arxiv_2407_20200.inducedMatrix`,
  `Papers.arxiv_2407_20200.inducedMatrix_mulVec_monomialLift`,
  `Papers.arxiv_2407_20200.eval_linearSubst_eq_dotProduct`,
  `Papers.arxiv_2407_20200.inducedMatrix_one`, `Papers.arxiv_2407_20200.inducedMatrix_mul`
- `Papers.arxiv_2407_20200.homGramPoly`, `Papers.arxiv_2407_20200.eval_homGramPoly`,
  `Papers.arxiv_2407_20200.linearSubst_homGramPoly`,
  `Papers.arxiv_2407_20200.posSemidef_congr_inducedMatrix`,
  `Papers.arxiv_2407_20200.IsHomogeneousSOS`,
  `Papers.arxiv_2407_20200.isHomogeneousSOS_iff_exists_posSemidef`,
  `Papers.arxiv_2407_20200.isSumSq_iff_isHomogeneousSOS`
- `Papers.arxiv_2407_20200.harmonicComponentSpace`,
  `Papers.arxiv_2407_20200.harmonic_decomposition_even_degree`,
  `Papers.arxiv_2407_20200.orthogonalGroup_mem_harmonicSubmodule`

## Source correspondence

Corresponds to `output.tex`, Section 2:
- Section 2.1.1 (unscaled & scaled monomial lifts `x^{[d]}`, induced matrix `A^{[d]}`,
  Eq. (1)): `HomIndex`, `monomialLift`, `scaledMonomialLift`, `scaleDiag`,
  `inducedMatrix`, `inducedMatrix_mulVec_monomialLift`, `eval_linearSubst_eq_dotProduct`.
- Section 2.1.2 (SOS & Gram matrices, Eq. (2), Eq. (3)):
  `homGramPoly`, `eval_homGramPoly`, `linearSubst_homGramPoly`,
  `posSemidef_congr_inducedMatrix`, `IsHomogeneousSOS`,
  `isHomogeneousSOS_iff_exists_posSemidef`, `isSumSq_iff_isHomogeneousSOS`.
- Section 2.2.1 (Harmonic decomposition & orthogonal invariance): `harmonicComponentSpace`,
  `harmonic_decomposition_even_degree`, `orthogonalGroup_mem_harmonicSubmodule`.

## Formalization Notes

In Eq. (1) (`output.tex:56`), `p(A x)` is written as
`vᵀ A^{[d]ᵀ} x^{[d]} = (A^{[d]} v)ᵀ x^{[d]}` where `A^{[d]} x^{[d]} = (A x)^{[d]}`; the
transposed matrix acting on coefficients is `A^{[d]ᵀ} v`, as proved in
`eval_linearSubst_eq_dotProduct` (whereas `A^{[d]ᵀ} Q A^{[d]}` in Eq. (3) is exact).
-/

public section

open MvPolynomial Matrix
open scoped BigOperators

namespace Papers.arxiv_2407_20200

/-! ### 1. Homogeneous Multi-Indices, Monomial Lifts, and Induced Matrices -/

section MonomialLift

/-- Multi-indices `α : Fin n →₀ ℕ` of exact total degree `d`, indexing the canonical monomial
basis of `n`-ary `d`-forms `F(n, d)`. -/
abbrev HomIndex (n d : ℕ) := {α : Fin n →₀ ℕ // α.degree = d}

/-- Finiteness of `HomIndex n d`. -/
noncomputable instance instFintypeHomIndex (n d : ℕ) : Fintype (HomIndex n d) :=
  (Finsupp.finite_of_degree_eq d).fintype

/-- The number of monomials of exact degree `d` in `n` variables is `n.multichoose d`
(equal to `(n + d - 1).choose d`). -/
theorem card_homIndex (n d : ℕ) : Fintype.card (HomIndex n d) = n.multichoose d := by
  classical
  have h1 := TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin n) ℝ d
  have h2 := TauCeti.finrank_homogeneousSubmodule (Fin n) ℝ d
  rw [Fintype.card_fin] at h1
  rw [← Nat.card_eq_fintype_card, ← h1, h2]
  rfl

/-- The unscaled monomial lift `x^{[d]} : HomIndex n d → ℝ` sending `α` to `∏ i, x i ^ α i`. -/
@[expose] noncomputable def monomialLift (n d : ℕ) (x : Fin n → ℝ) : HomIndex n d → ℝ :=
  fun α ↦ ∏ i : Fin n, x i ^ α.1 i

/-- Definitional formula for `monomialLift`. -/
theorem monomialLift_def (n d : ℕ) (x : Fin n → ℝ) :
    monomialLift n d x = fun α ↦ ∏ i : Fin n, x i ^ α.1 i := rfl

/-- Entry evaluation of `monomialLift`. -/
@[simp, grind =] lemma monomialLift_apply (n d : ℕ) (x : Fin n → ℝ) (α : HomIndex n d) :
    monomialLift n d x α = ∏ i : Fin n, x i ^ α.1 i := rfl

/-- Evaluating the monomial `X^α` at `x` gives `monomialLift n d x α`. -/
theorem eval_monomial_eq_monomialLift {n d : ℕ} (x : Fin n → ℝ) (α : HomIndex n d) :
    eval x (monomial α.1 (1 : ℝ)) = monomialLift n d x α := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Multiplying two entries of `monomialLift` corresponds to adding multi-indices. -/
theorem monomialLift_mul_monomialLift {n d₁ d₂ : ℕ} (x : Fin n → ℝ)
    (α : HomIndex n d₁) (β : HomIndex n d₂) :
    monomialLift n d₁ x α * monomialLift n d₂ x β =
      monomialLift n (d₁ + d₂) x ⟨α.1 + β.1, by simp [α.2, β.2]⟩ := by
  simp only [monomialLift_apply, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The scaled monomial lift `\tilde{x}^{[d]}` whose `α`-entry is `√(α!) * x^α`, where
`α! = Finsupp.multinomial α` is the multinomial coefficient `(∑ᵢ αᵢ)! / ∏ᵢ (αᵢ!)`. -/
@[expose] noncomputable def scaledMonomialLift (n d : ℕ) (x : Fin n → ℝ) : HomIndex n d → ℝ :=
  fun α ↦ Real.sqrt (Finsupp.multinomial α.1 : ℝ) * monomialLift n d x α

/-- Definitional formula for `scaledMonomialLift`. -/
theorem scaledMonomialLift_def (n d : ℕ) (x : Fin n → ℝ) :
    scaledMonomialLift n d x =
      fun α ↦ Real.sqrt (Finsupp.multinomial α.1 : ℝ) * monomialLift n d x α := rfl

/-- Entry evaluation of `scaledMonomialLift`. -/
@[simp, grind =] lemma scaledMonomialLift_apply (n d : ℕ) (x : Fin n → ℝ) (α : HomIndex n d) :
    scaledMonomialLift n d x α =
      Real.sqrt (Finsupp.multinomial α.1 : ℝ) * monomialLift n d x α := rfl

/-- The diagonal conversion matrix `D` with diagonal entries `√(α!)` relating the unscaled and
scaled monomial bases. -/
@[expose] noncomputable def scaleDiag (n d : ℕ) : Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  diagonal fun α ↦ Real.sqrt (Finsupp.multinomial α.1 : ℝ)

/-- Definitional formula for `scaleDiag`. -/
theorem scaleDiag_def (n d : ℕ) :
    scaleDiag n d = diagonal fun α ↦ Real.sqrt (Finsupp.multinomial α.1 : ℝ) := rfl

/-- Multiplying the unscaled monomial lift by `scaleDiag n d` yields `scaledMonomialLift n d`. -/
theorem scaledMonomialLift_eq_mulVec (n d : ℕ) (x : Fin n → ℝ) :
    scaledMonomialLift n d x = (scaleDiag n d).mulVec (monomialLift n d x) := by
  ext α
  simp [scaleDiag, mulVec_diagonal]

/-- Every diagonal entry of `scaleDiag n d` is strictly positive. -/
theorem scaleDiag_diag_pos (n d : ℕ) (α : HomIndex n d) :
    0 < Real.sqrt (Finsupp.multinomial α.1 : ℝ) := by
  refine Real.sqrt_pos.mpr ?_
  rw [Finsupp.multinomial_eq]
  exact_mod_cast Nat.multinomial_pos (s := α.1.support) (f := α.1)

/-- The inverse diagonal scaling matrix with diagonal entries `(√(α!))⁻¹`. -/
@[expose] noncomputable def scaleDiagInv (n d : ℕ) : Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  diagonal fun α ↦ (Real.sqrt (Finsupp.multinomial α.1 : ℝ))⁻¹

/-- Definitional formula for `scaleDiagInv`. -/
theorem scaleDiagInv_def (n d : ℕ) :
    scaleDiagInv n d = diagonal fun α ↦ (Real.sqrt (Finsupp.multinomial α.1 : ℝ))⁻¹ := rfl

/-- `scaleDiag n d * scaleDiagInv n d = 1`. -/
theorem scaleDiag_mul_scaleDiagInv (n d : ℕ) :
    scaleDiag n d * scaleDiagInv n d = 1 := by
  ext α β
  simp only [scaleDiag, scaleDiagInv, diagonal_mul_diagonal, diagonal_apply]
  split_ifs with h
  · subst h
    rw [Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (scaleDiag_diag_pos n d α).ne'
  · rw [Matrix.one_apply_ne h]

/-- `scaleDiagInv n d * scaleDiag n d = 1`. -/
theorem scaleDiagInv_mul_scaleDiag (n d : ℕ) :
    scaleDiagInv n d * scaleDiag n d = 1 := by
  ext α β
  simp only [scaleDiag, scaleDiagInv, diagonal_mul_diagonal, diagonal_apply]
  split_ifs with h
  · subst h
    rw [Matrix.one_apply_eq]
    exact inv_mul_cancel₀ (scaleDiag_diag_pos n d α).ne'
  · rw [Matrix.one_apply_ne h]

/-- The induced matrix `A^{[d]}` of an `n × n` matrix `A` on `HomIndex n d` in the unscaled
monomial basis, defined so that `A^{[d]} x^{[d]} = (A x)^{[d]}` for all `x ∈ ℝⁿ`. -/
@[expose] noncomputable def inducedMatrix (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  Matrix.of fun α β ↦ (linearSubst A (monomial α.1 (1 : ℝ))).coeff β.1

/-- Definitional formula for `inducedMatrix`. -/
theorem inducedMatrix_def (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatrix n d A =
      Matrix.of fun α β ↦ (linearSubst A (monomial α.1 (1 : ℝ))).coeff β.1 := rfl

/-- Entry `(α, β)` of `inducedMatrix n d A`. -/
@[simp, grind =] lemma inducedMatrix_apply (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (α β : HomIndex n d) :
    inducedMatrix n d A α β = (linearSubst A (monomial α.1 (1 : ℝ))).coeff β.1 := rfl

private lemma eq_sum_homIndex_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) :
    p = ∑ β : HomIndex n d, C (p.coeff β.1) * monomial β.1 1 := by
  classical
  have hsub : p.support ⊆
      (Finset.univ : Finset (HomIndex n d)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro s hs
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hs)
    exact Finset.mem_map.mpr ⟨⟨s, hdeg⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ s ∈ p.support, monomial s (p.coeff s) := p.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset (HomIndex n d)).map ⟨Subtype.val, Subtype.val_injective⟩,
          monomial s (p.coeff s) := by
        refine Finset.sum_subset hsub fun s _ hs ↦ ?_
        rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ β : HomIndex n d, C (p.coeff β.1) * monomial β.1 1 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp [C_mul_monomial]

/-- **Fundamental lifting property (`A^{[d]} x^{[d]} = (A x)^{[d]}`)**: multiplying the unscaled
monomial vector `x^{[d]}` on the left by `inducedMatrix n d A` equals `(A *ᵥ x)^{[d]}`. -/
theorem inducedMatrix_mulVec_monomialLift (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (inducedMatrix n d A).mulVec (monomialLift n d x) = monomialLift n d (A.mulVec x) := by
  ext α
  have hhom : (linearSubst A (monomial α.1 (1 : ℝ))).IsHomogeneous d :=
    (isHomogeneous_monomial (1 : ℝ) α.2).linearSubst A
  calc ((inducedMatrix n d A).mulVec (monomialLift n d x)) α
      = ∑ β : HomIndex n d,
          (linearSubst A (monomial α.1 (1 : ℝ))).coeff β.1 * monomialLift n d x β := rfl
    _ = eval x (∑ β : HomIndex n d,
          C ((linearSubst A (monomial α.1 (1 : ℝ))).coeff β.1) * monomial β.1 1) := by
        simp only [map_sum, map_mul, eval_C, eval_monomial_eq_monomialLift]
    _ = eval x (linearSubst A (monomial α.1 (1 : ℝ))) := by
        rw [← eq_sum_homIndex_of_isHomogeneous hhom]
    _ = eval (A.mulVec x) (monomial α.1 (1 : ℝ)) := eval_linearSubst A x _
    _ = monomialLift n d (A.mulVec x) α := eval_monomial_eq_monomialLift _ α

/-- Evaluating a degree-`d` homogeneous polynomial `p` at `x` equals `v ⬝ᵥ x^{[d]}` for its
coefficient vector `v α = p.coeff α.1`, and evaluating `p` at `A *ᵥ x` equals
`(A^{[d]}ᵀ *ᵥ v) ⬝ᵥ x^{[d]}`. -/
theorem eval_linearSubst_eq_dotProduct {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (x : Fin n → ℝ) :
    eval x (linearSubst A p) =
      dotProduct ((inducedMatrix n d A)ᵀ.mulVec fun α : HomIndex n d ↦ p.coeff α.1)
        (monomialLift n d x) := by
  have hp_eq (y : Fin n → ℝ) :
      eval y p = dotProduct (fun α : HomIndex n d ↦ p.coeff α.1) (monomialLift n d y) := by
    conv_lhs => rw [eq_sum_homIndex_of_isHomogeneous hp]
    simp [dotProduct, eval_monomial_eq_monomialLift]
  rw [eval_linearSubst, hp_eq (A.mulVec x), ← inducedMatrix_mulVec_monomialLift,
    dotProduct_mulVec, ← mulVec_transpose]

/-- The induced matrix of the `n × n` identity matrix is the identity matrix. -/
@[simp] theorem inducedMatrix_one (n d : ℕ) :
    inducedMatrix n d (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext α β
  simp only [inducedMatrix_apply, linearSubst_one, AlgHom.coe_id, id_eq, coeff_monomial,
    Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · have hval : α.1 ≠ β.1 := fun h' ↦ h (Subtype.ext h')
    simp [hval, h]

/-- Functoriality of the induced matrix: `(A * B)^{[d]} = A^{[d]} * B^{[d]}`. -/
theorem inducedMatrix_mul (n d : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    inducedMatrix n d (A * B) = inducedMatrix n d A * inducedMatrix n d B := by
  ext α γ
  have hhom : (linearSubst A (monomial α.1 (1 : ℝ))).IsHomogeneous d :=
    (isHomogeneous_monomial (1 : ℝ) α.2).linearSubst A
  simp only [inducedMatrix_apply, Matrix.mul_apply, linearSubst_mul_apply]
  conv_lhs => rw [eq_sum_homIndex_of_isHomogeneous hhom]
  simp only [map_sum, map_mul, algHom_C, algebraMap_eq, coeff_sum, coeff_C_mul]

/-- The induced matrix `\tilde{A}^{[d]} = D A^{[d]} D⁻¹` in the scaled monomial basis. -/
@[expose] noncomputable def scaledInducedMatrix (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (HomIndex n d) (HomIndex n d) ℝ :=
  scaleDiag n d * inducedMatrix n d A * scaleDiagInv n d

/-- Definitional formula for `scaledInducedMatrix`. -/
theorem scaledInducedMatrix_def (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledInducedMatrix n d A = scaleDiag n d * inducedMatrix n d A * scaleDiagInv n d := rfl

/-- Lifting compatibility in the scaled monomial basis: `\tilde{A}^{[d]} \tilde{x}^{[d]} =
\tilde{(A x)}^{[d]}`. -/
theorem scaledInducedMatrix_mulVec_scaledMonomialLift (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (scaledInducedMatrix n d A).mulVec (scaledMonomialLift n d x) =
      scaledMonomialLift n d (A.mulVec x) := by
  rw [scaledInducedMatrix, scaledMonomialLift_eq_mulVec, Matrix.mulVec_mulVec,
    mul_assoc (scaleDiag n d * inducedMatrix n d A), scaleDiagInv_mul_scaleDiag, mul_one,
    ← Matrix.mulVec_mulVec, inducedMatrix_mulVec_monomialLift, ← scaledMonomialLift_eq_mulVec]

end MonomialLift

/-! ### 2. Homogeneous Gram Matrices and Sums of Squares -/

section HomogeneousGram

/-- The degree-`2d` homogeneous polynomial `∑ α β, Q α β * X^(α + β)` represented by a Gram
matrix `Q : Matrix (HomIndex n d) (HomIndex n d) ℝ` in the unscaled monomial basis. -/
@[expose] noncomputable def homGramPoly {n d : ℕ}
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α : HomIndex n d, ∑ β : HomIndex n d, C (Q α β) * monomial (α.1 + β.1) 1

/-- Definitional formula for `homGramPoly`. -/
theorem homGramPoly_def {n d : ℕ}
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    homGramPoly Q =
      ∑ α : HomIndex n d, ∑ β : HomIndex n d, C (Q α β) * monomial (α.1 + β.1) 1 := rfl

/-- `homGramPoly 0 = 0`. -/
@[simp] theorem homGramPoly_zero (n d : ℕ) :
    homGramPoly (0 : Matrix (HomIndex n d) (HomIndex n d) ℝ) = 0 := by
  simp [homGramPoly_def]

/-- `homGramPoly` is additive. -/
@[simp] theorem homGramPoly_add {n d : ℕ}
    (Q₁ Q₂ : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    homGramPoly (Q₁ + Q₂) = homGramPoly Q₁ + homGramPoly Q₂ := by
  simp only [homGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `homGramPoly` respects scalar multiplication. -/
@[simp] theorem homGramPoly_smul {n d : ℕ} (c : ℝ)
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    homGramPoly (c • Q) = c • homGramPoly Q := by
  simp only [homGramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `homGramPoly` commutes with finite sums. -/
theorem homGramPoly_sum {ι : Type*} {n d : ℕ} (s : Finset ι)
    (Q : ι → Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    homGramPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, homGramPoly (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, homGramPoly_add, ih, Finset.sum_insert ha]

/-- `homGramPoly Qᵀ = homGramPoly Q`. -/
@[simp] theorem homGramPoly_transpose {n d : ℕ}
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    homGramPoly Qᵀ = homGramPoly Q := by
  simp only [homGramPoly_def, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [add_comm β.1 α.1]

/-- Every `homGramPoly Q` is homogeneous of degree `2 * d`. -/
theorem homGramPoly_isHomogeneous {n d : ℕ}
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    (homGramPoly Q).IsHomogeneous (2 * d) := by
  rw [homGramPoly_def]
  refine IsHomogeneous.sum _ _ _ fun α _ ↦ IsHomogeneous.sum _ _ _ fun β _ ↦ ?_
  have hdeg : (α.1 + β.1).degree = 2 * d := by
    rw [map_add, α.2, β.2, two_mul]
  simpa only [C_mul_monomial, mul_one] using isHomogeneous_monomial (Q α β) hdeg

/-- Pointwise evaluation `eval x (homGramPoly Q) = x^{[d]}ᵀ Q x^{[d]}`. -/
theorem eval_homGramPoly {n d : ℕ}
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) (x : Fin n → ℝ) :
    eval x (homGramPoly Q) = dotProduct (monomialLift n d x) (Q.mulVec (monomialLift n d x)) := by
  simp only [homGramPoly_def, map_sum, map_mul, eval_C, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hev := eval_monomial_eq_monomialLift x (⟨α.1 + β.1, by simp [α.2, β.2]⟩ : HomIndex n (d + d))
  rw [hev, ← monomialLift_mul_monomialLift]
  ring

/-- The Gram polynomial of a rank-one matrix `c cᵀ` is the square of the degree-`d` form with
coefficient vector `c`. -/
theorem homGramPoly_vecMulVec {n d : ℕ} (c : HomIndex n d → ℝ) :
    homGramPoly (vecMulVec c c) = (∑ α : HomIndex n d, C (c α) * monomial α.1 1) ^ 2 := by
  rw [homGramPoly_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [vecMulVec_apply, map_mul]
  calc C (c α) * C (c β) * monomial (α.1 + β.1) (1 : ℝ)
      = C (c α) * C (c β) * (monomial α.1 1 * monomial β.1 1) := by
          rw [monomial_mul_monomial, one_mul]
    _ = C (c α) * monomial α.1 1 * (C (c β) * monomial β.1 1) := by ring

/-- **Gram matrix equivariance**: if `Q` is a Gram matrix
for `p`, then `A^{[d]}ᵀ * Q * A^{[d]}` is a Gram matrix for `p(A x)` (`linearSubst A p`). -/
theorem linearSubst_homGramPoly {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (HomIndex n d) (HomIndex n d) ℝ) :
    linearSubst A (homGramPoly Q) =
      homGramPoly ((inducedMatrix n d A)ᵀ * Q * inducedMatrix n d A) := by
  have hmon (α β : HomIndex n d) :
      linearSubst A (monomial (α.1 + β.1) (1 : ℝ)) =
        ∑ γ : HomIndex n d, ∑ δ : HomIndex n d,
          C (inducedMatrix n d A α γ * inducedMatrix n d A β δ) * monomial (γ.1 + δ.1) 1 := by
    have hsplit : monomial (α.1 + β.1) (1 : ℝ) = monomial α.1 1 * monomial β.1 1 := by
      rw [monomial_mul_monomial, one_mul]
    have hhomα : (linearSubst A (monomial α.1 (1 : ℝ))).IsHomogeneous d :=
      (isHomogeneous_monomial (1 : ℝ) α.2).linearSubst A
    have hhomβ : (linearSubst A (monomial β.1 (1 : ℝ))).IsHomogeneous d :=
      (isHomogeneous_monomial (1 : ℝ) β.2).linearSubst A
    rw [hsplit, map_mul, eq_sum_homIndex_of_isHomogeneous hhomα,
      eq_sum_homIndex_of_isHomogeneous hhomβ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← mul_assoc, mul_assoc (C _), mul_comm (monomial γ.1 1), ← mul_assoc, ← map_mul,
      mul_assoc, monomial_mul_monomial, one_mul, inducedMatrix_apply, inducedMatrix_apply]
  have hlhs :
      linearSubst A (homGramPoly Q) =
        ∑ γ : HomIndex n d, ∑ δ : HomIndex n d, ∑ α : HomIndex n d, ∑ β : HomIndex n d,
          C (Q α β * inducedMatrix n d A α γ * inducedMatrix n d A β δ) *
            monomial (γ.1 + δ.1) 1 := by
    rw [homGramPoly_def, map_sum]
    conv_lhs =>
      arg 2; ext α
      rw [map_sum]
      arg 2; ext β
      rw [map_mul, algHom_C, algebraMap_eq, hmon, Finset.mul_sum]
      arg 2; ext γ
      rw [Finset.mul_sum]
      arg 2; ext δ
      rw [← mul_assoc, ← map_mul, ← mul_assoc]
    -- Move `γ` past `β`, then past `α`:
    conv_lhs =>
      arg 2; ext α
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    -- Now outer is `γ`, then `α`, then `β`, then `δ`; move `δ` past `β`, then past `α`:
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    conv_lhs =>
      arg 2; ext α
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hrhs :
      homGramPoly ((inducedMatrix n d A)ᵀ * Q * inducedMatrix n d A) =
        ∑ γ : HomIndex n d, ∑ δ : HomIndex n d, ∑ α : HomIndex n d, ∑ β : HomIndex n d,
          C (Q α β * inducedMatrix n d A α γ * inducedMatrix n d A β δ) *
            monomial (γ.1 + δ.1) 1 := by
    rw [homGramPoly_def]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    exact congrArg (fun x ↦ C (x * inducedMatrix n d A β δ)) (mul_comm _ _)
  rw [hlhs, hrhs]

/-- Congruence by `inducedMatrix n d A` preserves positive semidefiniteness. -/
theorem posSemidef_congr_inducedMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (HomIndex n d) (HomIndex n d) ℝ} (hQ : Q.PosSemidef) :
    ((inducedMatrix n d A)ᵀ * Q * inducedMatrix n d A).PosSemidef := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    hQ.conjTranspose_mul_mul_same (inducedMatrix n d A)

/-- A homogeneous polynomial `p` of degree `2d` in `n` variables is a *homogeneous sum of squares*
if `p = ∑ j, (q j)^2` for finitely many degree-`d` homogeneous polynomials `q j`. -/
@[expose] def IsHomogeneousSOS (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (J : ℕ) (q : Fin J → MvPolynomial (Fin n) ℝ),
    (∀ j, (q j).IsHomogeneous d) ∧ p = ∑ j, q j ^ 2

/-- Definitional formula for `IsHomogeneousSOS`. -/
theorem isHomogeneousSOS_def (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsHomogeneousSOS n d p =
      (∃ (J : ℕ) (q : Fin J → MvPolynomial (Fin n) ℝ),
        (∀ j, (q j).IsHomogeneous d) ∧ p = ∑ j, q j ^ 2) := rfl

private lemma posSemidef_finset_sum {ι m : Type*} {s : Finset ι}
    {A : ι → Matrix m m ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- **Homogeneous Gram-Matrix Characterization**: `p` is a homogeneous sum of squares of degree
`2d` if and only if `p = homGramPoly Q` for some positive semidefinite matrix `Q`. -/
theorem isHomogeneousSOS_iff_exists_posSemidef {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsHomogeneousSOS n d p ↔
      ∃ Q : Matrix (HomIndex n d) (HomIndex n d) ℝ, Q.PosSemidef ∧ homGramPoly Q = p := by
  constructor
  · rintro ⟨J, q, hdeg, rfl⟩
    let c : Fin J → HomIndex n d → ℝ := fun j α ↦ (q j).coeff α.1
    refine ⟨∑ j : Fin J, vecMulVec (c j) (c j), posSemidef_finset_sum fun j _ ↦ ?_, ?_⟩
    · simpa only [star_trivial] using posSemidef_vecMulVec_self_star (c j)
    · rw [homGramPoly_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [homGramPoly_vecMulVec, ← eq_sum_homIndex_of_isHomogeneous (hdeg j)]
  · rintro ⟨Q, hQ, rfl⟩
    classical
    open scoped MatrixOrder in
    let R := CFC.sqrt Q
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
    have hR_symm : ∀ α γ, R α γ = R γ α := fun α γ ↦ by
      have := congrFun (congrFun hR_psd.isHermitian γ) α
      simpa only [conjTranspose_apply, star_trivial] using this
    have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    have hQ_eq : Q = ∑ γ : HomIndex n d, vecMulVec (fun α ↦ R γ α) (fun α ↦ R γ α) := by
      ext α β
      rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [vecMulVec_apply, hR_symm α γ]
    let e := Fintype.equivFin (HomIndex n d)
    refine ⟨Fintype.card (HomIndex n d),
      fun j ↦ ∑ α : HomIndex n d, C (R (e.symm j) α) * monomial α.1 1, fun j ↦ ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
      simpa only [C_mul_monomial, mul_one] using isHomogeneous_monomial (R (e.symm j) α) α.2
    · rw [hQ_eq, homGramPoly_sum]
      conv_lhs =>
        arg 2
        ext γ
        rw [homGramPoly_vecMulVec]
      exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

/-- Every homogeneous sum of squares satisfies Mathlib's `IsSumSq`. -/
theorem IsHomogeneousSOS.isSumSq {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsHomogeneousSOS n d p) : IsSumSq p := by
  obtain ⟨_, q, -, rfl⟩ := hp
  exact IsSumSq.sum_sq Finset.univ q

private lemma eq_sum_homogeneousComponent_of_le {n B : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (hg : g.totalDegree ≤ B) :
    g = ∑ s ∈ Finset.range (B + 1), homogeneousComponent s g := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hg)) fun s _ hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  exact homogeneousComponent_eq_zero s g (by omega)

private lemma homogeneousComponent_two_mul_sq_of_upper {n r B : ℕ} (hrB : r ≤ B)
    (g : MvPolynomial (Fin n) ℝ) (hg : g.totalDegree ≤ B)
    (hup : ∀ s > r, homogeneousComponent s g = 0) :
    homogeneousComponent (2 * r) (g ^ 2) = homogeneousComponent r g ^ 2 := by
  have hg_split : g = ∑ s ∈ Finset.range (r + 1), homogeneousComponent s g := by
    conv_lhs => rw [eq_sum_homogeneousComponent_of_le g hg]
    refine (Finset.sum_subset (f := fun s ↦ homogeneousComponent s g)
      (Finset.range_mono (Nat.succ_le_succ hrB)) fun s _ hs ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hs
    exact hup s (by omega)
  have hr_mem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  calc homogeneousComponent (2 * r) (g ^ 2)
      = homogeneousComponent (2 * r)
          ((∑ s ∈ Finset.range (r + 1), homogeneousComponent s g) ^ 2) := by
          rw [← hg_split]
    _ = ∑ a ∈ Finset.range (r + 1), homogeneousComponent (2 * r)
          (homogeneousComponent a g * ∑ b ∈ Finset.range (r + 1), homogeneousComponent b g) := by
          rw [sq, Finset.sum_mul, map_sum]
    _ = homogeneousComponent r g ^ 2 := by
          rw [Finset.sum_eq_single r]
          · simp_rw [Finset.mul_sum, map_sum]
            rw [Finset.sum_eq_single r]
            · have hsq : homogeneousComponent r g * homogeneousComponent r g =
                  homogeneousComponent r g ^ 2 := (sq _).symm
              rw [hsq, homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous r g).pow 2)]
              simp [show 2 * r = r * 2 by omega]
            · intro b hb hbr
              rw [Finset.mem_range] at hb
              have hhom :
                  (homogeneousComponent r g * homogeneousComponent b g).IsHomogeneous (r + b) :=
                (homogeneousComponent_isHomogeneous r g).mul
                  (homogeneousComponent_isHomogeneous b g)
              rw [homogeneousComponent_of_mem hhom]
              simp [show 2 * r ≠ r + b by omega]
            · intro h; exact False.elim (h hr_mem)
          · intro a ha har
            rw [Finset.mem_range] at ha
            simp_rw [Finset.mul_sum, map_sum]
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            rw [Finset.mem_range] at hb
            have hhom :
                (homogeneousComponent a g * homogeneousComponent b g).IsHomogeneous (a + b) :=
              (homogeneousComponent_isHomogeneous a g).mul (homogeneousComponent_isHomogeneous b g)
            rw [homogeneousComponent_of_mem hhom]
            simp [show 2 * r ≠ a + b by omega]
          · intro h; exact False.elim (h hr_mem)

private lemma homogeneousComponent_two_mul_sq_of_lower {n r B : ℕ} (hrB : r ≤ B)
    (g : MvPolynomial (Fin n) ℝ) (hg : g.totalDegree ≤ B)
    (hlow : ∀ s < r, homogeneousComponent s g = 0) :
    homogeneousComponent (2 * r) (g ^ 2) = homogeneousComponent r g ^ 2 := by
  conv_lhs => rw [eq_sum_homogeneousComponent_of_le g hg, sq, Finset.sum_mul, map_sum]
  have hr_mem : r ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single r]
  · simp_rw [Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_single r]
    · have hsq : homogeneousComponent r g * homogeneousComponent r g =
          homogeneousComponent r g ^ 2 := (sq _).symm
      rw [hsq, homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous r g).pow 2)]
      simp [show 2 * r = r * 2 by omega]
    · intro b hb hbr
      rw [Finset.mem_range] at hb
      by_cases hlt : b < r
      · rw [hlow b hlt, mul_zero, map_zero]
      · have hhom : (homogeneousComponent r g * homogeneousComponent b g).IsHomogeneous (r + b) :=
          (homogeneousComponent_isHomogeneous r g).mul (homogeneousComponent_isHomogeneous b g)
        rw [homogeneousComponent_of_mem hhom]
        simp [show 2 * r ≠ r + b by omega]
    · intro h; exact False.elim (h hr_mem)
  · intro a ha har
    rw [Finset.mem_range] at ha
    simp_rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    by_cases halt : a < r
    · rw [hlow a halt, zero_mul, map_zero]
    · by_cases hblt : b < r
      · rw [hlow b hblt, mul_zero, map_zero]
      · have hhom : (homogeneousComponent a g * homogeneousComponent b g).IsHomogeneous (a + b) :=
          (homogeneousComponent_isHomogeneous a g).mul (homogeneousComponent_isHomogeneous b g)
        rw [homogeneousComponent_of_mem hhom]
        simp [show 2 * r ≠ a + b by omega]
  · intro h; exact False.elim (h hr_mem)

/-- Over `ℝ`, if `p` is homogeneous of degree `2 * d` and `IsSumSq p`, then `p` is a
homogeneous sum of squares of degree-`d` forms (`IsHomogeneousSOS n d p`). -/
theorem isSumSq_iff_isHomogeneousSOS {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (2 * d)) :
    IsSumSq p ↔ IsHomogeneousSOS n d p := by
  refine ⟨fun hsq ↦ ?_, IsHomogeneousSOS.isSumSq⟩
  obtain ⟨B, k, f, hdeg, hp_eq⟩ :=
    Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hsq
  have hvanish_aux :
      ∀ (t r : ℕ) (j : Fin k), d < r → B + 1 - r ≤ t → homogeneousComponent r (f j) = 0 := by
    intro t
    induction t with
    | zero =>
      intro r j _ htr
      have hBr : B < r := by omega
      exact homogeneousComponent_eq_zero r (f j) ((hdeg j).trans_lt hBr)
    | succ t ih =>
      intro r j hr htr
      by_cases hrB : B < r
      · exact homogeneousComponent_eq_zero r (f j) ((hdeg j).trans_lt hrB)
      have hcomp_sum : ∑ i : Fin k, homogeneousComponent r (f i) ^ 2 = 0 := by
        have hp_comp : homogeneousComponent (2 * r) p = 0 := by
          rw [homogeneousComponent_of_mem hp]
          simp [show 2 * r ≠ 2 * d by omega]
        rw [← hp_comp, hp_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Eq.symm ?_
        exact homogeneousComponent_two_mul_sq_of_upper (by omega) (f i) (hdeg i)
          fun s hs ↦ ih s i (by omega) (by omega)
      refine MvPolynomial.funext fun x ↦ ?_
      have hev := congrArg (eval x) hcomp_sum
      simp only [map_sum, map_pow, map_zero] at hev
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev j
        (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hterm
  have hvanish : ∀ (r : ℕ) (j : Fin k), d < r → homogeneousComponent r (f j) = 0 :=
    fun r j hr ↦ hvanish_aux (B + 1 - r) r j hr le_rfl
  have hlow : ∀ (r : ℕ) (j : Fin k), r < d → homogeneousComponent r (f j) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro j hr
    by_cases hrB : B < r
    · exact homogeneousComponent_eq_zero r (f j) ((hdeg j).trans_lt hrB)
    have hcomp_sum : ∑ i : Fin k, homogeneousComponent r (f i) ^ 2 = 0 := by
      have hp_comp : homogeneousComponent (2 * r) p = 0 := by
        rw [homogeneousComponent_of_mem hp]
        simp [show 2 * r ≠ 2 * d by omega]
      rw [← hp_comp, hp_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Eq.symm ?_
      exact homogeneousComponent_two_mul_sq_of_lower (by omega) (f i) (hdeg i)
        fun s hs ↦ ih s hs i (by omega)
    refine MvPolynomial.funext fun x ↦ ?_
    have hev := congrArg (eval x) hcomp_sum
    simp only [map_sum, map_pow, map_zero] at hev
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hev j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hterm
  have hhom_j : ∀ j : Fin k, (f j).IsHomogeneous d := by
    intro j
    have hj_split : f j = homogeneousComponent d (f j) := by
      conv_lhs => rw [eq_sum_homogeneousComponent_of_le (f j) (hdeg j)]
      rw [Finset.sum_eq_single d]
      · intro s _ hsd
        by_cases hlt : s < d
        · exact hlow s j hlt
        · exact hvanish s j (by omega)
      · intro hd_mem
        rw [Finset.mem_range, not_lt] at hd_mem
        exact homogeneousComponent_eq_zero d (f j) ((hdeg j).trans_lt (by omega))
    rw [hj_split]
    exact homogeneousComponent_isHomogeneous d (f j)
  exact ⟨k, f, hhom_j, hp_eq⟩

end HomogeneousGram

/-! ### 3. Harmonic Decomposition and Orthogonal Invariance -/

section HarmonicDecomposition

/-- The `j`-th harmonic component subspace `H_{n, 2j} ‖x‖^{2(d - j)}` inside `F(n, 2d)`
(`j ≤ d`). -/
@[expose] noncomputable def harmonicComponentSpace (n d j : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (harmonicSubmodule (Fin n) ℝ (2 * j)).map
    (LinearMap.mulLeft ℝ (normSq (Fin n) ℝ ^ (d - j)))

/-- Definitional formula for `harmonicComponentSpace`. -/
theorem harmonicComponentSpace_def (n d j : ℕ) :
    harmonicComponentSpace n d j =
      (harmonicSubmodule (Fin n) ℝ (2 * j)).map
        (LinearMap.mulLeft ℝ (normSq (Fin n) ℝ ^ (d - j))) := rfl

/-- **Harmonic decomposition of even-degree forms** (Section 2.2.1): every homogeneous form
`p ∈ F(n, 2d)` decomposes as a sum `∑_{j ≤ d} p_{2j} ‖x‖^{2(d - j)}` with `p_{2j} ∈ H_{n, 2j}`. -/
theorem harmonic_decomposition_even_degree (n d : ℕ) :
    homogeneousSubmodule (Fin n) ℝ (2 * d) =
      ⨆ j ≤ d, harmonicComponentSpace n d j := by
  have hdec := homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow
    (σ := Fin n) (K := ℝ) (2 * d)
  rw [hdec, Nat.mul_div_right d two_pos]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    have hidx : 2 * d - 2 * k = 2 * (d - k) := by omega
    have hpow : d - (d - k) = k := by omega
    refine le_iSup₂_of_le (d - k) (Nat.sub_le d k) ?_
    simp only [harmonicComponentSpace, hidx, hpow, le_rfl]
  · refine iSup₂_le fun j hj ↦ ?_
    have hidx : 2 * d - 2 * (d - j) = 2 * j := by omega
    refine le_iSup₂_of_le (d - j) (Nat.sub_le d j) ?_
    simp only [harmonicComponentSpace, hidx, le_rfl]

/-- **Orthogonal invariance of harmonic polynomials** (Section 2.2.1): for any `g ∈ O(n, ℝ)`,
the action `(g • p)(x) = p(g⁻¹ x)` leaves `H_{n, k}` invariant. -/
theorem orthogonalGroup_mem_harmonicSubmodule (n k : ℕ) (g : orthogonalGroup (Fin n) ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ harmonicSubmodule (Fin n) ℝ k) :
    linearSubst (g⁻¹ : Matrix (Fin n) (Fin n) ℝ) p ∈ harmonicSubmodule (Fin n) ℝ k := by
  have hg : (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin n) ℝ).mp g.2
  have hinv : (g⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    Matrix.inv_eq_right_inv hg
  rw [hinv]
  exact linearSubst_mem_harmonicSubmodule
    (by simpa [transpose_transpose] using mul_eq_one_comm.mp hg) hp

end HarmonicDecomposition

end Papers.arxiv_2407_20200
