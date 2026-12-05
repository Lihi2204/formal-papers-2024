module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v1), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18847.CyclicBounds
public import Papers.arxiv_2404_18847.Defs
public import Papers.arxiv_2404_18847.MUBAndUncertainty
public import Papers.arxiv_2404_18847.WelchBound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-3 Simplex 2-Designs, 3-Design Obstruction, and Cyclic MUB Nonexistence

Formalization of Appendices B, B.1, and C of Gonzalez Avella, Czartowski, Goyeneche, and
Życzkowski, *"Cyclic measurements and simplified quantum state tomography"* (`arXiv:2404.18847v1`),
under standard Lean axioms:

1. **Parametric 3-point simplex $2$-design family and full classification** (Appendix B,
   Eqs. (30)–(33)): `dim3SimplexPoint`, `dim3SimplexTwoDesignFamily`,
   `dim3SimplexTwoDesignFamily_isSimplexDesign_two`,
   `exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign`, `dim3AlignedEigenbasis`, and
   `dim3GoldenEigenbasis`.
2. **Nonexistence of 3-point simplex $3$-designs in $\Delta_3$ and Eq. (35) erratum**
   (Appendix B.1, Eqs. (34)–(35)): `baladramCost`, `baladramCost_dim3Family_eq`,
   `baladramCost_dim3Family_ge`, `not_exists_three_point_simplexDesign_three_dim_three`,
   `printedBaladramEq35Rhs`, and `printedBaladramEq35Rhs_zero_ne`.
3. **Nonexistence of cyclic MUB and unbiased cyclic $2$-design steps in $d = 3$** (Appendix C):
   `fhDiagCost`, `fhPoly`, `fhPoly_ge`, `fhDiagCost_pos_of_decohere_isSimplexDesign_two`,
   `not_isComplexHadamard_of_eigenbasis_decohere_isSimplexDesign_two`,
   `not_isUnbiasedBasisPair_stdBasisVec_of_eigenbasis_decohere_isSimplexDesign_two`,
   `not_isCyclicDesign_two_of_unbiased_one`, `not_isCyclicDesign_three_three_two`, and
   `not_isCyclicMUB_three`.

## Main declarations

In `Papers.arxiv_2404_18847`: `dim3SimplexPoint`, `dim3SimplexTwoDesignFamily`,
`dim3SimplexTwoDesignFamily_isSimplexDesign_two`,
`exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign`, `dim3AlignedEigenbasis`,
`dim3AlignedEigenbasis_mem_unitaryGroup`, `dim3AlignedEigenbasis_decohere_isSimplexDesign_two`,
`dim3GoldenEigenbasis`, `dim3GoldenEigenbasis_mem_unitaryGroup`,
`dim3GoldenEigenbasis_decohere_isSimplexDesign_two`, `baladramCost`,
`baladramCost_dim3Family_eq`, `baladramCost_dim3Family_ge`,
`not_exists_three_point_simplexDesign_three_dim_three`, `printedBaladramEq35Rhs`,
`printedBaladramEq35Rhs_zero_ne`, `fhDiagCost`, `fhPoly`, `fhPoly_ge`, `fhPoly_attained_eq`,
`fhDiagCost_pos_of_decohere_isSimplexDesign_two`,
`not_isComplexHadamard_of_eigenbasis_decohere_isSimplexDesign_two`,
`not_isUnbiasedBasisPair_stdBasisVec_of_eigenbasis_decohere_isSimplexDesign_two`,
`not_isCyclicDesign_two_of_unbiased_one`, `not_isCyclicDesign_three_three_two`, and
`not_isCyclicMUB_three`.

## Source correspondence

- `Paper.tex`, Appendix B,
  Subsection B.1, and Appendix C.

## Formalization Notes

- In Appendix B.1, Eq. (35) prints
  $F(\phi) = \frac{\sin^2\phi}{46656} + \frac{\sqrt{6}\sin\phi}{19440} + \frac{59641}{1555200}$,
  whereas the exact cubic-moment cost on `dim3SimplexTwoDesignFamily` is
  $\frac{100\cos^2(3\phi) + 280\cos(3\phi) + 187}{194400} \ge \frac{7}{194400}$
  (`baladramCost_dim3Family_eq`, `baladramCost_dim3Family_ge`, `printedBaladramEq35Rhs_zero_ne`).
  Since the true minimum $7 / 194400$ is strictly positive, the nonexistence of 3-point simplex
  $3$-designs in $\Delta_3$ holds as stated.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma fin3_ne_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1)
    (α β : Fin 3) (h : α ≠ β) : P α β := by
  revert α β h
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) <;>
    intro h <;> (first
      | exact absurd rfl h | exact h01 | exact h02
      | exact h10 | exact h12 | exact h20 | exact h21)

private lemma vec3_eval_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := by rfl
private lemma vec3_eval_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := by rfl
private lemma vec3_eval_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := by rfl

/-! ### 1. Parametric 3-Point Simplex 2-Design Family in $\Delta_3$ (Appendix B) -/

section SimplexTwoDesignFamily

/-- Base probability vector
$\bigl(\frac{1 - \cos\phi}{3},\, \frac{\sin\phi}{2\sqrt{3}} + \frac{\cos\phi}{6} + \frac{1}{3},\,
-\frac{\sin\phi}{2\sqrt{3}} + \frac{\cos\phi}{6} + \frac{1}{3}\bigr)$
parametrizing 3-point simplex $2$-designs in $\Delta_3$ (Eqs. (29)–(30) of
`arXiv:2404.18847v1`). -/
noncomputable def dim3SimplexPoint (φ : ℝ) : Fin 3 → ℝ :=
  ![(1 - Real.cos φ) / 3,
    Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3,
    -Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3]

lemma dim3SimplexPoint_def (φ : ℝ) :
    dim3SimplexPoint φ =
      ![(1 - Real.cos φ) / 3,
        Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3,
        -Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3] := by rfl

@[simp, grind =] lemma dim3SimplexPoint_zero (φ : ℝ) :
    dim3SimplexPoint φ 0 = (1 - Real.cos φ) / 3 := by rfl

@[simp, grind =] lemma dim3SimplexPoint_one (φ : ℝ) :
    dim3SimplexPoint φ 1 = Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3 := by rfl

@[simp, grind =] lemma dim3SimplexPoint_two (φ : ℝ) :
    dim3SimplexPoint φ 2 = -Real.sin φ / (2 * Real.sqrt 3) + Real.cos φ / 6 + 1 / 3 := by rfl

private lemma sin_div_two_sqrt_three (φ : ℝ) :
    Real.sin φ / (2 * Real.sqrt 3) = Real.sqrt 3 * Real.sin φ / 6 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]
  rw [hsq]
  ring

private lemma dim3SimplexPoint_nonneg (φ : ℝ) (α : Fin 3) : 0 ≤ dim3SimplexPoint φ α := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  revert α
  refine fin3_cases ?_ ?_ ?_
  · rw [dim3SimplexPoint_zero]
    linarith [Real.cos_le_one φ]
  · rw [dim3SimplexPoint_one, sin_div_two_sqrt_three]
    have haux : 0 ≤ (Real.sin φ - Real.sqrt 3 * Real.cos φ) ^ 2 := sq_nonneg _
    have hbd : (Real.sqrt 3 * Real.sin φ + Real.cos φ) ^ 2 ≤ 4 := by nlinarith
    have hge : -2 ≤ Real.sqrt 3 * Real.sin φ + Real.cos φ := by nlinarith
    linarith
  · rw [dim3SimplexPoint_two, neg_div, sin_div_two_sqrt_three]
    have haux : 0 ≤ (Real.sin φ + Real.sqrt 3 * Real.cos φ) ^ 2 := sq_nonneg _
    have hbd : (-Real.sqrt 3 * Real.sin φ + Real.cos φ) ^ 2 ≤ 4 := by nlinarith
    have hge : -2 ≤ -Real.sqrt 3 * Real.sin φ + Real.cos φ := by nlinarith
    linarith

private lemma dim3SimplexPoint_sum_eq_one (φ : ℝ) :
    ∑ α : Fin 3, dim3SimplexPoint φ α = 1 := by
  rw [Fin.sum_univ_three]
  simp only [dim3SimplexPoint_zero, dim3SimplexPoint_one, dim3SimplexPoint_two]
  ring

/-- For every $\phi \in \mathbb{R}$, `dim3SimplexPoint φ` is a probability distribution on
`Fin 3`. -/
theorem dim3SimplexPoint_isProbDist (φ : ℝ) :
    ProbabilityTheory.IsProbDist (dim3SimplexPoint φ) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨dim3SimplexPoint_nonneg φ, dim3SimplexPoint_sum_eq_one φ⟩

private lemma dim3SimplexPoint_sum_sq (φ : ℝ) :
    ∑ α : Fin 3, dim3SimplexPoint φ α ^ 2 = 1 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [dim3SimplexPoint_zero, dim3SimplexPoint_one, dim3SimplexPoint_two, neg_div,
    sin_div_two_sqrt_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin_sq : (Real.sqrt 3 * Real.sin φ / 6) ^ 2 = Real.sin φ ^ 2 / 12 := by
    rw [div_pow, mul_pow, hsq]; ring
  have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hid :
      ((1 - Real.cos φ) / 3) ^ 2 +
        (Real.sqrt 3 * Real.sin φ / 6 + Real.cos φ / 6 + 1 / 3) ^ 2 +
        (-(Real.sqrt 3 * Real.sin φ / 6) + Real.cos φ / 6 + 1 / 3) ^ 2 =
      2 * (Real.sqrt 3 * Real.sin φ / 6) ^ 2 + Real.cos φ ^ 2 / 6 + 1 / 3 := by ring
  rw [hid, hsin_sq]
  linarith

private lemma dim3SimplexPoint_sum_pairwise (φ : ℝ) :
    dim3SimplexPoint φ 0 * dim3SimplexPoint φ 1 +
      dim3SimplexPoint φ 1 * dim3SimplexPoint φ 2 +
      dim3SimplexPoint φ 2 * dim3SimplexPoint φ 0 = 1 / 4 := by
  have h1 := dim3SimplexPoint_sum_eq_one φ
  have h2 := dim3SimplexPoint_sum_sq φ
  rw [Fin.sum_univ_three] at h1 h2
  nlinarith [sq (dim3SimplexPoint φ 0 + dim3SimplexPoint φ 1 + dim3SimplexPoint φ 2)]

/-- The cyclic 3-point simplex $2$-design family in $\Delta_3$ generated from
`dim3SimplexPoint φ`, matching the squared moduli of the columns of $V^\dagger$ in Eq. (30) of
`arXiv:2404.18847v1`. -/
noncomputable def dim3SimplexTwoDesignFamily (φ : ℝ) (β : Fin 3) : Fin 3 → ℝ :=
  ![dim3SimplexPoint φ,
    ![dim3SimplexPoint φ 2, dim3SimplexPoint φ 0, dim3SimplexPoint φ 1],
    ![dim3SimplexPoint φ 1, dim3SimplexPoint φ 2, dim3SimplexPoint φ 0]] β

lemma dim3SimplexTwoDesignFamily_def (φ : ℝ) (β : Fin 3) :
    dim3SimplexTwoDesignFamily φ β =
      ![dim3SimplexPoint φ,
        ![dim3SimplexPoint φ 2, dim3SimplexPoint φ 0, dim3SimplexPoint φ 1],
        ![dim3SimplexPoint φ 1, dim3SimplexPoint φ 2, dim3SimplexPoint φ 0]] β := by rfl

@[simp, grind =] lemma dim3SimplexTwoDesignFamily_zero (φ : ℝ) :
    dim3SimplexTwoDesignFamily φ 0 = dim3SimplexPoint φ := by rfl

@[simp, grind =] lemma dim3SimplexTwoDesignFamily_one (φ : ℝ) :
    dim3SimplexTwoDesignFamily φ 1 =
      ![dim3SimplexPoint φ 2, dim3SimplexPoint φ 0, dim3SimplexPoint φ 1] := by rfl

@[simp, grind =] lemma dim3SimplexTwoDesignFamily_two (φ : ℝ) :
    dim3SimplexTwoDesignFamily φ 2 =
      ![dim3SimplexPoint φ 1, dim3SimplexPoint φ 2, dim3SimplexPoint φ 0] := by rfl

/-- Each point of `dim3SimplexTwoDesignFamily φ` is a probability distribution on `Fin 3`. -/
theorem dim3SimplexTwoDesignFamily_isProbDist (φ : ℝ) (β : Fin 3) :
    ProbabilityTheory.IsProbDist (dim3SimplexTwoDesignFamily φ β) := by
  have hnonneg := dim3SimplexPoint_nonneg φ
  have hsum := dim3SimplexPoint_sum_eq_one φ
  rw [Fin.sum_univ_three] at hsum
  rw [ProbabilityTheory.isProbDist_iff]
  revert β
  refine fin3_cases ?_ ?_ ?_
  · exact ⟨hnonneg, by simpa [Fin.sum_univ_three] using hsum⟩
  · refine ⟨fin3_cases (hnonneg 2) (hnonneg 0) (hnonneg 1), ?_⟩
    simp only [Fin.sum_univ_three, dim3SimplexTwoDesignFamily_one,
      vec3_eval_zero, vec3_eval_one, vec3_eval_two]
    linarith
  · refine ⟨fin3_cases (hnonneg 1) (hnonneg 2) (hnonneg 0), ?_⟩
    simp only [Fin.sum_univ_three, dim3SimplexTwoDesignFamily_two,
      vec3_eval_zero, vec3_eval_one, vec3_eval_two]
    linarith

/-- For every $\phi \in \mathbb{R}$, `dim3SimplexTwoDesignFamily φ` forms a 3-point simplex
$2$-design in $\Delta_3$. -/
theorem dim3SimplexTwoDesignFamily_isSimplexDesign_two (φ : ℝ) :
    IsSimplexDesign 3 2 Finset.univ (dim3SimplexTwoDesignFamily φ) := by
  rw [isSimplexDesign_iff_monomials]
  refine ⟨Finset.univ_nonempty, fun β _ ↦ dim3SimplexTwoDesignFamily_isProbDist φ β,
    fun κ hκ ↦ ?_⟩
  have hsum_κ : κ 0 + κ 1 + κ 2 ≤ 2 := by simpa [Fin.sum_univ_three] using hκ
  have hs2 : dim3SimplexPoint φ 0 ^ 2 + dim3SimplexPoint φ 1 ^ 2 +
      dim3SimplexPoint φ 2 ^ 2 = 1 / 2 := by
    simpa [Fin.sum_univ_three] using dim3SimplexPoint_sum_sq φ
  have hsp : dim3SimplexPoint φ 0 * dim3SimplexPoint φ 1 +
      dim3SimplexPoint φ 1 * dim3SimplexPoint φ 2 +
      dim3SimplexPoint φ 2 * dim3SimplexPoint φ 0 = 1 / 4 :=
    dim3SimplexPoint_sum_pairwise φ
  simp only [dim3SimplexPoint_zero, dim3SimplexPoint_one, dim3SimplexPoint_two] at hs2 hsp
  norm_num at hs2 hsp
  ring_nf at hs2 hsp
  have hcases :
      (κ 0 = 0 ∧ κ 1 = 0 ∧ κ 2 = 0) ∨ (κ 0 = 1 ∧ κ 1 = 0 ∧ κ 2 = 0) ∨
      (κ 0 = 0 ∧ κ 1 = 1 ∧ κ 2 = 0) ∨ (κ 0 = 0 ∧ κ 1 = 0 ∧ κ 2 = 1) ∨
      (κ 0 = 2 ∧ κ 1 = 0 ∧ κ 2 = 0) ∨ (κ 0 = 0 ∧ κ 1 = 2 ∧ κ 2 = 0) ∨
      (κ 0 = 0 ∧ κ 1 = 0 ∧ κ 2 = 2) ∨ (κ 0 = 1 ∧ κ 1 = 1 ∧ κ 2 = 0) ∨
      (κ 0 = 1 ∧ κ 1 = 0 ∧ κ 2 = 1) ∨ (κ 0 = 0 ∧ κ 1 = 1 ∧ κ 2 = 1) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  all_goals
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, h0, h1, h2,
      simplexMonomialExpectation_def, dim3SimplexTwoDesignFamily_zero,
      dim3SimplexTwoDesignFamily_one, dim3SimplexTwoDesignFamily_two,
      vec3_eval_zero, vec3_eval_one, vec3_eval_two]
    norm_num [Nat.factorial]
  all_goals ring_nf
  all_goals linarith

end SimplexTwoDesignFamily

/-! ### 2. Full Classification of 3-Point Simplex 2-Designs in $\Delta_3$ (Appendix B) -/

section SimplexTwoDesignClassification

private lemma simplexDesign_three_two_moments {p : Fin 3 → Fin 3 → ℝ}
    (hp : IsSimplexDesign 3 2 Finset.univ p) :
    (∀ β, ∑ α : Fin 3, p β α = 1) ∧
      (∀ α, ∑ β : Fin 3, p β α = 1) ∧
      (∀ α, ∑ β : Fin 3, p β α ^ 2 = 1 / 2) ∧
      (∀ α₁ α₂, α₁ ≠ α₂ → ∑ β : Fin 3, p β α₁ * p β α₂ = 1 / 4) := by
  have hp' := (isSimplexDesign_iff_monomials 3 2 Finset.univ p).mp hp
  refine ⟨fun β ↦ (hp'.2.1 β (Finset.mem_univ β)).sum_eq_one, fun α ↦ ?_, fun α ↦ ?_,
    fun α₁ α₂ hne ↦ ?_⟩
  · have h := hp'.2.2 (Pi.single α 1) (by simp)
    rw [Finset.card_univ, Fintype.card_fin, simplexMonomialExpectation_single_one] at h
    revert α h
    refine fin3_cases ?_ ?_ ?_ <;> intro h <;>
      simp only [Fin.prod_univ_three, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        pow_zero, pow_one, mul_one, one_mul, Fin.sum_univ_three] at h ⊢ <;>
      linarith
  · have h := hp'.2.2 (Pi.single α 2) (by simp)
    rw [Finset.card_univ, Fintype.card_fin, simplexMonomialExpectation_single_two] at h
    revert α h
    refine fin3_cases ?_ ?_ ?_ <;> intro h <;>
      simp only [Fin.prod_univ_three, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        pow_zero, mul_one, one_mul, Fin.sum_univ_three] at h ⊢ <;>
      linarith
  · have h := hp'.2.2 (Pi.single α₁ 1 + Pi.single α₂ 1) (by simp [Finset.sum_add_distrib])
    rw [Finset.card_univ, Fintype.card_fin] at h
    revert α₁ α₂ hne h
    refine fin3_ne_cases ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro h
      rw [simplexMonomialExpectation_def] at h
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, Pi.add_apply, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, pow_one, mul_one, one_mul] at h ⊢
      norm_num [Nat.factorial] at h
      linarith

private noncomputable def simplexDesignOrthoMat (p : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun α β ↦ 2 * p β α - 1 / 3

private lemma simplexDesignOrthoMat_mul_transpose {p : Fin 3 → Fin 3 → ℝ}
    (hp : IsSimplexDesign 3 2 Finset.univ p) :
    simplexDesignOrthoMat p * (simplexDesignOrthoMat p)ᵀ = 1 := by
  obtain ⟨_, hcol, hsq, hpair⟩ := simplexDesign_three_two_moments hp
  ext α₁ α₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexDesignOrthoMat, Matrix.of_apply,
    Matrix.one_apply]
  have hexp : (∑ β : Fin 3, (2 * p β α₁ - 1 / 3) * (2 * p β α₂ - 1 / 3)) =
      4 * (∑ β : Fin 3, p β α₁ * p β α₂) - (2 / 3) * (∑ β : Fin 3, p β α₁) -
        (2 / 3) * (∑ β : Fin 3, p β α₂) + 1 / 3 := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hexp, hcol α₁, hcol α₂]
  by_cases h : α₁ = α₂
  · subst h
    have hsq1 : (∑ β : Fin 3, p β α₁ * p β α₁) = 1 / 2 := by
      simpa [sq] using hsq α₁
    rw [hsq1]
    simp
    norm_num
  · rw [hpair α₁ α₂ h]
    simp [h]
    norm_num

private lemma simplexDesignOrthoMat_mulVec_ones {p : Fin 3 → Fin 3 → ℝ}
    (hp : IsSimplexDesign 3 2 Finset.univ p) :
    simplexDesignOrthoMat p *ᵥ ![1, 1, 1] = ![1, 1, 1] := by
  obtain ⟨_, hcol, _, _⟩ := simplexDesign_three_two_moments hp
  ext α
  have h := hcol α
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, simplexDesignOrthoMat,
    Matrix.of_apply, vec3_eval_zero, vec3_eval_one, vec3_eval_two, mul_one]
  revert α h
  refine fin3_cases ?_ ?_ ?_ <;> intro h <;> simp only [vec3_eval_zero, vec3_eval_one,
    vec3_eval_two] <;> linarith

private lemma exists_phi_of_specialOrtho_ones {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ_orth : Qᵀ * Q = 1) (hQu : Q *ᵥ ![1, 1, 1] = ![1, 1, 1]) (hQdet : Q.det = 1) :
    ∃ φ : ℝ, ∀ β α : Fin 3, (Q α β + 1 / 3) / 2 = dim3SimplexTwoDesignFamily φ β α := by
  let u₀ : Fin 3 → ℝ := ![1, 1, 1]
  let u₁ : Fin 3 → ℝ := ![1, -1, 0]
  let u₂ : Fin 3 → ℝ := ![1, 1, -2]
  have hQ_iso : ∀ v w : Fin 3 → ℝ, (Q *ᵥ v) ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := fun v w ↦ by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ v ⬝ᵥ (M *ᵥ w)) hQ_orth
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] at h
    exact h
  have hQ_perp : ∀ v : Fin 3 → ℝ, v ⬝ᵥ u₀ = 0 → (Q *ᵥ v) ⬝ᵥ u₀ = 0 := fun v hv ↦ by
    have h1 := hQ_iso v u₀; rw [hQu] at h1; exact h1.trans hv
  have hdecomp : ∀ v : Fin 3 → ℝ, v ⬝ᵥ u₀ = 0 →
      v = ((v ⬝ᵥ u₁) / 2) • u₁ + ((v ⬝ᵥ u₂) / 6) • u₂ := fun v hv ↦ by
    simp only [dotProduct, Fin.sum_univ_three, u₀, u₁, u₂, vec3_eval_zero,
      vec3_eval_one, vec3_eval_two] at hv ⊢
    ext i; revert i
    refine fin3_cases ?_ ?_ ?_ <;> simp [vec3_eval_two] <;> linarith
  have hu₁_perp : u₁ ⬝ᵥ u₀ = 0 := by simp [u₀, u₁, dotProduct, Fin.sum_univ_three]
  have hu₂_perp : u₂ ⬝ᵥ u₀ = 0 := by simp [u₀, u₂, dotProduct, Fin.sum_univ_three]; norm_num
  let a : ℝ := ((Q *ᵥ u₁) ⬝ᵥ u₁) / 2
  let b : ℝ := ((Q *ᵥ u₁) ⬝ᵥ u₂) / 6
  let d : ℝ := ((Q *ᵥ u₂) ⬝ᵥ u₁) / 2
  let e : ℝ := ((Q *ᵥ u₂) ⬝ᵥ u₂) / 6
  have hQu₁ : Q *ᵥ u₁ = a • u₁ + b • u₂ := hdecomp (Q *ᵥ u₁) (hQ_perp u₁ hu₁_perp)
  have hQu₂ : Q *ᵥ u₂ = d • u₁ + e • u₂ := hdecomp (Q *ᵥ u₂) (hQ_perp u₂ hu₂_perp)
  have hnorm1 : a ^ 2 + 3 * b ^ 2 = 1 := by
    have h := hQ_iso u₁ u₁; rw [hQu₁] at h
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      u₁, u₂, vec3_eval_zero, vec3_eval_one, vec3_eval_two] at h
    linarith
  have horth12 : a * d + 3 * b * e = 0 := by
    have h := hQ_iso u₁ u₂; rw [hQu₁, hQu₂] at h
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      u₁, u₂, vec3_eval_zero, vec3_eval_one, vec3_eval_two] at h
    linarith
  have hcol0 : Q *ᵥ ![1, 0, 0] = (1 / 3 : ℝ) • u₀ + (1 / 2 : ℝ) • (a • u₁ + b • u₂) +
      (1 / 6 : ℝ) • (d • u₁ + e • u₂) := by
    have he0 : (![1, 0, 0] : Fin 3 → ℝ) = (1 / 3 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁ +
        (1 / 6 : ℝ) • u₂ := by
      ext i; revert i
      refine fin3_cases ?_ ?_ ?_ <;> simp [u₀, u₁, u₂, vec3_eval_two] <;> norm_num
    rw [he0, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hQu, hQu₁, hQu₂]
  have hcol1 : Q *ᵥ ![0, 1, 0] = (1 / 3 : ℝ) • u₀ - (1 / 2 : ℝ) • (a • u₁ + b • u₂) +
      (1 / 6 : ℝ) • (d • u₁ + e • u₂) := by
    have he1 : (![0, 1, 0] : Fin 3 → ℝ) = (1 / 3 : ℝ) • u₀ - (1 / 2 : ℝ) • u₁ +
        (1 / 6 : ℝ) • u₂ := by
      ext i; revert i
      refine fin3_cases ?_ ?_ ?_ <;> simp [u₀, u₁, u₂, vec3_eval_two] <;> norm_num
    rw [he1, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hQu, hQu₁, hQu₂]
  have hcol2 : Q *ᵥ ![0, 0, 1] = (1 / 3 : ℝ) • u₀ - (1 / 3 : ℝ) • (d • u₁ + e • u₂) := by
    have he2 : (![0, 0, 1] : Fin 3 → ℝ) = (1 / 3 : ℝ) • u₀ - (1 / 3 : ℝ) • u₂ := by
      ext i; revert i
      refine fin3_cases ?_ ?_ ?_ <;> simp [u₀, u₂, vec3_eval_two]; norm_num
    rw [he2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hQu, hQu₂]
  have hQ0 : ∀ α : Fin 3, Q α 0 = (Q *ᵥ ![1, 0, 0]) α := fun α ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ1 : ∀ α : Fin 3, Q α 1 = (Q *ᵥ ![0, 1, 0]) α := fun α ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ2 : ∀ α : Fin 3, Q α 2 = (Q *ᵥ ![0, 0, 1]) α := fun α ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ_00 : Q 0 0 = 1 / 3 + a / 2 + b / 2 + d / 6 + e / 6 := by
    rw [hQ0 0, hcol0]; simp [u₀, u₁, u₂]; ring
  have hQ_10 : Q 1 0 = 1 / 3 - a / 2 + b / 2 - d / 6 + e / 6 := by
    rw [hQ0 1, hcol0]; simp [u₀, u₁, u₂]; ring
  have hQ_20 : Q 2 0 = 1 / 3 - b - e / 3 := by rw [hQ0 2, hcol0]; simp [u₀, u₁, u₂]; ring
  have hQ_01 : Q 0 1 = 1 / 3 - a / 2 - b / 2 + d / 6 + e / 6 := by
    rw [hQ1 0, hcol1]; simp [u₀, u₁, u₂]; ring
  have hQ_11 : Q 1 1 = 1 / 3 + a / 2 - b / 2 - d / 6 + e / 6 := by
    rw [hQ1 1, hcol1]; simp [u₀, u₁, u₂]; ring
  have hQ_21 : Q 2 1 = 1 / 3 + b - e / 3 := by rw [hQ1 2, hcol1]; simp [u₀, u₁, u₂]; ring
  have hQ_02 : Q 0 2 = 1 / 3 - d / 3 - e / 3 := by rw [hQ2 0, hcol2]; simp [u₀, u₁, u₂]; ring
  have hQ_12 : Q 1 2 = 1 / 3 + d / 3 - e / 3 := by rw [hQ2 1, hcol2]; simp [u₀, u₁, u₂]; ring
  have hQ_22 : Q 2 2 = 1 / 3 + 2 * e / 3 := by rw [hQ2 2, hcol2]; simp [u₀, u₁, u₂]; ring
  have hdet_eq : a * e - b * d = 1 := by
    rw [Matrix.det_fin_three, hQ_00, hQ_01, hQ_02, hQ_10, hQ_11, hQ_12, hQ_20, hQ_21, hQ_22]
      at hQdet
    linear_combination hQdet
  have hd_eq : d = -3 * b := by linear_combination -(d * hnorm1 - a * horth12 + 3 * b * hdet_eq)
  have he_eq : e = a := by linear_combination -(e * hnorm1 - b * horth12 - a * hdet_eq)
  let c : ℝ := -a
  let s : ℝ := Real.sqrt 3 * b
  let z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs_norm : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; linear_combination hnorm1 + (b ^ 2) * hsq3
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z, sq] using hcs_norm
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  let φ : ℝ := Complex.arg z
  have hcos : Real.cos φ = -a := by
    dsimp [φ]; rw [Complex.cos_arg hz_ne, hz_norm, div_one]; simp [z, c]
  have hsin : Real.sin φ = Real.sqrt 3 * b := by
    dsimp [φ]; rw [Complex.sin_arg, hz_norm, div_one]; simp [z, s]
  refine ⟨φ, fun β α ↦ ?_⟩
  have hsin_div : Real.sin φ / (2 * Real.sqrt 3) = b / 2 := by
    rw [hsin]
    have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
  revert β α
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) <;>
    (first
      | rw [hQ_00, hd_eq, he_eq] | rw [hQ_10, hd_eq, he_eq] | rw [hQ_20, he_eq]
      | rw [hQ_01, hd_eq, he_eq] | rw [hQ_11, hd_eq, he_eq] | rw [hQ_21, he_eq]
      | rw [hQ_02, hd_eq, he_eq] | rw [hQ_12, hd_eq, he_eq] | rw [hQ_22, he_eq]) <;>
    simp only [dim3SimplexTwoDesignFamily_zero, dim3SimplexTwoDesignFamily_one,
      dim3SimplexTwoDesignFamily_two, dim3SimplexPoint_zero, dim3SimplexPoint_one,
      dim3SimplexPoint_two, vec3_eval_zero, vec3_eval_one, vec3_eval_two, neg_div] <;>
    rw [hcos] <;> (repeat rw [hsin_div]) <;> ring

private lemma isSimplexDesign_perm {d t : ℕ} {ι : Type*} (s : Finset ι) [Fintype ι]
    (huniv : s = Finset.univ) (p : ι → Fin d → ℝ) (σ : Equiv.Perm ι)
    (hp : IsSimplexDesign d t s p) :
    IsSimplexDesign d t s (fun β ↦ p (σ β)) := by
  subst huniv
  rw [isSimplexDesign_iff] at hp ⊢
  refine ⟨hp.1, fun β _ ↦ hp.2.1 (σ β) (Finset.mem_univ _), fun f hf ↦ ?_⟩
  rw [Equiv.sum_comp σ (fun β ↦ MvPolynomial.eval (p β) f)]
  exact hp.2.2 f hf

/-- **Full classification of 3-point simplex $2$-designs in $\Delta_3$** (Appendix B of
`arXiv:2404.18847v1`): every 3-point simplex $2$-design in $\Delta_3$ coincides with
`dim3SimplexTwoDesignFamily φ` for some $\phi \in \mathbb{R}$, up to a permutation of the three
points. -/
theorem exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign (p : Fin 3 → Fin 3 → ℝ)
    (hp : IsSimplexDesign 3 2 Finset.univ p) :
    ∃ (σ : Equiv.Perm (Fin 3)) (φ : ℝ),
      ∀ β α, p (σ β) α = dim3SimplexTwoDesignFamily φ β α := by
  let Q := simplexDesignOrthoMat p
  have hQQt : Q * Qᵀ = 1 := simplexDesignOrthoMat_mul_transpose hp
  have hdet_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQQt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith
  have hdet_cases : Q.det = 1 ∨ Q.det = -1 := by
    have hfac : (Q.det - 1) * (Q.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1 <;> [left; right] <;> linarith
  rcases hdet_cases with hdet1 | hdet_neg1
  · have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
    have hQu := simplexDesignOrthoMat_mulVec_ones hp
    obtain ⟨φ, hφ⟩ := exists_phi_of_specialOrtho_ones hQtQ hQu hdet1
    refine ⟨1, φ, fun β α ↦ ?_⟩
    simpa [Q, simplexDesignOrthoMat] using (hφ β α)
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    let p' : Fin 3 → Fin 3 → ℝ := fun β ↦ p (σ β)
    have hp' : IsSimplexDesign 3 2 Finset.univ p' :=
      isSimplexDesign_perm Finset.univ rfl p σ hp
    let Q' := simplexDesignOrthoMat p'
    have hQ'Q't : Q' * Q'ᵀ = 1 := simplexDesignOrthoMat_mul_transpose hp'
    have hQ'tQ' : Q'ᵀ * Q' = 1 := mul_eq_one_comm.mp hQ'Q't
    have hQ'u := simplexDesignOrthoMat_mulVec_ones hp'
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 1 := by decide
    have hdet' : Q'.det = -Q.det := by
      simp only [Q', Q, simplexDesignOrthoMat, p', Matrix.det_fin_three, Matrix.of_apply,
        hσ0, hσ1, hσ2]
      ring
    rw [hdet_neg1, neg_neg] at hdet'
    obtain ⟨φ, hφ⟩ := exists_phi_of_specialOrtho_ones hQ'tQ' hQ'u hdet'
    refine ⟨σ, φ, fun β α ↦ ?_⟩
    simpa [Q', p', simplexDesignOrthoMat] using (hφ β α)

end SimplexTwoDesignClassification

/-! ### 3. Aligned and Golden Dimension-3 Eigenbases (Appendix B) -/

section AlignedAndGoldenBases

/-- The aligned complex unitary eigenbasis ($\phi = \pi$) from Appendix B (Eq. (32) of
`arXiv:2404.18847v1`), with $q_1 = -\frac{7}{8} + i\frac{\sqrt{15}}{8}$ and
$q_2 = -\frac{1}{4} - i\frac{\sqrt{15}}{4}$. -/
noncomputable def dim3AlignedEigenbasis : Matrix (Fin 3) (Fin 3) ℂ :=
  let q₁ : ℂ := -7 / 8 + ((Real.sqrt 15 / 8 : ℝ) : ℂ) * Complex.I
  let q₂ : ℂ := -1 / 4 - ((Real.sqrt 15 / 4 : ℝ) : ℂ) * Complex.I
  ((1 / Real.sqrt 6 : ℝ) : ℂ) • Matrix.of ![![2, q₁, q₁], ![1, 2, q₂], ![1, q₂, 2]]

lemma dim3AlignedEigenbasis_def :
    dim3AlignedEigenbasis =
      let q₁ : ℂ := -7 / 8 + ((Real.sqrt 15 / 8 : ℝ) : ℂ) * Complex.I
      let q₂ : ℂ := -1 / 4 - ((Real.sqrt 15 / 4 : ℝ) : ℂ) * Complex.I
      ((1 / Real.sqrt 6 : ℝ) : ℂ) • Matrix.of ![![2, q₁, q₁], ![1, 2, q₂], ![1, q₂, 2]] := by
  rfl

/-- `dim3AlignedEigenbasis` belongs to $\mathcal{U}(3)$. -/
theorem dim3AlignedEigenbasis_mem_unitaryGroup :
    dim3AlignedEigenbasis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dim3AlignedEigenbasis_def]
  have h6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h15 : (Real.sqrt 15 : ℂ) ^ 2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  have h6_ne : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  ext i j; revert i j
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_)
  all_goals
    simp only [Matrix.mul_apply, Matrix.conjTranspose_smul, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.one_apply,
      smul_eq_mul, vec3_eval_zero, vec3_eval_one, vec3_eval_two, Fin.reduceEq, ↓reduceIte,
      Complex.star_def, map_add, map_sub, map_div₀, map_neg, map_mul, map_ofNat, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp [h6_ne]
    ring_nf
    repeat rw [Complex.I_sq]
    repeat rw [h6]
    repeat rw [h15]
  all_goals ring

/-- Decohering the columns of `dim3AlignedEigenbasis` yields `dim3SimplexTwoDesignFamily π`. -/
theorem dim3AlignedEigenbasis_decohere_eq (β : Fin 3) :
    decohereState (stdBasisVec 3) (matColState dim3AlignedEigenbasis β) =
      dim3SimplexTwoDesignFamily Real.pi β := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext α
  rw [decohereState_apply]
  have hstd : ⟪matColState dim3AlignedEigenbasis β, stdBasisVec 3 α⟫_ℂ =
      star (dim3AlignedEigenbasis α β) := by
    rw [← matColState_one, inner_matColState]; simp [Matrix.conjTranspose_apply]
  rw [hstd, norm_star, ← Complex.normSq_eq_norm_sq]
  clear hstd; revert β α
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_)
  all_goals
    simp only [dim3AlignedEigenbasis_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      dim3SimplexTwoDesignFamily_zero, dim3SimplexTwoDesignFamily_one,
      dim3SimplexTwoDesignFamily_two, dim3SimplexPoint_zero, dim3SimplexPoint_one,
      dim3SimplexPoint_two, vec3_eval_zero, vec3_eval_one, vec3_eval_two, Complex.normSq_apply,
      Real.cos_pi, Real.sin_pi]
    norm_num
    field_simp [h6_ne]
    ring_nf
    repeat rw [h6]
    repeat rw [h15]
  all_goals norm_num

/-- Decohering the columns of `dim3AlignedEigenbasis` in the computational basis yields a
3-point simplex $2$-design in $\Delta_3$. -/
theorem dim3AlignedEigenbasis_decohere_isSimplexDesign_two :
    IsSimplexDesign 3 2 Finset.univ
      (fun β : Fin 3 ↦ decohereState (stdBasisVec 3) (matColState dim3AlignedEigenbasis β)) := by
  simpa only [dim3AlignedEigenbasis_decohere_eq] using
    dim3SimplexTwoDesignFamily_isSimplexDesign_two Real.pi

/-- The real golden orthogonal eigenbasis
$V^\dagger = \frac{1}{2}\begin{pmatrix} \varphi & \varphi^{-1} & 1 \\
-1 & \varphi & \varphi^{-1} \\ -\varphi^{-1} & -1 & \varphi \end{pmatrix}$
($\varphi = \frac{1 + \sqrt{5}}{2}$) from Appendix B (Eq. (33) of `arXiv:2404.18847v1`). -/
noncomputable def dim3GoldenEigenbasis : Matrix (Fin 3) (Fin 3) ℂ :=
  let φg : ℝ := (1 + Real.sqrt 5) / 2
  ((1 / 2 : ℝ) : ℂ) • Matrix.of
    ![![(φg : ℂ), (φg⁻¹ : ℂ), 1],
      ![-1, (φg : ℂ), (φg⁻¹ : ℂ)],
      ![-(φg⁻¹ : ℂ), -1, (φg : ℂ)]]

lemma dim3GoldenEigenbasis_def :
    dim3GoldenEigenbasis =
      let φg : ℝ := (1 + Real.sqrt 5) / 2
      ((1 / 2 : ℝ) : ℂ) • Matrix.of
        ![![(φg : ℂ), (φg⁻¹ : ℂ), 1],
          ![-1, (φg : ℂ), (φg⁻¹ : ℂ)],
          ![-(φg⁻¹ : ℂ), -1, (φg : ℂ)]] := by rfl

/-- `dim3GoldenEigenbasis` belongs to $\mathcal{U}(3)$. -/
theorem dim3GoldenEigenbasis_mem_unitaryGroup :
    dim3GoldenEigenbasis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dim3GoldenEigenbasis_def]
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hinv : ((1 + (Real.sqrt 5 : ℂ)) / 2)⁻¹ = ((Real.sqrt 5 : ℂ) - 1) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc ((1 + (Real.sqrt 5 : ℂ)) / 2) * (((Real.sqrt 5 : ℂ) - 1) / 2)
        = ((Real.sqrt 5 : ℂ) ^ 2 - 1) / 4 := by ring
      _ = 1 := by rw [h5]; norm_num
  ext i j; revert i j
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_)
  all_goals
    simp only [Matrix.mul_apply, Matrix.conjTranspose_smul, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.one_apply,
      smul_eq_mul, vec3_eval_zero, vec3_eval_one, vec3_eval_two, Fin.reduceEq, ↓reduceIte,
      Complex.star_def, map_inv₀, map_neg, map_one, Complex.conj_ofReal]
    push_cast
    repeat rw [hinv]
    ring_nf
    repeat rw [h5]
  all_goals ring

/-- Decohering the columns of `dim3GoldenEigenbasis` yields `dim3SimplexTwoDesignFamily` at
$\phi_+ = \arccos\bigl(\frac{-1 - 3\sqrt{5}}{8}\bigr)$. -/
theorem dim3GoldenEigenbasis_decohere_eq (β : Fin 3) :
    decohereState (stdBasisVec 3) (matColState dim3GoldenEigenbasis β) =
      dim3SimplexTwoDesignFamily (Real.arccos ((-1 - 3 * Real.sqrt 5) / 8)) β := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_le : Real.sqrt 5 ≤ 7 / 3 := by
    have hsq : Real.sqrt 5 ^ 2 ≤ (7 / 3 : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 5]
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have harg1 : -1 ≤ (-1 - 3 * Real.sqrt 5) / 8 := by linarith
  have harg2 : (-1 - 3 * Real.sqrt 5) / 8 ≤ 1 := by linarith
  have hcos : Real.cos (Real.arccos ((-1 - 3 * Real.sqrt 5) / 8)) =
      (-1 - 3 * Real.sqrt 5) / 8 := Real.cos_arccos harg1 harg2
  have hsin : Real.sin (Real.arccos ((-1 - 3 * Real.sqrt 5) / 8)) =
      Real.sqrt 3 * (Real.sqrt 5 - 1) / 8 := by
    rw [Real.sin_arccos]
    have h15 : 1 ≤ Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrhs_nn : 0 ≤ Real.sqrt 3 * (Real.sqrt 5 - 1) / 8 := by positivity
    have hsq_eq : (Real.sqrt 3 * (Real.sqrt 5 - 1) / 8) ^ 2 =
        1 - ((-1 - 3 * Real.sqrt 5) / 8) ^ 2 := by
      rw [div_pow, mul_pow, h3]; ring_nf; rw [h5]; ring
    rw [← hsq_eq, Real.sqrt_sq hrhs_nn]
  have h3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin_div : Real.sin (Real.arccos ((-1 - 3 * Real.sqrt 5) / 8)) / (2 * Real.sqrt 3) =
      (Real.sqrt 5 - 1) / 16 := by
    rw [hsin]; field_simp [h3_ne]; ring
  have hinv_c : ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))⁻¹ = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
    congr 1
    refine inv_eq_of_mul_eq_one_right ?_
    nlinarith [h5]
  ext α
  rw [decohereState_apply]
  have hstd : ⟪matColState dim3GoldenEigenbasis β, stdBasisVec 3 α⟫_ℂ =
      star (dim3GoldenEigenbasis α β) := by
    rw [← matColState_one, inner_matColState]; simp [Matrix.conjTranspose_apply]
  rw [hstd, norm_star, ← Complex.normSq_eq_norm_sq]
  clear hstd; revert β α
  refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_)
  all_goals
    simp only [dim3GoldenEigenbasis_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      dim3SimplexTwoDesignFamily_zero, dim3SimplexTwoDesignFamily_one,
      dim3SimplexTwoDesignFamily_two, dim3SimplexPoint_zero, dim3SimplexPoint_one,
      dim3SimplexPoint_two, vec3_eval_zero, vec3_eval_one, vec3_eval_two, neg_div, hcos,
      hsin_div]
    repeat rw [hinv_c]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    norm_num
    ring_nf
    repeat rw [h5]
  all_goals ring

/-- Decohering the columns of `dim3GoldenEigenbasis` in the computational basis yields a
3-point simplex $2$-design in $\Delta_3$. -/
theorem dim3GoldenEigenbasis_decohere_isSimplexDesign_two :
    IsSimplexDesign 3 2 Finset.univ
      (fun β : Fin 3 ↦ decohereState (stdBasisVec 3) (matColState dim3GoldenEigenbasis β)) := by
  simpa only [dim3GoldenEigenbasis_decohere_eq] using
    dim3SimplexTwoDesignFamily_isSimplexDesign_two (Real.arccos ((-1 - 3 * Real.sqrt 5) / 8))

end AlignedAndGoldenBases

/-! ### 4. Non-Existence of 3-Point Simplex 3-Designs in $\Delta_3$ & Eq. (35) (App. B.1) -/

section BaladramObstruction

/-- The cubic-moment squared-error objective $F$ on 3-point ensembles in $\Delta_3$ from
Appendix B.1 (Eq. (34) of `arXiv:2404.18847v1`). -/
noncomputable def baladramCost (p : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ α : Fin 3, ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 3 - 1 / 10) ^ 2 +
    ∑ α : Fin 3, ∑ β : Fin 3,
      (if α ≠ β then ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 2 * p k β - 1 / 30) ^ 2 else 0) +
    ∑ α : Fin 3, ∑ β : Fin 3, ∑ μ : Fin 3,
      (if α ≠ β ∧ β ≠ μ ∧ α ≠ μ then
        ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α * p k β * p k μ - 1 / 60) ^ 2 else 0)

lemma baladramCost_def (p : Fin 3 → Fin 3 → ℝ) :
    baladramCost p =
      ∑ α : Fin 3, ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 3 - 1 / 10) ^ 2 +
        ∑ α : Fin 3, ∑ β : Fin 3,
          (if α ≠ β then ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 2 * p k β - 1 / 30) ^ 2 else 0) +
        ∑ α : Fin 3, ∑ β : Fin 3, ∑ μ : Fin 3,
          (if α ≠ β ∧ β ≠ μ ∧ α ≠ μ then
            ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α * p k β * p k μ - 1 / 60) ^ 2 else 0) := by rfl

private lemma dim3SimplexPoint_prod_eq (φ : ℝ) :
    dim3SimplexPoint φ 0 * dim3SimplexPoint φ 1 * dim3SimplexPoint φ 2 =
      (1 - Real.cos (3 * φ)) / 108 := by
  simp only [dim3SimplexPoint_zero, dim3SimplexPoint_one, dim3SimplexPoint_two, neg_div,
    sin_div_two_sqrt_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  rw [Real.cos_three_mul]
  ring_nf
  repeat rw [h3]
  rw [hs2]
  ring

private lemma dim3SimplexPoint_sum_cubes (φ : ℝ) :
    dim3SimplexPoint φ 0 ^ 3 + dim3SimplexPoint φ 1 ^ 3 + dim3SimplexPoint φ 2 ^ 3 =
      (10 - Real.cos (3 * φ)) / 36 := by
  have hs1 : dim3SimplexPoint φ 0 + dim3SimplexPoint φ 1 + dim3SimplexPoint φ 2 = 1 := by
    simpa [Fin.sum_univ_three] using dim3SimplexPoint_sum_eq_one φ
  have hsp : dim3SimplexPoint φ 0 * dim3SimplexPoint φ 1 +
      dim3SimplexPoint φ 1 * dim3SimplexPoint φ 2 +
      dim3SimplexPoint φ 2 * dim3SimplexPoint φ 0 = 1 / 4 :=
    dim3SimplexPoint_sum_pairwise φ
  have hprod := dim3SimplexPoint_prod_eq φ
  set a := dim3SimplexPoint φ 0
  set b := dim3SimplexPoint φ 1
  set c := dim3SimplexPoint φ 2
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by ring
  rw [hs1, hsp] at hid
  linarith

private lemma dim3SimplexPoint_cyclic_diff_sq (φ : ℝ) :
    (dim3SimplexPoint φ 0 ^ 2 * dim3SimplexPoint φ 1 +
        dim3SimplexPoint φ 1 ^ 2 * dim3SimplexPoint φ 2 +
        dim3SimplexPoint φ 2 ^ 2 * dim3SimplexPoint φ 0 -
      (dim3SimplexPoint φ 0 ^ 2 * dim3SimplexPoint φ 2 +
        dim3SimplexPoint φ 1 ^ 2 * dim3SimplexPoint φ 0 +
        dim3SimplexPoint φ 2 ^ 2 * dim3SimplexPoint φ 1)) ^ 2 =
      (1 - Real.cos (3 * φ) ^ 2) / 432 := by
  simp only [dim3SimplexPoint_zero, dim3SimplexPoint_one, dim3SimplexPoint_two, neg_div,
    sin_div_two_sqrt_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsin3 := Real.sin_three_mul φ
  have hs3 : Real.sin (3 * φ) ^ 2 = 1 - Real.cos (3 * φ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (3 * φ)]
  have hdiff :
      ((1 - Real.cos φ) / 3) ^ 2 * (Real.sqrt 3 * Real.sin φ / 6 + Real.cos φ / 6 + 1 / 3) +
        (Real.sqrt 3 * Real.sin φ / 6 + Real.cos φ / 6 + 1 / 3) ^ 2 *
          (-(Real.sqrt 3 * Real.sin φ / 6) + Real.cos φ / 6 + 1 / 3) +
        (-(Real.sqrt 3 * Real.sin φ / 6) + Real.cos φ / 6 + 1 / 3) ^ 2 *
          ((1 - Real.cos φ) / 3) -
        (((1 - Real.cos φ) / 3) ^ 2 *
            (-(Real.sqrt 3 * Real.sin φ / 6) + Real.cos φ / 6 + 1 / 3) +
          (Real.sqrt 3 * Real.sin φ / 6 + Real.cos φ / 6 + 1 / 3) ^ 2 *
            ((1 - Real.cos φ) / 3) +
          (-(Real.sqrt 3 * Real.sin φ / 6) + Real.cos φ / 6 + 1 / 3) ^ 2 *
            (Real.sqrt 3 * Real.sin φ / 6 + Real.cos φ / 6 + 1 / 3)) =
        Real.sin (3 * φ) * Real.sqrt 3 / 36 := by
    rw [hsin3]
    linear_combination (Real.sin φ * Real.sqrt 3 / 12) * hcs -
      (Real.sin φ ^ 3 * Real.sqrt 3 / 108) * h3
  rw [hdiff, div_pow, mul_pow, h3, hs3]
  ring

/-- Exact closed-form evaluation of `baladramCost` on the parametric 3-point simplex
$2$-design family: $F(\phi) = \frac{100\cos^2(3\phi) + 280\cos(3\phi) + 187}{194400}$. -/
theorem baladramCost_dim3Family_eq (φ : ℝ) :
    baladramCost (dim3SimplexTwoDesignFamily φ) =
      (100 * Real.cos (3 * φ) ^ 2 + 280 * Real.cos (3 * φ) + 187) / 194400 := by
  set p₀ := dim3SimplexPoint φ 0; set p₁ := dim3SimplexPoint φ 1; set p₂ := dim3SimplexPoint φ 2
  set U := p₀ ^ 2 * p₁ + p₁ ^ 2 * p₂ + p₂ ^ 2 * p₀
  set V := p₀ ^ 2 * p₂ + p₁ ^ 2 * p₀ + p₂ ^ 2 * p₁
  have hs1 : p₀ + p₁ + p₂ = 1 := by
    simpa only [Fin.sum_univ_three] using dim3SimplexPoint_sum_eq_one φ
  have hsp : p₀ * p₁ + p₁ * p₂ + p₂ * p₀ = 1 / 4 := dim3SimplexPoint_sum_pairwise φ
  have hprod : p₀ * p₁ * p₂ = (1 - Real.cos (3 * φ)) / 108 := dim3SimplexPoint_prod_eq φ
  have hcubes : p₀ ^ 3 + p₁ ^ 3 + p₂ ^ 3 = (10 - Real.cos (3 * φ)) / 36 :=
    dim3SimplexPoint_sum_cubes φ
  have hUV_add : U + V = (8 + Real.cos (3 * φ)) / 36 := by
    have hid : U + V = (p₀ + p₁ + p₂) * (p₀ * p₁ + p₁ * p₂ + p₂ * p₀) - 3 * p₀ * p₁ * p₂ := by
      dsimp [U, V]; ring
    rw [hid, hs1, hsp, one_mul]; linarith [hprod]
  have hUV_sq : (U - V) ^ 2 = (1 - Real.cos (3 * φ) ^ 2) / 432 :=
    dim3SimplexPoint_cyclic_diff_sq φ
  have hcost_exp :
      baladramCost (dim3SimplexTwoDesignFamily φ) =
        3 * ((1 / 3 : ℝ) * (p₀ ^ 3 + p₁ ^ 3 + p₂ ^ 3) - 1 / 10) ^ 2 +
          3 * ((1 / 3 : ℝ) * U - 1 / 30) ^ 2 + 3 * ((1 / 3 : ℝ) * V - 1 / 30) ^ 2 +
          6 * (p₀ * p₁ * p₂ - 1 / 60) ^ 2 := by
    rw [baladramCost_def]
    simp only [Fin.sum_univ_three, Fin.reduceEq, ne_eq, not_false_eq_true, not_true_eq_false,
      and_self, and_true, true_and, and_false, ↓reduceIte, dim3SimplexTwoDesignFamily_zero,
      dim3SimplexTwoDesignFamily_one, dim3SimplexTwoDesignFamily_two, vec3_eval_zero,
      vec3_eval_one, vec3_eval_two]
    dsimp [U, V]; ring
  have hUV_pair : ((1 / 3 : ℝ) * U - 1 / 30) ^ 2 + ((1 / 3 : ℝ) * V - 1 / 30) ^ 2 =
      ((U + V - 1 / 5) ^ 2 + (U - V) ^ 2) / 18 := by ring
  rw [hcost_exp, hcubes, hprod]
  have hid2 : 3 * ((1 / 3 : ℝ) * U - 1 / 30) ^ 2 + 3 * ((1 / 3 : ℝ) * V - 1 / 30) ^ 2 =
      ((U + V - 1 / 5) ^ 2 + (U - V) ^ 2) / 6 := by linarith [hUV_pair]
  rw [add_assoc (3 * ((1 / 3 : ℝ) * ((10 - Real.cos (3 * φ)) / 36) - 1 / 10) ^ 2),
    hid2, hUV_add, hUV_sq]
  ring

/-- Global positive lower bound $\frac{7}{194400} \le F(\phi)$ on the parametric 3-point simplex
$2$-design family. -/
theorem baladramCost_dim3Family_ge (φ : ℝ) :
    7 / 194400 ≤ baladramCost (dim3SimplexTwoDesignFamily φ) := by
  rw [baladramCost_dim3Family_eq]
  have hc1 : -1 ≤ Real.cos (3 * φ) := Real.neg_one_le_cos (3 * φ)
  have hc2 : Real.cos (3 * φ) ≤ 1 := Real.cos_le_one (3 * φ)
  have hfac : 100 * Real.cos (3 * φ) ^ 2 + 280 * Real.cos (3 * φ) + 187 =
      (Real.cos (3 * φ) + 1) * (100 * Real.cos (3 * φ) + 180) + 7 := by ring
  nlinarith

private lemma baladramCost_eq_zero_of_isSimplexDesign_three {p : Fin 3 → Fin 3 → ℝ}
    (hp : IsSimplexDesign 3 3 Finset.univ p) : baladramCost p = 0 := by
  have hp' := (isSimplexDesign_iff_monomials 3 3 Finset.univ p).mp hp
  have hcube : ∀ α : Fin 3, (1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 3 = 1 / 10 := by
    intro α
    have h := hp'.2.2 (Pi.single α 3) (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at h
    revert α h
    refine fin3_cases ?_ ?_ ?_ <;> intro h <;>
      rw [simplexMonomialExpectation_def] at h <;>
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, pow_zero, mul_one, one_mul] at h ⊢ <;>
      norm_num [Nat.factorial] at h <;> exact h
  have hsq_lin : ∀ α β : Fin 3, α ≠ β →
      (1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 2 * p k β = 1 / 30 := by
    intro α β hαβ
    have h := hp'.2.2 (Pi.single α 2 + Pi.single β 1) (by simp [Finset.sum_add_distrib])
    rw [Finset.card_univ, Fintype.card_fin] at h
    revert α β hαβ h
    refine fin3_ne_cases ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro h
      rw [simplexMonomialExpectation_def] at h
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, Pi.add_apply, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, pow_one, mul_one, one_mul] at h ⊢
      norm_num [Nat.factorial] at h
      rw [← h]
    all_goals ring
  have htriple : ∀ α β μ : Fin 3, α ≠ β → β ≠ μ → α ≠ μ →
      (1 / 3 : ℝ) * ∑ k : Fin 3, p k α * p k β * p k μ = 1 / 60 := by
    intro α β μ h1 h2 h3
    have h := hp'.2.2 (fun _ ↦ 1) (by simp)
    rw [Finset.card_univ, Fintype.card_fin, simplexMonomialExpectation_def] at h
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, pow_one] at h
    norm_num [Nat.factorial] at h
    have hperm : ∀ k : Fin 3, p k α * p k β * p k μ = p k 0 * p k 1 * p k 2 := by
      revert α β μ h1 h2 h3
      refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
        intro h1 h2 h3 k <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | ring
    rw [Fin.sum_univ_three]
    simp_rw [hperm]
    exact h
  rw [baladramCost_def]
  have hs1 : ∑ α : Fin 3, ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 3 - 1 / 10) ^ 2 = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hcube α, sub_self, sq, mul_zero]
  have hs2 : ∑ α : Fin 3, ∑ β : Fin 3,
      (if α ≠ β then ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α ^ 2 * p k β - 1 / 30) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
      split_ifs with h
      · rw [hsq_lin α β h, sub_self, sq, mul_zero]
      · rfl
  have hs3 : ∑ α : Fin 3, ∑ β : Fin 3, ∑ μ : Fin 3,
      (if α ≠ β ∧ β ≠ μ ∧ α ≠ μ then
        ((1 / 3 : ℝ) * ∑ k : Fin 3, p k α * p k β * p k μ - 1 / 60) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
      split_ifs with h
      · rw [htriple α β μ h.1 h.2.1 h.2.2, sub_self, sq, mul_zero]
      · rfl
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- **Appendix B.1 nonexistence theorem** (`\label{app:baladram_invalidation}` of
`arXiv:2404.18847v1`): there exists no 3-point simplex $3$-design in $\Delta_3$ (invalidating
Theorem 3.2 of Baladram 2018 unconditionally across all 3-point configurations). -/
theorem not_exists_three_point_simplexDesign_three_dim_three {ι : Type*} (s : Finset ι)
    (hs : s.card = 3) (p : ι → Fin 3 → ℝ) : ¬ IsSimplexDesign 3 3 s p := by
  intro hp
  let e : Fin 3 ≃ s := (Finset.equivFinOfCardEq hs).symm
  let q : Fin 3 → Fin 3 → ℝ := fun β ↦ p (e β)
  have hq3 : IsSimplexDesign 3 3 Finset.univ q := by
    rw [isSimplexDesign_iff] at hp ⊢
    refine ⟨Finset.univ_nonempty, fun β _ ↦ hp.2.1 (e β).1 (e β).2, fun f hf ↦ ?_⟩
    have hsum : (∑ β : Fin 3, MvPolynomial.eval (q β) f) =
        ∑ i ∈ s, MvPolynomial.eval (p i) f := by
      rw [← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv e (fun β ↦ MvPolynomial.eval (q β) f)
        (fun x : s ↦ MvPolynomial.eval (p x.1) f) (fun _ ↦ rfl)
    have hcard : ((3 : ℕ) : ℝ) = (s.card : ℝ) := by exact_mod_cast hs.symm
    rw [Finset.card_univ, Fintype.card_fin, hsum, hcard]
    exact hp.2.2 f hf
  have hq2 : IsSimplexDesign 3 2 Finset.univ q := isSimplexDesign_mono (by omega : 2 ≤ 3) hq3
  obtain ⟨σ, φ, hφ⟩ := exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign q hq2
  have hfam3 : IsSimplexDesign 3 3 Finset.univ (dim3SimplexTwoDesignFamily φ) := by
    have hperm := isSimplexDesign_perm Finset.univ rfl q σ hq3
    simpa [show (fun β ↦ q (σ β)) = dim3SimplexTwoDesignFamily φ from
      funext fun β ↦ funext fun α ↦ hφ β α] using hperm
  have h0 := baladramCost_eq_zero_of_isSimplexDesign_three hfam3
  have hge := baladramCost_dim3Family_ge φ
  linarith

/-- The printed right-hand side of Eq. (35) in Appendix B.1 of `arXiv:2404.18847v1`. -/
noncomputable def printedBaladramEq35Rhs (φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 / 46656 + Real.sqrt 6 * Real.sin φ / 19440 + 59641 / 1555200

lemma printedBaladramEq35Rhs_def (φ : ℝ) :
    printedBaladramEq35Rhs φ =
      Real.sin φ ^ 2 / 46656 + Real.sqrt 6 * Real.sin φ / 19440 + 59641 / 1555200 := by rfl

/-- Explicit discrepancy witness for Appendix B.1 Eq. (35): at $\phi = 0$, the printed right-hand
side evaluates to $59641 / 1555200$, whereas the true cubic-moment cost equals
$567 / 194400$. -/
theorem printedBaladramEq35Rhs_zero_ne :
    printedBaladramEq35Rhs 0 ≠ baladramCost (dim3SimplexTwoDesignFamily 0) := by
  rw [printedBaladramEq35Rhs_def, baladramCost_dim3Family_eq]
  norm_num

end BaladramObstruction

/-! ### 5. Non-Existence of Cyclic MUB in Dimension $d = 3$ (Appendix C) -/

section NoCyclicMUBDimThree

/-- Diagonal unbiasedness cost $F[H] = \sum_{\alpha=1}^3 (|H_{\alpha\alpha}|^2 - 1/3)^2$ from
Appendix C (Eq. (37) of `arXiv:2404.18847v1`). -/
noncomputable def fhDiagCost (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ∑ α : Fin 3, (‖H α α‖ ^ 2 - 1 / 3) ^ 2

lemma fhDiagCost_def (H : Matrix (Fin 3) (Fin 3) ℂ) :
    fhDiagCost H = ∑ α : Fin 3, (‖H α α‖ ^ 2 - 1 / 3) ^ 2 := by rfl

/-- Cosine-polynomial representation of $F[H]$ in $c_3 = \cos(3\phi)$, $x = \cos w$, and
$y = \cos z$ from Appendix C of `arXiv:2404.18847v1`. -/
noncomputable def fhPoly (c3 x y : ℝ) : ℝ :=
  8 * c3 * x ^ 4 / 27 - 8 * c3 * x ^ 3 * y / 27 + 8 * c3 * x ^ 2 * y ^ 2 / 27 -
    14 * c3 * x ^ 2 / 27 + 4 * c3 * x * y / 27 - 2 * c3 * y ^ 2 / 9 + 8 * c3 / 27 +
    19 * x ^ 4 / 27 + 8 * x ^ 3 * y / 27 + 19 * x ^ 2 * y ^ 2 / 27 - 35 * x ^ 2 / 54 +
    5 * x * y / 27 - 5 * y ^ 2 / 18 + 10 / 27

lemma fhPoly_def (c3 x y : ℝ) :
    fhPoly c3 x y =
      8 * c3 * x ^ 4 / 27 - 8 * c3 * x ^ 3 * y / 27 + 8 * c3 * x ^ 2 * y ^ 2 / 27 -
        14 * c3 * x ^ 2 / 27 + 4 * c3 * x * y / 27 - 2 * c3 * y ^ 2 / 9 + 8 * c3 / 27 +
        19 * x ^ 4 / 27 + 8 * x ^ 3 * y / 27 + 19 * x ^ 2 * y ^ 2 / 27 - 35 * x ^ 2 / 54 +
        5 * x * y / 27 - 5 * y ^ 2 / 18 + 10 / 27 := by rfl

private lemma quad_ge_on_Icc {m A B C y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (hm_pos : m ≤ A + B + C) (hm_neg : m ≤ A - B + C)
    (hcase : A ≤ 0 ∨ (0 ≤ A ∧ 2 * A ≤ |B|) ∨ (0 < A ∧ B ^ 2 ≤ 4 * A * (C - m))) :
    m ≤ A * y ^ 2 + B * y + C := by
  rcases hcase with hA0 | ⟨hA0, hcrit⟩ | ⟨hA0, hdisc⟩
  · have hlin : m ≤ A + B * y + C := by
      have h1 : (1 + y) * (A + B + C) / 2 + (1 - y) * (A - B + C) / 2 = A + B * y + C := by
        ring
      nlinarith
    have hsq : 0 ≤ (-A) * (1 - y ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  · rcases le_total 0 B with hB | hB
    · rw [abs_of_nonneg hB] at hcrit
      have hdiff : A * y ^ 2 + B * y + C - (A - B + C) =
          A * (1 + y) ^ 2 + (B - 2 * A) * (1 + y) := by ring
      have h1 : 0 ≤ A * (1 + y) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
      have h2 : 0 ≤ (B - 2 * A) * (1 + y) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [abs_of_nonpos hB] at hcrit
      have hdiff : A * y ^ 2 + B * y + C - (A + B + C) =
          A * (1 - y) ^ 2 + (-B - 2 * A) * (1 - y) := by ring
      have h1 : 0 ≤ A * (1 - y) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
      have h2 : 0 ≤ (-B - 2 * A) * (1 - y) := mul_nonneg (by linarith) (by linarith)
      linarith
  · have h4 : 0 ≤ 4 * A * (A * y ^ 2 + B * y + C - m) := by
      have hid : 4 * A * (A * y ^ 2 + B * y + C - m) =
          (2 * A * y + B) ^ 2 + (4 * A * (C - m) - B ^ 2) := by ring
      rw [hid]
      linarith [sq_nonneg (2 * A * y + B)]
    nlinarith

private lemma fhPoly_neg_one_ge {x y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    68 / 3993 ≤ fhPoly (-1) x y := by
  let A : ℝ := (22 * x ^ 2 - 3) / 54
  let B : ℝ := x * (16 * x ^ 2 + 1) / 27
  let C : ℝ := (22 * x ^ 4 - 7 * x ^ 2 + 4) / 54
  have hquad : fhPoly (-1) x y = A * y ^ 2 + B * y + C := by
    rw [fhPoly_def]; dsimp [A, B, C]; ring
  rw [hquad]
  have hm_neg : 68 / 3993 ≤ A - B + C := by
    have hsos :
        1331 * 54 * (A - B + C - 68 / 3993) =
          (11 * x - 1) ^ 2 * (2 * (11 * x - 7) ^ 2 + 9) := by
      dsimp [A, B, C]; ring
    have hnn : 0 ≤ (11 * x - 1) ^ 2 * (2 * (11 * x - 7) ^ 2 + 9) := by positivity
    linarith
  have hm_pos : 68 / 3993 ≤ A + B + C := by
    have hsos :
        1331 * 54 * (A + B + C - 68 / 3993) =
          (11 * x + 1) ^ 2 * (2 * (11 * x + 7) ^ 2 + 9) := by
      dsimp [A, B, C]; ring
    have hnn : 0 ≤ (11 * x + 1) ^ 2 * (2 * (11 * x + 7) ^ 2 + 9) := by positivity
    linarith
  refine quad_ge_on_Icc hy1 hy2 hm_pos hm_neg ?_
  by_cases hx_ge : 1 / 4 ≤ x ^ 2
  · right; right
    have hA : 0 < A := by dsimp [A]; linarith
    refine ⟨hA, ?_⟩
    have hdiff :
        323433 * (4 * A * (C - 68 / 3993) - B ^ 2) =
          4 * (11 * x ^ 2 - 5) ^ 2 * (209 * x ^ 2 - 41) := by
      dsimp [A, B, C]; ring
    have hnn : 0 ≤ 4 * (11 * x ^ 2 - 5) ^ 2 * (209 * x ^ 2 - 41) := by
      have h209 : 0 ≤ 209 * x ^ 2 - 41 := by linarith
      positivity
    linarith
  · push Not at hx_ge
    by_cases hA0 : A ≤ 0
    · left; exact hA0
    · right; left
      push Not at hA0
      refine ⟨hA0.le, ?_⟩
      have hB_abs : |B| = |x| * (16 * |x| ^ 2 + 1) / 27 := by
        dsimp [B]
        rw [abs_div, abs_mul, ← sq_abs x, abs_of_pos (by positivity : 0 < 16 * |x| ^ 2 + 1),
          abs_of_pos (by norm_num : (0 : ℝ) < 27)]
      have hA_eq : 2 * A = (22 * |x| ^ 2 - 3) / 27 := by
        dsimp [A]; rw [← sq_abs x]; ring
      have hdiff :
          |B| - 2 * A = (1 - 2 * |x|) * (3 + 7 * |x| - 8 * |x| ^ 2) / 27 := by
        rw [hB_abs, hA_eq]; ring
      have hx_abs_sq : |x| ^ 2 < 1 / 4 := by rw [sq_abs]; exact hx_ge
      have h1 : 0 ≤ 1 - 2 * |x| := by nlinarith [abs_nonneg x]
      have h2 : 0 ≤ 3 + 7 * |x| - 8 * |x| ^ 2 := by nlinarith [abs_nonneg x]
      have hmul : 0 ≤ (1 - 2 * |x|) * (3 + 7 * |x| - 8 * |x| ^ 2) / 27 :=
        div_nonneg (mul_nonneg h1 h2) (by norm_num)
      linarith

private lemma fhPoly_one_ge {x y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    68 / 3993 ≤ fhPoly 1 x y := by
  suffices h : 1 / 48 ≤ fhPoly 1 x y by
    linarith [show (68 : ℝ) / 3993 ≤ 1 / 48 by norm_num]
  let A : ℝ := (2 * x ^ 2 - 1) / 2
  let B : ℝ := x / 3
  let C : ℝ := (6 * x ^ 4 - 7 * x ^ 2 + 4) / 6
  have hquad : fhPoly 1 x y = A * y ^ 2 + B * y + C := by
    rw [fhPoly_def]; dsimp [A, B, C]; ring
  rw [hquad]
  have hm_pos : 1 / 48 ≤ A + B + C := by
    have hsos :
        48 * (A + B + C - 1 / 48) = 48 * (x ^ 2 - 1 / 4) ^ 2 + 16 * (x + 1 / 2) ^ 2 := by
      dsimp [A, B, C]; ring
    linarith [sq_nonneg (x ^ 2 - 1 / 4), sq_nonneg (x + 1 / 2)]
  have hm_neg : 1 / 48 ≤ A - B + C := by
    have hsos :
        48 * (A - B + C - 1 / 48) = 48 * (x ^ 2 - 1 / 4) ^ 2 + 16 * (x - 1 / 2) ^ 2 := by
      dsimp [A, B, C]; ring
    linarith [sq_nonneg (x ^ 2 - 1 / 4), sq_nonneg (x - 1 / 2)]
  refine quad_ge_on_Icc hy1 hy2 hm_pos hm_neg ?_
  by_cases hx_hi : 5 / 8 ≤ x ^ 2
  · right; right
    have hA : 0 < A := by dsimp [A]; linarith
    refine ⟨hA, ?_⟩
    set t : ℝ := x ^ 2 - 5 / 8
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hdisc :
        4 * A * (C - 1 / 48) - B ^ 2 =
          4 * t ^ 3 + 5 * t ^ 2 / 6 + 167 * t / 144 + 97 / 1152 := by
      dsimp [A, B, C, t]; ring
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  · push Not at hx_hi
    by_cases hx_lo : x ^ 2 ≤ 1 / 2
    · left; dsimp [A]; linarith
    · right; left
      push Not at hx_lo
      have hA : 0 ≤ A := by dsimp [A]; linarith
      refine ⟨hA, ?_⟩
      have hB_abs : |B| = |x| / 3 := by
        dsimp [B]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hpol : 36 * (x ^ 2) ^ 2 - 37 * x ^ 2 + 9 =
          36 * (x ^ 2 - 1 / 2) * (x ^ 2 - 5 / 8) + 7 / 2 * (x ^ 2 - 5 / 8) - 1 / 16 := by ring
      have hneg : 36 * (x ^ 2) ^ 2 - 37 * x ^ 2 + 9 < 0 := by
        have h1 : 36 * (x ^ 2 - 1 / 2) * (x ^ 2 - 5 / 8) < 0 := by nlinarith
        linarith
      have hsq_lt : (6 * x ^ 2 - 3) ^ 2 < |x| ^ 2 := by
        rw [sq_abs]
        linarith
      have h2A_nn : 0 ≤ 6 * x ^ 2 - 3 := by linarith
      have hlt : 6 * x ^ 2 - 3 < |x| := by nlinarith [abs_nonneg x]
      rw [hB_abs]
      dsimp [A]
      linarith

/-- Global sharp positive minimum of `fhPoly` on $[-1, 1]^3$:
$68 / 3993 \le \mathrm{fhPoly}(c_3, x, y)$ for all $c_3, x, y \in [-1, 1]$. -/
theorem fhPoly_ge {c3 x y : ℝ} (hc1 : -1 ≤ c3) (hc2 : c3 ≤ 1) (_hx1 : -1 ≤ x) (_hx2 : x ≤ 1)
    (hy1 : -1 ≤ y) (hy2 : y ≤ 1) : 68 / 3993 ≤ fhPoly c3 x y := by
  have hlin : fhPoly c3 x y =
      ((1 - c3) / 2) * fhPoly (-1) x y + ((1 + c3) / 2) * fhPoly 1 x y := by
    simp only [fhPoly_def]; ring
  have h1 : 68 / 3993 ≤ fhPoly (-1) x y := fhPoly_neg_one_ge hy1 hy2
  have h2 : 68 / 3993 ≤ fhPoly 1 x y := fhPoly_one_ge hy1 hy2
  have hw1 : 0 ≤ (1 - c3) / 2 := by linarith
  have hw2 : 0 ≤ (1 + c3) / 2 := by linarith
  rw [hlin]
  nlinarith

/-- Attainability witness for the minimum $68 / 3993$ of `fhPoly` on $[-1, 1]^3$ (corresponding
to $(w, z, \phi) = (\arctan(2\sqrt{30}), \pi, \pi)$ in Appendix C of `arXiv:2404.18847v1`). -/
theorem fhPoly_attained_eq : fhPoly (-1) (1 / 11) (-1) = 68 / 3993 := by
  rw [fhPoly_def]
  norm_num

private lemma fhDiagCost_dim3Family_eq (φ w z : ℝ) :
    let lam : Fin 3 → ℂ :=
      ![1, Complex.exp (((2 * w : ℝ) : ℂ) * Complex.I),
        Complex.exp (((w - z : ℝ) : ℂ) * Complex.I)]
    ∑ β : Fin 3,
        (‖∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ β γ : ℝ) : ℂ) * lam γ‖ ^ 2 - 1 / 3) ^ 2 =
      fhPoly (Real.cos (3 * φ)) (Real.cos w) (Real.cos z) := by
  intro lam
  set p₀ := dim3SimplexPoint φ 0; set p₁ := dim3SimplexPoint φ 1; set p₂ := dim3SimplexPoint φ 2
  set a₀ := Real.cos (w + z); set a₁ := Real.cos (w - z); set a₂ := Real.cos (2 * w)
  have hs2 : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 = 1 / 2 := by
    simpa only [Fin.sum_univ_three] using dim3SimplexPoint_sum_sq φ
  have hsp : p₀ * p₁ + p₁ * p₂ + p₂ * p₀ = 1 / 4 := dim3SimplexPoint_sum_pairwise φ
  have hprod : p₀ * p₁ * p₂ = (1 - Real.cos (3 * φ)) / 108 := dim3SimplexPoint_prod_eq φ
  have hrow_norm : ∀ q₀ q₁ q₂ : ℝ, q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 = 1 / 2 →
      ‖(q₀ : ℂ) * lam 0 + (q₁ : ℂ) * lam 1 + (q₂ : ℂ) * lam 2‖ ^ 2 - 1 / 3 =
        1 / 6 + 2 * (q₁ * q₂ * a₀ + q₂ * q₀ * a₁ + q₀ * q₁ * a₂) := fun q₀ q₁ q₂ hq ↦ by
    have hlam0 : lam 0 = 1 := rfl
    have hlam1 : lam 1 = (Real.cos (2 * w) : ℂ) + (Real.sin (2 * w) : ℂ) * Complex.I := by
      rw [show lam 1 = Complex.exp (((2 * w : ℝ) : ℂ) * Complex.I) from rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hlam2 : lam 2 = (Real.cos (w - z) : ℂ) + (Real.sin (w - z) : ℂ) * Complex.I := by
      rw [show lam 2 = Complex.exp (((w - z : ℝ) : ℂ) * Complex.I) from rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hlam0, hlam1, hlam2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_one, mul_zero,
      sub_zero, zero_mul, add_zero, zero_add]
    have hcs1 : Real.cos (2 * w) ^ 2 + Real.sin (2 * w) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcs2 : Real.cos (w - z) ^ 2 + Real.sin (w - z) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcos_sub : Real.cos (2 * w) * Real.cos (w - z) + Real.sin (2 * w) * Real.sin (w - z) =
        Real.cos (w + z) := by rw [← Real.cos_sub]; congr 1; ring
    have hid :
        (q₀ + q₁ * Real.cos (2 * w) + q₂ * Real.cos (w - z)) ^ 2 +
            (q₁ * Real.sin (2 * w) + q₂ * Real.sin (w - z)) ^ 2 =
          q₀ ^ 2 + q₁ ^ 2 * (Real.cos (2 * w) ^ 2 + Real.sin (2 * w) ^ 2) +
            q₂ ^ 2 * (Real.cos (w - z) ^ 2 + Real.sin (w - z) ^ 2) +
            2 * q₀ * q₁ * Real.cos (2 * w) + 2 * q₀ * q₂ * Real.cos (w - z) +
            2 * q₁ * q₂ * (Real.cos (2 * w) * Real.cos (w - z) +
              Real.sin (2 * w) * Real.sin (w - z)) := by ring
    dsimp [a₀, a₁, a₂]; simp only [← sq]; rw [hid, hcs1, hcs2, hcos_sub]; linarith
  have hr0 :
      ‖∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ 0 γ : ℝ) : ℂ) * lam γ‖ ^ 2 - 1 / 3 =
        1 / 6 + 2 * (p₁ * p₂ * a₀ + p₂ * p₀ * a₁ + p₀ * p₁ * a₂) := by
    rw [Fin.sum_univ_three]; exact hrow_norm p₀ p₁ p₂ hs2
  have hr1 :
      ‖∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ 1 γ : ℝ) : ℂ) * lam γ‖ ^ 2 - 1 / 3 =
        1 / 6 + 2 * (p₀ * p₁ * a₀ + p₁ * p₂ * a₁ + p₂ * p₀ * a₂) := by
    rw [Fin.sum_univ_three]; exact hrow_norm p₂ p₀ p₁ (by linarith)
  have hr2 :
      ‖∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ 2 γ : ℝ) : ℂ) * lam γ‖ ^ 2 - 1 / 3 =
        1 / 6 + 2 * (p₂ * p₀ * a₀ + p₀ * p₁ * a₁ + p₁ * p₂ * a₂) := by
    rw [Fin.sum_univ_three]; exact hrow_norm p₁ p₂ p₀ (by linarith)
  rw [Fin.sum_univ_three, hr0, hr1, hr2]
  have h1 : p₀ + p₁ + p₂ = 1 := by
    simpa only [Fin.sum_univ_three] using dim3SimplexPoint_sum_eq_one φ
  have hu_sum : p₁ * p₂ + p₂ * p₀ + p₀ * p₁ = 1 / 4 := by linarith [hsp]
  have hu_pair : (p₁ * p₂) * (p₂ * p₀) + (p₂ * p₀) * (p₀ * p₁) + (p₀ * p₁) * (p₁ * p₂) =
      (1 - Real.cos (3 * φ)) / 108 := by
    have hmul : (p₁ * p₂) * (p₂ * p₀) + (p₂ * p₀) * (p₀ * p₁) + (p₀ * p₁) * (p₁ * p₂) =
        p₀ * p₁ * p₂ * (p₀ + p₁ + p₂) := by ring
    rw [hmul, h1, hprod, mul_one]
  have hu_sq : (p₁ * p₂) ^ 2 + (p₂ * p₀) ^ 2 + (p₀ * p₁) ^ 2 =
      1 / 16 - (1 - Real.cos (3 * φ)) / 54 := by
    have hid : (p₁ * p₂) ^ 2 + (p₂ * p₀) ^ 2 + (p₀ * p₁) ^ 2 =
        (p₁ * p₂ + p₂ * p₀ + p₀ * p₁) ^ 2 -
          2 * ((p₁ * p₂) * (p₂ * p₀) + (p₂ * p₀) * (p₀ * p₁) + (p₀ * p₁) * (p₁ * p₂)) := by ring
    rw [hid, hu_sum, hu_pair]; ring
  have hsym :
      (1 / 6 + 2 * (p₁ * p₂ * a₀ + p₂ * p₀ * a₁ + p₀ * p₁ * a₂)) ^ 2 +
        (1 / 6 + 2 * (p₀ * p₁ * a₀ + p₁ * p₂ * a₁ + p₂ * p₀ * a₂)) ^ 2 +
        (1 / 6 + 2 * (p₂ * p₀ * a₀ + p₀ * p₁ * a₁ + p₁ * p₂ * a₂)) ^ 2 =
      1 / 12 + 1 / 6 * (a₀ + a₁ + a₂) +
        4 * ((1 / 16 - (1 - Real.cos (3 * φ)) / 54) * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) +
          ((1 - Real.cos (3 * φ)) / 54) * (a₀ * a₁ + a₁ * a₂ + a₂ * a₀)) := by
    have hid :
        (1 / 6 + 2 * (p₁ * p₂ * a₀ + p₂ * p₀ * a₁ + p₀ * p₁ * a₂)) ^ 2 +
          (1 / 6 + 2 * (p₀ * p₁ * a₀ + p₁ * p₂ * a₁ + p₂ * p₀ * a₂)) ^ 2 +
          (1 / 6 + 2 * (p₂ * p₀ * a₀ + p₀ * p₁ * a₁ + p₁ * p₂ * a₂)) ^ 2 =
        1 / 12 + 2 / 3 * (p₁ * p₂ + p₂ * p₀ + p₀ * p₁) * (a₀ + a₁ + a₂) +
          4 * ((p₁ * p₂) ^ 2 + (p₂ * p₀) ^ 2 + (p₀ * p₁) ^ 2) * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) +
          8 * ((p₁ * p₂) * (p₂ * p₀) + (p₂ * p₀) * (p₀ * p₁) + (p₀ * p₁) * (p₁ * p₂)) *
            (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) := by ring
    rw [hid, hu_sum, hu_sq, hu_pair]; ring
  rw [hsym]
  have ha0 : a₀ = Real.cos w * Real.cos z - Real.sin w * Real.sin z := Real.cos_add w z
  have ha1 : a₁ = Real.cos w * Real.cos z + Real.sin w * Real.sin z := Real.cos_sub w z
  have ha2 : a₂ = 2 * Real.cos w ^ 2 - 1 := Real.cos_two_mul w
  have hsw : Real.sin w ^ 2 = 1 - Real.cos w ^ 2 := by linarith [Real.sin_sq_add_cos_sq w]
  have hsz : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := by linarith [Real.sin_sq_add_cos_sq z]
  rw [ha0, ha1, ha2, fhPoly_def]; ring_nf; rw [hsw, hsz]; ring

/-- **Appendix C diagonal lower bound** (`\label{App:noMUBd3}` of `arXiv:2404.18847v1`): for any
unitary/normal $3 \times 3$ matrix $H = V \mathrm{diag}(\lambda) V^\dagger$ whose eigenbasis
decoheres to a simplex $2$-design in $\Delta_3$, `fhDiagCost H ≥ 68 / 3993 > 0`. -/
theorem fhDiagCost_pos_of_decohere_isSimplexDesign_two
    {H V : Matrix (Fin 3) (Fin 3) ℂ} {lam : Fin 3 → ℂ}
    (hH : H = V * Matrix.diagonal lam * Vᴴ)
    (_hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hlam : ∀ α, ‖lam α‖ = 1)
    (hdes : IsSimplexDesign 3 2 Finset.univ
      (fun β : Fin 3 ↦ decohereState (stdBasisVec 3) (matColState Vᴴ β))) :
    68 / 3993 ≤ fhDiagCost H := by
  let p : Fin 3 → Fin 3 → ℝ := fun β ↦ decohereState (stdBasisVec 3) (matColState Vᴴ β)
  obtain ⟨σ, φ, hφ⟩ := exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign p hdes
  have hp_entry : ∀ β γ : Fin 3, p β γ = ‖V β γ‖ ^ 2 := fun β γ ↦ by
    dsimp [p]; rw [decohereState_apply, ← matColState_one, inner_matColState]; simp
  have hdiag : ∀ β : Fin 3,
      H (σ β) (σ β) =
        ∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ β γ : ℝ) : ℂ) * lam γ := fun β ↦ by
    rw [hH]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← hφ β γ, hp_entry (σ β) γ, Complex.star_def, mul_comm (V (σ β) γ * lam γ),
      ← mul_assoc, Complex.conj_mul']
    push_cast; rfl
  have hunit : ∀ u : ℂ, ‖u‖ = 1 →
      Complex.exp (((Complex.arg u : ℝ) : ℂ) * Complex.I) = u := fun u hu ↦ by
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.cos_arg hu_ne, Complex.sin_arg, hu, div_one, div_one]
    exact Complex.re_add_im u
  let u₁ : ℂ := lam 1 * star (lam 0)
  let u₂ : ℂ := lam 2 * star (lam 0)
  have hu₁ : ‖u₁‖ = 1 := by simp [u₁, hlam 1, hlam 0]
  have hu₂ : ‖u₂‖ = 1 := by simp [u₂, hlam 2, hlam 0]
  let w : ℝ := Complex.arg u₁ / 2
  let z : ℝ := Complex.arg u₁ / 2 - Complex.arg u₂
  let μ : Fin 3 → ℂ :=
    ![1, Complex.exp (((2 * w : ℝ) : ℂ) * Complex.I),
      Complex.exp (((w - z : ℝ) : ℂ) * Complex.I)]
  have hμ1 : μ 1 = u₁ := by
    rw [show μ 1 = Complex.exp (((2 * w : ℝ) : ℂ) * Complex.I) from rfl]
    rw [show 2 * w = Complex.arg u₁ by dsimp [w]; ring]; exact hunit u₁ hu₁
  have hμ2 : μ 2 = u₂ := by
    rw [show μ 2 = Complex.exp (((w - z : ℝ) : ℂ) * Complex.I) from rfl]
    rw [show w - z = Complex.arg u₂ by dsimp [w, z]; ring]; exact hunit u₂ hu₂
  have hnorm_eq : ∀ β : Fin 3,
      ‖H (σ β) (σ β)‖ ^ 2 =
        ‖∑ γ : Fin 3, ((dim3SimplexTwoDesignFamily φ β γ : ℝ) : ℂ) * μ γ‖ ^ 2 := fun β ↦ by
    rw [hdiag β, Fin.sum_univ_three, Fin.sum_univ_three]
    have hmul : lam 0 * star (lam 0) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam 0]; norm_num
    have h1 : lam 1 = lam 0 * u₁ := by
      calc lam 1 = lam 1 * (lam 0 * star (lam 0)) := by rw [hmul, mul_one]
        _ = lam 0 * u₁ := by dsimp [u₁]; ring
    have h2 : lam 2 = lam 0 * u₂ := by
      calc lam 2 = lam 2 * (lam 0 * star (lam 0)) := by rw [hmul, mul_one]
        _ = lam 0 * u₂ := by dsimp [u₂]; ring
    have hμ0 : μ 0 = 1 := rfl
    have hfac :
        ((dim3SimplexTwoDesignFamily φ β 0 : ℝ) : ℂ) * lam 0 +
          ((dim3SimplexTwoDesignFamily φ β 1 : ℝ) : ℂ) * lam 1 +
          ((dim3SimplexTwoDesignFamily φ β 2 : ℝ) : ℂ) * lam 2 =
        lam 0 * (((dim3SimplexTwoDesignFamily φ β 0 : ℝ) : ℂ) * μ 0 +
          ((dim3SimplexTwoDesignFamily φ β 1 : ℝ) : ℂ) * μ 1 +
          ((dim3SimplexTwoDesignFamily φ β 2 : ℝ) : ℂ) * μ 2) := by
      rw [hμ0, hμ1, hμ2, h1, h2]; ring
    rw [hfac, norm_mul, hlam 0, one_mul]
  have hcost : fhDiagCost H = fhPoly (Real.cos (3 * φ)) (Real.cos w) (Real.cos z) := by
    rw [fhDiagCost_def, ← Equiv.sum_comp σ (fun α : Fin 3 ↦ (‖H α α‖ ^ 2 - 1 / 3) ^ 2)]
    simp_rw [hnorm_eq]; exact fhDiagCost_dim3Family_eq φ w z
  rw [hcost]
  exact fhPoly_ge (Real.neg_one_le_cos _) (Real.cos_le_one _)
    (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-- **Appendix C Hadamard obstruction**: no rescaled $3 \times 3$ complex Hadamard matrix has an
eigenbasis whose decoherence forms a simplex $2$-design in $\Delta_3$. -/
theorem not_isComplexHadamard_of_eigenbasis_decohere_isSimplexDesign_two
    {H V : Matrix (Fin 3) (Fin 3) ℂ} {lam : Fin 3 → ℂ}
    (hH_had : IsComplexHadamard H)
    (hH_diag : ((1 / Real.sqrt 3 : ℝ) : ℂ) • H = V * Matrix.diagonal lam * Vᴴ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hlam : ∀ α, ‖lam α‖ = 1) :
    ¬ IsSimplexDesign 3 2 Finset.univ
      (fun β : Fin 3 ↦ decohereState (stdBasisVec 3) (matColState Vᴴ β)) := by
  intro hdes
  let U : Matrix (Fin 3) (Fin 3) ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • H
  have hge := fhDiagCost_pos_of_decohere_isSimplexDesign_two hH_diag hV hlam hdes
  have hzero : fhDiagCost U = 0 := by
    rw [fhDiagCost_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hnorm : ‖U α α‖ ^ 2 = 1 / 3 := by
      dsimp [U]
      rw [norm_mul, mul_pow, ((isComplexHadamard_iff).mp hH_had).2 α α, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hnorm, sub_self, sq, mul_zero]
  change 68 / 3993 ≤ fhDiagCost U at hge
  linarith

/-- If a unitary matrix $U \in \mathcal{U}(3)$ has an eigenbasis whose decoherence forms a
simplex $2$-design in $\Delta_3$, then $U$ cannot be unbiased with the computational basis. -/
theorem not_isUnbiasedBasisPair_stdBasisVec_of_eigenbasis_decohere_isSimplexDesign_two
    {U V : Matrix (Fin 3) (Fin 3) ℂ} {lam : Fin 3 → ℂ}
    (hU_diag : U = V * Matrix.diagonal lam * Vᴴ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hlam : ∀ α, ‖lam α‖ = 1)
    (hdes : IsSimplexDesign 3 2 Finset.univ
      (fun β : Fin 3 ↦ decohereState (stdBasisVec 3) (matColState Vᴴ β))) :
    ¬ IsUnbiasedBasisPair (stdBasisVec 3) (matColState U) := by
  intro hunb
  have hge := fhDiagCost_pos_of_decohere_isSimplexDesign_two hU_diag hV hlam hdes
  have hzero : fhDiagCost U = 0 := by
    rw [fhDiagCost_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hub := ((isUnbiasedBasisPair_iff).mp hunb).2.2 α α
    have hinner : ⟪stdBasisVec 3 α, matColState U α⟫_ℂ = U α α := by
      rw [← matColState_one, inner_matColState]
      simp
    rw [hinner] at hub
    norm_num at hub
    rw [hub, sub_self, sq, mul_zero]
  linarith

/-- **Appendix C cyclic-step obstruction**: in dimension $d = 3$, for any $k \in \mathbb{N}$, no
cyclic $2$-design generated by $U \in \mathcal{U}(3)$ can have $U^1$ unbiased with
$U^0 = \mathbb{I}_3$. -/
theorem not_isCyclicDesign_two_of_unbiased_one (k : ℕ) (U : Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ (IsCyclicDesign 3 k 2 U ∧ IsUnbiasedBasisPair (stdBasisVec 3) (matColState U)) := by
  rintro ⟨hcyc, hunb⟩
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := ((isCyclicDesign_iff 3 k 2 U).mp hcyc).1
  obtain ⟨V, lam, hV, hlam, hU_diag⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hU
  have hdes := hcyc.isSimplexDesign_eigenbasis_decohere hU_diag hV hlam
  exact not_isUnbiasedBasisPair_stdBasisVec_of_eigenbasis_decohere_isSimplexDesign_two
    hU_diag hV hlam hdes hunb

/-- **Table 2 ($d = 3, k = 3$) nonexistence theorem**: no unitary $U \in \mathcal{U}(3)$
generates a cyclic $2$-design of $4$ bases ($k = 3$). -/
theorem not_isCyclicDesign_three_three_two (U : Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsCyclicDesign 3 3 2 U := by
  intro hcyc
  have hmub : IsCyclicMUB 3 U := (isCyclicDesign_two_eq_dim_iff_isCyclicMUB (by omega) U).mp hcyc
  have hunb01 : IsUnbiasedBasisPair (stdBasisVec 3) (matColState U) := by
    have hpair := ((isMUB_iff).mp ((isCyclicMUB_iff 3 U).mp hmub).2).2
      (by decide : (0 : Fin 4) ≠ 1)
    have h0 : (fun β : Fin 3 ↦ matColState (U ^ (0 : ℕ)) β) = stdBasisVec 3 := by
      ext β α; simp [pow_zero]
    have h1 : (fun β : Fin 3 ↦ matColState (U ^ (1 : ℕ)) β) = matColState U := by
      ext β α; simp [pow_one]
    simpa only [Fin.val_zero, Fin.val_one, h0, h1] using hpair
  exact not_isCyclicDesign_two_of_unbiased_one 3 U ⟨hcyc, hunb01⟩

/-- **Appendix C main theorem** (`\label{App:noMUBd3}` of `arXiv:2404.18847v1`): there exists no
cyclic MUB in dimension $d = 3$. -/
theorem not_isCyclicMUB_three (U : Matrix (Fin 3) (Fin 3) ℂ) : ¬ IsCyclicMUB 3 U := by
  intro hmub
  exact not_isCyclicDesign_three_three_two U
    ((isCyclicDesign_two_eq_dim_iff_isCyclicMUB (by omega) U).mpr hmub)

end NoCyclicMUBDimThree

end Papers.arxiv_2404_18847
