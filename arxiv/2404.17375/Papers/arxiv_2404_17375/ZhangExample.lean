module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_17375.DefiningEquations

/-!
# Example 1: Violation of Assumption j) in Theorem 4.1 via Zhang's $5 \times 5$ Family

This module formalizes Section 6, Example 1 (`\label{S-5}`, lines 929–1020) of O. I. Kostyukova,
*Properties of the complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`),
giving a complete, self-contained proof under standard Lean axioms using Zhang's $5 \times 5$
trigonometric matrix family $H(\theta)$:

1. **Zhang's $5 \times 5$ trigonometric family and cyclic symmetry**: `zhangH θ`, generating
   vectors `zhangVecA θ` and `zhangVecB θ`, extreme-ray generators `zhangTau j θ`, and
   completely positive dual family `zhangU θ`.
2. **Positive semidefiniteness at $\sum_k \theta_k = \pi$ and copositivity for
   $\sum_k \theta_k \le \pi$**: `zhangH_eq_rankOneSymm_add` (when $\sum_k \theta_k = \pi$),
   `zhangH_mem_copositiveCone` (for $\theta_k > 0$ and $\sum_k \theta_k \le \pi$),
   `zhangU_mem_cpCone`, and complementarity `inner_zhangH_zhangU`.
3. **Zero set $T_a(X^0)$ and Assumptions jj)–jjj) at $\theta^* = (\pi/5, \dots, \pi/5)$**:
   `normZeroSet_zhangH_thetaStar`, `isZeroVertexIndexing_zhangH_thetaStar`,
   `cover_and_exactZeroAnnihilator_zhangH_thetaStar`, and failure of Assumption j)
   `not_isDualStrictlyComplementary_zhangH_zhangU`.
4. **Non-PSD perturbation and failure of Theorem 4.1 without Assumption j)**:
   `zhangH_thetaEps_not_mem_psdCone`, `zhangH_add_zhangU_mem_interior_psdCone`, and
   `counterexample_thm41_without_assumption_j`.

## Main declarations

- `Papers.arxiv_2404_17375.zhangH`, `Papers.arxiv_2404_17375.zhangVecA`,
  `Papers.arxiv_2404_17375.zhangVecB`, `Papers.arxiv_2404_17375.zhangTau`,
  `Papers.arxiv_2404_17375.zhangU`, `Papers.arxiv_2404_17375.zhangThetaStar`,
  `Papers.arxiv_2404_17375.zhangThetaEps`, `Papers.arxiv_2404_17375.zhangNormTau`,
  `Papers.arxiv_2404_17375.zhangPart`.
- `Papers.arxiv_2404_17375.zhangH_mem_copositiveCone`,
  `Papers.arxiv_2404_17375.zhangH_thetaEps_not_mem_psdCone`,
  `Papers.arxiv_2404_17375.counterexample_thm41_without_assumption_j`.

## Source correspondence

`Complement.tex`, Section 6 (`\label{S-5}`, lines 929–1020).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Real
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Zhang's $5 \times 5$ trigonometric matrix family and generating vectors -/

section Definitions

/-- Five-coordinate tuple constructor on `Fin 5 → α` with `rfl` projection lemmas for all five
indices `0, 1, 2, 3, 4`. -/
def vec5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : Fin 5 → α :=
  ![x₀, x₁, x₂, x₃, x₄]

@[simp] lemma vec5_zero {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : vec5 x₀ x₁ x₂ x₃ x₄ 0 = x₀ := rfl
@[simp] lemma vec5_one {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : vec5 x₀ x₁ x₂ x₃ x₄ 1 = x₁ := rfl
@[simp] lemma vec5_two {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : vec5 x₀ x₁ x₂ x₃ x₄ 2 = x₂ := rfl
@[simp] lemma vec5_three {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : vec5 x₀ x₁ x₂ x₃ x₄ 3 = x₃ := rfl
@[simp] lemma vec5_four {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : vec5 x₀ x₁ x₂ x₃ x₄ 4 = x₄ := rfl

/-- Explicit row-indexed matrix constructor for Zhang's $5 \times 5$ trigonometric matrix. -/
noncomputable def zhangRawMatrix (θ : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (vec5
    (vec5 1 (-cos (θ 3)) (cos (θ 3 + θ 4)) (cos (θ 1 + θ 2)) (-cos (θ 2)))
    (vec5 (-cos (θ 3)) 1 (-cos (θ 4)) (cos (θ 0 + θ 4)) (cos (θ 2 + θ 3)))
    (vec5 (cos (θ 3 + θ 4)) (-cos (θ 4)) 1 (-cos (θ 0)) (cos (θ 0 + θ 1)))
    (vec5 (cos (θ 1 + θ 2)) (cos (θ 0 + θ 4)) (-cos (θ 0)) 1 (-cos (θ 1)))
    (vec5 (-cos (θ 2)) (cos (θ 2 + θ 3)) (cos (θ 0 + θ 1)) (-cos (θ 1)) 1))

/-- Zhang's $5 \times 5$ symmetric trigonometric matrix $H(\theta) \in \mathbb{S}(5)$ for
$\theta = (\theta_0, \theta_1, \theta_2, \theta_3, \theta_4) : \mathrm{Fin}\, 5 \to \mathbb{R}$. -/
noncomputable def zhangH (θ : Fin 5 → ℝ) : Matrix.SymmFrobenius (Fin 5) :=
  Matrix.SymmFrobenius.ofIsSymm (zhangRawMatrix θ)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zhangRawMatrix])

/-- Definitional entry formula for `zhangH θ`. -/
lemma toMatrix_zhangH_def (θ : Fin 5 → ℝ) :
    (zhangH θ).toMatrix = zhangRawMatrix θ := rfl

/-- First rank-one generating vector $a(\theta) \in \mathbb{R}^5$ for Zhang's matrix. -/
noncomputable def zhangVecA (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 (cos (θ 3 + θ 4)) (-cos (θ 4)) 1 (-cos (θ 0)) (cos (θ 0 + θ 1))

/-- Definitional formula for `zhangVecA θ`. -/
lemma zhangVecA_def (θ : Fin 5 → ℝ) :
    zhangVecA θ = vec5 (cos (θ 3 + θ 4)) (-cos (θ 4)) 1 (-cos (θ 0)) (cos (θ 0 + θ 1)) := rfl

/-- Second rank-one generating vector $b(\theta) \in \mathbb{R}^5$ for Zhang's matrix. -/
noncomputable def zhangVecB (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 (sin (θ 3 + θ 4)) (-sin (θ 4)) 0 (sin (θ 0)) (-sin (θ 0 + θ 1))

/-- Definitional formula for `zhangVecB θ`. -/
lemma zhangVecB_def (θ : Fin 5 → ℝ) :
    zhangVecB θ = vec5 (sin (θ 3 + θ 4)) (-sin (θ 4)) 0 (sin (θ 0)) (-sin (θ 0 + θ 1)) := rfl

/-- Extreme-ray generator vectors $\tau(j, \theta) \in \mathbb{R}^5$ ($j \in \mathrm{Fin}\, 5$). -/
noncomputable def zhangTau (j : Fin 5) (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  match j with
  | 0 => vec5 (sin (θ 4)) (sin (θ 3 + θ 4)) (sin (θ 3)) 0 0
  | 1 => vec5 0 (sin (θ 0)) (sin (θ 0 + θ 4)) (sin (θ 4)) 0
  | 2 => vec5 0 0 (sin (θ 1)) (sin (θ 0 + θ 1)) (sin (θ 0))
  | 3 => vec5 (sin (θ 1)) 0 0 (sin (θ 2)) (sin (θ 1 + θ 2))
  | 4 => vec5 (sin (θ 2 + θ 3)) (sin (θ 2)) 0 0 (sin (θ 3))

/-- Dual completely positive matrix
$U(\theta) = \sum_{j=0}^4 \tau(j, \theta)\tau(j, \theta)^\top \in \mathcal{CP}(5)$. -/
noncomputable def zhangU (θ : Fin 5 → ℝ) : Matrix.SymmFrobenius (Fin 5) :=
  ∑ j : Fin 5, rankOneSymm (zhangTau j θ)

/-- Definitional formula for `zhangU θ`. -/
lemma zhangU_def (θ : Fin 5 → ℝ) :
    zhangU θ = ∑ j : Fin 5, rankOneSymm (zhangTau j θ) := rfl

/-- Base parameter $\theta^* = (\pi/5, \pi/5, \pi/5, \pi/5, \pi/5)$. -/
noncomputable def zhangThetaStar : Fin 5 → ℝ :=
  fun _ ↦ π / 5

/-- Evaluation formula for `zhangThetaStar`. -/
@[simp, grind =] lemma zhangThetaStar_apply (k : Fin 5) : zhangThetaStar k = π / 5 := rfl

/-- Perturbed parameter curve $\theta(\varepsilon) = (\pi/5 - \varepsilon, \pi/5, \pi/5, \pi/5,
\pi/5)$. -/
noncomputable def zhangThetaEps (ε : ℝ) : Fin 5 → ℝ :=
  vec5 (π / 5 - ε) (π / 5) (π / 5) (π / 5) (π / 5)

/-- Normalized vertices $\hat{\tau}(j) = \ell_1(\tau(j, \theta^*))^{-1} \tau(j, \theta^*) \in
T_a(H(\theta^*))$. -/
noncomputable def zhangNormTau (j : Fin 5) : Fin 5 → ℝ :=
  (l1Norm (zhangTau j zhangThetaStar))⁻¹ • zhangTau j zhangThetaStar

/-- Singleton maximal compatibility cover $J(0) = \{0, 1, 2, 3, 4\}$ at $\theta^*$. -/
def zhangPart : Fin 1 → Finset (Fin 5) :=
  fun _ ↦ Finset.univ

end Definitions

/-! ### 2. Cyclic symmetry, rank-two PSD factorization, and copositivity of $H(\theta)$ -/

section CopositivityAndFactorization

private def cycTheta (θ : Fin 5 → ℝ) (j : Fin 5) : Fin 5 → ℝ :=
  fun k ↦ θ (k + j)

private def cycVec (v : Fin 5 → ℝ) (j : Fin 5) : Fin 5 → ℝ :=
  fun k ↦ v (k - j)

private lemma zhangH_cycTheta (θ : Fin 5 → ℝ) (j r c : Fin 5) :
    (zhangH (cycTheta θ j)).toMatrix (r - j) (c - j) = (zhangH θ).toMatrix r c := by
  have hm1 : (-1 : Fin 5) = 4 := by decide
  have hm2 : (-2 : Fin 5) = 3 := by decide
  have hm3 : (-3 : Fin 5) = 2 := by decide
  have hm4 : (-4 : Fin 5) = 1 := by decide
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [zhangH, zhangRawMatrix, cycTheta, hm1, hm2, hm3, hm4] <;>
    ring_nf

private lemma zhangTau_eq_cycVec (j : Fin 5) (θ : Fin 5 → ℝ) :
    zhangTau j θ = cycVec (zhangTau 0 (cycTheta θ j)) j := by
  have hm1 : (-1 : Fin 5) = 4 := by decide
  have hm2 : (-2 : Fin 5) = 3 := by decide
  have hm3 : (-3 : Fin 5) = 2 := by decide
  have hm4 : (-4 : Fin 5) = 1 := by decide
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [zhangTau, cycVec, cycTheta, add_comm, hm1, hm2, hm3, hm4]

private lemma mulVec_cycVec (M : Matrix (Fin 5) (Fin 5) ℝ) (v : Fin 5 → ℝ) (j k : Fin 5) :
    (M *ᵥ cycVec v j) k = ∑ q : Fin 5, M k (q + j) * v q := by
  simp only [Matrix.mulVec, dotProduct, cycVec]
  rw [← Equiv.sum_comp (Equiv.addRight j) (fun q : Fin 5 ↦ M k q * v (q - j))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

private lemma zhangH_mulVec_zhangTau_apply (θ : Fin 5 → ℝ) (j k : Fin 5) :
    ((zhangH θ).toMatrix *ᵥ zhangTau j θ) k =
      ((zhangH (cycTheta θ j)).toMatrix *ᵥ zhangTau 0 (cycTheta θ j)) (k - j) := by
  rw [zhangTau_eq_cycVec, mulVec_cycVec]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h := zhangH_cycTheta θ j k (q + j)
  simp only [add_sub_cancel_right] at h
  rw [h]

private lemma quadForm_zhangH_cycVec (θ : Fin 5 → ℝ) (j : Fin 5) (t : Fin 5 → ℝ) :
    cycVec t j ⬝ᵥ ((zhangH θ).toMatrix *ᵥ cycVec t j) =
      t ⬝ᵥ ((zhangH (cycTheta θ j)).toMatrix *ᵥ t) := by
  simp only [dotProduct, mulVec_cycVec]
  rw [← Equiv.sum_comp (Equiv.addRight j)
    (fun r : Fin 5 ↦ cycVec t j r * ∑ q : Fin 5, (zhangH θ).toMatrix r (q + j) * t q)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Equiv.coe_addRight, cycVec, add_sub_cancel_right, Matrix.mulVec, dotProduct]
  refine congrArg (t r * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  have h := zhangH_cycTheta θ j (r + j) (q + j)
  simp only [add_sub_cancel_right] at h
  rw [h]

/-- Exact trigonometric formulas for the five entries of $H(\theta) \tau(0, \theta)$. -/
private lemma zhangH_mulVec_zhangTau_zero (θ : Fin 5 → ℝ) :
    ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) 0 = 0 ∧
    ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) 1 = 0 ∧
    ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) 2 = 0 ∧
    ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) 3 =
      sin (θ 4) * (cos (θ 1 + θ 2) + cos (θ 0 + θ 3 + θ 4)) ∧
    ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) 4 =
      sin (θ 3) * (cos (θ 0 + θ 1) + cos (θ 2 + θ 3 + θ 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, zhangH, zhangRawMatrix, zhangTau,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, mul_zero, add_zero, one_mul, sin_add, cos_add]
    linear_combination -sin (θ 4) * sin_sq_add_cos_sq (θ 3)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, zhangH, zhangRawMatrix, zhangTau,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, mul_zero, add_zero, one_mul, sin_add, cos_add]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, zhangH, zhangRawMatrix, zhangTau,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, mul_zero, add_zero, one_mul, sin_add, cos_add]
    linear_combination -sin (θ 3) * sin_sq_add_cos_sq (θ 4)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, zhangH, zhangRawMatrix, zhangTau,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, mul_zero, add_zero, cos_add, sin_add]
    linear_combination cos (θ 0) * sin (θ 3) * sin_sq_add_cos_sq (θ 4)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, zhangH, zhangRawMatrix, zhangTau,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, mul_zero, add_zero, cos_add, sin_add]
    linear_combination cos (θ 2) * sin (θ 4) * sin_sq_add_cos_sq (θ 3)

/-- Whenever $\sum_{k=0}^4 \theta_k = \pi$, Zhang's matrix admits the rank-two positive
semidefinite factorization $H(\theta) = a(\theta)a(\theta)^\top + b(\theta)b(\theta)^\top$. -/
theorem zhangH_eq_rankOneSymm_add {θ : Fin 5 → ℝ} (hsum : ∑ k : Fin 5, θ k = π) :
    zhangH θ = rankOneSymm (zhangVecA θ) + rankOneSymm (zhangVecB θ) := by
  rw [Fin.sum_univ_five] at hsum
  have h03 : -cos (θ 0 + (θ 3 + θ 4)) = cos (θ 1 + θ 2) := by
    have h1 : θ 0 + (θ 3 + θ 4) = π - (θ 1 + θ 2) := by linarith
    rw [h1, cos_pi_sub, neg_neg]
  have h04 : cos ((θ 0 + θ 1) + (θ 3 + θ 4)) = -cos (θ 2) := by
    have h1 : (θ 0 + θ 1) + (θ 3 + θ 4) = π - θ 2 := by linarith
    rw [h1, cos_pi_sub]
  have h14 : -cos ((θ 0 + θ 1) + θ 4) = cos (θ 2 + θ 3) := by
    have h1 : (θ 0 + θ 1) + θ 4 = π - (θ 2 + θ 3) := by linarith
    rw [h1, cos_pi_sub, neg_neg]
  have hc3 : cos ((θ 3 + θ 4) - θ 4) = cos (θ 3) := by rw [add_sub_cancel_right]
  have hc1 : cos ((θ 0 + θ 1) - θ 0) = cos (θ 1) := by rw [add_sub_cancel_left]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [zhangH, zhangRawMatrix, map_add, Matrix.add_apply, toMatrix_rankOneSymm_apply,
      zhangVecA, zhangVecB, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
      vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four]
  all_goals first
    | (norm_num; done)
    | (have h := sin_sq_add_cos_sq (θ 3 + θ 4); linear_combination -h)
    | (have h := sin_sq_add_cos_sq (θ 4); linear_combination -h)
    | (have h := sin_sq_add_cos_sq (θ 0); linear_combination -h)
    | (have h := sin_sq_add_cos_sq (θ 0 + θ 1); linear_combination -h)
    | (have h := cos_sub (θ 3 + θ 4) (θ 4); linear_combination hc3 - h)
    | (have h := cos_sub (θ 0 + θ 1) (θ 0); linear_combination hc1 - h)
    | (have h := cos_add (θ 0) (θ 4); linear_combination h)
    | (have h := cos_add (θ 0) (θ 3 + θ 4); linear_combination -h03 - h)
    | (have h := cos_add (θ 0 + θ 1) (θ 3 + θ 4); linear_combination -h04 + h)
    | (have h := cos_add (θ 0 + θ 1) (θ 4); linear_combination -h14 - h)

/-- Nonnegativity of $H(\theta) \tau(j, \theta)$ when $\theta_k > 0$ and $\sum_k \theta_k \le \pi$.
-/
private lemma zhangH_mulVec_zhangTau_nonneg {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π) (j k : Fin 5) :
    0 ≤ ((zhangH θ).toMatrix *ᵥ zhangTau j θ) k := by
  rw [zhangH_mulVec_zhangTau_apply]
  let θ' := cycTheta θ j
  have hpos' : ∀ q : Fin 5, 0 < θ' q := fun q ↦ hpos (q + j)
  have hsum' : θ' 0 + θ' 1 + θ' 2 + θ' 3 + θ' 4 ≤ π := by
    have hcyc : ∑ q : Fin 5, θ' q = ∑ q : Fin 5, θ q :=
      Equiv.sum_comp (Equiv.addRight j) θ
    rw [Fin.sum_univ_five] at hcyc
    linarith
  obtain ⟨h0, h1, h2, h3, h4⟩ := zhangH_mulVec_zhangTau_zero θ'
  have hcos_sum : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ π → 0 ≤ cos a + cos b := by
    intro a b ha hb hab
    have hle : cos (π - b) ≤ cos a :=
      cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)
    rw [cos_pi_sub] at hle
    linarith
  generalize hq : k - j = q
  fin_cases q <;> dsimp [θ'] at h0 h1 h2 h3 h4 ⊢
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]
    refine mul_nonneg (sin_pos_of_pos_of_lt_pi (hpos' 4)
      (by linarith [hpos' 0, hpos' 1, hpos' 2, hpos' 3])).le ?_
    exact hcos_sum (θ' 1 + θ' 2) (θ' 0 + θ' 3 + θ' 4)
      (by linarith [hpos' 1, hpos' 2]) (by linarith [hpos' 0, hpos' 3, hpos' 4]) (by linarith)
  · rw [h4]
    refine mul_nonneg (sin_pos_of_pos_of_lt_pi (hpos' 3)
      (by linarith [hpos' 0, hpos' 1, hpos' 2, hpos' 4])).le ?_
    exact hcos_sum (θ' 0 + θ' 1) (θ' 2 + θ' 3 + θ' 4)
      (by linarith [hpos' 0, hpos' 1]) (by linarith [hpos' 2, hpos' 3, hpos' 4]) (by linarith)

/-- Copositivity of every $4 \times 4$ principal submatrix of $H(\theta)$ (case $u_2 = 0$) when
$\theta_k > 0$ and $\sum_k \theta_k \le \pi$, proved via Diananda's rank-two Gram plus nonnegative
off-diagonal decomposition. -/
private lemma quadForm_zhangH_nonneg_of_apply_two_eq_zero {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π)
    {u : Fin 5 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu2 : u 2 = 0) :
    0 ≤ u ⬝ᵥ ((zhangH θ).toMatrix *ᵥ u) := by
  rw [Fin.sum_univ_five] at hsum
  let φ0 : ℝ := -(θ 1 + θ 2)
  let φ1 : ℝ := -π - (θ 1 + θ 2 + θ 3)
  let φ3 : ℝ := 0
  let φ4 : ℝ := π - θ 1
  let sc : ℝ := u 0 * cos φ0 + u 1 * cos φ1 + u 3 * cos φ3 + u 4 * cos φ4
  let ss : ℝ := u 0 * sin φ0 + u 1 * sin φ1 + u 3 * sin φ3 + u 4 * sin φ4
  let c13 : ℝ := cos (θ 0 + θ 4) + cos (θ 1 + θ 2 + θ 3)
  have hc13_nn : 0 ≤ c13 := by
    have hle : cos (π - (θ 1 + θ 2 + θ 3)) ≤ cos (θ 0 + θ 4) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hpos 0, hpos 4])
        (by linarith [hpos 1, hpos 2, hpos 3]) (by linarith)
    rw [cos_pi_sub] at hle
    dsimp only [c13]
    linarith
  have hcos_pairs :
      cos (φ0 - φ1) = -cos (θ 3) ∧
      cos (φ0 - φ3) = cos (θ 1 + θ 2) ∧
      cos (φ0 - φ4) = -cos (θ 2) ∧
      cos (φ1 - φ3) = -cos (θ 1 + θ 2 + θ 3) ∧
      cos (φ1 - φ4) = cos (θ 2 + θ 3) ∧
      cos (φ3 - φ4) = -cos (θ 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have heq : φ0 - φ1 = θ 3 + π := by dsimp only [φ0, φ1]; ring
      rw [heq, cos_add_pi]
    · have heq : φ0 - φ3 = -(θ 1 + θ 2) := by dsimp only [φ0, φ3]; ring
      rw [heq, cos_neg]
    · have heq : φ0 - φ4 = -(θ 2 + π) := by dsimp only [φ0, φ4]; ring
      rw [heq, cos_neg, cos_add_pi]
    · have heq : φ1 - φ3 = -((θ 1 + θ 2 + θ 3) + π) := by dsimp only [φ1, φ3]; ring
      rw [heq, cos_neg, cos_add_pi]
    · have heq : φ1 - φ4 = -((θ 2 + θ 3) + 2 * π) := by dsimp only [φ1, φ4]; ring
      rw [heq, cos_neg, cos_add_two_pi]
    · have heq : φ3 - φ4 = -(π - θ 1) := by dsimp only [φ3, φ4]; ring
      rw [heq, cos_neg, cos_pi_sub]
  obtain ⟨hp01, hp03, hp04, hp13, hp14, hp34⟩ := hcos_pairs
  have hquad_eq : u ⬝ᵥ ((zhangH θ).toMatrix *ᵥ u) = sc ^ 2 + ss ^ 2 + 2 * c13 * u 1 * u 3 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, zhangH, zhangRawMatrix, hu2,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, vec5_zero, vec5_one, vec5_two,
      vec5_three, vec5_four, zero_mul, mul_zero, add_zero, one_mul]
    have h0 : 1 - (cos φ0 ^ 2 + sin φ0 ^ 2) = 0 := by
      have h := sin_sq_add_cos_sq φ0; linarith
    have h1 : 1 - (cos φ1 ^ 2 + sin φ1 ^ 2) = 0 := by
      have h := sin_sq_add_cos_sq φ1; linarith
    have h3 : 1 - (cos φ3 ^ 2 + sin φ3 ^ 2) = 0 := by
      have h := sin_sq_add_cos_sq φ3; linarith
    have h4 : 1 - (cos φ4 ^ 2 + sin φ4 ^ 2) = 0 := by
      have h := sin_sq_add_cos_sq φ4; linarith
    have hc01 : -cos (θ 3) - (cos φ0 * cos φ1 + sin φ0 * sin φ1) = 0 := by
      rw [← cos_sub, hp01, sub_self]
    have hc03 : cos (θ 1 + θ 2) - (cos φ0 * cos φ3 + sin φ0 * sin φ3) = 0 := by
      rw [← cos_sub, hp03, sub_self]
    have hc04 : -cos (θ 2) - (cos φ0 * cos φ4 + sin φ0 * sin φ4) = 0 := by
      rw [← cos_sub, hp04, sub_self]
    have hc13' : -cos (θ 1 + θ 2 + θ 3) - (cos φ1 * cos φ3 + sin φ1 * sin φ3) = 0 := by
      rw [← cos_sub, hp13, sub_self]
    have hc14 : cos (θ 2 + θ 3) - (cos φ1 * cos φ4 + sin φ1 * sin φ4) = 0 := by
      rw [← cos_sub, hp14, sub_self]
    have hc34 : -cos (θ 1) - (cos φ3 * cos φ4 + sin φ3 * sin φ4) = 0 := by
      rw [← cos_sub, hp34, sub_self]
    dsimp only [sc, ss, c13]
    linear_combination (u 0 ^ 2) * h0 + (u 1 ^ 2) * h1 + (u 3 ^ 2) * h3 + (u 4 ^ 2) * h4 +
      2 * u 0 * u 1 * hc01 + 2 * u 0 * u 3 * hc03 + 2 * u 0 * u 4 * hc04 +
      2 * u 1 * u 3 * hc13' + 2 * u 1 * u 4 * hc14 + 2 * u 3 * u 4 * hc34
  rw [hquad_eq]
  have h13_nn : 0 ≤ 2 * c13 * u 1 * u 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc13_nn) (hu_nn 1)) (hu_nn 3)
  linarith [sq_nonneg sc, sq_nonneg ss]

private lemma quadForm_zhangH_nonneg_of_exists_eq_zero {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π)
    {t : Fin 5 → ℝ} (ht_nn : ∀ k, 0 ≤ t k) (hzero : ∃ k₀ : Fin 5, t k₀ = 0) :
    0 ≤ t ⬝ᵥ ((zhangH θ).toMatrix *ᵥ t) := by
  obtain ⟨k₀, hk₀⟩ := hzero
  let j : Fin 5 := k₀ - 2
  let u : Fin 5 → ℝ := fun q ↦ t (q + j)
  have ht_eq : t = cycVec u j := by
    ext k
    simp only [cycVec, u, sub_add_cancel]
  rw [ht_eq, quadForm_zhangH_cycVec]
  have hpos' : ∀ q : Fin 5, 0 < cycTheta θ j q := fun q ↦ hpos (q + j)
  have hsum' : ∑ q : Fin 5, cycTheta θ j q ≤ π := by
    have hcyc : ∑ q : Fin 5, cycTheta θ j q = ∑ q : Fin 5, θ q :=
      Equiv.sum_comp (Equiv.addRight j) θ
    linarith
  have hu2 : u 2 = 0 := by
    have h2 : (2 : Fin 5) + (k₀ - 2) = k₀ := add_sub_cancel 2 k₀
    simp only [u, j, h2, hk₀]
  exact quadForm_zhangH_nonneg_of_apply_two_eq_zero hpos' hsum' (fun q ↦ ht_nn (q + j)) hu2

/-- **Zhang's copositivity theorem (2018)**: whenever $\theta_k > 0$ for all $k \in
\mathrm{Fin}\, 5$ and $\sum_{k=0}^4 \theta_k \le \pi$, the matrix $H(\theta)$ belongs to
$\mathcal{COP}(5)$. -/
theorem zhangH_mem_copositiveCone {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π) :
    zhangH θ ∈ copositiveCone (Fin 5) := by
  intro t ht_nn
  have hsum5 : θ 0 + θ 1 + θ 2 + θ 3 + θ 4 ≤ π := by
    simpa only [Fin.sum_univ_five] using hsum
  have hτ0_pos : 0 < zhangTau 0 θ 0 :=
    sin_pos_of_pos_of_lt_pi (hpos 4) (by linarith [hpos 0, hpos 1, hpos 2, hpos 3])
  have hτ1_pos : 0 < zhangTau 0 θ 1 :=
    sin_pos_of_pos_of_lt_pi (by linarith [hpos 3, hpos 4]) (by linarith [hpos 0, hpos 1, hpos 2])
  have hτ2_pos : 0 < zhangTau 0 θ 2 :=
    sin_pos_of_pos_of_lt_pi (hpos 3) (by linarith [hpos 0, hpos 1, hpos 2, hpos 4])
  let lam : ℝ := min (t 0 / zhangTau 0 θ 0) (min (t 1 / zhangTau 0 θ 1) (t 2 / zhangTau 0 θ 2))
  have hlam_nn : 0 ≤ lam :=
    le_min (div_nonneg (ht_nn 0) hτ0_pos.le)
      (le_min (div_nonneg (ht_nn 1) hτ1_pos.le) (div_nonneg (ht_nn 2) hτ2_pos.le))
  let t' : Fin 5 → ℝ := fun k ↦ t k - lam * zhangTau 0 θ k
  have ht'_nn : ∀ k : Fin 5, 0 ≤ t' k := fun k ↦ by
    dsimp [t']
    fin_cases k <;> dsimp
    · have hle0 : lam ≤ t 0 / zhangTau 0 θ 0 := min_le_left _ _
      have hle : lam * zhangTau 0 θ 0 ≤ t 0 := (le_div_iff₀ hτ0_pos).mp hle0
      linarith
    · have hle1 : lam ≤ t 1 / zhangTau 0 θ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hle : lam * zhangTau 0 θ 1 ≤ t 1 := (le_div_iff₀ hτ1_pos).mp hle1
      linarith
    · have hle2 : lam ≤ t 2 / zhangTau 0 θ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hle : lam * zhangTau 0 θ 2 ≤ t 2 := (le_div_iff₀ hτ2_pos).mp hle2
      linarith
    · simp [zhangTau, ht_nn 3]
    · simp [zhangTau, ht_nn 4]
  have ht'_zero : ∃ k₀ : Fin 5, t' k₀ = 0 := by
    rcases le_total (t 0 / zhangTau 0 θ 0)
        (min (t 1 / zhangTau 0 θ 1) (t 2 / zhangTau 0 θ 2)) with h0 | h12
    · refine ⟨0, ?_⟩
      have hlam_eq : lam = t 0 / zhangTau 0 θ 0 := min_eq_left h0
      dsimp only [t']
      rw [hlam_eq, div_mul_cancel₀ _ hτ0_pos.ne', sub_self]
    · rcases le_total (t 1 / zhangTau 0 θ 1) (t 2 / zhangTau 0 θ 2) with h1 | h2
      · refine ⟨1, ?_⟩
        have hlam_eq : lam = t 1 / zhangTau 0 θ 1 := (min_eq_right h12).trans (min_eq_left h1)
        dsimp only [t']
        rw [hlam_eq, div_mul_cancel₀ _ hτ1_pos.ne', sub_self]
      · refine ⟨2, ?_⟩
        have hlam_eq : lam = t 2 / zhangTau 0 θ 2 := (min_eq_right h12).trans (min_eq_right h2)
        dsimp only [t']
        rw [hlam_eq, div_mul_cancel₀ _ hτ2_pos.ne', sub_self]
  have ht'_quad : 0 ≤ t' ⬝ᵥ ((zhangH θ).toMatrix *ᵥ t') :=
    quadForm_zhangH_nonneg_of_exists_eq_zero hpos hsum ht'_nn ht'_zero
  have hτ0_quad : zhangTau 0 θ ⬝ᵥ ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) = 0 := by
    obtain ⟨hz0, hz1, hz2, -, -⟩ := zhangH_mulVec_zhangTau_zero θ
    simp only [dotProduct, Fin.sum_univ_five]
    rw [hz0, hz1, hz2]
    simp [zhangTau]
  have hcross : 0 ≤ t' ⬝ᵥ ((zhangH θ).toMatrix *ᵥ zhangTau 0 θ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ht'_nn k) (zhangH_mulVec_zhangTau_nonneg hpos hsum 0 k)
  have ht_split : t = t' + lam • zhangTau 0 θ := by
    ext k; simp [t', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ht_split, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    (zhangH θ).isSymm_toMatrix.dotProduct_mulVec_comm (x := zhangTau 0 θ) (y := t'),
    hτ0_quad]
  simp only [smul_eq_mul]
  nlinarith

/-- Whenever $\theta_k > 0$ for all $k \in \mathrm{Fin}\, 5$ and $\sum_{k=0}^4 \theta_k \le \pi$,
$U(\theta) = \sum_{j=0}^4 \tau(j, \theta)\tau(j, \theta)^\top$ belongs to $\mathcal{CP}(5)$. -/
theorem zhangU_mem_cpCone {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π) :
    zhangU θ ∈ cpCone (Fin 5) := by
  have hsum5 : θ 0 + θ 1 + θ 2 + θ 3 + θ 4 ≤ π := by
    simpa only [Fin.sum_univ_five] using hsum
  refine Submodule.sum_mem (cpCone (Fin 5)).toPointedCone fun j _ ↦
    rankOneSymm_mem_cpCone fun k ↦ ?_
  rw [zhangTau_eq_cycVec]
  let θ' := cycTheta θ j
  have hpos' : ∀ q : Fin 5, 0 < θ' q := fun q ↦ hpos (q + j)
  have hsum' : θ' 0 + θ' 1 + θ' 2 + θ' 3 + θ' 4 ≤ π := by
    have hcyc : ∑ q : Fin 5, θ' q = ∑ q : Fin 5, θ q :=
      Equiv.sum_comp (Equiv.addRight j) θ
    rw [Fin.sum_univ_five] at hcyc
    linarith
  have hnn0 : ∀ q : Fin 5, 0 ≤ zhangTau 0 θ' q := fun q ↦ by
    fin_cases q
    · exact (sin_pos_of_pos_of_lt_pi (hpos' 4)
        (by linarith [hpos' 0, hpos' 1, hpos' 2, hpos' 3])).le
    · exact (sin_pos_of_pos_of_lt_pi (by linarith [hpos' 3, hpos' 4])
        (by linarith [hpos' 0, hpos' 1, hpos' 2])).le
    · exact (sin_pos_of_pos_of_lt_pi (hpos' 3)
        (by linarith [hpos' 0, hpos' 1, hpos' 2, hpos' 4])).le
    · simp [zhangTau]
    · simp [zhangTau]
  exact hnn0 (k - j)

/-- Orthogonality $\langle H(\theta), U(\theta) \rangle = 0$ for all $\theta : \mathrm{Fin}\, 5 \to
\mathbb{R}$. -/
theorem inner_zhangH_zhangU (θ : Fin 5 → ℝ) :
    inner ℝ (zhangH θ) (zhangU θ) = 0 := by
  rw [zhangU_def, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_rankOneSymm_right]
  have hquad0 : ∀ φ : Fin 5 → ℝ, zhangTau 0 φ ⬝ᵥ ((zhangH φ).toMatrix *ᵥ zhangTau 0 φ) = 0 := by
    intro φ
    obtain ⟨hz0, hz1, hz2, -, -⟩ := zhangH_mulVec_zhangTau_zero φ
    simp only [dotProduct, Fin.sum_univ_five]
    rw [hz0, hz1, hz2]
    simp [zhangTau]
  rw [zhangTau_eq_cycVec, quadForm_zhangH_cycVec]
  exact hquad0 (cycTheta θ j)

/-- For every $\theta$ with $\theta_k > 0$ and $\sum_{k=0}^4 \theta_k \le \pi$, the pair
$(H(\theta), U(\theta))$ lies in the copositive complementarity set $\mathbb{C}(\mathcal{COP}(5))$.
-/
theorem zhangH_zhangU_mem_copositiveComplementaritySet {θ : Fin 5 → ℝ}
    (hpos : ∀ k : Fin 5, 0 < θ k) (hsum : ∑ k : Fin 5, θ k ≤ π) :
    (zhangH θ, zhangU θ) ∈ copositiveComplementaritySet (Fin 5) :=
  mem_copositiveComplementaritySet_iff.mpr
    ⟨zhangH_mem_copositiveCone hpos hsum, zhangU_mem_cpCone hpos hsum, inner_zhangH_zhangU θ⟩

end CopositivityAndFactorization

/-! ### 3. Base point $\theta^* = (\pi/5, \dots, \pi/5)$ and curve $\theta(\varepsilon)$ -/

section BasePointAndPerturbation

private lemma zhangThetaStar_pos : ∀ k : Fin 5, 0 < zhangThetaStar k :=
  fun _ ↦ div_pos pi_pos (by norm_num)

private lemma zhangThetaStar_sum : ∑ k : Fin 5, zhangThetaStar k = π := by
  simp [zhangThetaStar]
  ring

private lemma sin_pi_div_five_pos : 0 < sin (π / 5) :=
  sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by norm_num)) (by linarith [pi_pos])

private lemma cos_pi_div_five_pos : 0 < cos (π / 5) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private lemma sin_two_pi_div_five_eq : sin (2 * π / 5) = 2 * sin (π / 5) * cos (π / 5) := by
  have h : (2 * π / 5 : ℝ) = 2 * (π / 5) := by ring
  rw [h, sin_two_mul]

private lemma sin_two_pi_div_five_pos : 0 < sin (2 * π / 5) := by
  rw [sin_two_pi_div_five_eq]
  exact mul_pos (mul_pos zero_lt_two sin_pi_div_five_pos) cos_pi_div_five_pos

private lemma cos_pi_div_five_quad : 4 * cos (π / 5) ^ 2 = 2 * cos (π / 5) + 1 := by
  have hs32 : sin (3 * π / 5) = sin (2 * π / 5) := by
    have h : (3 * π / 5 : ℝ) = π - 2 * π / 5 := by ring
    rw [h, sin_pi_sub]
  have h3 : (3 * π / 5 : ℝ) = 2 * (π / 5) + π / 5 := by ring
  rw [h3, sin_add, sin_two_mul, cos_two_mul, sin_two_pi_div_five_eq] at hs32
  have hs1 := sin_pi_div_five_pos.ne'
  have hpoly : sin (π / 5) * (4 * cos (π / 5) ^ 2 - 2 * cos (π / 5) - 1) = 0 := by
    linear_combination hs32
  have hzero := (mul_eq_zero.mp hpoly).resolve_left hs1
  linarith

private lemma cos_two_pi_div_five_eq : cos (2 * π / 5) = cos (π / 5) - 1 / 2 := by
  have h : (2 * π / 5 : ℝ) = 2 * (π / 5) := by ring
  rw [h, cos_two_mul]
  linarith [cos_pi_div_five_quad]

private lemma l1Norm_zhangTau_thetaStar (j : Fin 5) :
    l1Norm (zhangTau j zhangThetaStar) = 2 * sin (π / 5) + sin (2 * π / 5) := by
  have hs1 : 0 ≤ sin (π / 5) := sin_pi_div_five_pos.le
  have hs2 : 0 ≤ sin (2 * π / 5) := sin_two_pi_div_five_pos.le
  have hsum : π / 5 + π / 5 = 2 * π / 5 := by ring
  fin_cases j <;>
    simp only [l1Norm_def, Fin.sum_univ_five, zhangTau, zhangThetaStar, hsum,
      vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four,
      abs_zero, abs_of_nonneg hs1, abs_of_nonneg hs2] <;>
    ring

private lemma l1Norm_zhangTau_thetaStar_pos (j : Fin 5) :
    0 < l1Norm (zhangTau j zhangThetaStar) := by
  rw [l1Norm_zhangTau_thetaStar]
  linarith [sin_pi_div_five_pos, sin_two_pi_div_five_pos]

private lemma dotProduct_mulVec_rankOneSymm (u x : Fin 5 → ℝ) :
    x ⬝ᵥ ((rankOneSymm u).toMatrix *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  simp only [toMatrix_rankOneSymm, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pure real-algebra decomposition for five nonnegative coordinates orthogonal to the regular
pentagon generators `(c₁ - 1/2, -c₁, 1, -c₁, c₁ - 1/2)` and `(2*c₁, -1, 0, 1, -2*c₁)`. -/
private lemma exists_nonneg_pentagon_combo {s₁ c₁ t₀ t₁ t₂ t₃ t₄ : ℝ}
    (hs₁ : 0 < s₁) (hc₁ : 0 < c₁) (hq : 4 * c₁ ^ 2 = 2 * c₁ + 1)
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (ht₄ : 0 ≤ t₄)
    (ha : (c₁ - 1 / 2) * t₀ - c₁ * t₁ + t₂ - c₁ * t₃ + (c₁ - 1 / 2) * t₄ = 0)
    (hb : 2 * c₁ * t₀ - t₁ + t₃ - 2 * c₁ * t₄ = 0) :
    ∃ d₀ d₁ d₂ d₃ d₄ : ℝ, 0 ≤ d₀ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧ 0 ≤ d₄ ∧
      t₀ = s₁ * d₀ + s₁ * d₃ + 2 * s₁ * c₁ * d₄ ∧
      t₁ = 2 * s₁ * c₁ * d₀ + s₁ * d₁ + s₁ * d₄ ∧
      t₂ = s₁ * d₀ + 2 * s₁ * c₁ * d₁ + s₁ * d₂ ∧
      t₃ = s₁ * d₁ + 2 * s₁ * c₁ * d₂ + s₁ * d₃ ∧
      t₄ = s₁ * d₂ + 2 * s₁ * c₁ * d₃ + s₁ * d₄ := by
  let s₂ : ℝ := 2 * s₁ * c₁
  have hs₂ : 0 < s₂ := by dsimp only [s₂]; positivity
  let lam0 : ℝ := min (t₀ / s₁) (min (t₁ / s₂) (t₂ / s₁))
  have hlam0_nn : 0 ≤ lam0 :=
    le_min (div_nonneg ht₀ hs₁.le) (le_min (div_nonneg ht₁ hs₂.le) (div_nonneg ht₂ hs₁.le))
  let r₀ : ℝ := t₀ - lam0 * s₁
  let r₁ : ℝ := t₁ - lam0 * s₂
  let r₂ : ℝ := t₂ - lam0 * s₁
  have hr₀ : 0 ≤ r₀ := by
    have hle : lam0 ≤ t₀ / s₁ := min_le_left _ _
    have := (le_div_iff₀ hs₁).mp hle; dsimp only [r₀]; linarith
  have hr₁ : 0 ≤ r₁ := by
    have hle : lam0 ≤ t₁ / s₂ := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hs₂).mp hle; dsimp only [r₁]; linarith
  have hr₂ : 0 ≤ r₂ := by
    have hle : lam0 ≤ t₂ / s₁ := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hs₁).mp hle; dsimp only [r₂]; linarith
  have ha_r : (c₁ - 1 / 2) * r₀ - c₁ * r₁ + r₂ - c₁ * t₃ + (c₁ - 1 / 2) * t₄ = 0 := by
    dsimp only [r₀, r₁, r₂, s₂]; linear_combination ha + (1 / 2) * lam0 * s₁ * hq
  have hb_r : 2 * c₁ * r₀ - r₁ + t₃ - 2 * c₁ * t₄ = 0 := by
    dsimp only [r₀, r₁, s₂]; linear_combination hb
  suffices hrem : ∃ e₀ e₁ e₂ e₃ e₄ : ℝ, 0 ≤ e₀ ∧ 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ 0 ≤ e₄ ∧
      r₀ = s₁ * e₀ + s₁ * e₃ + 2 * s₁ * c₁ * e₄ ∧
      r₁ = 2 * s₁ * c₁ * e₀ + s₁ * e₁ + s₁ * e₄ ∧
      r₂ = s₁ * e₀ + 2 * s₁ * c₁ * e₁ + s₁ * e₂ ∧
      t₃ = s₁ * e₁ + 2 * s₁ * c₁ * e₂ + s₁ * e₃ ∧
      t₄ = s₁ * e₂ + 2 * s₁ * c₁ * e₃ + s₁ * e₄ by
    obtain ⟨e₀, e₁, e₂, e₃, e₄, he₀, he₁, he₂, he₃, he₄, h0, h1, h2, h3, h4⟩ := hrem
    refine ⟨lam0 + e₀, e₁, e₂, e₃, e₄, add_nonneg hlam0_nn he₀, he₁, he₂, he₃, he₄, ?_, ?_, ?_,
      h3, h4⟩
    · dsimp only [r₀] at h0; linarith
    · dsimp only [r₁, s₂] at h1; linarith
    · dsimp only [r₂] at h2; linarith
  have hzero012 : r₀ = 0 ∨ r₁ = 0 ∨ r₂ = 0 := by
    rcases le_total (t₀ / s₁) (min (t₁ / s₂) (t₂ / s₁)) with h0 | h12
    · left; dsimp only [r₀, lam0]; rw [min_eq_left h0, div_mul_cancel₀ _ hs₁.ne', sub_self]
    · rcases le_total (t₁ / s₂) (t₂ / s₁) with h1 | h2
      · right; left; dsimp only [r₁, lam0]
        rw [(min_eq_right h12).trans (min_eq_left h1), div_mul_cancel₀ _ hs₂.ne', sub_self]
      · right; right; dsimp only [r₂, lam0]
        rw [(min_eq_right h12).trans (min_eq_right h2), div_mul_cancel₀ _ hs₁.ne', sub_self]
  rcases hzero012 with hr₀0 | hr₁0 | hr₂0
  · let lam1 : ℝ := min (r₁ / s₁) (min (r₂ / s₂) (t₃ / s₁))
    have hlam1_nn : 0 ≤ lam1 :=
      le_min (div_nonneg hr₁ hs₁.le) (le_min (div_nonneg hr₂ hs₂.le) (div_nonneg ht₃ hs₁.le))
    let q₁ : ℝ := r₁ - lam1 * s₁
    let q₂ : ℝ := r₂ - lam1 * s₂
    let q₃ : ℝ := t₃ - lam1 * s₁
    have hq₁ : 0 ≤ q₁ := by
      have hle : lam1 ≤ r₁ / s₁ := min_le_left _ _
      have := (le_div_iff₀ hs₁).mp hle; dsimp only [q₁]; linarith
    have hq₂ : 0 ≤ q₂ := by
      have hle : lam1 ≤ r₂ / s₂ := (min_le_right _ _).trans (min_le_left _ _)
      have := (le_div_iff₀ hs₂).mp hle; dsimp only [q₂]; linarith
    have hq₃ : 0 ≤ q₃ := by
      have hle : lam1 ≤ t₃ / s₁ := (min_le_right _ _).trans (min_le_right _ _)
      have := (le_div_iff₀ hs₁).mp hle; dsimp only [q₃]; linarith
    have ha_q : -c₁ * q₁ + q₂ - c₁ * q₃ + (c₁ - 1 / 2) * t₄ = 0 := by
      dsimp only [q₁, q₂, q₃, s₂]; linear_combination ha_r - (c₁ - 1 / 2) * hr₀0
    have hb_q : -q₁ + q₃ - 2 * c₁ * t₄ = 0 := by
      dsimp only [q₁, q₃]; linear_combination hb_r - 2 * c₁ * hr₀0
    suffices hqrem : ∃ f₀ f₁ f₂ f₃ f₄ : ℝ, 0 ≤ f₀ ∧ 0 ≤ f₁ ∧ 0 ≤ f₂ ∧ 0 ≤ f₃ ∧ 0 ≤ f₄ ∧
        0 = s₁ * f₀ + s₁ * f₃ + 2 * s₁ * c₁ * f₄ ∧
        q₁ = 2 * s₁ * c₁ * f₀ + s₁ * f₁ + s₁ * f₄ ∧
        q₂ = s₁ * f₀ + 2 * s₁ * c₁ * f₁ + s₁ * f₂ ∧
        q₃ = s₁ * f₁ + 2 * s₁ * c₁ * f₂ + s₁ * f₃ ∧
        t₄ = s₁ * f₂ + 2 * s₁ * c₁ * f₃ + s₁ * f₄ by
      obtain ⟨f₀, f₁, f₂, f₃, f₄, hf₀, hf₁, hf₂, hf₃, hf₄, h0, h1, h2, h3, h4⟩ := hqrem
      refine ⟨f₀, lam1 + f₁, f₂, f₃, f₄, hf₀, add_nonneg hlam1_nn hf₁, hf₂, hf₃, hf₄,
        by linarith, ?_, ?_, ?_, h4⟩
      · dsimp only [q₁] at h1; linarith
      · dsimp only [q₂, s₂] at h2; linarith
      · dsimp only [q₃] at h3; linarith
    have hzero123 : q₁ = 0 ∨ q₂ = 0 ∨ q₃ = 0 := by
      rcases le_total (r₁ / s₁) (min (r₂ / s₂) (t₃ / s₁)) with h1 | h23
      · left; dsimp only [q₁, lam1]; rw [min_eq_left h1, div_mul_cancel₀ _ hs₁.ne', sub_self]
      · rcases le_total (r₂ / s₂) (t₃ / s₁) with h2 | h3
        · right; left; dsimp only [q₂, lam1]
          rw [(min_eq_right h23).trans (min_eq_left h2), div_mul_cancel₀ _ hs₂.ne', sub_self]
        · right; right; dsimp only [q₃, lam1]
          rw [(min_eq_right h23).trans (min_eq_right h3), div_mul_cancel₀ _ hs₁.ne', sub_self]
    rcases hzero123 with hq₁0 | hq₂0 | hq₃0
    · have hq₃_eq : q₃ = 2 * c₁ * t₄ := by linarith
      have hq₂_eq : q₂ = t₄ := by
        have h1 : q₂ - t₄ = 0 := by
          linear_combination ha_q + c₁ * hq₁0 + c₁ * hq₃_eq + (1 / 2) * t₄ * hq
        linarith
      refine ⟨0, 0, t₄ / s₁, 0, 0, le_rfl, le_rfl, div_nonneg ht₄ hs₁.le, le_rfl, le_rfl,
        by ring, by linarith, ?_, ?_, ?_⟩
      · simp only [mul_zero, add_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']; exact hq₂_eq
      · have hdiv : s₁ * (t₄ / s₁) = t₄ := mul_div_cancel₀ _ hs₁.ne'
        have h1 : 2 * s₁ * c₁ * (t₄ / s₁) = 2 * c₁ * t₄ := by linear_combination 2 * c₁ * hdiv
        linarith
      · simp only [mul_zero, add_zero, mul_div_cancel₀ _ hs₁.ne']
    · have hq₃_eq : q₃ = 2 * c₁ * t₄ + q₁ := by linarith
      have hsum_pos : 4 * c₁ * q₁ + 2 * t₄ = 0 := by
        linear_combination -2 * ha_q + 2 * hq₂0 - 2 * c₁ * hq₃_eq - t₄ * hq
      have ht₄0 : t₄ = 0 := by nlinarith
      have hq₁0' : q₁ = 0 := by nlinarith
      have hq₃0' : q₃ = 0 := by rw [ht₄0, hq₁0'] at hq₃_eq; linarith
      exact ⟨0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        by ring, by linarith, by linarith, by linarith, by linarith⟩
    · have h2ct4_nn : 0 ≤ (2 * c₁) * t₄ := mul_nonneg (by positivity) ht₄
      have hq₁0' : q₁ = 0 := by linarith
      have ht₄0 : t₄ = 0 :=
        (mul_eq_zero.mp (by linarith : (2 * c₁) * t₄ = 0)).resolve_left (by positivity)
      have hq₂0' : q₂ = 0 := by rw [ht₄0, hq₁0', hq₃0] at ha_q; linarith
      exact ⟨0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        by ring, by linarith, by linarith, by linarith, by linarith⟩
  · have ht₃_eq : t₃ = 2 * c₁ * t₄ - 2 * c₁ * r₀ := by linear_combination hb_r + hr₁0
    have ht₄_eq : t₄ = r₂ + 2 * c₁ * r₀ := by
      have h1 : r₂ + 2 * c₁ * r₀ - t₄ = 0 := by
        linear_combination ha_r + c₁ * hr₁0 + c₁ * ht₃_eq + (1 / 2) * (t₄ - r₀) * hq
      linarith
    have ht₃_eq' : t₃ = 2 * c₁ * r₂ + r₀ := by
      have h1 : t₃ - (2 * c₁ * r₂ + r₀) = 0 := by
        linear_combination ht₃_eq + 2 * c₁ * ht₄_eq + r₀ * hq
      linarith
    refine ⟨0, 0, r₂ / s₁, r₀ / s₁, 0, le_rfl, le_rfl,
      div_nonneg hr₂ hs₁.le, div_nonneg hr₀ hs₁.le, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mul_zero, zero_add, add_zero, mul_div_cancel₀ _ hs₁.ne']
    · linarith
    · simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']
    · have hdiv : s₁ * (r₂ / s₁) = r₂ := mul_div_cancel₀ _ hs₁.ne'
      have h1 : 2 * s₁ * c₁ * (r₂ / s₁) = 2 * c₁ * r₂ := by linear_combination 2 * c₁ * hdiv
      simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']; linarith
    · have hdiv : s₁ * (r₀ / s₁) = r₀ := mul_div_cancel₀ _ hs₁.ne'
      have h1 : 2 * s₁ * c₁ * (r₀ / s₁) = 2 * c₁ * r₀ := by linear_combination 2 * c₁ * hdiv
      simp only [mul_zero, add_zero, mul_div_cancel₀ _ hs₁.ne']; linarith
  · have hr₁_eq : r₁ = 2 * c₁ * r₀ + t₃ - 2 * c₁ * t₄ := by linarith
    have hr₀_eq : r₀ = t₃ + 2 * c₁ * r₁ := by
      have h1 : 2 * c₁ * r₁ - r₀ + t₃ = 0 := by
        dsimp only [r₀, r₁, s₂]
        linear_combination -2 * c₁ * ha_r - (c₁ - 1 / 2) * hb_r + 2 * c₁ * hr₂0 +
          (t₀ - lam0 * s₁ - (1 / 2) * (t₁ - lam0 * (2 * s₁ * c₁)) - (1 / 2) * t₃) * hq
      linarith
    have ht₄_eq : t₄ = 2 * c₁ * t₃ + r₁ := by
      have h1 : t₄ - (2 * c₁ * t₃ + r₁) = 0 := by
        linear_combination -(2 * ha_r + hb_r) + (4 * c₁ - 1) * hr₀_eq + 2 * hr₂0 + 2 * r₁ * hq
      linarith
    refine ⟨0, 0, 0, t₃ / s₁, r₁ / s₁, le_rfl, le_rfl, le_rfl,
      div_nonneg ht₃ hs₁.le, div_nonneg hr₁ hs₁.le, ?_, ?_, ?_, ?_, ?_⟩
    · have hdiv : s₁ * (r₁ / s₁) = r₁ := mul_div_cancel₀ _ hs₁.ne'
      have h1 : 2 * s₁ * c₁ * (r₁ / s₁) = 2 * c₁ * r₁ := by linear_combination 2 * c₁ * hdiv
      simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']; linarith
    · simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']
    · linarith
    · simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']
    · have hdiv : s₁ * (t₃ / s₁) = t₃ := mul_div_cancel₀ _ hs₁.ne'
      have h1 : 2 * s₁ * c₁ * (t₃ / s₁) = 2 * c₁ * t₃ := by linear_combination 2 * c₁ * hdiv
      simp only [mul_zero, zero_add, mul_div_cancel₀ _ hs₁.ne']; linarith

/-- Decomposition of any nonnegative vector in $\ker(H(\theta^*))$ as a nonnegative linear
combination of $\tau(0, \theta^*), \dots, \tau(4, \theta^*)$. -/
private lemma exists_nonneg_combo_zhangTau_of_orthog {t : Fin 5 → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    (ha : zhangVecA zhangThetaStar ⬝ᵥ t = 0) (hb : zhangVecB zhangThetaStar ⬝ᵥ t = 0) :
    ∃ c : Fin 5 → ℝ, (∀ j, 0 ≤ c j) ∧ t = ∑ j : Fin 5, c j • zhangTau j zhangThetaStar := by
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  have hs₁ : 0 < sin (π / 5) := sin_pi_div_five_pos
  have hc₁ : 0 < cos (π / 5) := cos_pi_div_five_pos
  have hq : 4 * cos (π / 5) ^ 2 = 2 * cos (π / 5) + 1 := cos_pi_div_five_quad
  have hc2 : cos (2 * π / 5) = cos (π / 5) - 1 / 2 := cos_two_pi_div_five_eq
  have hs2 : sin (2 * π / 5) = 2 * sin (π / 5) * cos (π / 5) := sin_two_pi_div_five_eq
  have ha' : (cos (π / 5) - 1 / 2) * t 0 - cos (π / 5) * t 1 + t 2 -
      cos (π / 5) * t 3 + (cos (π / 5) - 1 / 2) * t 4 = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, zhangVecA, zhangThetaStar, hsum_ang, hc2,
      vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] at ha
    linarith
  have hb' : sin (π / 5) * (2 * cos (π / 5) * t 0 - t 1 + t 3 - 2 * cos (π / 5) * t 4) = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, zhangVecB, zhangThetaStar, hsum_ang, hs2,
      vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] at hb
    linarith
  have hb'' : 2 * cos (π / 5) * t 0 - t 1 + t 3 - 2 * cos (π / 5) * t 4 = 0 :=
    (mul_eq_zero.mp hb').resolve_left hs₁.ne'
  obtain ⟨d₀, d₁, d₂, d₃, d₄, hd₀, hd₁, hd₂, hd₃, hd₄, h0, h1, h2, h3, h4⟩ :=
    exists_nonneg_pentagon_combo hs₁ hc₁ hq
      (ht_nn 0) (ht_nn 1) (ht_nn 2) (ht_nn 3) (ht_nn 4) ha' hb''
  refine ⟨vec5 d₀ d₁ d₂ d₃ d₄, fun j ↦ by fin_cases j <;> simp [hd₀, hd₁, hd₂, hd₃, hd₄], ?_⟩
  ext k
  fin_cases k <;> dsimp <;>
    simp only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zhangTau,
      zhangThetaStar, hsum_ang, hs2, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four] <;>
    linarith

private lemma zhangVecAB_orthog_of_quad_eq_zero {x : Fin 5 → ℝ}
    (hx : x ⬝ᵥ ((zhangH zhangThetaStar).toMatrix *ᵥ x) = 0) :
    zhangVecA zhangThetaStar ⬝ᵥ x = 0 ∧ zhangVecB zhangThetaStar ⬝ᵥ x = 0 := by
  rw [zhangH_eq_rankOneSymm_add zhangThetaStar_sum, map_add, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mulVec_rankOneSymm, dotProduct_mulVec_rankOneSymm] at hx
  have ha := sq_nonneg (zhangVecA zhangThetaStar ⬝ᵥ x)
  have hb := sq_nonneg (zhangVecB zhangThetaStar ⬝ᵥ x)
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩

/-- Characterization of the normalized zero set $T_a(H(\theta^*)) = \mathrm{conv}\{\hat{\tau}(0),
\dots, \hat{\tau}(4)\}$. -/
theorem normZeroSet_zhangH_thetaStar :
    normZeroSet (zhangH zhangThetaStar) =
      convexHull ℝ ((fun j : ↥(Finset.univ : Finset (Fin 5)) ↦ zhangNormTau j.1) '' Set.univ) := by
  have hfac := zhangH_eq_rankOneSymm_add zhangThetaStar_sum
  have hs1 := sin_pi_div_five_pos.le
  have hs2 := sin_two_pi_div_five_pos.le
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  have htau_nn : ∀ (j k : Fin 5), 0 ≤ zhangTau j zhangThetaStar k := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [zhangTau, zhangThetaStar, hsum_ang, hs1, hs2]
  have htau_mem : ∀ j : Fin 5, zhangNormTau j ∈ normZeroSet (zhangH zhangThetaStar) := by
    intro j
    have hl_pos := l1Norm_zhangTau_thetaStar_pos j
    refine ⟨⟨fun k ↦ mul_nonneg (inv_nonneg.mpr hl_pos.le) (htau_nn j k), ?_⟩, ?_⟩
    · simp only [zhangNormTau, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have hsum_eq : ∑ k : Fin 5, zhangTau j zhangThetaStar k =
          l1Norm (zhangTau j zhangThetaStar) := by
        rw [l1Norm_def]; exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (htau_nn j k)).symm
      rw [hsum_eq, inv_mul_cancel₀ hl_pos.ne']
    · have hinner := inner_zhangH_zhangU zhangThetaStar
      rw [zhangU_def, inner_sum] at hinner
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        rw [inner_rankOneSymm_right]
        exact zhangH_mem_copositiveCone zhangThetaStar_pos zhangThetaStar_sum.le _
          (htau_nn i)).mp hinner j (Finset.mem_univ j)
      rw [inner_rankOneSymm_right] at hj0
      simp only [zhangNormTau, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hj0, mul_zero]
  ext t
  rw [mem_normZeroSet_iff, mem_piStdSimplex_iff_nonneg_sum]
  refine ⟨fun ⟨⟨ht_nn, ht_sum⟩, hquad⟩ ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨ha0, hb0⟩ := zhangVecAB_orthog_of_quad_eq_zero hquad
    obtain ⟨c, hc_nn, hc_eq⟩ := exists_nonneg_combo_zhangTau_of_orthog ht_nn ha0 hb0
    rw [← Finset.coe_univ, mem_convexHull_image_finset_iff]
    let w : ↥(Finset.univ : Finset (Fin 5)) → ℝ :=
      fun j ↦ c j.1 * l1Norm (zhangTau j.1 zhangThetaStar)
    have hw_eq_t : ∑ j : ↥(Finset.univ : Finset (Fin 5)), w j • zhangNormTau j.1 = t := by
      rw [Finset.sum_coe_sort Finset.univ (fun j : Fin 5 ↦
        (c j * l1Norm (zhangTau j zhangThetaStar)) • zhangNormTau j), hc_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [zhangNormTau, smul_smul, mul_assoc,
        mul_inv_cancel₀ (l1Norm_zhangTau_thetaStar_pos j).ne', mul_one]
    refine ⟨w, fun j _ ↦ mul_nonneg (hc_nn j.1) (l1Norm_zhangTau_thetaStar_pos j.1).le, ?_, hw_eq_t⟩
    have hsum_w : ∑ j : ↥(Finset.univ : Finset (Fin 5)), w j = ∑ k : Fin 5, t k := by
      have ht_sum_k : ∑ k : Fin 5, t k =
          ∑ j : ↥(Finset.univ : Finset (Fin 5)), w j * ∑ k : Fin 5, zhangNormTau j.1 k := by
        conv_lhs => rw [← hw_eq_t]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [ht_sum_k]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(htau_mem j.1).1.2, mul_one]
    rw [hsum_w, ht_sum]
  · have hsub : ((fun j : ↥(Finset.univ : Finset (Fin 5)) ↦ zhangNormTau j.1) '' Set.univ) ⊆
        normZeroSet (zhangH zhangThetaStar) := by
      rintro _ ⟨j, -, rfl⟩; exact htau_mem j.1
    have hconv : Convex ℝ (normZeroSet (zhangH zhangThetaStar)) := by
      rintro x hx y hy a b ha hb hab
      obtain ⟨hax, hbx⟩ := zhangVecAB_orthog_of_quad_eq_zero hx.2
      obtain ⟨hay, hby⟩ := zhangVecAB_orthog_of_quad_eq_zero hy.2
      refine ⟨Optimization.convex_piStdSimplex hx.1 hy.1 ha hb hab, ?_⟩
      rw [hfac, map_add, Matrix.add_mulVec, dotProduct_add,
        dotProduct_mulVec_rankOneSymm, dotProduct_mulVec_rankOneSymm,
        dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, hax, hay, hbx, hby]
      simp
    have hmem := convexHull_min hsub hconv ht
    exact ⟨hmem.1, hmem.2⟩

/-- Vertex indexing property for `zhangNormTau` on `zhangH zhangThetaStar`. -/
theorem isZeroVertexIndexing_zhangH_thetaStar :
    IsZeroVertexIndexing (zhangH zhangThetaStar) Finset.univ zhangNormTau := by
  have hs1_pos : 0 < sin (π / 5) := sin_pi_div_five_pos
  have hs2_pos : 0 < sin (2 * π / 5) := sin_two_pi_div_five_pos
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  have hnorm_nn : ∀ (i k : Fin 5), 0 ≤ zhangNormTau i k := fun i k ↦
    mul_nonneg (inv_nonneg.mpr (l1Norm_zhangTau_thetaStar_pos i).le) (by
      fin_cases i <;> fin_cases k <;>
        simp [zhangTau, zhangThetaStar, hsum_ang, hs1_pos.le, hs2_pos.le])
  have htau_zero_pair : ∀ j : Fin 5,
      zhangNormTau j (j + 3) = 0 ∧ zhangNormTau j (j + 4) = 0 := fun j ↦ by
    fin_cases j <;> simp [zhangNormTau, zhangTau, zhangThetaStar]
  have htau_pos_other : ∀ j i : Fin 5, i ≠ j →
      0 < zhangNormTau i (j + 3) + zhangNormTau i (j + 4) := by
    intro j i hij
    rw [zhangNormTau, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, ← mul_add]
    refine mul_pos (inv_pos.mpr (l1Norm_zhangTau_thetaStar_pos i)) ?_
    fin_cases j <;> fin_cases i <;>
      first
        | exact absurd rfl hij
        | (simp only [zhangTau, zhangThetaStar, vec5]
           dsimp only [Matrix.vecCons]
           norm_num
           try rw [hsum_ang]
           positivity)
  refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
  · by_contra hne
    have h0 := (htau_zero_pair i).1
    have hpos := htau_pos_other i j (Ne.symm hne)
    have h1 := congrFun hij (i + 3)
    have h2 := congrFun hij (i + 4)
    linarith [hnorm_nn j (i + 3), hnorm_nn j (i + 4), (htau_zero_pair i).2]
  · rw [zeroVertexSet_def, normZeroSet_zhangH_thetaStar, (convex_convexHull ℝ _).convexHull_eq]
    let V : Set (Fin 5 → ℝ) :=
      (fun j : ↥(Finset.univ : Finset (Fin 5)) ↦ zhangNormTau j.1) '' Set.univ
    have himgV : zhangNormTau '' ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) = V := by
      ext v; simp [V]
    rw [himgV]
    change V = extremePoints ℝ (convexHull ℝ V)
    refine Subset.antisymm ?_ extremePoints_convexHull_subset
    rintro _ ⟨j, -, rfl⟩
    refine ⟨subset_convexHull ℝ V ⟨j, Set.mem_univ j, rfl⟩, fun x hx y hy hz ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
    dsimp only [V] at hx hy
    rw [← Finset.coe_univ, mem_convexHull_image_finset_iff] at hx hy
    obtain ⟨α, hα_nn, hα_sum, rfl⟩ := hx
    obtain ⟨β, hβ_nn, hβ_sum, rfl⟩ := hy
    have hcomb3 := congrFun hcomb (j.1 + 3)
    have hcomb4 := congrFun hcomb (j.1 + 4)
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      (htau_zero_pair j.1).1, (htau_zero_pair j.1).2] at hcomb3 hcomb4
    have hα_other0 : ∀ i : ↥(Finset.univ : Finset (Fin 5)), i ≠ j → α i = 0 := by
      intro i hij
      have hpos_sum := htau_pos_other j.1 i.1 fun h ↦ hij (Subtype.ext h)
      have hsum3_nn : 0 ≤ ∑ q : ↥(Finset.univ : Finset (Fin 5)), α q * zhangNormTau q.1 (j.1 + 3) :=
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (hα_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)
      have hsum4_nn : 0 ≤ ∑ q : ↥(Finset.univ : Finset (Fin 5)), α q * zhangNormTau q.1 (j.1 + 4) :=
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (hα_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)
      have hsum3_0 : ∑ q, α q * zhangNormTau q.1 (j.1 + 3) = 0 := by
        have hβ3_nn : 0 ≤ ∑ q, β q * zhangNormTau q.1 (j.1 + 3) :=
          Finset.sum_nonneg fun q _ ↦ mul_nonneg (hβ_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)
        nlinarith
      have hsum4_0 : ∑ q, α q * zhangNormTau q.1 (j.1 + 4) = 0 := by
        have hβ4_nn : 0 ≤ ∑ q, β q * zhangNormTau q.1 (j.1 + 4) :=
          Finset.sum_nonneg fun q _ ↦ mul_nonneg (hβ_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)
        nlinarith
      have hi3 : α i * zhangNormTau i.1 (j.1 + 3) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          mul_nonneg (hα_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)).mp
          hsum3_0 i (Finset.mem_univ i)
      have hi4 : α i * zhangNormTau i.1 (j.1 + 4) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          mul_nonneg (hα_nn q (Finset.mem_univ q)) (hnorm_nn q.1 _)).mp
          hsum4_0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp (by linarith :
        α i * (zhangNormTau i.1 (j.1 + 3) + zhangNormTau i.1 (j.1 + 4)) = 0)).resolve_right
        hpos_sum.ne'
    have hαj1 : α j = 1 := by
      rw [← hα_sum]
      exact (Finset.sum_eq_single j (fun i _ hij ↦ hα_other0 i hij)
        (fun h ↦ absurd (Finset.mem_univ j) h)).symm
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hα_other0 i hij, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ j) h), hαj1, one_smul]

/-- Maximal compatibility cover ($S = \{0\}$, $J(0) = \mathrm{Fin}\, 5$), active support
$P_*(0) = \mathrm{Fin}\, 5$, and exact zero-annihilator condition (Assumption jjj) at $\theta^*$. -/
theorem cover_and_exactZeroAnnihilator_zhangH_thetaStar :
    IsMaximalZeroCover (zhangH zhangThetaStar) Finset.univ zhangNormTau Finset.univ zhangPart ∧
    IsFaceSpanIndependent zhangNormTau Finset.univ zhangPart ∧
    activeSupport zhangNormTau zhangPart 0 = Finset.univ ∧
    IsExactZeroAnnihilator (zhangH zhangThetaStar) zhangNormTau Finset.univ zhangPart := by
  have hX0 := zhangH_mem_copositiveCone zhangThetaStar_pos zhangThetaStar_sum.le
  have hJ := isZeroVertexIndexing_zhangH_thetaStar
  have hmul0 : ∀ j : Fin 5, (zhangH zhangThetaStar).toMatrix *ᵥ zhangNormTau j = 0 := by
    intro j; ext k
    simp only [zhangNormTau, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h0 : ((zhangH zhangThetaStar).toMatrix *ᵥ zhangTau j zhangThetaStar) k = 0 := by
      rw [zhangH_mulVec_zhangTau_apply]
      have hcyc : cycTheta zhangThetaStar j = zhangThetaStar := by ext q; rfl
      rw [hcyc]
      obtain ⟨hz0, hz1, hz2, hz3, hz4⟩ := zhangH_mulVec_zhangTau_zero zhangThetaStar
      have h34 : cos (π / 5 + π / 5) + cos (π / 5 + π / 5 + π / 5) = 0 := by
        have h : (π / 5 : ℝ) + π / 5 + π / 5 = π - (π / 5 + π / 5) := by ring
        rw [h, cos_pi_sub, add_neg_cancel]
      generalize hq : k - j = q
      fin_cases q <;> dsimp
      · exact hz0
      · exact hz1
      · exact hz2
      · rw [hz3]; simp only [zhangThetaStar_apply, h34, mul_zero]
      · rw [hz4]; simp only [zhangThetaStar_apply, h34, mul_zero]
    rw [h0, mul_zero]
  have hmax : IsMaximalZeroCover (zhangH zhangThetaStar) Finset.univ zhangNormTau
      Finset.univ zhangPart := by
    rw [isMaximalZeroCover_iff_maximalCliques hX0
      (fun j _ ↦ hJ.mem_normZeroSet (Finset.mem_univ j)) Finset.univ_nonempty]
    have hcl : IsMaximalZeroClique (zhangH zhangThetaStar) Finset.univ zhangNormTau
        (zhangPart 0) := by
      refine ⟨⟨Finset.subset_univ _, Finset.univ_nonempty, fun i _ j _ ↦ ?_⟩,
        fun C' _ hsub ↦ Finset.Subset.antisymm hsub (Finset.subset_univ C')⟩
      rw [zeroCompatible_iff]; intro k _; rw [hmul0 i, Pi.zero_apply]
    refine ⟨fun s _ s' _ _ ↦ Subsingleton.elim s s', fun s _ ↦ ?_, fun C hC ↦ ?_⟩
    · rw [Subsingleton.elim s 0]; exact hcl
    · exact ⟨0, Finset.mem_univ 0, (hC.2 (zhangPart 0) hcl.1 (Finset.subset_univ C)).symm⟩
  have hact : activeSupport zhangNormTau zhangPart 0 = Finset.univ := by
    ext k; rw [mem_activeSupport_iff]
    refine ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ ⟨k, Finset.mem_univ k, ?_⟩⟩
    rw [mem_vecSupp_iff]
    have hl := (inv_pos.mpr (l1Norm_zhangTau_thetaStar_pos k)).ne'
    have hs1 := sin_pi_div_five_pos.ne'
    intro h0
    have htau0 : zhangTau k zhangThetaStar k = 0 :=
      (mul_eq_zero.mp
        (by simpa only [zhangNormTau, Pi.smul_apply, smul_eq_mul] using h0)).resolve_left hl
    fin_cases k <;> (change sin (π / 5) = 0 at htau0; exact hs1 htau0)
  have hjjj :
      IsExactZeroAnnihilator (zhangH zhangThetaStar) zhangNormTau Finset.univ zhangPart := by
    intro s _ j _
    rw [Subsingleton.elim s 0, hact]; ext k
    rw [mem_zeroAnnihilator_iff, hmul0 j, Pi.zero_apply]; simp
  refine ⟨hmax, ?_, hact, hjjj⟩
  rw [isFaceSpanIndependent_def]
  intro i
  have hbot : (⨆ j : ↥(Finset.univ : Finset (Fin 1)), ⨆ (_ : j ≠ i),
      Submodule.span ℝ (rankOneSymm '' normZeroFace zhangNormTau zhangPart j.1)) = ⊥ :=
    iSup_eq_bot.mpr fun j ↦ iSup_eq_bot.mpr fun hij ↦ absurd (Subsingleton.elim j i) hij
  rw [hbot]
  exact disjoint_bot_right

private lemma zhangPhi_pair_form_nonneg {s₁ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hq : 4 * c₁ ^ 2 = 2 * c₁ + 1) (i k : Fin 5) :
    let u : Fin 5 → Fin 5 → ℝ := fun q ↦ match q with
      | 0 => vec5 s₁ (2 * s₁ * c₁) s₁ 0 0
      | 1 => vec5 0 s₁ (2 * s₁ * c₁) s₁ 0
      | 2 => vec5 0 0 s₁ (2 * s₁ * c₁) s₁
      | 3 => vec5 s₁ 0 0 s₁ (2 * s₁ * c₁)
      | 4 => vec5 (2 * s₁ * c₁) s₁ 0 0 s₁
    0 ≤ (2 * c₁ * (u i 0 * u k 3 + u i 1 * u k 4) - u i 0 * u k 4) +
        (2 * c₁ * (u k 0 * u i 3 + u k 1 * u i 4) - u k 0 * u i 4) := by
  intro u
  have hc2 : c₁ ^ 2 = (2 * c₁ + 1) / 4 := by linarith
  have hc3 : c₁ ^ 3 = (4 * c₁ + 1) / 8 := by linear_combination ((2 * c₁ + 1) / 8) * hq
  fin_cases i <;> fin_cases k <;> dsimp only [u] <;>
    simp only [vec5_zero, vec5_one, vec5_three, vec5_four] <;> ring_nf <;>
    (try (simp only [hc2, hc3]; ring_nf)) <;> positivity

/-- Failure of Assumption j): `zhangU zhangThetaStar` is NOT dual strictly complementary to
`zhangH zhangThetaStar`. -/
theorem not_isDualStrictlyComplementary_zhangH_zhangU :
    ¬ IsDualStrictlyComplementary (zhangH zhangThetaStar) (zhangU zhangThetaStar) := by
  intro hdual
  have hX0 := zhangH_mem_copositiveCone zhangThetaStar_pos zhangThetaStar_sum.le
  have hne : (normZeroSet (zhangH zhangThetaStar)).Nonempty :=
    ⟨zhangNormTau 0, isZeroVertexIndexing_zhangH_thetaStar.mem_normZeroSet (Finset.mem_univ 0)⟩
  obtain ⟨hmax, -, -, -⟩ := cover_and_exactZeroAnnihilator_zhangH_thetaStar
  rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs hX0 hne
    isZeroVertexIndexing_zhangH_thetaStar hmax] at hdual
  obtain ⟨U_part, -, hsum, hpos⟩ := hdual
  obtain ⟨c, m, t, hc_pos, ht_cone, hU0⟩ := hpos 0 (Finset.mem_univ 0)
  have hU_eq : zhangU zhangThetaStar =
      ∑ p ∈ upperPairs (zhangPart 0),
        c p • rankOneSymm (zhangNormTau p.1 + zhangNormTau p.2) +
      ∑ i : Fin m, rankOneSymm (t i) :=
    (hsum.trans (Fin.sum_univ_one U_part)).trans hU0
  set s₁ : ℝ := sin (π / 5)
  set c₁ : ℝ := cos (π / 5)
  have hs₁ : 0 < s₁ := sin_pi_div_five_pos
  have hc₁ : 0 < c₁ := cos_pi_div_five_pos
  have hq : 4 * c₁ ^ 2 = 2 * c₁ + 1 := cos_pi_div_five_quad
  have hs2 : sin (2 * π / 5) = 2 * s₁ * c₁ := sin_two_pi_div_five_eq
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  let Φ : Matrix.SymmFrobenius (Fin 5) →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ 2 * c₁ * (M.toMatrix 0 3 + M.toMatrix 1 4) - M.toMatrix 0 4
      map_add' := fun A B ↦ by simp only [map_add, Matrix.add_apply]; ring
      map_smul' := fun r A ↦ by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hΦ_tau_zero : ∀ j : Fin 5, Φ (rankOneSymm (zhangTau j zhangThetaStar)) = 0 := fun j ↦ by
    fin_cases j <;>
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, toMatrix_rankOneSymm_apply, zhangTau,
        zhangThetaStar, hsum_ang, hs2, vec5_zero, vec5_one, vec5_three, vec5_four] <;>
      ring
  have hΦ_U : Φ (zhangU zhangThetaStar) = 0 := by
    rw [zhangU_def, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ hΦ_tau_zero j
  let L : ℝ := 2 * s₁ + sin (2 * π / 5)
  have hL_eq : ∀ j : Fin 5, l1Norm (zhangTau j zhangThetaStar) = L :=
    fun j ↦ l1Norm_zhangTau_thetaStar j
  have hL_pos : 0 < L := by
    dsimp only [L]; linarith [sin_pi_div_five_pos, sin_two_pi_div_five_pos]
  have hΦ_norm_eq : ∀ i k : Fin 5,
      Φ (rankOneSymm (zhangNormTau i + zhangNormTau k)) =
        (L⁻¹) ^ 2 * Φ (rankOneSymm (zhangTau i zhangThetaStar + zhangTau k zhangThetaStar)) := by
    intro i k
    have hsm : rankOneSymm (zhangNormTau i + zhangNormTau k) =
        ((L⁻¹) ^ 2) • rankOneSymm (zhangTau i zhangThetaStar + zhangTau k zhangThetaStar) := by
      ext r col
      simp only [map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply, zhangNormTau,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL_eq]
      ring
    rw [hsm, map_smul, smul_eq_mul]
  have hΦ_pair_formula : ∀ i k : Fin 5,
      Φ (rankOneSymm (zhangTau i zhangThetaStar + zhangTau k zhangThetaStar)) =
        (2 * c₁ * (zhangTau i zhangThetaStar 0 * zhangTau k zhangThetaStar 3 +
          zhangTau i zhangThetaStar 1 * zhangTau k zhangThetaStar 4) -
          zhangTau i zhangThetaStar 0 * zhangTau k zhangThetaStar 4) +
        (2 * c₁ * (zhangTau k zhangThetaStar 0 * zhangTau i zhangThetaStar 3 +
          zhangTau k zhangThetaStar 1 * zhangTau i zhangThetaStar 4) -
          zhangTau k zhangThetaStar 0 * zhangTau i zhangThetaStar 4) := by
    intro i k
    have hi := hΦ_tau_zero i
    have hk := hΦ_tau_zero k
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, toMatrix_rankOneSymm_apply, Pi.add_apply]
      at hi hk ⊢
    linear_combination hi + hk
  have hsin_eq : sin (π / 5) = s₁ := rfl
  have hΦ_tau_pair_nn : ∀ i k : Fin 5,
      0 ≤ Φ (rankOneSymm (zhangTau i zhangThetaStar + zhangTau k zhangThetaStar)) := by
    intro i k
    rw [hΦ_pair_formula]
    have htau_eq : ∀ q : Fin 5, zhangTau q zhangThetaStar = match q with
        | 0 => vec5 s₁ (2 * s₁ * c₁) s₁ 0 0
        | 1 => vec5 0 s₁ (2 * s₁ * c₁) s₁ 0
        | 2 => vec5 0 0 s₁ (2 * s₁ * c₁) s₁
        | 3 => vec5 s₁ 0 0 s₁ (2 * s₁ * c₁)
        | 4 => vec5 (2 * s₁ * c₁) s₁ 0 0 s₁ := fun q ↦ by
      fin_cases q <;> simp only [zhangTau, zhangThetaStar, hsum_ang, hs2, hsin_eq]
    simpa only [htau_eq] using zhangPhi_pair_form_nonneg hc₁.le hq i k
  have hΦ_tau_01_pos :
      0 < Φ (rankOneSymm (zhangTau 0 zhangThetaStar + zhangTau 1 zhangThetaStar)) := by
    rw [hΦ_pair_formula]
    simp only [zhangTau, zhangThetaStar, hsum_ang, hs2, hsin_eq,
      vec5_zero, vec5_one, vec5_three, vec5_four]
    nlinarith [mul_pos hc₁ (mul_pos hs₁ hs₁)]
  have hΦ_norm_nn : ∀ i k : Fin 5,
      0 ≤ Φ (rankOneSymm (zhangNormTau i + zhangNormTau k)) := fun i k ↦ by
    rw [hΦ_norm_eq]; exact mul_nonneg (sq_nonneg _) (hΦ_tau_pair_nn i k)
  have hΦ_norm_01_pos : 0 < Φ (rankOneSymm (zhangNormTau 0 + zhangNormTau 1)) := by
    rw [hΦ_norm_eq]; exact mul_pos (sq_pos_of_pos (inv_pos.mpr hL_pos)) hΦ_tau_01_pos
  have hΦ_norm_self : ∀ j : Fin 5, Φ (rankOneSymm (zhangNormTau j)) = 0 := fun j ↦ by
    have hsm : rankOneSymm (zhangNormTau j) =
        ((L⁻¹) ^ 2) • rankOneSymm (zhangTau j zhangThetaStar) := by
      ext r col
      simp only [map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply, zhangNormTau,
        Pi.smul_apply, smul_eq_mul, hL_eq]
      ring
    rw [hsm, map_smul, smul_eq_mul, hΦ_tau_zero, mul_zero]
  let P_cone : PointedCone ℝ (Fin 5 → ℝ) :=
    PointedCone.ofConeComb
      { v : Fin 5 → ℝ | ∃ β : Fin 5 → ℝ, (∀ j, 0 ≤ β j) ∧
          v = ∑ j : Fin 5, β j • zhangNormTau j }
      ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩
      (by
        rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a ha b hb
        refine ⟨fun j ↦ a * α j + b * β j,
          fun j ↦ add_nonneg (mul_nonneg ha (hα j)) (mul_nonneg hb (hβ j)), ?_⟩
        simp only [add_smul, mul_smul, Finset.smul_sum, Finset.sum_add_distrib])
  have hcone_le : PointedCone.hull ℝ (normZeroFace zhangNormTau zhangPart 0) ≤ P_cone := by
    refine Submodule.span_le.mpr fun u hu ↦ ?_
    rw [normZeroFace_def, mem_convexHull_image_finset_iff] at hu
    obtain ⟨α, hα_nn, -, rfl⟩ := hu
    exact ⟨α, fun j ↦ hα_nn j (Finset.mem_univ j), rfl⟩
  have hΦ_ti_nn : ∀ i : Fin m, 0 ≤ Φ (rankOneSymm (t i)) := by
    intro i
    obtain ⟨β, hβ_nn, hβ_eq⟩ := hcone_le (ht_cone i)
    have h2 : 2 * Φ (rankOneSymm (t i)) =
        ∑ j : Fin 5, ∑ k : Fin 5,
          β j * β k * Φ (rankOneSymm (zhangNormTau j + zhangNormTau k)) := by
      have hid : ∀ j k : Fin 5,
          Φ (rankOneSymm (zhangNormTau j + zhangNormTau k)) =
            (2 * c₁ * (zhangNormTau j 0 * zhangNormTau k 3 + zhangNormTau j 1 * zhangNormTau k 4) -
              zhangNormTau j 0 * zhangNormTau k 4) +
            (2 * c₁ * (zhangNormTau k 0 * zhangNormTau j 3 + zhangNormTau k 1 * zhangNormTau j 4) -
              zhangNormTau k 0 * zhangNormTau j 4) := by
        intro j k
        have hj := hΦ_norm_self j
        have hk := hΦ_norm_self k
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, toMatrix_rankOneSymm_apply, Pi.add_apply]
          at hj hk ⊢
        linear_combination hj + hk
      have hsum_add :
          (∑ j : Fin 5, ∑ k : Fin 5,
            β j * β k * Φ (rankOneSymm (zhangNormTau j + zhangNormTau k))) =
          (∑ j : Fin 5, ∑ k : Fin 5, β j * β k *
            (2 * c₁ * (zhangNormTau j 0 * zhangNormTau k 3 +
              zhangNormTau j 1 * zhangNormTau k 4) - zhangNormTau j 0 * zhangNormTau k 4)) +
          (∑ j : Fin 5, ∑ k : Fin 5, β j * β k *
            (2 * c₁ * (zhangNormTau k 0 * zhangNormTau j 3 +
              zhangNormTau k 1 * zhangNormTau j 4) - zhangNormTau k 0 * zhangNormTau j 4)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hid j k]; ring
      have hswap : (∑ j : Fin 5, ∑ k : Fin 5, β j * β k *
          (2 * c₁ * (zhangNormTau k 0 * zhangNormTau j 3 + zhangNormTau k 1 * zhangNormTau j 4) -
            zhangNormTau k 0 * zhangNormTau j 4)) =
          ∑ j : Fin 5, ∑ k : Fin 5, β j * β k *
          (2 * c₁ * (zhangNormTau j 0 * zhangNormTau k 3 + zhangNormTau j 1 * zhangNormTau k 4) -
            zhangNormTau j 0 * zhangNormTau k 4) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_add, hswap, ← two_mul]
      congr 1
      have hmul_sum : ∀ f g : Fin 5 → ℝ, (∑ j, β j * f j) * (∑ k, β k * g k) =
          ∑ j, ∑ k, β j * β k * (f j * g k) := fun f g ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hβ_eq]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, toMatrix_rankOneSymm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hmul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_nn : 0 ≤ ∑ j : Fin 5, ∑ k : Fin 5,
        β j * β k * Φ (rankOneSymm (zhangNormTau j + zhangNormTau k)) :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hβ_nn j) (hβ_nn k)) (hΦ_norm_nn j k)
    linarith
  have hΦ_expand : Φ (zhangU zhangThetaStar) =
      ∑ p ∈ upperPairs (zhangPart 0),
        c p * Φ (rankOneSymm (zhangNormTau p.1 + zhangNormTau p.2)) +
      ∑ i : Fin m, Φ (rankOneSymm (t i)) := by
    rw [hU_eq, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hp01 : ((0 : Fin 5), (1 : Fin 5)) ∈ upperPairs (zhangPart 0) :=
    mem_upperPairs_iff.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 1, by decide⟩
  have hsingle : c ((0 : Fin 5), (1 : Fin 5)) *
      Φ (rankOneSymm (zhangNormTau 0 + zhangNormTau 1)) ≤
      ∑ p ∈ upperPairs (zhangPart 0),
        c p * Φ (rankOneSymm (zhangNormTau p.1 + zhangNormTau p.2)) :=
    Finset.single_le_sum (fun p hp ↦ mul_nonneg (hc_pos p hp).le (hΦ_norm_nn p.1 p.2)) hp01
  have hpos_01 : 0 < c ((0 : Fin 5), (1 : Fin 5)) *
      Φ (rankOneSymm (zhangNormTau 0 + zhangNormTau 1)) :=
    mul_pos (hc_pos _ hp01) hΦ_norm_01_pos
  have ht_sum_nn : 0 ≤ ∑ i : Fin m, Φ (rankOneSymm (t i)) :=
    Finset.sum_nonneg fun i _ ↦ hΦ_ti_nn i
  linarith

/-- Strict positive definiteness $X^0 + U^0 \in \mathrm{int}\,\mathbb{S}_+(5)$. -/
theorem zhangH_add_zhangU_mem_interior_psdCone :
    zhangH zhangThetaStar + zhangU zhangThetaStar ∈
      interior (ProperCone.psdCone (Fin 5) : Set (Matrix.SymmFrobenius (Fin 5))) := by
  rw [ProperCone.mem_interior_psdCone_iff, map_add]
  have hX0_psd : (zhangH zhangThetaStar).toMatrix.PosSemidef := by
    rw [zhangH_eq_rankOneSymm_add zhangThetaStar_sum, map_add]
    exact (ProperCone.mem_psdCone_iff.mp (ProperCone.outerSelf_mem_psdCone _)).add
      (ProperCone.mem_psdCone_iff.mp (ProperCone.outerSelf_mem_psdCone _))
  have hU0_psd : (zhangU zhangThetaStar).toMatrix.PosSemidef :=
    ProperCone.mem_psdCone_iff.mp
      (cpCone_le_psdCone (Fin 5) (zhangU_mem_cpCone zhangThetaStar_pos zhangThetaStar_sum.le))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (zhangH zhangThetaStar + zhangU zhangThetaStar).isHermitian_toMatrix fun v hv0 ↦ ?_
  have hX_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX0_psd).2 v
  have hU_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU0_psd).2 v
  rw [star_trivial] at hX_nn hU_nn
  rw [Matrix.add_mulVec, dotProduct_add, star_trivial]
  refine lt_of_le_of_ne (add_nonneg hX_nn hU_nn) fun hsum0 ↦ hv0 ?_
  have hX0_v : v ⬝ᵥ ((zhangH zhangThetaStar).toMatrix *ᵥ v) = 0 := by linarith
  have hU0 : v ⬝ᵥ ((zhangU zhangThetaStar).toMatrix *ᵥ v) = 0 := by linarith
  rw [zhangU_def, map_sum, Matrix.sum_mulVec, dotProduct_sum] at hU0
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      0 ≤ v ⬝ᵥ ((rankOneSymm (zhangTau j zhangThetaStar)).toMatrix *ᵥ v) := fun j _ ↦ by
    rw [dotProduct_mulVec_rankOneSymm]; exact sq_nonneg _
  have horth_τ : ∀ j : Fin 5, v ⬝ᵥ zhangTau j zhangThetaStar = 0 := fun j ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hU0 j (Finset.mem_univ j)
    rw [dotProduct_mulVec_rankOneSymm] at hj
    rw [dotProduct_comm]
    exact sq_eq_zero_iff.mp hj
  obtain ⟨ha, hb⟩ := zhangVecAB_orthog_of_quad_eq_zero hX0_v
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  set s₁ : ℝ := sin (π / 5)
  set c₁ : ℝ := cos (π / 5)
  have hs₁ : 0 < s₁ := sin_pi_div_five_pos
  have hc₁ : 0 < c₁ := cos_pi_div_five_pos
  have hq : 4 * c₁ ^ 2 = 2 * c₁ + 1 := cos_pi_div_five_quad
  have hc2 : cos (2 * π / 5) = c₁ - 1 / 2 := cos_two_pi_div_five_eq
  have hs2 : sin (2 * π / 5) = 2 * s₁ * c₁ := sin_two_pi_div_five_eq
  have ht0 := horth_τ 0
  have ht1 := horth_τ 1
  have ht2 := horth_τ 2
  simp only [dotProduct, Fin.sum_univ_five, zhangTau, zhangVecA, zhangVecB, zhangThetaStar,
    hsum_ang, hc2, hs2, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four,
    zero_mul, mul_zero, add_zero, zero_add] at ht0 ht1 ht2 ha hb
  have e0 : v 0 + 2 * c₁ * v 1 + v 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination ht0 :
      s₁ * (v 0 + 2 * c₁ * v 1 + v 2) = 0)).resolve_left hs₁.ne'
  have e1 : v 1 + 2 * c₁ * v 2 + v 3 = 0 :=
    (mul_eq_zero.mp (by linear_combination ht1 :
      s₁ * (v 1 + 2 * c₁ * v 2 + v 3) = 0)).resolve_left hs₁.ne'
  have e2 : v 2 + 2 * c₁ * v 3 + v 4 = 0 :=
    (mul_eq_zero.mp (by linear_combination ht2 :
      s₁ * (v 2 + 2 * c₁ * v 3 + v 4) = 0)).resolve_left hs₁.ne'
  have eb' : 2 * c₁ * v 0 - v 1 + v 3 - 2 * c₁ * v 4 = 0 :=
    (mul_eq_zero.mp (by linear_combination hb :
      s₁ * (2 * c₁ * v 0 - v 1 + v 3 - 2 * c₁ * v 4) = 0)).resolve_left hs₁.ne'
  have hv0_eq : v 0 = -2 * c₁ * v 1 - v 2 := by linarith
  have hv3_eq : v 3 = -v 1 - 2 * c₁ * v 2 := by linarith
  have hv4_eq : v 4 = 2 * c₁ * v 1 + 2 * c₁ * v 2 := by
    have h1 : v 4 - (2 * c₁ * v 1 + 2 * c₁ * v 2) = 0 := by
      linear_combination e2 - 2 * c₁ * hv3_eq + v 2 * hq
    linarith
  have hv2_0 : v 2 = 0 := by
    have h1 : (5 / 2) * v 2 = 0 := by
      linear_combination ha - (c₁ - 1 / 2) * hv0_eq + c₁ * hv3_eq -
        (c₁ - 1 / 2) * hv4_eq - v 2 * hq
    linarith
  have hv1_0 : v 1 = 0 := by
    have h1 : (4 * c₁ + 4) * v 1 = 0 := by
      linear_combination -eb' + 2 * c₁ * hv0_eq + hv3_eq - 2 * c₁ * hv4_eq -
        (2 * v 1 + v 2) * hq - (6 * c₁ + 1) * hv2_0
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  have hv0_0 : v 0 = 0 := by rw [hv1_0, hv2_0] at hv0_eq; linarith
  have hv3_0 : v 3 = 0 := by rw [hv1_0, hv2_0] at hv3_eq; linarith
  have hv4_0 : v 4 = 0 := by rw [hv1_0, hv2_0] at hv4_eq; linarith
  ext k; fin_cases k <;> assumption

/-- For every $0 < \varepsilon < \pi / 5$, the perturbed matrix $X(\varepsilon) =
H(\theta(\varepsilon))$ fails to be positive semidefinite, witnessed by the explicit vector
$v = (1, 0, -2\cos(\pi/5), -2\cos(\pi/5), 0)^\top \in \ker(X^0)$ with $v^\top X(\varepsilon) v =
-8\cos^2(\pi/5)(\cos(\pi/5 - \varepsilon) - \cos(\pi/5)) < 0$. -/
theorem zhangH_thetaEps_not_mem_psdCone {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 5) :
    zhangH (zhangThetaEps ε) ∉ ProperCone.psdCone (Fin 5) := by
  intro hpsd
  rw [ProperCone.mem_psdCone_iff] at hpsd
  set c₁ := cos (π / 5)
  have hc1_eq : cos (π / 5) = c₁ := rfl
  let v : Fin 5 → ℝ := vec5 1 0 (-2 * c₁) (-2 * c₁) 0
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  rw [star_trivial] at hnonneg
  have hsum_ang : (π / 5 : ℝ) + π / 5 = 2 * π / 5 := by ring
  have hc2 : cos (2 * π / 5) = c₁ - 1 / 2 := cos_two_pi_div_five_eq
  have hq : 4 * c₁ ^ 2 = 2 * c₁ + 1 := cos_pi_div_five_quad
  have hquad_eq : v ⬝ᵥ ((zhangH (zhangThetaEps ε)).toMatrix *ᵥ v) =
      -8 * c₁ ^ 2 * (cos (π / 5 - ε) - c₁) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, zhangH, zhangRawMatrix,
      zhangThetaEps, v, hsum_ang, hc2, hc1_eq, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.of_apply, vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four]
    nlinarith [hq]
  have hcos_lt : c₁ < cos (π / 5 - ε) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [pi_pos])
  have hc₁_pos : 0 < c₁ := cos_pi_div_five_pos
  have hneg : v ⬝ᵥ ((zhangH (zhangThetaEps ε)).toMatrix *ᵥ v) < 0 := by
    rw [hquad_eq]; nlinarith [sq_pos_of_pos hc₁_pos]
  linarith

/-! ### 4. Main Counterexample Theorem (Example 1, Violation of Assumption j)) -/

/-- **Example 1 (violation of Assumption j) in Theorem 4.1)** (`\label{S-5}`, lines 929–1020):
for Zhang's $5 \times 5$ trigonometric family at $\theta^* = (\pi/5, \dots, \pi/5)$ and
$\theta(\varepsilon) = (\pi/5 - \varepsilon, \pi/5, \dots, \pi/5)$ ($0 < \varepsilon < \pi/5$):
- $(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(5))$ with $X^0 \in \mathbb{S}_+(5)$ and
  $T_a(X^0) = \mathrm{conv}\{\hat{\tau}(0), \dots, \hat{\tau}(4)\}$;
- $S = \{0\}$, $P_*(0) = \mathrm{Fin}\, 5$, and Assumptions jj) (`IsFaceSpanIndependent`) and jjj)
  (`IsExactZeroAnnihilator`) hold;
- Assumption j) (`IsDualStrictlyComplementary`) fails;
- $X^0 + U^0 \in \mathrm{int}\,\mathbb{S}_+(5)$, $(X(\varepsilon), U(\varepsilon)) \in
  \mathbb{C}(\mathcal{COP}(5))$ converges to $(X^0, U^0)$ as $\varepsilon \to 0$, yet
  $X(\varepsilon) \notin \mathbb{S}_+(5)$ for all $0 < \varepsilon < \pi/5$;
- for all sufficiently small $\varepsilon > 0$, $X(\varepsilon) + U(\varepsilon) \in
  \mathrm{int}\,\mathbb{S}_+(5)$ and $X(\varepsilon)U(\varepsilon) + U(\varepsilon)X(\varepsilon)
  \neq 0$, so the conclusion of Theorem 4.1 (`theorem_PP3Z`) fails. -/
theorem counterexample_thm41_without_assumption_j :
    let X₀ := zhangH zhangThetaStar
    let U₀ := zhangU zhangThetaStar
    let X : ℝ → Matrix.SymmFrobenius (Fin 5) := fun ε ↦ zhangH (zhangThetaEps ε)
    let U : ℝ → Matrix.SymmFrobenius (Fin 5) := fun ε ↦ zhangU (zhangThetaEps ε)
    (X₀, U₀) ∈ copositiveComplementaritySet (Fin 5) ∧
    X₀ ∈ ProperCone.psdCone (Fin 5) ∧
    (normZeroSet X₀).Nonempty ∧
    IsZeroVertexIndexing X₀ Finset.univ zhangNormTau ∧
    IsMaximalZeroCover X₀ Finset.univ zhangNormTau Finset.univ zhangPart ∧
    IsFaceSpanIndependent zhangNormTau Finset.univ zhangPart ∧
    IsExactZeroAnnihilator X₀ zhangNormTau Finset.univ zhangPart ∧
    ¬ IsDualStrictlyComplementary X₀ U₀ ∧
    X₀ + U₀ ∈ interior (ProperCone.psdCone (Fin 5) : Set (Matrix.SymmFrobenius (Fin 5))) ∧
    (∀ ε : ℝ, 0 < ε → ε < π / 5 →
      (X ε, U ε) ∈ copositiveComplementaritySet (Fin 5) ∧ X ε ∉ ProperCone.psdCone (Fin 5)) ∧
    Tendsto (fun ε ↦ (X ε, U ε)) (𝓝 0) (𝓝 (X₀, U₀)) ∧
    (∃ ε₁ > 0, ε₁ ≤ π / 5 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      X ε + U ε ∈ interior (ProperCone.psdCone (Fin 5) : Set (Matrix.SymmFrobenius (Fin 5))) ∧
      (X ε).toMatrix * (U ε).toMatrix + (U ε).toMatrix * (X ε).toMatrix ≠ 0) ∧
    ¬ ∃ ε₀ > 0, ∃ W : ∀ s : Fin 1, ℝ →
        Matrix.SymmFrobenius ↥(activeSupport zhangNormTau zhangPart s),
      ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
        (∀ s ∈ (Finset.univ : Finset (Fin 1)),
          (principalSubmatrix (activeSupport zhangNormTau zhangPart s) (X ε)).toMatrix *
            (W s ε).toMatrix +
          (W s ε).toMatrix *
            (principalSubmatrix (activeSupport zhangNormTau zhangPart s) (X ε)).toMatrix = 0) ∧
        U ε = ∑ s ∈ (Finset.univ : Finset (Fin 1)),
          zeroExtendSubmatrix (activeSupport zhangNormTau zhangPart s) (W s ε) := by
  dsimp only
  have hcomp0 := zhangH_zhangU_mem_copositiveComplementaritySet
    zhangThetaStar_pos zhangThetaStar_sum.le
  have hX0_psd : zhangH zhangThetaStar ∈ ProperCone.psdCone (Fin 5) := by
    rw [zhangH_eq_rankOneSymm_add zhangThetaStar_sum]
    exact (ProperCone.psdCone (Fin 5)).add_mem
      (ProperCone.outerSelf_mem_psdCone _) (ProperCone.outerSelf_mem_psdCone _)
  have hne : (normZeroSet (zhangH zhangThetaStar)).Nonempty :=
    ⟨zhangNormTau 0, isZeroVertexIndexing_zhangH_thetaStar.mem_normZeroSet (Finset.mem_univ 0)⟩
  obtain ⟨hmax, hind, hact, hjjj⟩ := cover_and_exactZeroAnnihilator_zhangH_thetaStar
  have hint0 := zhangH_add_zhangU_mem_interior_psdCone
  have hpert_props : ∀ ε : ℝ, 0 < ε → ε < π / 5 →
      (zhangH (zhangThetaEps ε), zhangU (zhangThetaEps ε)) ∈ copositiveComplementaritySet (Fin 5) ∧
      zhangH (zhangThetaEps ε) ∉ ProperCone.psdCone (Fin 5) := by
    intro ε hε0 hε1
    have hpos : ∀ k : Fin 5, 0 < zhangThetaEps ε k := fun k ↦ by
      fin_cases k <;> simp [zhangThetaEps] <;> linarith [pi_pos]
    have hsum : ∑ k : Fin 5, zhangThetaEps ε k ≤ π := by
      simp [zhangThetaEps, Fin.sum_univ_five]; linarith
    exact ⟨zhangH_zhangU_mem_copositiveComplementaritySet hpos hsum,
      zhangH_thetaEps_not_mem_psdCone hε0 hε1⟩
  have htend : Tendsto (fun ε ↦ (zhangH (zhangThetaEps ε), zhangU (zhangThetaEps ε)))
      (𝓝 0) (𝓝 (zhangH zhangThetaStar, zhangU zhangThetaStar)) := by
    have hθ0 : zhangThetaEps 0 = zhangThetaStar := by
      ext k; fin_cases k <;> simp [zhangThetaEps, zhangThetaStar]
    rw [← hθ0]
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
        have hz0 : ∀ ε, (zhangH (zhangThetaEps ε)).toMatrix i j =
            zhangRawMatrix (zhangThetaEps ε) i j := fun _ ↦ rfl
        simp_rw [hz0]; fin_cases i <;> fin_cases j <;>
          dsimp only [zhangRawMatrix, zhangThetaEps, Matrix.of_apply, vec5] <;> fun_prop).tendsto 0
    · have hcont_tau : ∀ q k : Fin 5, Continuous (fun ε ↦ zhangTau q (zhangThetaEps ε) k) :=
        fun q k ↦ by fin_cases q <;> fin_cases k <;>
          dsimp only [zhangTau, zhangThetaEps, vec5] <;> fun_prop
      exact (continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦ by
        simp only [zhangU_def, Fin.sum_univ_five, map_add, Matrix.add_apply,
          toMatrix_rankOneSymm_apply]
        fun_prop).tendsto 0
  have hev_int : ∀ᶠ ε in 𝓝 (0 : ℝ),
      zhangH (zhangThetaEps ε) + zhangU (zhangThetaEps ε) ∈
        interior (ProperCone.psdCone (Fin 5) : Set (Matrix.SymmFrobenius (Fin 5))) :=
    ((continuous_fst.add continuous_snd).tendsto _ |>.comp htend).eventually
      (isOpen_interior.mem_nhds hint0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_int
  let ε₁ : ℝ := min δ (π / 5)
  have hε₁_pos : 0 < ε₁ := lt_min hδ_pos (div_pos pi_pos (by norm_num))
  have hsmall_props : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      zhangH (zhangThetaEps ε) + zhangU (zhangThetaEps ε) ∈
        interior (ProperCone.psdCone (Fin 5) : Set (Matrix.SymmFrobenius (Fin 5))) ∧
      (zhangH (zhangThetaEps ε)).toMatrix * (zhangU (zhangThetaEps ε)).toMatrix +
        (zhangU (zhangThetaEps ε)).toMatrix * (zhangH (zhangThetaEps ε)).toMatrix ≠ 0 := by
    intro ε hε0 hε1
    have hε_δ : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε1.trans_le (min_le_left _ _)
    have hint_ε := hδ_ball hε_δ
    refine ⟨hint_ε, fun hanti ↦ ?_⟩
    have hanti' : (zhangU (zhangThetaEps ε)).toMatrix * (zhangH (zhangThetaEps ε)).toMatrix +
        (zhangH (zhangThetaEps ε)).toMatrix * (zhangU (zhangThetaEps ε)).toMatrix = 0 := by
      rw [add_comm]; exact hanti
    have hX_psd := (mem_psdCone_and_mul_eq_zero_of_anticomm_of_add_mem_interior hanti' hint_ε).1
    exact zhangH_thetaEps_not_mem_psdCone hε0 (hε1.trans_le (min_le_right _ _)) hX_psd
  refine ⟨hcomp0, hX0_psd, hne, isZeroVertexIndexing_zhangH_thetaStar, hmax, hind, hjjj,
    not_isDualStrictlyComplementary_zhangH_zhangU, hint0, hpert_props, htend,
    ⟨ε₁, hε₁_pos, min_le_right _ _, hsmall_props⟩, ?_⟩
  rintro ⟨ε₀, hε₀_pos, W, hW⟩
  let ε := min (ε₀ / 2) (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_Icc : ε ∈ Set.Icc (0 : ℝ) ε₀ := ⟨hε_pos.le, (min_le_left _ _).trans (by linarith)⟩
  have hε_lt_ε₁ : ε < ε₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨hW_anti, hU_eq⟩ := hW ε hε_Icc
  have hW0_anti := hW_anti 0 (Finset.mem_univ 0)
  rw [Fin.sum_univ_one] at hU_eq
  have hanti_full :
      (zhangH (zhangThetaEps ε)).toMatrix * (zhangU (zhangThetaEps ε)).toMatrix +
        (zhangU (zhangThetaEps ε)).toMatrix * (zhangH (zhangThetaEps ε)).toMatrix = 0 := by
    ext i j
    have hmem : ∀ x : Fin 5, x ∈ activeSupport zhangNormTau zhangPart 0 := fun x ↦ by
      rw [hact]; exact Finset.mem_univ x
    have hsub := congrFun (congrFun hW0_anti ⟨i, hmem i⟩) ⟨j, hmem j⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      toMatrix_principalSubmatrix_apply] at hsub ⊢
    have hW_entry : ∀ k q : ↥(activeSupport zhangNormTau zhangPart 0),
        (W 0 ε).toMatrix k q = (zhangU (zhangThetaEps ε)).toMatrix k.1 q.1 := fun k q ↦ by
      rw [hU_eq, toMatrix_zeroExtendSubmatrix_apply_mem _ _ k.2 q.2]
    have hbij : Function.Bijective (Subtype.val :
        ↥(activeSupport zhangNormTau zhangPart 0) → Fin 5) :=
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hmem x⟩, rfl⟩⟩
    simp_rw [hW_entry] at hsub
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl),
      ← Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)]
    exact hsub
  exact (hsmall_props ε hε_pos hε_lt_ε₁).2 hanti_full

end BasePointAndPerturbation

end Papers.arxiv_2404_17375
