module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.SecondOrderTaylor
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_02197.Model

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# 2D Generalized Finite Difference Method (GFDM) Weighted Least-Squares Stencil

Formalizes the 2D moving weighted least-squares derivative discretization from Section 3
(`\label{explicito1}`–`\label{explicito4}`), Cholesky/square-root factorization `A⁻¹ = Q Qᵀ`,
and the 2D consistency estimates noted in Remark 3.1.

## Main declarations

* `Papers.arxiv_2402_02197.Star2D`: 2D GFDM star with center `x₀ ∈ ℝ²`, neighbor nodes `x_i`,
  and weights `w_i`.
* `Papers.arxiv_2402_02197.weightedQuadError2D`,
  `normalMatrix2D`: 2D weighted quadratic residual `B(U)` and `5 × 5` normal matrix `A`.
* `Papers.arxiv_2402_02197.exists_inv_normalMatrix2D_eq_mul_transpose`: square-root
  factorization `A⁻¹ = Q Qᵀ`.
* `Papers.arxiv_2402_02197.gfdmWeights2D`, `Papers.arxiv_2402_02197.gfdmCenterWeights2D`,
  `Papers.arxiv_2402_02197.gfdmLapWeight2D`, `Papers.arxiv_2402_02197.gfdmLapCenterWeight2D`,
  `Papers.arxiv_2402_02197.gfdmDx2D`, `Papers.arxiv_2402_02197.gfdmDy2D`,
  `Papers.arxiv_2402_02197.gfdmLap2D`: explicit 2D GFDM weights and differential operators.
* `Papers.arxiv_2402_02197.gfdmDx2D_quadratic`, `Papers.arxiv_2402_02197.gfdmDy2D_quadratic`,
  `Papers.arxiv_2402_02197.gfdmLap2D_quadratic`,
  `Papers.arxiv_2402_02197.abs_gfdmDx2D_sub_partialX_le`,
  `Papers.arxiv_2402_02197.abs_gfdmDy2D_sub_partialY_le`,
  `Papers.arxiv_2402_02197.abs_gfdmLap2D_sub_laplacian2D_le`: quadratic polynomial exactness
  and `C³` Taylor consistency bounds (Remark 3.1).

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 3 (`\label{explicito1}`–`\label{explicito4}`, lines 118–214): `Star2D`,
    `taylorVec2D`, `weightedQuadError2D`, `normalMatrix2D`, `gfdmWeightMatrix2D`,
    `exists_inv_normalMatrix2D_eq_mul_transpose`, `gfdmWeights2D`, `gfdmCenterWeights2D`,
    `gfdmLapWeight2D`, `gfdmLapCenterWeight2D`, `gfdmDx2D`, `gfdmDy2D`, `gfdmLap2D`.
  - Section 4 Remark 3.1 (lines 252–254): `abs_gfdmDx2D_sub_partialX_le`,
    `abs_gfdmDy2D_sub_partialY_le`, `abs_gfdmLap2D_sub_laplacian2D_le`.

## Formalization Notes

Entry `(5, 2)` of the matrix `W` (line 188) has `w_s^2` instead of `w_2^2`; `gfdmWeightMatrix2D`
uses the uniform `w_i^2` formula (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

open scoped Matrix

/-! ### 1. 2D Star Geometry, Taylor Vectors, and Normal Matrix -/

/-- A 2D GFDM star consisting of a center node `center : EuclideanSpace ℝ (Fin 2)`, `s`
neighbor nodes `nodes`, and node weights `weights`. -/
@[ext]
structure Star2D (s : ℕ) where
  /-- Center node `x₀ = (x₀, y₀)`. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Neighbor nodes `x₁, ..., xₛ`. -/
  nodes : Fin s → EuclideanSpace ℝ (Fin 2)
  /-- Moving least-squares weights `w₁, ..., wₛ`. -/
  weights : Fin s → ℝ

section Stencil2D

variable {s : ℕ}

/-- Horizontal offset `h_i = x_i - x_0` of the `i`-th neighbor in `S`. -/
def offsetX2D (S : Star2D s) (i : Fin s) : ℝ :=
  S.nodes i 0 - S.center 0

/-- Definitional characterization of `offsetX2D`. -/
theorem offsetX2D_def (S : Star2D s) (i : Fin s) :
    offsetX2D S i = S.nodes i 0 - S.center 0 := by
  rw [offsetX2D]

@[simp]
theorem offsetX2D_apply (S : Star2D s) (i : Fin s) :
    offsetX2D S i = S.nodes i 0 - S.center 0 := by
  rw [offsetX2D]

/-- Vertical offset `k_i = y_i - y_0` of the `i`-th neighbor in `S`. -/
def offsetY2D (S : Star2D s) (i : Fin s) : ℝ :=
  S.nodes i 1 - S.center 1

/-- Definitional characterization of `offsetY2D`. -/
theorem offsetY2D_def (S : Star2D s) (i : Fin s) :
    offsetY2D S i = S.nodes i 1 - S.center 1 := by
  rw [offsetY2D]

@[simp]
theorem offsetY2D_apply (S : Star2D s) (i : Fin s) :
    offsetY2D S i = S.nodes i 1 - S.center 1 := by
  rw [offsetY2D]

/-- 2D second-order Taylor basis vector `c_i = (h, k, h² / 2, k² / 2, h k)` in `ℝ⁵`. -/
def taylorVec2D (h k : ℝ) : Fin 5 → ℝ :=
  ![h, k, h ^ 2 / 2, k ^ 2 / 2, h * k]

/-- Definitional characterization of `taylorVec2D`. -/
theorem taylorVec2D_def (h k : ℝ) :
    taylorVec2D h k = ![h, k, h ^ 2 / 2, k ^ 2 / 2, h * k] := by
  rw [taylorVec2D]

@[simp]
theorem taylorVec2D_zero (h k : ℝ) : taylorVec2D h k 0 = h := by
  rw [taylorVec2D_def]; rfl

@[simp]
theorem taylorVec2D_one (h k : ℝ) : taylorVec2D h k 1 = k := by
  rw [taylorVec2D_def]; rfl

@[simp]
theorem taylorVec2D_two (h k : ℝ) : taylorVec2D h k 2 = h ^ 2 / 2 := by
  rw [taylorVec2D_def]; rfl

@[simp]
theorem taylorVec2D_three (h k : ℝ) : taylorVec2D h k 3 = k ^ 2 / 2 := by
  rw [taylorVec2D_def]; rfl

@[simp]
theorem taylorVec2D_four (h k : ℝ) : taylorVec2D h k 4 = h * k := by
  rw [taylorVec2D_def]; rfl

/-- Unweighted `s × 5` Taylor design matrix whose `i`-th row is `c_iᵀ`. -/
def designMatrix2D (S : Star2D s) : Matrix (Fin s) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ taylorVec2D (offsetX2D S i) (offsetY2D S i) j

/-- Definitional characterization of `designMatrix2D`. -/
theorem designMatrix2D_def (S : Star2D s) :
    designMatrix2D S =
      Matrix.of fun i j ↦ taylorVec2D (offsetX2D S i) (offsetY2D S i) j := by
  rw [designMatrix2D]

@[simp]
theorem designMatrix2D_apply (S : Star2D s) (i : Fin s) (j : Fin 5) :
    designMatrix2D S i j = taylorVec2D (offsetX2D S i) (offsetY2D S i) j := by
  rw [designMatrix2D_def, Matrix.of_apply]

/-- Weighted `s × 5` design matrix `W * P`. -/
def weightedDesignMatrix2D (S : Star2D s) : Matrix (Fin s) (Fin 5) ℝ :=
  Matrix.diagonal S.weights * designMatrix2D S

/-- Definitional characterization of `weightedDesignMatrix2D`. -/
theorem weightedDesignMatrix2D_def (S : Star2D s) :
    weightedDesignMatrix2D S = Matrix.diagonal S.weights * designMatrix2D S := by
  rw [weightedDesignMatrix2D]

@[simp]
theorem weightedDesignMatrix2D_apply (S : Star2D s) (i : Fin s) (j : Fin 5) :
    weightedDesignMatrix2D S i j =
      S.weights i * taylorVec2D (offsetX2D S i) (offsetY2D S i) j := by
  rw [weightedDesignMatrix2D_def, Matrix.diagonal_mul, designMatrix2D_apply]

/-- Weighted quadratic residual `B(U)` from equation `(\ref{explicito2})`. -/
def weightedQuadError2D (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) (d : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin s,
    (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) ^ 2 *
      S.weights i ^ 2

/-- Definitional characterization of `weightedQuadError2D`. -/
theorem weightedQuadError2D_def (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) (d : Fin 5 → ℝ) :
    weightedQuadError2D S u₀ u d =
      ∑ i : Fin s,
        (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) ^ 2 *
          S.weights i ^ 2 := by
  rw [weightedQuadError2D]

/-- `5 × 5` normal matrix `A = (W P)ᵀ (W P)` from Section 3. -/
def normalMatrix2D (S : Star2D s) : Matrix (Fin 5) (Fin 5) ℝ :=
  (weightedDesignMatrix2D S)ᵀ * weightedDesignMatrix2D S

/-- Definitional characterization of `normalMatrix2D`. -/
theorem normalMatrix2D_def (S : Star2D s) :
    normalMatrix2D S = (weightedDesignMatrix2D S)ᵀ * weightedDesignMatrix2D S := by
  rw [normalMatrix2D]

/-- Matrix `W` of size `5 × s` from Section 3 (`W_{j,i} = w_i^2 c_{i,j}`). -/
def gfdmWeightMatrix2D (S : Star2D s) : Matrix (Fin 5) (Fin s) ℝ :=
  (designMatrix2D S)ᵀ * Matrix.diagonal (fun i ↦ S.weights i ^ 2)

/-- Definitional characterization of `gfdmWeightMatrix2D`. -/
theorem gfdmWeightMatrix2D_def (S : Star2D s) :
    gfdmWeightMatrix2D S = (designMatrix2D S)ᵀ * Matrix.diagonal (fun i ↦ S.weights i ^ 2) := by
  rw [gfdmWeightMatrix2D]

@[simp]
theorem gfdmWeightMatrix2D_apply (S : Star2D s) (a : Fin 5) (i : Fin s) :
    gfdmWeightMatrix2D S a i =
      taylorVec2D (offsetX2D S i) (offsetY2D S i) a * S.weights i ^ 2 := by
  rw [gfdmWeightMatrix2D_def, Matrix.mul_diagonal, Matrix.transpose_apply, designMatrix2D_apply]

/-- Right-hand side vector `b = W *ᵥ (U - u₀ 1)` of the 2D normal system `A D₅ = b`. -/
def rhsVec2D (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) : Fin 5 → ℝ :=
  gfdmWeightMatrix2D S *ᵥ fun i ↦ u i - u₀

/-- Definitional characterization of `rhsVec2D`. -/
theorem rhsVec2D_def (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    rhsVec2D S u₀ u = gfdmWeightMatrix2D S *ᵥ fun i ↦ u i - u₀ := by
  rw [rhsVec2D]

/-- Sum form `rhsVec2D S u₀ u = ∑ i, (w_i^2 * (u_i - u₀)) • c_i`. -/
theorem rhsVec2D_eq_sum (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    rhsVec2D S u₀ u =
      ∑ i : Fin s,
        (S.weights i ^ 2 * (u i - u₀)) • taylorVec2D (offsetX2D S i) (offsetY2D S i) := by
  ext a
  rw [rhsVec2D_def, Matrix.mulVec_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.row_apply, gfdmWeightMatrix2D_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Rank-one sum formula `A = ∑ i, w_i^2 • (c_i ⊗ c_i)`. -/
theorem normalMatrix2D_eq_sum (S : Star2D s) :
    normalMatrix2D S =
      ∑ i : Fin s,
        (S.weights i ^ 2) •
          Matrix.vecMulVec (taylorVec2D (offsetX2D S i) (offsetY2D S i))
            (taylorVec2D (offsetX2D S i) (offsetY2D S i)) := by
  ext a b
  rw [normalMatrix2D_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, weightedDesignMatrix2D_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  ring

private lemma smul_vecMulVec_mulVec2D (c : ℝ) (u d : Fin 5 → ℝ) :
    (c • Matrix.vecMulVec u u) *ᵥ d = (c * dotProduct u d) • u := by
  ext a
  simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    dotProduct, smul_eq_mul, Pi.smul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Symmetry of the 2D normal matrix `A`. -/
theorem isSymm_normalMatrix2D (S : Star2D s) : (normalMatrix2D S).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, normalMatrix2D_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, mul_comm]

/-- Quadratic form identity `d ⬝ᵥ A *ᵥ d = ∑ i, (w_i * (c_i ⬝ᵥ d))^2`. -/
theorem dotProduct_normalMatrix2D_mulVec (S : Star2D s) (d : Fin 5 → ℝ) :
    dotProduct d (normalMatrix2D S *ᵥ d) =
      ∑ i : Fin s,
        (S.weights i * dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) ^ 2 := by
  rw [normalMatrix2D_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_vecMulVec_mulVec2D, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- Positive semidefiniteness of `A = (W P)ᵀ (W P)`. -/
theorem posSemidef_normalMatrix2D (S : Star2D s) : (normalMatrix2D S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using isSymm_normalMatrix2D S
  · simp only [star_trivial]
    rw [dotProduct_normalMatrix2D_mulVec]
    positivity

/-- Positive-definiteness characterization for `A`. -/
theorem posDef_normalMatrix2D_iff (S : Star2D s) :
    (normalMatrix2D S).PosDef ↔
      ∀ d : Fin 5 → ℝ,
        (∀ i : Fin s,
          S.weights i * dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d = 0) →
        d = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ d hd
    by_contra hd0
    have hlt := hpos hd0
    have heq : star d ⬝ᵥ normalMatrix2D S *ᵥ d = 0 := by
      simp only [star_trivial]
      rw [dotProduct_normalMatrix2D_mulVec]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hd i, zero_pow two_ne_zero]
    linarith
  · intro hker
    refine ⟨isSymm_normalMatrix2D S, fun d hd ↦ ?_⟩
    simp only [star_trivial]
    rw [dotProduct_normalMatrix2D_mulVec]
    have hne : ∃ i : Fin s,
        S.weights i * dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (hker d hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ (S.weights i *
          dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) ^ 2 :=
      fun i _ ↦ sq_nonneg _
    have hpos_i : 0 < (S.weights i₀ *
        dotProduct (taylorVec2D (offsetX2D S i₀) (offsetY2D S i₀)) d) ^ 2 :=
      sq_pos_of_ne_zero hi₀
    exact lt_of_lt_of_le hpos_i (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-! ### 2. Least-Squares Equivalence, Square-Root Factorization, and GFDM Operators -/

/-- Exact quadratic expansion `B(d + δ) = B(d) + 2 δ ⬝ᵥ (A d - b) + δ ⬝ᵥ A δ`. -/
theorem weightedQuadError2D_add (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) (d δ : Fin 5 → ℝ) :
    weightedQuadError2D S u₀ u (d + δ) =
      weightedQuadError2D S u₀ u d +
        2 * dotProduct δ (normalMatrix2D S *ᵥ d - rhsVec2D S u₀ u) +
        dotProduct δ (normalMatrix2D S *ᵥ δ) := by
  have hlin : ∀ i : Fin s,
      (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) (d + δ)) ^ 2 *
          S.weights i ^ 2 =
        (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) ^ 2 *
            S.weights i ^ 2 +
          2 * (S.weights i ^ 2 *
            (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) *
            dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) δ) +
          (S.weights i * dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) δ) ^ 2 := by
    intro i
    rw [dotProduct_add]
    ring
  rw [weightedQuadError2D_def]
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← weightedQuadError2D_def, ← dotProduct_normalMatrix2D_mulVec]
  congr 1
  congr 1
  rw [dotProduct_sub, normalMatrix2D_eq_sum, Matrix.sum_mulVec, rhsVec2D_eq_sum,
    dotProduct_sum, dotProduct_sum]
  have hcross : ∑ i : Fin s,
      S.weights i ^ 2 *
          (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) *
        dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) δ =
      (∑ x : Fin s, dotProduct δ
        ((S.weights x ^ 2 • Matrix.vecMulVec (taylorVec2D (offsetX2D S x) (offsetY2D S x))
          (taylorVec2D (offsetX2D S x) (offsetY2D S x))) *ᵥ d)) -
      ∑ x : Fin s, dotProduct δ
        ((S.weights x ^ 2 * (u x - u₀)) • taylorVec2D (offsetX2D S x) (offsetY2D S x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := smul_vecMulVec_mulVec2D (S.weights i ^ 2)
      (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d
    rw [hm, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm δ]
    ring
  rw [hcross]

/-- Minimization of `B(d)` is equivalent to the 2D normal equations `A d = b`. -/
theorem isMin_weightedQuadError2D_iff_normalEq (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ)
    (d : Fin 5 → ℝ) :
    (∀ y : Fin 5 → ℝ, weightedQuadError2D S u₀ u d ≤ weightedQuadError2D S u₀ u y) ↔
      normalMatrix2D S *ᵥ d = rhsVec2D S u₀ u := by
  constructor
  · intro hmin
    let r : Fin 5 → ℝ := normalMatrix2D S *ᵥ d - rhsVec2D S u₀ u
    have hq : ∀ t : ℝ,
        0 ≤ 2 * t * dotProduct r r + t ^ 2 * dotProduct r (normalMatrix2D S *ᵥ r) := by
      intro t
      have hle := hmin (d + t • r)
      rw [weightedQuadError2D_add] at hle
      have hr1 : dotProduct (t • r) r = t * dotProduct r r := by
        rw [smul_dotProduct, smul_eq_mul]
      have hr2 : dotProduct (t • r) (normalMatrix2D S *ᵥ (t • r)) =
          t ^ 2 * dotProduct r (normalMatrix2D S *ᵥ r) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      change weightedQuadError2D S u₀ u d ≤ weightedQuadError2D S u₀ u d +
        2 * dotProduct (t • r) r + dotProduct (t • r) (normalMatrix2D S *ᵥ (t • r)) at hle
      rw [hr1, hr2] at hle
      linarith
    have hr_dot : dotProduct r r = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct r r := by
        have hsum : 0 ≤ dotProduct r r := by
          simp only [dotProduct]
          exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (r k)
        exact lt_of_le_of_ne hsum (Ne.symm hne)
      let B : ℝ := dotProduct r (normalMatrix2D S *ᵥ r)
      have hB : 0 ≤ B := by
        simpa [B] using (posSemidef_normalMatrix2D S).dotProduct_mulVec_nonneg r
      let t : ℝ := -(dotProduct r r) / (B + 1)
      have ht_val := hq t
      have hB1 : 0 < B + 1 := by linarith
      have hneg : 2 * t * dotProduct r r + t ^ 2 * B < 0 := by
        have hid : 2 * t * dotProduct r r + t ^ 2 * B =
            -(dotProduct r r) ^ 2 * (B + 2) / (B + 1) ^ 2 := by
          dsimp [t]
          field_simp
          ring
        rw [hid]
        apply div_neg_of_neg_of_pos
        · nlinarith [sq_pos_of_ne_zero (ne_of_gt hpos)]
        · positivity
      linarith
    have hr_zero : r = 0 := by
      ext k
      have hsum0 : ∑ j : Fin 5, r j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hr_dot
      have hterm0 : r k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (r j)).mp hsum0 k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hterm0
    exact sub_eq_zero.mp hr_zero
  · intro heq y
    have hy : y = d + (y - d) := by abel
    rw [hy, weightedQuadError2D_add, heq, sub_self, dotProduct_zero, mul_zero, add_zero]
    have hpsd := (posSemidef_normalMatrix2D S).dotProduct_mulVec_nonneg (y - d)
    simp only [star_trivial] at hpsd
    linarith

/-- Bridge to `Matrix.IsLeastSquaresSol` from `PaperLib`. -/
theorem isLeastSquaresSol_weightedDesignMatrix2D_iff (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ)
    (d : Fin 5 → ℝ) :
    (weightedDesignMatrix2D S).IsLeastSquaresSol
        (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀)) (WithLp.toLp 2 d) ↔
      ∀ y : Fin 5 → ℝ, weightedQuadError2D S u₀ u d ≤ weightedQuadError2D S u₀ u y := by
  have hnorm : ∀ z : Fin 5 → ℝ,
      ‖(weightedDesignMatrix2D S).toEuclideanLin (WithLp.toLp 2 z) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 =
        weightedQuadError2D S u₀ u z := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq, weightedQuadError2D_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((weightedDesignMatrix2D S).toEuclideanLin (WithLp.toLp 2 z) -
        (WithLp.toLp 2 fun j ↦ S.weights j * (u j - u₀))) i =
        S.weights i * (u₀ - u i + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) z) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [PiLp.sub_apply]
      rw [Matrix.mulVec_apply]
      have hrow : (weightedDesignMatrix2D S).row i ⬝ᵥ z =
          S.weights i * dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) z := by
        simp only [dotProduct, Matrix.row_apply, weightedDesignMatrix2D_apply, mul_assoc]
        rw [← Finset.mul_sum]
      rw [hrow]
      ring
    rw [hcoord]
    ring
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro h y
    have hle := h (WithLp.toLp 2 y)
    have hsq : ‖(weightedDesignMatrix2D S).toEuclideanLin (WithLp.toLp 2 d) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 ≤
        ‖(weightedDesignMatrix2D S).toEuclideanLin (WithLp.toLp 2 y) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [hnorm d, hnorm y] at hsq
  · intro h y
    have hle := h y.ofLp
    have hsq : ‖(weightedDesignMatrix2D S).toEuclideanLin (WithLp.toLp 2 d) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 ≤
        ‖(weightedDesignMatrix2D S).toEuclideanLin y -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 := by
      have hy : y = WithLp.toLp 2 y.ofLp := rfl
      rw [hy, hnorm d, hnorm y.ofLp]
      exact hle
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Positive definiteness of `A⁻¹` when `A.PosDef`. -/
theorem posDef_inv_normalMatrix2D {S : Star2D s} (hA : (normalMatrix2D S).PosDef) :
    ((normalMatrix2D S)⁻¹).PosDef :=
  hA.inv

/-- Existence of an invertible square-root factor `Q` with `Q Qᵀ = A⁻¹`,
derived via `TauCeti.Analysis.Matrix.Sqrt`. -/
theorem exists_inv_normalMatrix2D_eq_mul_transpose {S : Star2D s}
    (hA : (normalMatrix2D S).PosDef) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin 5) ℝ,
      (Q : Matrix (Fin 5) (Fin 5) ℝ) * (Q : Matrix (Fin 5) (Fin 5) ℝ)ᵀ =
        (normalMatrix2D S)⁻¹ :=
  Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq (posDef_inv_normalMatrix2D hA)

/-- 2D GFDM neighbor weight vectors `m_i = w_i^2 A⁻¹ c_i` in `ℝ⁵`. -/
def gfdmWeights2D (S : Star2D s) (i : Fin s) : Fin 5 → ℝ :=
  (S.weights i ^ 2) •
    ((normalMatrix2D S)⁻¹ *ᵥ taylorVec2D (offsetX2D S i) (offsetY2D S i))

/-- Definitional characterization of `gfdmWeights2D`. -/
theorem gfdmWeights2D_def (S : Star2D s) (i : Fin s) :
    gfdmWeights2D S i =
      (S.weights i ^ 2) •
        ((normalMatrix2D S)⁻¹ *ᵥ taylorVec2D (offsetX2D S i) (offsetY2D S i)) := by
  rw [gfdmWeights2D]

/-- 2D GFDM center weight vector `m_0 = ∑ i, m_i`. -/
def gfdmCenterWeights2D (S : Star2D s) : Fin 5 → ℝ :=
  ∑ i : Fin s, gfdmWeights2D S i

/-- Definitional characterization of `gfdmCenterWeights2D`. -/
theorem gfdmCenterWeights2D_def (S : Star2D s) :
    gfdmCenterWeights2D S = ∑ i : Fin s, gfdmWeights2D S i := by
  rw [gfdmCenterWeights2D]

/-- Laplacian neighbor coefficient `m_{i 0} = m_{i 3} + m_{i 4}` (indices 2 and 3 in `Fin 5`). -/
def gfdmLapWeight2D (S : Star2D s) (i : Fin s) : ℝ :=
  gfdmWeights2D S i 2 + gfdmWeights2D S i 3

/-- Definitional characterization of `gfdmLapWeight2D`. -/
theorem gfdmLapWeight2D_def (S : Star2D s) (i : Fin s) :
    gfdmLapWeight2D S i = gfdmWeights2D S i 2 + gfdmWeights2D S i 3 := by
  rw [gfdmLapWeight2D]

/-- Laplacian center coefficient `m_{0 0} = m_{0 3} + m_{0 4}`. -/
def gfdmLapCenterWeight2D (S : Star2D s) : ℝ :=
  gfdmCenterWeights2D S 2 + gfdmCenterWeights2D S 3

/-- Definitional characterization of `gfdmLapCenterWeight2D`. -/
theorem gfdmLapCenterWeight2D_def (S : Star2D s) :
    gfdmLapCenterWeight2D S = gfdmCenterWeights2D S 2 + gfdmCenterWeights2D S 3 := by
  rw [gfdmLapCenterWeight2D]

/-- Conservation identity `m_{0 0} = ∑ i, m_{i 0}`. -/
theorem gfdmLapCenterWeight2D_eq_sum (S : Star2D s) :
    gfdmLapCenterWeight2D S = ∑ i : Fin s, gfdmLapWeight2D S i := by
  rw [gfdmLapCenterWeight2D_def, gfdmCenterWeights2D_def, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_add_distrib]
  rfl

/-- 2D GFDM derivative approximation `-m_{0 a} u₀ + ∑ i, m_{i a} u_i` for component `a : Fin 5`. -/
def gfdmPartial2D (S : Star2D s) (a : Fin 5) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  -(gfdmCenterWeights2D S a) * u₀ + ∑ i : Fin s, gfdmWeights2D S i a * u i

/-- Definitional characterization of `gfdmPartial2D`. -/
theorem gfdmPartial2D_def (S : Star2D s) (a : Fin 5) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmPartial2D S a u₀ u =
      -(gfdmCenterWeights2D S a) * u₀ + ∑ i : Fin s, gfdmWeights2D S i a * u i := by
  rw [gfdmPartial2D]

/-- 2D GFDM `x`-derivative approximation `-m_{01} u₀ + ∑ i, m_{i1} u_i`. -/
def gfdmDx2D (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  gfdmPartial2D S 0 u₀ u

/-- Definitional characterization of `gfdmDx2D`. -/
theorem gfdmDx2D_def (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDx2D S u₀ u = gfdmPartial2D S 0 u₀ u := by
  rw [gfdmDx2D]

/-- 2D GFDM `y`-derivative approximation `-m_{02} u₀ + ∑ i, m_{i2} u_i`. -/
def gfdmDy2D (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  gfdmPartial2D S 1 u₀ u

/-- Definitional characterization of `gfdmDy2D`. -/
theorem gfdmDy2D_def (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDy2D S u₀ u = gfdmPartial2D S 1 u₀ u := by
  rw [gfdmDy2D]

/-- 2D GFDM Laplacian approximation `-m_{00} u₀ + ∑ i, m_{i0} u_i`. -/
def gfdmLap2D (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  -(gfdmLapCenterWeight2D S) * u₀ + ∑ i : Fin s, gfdmLapWeight2D S i * u i

/-- Definitional characterization of `gfdmLap2D`. -/
theorem gfdmLap2D_def (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmLap2D S u₀ u =
      -(gfdmLapCenterWeight2D S) * u₀ + ∑ i : Fin s, gfdmLapWeight2D S i * u i := by
  rw [gfdmLap2D]

/-- Difference form `gfdmPartial2D S a u₀ u = ∑ i, m_{i a} (u_i - u₀)`. -/
theorem gfdmPartial2D_eq_sum_sub (S : Star2D s) (a : Fin 5) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmPartial2D S a u₀ u = ∑ i : Fin s, gfdmWeights2D S i a * (u i - u₀) := by
  rw [gfdmPartial2D_def, gfdmCenterWeights2D_def, Finset.sum_apply, neg_mul, Finset.sum_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ u₀]
  ring

/-- `gfdmLap2D` equals `gfdmPartial2D S 2 + gfdmPartial2D S 3`. -/
theorem gfdmLap2D_eq_add (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmLap2D S u₀ u = gfdmPartial2D S 2 u₀ u + gfdmPartial2D S 3 u₀ u := by
  rw [gfdmLap2D_def, gfdmLapCenterWeight2D_def, gfdmPartial2D_def, gfdmPartial2D_def]
  simp_rw [gfdmLapWeight2D_def, add_mul, Finset.sum_add_distrib]
  ring

/-- Difference form `gfdmLap2D S u₀ u = ∑ i, m_{i 0} (u_i - u₀)`. -/
theorem gfdmLap2D_eq_sum_sub (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmLap2D S u₀ u = ∑ i : Fin s, gfdmLapWeight2D S i * (u i - u₀) := by
  rw [gfdmLap2D_eq_add, gfdmPartial2D_eq_sum_sub, gfdmPartial2D_eq_sum_sub,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gfdmLapWeight2D_def, add_mul]

/-- Vector identity `(fun a ↦ gfdmPartial2D S a u₀ u) = A⁻¹ *ᵥ rhsVec2D`. -/
theorem gfdmDerivVec2D_eq_inv_mulVec (S : Star2D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    (fun a : Fin 5 ↦ gfdmPartial2D S a u₀ u) = (normalMatrix2D S)⁻¹ *ᵥ rhsVec2D S u₀ u := by
  rw [rhsVec2D_eq_sum, Matrix.mulVec_sum]
  ext a
  rw [Finset.sum_apply, gfdmPartial2D_eq_sum_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gfdmWeights2D_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Explicit Cholesky/square-root representation `D₅ = Q Qᵀ b`. -/
theorem gfdmDerivVec2D_eq_cholesky_mulVec {S : Star2D s} (u₀ : ℝ) (u : Fin s → ℝ)
    {Q : Matrix.GeneralLinearGroup (Fin 5) ℝ}
    (hQ : (Q : Matrix (Fin 5) (Fin 5) ℝ) * (Q : Matrix (Fin 5) (Fin 5) ℝ)ᵀ =
      (normalMatrix2D S)⁻¹) :
    (fun a : Fin 5 ↦ gfdmPartial2D S a u₀ u) =
      ((Q : Matrix (Fin 5) (Fin 5) ℝ) * (Q : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) *ᵥ rhsVec2D S u₀ u := by
  rw [hQ, gfdmDerivVec2D_eq_inv_mulVec]

/-- When `A.PosDef`, `fun a ↦ gfdmPartial2D S a u₀ u` is the unique global minimizer of `B`. -/
theorem isMin_weightedQuadError2D_gfdmDerivVec2D {S : Star2D s}
    (hA : (normalMatrix2D S).PosDef) (u₀ : ℝ) (u : Fin s → ℝ) :
    (∀ y : Fin 5 → ℝ,
      weightedQuadError2D S u₀ u (fun a ↦ gfdmPartial2D S a u₀ u) ≤
        weightedQuadError2D S u₀ u y) ∧
    (∀ y : Fin 5 → ℝ,
      (∀ z, weightedQuadError2D S u₀ u y ≤ weightedQuadError2D S u₀ u z) →
        y = fun a ↦ gfdmPartial2D S a u₀ u) := by
  have hunit : IsUnit (normalMatrix2D S).det := IsUnit.mk0 _ hA.det_pos.ne'
  have hsol : normalMatrix2D S *ᵥ (fun a ↦ gfdmPartial2D S a u₀ u) = rhsVec2D S u₀ u := by
    rw [gfdmDerivVec2D_eq_inv_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  refine ⟨(isMin_weightedQuadError2D_iff_normalEq S u₀ u _).mpr hsol, fun y hy ↦ ?_⟩
  have hy_eq := (isMin_weightedQuadError2D_iff_normalEq S u₀ u y).mp hy
  have hdiff : normalMatrix2D S *ᵥ (y - fun a ↦ gfdmPartial2D S a u₀ u) = 0 := by
    rw [Matrix.mulVec_sub, hy_eq, hsol, sub_self]
  exact sub_eq_zero.mp (hA.mulVec_injective (by simpa using hdiff))

private lemma mulVec_mul_eq_mul_vecMulVec2D (M : Matrix (Fin 5) (Fin 5) ℝ)
    (u : Fin 5 → ℝ) (a b : Fin 5) :
    (M *ᵥ u) a * u b = (M * Matrix.vecMulVec u u) a b := by
  rw [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.row_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Moment exactness `∑ i, m_{i a} c_{i b} = δ_{a b}` when `A.PosDef`. -/
theorem sum_gfdmWeights2D_mul_taylorVec2D {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (a b : Fin 5) :
    ∑ i : Fin s,
      gfdmWeights2D S i a * taylorVec2D (offsetX2D S i) (offsetY2D S i) b =
      if a = b then 1 else 0 := by
  have hunit : IsUnit (normalMatrix2D S).det := IsUnit.mk0 _ hA.det_pos.ne'
  have hinv : (normalMatrix2D S)⁻¹ * normalMatrix2D S = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hprod : (normalMatrix2D S)⁻¹ * normalMatrix2D S =
      ∑ i : Fin s, (S.weights i ^ 2) • ((normalMatrix2D S)⁻¹ *
        Matrix.vecMulVec (taylorVec2D (offsetX2D S i) (offsetY2D S i))
          (taylorVec2D (offsetX2D S i) (offsetY2D S i))) := by
    conv_lhs => enter [2]; rw [normalMatrix2D_eq_sum]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul]
  have hent := congr_fun (congr_fun (hprod.symm.trans hinv) a) b
  rw [Matrix.one_apply, Matrix.sum_apply] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, gfdmWeights2D_def, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mulVec_mul_eq_mul_vecMulVec2D]

/-! ### 3. Polynomial Exactness and 2D `C³` Consistency Bounds (Remark 3.1) -/

@[simp]
theorem gfdmPartial2D_const (S : Star2D s) (a : Fin 5) (c : ℝ) :
    gfdmPartial2D S a c (fun _ ↦ c) = 0 := by
  rw [gfdmPartial2D_eq_sum_sub]
  simp

@[simp]
theorem gfdmDx2D_const (S : Star2D s) (c : ℝ) :
    gfdmDx2D S c (fun _ ↦ c) = 0 := by
  rw [gfdmDx2D_def, gfdmPartial2D_const]

@[simp]
theorem gfdmDy2D_const (S : Star2D s) (c : ℝ) :
    gfdmDy2D S c (fun _ ↦ c) = 0 := by
  rw [gfdmDy2D_def, gfdmPartial2D_const]

@[simp]
theorem gfdmLap2D_const (S : Star2D s) (c : ℝ) :
    gfdmLap2D S c (fun _ ↦ c) = 0 := by
  rw [gfdmLap2D_eq_sum_sub]
  simp

/-- Exact quadratic reproduction `gfdmPartial2D S a` on degree-2 polynomials in `(h_i, k_i)`. -/
theorem gfdmPartial2D_quadratic {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (a : Fin 5) (u₀ : ℝ) (d : Fin 5 → ℝ) :
    gfdmPartial2D S a u₀
        (fun i ↦ u₀ + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) =
      d a := by
  rw [gfdmPartial2D_eq_sum_sub]
  have hterm : ∀ i : Fin s,
      gfdmWeights2D S i a *
          (u₀ + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d - u₀) =
        ∑ b : Fin 5, d b *
          (gfdmWeights2D S i a * taylorVec2D (offsetX2D S i) (offsetY2D S i) b) := by
    intro i
    simp only [add_sub_cancel_left, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_gfdmWeights2D_mul_taylorVec2D hA a]
  simp

/-- Exactness of `gfdmDx2D` on quadratic polynomials. -/
theorem gfdmDx2D_quadratic {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (u₀ : ℝ) (d : Fin 5 → ℝ) :
    gfdmDx2D S u₀ (fun i ↦ u₀ + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) =
      d 0 := by
  rw [gfdmDx2D_def, gfdmPartial2D_quadratic hA 0 u₀ d]

/-- Exactness of `gfdmDy2D` on quadratic polynomials. -/
theorem gfdmDy2D_quadratic {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (u₀ : ℝ) (d : Fin 5 → ℝ) :
    gfdmDy2D S u₀ (fun i ↦ u₀ + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) =
      d 1 := by
  rw [gfdmDy2D_def, gfdmPartial2D_quadratic hA 1 u₀ d]

/-- Exactness of `gfdmLap2D` on quadratic polynomials. -/
theorem gfdmLap2D_quadratic {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (u₀ : ℝ) (d : Fin 5 → ℝ) :
    gfdmLap2D S u₀ (fun i ↦ u₀ + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) d) =
      d 2 + d 3 := by
  rw [gfdmLap2D_eq_add, gfdmPartial2D_quadratic hA 2 u₀ d, gfdmPartial2D_quadratic hA 3 u₀ d]

private lemma taylor2D_expansion_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (x δ : EuclideanSpace ℝ (Fin 2)) :
    u (x + δ) =
      u x +
        dotProduct (taylorVec2D (δ 0) (δ 1))
          ![partialX u x, partialY u x, partialXX u x, partialYY u x, partialXY u x] +
        ContDiff.taylorRemainder2 u x δ := by
  have hrem := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real u x δ
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ u) x (basisVec2D 0) (basisVec2D 1) =
      fderiv ℝ (fderiv ℝ u) x (basisVec2D 1) (basisVec2D 0) :=
    (hu.contDiffAt.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq _ _
  have hδ : δ = δ 0 • basisVec2D 0 + δ 1 • basisVec2D 1 := eq_coord_smul_basisVec2D δ
  have hf1 : fderiv ℝ u x δ = δ 0 * partialX u x + δ 1 * partialY u x := by
    conv_lhs => rw [hδ]
    simp only [map_add, map_smul, smul_eq_mul, partialX_def, partialY_def]
  have hf2 : fderiv ℝ (fderiv ℝ u) x δ δ =
      δ 0 ^ 2 * partialXX u x + δ 1 ^ 2 * partialYY u x +
        2 * (δ 0 * δ 1) * partialXY u x := by
    conv_lhs => rw [hδ]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [partialXX_eq_fderiv_two u x hdiff1, partialYY_eq_fderiv_two u x hdiff1,
      partialXY_eq_fderiv_two u x hdiff1, hsymm]
    ring
  rw [hf1, hf2] at hrem
  have hdot : dotProduct (taylorVec2D (δ 0) (δ 1))
      ![partialX u x, partialY u x, partialXX u x, partialYY u x, partialXY u x] =
      δ 0 * partialX u x + δ 1 * partialY u x +
        (1 / 2 : ℝ) * (δ 0 ^ 2 * partialXX u x + δ 1 ^ 2 * partialYY u x +
          2 * (δ 0 * δ 1) * partialXY u x) := by
    simp [dotProduct, Fin.sum_univ_five, taylorVec2D_def]
    ring
  rw [hdot]
  linarith

/-- Exact remainder representation for `gfdmPartial2D` on `C²` functions. -/
theorem gfdmPartial2D_sub_exact_eq_sum_rem {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (a : Fin 5) {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    gfdmPartial2D S a (u S.center) (fun i ↦ u (S.nodes i)) -
        ![partialX u S.center, partialY u S.center, partialXX u S.center,
          partialYY u S.center, partialXY u S.center] a =
      ∑ i : Fin s,
        gfdmWeights2D S i a * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center) := by
  let D5 : Fin 5 → ℝ :=
    ![partialX u S.center, partialY u S.center, partialXX u S.center,
      partialYY u S.center, partialXY u S.center]
  have hquad := gfdmPartial2D_quadratic hA a (u S.center) D5
  change gfdmPartial2D S a (u S.center) (fun i ↦ u (S.nodes i)) - D5 a = _
  rw [← hquad, gfdmPartial2D_eq_sum_sub, gfdmPartial2D_eq_sum_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htex := taylor2D_expansion_eq hu S.center (S.nodes i - S.center)
  have hnode : S.center + (S.nodes i - S.center) = S.nodes i := add_sub_cancel _ _
  have hdx : (S.nodes i - S.center) 0 = offsetX2D S i := by simp
  have hdy : (S.nodes i - S.center) 1 = offsetY2D S i := by simp
  rw [hnode, hdx, hdy] at htex
  rw [← mul_sub]
  congr 1
  linarith

/-- 2D GFDM `x`-derivative consistency bound on `C³` functions (Remark 3.1). -/
theorem abs_gfdmDx2D_sub_partialX_le {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ M₃) :
    |gfdmDx2D S (u S.center) (fun i ↦ u (S.nodes i)) - partialX u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 0| * ‖S.nodes i - S.center‖ ^ 3 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hex := gfdmPartial2D_sub_exact_eq_sum_rem hA 0 hu2
  change gfdmPartial2D S 0 (u S.center) (fun i ↦ u (S.nodes i)) - partialX u S.center = _ at hex
  rw [← gfdmDx2D_def] at hex
  rw [hex]
  calc
    |∑ i : Fin s,
        gfdmWeights2D S i 0 * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)|
        ≤ ∑ i : Fin s,
          |gfdmWeights2D S i 0 * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmWeights2D S i 0| *
            |ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmWeights2D S i 0| * ((M₃ / 6) * ‖S.nodes i - S.center‖ ^ 3) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le
        hu hM₃ S.center (S.nodes i - S.center)
      simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrem
    _ = (M₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 0| * ‖S.nodes i - S.center‖ ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- 2D GFDM `y`-derivative consistency bound on `C³` functions (Remark 3.1). -/
theorem abs_gfdmDy2D_sub_partialY_le {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ M₃) :
    |gfdmDy2D S (u S.center) (fun i ↦ u (S.nodes i)) - partialY u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 1| * ‖S.nodes i - S.center‖ ^ 3 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hex := gfdmPartial2D_sub_exact_eq_sum_rem hA 1 hu2
  change gfdmPartial2D S 1 (u S.center) (fun i ↦ u (S.nodes i)) - partialY u S.center = _ at hex
  rw [← gfdmDy2D_def] at hex
  rw [hex]
  calc
    |∑ i : Fin s,
        gfdmWeights2D S i 1 * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)|
        ≤ ∑ i : Fin s,
          |gfdmWeights2D S i 1 * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmWeights2D S i 1| *
            |ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmWeights2D S i 1| * ((M₃ / 6) * ‖S.nodes i - S.center‖ ^ 3) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le
        hu hM₃ S.center (S.nodes i - S.center)
      simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrem
    _ = (M₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 1| * ‖S.nodes i - S.center‖ ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact remainder representation for `gfdmLap2D` on `C²` functions. -/
theorem gfdmLap2D_sub_laplacian2D_eq_sum_rem {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    gfdmLap2D S (u S.center) (fun i ↦ u (S.nodes i)) - laplacian2D u S.center =
      ∑ i : Fin s,
        gfdmLapWeight2D S i * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center) := by
  have hex2 := gfdmPartial2D_sub_exact_eq_sum_rem hA 2 hu
  have hex3 := gfdmPartial2D_sub_exact_eq_sum_rem hA 3 hu
  change gfdmPartial2D S 2 _ _ - partialXX u S.center = _ at hex2
  change gfdmPartial2D S 3 _ _ - partialYY u S.center = _ at hex3
  rw [gfdmLap2D_eq_add, laplacian2D_def]
  calc
    gfdmPartial2D S 2 (u S.center) (fun i ↦ u (S.nodes i)) +
        gfdmPartial2D S 3 (u S.center) (fun i ↦ u (S.nodes i)) -
        (partialXX u S.center + partialYY u S.center)
        = (gfdmPartial2D S 2 (u S.center) (fun i ↦ u (S.nodes i)) - partialXX u S.center) +
          (gfdmPartial2D S 3 (u S.center) (fun i ↦ u (S.nodes i)) - partialYY u S.center) := by
      ring
    _ = ∑ i : Fin s,
          gfdmLapWeight2D S i * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center) := by
      rw [hex2, hex3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gfdmLapWeight2D_def, add_mul]

/-- 2D GFDM Laplacian consistency bound on `C³` functions (Remark 3.1). -/
theorem abs_gfdmLap2D_sub_laplacian2D_le {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ M₃) :
    |gfdmLap2D S (u S.center) (fun i ↦ u (S.nodes i)) - laplacian2D u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |gfdmLapWeight2D S i| * ‖S.nodes i - S.center‖ ^ 3 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  rw [gfdmLap2D_sub_laplacian2D_eq_sum_rem hA hu2]
  calc
    |∑ i : Fin s,
        gfdmLapWeight2D S i * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)|
        ≤ ∑ i : Fin s,
          |gfdmLapWeight2D S i * ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmLapWeight2D S i| *
            |ContDiff.taylorRemainder2 u S.center (S.nodes i - S.center)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmLapWeight2D S i| * ((M₃ / 6) * ‖S.nodes i - S.center‖ ^ 3) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le
        hu hM₃ S.center (S.nodes i - S.center)
      simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrem
    _ = (M₃ / 6) * ∑ i : Fin s, |gfdmLapWeight2D S i| * ‖S.nodes i - S.center‖ ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

end Stencil2D

end

end Papers.arxiv_2402_02197
