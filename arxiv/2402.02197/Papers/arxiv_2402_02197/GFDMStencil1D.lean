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
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Calculus.CubicTaylor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Generalized Finite Difference Method (GFDM) Weighted Least-Squares Stencil

Formalizes the 1D moving weighted least-squares derivative discretization from Section 2 and the
1D consistency estimate noted in Remark 3.1.

## Main declarations

* `Papers.arxiv_2402_02197.Star1D`: 1D GFDM star with center `x₀`, neighbor nodes `x_i`, and
  weights `w_i`.
* `Papers.arxiv_2402_02197.weightedQuadError1D`, `Papers.arxiv_2402_02197.normalMatrix1D`:
  weighted quadratic error functional `B(d)` and normal matrix `Λ = ∑ w_i^2 c_i c_iᵀ`.
* `Papers.arxiv_2402_02197.posDef_normalMatrix1D_iff`,
  `Papers.arxiv_2402_02197.posDef_normalMatrix1D_of_two_nodes`: positive-definiteness criterion
  for `Λ`.
* `Papers.arxiv_2402_02197.isMin_weightedQuadError1D_iff_normalEq`,
  `Papers.arxiv_2402_02197.isLeastSquaresSol_weightedDesignMatrix1D_iff`: equivalence between
  weighted least-squares minimization and the normal equations.
* `Papers.arxiv_2402_02197.gfdmWeights1D`, `Papers.arxiv_2402_02197.gfdmCenterWeight1D`,
  `Papers.arxiv_2402_02197.gfdmDx1D`, `Papers.arxiv_2402_02197.gfdmDxx1D`: explicit GFDM
  weights `λ_i`, `λ_0 = ∑ λ_i`, and derivative operators.
* `Papers.arxiv_2402_02197.gfdmDx1D_quadratic`, `Papers.arxiv_2402_02197.gfdmDxx1D_quadratic`,
  `Papers.arxiv_2402_02197.abs_gfdmDx1D_sub_deriv_le`,
  `Papers.arxiv_2402_02197.abs_gfdmDxx1D_sub_deriv_deriv_le`: exact quadratic reproduction and
  `C³` Taylor consistency bounds (Remark 3.1).

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 2 (`\label{discretizacion}`, lines 95–117): `Star1D`, `taylorVec1D`,
    `weightedQuadError1D`, `normalMatrix1D`, `gfdmWeights1D`, `gfdmCenterWeight1D`,
    `gfdmDx1D`, `gfdmDxx1D`.
  - Section 4 Remark 3.1 (lines 252–254): `abs_gfdmDx1D_sub_deriv_le`,
    `abs_gfdmDxx1D_sub_deriv_deriv_le`, `abs_gfdmDxx1D_sub_deriv_deriv_le_of_cubic_zero`.

## Formalization Notes

Line 105 omits the square on `w_i` in the definition of `Λ := ∑ w_i c_i c_iᵀ`; line 101 writes
`U_i` inside `d` instead of `U_0`. Both are corrected in `normalMatrix1D` and `gfdmDx1D`/`gfdmDxx1D`
(see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

open scoped Matrix

/-! ### 1. 1D Star Geometry, Taylor Vectors, and Normal Matrix -/

/-- A 1D GFDM star consisting of a center `center : ℝ`, `s` neighbor nodes `nodes : Fin s → ℝ`,
and node weights `weights : Fin s → ℝ`. -/
@[ext]
structure Star1D (s : ℕ) where
  /-- Center node `x₀`. -/
  center : ℝ
  /-- Neighbor nodes `x₁, ..., xₛ`. -/
  nodes : Fin s → ℝ
  /-- Moving least-squares weights `w₁, ..., wₛ`. -/
  weights : Fin s → ℝ

section Stencil1D

variable {s : ℕ}

/-- Spatial offset `h_i = x_i - x_0` of the `i`-th neighbor in `S`. -/
def offset1D (S : Star1D s) (i : Fin s) : ℝ :=
  S.nodes i - S.center

/-- Definitional characterization of `offset1D`. -/
theorem offset1D_def (S : Star1D s) (i : Fin s) :
    offset1D S i = S.nodes i - S.center := by
  rw [offset1D]

@[simp]
theorem offset1D_apply (S : Star1D s) (i : Fin s) :
    offset1D S i = S.nodes i - S.center := by
  rw [offset1D]

/-- 1D second-order Taylor basis vector `c(h) = (h, h² / 2)`. -/
def taylorVec1D (h : ℝ) : Fin 2 → ℝ :=
  ![h, h ^ 2 / 2]

/-- Definitional characterization of `taylorVec1D`. -/
theorem taylorVec1D_def (h : ℝ) :
    taylorVec1D h = ![h, h ^ 2 / 2] := by
  rw [taylorVec1D]

@[simp]
theorem taylorVec1D_zero (h : ℝ) : taylorVec1D h 0 = h := by
  rw [taylorVec1D_def]; rfl

@[simp]
theorem taylorVec1D_one (h : ℝ) : taylorVec1D h 1 = h ^ 2 / 2 := by
  rw [taylorVec1D_def]; rfl

/-- Unweighted `s × 2` Taylor design matrix `P` whose `i`-th row is `c_iᵀ`. -/
def designMatrix1D (S : Star1D s) : Matrix (Fin s) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ taylorVec1D (offset1D S i) j

/-- Definitional characterization of `designMatrix1D`. -/
theorem designMatrix1D_def (S : Star1D s) :
    designMatrix1D S = Matrix.of fun i j ↦ taylorVec1D (offset1D S i) j := by
  rw [designMatrix1D]

@[simp]
theorem designMatrix1D_apply (S : Star1D s) (i : Fin s) (j : Fin 2) :
    designMatrix1D S i j = taylorVec1D (offset1D S i) j := by
  rw [designMatrix1D_def, Matrix.of_apply]

/-- Weighted `s × 2` design matrix `W * P` with `i`-th row `w_i • c_iᵀ`. -/
def weightedDesignMatrix1D (S : Star1D s) : Matrix (Fin s) (Fin 2) ℝ :=
  Matrix.diagonal S.weights * designMatrix1D S

/-- Definitional characterization of `weightedDesignMatrix1D`. -/
theorem weightedDesignMatrix1D_def (S : Star1D s) :
    weightedDesignMatrix1D S = Matrix.diagonal S.weights * designMatrix1D S := by
  rw [weightedDesignMatrix1D]

@[simp]
theorem weightedDesignMatrix1D_apply (S : Star1D s) (i : Fin s) (j : Fin 2) :
    weightedDesignMatrix1D S i j = S.weights i * taylorVec1D (offset1D S i) j := by
  rw [weightedDesignMatrix1D_def, Matrix.diagonal_mul, designMatrix1D_apply]

/-- Weighted quadratic Taylor residual `B(d) = ∑ i, (u₀ - u i + c_i ⬝ᵥ d)^2 * w_i^2`. -/
def weightedQuadError1D (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) (d : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin s, (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) d) ^ 2 * S.weights i ^ 2

/-- Definitional characterization of `weightedQuadError1D`. -/
theorem weightedQuadError1D_def (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) (d : Fin 2 → ℝ) :
    weightedQuadError1D S u₀ u d =
      ∑ i : Fin s,
        (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) d) ^ 2 * S.weights i ^ 2 := by
  rw [weightedQuadError1D]

/-- Normal matrix `Λ = (W P)ᵀ (W P) = ∑ i, w_i^2 • (c_i c_iᵀ)` in `M₂(ℝ)`. -/
def normalMatrix1D (S : Star1D s) : Matrix (Fin 2) (Fin 2) ℝ :=
  (weightedDesignMatrix1D S)ᵀ * weightedDesignMatrix1D S

/-- Definitional characterization of `normalMatrix1D`. -/
theorem normalMatrix1D_def (S : Star1D s) :
    normalMatrix1D S = (weightedDesignMatrix1D S)ᵀ * weightedDesignMatrix1D S := by
  rw [normalMatrix1D]

/-- Rank-one sum formula `Λ = ∑ i, w_i^2 • (c_i ⊗ c_i)` matching Section 2. -/
theorem normalMatrix1D_eq_sum (S : Star1D s) :
    normalMatrix1D S =
      ∑ i : Fin s,
        (S.weights i ^ 2) •
          Matrix.vecMulVec (taylorVec1D (offset1D S i)) (taylorVec1D (offset1D S i)) := by
  ext a b
  rw [normalMatrix1D_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, weightedDesignMatrix1D_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  ring

/-- Right-hand side vector `∑ i, w_i^2 * (u_i - u_0) • c_i` of the 1D normal equations. -/
def rhsVec1D (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) : Fin 2 → ℝ :=
  ∑ i : Fin s, (S.weights i ^ 2 * (u i - u₀)) • taylorVec1D (offset1D S i)

/-- Definitional characterization of `rhsVec1D`. -/
theorem rhsVec1D_def (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    rhsVec1D S u₀ u =
      ∑ i : Fin s, (S.weights i ^ 2 * (u i - u₀)) • taylorVec1D (offset1D S i) := by
  rw [rhsVec1D]

private lemma smul_vecMulVec_mulVec1D (c : ℝ) (u d : Fin 2 → ℝ) :
    (c • Matrix.vecMulVec u u) *ᵥ d = (c * dotProduct u d) • u := by
  ext a
  simp only [Matrix.mulVec_apply, Matrix.row_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    dotProduct, smul_eq_mul, Pi.smul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Symmetry of the normal matrix `Λ`. -/
theorem isSymm_normalMatrix1D (S : Star1D s) : (normalMatrix1D S).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, normalMatrix1D_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, mul_comm]

/-- Quadratic form identity `d ⬝ᵥ Λ *ᵥ d = ∑ i, (w_i * (c_i ⬝ᵥ d))^2`. -/
theorem dotProduct_normalMatrix1D_mulVec (S : Star1D s) (d : Fin 2 → ℝ) :
    dotProduct d (normalMatrix1D S *ᵥ d) =
      ∑ i : Fin s, (S.weights i * dotProduct (taylorVec1D (offset1D S i)) d) ^ 2 := by
  rw [normalMatrix1D_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_vecMulVec_mulVec1D, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- Positive semidefiniteness of `Λ = (W P)ᵀ (W P)`. -/
theorem posSemidef_normalMatrix1D (S : Star1D s) : (normalMatrix1D S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using isSymm_normalMatrix1D S
  · simp only [star_trivial]
    rw [dotProduct_normalMatrix1D_mulVec]
    positivity

/-- `Λ` is positive definite iff no nonzero vector `d` is orthogonal to all weighted `c_i`. -/
theorem posDef_normalMatrix1D_iff (S : Star1D s) :
    (normalMatrix1D S).PosDef ↔
      ∀ d : Fin 2 → ℝ,
        (∀ i : Fin s, S.weights i * dotProduct (taylorVec1D (offset1D S i)) d = 0) → d = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ d hd
    by_contra hd0
    have hlt := hpos hd0
    have heq : star d ⬝ᵥ normalMatrix1D S *ᵥ d = 0 := by
      simp only [star_trivial]
      rw [dotProduct_normalMatrix1D_mulVec]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hd i, zero_pow two_ne_zero]
    linarith
  · intro hker
    refine ⟨isSymm_normalMatrix1D S, fun d hd ↦ ?_⟩
    simp only [star_trivial]
    rw [dotProduct_normalMatrix1D_mulVec]
    have hne : ∃ i : Fin s, S.weights i * dotProduct (taylorVec1D (offset1D S i)) d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (hker d hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ (S.weights i * dotProduct (taylorVec1D (offset1D S i)) d) ^ 2 :=
      fun i _ ↦ sq_nonneg _
    have hpos_i : 0 < (S.weights i₀ * dotProduct (taylorVec1D (offset1D S i₀)) d) ^ 2 :=
      sq_pos_of_ne_zero hi₀
    exact lt_of_lt_of_le hpos_i (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-- Geometric criterion: two distinct nonzero offsets with nonzero weights ensure `Λ.PosDef`. -/
theorem posDef_normalMatrix1D_of_two_nodes (S : Star1D s) {i j : Fin s}
    (hwi : S.weights i ≠ 0) (hwj : S.weights j ≠ 0)
    (hhi : offset1D S i ≠ 0) (hhj : offset1D S j ≠ 0)
    (hneq : offset1D S i ≠ offset1D S j) :
    (normalMatrix1D S).PosDef := by
  rw [posDef_normalMatrix1D_iff]
  intro d hd
  have h1 : dotProduct (taylorVec1D (offset1D S i)) d = 0 :=
    (mul_eq_zero.mp (hd i)).resolve_left hwi
  have h2 : dotProduct (taylorVec1D (offset1D S j)) d = 0 :=
    (mul_eq_zero.mp (hd j)).resolve_left hwj
  simp only [dotProduct, Fin.sum_univ_two, taylorVec1D_zero, taylorVec1D_one] at h1 h2
  have h1' : offset1D S i * (d 0 + (offset1D S i / 2) * d 1) = 0 := by linarith
  have h2' : offset1D S j * (d 0 + (offset1D S j / 2) * d 1) = 0 := by linarith
  have e1 : d 0 + (offset1D S i / 2) * d 1 = 0 := (mul_eq_zero.mp h1').resolve_left hhi
  have e2 : d 0 + (offset1D S j / 2) * d 1 = 0 := (mul_eq_zero.mp h2').resolve_left hhj
  have hdiff : ((offset1D S i - offset1D S j) / 2) * d 1 = 0 := by linarith
  have hne2 : (offset1D S i - offset1D S j) / 2 ≠ 0 := by
    apply div_ne_zero (sub_ne_zero.mpr hneq) (by norm_num)
  have hd1 : d 1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hne2
  have hd0 : d 0 = 0 := by rw [hd1] at e1; linarith
  ext k
  fin_cases k <;> assumption

/-! ### 2. Weighted Least-Squares Equivalence and Explicit Weights -/

/-- Exact quadratic expansion `B(d + δ) = B(d) + 2 δ ⬝ᵥ (Λ d - b) + δ ⬝ᵥ Λ δ`. -/
theorem weightedQuadError1D_add (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) (d δ : Fin 2 → ℝ) :
    weightedQuadError1D S u₀ u (d + δ) =
      weightedQuadError1D S u₀ u d +
        2 * dotProduct δ (normalMatrix1D S *ᵥ d - rhsVec1D S u₀ u) +
        dotProduct δ (normalMatrix1D S *ᵥ δ) := by
  have hlin : ∀ i : Fin s,
      (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) (d + δ)) ^ 2 * S.weights i ^ 2 =
        (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) d) ^ 2 * S.weights i ^ 2 +
          2 * (S.weights i ^ 2 * (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) d) *
            dotProduct (taylorVec1D (offset1D S i)) δ) +
          (S.weights i * dotProduct (taylorVec1D (offset1D S i)) δ) ^ 2 := by
    intro i
    rw [dotProduct_add]
    ring
  rw [weightedQuadError1D_def]
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← weightedQuadError1D_def, ← dotProduct_normalMatrix1D_mulVec]
  congr 1
  congr 1
  rw [dotProduct_sub, normalMatrix1D_eq_sum, Matrix.sum_mulVec, rhsVec1D_def,
    dotProduct_sum, dotProduct_sum]
  have hcross : ∑ i : Fin s,
      S.weights i ^ 2 * (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) d) *
        dotProduct (taylorVec1D (offset1D S i)) δ =
      (∑ x : Fin s, dotProduct δ
        ((S.weights x ^ 2 • Matrix.vecMulVec (taylorVec1D (offset1D S x))
          (taylorVec1D (offset1D S x))) *ᵥ d)) -
      ∑ x : Fin s, dotProduct δ
        ((S.weights x ^ 2 * (u x - u₀)) • taylorVec1D (offset1D S x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := smul_vecMulVec_mulVec1D (S.weights i ^ 2) (taylorVec1D (offset1D S i)) d
    rw [hm, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm δ]
    ring
  rw [hcross]

/-- Minimization of `B(d)` is equivalent to the normal equations `Λ d = rhsVec1D`. -/
theorem isMin_weightedQuadError1D_iff_normalEq (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ)
    (d : Fin 2 → ℝ) :
    (∀ y : Fin 2 → ℝ, weightedQuadError1D S u₀ u d ≤ weightedQuadError1D S u₀ u y) ↔
      normalMatrix1D S *ᵥ d = rhsVec1D S u₀ u := by
  constructor
  · intro hmin
    let r : Fin 2 → ℝ := normalMatrix1D S *ᵥ d - rhsVec1D S u₀ u
    have hq : ∀ t : ℝ,
        0 ≤ 2 * t * dotProduct r r + t ^ 2 * dotProduct r (normalMatrix1D S *ᵥ r) := by
      intro t
      have hle := hmin (d + t • r)
      rw [weightedQuadError1D_add] at hle
      have hr1 : dotProduct (t • r) r = t * dotProduct r r := by
        rw [smul_dotProduct, smul_eq_mul]
      have hr2 : dotProduct (t • r) (normalMatrix1D S *ᵥ (t • r)) =
          t ^ 2 * dotProduct r (normalMatrix1D S *ᵥ r) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      change weightedQuadError1D S u₀ u d ≤ weightedQuadError1D S u₀ u d +
        2 * dotProduct (t • r) r + dotProduct (t • r) (normalMatrix1D S *ᵥ (t • r)) at hle
      rw [hr1, hr2] at hle
      linarith
    have hr_dot : dotProduct r r = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct r r := by
        have hsum : 0 ≤ dotProduct r r := by
          simp only [dotProduct]
          exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (r k)
        exact lt_of_le_of_ne hsum (Ne.symm hne)
      let B : ℝ := dotProduct r (normalMatrix1D S *ᵥ r)
      have hB : 0 ≤ B := by
        simpa [B] using (posSemidef_normalMatrix1D S).dotProduct_mulVec_nonneg r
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
      have hsum0 : ∑ j : Fin 2, r j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hr_dot
      have hterm0 : r k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (r j)).mp hsum0 k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hterm0
    exact sub_eq_zero.mp hr_zero
  · intro heq y
    have hy : y = d + (y - d) := by abel
    rw [hy, weightedQuadError1D_add, heq, sub_self, dotProduct_zero, mul_zero, add_zero]
    have hpsd := (posSemidef_normalMatrix1D S).dotProduct_mulVec_nonneg (y - d)
    simp only [star_trivial] at hpsd
    linarith

/-- Bridge to `Matrix.IsLeastSquaresSol` from `PaperLib`: `weightedQuadError1D` is the
squared Euclidean residual of `weightedDesignMatrix1D`. -/
theorem isLeastSquaresSol_weightedDesignMatrix1D_iff (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ)
    (d : Fin 2 → ℝ) :
    (weightedDesignMatrix1D S).IsLeastSquaresSol
        (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀)) (WithLp.toLp 2 d) ↔
      ∀ y : Fin 2 → ℝ, weightedQuadError1D S u₀ u d ≤ weightedQuadError1D S u₀ u y := by
  have hnorm : ∀ z : Fin 2 → ℝ,
      ‖(weightedDesignMatrix1D S).toEuclideanLin (WithLp.toLp 2 z) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 =
        weightedQuadError1D S u₀ u z := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq, weightedQuadError1D_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((weightedDesignMatrix1D S).toEuclideanLin (WithLp.toLp 2 z) -
        (WithLp.toLp 2 fun j ↦ S.weights j * (u j - u₀))) i =
        S.weights i * (u₀ - u i + dotProduct (taylorVec1D (offset1D S i)) z) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [PiLp.sub_apply]
      rw [Matrix.mulVec_apply]
      have hrow : (weightedDesignMatrix1D S).row i ⬝ᵥ z =
          S.weights i * dotProduct (taylorVec1D (offset1D S i)) z := by
        simp only [dotProduct, Matrix.row_apply, weightedDesignMatrix1D_apply, mul_assoc]
        rw [← Finset.mul_sum]
      rw [hrow]
      ring
    rw [hcoord]
    ring
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro h y
    have hle := h (WithLp.toLp 2 y)
    have hsq : ‖(weightedDesignMatrix1D S).toEuclideanLin (WithLp.toLp 2 d) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 ≤
        ‖(weightedDesignMatrix1D S).toEuclideanLin (WithLp.toLp 2 y) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [hnorm d, hnorm y] at hsq
  · intro h y
    have hle := h y.ofLp
    have hsq : ‖(weightedDesignMatrix1D S).toEuclideanLin (WithLp.toLp 2 d) -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 ≤
        ‖(weightedDesignMatrix1D S).toEuclideanLin y -
          (WithLp.toLp 2 fun i ↦ S.weights i * (u i - u₀))‖ ^ 2 := by
      have hy : y = WithLp.toLp 2 y.ofLp := rfl
      rw [hy, hnorm d, hnorm y.ofLp]
      exact hle
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- 1D GFDM neighbor weight vectors `λ_i = w_i^2 Λ⁻¹ c_i`. -/
def gfdmWeights1D (S : Star1D s) (i : Fin s) : Fin 2 → ℝ :=
  (S.weights i ^ 2) • ((normalMatrix1D S)⁻¹ *ᵥ taylorVec1D (offset1D S i))

/-- Definitional characterization of `gfdmWeights1D`. -/
theorem gfdmWeights1D_def (S : Star1D s) (i : Fin s) :
    gfdmWeights1D S i =
      (S.weights i ^ 2) • ((normalMatrix1D S)⁻¹ *ᵥ taylorVec1D (offset1D S i)) := by
  rw [gfdmWeights1D]

/-- 1D GFDM center weight vector `λ_0 = ∑ i, λ_i`. -/
def gfdmCenterWeight1D (S : Star1D s) : Fin 2 → ℝ :=
  ∑ i : Fin s, gfdmWeights1D S i

/-- Definitional characterization of `gfdmCenterWeight1D`. -/
theorem gfdmCenterWeight1D_def (S : Star1D s) :
    gfdmCenterWeight1D S = ∑ i : Fin s, gfdmWeights1D S i := by
  rw [gfdmCenterWeight1D]

/-- 1D GFDM first-derivative approximation `-λ_{01} u₀ + ∑ i, λ_{i1} u_i`. -/
def gfdmDx1D (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  -(gfdmCenterWeight1D S 0) * u₀ + ∑ i : Fin s, gfdmWeights1D S i 0 * u i

/-- Definitional characterization of `gfdmDx1D`. -/
theorem gfdmDx1D_def (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDx1D S u₀ u =
      -(gfdmCenterWeight1D S 0) * u₀ + ∑ i : Fin s, gfdmWeights1D S i 0 * u i := by
  rw [gfdmDx1D]

/-- 1D GFDM second-derivative approximation `-λ_{02} u₀ + ∑ i, λ_{i2} u_i`. -/
def gfdmDxx1D (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) : ℝ :=
  -(gfdmCenterWeight1D S 1) * u₀ + ∑ i : Fin s, gfdmWeights1D S i 1 * u i

/-- Definitional characterization of `gfdmDxx1D`. -/
theorem gfdmDxx1D_def (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDxx1D S u₀ u =
      -(gfdmCenterWeight1D S 1) * u₀ + ∑ i : Fin s, gfdmWeights1D S i 1 * u i := by
  rw [gfdmDxx1D]

/-- Algebraic difference identity `gfdmDx1D = ∑ i, λ_{i1} (u_i - u_0)`. -/
theorem gfdmDx1D_eq_sum_sub (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDx1D S u₀ u = ∑ i : Fin s, gfdmWeights1D S i 0 * (u i - u₀) := by
  rw [gfdmDx1D_def, gfdmCenterWeight1D_def, Finset.sum_apply, neg_mul, Finset.sum_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ u₀]
  ring

/-- Algebraic difference identity `gfdmDxx1D = ∑ i, λ_{i2} (u_i - u_0)`. -/
theorem gfdmDxx1D_eq_sum_sub (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    gfdmDxx1D S u₀ u = ∑ i : Fin s, gfdmWeights1D S i 1 * (u i - u₀) := by
  rw [gfdmDxx1D_def, gfdmCenterWeight1D_def, Finset.sum_apply, neg_mul, Finset.sum_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ u₀]
  ring

/-- Vector identity `![gfdmDx1D, gfdmDxx1D] = Λ⁻¹ *ᵥ rhsVec1D`. -/
theorem gfdmDerivVec1D_eq_inv_mulVec (S : Star1D s) (u₀ : ℝ) (u : Fin s → ℝ) :
    ![gfdmDx1D S u₀ u, gfdmDxx1D S u₀ u] = (normalMatrix1D S)⁻¹ *ᵥ rhsVec1D S u₀ u := by
  rw [rhsVec1D_def, Matrix.mulVec_sum]
  ext k
  rw [Finset.sum_apply]
  fin_cases k
  · change gfdmDx1D S u₀ u = ∑ i : Fin s,
      ((normalMatrix1D S)⁻¹ *ᵥ
        ((S.weights i ^ 2 * (u i - u₀)) • taylorVec1D (offset1D S i))) 0
    simp only [gfdmDx1D_eq_sum_sub, gfdmWeights1D_def, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · change gfdmDxx1D S u₀ u = ∑ i : Fin s,
      ((normalMatrix1D S)⁻¹ *ᵥ
        ((S.weights i ^ 2 * (u i - u₀)) • taylorVec1D (offset1D S i))) 1
    simp only [gfdmDxx1D_eq_sum_sub, gfdmWeights1D_def, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `Λ.PosDef`, `![gfdmDx1D, gfdmDxx1D]` is the unique global minimizer of `B(d)`. -/
theorem isMin_weightedQuadError1D_gfdmDerivVec1D {S : Star1D s}
    (hΛ : (normalMatrix1D S).PosDef) (u₀ : ℝ) (u : Fin s → ℝ) :
    (∀ y : Fin 2 → ℝ,
      weightedQuadError1D S u₀ u ![gfdmDx1D S u₀ u, gfdmDxx1D S u₀ u] ≤
        weightedQuadError1D S u₀ u y) ∧
    (∀ y : Fin 2 → ℝ,
      (∀ z, weightedQuadError1D S u₀ u y ≤ weightedQuadError1D S u₀ u z) →
        y = ![gfdmDx1D S u₀ u, gfdmDxx1D S u₀ u]) := by
  have hunit : IsUnit (normalMatrix1D S).det := IsUnit.mk0 _ hΛ.det_pos.ne'
  have hsol : normalMatrix1D S *ᵥ ![gfdmDx1D S u₀ u, gfdmDxx1D S u₀ u] = rhsVec1D S u₀ u := by
    rw [gfdmDerivVec1D_eq_inv_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  refine ⟨(isMin_weightedQuadError1D_iff_normalEq S u₀ u _).mpr hsol, fun y hy ↦ ?_⟩
  have hy_eq := (isMin_weightedQuadError1D_iff_normalEq S u₀ u y).mp hy
  have hdiff : normalMatrix1D S *ᵥ (y - ![gfdmDx1D S u₀ u, gfdmDxx1D S u₀ u]) = 0 := by
    rw [Matrix.mulVec_sub, hy_eq, hsol, sub_self]
  exact sub_eq_zero.mp (hΛ.mulVec_injective (by simpa using hdiff))

private lemma mulVec_mul_eq_mul_vecMulVec1D (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) (a b : Fin 2) :
    (M *ᵥ u) a * u b = (M * Matrix.vecMulVec u u) a b := by
  rw [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.row_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Moment identity `∑ i, λ_{i a} c_{i b} = δ_{a b}` when `Λ.PosDef`. -/
theorem sum_gfdmWeights1D_mul_taylorVec1D {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    (a b : Fin 2) :
    ∑ i : Fin s, gfdmWeights1D S i a * taylorVec1D (offset1D S i) b = if a = b then 1 else 0 := by
  have hunit : IsUnit (normalMatrix1D S).det := IsUnit.mk0 _ hΛ.det_pos.ne'
  have hinv : (normalMatrix1D S)⁻¹ * normalMatrix1D S = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hprod : (normalMatrix1D S)⁻¹ * normalMatrix1D S =
      ∑ i : Fin s, (S.weights i ^ 2) • ((normalMatrix1D S)⁻¹ *
        Matrix.vecMulVec (taylorVec1D (offset1D S i)) (taylorVec1D (offset1D S i))) := by
    conv_lhs => enter [2]; rw [normalMatrix1D_eq_sum]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul]
  have hent := congr_fun (congr_fun (hprod.symm.trans hinv) a) b
  rw [Matrix.one_apply, Matrix.sum_apply] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, gfdmWeights1D_def, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mulVec_mul_eq_mul_vecMulVec1D]

/-! ### 3. Polynomial Exactness and 1D Taylor Consistency (Remark 3.1) -/

/-- Exact vanishing of 1D GFDM first derivative on constant functions. -/
@[simp]
theorem gfdmDx1D_const (S : Star1D s) (c : ℝ) :
    gfdmDx1D S c (fun _ ↦ c) = 0 := by
  rw [gfdmDx1D_eq_sum_sub]
  simp

/-- Exact vanishing of 1D GFDM second derivative on constant functions. -/
@[simp]
theorem gfdmDxx1D_const (S : Star1D s) (c : ℝ) :
    gfdmDxx1D S c (fun _ ↦ c) = 0 := by
  rw [gfdmDxx1D_eq_sum_sub]
  simp

/-- Exact reproduction of `a₁` on quadratic data `u_i - u_0 = a₁ h_i + (a₂ / 2) h_i^2`. -/
theorem gfdmDx1D_quadratic {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    (u₀ a₁ a₂ : ℝ) :
    gfdmDx1D S u₀ (fun i ↦ u₀ + a₁ * offset1D S i + a₂ * (offset1D S i) ^ 2 / 2) = a₁ := by
  rw [gfdmDx1D_eq_sum_sub]
  have hterm : ∀ i : Fin s,
      gfdmWeights1D S i 0 * (u₀ + a₁ * offset1D S i + a₂ * offset1D S i ^ 2 / 2 - u₀) =
        a₁ * (gfdmWeights1D S i 0 * taylorVec1D (offset1D S i) 0) +
          a₂ * (gfdmWeights1D S i 0 * taylorVec1D (offset1D S i) 1) := by
    intro i
    simp only [taylorVec1D_zero, taylorVec1D_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_gfdmWeights1D_mul_taylorVec1D hΛ 0 0, sum_gfdmWeights1D_mul_taylorVec1D hΛ 0 1]
  simp

/-- Exact reproduction of `a₂` on quadratic data `u_i - u_0 = a₁ h_i + (a₂ / 2) h_i^2`. -/
theorem gfdmDxx1D_quadratic {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    (u₀ a₁ a₂ : ℝ) :
    gfdmDxx1D S u₀ (fun i ↦ u₀ + a₁ * offset1D S i + a₂ * (offset1D S i) ^ 2 / 2) = a₂ := by
  rw [gfdmDxx1D_eq_sum_sub]
  have hterm : ∀ i : Fin s,
      gfdmWeights1D S i 1 * (u₀ + a₁ * offset1D S i + a₂ * offset1D S i ^ 2 / 2 - u₀) =
        a₁ * (gfdmWeights1D S i 1 * taylorVec1D (offset1D S i) 0) +
          a₂ * (gfdmWeights1D S i 1 * taylorVec1D (offset1D S i) 1) := by
    intro i
    simp only [taylorVec1D_zero, taylorVec1D_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_gfdmWeights1D_mul_taylorVec1D hΛ 1 0, sum_gfdmWeights1D_mul_taylorVec1D hΛ 1 1]
  simp

private lemma fderiv_real_apply (u : ℝ → ℝ) (x h : ℝ) :
    fderiv ℝ u x h = deriv u x * h := by
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

private lemma fderiv2_real_apply (u : ℝ → ℝ) (x h : ℝ) :
    fderiv ℝ (fderiv ℝ u) x h h = deriv (deriv u) x * h ^ 2 := by
  have hfd : fderiv ℝ u = fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u z) := by
    ext z
    simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  by_cases hd : DifferentiableAt ℝ (deriv u) x
  · rw [hfd]
    have hsmul : HasFDerivAt
        (fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u z))
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp
          (fderiv ℝ (deriv u) x)) x :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.comp
        x hd.hasFDerivAt
    rw [hsmul.fderiv]
    simp [fderiv_eq_smul_deriv, smul_eq_mul]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (fderiv ℝ u) x := by
      intro hdiff
      apply hd
      have hev : deriv u = fun z ↦ (fderiv ℝ u z) 1 := by
        ext z
        simp [fderiv_eq_smul_deriv]
      rw [hev]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp x hdiff
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
    simp

/-- Exact remainder representation for 1D GFDM first derivatives on smooth functions. -/
theorem gfdmDx1D_sub_deriv_eq_sum_rem {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    (u : ℝ → ℝ) :
    gfdmDx1D S (u S.center) (fun i ↦ u (S.nodes i)) - deriv u S.center =
      ∑ i : Fin s, gfdmWeights1D S i 0 *
        ContDiff.taylorRemainder2 u S.center (offset1D S i) := by
  have hquad := gfdmDx1D_quadratic hΛ (u S.center) (deriv u S.center) (deriv (deriv u) S.center)
  rw [← hquad, gfdmDx1D_eq_sum_sub, gfdmDx1D_eq_sum_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real u S.center
    (offset1D S i)
  have hnode : S.center + offset1D S i = S.nodes i := by
    rw [offset1D_def]
    ring
  rw [hnode, fderiv_real_apply, fderiv2_real_apply] at hrem
  rw [← mul_sub]
  congr 1
  linarith

/-- Exact remainder representation for 1D GFDM second derivatives on smooth functions. -/
theorem gfdmDxx1D_sub_deriv_deriv_eq_sum_rem {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    (u : ℝ → ℝ) :
    gfdmDxx1D S (u S.center) (fun i ↦ u (S.nodes i)) - deriv (deriv u) S.center =
      ∑ i : Fin s, gfdmWeights1D S i 1 *
        ContDiff.taylorRemainder2 u S.center (offset1D S i) := by
  have hquad := gfdmDxx1D_quadratic hΛ (u S.center) (deriv u S.center) (deriv (deriv u) S.center)
  rw [← hquad, gfdmDxx1D_eq_sum_sub, gfdmDxx1D_eq_sum_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real u S.center
    (offset1D S i)
  have hnode : S.center + offset1D S i = S.nodes i := by
    rw [offset1D_def]
    ring
  rw [hnode, fderiv_real_apply, fderiv2_real_apply] at hrem
  rw [← mul_sub]
  congr 1
  linarith

private lemma norm_fderiv3_real_le_of_deriv3_le {u : ℝ → ℝ} {M₃ : ℝ}
    (hM₃ : ∀ z : ℝ, |deriv (deriv (deriv u)) z| ≤ M₃) (z : ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ M₃ := by
  rw [ContDiff.norm_fderiv_three_eq_norm_iteratedFDeriv,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  simpa [Function.iterate_succ_apply', Real.norm_eq_abs] using hM₃ z

private lemma norm_fderiv4_real_le_of_deriv4_le {u : ℝ → ℝ} {M₄ : ℝ}
    (hM₄ : ∀ z : ℝ, |deriv (deriv (deriv (deriv u))) z| ≤ M₄) (z : ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) z‖ ≤ M₄ := by
  rw [ContDiff.norm_fderiv_four_eq_norm_iteratedFDeriv,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  simpa [Function.iterate_succ_apply', Real.norm_eq_abs] using hM₄ z

/-- 1D GFDM first-derivative consistency bound on `C³` functions (Remark 3.1). -/
theorem abs_gfdmDx1D_sub_deriv_le {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    {u : ℝ → ℝ} {M₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ z : ℝ, |deriv (deriv (deriv u)) z| ≤ M₃) :
    |gfdmDx1D S (u S.center) (fun i ↦ u (S.nodes i)) - deriv u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |gfdmWeights1D S i 0| * |offset1D S i| ^ 3 := by
  rw [gfdmDx1D_sub_deriv_eq_sum_rem hΛ u]
  calc
    |∑ i : Fin s, gfdmWeights1D S i 0 * ContDiff.taylorRemainder2 u S.center (offset1D S i)|
        ≤ ∑ i : Fin s,
          |gfdmWeights1D S i 0 * ContDiff.taylorRemainder2 u S.center (offset1D S i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmWeights1D S i 0| * |ContDiff.taylorRemainder2 u S.center (offset1D S i)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmWeights1D S i 0| * ((M₃ / 6) * |offset1D S i| ^ 3) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le
        (E := ℝ) (F := ℝ) hu (norm_fderiv3_real_le_of_deriv3_le hM₃) S.center (offset1D S i)
      simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrem
    _ = (M₃ / 6) * ∑ i : Fin s, |gfdmWeights1D S i 0| * |offset1D S i| ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- 1D GFDM second-derivative consistency bound on `C³` functions (Remark 3.1). -/
theorem abs_gfdmDxx1D_sub_deriv_deriv_le {S : Star1D s} (hΛ : (normalMatrix1D S).PosDef)
    {u : ℝ → ℝ} {M₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hM₃ : ∀ z : ℝ, |deriv (deriv (deriv u)) z| ≤ M₃) :
    |gfdmDxx1D S (u S.center) (fun i ↦ u (S.nodes i)) - deriv (deriv u) S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |gfdmWeights1D S i 1| * |offset1D S i| ^ 3 := by
  rw [gfdmDxx1D_sub_deriv_deriv_eq_sum_rem hΛ u]
  calc
    |∑ i : Fin s, gfdmWeights1D S i 1 * ContDiff.taylorRemainder2 u S.center (offset1D S i)|
        ≤ ∑ i : Fin s,
          |gfdmWeights1D S i 1 * ContDiff.taylorRemainder2 u S.center (offset1D S i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmWeights1D S i 1| * |ContDiff.taylorRemainder2 u S.center (offset1D S i)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmWeights1D S i 1| * ((M₃ / 6) * |offset1D S i| ^ 3) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le
        (E := ℝ) (F := ℝ) hu (norm_fderiv3_real_le_of_deriv3_le hM₃) S.center (offset1D S i)
      simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrem
    _ = (M₃ / 6) * ∑ i : Fin s, |gfdmWeights1D S i 1| * |offset1D S i| ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When the third-moment cancellation `∑ i, λ_{i 2} h_i^3 = 0` holds (e.g., on symmetric stars),
the 1D GFDM second-derivative error on `C⁴` functions achieves fourth-order remainder
cancellation `O(h_i^2)` matching equation `(\ref{discretizacion})`. -/
theorem abs_gfdmDxx1D_sub_deriv_deriv_le_of_cubic_zero {S : Star1D s}
    (hΛ : (normalMatrix1D S).PosDef)
    (hcubic : ∑ i : Fin s, gfdmWeights1D S i 1 * offset1D S i ^ 3 = 0)
    {u : ℝ → ℝ} {M₄ : ℝ} (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ z : ℝ, |deriv (deriv (deriv (deriv u))) z| ≤ M₄) :
    |gfdmDxx1D S (u S.center) (fun i ↦ u (S.nodes i)) - deriv (deriv u) S.center| ≤
      (M₄ / 24) * ∑ i : Fin s, |gfdmWeights1D S i 1| * |offset1D S i| ^ 4 := by
  rw [gfdmDxx1D_sub_deriv_deriv_eq_sum_rem hΛ u]
  have hsplit : ∑ i : Fin s, gfdmWeights1D S i 1 *
        ContDiff.taylorRemainder2 u S.center (offset1D S i) =
      ∑ i : Fin s, gfdmWeights1D S i 1 *
        ContDiff.taylorRemainder3 u S.center (offset1D S i) := by
    have hterm : ∀ i : Fin s,
        gfdmWeights1D S i 1 * ContDiff.taylorRemainder2 u S.center (offset1D S i) =
          (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) S.center 1 1 1 *
            (gfdmWeights1D S i 1 * offset1D S i ^ 3) +
          gfdmWeights1D S i 1 * ContDiff.taylorRemainder3 u S.center (offset1D S i) := by
      intro i
      rw [ContDiff.taylorRemainder2_eq_sixth_fderiv_three_add_taylorRemainder3, smul_eq_mul]
      have hlin3 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) S.center (offset1D S i) (offset1D S i)
          (offset1D S i) =
          offset1D S i ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ u)) S.center 1 1 1 := by
        let T := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) S.center
        have hc : ∀ c : ℝ, c = c • (1 : ℝ) := fun c ↦ (mul_one c).symm
        have h1 : T (offset1D S i) = offset1D S i • T 1 := by
          conv_lhs => rw [hc (offset1D S i)]
          exact T.map_smul (offset1D S i) 1
        have h2 : T (offset1D S i) (offset1D S i) = offset1D S i ^ 2 • T 1 1 := by
          rw [h1, smul_apply]
          conv_lhs => enter [2]; rw [hc (offset1D S i)]
          rw [(T 1).map_smul, smul_smul, ← sq]
        change T (offset1D S i) (offset1D S i) (offset1D S i) = offset1D S i ^ 3 * T 1 1 1
        rw [h2, smul_apply]
        conv_lhs => enter [2]; rw [hc (offset1D S i)]
        rw [(T 1 1).map_smul]
        simp only [smul_eq_mul]
        ring
      rw [hlin3]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcubic, mul_zero, zero_add]
  rw [hsplit]
  calc
    |∑ i : Fin s, gfdmWeights1D S i 1 * ContDiff.taylorRemainder3 u S.center (offset1D S i)|
        ≤ ∑ i : Fin s,
          |gfdmWeights1D S i 1 * ContDiff.taylorRemainder3 u S.center (offset1D S i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s,
          |gfdmWeights1D S i 1| * |ContDiff.taylorRemainder3 u S.center (offset1D S i)| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |gfdmWeights1D S i 1| * ((M₄ / 24) * |offset1D S i| ^ 4) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := ContDiff.norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le
        (E := ℝ) (F := ℝ) hu (x := S.center) (h := offset1D S i) (M := M₄)
        (fun s _ ↦ norm_fderiv4_real_le_of_deriv4_le hM₄ (S.center + s • offset1D S i))
      simpa [Real.norm_eq_abs] using hrem
    _ = (M₄ / 24) * ∑ i : Fin s, |gfdmWeights1D S i 1| * |offset1D S i| ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

end Stencil1D

end

end Papers.arxiv_2402_02197
