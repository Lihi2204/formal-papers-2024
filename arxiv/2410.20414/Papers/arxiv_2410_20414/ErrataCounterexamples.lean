module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Xiong, "Skew-Hom-Lie algebras in
   Semi-Euclidean spaces", arXiv:2410.20414 (v1), https://arxiv.org/abs/2410.20414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20414.SemiEuclidean
public import Papers.arxiv_2410_20414.Representation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Boundary Refinements for Source Discrepancies

Formal counterexamples and boundary refinements documenting the minor statement discrepancies
recorded in `README.md#formalization-notes` for Zhen Xiong, *"Skew-Hom-Lie algebras in
Semi-Euclidean spaces"* (`arXiv:2410.20414v1`).

## Main declarations

- `Papers.arxiv_2410_20414.gl2HomLieAlgebraOfTwistSqEqNegOne`: for `V = Fin 2 → ℝ` and any
  `α : Module.End ℝ (Fin 2 → ℝ)` with `α * α = -1`, `(Module.End ℝ (Fin 2 → ℝ), [·, ·]_α, Ad_α^2)`
  forms a multiplicative Hom-Lie algebra.
- `Papers.arxiv_2410_20414.exists_gl2SkewBracket_ne_zero`: exhibits `α : Module.End ℝ (Fin 2 → ℝ)`
  with `α * α = -1` for which `gl2HomLieAlgebraOfTwistSqEqNegOne α hα` is non-abelian
  (`[·, ·]_α ≠ 0`).
- `Papers.arxiv_2410_20414.exists_gl4HomJacobi_ne_zero`: exhibits
  `α, A, B, C : Module.End ℝ (Fin 4 → ℝ)` with `α * α = -1` for which
  `[[B, C]_α, Ad_α^2 A]_α + [[C, A]_α, Ad_α^2 B]_α + [[A, B]_α, Ad_α^2 C]_α ≠ 0`.
- `Papers.arxiv_2410_20414.bracketTheta_omitted_term_witness`: confirms that `[x, y]_θ` differs
  from the simplified scalar formula in Section 4 by the skew-symmetric contribution
  `![2 * θ * (x 2 * y 1 - x 1 * y 2), 0, 0, 2 * θ * (x 2 * y 1 - x 1 * y 2)]`, which is nonzero at
  `θ = 1`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 2, Remark 2.6 (L407–416) — `gl2HomLieAlgebraOfTwistSqEqNegOne`,
    `exists_gl2SkewBracket_ne_zero`, `exists_gl4HomJacobi_ne_zero`
  - Section 4, displayed formula (L607) — `bracketTheta_omitted_term_witness`
-/

public section

namespace Papers.arxiv_2410_20414

open Matrix

/-! ### 1. Dimension Analysis of `(𝔤𝔩(V), [·, ·]_α, Ad_α^2)` -/

private theorem gl2_homJacobi (α : Module.End ℝ (Fin 2 → ℝ)) (hα : α * α = -1)
    (A B C : Module.End ℝ (Fin 2 → ℝ)) :
    glSkewBracket α (glSkewBracket α B C) ((adAlpha α).comp (adAlpha α) A) +
      glSkewBracket α (glSkewBracket α C A) ((adAlpha α).comp (adAlpha α) B) +
      glSkewBracket α (glSkewBracket α A B) ((adAlpha α).comp (adAlpha α) C) = 0 := by
  let e : Module.End ℝ (Fin 2 → ℝ) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrixAlgEquiv'
  change glSkewBracket α (glSkewBracket α B C) (adAlpha α (adAlpha α A)) +
    glSkewBracket α (glSkewBracket α C A) (adAlpha α (adAlpha α B)) +
    glSkewBracket α (glSkewBracket α A B) (adAlpha α (adAlpha α C)) = 0
  rw [glSkewBracket_adAlpha_sq hα B C A, glSkewBracket_adAlpha_sq hα C A B,
    glSkewBracket_adAlpha_sq hα A B C]
  apply e.injective
  simp only [map_add, map_sub, map_mul, map_zero]
  set M := e α
  have hM2 : M * M = -1 := by
    have h := congrArg e hα
    simpa [map_mul, map_neg, map_one, M] using h
  have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM2 0) 0
  have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM2 0) 1
  have htr : M 0 0 + M 1 1 = 0 := by
    by_cases h01z : M 0 1 = 0
    · have h00' : M 0 0 * M 0 0 = -1 := by simpa [h01z] using h00
      have hpos : 0 ≤ M 0 0 ^ 2 := sq_nonneg (M 0 0)
      linarith [show M 0 0 ^ 2 = M 0 0 * M 0 0 by ring]
    · exact mul_left_cancel₀ h01z (by linear_combination h01)
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.zero_apply, Fin.sum_univ_two, h11]
      ring

/-- For `V = Fin 2 → ℝ` and any `α : Module.End ℝ (Fin 2 → ℝ)` satisfying `α * α = -1`,
`(Module.End ℝ (Fin 2 → ℝ), [·, ·]_α, Ad_α^2)` is a multiplicative Hom-Lie algebra. -/
noncomputable def gl2HomLieAlgebraOfTwistSqEqNegOne
    (α : Module.End ℝ (Fin 2 → ℝ)) (hα : α * α = -1) :
    HomLieAlgebra ℝ (Module.End ℝ (Fin 2 → ℝ)) where
  twist := (adAlpha α).comp (adAlpha α)
  bracket := glSkewBracket α
  bracket_self' A := sub_self _
  map_bracket' A B := by
    simp only [LinearMap.comp_apply, adAlpha_adAlpha hα]
  hom_jacobi' := gl2_homJacobi α hα

/-- Evaluation of the bracket of `gl2HomLieAlgebraOfTwistSqEqNegOne α hα`. -/
@[simp, grind =]
theorem gl2HomLieAlgebraOfTwistSqEqNegOne_bracket
    (α : Module.End ℝ (Fin 2 → ℝ)) (hα : α * α = -1) :
    (gl2HomLieAlgebraOfTwistSqEqNegOne α hα).bracket = glSkewBracket α := by rfl

/-- On `V = Fin 2 → ℝ`, there exists `α : Module.End ℝ (Fin 2 → ℝ)` with `α * α = -1` such that
`gl2HomLieAlgebraOfTwistSqEqNegOne α hα` has nonzero bracket `[·, ·]_α ≠ 0`. -/
theorem exists_gl2SkewBracket_ne_zero :
    ∃ (α : Module.End ℝ (Fin 2 → ℝ)) (hα : α * α = -1),
      (gl2HomLieAlgebraOfTwistSqEqNegOne α hα).bracket ≠ 0 := by
  let e : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin 2 → ℝ) := Matrix.toLinAlgEquiv'
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let MA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let MB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hM : M * M = -1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hα : e M * e M = -1 := by
    rw [← map_mul, hM, map_neg, map_one]
  refine ⟨e M, hα, ?_⟩
  intro h
  have hAB := LinearMap.congr_fun (LinearMap.congr_fun h (e MA)) (e MB)
  rw [gl2HomLieAlgebraOfTwistSqEqNegOne_bracket, glSkewBracket_apply, LinearMap.zero_apply,
    LinearMap.zero_apply] at hAB
  have hmat := congrArg e.symm hAB
  simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply, map_zero] at hmat
  have h11 := congrFun (congrFun hmat 1) 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two] at h11
  norm_num [M, MA, MB] at h11

/-- For `V = Fin 4 → ℝ`, there exist `α : Module.End ℝ (Fin 4 → ℝ)` with `α * α = -1` and
`A, B, C : Module.End ℝ (Fin 4 → ℝ)` for which `(𝔤𝔩(V), [·, ·]_α, Ad_α^2)` violates the Hom-Jacobi
identity. -/
theorem exists_gl4HomJacobi_ne_zero :
    ∃ (α A B C : Module.End ℝ (Fin 4 → ℝ)),
      α * α = -1 ∧
      glSkewBracket α (glSkewBracket α B C) (adAlpha α (adAlpha α A)) +
        glSkewBracket α (glSkewBracket α C A) (adAlpha α (adAlpha α B)) +
        glSkewBracket α (glSkewBracket α A B) (adAlpha α (adAlpha α C)) ≠ 0 := by
  let e : Matrix (Fin 4) (Fin 4) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin 4 → ℝ) := Matrix.toLinAlgEquiv'
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, -1, 0, 0],
      ![1, 0, 0, 0],
      ![0, 0, 0, -1],
      ![0, 0, 1, 0]]
  let MA : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, 1, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]
  let MB : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![1, 0, 0, 0]]
  let MC : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]
  have hM : M * M = -1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hα : e M * e M = -1 := by
    rw [← map_mul, hM, map_neg, map_one]
  refine ⟨e M, e MA, e MB, e MC, hα, ?_⟩
  intro h
  rw [glSkewBracket_adAlpha_sq hα (e MB) (e MC) (e MA),
    glSkewBracket_adAlpha_sq hα (e MC) (e MA) (e MB),
    glSkewBracket_adAlpha_sq hα (e MA) (e MB) (e MC)] at h
  have hmat := congrArg e.symm h
  simp only [map_add, map_sub, map_mul, AlgEquiv.symm_apply_apply, map_zero] at hmat
  have h13 := congrFun (congrFun hmat 1) 3
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
    Fin.sum_univ_four] at h13
  norm_num [M, MA, MB, MC] at h13

/-! ### 2. Skew-Symmetric `2θ(x₃ y₂ - x₂ y₃)` Term in `[x, y]_θ` -/

/-- The exact bracket `[x, y]_θ = P x ∧ r ∧ y - P y ∧ r ∧ x` on `ℝ⁴₂` differs from the simplified
formula omitting `2θ(x₃ y₂ - x₂ y₃)`, as witnessed at `θ = 1`, `x = e₃`, `y = e₂`. -/
theorem bracketTheta_omitted_term_witness :
    ∃ (θ : ℝ) (x y : Fin 4 → ℝ),
      bracketTheta θ x y ≠
        ![-Real.sqrt (1 + θ ^ 2) *
              ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3)),
          0, 0,
          -Real.sqrt (1 + θ ^ 2) *
              ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3))] := by
  refine ⟨1, ![0, 0, 1, 0], ![0, 1, 0, 0], ?_⟩
  intro h
  have h0 := congrFun h 0
  simp only [bracketTheta_apply] at h0
  dsimp at h0
  linarith

end Papers.arxiv_2410_20414
