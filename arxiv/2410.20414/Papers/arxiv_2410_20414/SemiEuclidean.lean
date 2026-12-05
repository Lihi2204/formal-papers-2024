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

public import Papers.arxiv_2410_20414.Basic
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skew-Hom-Lie Algebras in Semi-Euclidean 4-Space `ℝ⁴₂`

Formalization of Section 4 (Proposition 4.1 and Theorem 4.2) of Zhen Xiong, *"Skew-Hom-Lie
algebras in Semi-Euclidean spaces"* (`arXiv:2410.20414v1`).

## Main declarations

- `Papers.arxiv_2410_20414.r42Sign`, `Papers.arxiv_2410_20414.r42Bilin`,
  `Papers.arxiv_2410_20414.r42Inner`: the semi-Euclidean `4`-space `ℝ⁴₂` of index `2` with
  pseudoscalar product `⟨x, y⟩ = -x₁ y₁ - x₂ y₂ + x₃ y₃ + x₄ y₄`, built on
  `PseudoEuclidean.signedBilinForm` and `PseudoEuclidean.signedInner`.
- `Papers.arxiv_2410_20414.nullCone`, `Papers.arxiv_2410_20414.not_exists_submodule_nullCone`:
  the null cone `V₀ = {x ∈ ℝ⁴₂ | ⟨x, x⟩ = 0}` (using `TauCeti.Manifold.IsNullVec`) and proof that
  `V₀` is not a vector subspace of `ℝ⁴₂`.
- `Papers.arxiv_2410_20414.alphaMat`, `Papers.arxiv_2410_20414.alphaMat_sq`,
  `Papers.arxiv_2410_20414.not_orthogonal_alphaMat`: the `2 × 2` matrix `α(θ)` satisfying
  `α(θ)^2 = -I` and non-orthogonality for `θ ≠ 0`.
- `Papers.arxiv_2410_20414.pMat`, `Papers.arxiv_2410_20414.pMat_sq`,
  `Papers.arxiv_2410_20414.not_orthogonal_pMat`, `Papers.arxiv_2410_20414.rVec`,
  `Papers.arxiv_2410_20414.pMat_mulVec_rVec`: the induced `4 × 4` involution `P(θ)` (`P^2 = I`,
  non-orthogonal for `θ ≠ 0`) and `(-1)`-eigenvector `r(θ)`.
- `Papers.arxiv_2410_20414.wedge4`, `Papers.arxiv_2410_20414.dotProduct_wedge4_eq_det`,
  `Papers.arxiv_2410_20414.wedge4_pMat_rVec_apply`, `Papers.arxiv_2410_20414.bracketTheta`,
  `Papers.arxiv_2410_20414.bracketTheta_apply`: the determinant ternary product `u ∧ v ∧ w` and
  skew-Hom-Lie bracket `[x, y]_θ = P x ∧ r ∧ y - P y ∧ r ∧ x`.
- `Papers.arxiv_2410_20414.r42SkewHomLieAlgebra`,
  `Papers.arxiv_2410_20414.instIsRegularR42SkewHomLieAlgebra`,
  `Papers.arxiv_2410_20414.r42SkewHomLieAlgebra_bracket_ne_zero`: `(ℝ⁴₂, [·, ·]_θ, P)` as a
  non-abelian regular skew-Hom-Lie algebra for every `θ : ℝ`.
- `Papers.arxiv_2410_20414.vStar`, `Papers.arxiv_2410_20414.rVec_mem_vStar`,
  `Papers.arxiv_2410_20414.pMat_mulVec_rVec_mem_vStar`,
  `Papers.arxiv_2410_20414.bracketTheta_mem_vStar`,
  `Papers.arxiv_2410_20414.pMat_mulVec_mem_vStar_of_mem`,
  `Papers.arxiv_2410_20414.r42_vStar_invariance`: invariance of
  `V^* = {x ∈ V₀ | x₁ x₂ = x₃ x₄}` under `r`, `P r`, `[·, ·]_θ`, and `P`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 4, setup (L559–606) — `r42Sign`, `r42Bilin`, `r42Inner`, `nullCone`,
    `not_exists_submodule_nullCone`, `alphaMat`, `pMat`, `rVec`, `wedge4`,
    `dotProduct_wedge4_eq_det`, `wedge4_pMat_rVec_apply`, `bracketTheta`
  - Section 4, Proposition 4.1 (L640–642) — `r42SkewHomLieAlgebra`,
    `instIsRegularR42SkewHomLieAlgebra`, `r42SkewHomLieAlgebra_bracket_ne_zero`
  - Section 4, Theorem 4.2 (L644–651) — `vStar`, `rVec_mem_vStar`, `pMat_mulVec_rVec_mem_vStar`,
    `bracketTheta_mem_vStar`, `pMat_mulVec_mem_vStar_of_mem`, `r42_vStar_invariance`
-/

@[expose] public section

namespace Papers.arxiv_2410_20414

open Matrix PseudoEuclidean TauCeti.Manifold

private theorem vec4_apply (a b c d : ℝ) (i : Fin 4) :
    (![a, b, c, d] : Fin 4 → ℝ) i = match i with | 0 => a | 1 => b | 2 => c | 3 => d := by
  fin_cases i <;> rfl

private theorem mat2_apply (a b c d : ℝ) (i j : Fin 2) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ) i j =
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ### 1. Semi-Euclidean 4-Space `ℝ⁴₂` and Its Null Cone `V₀` -/

/-- The index-`2` causal signature `(-1, -1, 1, 1)` on `Fin 4 → ℝ`. -/
def r42Sign : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The causal sign vector `r42Sign` satisfies `r42Sign i ^ 2 = 1` for all `i`. -/
theorem isCausalSignVec_r42Sign : IsCausalSignVec r42Sign :=
  fun i ↦ by fin_cases i <;> norm_num [r42Sign]

/-- The pseudoscalar bilinear form on `ℝ⁴₂`: `⟨x, y⟩ = -x₁ y₁ - x₂ y₂ + x₃ y₃ + x₄ y₄`. -/
noncomputable def r42Bilin : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  signedBilinForm r42Sign

/-- The pseudoscalar bilinear form `r42Bilin` on `ℝ⁴₂` is nondegenerate. -/
theorem nondegenerate_r42Bilin : r42Bilin.Nondegenerate :=
  nondegenerate_signedBilinForm isCausalSignVec_r42Sign

/-- The pseudoscalar inner product on `ℝ⁴₂`. -/
def r42Inner (x y : Fin 4 → ℝ) : ℝ :=
  signedInner r42Sign x y

/-- Coordinate expansion of `r42Inner x y`. -/
theorem r42Inner_apply (x y : Fin 4 → ℝ) :
    r42Inner x y = -x 0 * y 0 - x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [r42Inner, signedInner_apply, Fin.sum_univ_four]
  simp only [r42Sign, vec4_apply]
  ring

/-- `r42Bilin x y` agrees with `r42Inner x y`. -/
@[simp, grind =]
theorem r42Bilin_apply (x y : Fin 4 → ℝ) : r42Bilin x y = r42Inner x y :=
  (signedInner_def r42Sign x y).symm

/-- Spacelike characterization in `ℝ⁴₂`: `IsSpacelikeVec r42Bilin x ↔ 0 < r42Inner x x`. -/
theorem r42_isSpacelike_iff (x : Fin 4 → ℝ) :
    IsSpacelikeVec r42Bilin x ↔ 0 < r42Inner x x := by
  simp [isSpacelikeVec_iff]

/-- Timelike characterization in `ℝ⁴₂`: `IsTimelikeVec r42Bilin x ↔ r42Inner x x < 0`. -/
theorem r42_isTimelike_iff (x : Fin 4 → ℝ) :
    IsTimelikeVec r42Bilin x ↔ r42Inner x x < 0 := by
  simp [isTimelikeVec_iff]

/-- Null characterization in `ℝ⁴₂`: `IsNullVec r42Bilin x ↔ r42Inner x x = 0`. -/
theorem r42_isNull_iff (x : Fin 4 → ℝ) :
    IsNullVec r42Bilin x ↔ r42Inner x x = 0 := by
  simp [isNullVec_iff]

/-- The null cone (null space) `V₀ = {x ∈ ℝ⁴₂ | ⟨x, x⟩ = 0}` of `ℝ⁴₂`. -/
def nullCone : Set (Fin 4 → ℝ) :=
  {x | IsNullVec r42Bilin x}

/-- Membership in `nullCone` is equivalent to `r42Inner x x = 0`. -/
@[simp, grind =]
theorem mem_nullCone_iff (x : Fin 4 → ℝ) : x ∈ nullCone ↔ r42Inner x x = 0 := by
  simp [nullCone]

/-- The null cone `V₀` of `ℝ⁴₂` is not a vector subspace of `ℝ⁴₂`. -/
theorem not_exists_submodule_nullCone :
    ¬ ∃ W : Submodule ℝ (Fin 4 → ℝ), (W : Set (Fin 4 → ℝ)) = nullCone := by
  rintro ⟨W, hW⟩
  let u : Fin 4 → ℝ := ![1, 0, 1, 0]
  let v : Fin 4 → ℝ := ![1, 0, -1, 0]
  have hu : u ∈ nullCone := by
    rw [mem_nullCone_iff, r42Inner_apply]
    simp [u]
  have hv : v ∈ nullCone := by
    rw [mem_nullCone_iff, r42Inner_apply]
    simp [v]
  have huW : u ∈ W := by rwa [← SetLike.mem_coe, hW]
  have hvW : v ∈ W := by rwa [← SetLike.mem_coe, hW]
  have huv : u + v ∈ nullCone := by
    rw [← hW, SetLike.mem_coe]
    exact W.add_mem huW hvW
  rw [mem_nullCone_iff, r42Inner_apply] at huv
  simp [u, v] at huv

/-! ### 2. The Twisting Operators `α(θ)` and `P(θ)` -/

/-- The `2 × 2` real matrix `α(θ) = [[-θ, √(1 + θ^2)], [-√(1 + θ^2), θ]]`. -/
noncomputable def alphaMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-θ, Real.sqrt (1 + θ ^ 2)],
    ![-Real.sqrt (1 + θ ^ 2), θ]]

/-- `α(θ)^2 = -I` for every `θ : ℝ`. -/
theorem alphaMat_sq (θ : ℝ) : alphaMat θ * alphaMat θ = -1 := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  dsimp only [alphaMat]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.sum_univ_two, mat2_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      first
      | linear_combination (-1 : ℝ) * hsq
      | ring

/-- Explicit formula for `α(θ) * α(θ)ᵀ`. -/
theorem alphaMat_mul_transpose (θ : ℝ) :
    alphaMat θ * (alphaMat θ)ᵀ =
      ![![1 + 2 * θ ^ 2, 2 * θ * Real.sqrt (1 + θ ^ 2)],
        ![2 * θ * Real.sqrt (1 + θ ^ 2), 1 + 2 * θ ^ 2]] := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  dsimp only [alphaMat]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mat2_apply]
      first
      | linear_combination (1 : ℝ) * hsq
      | ring

/-- For `θ ≠ 0`, `α(θ)` is not orthogonal (`α(θ) * α(θ)ᵀ ≠ 1`). -/
theorem not_orthogonal_alphaMat {θ : ℝ} (hθ : θ ≠ 0) :
    alphaMat θ * (alphaMat θ)ᵀ ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [alphaMat_mul_transpose] at h00
  simp only [Matrix.one_apply, ↓reduceIte, mat2_apply] at h00
  have hθ2 : θ ^ 2 = 0 := by linarith
  exact hθ (sq_eq_zero_iff.mp hθ2)

/-- The `4 × 4` real matrix `P(θ)` representing `Ad_{α(θ)}` in the standard basis of `M₂(ℝ)`. -/
noncomputable def pMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt (1 + θ ^ 2)
  ![![θ ^ 2, θ * s, -θ * s, -1 - θ ^ 2],
    ![-θ * s, -θ ^ 2, 1 + θ ^ 2, θ * s],
    ![θ * s, 1 + θ ^ 2, -θ ^ 2, -θ * s],
    ![-1 - θ ^ 2, -θ * s, θ * s, θ ^ 2]]

/-- Identification of `Fin 4 → ℝ` with `Matrix (Fin 2) (Fin 2) ℝ` sending
`(x₁, x₂, x₃, x₄)` to `[[x₁, x₂], [x₃, x₄]]`. -/
def vec4ToMat2 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![x 0, x 1], ![x 2, x 3]]

private theorem pMat_apply (θ : ℝ) (i j : Fin 4) :
    pMat θ i j =
      let s := Real.sqrt (1 + θ ^ 2)
      match i, j with
      | 0, 0 => θ ^ 2 | 0, 1 => θ * s | 0, 2 => -θ * s | 0, 3 => -1 - θ ^ 2
      | 1, 0 => -θ * s | 1, 1 => -θ ^ 2 | 1, 2 => 1 + θ ^ 2 | 1, 3 => θ * s
      | 2, 0 => θ * s | 2, 1 => 1 + θ ^ 2 | 2, 2 => -θ ^ 2 | 2, 3 => -θ * s
      | 3, 0 => -1 - θ ^ 2 | 3, 1 => -θ * s | 3, 2 => θ * s | 3, 3 => θ ^ 2 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem pMat_mulVec_apply (θ : ℝ) (u : Fin 4 → ℝ) :
    (pMat θ) *ᵥ u =
      let s := Real.sqrt (1 + θ ^ 2)
      ![θ ^ 2 * u 0 + θ * s * u 1 - θ * s * u 2 - (1 + θ ^ 2) * u 3,
        -θ * s * u 0 - θ ^ 2 * u 1 + (1 + θ ^ 2) * u 2 + θ * s * u 3,
        θ * s * u 0 + (1 + θ ^ 2) * u 1 - θ ^ 2 * u 2 - θ * s * u 3,
        -(1 + θ ^ 2) * u 0 - θ * s * u 1 + θ * s * u 2 + θ ^ 2 * u 3] := by
  refine funext fun i ↦ ?_
  fin_cases i <;>
    · simp only [mulVec, dotProduct, Fin.sum_univ_four, pMat_apply, vec4_apply]
      ring

/-- `P(θ)` represents the conjugation action `X ↦ α(θ) * X * α(θ)` on `M₂(ℝ)`. -/
theorem alphaMat_mul_vec4ToMat2 (θ : ℝ) (x : Fin 4 → ℝ) :
    alphaMat θ * vec4ToMat2 x * alphaMat θ = vec4ToMat2 ((pMat θ) *ᵥ x) := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [alphaMat, vec4ToMat2]
  fin_cases i <;> fin_cases j <;>
    · simp only [pMat_mulVec_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, mat2_apply, vec4_apply]
      rw [← sub_eq_zero]
      ring_nf
      rw [hsq]
      ring

/-- `P(θ)^2 = I` for every `θ : ℝ`. -/
@[simp, grind =]
theorem pMat_sq (θ : ℝ) : pMat θ * pMat θ = 1 := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  ext i j
  (fin_cases i <;> fin_cases j)
    <;> rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    <;> simp only [pMat_apply]
    <;> norm_num
    <;> rw [← sub_eq_zero]
    <;> ring_nf
    <;> rw [hsq]
    <;> ring

/-- `P(θ)` acts as an involution on vectors: `P(θ) *ᵥ (P(θ) *ᵥ x) = x`. -/
theorem pMat_mulVec_mulVec (θ : ℝ) (x : Fin 4 → ℝ) :
    (pMat θ) *ᵥ ((pMat θ) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, pMat_sq, Matrix.one_mulVec]

/-- For `θ ≠ 0`, `P(θ)` is not orthogonal (`P(θ) * P(θ)ᵀ ≠ 1`). -/
theorem not_orthogonal_pMat {θ : ℝ} (hθ : θ ≠ 0) :
    pMat θ * (pMat θ)ᵀ ≠ 1 := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  have h00 : pMat θ 0 0 = θ ^ 2 := rfl
  have h01 : pMat θ 0 1 = θ * Real.sqrt (1 + θ ^ 2) := rfl
  have h02 : pMat θ 0 2 = -θ * Real.sqrt (1 + θ ^ 2) := rfl
  have h03 : pMat θ 0 3 = -1 - θ ^ 2 := rfl
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
    Fin.sum_univ_four, h00, h01, h02, h03] at h0
  have hval : θ ^ 2 * θ ^ 2 + θ * Real.sqrt (1 + θ ^ 2) * (θ * Real.sqrt (1 + θ ^ 2)) +
      -θ * Real.sqrt (1 + θ ^ 2) * (-θ * Real.sqrt (1 + θ ^ 2)) +
      (-1 - θ ^ 2) * (-1 - θ ^ 2) = (1 + 2 * θ ^ 2) ^ 2 := by
    linear_combination (2 * θ ^ 2) * hsq
  rw [hval] at h0
  have hpos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  nlinarith

/-- Left multiplication by `P(θ)` as an `ℝ`-linear self-map on `Fin 4 → ℝ`. -/
noncomputable def pLinear (θ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := (pMat θ).mulVec
  map_add' := Matrix.mulVec_add (pMat θ)
  map_smul' c x := Matrix.mulVec_smul (pMat θ) c x

/-- Evaluation of `pLinear θ`. -/
@[simp, grind =]
theorem pLinear_apply (θ : ℝ) (x : Fin 4 → ℝ) : pLinear θ x = (pMat θ) *ᵥ x := rfl

/-! ### 3. The Vector `r(θ)`, Determinant Ternary Product, and Bracket `[·, ·]_θ` -/

/-- The null vector `r(θ) = (-θ, √(1 + θ^2), -√(1 + θ^2), θ)^T ∈ ℝ⁴₂`. -/
noncomputable def rVec (θ : ℝ) : Fin 4 → ℝ :=
  ![-θ, Real.sqrt (1 + θ ^ 2), -Real.sqrt (1 + θ ^ 2), θ]

/-- `P(θ) *ᵥ r(θ) = -r(θ)` for every `θ : ℝ`. -/
@[simp, grind =]
theorem pMat_mulVec_rVec (θ : ℝ) : (pMat θ) *ᵥ (rVec θ) = -rVec θ := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  refine funext fun i ↦ ?_
  fin_cases i
    <;> simp only [pMat_mulVec_apply, rVec, Pi.neg_apply, vec4_apply]
    <;> rw [← sub_eq_zero]
    <;> ring_nf
    <;> rw [hsq]
    <;> ring

/-- The ternary cross product `u ∧ v ∧ w` on `Fin 4 → ℝ` defined by the formal determinant
`det [ [e₁, -e₂, e₃, e₄], uᵀ, vᵀ, wᵀ ]`. -/
def wedge4 (u v w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 1 * w 3 - v 3 * w 1) +
      u 3 * (v 1 * w 2 - v 2 * w 1),
    u 0 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 0 * w 3 - v 3 * w 0) +
      u 3 * (v 0 * w 2 - v 2 * w 0),
    u 0 * (v 1 * w 3 - v 3 * w 1) - u 1 * (v 0 * w 3 - v 3 * w 0) +
      u 3 * (v 0 * w 1 - v 1 * w 0),
    -(u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0))]

/-- Swapping the first and third vectors negates `wedge4`: `u ∧ v ∧ w = -(w ∧ v ∧ u)`. -/
theorem wedge4_swap_first_last (u v w : Fin 4 → ℝ) : wedge4 u v w = -wedge4 w v u := by
  refine funext fun i ↦ ?_
  fin_cases i <;> (simp only [wedge4, Pi.neg_apply, vec4_apply]; ring)

/-- Determinant characterization of `wedge4`: pairing `wedge4 u v w` with any `z : Fin 4 → ℝ`
equals the `4 × 4` determinant `det [ [z₁, -z₂, z₃, z₄], uᵀ, vᵀ, wᵀ ]`. -/
theorem dotProduct_wedge4_eq_det (z u v w : Fin 4 → ℝ) :
    z ⬝ᵥ wedge4 u v w = Matrix.det (Matrix.of ![![z 0, -z 1, z 2, z 3], u, v, w]) := by
  rw [Matrix.det_succ_row_zero]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.det_fin_three, wedge4, vec4_apply,
    Matrix.of_apply, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove]
  simp only [Fin.isValue, neg_add_rev, neg_sub, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, cons_val', cons_val_zero, cons_val_fin_one,
    one_mul, Fin.castSucc_zero, lt_self_iff_false, ↓reduceIte, cons_val_one, Fin.castSucc_one,
    not_lt_zero, cons_val, Fin.reduceSucc, Fin.reduceCastSucc, Nat.one_mod, pow_one, mul_neg,
    neg_mul, neg_neg, zero_lt_one, Fin.lt_one_iff, Fin.reduceEq, Nat.reduceMod, even_two,
    Even.neg_pow, one_pow, Fin.reduceLT, Nat.mod_succ]
  ring

/-- Explicit coordinate formula for `P(θ) x ∧ r(θ) ∧ y`. -/
theorem wedge4_pMat_rVec_apply (θ : ℝ) (x y : Fin 4 → ℝ) :
    wedge4 ((pMat θ) *ᵥ x) (rVec θ) y =
      let s := Real.sqrt (1 + θ ^ 2)
      ![-s * (x 0 * y 2 + x 0 * y 1 + x 2 * y 3 + x 1 * y 3) + θ * (y 1 * x 2 - x 1 * y 2),
        θ * (x 0 * y 2 + x 2 * y 0 + x 2 * y 3 + x 3 * y 2) + s * (x 3 * y 3 - x 0 * y 0),
        θ * (x 0 * y 1 + x 1 * y 0 + x 1 * y 3 + x 3 * y 1) + s * (x 0 * y 0 - x 3 * y 3),
        s * (x 1 * y 0 + x 2 * y 0 + x 3 * y 1 + x 3 * y 2) + θ * (x 2 * y 1 - x 1 * y 2)] := by
  have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
  refine funext fun i ↦ ?_
  fin_cases i <;>
    · simp only [wedge4, pMat_mulVec_apply, rVec, vec4_apply]
      rw [← sub_eq_zero]
      ring_nf
      rw [hsq]
      ring

/-- Raw bracket formula `[x, y]_θ = P x ∧ r ∧ y - P y ∧ r ∧ x` on `Fin 4 → ℝ`. -/
noncomputable def bracketThetaFun (θ : ℝ) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  wedge4 ((pMat θ) *ᵥ x) (rVec θ) y - wedge4 ((pMat θ) *ᵥ y) (rVec θ) x

/-- Closed-form evaluation of `[x, y]_θ`: `[x, y]_θ = (a, 0, 0, a)^T` where
`a = -√(1 + θ^2)((x₁ - x₄)(y₂ + y₃) - (x₂ + x₃)(y₁ - y₄)) + 2θ(x₃ y₂ - x₂ y₃)`. -/
theorem bracketThetaFun_apply (θ : ℝ) (x y : Fin 4 → ℝ) :
    bracketThetaFun θ x y =
      ![-Real.sqrt (1 + θ ^ 2) *
            ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3)) +
          2 * θ * (x 2 * y 1 - x 1 * y 2),
        0, 0,
        -Real.sqrt (1 + θ ^ 2) *
            ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3)) +
          2 * θ * (x 2 * y 1 - x 1 * y 2)] := by
  refine funext fun i ↦ ?_
  fin_cases i <;>
    · simp only [bracketThetaFun, wedge4_pMat_rVec_apply, Pi.sub_apply, vec4_apply]
      ring

/-- The bracket `[·, ·]_θ` as an `ℝ`-bilinear map on `Fin 4 → ℝ`. -/
noncomputable def bracketTheta (θ : ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x :=
    { toFun y := bracketThetaFun θ x y
      map_add' y₁ y₂ := by
        simp only [bracketThetaFun_apply]
        refine funext fun i ↦ ?_
        fin_cases i <;> simp <;> ring
      map_smul' c y := by
        simp only [bracketThetaFun_apply, RingHom.id_apply]
        refine funext fun i ↦ ?_
        fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bracketThetaFun_apply]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp <;> ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      bracketThetaFun_apply]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp <;> ring

/-- Evaluation of `bracketTheta θ` matches `bracketThetaFun θ`. -/
@[simp, grind =]
theorem bracketTheta_apply (θ : ℝ) (x y : Fin 4 → ℝ) :
    bracketTheta θ x y =
      ![-Real.sqrt (1 + θ ^ 2) *
            ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3)) +
          2 * θ * (x 2 * y 1 - x 1 * y 2),
        0, 0,
        -Real.sqrt (1 + θ ^ 2) *
            ((x 0 - x 3) * (y 1 + y 2) - (x 1 + x 2) * (y 0 - y 3)) +
          2 * θ * (x 2 * y 1 - x 1 * y 2)] :=
  bracketThetaFun_apply θ x y

/-- Applying `P(θ)` to both inputs preserves `[·, ·]_θ`: `[P x, P y]_θ = [x, y]_θ`. -/
theorem bracketTheta_pMat_mulVec (θ : ℝ) (x y : Fin 4 → ℝ) :
    bracketTheta θ ((pMat θ) *ᵥ x) ((pMat θ) *ᵥ y) = bracketTheta θ x y := by
  change bracketThetaFun θ ((pMat θ) *ᵥ x) ((pMat θ) *ᵥ y) = bracketThetaFun θ x y
  simp only [bracketThetaFun, pMat_mulVec_mulVec]
  rw [wedge4_swap_first_last x (rVec θ) ((pMat θ) *ᵥ y),
    wedge4_swap_first_last y (rVec θ) ((pMat θ) *ᵥ x)]
  abel

private theorem pMat_mulVec_diag_ends (θ a : ℝ) :
    (pMat θ) *ᵥ ![a, 0, 0, a] = -![a, 0, 0, a] := by
  refine funext fun i ↦ ?_
  fin_cases i <;> (simp only [pMat_mulVec_apply, Pi.neg_apply, vec4_apply]; ring)

/-! ### 4. Skew-Hom-Lie Structure on `ℝ⁴₂` and Invariance of `V^*` -/

/-- For every `θ : ℝ`, `(ℝ⁴₂, [·, ·]_θ, P(θ))` forms a skew-Hom-Lie algebra. -/
noncomputable def r42SkewHomLieAlgebra (θ : ℝ) : SkewHomLieAlgebra ℝ (Fin 4 → ℝ) where
  twist := pLinear θ
  bracket := bracketTheta θ
  bracket_self' x := by
    simp only [bracketTheta_apply]
    refine funext fun i ↦ ?_
    fin_cases i <;> simp <;> ring
  map_bracket' x y := by
    rw [pLinear_apply, pLinear_apply, pLinear_apply, bracketTheta_pMat_mulVec,
      bracketTheta_apply, pMat_mulVec_diag_ends]
  hom_jacobi' x y z := by
    have hvanish (u v w : Fin 4 → ℝ) :
        bracketTheta θ (bracketTheta θ u v) (pLinear θ w) = 0 := by
      simp only [bracketTheta_apply]
      refine funext fun i ↦ ?_
      fin_cases i <;> simp
    rw [hvanish y z x, hvanish z x y, hvanish x y z, add_zero, add_zero]

/-- The twisting endomorphism of `r42SkewHomLieAlgebra θ` is `pLinear θ`. -/
@[simp, grind =]
theorem r42SkewHomLieAlgebra_twist (θ : ℝ) :
    (r42SkewHomLieAlgebra θ).twist = pLinear θ := rfl

/-- The bracket of `r42SkewHomLieAlgebra θ` is `bracketTheta θ`. -/
@[simp, grind =]
theorem r42SkewHomLieAlgebra_bracket (θ : ℝ) :
    (r42SkewHomLieAlgebra θ).bracket = bracketTheta θ := rfl

/-- Because `P(θ)` is an involution, `r42SkewHomLieAlgebra θ` is a regular skew-Hom-Lie algebra. -/
instance instIsRegularR42SkewHomLieAlgebra (θ : ℝ) :
    (r42SkewHomLieAlgebra θ).IsRegular where
  bijective_twist := Function.Involutive.bijective (pMat_mulVec_mulVec θ)

/-- For every `θ : ℝ`, `r42SkewHomLieAlgebra θ` is non-abelian (`[·, ·]_θ ≠ 0`). -/
theorem r42SkewHomLieAlgebra_bracket_ne_zero (θ : ℝ) :
    (r42SkewHomLieAlgebra θ).bracket ≠ 0 := by
  intro h
  have h0 := congrFun
    (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0, 0, 0]) ![0, 1, 0, 0]) 0
  simp only [r42SkewHomLieAlgebra_bracket, LinearMap.zero_apply, Pi.zero_apply,
    bracketTheta_apply, vec4_apply] at h0
  have hpos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- The quadric subset `V^* = {x ∈ V₀ | x₁ x₂ = x₃ x₄}` of the null cone `V₀` of `ℝ⁴₂`. -/
def vStar : Set (Fin 4 → ℝ) :=
  {x ∈ nullCone | x 0 * x 1 = x 2 * x 3}

/-- Characterization of membership in `vStar`. -/
@[simp, grind =]
theorem mem_vStar_iff (x : Fin 4 → ℝ) :
    x ∈ vStar ↔ r42Inner x x = 0 ∧ x 0 * x 1 = x 2 * x 3 := by
  simp [vStar]

/-- The null vector `r(θ)` belongs to `V^*` for every `θ : ℝ`. -/
theorem rVec_mem_vStar (θ : ℝ) : rVec θ ∈ vStar := by
  rw [mem_vStar_iff, r42Inner_apply]
  simp only [rVec, vec4_apply]
  constructor <;> ring

/-- The image `P(θ) r(θ)` belongs to `V^*` for every `θ : ℝ`. -/
theorem pMat_mulVec_rVec_mem_vStar (θ : ℝ) : (pMat θ) *ᵥ (rVec θ) ∈ vStar := by
  rw [pMat_mulVec_rVec, mem_vStar_iff, r42Inner_apply]
  simp only [rVec, Pi.neg_apply, vec4_apply]
  constructor <;> ring

/-- Every bracket `[x, y]_θ` in `ℝ⁴₂` belongs to `V^*`. -/
theorem bracketTheta_mem_vStar (θ : ℝ) (x y : Fin 4 → ℝ) :
    bracketTheta θ x y ∈ vStar := by
  rw [mem_vStar_iff, bracketTheta_apply, r42Inner_apply]
  simp only [vec4_apply]
  constructor <;> ring

/-- The subset `V^*` is invariant under `P(θ)`: if `z ∈ V^*`, then `P(θ) z ∈ V^*`. -/
theorem pMat_mulVec_mem_vStar_of_mem (θ : ℝ) {z : Fin 4 → ℝ} (hz : z ∈ vStar) :
    (pMat θ) *ᵥ z ∈ vStar := by
  rw [mem_vStar_iff, r42Inner_apply] at hz ⊢
  obtain ⟨hnull, hquad⟩ := hz
  simp only [pMat_mulVec_apply, vec4_apply]
  constructor
  · linear_combination
      (-(1 + 2 * θ ^ 2)) * hnull + (4 * θ * Real.sqrt (1 + θ ^ 2)) * hquad
  · linear_combination
      (-θ * Real.sqrt (1 + θ ^ 2)) * hnull + (1 + 2 * θ ^ 2) * hquad

/-- Combined invariance of `V^*` under the skew-Hom-Lie algebra `r42SkewHomLieAlgebra θ`:
`r(θ)` and `P(θ) r(θ)` lie in `V^*`, all brackets `[x, y]_θ` lie in `V^*`, and `P(θ)` maps `V^*`
into `V^*`. -/
theorem r42_vStar_invariance (θ : ℝ) :
    (rVec θ ∈ vStar ∧ (r42SkewHomLieAlgebra θ).twist (rVec θ) ∈ vStar) ∧
      (∀ x y : Fin 4 → ℝ, (r42SkewHomLieAlgebra θ).bracket x y ∈ vStar) ∧
      (∀ z ∈ vStar, (r42SkewHomLieAlgebra θ).twist z ∈ vStar) :=
  ⟨⟨rVec_mem_vStar θ, pMat_mulVec_rVec_mem_vStar θ⟩,
    bracketTheta_mem_vStar θ,
    fun _ hz ↦ pMat_mulVec_mem_vStar_of_mem θ hz⟩

end Papers.arxiv_2410_20414
