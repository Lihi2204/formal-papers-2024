module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090, https://arxiv.org/abs/2403.09090.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09090.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bilinear Spectrum and 2×2 Block Convergence Estimates for DGDA

Bilinear gradient derivatives, Gram positive definiteness under `IsFullRankBilinear`, singular
value bounds via `Matrix.minSingularValue` and `‖A‖`, and explicit 2×2 complex / 4×4 real block
convergence bounds for Theorem 1 of `arXiv:2403.09090`.

## Main declarations

- `bilinGradX`, `bilinGradY`, `inner_bilinGrad_adj`, `isSaddlePoint_bilinObj_iff`.
- `bilinGramPosDef`, `bilin_toEuclideanLin_eq_zero_iff`, `bilin_minSingularValue_pos`,
  `bilin_opNorm_pos`, `one_le_bilinCondNum`.
- `dgdaBilinRate`, `dgdaBilinOptRate`, `dgdaBilinRate_half_le_opt`.
- `realBlockStep`, `realBlockSeq`, `realBlockEnergy`, `realBlockSeq_poly_bound`,
  `realBlockSeq_diag_geom_bound`, `nat_sq_mul_pow_le`.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2403_09090

section BilinearSetup

variable {m n : ℕ}

/-- Primal gradient of `bilinObj A` with respect to `x` is `A * y`. -/
noncomputable def bilinGradX (A : Matrix (Fin n) (Fin m) ℝ) (_ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin y

/-- Definitional unfolding of `bilinGradX`. -/
theorem bilinGradX_def (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bilinGradX A x y = A.toEuclideanLin y := by
  unfold bilinGradX; rfl

/-- Evaluation of `bilinGradX`. -/
@[simp]
theorem bilinGradX_apply (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bilinGradX A x y = A.toEuclideanLin y := by
  unfold bilinGradX; rfl

/-- Dual gradient of `bilinObj A` with respect to `y` is `Aᵀ * x`. -/
noncomputable def bilinGradY (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  A.transpose.toEuclideanLin x

/-- Definitional unfolding of `bilinGradY`. -/
theorem bilinGradY_def (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bilinGradY A x y = A.transpose.toEuclideanLin x := by
  unfold bilinGradY; rfl

/-- Evaluation of `bilinGradY`. -/
@[simp]
theorem bilinGradY_apply (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bilinGradY A x y = A.transpose.toEuclideanLin x := by
  unfold bilinGradY; rfl

/-- Adjoint identity `⟪x, A y⟫ = ⟪Aᵀ x, y⟫`. -/
theorem inner_bilinGrad_adj (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪A.transpose.toEuclideanLin x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `bilinGradX A` is the Fréchet gradient of `x ↦ bilinObj A x y`. -/
theorem hasFDerivAt_bilinObj_left (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun x' ↦ bilinObj A x' y) (innerSL ℝ (bilinGradX A x y)) x := by
  have heq : (fun x' ↦ bilinObj A x' y) = fun x' ↦ ⟪A.toEuclideanLin y, x'⟫_ℝ := by
    ext x'; simp only [bilinObj_def, real_inner_comm]
  rw [heq]
  exact (innerSL ℝ (A.toEuclideanLin y)).hasFDerivAt

/-- `bilinGradY A` is the Fréchet gradient of `y ↦ bilinObj A x y`. -/
theorem hasFDerivAt_bilinObj_right (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y' ↦ bilinObj A x y') (innerSL ℝ (bilinGradY A x y)) y := by
  have heq : (fun y' ↦ bilinObj A x y') = fun y' ↦ ⟪A.transpose.toEuclideanLin x, y'⟫_ℝ := by
    ext y'; simp only [bilinObj_def, inner_bilinGrad_adj]
  rw [heq]
  exact (innerSL ℝ (A.transpose.toEuclideanLin x)).hasFDerivAt

/-- Characterization of saddle points of `bilinObj A`: `(xStar, yStar)` is a saddle point if
and only if `A * yStar = 0` and `Aᵀ * xStar = 0`. -/
theorem isSaddlePoint_bilinObj_iff {A : Matrix (Fin n) (Fin m) ℝ}
    (xStar : EuclideanSpace ℝ (Fin n)) (yStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint (bilinObj A) xStar yStar ↔
      A.toEuclideanLin yStar = 0 ∧ A.transpose.toEuclideanLin xStar = 0 := by
  have hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ bilinObj A x y) := fun y ↦ by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
    simp only [bilinObj_def, inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]
  have hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ bilinObj A x y) := fun x ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
    simp only [bilinObj_def, map_add, map_smul, inner_add_right, real_inner_smul_right,
      smul_eq_mul, le_refl]
  rw [isSaddlePoint_iff_grad_eq_zero (hasFDerivAt_bilinObj_left A)
    (hasFDerivAt_bilinObj_right A) hconv hconc]
  rfl

/-- Under `IsFullRankBilinear A`, the Gram matrix `Aᵀ * A` is positive definite. -/
theorem bilinGramPosDef {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    (A.transpose * A).PosDef := by
  have hrank : A.rank = Fintype.card (Fin m) := by simpa using hA.full_rank
  have hinj : Function.Injective A.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective A).1 hrank
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A hinj

/-- Positive definiteness of `Aᵀ * A` implies `A.toEuclideanLin y = 0 ↔ y = 0`. -/
theorem bilin_toEuclideanLin_eq_zero_iff {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : IsFullRankBilinear A) (y : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin y = 0 ↔ y = 0 := by
  refine ⟨fun hAy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
  by_contra hy0
  have hpd := bilinGramPosDef hA
  have hy_ne : y.ofLp ≠ 0 := fun h ↦ hy0 (WithLp.ofLp_injective 2 h)
  have hpos := hpd.re_dotProduct_pos hy_ne
  simp only [RCLike.re_to_real] at hpos
  have hzero : star y.ofLp ⬝ᵥ (A.transpose * A).mulVec y.ofLp = 0 := by
    have hmul : (A.transpose * A).toEuclideanLin y =
        A.transpose.toEuclideanLin (A.toEuclideanLin y) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hinn : ⟪y, (A.transpose * A).toEuclideanLin y⟫_ℝ = 0 := by
      rw [hmul, hAy, map_zero, inner_zero_right]
    rwa [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at hinn
  linarith

/-- Strict positivity of `A.minSingularValue` under `IsFullRankBilinear A`. -/
theorem bilin_minSingularValue_pos {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    0 < A.minSingularValue := by
  rw [Matrix.minSingularValue_pos_iff]
  refine ⟨⟨⟨0, hA.m_pos⟩⟩, fun y₁ y₂ hy ↦ ?_⟩
  have h0 : A.toEuclideanLin (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
  exact sub_eq_zero.1 ((bilin_toEuclideanLin_eq_zero_iff hA (y₁ - y₂)).1 h0)

/-- Strict positivity of the spectral norm `‖A‖` under `IsFullRankBilinear A`. -/
theorem bilin_opNorm_pos {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    0 < ‖A‖ :=
  (bilin_minSingularValue_pos hA).trans_le A.minSingularValue_le_opNorm

/-- Condition number `κ = ‖A‖^2 / A.minSingularValue^2 ≥ 1`. -/
theorem one_le_bilinCondNum {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    1 ≤ bilinCondNum A.minSingularValue ‖A‖ := by
  rw [bilinCondNum_def, one_le_div (sq_pos_of_pos (bilin_minSingularValue_pos hA))]
  exact pow_le_pow_left₀ (bilin_minSingularValue_pos hA).le A.minSingularValue_le_opNorm 2

/-- Theorem 1's bilinear convergence rate factor
`r(ρ, η, σ_min) = 1 - 2ρ + 2ρ² + (1 - ρ) √(4ρ² - η² σ_min²)`. -/
noncomputable def dgdaBilinRate (ρ η sigmaMin : ℝ) : ℝ :=
  1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2)

/-- Definitional unfolding of `dgdaBilinRate`. -/
theorem dgdaBilinRate_def (ρ η sigmaMin : ℝ) :
    dgdaBilinRate ρ η sigmaMin =
      1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2) := by
  unfold dgdaBilinRate; rfl

/-- Optimal bilinear rate `(1 - 1 / (4 * κ))`. -/
noncomputable def dgdaBilinOptRate (κ : ℝ) : ℝ := 1 - 1 / (4 * κ)

/-- Definitional unfolding of `dgdaBilinOptRate`. -/
theorem dgdaBilinOptRate_def (κ : ℝ) : dgdaBilinOptRate κ = 1 - 1 / (4 * κ) := by
  unfold dgdaBilinOptRate; rfl

/-- Evaluation of `dgdaBilinOptRate`. -/
@[simp]
theorem dgdaBilinOptRate_apply (κ : ℝ) : dgdaBilinOptRate κ = 1 - 1 / (4 * κ) := by
  unfold dgdaBilinOptRate; rfl

/-- Rate comparison for eq. (11) at `ρ = 1/2`, `η = 1 / ‖A‖`:
`dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue ≤ 1 - 1 / (4 * κ)`. -/
theorem dgdaBilinRate_half_le_opt {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsFullRankBilinear A) :
    dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue ≤
      dgdaBilinOptRate (bilinCondNum A.minSingularValue ‖A‖) := by
  have hsmin := bilin_minSingularValue_pos hA
  have hsmax := bilin_opNorm_pos hA
  set κ := bilinCondNum A.minSingularValue ‖A‖
  have hκ_inv : 1 / κ = A.minSingularValue ^ 2 / ‖A‖ ^ 2 := by
    dsimp only [κ]; rw [bilinCondNum_def, one_div, inv_div]
  have hrate : dgdaBilinRate (1 / 2) (1 / ‖A‖) A.minSingularValue =
      1 / 2 + 1 / 2 * Real.sqrt (1 - 1 / κ) := by
    dsimp only [dgdaBilinRate]
    rw [hκ_inv]
    have heq : 4 * (1 / 2 : ℝ) ^ 2 - (1 / ‖A‖) ^ 2 * A.minSingularValue ^ 2 =
        1 - A.minSingularValue ^ 2 / ‖A‖ ^ 2 := by ring
    rw [heq]; ring
  have hsqrt : Real.sqrt (1 - 1 / κ) ≤ 1 - 1 / (2 * κ) := by
    have h1κ : 1 ≤ κ := one_le_bilinCondNum hA
    have hrhs : 0 ≤ 1 - 1 / (2 * κ) := by
      have : 1 / (2 * κ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hsq : (1 - 1 / (2 * κ)) ^ 2 - (1 - 1 / κ) = (1 / (2 * κ)) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / (2 * κ)), hsq]
  rw [hrate, dgdaBilinOptRate_def]
  calc
    1 / 2 + 1 / 2 * Real.sqrt (1 - 1 / κ)
        ≤ 1 / 2 + 1 / 2 * (1 - 1 / (2 * κ)) := by gcongr
    _ = 1 - 1 / (4 * κ) := by ring

end BilinearSetup

section TwoByTwoComplexBlock

/-- Complex 2×2 DGDA step for `(c, chat)` with parameter `t = η σ`:
`c' = (1 - ρ + i t) c + ρ chat`, `chat' = ρ c + (1 - ρ) chat`. -/
noncomputable def dgdaBlockStep (ρ t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (((1 - ρ : ℝ) : ℂ) * z.1 + (t : ℂ) * Complex.I * z.1 + (ρ : ℂ) * z.2,
    (ρ : ℂ) * z.1 + ((1 - ρ : ℝ) : ℂ) * z.2)

/-- Definitional unfolding of `dgdaBlockStep`. -/
theorem dgdaBlockStep_def (ρ t : ℝ) (z : ℂ × ℂ) :
    dgdaBlockStep ρ t z =
      (((1 - ρ : ℝ) : ℂ) * z.1 + (t : ℂ) * Complex.I * z.1 + (ρ : ℂ) * z.2,
        (ρ : ℂ) * z.1 + ((1 - ρ : ℝ) : ℂ) * z.2) := by
  unfold dgdaBlockStep; rfl

/-- Complex 2×2 DGDA block sequence. -/
noncomputable def dgdaBlockSeq (ρ t : ℝ) (z₀ : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => z₀
  | k + 1 => dgdaBlockStep ρ t (dgdaBlockSeq ρ t z₀ k)

/-- Zero-th iterate of `dgdaBlockSeq`. -/
@[simp]
theorem dgdaBlockSeq_zero (ρ t : ℝ) (z₀ : ℂ × ℂ) : dgdaBlockSeq ρ t z₀ 0 = z₀ := by
  simp [dgdaBlockSeq]

/-- Step recurrence of `dgdaBlockSeq`. -/
@[simp]
theorem dgdaBlockSeq_succ (ρ t : ℝ) (z₀ : ℂ × ℂ) (k : ℕ) :
    dgdaBlockSeq ρ t z₀ (k + 1) = dgdaBlockStep ρ t (dgdaBlockSeq ρ t z₀ k) := by
  simp [dgdaBlockSeq]

/-- Sum of squared moduli `|z₁|² + |z₂|²`. -/
noncomputable def pairNormSq (z : ℂ × ℂ) : ℝ :=
  Complex.normSq z.1 + Complex.normSq z.2

/-- Definitional unfolding of `pairNormSq`. -/
theorem pairNormSq_def (z : ℂ × ℂ) : pairNormSq z = Complex.normSq z.1 + Complex.normSq z.2 := by
  unfold pairNormSq; rfl

private lemma complex_normSq_add_le (u v : ℂ) :
    Complex.normSq (u + v) ≤ 2 * Complex.normSq u + 2 * Complex.normSq v := by
  have h1 : Complex.normSq (u + v) + Complex.normSq (u - v) =
      2 * Complex.normSq u + 2 * Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  linarith [Complex.normSq_nonneg (u - v)]

private lemma complex_normSq_pow (z : ℂ) (k : ℕ) :
    Complex.normSq (z ^ k) = Complex.normSq z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Complex.normSq_mul, ih, pow_succ']

/-- Exact closed-form eigenvalue magnitude `1 - 2ρ + 2ρ² ± (1 - ρ) √(4ρ² - t²)`
when `4ρ² - t² ≥ 0`. -/
theorem dgdaBilinRate_eq_branch {ρ t : ℝ} (ht2 : t ≤ 2 * ρ) (ht_neg : -(2 * ρ) ≤ t) :
    let s := Real.sqrt (4 * ρ ^ 2 - t ^ 2)
    let μPlus : ℂ := ((1 - ρ + s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
    let μMinus : ℂ := ((1 - ρ - s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
    Complex.normSq μPlus = 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * s ∧
      Complex.normSq μMinus = 1 - 2 * ρ + 2 * ρ ^ 2 - (1 - ρ) * s := by
  intro s μPlus μMinus
  have hs0 : 0 ≤ 4 * ρ ^ 2 - t ^ 2 := by nlinarith
  have hs2 : s ^ 2 = 4 * ρ ^ 2 - t ^ 2 := Real.sq_sqrt hs0
  have h1 : Complex.normSq μPlus = (1 - ρ + s / 2) ^ 2 + (t / 2) ^ 2 := by
    simp only [μPlus]
    simpa using Complex.normSq_add_mul_I (1 - ρ + s / 2) (t / 2)
  have h2 : Complex.normSq μMinus = (1 - ρ - s / 2) ^ 2 + (t / 2) ^ 2 := by
    simp only [μMinus]
    simpa using Complex.normSq_add_mul_I (1 - ρ - s / 2) (t / 2)
  exact ⟨by rw [h1]; nlinarith [hs2], by rw [h2]; nlinarith [hs2]⟩

/-- Diagonalizable 2×2 block bound for `0 < ρ < 1` and `0 ≤ t < 2 * ρ`:
`pairNormSq (dgdaBlockSeq ρ t z₀ k) ≤ (16 * ρ² / (4ρ² - t²)) * r^k * pairNormSq z₀`. -/
theorem dgdaBlockSeq_diag_bound {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht0 : 0 ≤ t) (htlt : t < 2 * ρ) (z₀ : ℂ × ℂ) (k : ℕ) :
    let s := Real.sqrt (4 * ρ ^ 2 - t ^ 2)
    let r := 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * s
    pairNormSq (dgdaBlockSeq ρ t z₀ k) ≤ (16 * ρ ^ 2 / s ^ 2) * r ^ k * pairNormSq z₀ := by
  intro s r
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs2 : s ^ 2 = 4 * ρ ^ 2 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  let μPlus : ℂ := ((1 - ρ + s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  let μMinus : ℂ := ((1 - ρ - s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  let qPlus : ℂ := ((s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I
  let qMinus : ℂ := ((-s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I
  let α : ℂ := (-qMinus * z₀.1 + (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ))
  let β : ℂ := (qPlus * z₀.1 - (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ))
  have hq_diff : qPlus - qMinus = (s : ℂ) := by
    simp only [qPlus, qMinus]; push_cast; ring
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hrs : ((ρ : ℂ) * (s : ℂ)) ≠ 0 := mul_ne_zero hρC hsC
  have hz0_decomp : z₀ = (α * (ρ : ℂ) + β * (ρ : ℂ), α * qPlus + β * qMinus) := by
    refine Prod.ext ?_ ?_
    · dsimp only [α, β]
      calc
        z₀.1 = (z₀.1 * (s : ℂ)) * ((ρ : ℂ) / ((ρ : ℂ) * (s : ℂ))) := by
              field_simp [hρC, hsC]
        _ = (z₀.1 * (qPlus - qMinus)) * (ρ : ℂ) / ((ρ : ℂ) * (s : ℂ)) := by
              rw [hq_diff]; ring
        _ = (-qMinus * z₀.1 + (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ)) * (ρ : ℂ) +
              (qPlus * z₀.1 - (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ)) * (ρ : ℂ) := by
              field_simp [hρC, hsC]; ring
    · dsimp only [α, β]
      calc
        z₀.2 = (z₀.2 * (s : ℂ)) * ((ρ : ℂ) / ((ρ : ℂ) * (s : ℂ))) := by
              field_simp [hρC, hsC]
        _ = (z₀.2 * (qPlus - qMinus)) * (ρ : ℂ) / ((ρ : ℂ) * (s : ℂ)) := by
              rw [hq_diff]; ring
        _ = (-qMinus * z₀.1 + (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ)) * qPlus +
              (qPlus * z₀.1 - (ρ : ℂ) * z₀.2) / ((ρ : ℂ) * (s : ℂ)) * qMinus := by
              field_simp [hρC, hsC]; ring
  have hs_C : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 4 * (ρ : ℂ) ^ 2 := by
    have h := congrArg (Complex.ofReal) hs2
    push_cast at h ⊢
    linear_combination h
  have hstep_eig1 : ∀ c : ℂ, dgdaBlockStep ρ t (c * (ρ : ℂ), c * qPlus) =
      (μPlus * c * (ρ : ℂ), μPlus * c * qPlus) := fun c ↦ by
    simp only [dgdaBlockStep, μPlus, qPlus]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · have hid : (ρ : ℂ) ^ 2 +
          ((1 - ρ : ℝ) : ℂ) * (((s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I) -
          (((1 - ρ + s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) *
            (((s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast
        calc
          _ = (1 / 4 : ℂ) * (4 * (ρ : ℂ) ^ 2 - (s : ℂ) ^ 2 - (t : ℂ) ^ 2) +
                (1 / 4 : ℂ) * (t : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
          _ = 0 := by rw [Complex.I_sq]; linear_combination (-1 / 4 : ℂ) * hs_C
      push_cast at hid ⊢
      linear_combination c * hid
  have hstep_eig2 : ∀ c : ℂ, dgdaBlockStep ρ t (c * (ρ : ℂ), c * qMinus) =
      (μMinus * c * (ρ : ℂ), μMinus * c * qMinus) := fun c ↦ by
    simp only [dgdaBlockStep, μMinus, qMinus]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · have hid : (ρ : ℂ) ^ 2 +
          ((1 - ρ : ℝ) : ℂ) * (((-s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I) -
          (((1 - ρ - s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) *
            (((-s / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast
        calc
          _ = (1 / 4 : ℂ) * (4 * (ρ : ℂ) ^ 2 - (s : ℂ) ^ 2 - (t : ℂ) ^ 2) +
                (1 / 4 : ℂ) * (t : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
          _ = 0 := by rw [Complex.I_sq]; linear_combination (-1 / 4 : ℂ) * hs_C
      push_cast at hid ⊢
      linear_combination c * hid
  have hstep_lin : ∀ u v : ℂ × ℂ,
      dgdaBlockStep ρ t (u.1 + v.1, u.2 + v.2) =
        ((dgdaBlockStep ρ t u).1 + (dgdaBlockStep ρ t v).1,
         (dgdaBlockStep ρ t u).2 + (dgdaBlockStep ρ t v).2) := fun u v ↦ by
    simp only [dgdaBlockStep]; refine Prod.ext (by ring) (by ring)
  have hseq_k : ∀ k : ℕ, dgdaBlockSeq ρ t z₀ k =
      (μPlus ^ k * α * (ρ : ℂ) + μMinus ^ k * β * (ρ : ℂ),
       μPlus ^ k * α * qPlus + μMinus ^ k * β * qMinus) := fun k ↦ by
    induction k with
    | zero => simpa [dgdaBlockSeq] using hz0_decomp
    | succ k ih =>
      rw [dgdaBlockSeq_succ, ih]
      rw [hstep_lin (μPlus ^ k * α * (ρ : ℂ), μPlus ^ k * α * qPlus)
          (μMinus ^ k * β * (ρ : ℂ), μMinus ^ k * β * qMinus),
        hstep_eig1 (μPlus ^ k * α), hstep_eig2 (μMinus ^ k * β)]
      refine Prod.ext (by rw [pow_succ']; ring) (by rw [pow_succ']; ring)
  have hμ := dgdaBilinRate_eq_branch htlt.le (by linarith)
  have hμP : Complex.normSq μPlus = r := hμ.1
  have hμM : Complex.normSq μMinus ≤ r := by
    rw [hμ.2]
    linarith [hμ.1, mul_nonneg (sub_nonneg.2 hρ1.le) hs_pos.le]
  have hr_nn : 0 ≤ r := by rw [← hμP]; exact Complex.normSq_nonneg μPlus
  have hqP_sq : Complex.normSq qPlus = ρ ^ 2 := by
    have h : Complex.normSq qPlus = (s / 2) ^ 2 + (-t / 2) ^ 2 := by
      simp only [qPlus, sub_eq_add_neg, ← neg_mul]
      simpa [div_eq_mul_inv] using Complex.normSq_add_mul_I (s / 2) (-t / 2)
    rw [h]; nlinarith [hs2]
  have hqM_sq : Complex.normSq qMinus = ρ ^ 2 := by
    have h : Complex.normSq qMinus = (-s / 2) ^ 2 + (-t / 2) ^ 2 := by
      simp only [qMinus, sub_eq_add_neg, ← neg_mul]
      simpa [div_eq_mul_inv] using Complex.normSq_add_mul_I (-s / 2) (-t / 2)
    rw [h]; nlinarith [hs2]
  have hzk := hseq_k k
  have h1 : Complex.normSq (dgdaBlockSeq ρ t z₀ k).1 ≤
      2 * Complex.normSq μPlus ^ k * Complex.normSq α * ρ ^ 2 +
        2 * Complex.normSq μMinus ^ k * Complex.normSq β * ρ ^ 2 := by
    have h := complex_normSq_add_le (μPlus ^ k * α * (ρ : ℂ)) (μMinus ^ k * β * (ρ : ℂ))
    simp only [Complex.normSq_mul, complex_normSq_pow, Complex.normSq_ofReal] at h
    rw [hzk]
    dsimp only
    linarith
  have h2 : Complex.normSq (dgdaBlockSeq ρ t z₀ k).2 ≤
      2 * Complex.normSq μPlus ^ k * Complex.normSq α * ρ ^ 2 +
        2 * Complex.normSq μMinus ^ k * Complex.normSq β * ρ ^ 2 := by
    have h := complex_normSq_add_le (μPlus ^ k * α * qPlus) (μMinus ^ k * β * qMinus)
    simp only [Complex.normSq_mul, complex_normSq_pow, hqP_sq, hqM_sq] at h
    rw [hzk]
    dsimp only
    linarith
  have hαβ : Complex.normSq α + Complex.normSq β ≤ 4 / s ^ 2 * pairNormSq z₀ := by
    have hα : Complex.normSq α * (ρ ^ 2 * s ^ 2) ≤
        2 * ρ ^ 2 * (Complex.normSq z₀.1 + Complex.normSq z₀.2) := by
      have hmul : α * ((ρ : ℂ) * (s : ℂ)) = -qMinus * z₀.1 + (ρ : ℂ) * z₀.2 :=
        div_mul_cancel₀ _ hrs
      have hn := congrArg Complex.normSq hmul
      simp only [Complex.normSq_mul, Complex.normSq_ofReal] at hn
      have hle := complex_normSq_add_le (-qMinus * z₀.1) ((ρ : ℂ) * z₀.2)
      simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, hqM_sq] at hle
      nlinarith [hn, hle]
    have hβ : Complex.normSq β * (ρ ^ 2 * s ^ 2) ≤
        2 * ρ ^ 2 * (Complex.normSq z₀.1 + Complex.normSq z₀.2) := by
      have hmul : β * ((ρ : ℂ) * (s : ℂ)) = qPlus * z₀.1 - (ρ : ℂ) * z₀.2 :=
        div_mul_cancel₀ _ hrs
      have hn := congrArg Complex.normSq hmul
      simp only [Complex.normSq_mul, Complex.normSq_ofReal] at hn
      have hle := complex_normSq_add_le (qPlus * z₀.1) (-(ρ : ℂ) * z₀.2)
      simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, hqP_sq,
        neg_mul] at hle
      rw [sub_eq_add_neg] at hn
      nlinarith [hn, hle]
    have hsum : (Complex.normSq α + Complex.normSq β) * (ρ ^ 2 * s ^ 2) ≤
        4 * ρ ^ 2 * pairNormSq z₀ := by
      dsimp only [pairNormSq]; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs_pos)]
    have hmul' : (Complex.normSq α + Complex.normSq β) * s ^ 2 * ρ ^ 2 ≤
        (4 * pairNormSq z₀) * ρ ^ 2 := by nlinarith [hsum]
    exact le_of_mul_le_mul_right hmul' (sq_pos_of_pos hρ0)
  have hpowP : Complex.normSq μPlus ^ k = r ^ k := by rw [hμP]
  have hpowM : Complex.normSq μMinus ^ k ≤ r ^ k :=
    pow_le_pow_left₀ (Complex.normSq_nonneg _) hμM k
  have hcomb : pairNormSq (dgdaBlockSeq ρ t z₀ k) ≤
      4 * ρ ^ 2 * r ^ k * (Complex.normSq α + Complex.normSq β) := by
    dsimp only [pairNormSq]
    have hαnn : 0 ≤ Complex.normSq α := Complex.normSq_nonneg _
    have hβnn : 0 ≤ Complex.normSq β := Complex.normSq_nonneg _
    have hPnn : 0 ≤ Complex.normSq μPlus := Complex.normSq_nonneg _
    have hP_le : Complex.normSq μPlus ≤ r := hμP.le
    have hpowP' : Complex.normSq μPlus ^ k ≤ r ^ k := pow_le_pow_left₀ hPnn hP_le k
    calc
      Complex.normSq (dgdaBlockSeq ρ t z₀ k).1 + Complex.normSq (dgdaBlockSeq ρ t z₀ k).2
          ≤ 4 * ρ ^ 2 * (Complex.normSq μPlus ^ k * Complex.normSq α +
              Complex.normSq μMinus ^ k * Complex.normSq β) := by linarith
      _ ≤ 4 * ρ ^ 2 * (r ^ k * Complex.normSq α + r ^ k * Complex.normSq β) := by gcongr
      _ = 4 * ρ ^ 2 * r ^ k * (Complex.normSq α + Complex.normSq β) := by ring
  calc
    pairNormSq (dgdaBlockSeq ρ t z₀ k)
        ≤ 4 * ρ ^ 2 * r ^ k * (Complex.normSq α + Complex.normSq β) := hcomb
    _ ≤ 4 * ρ ^ 2 * r ^ k * (4 / s ^ 2 * pairNormSq z₀) := by gcongr
    _ = 16 * ρ ^ 2 / s ^ 2 * r ^ k * pairNormSq z₀ := by ring

/-- At the defective Jordan boundary `t = 2 * ρ`, `B = μ I + N` with `N² = 0`, yielding
`pairNormSq (dgdaBlockSeq ρ (2 * ρ) z₀ k) ≤ 16 (k + 1)² r^k pairNormSq z₀`. -/
theorem dgdaBlockSeq_jordan_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (z₀ : ℂ × ℂ) (k : ℕ) :
    let r := 1 - 2 * ρ + 2 * ρ ^ 2
    pairNormSq (dgdaBlockSeq ρ (2 * ρ) z₀ k) ≤
      (16 * ((k : ℝ) + 1) ^ 2 * r ^ k) * pairNormSq z₀ := by
  intro r
  let μ : ℂ := ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.I
  let N1 : ℂ × ℂ → ℂ × ℂ := fun z ↦
    ((ρ : ℂ) * Complex.I * z.1 + (ρ : ℂ) * z.2, (ρ : ℂ) * z.1 - (ρ : ℂ) * Complex.I * z.2)
  have hstep : ∀ z : ℂ × ℂ, dgdaBlockStep ρ (2 * ρ) z =
      (μ * z.1 + (N1 z).1, μ * z.2 + (N1 z).2) := fun z ↦ by
    simp only [dgdaBlockStep, μ, N1]
    push_cast
    refine Prod.ext (by ring) (by ring)
  have hN2 : ∀ z : ℂ × ℂ, N1 (N1 z) = (0, 0) := fun z ↦ by
    simp only [N1]
    refine Prod.ext ?_ ?_
    · calc
        _ = (ρ : ℂ) ^ 2 * (Complex.I ^ 2 + 1) * z.1 := by ring
        _ = 0 := by simp [Complex.I_sq]
    · calc
        _ = (ρ : ℂ) ^ 2 * (Complex.I ^ 2 + 1) * z.2 := by ring
        _ = 0 := by simp [Complex.I_sq]
  have hN1_scale : ∀ (c : ℂ) (z : ℂ × ℂ), N1 (c * z.1, c * z.2) = (c * (N1 z).1, c * (N1 z).2) :=
    fun c z ↦ by simp only [N1]; refine Prod.ext (by ring) (by ring)
  have hseq : ∀ k : ℕ, dgdaBlockSeq ρ (2 * ρ) z₀ k =
      match k with
      | 0 => z₀
      | k' + 1 =>
        (μ ^ (k' + 1) * z₀.1 + ((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).1,
         μ ^ (k' + 1) * z₀.2 + ((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).2) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [dgdaBlockSeq_succ, ih]
      cases k with
      | zero =>
        rw [hstep]
        simp [pow_zero]
      | succ k' =>
        rw [hstep]
        dsimp only
        have hN_add : ∀ a b : ℂ × ℂ,
            N1 (a.1 + b.1, a.2 + b.2) = ((N1 a).1 + (N1 b).1, (N1 a).2 + (N1 b).2) :=
          fun a b ↦ by simp only [N1]; refine Prod.ext (by ring) (by ring)
        rw [hN_add (μ ^ (k' + 1) * z₀.1, μ ^ (k' + 1) * z₀.2)
            (((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).1,
             ((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).2),
          hN1_scale, hN1_scale, hN2 z₀]
        refine Prod.ext ?_ ?_ <;>
        · push_cast; rw [pow_succ' μ (k' + 1)]; ring
  have hμ_sq : Complex.normSq μ = r := by
    have h : Complex.normSq μ = (1 - ρ) ^ 2 + ρ ^ 2 := by
      simp only [μ]
      simpa using Complex.normSq_add_mul_I (1 - ρ) ρ
    rw [h]; dsimp only [r]; ring
  have hr_pos : 0 < r := by dsimp only [r]; nlinarith [sq_nonneg (2 * ρ - 1)]
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := by dsimp only [r]; nlinarith [sq_nonneg (2 * ρ - 1)]
  have hN1_bound : pairNormSq (N1 z₀) ≤ 4 * ρ ^ 2 * pairNormSq z₀ := by
    have ha := complex_normSq_add_le ((ρ : ℂ) * Complex.I * z₀.1) ((ρ : ℂ) * z₀.2)
    have hb := complex_normSq_add_le ((ρ : ℂ) * z₀.1) (-((ρ : ℂ) * Complex.I * z₀.2))
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one] at ha hb
    dsimp only [pairNormSq, N1]
    rw [sub_eq_add_neg]
    nlinarith [ha, hb]
  have hz_nn : 0 ≤ pairNormSq z₀ := by
    dsimp only [pairNormSq]; linarith [Complex.normSq_nonneg z₀.1, Complex.normSq_nonneg z₀.2]
  cases k with
  | zero =>
    rw [hseq 0, pow_zero, mul_one]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    linarith
  | succ k' =>
    rw [hseq (k' + 1)]
    have ha := complex_normSq_add_le (μ ^ (k' + 1) * z₀.1) (((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).1)
    have hb := complex_normSq_add_le (μ ^ (k' + 1) * z₀.2) (((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).2)
    simp only [Complex.normSq_mul, complex_normSq_pow, Complex.normSq_natCast, hμ_sq] at ha hb
    have hcomb : pairNormSq
        (μ ^ (k' + 1) * z₀.1 + ((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).1,
         μ ^ (k' + 1) * z₀.2 + ((k' + 1 : ℕ) : ℂ) * μ ^ k' * (N1 z₀).2) ≤
        2 * r ^ (k' + 1) * pairNormSq z₀ +
          2 * ((k' : ℝ) + 1) ^ 2 * r ^ k' * (4 * ρ ^ 2 * pairNormSq z₀) := by
      push_cast at ha hb ⊢
      have hmul : 2 * ((k' : ℝ) + 1) ^ 2 * r ^ k' * pairNormSq (N1 z₀) ≤
          2 * ((k' : ℝ) + 1) ^ 2 * r ^ k' * (4 * ρ ^ 2 * pairNormSq z₀) := by
        gcongr
      dsimp only [pairNormSq] at ha hb hmul ⊢
      have hsqk : ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = ((k' : ℝ) + 1) ^ 2 := by ring
      rw [hsqk] at ha hb
      linarith [ha, hb, hmul]
    have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ0, hρ1]
    have hpow_le : r ^ k' ≤ 2 * r ^ (k' + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k', hr_ge_half]
    have hstep1 : 2 * ((k' : ℝ) + 1) ^ 2 * r ^ k' * (4 * ρ ^ 2 * pairNormSq z₀) ≤
        16 * ((k' : ℝ) + 1) ^ 2 * r ^ (k' + 1) * pairNormSq z₀ := by
      have h1 : 4 * ρ ^ 2 * pairNormSq z₀ ≤ 4 * pairNormSq z₀ := by nlinarith [hρsq, hz_nn]
      calc
        2 * ((k' : ℝ) + 1) ^ 2 * r ^ k' * (4 * ρ ^ 2 * pairNormSq z₀)
            ≤ 2 * ((k' : ℝ) + 1) ^ 2 * (2 * r ^ (k' + 1)) * (4 * pairNormSq z₀) := by gcongr
        _ = 16 * ((k' : ℝ) + 1) ^ 2 * r ^ (k' + 1) * pairNormSq z₀ := by ring
    have hstep2 : 2 * r ^ (k' + 1) * pairNormSq z₀ +
        16 * ((k' : ℝ) + 1) ^ 2 * r ^ (k' + 1) * pairNormSq z₀ ≤
        16 * (((k' + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ (k' + 1) * pairNormSq z₀ := by
      push_cast
      have hpoly : 2 + 16 * ((k' : ℝ) + 1) ^ 2 ≤ 16 * ((k' : ℝ) + 1 + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k']
      nlinarith [mul_nonneg (pow_nonneg hr_pos.le (k' + 1)) hz_nn]
    exact hcomb.trans (by linarith)

/-- Real 4-coordinate block step for `(a, ahat, b, bhat)` with parameter `t = η σ`. -/
noncomputable def realBlockStep (ρ t : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((1 - ρ) * v.1 - t * v.2.2.1 + ρ * v.2.1,
   ρ * v.1 + (1 - ρ) * v.2.1,
   (1 - ρ) * v.2.2.1 + t * v.1 + ρ * v.2.2.2,
   ρ * v.2.2.1 + (1 - ρ) * v.2.2.2)

/-- Definitional unfolding of `realBlockStep`. -/
theorem realBlockStep_def (ρ t a ahat b bhat : ℝ) :
    realBlockStep ρ t (a, ahat, b, bhat) =
      ((1 - ρ) * a - t * b + ρ * ahat,
       ρ * a + (1 - ρ) * ahat,
       (1 - ρ) * b + t * a + ρ * bhat,
       ρ * b + (1 - ρ) * bhat) := by
  unfold realBlockStep; rfl

/-- Evaluation of `realBlockStep`. -/
@[simp]
theorem realBlockStep_apply (ρ t a ahat b bhat : ℝ) :
    realBlockStep ρ t (a, ahat, b, bhat) =
      ((1 - ρ) * a - t * b + ρ * ahat,
       ρ * a + (1 - ρ) * ahat,
       (1 - ρ) * b + t * a + ρ * bhat,
       ρ * b + (1 - ρ) * bhat) := by
  unfold realBlockStep; rfl

/-- Real 4-coordinate block sequence. -/
noncomputable def realBlockSeq (ρ t : ℝ) (v₀ : ℝ × ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => v₀
  | k + 1 => realBlockStep ρ t (realBlockSeq ρ t v₀ k)

/-- Zero-th iterate of `realBlockSeq`. -/
@[simp]
theorem realBlockSeq_zero (ρ t : ℝ) (v₀ : ℝ × ℝ × ℝ × ℝ) :
    realBlockSeq ρ t v₀ 0 = v₀ := by
  simp [realBlockSeq]

/-- Step recurrence of `realBlockSeq`. -/
@[simp]
theorem realBlockSeq_succ (ρ t : ℝ) (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    realBlockSeq ρ t v₀ (k + 1) = realBlockStep ρ t (realBlockSeq ρ t v₀ k) := by
  simp [realBlockSeq]

/-- Sum of squares for a 4-tuple `(a, ahat, b, bhat)`. -/
def realBlockEnergy (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

/-- Definitional unfolding of `realBlockEnergy`. -/
theorem realBlockEnergy_def (v : ℝ × ℝ × ℝ × ℝ) :
    realBlockEnergy v = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
  unfold realBlockEnergy; rfl

/-- Evaluation of `realBlockEnergy`. -/
@[simp]
theorem realBlockEnergy_apply (a ahat b bhat : ℝ) :
    realBlockEnergy (a, ahat, b, bhat) = a ^ 2 + ahat ^ 2 + b ^ 2 + bhat ^ 2 := by
  unfold realBlockEnergy; rfl

private lemma realBlockSeq_to_complex (ρ t : ℝ) (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    let z₀ : ℂ × ℂ := ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
      (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I)
    let vk := realBlockSeq ρ t v₀ k
    dgdaBlockSeq ρ t z₀ k = ((vk.1 : ℂ) + (vk.2.2.1 : ℂ) * Complex.I,
      (vk.2.1 : ℂ) + (vk.2.2.2 : ℂ) * Complex.I) := by
  intro z₀ vk
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [vk] at ih ⊢
    rw [dgdaBlockSeq_succ, realBlockSeq_succ, ih, dgdaBlockStep_def, realBlockStep_def]
    refine Prod.ext ?_ ?_
    · simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      calc
        ((1 : ℂ) - ↑ρ) *
              (↑(realBlockSeq ρ t v₀ k).1 + ↑(realBlockSeq ρ t v₀ k).2.2.1 * Complex.I) +
            ↑t * Complex.I *
              (↑(realBlockSeq ρ t v₀ k).1 + ↑(realBlockSeq ρ t v₀ k).2.2.1 * Complex.I) +
            ↑ρ * (↑(realBlockSeq ρ t v₀ k).2.1 + ↑(realBlockSeq ρ t v₀ k).2.2.2 * Complex.I)
            = ((1 : ℂ) - ↑ρ) * ↑(realBlockSeq ρ t v₀ k).1 +
              ↑t * ↑(realBlockSeq ρ t v₀ k).2.2.1 * Complex.I ^ 2 +
              ↑ρ * ↑(realBlockSeq ρ t v₀ k).2.1 +
              (((1 : ℂ) - ↑ρ) * ↑(realBlockSeq ρ t v₀ k).2.2.1 +
                ↑t * ↑(realBlockSeq ρ t v₀ k).1 +
                ↑ρ * ↑(realBlockSeq ρ t v₀ k).2.2.2) * Complex.I := by ring
        _ = _ := by rw [Complex.I_sq]; push_cast; ring
    · push_cast; ring

/-- Equality between real 4-coordinate block energy and complex pair squared modulus. -/
theorem realBlockEnergy_eq_pairNormSq (ρ t : ℝ) (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    realBlockEnergy (realBlockSeq ρ t v₀ k) =
      pairNormSq (dgdaBlockSeq ρ t ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
        (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I) k) := by
  rw [realBlockSeq_to_complex]
  dsimp only [realBlockEnergy, pairNormSq]
  rw [Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  ring

/-- Uniform bound `(k + 1)² * q^k ≤ 16 / (1 - q)²` for `0 ≤ q < 1`. -/
theorem nat_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * q ^ k ≤ 16 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  by_cases hqzero : q = 0
  · subst hqzero
    cases k with
    | zero => norm_num
    | succ k' => simp
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqzero)
    set δ : ℝ := (1 - q) / q
    have hδ : 0 < δ := div_pos h1q hqpos
    have hinv : q⁻¹ = 1 + δ := by
      dsimp only [δ]; field_simp [hqpos.ne']; ring
    have hind : ∀ (d : ℝ) (hd : 0 ≤ d) (m : ℕ),
        1 + (m : ℝ) * d + (m : ℝ) * ((m : ℝ) - 1) / 2 * d ^ 2 ≤ (1 + d) ^ m := by
      intro d hd m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        have h1 : (1 + d) * (1 + (m : ℝ) * d + (m : ℝ) * ((m : ℝ) - 1) / 2 * d ^ 2) ≤
            (1 + d) * (1 + d) ^ m := mul_le_mul_of_nonneg_left ih (by linarith)
        have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
          cases m with
          | zero => simp
          | succ m' =>
            have : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
            push_cast
            nlinarith
        have hmnn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hexpand : 1 + ((m : ℝ) + 1) * d +
            ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 * d ^ 2 ≤
            (1 + d) * (1 + (m : ℝ) * d + (m : ℝ) * ((m : ℝ) - 1) / 2 * d ^ 2) := by
          have hdiff : (1 + d) * (1 + (m : ℝ) * d + (m : ℝ) * ((m : ℝ) - 1) / 2 * d ^ 2) -
              (1 + ((m : ℝ) + 1) * d + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 * d ^ 2) =
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * d ^ 3 := by ring
          have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
          linarith [mul_nonneg hnn hd3, hdiff]
        push_cast
        simp only [pow_one, sq] at h1 hexpand ⊢
        exact hexpand.trans (h1.trans_eq (pow_succ' (1 + d) m).symm)
    have hm := hind δ hδ.le (k + 2)
    have hm' : ((k : ℝ) + 1) ^ 2 * δ ^ 2 / 2 ≤ (1 + δ) ^ (k + 2) := by
      have h12 : ((k : ℝ) + 1) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos1 : 0 ≤ 1 + ((k + 2 : ℕ) : ℝ) * δ := by positivity
      have hmid : ((k : ℝ) + 1) ^ 2 * δ ^ 2 / 2 ≤
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 * δ ^ 2 := by
        nlinarith [sq_nonneg δ]
      linarith [hm, hpos1, hmid]
    have hqpow : (1 + δ) ^ (k + 2) = (q ^ k)⁻¹ * (q ^ 2)⁻¹ := by
      rw [← hinv, pow_add, inv_pow, inv_pow, mul_comm]
    rw [hqpow] at hm'
    have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hqpos
    have hqkpos : 0 < q ^ k := pow_pos hqpos k
    have hmul : ((k : ℝ) + 1) ^ 2 * q ^ k ≤ 2 / (δ ^ 2 * q ^ 2) := by
      have h1 : ((k : ℝ) + 1) ^ 2 * δ ^ 2 / 2 * (q ^ k * q ^ 2) ≤ 1 := by
        calc
          ((k : ℝ) + 1) ^ 2 * δ ^ 2 / 2 * (q ^ k * q ^ 2)
              ≤ (q ^ k)⁻¹ * (q ^ 2)⁻¹ * (q ^ k * q ^ 2) :=
                mul_le_mul_of_nonneg_right hm' (mul_nonneg hqkpos.le hq2pos.le)
          _ = 1 := by field_simp [hqkpos.ne', hq2pos.ne']
      rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) hq2pos)]
      nlinarith [h1]
    have hδq : δ ^ 2 * q ^ 2 = (1 - q) ^ 2 := by dsimp only [δ]; field_simp [hqpos.ne']
    rw [hδq] at hmul
    have h2_16 : 2 / (1 - q) ^ 2 ≤ 16 / (1 - q) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (1 - q))
    exact hmul.trans h2_16

/-- Universal real 4×4 block bound when `0 < ρ < 1` and `0 < sigmaMin ≤ σ`, `η * σ ≤ 2 * ρ`. -/
theorem realBlockSeq_poly_bound {ρ η σ sigmaMin : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hsig : sigmaMin ≤ σ)
    (hsigMax : η * σ ≤ 2 * ρ) (hsigMinPos : 0 < sigmaMin)
    (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    realBlockEnergy (realBlockSeq ρ (η * σ) v₀ k) ≤
      max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
        ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η sigmaMin) ^ k * realBlockEnergy v₀ := by
  have ht0 : 0 ≤ η * σ := by nlinarith [hsigMinPos, hsig]
  have hrate_mono : 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ≤
      dgdaBilinRate ρ η sigmaMin := by
    rw [dgdaBilinRate]
    have h1 : η * sigmaMin ≤ η * σ := mul_le_mul_of_nonneg_left hsig hη0.le
    have hsq : η ^ 2 * sigmaMin ^ 2 ≤ (η * σ) ^ 2 := by
      have h0 : 0 ≤ η * sigmaMin := mul_nonneg hη0.le hsigMinPos.le
      nlinarith
    have hrt : Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ≤
        Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [sub_nonneg.2 hρ1.le]
  have hr_nn : 0 ≤ 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) := by
    have hbranch := dgdaBilinRate_eq_branch hsigMax (by linarith)
    rw [← hbranch.1]
    exact Complex.normSq_nonneg _
  rw [realBlockEnergy_eq_pairNormSq, ← realBlockSeq_zero ρ (η * σ) v₀,
    realBlockEnergy_eq_pairNormSq]
  simp only [dgdaBlockSeq_zero]
  set z₀ : ℂ × ℂ := ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
    (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I)
  have hz0_nn : 0 ≤ pairNormSq z₀ := by
    dsimp only [pairNormSq]; linarith [Complex.normSq_nonneg z₀.1, Complex.normSq_nonneg z₀.2]
  rcases eq_or_lt_of_le hsigMax with hEq | hLt
  · have hstep0 := dgdaBlockSeq_jordan_bound hρ0 hρ1 z₀ k
    dsimp only at hstep0
    have hstep : pairNormSq (dgdaBlockSeq ρ (η * σ) z₀ k) ≤
        16 * ((k : ℝ) + 1) ^ 2 * (1 - 2 * ρ + 2 * ρ ^ 2) ^ k * pairNormSq z₀ := by
      rw [hEq]; exact hstep0
    have hr_le' : 1 - 2 * ρ + 2 * ρ ^ 2 ≤ dgdaBilinRate ρ η sigmaMin := by
      have hrt0 : 0 ≤ (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2) :=
        mul_nonneg (sub_nonneg.2 hρ1.le) (Real.sqrt_nonneg _)
      dsimp only [dgdaBilinRate]; linarith
    have hr0_nn : 0 ≤ 1 - 2 * ρ + 2 * ρ ^ 2 := by nlinarith [sq_nonneg (2 * ρ - 1)]
    have hpow : (1 - 2 * ρ + 2 * ρ ^ 2) ^ k ≤ (dgdaBilinRate ρ η sigmaMin) ^ k :=
      pow_le_pow_left₀ hr0_nn hr_le' k
    calc
      pairNormSq (dgdaBlockSeq ρ (η * σ) z₀ k)
          ≤ 16 * ((k : ℝ) + 1) ^ 2 * (1 - 2 * ρ + 2 * ρ ^ 2) ^ k * pairNormSq z₀ := hstep
      _ ≤ max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
            ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η sigmaMin) ^ k * pairNormSq z₀ := by
          gcongr; exact le_max_left _ _
  · have hstep := dgdaBlockSeq_diag_bound hρ0 hρ1 ht0 hLt z₀ k
    dsimp only at hstep
    have hs2 : Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ^ 2 = 4 * ρ ^ 2 - (η * σ) ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    rw [hs2] at hstep
    have hpow : (1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2)) ^ k ≤
        (dgdaBilinRate ρ η sigmaMin) ^ k := pow_le_pow_left₀ hr_nn hrate_mono k
    have hk_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hcoeff_nn : 0 ≤ 16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2) :=
      div_nonneg (by positivity) (by nlinarith)
    calc
      pairNormSq (dgdaBlockSeq ρ (η * σ) z₀ k)
          ≤ (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
              (1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2)) ^ k *
              pairNormSq z₀ := hstep
      _ ≤ max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
            ((k : ℝ) + 1) ^ 2 * (dgdaBilinRate ρ η sigmaMin) ^ k * pairNormSq z₀ := by
          have h1 : (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) ≤
              max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) * ((k : ℝ) + 1) ^ 2 := by
            calc
              (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2))
                  = (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) * 1 := (mul_one _).symm
              _ ≤ max 16 (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) * ((k : ℝ) + 1) ^ 2 :=
                  mul_le_mul (le_max_right _ _) hk_ge1 zero_le_one (by positivity)
          gcongr

/-- Pure geometric bound on `realBlockSeq` when `η * σ < 2 * ρ`. -/
theorem realBlockSeq_diag_geom_bound {ρ η σ sigmaMin : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hsig : sigmaMin ≤ σ)
    (hlt : η * σ < 2 * ρ) (hsigMinPos : 0 < sigmaMin)
    (v₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    realBlockEnergy (realBlockSeq ρ (η * σ) v₀ k) ≤
      (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
        (dgdaBilinRate ρ η sigmaMin) ^ k * realBlockEnergy v₀ := by
  have ht0 : 0 ≤ η * σ := by nlinarith [hsigMinPos, hsig]
  have hrate_mono : 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ≤
      dgdaBilinRate ρ η sigmaMin := by
    rw [dgdaBilinRate]
    have h1 : η * sigmaMin ≤ η * σ := mul_le_mul_of_nonneg_left hsig hη0.le
    have hsq : η ^ 2 * sigmaMin ^ 2 ≤ (η * σ) ^ 2 := by
      have h0 : 0 ≤ η * sigmaMin := mul_nonneg hη0.le hsigMinPos.le
      nlinarith
    have hrt : Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ≤
        Real.sqrt (4 * ρ ^ 2 - η ^ 2 * sigmaMin ^ 2) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [sub_nonneg.2 hρ1.le]
  have hr_nn : 0 ≤ 1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) := by
    have hbranch := dgdaBilinRate_eq_branch hlt.le (by linarith)
    rw [← hbranch.1]
    exact Complex.normSq_nonneg _
  rw [realBlockEnergy_eq_pairNormSq, ← realBlockSeq_zero ρ (η * σ) v₀,
    realBlockEnergy_eq_pairNormSq]
  simp only [dgdaBlockSeq_zero]
  have hstep := dgdaBlockSeq_diag_bound hρ0 hρ1 ht0 hlt
    ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I, (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I) k
  dsimp only at hstep
  have hs2 : Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2) ^ 2 = 4 * ρ ^ 2 - (η * σ) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  rw [hs2] at hstep
  have hpow : (1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2)) ^ k ≤
      (dgdaBilinRate ρ η sigmaMin) ^ k := pow_le_pow_left₀ hr_nn hrate_mono k
  have hcoeff_nn : 0 ≤ 16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2) :=
    div_nonneg (by positivity) (by nlinarith)
  have hz0_nn : 0 ≤ pairNormSq ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I,
      (v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I) := by
    dsimp only [pairNormSq]
    linarith [Complex.normSq_nonneg ((v₀.1 : ℂ) + (v₀.2.2.1 : ℂ) * Complex.I),
      Complex.normSq_nonneg ((v₀.2.1 : ℂ) + (v₀.2.2.2 : ℂ) * Complex.I)]
  calc
    _ ≤ (16 * ρ ^ 2 / (4 * ρ ^ 2 - (η * σ) ^ 2)) *
          (1 - 2 * ρ + 2 * ρ ^ 2 + (1 - ρ) * Real.sqrt (4 * ρ ^ 2 - (η * σ) ^ 2)) ^ k * _ := hstep
    _ ≤ _ := by gcongr

end TwoByTwoComplexBlock

end Papers.arxiv_2403_09090
