module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.InverseWishartMoments
public import Papers.arxiv_2405_02462.GaussianMoments

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Higher-Order Gaussian and Inverse-Wishart Moment Identities

This module establishes higher-order moment identities for standard Euclidean Gaussian vectors
and standard matrix-normal sample Gram inverses on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers. It derives the affine quartic norm expectation, spectral diagonalization
for sextic and octic symmetric quadratic-form moments, sixth-order outer-product expectations, and
sample-Gram Inverse-Wishart trace moments. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».integral_norm_pow_four_affine_stdGaussian`: Affine fourth norm moment
  `𝔼[‖B x + b‖⁴]` for rectangular `B` (Identity 12 in full `m × n` generality).
* `Papers.«arxiv-2405.02462».integral_sq_quadForm_mul_norm_sq_stdGaussian`,
  `integral_sq_quadForm_mul_norm_pow_four_stdGaussian`: Sextic and octic expectations
  `𝔼[⟪x, B x⟫² ‖x‖²]` and `𝔼[⟪x, B x⟫² ‖x‖⁴]` for symmetric `B` via spectral diagonalization
  (Identities 20, 21).
* `Papers.«arxiv-2405.02462».integral_outerProd_cube_stdGaussian`,
  `integral_norm_pow_four_mul_sq_inner_stdGaussian`: Expected outer-product cube `𝔼[(x xᵀ)³]` and
  scalar sextic expectation `𝔼[‖x‖⁴ ⟪b, x⟫²]` (Identities 3, 11).
* `Papers.«arxiv-2405.02462».integral_trace_inv_mul_transpose_matrixNormal`,
  `integral_trace_sq_inv_mul_transpose_matrixNormal`,
  `integral_sq_trace_inv_mul_transpose_matrixNormal`,
  `integral_trace_inv_transpose_mul_matrixNormal`,
  `integral_trace_sq_inv_transpose_mul_matrixNormal`,
  `integral_sq_trace_inv_transpose_mul_matrixNormal`: First and second trace moments of
  `(X * Xᵀ)⁻¹` and `(Xᵀ * X)⁻¹` under `matrixNormalMeasure 0 1 1` (Identities 8, 9, 10).

## Source correspondence

* `arXiv:2405.02462v1` (`ex_article.tex`):
  * Appendix moment catalog (`\label{sec:identities}`, Identities 3, 8, 9, 10, 11, 12, 20, 21,
    with Identity 12 proved in full rectangular `m × n` generality).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

variable {m n N : ℕ}

/-! ### Local integrability and summation helpers -/

private theorem hasLaw_integral_real {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P)
    {f : α → ℝ} (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = ∫ a, f a ∂μ :=
  hX.integral_comp hf.aestronglyMeasurable

private theorem integral_sum_univ {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {f : ι → Ω → E}
    (hf : ∀ i, Integrable (f i) P) :
    ∫ ω, (∑ i : ι, f i ω) ∂P = ∑ i : ι, ∫ ω, f i ω ∂P :=
  integral_finsetSum Finset.univ fun i _ ↦ hf i

private theorem integrable_sum_univ {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] {P : Measure Ω} {f : ι → Ω → E}
    (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : ι, f i ω) P :=
  integrable_finsetSum Finset.univ fun i _ ↦ hf i

private theorem integrable_norm_pow_stdGaussian (k : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rcases eq_zero_or_pos k with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin n))) (k : ℝ≥0)
      ENNReal.coe_ne_top).integrable_norm_pow (by positivity)

private theorem integral_prod_finset_pow_stdGaussian (s : Finset (Fin n)) (d : Fin n → ℕ)
    (hd : ∀ a ∉ s, d a = 0) :
    ∫ z : EuclideanSpace ℝ (Fin n), (∏ a : Fin n, z a ^ d a)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∏ a ∈ s, ∫ t, t ^ d a ∂gaussianReal 0 1 := by
  have h := integral_prod_pow_stdGaussian
    (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))) d
  dsimp only [id_eq] at h
  rw [h]
  exact (Finset.prod_subset (Finset.subset_univ s) fun a _ has ↦ by simp [hd a has]).symm

private theorem matrix_eq_sum_single (A : Matrix (Fin m) (Fin n) ℝ) :
    A = ∑ i : Fin m, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp_rw [ite_and]
  simp

private theorem integral_matrix_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (h : ∀ i j, Integrable (fun ω ↦ M ω i j) P)
    (i : Fin m) (j : Fin n) :
    (∫ ω, M ω ∂P) i j = ∫ ω, M ω i j ∂P := by
  have heq : M = fun ω ↦ ∑ a : Fin m, ∑ b : Fin n, M ω a b • Matrix.single a b (1 : ℝ) :=
    funext fun ω ↦ matrix_eq_sum_single (M ω)
  rw [heq, integral_sum_univ fun a ↦ integrable_sum_univ fun b ↦ (h a b).smul_const _]
  simp_rw [integral_sum_univ fun b ↦ (h _ b).smul_const _, integral_smul_const]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp_rw [ite_and]
  simp

/-! ### Affine fourth norm moment -/

/-- Expected fourth norm moment `𝔼[‖B x + b‖⁴]` of an affine image of a standard Gaussian vector
for rectangular `B : Matrix (Fin m) (Fin n) ℝ` and `b : EuclideanSpace ℝ (Fin m)`. -/
theorem integral_norm_pow_four_affine_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (B : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, ‖B.toEuclideanLin (x ω) + b‖ ^ 4 ∂P =
      2 * (B * Bᵀ * (B * Bᵀ)).trace + 4 * ‖Bᵀ.toEuclideanLin b‖ ^ 2 +
        ((B * Bᵀ).trace + ‖b‖ ^ 2) ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let CL := B.toEuclideanLin.toContinuousLinearMap
  have hBL : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ B.toEuclideanLin u := CL.continuous
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ ‖B.toEuclideanLin u + b‖ ^ 4 :=
    ((hBL.add continuous_const).norm).pow 4
  rw [hasLaw_integral_real hx (f := fun u ↦ ‖B.toEuclideanLin u + b‖ ^ 4) hcont.measurable]
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ‖B.toEuclideanLin u‖ ^ 4
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ 4 * ⟪b, B.toEuclideanLin u⟫_ℝ ^ 2
  let f3 : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ 2 * ‖b‖ ^ 2 * ‖B.toEuclideanLin u‖ ^ 2
  let f4 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ ‖b‖ ^ 4
  let fOdd : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    4 * (‖B.toEuclideanLin u‖ ^ 2 + ‖b‖ ^ 2) * ⟪b, B.toEuclideanLin u⟫_ℝ
  have hsplit (u : EuclideanSpace ℝ (Fin n)) :
      ‖B.toEuclideanLin u + b‖ ^ 4 = (((f1 u + f2 u) + f3 u) + f4 u) + fOdd u := by
    have hsq : ‖B.toEuclideanLin u + b‖ ^ 2 =
        ‖B.toEuclideanLin u‖ ^ 2 + 2 * ⟪b, B.toEuclideanLin u⟫_ℝ + ‖b‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
    calc ‖B.toEuclideanLin u + b‖ ^ 4
        = (‖B.toEuclideanLin u + b‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]; dsimp [f1, f2, f3, f4, fOdd]; ring
  have hIntBu4 : Integrable f1 μ := by
    refine ((integrable_norm_pow_stdGaussian (n := n) 4).const_mul (‖CL‖ ^ 4)).mono'
      (hBL.norm.pow 4).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [f1]
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (CL.le_opNorm u) 4
  have hIntBu2 : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖B.toEuclideanLin u‖ ^ 2) μ := by
    refine ((integrable_norm_pow_stdGaussian (n := n) 2).const_mul (‖CL‖ ^ 2)).mono'
      (hBL.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (CL.le_opNorm u) 2
  have hIntInner2 : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪b, B.toEuclideanLin u⟫_ℝ ^ 2) μ := by
    refine (hIntBu2.const_mul (‖b‖ ^ 2)).mono'
      ((continuous_const.inner hBL).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b _) 2
  have hInt2' : Integrable f2 μ := hIntInner2.const_mul 4
  have hInt3' : Integrable f3 μ := hIntBu2.const_mul (2 * ‖b‖ ^ 2)
  have hInt4' : Integrable f4 μ := integrable_const _
  have hcontOdd : Continuous fOdd :=
    ((continuous_const.mul ((hBL.norm.pow 2).add continuous_const)).mul
      (continuous_const.inner hBL))
  have hIntOdd : Integrable fOdd μ := by
    refine (((integrable_norm_pow_stdGaussian (n := n) 3).const_mul
        (4 * ‖CL‖ ^ 3 * ‖b‖)).add
      ((integrable_norm_pow_stdGaussian (n := n) 1).const_mul
        (4 * ‖b‖ ^ 3 * ‖CL‖))).mono'
      hcontOdd.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    change ‖fOdd u‖ ≤ _; rw [Real.norm_eq_abs]; dsimp [fOdd]
    have h1 : |⟪b, B.toEuclideanLin u⟫_ℝ| ≤ ‖b‖ * (‖CL‖ * ‖u‖) :=
      (abs_real_inner_le_norm b (CL u)).trans
        (mul_le_mul_of_nonneg_left (CL.le_opNorm u) (norm_nonneg b))
    have h2 : ‖B.toEuclideanLin u‖ ^ 2 ≤ ‖CL‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (CL.le_opNorm u) 2
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ ‖B.toEuclideanLin u‖ ^ 2 + ‖b‖ ^ 2)]
    calc 4 * (‖B.toEuclideanLin u‖ ^ 2 + ‖b‖ ^ 2) * |⟪b, B.toEuclideanLin u⟫_ℝ|
        ≤ 4 * (‖CL‖ ^ 2 * ‖u‖ ^ 2 + ‖b‖ ^ 2) * (‖b‖ * (‖CL‖ * ‖u‖)) := by gcongr
      _ = 4 * ‖CL‖ ^ 3 * ‖b‖ * ‖u‖ ^ 3 + 4 * ‖b‖ ^ 3 * ‖CL‖ * ‖u‖ ^ 1 := by ring
  have hOddZero : ∫ u, fOdd u ∂μ = 0 := by
    have hmap : μ.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) = μ :=
      stdGaussian_map (LinearIsometryEquiv.neg ℝ)
    have hneg : ∫ u, fOdd u ∂μ = -(∫ u, fOdd u ∂μ) := by
      calc ∫ u, fOdd u ∂μ
          = ∫ u, fOdd u ∂(μ.map (LinearIsometryEquiv.neg ℝ)) := by rw [hmap]
        _ = ∫ u, fOdd (-u) ∂μ :=
            integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
              hcontOdd.aestronglyMeasurable
        _ = ∫ u, -(fOdd u) ∂μ := by
            congr with u; dsimp [fOdd]; simp [map_neg, inner_neg_right]
        _ = -(∫ u, fOdd u ∂μ) := integral_neg _
    linarith
  simp_rw [hsplit]
  rw [integral_add (((hIntBu4.fun_add hInt2').fun_add hInt3').fun_add hInt4') hIntOdd,
    hOddZero, add_zero, integral_add ((hIntBu4.fun_add hInt2').fun_add hInt3') hInt4',
    integral_add (hIntBu4.fun_add hInt2') hInt3', integral_add hIntBu4 hInt2']
  dsimp [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_const]
  have hquad (u : EuclideanSpace ℝ (Fin n)) :
      ‖B.toEuclideanLin u‖ ^ 2 = ⟪u, (Bᵀ * B).toEuclideanLin u⟫_ℝ := by
    have hid : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (B.toEuclideanLin u) =
        B.toEuclideanLin u := by ext i; simp
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix (Fin m) (Fin m) ℝ) u
    rw [hid, real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_one] at h
    exact h
  have hquad4 (u : EuclideanSpace ℝ (Fin n)) :
      ‖B.toEuclideanLin u‖ ^ 4 = ⟪u, (Bᵀ * B).toEuclideanLin u⟫_ℝ ^ 2 := by
    rw [← hquad]; ring
  have hinner (u : EuclideanSpace ℝ (Fin n)) :
      ⟪b, B.toEuclideanLin u⟫_ℝ = ⟪Bᵀ.toEuclideanLin b, u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial,
      Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hInt4 : ∫ u, ‖B.toEuclideanLin u‖ ^ 4 ∂μ =
      2 * (B * Bᵀ * (B * Bᵀ)).trace + (B * Bᵀ).trace ^ 2 := by
    simp_rw [hquad4]
    have hsymm : (Bᵀ * B).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h4 := integral_sq_quadForm_stdGaussian_of_isSymm
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))) hsymm
    dsimp only [id_eq] at h4
    dsimp only [μ]
    rw [h4]
    have htr1 : (Bᵀ * B).trace = (B * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ B
    have htr2 : (Bᵀ * B * (Bᵀ * B)).trace = (B * Bᵀ * (B * Bᵀ)).trace := by
      calc (Bᵀ * B * (Bᵀ * B)).trace
          = (Bᵀ * (B * Bᵀ * B)).trace := by simp only [Matrix.mul_assoc]
        _ = (B * Bᵀ * B * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ (B * Bᵀ * B)
        _ = (B * Bᵀ * (B * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
    rw [htr1, htr2]
  have hInt2 : ∫ u, ‖B.toEuclideanLin u‖ ^ 2 ∂μ = (B * Bᵀ).trace := by
    simp_rw [hquad]
    have h2 := integral_quadForm_stdGaussian
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))) (Bᵀ * B)
    dsimp only [id_eq] at h2
    dsimp only [μ]
    rw [h2, Matrix.trace_mul_comm Bᵀ B]
  have hIntIn : ∫ u, ⟪b, B.toEuclideanLin u⟫_ℝ ^ 2 ∂μ = ‖Bᵀ.toEuclideanLin b‖ ^ 2 := by
    simp_rw [hinner]
    have h := integral_quadForm_stdGaussian
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
      (outerProd (Bᵀ.toEuclideanLin b))
    have hq (u : EuclideanSpace ℝ (Fin n)) :
        ⟪u, (outerProd (Bᵀ.toEuclideanLin b)).toEuclideanLin u⟫_ℝ =
          ⟪Bᵀ.toEuclideanLin b, u⟫_ℝ ^ 2 := by
      rw [outerProd_toEuclideanLin, real_inner_smul_right, real_inner_comm u, sq]
    dsimp only [id_eq] at h
    simp_rw [hq] at h
    dsimp only [μ]
    rw [h, EuclideanSpace.norm_sq_eq]
    simp [Matrix.trace, Real.norm_eq_abs, sq]
  rw [hInt4, hIntIn, hInt2]
  simp only [probReal_univ, one_smul]
  ring

/-! ### Spectral diagonalization and sextic/octic Gaussian moments -/

private theorem integrable_three_even_sq_stdGaussian (i j k : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * z k ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hc (a : Fin n) : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ z a ^ 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.pow 2
  have hcont := ((hc i).mul (hc j)).mul (hc k)
  refine (integrable_norm_pow_stdGaussian (n := n) 6).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hb (a : Fin n) : |z a| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z a
  have hmul : |z i| * |z j| * |z k| ≤ ‖z‖ * ‖z‖ * ‖z‖ := by gcongr <;> exact hb _
  rw [Real.norm_of_nonneg (by positivity)]
  calc z i ^ 2 * z j ^ 2 * z k ^ 2
      = (|z i| * |z j| * |z k|) ^ 2 := by simp [mul_pow, sq_abs]
    _ ≤ (‖z‖ * ‖z‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    _ = ‖z‖ ^ 6 := by ring

private theorem integrable_four_even_sq_stdGaussian (i j k l : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hc (a : Fin n) : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ z a ^ 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.pow 2
  have hcont := (((hc i).mul (hc j)).mul (hc k)).mul (hc l)
  refine (integrable_norm_pow_stdGaussian (n := n) 8).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hb (a : Fin n) : |z a| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z a
  have hmul : |z i| * |z j| * |z k| * |z l| ≤ ‖z‖ * ‖z‖ * ‖z‖ * ‖z‖ := by
    gcongr <;> exact hb _
  rw [Real.norm_of_nonneg (by positivity)]
  calc z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2
      = (|z i| * |z j| * |z k| * |z l|) ^ 2 := by simp [mul_pow, sq_abs]
    _ ≤ (‖z‖ * ‖z‖ * ‖z‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    _ = ‖z‖ ^ 8 := by ring

private theorem integral_sq_mul_sq_mul_norm_sq_stdGaussian (i j : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z i ^ 2 * z j ^ 2 * ‖z‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ((n : ℝ) + 4) + (if i = j then 2 * (n : ℝ) + 8 else 0) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * ‖z‖ ^ 2) =
      fun z ↦ ∑ k : Fin n, z i ^ 2 * z j ^ 2 * z k ^ 2 := by
    ext z; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_sum_univ fun k ↦ integrable_three_even_sq_stdGaussian i j k]
  have hterm (k : Fin n) :
      ∫ z : EuclideanSpace ℝ (Fin n), z i ^ 2 * z j ^ 2 * z k ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (if i = j then (3 : ℝ) + (if k = i then 12 else 0)
         else 1 + (if k = i then 2 else 0) + (if k = j then 2 else 0)) := by
    let d : Fin n → ℕ := fun a ↦
      (if a = i then 2 else 0) + (if a = j then 2 else 0) + (if a = k then 2 else 0)
    have hprod (z : EuclideanSpace ℝ (Fin n)) :
        z i ^ 2 * z j ^ 2 * z k ^ 2 = ∏ a : Fin n, z a ^ d a := by
      simp only [d, pow_add, Finset.prod_mul_distrib]
      have h1 (c : Fin n) : (∏ a : Fin n, z a ^ (if a = c then 2 else 0)) = z c ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        have hrest : ∏ a ∈ Finset.univ.erase c, z a ^ (if a = c then 2 else 0) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
        rw [hrest]; simp
      rw [h1 i, h1 j, h1 k]
    simp_rw [hprod]
    rw [integral_prod_finset_pow_stdGaussian {i, j, k} d (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [d, ha.1, ha.2.1, ha.2.2])]
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k
    all_goals (subst_vars; simp_all [d, eq_comm, integral_pow_two_gaussianReal_zero_one,
      integral_pow_four_gaussianReal_zero_one, integral_pow_six_gaussianReal_zero_one])
    all_goals norm_num
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_add_distrib]; ring
  · simp [hij, Finset.sum_add_distrib]; ring

private theorem integral_sq_mul_sq_mul_norm_pow_four_stdGaussian (i j : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z i ^ 2 * z j ^ 2 * ‖z‖ ^ 4
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ((n : ℝ) ^ 2 + 10 * (n : ℝ) + 24) +
        (if i = j then 2 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 48 else 0) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * ‖z‖ ^ 4) =
      fun z ↦ ∑ k : Fin n, ∑ l : Fin n, z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2 := by
    ext z
    have h4 : ‖z‖ ^ 4 = (∑ k : Fin n, z k ^ 2) * (∑ l : Fin n, z l ^ 2) := by
      calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
        _ = (∑ k : Fin n, z k ^ 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        _ = _ := sq _
    rw [h4]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq, integral_sum_univ fun k ↦
    integrable_sum_univ fun l ↦ integrable_four_even_sq_stdGaussian i j k l]
  simp_rw [integral_sum_univ fun l ↦ integrable_four_even_sq_stdGaussian i j _ l]
  have hterm (k l : Fin n) :
      ∫ z : EuclideanSpace ℝ (Fin n), z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        if i = j then
          (3 : ℝ) + (if k = i then 12 else 0) + (if l = i then 12 else 0) +
            (if k = l then 6 else 0) + (if k = i ∧ l = i then 72 else 0)
        else
          1 + (if k = i then 2 else 0) + (if k = j then 2 else 0) +
            (if l = i then 2 else 0) + (if l = j then 2 else 0) + (if k = l then 2 else 0) +
            (if k = i ∧ l = i then 8 else 0) + (if k = j ∧ l = j then 8 else 0) +
            (if k = i ∧ l = j then 4 else 0) + (if k = j ∧ l = i then 4 else 0) := by
    let d : Fin n → ℕ := fun a ↦
      (if a = i then 2 else 0) + (if a = j then 2 else 0) +
        (if a = k then 2 else 0) + (if a = l then 2 else 0)
    have hprod (z : EuclideanSpace ℝ (Fin n)) :
        z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2 = ∏ a : Fin n, z a ^ d a := by
      simp only [d, pow_add, Finset.prod_mul_distrib]
      have h1 (c : Fin n) : (∏ a : Fin n, z a ^ (if a = c then 2 else 0)) = z c ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        have hrest : ∏ a ∈ Finset.univ.erase c, z a ^ (if a = c then 2 else 0) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
        rw [hrest]; simp
      rw [h1 i, h1 j, h1 k, h1 l]
    simp_rw [hprod]
    rw [integral_prod_finset_pow_stdGaussian {i, j, k, l} d (fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [d, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])]
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
      by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l
    all_goals (subst_vars; simp_all [d, eq_comm, integral_pow_two_gaussianReal_zero_one,
      integral_pow_four_gaussianReal_zero_one, integral_pow_six_gaussianReal_zero_one,
      integral_pow_eight_gaussianReal_zero_one])
    all_goals norm_num
  simp_rw [hterm]
  have ha (p q : Fin n) (c : ℝ) :
      (∑ k : Fin n, ∑ l : Fin n, if k = p ∧ l = q then c else 0) = c := by
    simp_rw [ite_and]; simp
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.sum_add_distrib, ha, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_ite, mul_zero]
    ring
  · simp only [hij, ↓reduceIte, Finset.sum_add_distrib, ha, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_ite, mul_zero]
    ring

private theorem sum_lam_mul_lam_ite (lam : Fin n → ℝ) (A C : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, lam i * lam j * (A + if i = j then C else 0)) =
      A * (∑ i : Fin n, lam i) ^ 2 + C * (∑ i : Fin n, lam i ^ 2) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, lam i * lam j * A) = A * (∑ i : Fin n, lam i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, lam i * lam j * (if i = j then C else 0)) =
      C * (∑ i : Fin n, lam i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (∑ j : Fin n, lam i * lam j * (if i = j then C else 0)) =
        (∑ j : Fin n, if j = i then lam i * lam j * C else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    rw [hi, Finset.sum_ite_eq']; simp; ring
  rw [h1, h2]

private theorem spectral_quadForm_and_traces {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    ∃ (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ),
      (∀ z, ⟪f z, B.toEuclideanLin (f z)⟫_ℝ = ∑ i : Fin n, lam i * z i ^ 2) ∧
        B.trace = ∑ i : Fin n, lam i ∧ (B * B).trace = ∑ i : Fin n, lam i ^ 2 := by
  have hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  let U := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  let f := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  refine ⟨f, lam, ?_, ?_, ?_⟩
  · intro z
    have hf : f z = (U : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U z
    rw [hf, Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hdiag : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * B * (U : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal lam := by
      have h := hH.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
    rw [hdiag, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simpa using hH.trace_eq_sum_eigenvalues
  · have hspec : B = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
        (star U : Matrix (Fin n) (Fin n) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    calc (B * B).trace
        = ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
            ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal lam * (star U : Matrix (Fin n) (Fin n) ℝ)).trace := by
          nth_rw 1 [hspec]; nth_rw 1 [hspec]; simp only [Matrix.mul_assoc]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal lam * Matrix.diagonal lam) *
            (star U : Matrix (Fin n) (Fin n) ℝ)).trace := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal lam * Matrix.diagonal lam)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin n, lam i ^ 2 := by
          rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          simp [Matrix.trace, sq]

/-- For symmetric `B`, `𝔼[⟪x, B x⟫² ‖x‖²] = (n + 4) B.trace ^ 2 + (8 + 2 n) (B * B).trace`. -/
theorem integral_sq_quadForm_mul_norm_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) :
    ∫ ω, ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2 * ‖x ω‖ ^ 2 ∂P =
      ((n : ℝ) + 4) * B.trace ^ 2 + (8 + 2 * (n : ℝ)) * (B * B).trace := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪u, B.toEuclideanLin u⟫_ℝ ^ 2 * ‖u‖ ^ 2 :=
    ((continuous_id.inner B.toEuclideanLin.continuous_of_finiteDimensional).pow 2).mul
      (continuous_norm.pow 2)
  rw [hasLaw_integral_real hx (f := fun u ↦ ⟪u, B.toEuclideanLin u⟫_ℝ ^ 2 * ‖u‖ ^ 2)
    hcont.measurable]
  obtain ⟨f, lam, hquad, htr, htr2⟩ := spectral_quadForm_and_traces hB
  rw [← stdGaussian_map f, integral_map f.continuous.measurable.aemeasurable
    hcont.aestronglyMeasurable]
  have hexp : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪f z, B.toEuclideanLin (f z)⟫_ℝ ^ 2 * ‖f z‖ ^ 2) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
        (lam i * lam j) * (z i ^ 2 * z j ^ 2 * ‖z‖ ^ 2) := by
    ext z; rw [hquad z, f.norm_map, sq (∑ i : Fin n, _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin n) : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      z i ^ 2 * z j ^ 2 * ‖z‖ ^ 2) μ := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * ‖z‖ ^ 2) =
        fun z ↦ ∑ k : Fin n, z i ^ 2 * z j ^ 2 * z k ^ 2 := by
      ext z; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact integrable_sum_univ fun k ↦ integrable_three_even_sq_stdGaussian i j k
  rw [hexp, integral_sum_univ fun i ↦
    integrable_sum_univ fun j ↦ (hint i j).const_mul (lam i * lam j)]
  simp_rw [integral_sum_univ fun j ↦ (hint _ j).const_mul (lam _ * lam j), integral_const_mul]
  dsimp only [μ]
  simp_rw [integral_sq_mul_sq_mul_norm_sq_stdGaussian, sum_lam_mul_lam_ite, ← htr, ← htr2]
  ring

/-- For symmetric `B`,
`𝔼[⟪x, B x⟫² ‖x‖⁴] = (n² + 24 + 10 n) B.trace ^ 2 + (2 n² + 20 n + 48) (B * B).trace`. -/
theorem integral_sq_quadForm_mul_norm_pow_four_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) :
    ∫ ω, ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2 * ‖x ω‖ ^ 4 ∂P =
      ((n : ℝ) ^ 2 + 24 + 10 * (n : ℝ)) * B.trace ^ 2 +
        (2 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 48) * (B * B).trace := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪u, B.toEuclideanLin u⟫_ℝ ^ 2 * ‖u‖ ^ 4 :=
    ((continuous_id.inner B.toEuclideanLin.continuous_of_finiteDimensional).pow 2).mul
      (continuous_norm.pow 4)
  rw [hasLaw_integral_real hx (f := fun u ↦ ⟪u, B.toEuclideanLin u⟫_ℝ ^ 2 * ‖u‖ ^ 4)
    hcont.measurable]
  obtain ⟨f, lam, hquad, htr, htr2⟩ := spectral_quadForm_and_traces hB
  rw [← stdGaussian_map f, integral_map f.continuous.measurable.aemeasurable
    hcont.aestronglyMeasurable]
  have hexp : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪f z, B.toEuclideanLin (f z)⟫_ℝ ^ 2 * ‖f z‖ ^ 4) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
        (lam i * lam j) * (z i ^ 2 * z j ^ 2 * ‖z‖ ^ 4) := by
    ext z; rw [hquad z, f.norm_map, sq (∑ i : Fin n, _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin n) : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      z i ^ 2 * z j ^ 2 * ‖z‖ ^ 4) μ := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i ^ 2 * z j ^ 2 * ‖z‖ ^ 4) =
        fun z ↦ ∑ k : Fin n, ∑ l : Fin n, z i ^ 2 * z j ^ 2 * z k ^ 2 * z l ^ 2 := by
      ext z
      have h4 : ‖z‖ ^ 4 = (∑ k : Fin n, z k ^ 2) * (∑ l : Fin n, z l ^ 2) := by
        calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
          _ = (∑ k : Fin n, z k ^ 2) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          _ = _ := sq _
      rw [h4]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]; exact integrable_sum_univ fun k ↦
      integrable_sum_univ fun l ↦ integrable_four_even_sq_stdGaussian i j k l
  rw [hexp, integral_sum_univ fun i ↦
    integrable_sum_univ fun j ↦ (hint i j).const_mul (lam i * lam j)]
  simp_rw [integral_sum_univ fun j ↦ (hint _ j).const_mul (lam _ * lam j), integral_const_mul]
  dsimp only [μ]
  simp_rw [integral_sq_mul_sq_mul_norm_pow_four_stdGaussian, sum_lam_mul_lam_ite, ← htr, ← htr2]
  ring

/-! ### Sixth-order outer-product cube and scalar sextic expectation -/

private theorem integrable_entry_outerProd_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i j : Fin n) :
    Integrable (fun ω ↦ (outerProd (x ω) * outerProd (x ω) * outerProd (x ω)) i j) P := by
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 4 * (u i * u j) :=
    (continuous_norm.pow 4).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 4 * (u i * u j))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine (integrable_norm_pow_stdGaussian (n := n) 6).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hi : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ ^ 4)]
    calc ‖u‖ ^ 4 * (|u i| * |u j|) ≤ ‖u‖ ^ 4 * (‖u‖ * ‖u‖) := by gcongr
      _ = ‖u‖ ^ 6 := by ring
  rw [← hx.map_eq] at hint
  have hpull := (integrable_map_measure hc.aestronglyMeasurable hx.aemeasurable).mp hint
  convert hpull with ω
  rw [outerProd_mul_self, Matrix.smul_mul, outerProd_mul_self, smul_smul, ← pow_add]
  simp only [Matrix.smul_apply, smul_eq_mul, outerProd_apply]
  rfl

/-- Expected cube `𝔼[(x xᵀ)³]` of a standard Gaussian outer product equals
`(8 + 6 n + n²) • 1`. -/
theorem integral_outerProd_cube_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, outerProd (x ω) * outerProd (x ω) * outerProd (x ω) ∂P =
      (8 + 6 * (n : ℝ) + (n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  ext i j
  rw [integral_matrix_apply (integrable_entry_outerProd_cube hx) i j]
  have hcube (u : EuclideanSpace ℝ (Fin n)) :
      (outerProd u * outerProd u * outerProd u) i j = ‖u‖ ^ 4 * (u i * u j) := by
    rw [outerProd_mul_self, Matrix.smul_mul, outerProd_mul_self, smul_smul, ← pow_add]
    simp only [Matrix.smul_apply, smul_eq_mul, outerProd_apply]
  simp_rw [hcube]
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 4 * (u i * u j) :=
    (continuous_norm.pow 4).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  rw [hasLaw_integral_real hx (f := fun u ↦ ‖u‖ ^ 4 * (u i * u j)) hcont.measurable]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have h6 : (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 4 * (u i * u i)) =
        fun u ↦ ∑ k : Fin n, u i ^ 2 * u k ^ 2 * ‖u‖ ^ 2 := by
      ext u
      have h2 : ‖u‖ ^ 4 = (∑ k : Fin n, u k ^ 2) * ‖u‖ ^ 2 := by
        calc ‖u‖ ^ 4 = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by ring
          _ = (∑ k : Fin n, u k ^ 2) * ‖u‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [h2, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_ik (k : Fin n) : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        u i ^ 2 * u k ^ 2 * ‖u‖ ^ 2) μ := by
      have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ u i ^ 2 * u k ^ 2 * ‖u‖ ^ 2) =
          fun u ↦ ∑ l : Fin n, u i ^ 2 * u k ^ 2 * u l ^ 2 := by
        ext u; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [heq]; exact integrable_sum_univ fun l ↦ integrable_three_even_sq_stdGaussian i k l
    rw [h6, integral_sum_univ hint_ik]
    dsimp only [μ]
    simp_rw [integral_sq_mul_sq_mul_norm_sq_stdGaussian]
    have hite : (∑ k : Fin n, (((n : ℝ) + 4) + if i = k then 2 * (n : ℝ) + 8 else 0)) =
        (∑ k : Fin n, ((n : ℝ) + 4)) + (∑ k : Fin n, if k = i then 2 * (n : ℝ) + 8 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hik : k = i
        · subst hik; simp
        · simp [hik, Ne.symm hik]
    rw [hite]; simp; ring
  · simp only [hij, ↓reduceIte, mul_zero]
    let d_flip : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun a ↦ if a = i then (-1 : ℝ) else 1
    have hd_orth : d_flip ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (by funext a; by_cases ha : a = i <;> simp [ha])
    let fFlip := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨d_flip, hd_orth⟩
    have hf_coord (u : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
        fFlip u a = (if a = i then -1 else 1) * u a := by
      simp [fFlip, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, d_flip, Matrix.mulVec_diagonal]
    have hmap := stdGaussian_map fFlip
    have hneg : ∫ u, ‖u‖ ^ 4 * (u i * u j) ∂μ = -(∫ u, ‖u‖ ^ 4 * (u i * u j) ∂μ) := by
      calc ∫ u, ‖u‖ ^ 4 * (u i * u j) ∂μ
          = ∫ u, ‖u‖ ^ 4 * (u i * u j) ∂(μ.map fFlip) := by rw [hmap]
        _ = ∫ u, ‖fFlip u‖ ^ 4 * (fFlip u i * fFlip u j) ∂μ :=
            integral_map fFlip.continuous.measurable.aemeasurable hcont.aestronglyMeasurable
        _ = ∫ u, -(‖u‖ ^ 4 * (u i * u j)) ∂μ := by
            congr with u
            rw [fFlip.norm_map, hf_coord u i, hf_coord u j]
            simp [Ne.symm hij]
        _ = _ := integral_neg _
    linarith

/-- Expected scalar sextic moment `𝔼[‖x‖⁴ ⟪b, x⟫²]` equals `‖b‖ ^ 2 * (n² + 6 n + 8)`. -/
theorem integral_norm_pow_four_mul_sq_inner_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖x ω‖ ^ 4 * ⟪b, x ω⟫_ℝ ^ 2 ∂P = ‖b‖ ^ 2 * ((n : ℝ) ^ 2 + 6 * (n : ℝ) + 8) := by
  have hexp : (fun ω ↦ ‖x ω‖ ^ 4 * ⟪b, x ω⟫_ℝ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        (b i * b j) * (outerProd (x ω) * outerProd (x ω) * outerProd (x ω)) i j := by
    ext ω
    have hcube : ∀ i j,
        (outerProd (x ω) * outerProd (x ω) * outerProd (x ω)) i j =
          ‖x ω‖ ^ 4 * (x ω i * x ω j) := fun i j ↦ by
      rw [outerProd_mul_self, Matrix.smul_mul, outerProd_mul_self, smul_smul, ← pow_add]
      simp only [Matrix.smul_apply, smul_eq_mul, outerProd_apply]
    simp_rw [hcube]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, sq (∑ _ : Fin n, _)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hentry (i j : Fin n) :
      ∫ ω, (outerProd (x ω) * outerProd (x ω) * outerProd (x ω)) i j ∂P =
        ((8 + 6 * (n : ℝ) + (n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    rw [← integral_matrix_apply (integrable_entry_outerProd_cube hx) i j,
      integral_outerProd_cube_stdGaussian hx]
  rw [hexp, integral_sum_univ fun i ↦
    integrable_sum_univ fun j ↦ (integrable_entry_outerProd_cube hx i j).const_mul (b i * b j)]
  simp_rw [integral_sum_univ fun j ↦
    (integrable_entry_outerProd_cube hx _ j).const_mul (b _ * b j),
    integral_const_mul, hentry, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq_abs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Inverse-Wishart sample-Gram identities for `(X * Xᵀ)⁻¹` and `(Xᵀ * X)⁻¹` -/

/-- Expected trace `𝔼[((X * Xᵀ)⁻¹).trace]` for `X ~ matrixNormalMeasure 0 1 1` (`n + 1 < N`). -/
theorem integral_trace_inv_mul_transpose_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : n + 1 < N) :
    ∫ ω, ((X ω * (X ω)ᵀ)⁻¹).trace ∂P = (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1) :=
  hX.integral_trace_inv_mul_transpose_matrixNormal_zero_one hN

/-- Expected trace `𝔼[(((X * Xᵀ)⁻¹)²).trace]` for `X ~ matrixNormalMeasure 0 1 1` (`n + 3 < N`). -/
theorem integral_trace_sq_inv_mul_transpose_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : n + 3 < N) :
    ∫ ω, (((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace ∂P =
      (((N : ℝ) - 1) * (n : ℝ)) /
        (((N : ℝ) - (n : ℝ) - 3) * ((N : ℝ) - (n : ℝ) - 1) * ((N : ℝ) - (n : ℝ))) :=
  hX.integral_trace_sq_inv_mul_transpose_matrixNormal_zero_one hN

/-- Expected squared trace `𝔼[(((X * Xᵀ)⁻¹).trace)²]` for `X ~ matrixNormalMeasure 0 1 1`
(`n + 3 < N`). -/
theorem integral_sq_trace_inv_mul_transpose_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hN : n + 3 < N) :
    ∫ ω, (((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2 ∂P =
      ((n : ℝ) * ((n : ℝ) * ((N : ℝ) - (n : ℝ) - 2) + 2)) /
        (((N : ℝ) - (n : ℝ) - 3) * ((N : ℝ) - (n : ℝ) - 1) * ((N : ℝ) - (n : ℝ))) :=
  hX.integral_sq_trace_inv_mul_transpose_matrixNormal_zero_one hN

private theorem hasLaw_transpose_matrixNormal_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) :
    HasLaw (fun ω ↦ (X ω)ᵀ)
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin n) ℝ) 1 1) P :=
  HasLaw.fun_comp ⟨continuous_id.matrix_transpose.measurable.aemeasurable, by
    simp [TauCeti.Probability.map_transpose_matrixNormalMeasure]⟩ hX

/-- Expected trace `𝔼[((Xᵀ * X)⁻¹).trace]` for `X ~ matrixNormalMeasure 0 1 1` (`N + 1 < n`). -/
theorem integral_trace_inv_transpose_mul_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hn : N + 1 < n) :
    ∫ ω, (((X ω)ᵀ * X ω)⁻¹).trace ∂P = (N : ℝ) / ((n : ℝ) - (N : ℝ) - 1) := by
  simpa only [Matrix.transpose_transpose] using
    (hasLaw_transpose_matrixNormal_zero_one
      hX).integral_trace_inv_mul_transpose_matrixNormal_zero_one hn

/-- Expected trace `𝔼[(((Xᵀ * X)⁻¹)²).trace]` for `X ~ matrixNormalMeasure 0 1 1` (`N + 3 < n`). -/
theorem integral_trace_sq_inv_transpose_mul_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hn : N + 3 < n) :
    ∫ ω, ((((X ω)ᵀ * X ω)⁻¹) * (((X ω)ᵀ * X ω)⁻¹)).trace ∂P =
      (((n : ℝ) - 1) * (N : ℝ)) /
        (((n : ℝ) - (N : ℝ) - 3) * ((n : ℝ) - (N : ℝ) - 1) * ((n : ℝ) - (N : ℝ))) := by
  simpa only [Matrix.transpose_transpose] using
    (hasLaw_transpose_matrixNormal_zero_one
      hX).integral_trace_sq_inv_mul_transpose_matrixNormal_zero_one hn

/-- Expected squared trace `𝔼[(((Xᵀ * X)⁻¹).trace)²]` for `X ~ matrixNormalMeasure 0 1 1`
(`N + 3 < n`). -/
theorem integral_sq_trace_inv_transpose_mul_matrixNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 1) P) (hn : N + 3 < n) :
    ∫ ω, ((((X ω)ᵀ * X ω)⁻¹).trace) ^ 2 ∂P =
      ((N : ℝ) * ((N : ℝ) * ((n : ℝ) - (N : ℝ) - 2) + 2)) /
        (((n : ℝ) - (N : ℝ) - 3) * ((n : ℝ) - (N : ℝ) - 1) * ((n : ℝ) - (N : ℝ))) := by
  simpa only [Matrix.transpose_transpose] using
    (hasLaw_transpose_matrixNormal_zero_one
      hX).integral_sq_trace_inv_mul_transpose_matrixNormal_zero_one hn

end Papers.arxiv_2405_02462
