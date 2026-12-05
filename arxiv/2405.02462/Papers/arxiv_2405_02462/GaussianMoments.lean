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

public import Papers.arxiv_2405_02462.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Vector Outer-Product and Low-Order Moment Identities

This module establishes univariate standard-Gaussian moment formulas, polynomial monomial
integrability under standard Euclidean Gaussian and matrix-normal laws, the rank-one outer
product `outerProd` API, and first through fourth moments of standard Gaussian vectors and
quadratic forms on canonical `Mathlib` and `TauCeti` carriers. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».integral_pow_odd_gaussianReal_zero_one`,
  `integral_pow_one_gaussianReal_zero_one`, `integral_pow_two_gaussianReal_zero_one`,
  `integral_pow_three_gaussianReal_zero_one`, `integral_pow_four_gaussianReal_zero_one`,
  `integral_pow_six_gaussianReal_zero_one`, `integral_pow_eight_gaussianReal_zero_one`:
  Closed-form univariate moments of `gaussianReal 0 1`.
* `Papers.«arxiv-2405.02462».integrable_prod_pow_stdGaussian`, `integral_prod_pow_stdGaussian`,
  `integrable_prod_pow_matrixNormal_zero_one`: Arbitrary polynomial monomial integrability and
  factorization under standard Euclidean Gaussian and standard matrix-normal laws.
* `Papers.«arxiv-2405.02462».outerProd`, `outerProd_def`, `outerProd_apply`, `outerProd_transpose`,
  `outerProd_toEuclideanLin`, `outerProd_mul_self`, `outerProd_mul_outerProd`,
  `trace_mul_outerProd`: Rank-one outer product `x xᵀ` and matrix algebraic identities.
* `Papers.«arxiv-2405.02462».integral_outerProd_stdGaussian`, `integral_quadForm_stdGaussian`,
  `integral_norm_sq_stdGaussian`, `integral_outerProd_mul_outerProd_stdGaussian`,
  `integral_outerProd_sq_stdGaussian`: Second- and fourth-order outer-product and quadratic-form
  expectations (Identities 1, 4, 19).
* `Papers.«arxiv-2405.02462».integral_sq_quadForm_stdGaussian`,
  `integral_sq_quadForm_stdGaussian_of_isSymm`, `integral_norm_pow_four_stdGaussian`,
  `integral_quadForm_mul_inner_smul_stdGaussian`: Variance and quartic expectations of quadratic
  forms and vectors (Identity 5).

## Source correspondence

* `arXiv:2405.02462v1` (`ex_article.tex`):
  * Appendix moment catalog (`\label{sec:identities}`, Identities 1, 4, 5, 19).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Nat NNReal

variable {m n N : ℕ}

/-! ### Univariate Gaussian moments and polynomial integrability -/

private theorem isProbabilityMeasure_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {f : Ω → α} (hf : HasLaw f μ P) : IsProbabilityMeasure P :=
  ⟨by
    simpa [← hf.map_eq, Measure.map_apply_of_aemeasurable hf.aemeasurable MeasurableSet.univ]
      using measure_univ (μ := μ)⟩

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

private theorem integral_pow_two_mul_gaussianReal_zero_one (k : ℕ) :
    ∫ t, t ^ (2 * k) ∂gaussianReal 0 1 = ((2 * k - 1 : ℕ)‼ : ℝ) := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k

/-- Odd moments of `gaussianReal 0 1` vanish. -/
theorem integral_pow_odd_gaussianReal_zero_one (k : ℕ) :
    ∫ t, t ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k
  simpa [centralMoment, integral_id_gaussianReal] using h

/-- First moment of `gaussianReal 0 1` vanishes. -/
theorem integral_pow_one_gaussianReal_zero_one :
    ∫ t, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

/-- Second moment of `gaussianReal 0 1` equals `1`. -/
theorem integral_pow_two_gaussianReal_zero_one :
    ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

/-- Third moment of `gaussianReal 0 1` vanishes. -/
theorem integral_pow_three_gaussianReal_zero_one :
    ∫ t, t ^ 3 ∂gaussianReal 0 1 = 0 :=
  integral_pow_odd_gaussianReal_zero_one 1

/-- Fourth moment of `gaussianReal 0 1` equals `3`. -/
theorem integral_pow_four_gaussianReal_zero_one :
    ∫ t, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- Sixth moment of `gaussianReal 0 1` equals `15`. -/
theorem integral_pow_six_gaussianReal_zero_one :
    ∫ t, t ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h := integral_pow_two_mul_gaussianReal_zero_one 3
  norm_num [Nat.doubleFactorial] at h ⊢; exact h

/-- Eighth moment of `gaussianReal 0 1` equals `105`. -/
theorem integral_pow_eight_gaussianReal_zero_one :
    ∫ t, t ^ 8 ∂gaussianReal 0 1 = 105 := by
  have h := integral_pow_two_mul_gaussianReal_zero_one 4
  norm_num [Nat.doubleFactorial] at h ⊢; exact h

private theorem integrable_pow_gaussianReal_zero_one (d : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ d) (gaussianReal 0 1) := by
  rcases eq_zero_or_pos d with rfl | hd
  · simp
  · have hlp :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) (d : ℝ≥0)).integrable_norm_pow (by positivity)
    exact hlp.mono' (continuous_pow d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simp [norm_pow])

/-- Arbitrary coordinate monomials are integrable under a standard Euclidean Gaussian law. -/
theorem integrable_prod_pow_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (d : Fin n → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin n, x ω i ^ d i) P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hx
  obtain ⟨hIndep, hCoord⟩ := hasLaw_stdGaussian_iff_iIndepFun.mp hx
  have hPi := hIndep.hasLaw_pi hCoord
  have hg_meas : Measurable fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ d i :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (d i)
  have hg_int : Integrable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ d i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod fun i ↦ integrable_pow_gaussianReal_zero_one (d i)
  rw [← hPi.map_eq] at hg_int
  exact (integrable_map_measure hg_meas.aestronglyMeasurable hPi.aemeasurable).mp hg_int

/-- Expectation of a coordinate monomial under `stdGaussian` factors into univariate moments. -/
theorem integral_prod_pow_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (d : Fin n → ℕ) :
    ∫ ω, (∏ i : Fin n, x ω i ^ d i) ∂P =
      ∏ i : Fin n, ∫ t, t ^ d i ∂gaussianReal 0 1 := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hx
  obtain ⟨hIndep, hCoord⟩ := hasLaw_stdGaussian_iff_iIndepFun.mp hx
  have hPi := hIndep.hasLaw_pi hCoord
  have hg_meas : Measurable fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ d i :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (d i)
  exact (hasLaw_integral_real hPi hg_meas).trans
    (integral_fintype_prod_eq_prod fun i (t : ℝ) ↦ t ^ d i)

/-- Arbitrary entry monomials are integrable under `matrixNormalMeasure 0 1 1`. -/
theorem integrable_prod_pow_matrixNormal_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1) P)
    (d : Fin n × Fin N → ℕ) :
    Integrable (fun ω ↦ ∏ ij : Fin n × Fin N, X ω ij.1 ij.2 ^ d ij) P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hX
  obtain ⟨hIndep, hEntry⟩ := hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun.mp hX
  have hPi := hIndep.hasLaw_pi fun ij : Fin n × Fin N ↦ hEntry ij.1 ij.2
  have hg_meas : Measurable fun z : Fin n × Fin N → ℝ ↦ ∏ ij : Fin n × Fin N, z ij ^ d ij :=
    Finset.measurable_prod _ fun ij _ ↦ (measurable_pi_apply ij).pow_const (d ij)
  have hg_int : Integrable (fun z : Fin n × Fin N → ℝ ↦ ∏ ij : Fin n × Fin N, z ij ^ d ij)
      (Measure.pi fun _ : Fin n × Fin N ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod fun ij ↦ integrable_pow_gaussianReal_zero_one (d ij)
  rw [← hPi.map_eq] at hg_int
  exact (integrable_map_measure hg_meas.aestronglyMeasurable hPi.aemeasurable).mp hg_int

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

/-! ### Outer product and Bochner integral entrywise helpers -/

/-- Rank-one outer product `x xᵀ` of `x : EuclideanSpace ℝ (Fin n)` as an `n × n` real matrix. -/
def outerProd (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec x.ofLp x.ofLp

/-- Definitional characterization of `outerProd`. -/
theorem outerProd_def (x : EuclideanSpace ℝ (Fin n)) :
    outerProd x = Matrix.vecMulVec x.ofLp x.ofLp := by rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp, grind =] theorem outerProd_apply (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerProd x i j = x i * x j := by rfl

/-- Symmetry of `outerProd x`. -/
@[simp] theorem outerProd_transpose (x : EuclideanSpace ℝ (Fin n)) :
    (outerProd x)ᵀ = outerProd x := by
  ext i j; simp [mul_comm]

/-- Action of `outerProd x` on a Euclidean vector `y` equals `⟪x, y⟫_ℝ • x`. -/
theorem outerProd_toEuclideanLin (x y : EuclideanSpace ℝ (Fin n)) :
    (outerProd x).toEuclideanLin y = ⟪x, y⟫_ℝ • x := by
  ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, outerProd_def, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squaring `outerProd x` scales it by `‖x‖ ^ 2`. -/
theorem outerProd_mul_self (x : EuclideanSpace ℝ (Fin n)) :
    outerProd x * outerProd x = ‖x‖ ^ 2 • outerProd x := by
  ext i j
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Sandwiching a matrix `B` between `outerProd x` factors scales `outerProd x` by `⟪x, B x⟫_ℝ`. -/
theorem outerProd_mul_outerProd (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) :
    outerProd x * B * outerProd x = ⟪x, B.toEuclideanLin x⟫_ℝ • outerProd x := by
  ext i j
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Trace of `B * outerProd x` equals the quadratic form `⟪x, B.toEuclideanLin x⟫_ℝ`. -/
theorem trace_mul_outerProd (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (B * outerProd x).trace = ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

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

private theorem euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

private theorem integral_euclidean_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ i, Integrable (fun ω ↦ v ω i) P) (i : Fin n) :
    (∫ ω, v ω ∂P) i = ∫ ω, v ω i ∂P := by
  have heq : v = fun ω ↦ ∑ a : Fin n, v ω a • EuclideanSpace.single a (1 : ℝ) :=
    funext fun ω ↦ euclidean_eq_sum_single (v ω)
  nth_rw 1 [heq]
  rw [integral_sum_univ fun a ↦ (h a).smul_const _]
  simp_rw [integral_smul_const]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

/-! ### Single-vector Gaussian moment identities -/

private theorem integrable_coord_pow_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i : Fin n) (k : ℕ) :
    Integrable (fun ω ↦ x ω i ^ k) P := by
  convert integrable_prod_pow_stdGaussian hx (fun a ↦ if a = i then k else 0) with ω
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ a ∈ Finset.univ.erase i, x ω a ^ (if a = i then k else 0) = 1 :=
    Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
  rw [hrest]; simp

private theorem integral_coord_pow_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i : Fin n) (k : ℕ) :
    ∫ ω, x ω i ^ k ∂P = ∫ t, t ^ k ∂gaussianReal 0 1 := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hx
  obtain ⟨_, hCoord⟩ := hasLaw_stdGaussian_iff_iIndepFun.mp hx
  exact hasLaw_integral_real (hCoord i) (measurable_id.pow_const k)

private theorem integral_mul_coord_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i j : Fin n) :
    ∫ ω, x ω i * x ω j ∂P = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hx
  obtain ⟨hIndep, hCoord⟩ := hasLaw_stdGaussian_iff_iIndepFun.mp hx
  by_cases hij : i = j
  · subst hij
    have h2 := integral_coord_pow_stdGaussian hx i 2
    rw [integral_pow_two_gaussianReal_zero_one] at h2
    simpa only [↓reduceIte, sq] using h2
  · simp only [hij, ↓reduceIte]
    rw [(hIndep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hCoord i).aemeasurable.aestronglyMeasurable
      (hCoord j).aemeasurable.aestronglyMeasurable]
    have hi : ∫ ω, x ω i ∂P = 0 := by simpa using integral_coord_pow_stdGaussian hx i 1
    rw [hi, zero_mul]

private theorem integrable_mul_coord_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i j : Fin n) :
    Integrable (fun ω ↦ x ω i * x ω j) P := by
  by_cases hij : i = j
  · subst hij; simpa only [sq] using integrable_coord_pow_stdGaussian hx i 2
  · convert integrable_prod_pow_stdGaussian hx
      (fun a ↦ if a = i then 1 else if a = j then 1 else 0) with ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∏ a ∈ (Finset.univ.erase i).erase j,
        x ω a ^ (if a = i then 1 else if a = j then 1 else 0) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        rcases Finset.mem_erase.mp ha with ⟨haj, hai⟩
        simp [(Finset.mem_erase.mp hai).1, haj]
    rw [hrest]; simp [Ne.symm hij]

/-- Expected outer product `𝔼[x xᵀ]` of a standard Gaussian vector equals the identity matrix. -/
theorem integral_outerProd_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, outerProd (x ω) ∂P = 1 := by
  ext i j
  rw [integral_matrix_apply (M := fun ω ↦ outerProd (x ω))
    (fun a b ↦ integrable_mul_coord_stdGaussian hx a b) i j]
  simpa only [outerProd_apply, Matrix.one_apply] using integral_mul_coord_stdGaussian hx i j

/-- Expected quadratic form `𝔼[⟪x, B x⟫]` of a standard Gaussian vector equals `B.trace`. -/
theorem integral_quadForm_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ∂P = B.trace := by
  have heq : (fun ω ↦ ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, B i j * (x ω i * x ω j) := by
    ext ω; rw [← trace_mul_outerProd]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_sum_univ fun i ↦
    integrable_sum_univ fun j ↦ (integrable_mul_coord_stdGaussian hx i j).const_mul (B i j)]
  simp_rw [integral_sum_univ fun j ↦
    (integrable_mul_coord_stdGaussian hx _ j).const_mul (B _ j), integral_const_mul,
    integral_mul_coord_stdGaussian hx]
  simp [Matrix.trace]

/-- Expected squared norm `𝔼[‖x‖²]` of a standard Gaussian vector in `ℝⁿ` equals `n`. -/
theorem integral_norm_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, ‖x ω‖ ^ 2 ∂P = (n : ℝ) := by
  have h := integral_quadForm_stdGaussian hx (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1 (u : EuclideanSpace ℝ (Fin n)) :
      ⟪u, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 := by
    have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by ext i; simp
    rw [hid, real_inner_self_eq_norm_sq]
  simp_rw [h1] at h; simpa using h

private theorem integrable_four_coord_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (i j k l : Fin n) :
    Integrable (fun ω ↦ x ω i * x ω j * x ω k * x ω l) P := by
  let d : Fin n → ℕ := fun a ↦
    (if a = i then 1 else 0) + (if a = j then 1 else 0) +
      (if a = k then 1 else 0) + (if a = l then 1 else 0)
  have hprod : (fun ω ↦ x ω i * x ω j * x ω k * x ω l) = fun ω ↦ ∏ a : Fin n, x ω a ^ d a := by
    ext ω; simp only [d, pow_add, Finset.prod_mul_distrib]
    have h1 (c : Fin n) : (∏ a : Fin n, x ω a ^ (if a = c then 1 else 0)) = x ω c := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      have hrest : ∏ a ∈ Finset.univ.erase c, x ω a ^ (if a = c then 1 else 0) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
      rw [hrest]; simp
    rw [h1 i, h1 j, h1 k, h1 l]
  rw [hprod]; exact integrable_prod_pow_stdGaussian hx d

private theorem integral_four_coord_stdGaussian (i j k l : Fin n) :
    ∫ u, u i * u j * u k * u l ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0) := by
  let d : Fin n → ℕ := fun a ↦
    (if a = i then 1 else 0) + (if a = j then 1 else 0) +
      (if a = k then 1 else 0) + (if a = l then 1 else 0)
  have hprod (u : EuclideanSpace ℝ (Fin n)) :
      u i * u j * u k * u l = ∏ a : Fin n, u a ^ d a := by
    simp only [d, pow_add, Finset.prod_mul_distrib]
    have h1 (c : Fin n) : (∏ a : Fin n, u a ^ (if a = c then 1 else 0)) = u c := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      have hrest : ∏ a ∈ Finset.univ.erase c, u a ^ (if a = c then 1 else 0) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
      rw [hrest]; simp
    rw [h1 i, h1 j, h1 k, h1 l]
  simp_rw [hprod]
  rw [integral_prod_finset_pow_stdGaussian {i, j, k, l} d (fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [d, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l
  all_goals (subst_vars; simp_all [d, eq_comm,
    integral_pow_two_gaussianReal_zero_one, integral_pow_four_gaussianReal_zero_one])
  norm_num

private theorem mul_ite_one_zero_of_iff {p q : Prop} [Decidable p] [Decidable q]
    (b : ℝ) (hpq : p ↔ q) :
    b * (if p then (1 : ℝ) else 0) = if q then b else 0 := by
  by_cases hq : q
  · have hp : p := hpq.mpr hq
    simp only [hp, hq, ↓reduceIte, mul_one]
  · have hp : ¬p := fun h ↦ hq (hpq.mp h)
    simp only [hp, hq, ↓reduceIte, mul_zero]

private theorem integrable_entry_outerProd_mul_outerProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Integrable (fun ω ↦ (outerProd (x ω) * B * outerProd (x ω)) i j) P := by
  have heq : (fun ω ↦ (outerProd (x ω) * B * outerProd (x ω)) i j) =
      fun ω ↦ ∑ k : Fin n, ∑ l : Fin n, B k l * (x ω i * x ω k * x ω l * x ω j) := by
    ext ω; simp only [Matrix.mul_apply, outerProd_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact integrable_sum_univ fun k ↦
    integrable_sum_univ fun l ↦ (integrable_four_coord_hasLaw hx i k l j).const_mul (B k l)

/-- Expected rank-one sandwich `𝔼[x xᵀ B x xᵀ]` equals `B + Bᵀ + B.trace • 1`. -/
theorem integral_outerProd_mul_outerProd_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, outerProd (x ω) * B * outerProd (x ω) ∂P =
      B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [integral_matrix_apply (integrable_entry_outerProd_mul_outerProd hx B) i j]
  have heq : (fun ω ↦ (outerProd (x ω) * B * outerProd (x ω)) i j) =
      fun ω ↦ ∑ k : Fin n, ∑ l : Fin n, B k l * (x ω i * x ω k * x ω l * x ω j) := by
    ext ω; simp only [Matrix.mul_apply, outerProd_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hmeas_four (a b c e : Fin n) :
      Measurable fun u : EuclideanSpace ℝ (Fin n) ↦ u a * u b * u c * u e := by
    have hc (idx : Fin n) : Measurable fun u : EuclideanSpace ℝ (Fin n) ↦ u idx :=
      (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.measurable
    exact (((hc a).mul (hc b)).mul (hc c)).mul (hc e)
  rw [heq, integral_sum_univ fun k ↦
    integrable_sum_univ fun l ↦ (integrable_four_coord_hasLaw hx i k l j).const_mul (B k l)]
  simp_rw [integral_sum_univ fun l ↦ (integrable_four_coord_hasLaw hx i _ l j).const_mul (B _ l),
    integral_const_mul]
  have hstep (k l : Fin n) :
      ∫ ω, x ω i * x ω k * x ω l * x ω j ∂P =
        ∫ u, u i * u k * u l * u j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    hasLaw_integral_real hx (hmeas_four i k l j)
  simp_rw [hstep, integral_four_coord_stdGaussian]
  have ha (p q : Fin n) :
      (∑ k : Fin n, ∑ l : Fin n, if k = p ∧ l = q then B k l else 0) = B p q := by
    simp_rw [ite_and]; simp
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply]
    have hsum : (∑ k : Fin n, ∑ l : Fin n, B k l *
        (((if i = k ∧ l = i then (1 : ℝ) else 0) + (if i = l ∧ k = i then 1 else 0)) +
          (if True ∧ k = l then 1 else 0))) =
        (∑ k : Fin n, ∑ l : Fin n, if k = i ∧ l = i then B k l else 0) +
          (∑ k : Fin n, ∑ l : Fin n, if k = i ∧ l = i then B k l else 0) +
          (∑ k : Fin n, ∑ l : Fin n, if k = l then B k l else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hs1 := mul_ite_one_zero_of_iff (B k l)
        (show (i = k ∧ l = i) ↔ (k = i ∧ l = i) from
          ⟨fun ⟨a, c⟩ ↦ ⟨a.symm, c⟩, fun ⟨a, c⟩ ↦ ⟨a.symm, c⟩⟩)
      have hs2 := mul_ite_one_zero_of_iff (B k l)
        (show (i = l ∧ k = i) ↔ (k = i ∧ l = i) from
          ⟨fun ⟨a, c⟩ ↦ ⟨c, a.symm⟩, fun ⟨a, c⟩ ↦ ⟨c.symm, a⟩⟩)
      have hs3 := mul_ite_one_zero_of_iff (B k l)
        (show (True ∧ k = l) ↔ (k = l) from ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩)
      rw [mul_add, mul_add, hs1, hs2, hs3]
    rw [hsum, ha]; simp
  · simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, hij,
      ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    have hsum : (∑ k : Fin n, ∑ l : Fin n, B k l *
        (((if i = k ∧ l = j then (1 : ℝ) else 0) + (if i = l ∧ k = j then 1 else 0)) +
          (if False ∧ k = l then 1 else 0))) =
        (∑ k : Fin n, ∑ l : Fin n, if k = i ∧ l = j then B k l else 0) +
          (∑ k : Fin n, ∑ l : Fin n, if k = j ∧ l = i then B k l else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hs1 := mul_ite_one_zero_of_iff (B k l)
        (show (i = k ∧ l = j) ↔ (k = i ∧ l = j) from
          ⟨fun ⟨a, c⟩ ↦ ⟨a.symm, c⟩, fun ⟨a, c⟩ ↦ ⟨a.symm, c⟩⟩)
      have hs2 := mul_ite_one_zero_of_iff (B k l)
        (show (i = l ∧ k = j) ↔ (k = j ∧ l = i) from
          ⟨fun ⟨a, c⟩ ↦ ⟨c, a.symm⟩, fun ⟨a, c⟩ ↦ ⟨c.symm, a⟩⟩)
      have hs3 : B k l * (if False ∧ k = l then (1 : ℝ) else 0) = 0 := by simp
      rw [mul_add, mul_add, hs1, hs2, hs3, add_zero]
    rw [hsum, ha, ha]

/-- Expected square `𝔼[(x xᵀ)²]` of a standard Gaussian outer product equals `(2 + n) • 1`. -/
theorem integral_outerProd_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, outerProd (x ω) * outerProd (x ω) ∂P =
      (2 + (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h := integral_outerProd_mul_outerProd_stdGaussian hx (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin] at h
  rw [h]; ext i j; simp [Matrix.one_apply]; split_ifs <;> ring

/-- Expected squared quadratic form `𝔼[⟪x, B x⟫²]` equals `(B * (B + Bᵀ)).trace + B.trace ^ 2`. -/
theorem integral_sq_quadForm_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2 ∂P = (B * (B + Bᵀ)).trace + B.trace ^ 2 := by
  have hsq : (fun ω ↦ ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        B i j * (outerProd (x ω) * B * outerProd (x ω)) j i := by
    ext ω
    have h1 : ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2 =
        (B * (outerProd (x ω) * B * outerProd (x ω))).trace := by
      rw [outerProd_mul_outerProd, Matrix.mul_smul, Matrix.trace_smul, trace_mul_outerProd,
        smul_eq_mul, sq]
    rw [h1]; simp [Matrix.trace, Matrix.mul_apply]
  have hentry (j i : Fin n) :
      ∫ ω, (outerProd (x ω) * B * outerProd (x ω)) j i ∂P =
        (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ)) j i := by
    rw [← integral_matrix_apply (integrable_entry_outerProd_mul_outerProd hx B) j i,
      integral_outerProd_mul_outerProd_stdGaussian hx B]
  rw [hsq, integral_sum_univ fun i ↦
    integrable_sum_univ fun j ↦
      (integrable_entry_outerProd_mul_outerProd hx B j i).const_mul (B i j)]
  simp_rw [integral_sum_univ fun j ↦
    (integrable_entry_outerProd_mul_outerProd hx B j _).const_mul (B _ j), integral_const_mul,
    hentry]
  have htr : (∑ i : Fin n, ∑ j : Fin n,
      B i j * (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ)) j i) =
      (B * (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ))).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [htr, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, sq]

/-- Symmetric specialization of `integral_sq_quadForm_stdGaussian`: when `B.IsSymm`,
`𝔼[⟪x, B x⟫²] = 2 * (B * B).trace + B.trace ^ 2`. -/
theorem integral_sq_quadForm_stdGaussian_of_isSymm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) :
    ∫ ω, ⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ ^ 2 ∂P = 2 * (B * B).trace + B.trace ^ 2 := by
  rw [integral_sq_quadForm_stdGaussian hx B, hB.eq, Matrix.mul_add, Matrix.trace_add, two_mul]

/-- Expected fourth norm moment `𝔼[‖x‖⁴]` of a standard Gaussian vector equals `n (n + 2)`. -/
theorem integral_norm_pow_four_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, ‖x ω‖ ^ 4 ∂P = (n : ℝ) * ((n : ℝ) + 2) := by
  have h := integral_sq_quadForm_stdGaussian_of_isSymm hx Matrix.isSymm_one
  have hnorm (u : EuclideanSpace ℝ (Fin n)) :
      ⟪u, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u⟫_ℝ ^ 2 = ‖u‖ ^ 4 := by
    have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by ext i; simp
    rw [hid, real_inner_self_eq_norm_sq, ← pow_mul]
  simp_rw [hnorm] at h
  rw [h]; simp; ring

/-- Expected cubic vector moment `𝔼[(⟪x, B x⟫ * ⟪b, x⟫) • x]` equals
`(B + Bᵀ + B.trace • 1)ᵀ b`. -/
theorem integral_quadForm_mul_inner_smul_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (⟪x ω, B.toEuclideanLin (x ω)⟫_ℝ * ⟪b, x ω⟫_ℝ) • x ω ∂P =
      (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ.toEuclideanLin b := by
  have hid (u : EuclideanSpace ℝ (Fin n)) :
      (⟪u, B.toEuclideanLin u⟫_ℝ * ⟪b, u⟫_ℝ) • u =
        (outerProd u * B * outerProd u).toEuclideanLin b := by
    rw [outerProd_mul_outerProd, map_smul, LinearMap.smul_apply, outerProd_toEuclideanLin,
      real_inner_comm b, smul_smul]
  simp_rw [hid]
  have heq_coord (i : Fin n) :
      (fun ω ↦ ((outerProd (x ω) * B * outerProd (x ω)).toEuclideanLin b) i) =
        fun ω ↦ ∑ j : Fin n, b j * (outerProd (x ω) * B * outerProd (x ω)) i j := by
    ext ω
    change ((outerProd (x ω) * B * outerProd (x ω)) *ᵥ b.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcoord_int (i : Fin n) :
      Integrable (fun ω ↦ ((outerProd (x ω) * B * outerProd (x ω)).toEuclideanLin b) i) P := by
    rw [heq_coord i]
    exact integrable_sum_univ fun j ↦
      (integrable_entry_outerProd_mul_outerProd hx B i j).const_mul (b j)
  ext i
  rw [integral_euclidean_apply hcoord_int i, heq_coord i,
    integral_sum_univ fun j ↦
      (integrable_entry_outerProd_mul_outerProd hx B i j).const_mul (b j)]
  have hentry (i j : Fin n) :
      ∫ ω, (outerProd (x ω) * B * outerProd (x ω)) i j ∂P =
        (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    rw [← integral_matrix_apply (integrable_entry_outerProd_mul_outerProd hx B) i j,
      integral_outerProd_mul_outerProd_stdGaussian hx B]
  simp_rw [integral_const_mul, hentry]
  have hsymm : (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, add_comm Bᵀ B]
  rw [hsymm]
  change ∑ j : Fin n, b j * (B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
    ((B + Bᵀ + B.trace • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ b.ofLp) i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end Papers.arxiv_2405_02462
