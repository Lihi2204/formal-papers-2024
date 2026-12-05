module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Elliptical
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Definitions for Testing Elliptical Models in High Dimensions

Core definitions, sample-split statistics, population parameters, measurability results, and the
elliptical triangular-array null model for high-dimensional elliptical goodness-of-fit testing.

## Main declarations

* `divOne`, `truncAt`, `truncThresh`: guarded division, truncation, and `p ^ (-3 / 4) * log p`.
* `corrMatrix`, `matEntryL4Pow`, `matEntryL2Sq`, `nu`, `stableRank`, `gaussianQuadMoment`:
  matrix norms, correlation matrix, trace powers, stable rank, and Gaussian quadratic moments.
* `firstHalf`, `secondHalf`, `sampleCovFirst`, `sampleCovSecond`, `sampleCovFull`, `tildeKappaJ`,
  `tildeKappa`, `pairSampleVar`, `checkVarSqNorm`, `hatVarSqNorm`, `uStatU`, `vStatV`,
  `checkKappa`, `testStatT`, `sigmaSq1`, `sigmaSq2`, `sigmaSq`, `sigmaParam`, `hatBeta`,
  `hatGamma`, `hatC`, `hatSigmaSq1`, `hatSigmaSq2`, `hatSigmaSq`, `hatSigma`, `rejectionEvent`.
* `ellipticalObs`, `IsEllipticalNullArray`, `IsEllipticalNullArray.subseq`, `obsVec`, `sampleArr`,
  `ellipticalRatio`, `varsigmaSq`, `popKurtosis`: null-array model and population moments.

## Source correspondence

Formalizes `JASA_resubmit.tex` definitions and null assumptions.
-/

public section
noncomputable section
open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology
namespace Papers.arxiv_2408_05514

/-! ### 1. Guarded Division and Truncation -/
section GuardedDivisionAndTruncation

/-- Guarded real division returning `1` when the denominator is `0`. -/
def divOne (a b : ℝ) : ℝ := if b = 0 then 1 else a / b
theorem divOne_def (a b : ℝ) : divOne a b = if b = 0 then 1 else a / b := by rfl
@[simp, grind =] theorem divOne_zero (a : ℝ) : divOne a 0 = 1 := by simp [divOne_def]
@[simp, grind =] theorem divOne_of_ne_zero {a b : ℝ} (hb : b ≠ 0) : divOne a b = a / b := by
  simp [divOne_def, hb]
theorem divOne_eq_div {a b : ℝ} (hb : b ≠ 0) : divOne a b = a / b := divOne_of_ne_zero hb
/-- Guarded division of nonnegative numerator and denominator is nonnegative. -/
theorem divOne_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ divOne a b := by
  by_cases h : b = 0 <;> [simp [h]; exact (divOne_of_ne_zero h).symm ▸ div_nonneg ha hb]
@[fun_prop] theorem measurable_divOne : Measurable (fun p : ℝ × ℝ ↦ divOne p.1 p.2) := by
  simp_rw [divOne_def]; exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const (measurable_fst.div measurable_snd)
@[fun_prop] theorem Measurable.divOne {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ divOne (f x) (g x)) :=
  measurable_divOne.comp (hf.prodMk hg)

/-- Symmetric truncation at level `t`: `sgn(x) * min |x| t` (and `0` at `x = 0`). -/
def truncAt (x t : ℝ) : ℝ := if x = 0 then 0 else (if 0 < x then 1 else -1) * min |x| t
theorem truncAt_def (x t : ℝ) :
    truncAt x t = if x = 0 then 0 else (if 0 < x then 1 else -1) * min |x| t := by rfl
@[simp, grind =] theorem truncAt_zero_left (t : ℝ) : truncAt 0 t = 0 := by simp [truncAt_def]
private lemma abs_truncAt_eq (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |truncAt x t| = if x = 0 then 0 else min |x| t := by
  by_cases hx : x = 0
  · simp [hx]
  · have hsgn : |if (0 : ℝ) < x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [truncAt_def, ite_eq_right hx, ite_eq_right hx, abs_mul, hsgn, one_mul,
      abs_of_nonneg (le_min (abs_nonneg x) ht)]
/-- For `0 ≤ t`, `|truncAt x t| ≤ |x|`. -/
theorem abs_truncAt_le (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : |truncAt x t| ≤ |x| := by
  rw [abs_truncAt_eq x ht]; split_ifs <;> [exact abs_nonneg x; exact min_le_left _ _]
/-- For `0 ≤ t`, `|truncAt x t| ≤ t`. -/
theorem abs_truncAt_le_right (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : |truncAt x t| ≤ t := by
  rw [abs_truncAt_eq x ht]; split_ifs <;> [exact ht; exact min_le_right _ _]
/-- When `|x| ≤ t`, `truncAt x t = x`. -/
theorem truncAt_eq_self {x t : ℝ} (h : |x| ≤ t) : truncAt x t = x := by
  rw [truncAt_def, min_eq_left h]; by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]; by_cases hpos : 0 < x
    · rw [ite_eq_left hpos, one_mul, abs_of_pos hpos]
    · rw [ite_eq_right hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hx)]; ring
@[fun_prop] theorem measurable_truncAt : Measurable (fun p : ℝ × ℝ ↦ truncAt p.1 p.2) := by
  simp_rw [truncAt_def]; exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const ((Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const measurable_const).mul
      ((continuous_abs.comp continuous_fst).min continuous_snd).measurable)
@[fun_prop] theorem Measurable.truncAt {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ truncAt (f x) (g x)) :=
  measurable_truncAt.comp (hf.prodMk hg)

/-- Truncation threshold `t_p = p ^ (-3 / 4) * log p`. -/
def truncThresh (p : ℕ) : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log (p : ℝ)
theorem truncThresh_def (p : ℕ) :
    truncThresh p = (p : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log (p : ℝ) := by rfl
@[simp, grind =] theorem truncThresh_apply (p : ℕ) :
    truncThresh p = (p : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log (p : ℝ) := by rfl
/-- `truncThresh p` is nonnegative for `1 ≤ p`. -/
theorem truncThresh_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ truncThresh p := by
  rw [truncThresh_def]; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (Real.log_nonneg (Nat.one_le_cast.mpr hp))

end GuardedDivisionAndTruncation

/-! ### 2. Matrix Norms, Correlation Matrix, Traces, Stable Rank, Gaussian Quadratic Moments -/
section MatrixDefs
variable {p : ℕ}

/-- Correlation matrix of `A` with `(j, k)` entry `divOne (A j k) √(A j j * A k k)`. -/
def corrMatrix (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ divOne (A j k) √(A j j * A k k)
theorem corrMatrix_def (A : Matrix (Fin p) (Fin p) ℝ) :
    corrMatrix A = Matrix.of fun j k ↦ divOne (A j k) √(A j j * A k k) := by rfl
@[simp, grind =] theorem corrMatrix_apply (A : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
    corrMatrix A j k = divOne (A j k) √(A j j * A k k) := by rfl
/-- `corrMatrix A` is symmetric when `A` is symmetric. -/
theorem corrMatrix_isSymm {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) :
    (corrMatrix A).IsSymm := by ext j k; simp [hA.apply j k, mul_comm]
/-- Diagonal entries of `corrMatrix A` equal `1` when diagonal entries of `A` are positive. -/
theorem corrMatrix_diag_of_pos {A : Matrix (Fin p) (Fin p) ℝ} (hpos : ∀ j, 0 < A j j)
    (j : Fin p) : corrMatrix A j j = 1 := by
  rw [corrMatrix_apply, Real.sqrt_mul_self (hpos j).le, divOne_of_ne_zero (hpos j).ne',
    div_self (hpos j).ne']
/-- Squared diagonal entries of `corrMatrix A` always equal `1`. -/
theorem corrMatrix_diag_sq (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    corrMatrix A j j ^ 2 = 1 := by
  rw [corrMatrix_apply]; rcases lt_trichotomy (A j j) 0 with hneg | hzero | hpos
  · rw [show A j j * A j j = (-A j j) * (-A j j) by ring, Real.sqrt_mul_self (by linarith),
      divOne_of_ne_zero (by linarith), div_neg, div_self hneg.ne, neg_one_sq]
  · simp [hzero]
  · rw [Real.sqrt_mul_self hpos.le, divOne_of_ne_zero hpos.ne', div_self hpos.ne', one_pow]
/-- `corrMatrix A` is positive semidefinite when `A` is PSD with positive diagonal entries. -/
theorem corrMatrix_posSemidef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (hpos : ∀ j, 0 < A j j) : (corrMatrix A).PosSemidef := by
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun j ↦ (√(A j j))⁻¹
  have hcong : corrMatrix A = Dᴴ * A * D := by
    ext j k; have hsqrt : √(A j j * A k k) = √(A j j) * √(A k k) := Real.sqrt_mul (hpos j).le _
    have hne : √(A j j * A k k) ≠ 0 := hsqrt ▸
      mul_ne_zero (Real.sqrt_ne_zero'.mpr (hpos j)) (Real.sqrt_ne_zero'.mpr (hpos k))
    rw [corrMatrix_apply, divOne_of_ne_zero hne, hsqrt]
    simp [D, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [hcong]; exact hA.conjTranspose_mul_mul_same D
/-- Entries of `corrMatrix A` lie in `[-1, 1]` when `A` is PSD with positive diagonal entries. -/
theorem abs_corrMatrix_le_one {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (hpos : ∀ j, 0 < A j j) (j k : Fin p) : |corrMatrix A j k| ≤ 1 := by
  by_cases hjk : j = k
  · subst hjk; rw [corrMatrix_diag_of_pos hpos, abs_one]
  · set R := corrMatrix A; set v : Fin p → ℝ := Pi.single j 1 - R j k • Pi.single k 1
    have hquad := (corrMatrix_posSemidef hA hpos).dotProduct_mulVec_nonneg v
    have hdot : ∀ w : Fin p → ℝ, v ⬝ᵥ w = w j - R j k * w k := fun w ↦ by
      simp [v, dotProduct, sub_mul, Pi.single_apply, mul_ite, ite_mul, Finset.sum_sub_distrib]
    have hRv : ∀ a : Fin p, (R *ᵥ v) a = R a j - R j k * R a k := fun a ↦ by
      change R a ⬝ᵥ v = _; rw [dotProduct_comm, hdot]
    have hRj : R j j = 1 := corrMatrix_diag_of_pos hpos j
    have hRk : R k k = 1 := corrMatrix_diag_of_pos hpos k
    have hRkj : R k j = R j k := ((corrMatrix_isSymm hA.isHermitian.isSymm).apply k j).symm
    have hcalc : star v ⬝ᵥ (R *ᵥ v) = 1 - R j k ^ 2 := by
      rw [star_trivial, hdot, hRv, hRv, hRj, hRk, hRkj]; ring
    rw [hcalc, sub_nonneg, ← one_pow 2] at hquad; exact abs_le_of_sq_le_sq hquad zero_le_one
@[fun_prop] theorem measurable_corrMatrix : Measurable (corrMatrix (p := p)) := by
  rw [Matrix.measurable_iff]; intro j k; simp_rw [corrMatrix_apply]
  exact Measurable.divOne Matrix.measurable_apply
    (Measurable.sqrt (Matrix.measurable_apply.mul Matrix.measurable_apply))

/-- Fourth power of the entrywise `ℓ⁴` norm of a matrix: `∑ j k, A j k ^ 4`. -/
def matEntryL4Pow (A : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ j : Fin p, ∑ k : Fin p, A j k ^ 4
theorem matEntryL4Pow_def (A : Matrix (Fin p) (Fin p) ℝ) :
    matEntryL4Pow A = ∑ j : Fin p, ∑ k : Fin p, A j k ^ 4 := by rfl
theorem matEntryL4Pow_nonneg (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ matEntryL4Pow A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
@[fun_prop] theorem continuous_matEntryL4Pow : Continuous (matEntryL4Pow (p := p)) := by
  change Continuous fun A ↦ matEntryL4Pow A; simp_rw [matEntryL4Pow_def]; fun_prop
@[fun_prop] theorem measurable_matEntryL4Pow : Measurable (matEntryL4Pow (p := p)) :=
  continuous_matEntryL4Pow.measurable
/-- Squared entrywise `ℓ²` (Frobenius) norm of a matrix: `∑ j k, A j k ^ 2`. -/
def matEntryL2Sq (A : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ j : Fin p, ∑ k : Fin p, A j k ^ 2
theorem matEntryL2Sq_def (A : Matrix (Fin p) (Fin p) ℝ) :
    matEntryL2Sq A = ∑ j : Fin p, ∑ k : Fin p, A j k ^ 2 := by rfl
theorem matEntryL2Sq_nonneg (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ matEntryL2Sq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[fun_prop] theorem continuous_matEntryL2Sq : Continuous (matEntryL2Sq (p := p)) := by
  change Continuous fun A ↦ matEntryL2Sq A; simp_rw [matEntryL2Sq_def]; fun_prop
@[fun_prop] theorem measurable_matEntryL2Sq : Measurable (matEntryL2Sq (p := p)) :=
  continuous_matEntryL2Sq.measurable
/-- Trace power `ν_k(A) = tr(A ^ k)`. -/
def nu (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) : ℝ := (A ^ k).trace
theorem nu_def (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) : nu A k = (A ^ k).trace := by rfl
@[simp, grind =] theorem nu_zero (A : Matrix (Fin p) (Fin p) ℝ) : nu A 0 = p := by simp [nu_def]
@[simp, grind =] theorem nu_one (A : Matrix (Fin p) (Fin p) ℝ) : nu A 1 = A.trace := by
  simp [nu_def]
/-- For symmetric `A`, `nu A 2 = matEntryL2Sq A`. -/
theorem nu_two_eq_matEntryL2Sq {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) :
    nu A 2 = matEntryL2Sq A := by
  rw [nu_def, sq, matEntryL2Sq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hA.apply _ _, sq]
theorem nu_nonneg {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (k : ℕ) : 0 ≤ nu A k :=
  (hA.pow k).trace_nonneg
@[fun_prop] theorem continuous_nu (k : ℕ) :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ nu A k) := by
  simp_rw [nu_def, Matrix.trace, Matrix.diag_apply]; fun_prop
@[fun_prop] theorem measurable_nu (k : ℕ) :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ nu A k) := (continuous_nu k).measurable
/-- Stable rank `r(S) = tr(S)² / tr(S²)` with zero-denominator convention equal to `1`. -/
def stableRank (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := divOne (nu S 1 ^ 2) (nu S 2)
theorem stableRank_def (S : Matrix (Fin p) (Fin p) ℝ) :
    stableRank S = divOne (nu S 1 ^ 2) (nu S 2) := by rfl
theorem stableRank_nonneg {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) : 0 ≤ stableRank S :=
  divOne_nonneg (sq_nonneg _) (nu_nonneg hS 2)

/-- Standard Gaussian quadratic moment `g_k(M) = E[(zᵀ M z)^k]` for `z ~ N(0, I_p)`. -/
def gaussianQuadMoment (M : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin p),
    ⟪z, M.toEuclideanLin z⟫_ℝ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin p))
theorem gaussianQuadMoment_def (M : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    gaussianQuadMoment M k = ∫ z : EuclideanSpace ℝ (Fin p),
      ⟪z, M.toEuclideanLin z⟫_ℝ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by rfl
private lemma integrable_norm_pow_two_mul_stdGaussian (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖z‖ ^ (2 * k))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  by_cases hk : k = 0
  · simp [hk]
  · exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) (2 * k : ℕ)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow (by positivity)
private lemma inner_toEuclideanLin_eq_sum (M : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    ⟪z, M.toEuclideanLin z⟫_ℝ = ∑ j : Fin p, ∑ l : Fin p, M j l * (z l * z j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma abs_inner_toEuclideanLin_le (M : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    |⟪z, M.toEuclideanLin z⟫_ℝ| ≤ (∑ j : Fin p, ∑ l : Fin p, |M j l|) * ‖z‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum]
  calc |∑ j : Fin p, ∑ l : Fin p, M j l * (z l * z j)|
      ≤ ∑ j : Fin p, |∑ l : Fin p, M j l * (z l * z j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin p, ∑ l : Fin p, |M j l * (z l * z j)| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin p, ∑ l : Fin p, |M j l| * ‖z‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le z l) (PiLp.norm_apply_le z j)
        (abs_nonneg _) (norm_nonneg z)) (abs_nonneg _)
    _ = (∑ j : Fin p, ∑ l : Fin p, |M j l|) * ‖z‖ ^ 2 := by simp_rw [← Finset.sum_mul]
/-- The `k`-th power of a real quadratic form is integrable under `stdGaussian`. -/
theorem integrable_inner_toEuclideanLin_pow_stdGaussian (M : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  refine ((integrable_norm_pow_two_mul_stdGaussian k).const_mul
    ((∑ j : Fin p, ∑ l : Fin p, |M j l|) ^ k)).mono'
    ((continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).pow
      k).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  simpa [mul_pow, ← pow_mul, mul_comm 2 k] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_inner_toEuclideanLin_le M z) k
/-- `gaussianQuadMoment · k` is continuous on `Matrix (Fin p) (Fin p) ℝ`. -/
@[fun_prop] theorem continuous_gaussianQuadMoment (k : ℕ) :
    Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ gaussianQuadMoment M k) := by
  have hpi : Continuous (fun A : Fin p → Fin p → ℝ ↦ gaussianQuadMoment (Matrix.of A) k) := by
    rw [continuous_iff_continuousAt]; intro A₀
    let U : Set (Fin p → Fin p → ℝ) := {A | ∀ j l, |A j l - A₀ j l| < 1}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ j : Fin p, ⋂ l : Fin p, {A : Fin p → Fin p → ℝ | |A j l - A₀ j l| < 1} by
        ext A; simp [U]]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun l ↦
        isOpen_lt ((continuous_apply_apply j l).sub continuous_const).abs continuous_const
    let C₀ : ℝ := ∑ j : Fin p, ∑ l : Fin p, (|A₀ j l| + 1)
    simp_rw [gaussianQuadMoment_def]
    refine continuousAt_of_dominated (bound := fun z ↦ C₀ ^ k * ‖z‖ ^ (2 * k))
      (Filter.Eventually.of_forall fun A ↦ ((continuous_id.inner
        (Matrix.of A).toEuclideanLin.continuous_of_finiteDimensional).pow k).aestronglyMeasurable)
      ?_ ((integrable_norm_pow_two_mul_stdGaussian k).const_mul _) ?_
    · filter_upwards [hU_open.mem_nhds fun _ _ ↦ by simp] with A hA
      refine Filter.Eventually.of_forall fun z ↦ ?_; rw [Real.norm_eq_abs, abs_pow]
      have hC : ∑ j : Fin p, ∑ l : Fin p, |Matrix.of A j l| ≤ C₀ := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        have hlt := (hA j l).le
        have htri : |A j l| ≤ |A₀ j l| + |A j l - A₀ j l| := by
          simpa [sub_eq_add_neg, add_comm, add_left_comm] using abs_add_le (A j l - A₀ j l) (A₀ j l)
        simp only [Matrix.of_apply]; linarith
      simpa [mul_pow, ← pow_mul, mul_comm 2 k] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_inner_toEuclideanLin_le (Matrix.of A) z).trans
          (mul_le_mul_of_nonneg_right hC (sq_nonneg _))) k
    · exact Filter.Eventually.of_forall fun z ↦ Continuous.continuousAt (by
        simp_rw [inner_toEuclideanLin_eq_sum, Matrix.of_apply]; fun_prop)
  exact hpi.comp (continuous_pi fun j ↦ continuous_pi fun l ↦ continuous_id.matrix_elem j l)
@[fun_prop] theorem measurable_gaussianQuadMoment (k : ℕ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ gaussianQuadMoment M k) :=
  (continuous_gaussianQuadMoment k).measurable

end MatrixDefs

/-! ### 3. Sample Split and Test Statistics -/
section SampleStatistics

/-- Index set `{0, ..., n/2 - 1}` of the first half of `Fin n`. -/
def firstHalf (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
theorem firstHalf_def (n : ℕ) :
    firstHalf n = Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2 := by rfl
@[simp, grind =] theorem mem_firstHalf {n : ℕ} {i : Fin n} : i ∈ firstHalf n ↔ i.1 < n / 2 := by
  simp [firstHalf_def]
/-- Index set `{n/2, ..., n - 1}` of the second half of `Fin n`. -/
def secondHalf (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n / 2 ≤ i.1
theorem secondHalf_def (n : ℕ) :
    secondHalf n = Finset.univ.filter fun i : Fin n ↦ n / 2 ≤ i.1 := by rfl
@[simp, grind =] theorem mem_secondHalf {n : ℕ} {i : Fin n} : i ∈ secondHalf n ↔ n / 2 ≤ i.1 := by
  simp [secondHalf_def]
theorem disjoint_firstHalf_secondHalf (n : ℕ) : Disjoint (firstHalf n) (secondHalf n) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  rw [mem_firstHalf] at h1; rw [mem_secondHalf] at h2; omega
theorem firstHalf_union_secondHalf (n : ℕ) : firstHalf n ∪ secondHalf n = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_firstHalf, mem_secondHalf, Finset.mem_univ, iff_true]; omega
theorem firstHalf_card (n : ℕ) : (firstHalf n).card = n / 2 := by
  have hcard : (firstHalf n).card = Fintype.card (Fin (n / 2)) := by
    refine Finset.card_bij (fun i _ ↦ ⟨i.1, (mem_firstHalf.mp ‹_›)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (n / 2) → ℕ) h)
    · intro b _; exact ⟨⟨b.1, lt_of_lt_of_le b.2 (Nat.div_le_self n 2)⟩, mem_firstHalf.mpr b.2, rfl⟩
  simpa using hcard
theorem secondHalf_card {n : ℕ} (hn : Even n) : (secondHalf n).card = n / 2 := by
  have hsum : (firstHalf n).card + (secondHalf n).card = n := by
    rw [← Finset.card_union_of_disjoint (disjoint_firstHalf_secondHalf n),
      firstHalf_union_secondHalf, Finset.card_univ, Fintype.card_fin]
  rw [firstHalf_card] at hsum; obtain ⟨m, rfl⟩ := hn; omega

variable {n p : ℕ}

@[fun_prop] private lemma measurable_coord (i : Fin n) (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ x i j) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp (continuous_apply i)).measurable

/-- Sample covariance matrix `Σ̃` computed from the first half of the sample. -/
def sampleCovFirst (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.sampleSecondMoment fun i : firstHalf n ↦ (x i.1).ofLp
theorem sampleCovFirst_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovFirst x = TauCeti.sampleSecondMoment fun i : firstHalf n ↦ (x i.1).ofLp := by rfl
@[simp, grind =] theorem sampleCovFirst_apply (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j k : Fin p) :
    sampleCovFirst x j k = ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j * x i k := by
  simp only [sampleCovFirst_def, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum, star_trivial, smul_eq_mul, Fintype.card_coe, firstHalf_card]
  congr 1; exact Finset.sum_coe_sort (firstHalf n) fun i ↦ x i j * x i k
theorem posSemidef_sampleCovFirst (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovFirst x).PosSemidef := TauCeti.posSemidef_sampleSecondMoment _
theorem isSymm_sampleCovFirst (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovFirst x).IsSymm := (posSemidef_sampleCovFirst x).isHermitian.isSymm
@[fun_prop] theorem measurable_sampleCovFirst : Measurable (sampleCovFirst (n := n) (p := p)) := by
  rw [Matrix.measurable_iff]; intro j k; simp_rw [sampleCovFirst_apply]; fun_prop

/-- Sample covariance matrix `Σ̌` computed from the second half of the sample. -/
def sampleCovSecond (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.sampleSecondMoment fun i : secondHalf n ↦ (x i.1).ofLp
theorem sampleCovSecond_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovSecond x = TauCeti.sampleSecondMoment fun i : secondHalf n ↦ (x i.1).ofLp := by rfl
@[simp, grind =] theorem sampleCovSecond_apply (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j k : Fin p) : sampleCovSecond x j k =
      ((secondHalf n).card : ℝ)⁻¹ * ∑ i ∈ secondHalf n, x i j * x i k := by
  simp only [sampleCovSecond_def, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum, star_trivial, smul_eq_mul, Fintype.card_coe]
  congr 1; exact Finset.sum_coe_sort (secondHalf n) fun i ↦ x i j * x i k
theorem sampleCovSecond_apply_of_even (hn : Even n) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j k : Fin p) :
    sampleCovSecond x j k = ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ secondHalf n, x i j * x i k := by
  rw [sampleCovSecond_apply, secondHalf_card hn]
theorem posSemidef_sampleCovSecond (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovSecond x).PosSemidef := TauCeti.posSemidef_sampleSecondMoment _
theorem isSymm_sampleCovSecond (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovSecond x).IsSymm := (posSemidef_sampleCovSecond x).isHermitian.isSymm
@[fun_prop] theorem measurable_sampleCovSecond :
    Measurable (sampleCovSecond (n := n) (p := p)) := by
  rw [Matrix.measurable_iff]; intro j k; simp_rw [sampleCovSecond_apply]; fun_prop

/-- Full-sample covariance matrix `Σ̂` computed from all `n` observations. -/
def sampleCovFull (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.sampleSecondMoment fun i : Fin n ↦ (x i).ofLp
theorem sampleCovFull_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovFull x = TauCeti.sampleSecondMoment fun i : Fin n ↦ (x i).ofLp := by rfl
@[simp, grind =] theorem sampleCovFull_apply (x : Fin n → EuclideanSpace ℝ (Fin p))
    (j k : Fin p) : sampleCovFull x j k = (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k := by
  simp only [sampleCovFull_def, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum, star_trivial, smul_eq_mul, Fintype.card_fin]
theorem posSemidef_sampleCovFull (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovFull x).PosSemidef := TauCeti.posSemidef_sampleSecondMoment _
theorem isSymm_sampleCovFull (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovFull x).IsSymm := (posSemidef_sampleCovFull x).isHermitian.isSymm
@[fun_prop] theorem measurable_sampleCovFull : Measurable (sampleCovFull (n := n) (p := p)) := by
  rw [Matrix.measurable_iff]; intro j k; simp_rw [sampleCovFull_apply]; fun_prop

/-- Coordinatewise sample kurtosis `κ̃_j` on the first half of the sample. -/
def tildeKappaJ (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : ℝ :=
  divOne (((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j ^ 4) (sampleCovFirst x j j ^ 2)
theorem tildeKappaJ_def (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    tildeKappaJ x j = divOne (((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j ^ 4)
      (sampleCovFirst x j j ^ 2) := by rfl
/-- `1 ≤ tildeKappaJ x j` holds unconditionally by Cauchy-Schwarz. -/
theorem one_le_tildeKappaJ (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    1 ≤ tildeKappaJ x j := by
  rw [tildeKappaJ_def]; by_cases hden : sampleCovFirst x j j ^ 2 = 0
  · rw [hden, divOne_zero]
  · rw [divOne_of_ne_zero hden, one_le_div (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hden)),
      sampleCovFirst_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (firstHalf n) (fun _ ↦ (1 : ℝ)) (fun i ↦ x i j ^ 2)
    have hpow : ∀ i, (x i j ^ 2) ^ 2 = x i j ^ 4 := fun _ ↦ by ring
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, firstHalf_card,
      hpow] at hcs
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
      by_contra hle
      have h0 : n / 2 = 0 := Nat.cast_eq_zero.mp (le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _))
      simp [h0] at hden
    have hmul : (((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j * x i j) ^ 2 =
        ((n / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ i ∈ firstHalf n, x i j ^ 2) ^ 2 := by simp_rw [← sq]; ring
    rw [hmul]; calc ((n / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ i ∈ firstHalf n, x i j ^ 2) ^ 2
        ≤ ((n / 2 : ℕ) : ℝ)⁻¹ ^ 2 * (((n / 2 : ℕ) : ℝ) * ∑ i ∈ firstHalf n, x i j ^ 4) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j ^ 4 := by field_simp [hhalf_pos.ne']
/-- When `n` is even and `0 < n`, `tildeKappaJ x j ≤ n / 2`. -/
theorem tildeKappaJ_le_half (hn : Even n) (hn_pos : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) : tildeKappaJ x j ≤ (n : ℝ) / 2 := by
  have hm : 1 ≤ n / 2 := by obtain ⟨m, rfl⟩ := hn; omega
  have heven : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by obtain ⟨m, rfl⟩ := hn; simp [← two_mul]
  rw [tildeKappaJ_def, ← heven]; by_cases hden : sampleCovFirst x j j ^ 2 = 0
  · rw [hden, divOne_zero]; exact Nat.one_le_cast.mpr hm
  · rw [divOne_of_ne_zero hden, div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hden)),
      sampleCovFirst_apply]
    have hsum_sq : ∑ i ∈ firstHalf n, x i j ^ 4 ≤ (∑ i ∈ firstHalf n, x i j ^ 2) ^ 2 := by
      simpa only [← pow_mul] using Finset.sum_sq_le_sq_sum_of_nonneg (s := firstHalf n)
        (f := fun i ↦ x i j ^ 2) (fun _ _ ↦ sq_nonneg _)
    have hmul : ((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ firstHalf n, x i j * x i j) ^ 2 =
        ((n / 2 : ℕ) : ℝ)⁻¹ * (∑ i ∈ firstHalf n, x i j ^ 2) ^ 2 := by
      simp_rw [← sq]; field_simp [(Nat.cast_pos.mpr hm).ne']
    rw [hmul]; exact mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr (Nat.cast_nonneg _))
/-- `tildeKappaJ` at coordinate `j` is invariant under nonzero rescaling of coordinate `j`. -/
theorem tildeKappaJ_smul_diag {x y : Fin n → EuclideanSpace ℝ (Fin p)}
    {j : Fin p} {c : ℝ} (hc : c ≠ 0) (hxy : ∀ i, y i j = c * x i j) :
    tildeKappaJ y j = tildeKappaJ x j := by
  rw [tildeKappaJ_def, tildeKappaJ_def]
  have hnum : ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, y i j ^ 4 =
      c ^ 4 * (((n / 2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ firstHalf n, x i j ^ 4) := by
    simp_rw [hxy, mul_pow, ← Finset.mul_sum]; ring
  have hcov : sampleCovFirst y j j = c ^ 2 * sampleCovFirst x j j := by
    simp_rw [sampleCovFirst_apply, hxy]
    have hmul : ∀ i : Fin n, c * x i j * (c * x i j) = c ^ 2 * (x i j * x i j) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]; ring
  rw [hnum, show sampleCovFirst y j j ^ 2 = c ^ 4 * sampleCovFirst x j j ^ 2 by rw [hcov]; ring]
  by_cases hx : sampleCovFirst x j j ^ 2 = 0
  · rw [hx, mul_zero, divOne_zero, divOne_zero]
  · rw [divOne_of_ne_zero (mul_ne_zero (pow_ne_zero 4 hc) hx), divOne_of_ne_zero hx]
    field_simp [pow_ne_zero 4 hc]
@[fun_prop] theorem measurable_tildeKappaJ (j : Fin p) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ tildeKappaJ x j) := by
  simp_rw [tildeKappaJ_def]; fun_prop
/-- Average coordinatewise sample kurtosis `κ̃ = p⁻¹ ∑ j, κ̃_j`. -/
def tildeKappa (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (p : ℝ)⁻¹ * ∑ j : Fin p, tildeKappaJ x j
theorem tildeKappa_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    tildeKappa x = (p : ℝ)⁻¹ * ∑ j : Fin p, tildeKappaJ x j := by rfl
theorem tildeKappa_diagonal_mul (d : Fin p → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    tildeKappa (fun i ↦ WithLp.toLp 2 fun j ↦ d j * x i j) = tildeKappa x := by
  rw [tildeKappa_def, tildeKappa_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ tildeKappaJ_smul_diag (hd j) (fun _ ↦ rfl)
@[fun_prop] theorem measurable_tildeKappa : Measurable (tildeKappa (n := n) (p := p)) := by
  change Measurable fun x ↦ tildeKappa x; simp_rw [tildeKappa_def]; fun_prop
/-- Pairwise sample variance of squared norms over an index subset `s ⊆ Fin n`. -/
def pairSampleVar (s : Finset (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  divOne (∑ i ∈ s, ∑ i' ∈ s.filter (fun i' ↦ i < i'), (‖x i‖ ^ 2 - ‖x i'‖ ^ 2) ^ 2)
    (2 * ((Nat.choose s.card 2 : ℕ) : ℝ))
theorem pairSampleVar_def (s : Finset (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    pairSampleVar s x =
      divOne (∑ i ∈ s, ∑ i' ∈ s.filter (fun i' ↦ i < i'), (‖x i‖ ^ 2 - ‖x i'‖ ^ 2) ^ 2)
        (2 * ((Nat.choose s.card 2 : ℕ) : ℝ)) := by rfl
theorem pairSampleVar_nonneg (s : Finset (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    0 ≤ pairSampleVar s x := by
  rw [pairSampleVar_def]; exact divOne_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
@[fun_prop] theorem measurable_pairSampleVar (s : Finset (Fin n)) :
    Measurable (pairSampleVar (n := n) (p := p) s) := by
  change Measurable fun x ↦ pairSampleVar s x; simp_rw [pairSampleVar_def]; fun_prop
/-- Second-half sample variance `ς̌²` of squared Euclidean norms. -/
def checkVarSqNorm (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := pairSampleVar (secondHalf n) x
theorem checkVarSqNorm_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    checkVarSqNorm x = pairSampleVar (secondHalf n) x := by rfl
theorem checkVarSqNorm_nonneg (x : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ checkVarSqNorm x :=
  pairSampleVar_nonneg _ x
@[fun_prop] theorem measurable_checkVarSqNorm : Measurable (checkVarSqNorm (n := n) (p := p)) := by
  change Measurable fun x ↦ checkVarSqNorm x; simp_rw [checkVarSqNorm_def]; fun_prop
/-- Full-sample variance `ς̂²` of squared Euclidean norms. -/
def hatVarSqNorm (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := pairSampleVar Finset.univ x
theorem hatVarSqNorm_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatVarSqNorm x = pairSampleVar Finset.univ x := by rfl
theorem hatVarSqNorm_nonneg (x : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ hatVarSqNorm x :=
  pairSampleVar_nonneg _ x
@[fun_prop] theorem measurable_hatVarSqNorm : Measurable (hatVarSqNorm (n := n) (p := p)) := by
  change Measurable fun x ↦ hatVarSqNorm x; simp_rw [hatVarSqNorm_def]; fun_prop
/-- Second-half U-statistic `U = ς̌² - 2 (ν̌₂ - (n/2)⁻¹ ν̌₁²)`. -/
def uStatU (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := checkVarSqNorm x -
  2 * (nu (sampleCovSecond x) 2 - divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ))
theorem uStatU_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : uStatU x = checkVarSqNorm x -
    2 * (nu (sampleCovSecond x) 2 - divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ)) := by
  rfl
@[fun_prop] theorem measurable_uStatU : Measurable (uStatU (n := n) (p := p)) := by
  change Measurable fun x ↦ uStatU x; simp_rw [uStatU_def]; fun_prop
/-- Second-half denominator statistic `V = ν̌₁² + 2 (ν̌₂ - (n/2)⁻¹ ν̌₁²)`. -/
def vStatV (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := nu (sampleCovSecond x) 1 ^ 2 +
  2 * (nu (sampleCovSecond x) 2 - divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ))
theorem vStatV_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    vStatV x = nu (sampleCovSecond x) 1 ^ 2 +
      2 * (nu (sampleCovSecond x) 2 - divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ)) := by
  rfl
@[fun_prop] theorem measurable_vStatV : Measurable (vStatV (n := n) (p := p)) := by
  change Measurable fun x ↦ vStatV x; simp_rw [vStatV_def]; fun_prop
/-- Coordinate-free kurtosis estimator `κ̌` computed from the second half of the sample. -/
def checkKappa (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  divOne (3 * (checkVarSqNorm x + nu (sampleCovSecond x) 1 ^ 2)) (nu (sampleCovSecond x) 1 ^ 2 +
    2 * (nu (sampleCovSecond x) 2 - divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ)))
theorem checkKappa_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    checkKappa x = divOne (3 * (checkVarSqNorm x + nu (sampleCovSecond x) 1 ^ 2))
      (nu (sampleCovSecond x) 1 ^ 2 + 2 * (nu (sampleCovSecond x) 2 -
        divOne (nu (sampleCovSecond x) 1 ^ 2) ((n / 2 : ℕ) : ℝ))) := by rfl
theorem checkKappa_eq_divOne_vStatV (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    checkKappa x = divOne (3 * (checkVarSqNorm x + nu (sampleCovSecond x) 1 ^ 2)) (vStatV x) := by
  rfl
theorem checkKappa_div_three_sub_one {x : Fin n → EuclideanSpace ℝ (Fin p)} (hv : vStatV x ≠ 0) :
    checkKappa x / 3 - 1 = uStatU x / vStatV x := by
  rw [checkKappa_eq_divOne_vStatV, divOne_of_ne_zero hv, uStatU_def, vStatV_def]
  rw [vStatV_def] at hv; field_simp [hv]; ring
@[fun_prop] theorem measurable_checkKappa : Measurable (checkKappa (n := n) (p := p)) := by
  change Measurable fun x ↦ checkKappa x; simp_rw [checkKappa_eq_divOne_vStatV]; fun_prop
/-- Shifted and rescaled test statistic `T_n = √(pn/2) * ((κ̃ - κ̌) / 3 + 4 / n)`. -/
def testStatT (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  √(((p : ℝ) * n) / 2) * ((tildeKappa x - checkKappa x) / 3 + divOne 4 (n : ℝ))
theorem testStatT_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : testStatT x =
    √(((p : ℝ) * n) / 2) * ((tildeKappa x - checkKappa x) / 3 + divOne 4 (n : ℝ)) := by rfl
@[fun_prop] theorem measurable_testStatT : Measurable (testStatT (n := n) (p := p)) := by
  change Measurable fun x ↦ testStatT x; simp_rw [testStatT_def]; fun_prop
/-- Bias-correction factor `β̂` in the variance estimator `σ̂_{n,1}²`. -/
def hatBeta (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  1 - divOne (divOne (∑ i : Fin n, ‖x i‖ ^ 8) (n : ℝ)) (gaussianQuadMoment (sampleCovFull x) 4 -
    divOne 12 (n : ℝ) * (nu (sampleCovFull x) 1 ^ 4 + 2 * nu (sampleCovFull x) 1 ^ 2 *
      nu (sampleCovFull x) 2 - divOne (nu (sampleCovFull x) 1 ^ 4) (n : ℝ)))
theorem hatBeta_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatBeta x = 1 - divOne (divOne (∑ i : Fin n, ‖x i‖ ^ 8) (n : ℝ))
      (gaussianQuadMoment (sampleCovFull x) 4 - divOne 12 (n : ℝ) * (nu (sampleCovFull x) 1 ^ 4 +
        2 * nu (sampleCovFull x) 1 ^ 2 * nu (sampleCovFull x) 2 -
        divOne (nu (sampleCovFull x) 1 ^ 4) (n : ℝ))) := by rfl
@[fun_prop] theorem measurable_hatBeta : Measurable (hatBeta (n := n) (p := p)) := by
  change Measurable fun x ↦ hatBeta x; simp_rw [hatBeta_def]; fun_prop
/-- Auxiliary estimator `γ̂` entering the truncated variance correction `ĉ`. -/
def hatGamma (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := 1 +
  divOne (hatVarSqNorm x - 2 * (nu (sampleCovFull x) 2 - divOne (nu (sampleCovFull x) 1 ^ 2)
    (n : ℝ))) (gaussianQuadMoment (sampleCovFull x) 2 - divOne (2 * nu (sampleCovFull x) 1 ^ 2)
    (n : ℝ)) - divOne (divOne (∑ i : Fin n, ‖x i‖ ^ 6) (n : ℝ)) ((1 / 2 : ℝ) *
    gaussianQuadMoment (sampleCovFull x) 3 - divOne (3 * nu (sampleCovFull x) 1 ^ 3) (n : ℝ))
theorem hatGamma_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatGamma x = 1 + divOne (hatVarSqNorm x - 2 * (nu (sampleCovFull x) 2 -
        divOne (nu (sampleCovFull x) 1 ^ 2) (n : ℝ))) (gaussianQuadMoment (sampleCovFull x) 2 -
        divOne (2 * nu (sampleCovFull x) 1 ^ 2) (n : ℝ)) -
      divOne (divOne (∑ i : Fin n, ‖x i‖ ^ 6) (n : ℝ)) ((1 / 2 : ℝ) *
        gaussianQuadMoment (sampleCovFull x) 3 - divOne (3 * nu (sampleCovFull x) 1 ^ 3) (n : ℝ)) :=
  by rfl
@[fun_prop] theorem measurable_hatGamma : Measurable (hatGamma (n := n) (p := p)) := by
  change Measurable fun x ↦ hatGamma x; simp_rw [hatGamma_def]; fun_prop
/-- Truncated finite-sample correction `ĉ` in `σ̂_{n,1}²`. -/
def hatC (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  hatBeta x * matEntryL4Pow (corrMatrix (sampleCovFull x)) - 3 *
    truncAt (1 - hatBeta x + hatGamma x) (truncThresh p) *
    matEntryL2Sq (corrMatrix (sampleCovFull x))
theorem hatC_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : hatC x =
    hatBeta x * matEntryL4Pow (corrMatrix (sampleCovFull x)) - 3 *
      truncAt (1 - hatBeta x + hatGamma x) (truncThresh p) *
      matEntryL2Sq (corrMatrix (sampleCovFull x)) := by rfl
@[fun_prop] theorem measurable_hatC : Measurable (hatC (n := n) (p := p)) := by
  change Measurable fun x ↦ hatC x; simp_rw [hatC_def]; fun_prop
/-- Estimator `σ̂_{n,1}² = (8 / (3p)) * (‖R̂‖₄⁴ - ĉ)`. -/
def hatSigmaSq1 (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  divOne (8 * (matEntryL4Pow (corrMatrix (sampleCovFull x)) - hatC x)) (3 * p)
theorem hatSigmaSq1_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : hatSigmaSq1 x =
    divOne (8 * (matEntryL4Pow (corrMatrix (sampleCovFull x)) - hatC x)) (3 * p) := by rfl
@[fun_prop] theorem measurable_hatSigmaSq1 : Measurable (hatSigmaSq1 (n := n) (p := p)) := by
  change Measurable fun x ↦ hatSigmaSq1 x; simp_rw [hatSigmaSq1_def]; fun_prop
/-- Estimator `σ̂_{n,2}² = 8p (2ν̂₄ + (ν̂₂ - ν̂₁² / n)²) / (ν̂₁² + 2(ν̂₂ - ν̂₁² / n))²`. -/
def hatSigmaSq2 (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := divOne
  (8 * p * (2 * nu (sampleCovFull x) 4 + (nu (sampleCovFull x) 2 -
    divOne (nu (sampleCovFull x) 1 ^ 2) (n : ℝ)) ^ 2))
  ((nu (sampleCovFull x) 1 ^ 2 + 2 * (nu (sampleCovFull x) 2 -
    divOne (nu (sampleCovFull x) 1 ^ 2) (n : ℝ))) ^ 2)
theorem hatSigmaSq2_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : hatSigmaSq2 x = divOne
    (8 * p * (2 * nu (sampleCovFull x) 4 + (nu (sampleCovFull x) 2 -
      divOne (nu (sampleCovFull x) 1 ^ 2) (n : ℝ)) ^ 2))
    ((nu (sampleCovFull x) 1 ^ 2 + 2 * (nu (sampleCovFull x) 2 -
      divOne (nu (sampleCovFull x) 1 ^ 2) (n : ℝ))) ^ 2) := by rfl
theorem hatSigmaSq2_nonneg (x : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ hatSigmaSq2 x := by
  rw [hatSigmaSq2_def]; exact divOne_nonneg (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg zero_le_two (nu_nonneg (posSemidef_sampleCovFull x) 4)) (sq_nonneg _)))
    (sq_nonneg _)
@[fun_prop] theorem measurable_hatSigmaSq2 : Measurable (hatSigmaSq2 (n := n) (p := p)) := by
  change Measurable fun x ↦ hatSigmaSq2 x; simp_rw [hatSigmaSq2_def]; fun_prop
/-- Full variance estimator `σ̂_n² = σ̂_{n,1}² + σ̂_{n,2}²`. -/
def hatSigmaSq (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := hatSigmaSq1 x + hatSigmaSq2 x
theorem hatSigmaSq_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatSigmaSq x = hatSigmaSq1 x + hatSigmaSq2 x := by rfl
@[fun_prop] theorem measurable_hatSigmaSq : Measurable (hatSigmaSq (n := n) (p := p)) := by
  change Measurable fun x ↦ hatSigmaSq x; simp_rw [hatSigmaSq_def]; fun_prop
/-- Standard deviation estimator `σ̂_n = √(σ̂_n²)`. -/
def hatSigma (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ := √(hatSigmaSq x)
theorem hatSigma_def (x : Fin n → EuclideanSpace ℝ (Fin p)) : hatSigma x = √(hatSigmaSq x) := by rfl
theorem hatSigma_nonneg (x : Fin n → EuclideanSpace ℝ (Fin p)) : 0 ≤ hatSigma x :=
  Real.sqrt_nonneg _
@[fun_prop] theorem measurable_hatSigma : Measurable (hatSigma (n := n) (p := p)) := by
  change Measurable fun x ↦ hatSigma x; simp_rw [hatSigma_def]; fun_prop
/-- Rejection event `|T_n| > σ̂_n * Φ⁻¹(1 - α / 2)` at nominal level `α`. -/
def rejectionEvent (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  hatSigma x * (gaussianReal 0 1).quantile (1 - α / 2) < |testStatT x|
theorem rejectionEvent_def (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) : rejectionEvent α x =
    (hatSigma x * (gaussianReal 0 1).quantile (1 - α / 2) < |testStatT x|) := by rfl
@[simp, grind =] theorem rejectionEvent_iff (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rejectionEvent α x ↔ hatSigma x * (gaussianReal 0 1).quantile (1 - α / 2) < |testStatT x| := by
  rfl
/-- The rejection region `{x | rejectionEvent α x}` is Borel measurable. -/
theorem measurableSet_rejectionEvent (α : ℝ) :
    MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin p) | rejectionEvent α x} := by
  simp_rw [rejectionEvent_iff]
  exact measurableSet_lt (measurable_hatSigma.mul measurable_const)
    (continuous_abs.measurable.comp measurable_testStatT)

end SampleStatistics

section SigmaParams
variable {p : ℕ}

/-- First component `σ_{n,1}² = 8 * ‖R‖₄⁴ / (3p)` of the asymptotic null variance. -/
def sigmaSq1 (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := 8 * matEntryL4Pow (corrMatrix S) / (3 * p)
theorem sigmaSq1_def (S : Matrix (Fin p) (Fin p) ℝ) :
    sigmaSq1 S = 8 * matEntryL4Pow (corrMatrix S) / (3 * p) := by rfl
theorem sigmaSq1_nonneg (S : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ sigmaSq1 S := by
  rw [sigmaSq1_def]
  exact div_nonneg (mul_nonneg (by norm_num) (matEntryL4Pow_nonneg _)) (by positivity)

/-- Second component `σ_{n,2}² = 8p (2ν₄ + ν₂²) / (ν₁² + 2ν₂)²` of the asymptotic variance. -/
def sigmaSq2 (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  divOne (8 * p * (2 * nu S 4 + nu S 2 ^ 2)) ((nu S 1 ^ 2 + 2 * nu S 2) ^ 2)
theorem sigmaSq2_def (S : Matrix (Fin p) (Fin p) ℝ) : sigmaSq2 S =
    divOne (8 * p * (2 * nu S 4 + nu S 2 ^ 2)) ((nu S 1 ^ 2 + 2 * nu S 2) ^ 2) := by rfl
theorem sigmaSq2_nonneg {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) : 0 ≤ sigmaSq2 S := by
  rw [sigmaSq2_def]; exact divOne_nonneg (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg zero_le_two (nu_nonneg hS 4)) (sq_nonneg _))) (sq_nonneg _)
/-- Total asymptotic null variance `σ_n² = σ_{n,1}² + σ_{n,2}²`. -/
def sigmaSq (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := sigmaSq1 S + sigmaSq2 S
theorem sigmaSq_def (S : Matrix (Fin p) (Fin p) ℝ) : sigmaSq S = sigmaSq1 S + sigmaSq2 S := by rfl
theorem sigmaSq_nonneg {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) : 0 ≤ sigmaSq S :=
  add_nonneg (sigmaSq1_nonneg S) (sigmaSq2_nonneg hS)
/-- Asymptotic null standard deviation `σ_n = √(σ_n²)`. -/
def sigmaParam (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := √(sigmaSq S)
theorem sigmaParam_def (S : Matrix (Fin p) (Fin p) ℝ) : sigmaParam S = √(sigmaSq S) := by rfl
theorem sigmaParam_nonneg (S : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ sigmaParam S := Real.sqrt_nonneg _
theorem sigmaParam_sq {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    sigmaParam S ^ 2 = sigmaSq S := Real.sq_sqrt (sigmaSq_nonneg hS)

end SigmaParams

/-! ### 4. Elliptical Observation Model, Null Array, and Population Moments -/
section EllipticalNullModel

/-- Elliptical observation `x = ξ * S^{1/2} u` for scatter `S`, radial `ξ`, direction `u`. -/
def ellipticalObs {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : EuclideanSpace ℝ (Fin p) :=
  ξ • (Matrix.toEuclideanLin (CFC.sqrt S) (u : EuclideanSpace ℝ (Fin p)))
theorem ellipticalObs_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ellipticalObs S ξ u =
      ξ • (Matrix.toEuclideanLin (CFC.sqrt S) (u : EuclideanSpace ℝ (Fin p))) := by rfl
@[simp, grind =] theorem ellipticalObs_apply {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ellipticalObs S ξ u =
      ξ • (Matrix.toEuclideanLin (CFC.sqrt S) (u : EuclideanSpace ℝ (Fin p))) := by rfl
/-- Squared Euclidean norm of `ellipticalObs S ξ u` when `S` is positive semidefinite. -/
theorem norm_sq_ellipticalObs {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (ξ : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ‖ellipticalObs S ξ u‖ ^ 2 = ξ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin p)), S.toEuclideanLin u⟫_ℝ := by
  rw [ellipticalObs_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← real_inner_self_eq_norm_sq]
  congr 1; exact (by simp : ⟪(CFC.sqrt S).toEuclideanLin u, (CFC.sqrt S).toEuclideanLin u⟫_ℝ =
    ⟪(CFC.sqrt S).toEuclideanLin u, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
      ((CFC.sqrt S).toEuclideanLin u)⟫_ℝ).trans (by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self S hS.nonneg])
@[fun_prop] theorem continuous_ellipticalObs {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      ellipticalObs S q.1 q.2) := by
  simp_rw [ellipticalObs_def]; exact continuous_fst.smul ((Matrix.toEuclideanLin
    (CFC.sqrt S)).continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_snd))
@[fun_prop] theorem measurable_ellipticalObs {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      ellipticalObs S q.1 q.2) := (continuous_ellipticalObs S).measurable

/-- Triangular-array elliptical null model with proportional dimension growth, i.i.d. spherical
directions and nonnegative radial variables in `L¹⁶` with `E[ξ²] = p`, standardized variance
`τ ≥ 0`, and `o(p^{1/4})` eighth norm. -/
class IsEllipticalNullArray (n p : ℕ → ℕ) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (τ : ℝ) : Prop where
  /-- Each row measure `P k` is a probability measure. -/
  isProbabilityMeasure : ∀ k, IsProbabilityMeasure (P k)
  /-- Sample sizes `n k` are even. -/
  n_even : ∀ k, Even (n k)
  /-- Sample sizes `n k` are strictly positive. -/
  n_pos : ∀ k, 0 < n k
  /-- Sample sizes `n k` tend to infinity. -/
  n_tendsto : Tendsto n atTop atTop
  /-- Dimensions `p k` are strictly positive. -/
  p_pos : ∀ k, 0 < p k
  /-- Dimensions `p k` grow proportionally to `n k`. -/
  p_asymp_n : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
    ∀ᶠ k in atTop, c₁ * (n k : ℝ) ≤ (p k : ℝ) ∧ (p k : ℝ) ≤ c₂ * (n k : ℝ)
  /-- Each scatter matrix `S k` is positive semidefinite. -/
  sigma_posSemidef : ∀ k, (S k).PosSemidef
  /-- Each scatter matrix `S k` has strictly positive diagonal entries. -/
  sigma_diag_pos : ∀ k (j : Fin (p k)), 0 < S k j j
  /-- The pairs `(u k i, ξ k i)` are mutually independent across `i`. -/
  pair_iIndep : ∀ k, iIndepFun (fun i ω ↦ (u k i ω, ξ k i ω)) (P k)
  /-- The pairs `(u k i, ξ k i)` are identically distributed across `i`. -/
  pair_identDistrib : ∀ k (i : Fin (n k)), IdentDistrib (fun ω ↦ (u k i ω, ξ k i ω))
    (fun ω ↦ (u k ⟨0, n_pos k⟩ ω, ξ k ⟨0, n_pos k⟩ ω)) (P k) (P k)
  /-- `u k 0` is uniformly distributed on the unit sphere. -/
  u_hasLaw : ∀ k, HasLaw (u k ⟨0, n_pos k⟩)
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p k)))) (P k)
  /-- `u k 0` is independent of `ξ k 0`. -/
  u_indep_xi : ∀ k, IndepFun (u k ⟨0, n_pos k⟩) (ξ k ⟨0, n_pos k⟩) (P k)
  /-- Each radial variable `ξ k i` is nonnegative. -/
  xi_nonneg : ∀ k (i : Fin (n k)) (ω : Ω k), 0 ≤ ξ k i ω
  /-- `ξ k 0` has finite 16th moment. -/
  xi_memLp : ∀ k, MemLp (ξ k ⟨0, n_pos k⟩) 16 (P k)
  /-- Normalization `E[ξ k 0 ^ 2] = p k`. -/
  xi_sq_integral : ∀ k, ∫ ω, ξ k ⟨0, n_pos k⟩ ω ^ 2 ∂P k = p k
  /-- Limiting variance parameter `τ` is nonnegative. -/
  tau_nonneg : 0 ≤ τ
  /-- `Var((ξ k 0 ^ 2 - p k) / √(p k)) → τ` as `k → ∞`. -/
  xi_std_var_tendsto : Tendsto (fun k ↦
    Var[fun ω ↦ (ξ k ⟨0, n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ); P k]) atTop (nhds τ)
  /-- `‖(ξ k 0 ^ 2 - p k) / √(p k)‖_{L⁸} / (p k) ^ (1 / 4) → 0` as `k → ∞`. -/
  xi_std_eighth_tendsto : Tendsto (fun k ↦ (eLpNorm (fun ω ↦
    (ξ k ⟨0, n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) 8 (P k)).toReal /
    (p k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0)

/-- Restriction of an elliptical null array along a strictly increasing subsequence `φ : ℕ → ℕ`. -/
theorem IsEllipticalNullArray.subseq {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsEllipticalNullArray (n ∘ φ) (p ∘ φ) (fun k ↦ P (φ k)) (fun k ↦ S (φ k))
      (fun k ↦ u (φ k)) (fun k ↦ ξ (φ k)) τ where
  isProbabilityMeasure k := h.isProbabilityMeasure (φ k)
  n_even k := h.n_even (φ k); n_pos k := h.n_pos (φ k)
  n_tendsto := h.n_tendsto.comp hφ.tendsto_atTop; p_pos k := h.p_pos (φ k)
  p_asymp_n := let ⟨c₁, hc₁, c₂, hc₂, hf⟩ := h.p_asymp_n; ⟨c₁, hc₁, c₂, hc₂,
    hφ.tendsto_atTop.eventually hf⟩
  sigma_posSemidef k := h.sigma_posSemidef (φ k); sigma_diag_pos k j := h.sigma_diag_pos (φ k) j
  pair_iIndep k := h.pair_iIndep (φ k); pair_identDistrib k i := h.pair_identDistrib (φ k) i
  u_hasLaw k := h.u_hasLaw (φ k); u_indep_xi k := h.u_indep_xi (φ k)
  xi_nonneg k i ω := h.xi_nonneg (φ k) i ω; xi_memLp k := h.xi_memLp (φ k)
  xi_sq_integral k := h.xi_sq_integral (φ k); tau_nonneg := h.tau_nonneg
  xi_std_var_tendsto := h.xi_std_var_tendsto.comp hφ.tendsto_atTop
  xi_std_eighth_tendsto := h.xi_std_eighth_tendsto.comp hφ.tendsto_atTop

section ObsAndSampleArr
variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
  (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
  (ξ : ∀ k, Fin (n k) → Ω k → ℝ)
/-- The `i`-th elliptical observation vector `x_i(ω) = ξ_i(ω) S^{1/2} u_i(ω)` at row `k`. -/
def obsVec (k : ℕ) (i : Fin (n k)) (ω : Ω k) : EuclideanSpace ℝ (Fin (p k)) :=
  ellipticalObs (S k) (ξ k i ω) (u k i ω)
theorem obsVec_def (k : ℕ) (i : Fin (n k)) (ω : Ω k) :
    obsVec S u ξ k i ω = ellipticalObs (S k) (ξ k i ω) (u k i ω) := by rfl
@[simp, grind =] theorem obsVec_apply (k : ℕ) (i : Fin (n k)) (ω : Ω k) :
    obsVec S u ξ k i ω = ellipticalObs (S k) (ξ k i ω) (u k i ω) := by rfl
/-- The full sample tuple `ω ↦ (x_0(ω), ..., x_{n_k - 1}(ω))` at row `k`. -/
def sampleArr (k : ℕ) (ω : Ω k) : Fin (n k) → EuclideanSpace ℝ (Fin (p k)) :=
  fun i ↦ obsVec S u ξ k i ω
theorem sampleArr_def (k : ℕ) (ω : Ω k) :
    sampleArr S u ξ k ω = fun i ↦ obsVec S u ξ k i ω := by rfl
@[simp, grind =] theorem sampleArr_apply (k : ℕ) (ω : Ω k) (i : Fin (n k)) :
    sampleArr S u ξ k ω i = obsVec S u ξ k i ω := by rfl
end ObsAndSampleArr

section NullArrayProperties
variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- `obsVec S u ξ k i` is measurable when `u k i` and `ξ k i` are measurable. -/
theorem measurable_obsVec (k : ℕ) (i : Fin (n k)) (hu : Measurable (u k i))
    (hξ : Measurable (ξ k i)) : Measurable (obsVec S u ξ k i) :=
  (measurable_ellipticalObs (S k)).comp (hξ.prodMk hu)
theorem IsEllipticalNullArray.aemeasurable_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : AEMeasurable (obsVec S u ξ k i) (P k) :=
  ((measurable_ellipticalObs (S k)).comp measurable_swap).comp_aemeasurable
    (h.pair_identDistrib k i).aemeasurable_fst
theorem IsEllipticalNullArray.aemeasurable_sampleArr (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) : AEMeasurable (sampleArr S u ξ k) (P k) :=
  aemeasurable_pi_iff.mpr fun i ↦ h.aemeasurable_obsVec k i
/-- The observation vectors `obsVec S u ξ k i` are mutually independent across `i`. -/
theorem IsEllipticalNullArray.iIndepFun_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) : iIndepFun (obsVec S u ξ k) (P k) := (h.pair_iIndep k).comp (fun _ ↦ _)
  (fun _ ↦ (measurable_ellipticalObs (S k)).comp measurable_swap)
/-- Each `obsVec S u ξ k i` is identically distributed with `obsVec S u ξ k ⟨0, h.n_pos k⟩`. -/
theorem IsEllipticalNullArray.identDistrib_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    IdentDistrib (obsVec S u ξ k i) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (P k) (P k) :=
  (h.pair_identDistrib k i).comp ((measurable_ellipticalObs (S k)).comp measurable_swap)
theorem IsEllipticalNullArray.memLp_xi (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : MemLp (ξ k i) 16 (P k) :=
  ((h.pair_identDistrib k i).comp measurable_snd).symm.memLp_snd (h.xi_memLp k)
/-- Each observation vector `obsVec S u ξ k i` belongs to `L¹⁶(P k)`. -/
theorem IsEllipticalNullArray.memLp_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : MemLp (obsVec S u ξ k i) 16 (P k) := by
  have hprob := h.isProbabilityMeasure k; let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S k))
  refine ((h.memLp_xi k i).const_mul ‖T‖).mono' (h.aemeasurable_obsVec k i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hu : ‖(u k i ω : EuclideanSpace ℝ (Fin (p k)))‖ = 1 := by simp
  rw [obsVec_apply, ellipticalObs_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (h.xi_nonneg k i ω), mul_comm]
  exact mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans (by rw [hu, mul_one]))
    (h.xi_nonneg k i ω)
/-- The first-half and second-half observation subtuples are independent under `P k`. -/
theorem IsEllipticalNullArray.indepFun_firstHalf_secondHalf_obsVec
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    IndepFun (fun ω (i : firstHalf (n k)) ↦ obsVec S u ξ k i.1 ω)
      (fun ω (i : secondHalf (n k)) ↦ obsVec S u ξ k i.1 ω) (P k) :=
  (h.iIndepFun_obsVec k).indepFun_finset₀ (firstHalf (n k)) (secondHalf (n k))
    (disjoint_firstHalf_secondHalf (n k)) (fun i ↦ h.aemeasurable_obsVec k i)
end NullArrayProperties

/-- Moment ratio `r_m = E[ξ ^ (2m)] / E[‖z‖ ^ (2m)]` for `z ~ N(0, I_p)`. -/
def ellipticalRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ) (ξ : Ω → ℝ)
    (m : ℕ) : ℝ := (∫ ω, ξ ω ^ (2 * m) ∂P) /
  (∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin p)))
theorem ellipticalRatio_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ) (ξ : Ω → ℝ)
    (m : ℕ) : ellipticalRatio P p ξ m = (∫ ω, ξ ω ^ (2 * m) ∂P) / (∫ z : EuclideanSpace ℝ (Fin p),
      ‖z‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin p))) := by rfl
@[simp, grind =] theorem ellipticalRatio_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℕ) (ξ : Ω → ℝ) : ellipticalRatio P p ξ 0 = 1 := by
  simp [ellipticalRatio_def]
theorem ellipticalRatio_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ)
    (ξ : Ω → ℝ) (m : ℕ) : 0 ≤ ellipticalRatio P p ξ m := by
  rw [ellipticalRatio_def]; refine div_nonneg (integral_nonneg (E := ℝ) fun ω ↦ ?_)
    (integral_nonneg (E := ℝ) fun z ↦ pow_nonneg (norm_nonneg z) (2 * m))
  rw [mul_comm 2 m, pow_mul]; exact sq_nonneg (ξ ω ^ m)
/-- Population variance `ς² = Var(‖X‖²)` of the squared Euclidean norm. -/
def varsigmaSq {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : ℝ := Var[fun ω ↦ ‖X ω‖ ^ 2; P]
theorem varsigmaSq_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : varsigmaSq P X = Var[fun ω ↦ ‖X ω‖ ^ 2; P] := by rfl
theorem varsigmaSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : 0 ≤ varsigmaSq P X := variance_nonneg _ P
theorem varsigmaSq_congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {p : ℕ} {P : Measure Ω} {Q : Measure Ω'} {X : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hXY : IdentDistrib X Y P Q) :
    varsigmaSq P X = varsigmaSq Q Y := by
  rw [varsigmaSq_def, varsigmaSq_def]
  exact (hXY.comp ((continuous_norm.pow 2).measurable)).variance_eq
/-- Population kurtosis parameter `κ = 3(ς² + ν₁²) / (ν₁² + 2ν₂)`. -/
def popKurtosis {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (S : Matrix (Fin p) (Fin p) ℝ) (X : Ω → EuclideanSpace ℝ (Fin p)) : ℝ :=
  divOne (3 * (varsigmaSq P X + nu S 1 ^ 2)) (nu S 1 ^ 2 + 2 * nu S 2)
theorem popKurtosis_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (S : Matrix (Fin p) (Fin p) ℝ) (X : Ω → EuclideanSpace ℝ (Fin p)) : popKurtosis P S X =
    divOne (3 * (varsigmaSq P X + nu S 1 ^ 2)) (nu S 1 ^ 2 + 2 * nu S 2) := by rfl
theorem popKurtosis_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (X : Ω → EuclideanSpace ℝ (Fin p)) :
    0 ≤ popKurtosis P S X := by
  rw [popKurtosis_def]; exact divOne_nonneg
    (mul_nonneg (by norm_num) (add_nonneg (varsigmaSq_nonneg P X) (sq_nonneg _)))
    (add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (nu_nonneg hS 2)))
/-- When `ν₁² + 2ν₂ ≠ 0`, `κ / 3 - 1 = (ς² - 2ν₂) / (ν₁² + 2ν₂)`. -/
theorem popKurtosis_div_three_sub_one {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    {S : Matrix (Fin p) (Fin p) ℝ} (X : Ω → EuclideanSpace ℝ (Fin p))
    (hden : nu S 1 ^ 2 + 2 * nu S 2 ≠ 0) :
    popKurtosis P S X / 3 - 1 = (varsigmaSq P X - 2 * nu S 2) / (nu S 1 ^ 2 + 2 * nu S 2) := by
  rw [popKurtosis_def, divOne_of_ne_zero hden]; field_simp [hden]; ring
end EllipticalNullModel
end Papers.arxiv_2408_05514
