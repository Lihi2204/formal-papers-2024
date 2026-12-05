module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Design Matrix Classes, Gaussian Regression Law, STOLS, and Penalized Lasso Estimators

Foundational statistical models, design-matrix classes, and estimator APIs for sparse linear
regression under bounded minimum singular value and covariate shift.

## Main declarations

- **Design classes & Loewner bounds**: `Papers.«arxiv-2402.00382».designClass`,
  `Papers.«arxiv-2402.00382».mem_designClass_iff_norm_sq_le`,
  `Papers.«arxiv-2402.00382».posDef_gram_of_mem_designClass`,
  `Papers.«arxiv-2402.00382».isUnit_det_gram_of_mem_designClass`,
  `Papers.«arxiv-2402.00382».scaledIdentityDesign`,
  `Papers.«arxiv-2402.00382».scaledIdentityDesign_transpose_mul_self`,
  `Papers.«arxiv-2402.00382».one_div_smul_scaledIdentityDesign_gram`,
  `Papers.«arxiv-2402.00382».scaledIdentityDesign_mem_designClass`,
  `Papers.«arxiv-2402.00382».designClass_eq_empty_of_lt`,
  `Papers.«arxiv-2402.00382».designClass_nonempty_iff`,
  `Papers.«arxiv-2402.00382».posSemidef_inv_sub_inv`,
  `Papers.«arxiv-2402.00382».posSemidef_seq_sub_ols_cov`,
  `Papers.«arxiv-2402.00382».diagDesignClass`,
  `Papers.«arxiv-2402.00382».designClass_subset_diagDesignClass`,
  `Papers.«arxiv-2402.00382».covariate_shift_second_moment_le`.
- **Gaussian regression, OLS & STOLS**: `Papers.«arxiv-2402.00382».linearRegMeasure`,
  `Papers.«arxiv-2402.00382».isGaussian_linearRegMeasure`,
  `Papers.«arxiv-2402.00382».isProbabilityMeasure_linearRegMeasure`,
  `Papers.«arxiv-2402.00382».olsCLM`,
  `Papers.«arxiv-2402.00382».olsEstimate`, `Papers.«arxiv-2402.00382».ofLp_olsEstimate`,
  `Papers.«arxiv-2402.00382».continuous_olsEstimate`,
  `Papers.«arxiv-2402.00382».measurable_olsEstimate`,
  `Papers.«arxiv-2402.00382».olsEstimate_toEuclideanLin`,
  `Papers.«arxiv-2402.00382».map_olsEstimate_linearRegMeasure`,
  `Papers.«arxiv-2402.00382».map_olsEstimate_apply_linearRegMeasure`,
  `Papers.«arxiv-2402.00382».integrable_olsEstimate_sub_sq`,
  `Papers.«arxiv-2402.00382».stolsEstimate`,
  `Papers.«arxiv-2402.00382».stolsEstimate_apply`,
  `Papers.«arxiv-2402.00382».stolsEstimate_zero_left`,
  `Papers.«arxiv-2402.00382».continuous_stolsEstimate`,
  `Papers.«arxiv-2402.00382».measurable_stolsEstimate`,
  `Papers.«arxiv-2402.00382».eq_softThreshold_iff_forall_le`.
- **Penalized Lasso & oracle risk**: `Papers.«arxiv-2402.00382».lassoObj`,
  `Papers.«arxiv-2402.00382».continuous_lassoObj`,
  `Papers.«arxiv-2402.00382».lassoObj_eq_two_mul_lassoObjective`,
  `Papers.«arxiv-2402.00382».lassoObj_optimality_gap`,
  `Papers.«arxiv-2402.00382».existsUnique_lassoObj_minimizer`,
  `Papers.«arxiv-2402.00382».lassoEstimate`, `Papers.«arxiv-2402.00382».lassoObj_lassoEstimate_le`,
  `Papers.«arxiv-2402.00382».lassoEstimate_eq_iff`, `Papers.«arxiv-2402.00382».lassoEstimate_zero`,
  `Papers.«arxiv-2402.00382».norm_lassoEstimate_sub_le`,
  `Papers.«arxiv-2402.00382».continuousOn_lassoEstimate`,
  `Papers.«arxiv-2402.00382».measurable_lassoEstimate`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr_nonneg`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr_le`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr_le_ols`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr_eq_iInf_rat`,
  `Papers.«arxiv-2402.00382».measurable_oracleLassoSqErr`,
  `Papers.«arxiv-2402.00382».integrable_oracleLassoSqErr`.

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Section 1, Eq. (1): `linearRegMeasure`, `isProbabilityMeasure_linearRegMeasure`.
- Section 1, Eq. (3): `designClass`, `mem_designClass_iff_norm_sq_le`,
  `posDef_gram_of_mem_designClass`, `scaledIdentityDesign`, `designClass_nonempty_iff`,
  `designClass_eq_empty_of_lt`, `diagDesignClass`, `designClass_subset_diagDesignClass`.
- Section 1.1, Eq. (5): `covariate_shift_second_moment_le`.
- Section 1.3, Eq. (6): `olsCLM`, `olsEstimate`, `map_olsEstimate_linearRegMeasure`,
  `map_olsEstimate_apply_linearRegMeasure`, `stolsEstimate`, `eq_softThreshold_iff_forall_le`.
- Section 1.4, Eq. (8): `lassoObj`, `lassoObj_optimality_gap`, `lassoEstimate`,
  `lassoEstimate_eq_iff`, `lassoEstimate_zero`, `continuousOn_lassoEstimate`, `oracleLassoSqErr`,
  `oracleLassoSqErr_le_ols`, `measurable_oracleLassoSqErr`, `integrable_oracleLassoSqErr`.
- Section 3.1, Eq. (10): `posSemidef_inv_sub_inv`, `posSemidef_seq_sub_ols_cov`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2402_00382

private lemma ofLp_toEuclideanLin {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : (X.toEuclideanLin v).ofLp = X *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) X v

/-! ### 1. Design Matrix Classes, Loewner Inverse Monotonicity, and Covariate Shift -/

section DesignClasses

/-- The design matrix class $\mathcal{X}_{n, d}(B) = \{X \in \mathbb{R}^{n \times d} :
\frac{1}{n} X^{\mathsf{T}} X - \frac{1}{B} I_d \succeq 0\}$. -/
def designClass (n d : ℕ) (B : ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | ((1 / (n : ℝ)) • (Xᵀ * X) - (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef}

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».designClass`. -/
lemma designClass_def (n d : ℕ) (B : ℝ) :
    designClass n d B =
      {X | ((1 / (n : ℝ)) • (Xᵀ * X) - (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef} := by
  rfl

/-- Membership characterization for `Papers.«arxiv-2402.00382».designClass`. -/
@[simp, grind =]
lemma mem_designClass_iff {n d : ℕ} {B : ℝ} {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ designClass n d B ↔
      ((1 / (n : ℝ)) • (Xᵀ * X) - (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by rfl

private lemma isHermitian_empGram_sub {n d : ℕ} (B : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    ((1 / (n : ℝ)) • (Xᵀ * X) - (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, star_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma norm_toEuclideanLin_sq_eq_dotProduct_gram {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖X.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← gramMatrix_def, dotProduct_gramMatrix_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun (ofLp_toEuclideanLin X v) i)

private lemma norm_sq_eq_dotProduct_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v i)

/-- Quadratic-form characterization of `designClass`: $X \in \mathcal{X}_{n, d}(B)$ iff
$\frac{1}{B} \|v\|_2^2 \le \frac{1}{n} \|X v\|_2^2$ for every $v \in \mathbb{R}^d$. -/
theorem mem_designClass_iff_norm_sq_le {n d : ℕ} {B : ℝ} {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ designClass n d B ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        (1 / B) * ‖v‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖X.toEuclideanLin v‖ ^ 2 := by
  rw [mem_designClass_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hdot⟩ v ↦ ?_, fun h ↦ ⟨isHermitian_empGram_sub B X, fun x ↦ ?_⟩⟩
  · have hv := hdot v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
    rwa [← norm_sq_eq_dotProduct_self, ← norm_toEuclideanLin_sq_eq_dotProduct_gram] at hv
  · have hv := h (WithLp.toLp 2 x)
    rw [norm_sq_eq_dotProduct_self, norm_toEuclideanLin_sq_eq_dotProduct_gram] at hv
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hv

private lemma posDef_of_posDef_of_sub_posSemidef {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) (hAC : (A - C).PosSemidef) : A.PosDef := by
  have hHerm : A.IsHermitian := by
    rw [(add_sub_cancel C A).symm]; exact hC.isHermitian.add hAC.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hC_pos := hC.dotProduct_mulVec_pos hx
  have hAC_nn := hAC.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hAC_nn; linarith

/-- For $1 \le n$ and $0 < B$, every $X \in \mathcal{X}_{n, d}(B)$ has positive definite Gram
matrix $X^{\mathsf{T}} X$. -/
theorem posDef_gram_of_mem_designClass {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B) : (Xᵀ * X).PosDef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrix_posSemidef X).isHermitian fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv_pos := sq_pos_of_pos (norm_pos_iff.mpr (show v ≠ 0 from fun h0 ↦
    hx (congrArg WithLp.ofLp h0)))
  have hpos_rhs := (mul_pos (one_div_pos.mpr hB) hv_pos).trans_le
    (mem_designClass_iff_norm_sq_le.mp hX v)
  have hnorm_pos : 0 < ‖X.toEuclideanLin v‖ ^ 2 := by
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hn_pos.le) (not_lt.mp hle)]
  simpa only [star_trivial, norm_toEuclideanLin_sq_eq_dotProduct_gram] using hnorm_pos

/-- For $1 \le n$ and $0 < B$, every $X \in \mathcal{X}_{n, d}(B)$ has invertible Gram
determinant. -/
theorem isUnit_det_gram_of_mem_designClass {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B) : IsUnit (Xᵀ * X).det :=
  (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp (posDef_gram_of_mem_designClass hn hB hX).isUnit

/-- Canonical rectangular scaled-identity design matrix $X_{i, j} = \sqrt{n / B} \, \delta_{i, j}$.
-/
noncomputable def scaledIdentityDesign (n d : ℕ) (B : ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then Real.sqrt ((n : ℝ) / B) else 0

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».scaledIdentityDesign`. -/
lemma scaledIdentityDesign_def (n d : ℕ) (B : ℝ) :
    scaledIdentityDesign n d B =
      Matrix.of fun i j ↦ if i.1 = j.1 then Real.sqrt ((n : ℝ) / B) else 0 := by rfl

/-- Entrywise evaluation of `Papers.«arxiv-2402.00382».scaledIdentityDesign`. -/
@[simp, grind =]
lemma scaledIdentityDesign_apply (n d : ℕ) (B : ℝ) (i : Fin n) (j : Fin d) :
    scaledIdentityDesign n d B i j = if i.1 = j.1 then Real.sqrt ((n : ℝ) / B) else 0 := by rfl

/-- For $d \le n$ and $0 < B$, the Gram matrix of `scaledIdentityDesign n d B` equals
$(n / B) I_d$. -/
theorem scaledIdentityDesign_transpose_mul_self {n d : ℕ} {B : ℝ} (hdn : d ≤ n) (hB : 0 < B) :
    (scaledIdentityDesign n d B)ᵀ * scaledIdentityDesign n d B =
      ((n : ℝ) / B) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext j k; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, mul_one]
    let i₀ : Fin n := ⟨j.1, j.2.trans_le hdn⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [Matrix.transpose_apply, scaledIdentityDesign_apply, i₀, ↓reduceIte]
      rw [← sq, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hB.le)]
    · intro i _ hi
      simp [scaledIdentityDesign_apply, show i.1 ≠ j.1 from fun hval ↦ hi (Fin.ext hval)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
  · simp only [hjk, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, scaledIdentityDesign_apply]
    split_ifs with hij hik
    · exact False.elim (hjk (Fin.ext (hij.symm.trans hik)))
    all_goals simp

/-- For $d \le n$ and $0 < B$, the normalized empirical Gram matrix of `scaledIdentityDesign n d B`
equals $(1 / B) I_d$. -/
theorem one_div_smul_scaledIdentityDesign_gram {n d : ℕ} {B : ℝ} (hdn : d ≤ n) (hB : 0 < B) :
    (1 / (n : ℝ)) • ((scaledIdentityDesign n d B)ᵀ * scaledIdentityDesign n d B) =
      (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdn; subst hd0; ext i; exact i.elim0
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [scaledIdentityDesign_transpose_mul_self hdn hB, smul_smul]; congr 1; field_simp [hn_ne]

/-- For $d \le n$ and $0 < B$, `scaledIdentityDesign n d B` belongs to `designClass n d B`. -/
theorem scaledIdentityDesign_mem_designClass {n d : ℕ} {B : ℝ} (hdn : d ≤ n) (hB : 0 < B) :
    scaledIdentityDesign n d B ∈ designClass n d B := by
  rw [mem_designClass_iff, one_div_smul_scaledIdentityDesign_gram hdn hB, sub_self]
  exact Matrix.PosSemidef.zero

/-- In the high-dimensional regime $n < d$ ($1 \le n$, $0 < B$),
$\mathcal{X}_{n, d}(B) = \emptyset$. -/
theorem designClass_eq_empty_of_lt {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B) (hnd : n < d) :
    designClass n d B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro X hX
  have hinj_mv := (posDef_gramMatrix_iff_injective X).mp (posDef_gram_of_mem_designClass hn hB hX)
  have hinj : Function.Injective X.toEuclideanLin := fun u v huv ↦ by
    apply WithLp.ofLp_injective; apply hinj_mv
    rw [← ofLp_toEuclideanLin X u, ← ofLp_toEuclideanLin X v, huv]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_euclideanSpace_fin] at hle; omega

/-- Nonemptiness characterization: for $1 \le n$ and $0 < B$, $\mathcal{X}_{n, d}(B)$ is nonempty
if and only if $d \le n$. -/
theorem designClass_nonempty_iff {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B) :
    (designClass n d B).Nonempty ↔ d ≤ n := by
  refine ⟨fun hne ↦ ?_, fun hdn ↦ ⟨_, scaledIdentityDesign_mem_designClass hdn hB⟩⟩
  by_contra hlt
  exact Set.not_nonempty_empty (designClass_eq_empty_of_lt hn hB (Nat.lt_of_not_ge hlt) ▸ hne)

/-- Loewner matrix inversion antitonicity on real symmetric matrices: if $C \succ 0$ and
$A - C \succeq 0$, then $C^{-1} - A^{-1} \succeq 0$. -/
theorem posSemidef_inv_sub_inv {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) (hAC : (A - C).PosSemidef) : (C⁻¹ - A⁻¹).PosSemidef := by
  have hA : A.PosDef := posDef_of_posDef_of_sub_posSemidef hC hAC
  have hA_u : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hC_u : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hA_conj : (A⁻¹)ᴴ = A⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    exact congrArg Inv.inv (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq)
  have hC_conj : (C⁻¹)ᴴ = C⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    exact congrArg Inv.inv (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.1.eq)
  have hsum := (hAC.mul_mul_conjTranspose_same A⁻¹).add
    (hC.posSemidef.mul_mul_conjTranspose_same (C⁻¹ - A⁻¹))
  have hid : A⁻¹ * (A - C) * (A⁻¹)ᴴ + (C⁻¹ - A⁻¹) * C * (C⁻¹ - A⁻¹)ᴴ = C⁻¹ - A⁻¹ := by
    rw [Matrix.conjTranspose_sub, hA_conj, hC_conj, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.nonsing_inv_mul _ hA_u, Matrix.one_mul, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hC_u,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_assoc (A⁻¹) C (C⁻¹), Matrix.mul_nonsing_inv _ hC_u, Matrix.mul_one]; abel
  rwa [hid] at hsum

private lemma inv_smul_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hcA : ¬ IsUnit (c • A).det := fun hdet ↦ hA <| by
      rw [show A = c⁻¹ • (c • A) by rw [smul_smul, inv_mul_cancel₀ hc, one_smul], Matrix.det_smul]
      exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))).mul hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

private lemma posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hHerm : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hv_pos : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))
  rw [norm_sq_eq_dotProduct_self] at hv_pos
  simpa only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    using mul_pos hc hv_pos

private lemma posSemidef_smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  have hHerm : (c • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    mul_nonneg hc (hM.dotProduct_mulVec_nonneg x)

private lemma posSemidef_smul_one_sub_inv_empGram {n d : ℕ} {B : ℝ} (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B) :
    (B • (1 : Matrix (Fin d) (Fin d) ℝ) - (((1 / (n : ℝ)) • (Xᵀ * X))⁻¹)).PosSemidef := by
  have hinv := posSemidef_inv_sub_inv (posDef_smul_one (one_div_pos.mpr hB))
    (mem_designClass_iff.mp hX)
  rwa [inv_smul_matrix (one_div_ne_zero hB.ne'), one_div, inv_inv, inv_one] at hinv

/-- For $1 \le n$, $0 < B$, $\sigma \in \mathbb{R}$, and $X \in \mathcal{X}_{n, d}(B)$,
$W = \frac{\sigma^2 B}{n} I_d - \sigma^2 (X^{\mathsf{T}} X)^{-1}$ is positive semidefinite. -/
theorem posSemidef_seq_sub_ols_cov {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B) (σ : ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B) :
    ((σ ^ 2 * B / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase := posSemidef_smul_one_sub_inv_empGram hB hX
  rw [inv_smul_matrix (one_div_ne_zero hn_pos.ne'), one_div, inv_inv] at hbase
  have hscaled := posSemidef_smul hbase (div_nonneg (sq_nonneg σ) hn_pos.le)
  have hEq : (σ ^ 2 / (n : ℝ)) • (B • (1 : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • (Xᵀ * X)⁻¹) =
      (σ ^ 2 * B / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) - σ ^ 2 • (Xᵀ * X)⁻¹ := by
    rw [smul_sub, smul_smul, smul_smul]; congr 2; · ring
    exact div_mul_cancel₀ (σ ^ 2) hn_pos.ne'
  rwa [hEq] at hscaled

/-- Diagonal inverse-Gram design class $\mathcal{X}^{\mathsf{diag}}_{n, d}(B) =
\{X \in \mathbb{R}^{n \times d} : X^{\mathsf{T}} X \succ 0 \text{ and }
((\frac{1}{n} X^{\mathsf{T}} X)^{-1})_{i, i} \le B \text{ for all } i\}$. -/
def diagDesignClass (n d : ℕ) (B : ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | (Xᵀ * X).PosDef ∧ ∀ i : Fin d, (((1 / (n : ℝ)) • (Xᵀ * X))⁻¹ i i) ≤ B}

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».diagDesignClass`. -/
lemma diagDesignClass_def (n d : ℕ) (B : ℝ) :
    diagDesignClass n d B =
      {X | (Xᵀ * X).PosDef ∧ ∀ i : Fin d, (((1 / (n : ℝ)) • (Xᵀ * X))⁻¹ i i) ≤ B} := by rfl

/-- Membership characterization for `Papers.«arxiv-2402.00382».diagDesignClass`. -/
@[simp, grind =]
lemma mem_diagDesignClass_iff {n d : ℕ} {B : ℝ} {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ diagDesignClass n d B ↔
      (Xᵀ * X).PosDef ∧ ∀ i : Fin d, (((1 / (n : ℝ)) • (Xᵀ * X))⁻¹ i i) ≤ B := by rfl

/-- Inclusion $\mathcal{X}_{n, d}(B) \subseteq \mathcal{X}^{\mathsf{diag}}_{n, d}(B)$ for
$1 \le n$ and $0 < B$. -/
theorem designClass_subset_diagDesignClass {n d : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 0 < B) :
    designClass n d B ⊆ diagDesignClass n d B := fun X hX ↦
  mem_diagDesignClass_iff.mpr ⟨posDef_gram_of_mem_designClass hn hB hX, fun i ↦ by
    have hdiag := (posSemidef_smul_one_sub_inv_empGram hB hX).diag_nonneg (i := i)
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, sub_nonneg] using hdiag⟩

/-- Covariate-shift second-moment lower bound: under $\sigma$-finite measures $P, Q$ with $Q \ll P$,
isotropic second moment under $Q$, $P$-integrable $\|x\|_2^2$, $0 < B$, and
$\frac{\mathrm{d}Q}{\mathrm{d}P} \le B$ $P$-a.e., one has
$\frac{1}{B} \|v\|_2^2 \le \int \langle v, x \rangle^2 \, \mathrm{d}P$ for every $v$. -/
theorem covariate_shift_second_moment_le {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite P] [SigmaFinite Q]
    (hQP : Q ≪ P) (hQ_iso : ∀ v : EuclideanSpace ℝ (Fin d), ∫ x, ⟪v, x⟫ ^ 2 ∂Q = ‖v‖ ^ 2)
    (hP_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) P)
    {B : ℝ} (hB : 0 < B) (hrn : Q.rnDeriv P ≤ᵐ[P] fun _ ↦ ENNReal.ofReal B)
    (v : EuclideanSpace ℝ (Fin d)) : (1 / B) * ‖v‖ ^ 2 ≤ ∫ x, ⟪v, x⟫ ^ 2 ∂P := by
  have hPv : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫ ^ 2) P := by
    refine (hP_int.const_mul (‖v‖ ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪v, x⟫, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  have hae : (fun x ↦ (Q.rnDeriv P x).toReal * ⟪v, x⟫ ^ 2) ≤ᵐ[P] fun x ↦ B * ⟪v, x⟫ ^ 2 := by
    filter_upwards [hrn] with x hx
    exact mul_le_mul_of_nonneg_right
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hB.le))
      (sq_nonneg _)
  have hint : Integrable (fun x ↦ (Q.rnDeriv P x).toReal * ⟪v, x⟫ ^ 2) P := by
    refine (hPv.const_mul B).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hae] with x hx
    rwa [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  have hle : ‖v‖ ^ 2 ≤ B * ∫ x, ⟪v, x⟫ ^ 2 ∂P :=
    (hQ_iso v).symm.trans (MeasureTheory.integral_toReal_rnDeriv_mul hQP).symm |>.trans_le
      ((integral_mono_ae hint (hPv.const_mul B) hae).trans_eq (integral_const_mul B _))
  rwa [one_div_mul_eq_div, div_le_iff₀' hB]

end DesignClasses

/-! ### 2. Linear Regression Gaussian Law, OLS, and STOLS -/

section RegressionOLSAndSTOLS

/-- Fixed-design Gaussian linear regression observation law
$\mathsf{N}(X \theta^\star, \sigma^2 I_n)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearRegMeasure {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (X.toEuclideanLin θstar) (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».linearRegMeasure`. -/
lemma linearRegMeasure_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    linearRegMeasure X θstar σ =
      multivariateGaussian (X.toEuclideanLin θstar) (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

/-- `linearRegMeasure X θstar σ` is a Gaussian measure. -/
instance isGaussian_linearRegMeasure {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : IsGaussian (linearRegMeasure X θstar σ) := by
  rw [linearRegMeasure_def]; infer_instance

/-- `linearRegMeasure X θstar σ` is a probability measure. -/
instance isProbabilityMeasure_linearRegMeasure {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (linearRegMeasure X θstar σ) := inferInstance

/-- Continuous linear map $y \mapsto (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} y$ on Euclidean
space. -/
noncomputable def olsCLM {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((Xᵀ * X)⁻¹ * Xᵀ).toEuclideanLin).toContinuousLinearMap

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».olsCLM`. -/
lemma olsCLM_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    olsCLM X = (((Xᵀ * X)⁻¹ * Xᵀ).toEuclideanLin).toContinuousLinearMap := by rfl

/-- Euclidean ordinary least-squares estimator $\hat{\theta}^{\mathsf{OLS}}(X, y) =
(X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} y$. -/
noncomputable def olsEstimate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) := olsCLM X y

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».olsEstimate`. -/
lemma olsEstimate_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : olsEstimate X y = olsCLM X y := by rfl

/-- Applying `olsCLM X` evaluates to `olsEstimate X`. -/
@[simp, grind =]
lemma olsCLM_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    olsCLM X y = olsEstimate X y := by rfl

/-- Coordinate representation of `olsEstimate` agrees with `multipleOlsEstimate`. -/
@[simp, grind =]
theorem ofLp_olsEstimate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : (olsEstimate X y).ofLp = multipleOlsEstimate X y.ofLp := by
  rw [olsEstimate_def, olsCLM_def, LinearMap.coe_toContinuousLinearMap',
    ofLp_toEuclideanLin ((Xᵀ * X)⁻¹ * Xᵀ) y, ← Matrix.mulVec_mulVec, multipleOlsEstimate_def,
    gramMatrix_def]

/-- Continuity of `olsEstimate X` in `y`. -/
@[continuity, fun_prop]
theorem continuous_olsEstimate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (olsEstimate X) := by
  rw [show olsEstimate X = _ from funext (olsEstimate_def X)]; exact (olsCLM X).continuous

/-- Measurability of `olsEstimate X` in `y`. -/
@[fun_prop]
theorem measurable_olsEstimate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (olsEstimate X) := (continuous_olsEstimate X).measurable

/-- Exact noiseless parameter recovery: when $X^{\mathsf{T}} X \succ 0$,
$\hat{\theta}^{\mathsf{OLS}}(X, X \theta) = \theta$. -/
theorem olsEstimate_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θ : EuclideanSpace ℝ (Fin d)) :
    olsEstimate X (X.toEuclideanLin θ) = θ := by
  apply WithLp.ofLp_injective
  have hunit : IsUnit (gramMatrix X).det := by
    rw [gramMatrix_def]; exact (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hX.isUnit
  rw [ofLp_olsEstimate, ofLp_toEuclideanLin, multipleOlsEstimate_mulVec hunit]

/-- Exact Gaussian pushforward law of `olsEstimate`: when $X^{\mathsf{T}} X \succ 0$,
`(linearRegMeasure X θstar σ).map (olsEstimate X)` equals
$\mathsf{N}(\theta^\star, \sigma^2 (X^{\mathsf{T}} X)^{-1})$. -/
theorem map_olsEstimate_linearRegMeasure {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (linearRegMeasure X θstar σ).map (olsEstimate X) =
      multivariateGaussian θstar (σ ^ 2 • (Xᵀ * X)⁻¹) := by
  let L : Matrix (Fin d) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    posSemidef_smul Matrix.PosSemidef.one (sq_nonneg σ)
  have hfun : olsEstimate X = fun y ↦ L.toEuclideanLin y + 0 := by
    funext y; simp [olsEstimate_def, olsCLM_def, L]
  have hmean : L.toEuclideanLin (X.toEuclideanLin θstar) + 0 = θstar := by
    simpa [olsEstimate_def, olsCLM_def, L] using olsEstimate_toEuclideanLin hX θstar
  have hunit : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hX.isUnit
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcov : L * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Lᵀ = σ ^ 2 • (Xᵀ * X)⁻¹ := by
    simp only [L, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinv_symm]; congr 1
    rw [Matrix.mul_assoc ((Xᵀ * X)⁻¹) Xᵀ (X * (Xᵀ * X)⁻¹), ← Matrix.mul_assoc Xᵀ X,
      ← Matrix.mul_assoc ((Xᵀ * X)⁻¹) (Xᵀ * X), Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [linearRegMeasure_def, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian _ hS L 0, hmean, hcov]

/-- Coordinate marginal Gaussian law of `olsEstimate` when $X^{\mathsf{T}} X \succ 0$. -/
theorem map_olsEstimate_apply_linearRegMeasure {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin d) :
    (linearRegMeasure X θstar σ).map (fun y ↦ (olsEstimate X y) i) =
      gaussianReal (θstar i)
        ⟨σ ^ 2 * (Xᵀ * X)⁻¹ i i,
          mul_nonneg (sq_nonneg σ) (Matrix.posDef_inv_iff.mpr hX).posSemidef.diag_nonneg⟩ := by
  have hS := posSemidef_smul (Matrix.posDef_inv_iff.mpr hX).posSemidef (sq_nonneg σ)
  rw [show (fun y ↦ (olsEstimate X y) i) = (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) ∘ olsEstimate X
      from rfl, ← Measure.map_map (by fun_prop) (measurable_olsEstimate X),
    map_olsEstimate_linearRegMeasure hX θstar σ,
    (measurePreserving_eval_multivariateGaussian hS (i := i)).map_eq]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal (σ ^ 2 * (Xᵀ * X)⁻¹ i i)
    (mul_nonneg (sq_nonneg σ) (Matrix.posDef_inv_iff.mpr hX).posSemidef.diag_nonneg))

/-- Squared Euclidean error $\|\hat{\theta}^{\mathsf{OLS}}(X, y) - \theta^\star\|_2^2$ is
integrable under `linearRegMeasure X θstar σ`. -/
theorem integrable_olsEstimate_sub_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun y ↦ ‖olsEstimate X y - θstar‖ ^ 2) (linearRegMeasure X θstar σ) := by
  rw [show olsEstimate X = _ from funext (olsEstimate_def X)]
  exact (((olsCLM X).comp_memLp' IsGaussian.memLp_two_id).sub
    (memLp_const θstar)).integrable_norm_pow'

/-- Soft-thresholded ordinary least-squares (STOLS) estimator
$\hat{\theta}^{\mathsf{STOLS}}_\eta(X, y) = S_\eta(\hat{\theta}^{\mathsf{OLS}}(X, y))$. -/
noncomputable def stolsEstimate {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.softThreshold η (olsEstimate X y)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».stolsEstimate`. -/
lemma stolsEstimate_def {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    stolsEstimate η X y = EuclideanSpace.softThreshold η (olsEstimate X y) := by rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2402.00382».stolsEstimate`. -/
@[simp, grind =]
theorem stolsEstimate_apply {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    (stolsEstimate η X y) i = Real.softThreshold η ((olsEstimate X y) i) := by
  rw [stolsEstimate_def, EuclideanSpace.softThreshold_apply]

/-- At threshold $\eta = 0$, `stolsEstimate` reduces to `olsEstimate`. -/
@[simp, grind =]
theorem stolsEstimate_zero_left {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : stolsEstimate 0 X y = olsEstimate X y := by
  rw [stolsEstimate_def, EuclideanSpace.softThreshold_zero_left]

/-- Continuity of `stolsEstimate η X` in `y`. -/
@[continuity, fun_prop]
theorem continuous_stolsEstimate {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (stolsEstimate η X) := by
  rw [show stolsEstimate η X = _ from funext (stolsEstimate_def η X)]
  exact (EuclideanSpace.continuous_softThreshold η).comp (continuous_olsEstimate X)

/-- Measurability of `stolsEstimate η X` in `y`. -/
@[fun_prop]
theorem measurable_stolsEstimate {n d : ℕ} (η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (stolsEstimate η X) := (continuous_stolsEstimate η X).measurable

/-- Proximal variational characterization of Euclidean soft thresholding for $0 \le \eta$. -/
theorem eq_softThreshold_iff_forall_le {d : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (u v : EuclideanSpace ℝ (Fin d)) :
    u = EuclideanSpace.softThreshold η v ↔ ∀ w : EuclideanSpace ℝ (Fin d),
      ‖u - v‖ ^ 2 + 2 * η * (∑ i : Fin d, |u i|) ≤ ‖w - v‖ ^ 2 + 2 * η * (∑ i : Fin d, |w i|) := by
  rw [← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hη v u]
  refine forall_congr' fun w ↦ ?_
  rw [norm_sub_rev v u, norm_sub_rev v w]; constructor <;> intro h <;> linarith

end RegressionOLSAndSTOLS

/-! ### 3. Penalized Lasso Estimator, Uniqueness, Joint Continuity, and Oracle Risk -/

section PenalizedLassoAndOracleRisk

/-- Normalized $\ell_1$-penalized Lasso objective
$\frac{1}{n} \|X \vartheta - y\|_2^2 + 2 \lambda \sum_{i=1}^d |\vartheta_i|$. -/
noncomputable def lassoObj {d : ℕ} (n : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ϑ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ‖X.toEuclideanLin ϑ - y‖ ^ 2 + 2 * lam * ∑ i : Fin d, |ϑ i|

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoObj`. -/
lemma lassoObj_def {d : ℕ} (n : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ϑ : EuclideanSpace ℝ (Fin d)) :
    lassoObj n lam X y ϑ =
      (1 / (n : ℝ)) * ‖X.toEuclideanLin ϑ - y‖ ^ 2 + 2 * lam * ∑ i : Fin d, |ϑ i| := by rfl

private lemma lassoObj_zero_right {d : ℕ} (n : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : lassoObj n lam X y 0 = (1 / (n : ℝ)) * ‖y‖ ^ 2 := by
  simp [lassoObj_def]

private lemma lassoObj_zero_lam {d : ℕ} (n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (ϑ : EuclideanSpace ℝ (Fin d)) :
    lassoObj n 0 X y ϑ = (1 / (n : ℝ)) * ‖X.toEuclideanLin ϑ - y‖ ^ 2 := by simp [lassoObj_def]

/-- Continuity of `lassoObj n lam X y` in $\vartheta$. -/
@[continuity, fun_prop]
theorem continuous_lassoObj {d : ℕ} (n : ℕ) (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Continuous (lassoObj n lam X y) := by
  rw [show lassoObj n lam X y = _ from funext (lassoObj_def n lam X y)]
  have hlin := X.toEuclideanLin.toContinuousLinearMap.continuous
  have hl1 : Continuous (fun ϑ : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |ϑ i|) := by fun_prop
  exact (((hlin.sub continuous_const).norm.pow 2).const_mul (1 / (n : ℝ))).add
    (hl1.const_mul (2 * lam))

section
local macro "X.lassoObjective" : term =>
  `(PaperLib.Matrix.lassoObjective $(Lean.mkIdent `X))

/-- Exact factor-of-$2$ bridge between `lassoObj` and `Matrix.lassoObjective`. -/
theorem lassoObj_eq_two_mul_lassoObjective {d : ℕ} (n : ℕ) (lam : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    lassoObj n lam X y ϑ = 2 * X.lassoObjective y.ofLp lam ϑ.ofLp := by
  rw [lassoObj_def, PaperLib.Matrix.lassoObjective_def, PaperLib.Matrix.vecL1Norm_def,
    Fintype.card_fin]
  have hsq : ‖X.toEuclideanLin ϑ - y‖ ^ 2 = ∑ i : Fin n, (y.ofLp i - (X *ᵥ ϑ.ofLp) i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_toEuclideanLin]; ring
  rw [hsq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mul_assoc]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn_ne]
end

private lemma convex_comb_norm_sq_eq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖v - u‖ ^ 2 := by
  have hcomb : (1 - t) • u + t • v = u + t • (v - u) := by module
  rw [hcomb, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : ⟪u, t • (v - u)⟫ = t * (⟪v, u⟫ - ‖u‖ ^ 2) := by
    rw [inner_smul_right, inner_sub_right, real_inner_comm u v, real_inner_self_eq_norm_sq]
  rw [hinner, norm_sub_sq_real v u]; ring

/-- Strong-convexity quadratic optimality gap for `lassoObj`: if $0 \le \lambda$ and
$\hat{\vartheta}$ globally minimizes `lassoObj n lam X y`, then
$\frac{1}{n} \|X(\vartheta - \hat{\vartheta})\|_2^2 \le
  \mathcal{L}_n(\vartheta) - \mathcal{L}_n(\hat{\vartheta})$ for every $\vartheta$. -/
theorem lassoObj_optimality_gap {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {ϑHat : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ ϑ' : EuclideanSpace ℝ (Fin d), lassoObj n lam X y ϑHat ≤ lassoObj n lam X y ϑ')
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    (1 / (n : ℝ)) * ‖X.toEuclideanLin (ϑ - ϑHat)‖ ^ 2 ≤
      lassoObj n lam X y ϑ - lassoObj n lam X y ϑHat := by
  set A : ℝ := (1 / (n : ℝ)) * ‖X.toEuclideanLin (ϑ - ϑHat)‖ ^ 2
  set Δ : ℝ := lassoObj n lam X y ϑ - lassoObj n lam X y ϑHat
  have hstep : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * A ≤ Δ := fun t ht0 ht1 ↦ by
    let ϑt : EuclideanSpace ℝ (Fin d) := (1 - t) • ϑHat + t • ϑ
    have hres : X.toEuclideanLin ϑt - y =
        (1 - t) • (X.toEuclideanLin ϑHat - y) + t • (X.toEuclideanLin ϑ - y) := by
      simp only [ϑt, map_add, map_smul]; module
    have hquad : (1 / (n : ℝ)) * ‖X.toEuclideanLin ϑt - y‖ ^ 2 =
        (1 - t) * ((1 / (n : ℝ)) * ‖X.toEuclideanLin ϑHat - y‖ ^ 2) +
          t * ((1 / (n : ℝ)) * ‖X.toEuclideanLin ϑ - y‖ ^ 2) - t * (1 - t) * A := by
      rw [hres, convex_comb_norm_sq_eq, sub_sub_sub_cancel_right, ← map_sub]; dsimp only [A]; ring
    have hl1 : ∑ i : Fin d, |ϑt i| ≤
        (1 - t) * (∑ i : Fin d, |ϑHat i|) + t * (∑ i : Fin d, |ϑ i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [ϑt, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0.le]
    have hpen : 2 * lam * ∑ i : Fin d, |ϑt i| ≤
        (1 - t) * (2 * lam * ∑ i : Fin d, |ϑHat i|) + t * (2 * lam * ∑ i : Fin d, |ϑ i|) :=
      (mul_le_mul_of_nonneg_left hl1 (by linarith)).trans_eq (by ring)
    have hmin_t := hmin ϑt
    have hcomb : (1 - t) * lassoObj n lam X y ϑHat + t * lassoObj n lam X y ϑ -
        lassoObj n lam X y ϑHat = t * Δ := by dsimp only [Δ]; ring
    have hexp : (1 - t) * lassoObj n lam X y ϑHat + t * lassoObj n lam X y ϑ =
        (1 - t) * (1 / (n : ℝ) * ‖X.toEuclideanLin ϑHat - y‖ ^ 2) +
          t * (1 / (n : ℝ) * ‖X.toEuclideanLin ϑ - y‖ ^ 2) +
          ((1 - t) * (2 * lam * ∑ i : Fin d, |ϑHat i|) +
            t * (2 * lam * ∑ i : Fin d, |ϑ i|)) := by
      rw [lassoObj_def, lassoObj_def]; ring
    rw [lassoObj_def n lam X y ϑt, hquad] at hmin_t
    exact le_of_mul_le_mul_left (by linarith : t * ((1 - t) * A) ≤ t * Δ) ht0
  by_contra hlt; push Not at hlt
  have hA_pos : 0 < A := (sub_nonneg.mpr (hmin ϑ)).trans_lt hlt
  let t : ℝ := min (1 / 2) ((A - Δ) / (2 * A))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by linarith))
  have htA_le : t * A ≤ (A - Δ) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right (1 / 2) _) hA_pos.le).trans_eq
      (by field_simp [hA_pos.ne'])
  have hbound : A - t * A ≤ Δ := by
    simpa only [sub_mul, one_mul] using hstep t ht_pos ((min_le_left _ _).trans_lt (by norm_num))
  linarith

private lemma norm_le_olsCLM_mul_norm_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ (‖olsCLM X‖ + 1) * ‖X.toEuclideanLin v‖ := calc
  ‖v‖ = ‖olsCLM X (X.toEuclideanLin v)‖ := by rw [olsCLM_apply, olsEstimate_toEuclideanLin hX]
  _ ≤ ‖olsCLM X‖ * ‖X.toEuclideanLin v‖ := (olsCLM X).le_opNorm (X.toEuclideanLin v)
  _ ≤ (‖olsCLM X‖ + 1) * ‖X.toEuclideanLin v‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Existence and uniqueness of the global Lasso minimizer when $1 \le n$,
$X^{\mathsf{T}} X \succ 0$, and $0 \le \lambda$. -/
theorem existsUnique_lassoObj_minimizer {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃! ϑHat : EuclideanSpace ℝ (Fin d),
      ∀ ϑ : EuclideanSpace ℝ (Fin d), lassoObj n lam X y ϑHat ≤ lassoObj n lam X y ϑ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℝ := ‖olsCLM X‖ + 1; let R : ℝ := 2 * M * ‖y‖
  have hsublevel : ∀ ϑ, lassoObj n lam X y ϑ ≤ lassoObj n lam X y 0 →
      ϑ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun ϑ hle ↦ by
    rw [lassoObj_def, lassoObj_zero_right] at hle
    have hpen_nn : 0 ≤ 2 * lam * ∑ i : Fin d, |ϑ i| :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ϑ i))
    have hnsq : ‖X.toEuclideanLin ϑ - y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr hn_pos)
    have hres_le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnsq
    have htri : ‖X.toEuclideanLin ϑ‖ ≤ ‖X.toEuclideanLin ϑ - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X.toEuclideanLin ϑ - y) y
    have hϑ_le : ‖ϑ‖ ≤ R := calc
      ‖ϑ‖ ≤ M * ‖X.toEuclideanLin ϑ‖ := norm_le_olsCLM_mul_norm_toEuclideanLin hX ϑ
      _ ≤ M * (2 * ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [M]; positivity)
      _ = R := by ring
    simpa only [Metric.mem_closedBall, dist_zero_right] using hϑ_le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self (by dsimp only [R, M]; positivity)
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  obtain ⟨ϑHat, _, hmin_ball⟩ :=
    hK.exists_isMinOn ⟨0, h0_mem⟩ (continuous_lassoObj n lam X y).continuousOn
  have hHat_global : ∀ ϑ, lassoObj n lam X y ϑHat ≤ lassoObj n lam X y ϑ := fun ϑ ↦ by
    rcases le_or_gt (lassoObj n lam X y ϑ) (lassoObj n lam X y 0) with hle | hgt
    · exact hmin_ball (hsublevel ϑ hle)
    · exact (hmin_ball h0_mem).trans hgt.le
  refine ⟨ϑHat, hHat_global, fun ϑ' hϑ' ↦ ?_⟩
  have hsq_np := (lassoObj_optimality_gap hlam hHat_global ϑ').trans (sub_nonpos.mpr (hϑ' ϑHat))
  have hX_np : ‖X.toEuclideanLin (ϑ' - ϑHat)‖ ^ 2 ≤ 0 := by
    by_contra hpos; linarith [mul_pos (one_div_pos.mpr hn_pos) (not_le.mp hpos)]
  have hdiff_le := norm_le_olsCLM_mul_norm_toEuclideanLin hX (ϑ' - ϑHat)
  rw [sq_eq_zero_iff.mp (le_antisymm hX_np (sq_nonneg _)), mul_zero] at hdiff_le
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdiff_le (norm_nonneg _)))

/-- Penalized Lasso estimator $\hat{\theta}_\lambda(X, y) = \arg\min_{\vartheta \in \mathbb{R}^d}
\{\frac{1}{n} \|X \vartheta - y\|_2^2 + 2 \lambda \|\vartheta\|_1\}$, totalized to $0$ outside
$1 \le n \land X^{\mathsf{T}} X \succ 0 \land 0 \le \lambda$. -/
noncomputable def lassoEstimate {n d : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (1 ≤ n ∧ (Xᵀ * X).PosDef ∧ 0 ≤ lam) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_lassoObj_minimizer h.1 h.2.1 h.2.2 y).choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoEstimate`. -/
lemma lassoEstimate_def {n d : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    lassoEstimate lam X y =
      @dite _ (1 ≤ n ∧ (Xᵀ * X).PosDef ∧ 0 ≤ lam) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_lassoObj_minimizer h.1 h.2.1 h.2.2 y).choose) (fun _ ↦ 0) := by
  rfl

attribute [irreducible] lassoEstimate

/-- Global optimality of `lassoEstimate lam X y` when $1 \le n$, $X^{\mathsf{T}} X \succ 0$, and
$0 \le \lambda$. -/
theorem lassoObj_lassoEstimate_le {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    lassoObj n lam X y (lassoEstimate lam X y) ≤ lassoObj n lam X y ϑ := by
  have hcond : 1 ≤ n ∧ (Xᵀ * X).PosDef ∧ 0 ≤ lam := ⟨hn, hX, hlam⟩
  rw [lassoEstimate_def]; simp only [hcond]
  exact (existsUnique_lassoObj_minimizer hn hX hlam y).choose_spec.1 ϑ

/-- Unique variational characterization of `lassoEstimate` when $1 \le n$,
$X^{\mathsf{T}} X \succ 0$, and $0 \le \lambda$. -/
theorem lassoEstimate_eq_iff {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    ϑ = lassoEstimate lam X y ↔
      ∀ ϑ' : EuclideanSpace ℝ (Fin d), lassoObj n lam X y ϑ ≤ lassoObj n lam X y ϑ' := by
  refine ⟨fun h ↦ h ▸ lassoObj_lassoEstimate_le hn hX hlam y, fun hmin ↦ ?_⟩
  have hcond : 1 ≤ n ∧ (Xᵀ * X).PosDef ∧ 0 ≤ lam := ⟨hn, hX, hlam⟩
  rw [lassoEstimate_def]; simp only [hcond]
  exact (existsUnique_lassoObj_minimizer hn hX hlam y).choose_spec.2 ϑ hmin

/-- At $\lambda = 0$, `lassoEstimate` coincides with `olsEstimate` whenever $1 \le n$ and
$X^{\mathsf{T}} X \succ 0$. -/
@[simp]
theorem lassoEstimate_zero {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    lassoEstimate 0 X y = olsEstimate X y := by
  symm; rw [lassoEstimate_eq_iff hn hX le_rfl y]; intro ϑ'
  rw [lassoObj_zero_lam, lassoObj_zero_lam]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hunit : IsUnit (gramMatrix X).det := by
    rw [gramMatrix_def]; exact (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hX.isUnit
  have hsq : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖X.toEuclideanLin u - y‖ ^ 2 = olsObjective X y.ofLp u.ofLp := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, olsObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_toEuclideanLin]; ring
  rw [hsq, hsq, ofLp_olsEstimate]
  exact olsObjective_multipleOlsEstimate_le hunit y.ofLp ϑ'.ofLp

private lemma four_norm_sq_alternating_eq {n : ℕ} (a b y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    (‖a - y₁‖ ^ 2 - ‖b - y₁‖ ^ 2) + (‖b - y₂‖ ^ 2 - ‖a - y₂‖ ^ 2) = 2 * ⟪a - b, y₂ - y₁⟫ := by
  rw [norm_sub_sq_real a y₁, norm_sub_sq_real b y₁, norm_sub_sq_real b y₂, norm_sub_sq_real a y₂,
    inner_sub_left, inner_sub_right, inner_sub_right]; ring

/-- Global Lipschitz stability of `lassoEstimate` in $(\lambda, y)$ across
$[0, \infty) \times \mathbb{R}^n$ when $1 \le n$ and $X^{\mathsf{T}} X \succ 0$. -/
theorem norm_lassoEstimate_sub_le {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖lassoEstimate lam₂ X y₂ - lassoEstimate lam₁ X y₁‖ ≤
      (‖olsCLM X‖ + 1) ^ 2 * (‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖y₂ - y₁‖ +
        (n : ℝ) * (d : ℝ) * |lam₂ - lam₁|) := by
  set ϑ₁ := lassoEstimate lam₁ X y₁; set ϑ₂ := lassoEstimate lam₂ X y₂; set u := ϑ₂ - ϑ₁
  set M : ℝ := ‖olsCLM X‖ + 1; set L : ℝ := ‖X.toEuclideanLin.toContinuousLinearMap‖
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hu : u = 0
  · rw [hu, norm_zero]; positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hgap₁ := lassoObj_optimality_gap hlam₁ (lassoObj_lassoEstimate_le hn hX hlam₁ y₁) ϑ₂
    have hgap₂ := lassoObj_optimality_gap hlam₂ (lassoObj_lassoEstimate_le hn hX hlam₂ y₂) ϑ₁
    rw [show ϑ₁ - ϑ₂ = -u by dsimp only [u]; abel, map_neg, norm_neg] at hgap₂
    have hsum : 2 * ((1 / (n : ℝ)) * ‖X.toEuclideanLin u‖ ^ 2) ≤
        (lassoObj n lam₁ X y₁ ϑ₂ - lassoObj n lam₁ X y₁ ϑ₁) +
          (lassoObj n lam₂ X y₂ ϑ₁ - lassoObj n lam₂ X y₂ ϑ₂) := by dsimp only [u]; linarith
    have hquad : (1 / (n : ℝ)) * ((‖X.toEuclideanLin ϑ₂ - y₁‖ ^ 2 -
          ‖X.toEuclideanLin ϑ₁ - y₁‖ ^ 2) + (‖X.toEuclideanLin ϑ₁ - y₂‖ ^ 2 -
            ‖X.toEuclideanLin ϑ₂ - y₂‖ ^ 2)) ≤ (2 / (n : ℝ)) * L * ‖y₂ - y₁‖ * ‖u‖ := by
      rw [four_norm_sq_alternating_eq, ← map_sub]
      have hcs : ⟪X.toEuclideanLin (ϑ₂ - ϑ₁), y₂ - y₁⟫ ≤ L * ‖u‖ * ‖y₂ - y₁‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (X.toEuclideanLin.toContinuousLinearMap.le_opNorm u) (norm_nonneg _))
      calc
        (1 / (n : ℝ)) * (2 * ⟪X.toEuclideanLin (ϑ₂ - ϑ₁), y₂ - y₁⟫)
            = (2 / (n : ℝ)) * ⟪X.toEuclideanLin (ϑ₂ - ϑ₁), y₂ - y₁⟫ := by ring
        _ ≤ (2 / (n : ℝ)) * (L * ‖u‖ * ‖y₂ - y₁‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (2 / (n : ℝ)) * L * ‖y₂ - y₁‖ * ‖u‖ := by ring
    have hpen : 2 * (lam₁ - lam₂) * (∑ i : Fin d, (|ϑ₂ i| - |ϑ₁ i|)) ≤
        2 * (d : ℝ) * |lam₂ - lam₁| * ‖u‖ := by
      have hl1_u : |∑ i : Fin d, (|ϑ₂ i| - |ϑ₁ i|)| ≤ (d : ℝ) * ‖u‖ := calc
        |∑ i : Fin d, (|ϑ₂ i| - |ϑ₁ i|)|
            ≤ ∑ i : Fin d, |(|ϑ₂ i| - |ϑ₁ i|)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, |u i| := Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub _ _
        _ ≤ ∑ _i : Fin d, ‖u‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        _ = (d : ℝ) * ‖u‖ := by simp
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hl1_u (by positivity)).trans_eq (by ring)
    have hrhs : (lassoObj n lam₁ X y₁ ϑ₂ - lassoObj n lam₁ X y₁ ϑ₁) +
        (lassoObj n lam₂ X y₂ ϑ₁ - lassoObj n lam₂ X y₂ ϑ₂) =
        (1 / (n : ℝ)) * ((‖X.toEuclideanLin ϑ₂ - y₁‖ ^ 2 - ‖X.toEuclideanLin ϑ₁ - y₁‖ ^ 2) +
          (‖X.toEuclideanLin ϑ₁ - y₂‖ ^ 2 - ‖X.toEuclideanLin ϑ₂ - y₂‖ ^ 2)) +
          2 * (lam₁ - lam₂) * (∑ i : Fin d, (|ϑ₂ i| - |ϑ₁ i|)) := by
      simp only [lassoObj_def, Finset.sum_sub_distrib]; ring
    have hlhs : ‖u‖ ^ 2 / M ^ 2 ≤ ‖X.toEuclideanLin u‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hM_pos), ← mul_pow, mul_comm]
      exact pow_le_pow_left₀ (norm_nonneg u) (norm_le_olsCLM_mul_norm_toEuclideanLin hX u) 2
    have hcomb : 2 * ((1 / (n : ℝ)) * (‖u‖ ^ 2 / M ^ 2)) ≤
        ((2 / (n : ℝ)) * L * ‖y₂ - y₁‖ + 2 * (d : ℝ) * |lam₂ - lam₁|) * ‖u‖ := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlhs (one_div_nonneg.mpr hn_pos.le)) zero_le_two
      have h2 : (2 / (n : ℝ)) * L * ‖y₂ - y₁‖ * ‖u‖ + 2 * (d : ℝ) * |lam₂ - lam₁| * ‖u‖ =
          ((2 / (n : ℝ)) * L * ‖y₂ - y₁‖ + 2 * (d : ℝ) * |lam₂ - lam₁|) * ‖u‖ := by ring
      rw [hrhs] at hsum; linarith
    have hfinal := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (n : ℝ) * M ^ 2 / (2 * ‖u‖) by
      positivity)
    have hs₁ : (n : ℝ) * M ^ 2 / (2 * ‖u‖) * (2 * ((1 / (n : ℝ)) * (‖u‖ ^ 2 / M ^ 2))) = ‖u‖ := by
      field_simp [hn_pos.ne', hM_pos.ne', hu_pos.ne']
    have hs₂ : (n : ℝ) * M ^ 2 / (2 * ‖u‖) *
        (((2 / (n : ℝ)) * L * ‖y₂ - y₁‖ + 2 * (d : ℝ) * |lam₂ - lam₁|) * ‖u‖) =
        M ^ 2 * (L * ‖y₂ - y₁‖ + (n : ℝ) * (d : ℝ) * |lam₂ - lam₁|) := by
      field_simp [hn_pos.ne', hu_pos.ne']
    rwa [hs₁, hs₂] at hfinal

/-- Joint continuity of $(\lambda, y) \mapsto \hat{\theta}_\lambda(X, y)$ on
$[0, \infty) \times \mathbb{R}^n$ when $1 \le n$ and $X^{\mathsf{T}} X \succ 0$. -/
theorem continuousOn_lassoEstimate {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lassoEstimate p.1 X p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]; intro p hp ε hε
  let L : ℝ := ‖X.toEuclideanLin.toContinuousLinearMap‖
  let K : ℝ := L + (n : ℝ) * (d : ℝ) + 1; let C : ℝ := (‖olsCLM X‖ + 1) ^ 2 * K
  have hL_nn : 0 ≤ L := norm_nonneg X.toEuclideanLin.toContinuousLinearMap
  have hC_pos : 0 < C := by dsimp only [C, K]; positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun q hq hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq; obtain ⟨hd_lam, hd_y⟩ := hpq
  rw [Real.dist_eq] at hd_lam; rw [dist_eq_norm] at hd_y ⊢
  have hinner : L * ‖q.2 - p.2‖ + (n : ℝ) * (d : ℝ) * |q.1 - p.1| < K * (ε / C) := by
    have h1 := mul_le_mul_of_nonneg_left hd_y.le hL_nn
    have h2 := mul_le_mul_of_nonneg_left hd_lam.le (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
    have h3 : 0 < ε / C := div_pos hε hC_pos
    have hid : K * (ε / C) = L * (ε / C) + (n : ℝ) * (d : ℝ) * (ε / C) + ε / C := by
      dsimp only [K]; ring
    linarith
  exact (norm_lassoEstimate_sub_le hn hX hp.1 hq.1 p.2 q.2).trans_lt
    ((mul_lt_mul_of_pos_left hinner (by positivity)).trans_eq
      ((mul_assoc _ _ _).symm.trans (mul_div_cancel₀ ε hC_pos.ne')))

private lemma continuous_lassoEstimate {n d : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (lassoEstimate lam X) := by
  by_cases h : 1 ≤ n ∧ (Xᵀ * X).PosDef ∧ 0 ≤ lam
  · rw [← continuousOn_univ]
    exact (continuousOn_lassoEstimate h.1 h.2.1).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨h.2.2, trivial⟩
  · rw [show lassoEstimate lam X = fun _ ↦ 0 by funext y; rw [lassoEstimate_def]; simp [h]]
    exact continuous_const

/-- Measurability of `y ↦ lassoEstimate lam X y` for every fixed $\lambda \in \mathbb{R}$ and
$X$. -/
@[fun_prop]
theorem measurable_lassoEstimate {n d : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (lassoEstimate lam X) := (continuous_lassoEstimate lam X).measurable

/-- Instance-optimal oracle Lasso squared error
$\inf_{\lambda > 0} \|\hat{\theta}_\lambda(X, y) - \theta^\star\|_2^2$. -/
noncomputable def oracleLassoSqErr {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ lam : Set.Ioi (0 : ℝ), ‖lassoEstimate lam.1 X y - θstar‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».oracleLassoSqErr`. -/
lemma oracleLassoSqErr_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    oracleLassoSqErr X θstar y =
      ⨅ lam : Set.Ioi (0 : ℝ), ‖lassoEstimate lam.1 X y - θstar‖ ^ 2 := by rfl

/-- `oracleLassoSqErr` is unconditionally nonnegative. -/
theorem oracleLassoSqErr_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ oracleLassoSqErr X θstar y := by
  rw [oracleLassoSqErr_def]; exact Real.iInf_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound on `oracleLassoSqErr` at any fixed $0 < \lambda$. -/
theorem oracleLassoSqErr_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    oracleLassoSqErr X θstar y ≤ ‖lassoEstimate lam X y - θstar‖ ^ 2 := by
  rw [oracleLassoSqErr_def]
  exact ciInf_le (f := fun t : Set.Ioi (0 : ℝ) ↦ ‖lassoEstimate t.1 X y - θstar‖ ^ 2)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ ⟨lam, hlam⟩

private lemma continuousOn_lassoSqErr_lam {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun t : ℝ ↦ ‖lassoEstimate t X y - θstar‖ ^ 2) (Set.Ici 0) :=
  ((((continuousOn_lassoEstimate hn hX).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩).sub
      continuousOn_const).norm).pow 2

/-- Passing $\lambda \to 0^+$ bounds `oracleLassoSqErr` above by
$\|\hat{\theta}^{\mathsf{OLS}}(X, y) - \theta^\star\|_2^2$ when $1 \le n$ and
$X^{\mathsf{T}} X \succ 0$. -/
theorem oracleLassoSqErr_le_ols {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) :
    oracleLassoSqErr X θstar y ≤ ‖olsEstimate X y - θstar‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖lassoEstimate t X y - θstar‖ ^ 2
  have hf0 : f 0 = ‖olsEstimate X y - θstar‖ ^ 2 := by simp only [f, lassoEstimate_zero hn hX y]
  rw [← hf0]; by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_lassoSqErr_lam hn hX θstar y 0 (Set.mem_Ici.mpr le_rfl))
    (oracleLassoSqErr X θstar y - f 0) (sub_pos.mpr hlt)
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]; linarith
  have hf_lt : |f (δ / 2) - f 0| < oracleLassoSqErr X θstar y - f 0 := by
    simpa only [Real.dist_eq] using hclose hhalf_pos.le hdist
  linarith [oracleLassoSqErr_le X θstar y hhalf_pos, (abs_lt.mp hf_lt).2]

/-- Countable rational-infimum representation of `oracleLassoSqErr` when $1 \le n$ and
$X^{\mathsf{T}} X \succ 0$. -/
theorem oracleLassoSqErr_eq_iInf_rat {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) :
    oracleLassoSqErr X θstar y =
      ⨅ q : {q : ℚ // 0 < q}, ‖lassoEstimate (q.1 : ℝ) X y - θstar‖ ^ 2 := by
  have _ : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, zero_lt_one⟩⟩
  have _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm (le_ciInf fun q ↦ oracleLassoSqErr_le X θstar y (Rat.cast_pos.mpr q.2)) ?_
  rw [oracleLassoSqErr_def]; refine le_ciInf fun lam ↦ ?_
  let R := ⨅ q : {q : ℚ // 0 < q}, ‖lassoEstimate (q.1 : ℝ) X y - θstar‖ ^ 2
  let f : ℝ → ℝ := fun t ↦ ‖lassoEstimate t X y - θstar‖ ^ 2
  change R ≤ f lam.1; by_contra hlt; push Not at hlt
  have hlam_pos : 0 < lam.1 := lam.2
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_lassoSqErr_lam hn hX θstar y lam.1 hlam_pos.le) (R - f lam.1) (sub_pos.mpr hlt)
  obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn
    (show max (0 : ℝ) (lam.1 - δ / 2) < lam.1 + δ / 2 from max_lt (by linarith) (by linarith))
  have hq_real_pos : 0 < (q : ℝ) := (le_max_left 0 _).trans_lt hq_low
  have hq_dist : dist (q : ℝ) lam.1 < δ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(le_max_right 0 _).trans_lt hq_low], by linarith⟩
  have hf_q_lt : |f (q : ℝ) - f lam.1| < R - f lam.1 := by
    simpa only [Real.dist_eq] using hclose hq_real_pos.le hq_dist
  have hR_le : R ≤ f (q : ℝ) := ciInf_le (f := fun r : {q : ℚ // 0 < q} ↦ f (r.1 : ℝ))
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ ⟨q, Rat.cast_pos.mp hq_real_pos⟩
  linarith [(abs_lt.mp hf_q_lt).2]

/-- Measurability of `oracleLassoSqErr X θstar` when $1 \le n$ and $X^{\mathsf{T}} X \succ 0$. -/
@[fun_prop]
theorem measurable_oracleLassoSqErr {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d)) :
    Measurable (oracleLassoSqErr X θstar) := by
  rw [show oracleLassoSqErr X θstar = _ from funext (oracleLassoSqErr_eq_iInf_rat hn hX θstar)]
  refine Measurable.iInf fun q ↦ ?_
  have hmeas := measurable_lassoEstimate (q.1 : ℝ) X; fun_prop

/-- Integrability of `oracleLassoSqErr X θstar` under `linearRegMeasure X θstar σ` when $1 \le n$
and $X^{\mathsf{T}} X \succ 0$. -/
theorem integrable_oracleLassoSqErr {n d : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (oracleLassoSqErr X θstar) (linearRegMeasure X θstar σ) := by
  refine (integrable_olsEstimate_sub_sq X θstar σ).mono'
    (measurable_oracleLassoSqErr hn hX θstar).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (oracleLassoSqErr_nonneg X θstar y)]
  exact oracleLassoSqErr_le_ols hn hX θstar y

end PenalizedLassoAndOracleRisk

end Papers.arxiv_2402_00382
