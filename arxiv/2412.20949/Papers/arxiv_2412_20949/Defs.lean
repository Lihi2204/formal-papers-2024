module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v2. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Core Definitions and PAC-Bayesian Deviation Bound

This file develops the matrix quadratic-form geometry, self-normalized martingale processes,
conditional variance proxy, regularized quadratic completion-of-the-square identities, and the
PAC-Bayesian deviation inequality under standard Lean axioms for arXiv:2412.20949v2.

## Main declarations

* `Papers.arxiv_2412_20949.vecOuter`: rank-one outer product $x x^\top$ on $\mathbb{R}^d$.
* `Papers.arxiv_2412_20949.mahalanobisSq`, `Papers.arxiv_2412_20949.mahalanobisNorm`:
  quadratic form $\langle v, M v\rangle$ and Mahalanobis seminorm $\sqrt{\langle v, M v\rangle}$.
* `Papers.arxiv_2412_20949.posDef_of_posDef_le`, `Papers.arxiv_2412_20949.det_pos_of_posDef`,
  `Papers.arxiv_2412_20949.det_le_det_of_posDef_le`,
  `Papers.arxiv_2412_20949.inv_le_inv_of_posDef_le`: Loewner-order monotonicity for positive
  definite matrices.
* `Papers.arxiv_2412_20949.martingaleSum`, `Papers.arxiv_2412_20949.designCov`: the vector
  martingale sum $S_t = \sum_{k=1}^t W_k X_k$ and empirical design covariance
  $V_t = \sum_{k=1}^t X_k X_k^\top$.
* `Papers.arxiv_2412_20949.condVarSup`, `Papers.arxiv_2412_20949.tiltedCondVarSup`: the
  essential supremum conditional variance $\sigma_{\mathrm{var}}^2$ and tilted variance proxy
  $\sigma_{\mathrm{var},\varepsilon}^2 = (1 - \varepsilon)^{-1}\sigma_{\mathrm{var}}^2$.
* `Papers.arxiv_2412_20949.selfNormQuadForm`: quadratic process
  $Z(\lambda) = \langle \lambda, s\rangle - \frac{1}{2}\|\lambda\|_A^2$ together with its
  unregularized and $\Gamma$-regularized completions of the square.
* `Papers.arxiv_2412_20949.div_one_add_two_mul_le_one_add_sq`,
  `Papers.arxiv_2412_20949.div_one_add_two_mul_le_one_add_half`,
  `Papers.arxiv_2412_20949.div_one_add_two_mul_le_min`,
  `Papers.arxiv_2412_20949.monotoneOn_div_one_add_two_mul`: numerical bounds on
  $(1 + \alpha)^2 / (1 + 2\alpha)$ for $\alpha \ge 0$.
* `Papers.arxiv_2412_20949.pacBayes_deviation_event`,
  `Papers.arxiv_2412_20949.pacBayes_deviation_bound`: the PAC-Bayesian deviation bound via the
  Donsker-Varadhan variational inequality, Tonelli's theorem, and Markov's inequality.

## Source correspondence

* Outer product, Mahalanobis norm, $S_t$, $V_t$, and $\sigma_{\mathrm{var}}^2$: Section 1,
  equation (1.1) and `\label{eq:boundedness}`.
* Numerical factor bounds
  $(1 + 2\alpha)^{-1}(1 + \alpha)^2 \le (1 + \alpha^2) \wedge (1 + \alpha/2)$:
  Section 1.1, Remarks item 4.
* PAC-Bayesian deviation inequality: Section 2, Lemma 1, and proof in
  Section 3.
* Quadratic form completion of the square: Section 2.
* Tilted conditional variance $\sigma_{\mathrm{var},\varepsilon}^2$: Section 3.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2412_20949

/-! ### Outer product and Mahalanobis geometry -/

section MatrixGeometry

/-- Rank-one outer product matrix $x x^\top \in \mathbb{R}^{d \times d}$ of $x \in \mathbb{R}^d$. -/
def vecOuter {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ x.ofLp i * x.ofLp j

lemma vecOuter_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecOuter x = Matrix.of fun i j ↦ x.ofLp i * x.ofLp j := rfl

@[simp, grind =]
lemma vecOuter_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    vecOuter x i j = x.ofLp i * x.ofLp j := rfl

@[simp]
lemma vecOuter_zero {d : ℕ} : vecOuter (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j; simp [vecOuter]

lemma vecOuter_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecOuter (c • x) = c ^ 2 • vecOuter x := by
  ext i j
  simp only [vecOuter_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

lemma vecOuter_eq_vecMulVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecOuter x = Matrix.vecMulVec x.ofLp x.ofLp := rfl

lemma isSymm_vecOuter {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (vecOuter x).IsSymm := by
  ext i j; simp [vecOuter, mul_comm]

lemma isHermitian_vecOuter {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (vecOuter x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_vecOuter x)

lemma posSemidef_vecOuter {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (vecOuter x).PosSemidef := by
  simpa [vecOuter_eq_vecMulVec] using posSemidef_vecMulVec_self_star x.ofLp

/-- Action of the outer product $x x^\top$ on $\mathbb{R}^d$:
$(x x^\top) y = \langle x, y\rangle x$. -/
lemma toEuclideanLin_vecOuter {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (vecOuter x).toEuclideanLin y = ⟪x, y⟫ • x := by
  ext i
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, vecOuter_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

@[simp]
lemma inner_toEuclideanLin_vecOuter {d : ℕ} (x lam : EuclideanSpace ℝ (Fin d)) :
    ⟪lam, (vecOuter x).toEuclideanLin lam⟫ = ⟪lam, x⟫ ^ 2 := by
  rw [toEuclideanLin_vecOuter, real_inner_smul_right, real_inner_comm x lam, sq]

@[simp]
lemma trace_vecOuter {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (vecOuter x).trace = ‖x‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [vecOuter_apply, sq]

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin]; exact inner_toEuclideanCLM M x y

/-- Quadratic form $\langle v, M v\rangle$ associated with $M \in \mathbb{R}^{d \times d}$. -/
noncomputable def mahalanobisSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v, M.toEuclideanLin v⟫

/-- Mahalanobis seminorm $\sqrt{\langle v, M v\rangle}$ associated with
$M \in \mathbb{R}^{d \times d}$. -/
noncomputable def mahalanobisNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(mahalanobisSq M v)

lemma mahalanobisSq_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq M v = ⟪v, M.toEuclideanLin v⟫ := rfl

lemma mahalanobisNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm M v = √(mahalanobisSq M v) := rfl

@[simp, grind =]
lemma mahalanobisSq_zero_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : mahalanobisSq M 0 = 0 := by
  simp [mahalanobisSq]

@[simp, grind =]
lemma mahalanobisSq_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : mahalanobisSq 0 v = 0 := by
  simp [mahalanobisSq]

@[simp, grind =]
lemma mahalanobisSq_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq M (-v) = mahalanobisSq M v := by simp [mahalanobisSq]

@[simp, grind =]
lemma mahalanobisSq_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq M (c • v) = c ^ 2 * mahalanobisSq M v := by
  simp only [mahalanobisSq, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

@[simp, grind =]
lemma mahalanobisSq_smul_left {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (c • M) v = c * mahalanobisSq M v := by
  simp [mahalanobisSq, real_inner_smul_right]

@[simp, grind =]
lemma mahalanobisSq_add_left {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (M₁ + M₂) v = mahalanobisSq M₁ v + mahalanobisSq M₂ v := by
  simp [mahalanobisSq, inner_add_right]

@[simp, grind =]
lemma mahalanobisSq_sub_left {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (M₁ - M₂) v = mahalanobisSq M₁ v - mahalanobisSq M₂ v := by
  simp [mahalanobisSq, inner_sub_right]

@[simp, grind =]
lemma mahalanobisSq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq 1 v = ‖v‖ ^ 2 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by ext i; simp
  rw [mahalanobisSq, h1, real_inner_self_eq_norm_sq]

@[simp, grind =]
lemma mahalanobisSq_vecOuter {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (vecOuter x) v = ⟪v, x⟫ ^ 2 := inner_toEuclideanLin_vecOuter x v

@[simp, grind =]
lemma mahalanobisNorm_zero_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    mahalanobisNorm M 0 = 0 := by simp [mahalanobisNorm]

@[simp, grind =]
lemma mahalanobisNorm_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm 0 v = 0 := by simp [mahalanobisNorm]

@[simp, grind =]
lemma mahalanobisNorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm M (-v) = mahalanobisNorm M v := by simp [mahalanobisNorm]

@[simp, grind =]
lemma mahalanobisNorm_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm M (c • v) = |c| * mahalanobisNorm M v := by
  rw [mahalanobisNorm, mahalanobisSq_smul_right, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    mahalanobisNorm]

lemma mahalanobisNorm_smul_right_of_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm M (c • v) = c * mahalanobisNorm M v := by
  rw [mahalanobisNorm_smul_right, abs_of_nonneg hc]

lemma mahalanobisNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisNorm M v := Real.sqrt_nonneg _

lemma mahalanobisSq_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisSq M v := by
  rw [mahalanobisSq, inner_toEuclideanLin_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_nonneg v.ofLp

lemma sq_mahalanobisNorm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : mahalanobisNorm M v ^ 2 = mahalanobisSq M v :=
  Real.sq_sqrt (mahalanobisSq_nonneg hM v)

lemma mahalanobisSq_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 0 < mahalanobisSq M v := by
  rw [mahalanobisSq, inner_toEuclideanLin_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- Monotonicity of the Mahalanobis quadratic form with respect to the Loewner order. -/
lemma mahalanobisSq_mono {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h : M₁ ≤ M₂)
    (v : EuclideanSpace ℝ (Fin d)) : mahalanobisSq M₁ v ≤ mahalanobisSq M₂ v := by
  rw [← sub_nonneg, ← mahalanobisSq_sub_left]
  exact mahalanobisSq_nonneg (Matrix.le_iff.mp h) v

private lemma inner_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.toEuclideanLin y⟫ := by
  have hAdj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [conjTranspose_eq_transpose_of_trivial, hA.eq] at hAdj
  rw [← LinearMap.adjoint_inner_right, ← hAdj]

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- Congruence identity $\|A v\|_B^2 = \|v\|_{A B A}^2$ for symmetric $A$. -/
lemma mahalanobisSq_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq B (A.toEuclideanLin v) = mahalanobisSq (A * B * A) v := by
  rw [mahalanobisSq, inner_toEuclideanLin_symm hA, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, mahalanobisSq]

/-- Inverse quadratic-form identity $\|A^{-1} v\|_A^2 = \|v\|_{A^{-1}}^2$ for $A \succ 0$. -/
lemma mahalanobisSq_inv_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq A (A⁻¹.toEuclideanLin v) = mahalanobisSq A⁻¹ v := by
  have hAinv_symm : A⁻¹.IsSymm := isHermitian_iff_isSymm.mp hA.inv.isHermitian
  rw [mahalanobisSq_toEuclideanLin_symm hAinv_symm,
    A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mul]

/-- Cauchy-Schwarz inequality $|\langle x, M y\rangle| \le \|x\|_M \|y\|_M$ for $M \succeq 0$. -/
theorem abs_inner_toEuclideanLin_le_mahalanobisNorm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x y : EuclideanSpace ℝ (Fin d)) :
    |⟪x, M.toEuclideanLin y⟫| ≤ mahalanobisNorm M x * mahalanobisNorm M y := by
  have hS_symm : (CFC.sqrt M).IsSymm :=
    isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hS_mul : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have h_inner : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, M.toEuclideanLin w⟫ = ⟪(CFC.sqrt M).toEuclideanLin u, (CFC.sqrt M).toEuclideanLin w⟫ :=
    fun u w ↦ by rw [inner_toEuclideanLin_symm hS_symm, ← toEuclideanLin_mul_apply, hS_mul]
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖(CFC.sqrt M).toEuclideanLin u‖ = mahalanobisNorm M u := fun u ↦ by
    rw [mahalanobisNorm, mahalanobisSq, h_inner u u, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h_inner x y, ← hnorm x, ← hnorm y]
  exact abs_real_inner_le_norm _ _

/-- Squared triangle inequality $\|x + y\|_M^2 \le (\|x\|_M + \|y\|_M)^2$ for $M \succeq 0$. -/
theorem mahalanobisSq_add_le_sq_add_mahalanobisNorm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x y : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq M (x + y) ≤ (mahalanobisNorm M x + mahalanobisNorm M y) ^ 2 := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hexpand : mahalanobisSq M (x + y) =
      mahalanobisSq M x + 2 * ⟪x, M.toEuclideanLin y⟫ + mahalanobisSq M y := by
    simp only [mahalanobisSq, map_add, inner_add_left, inner_add_right]
    have hxy : ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_symm hsymm]
    linarith
  have hcs := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_mahalanobisNorm hM x y)
  rw [hexpand, ← sq_mahalanobisNorm hM x, ← sq_mahalanobisNorm hM y]
  linarith

/-- If $A$ is positive definite and $A \preceq B$ in the Loewner order, then $B$ is positive
definite. -/
theorem posDef_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hAB : A ≤ B) : B.PosDef := by
  simpa using hA.add_posSemidef (Matrix.le_iff.mp hAB)

/-- Every positive definite matrix on $\mathbb{R}^d$ (including $d = 0$) has strictly positive
determinant. -/
theorem det_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : 0 < A.det :=
  hA.det_pos

/-- For a Hermitian matrix $C$ with $1 \preceq C$, every eigenvalue is at least $1$. -/
private lemma eigenvalues_ge_one_of_one_le {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC_herm : C.IsHermitian) (h1C : 1 ≤ C) (i : Fin d) : 1 ≤ hC_herm.eigenvalues i := by
  let u := hC_herm.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hC_herm.eigenvectorBasis.orthonormal.1 i
  have hnonneg := mahalanobisSq_nonneg (Matrix.le_iff.mp h1C) u
  rw [mahalanobisSq_sub_left, mahalanobisSq_one, hu_norm, one_pow, sub_nonneg] at hnonneg
  have hCu : C.toEuclideanLin u = (hC_herm.eigenvalues i) • u := by
    ext j
    simpa [Matrix.ofLp_toLpLin] using congr_fun (hC_herm.mulVec_eigenvectorBasis i) j
  rwa [mahalanobisSq, hCu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
    one_pow, mul_one] at hnonneg

private lemma det_sqrt_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    0 < (CFC.sqrt A).det := by
  rw [PosSemidef.det_sqrt hA.posSemidef, RCLike.sqrt_of_nonneg hA.posSemidef.det_nonneg]
  exact Real.sqrt_pos.mpr hA.det_pos

private lemma isUnit_det_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det :=
  (det_sqrt_pos hA).ne'.isUnit

private lemma sqrt_conj_sqrt_inv_conj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A = B := by
  have hS_unit := isUnit_det_sqrt hA
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (CFC.sqrt A).mul_nonsing_inv hS_unit,
    Matrix.one_mul, Matrix.mul_assoc, (CFC.sqrt A).nonsing_inv_mul hS_unit, Matrix.mul_one]

/-- Whitening identity $1 \preceq A^{-1/2} B A^{-1/2}$ when $A \succ 0$ and $A \preceq B$. -/
private lemma one_le_sqrt_inv_conj {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hAB : A ≤ B) :
    1 ≤ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
  have hS_unit := isUnit_det_sqrt hA
  have hSinv_herm : (CFC.sqrt A)⁻¹.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.inv.isHermitian
  have h_id : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
    have hsq := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
        = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hsq]
      _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [(CFC.sqrt A).nonsing_inv_mul hS_unit, (CFC.sqrt A).mul_nonsing_inv hS_unit,
            Matrix.mul_one]
  rw [Matrix.le_iff]
  have hdiff : (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ - 1 =
      (CFC.sqrt A)⁻¹ * (B - A) * ((CFC.sqrt A)⁻¹)ᴴ := by
    rw [hSinv_herm.eq, ← h_id, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same _

/-- Loewner monotonicity of the determinant: if $A \succ 0$ and $A \preceq B$, then
$\det A \le \det B$. -/
theorem det_le_det_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hAB : A ≤ B) : A.det ≤ B.det := by
  have hS_det_pos : 0 < (CFC.sqrt A).det := det_sqrt_pos hA
  let C : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
  have h1_le_C : 1 ≤ C := one_le_sqrt_inv_conj hA hAB
  have hC_herm : C.IsHermitian := (posDef_of_posDef_le PosDef.one h1_le_C).isHermitian
  have hdetC : 1 ≤ C.det := by
    have hprod := hC_herm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hprod
    rw [hprod]
    exact Finset.one_le_prod₀ fun i _ ↦ eigenvalues_ge_one_of_one_le hC_herm h1_le_C i
  have hdetA : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hdetB : B.det = (CFC.sqrt A).det * C.det * (CFC.sqrt A).det := by
    rw [← sqrt_conj_sqrt_inv_conj hA B, Matrix.det_mul, Matrix.det_mul]
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdetC hS_det_pos.le) hS_det_pos.le]

/-- If a matrix $C$ satisfies $1 \preceq C$, then $C^{-1} \preceq 1$. -/
private lemma inv_le_one_of_one_le {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (h1C : 1 ≤ C) :
    C⁻¹ ≤ 1 := by
  have hC_herm : C.IsHermitian := (posDef_of_posDef_le PosDef.one h1C).isHermitian
  have hC_eig := eigenvalues_ge_one_of_one_le hC_herm h1C
  let U : Matrix (Fin d) (Fin d) ℝ := (hC_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hC_herm.eigenvectorUnitary.2
  have hstar_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hC_herm.eigenvectorUnitary.2
  let ev : Fin d → ℝ := hC_herm.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℝ := diagonal ev
  let Dinv : Matrix (Fin d) (Fin d) ℝ := diagonal fun i ↦ (ev i)⁻¹
  have hC_spec : C = U * D * star U := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply] using hC_herm.spectral_theorem
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have hfn : (fun i ↦ ev i * (ev i)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (hC_eig i)).ne'
    rw [hfn, diagonal_one]
  have hCinv : C⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc C * (U * Dinv * star U)
        = U * D * (star U * U) * Dinv * star U := by rw [hC_spec]; simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hstar_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hU_mul]
  have h1_sub : 1 - C⁻¹ = U * diagonal (fun i ↦ 1 - (ev i)⁻¹) * Uᴴ := by
    rw [← star_eq_conjTranspose, hCinv, ← hU_mul]
    calc U * star U - U * Dinv * star U
        = U * (1 - Dinv) * star U := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = U * diagonal (fun i ↦ 1 - (ev i)⁻¹) * star U := by
          dsimp [Dinv]; rw [← diagonal_one, ← diagonal_sub]
  rw [Matrix.le_iff, h1_sub]
  exact (PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (hC_eig i)))
    |>.mul_mul_conjTranspose_same U

/-- Operator-antitonicity of matrix inversion on positive definite matrices: if $A \succ 0$ and
$A \preceq B$, then $B^{-1} \preceq A^{-1}$. -/
theorem inv_le_inv_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_unit : IsUnit S.det := isUnit_det_sqrt hA
  have hSinv_herm : S⁻¹.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.inv.isHermitian
  let C : Matrix (Fin d) (Fin d) ℝ := S⁻¹ * B * S⁻¹
  have h1_le_C : 1 ≤ C := one_le_sqrt_inv_conj hA hAB
  have hCinv_le_one : C⁻¹ ≤ 1 := inv_le_one_of_one_le h1_le_C
  have hB_eq : B = S * C * S := (sqrt_conj_sqrt_inv_conj hA B).symm
  have hC_unit : IsUnit C.det :=
    C.isUnit_iff_isUnit_det.mp (posDef_of_posDef_le PosDef.one h1_le_C).isUnit
  have hBinv : B⁻¹ = S⁻¹ * C⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc B * (S⁻¹ * C⁻¹ * S⁻¹)
        = S * C * (S * S⁻¹) * C⁻¹ * S⁻¹ := by rw [hB_eq]; simp only [Matrix.mul_assoc]
      _ = S * (C * C⁻¹) * S⁻¹ := by rw [S.mul_nonsing_inv hS_unit, Matrix.mul_one]; simp [mul_assoc]
      _ = 1 := by rw [C.mul_nonsing_inv hC_unit, Matrix.mul_one, S.mul_nonsing_inv hS_unit]
  have hAinv : A⁻¹ = S⁻¹ * 1 * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_one, ← hS_sq]
    calc (S * S) * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.mul_nonsing_inv hS_unit, Matrix.mul_one, S.mul_nonsing_inv hS_unit]
  rw [Matrix.le_iff, hAinv, hBinv]
  have hdiff : S⁻¹ * 1 * S⁻¹ - S⁻¹ * C⁻¹ * S⁻¹ = S⁻¹ * (1 - C⁻¹) * (S⁻¹)ᴴ := by
    rw [hSinv_herm.eq, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact (Matrix.le_iff.mp hCinv_le_one).mul_mul_conjTranspose_same _

/-- Monotonicity of inverse Mahalanobis forms: if $A \succ 0$ and $A \preceq B$, then
$\|v\|_{B^{-1}}^2 \le \|v\|_{A^{-1}}^2$. -/
theorem mahalanobisSq_inv_le_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : A ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq B⁻¹ v ≤ mahalanobisSq A⁻¹ v :=
  mahalanobisSq_mono (inv_le_inv_of_posDef_le hA hAB) v

end MatrixGeometry

/-! ### Self-normalized martingale sums and conditional variance supremum -/

section MartingaleProcesses

/-- Vector-valued martingale partial sum $S_t(\omega) = \sum_{k=1}^t W_k(\omega) X_k(\omega)$
in $\mathbb{R}^d$. -/
def martingaleSum {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Icc 1 t, W k ω • X k ω

/-- Empirical design covariance matrix $V_t(\omega) = \sum_{k=1}^t X_k(\omega) X_k(\omega)^\top$
in $\mathbb{R}^{d \times d}$. -/
def designCov {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ Finset.Icc 1 t, vecOuter (X k ω)

lemma martingaleSum_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    martingaleSum X W t ω = ∑ k ∈ Finset.Icc 1 t, W k ω • X k ω := rfl

lemma designCov_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    designCov X t ω = ∑ k ∈ Finset.Icc 1 t, vecOuter (X k ω) := rfl

@[simp]
lemma martingaleSum_zero {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → ℝ) (ω : Ω) : martingaleSum X W 0 ω = 0 := by simp [martingaleSum]

lemma martingaleSum_succ {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    martingaleSum X W (t + 1) ω = martingaleSum X W t ω + W (t + 1) ω • X (t + 1) ω := by
  simp only [martingaleSum]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

@[simp]
lemma designCov_zero {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    designCov X 0 ω = 0 := by simp [designCov]

lemma designCov_succ {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    designCov X (t + 1) ω = designCov X t ω + vecOuter (X (t + 1) ω) := by
  simp only [designCov]; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

lemma isHermitian_designCov {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : (designCov X t ω).IsHermitian :=
  (posSemidef_sum _ fun k _ ↦ posSemidef_vecOuter (X k ω)).isHermitian

lemma isSymm_designCov {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : (designCov X t ω).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_designCov X t ω)

lemma posSemidef_designCov {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : (designCov X t ω).PosSemidef :=
  posSemidef_sum _ fun k _ ↦ posSemidef_vecOuter (X k ω)

lemma mahalanobisSq_designCov {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (lam : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (designCov X t ω) lam = ∑ k ∈ Finset.Icc 1 t, ⟪lam, X k ω⟫ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [designCov_succ, mahalanobisSq_add_left, ih, mahalanobisSq_vecOuter,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

private lemma continuous_vecOuter {d : ℕ} :
    Continuous (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_matrix fun i j ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- If $X_k$ is $\mathcal{F}_{k-1}$-strongly measurable and $W_k$ is $\mathcal{F}_k$-strongly
measurable for every $k \ge 1$, then $S_t$ is strongly adapted to $\mathcal{F}$. -/
theorem stronglyAdapted_martingaleSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) :
    StronglyAdapted ℱ (martingaleSum X W) := by
  intro t
  change StronglyMeasurable[ℱ t] (fun ω ↦ ∑ k ∈ Finset.Icc 1 t, W k ω • X k ω)
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact ((hW k hk.1).mono (ℱ.mono hk.2)).smul ((hX k hk.1).mono (ℱ.mono (by omega)))

/-- If $X_k$ is $\mathcal{F}_{k-1}$-strongly measurable and $W_k$ is $\mathcal{F}_k$-strongly
measurable for every $k \ge 1$, then $S_t$ is adapted to $\mathcal{F}$. -/
theorem adapted_martingaleSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) :
    Adapted ℱ (martingaleSum X W) :=
  (stronglyAdapted_martingaleSum hX hW).adapted

/-- If $X_k$ is $\mathcal{F}_{k-1}$-strongly measurable for every $k \ge 1$, then $V_t$ is
strongly adapted to $\mathcal{F}$. -/
theorem stronglyAdapted_designCov {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) :
    StronglyAdapted ℱ (designCov X) := by
  intro t
  change StronglyMeasurable[ℱ t] (fun ω ↦ ∑ k ∈ Finset.Icc 1 t, vecOuter (X k ω))
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact continuous_vecOuter.comp_stronglyMeasurable ((hX k hk.1).mono (ℱ.mono (by omega)))

/-- If $X_k$ is $\mathcal{F}_{k-1}$-strongly measurable for every $k \ge 1$, then $V_t$ is
adapted to $\mathcal{F}$. -/
theorem adapted_designCov {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) :
    Adapted ℱ (designCov X) := by
  open scoped Matrix.Norms.L2Operator in exact (stronglyAdapted_designCov hX).adapted

/-- Measurability of the stopped martingale sum $S_\tau$ with respect to $\mathcal{F}_\tau$. -/
theorem measurable_stoppedValue_martingaleSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (stoppedValue (martingaleSum X W) τ) :=
  measurable_stoppedValue
    (stronglyAdapted_martingaleSum hX hW).isStronglyProgressive_of_discrete hτ

/-- Strong measurability of the stopped martingale sum $S_\tau$ in the ambient space. -/
theorem stronglyMeasurable_stoppedValue_martingaleSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (hτ : IsStoppingTime ℱ τ) :
    StronglyMeasurable (stoppedValue (martingaleSum X W) τ) :=
  ((measurable_stoppedValue_martingaleSum hX hW hτ).mono
    hτ.measurableSpace_le le_rfl).stronglyMeasurable

/-- Measurability of the stopped design covariance $V_\tau$ with respect to $\mathcal{F}_\tau$. -/
theorem measurable_stoppedValue_designCov {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (stoppedValue (designCov X) τ) := by
  open scoped Matrix.Norms.L2Operator in
  exact measurable_stoppedValue
    (stronglyAdapted_designCov hX).isStronglyProgressive_of_discrete hτ

/-- Strong measurability of the stopped design covariance $V_\tau$ in the ambient space. -/
theorem stronglyMeasurable_stoppedValue_designCov {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hτ : IsStoppingTime ℱ τ) :
    StronglyMeasurable (stoppedValue (designCov X) τ) := by
  open scoped Matrix.Norms.L2Operator in
  exact ((measurable_stoppedValue_designCov hX hτ).mono
    hτ.measurableSpace_le le_rfl).stronglyMeasurable

/-- Almost-sure boundedness $|W_k| \le B_W$ on a probability space implies `MemLp (W k) 2 μ`. -/
theorem memLp_two_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} {B_W : ℝ} (hW_meas : StronglyMeasurable W)
    (hW_bdd : ∀ᵐ ω ∂μ, |W ω| ≤ B_W) : MemLp W 2 μ := by
  refine MemLp.of_bound hW_meas.aestronglyMeasurable B_W ?_
  filter_upwards [hW_bdd] with ω hω; rwa [Real.norm_eq_abs]

/-- Almost-sure Loewner boundedness $X_k X_k^\top \preceq B_X^2$ for positive definite $B_X$ on a
probability space implies `MemLp (X k) 2 μ`. -/
theorem memLp_two_of_vecOuter_ae_le_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {B_X : Matrix (Fin d) (Fin d) ℝ} (hBX : B_X.PosDef) (hX_meas : StronglyMeasurable X)
    (hX_bdd : (fun ω ↦ vecOuter (X ω)) ≤ᵐ[μ] fun _ ↦ B_X ^ 2) : MemLp X 2 μ := by
  refine MemLp.of_bound hX_meas.aestronglyMeasurable √(B_X * B_X).trace ?_
  have hsq : B_X ^ 2 = B_X * B_X := sq B_X
  have hBX_psd : (B_X * B_X).PosSemidef := hsq ▸ hBX.posSemidef.pow 2
  filter_upwards [hX_bdd] with ω hω
  have hsub_psd : (B_X * B_X - vecOuter (X ω)).PosSemidef := hsq ▸ Matrix.le_iff.mp hω
  have htr_le : ‖X ω‖ ^ 2 ≤ (B_X * B_X).trace := by
    have h0 : 0 ≤ (B_X * B_X).trace := hBX_psd.trace_nonneg
    have h1 : 0 ≤ (B_X * B_X - vecOuter (X ω)).trace := hsub_psd.trace_nonneg
    rw [Matrix.trace_sub, trace_vecOuter] at h1; linarith [h0, h1]
  exact Real.le_sqrt_of_sq_le htr_le

/-- Conditional variance supremum
$\sigma_{\mathrm{var}}^2 = \sup_{k \ge 1} \mathrm{ess\,sup}_\omega\,
\mathbb{E}[W_k^2 \mid \mathcal{F}_{k-1}](\omega)$. -/
noncomputable def condVarSup {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) : ℝ :=
  (⨆ k : {k : ℕ // 1 ≤ k},
    essSup (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) μ).toReal

/-- Tilted conditional variance proxy
$\sigma_{\mathrm{var},\varepsilon}^2 = (1 - \varepsilon)^{-1} \sigma_{\mathrm{var}}^2$. -/
noncomputable def tiltedCondVarSup {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (ε : ℝ) : ℝ :=
  (1 - ε)⁻¹ * condVarSup ℱ μ W

lemma condVarSup_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) :
    condVarSup ℱ μ W =
      (⨆ k : {k : ℕ // 1 ≤ k},
        essSup (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) μ).toReal :=
  rfl

lemma tiltedCondVarSup_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (ε : ℝ) :
    tiltedCondVarSup ℱ μ W ε = (1 - ε)⁻¹ * condVarSup ℱ μ W := rfl

lemma condVarSup_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) : 0 ≤ condVarSup ℱ μ W :=
  ENNReal.toReal_nonneg

lemma tiltedCondVarSup_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) {ε : ℝ} (hε : ε < 1) :
    0 ≤ tiltedCondVarSup ℱ μ W ε :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hε.le)) (condVarSup_nonneg ℱ μ W)

private lemma iSup_essSup_condExp_sq_le_ofReal {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {W : ℕ → Ω → ℝ} {v : ℝ}
    (hbound : ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ v) :
    (⨆ k : {k : ℕ // 1 ≤ k},
      essSup (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | ℱ (k.1 - 1)] ω)) μ) ≤
      ENNReal.ofReal v := by
  refine iSup_le fun k ↦ essSup_le_of_ae_le _ ?_
  filter_upwards [hbound k.1 k.2] with ω hω using ENNReal.ofReal_le_ofReal hω

/-- Any uniform almost-sure upper bound $v \ge 0$ on $\mathbb{E}[W_k^2 \mid \mathcal{F}_{k-1}]$
for all $k \ge 1$ bounds `condVarSup ℱ μ W`. -/
theorem condVarSup_le_of_forall_ae_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {W : ℕ → Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hbound : ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ v) :
    condVarSup ℱ μ W ≤ v :=
  ENNReal.toReal_le_of_le_ofReal hv (iSup_essSup_condExp_sq_le_ofReal hbound)

private lemma condExp_sq_ae_le_sq_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} {B_W : ℝ}
    (hBW : 0 ≤ B_W) (hW_bdd : ∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) :
    ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ B_W ^ 2 := by
  intro k hk
  by_cases hint : Integrable (fun ω ↦ (W k ω) ^ 2) μ
  · have hle : (fun ω ↦ (W k ω) ^ 2) ≤ᵐ[μ] fun _ ↦ B_W ^ 2 := by
      filter_upwards [hW_bdd k hk] with ω hω using sq_le_sq.mpr (by rwa [abs_of_nonneg hBW])
    exact (condExp_mono hint (integrable_const _) hle).trans
      (Eventually.of_forall fun ω ↦ by rw [condExp_const (ℱ.le _)])
  · rw [condExp_of_not_integrable hint]; exact Eventually.of_forall fun _ ↦ sq_nonneg B_W

/-- Under almost-sure boundedness $|W_k| \le B_W$ on a finite measure space,
$\sigma_{\mathrm{var}}^2 \le B_W^2$. -/
theorem condVarSup_le_sq_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} {B_W : ℝ}
    (hBW : 0 ≤ B_W) (hW_bdd : ∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) :
    condVarSup ℱ μ W ≤ B_W ^ 2 :=
  condVarSup_le_of_forall_ae_le (sq_nonneg B_W) (condExp_sq_ae_le_sq_of_ae_abs_le hBW hW_bdd)

/-- When the conditional variances $\mathbb{E}[W_k^2 \mid \mathcal{F}_{k-1}]$ admit a finite
uniform almost-sure upper bound, every $\mathbb{E}[W_k^2 \mid \mathcal{F}_{k-1}]$ is almost surely
bounded by $\sigma_{\mathrm{var}}^2$. -/
theorem condExp_sq_ae_le_condVarSup {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {W : ℕ → Ω → ℝ}
    (hbdd : ∃ v ≥ 0, ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ v) :
    ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ condVarSup ℱ μ W := by
  obtain ⟨v, _, hv⟩ := hbdd
  have htop : (⨆ j : {j : ℕ // 1 ≤ j},
      essSup (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W j.1 ω') ^ 2 | ℱ (j.1 - 1)] ω)) μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_essSup_condExp_sq_le_ofReal hv)
  intro k hk
  let jk : {j : ℕ // 1 ≤ j} := ⟨k, hk⟩
  have h1 := ENNReal.ae_le_essSup (μ := μ)
    (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W jk.1 ω') ^ 2 | ℱ (jk.1 - 1)] ω))
  have h2 := le_iSup (fun j : {j : ℕ // 1 ≤ j} ↦
    essSup (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (W j.1 ω') ^ 2 | ℱ (j.1 - 1)] ω)) μ) jk
  have hnonneg : 0 ≤ᵐ[μ] μ[fun ω' ↦ (W k ω') ^ 2 | ℱ (k - 1)] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ sq_nonneg _)
  filter_upwards [h1, hnonneg] with ω hω hω0
  have hle := hω.trans h2
  rwa [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle

/-- Specialization of `condExp_sq_ae_le_condVarSup` under almost-sure uniform boundedness
$|W_k| \le B_W$. -/
theorem condExp_sq_ae_le_condVarSup_of_ae_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {W : ℕ → Ω → ℝ} {B_W : ℝ}
    (hBW : 0 ≤ B_W) (hW_bdd : ∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) :
    ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ condVarSup ℱ μ W :=
  condExp_sq_ae_le_condVarSup ⟨B_W ^ 2, sq_nonneg B_W, condExp_sq_ae_le_sq_of_ae_abs_le hBW hW_bdd⟩

/-- Degenerate-variance characterization: if $\sigma_{\mathrm{var}}^2 = 0$ and each $W_k$
($k \ge 1$) is square-integrable with uniformly bounded conditional variances, then $W_k = 0$
almost surely for every $k \ge 1$. -/
theorem ae_eq_zero_of_condVarSup_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ}
    (hW_L2 : ∀ k ≥ 1, MemLp (W k) 2 μ)
    (hbdd : ∃ v ≥ 0, ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ v)
    (hzero : condVarSup ℱ μ W = 0) :
    ∀ k ≥ 1, W k =ᵐ[μ] 0 := by
  have hle := condExp_sq_ae_le_condVarSup hbdd
  intro k hk
  have hcond_le : μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] 0 :=
    (hle k hk).mono fun _ hω ↦ by simpa [hzero] using hω
  have hcond_eq : μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] =ᵐ[μ] 0 :=
    EventuallyLE.antisymm hcond_le (condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _))
  have hint_zero : ∫ ω, (W k ω) ^ 2 ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le (k - 1)), integral_congr_ae hcond_eq]; simp
  have hsq_zero : (fun ω ↦ (W k ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hW_L2 k hk).integrable_sq).mp hint_zero
  exact hsq_zero.mono fun _ hω ↦ sq_eq_zero_iff.mp hω

/-- If $\sigma_{\mathrm{var}}^2 = 0$, the stopped martingale sum $S_\tau$ vanishes almost surely
for any random time $\tau$. -/
theorem stoppedValue_martingaleSum_ae_eq_zero_of_condVarSup_eq_zero {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {W : ℕ → Ω → ℝ} (τ : Ω → WithTop ℕ)
    (hW_L2 : ∀ k ≥ 1, MemLp (W k) 2 μ)
    (hbdd : ∃ v ≥ 0, ∀ k ≥ 1, μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ v)
    (hzero : condVarSup ℱ μ W = 0) :
    stoppedValue (martingaleSum X W) τ =ᵐ[μ] 0 := by
  have hW0 : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k → W k ω = 0 := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · exact (ae_eq_zero_of_condVarSup_eq_zero hW_L2 hbdd hzero k hk).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [hW0] with ω hω
  simp only [stoppedValue, martingaleSum, Pi.zero_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [hω k (Finset.mem_Icc.mp hk).1, zero_smul]

end MartingaleProcesses

/-! ### Self-normalized quadratic process and numerical inequalities -/

section QuadraticProcess

/-- The self-normalized quadratic process
$Z(\lambda) = \langle \lambda, s\rangle - \frac{1}{2}\|\lambda\|_A^2$. -/
noncomputable def selfNormQuadForm {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪lam, s⟫ - 2⁻¹ * mahalanobisSq A lam

lemma selfNormQuadForm_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (lam : EuclideanSpace ℝ (Fin d)) :
    selfNormQuadForm s A lam = ⟪lam, s⟫ - 2⁻¹ * mahalanobisSq A lam := rfl

@[simp]
lemma selfNormQuadForm_zero_right {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) : selfNormQuadForm s A 0 = 0 := by simp [selfNormQuadForm]

/-- Unregularized completion of the square: for positive definite $A$,
$\langle \lambda, s\rangle - \frac{1}{2}\|\lambda\|_A^2 =
\frac{1}{2}\|s\|_{A^{-1}}^2 - \frac{1}{2}\|\lambda - A^{-1} s\|_A^2$. -/
theorem selfNormQuadForm_eq_sub_mahalanobisSq {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (lam : EuclideanSpace ℝ (Fin d)) :
    selfNormQuadForm s A lam =
      2⁻¹ * mahalanobisSq A⁻¹ s - 2⁻¹ * mahalanobisSq A (lam - A⁻¹.toEuclideanLin s) := by
  have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hAAinv : A.toEuclideanLin (A⁻¹.toEuclideanLin s) = s := by
    rw [← toEuclideanLin_mul_apply, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit)]
    ext i; simp
  have hexp : mahalanobisSq A (lam - A⁻¹.toEuclideanLin s) =
      mahalanobisSq A lam - 2 * ⟪lam, s⟫ + mahalanobisSq A⁻¹ s := by
    calc mahalanobisSq A (lam - A⁻¹.toEuclideanLin s)
        = mahalanobisSq A lam - ⟪lam, A.toEuclideanLin (A⁻¹.toEuclideanLin s)⟫ -
            ⟪A⁻¹.toEuclideanLin s, A.toEuclideanLin lam⟫ +
            mahalanobisSq A (A⁻¹.toEuclideanLin s) := by
          simp only [mahalanobisSq, map_sub, inner_sub_left, inner_sub_right]; ring
      _ = mahalanobisSq A lam - 2 * ⟪lam, s⟫ + mahalanobisSq A⁻¹ s := by
          have hcross : ⟪A⁻¹.toEuclideanLin s, A.toEuclideanLin lam⟫ = ⟪lam, s⟫ := by
            rw [real_inner_comm, inner_toEuclideanLin_symm hA_symm, hAAinv]
          rw [hAAinv, hcross, mahalanobisSq_inv_mul_self hA]; ring
  rw [selfNormQuadForm, hexp]; ring

/-- Regularized completion of the square: for symmetric $A$, $\Gamma$ with $A + \Gamma \succ 0$
(even when $A$ itself is singular),
$Z(\lambda) = \frac{1}{2}(\|s\|_{(A+\Gamma)^{-1}}^2 -
\|\lambda - (A+\Gamma)^{-1} s\|_{A+\Gamma}^2 + \|\lambda\|_\Gamma^2)$. -/
theorem selfNormQuadForm_eq_reg {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    {A Γ : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hΓ : Γ.IsSymm)
    (hAΓ : (A + Γ).PosDef) (lam : EuclideanSpace ℝ (Fin d)) :
    selfNormQuadForm s A lam =
      2⁻¹ * (mahalanobisSq (A + Γ)⁻¹ s -
        mahalanobisSq (A + Γ) (lam - (A + Γ)⁻¹.toEuclideanLin s) +
        mahalanobisSq Γ lam) := by
  have hsymm : (A + Γ).IsSymm := hA.add hΓ
  have h1 := selfNormQuadForm_eq_sub_mahalanobisSq s hAΓ lam
  have hquad : mahalanobisSq (A + Γ).transpose lam = mahalanobisSq A lam + mahalanobisSq Γ lam := by
    rw [hsymm.eq, mahalanobisSq_add_left]
  rw [hsymm.eq] at hquad
  simp only [selfNormQuadForm] at h1 ⊢; linarith

/-- Equivalence between the unregularized and $\Gamma$-regularized Mahalanobis completions of the
square when $A \succ 0$ and $A + \Gamma \succ 0$. -/
theorem mahalanobisSq_inv_sub_eq_reg {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    {A Γ : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hΓ : Γ.IsSymm)
    (hAΓ : (A + Γ).PosDef) (lam : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq A⁻¹ s - mahalanobisSq A (lam - A⁻¹.toEuclideanLin s) =
      mahalanobisSq (A + Γ)⁻¹ s -
        mahalanobisSq (A + Γ) (lam - (A + Γ)⁻¹.toEuclideanLin s) +
        mahalanobisSq Γ lam := by
  have h1 := selfNormQuadForm_eq_sub_mahalanobisSq s hA lam
  have h2 := selfNormQuadForm_eq_reg s (isHermitian_iff_isSymm.mp hA.isHermitian) hΓ hAΓ lam
  linarith

/-- Quadratic upper bound $(1 + \alpha)^2 / (1 + 2\alpha) \le 1 + \alpha^2$ for $\alpha \ge 0$. -/
theorem div_one_add_two_mul_le_one_add_sq {α : ℝ} (hα : 0 ≤ α) :
    (1 + α) ^ 2 / (1 + 2 * α) ≤ 1 + α ^ 2 := by
  rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg α]

/-- Linear upper bound $(1 + \alpha)^2 / (1 + 2\alpha) \le 1 + \alpha / 2$ for $\alpha \ge 0$. -/
theorem div_one_add_two_mul_le_one_add_half {α : ℝ} (hα : 0 ≤ α) :
    (1 + α) ^ 2 / (1 + 2 * α) ≤ 1 + α / 2 := by
  rw [div_le_iff₀ (by positivity)]; linarith

/-- Combined upper bound $(1 + \alpha)^2 / (1 + 2\alpha) \le \min(1 + \alpha^2, 1 + \alpha / 2)$
for $\alpha \ge 0$. -/
theorem div_one_add_two_mul_le_min {α : ℝ} (hα : 0 ≤ α) :
    (1 + α) ^ 2 / (1 + 2 * α) ≤ min (1 + α ^ 2) (1 + α / 2) :=
  le_min (div_one_add_two_mul_le_one_add_sq hα) (div_one_add_two_mul_le_one_add_half hα)

/-- Monotonicity of $\alpha \mapsto (1 + \alpha)^2 / (1 + 2\alpha)$ on $[0, \infty)$. -/
theorem monotoneOn_div_one_add_two_mul :
    MonotoneOn (fun α : ℝ ↦ (1 + α) ^ 2 / (1 + 2 * α)) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hident : (1 + b) ^ 2 * (1 + 2 * a) - (1 + a) ^ 2 * (1 + 2 * b) =
      (b - a) * (a + b + 2 * a * b) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ a + b + 2 * a * b)]

end QuadraticProcess

/-! ### PAC-Bayesian deviation bound -/

section PacBayes

/-- If $\mathrm{d}_{\mathrm{KL}}(\rho, \pi) < \infty$ and $\pi(\Lambda^c) = 0$, then
$\rho(\Lambda^c) = 0$. -/
private lemma measure_compl_eq_zero_of_klDiv_ne_top {α : Type*} [MeasurableSpace α]
    {ρ π : Measure α}
    (hkl : klDiv ρ π ≠ ⊤) {Λ : Set α} (hπ : π Λᶜ = 0) : ρ Λᶜ = 0 :=
  (klDiv_ne_top_iff.mp hkl).1 hπ

/-- Lintegral PAC-Bayesian deviation event: if
$\int \exp(Z(\lambda, \omega))\,\mathrm{d}\mu(\omega) \le 1$ for all $\lambda \in \Lambda$ and
$\pi(\Lambda^c) = 0$, then for every $u \ge 0$ there is a measurable event $E$ of probability at
least $1 - e^{-u}$ on which every probability measure $\rho$ with finite KL divergence to $\pi$ and
$\rho$-integrable $Z(\cdot, \omega)$ satisfies $\rho(\Lambda^c) = 0$ and
$\int Z(\lambda, \omega)\,\mathrm{d}\rho(\lambda) \le \mathrm{d}_{\mathrm{KL}}(\rho, \pi) + u$. -/
theorem pacBayes_deviation_event_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ)
    {Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hZ : Measurable (Function.uncurry Z))
    (hmgf : ∀ lam ∈ Λ, ∫⁻ ω, ENNReal.ofReal (Real.exp (Z lam ω)) ∂μ ≤ 1)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (hπ : π Λᶜ = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        klDiv ρ π ≠ ⊤ → Integrable (fun lam ↦ Z lam ω) ρ →
          ρ Λᶜ = 0 ∧ ∫ lam, Z lam ω ∂ρ ≤ (klDiv ρ π).toReal + u := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ lam, ENNReal.ofReal (Real.exp (Z lam ω)) ∂π
  have hswap : Measurable (Function.uncurry fun ω lam ↦ ENNReal.ofReal (Real.exp (Z lam ω))) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hZ)).comp measurable_swap
  have hg_meas : Measurable g := hswap.lintegral_prod_right'
  have hg_lintegral : ∫⁻ ω, g ω ∂μ ≤ 1 := by
    dsimp [g]
    rw [lintegral_lintegral_swap hswap.aemeasurable, ← lintegral_add_compl _ hΛ,
      setLIntegral_measure_zero _ _ hπ, add_zero]
    calc ∫⁻ lam in Λ, ∫⁻ ω, ENNReal.ofReal (Real.exp (Z lam ω)) ∂μ ∂π
        ≤ ∫⁻ _ in Λ, (1 : ℝ≥0∞) ∂π := setLIntegral_mono_ae' hΛ (Eventually.of_forall hmgf)
      _ ≤ 1 := by simp [prob_le_one]
  let E : Set Ω := {ω | g ω ≤ ENNReal.ofReal (Real.exp u)}
  have hE_meas : MeasurableSet E := measurableSet_le hg_meas measurable_const
  have hexp_ge_one : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hEc_bound : μ Eᶜ ≤ ENNReal.ofReal (Real.exp (-u)) := by
    have hsub : Eᶜ ⊆ {ω | ENNReal.ofReal (Real.exp u) ≤ g ω} := fun ω hω ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hg_meas.aemeasurable
      (ENNReal.ofReal (Real.exp u))
    have h1 : ENNReal.ofReal (Real.exp u) * μ Eᶜ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmarkov.trans hg_lintegral)
    calc μ Eᶜ = ENNReal.ofReal (Real.exp (-u)) * (ENNReal.ofReal (Real.exp u) * μ Eᶜ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos (-u)).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-u)) * 1 := mul_le_mul_of_nonneg_left h1 zero_le
      _ = ENNReal.ofReal (Real.exp (-u)) := mul_one _
  have hE_prob : 1 - Real.exp (-u) ≤ μ.real E := by
    have hsum : μ.real E + μ.real Eᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := μ) hE_meas
    have hEc_real : μ.real Eᶜ ≤ Real.exp (-u) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos (-u)).le hEc_bound
    linarith [hexp_ge_one]
  refine ⟨E, hE_meas, hE_prob, fun ω hω ρ hρ hkl hZ_int ↦ ?_⟩
  refine ⟨measure_compl_eq_zero_of_klDiv_ne_top hkl hπ, ?_⟩
  have hZω_meas : Measurable (fun lam ↦ Z lam ω) :=
    hZ.comp (measurable_id.prodMk measurable_const)
  have hexp_int : Integrable (fun lam ↦ Real.exp (Z lam ω)) π :=
    ⟨(Real.measurable_exp.comp hZω_meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (lt_of_le_of_lt hω ENNReal.ofReal_lt_top)⟩
  have hint_eq : ENNReal.ofReal (∫ lam, Real.exp (Z lam ω) ∂π) = g ω :=
    ofReal_integral_eq_lintegral_ofReal hexp_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hint_le : ∫ lam, Real.exp (Z lam ω) ∂π ≤ Real.exp u :=
    (ENNReal.ofReal_le_ofReal_iff (lt_of_lt_of_le zero_lt_one hexp_ge_one).le).mp
      (hint_eq ▸ hω)
  have hlog_le : Real.log (∫ lam, Real.exp (Z lam ω) ∂π) ≤ u :=
    (Real.log_le_log (integral_exp_pos hexp_int) hint_le).trans_eq (Real.log_exp u)
  have hdv_real : ∫ lam, Z lam ω ∂ρ - Real.log (∫ lam, Real.exp (Z lam ω) ∂π) ≤
      (klDiv ρ π).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ) (ν := π) hZ_int hexp_int)
  linarith

/-- Bochner-integral MGF bounds $\mathbb{E}[\exp Z(\lambda)] \le 1$ imply the Lebesgue-integral
bound $\int^- \mathrm{ofReal}(\exp Z(\lambda)) \le 1$. -/
lemma lintegral_ofReal_exp_le_one_of_integral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ ∧ ∫ ω, Real.exp (f ω) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ ≤ 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.1
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hf.2

/-- PAC-Bayesian deviation event: given a measurable family $Z(\lambda, \omega)$ with
$\mathbb{E}[\exp Z(\lambda)] \le 1$ for every $\lambda \in \Lambda$ and a prior $\pi$ supported on
$\Lambda$, for every $u \ge 0$ there exists a measurable event $E$ of probability at least
$1 - e^{-u}$ on which every posterior $\rho$ with $\mathrm{d}_{\mathrm{KL}}(\rho, \pi) < \infty$
and integrable $Z(\cdot, \omega)$ satisfies $\rho(\Lambda^c) = 0$ and
$\int Z(\lambda, \omega)\,\mathrm{d}\rho(\lambda) \le \mathrm{d}_{\mathrm{KL}}(\rho, \pi) + u$. -/
theorem pacBayes_deviation_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ)
    {Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hZ : Measurable (Function.uncurry Z))
    (hmgf : ∀ lam ∈ Λ, Integrable (fun ω ↦ Real.exp (Z lam ω)) μ ∧
      ∫ ω, Real.exp (Z lam ω) ∂μ ≤ 1)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (hπ : π Λᶜ = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        klDiv ρ π ≠ ⊤ → Integrable (fun lam ↦ Z lam ω) ρ →
          ρ Λᶜ = 0 ∧ ∫ lam, Z lam ω ∂ρ ≤ (klDiv ρ π).toReal + u :=
  pacBayes_deviation_event_of_lintegral μ hΛ hZ
    (fun lam hlam ↦ lintegral_ofReal_exp_le_one_of_integral_le_one (hmgf lam hlam)) π hπ hu

/-- PAC-Bayesian deviation bound: if $\mathbb{E}[\exp Z(\lambda)] \le 1$ for every
$\lambda \in \Lambda$ and $\pi(\Lambda^c) = 0$, then with probability at least $1 - e^{-u}$,
simultaneously for all probability measures $\rho$ with finite KL divergence to $\pi$ and
integrable $Z(\cdot, \omega)$,
$\int Z(\lambda, \omega)\,\mathrm{d}\rho(\lambda) \le \mathrm{d}_{\mathrm{KL}}(\rho, \pi) + u$. -/
theorem pacBayes_deviation_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ)
    {Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hZ : Measurable (Function.uncurry Z))
    (hmgf : ∀ lam ∈ Λ, Integrable (fun ω ↦ Real.exp (Z lam ω)) μ ∧
      ∫ ω, Real.exp (Z lam ω) ∂μ ≤ 1)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (hπ : π Λᶜ = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ μ.real {ω |
      ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        klDiv ρ π ≠ ⊤ → Integrable (fun lam ↦ Z lam ω) ρ →
          ∫ lam, Z lam ω ∂ρ ≤ (klDiv ρ π).toReal + u} := by
  obtain ⟨E, _, hE_prob, hE⟩ := pacBayes_deviation_event μ hΛ hZ hmgf π hπ hu
  refine hE_prob.trans (measureReal_mono ?_)
  intro ω hω ρ hρ hkl hint
  exact (hE ω hω ρ hkl hint).2

end PacBayes

end Papers.arxiv_2412_20949
