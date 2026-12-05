module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
arXiv:2406.16814 (v1), https://arxiv.org/abs/2406.16814. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Heavy-Ball Method for Linear Ill-Posed Problems: Core Infrastructure

Foundational operator, algorithmic, variational, and probabilistic infrastructure for the
stochastic heavy-ball method applied to finite systems of linear ill-posed equations
$A_i x = y_i$ ($i = 1, \dots, p$).

## Main declarations

- **Bundled operators and adjoints**: `Papers.arxiv_2406_16814.bundledOp`,
  `Papers.arxiv_2406_16814.bundledOp_adjoint_apply`,
  `Papers.arxiv_2406_16814.bundledOp_adjoint_residual`,
  `Papers.arxiv_2406_16814.banachAdjoint`,
  `Papers.arxiv_2406_16814.bundledBanachAdjoint`,
  `Papers.arxiv_2406_16814.bundledBanachAdjoint_apply`,
  `Papers.arxiv_2406_16814.bundledBanachAdjoint_residual`.
- **Noise, step-size margins, and momentum coefficients**:
  `Papers.arxiv_2406_16814.totalNoise`,
  `Papers.arxiv_2406_16814.maxStep`, `Papers.arxiv_2406_16814.stepMargin`,
  `Papers.arxiv_2406_16814.mul_norm_sq_lt_one_iff_lt_inv`,
  `Papers.arxiv_2406_16814.shbAlpha`, `Papers.arxiv_2406_16814.shbBeta`.
- **$x_0$-minimal norm solutions**: `Papers.arxiv_2406_16814.IsMinimalNormSolution`,
  `Papers.arxiv_2406_16814.IsMinimalNormSolution.eq`,
  `Papers.arxiv_2406_16814.existsUnique_isMinimalNormSolution`,
  `Papers.arxiv_2406_16814.isMinimalNormSolution_iff_sub_mem_ker_orthogonal`,
  `Papers.arxiv_2406_16814.ker_bundledOp_orthogonal_eq_closure_range_adjoint`,
  `Papers.arxiv_2406_16814.IsMinimalNormSolution.exists_approx_adjoint_range`.
- **Stochastic heavy-ball iterations and equivalent representations**:
  `Papers.arxiv_2406_16814.shbIter`, `Papers.arxiv_2406_16814.shbAuxZ`,
  `Papers.arxiv_2406_16814.shbIter_succ_eq_moving_avg`,
  `Papers.arxiv_2406_16814.shbAuxZ_sub_shbIter`, `Papers.arxiv_2406_16814.shbDualSeq`,
  `Papers.arxiv_2406_16814.shbDualU`,
  `Papers.arxiv_2406_16814.shbIter_eq_add_adjoint_shbDualSeq`,
  `Papers.arxiv_2406_16814.shbDualU_succ_apply`,
  `Papers.arxiv_2406_16814.shbDiscrepancyStep`,
  `Papers.arxiv_2406_16814.shbDiscrepancyIter`.
- **Uniform i.i.d. index process, natural filtration, and finite-prefix expectation calculus**:
  `Papers.arxiv_2406_16814.IsUniformIIDSeq`,
  `Papers.arxiv_2406_16814.shbFiltration`, `Papers.arxiv_2406_16814.shbPrefix`,
  `Papers.arxiv_2406_16814.twoStepFromPrefix`,
  `Papers.arxiv_2406_16814.shbIterFromPrefix`,
  `Papers.arxiv_2406_16814.shbAuxZFromPrefix`,
  `Papers.arxiv_2406_16814.shbDualSeqFromPrefix`,
  `Papers.arxiv_2406_16814.shbDualUFromPrefix`,
  `Papers.arxiv_2406_16814.integrable_comp_shbPrefix_idx`,
  `Papers.arxiv_2406_16814.condExp_comp_shbPrefix_idx`,
  `Papers.arxiv_2406_16814.integral_comp_shbPrefix_idx`,
  `Papers.arxiv_2406_16814.samplePathMeasure`,
  `Papers.arxiv_2406_16814.samplePathIdx`,
  `Papers.arxiv_2406_16814.isUniformIIDSeq_samplePathMeasure`.

## Source correspondence

Formalizes the foundational setup of Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
`arXiv:2406.16814v1` (`main-2024.tex`):
- Section 1: bundled product operator $A : X \to Y_1 \times \dots \times Y_p$, Hilbert adjoint
  decomposition, total noise level $\delta$, momentum weights $\alpha_n = 1/(n+2)$ and
  $\beta_n = n/(n+2)$, and $x_0$-minimal norm solutions.
- Section 2 (`\label{alg:SHB}`, lines 295–349, 493–536, 710–720, 904–916):
  Algorithm 1, natural filtration $\{\mathcal{F}_n\}$, moving-average auxiliary sequence $\{z_n\}$,
  dual representation $x_n = x_0 + A^* \lambda_n$ and $\{u_n\}$, orthogonal-complement density
  approximation $x^\dagger - x_0 \in \mathrm{Null}(A)^\perp = \overline{\mathrm{Ran}(A^*)}$, and
  discrepancy-principle step rule.
- Section 3 (`\label{SHB.B2}`, lines 928–986): Banach-to-Hilbert adjoint operators
  $A_i^* : Y_i \to X^*$ and $A^* : Y \to X^*$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16814

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Bundled Linear System -/

section BundledOp
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Bundled continuous linear operator $A : X \to \bigoplus_{i=1}^p Y_i$ (equipped with the
$\ell^2$ product norm) sending $x$ to $(A_1 x, \dots, A_p x)$. -/
noncomputable def bundledOp (A : ∀ i : Fin p, X →L[ℝ] Y i) : X →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi A)
theorem bundledOp_def (A : ∀ i : Fin p, X →L[ℝ] Y i) :
    bundledOp A = (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi A) := by rfl

/-- Evaluation of `bundledOp A` as an explicit `WithLp.toLp 2` tuple. -/
theorem bundledOp_apply_eq_toLp (A : ∀ i : Fin p, X →L[ℝ] Y i) (x : X) :
    bundledOp A x = WithLp.toLp 2 (fun i ↦ A i x) := by rfl
@[simp, grind =] theorem bundledOp_apply (A : ∀ i : Fin p, X →L[ℝ] Y i) (x : X) (i : Fin p) :
    bundledOp A x i = A i x := by rfl

/-- Equivalence between $A x = y$ in `PiLp 2 Y` and $A_i x = y_i$ for all $i$. -/
theorem bundledOp_eq_toLp_iff (A : ∀ i : Fin p, X →L[ℝ] Y i) (x : X) (y : ∀ i : Fin p, Y i) :
    bundledOp A x = WithLp.toLp 2 y ↔ ∀ i, A i x = y i :=
  ⟨fun h i ↦ by simpa using congr_arg (fun v : PiLp 2 Y ↦ v i) h, fun h ↦ PiLp.ext fun i ↦ h i⟩
/-- Kernel membership characterization $x \in \ker A \iff \forall i,\, A_i x = 0$. -/
@[grind =] theorem mem_ker_bundledOp_iff (A : ∀ i : Fin p, X →L[ℝ] Y i) (x : X) :
    x ∈ LinearMap.ker (bundledOp A).toLinearMap ↔ ∀ i, A i x = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h i ↦ by simpa using congr_arg (fun v : PiLp 2 Y ↦ v i) h,
    fun h ↦ PiLp.ext fun i ↦ by simp [h i]⟩

/-- Squared $\ell^2$ norm identity $\|A x\|^2 = \sum_{i=1}^p \|A_i x\|^2$ for `bundledOp`. -/
theorem norm_bundledOp_apply_sq (A : ∀ i : Fin p, X →L[ℝ] Y i) (x : X) :
    ‖bundledOp A x‖ ^ 2 = ∑ i, ‖A i x‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]

/-- Each component operator $A_i$ has operator norm bounded by $\|A\|$. -/
theorem norm_component_le_norm_bundledOp (A : ∀ i : Fin p, X →L[ℝ] Y i) (i : Fin p) :
    ‖A i‖ ≤ ‖bundledOp A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (A i) (norm_nonneg (bundledOp A)) fun x ↦ ?_
  have hsq : ‖A i x‖ ^ 2 ≤ (‖bundledOp A‖ * ‖x‖) ^ 2 := calc
    ‖A i x‖ ^ 2 ≤ ∑ j, ‖A j x‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A j x‖) (Finset.mem_univ i)
    _ = ‖bundledOp A x‖ ^ 2 := (norm_bundledOp_apply_sq A x).symm
    _ ≤ (‖bundledOp A‖ * ‖x‖) ^ 2 := by gcongr; exact (bundledOp A).le_opNorm x
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- The squared operator norm of `bundledOp A` is bounded by $\sum_{i=1}^p \|A_i\|^2$. -/
theorem norm_bundledOp_sq_le_sum_norm_sq (A : ∀ i : Fin p, X →L[ℝ] Y i) :
    ‖bundledOp A‖ ^ 2 ≤ ∑ i, ‖A i‖ ^ 2 := by
  have hbound : ‖bundledOp A‖ ≤ √(∑ i, ‖A i‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound (bundledOp A) (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsum : ‖bundledOp A x‖ ^ 2 ≤ (√(∑ i, ‖A i‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [norm_bundledOp_apply_sq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖A i‖), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]; gcongr; exact (A i).le_opNorm x
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsum)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hbound |>.trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖A i‖))
end BundledOp

/-! ### Hilbert Space Adjoint of the Bundled Operator -/

section HilbertAdjoint
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- On real Hilbert spaces, the adjoint of `bundledOp A` evaluates as
$A^* v = \sum_{i=1}^p A_i^* v_i$. -/
@[simp, grind =] theorem bundledOp_adjoint_apply (A : ∀ i : Fin p, X →L[ℝ] Y i) (v : PiLp 2 Y) :
    (bundledOp A).adjoint v = ∑ i, (A i).adjoint (v i) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bundledOp_apply, (A i).adjoint_inner_left]

/-- Decomposition $A^*(A x - y) = \sum_{i=1}^p A_i^*(A_i x - y_i)$ of the normal residual on
Hilbert spaces. -/
theorem bundledOp_adjoint_residual (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) (x : X) :
    (bundledOp A).adjoint (bundledOp A x - WithLp.toLp 2 y) =
      ∑ i, (A i).adjoint (A i x - y i) := by simp
/-- Action of `(bundledOp A).adjoint` on a single-coordinate vector `PiLp.single 2 i u`. -/
@[grind =]
theorem bundledOp_adjoint_single (A : ∀ i : Fin p, X →L[ℝ] Y i) (i : Fin p) (u : Y i) :
    (bundledOp A).adjoint (PiLp.single 2 i u) = (A i).adjoint u := by
  rw [bundledOp_adjoint_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [PiLp.single_eq_of_ne 2 hji, map_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
end HilbertAdjoint

/-! ### Banach-to-Hilbert Adjoint Operators -/

section BanachAdjoint
variable {p : ℕ} {X H : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

/-- Adjoint $T^* : H \to X^*$ of a continuous linear operator $T : X \to H$ from a real normed
space $X$ into a real inner product space $H$, characterized by
$(T^* h)(x) = \langle h, T x \rangle_H$. -/
noncomputable def banachAdjoint (T : X →L[ℝ] H) : H →L[ℝ] StrongDual ℝ X :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (innerSL ℝ h).comp T
      map_add' := fun h₁ h₂ ↦ by ext x; simp
      map_smul' := fun c h ↦ by ext x; simp }
    ‖T‖
    fun h ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ calc
      ‖⟪h, T x⟫_ℝ‖ ≤ ‖h‖ * ‖T x‖ := norm_inner_le_norm h (T x)
      _ ≤ ‖h‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ * ‖h‖ * ‖x‖ := by ring
theorem banachAdjoint_def (T : X →L[ℝ] H) (h : H) :
    banachAdjoint T h = (innerSL ℝ h).comp T := by rfl
@[simp, grind =] theorem banachAdjoint_apply_apply (T : X →L[ℝ] H) (h : H) (x : X) :
    banachAdjoint T h x = ⟪h, T x⟫_ℝ := by rfl

/-- Symmetry of the real inner-product pairing: $(T^* h)(x) = \langle T x, h \rangle_H$. -/
theorem banachAdjoint_apply_apply_comm (T : X →L[ℝ] H) (h : H) (x : X) :
    banachAdjoint T h x = ⟪T x, h⟫_ℝ := by rw [banachAdjoint_apply_apply, real_inner_comm]

/-- The Banach-to-Hilbert adjoint satisfies $\|T^*\| \le \|T\|$. -/
theorem norm_banachAdjoint_le (T : X →L[ℝ] H) : ‖banachAdjoint T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Pointwise operator norm bound $\|T^* h\|_{X^*} \le \|T\| \, \|h\|_H$. -/
theorem norm_banachAdjoint_apply_le (T : X →L[ℝ] H) (h : H) :
    ‖banachAdjoint T h‖ ≤ ‖T‖ * ‖h‖ := calc
  ‖banachAdjoint T h‖ ≤ ‖banachAdjoint T‖ * ‖h‖ := (banachAdjoint T).le_opNorm h
  _ ≤ ‖T‖ * ‖h‖ := by gcongr; exact norm_banachAdjoint_le T

/-- Isometric property $\|T^*\| = \|T\|$ of `banachAdjoint`. -/
@[simp] theorem norm_banachAdjoint (T : X →L[ℝ] H) : ‖banachAdjoint T‖ = ‖T‖ := by
  refine le_antisymm (norm_banachAdjoint_le T) ?_
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (banachAdjoint T)) fun x ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | hpos
  · rw [← h0]; positivity
  · have hsq : ‖T x‖ * ‖T x‖ ≤ (‖banachAdjoint T‖ * ‖x‖) * ‖T x‖ := calc
      ‖T x‖ * ‖T x‖ = ⟪T x, T x⟫_ℝ := by rw [real_inner_self_eq_norm_mul_norm]
      _ = banachAdjoint T (T x) x := (banachAdjoint_apply_apply T (T x) x).symm
      _ ≤ ‖banachAdjoint T (T x) x‖ := le_abs_self _
      _ ≤ ‖banachAdjoint T (T x)‖ * ‖x‖ := (banachAdjoint T (T x)).le_opNorm x
      _ ≤ (‖banachAdjoint T‖ * ‖T x‖) * ‖x‖ := by gcongr; exact (banachAdjoint T).le_opNorm (T x)
      _ = (‖banachAdjoint T‖ * ‖x‖) * ‖T x‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- Bundled Banach-to-Hilbert adjoint $A^* : \bigoplus_{i=1}^p Y_i \to X^*$ of a family of
operators $A_i : X \to Y_i$. -/
noncomputable def bundledBanachAdjoint (A : ∀ i : Fin p, X →L[ℝ] Y i) :
    PiLp 2 Y →L[ℝ] StrongDual ℝ X :=
  banachAdjoint (bundledOp A)
theorem bundledBanachAdjoint_def (A : ∀ i : Fin p, X →L[ℝ] Y i) :
    bundledBanachAdjoint A = banachAdjoint (bundledOp A) := by rfl

/-- Componentwise decomposition $A^* v = \sum_{i=1}^p A_i^* v_i$ in $X^*$. -/
@[simp, grind =] theorem bundledBanachAdjoint_apply (A : ∀ i : Fin p, X →L[ℝ] Y i) (v : PiLp 2 Y) :
    bundledBanachAdjoint A v = ∑ i, banachAdjoint (A i) (v i) := by
  ext x; simp [bundledBanachAdjoint_def, PiLp.inner_apply]

/-- Normal residual decomposition $A^*(A x - y) = \sum_{i=1}^p A_i^*(A_i x - y_i)$ in $X^*$. -/
theorem bundledBanachAdjoint_residual (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (x : X) :
    bundledBanachAdjoint A (bundledOp A x - WithLp.toLp 2 y) =
      ∑ i, banachAdjoint (A i) (A i x - y i) := by simp
/-- Action of `bundledBanachAdjoint A` on a single-coordinate vector `PiLp.single 2 i u`. -/
@[grind =]
theorem bundledBanachAdjoint_single (A : ∀ i : Fin p, X →L[ℝ] Y i) (i : Fin p) (u : Y i) :
    bundledBanachAdjoint A (PiLp.single 2 i u) = banachAdjoint (A i) u := by
  rw [bundledBanachAdjoint_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [PiLp.single_eq_of_ne 2 hji, map_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
end BanachAdjoint

/-! ### Total Noise Level, Step-Size Constants, and Momentum Weights -/

section Constants
variable {p : ℕ}

/-- Total $\ell^2$ noise level $\delta := \sqrt{\sum_{i=1}^p \delta_i^2}$. -/
noncomputable def totalNoise (δ : Fin p → ℝ) : ℝ := √(∑ i, (δ i) ^ 2)
theorem totalNoise_def (δ : Fin p → ℝ) : totalNoise δ = √(∑ i, (δ i) ^ 2) := by rfl
@[simp] theorem totalNoise_nonneg (δ : Fin p → ℝ) : 0 ≤ totalNoise δ := Real.sqrt_nonneg _
@[simp, grind =] theorem sq_totalNoise (δ : Fin p → ℝ) : totalNoise δ ^ 2 = ∑ i, (δ i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (δ i))
@[simp] theorem totalNoise_zero : totalNoise (0 : Fin p → ℝ) = 0 := by simp [totalNoise_def]

/-- Maximum step size $\bar{\eta} := \max_{1 \le i \le p} \eta_i$ for a nonempty system. -/
noncomputable def maxStep [NeZero p] (η : Fin p → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty η
theorem maxStep_def [NeZero p] (η : Fin p → ℝ) :
    maxStep η = Finset.univ.sup' Finset.univ_nonempty η := by rfl

/-- Every component step size $\eta_i$ is bounded above by `maxStep η`. -/
theorem le_maxStep [NeZero p] (η : Fin p → ℝ) (i : Fin p) : η i ≤ maxStep η :=
  Finset.le_sup' η (Finset.mem_univ i)
@[simp, grind =]
theorem maxStep_lt_iff [NeZero p] {η : Fin p → ℝ} {c : ℝ} : maxStep η < c ↔ ∀ i, η i < c := by
  simp [maxStep_def]
@[simp, grind =]
theorem maxStep_le_iff [NeZero p] {η : Fin p → ℝ} {c : ℝ} : maxStep η ≤ c ↔ ∀ i, η i ≤ c := by
  simp [maxStep_def]

/-- `maxStep η` is strictly positive whenever all component step sizes $\eta_i$ are positive. -/
theorem maxStep_pos [NeZero p] {η : Fin p → ℝ} (hη : ∀ i, 0 < η i) : 0 < maxStep η :=
  (hη 0).trans_le (le_maxStep η 0)

/-- `maxStep η` is nonnegative whenever all component step sizes $\eta_i$ are nonnegative. -/
theorem maxStep_nonneg [NeZero p] {η : Fin p → ℝ} (hη : ∀ i, 0 ≤ η i) : 0 ≤ maxStep η :=
  (hη 0).trans (le_maxStep η 0)

section StepMargin
variable {X : Type*} {Y : Fin p → Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Step-size stability margin $c_0 := \min_{1 \le i \le p} (1 - \eta_i \|A_i\|^2)$. -/
noncomputable def stepMargin [NeZero p] (A : ∀ i : Fin p, X →L[ℝ] Y i) (η : Fin p → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 - η i * ‖A i‖ ^ 2)
theorem stepMargin_def [NeZero p] (A : ∀ i : Fin p, X →L[ℝ] Y i) (η : Fin p → ℝ) :
    stepMargin A η = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 - η i * ‖A i‖ ^ 2) := by
  rfl

/-- `stepMargin A η` is a uniform lower bound on $1 - \eta_i \|A_i\|^2$. -/
theorem stepMargin_le [NeZero p] (A : ∀ i : Fin p, X →L[ℝ] Y i) (η : Fin p → ℝ) (i : Fin p) :
    stepMargin A η ≤ 1 - η i * ‖A i‖ ^ 2 :=
  Finset.inf'_le (fun j ↦ 1 - η j * ‖A j‖ ^ 2) (Finset.mem_univ i)

/-- Positivity of `stepMargin A η` when $\eta_i \|A_i\|^2 < 1$ for every $i$. -/
theorem stepMargin_pos [NeZero p] {A : ∀ i : Fin p, X →L[ℝ] Y i} {η : Fin p → ℝ}
    (hη : ∀ i, η i * ‖A i‖ ^ 2 < 1) : 0 < stepMargin A η := by
  rw [stepMargin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ by linarith [hη i]

/-- Nonnegativity of `stepMargin A η` when $\eta_i \|A_i\|^2 \le 1$ for every $i$. -/
theorem stepMargin_nonneg [NeZero p] {A : ∀ i : Fin p, X →L[ℝ] Y i} {η : Fin p → ℝ}
    (hη : ∀ i, η i * ‖A i‖ ^ 2 ≤ 1) : 0 ≤ stepMargin A η := by
  rw [stepMargin_def, Finset.le_inf'_iff]; exact fun i _ ↦ by linarith [hη i]
end StepMargin

section NormStepEquiv
variable {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- For nonzero $A_i$, $\eta_i \|A_i\|^2 < 1$ is equivalent to $\eta_i < 1 / \|A_i\|^2$. -/
theorem mul_norm_sq_lt_one_iff_lt_inv {A : ∀ i : Fin p, X →L[ℝ] Y i} {η : Fin p → ℝ} {i : Fin p}
    (hAi : A i ≠ 0) : η i * ‖A i‖ ^ 2 < 1 ↔ η i < 1 / ‖A i‖ ^ 2 :=
  (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hAi))).symm

/-- For nonzero $A_i$, $\eta_i \|A_i\|^2 \le 1$ is equivalent to $\eta_i \le 1 / \|A_i\|^2$. -/
theorem mul_norm_sq_le_one_iff_le_inv {A : ∀ i : Fin p, X →L[ℝ] Y i} {η : Fin p → ℝ} {i : Fin p}
    (hAi : A i ≠ 0) : η i * ‖A i‖ ^ 2 ≤ 1 ↔ η i ≤ 1 / ‖A i‖ ^ 2 :=
  (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hAi))).symm
end NormStepEquiv

/-- Step-size weight $\alpha_n := 1 / (n + 2)$ of the stochastic heavy-ball method. -/
noncomputable def shbAlpha (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
theorem shbAlpha_def (n : ℕ) : shbAlpha n = 1 / ((n : ℝ) + 2) := by rfl

/-- Momentum weight $\beta_n := n / (n + 2)$ of the stochastic heavy-ball method. -/
noncomputable def shbBeta (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 2)
theorem shbBeta_def (n : ℕ) : shbBeta n = (n : ℝ) / ((n : ℝ) + 2) := by rfl
@[simp] theorem shbAlpha_zero : shbAlpha 0 = 1 / 2 := by norm_num [shbAlpha_def]
@[simp] theorem shbBeta_zero : shbBeta 0 = 0 := by norm_num [shbBeta_def]

/-- Strict positivity of `shbAlpha n` for every $n \in \mathbb{N}$. -/
theorem shbAlpha_pos (n : ℕ) : 0 < shbAlpha n := by rw [shbAlpha_def]; positivity

/-- Nonnegativity of `shbAlpha n` for every $n \in \mathbb{N}$. -/
theorem shbAlpha_nonneg (n : ℕ) : 0 ≤ shbAlpha n := (shbAlpha_pos n).le

/-- Nonnegativity of `shbBeta n` for every $n \in \mathbb{N}$. -/
theorem shbBeta_nonneg (n : ℕ) : 0 ≤ shbBeta n := by rw [shbBeta_def]; positivity

/-- Strict upper bound `shbBeta n < 1` for every $n \in \mathbb{N}$. -/
theorem shbBeta_lt_one (n : ℕ) : shbBeta n < 1 := by
  rw [shbBeta_def, div_lt_one (by positivity)]; linarith

/-- Sum identity $\alpha_n + \beta_n = (n + 1) / (n + 2)$. -/
theorem shbAlpha_add_shbBeta (n : ℕ) : shbAlpha n + shbBeta n = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  rw [shbAlpha_def, shbBeta_def]; ring
theorem mul_shbAlpha (n : ℕ) : ((n : ℝ) + 2) * shbAlpha n = 1 :=
  shbAlpha_def n ▸ mul_one_div_cancel (by positivity)
theorem mul_shbBeta (n : ℕ) : ((n : ℝ) + 2) * shbBeta n = (n : ℝ) :=
  shbBeta_def n ▸ mul_div_cancel₀ (n : ℝ) (by positivity)
end Constants

/-! ### $x_0$-Minimal Norm Solutions -/

section MinimalNormDefs
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Predicate stating that $x^\dagger$ is an $x_0$-minimal norm solution of the system
$A_i x = y_i$ ($i = 1, \dots, p$): $x^\dagger$ solves all $p$ equations and minimizes $\|x - x_0\|$
over all solutions. -/
def IsMinimalNormSolution (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i)
    (x₀ xDag : X) : Prop :=
  (∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → ‖xDag - x₀‖ ≤ ‖x - x₀‖
theorem isMinimalNormSolution_def (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i)
    (x₀ xDag : X) :
    IsMinimalNormSolution A y x₀ xDag =
      ((∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → ‖xDag - x₀‖ ≤ ‖x - x₀‖) := by rfl
@[simp, grind =]
theorem isMinimalNormSolution_iff {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i}
    {x₀ xDag : X} :
    IsMinimalNormSolution A y x₀ xDag ↔
      (∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → ‖xDag - x₀‖ ≤ ‖x - x₀‖ := by rfl

/-- An $x_0$-minimal norm solution satisfies every equation $A_i x^\dagger = y_i$. -/
theorem IsMinimalNormSolution.solves {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i}
    {x₀ xDag : X} (h : IsMinimalNormSolution A y x₀ xDag) (i : Fin p) : A i xDag = y i := h.1 i

/-- An $x_0$-minimal norm solution has minimal distance to $x_0$ among all solutions. -/
theorem IsMinimalNormSolution.norm_sub_le {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i}
    {x₀ xDag x : X} (h : IsMinimalNormSolution A y x₀ xDag) (hx : ∀ i, A i x = y i) :
    ‖xDag - x₀‖ ≤ ‖x - x₀‖ := h.2 x hx
end MinimalNormDefs

section MinimalNormInner
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Uniqueness of the $x_0$-minimal norm solution in any real inner product space. -/
theorem IsMinimalNormSolution.eq {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i}
    {x₀ x₁ x₂ : X} (h₁ : IsMinimalNormSolution A y x₀ x₁)
    (h₂ : IsMinimalNormSolution A y x₀ x₂) : x₁ = x₂ := by
  let m : X := (1 / 2 : ℝ) • (x₁ + x₂)
  have hm_sol : ∀ i, A i m = y i := fun i ↦ by
    simp only [m, map_smul, map_add, h₁.solves i, h₂.solves i]
    rw [← two_smul ℝ (y i), smul_smul]; norm_num
  have hnorm_eq : ‖x₁ - x₀‖ = ‖x₂ - x₀‖ :=
    le_antisymm (h₁.norm_sub_le h₂.solves) (h₂.norm_sub_le h₁.solves)
  have hm_le : ‖x₁ - x₀‖ ≤ ‖m - x₀‖ := h₁.norm_sub_le hm_sol
  have hsum : (x₁ - x₀) + (x₂ - x₀) = (2 : ℝ) • (m - x₀) := by
    simp only [m, smul_sub, smul_add, smul_smul]; norm_num; rw [two_smul]; abel
  have hpara := parallelogram_law_with_norm ℝ (x₁ - x₀) (x₂ - x₀)
  rw [hsum, sub_sub_sub_cancel_right, norm_smul, Real.norm_ofNat, ← hnorm_eq] at hpara
  have h4 : 4 * ‖x₁ - x₀‖ ^ 2 ≤ (2 * ‖m - x₀‖) ^ 2 := by
    have hsq : ‖x₁ - x₀‖ ^ 2 ≤ ‖m - x₀‖ ^ 2 := by gcongr
    linarith
  have hzero : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
    have hpara' : (2 * ‖m - x₀‖) ^ 2 + ‖x₁ - x₂‖ ^ 2 = 4 * ‖x₁ - x₀‖ ^ 2 := by
      linear_combination hpara
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

/-- Variational characterization: $x^\dagger$ is the $x_0$-minimal norm solution of $A_i x = y_i$
if and only if $x^\dagger$ solves the system and $x^\dagger - x_0 \in (\ker A)^\perp$. -/
theorem isMinimalNormSolution_iff_sub_mem_ker_orthogonal
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i} {x₀ xDag : X} :
    IsMinimalNormSolution A y x₀ xDag ↔
      (∀ i, A i xDag = y i) ∧ xDag - x₀ ∈ (LinearMap.ker (bundledOp A).toLinearMap)ᗮ := by
  rw [isMinimalNormSolution_iff]
  refine and_congr_right fun hsol ↦ ?_
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hmin w hw
    rw [mem_ker_bundledOp_iff] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      let t : ℝ := ⟪xDag - x₀, w⟫_ℝ / ‖w‖ ^ 2
      have hx_sol : ∀ i, A i (xDag - t • w) = y i := fun i ↦ by
        simp [map_sub, map_smul, hsol i, hw i]
      have hle : ‖xDag - x₀‖ ^ 2 ≤ ‖(xDag - t • w) - x₀‖ ^ 2 := by
        gcongr; exact hmin (xDag - t • w) hx_sol
      have hexp : ‖(xDag - t • w) - x₀‖ ^ 2 =
          ‖xDag - x₀‖ ^ 2 - 2 * t * ⟪xDag - x₀, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
        rw [sub_right_comm xDag (t • w) x₀, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [hexp] at hle
      have hsq_nonpos : (⟪xDag - x₀, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 ≤ 0 := by
        have hcalc : 2 * t * ⟪xDag - x₀, w⟫_ℝ - t ^ 2 * ‖w‖ ^ 2 =
            (⟪xDag - x₀, w⟫_ℝ) ^ 2 / ‖w‖ ^ 2 := by dsimp [t]; field_simp [hwnorm.ne']; ring
        linarith
      exact sq_eq_zero_iff.mp <| (div_eq_zero_iff.mp
        (le_antisymm hsq_nonpos (div_nonneg (sq_nonneg _) hwnorm.le))).resolve_right hwnorm.ne'
  · intro horth x hx
    have hmem : x - xDag ∈ LinearMap.ker (bundledOp A).toLinearMap :=
      (mem_ker_bundledOp_iff A _).mpr fun i ↦ by simp [map_sub, hx i, hsol i]
    have hsq : ‖xDag - x₀‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
      rw [show x - x₀ = (xDag - x₀) + (x - xDag) by abel, norm_add_sq_real, horth (x - xDag) hmem]
      nlinarith [sq_nonneg ‖x - xDag‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
end MinimalNormInner

section MinimalNormComplete
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Existence and uniqueness of the $x_0$-minimal norm solution on a real Hilbert space $X$
whenever the linear system $A_i x = y_i$ is consistent. -/
theorem existsUnique_isMinimalNormSolution
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i} (x₀ : X)
    (hcons : ∃ x, ∀ i, A i x = y i) :
    ∃! xDag, IsMinimalNormSolution A y x₀ xDag := by
  obtain ⟨xSol, hxSol⟩ := hcons
  let K : Submodule ℝ X := LinearMap.ker (bundledOp A).toLinearMap
  have hK_complete : CompleteSpace K := (bundledOp A).isClosed_ker.completeSpace_coe
  let xDag : X := xSol - K.starProjection (xSol - x₀)
  have hxDag : IsMinimalNormSolution A y x₀ xDag := by
    rw [isMinimalNormSolution_iff_sub_mem_ker_orthogonal]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hzero : A i (K.starProjection (xSol - x₀)) = 0 :=
        (mem_ker_bundledOp_iff A _).mp (K.starProjection_apply_mem (xSol - x₀)) i
      rw [show xDag = xSol - K.starProjection (xSol - x₀) from rfl, map_sub, hxSol i, hzero,
        sub_zero]
    · rw [show xDag - x₀ = (xSol - x₀) - K.starProjection (xSol - x₀) from
        sub_right_comm xSol _ x₀]
      exact K.sub_starProjection_mem_orthogonal (xSol - x₀)
  exact ⟨xDag, hxDag, fun z hz ↦ hz.eq hxDag⟩

/-- Orthogonal complement identity $(\ker A)^\perp = \overline{\mathrm{Ran}(A^*)}$ for `bundledOp`
between real Hilbert spaces. -/
theorem ker_bundledOp_orthogonal_eq_closure_range_adjoint
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    (A : ∀ i : Fin p, X →L[ℝ] Y i) :
    (LinearMap.ker (bundledOp A).toLinearMap)ᗮ =
      (LinearMap.range (bundledOp A).adjoint.toLinearMap).topologicalClosure :=
  (bundledOp A).orthogonal_ker

/-- Dense source-condition approximation: if $x^\dagger$ is the $x_0$-minimal norm solution, then
for every $\varepsilon > 0$ there exist $\hat{x}_0 \in X$ and $\hat{\lambda} \in
\bigoplus_{i=1}^p Y_i$ with $\|x_0 - \hat{x}_0\| < \varepsilon$ and
$x^\dagger - \hat{x}_0 = A^* \hat{\lambda}$. -/
theorem IsMinimalNormSolution.exists_approx_adjoint_range
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i} {x₀ xDag : X}
    (hDag : IsMinimalNormSolution A y x₀ xDag) {ε : ℝ} (hε : 0 < ε) :
    ∃ (xHat₀ : X) (lamHat : PiLp 2 Y),
      ‖x₀ - xHat₀‖ < ε ∧ xDag - xHat₀ = (bundledOp A).adjoint lamHat := by
  have hmem : xDag - x₀ ∈
      (LinearMap.range (bundledOp A).adjoint.toLinearMap).topologicalClosure := by
    rw [← ker_bundledOp_orthogonal_eq_closure_range_adjoint A]
    exact (isMinimalNormSolution_iff_sub_mem_ker_orthogonal.mp hDag).2
  obtain ⟨w, ⟨lamHat, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨xDag - (bundledOp A).adjoint lamHat, lamHat, ?_, by abel⟩
  have hsub : x₀ - (xDag - (bundledOp A).adjoint lamHat) =
      (bundledOp A).adjoint lamHat - (xDag - x₀) := by abel
  rwa [hsub, ← dist_eq_norm, dist_comm]
end MinimalNormComplete

/-! ### Stochastic Heavy-Ball Iterations and Equivalent Formulations -/

section Iterations
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ : X)
  (idx : ℕ → Ω → Fin p)

private noncomputable def shbIterPair : ℕ → Ω → X × X
  | 0, _ => (x₀, x₀)
  | n + 1, ω =>
    let cur := (shbIterPair n ω).1
    let prev := (shbIterPair n ω).2
    let i := idx n ω
    (cur - (shbAlpha n * η i) • (A i).adjoint (A i cur - y i) + shbBeta n • (cur - prev), cur)

/-- Stochastic heavy-ball iterate sequence $x_n(\omega)$ initialized at $x_{-1} = x_0$ and driven
by the index sequence `idx` with data `y` and step sizes `η`. -/
noncomputable def shbIter (n : ℕ) (ω : Ω) : X := (shbIterPair A y η x₀ idx n ω).1
private theorem shbIterPair_snd (n : ℕ) (ω : Ω) :
    (shbIterPair A y η x₀ idx n ω).2 = shbIter A y η x₀ idx (n - 1) ω := by cases n <;> rfl
@[simp, grind =] theorem shbIter_zero (ω : Ω) : shbIter A y η x₀ idx 0 ω = x₀ := by rfl

/-- Two-step stochastic heavy-ball recursion
$x_{n+1} = x_n - \alpha_n \eta_{i_n} A_{i_n}^*(A_{i_n} x_n - y_{i_n}) + \beta_n (x_n - x_{n-1})$
with $x_{-1} = x_0$ (realized at $n = 0$ via `(0 : ℕ) - 1 = 0`). -/
theorem shbIter_succ (n : ℕ) (ω : Ω) :
    shbIter A y η x₀ idx (n + 1) ω =
      shbIter A y η x₀ idx n ω -
        (shbAlpha n * η (idx n ω)) •
          (A (idx n ω)).adjoint (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω)) +
        shbBeta n • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
  change (shbIterPair A y η x₀ idx (n + 1) ω).1 = _
  simp only [shbIterPair, shbIterPair_snd]; rfl

/-- Moving-average auxiliary sequence $z_n(\omega)$ initialized at $z_0 = x_0$ with update
$z_{n+1} = z_n - \eta_{i_n} A_{i_n}^*(A_{i_n} x_n - y_{i_n})$. -/
noncomputable def shbAuxZ : ℕ → Ω → X
  | 0, _ => x₀
  | n + 1, ω =>
    shbAuxZ n ω -
      η (idx n ω) • (A (idx n ω)).adjoint (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω))
@[simp, grind =] theorem shbAuxZ_zero (ω : Ω) : shbAuxZ A y η x₀ idx 0 ω = x₀ := by rfl

/-- One-step recursion $z_{n+1} = z_n - \eta_{i_n} A_{i_n}^*(A_{i_n} x_n - y_{i_n})$ for
`shbAuxZ`. -/
theorem shbAuxZ_succ (n : ℕ) (ω : Ω) :
    shbAuxZ A y η x₀ idx (n + 1) ω =
      shbAuxZ A y η x₀ idx n ω -
        η (idx n ω) •
          (A (idx n ω)).adjoint (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω)) := by rfl

omit [CompleteSpace X] in
private theorem shbMovingAvg_step {x cur prev z g : X} {n : ℕ}
    (hz : z - cur = (n : ℝ) • (cur - prev))
    (hx : x = cur - shbAlpha n • g + shbBeta n • (cur - prev)) :
    x = (((n : ℝ) + 1) / ((n : ℝ) + 2)) • cur + (1 / ((n : ℝ) + 2)) • (z - g) ∧
      (z - g) - x = ((n : ℝ) + 1) • (x - cur) := by
  have hz' : z = cur + (n : ℝ) • (cur - prev) := sub_eq_iff_eq_add'.mp hz
  have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hmul : ((n : ℝ) + 2) • x = ((n : ℝ) + 1) • cur + (z - g) := by
    rw [hx, hz', smul_add, smul_sub, smul_smul, smul_smul, mul_shbAlpha, mul_shbBeta, one_smul,
      show ((n : ℝ) + 2) = ((n : ℝ) + 1) + 1 by ring, add_smul, one_smul]
    abel
  refine ⟨(smul_right_inj hne).mp ?_, ?_⟩
  · rw [hmul, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_one_div_cancel hne,
      one_smul]
  · rw [show ((n : ℝ) + 2) = 1 + ((n : ℝ) + 1) by ring, add_smul, one_smul] at hmul
    rw [eq_sub_of_add_eq' hmul.symm, smul_sub]; abel

/-- Momentum difference identity $z_n - x_n = n (x_n - x_{n-1})$ connecting `shbAuxZ` and
`shbIter`. -/
theorem shbAuxZ_sub_shbIter (n : ℕ) (ω : Ω) :
    shbAuxZ A y η x₀ idx n ω - shbIter A y η x₀ idx n ω =
      (n : ℝ) • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : shbIter A y η x₀ idx (n + 1) ω =
        shbIter A y η x₀ idx n ω -
          shbAlpha n • (η (idx n ω) •
            (A (idx n ω)).adjoint (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω))) +
          shbBeta n • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
      rw [shbIter_succ, mul_smul]
    simpa [shbAuxZ_succ, Nat.cast_add, Nat.cast_one] using (shbMovingAvg_step ih hx).2

/-- Explicit expression $z_n = x_n + n (x_n - x_{n-1})$ for `shbAuxZ`. -/
theorem shbAuxZ_eq_add_smul_sub (n : ℕ) (ω : Ω) :
    shbAuxZ A y η x₀ idx n ω =
      shbIter A y η x₀ idx n ω +
        (n : ℝ) • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) :=
  sub_eq_iff_eq_add'.mp (shbAuxZ_sub_shbIter A y η x₀ idx n ω)

/-- Iterate moving-average formulation $x_{n+1} = \frac{n+1}{n+2} x_n + \frac{1}{n+2} z_{n+1}$
of the stochastic heavy-ball method. -/
theorem shbIter_succ_eq_moving_avg (n : ℕ) (ω : Ω) :
    shbIter A y η x₀ idx (n + 1) ω =
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) • shbIter A y η x₀ idx n ω +
        (1 / ((n : ℝ) + 2)) • shbAuxZ A y η x₀ idx (n + 1) ω := by
  have hx : shbIter A y η x₀ idx (n + 1) ω =
      shbIter A y η x₀ idx n ω -
        shbAlpha n • (η (idx n ω) •
          (A (idx n ω)).adjoint (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω))) +
        shbBeta n • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
    rw [shbIter_succ, mul_smul]
  exact (shbMovingAvg_step (shbAuxZ_sub_shbIter A y η x₀ idx n ω) hx).1

/-! #### Dual Sequence Representation -/

private noncomputable def shbDualPair : ℕ → Ω → PiLp 2 Y × PiLp 2 Y
  | 0, _ => (0, 0)
  | n + 1, ω =>
    let cur := (shbDualPair n ω).1
    let prev := (shbDualPair n ω).2
    let i := idx n ω
    let xn := shbIter A y η x₀ idx n ω
    (cur + shbBeta n • (cur - prev) - (shbAlpha n * η i) • PiLp.single 2 i (A i xn - y i), cur)

/-- Dual sequence $\lambda_n(\omega) \in \bigoplus_{i=1}^p Y_i$ initialized at
$\lambda_{-1} = \lambda_0 = 0$ such that $x_n = x_0 + A^* \lambda_n$. -/
noncomputable def shbDualSeq (n : ℕ) (ω : Ω) : PiLp 2 Y := (shbDualPair A y η x₀ idx n ω).1
private theorem shbDualPair_snd (n : ℕ) (ω : Ω) :
    (shbDualPair A y η x₀ idx n ω).2 = shbDualSeq A y η x₀ idx (n - 1) ω := by cases n <;> rfl
@[simp, grind =] theorem shbDualSeq_zero (ω : Ω) : shbDualSeq A y η x₀ idx 0 ω = 0 := by rfl

/-- Vector update formula for `shbDualSeq` in `PiLp 2 Y`. -/
theorem shbDualSeq_succ (n : ℕ) (ω : Ω) :
    shbDualSeq A y η x₀ idx (n + 1) ω =
      shbDualSeq A y η x₀ idx n ω +
        shbBeta n • (shbDualSeq A y η x₀ idx n ω - shbDualSeq A y η x₀ idx (n - 1) ω) -
        (shbAlpha n * η (idx n ω)) •
          PiLp.single 2 (idx n ω)
            (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω)) := by
  change (shbDualPair A y η x₀ idx (n + 1) ω).1 = _
  simp only [shbDualPair, shbDualPair_snd]; rfl

/-- Componentwise update formula for `shbDualSeq`. -/
theorem shbDualSeq_succ_apply (n : ℕ) (ω : Ω) (i : Fin p) :
    shbDualSeq A y η x₀ idx (n + 1) ω i =
      if i = idx n ω then
        shbDualSeq A y η x₀ idx n ω i +
          shbBeta n • (shbDualSeq A y η x₀ idx n ω i - shbDualSeq A y η x₀ idx (n - 1) ω i) -
          (shbAlpha n * η i) • (A i (shbIter A y η x₀ idx n ω) - y i)
      else
        shbDualSeq A y η x₀ idx n ω i +
          shbBeta n • (shbDualSeq A y η x₀ idx n ω i - shbDualSeq A y η x₀ idx (n - 1) ω i) := by
  rw [shbDualSeq_succ]
  by_cases h : i = idx n ω
  · subst h; simp
  · simp [h]

/-- Primal-dual representation $x_n = x_0 + A^* \lambda_n$ connecting `shbIter` and `shbDualSeq`. -/
theorem shbIter_eq_add_adjoint_shbDualSeq (n : ℕ) (ω : Ω) :
    shbIter A y η x₀ idx n ω = x₀ + (bundledOp A).adjoint (shbDualSeq A y η x₀ idx n ω) := by
  suffices ∀ k ≤ n,
      shbIter A y η x₀ idx k ω = x₀ + (bundledOp A).adjoint (shbDualSeq A y η x₀ idx k ω) from
    this n le_rfl
  induction n with
  | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · simp only [shbIter_succ, shbDualSeq_succ, map_sub, map_add, map_smul,
        bundledOp_adjoint_single, ih n le_rfl, ih (n - 1) (Nat.sub_le n 1)]
      abel_nf

/-- Dual auxiliary sequence $u_n := \lambda_n + n (\lambda_n - \lambda_{n-1})$ in `PiLp 2 Y`. -/
noncomputable def shbDualU (n : ℕ) (ω : Ω) : PiLp 2 Y :=
  shbDualSeq A y η x₀ idx n ω +
    (n : ℝ) • (shbDualSeq A y η x₀ idx n ω - shbDualSeq A y η x₀ idx (n - 1) ω)
theorem shbDualU_def (n : ℕ) (ω : Ω) :
    shbDualU A y η x₀ idx n ω =
      shbDualSeq A y η x₀ idx n ω +
        (n : ℝ) • (shbDualSeq A y η x₀ idx n ω - shbDualSeq A y η x₀ idx (n - 1) ω) := by rfl
@[simp, grind =]
theorem shbDualU_zero (ω : Ω) : shbDualU A y η x₀ idx 0 ω = 0 := by simp [shbDualU_def]

/-- Vector update formula $u_{n+1} = u_n - \eta_{i_n} e_{i_n}(A_{i_n} x_n - y_{i_n})$ for
`shbDualU`. -/
theorem shbDualU_succ (n : ℕ) (ω : Ω) :
    shbDualU A y η x₀ idx (n + 1) ω =
      shbDualU A y η x₀ idx n ω -
        η (idx n ω) •
          PiLp.single 2 (idx n ω)
            (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω)) := by
  let l1 := shbDualSeq A y η x₀ idx (n + 1) ω
  let l0 := shbDualSeq A y η x₀ idx n ω
  let lm1 := shbDualSeq A y η x₀ idx (n - 1) ω
  let s := PiLp.single 2 (idx n ω) (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω))
  have hl1 : l1 = l0 + shbBeta n • (l0 - lm1) - (shbAlpha n * η (idx n ω)) • s :=
    shbDualSeq_succ A y η x₀ idx n ω
  have hu1 : shbDualU A y η x₀ idx (n + 1) ω = ((n : ℝ) + 2) • l1 - ((n : ℝ) + 1) • l0 := by
    rw [shbDualU_def]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, l1, l0, add_smul, two_smul,
      one_smul, smul_sub]
    abel
  have hmul : ((n : ℝ) + 2) • l1 =
      ((n : ℝ) + 2) • l0 + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s := by
    rw [hl1, smul_sub, smul_add, smul_smul, smul_smul, mul_shbBeta, ← mul_assoc, mul_shbAlpha,
      one_mul]
  have hsub : ((n : ℝ) + 2) • l0 - ((n : ℝ) + 1) • l0 = l0 := by
    rw [← sub_smul]; ring_nf; exact one_smul ℝ l0
  rw [hu1, hmul]
  calc
    (((n : ℝ) + 2) • l0 + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s) - ((n : ℝ) + 1) • l0
      = (((n : ℝ) + 2) • l0 - ((n : ℝ) + 1) • l0) + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s := by
        abel
    _ = shbDualU A y η x₀ idx n ω - η (idx n ω) • s := by rw [hsub, shbDualU_def]

/-- Componentwise one-step update of `shbDualU`: the $i$-th coordinate changes only when
$i = i_n$, by subtracting $\eta_{i_n} (A_{i_n} x_n - y_{i_n})$. -/
theorem shbDualU_succ_apply (n : ℕ) (ω : Ω) (i : Fin p) :
    shbDualU A y η x₀ idx (n + 1) ω i =
      if i = idx n ω then
        shbDualU A y η x₀ idx n ω i - η i • (A i (shbIter A y η x₀ idx n ω) - y i)
      else
        shbDualU A y η x₀ idx n ω i := by
  rw [shbDualU_succ]
  by_cases h : i = idx n ω
  · subst h; simp
  · simp [h]
@[simp, grind =] theorem shbDualU_succ_apply_same (n : ℕ) (ω : Ω) :
    shbDualU A y η x₀ idx (n + 1) ω (idx n ω) =
      shbDualU A y η x₀ idx n ω (idx n ω) -
        η (idx n ω) • (A (idx n ω) (shbIter A y η x₀ idx n ω) - y (idx n ω)) := by
  simp [shbDualU_succ_apply]
theorem shbDualU_succ_apply_of_ne (n : ℕ) (ω : Ω) {i : Fin p} (hi : i ≠ idx n ω) :
    shbDualU A y η x₀ idx (n + 1) ω i = shbDualU A y η x₀ idx n ω i := by
  simp [shbDualU_succ_apply, hi]

/-- Adjoint image identity $A^* u_n = (x_n - x_0) + n (x_n - x_{n-1}) = z_n - x_0$. -/
theorem bundledOp_adjoint_shbDualU (n : ℕ) (ω : Ω) :
    (bundledOp A).adjoint (shbDualU A y η x₀ idx n ω) =
      shbIter A y η x₀ idx n ω - x₀ +
        (n : ℝ) • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
  rw [shbDualU_def, map_add, map_smul, map_sub,
    shbIter_eq_add_adjoint_shbDualSeq A y η x₀ idx n ω,
    shbIter_eq_add_adjoint_shbDualSeq A y η x₀ idx (n - 1) ω]
  abel_nf
end Iterations

/-! ### Discrepancy-Principle Adaptive Step Rule -/

section DiscrepancyPrinciple
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}

section StepDef
variable [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Discrepancy-principle adaptive step size: equals $\mu_0 / \|A_i\|^2$ when the component
residual satisfies $\|A_i x - y_i^\delta\| > \tau \delta_i$, and $0$ otherwise. -/
noncomputable def shbDiscrepancyStep (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i)
    (δ : Fin p → ℝ) (μ₀ τ : ℝ) (x : X) (i : Fin p) : ℝ :=
  @ite ℝ (τ * δ i < ‖A i x - yδ i‖) (Classical.propDecidable _) (μ₀ / ‖A i‖ ^ 2) 0
theorem shbDiscrepancyStep_def (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i)
    (δ : Fin p → ℝ) (μ₀ τ : ℝ) (x : X) (i : Fin p) :
    shbDiscrepancyStep A yδ δ μ₀ τ x i =
      @ite ℝ (τ * δ i < ‖A i x - yδ i‖) (Classical.propDecidable _) (μ₀ / ‖A i‖ ^ 2) 0 := by rfl

/-- Above the threshold $\|A_i x - y_i^\delta\| > \tau \delta_i$, `shbDiscrepancyStep` equals
$\mu_0 / \|A_i\|^2$. -/
theorem shbDiscrepancyStep_eq_of_gt {A : ∀ i : Fin p, X →L[ℝ] Y i} {yδ : ∀ i : Fin p, Y i}
    {δ : Fin p → ℝ} {μ₀ τ : ℝ} {x : X} {i : Fin p} (h : τ * δ i < ‖A i x - yδ i‖) :
    shbDiscrepancyStep A yδ δ μ₀ τ x i = μ₀ / ‖A i‖ ^ 2 := by
  classical simp [shbDiscrepancyStep_def, h]

/-- At or below the threshold $\|A_i x - y_i^\delta\| \le \tau \delta_i$, `shbDiscrepancyStep`
vanishes. -/
@[simp]
theorem shbDiscrepancyStep_eq_zero_of_le {A : ∀ i : Fin p, X →L[ℝ] Y i} {yδ : ∀ i : Fin p, Y i}
    {δ : Fin p → ℝ} {μ₀ τ : ℝ} {x : X} {i : Fin p} (h : ‖A i x - yδ i‖ ≤ τ * δ i) :
    shbDiscrepancyStep A yδ δ μ₀ τ x i = 0 := by
  classical simp [shbDiscrepancyStep_def, not_lt.mpr h]
theorem shbDiscrepancyStep_nonneg {A : ∀ i : Fin p, X →L[ℝ] Y i} {yδ : ∀ i : Fin p, Y i}
    {δ : Fin p → ℝ} {μ₀ τ : ℝ} (hμ₀ : 0 ≤ μ₀) (x : X) (i : Fin p) :
    0 ≤ shbDiscrepancyStep A yδ δ μ₀ τ x i := by
  classical rw [shbDiscrepancyStep_def]; split_ifs; exacts [by positivity, le_rfl]

/-- For $\mu_0 < 1$, the discrepancy step size always satisfies $\eta_i(x) \|A_i\|^2 < 1$. -/
theorem shbDiscrepancyStep_mul_norm_sq_lt_one {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {yδ : ∀ i : Fin p, Y i} {δ : Fin p → ℝ} {μ₀ τ : ℝ} (hμ₀_lt : μ₀ < 1) (x : X) (i : Fin p) :
    shbDiscrepancyStep A yδ δ μ₀ τ x i * ‖A i‖ ^ 2 < 1 := by
  classical
  rw [shbDiscrepancyStep_def]; split_ifs
  · by_cases h0 : ‖A i‖ ^ 2 = 0
    · simp [h0]
    · rwa [div_mul_cancel₀ _ h0]
  · simp
end StepDef

section IterDef
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (δ : Fin p → ℝ) (μ₀ τ : ℝ) (x₀ : X)
  (idx : ℕ → Ω → Fin p)

private noncomputable def shbDiscrepancyIterPair : ℕ → Ω → X × X
  | 0, _ => (x₀, x₀)
  | n + 1, ω =>
    let cur := (shbDiscrepancyIterPair n ω).1
    let prev := (shbDiscrepancyIterPair n ω).2
    let i := idx n ω
    let step := shbDiscrepancyStep A yδ δ μ₀ τ cur i
    (cur - (shbAlpha n * step) • (A i).adjoint (A i cur - yδ i) + shbBeta n • (cur - prev), cur)

/-- Stochastic heavy-ball iterate sequence incorporating `shbDiscrepancyStep`. -/
noncomputable def shbDiscrepancyIter (n : ℕ) (ω : Ω) : X :=
  (shbDiscrepancyIterPair A yδ δ μ₀ τ x₀ idx n ω).1
private theorem shbDiscrepancyIterPair_snd (n : ℕ) (ω : Ω) :
    (shbDiscrepancyIterPair A yδ δ μ₀ τ x₀ idx n ω).2 =
      shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx (n - 1) ω := by cases n <;> rfl
@[simp, grind =] theorem shbDiscrepancyIter_zero (ω : Ω) :
    shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx 0 ω = x₀ := by rfl

/-- Two-step recursion for `shbDiscrepancyIter` with adaptive step size `shbDiscrepancyStep`. -/
theorem shbDiscrepancyIter_succ (n : ℕ) (ω : Ω) :
    shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx (n + 1) ω =
      shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx n ω -
        (shbAlpha n *
            shbDiscrepancyStep A yδ δ μ₀ τ (shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx n ω)
              (idx n ω)) •
          (A (idx n ω)).adjoint
            (A (idx n ω) (shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx n ω) - yδ (idx n ω)) +
        shbBeta n •
          (shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx n ω -
            shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx (n - 1) ω) := by
  change (shbDiscrepancyIterPair A yδ δ μ₀ τ x₀ idx (n + 1) ω).1 = _
  simp only [shbDiscrepancyIterPair, shbDiscrepancyIterPair_snd]; rfl

/-- Stationarity under the discrepancy threshold: if $\|A_i x_0 - y_i^\delta\| \le \tau \delta_i$
for all $i$, then `shbDiscrepancyIter` remains fixed at $x_0$. -/
theorem shbDiscrepancyIter_eq_initial_of_forall_le
    (hstop : ∀ i, ‖A i x₀ - yδ i‖ ≤ τ * δ i) (n : ℕ) (ω : Ω) :
    shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx n ω = x₀ := by
  suffices ∀ k ≤ n, shbDiscrepancyIter A yδ δ μ₀ τ x₀ idx k ω = x₀ from this n le_rfl
  induction n with
  | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · rw [shbDiscrepancyIter_succ, ih n le_rfl, ih (n - 1) (Nat.sub_le n 1),
        shbDiscrepancyStep_eq_zero_of_le (hstop (idx n ω))]; simp
end IterDef
end DiscrepancyPrinciple

/-! ### Uniform i.i.d. Index Process, Natural Filtration, and Finite-Prefix Calculus -/

section ProbabilityFiltration
variable {p : ℕ} {Ω : Type*}

section IIDDef
variable [MeasurableSpace Ω]

/-- Predicate asserting that `idx : ℕ → Ω → Fin p` is a sequence of independent random indices,
each uniformly distributed on `Fin p` under `μ`. -/
def IsUniformIIDSeq (μ : Measure Ω) (idx : ℕ → Ω → Fin p) : Prop :=
  (∀ n, Measurable (idx n)) ∧ ProbabilityTheory.iIndepFun idx μ ∧
    ∀ n (i : Fin p), μ {ω | idx n ω = i} = ((p : ℝ≥0∞))⁻¹
theorem isUniformIIDSeq_def (μ : Measure Ω) (idx : ℕ → Ω → Fin p) :
    IsUniformIIDSeq μ idx =
      ((∀ n, Measurable (idx n)) ∧ ProbabilityTheory.iIndepFun idx μ ∧
        ∀ n (i : Fin p), μ {ω | idx n ω = i} = ((p : ℝ≥0∞))⁻¹) := by rfl
@[simp, grind =] theorem isUniformIIDSeq_iff {μ : Measure Ω} {idx : ℕ → Ω → Fin p} :
    IsUniformIIDSeq μ idx ↔
      (∀ n, Measurable (idx n)) ∧ ProbabilityTheory.iIndepFun idx μ ∧
        ∀ n (i : Fin p), μ {ω | idx n ω = i} = ((p : ℝ≥0∞))⁻¹ := by rfl
theorem IsUniformIIDSeq.measurable {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) (n : ℕ) : Measurable (idx n) := h.1 n
theorem IsUniformIIDSeq.iIndepFun {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) : ProbabilityTheory.iIndepFun idx μ := h.2.1
theorem IsUniformIIDSeq.measure_eq {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) (n : ℕ) (i : Fin p) :
    μ {ω | idx n ω = i} = ((p : ℝ≥0∞))⁻¹ := h.2.2 n i

/-- Mutual independence in `IsUniformIIDSeq μ idx` implies that `μ` is a probability measure. -/
theorem IsUniformIIDSeq.isProbabilityMeasure {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) : IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

/-- Existence of a `Fin p`-valued random variable on a probability space implies `p ≠ 0`. -/
theorem IsUniformIIDSeq.neZero {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) : NeZero p := by
  have := h.isProbabilityMeasure
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
  exact ⟨(idx 0 ω).pos.ne'⟩
theorem IsUniformIIDSeq.measureReal_eq {μ : Measure Ω} {idx : ℕ → Ω → Fin p}
    (h : IsUniformIIDSeq μ idx) (n : ℕ) (i : Fin p) :
    μ.real {ω | idx n ω = i} = 1 / (p : ℝ) := by
  rw [measureReal_def, h.measure_eq n i, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
end IIDDef

section FiltrationAndPrefix

/-- Natural filtration $\{\mathcal{F}_n\}_{n \ge 0}$ of an index sequence `idx`, generated at
level $n$ by $\{i_k : 0 \le k < n\}$ (and equal to `⊥` at $n = 0$). -/
def shbFiltration [mΩ : MeasurableSpace Ω] (idx : ℕ → Ω → Fin p) :
    MeasureTheory.Filtration ℕ mΩ where
  seq n := (⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (idx k) inferInstance) ⊓ mΩ
  mono' _ _ hmn := inf_le_inf_right mΩ <| biSup_mono fun _ hk ↦ hk.trans_le hmn
  le' _ := inf_le_right
theorem shbFiltration_def [mΩ : MeasurableSpace Ω] (idx : ℕ → Ω → Fin p) (n : ℕ) :
    shbFiltration idx n =
      (⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (idx k) inferInstance) ⊓ mΩ := by rfl
@[simp, grind =] theorem shbFiltration_zero [mΩ : MeasurableSpace Ω] (idx : ℕ → Ω → Fin p) :
    shbFiltration idx 0 = ⊥ := by simp [shbFiltration_def]

/-- When each `idx k` is measurable, `shbFiltration idx n` equals the supremum of the pullbacks
of `idx k` for $k < n$. -/
theorem shbFiltration_eq_biSup [MeasurableSpace Ω] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    shbFiltration idx n = ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (idx k) inferInstance := by
  rw [shbFiltration_def, inf_eq_left]; exact iSup₂_le fun k _ ↦ (hidx k).comap_le

/-- Finite sample-path prefix $(i_0(\omega), \dots, i_{n-1}(\omega)) \in (\mathrm{Fin}\ n \to
\mathrm{Fin}\ p)$. -/
def shbPrefix (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) : Fin n → Fin p := fun k ↦ idx k.1 ω
theorem shbPrefix_def (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    shbPrefix idx n ω = fun k ↦ idx k.1 ω := by rfl
@[simp, grind =] theorem shbPrefix_apply (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) (k : Fin n) :
    shbPrefix idx n ω k = idx k.1 ω := by rfl

/-- Truncation of a length-$n$ index prefix to its first $m$ coordinates ($m \le n$). -/
def shbPrefixTrunc {m n : ℕ} (hmn : m ≤ n) (σ : Fin n → Fin p) : Fin m → Fin p :=
  fun k ↦ σ ⟨k.1, k.2.trans_le hmn⟩
theorem shbPrefixTrunc_def {m n : ℕ} (hmn : m ≤ n) (σ : Fin n → Fin p) :
    shbPrefixTrunc hmn σ = fun k ↦ σ ⟨k.1, k.2.trans_le hmn⟩ := by rfl
@[simp, grind =]
theorem shbPrefixTrunc_shbPrefix (idx : ℕ → Ω → Fin p) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    shbPrefixTrunc hmn (shbPrefix idx n ω) = shbPrefix idx m ω := by rfl

/-- When each `idx k` is measurable, `shbPrefix idx n` is measurable with respect to
`shbFiltration idx n`. -/
theorem measurable_shbPrefix [MeasurableSpace Ω] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Measurable[shbFiltration idx n] (shbPrefix idx n) := by
  refine @Measurable.of_eval _ _ _ (shbFiltration idx n) _ (shbPrefix idx n) fun k ↦ ?_
  rw [shbFiltration_eq_biSup hidx n]
  exact Measurable.of_comap_le <| le_iSup₂ (f := fun m (_ : m < n) ↦
    MeasurableSpace.comap (idx m) inferInstance) k.1 k.2

/-- Exact pullback characterization: `shbFiltration idx n` is the $\sigma$-algebra induced by
`shbPrefix idx n` whenever all `idx k` are measurable. -/
theorem shbFiltration_eq_comap_shbPrefix [MeasurableSpace Ω] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    shbFiltration idx n = MeasurableSpace.comap (shbPrefix idx n) inferInstance := by
  refine le_antisymm ?_ (measurable_shbPrefix hidx n).comap_le
  rw [shbFiltration_eq_biSup hidx n]
  refine iSup₂_le fun k hk ↦ ?_
  have hcoord : idx k = (fun σ : Fin n → Fin p ↦ σ ⟨k, hk⟩) ∘ shbPrefix idx n := rfl
  rw [hcoord, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comap_le

/-- Any deterministic map $F : (\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to E$ into an arbitrary
topological space $E$ (requiring no separability on $E$) yields an $\mathcal{F}_n$-strongly
measurable random variable $F \circ \mathrm{shbPrefix}$. -/
theorem stronglyMeasurable_comp_shbPrefix_filtration [MeasurableSpace Ω]
    {E : Type*} [TopologicalSpace E] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) (F : (Fin n → Fin p) → E) :
    StronglyMeasurable[shbFiltration idx n] (fun ω ↦ F (shbPrefix idx n ω)) :=
  (StronglyMeasurable.of_discrete (f := F)).comp_measurable (measurable_shbPrefix hidx n)

/-- Any deterministic map $F : (\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to E$ composed with
`shbPrefix idx n` is strongly measurable on $\Omega$. -/
theorem stronglyMeasurable_comp_shbPrefix [MeasurableSpace Ω]
    {E : Type*} [TopologicalSpace E] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) (F : (Fin n → Fin p) → E) :
    StronglyMeasurable (fun ω ↦ F (shbPrefix idx n ω)) :=
  (stronglyMeasurable_comp_shbPrefix_filtration hidx n F).mono ((shbFiltration idx).le n)

/-- Any deterministic map $F : (\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to E$ into an arbitrary
normed space $E$ (even non-separable) is Bochner integrable with respect to any finite measure
$\mu$ when composed with `shbPrefix idx n`. -/
theorem integrable_comp_shbPrefix [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {idx : ℕ → Ω → Fin p}
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) (F : (Fin n → Fin p) → E) :
    Integrable (fun ω ↦ F (shbPrefix idx n ω)) μ := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun σ : Fin n → Fin p ↦ ‖F σ‖)).bddAbove
  exact Integrable.of_bound
    (stronglyMeasurable_comp_shbPrefix hidx n F).aestronglyMeasurable C
    (ae_of_all μ fun ω ↦ hC ⟨shbPrefix idx n ω, rfl⟩)
end FiltrationAndPrefix

/-! #### Deterministic Prefix Factorization of Two-Step Stochastic Iterations -/

section PrefixFactorization

private def twoStepPairFromPrefix {S : Type*} (s₀ : S) (step : ℕ → S → S → Fin p → S) :
    ∀ n : ℕ, (Fin n → Fin p) → S × S
  | 0, _ => (s₀, s₀)
  | n + 1, σ =>
    let prev := twoStepPairFromPrefix s₀ step n (fun k ↦ σ k.castSucc)
    (step n prev.1 prev.2 (σ (Fin.last n)), prev.1)

/-- Deterministic prefix evaluator for any two-step recursion initialized at `s₀ = s_{-1}` and
updated by `step n s_n s_{n-1} i_n`. -/
def twoStepFromPrefix {S : Type*} (s₀ : S) (step : ℕ → S → S → Fin p → S)
    (n : ℕ) (σ : Fin n → Fin p) : S :=
  (twoStepPairFromPrefix s₀ step n σ).1
theorem twoStepFromPrefix_def {S : Type*} (s₀ : S) (step : ℕ → S → S → Fin p → S)
    (n : ℕ) (σ : Fin n → Fin p) :
    twoStepFromPrefix s₀ step n σ =
      match n, σ with
      | 0, _ => s₀
      | k + 1, τ =>
        step k (twoStepFromPrefix s₀ step k (fun j ↦ τ j.castSucc))
          (twoStepFromPrefix s₀ step (k - 1)
            (shbPrefixTrunc (Nat.sub_le k 1) (fun j ↦ τ j.castSucc)))
          (τ (Fin.last k)) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl
@[simp, grind =] theorem twoStepFromPrefix_zero {S : Type*} (s₀ : S) (step : ℕ → S → S → Fin p → S)
    (σ : Fin 0 → Fin p) : twoStepFromPrefix s₀ step 0 σ = s₀ := by rfl
private theorem twoStepPairFromPrefix_shbPrefix {S : Type*} (s₀ : S)
    (step : ℕ → S → S → Fin p → S) (idx : ℕ → Ω → Fin p) {u : ℕ → Ω → S}
    (h0 : ∀ ω, u 0 ω = s₀)
    (hsucc : ∀ n ω, u (n + 1) ω = step n (u n ω) (u (n - 1) ω) (idx n ω)) :
    ∀ n ω, twoStepPairFromPrefix s₀ step n (shbPrefix idx n ω) = (u n ω, u (n - 1) ω)
  | 0, ω => by simp [twoStepPairFromPrefix, h0 ω]
  | n + 1, ω => by
    have hcast : (fun k : Fin n ↦ shbPrefix idx (n + 1) ω k.castSucc) = shbPrefix idx n ω := rfl
    have hlast : shbPrefix idx (n + 1) ω (Fin.last n) = idx n ω := rfl
    simp only [twoStepPairFromPrefix, hcast,
      twoStepPairFromPrefix_shbPrefix s₀ step idx h0 hsucc n ω, hlast, hsucc n ω,
      Nat.add_sub_cancel]

/-- Any sequence `u : ℕ → Ω → S` obeying `u 0 ω = s₀` and
`u (n + 1) ω = step n (u n ω) (u (n - 1) ω) (idx n ω)` factors deterministically through
`shbPrefix idx n` on arbitrary state spaces `S`. -/
theorem eq_twoStepFromPrefix_shbPrefix {S : Type*} (s₀ : S)
    (step : ℕ → S → S → Fin p → S) (idx : ℕ → Ω → Fin p) {u : ℕ → Ω → S}
    (h0 : ∀ ω, u 0 ω = s₀)
    (hsucc : ∀ n ω, u (n + 1) ω = step n (u n ω) (u (n - 1) ω) (idx n ω)) (n : ℕ) (ω : Ω) :
    u n ω = twoStepFromPrefix s₀ step n (shbPrefix idx n ω) :=
  congr_arg Prod.fst (twoStepPairFromPrefix_shbPrefix s₀ step idx h0 hsucc n ω).symm

section HilbertPrefixFactorization
variable {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ : X)

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to X$ computing `shbIter` at step $n$
from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def shbIterFromPrefix : ∀ n : ℕ, (Fin n → Fin p) → X :=
  twoStepFromPrefix x₀ fun k cur prev i ↦
    cur - (shbAlpha k * η i) • (A i).adjoint (A i cur - y i) + shbBeta k • (cur - prev)

/-- `shbIter` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem shbIter_eq_comp_shbPrefix (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    shbIter A y η x₀ idx n ω = shbIterFromPrefix A y η x₀ n (shbPrefix idx n ω) :=
  eq_twoStepFromPrefix_shbPrefix x₀ _ idx
    (shbIter_zero A y η x₀ idx) (shbIter_succ A y η x₀ idx) n ω

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to X$ computing `shbAuxZ` at step $n$
from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def shbAuxZFromPrefix (n : ℕ) (σ : Fin n → Fin p) : X :=
  shbIterFromPrefix A y η x₀ n σ +
    (n : ℝ) •
      (shbIterFromPrefix A y η x₀ n σ -
        shbIterFromPrefix A y η x₀ (n - 1) (shbPrefixTrunc (Nat.sub_le n 1) σ))

/-- `shbAuxZ` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem shbAuxZ_eq_comp_shbPrefix (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    shbAuxZ A y η x₀ idx n ω = shbAuxZFromPrefix A y η x₀ n (shbPrefix idx n ω) := by
  rw [shbAuxZ_eq_add_smul_sub, shbIter_eq_comp_shbPrefix A y η x₀ idx n ω,
    shbIter_eq_comp_shbPrefix A y η x₀ idx (n - 1) ω,
    ← shbPrefixTrunc_shbPrefix idx (Nat.sub_le n 1) ω]
  rfl

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to \mathrm{PiLp}\ 2\ Y$ computing
`shbDualSeq` at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def shbDualSeqFromPrefix (n : ℕ) (σ : Fin n → Fin p) : PiLp 2 Y :=
  (twoStepFromPrefix (x₀, (0 : PiLp 2 Y))
    (fun k cur prev i ↦
      (cur.1 - (shbAlpha k * η i) • (A i).adjoint (A i cur.1 - y i) +
          shbBeta k • (cur.1 - prev.1),
        cur.2 + shbBeta k • (cur.2 - prev.2) -
          (shbAlpha k * η i) • PiLp.single 2 i (A i cur.1 - y i))) n σ).2

/-- `shbDualSeq` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem shbDualSeq_eq_comp_shbPrefix (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    shbDualSeq A y η x₀ idx n ω = shbDualSeqFromPrefix A y η x₀ n (shbPrefix idx n ω) := by
  let u : ℕ → Ω → X × PiLp 2 Y :=
    fun k ω' ↦ (shbIter A y η x₀ idx k ω', shbDualSeq A y η x₀ idx k ω')
  have hu := eq_twoStepFromPrefix_shbPrefix (x₀, (0 : PiLp 2 Y))
    (fun k cur prev i ↦
      (cur.1 - (shbAlpha k * η i) • (A i).adjoint (A i cur.1 - y i) +
          shbBeta k • (cur.1 - prev.1),
        cur.2 + shbBeta k • (cur.2 - prev.2) -
          (shbAlpha k * η i) • PiLp.single 2 i (A i cur.1 - y i)))
    idx (u := u) (fun ω' ↦ by simp [u])
    (fun k ω' ↦ Prod.ext (shbIter_succ A y η x₀ idx k ω') (shbDualSeq_succ A y η x₀ idx k ω')) n ω
  exact congr_arg Prod.snd hu

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to \mathrm{PiLp}\ 2\ Y$ computing
`shbDualU` at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def shbDualUFromPrefix (n : ℕ) (σ : Fin n → Fin p) : PiLp 2 Y :=
  shbDualSeqFromPrefix A y η x₀ n σ +
    (n : ℝ) •
      (shbDualSeqFromPrefix A y η x₀ n σ -
        shbDualSeqFromPrefix A y η x₀ (n - 1) (shbPrefixTrunc (Nat.sub_le n 1) σ))

/-- `shbDualU` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem shbDualU_eq_comp_shbPrefix (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    shbDualU A y η x₀ idx n ω = shbDualUFromPrefix A y η x₀ n (shbPrefix idx n ω) := by
  rw [shbDualU_def, shbDualSeq_eq_comp_shbPrefix A y η x₀ idx n ω,
    shbDualSeq_eq_comp_shbPrefix A y η x₀ idx (n - 1) ω,
    ← shbPrefixTrunc_shbPrefix idx (Nat.sub_le n 1) ω]
  rfl

/-- `shbIter` at step $n$ is $\mathcal{F}_n$-strongly measurable on any real Hilbert space $X$. -/
theorem stronglyMeasurable_shbIter_filtration [MeasurableSpace Ω]
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    StronglyMeasurable[shbFiltration idx n] (shbIter A y η x₀ idx n) := by
  rw [funext (shbIter_eq_comp_shbPrefix A y η x₀ idx n)]
  exact stronglyMeasurable_comp_shbPrefix_filtration hidx n _

/-- `shbIter` at step $n$ is Bochner integrable on any finite measure space. -/
theorem integrable_shbIter [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (shbIter A y η x₀ idx n) μ := by
  rw [funext (shbIter_eq_comp_shbPrefix A y η x₀ idx n)]
  exact integrable_comp_shbPrefix hidx n _

/-- Squared error $\|x_n(\omega) - x\|^2$ of `shbIter` is integrable on any finite measure space. -/
theorem integrable_norm_shbIter_sub_sq [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (x : X) {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦ ‖shbIter A y η x₀ idx n ω - x‖ ^ 2) μ := by
  have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx n
    (fun σ ↦ ‖shbIterFromPrefix A y η x₀ n σ - x‖ ^ 2)
  simpa only [← shbIter_eq_comp_shbPrefix] using h

/-- Squared error $\|z_n(\omega) - x\|^2$ of `shbAuxZ` is integrable on any finite measure space. -/
theorem integrable_norm_shbAuxZ_sub_sq [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (x : X) {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦ ‖shbAuxZ A y η x₀ idx n ω - x‖ ^ 2) μ := by
  have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx n
    (fun σ ↦ ‖shbAuxZFromPrefix A y η x₀ n σ - x‖ ^ 2)
  simpa only [← shbAuxZ_eq_comp_shbPrefix] using h
end HilbertPrefixFactorization
end PrefixFactorization

/-! #### Conditional and Full Expectation Identities -/

section ExpectationCalculus
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Under `IsUniformIIDSeq μ idx`, the current random index `idx n` is independent of
`shbFiltration idx n`. -/
theorem IsUniformIIDSeq.indep_idx_shbFiltration {idx : ℕ → Ω → Fin p}
    (hidx : IsUniformIIDSeq μ idx) (n : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (idx n) inferInstance)
      (shbFiltration idx n) μ := by
  have hdisj : Disjoint ({n} : Finset ℕ) (Finset.range n) :=
    Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
  have hfin := hidx.iIndepFun.indepFun_finset ({n} : Finset ℕ) (Finset.range n) hdisj
    hidx.measurable
  have hcomp : ProbabilityTheory.IndepFun (idx n) (shbPrefix idx n) μ := by
    have hraw := hfin.comp (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
      (measurable_pi_iff.mpr fun (k : Fin n) ↦
        measurable_pi_apply (⟨k.1, Finset.mem_range.mpr k.2⟩ : Finset.range n))
    have hleft : ((fun f : ∀ k : ({n} : Finset ℕ), Fin p ↦
        f ⟨n, Finset.mem_singleton_self n⟩) ∘ fun ω (k : ({n} : Finset ℕ)) ↦ idx k ω) = idx n := rfl
    have hright : ((fun (f : ∀ k : Finset.range n, Fin p) (k : Fin n) ↦
        f ⟨k.1, Finset.mem_range.mpr k.2⟩) ∘ fun ω (k : Finset.range n) ↦ idx k ω) =
        shbPrefix idx n := rfl
    rwa [hleft, hright] at hraw
  rw [shbFiltration_eq_comap_shbPrefix hidx.measurable n]
  exact hcomp

/-- Any real observable $g(\mathrm{shbPrefix}_n(\omega), i_n(\omega))$ depending on the $n$-step
prefix and the fresh index $i_n$ is integrable under `IsUniformIIDSeq μ idx`. -/
theorem integrable_comp_shbPrefix_idx {idx : ℕ → Ω → Fin p}
    (hidx : IsUniformIIDSeq μ idx) (n : ℕ) (g : (Fin n → Fin p) → Fin p → ℝ) :
    Integrable (fun ω ↦ g (shbPrefix idx n ω) (idx n ω)) μ := by
  have := hidx.isProbabilityMeasure
  let Sn1 : (Fin (n + 1) → Fin p) → ℝ := fun σ ↦ g (fun k ↦ σ k.castSucc) (σ (Fin.last n))
  change Integrable (fun ω ↦ Sn1 (shbPrefix idx (n + 1) ω)) μ
  exact integrable_comp_shbPrefix hidx.measurable (n + 1) Sn1

/-- Conditional expectation identity: given $\mathcal{F}_n$, averaging over the uniform
independent index $i_n$ yields
$\mathbb{E}[g(\mathrm{shbPrefix}_n, i_n) \mid \mathcal{F}_n] =
\frac{1}{p} \sum_{i=1}^p g(\mathrm{shbPrefix}_n, i)$ almost everywhere. -/
theorem condExp_comp_shbPrefix_idx {idx : ℕ → Ω → Fin p}
    (hidx : IsUniformIIDSeq μ idx) (n : ℕ) (g : (Fin n → Fin p) → Fin p → ℝ) :
    μ[fun ω ↦ g (shbPrefix idx n ω) (idx n ω) | shbFiltration idx n] =ᵐ[μ]
      fun ω ↦ (1 / (p : ℝ)) * ∑ i : Fin p, g (shbPrefix idx n ω) i := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hm_n : MeasurableSpace.comap (idx n) inferInstance ≤ mΩ := (hidx.measurable n).comap_le
  let a : Fin p → Ω → ℝ := fun i ω ↦ g (shbPrefix idx n ω) i
  let b : Fin p → Ω → ℝ := fun i ↦ ({ω | idx n ω = i}).indicator (1 : Ω → ℝ)
  have hdecomp : (fun ω ↦ g (shbPrefix idx n ω) (idx n ω)) = ∑ i : Fin p, a i * b i := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (idx n ω)]
    · simp [a, b]
    · intro i _ hi; simp [b, hi.symm]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hs_mn : ∀ i : Fin p,
      MeasurableSet[MeasurableSpace.comap (idx n) inferInstance] {ω | idx n ω = i} :=
    fun i ↦ ⟨{i}, measurableSet_singleton i, rfl⟩
  have hb_meas_mn : ∀ i : Fin p,
      StronglyMeasurable[MeasurableSpace.comap (idx n) inferInstance] (b i) :=
    fun i ↦ (@stronglyMeasurable_one Ω ℝ (MeasurableSpace.comap (idx n) inferInstance) _
      _).indicator (hs_mn i)
  have hb_int : ∀ i, Integrable (b i) μ :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hm_n _ (hs_mn i))
  have hab_int : ∀ i, Integrable (a i * b i) μ := fun i ↦ by
    let F : (Fin (n + 1) → Fin p) → ℝ := fun σ ↦
      g (fun k ↦ σ k.castSucc) i * if σ (Fin.last n) = i then 1 else 0
    have heq : a i * b i = fun ω ↦ F (shbPrefix idx (n + 1) ω) := by
      ext ω; simp [a, b, F, shbPrefix_def, Set.indicator_apply]
    rw [heq]; exact integrable_comp_shbPrefix hidx.measurable (n + 1) F
  have hb_cond : ∀ i, μ[b i | shbFiltration idx n] =ᵐ[μ] fun _ ↦ 1 / (p : ℝ) := fun i ↦ by
    have hind := condExp_indep_eq hm_n ((shbFiltration idx).le n) (hb_meas_mn i)
      (hidx.indep_idx_shbFiltration n)
    have hint_eq : ∫ ω, b i ω ∂μ = 1 / (p : ℝ) := by
      dsimp only [b]; rw [integral_indicator_one (hm_n _ (hs_mn i)), hidx.measureReal_eq n i]
    exact hind.trans (ae_of_all μ fun _ ↦ hint_eq)
  have hterm : ∀ i,
      μ[a i * b i | shbFiltration idx n] =ᵐ[μ] fun ω ↦ a i ω * (1 / (p : ℝ)) := fun i ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_comp_shbPrefix_filtration hidx.measurable n (fun σ ↦ g σ i))
      (hab_int i) (hb_int i)
    filter_upwards [hpull, hb_cond i] with ω h1 h2
    dsimp only [a]; simp only [Pi.mul_apply] at h1; rw [h1, h2]
  rw [hdecomp]
  refine (condExp_finsetSum (fun i _ ↦ hab_int i) (shbFiltration idx n)).trans ?_
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin p)),
      μ[a i * b i | shbFiltration idx n] ω = a i ω * (1 / (p : ℝ)) :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ ↦ hterm i
  have hsum_ae : (∑ i : Fin p, μ[a i * b i | shbFiltration idx n]) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin p, a i ω * (1 / (p : ℝ)) := by
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply]; exact Finset.sum_congr rfl hω
  exact hsum_ae.trans (ae_of_all μ fun ω ↦ by dsimp only [a]; rw [← Finset.sum_mul, mul_comm])

/-- Tower property for `shbFiltration`: on a finite measure space, the full expectation of the
$\mathcal{F}_n$-conditional expectation equals the full expectation. -/
theorem integral_condExp_shbFiltration [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (idx : ℕ → Ω → Fin p) (n : ℕ) (f : Ω → E) :
    ∫ ω, μ[f | shbFiltration idx n] ω ∂μ = ∫ ω, f ω ∂μ :=
  integral_condExp ((shbFiltration idx).le n)

/-- Full expectation identity: under `IsUniformIIDSeq μ idx`,
$\mathbb{E}[g(\mathrm{shbPrefix}_n, i_n)] = \frac{1}{p} \sum_{i=1}^p
\mathbb{E}[g(\mathrm{shbPrefix}_n, i)]$. -/
theorem integral_comp_shbPrefix_idx {idx : ℕ → Ω → Fin p}
    (hidx : IsUniformIIDSeq μ idx) (n : ℕ) (g : (Fin n → Fin p) → Fin p → ℝ) :
    (∫ ω, g (shbPrefix idx n ω) (idx n ω) ∂μ) =
      (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ := by
  have := hidx.isProbabilityMeasure
  rw [← integral_condExp_shbFiltration idx n,
    integral_congr_ae (condExp_comp_shbPrefix_idx hidx n g), integral_const_mul,
    integral_finsetSum]
  exact fun i _ ↦ integrable_comp_shbPrefix hidx.measurable n (fun σ ↦ g σ i)

/-- One-step expectation inequality bridge: if an integrable random variable `f` is pointwise
bounded above by $g(\mathrm{shbPrefix}_n(\omega), i_n(\omega))$, then
$\mathbb{E}[f] \le \frac{1}{p} \sum_{i=1}^p \mathbb{E}[g(\mathrm{shbPrefix}_n, i)]$. -/
theorem integral_le_of_le_comp_shbPrefix_idx {idx : ℕ → Ω → Fin p}
    (hidx : IsUniformIIDSeq μ idx) {n : ℕ} {f : Ω → ℝ} (hf : Integrable f μ)
    (g : (Fin n → Fin p) → Fin p → ℝ)
    (hle : ∀ ω, f ω ≤ g (shbPrefix idx n ω) (idx n ω)) :
    (∫ ω, f ω ∂μ) ≤ (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ := by
  rw [← integral_comp_shbPrefix_idx hidx n g]
  exact integral_mono hf (integrable_comp_shbPrefix_idx hidx n g) hle
end ExpectationCalculus

/-! #### Canonical Infinite Sample-Path Probability Space -/

section SamplePathSpace

/-- Canonical sample-path probability measure on $\mathbb{N} \to \mathrm{Fin}\ p$, constructed as
the infinite product of the uniform probability measure on `Fin p`. -/
noncomputable def samplePathMeasure (p : ℕ) : Measure (ℕ → Fin p) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin p)))
theorem samplePathMeasure_def (p : ℕ) :
    samplePathMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin p))) := by
  rfl

/-- `samplePathMeasure p` is a probability measure for every nonzero $p$. -/
instance instIsProbabilityMeasureSamplePathMeasure (p : ℕ) [NeZero p] :
    IsProbabilityMeasure (samplePathMeasure p) := by
  rw [samplePathMeasure_def]; infer_instance

/-- Coordinate evaluation process $\omega \mapsto \omega(n)$ on the canonical sample-path space
$\mathbb{N} \to \mathrm{Fin}\ p$. -/
def samplePathIdx (p : ℕ) (n : ℕ) (ω : ℕ → Fin p) : Fin p := ω n
theorem samplePathIdx_def (p : ℕ) (n : ℕ) (ω : ℕ → Fin p) :
    samplePathIdx p n ω = ω n := by rfl
@[simp, grind =] theorem samplePathIdx_apply (p : ℕ) (n : ℕ) (ω : ℕ → Fin p) :
    samplePathIdx p n ω = ω n := by rfl

/-- The coordinate process `samplePathIdx p` on `(ℕ → Fin p, samplePathMeasure p)` satisfies
`IsUniformIIDSeq`, witnessing joint non-vacuity of the stochastic model for every $p \ge 1$. -/
theorem isUniformIIDSeq_samplePathMeasure (p : ℕ) [NeZero p] :
    IsUniformIIDSeq (samplePathMeasure p) (samplePathIdx p) := by
  refine ⟨fun n ↦ measurable_pi_apply n, ?_, fun n i ↦ ?_⟩
  · rw [samplePathMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin p)))
      (X := fun _ (j : Fin p) ↦ j) (fun _ ↦ measurable_id)
  · have hpre : {ω : ℕ → Fin p | samplePathIdx p n ω = i} =
        (fun ω : ℕ → Fin p ↦ ω n) ⁻¹' ({i} : Set (Fin p)) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton i),
      samplePathMeasure_def, Measure.infinitePi_map_eval, ProbabilityTheory.uniformOn_univ]
    simp
end SamplePathSpace
end ProbabilityFiltration
end Papers.arxiv_2406_16814
