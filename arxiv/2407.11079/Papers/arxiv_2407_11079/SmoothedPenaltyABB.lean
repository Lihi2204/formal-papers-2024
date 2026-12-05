module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2407_11079.SignalModel

/-! # Nesterov Smoothing, Extreme-Point Pursuit Penalty, and Alternate Barzilai–Borwein Method

Section IV-B of Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma,
*"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude Retrieval
Approach"* (`arXiv:2407.11079v1`), formalized under standard Lean axioms:
* Min-max reformulation on `Optimization.piStdSimplex (Fin 2)`, `Matrix.singularValue` bounds, and
  Nesterov smoothing $\varphi(\bm x)$ with closed-form unique maximizer and uniform bounds.
* Fréchet gradient `HasGradientAt`, convexity `ConvexOn`, `LipschitzWith` gradient bound,
  descent bound, and a witness for the scalar-sum typo in `\eqref{eq:grad}`.
* Extreme-point pursuit penalty $F_\lambda(\bm x) = \varphi(\bm x) - \lambda \|\bm x\|_2^2$ on
  $[-1, 1]^N$, exact binary equivalence for $\lambda > L_\varphi / 2$, and AR gradient form.
* Alternate Barzilai–Borwein (ABB) step sizes, projected search direction, stationarity, GLL
  line-search termination, and a witness for the step-parameter typo in `\eqref{eq:GLL}`.

## Main declarations
* `Papers.arxiv_2407_11079.matrixRowPair`, `Papers.arxiv_2407_11079.smoothedInnerTerm_zero`,
  `Papers.arxiv_2407_11079.half_norm_sq_sub_le_singularValue_zero_sq`,
  `Papers.arxiv_2407_11079.singularValue_zero_matrixRowPair_neg_zero`,
  `Papers.arxiv_2407_11079.smoothedObj`, `Papers.arxiv_2407_11079.smoothedGrad`,
  `Papers.arxiv_2407_11079.lipschitzConst`,
  `Papers.arxiv_2407_11079.lipschitzWith_smoothedGrad`,
  `Papers.arxiv_2407_11079.hasGradientAt_smoothedObj`,
  `Papers.arxiv_2407_11079.scalarPairingSum_ne_smoothedGrad_witness`,
  `Papers.arxiv_2407_11079.penaltyObj`, `Papers.arxiv_2407_11079.hasGradientAt_penaltyObj`,
  `Papers.arxiv_2407_11079.isBinaryVec_of_isPenaltyBoxOptimal`,
  `Papers.arxiv_2407_11079.isPenaltyBoxOptimal_iff_isSmoothedBinaryOptimal`,
  `Papers.arxiv_2407_11079.abbStepSize`, `Papers.arxiv_2407_11079.abbSearchDir_eq_zero_iff`,
  `Papers.arxiv_2407_11079.IsGLLAcceptable`, `Papers.arxiv_2407_11079.exists_isGLLAcceptable`,
  `Papers.arxiv_2407_11079.penaltyGllRefVal`,
  `Papers.arxiv_2407_11079.penaltyObj_le_penaltyGllRefVal`,
  `Papers.arxiv_2407_11079.not_literal_gll_lambda_step_witness`.

## Source correspondence
`arXiv:2407.11079v1` (`maindraftarxiv.tex`), Section IV-B,
lines 1088–1290 (`\label{eq:opt}`–`\label{eq:GLL}`).

## Formalization Notes
1. **`\eqref{eq:grad}` (line 1149)**: Writes scalar sum
   $\sum_{i=1}^M \langle \bm A_i \bm x, \bm\theta_i^\ast(\bm x) \rangle$ instead of
   $\sum_{i=1}^M \bm A_i^\top \bm\theta_i^\star(\bm x) \in \mathbb{R}^N$; at $M = N = 1, x = 0$,
   the scalar sum is $0 \ne 1 / 2 = \varphi'(0)$ (`scalarPairingSum_ne_smoothedGrad_witness`).
2. **`\eqref{eq:GLL}` (line 1222)**: Writes $F_\lambda(\bm x_\ell + \lambda \bm d_\ell)$ instead
   of $F_\lambda(\bm x_\ell + \eta \bm d_\ell)$ (Algorithm 3 line 1284), which can leave
   $[-1, 1]^N$ and fail the bound for all $\eta > 0$ (`not_literal_gll_lambda_step_witness`). -/

public section
namespace Papers.arxiv_2407_11079
open PaperLib
open scoped Matrix
variable {M N : ℕ}

/-! ### 1. Piecewise-linear min-max, 2-row singular values, and Nesterov smoothing -/

private lemma norm_sq_toLp {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : ι, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
private lemma abs_dotProduct_le_norm_toLp {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [← inner_toLp_eq_dotProduct]; exact abs_real_inner_le_norm _ _
private lemma sq_dotProduct_le_norm_sq_toLp {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (dotProduct u v) ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [← sq_abs (dotProduct u v), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_norm_toLp u v) 2
private lemma norm_toLp_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    ‖WithLp.toLp 2 (c • u)‖ = |c| * ‖WithLp.toLp 2 u‖ := by
  change ‖c • WithLp.toLp 2 u‖ = _; rw [norm_smul, Real.norm_eq_abs]
/-- Characterization of membership in `Optimization.piStdSimplex (Fin 2)`. -/
theorem mem_stdSimplex_fin_two_iff {θ : Fin 2 → ℝ} :
    θ ∈ Optimization.piStdSimplex (Fin 2) ↔ 0 ≤ θ 0 ∧ 0 ≤ θ 1 ∧ θ 0 + θ 1 = 1 := by
  rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff, Fin.forall_fin_two,
    Fin.sum_univ_two]; tauto
/-- Two-row matrix $A_i = [a_1, a_2]^\top \in \mathbb{R}^{2 \times N}$. -/
def matrixRowPair (a₁ a₂ : Fin N → ℝ) : Matrix (Fin 2) (Fin N) ℝ := Matrix.of ![a₁, a₂]
theorem matrixRowPair_def (a₁ a₂ : Fin N → ℝ) :
    matrixRowPair a₁ a₂ = Matrix.of ![a₁, a₂] := by rfl
@[simp] theorem matrixRowPair_apply_zero (a₁ a₂ : Fin N → ℝ) (j : Fin N) :
    matrixRowPair a₁ a₂ 0 j = a₁ j := by rfl
@[simp] theorem matrixRowPair_apply_one (a₁ a₂ : Fin N → ℝ) (j : Fin N) :
    matrixRowPair a₁ a₂ 1 j = a₂ j := by rfl
theorem matrixRowPair_transpose_mulVec (a₁ a₂ : Fin N → ℝ) (θ : Fin 2 → ℝ) :
    (matrixRowPair a₁ a₂)ᵀ.mulVec θ = θ 0 • a₁ + θ 1 • a₂ := by
  ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
/-- Half the squared distance between rows is bounded by the squared top singular value. -/
theorem half_norm_sq_sub_le_singularValue_zero_sq (a₁ a₂ : Fin N → ℝ) :
    ‖WithLp.toLp 2 (a₁ - a₂)‖ ^ 2 / 2 ≤ ((matrixRowPair a₁ a₂).singularValue 0) ^ 2 := by
  let A := matrixRowPair a₁ a₂; let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hAv : Aᵀ.toEuclideanLin v = WithLp.toLp 2 (a₁ - a₂) := by
    ext j; simp [A, v, matrixRowPair_transpose_mulVec, sub_eq_add_neg]
  have hv : ‖v‖ ^ 2 = 2 := by rw [norm_sq_toLp, Fin.sum_univ_two]; norm_num
  have hle : ‖WithLp.toLp 2 (a₁ - a₂)‖ ≤ A.singularValue 0 * ‖v‖ := by
    rw [← hAv, Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.spectralNorm_transpose]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm Aᵀ v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2; rw [mul_pow, hv] at hsq; linarith
/-- Top singular value of `matrixRowPair (-b) 0` equals `‖WithLp.toLp 2 b‖`. -/
@[simp] theorem singularValue_zero_matrixRowPair_neg_zero (b : Fin N → ℝ) :
    (matrixRowPair (-b) 0).singularValue 0 = ‖WithLp.toLp 2 b‖ := by
  let A := matrixRowPair (-b) 0; rw [Matrix.singularValue_zero_eq_spectralNorm]
  refine le_antisymm ((Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr fun x ↦ ?_) ?_
  · have hAx : A.toEuclideanLin x = WithLp.toLp 2 ![-dotProduct b x.ofLp, 0] := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have hcs : ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖WithLp.toLp 2 b‖ * ‖x‖) ^ 2 := by
      rw [hAx, norm_sq_toLp, Fin.sum_univ_two, mul_pow]
      simpa using sq_dotProduct_le_norm_sq_toLp b x.ofLp
    nlinarith [norm_nonneg (A.toEuclideanLin x),
      mul_nonneg (norm_nonneg (WithLp.toLp 2 b)) (norm_nonneg x)]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hAe₀ : Aᵀ.toEuclideanLin e₀ = -WithLp.toLp 2 b := by
      ext j; simp [A, e₀, matrixRowPair_transpose_mulVec]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Aᵀ e₀
    rwa [hAe₀, norm_neg, Matrix.spectralNorm_transpose, he₀, mul_one] at hle
/-- Generic piecewise-linear objective $\sum_{i=1}^M \max(a_{i,1}^\top x, a_{i,2}^\top x)$. -/
def genericMaxObj (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin M, max (dotProduct (a₁ i) x) (dotProduct (a₂ i) x)
theorem genericMaxObj_def (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    genericMaxObj a₁ a₂ x =
      ∑ i : Fin M, max (dotProduct (a₁ i) x) (dotProduct (a₂ i) x) := by rfl
theorem dotProduct_matrixRowPair_mulVec (a₁ a₂ x : Fin N → ℝ) (θ : Fin 2 → ℝ) :
    dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ =
      dotProduct a₁ x * θ 0 + dotProduct a₂ x * θ 1 := by
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
theorem dotProduct_matrixRowPair_mulVec_le_max (a₁ a₂ x : Fin N → ℝ) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ Optimization.piStdSimplex (Fin 2)) :
    dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ ≤
      max (dotProduct a₁ x) (dotProduct a₂ x) := by
  rcases mem_stdSimplex_fin_two_iff.mp hθ with ⟨h0, h1, hsum⟩
  rw [dotProduct_matrixRowPair_mulVec]
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left (dotProduct a₁ x) (dotProduct a₂ x)) h0
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right (dotProduct a₁ x) (dotProduct a₂ x)) h1
  linarith [show max (dotProduct a₁ x) (dotProduct a₂ x) * (θ 0 + θ 1) =
    max (dotProduct a₁ x) (dotProduct a₂ x) by rw [hsum, mul_one]]
theorem exists_mem_stdSimplex_dotProduct_eq_max (a₁ a₂ x : Fin N → ℝ) :
    ∃ θ ∈ Optimization.piStdSimplex (Fin 2), dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ =
      max (dotProduct a₁ x) (dotProduct a₂ x) := by
  rcases le_total (dotProduct a₂ x) (dotProduct a₁ x) with hle | hle
  · refine ⟨![1, 0], mem_stdSimplex_fin_two_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rw [dotProduct_matrixRowPair_mulVec, max_eq_left hle]; simp
  · refine ⟨![0, 1], mem_stdSimplex_fin_two_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rw [dotProduct_matrixRowPair_mulVec, max_eq_right hle]; simp
/-- Scalar interval projection $[x]_a^b = \max(a, \min(x, b))$ onto $[a, b]$. -/
def projIcc (a b x : ℝ) : ℝ := max a (min x b)
theorem projIcc_def (a b x : ℝ) : projIcc a b x = max a (min x b) := by rfl
theorem projIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : projIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left a (min x b), max_le hab (min_le_right x b)⟩
theorem projIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : projIcc a b x = x := by
  rw [projIcc_def, min_eq_left hx.2, max_eq_right hx.1]
theorem abs_projIcc_sub_projIcc_le (a b x y : ℝ) :
    |projIcc a b x - projIcc a b y| ≤ |x - y| := by
  rw [projIcc_def, projIcc_def, max_comm a, max_comm a]
  refine (abs_max_sub_max_le_abs (min x b) (min y b) a).trans ?_
  rcases le_total x b with h1 | h1 <;> rcases le_total y b with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2, abs_le] <;>
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
theorem mul_sub_projIcc_nonpos {a b x y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (x - projIcc a b x) * (y - projIcc a b x) ≤ 0 := by
  rcases le_total x a with hxa | hax
  · rw [projIcc_def, min_eq_left (hxa.trans hab), max_eq_left hxa]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) (sub_nonneg.mpr hy.1)
  · rcases le_total x b with hxb | hbx; · rw [projIcc_eq_self ⟨hax, hxb⟩, sub_self, zero_mul]
    · rw [projIcc_def, min_eq_right hbx, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbx) (sub_nonpos.mpr hy.2)
/-- Projection $[x]_0^1 = \max(0, \min(x, 1))$ onto $[0, 1]$. -/
def projUnit (x : ℝ) : ℝ := projIcc 0 1 x
theorem projUnit_def (x : ℝ) : projUnit x = projIcc 0 1 x := by rfl
/-- Strongly concave inner smoothed objective on $\Delta_2$. -/
noncomputable def smoothedInnerTerm (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ - (ρ / 2) * ‖WithLp.toLp 2 θ‖ ^ 2
theorem smoothedInnerTerm_def (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) (θ : Fin 2 → ℝ) :
    smoothedInnerTerm ρ a₁ a₂ x θ =
      dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ - (ρ / 2) * ‖WithLp.toLp 2 θ‖ ^ 2 := by rfl
@[simp]
theorem smoothedInnerTerm_zero (a₁ a₂ x : Fin N → ℝ) (θ : Fin 2 → ℝ) :
    smoothedInnerTerm 0 a₁ a₂ x θ = dotProduct ((matrixRowPair a₁ a₂).mulVec x) θ := by
  simp [smoothedInnerTerm_def]
/-- First coordinate of the closed-form optimal simplex multiplier. -/
noncomputable def optTheta1 (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) : ℝ :=
  projUnit ((ρ + dotProduct (a₁ - a₂) x) / (2 * ρ))
theorem optTheta1_def (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) :
    optTheta1 ρ a₁ a₂ x = projUnit ((ρ + dotProduct (a₁ - a₂) x) / (2 * ρ)) := by rfl
theorem optTheta1_neg_zero (ρ : ℝ) (b x : Fin N → ℝ) :
    optTheta1 ρ (-b) 0 x = projUnit ((ρ - dotProduct b x) / (2 * ρ)) := by
  rw [optTheta1_def, sub_zero, neg_dotProduct, sub_eq_add_neg]
/-- Closed-form optimal simplex multiplier $\theta_i^\star(x) \in \Delta_2$. -/
noncomputable def optTheta (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) : Fin 2 → ℝ :=
  ![optTheta1 ρ a₁ a₂ x, 1 - optTheta1 ρ a₁ a₂ x]
theorem optTheta_def (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) :
    optTheta ρ a₁ a₂ x = ![optTheta1 ρ a₁ a₂ x, 1 - optTheta1 ρ a₁ a₂ x] := by rfl
@[simp] theorem optTheta_zero (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) :
    optTheta ρ a₁ a₂ x 0 = optTheta1 ρ a₁ a₂ x := by rfl
@[simp] theorem optTheta_one (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) :
    optTheta ρ a₁ a₂ x 1 = 1 - optTheta1 ρ a₁ a₂ x := by rfl
theorem optTheta_mem_stdSimplex (ρ : ℝ) (a₁ a₂ x : Fin N → ℝ) :
    optTheta ρ a₁ a₂ x ∈ Optimization.piStdSimplex (Fin 2) := by
  have hmem := projIcc_mem_Icc zero_le_one ((ρ + dotProduct (a₁ - a₂) x) / (2 * ρ))
  rw [← projUnit_def, ← optTheta1_def] at hmem
  exact mem_stdSimplex_fin_two_iff.mpr ⟨hmem.1, sub_nonneg.mpr hmem.2, add_sub_cancel _ _⟩
theorem smoothedInnerTerm_add_sq_le_optTheta {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ x : Fin N → ℝ) {θ : Fin 2 → ℝ} (hθ : θ ∈ Optimization.piStdSimplex (Fin 2)) :
    smoothedInnerTerm ρ a₁ a₂ x θ + ρ * (θ 0 - optTheta1 ρ a₁ a₂ x) ^ 2 ≤
      smoothedInnerTerm ρ a₁ a₂ x (optTheta ρ a₁ a₂ x) := by
  rcases mem_stdSimplex_fin_two_iff.mp hθ with ⟨h0, h1, hsum⟩
  have hvar : (((ρ + dotProduct (a₁ - a₂) x) / (2 * ρ) - optTheta1 ρ a₁ a₂ x) *
      (θ 0 - optTheta1 ρ a₁ a₂ x)) ≤ 0 := by
    rw [optTheta1_def, projUnit_def]; exact mul_sub_projIcc_nonpos zero_le_one ⟨h0, by linarith⟩
  have hid : smoothedInnerTerm ρ a₁ a₂ x (optTheta ρ a₁ a₂ x) -
      (smoothedInnerTerm ρ a₁ a₂ x θ + ρ * (θ 0 - optTheta1 ρ a₁ a₂ x) ^ 2) =
      -2 * ρ * (((ρ + dotProduct (a₁ - a₂) x) / (2 * ρ) - optTheta1 ρ a₁ a₂ x) *
        (θ 0 - optTheta1 ρ a₁ a₂ x)) := by
    rw [smoothedInnerTerm_def, smoothedInnerTerm_def, dotProduct_matrixRowPair_mulVec,
      dotProduct_matrixRowPair_mulVec, norm_sq_toLp, norm_sq_toLp, Fin.sum_univ_two,
      Fin.sum_univ_two, optTheta_zero, optTheta_one, show θ 1 = 1 - θ 0 by linarith,
      sub_dotProduct]; field_simp [(by positivity : (2 : ℝ) * ρ ≠ 0)]; ring
  nlinarith
theorem smoothedInnerTerm_le_optTheta {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ x : Fin N → ℝ) {θ : Fin 2 → ℝ} (hθ : θ ∈ Optimization.piStdSimplex (Fin 2)) :
    smoothedInnerTerm ρ a₁ a₂ x θ ≤ smoothedInnerTerm ρ a₁ a₂ x (optTheta ρ a₁ a₂ x) := by
  linarith [smoothedInnerTerm_add_sq_le_optTheta hρ a₁ a₂ x hθ,
    mul_nonneg hρ.le (sq_nonneg (θ 0 - optTheta1 ρ a₁ a₂ x))]
/-- Unique maximizer characterization of `optTheta ρ a₁ a₂ x` over $\Delta_2$. -/
theorem smoothedInnerTerm_eq_optTheta_iff {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ x : Fin N → ℝ) {θ : Fin 2 → ℝ} (hθ : θ ∈ Optimization.piStdSimplex (Fin 2)) :
    smoothedInnerTerm ρ a₁ a₂ x θ = smoothedInnerTerm ρ a₁ a₂ x (optTheta ρ a₁ a₂ x) ↔
      θ = optTheta ρ a₁ a₂ x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases mem_stdSimplex_fin_two_iff.mp hθ with ⟨-, -, hsum⟩
  have h := smoothedInnerTerm_add_sq_le_optTheta hρ a₁ a₂ x hθ
  have h0 : θ 0 = optTheta1 ρ a₁ a₂ x := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp (le_antisymm (by linarith) (by positivity))).resolve_left hρ.ne'
  ext i; fin_cases i <;> simp [h0, show θ 1 = 1 - optTheta1 ρ a₁ a₂ x by linarith]
/-- Nesterov-smoothed objective $\varphi(x)$. -/
noncomputable def smoothedObj (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin M, smoothedInnerTerm ρ (a₁ i) (a₂ i) x (optTheta ρ (a₁ i) (a₂ i) x)
theorem smoothedObj_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    smoothedObj ρ a₁ a₂ x =
      ∑ i : Fin M, smoothedInnerTerm ρ (a₁ i) (a₂ i) x (optTheta ρ (a₁ i) (a₂ i) x) := by rfl
theorem smoothedObj_le_genericMaxObj {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    smoothedObj ρ a₁ a₂ x ≤ genericMaxObj a₁ a₂ x := by
  rw [smoothedObj_def, genericMaxObj_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smoothedInnerTerm_def]; have hnn := mul_nonneg (div_nonneg hρ zero_le_two)
    (sq_nonneg ‖WithLp.toLp 2 (optTheta ρ (a₁ i) (a₂ i) x)‖)
  linarith [dotProduct_matrixRowPair_mulVec_le_max (a₁ i) (a₂ i) x
    (optTheta_mem_stdSimplex ρ (a₁ i) (a₂ i) x)]
theorem genericMaxObj_sub_le_smoothedObj {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    genericMaxObj a₁ a₂ x - (M : ℝ) * (ρ / 2) ≤ smoothedObj ρ a₁ a₂ x := by
  rw [show genericMaxObj a₁ a₂ x - (M : ℝ) * (ρ / 2) =
    ∑ i : Fin M, (max (dotProduct (a₁ i) x) (dotProduct (a₂ i) x) - ρ / 2) by
      simp [genericMaxObj_def, Finset.sum_sub_distrib], smoothedObj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨θ, hθ, hmax⟩ := exists_mem_stdSimplex_dotProduct_eq_max (a₁ i) (a₂ i) x
  rcases mem_stdSimplex_fin_two_iff.mp hθ with ⟨h0, h1, hsum⟩
  have hnorm_le : ‖WithLp.toLp 2 θ‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp, Fin.sum_univ_two]; nlinarith
  have hopt := smoothedInnerTerm_le_optTheta hρ (a₁ i) (a₂ i) x hθ
  rw [smoothedInnerTerm_def, hmax] at hopt; nlinarith

/-! ### 2. Gradient, convexity, Lipschitz continuity, and gradient display errata witness -/

/-- True gradient $\nabla \varphi(x) = \sum_{i=1}^M A_i^\top \theta_i^\star(x)$. -/
noncomputable def smoothedGrad (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ := ∑ i : Fin M, (matrixRowPair (a₁ i) (a₂ i))ᵀ.mulVec (optTheta ρ (a₁ i) (a₂ i) x)
theorem smoothedGrad_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    smoothedGrad ρ a₁ a₂ x =
      ∑ i : Fin M, (matrixRowPair (a₁ i) (a₂ i))ᵀ.mulVec (optTheta ρ (a₁ i) (a₂ i) x) := by rfl
theorem smoothedGrad_eq_sum_smul (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (x : Fin N → ℝ) :
    smoothedGrad ρ a₁ a₂ x = ∑ i : Fin M, (optTheta1 ρ (a₁ i) (a₂ i) x • a₁ i +
      (1 - optTheta1 ρ (a₁ i) (a₂ i) x) • a₂ i) := by
  rw [smoothedGrad_def]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [matrixRowPair_transpose_mulVec, optTheta_zero, optTheta_one]
theorem smoothedObj_ge_add_dotProduct_smoothedGrad {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x y : Fin N → ℝ) :
    smoothedObj ρ a₁ a₂ x + dotProduct (smoothedGrad ρ a₁ a₂ x) (y - x) ≤
      smoothedObj ρ a₁ a₂ y := by
  rw [smoothedObj_def, smoothedObj_def, smoothedGrad_eq_sum_smul, sum_dotProduct,
    ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : smoothedInnerTerm ρ (a₁ i) (a₂ i) x (optTheta ρ (a₁ i) (a₂ i) x) +
      dotProduct (optTheta1 ρ (a₁ i) (a₂ i) x • a₁ i +
        (1 - optTheta1 ρ (a₁ i) (a₂ i) x) • a₂ i) (y - x) =
      smoothedInnerTerm ρ (a₁ i) (a₂ i) y (optTheta ρ (a₁ i) (a₂ i) x) := by
    simp only [smoothedInnerTerm_def, dotProduct_matrixRowPair_mulVec, optTheta_zero,
      optTheta_one, add_dotProduct, smul_dotProduct, dotProduct_sub, smul_eq_mul]; ring
  linarith [smoothedInnerTerm_le_optTheta hρ (a₁ i) (a₂ i) y
    (optTheta_mem_stdSimplex ρ (a₁ i) (a₂ i) x)]
/-- For $\rho > 0$, `smoothedObj ρ a₁ a₂` is convex on `ℝ^N`. -/
theorem convexOn_smoothedObj {ρ : ℝ} (hρ : 0 < ρ) (a₁ a₂ : Fin M → Fin N → ℝ) :
    ConvexOn ℝ Set.univ (smoothedObj ρ a₁ a₂) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  rw [smoothedObj_def, smoothedObj_def, smoothedObj_def, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let θ := optTheta ρ (a₁ i) (a₂ i) (u • x + v • y)
  have hθ := optTheta_mem_stdSimplex ρ (a₁ i) (a₂ i) (u • x + v • y)
  have haff : smoothedInnerTerm ρ (a₁ i) (a₂ i) (u • x + v • y) θ =
      u * smoothedInnerTerm ρ (a₁ i) (a₂ i) x θ +
        v * smoothedInnerTerm ρ (a₁ i) (a₂ i) y θ := by
    simp only [smoothedInnerTerm_def, dotProduct_matrixRowPair_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]; linear_combination (ρ / 2 * ‖WithLp.toLp 2 θ‖ ^ 2) * huv
  nlinarith [smoothedInnerTerm_le_optTheta hρ (a₁ i) (a₂ i) x hθ,
    smoothedInnerTerm_le_optTheta hρ (a₁ i) (a₂ i) y hθ]
/-- Nesterov Lipschitz constant $(1 / \rho) \sum_{i=1}^M \sigma_{\max}(A_i)^2$. -/
noncomputable def lipschitzConst (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) : ℝ :=
  (1 / ρ) * ∑ i : Fin M, ((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2
theorem lipschitzConst_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) : lipschitzConst ρ a₁ a₂ =
    (1 / ρ) * ∑ i : Fin M, ((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2 := by rfl
theorem lipschitzConst_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (a₁ a₂ : Fin M → Fin N → ℝ) :
    0 ≤ lipschitzConst ρ a₁ a₂ :=
  mul_nonneg (one_div_nonneg.mpr hρ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem norm_smoothedGrad_sub_le {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x₁ x₂ : Fin N → ℝ) :
    ‖WithLp.toLp 2 (smoothedGrad ρ a₁ a₂ x₁ - smoothedGrad ρ a₁ a₂ x₂)‖ ≤
      lipschitzConst ρ a₁ a₂ * ‖WithLp.toLp 2 (x₁ - x₂)‖ := by
  let f : Fin M → Fin N → ℝ := fun i ↦
    (optTheta1 ρ (a₁ i) (a₂ i) x₁ - optTheta1 ρ (a₁ i) (a₂ i) x₂) • (a₁ i - a₂ i)
  have hdiff : smoothedGrad ρ a₁ a₂ x₁ - smoothedGrad ρ a₁ a₂ x₂ = ∑ i : Fin M, f i := by
    rw [smoothedGrad_eq_sum_smul, smoothedGrad_eq_sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      ext j; simp only [f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff, show WithLp.toLp 2 (∑ i : Fin M, f i) = ∑ i : Fin M, WithLp.toLp 2 (f i) from
    map_sum (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm f Finset.univ]
  refine (norm_sum_le _ _).trans ?_
  rw [lipschitzConst_def, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only [f]; rw [norm_toLp_smul]
  have hθ : |optTheta1 ρ (a₁ i) (a₂ i) x₁ - optTheta1 ρ (a₁ i) (a₂ i) x₂| ≤
      (‖WithLp.toLp 2 (a₁ i - a₂ i)‖ / (2 * ρ)) * ‖WithLp.toLp 2 (x₁ - x₂)‖ := by
    rw [optTheta1_def, optTheta1_def, projUnit_def, projUnit_def]
    have h1 := abs_projIcc_sub_projIcc_le 0 1 ((ρ + dotProduct (a₁ i - a₂ i) x₁) / (2 * ρ))
      ((ρ + dotProduct (a₁ i - a₂ i) x₂) / (2 * ρ))
    rw [show (ρ + dotProduct (a₁ i - a₂ i) x₁) / (2 * ρ) -
        (ρ + dotProduct (a₁ i - a₂ i) x₂) / (2 * ρ) =
      dotProduct (a₁ i - a₂ i) (x₁ - x₂) / (2 * ρ) by rw [dotProduct_sub]; ring,
      abs_div, abs_of_pos (by positivity : 0 < 2 * ρ)] at h1
    have h2 := div_le_div_of_nonneg_right
      (abs_dotProduct_le_norm_toLp (a₁ i - a₂ i) (x₁ - x₂)) (by positivity : 0 ≤ 2 * ρ)
    linarith [mul_div_right_comm ‖WithLp.toLp 2 (a₁ i - a₂ i)‖
      ‖WithLp.toLp 2 (x₁ - x₂)‖ (2 * ρ)]
  have hmul := mul_le_mul_of_nonneg_right hθ (norm_nonneg (WithLp.toLp 2 (a₁ i - a₂ i)))
  have hsig := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half_norm_sq_sub_le_singularValue_zero_sq (a₁ i) (a₂ i))
      (one_div_nonneg.mpr hρ.le)) (norm_nonneg (WithLp.toLp 2 (x₁ - x₂)))
  linarith [show (‖WithLp.toLp 2 (a₁ i - a₂ i)‖ / (2 * ρ)) * ‖WithLp.toLp 2 (x₁ - x₂)‖ *
      ‖WithLp.toLp 2 (a₁ i - a₂ i)‖ =
    (1 / ρ) * (‖WithLp.toLp 2 (a₁ i - a₂ i)‖ ^ 2 / 2) * ‖WithLp.toLp 2 (x₁ - x₂)‖ by ring]
/-- Canonical `LipschitzWith` continuity of `smoothedGrad` on `EuclideanSpace ℝ (Fin N)`. -/
theorem lipschitzWith_smoothedGrad {ρ : ℝ} (hρ : 0 < ρ) (a₁ a₂ : Fin M → Fin N → ℝ) :
    LipschitzWith (Real.toNNReal (lipschitzConst ρ a₁ a₂))
      (fun x : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 (smoothedGrad ρ a₁ a₂ x.ofLp)) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (lipschitzConst_nonneg hρ.le a₁ a₂)]
    exact norm_smoothedGrad_sub_le hρ a₁ a₂ x₁.ofLp x₂.ofLp
theorem smoothedObj_le_add_dotProduct_add_half_lipschitz {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x y : Fin N → ℝ) :
    smoothedObj ρ a₁ a₂ y ≤ smoothedObj ρ a₁ a₂ x +
      dotProduct (smoothedGrad ρ a₁ a₂ x) (y - x) +
      (lipschitzConst ρ a₁ a₂ / 2) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
  have hsum : (lipschitzConst ρ a₁ a₂ / 2) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 =
      ∑ i : Fin M, (((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2 / (2 * ρ)) *
        ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
    rw [lipschitzConst_def, div_eq_mul_inv, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [smoothedObj_def, hsum, smoothedObj_def, smoothedGrad_eq_sum_smul, sum_dotProduct,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let tx := optTheta1 ρ (a₁ i) (a₂ i) x; let ty := optTheta1 ρ (a₁ i) (a₂ i) y
  let u := dotProduct (a₁ i - a₂ i) (y - x)
  have hgap := smoothedInnerTerm_add_sq_le_optTheta hρ (a₁ i) (a₂ i) x
    (optTheta_mem_stdSimplex ρ (a₁ i) (a₂ i) y)
  have hshift : smoothedInnerTerm ρ (a₁ i) (a₂ i) y (optTheta ρ (a₁ i) (a₂ i) y) -
      smoothedInnerTerm ρ (a₁ i) (a₂ i) x (optTheta ρ (a₁ i) (a₂ i) y) =
      dotProduct (tx • a₁ i + (1 - tx) • a₂ i) (y - x) + (ty - tx) * u := by
    simp only [smoothedInnerTerm_def, dotProduct_matrixRowPair_mulVec, optTheta_zero,
      optTheta_one, add_dotProduct, smul_dotProduct, sub_dotProduct, dotProduct_sub,
      smul_eq_mul, tx, ty, u]; ring
  have hquad : (ty - tx) * u - ρ * (ty - tx) ^ 2 ≤ u ^ 2 / (4 * ρ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * ρ * (ty - tx) - u)]
  have h2a : ‖WithLp.toLp 2 (a₁ i - a₂ i)‖ ^ 2 ≤
      2 * ((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2 := by
    linarith [half_norm_sq_sub_le_singularValue_zero_sq (a₁ i) (a₂ i)]
  have h4 := div_le_div_of_nonneg_right ((sq_dotProduct_le_norm_sq_toLp (a₁ i - a₂ i)
    (y - x)).trans (mul_le_mul_of_nonneg_right h2a (sq_nonneg _))) (by positivity : 0 ≤ 4 * ρ)
  dsimp [tx, ty] at hshift hquad; rw [optTheta_zero] at hgap
  linarith [show 2 * ((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2 *
      ‖WithLp.toLp 2 (y - x)‖ ^ 2 / (4 * ρ) =
    (((matrixRowPair (a₁ i) (a₂ i)).singularValue 0) ^ 2 / (2 * ρ)) *
      ‖WithLp.toLp 2 (y - x)‖ ^ 2 by ring]
private lemma ofLp_add_sub (x h : EuclideanSpace ℝ (Fin N)) :
    (x + h).ofLp - x.ofLp = h.ofLp := by ext j; simp
private lemma abs_smoothedObj_rem_le {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x h : EuclideanSpace ℝ (Fin N)) :
    |smoothedObj ρ a₁ a₂ (x + h).ofLp - smoothedObj ρ a₁ a₂ x.ofLp -
      dotProduct (smoothedGrad ρ a₁ a₂ x.ofLp) h.ofLp| ≤
      (lipschitzConst ρ a₁ a₂ / 2) * ‖h‖ ^ 2 := by
  have hlow := smoothedObj_ge_add_dotProduct_smoothedGrad hρ a₁ a₂ x.ofLp (x + h).ofLp
  have hhigh := smoothedObj_le_add_dotProduct_add_half_lipschitz hρ a₁ a₂ x.ofLp (x + h).ofLp
  rw [ofLp_add_sub] at hlow hhigh; simp only [WithLp.toLp_ofLp] at hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma hasGradientAt_of_abs_rem_le_sq
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g x : EuclideanSpace ℝ (Fin N)} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ h : EuclideanSpace ℝ (Fin N), |f (x + h) - f x - inner ℝ g h| ≤ C * ‖h‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]; intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), div_pos hc (by linarith), fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh; rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  have hm := mul_le_mul_of_nonneg_left hh.le (by linarith : 0 ≤ C + 1)
  rw [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] at hm
  exact (show |f (x + h) - f x - inner ℝ g h| ≤ (C * ‖h‖) * ‖h‖ by
    simpa [sq, mul_assoc] using hbound h).trans
    (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (norm_nonneg h))
/-- Fréchet gradient `HasGradientAt` of `smoothedObj` on `EuclideanSpace ℝ (Fin N)`. -/
theorem hasGradientAt_smoothedObj {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ smoothedObj ρ a₁ a₂ y.ofLp)
      (WithLp.toLp 2 (smoothedGrad ρ a₁ a₂ x.ofLp)) x :=
  hasGradientAt_of_abs_rem_le_sq (div_nonneg (lipschitzConst_nonneg hρ.le a₁ a₂) zero_le_two)
    fun h ↦ by rw [inner_toLp_eq_dotProduct]; exact abs_smoothedObj_rem_le hρ a₁ a₂ x h
/-- Genuine-carrier counterexample showing the literal scalar pairing sum differs from
`smoothedGrad`. -/
theorem scalarPairingSum_ne_smoothedGrad_witness :
    let a₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let a₂ : Fin 1 → Fin 1 → ℝ := 0
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ smoothedObj 1 a₁ a₂ y.ofLp)
      (WithLp.toLp 2 (smoothedGrad 1 a₁ a₂ 0)) 0 ∧ smoothedGrad 1 a₁ a₂ 0 0 = 1 / 2 ∧
    (∑ i : Fin 1, dotProduct ((matrixRowPair (a₁ i) (a₂ i)).mulVec 0)
      (optTheta 1 (a₁ i) (a₂ i) 0)) = 0 ∧
    (∑ i : Fin 1, dotProduct ((matrixRowPair (a₁ i) (a₂ i)).mulVec 0)
      (optTheta 1 (a₁ i) (a₂ i) 0)) ≠ smoothedGrad 1 a₁ a₂ 0 0 := by
  intro a₁ a₂; have hgval : smoothedGrad 1 a₁ a₂ 0 0 = 1 / 2 := by
    rw [smoothedGrad_eq_sum_smul, Fin.sum_univ_one, optTheta1_def, projUnit_def, projIcc_def,
      dotProduct_zero]; norm_num [a₁, a₂]
  have hscalar : (∑ i : Fin 1, dotProduct ((matrixRowPair (a₁ i) (a₂ i)).mulVec 0)
      (optTheta 1 (a₁ i) (a₂ i) 0)) = 0 := by simp [Matrix.mulVec_zero]
  exact ⟨hasGradientAt_smoothedObj one_pos a₁ a₂ 0, hgval, hscalar, by linarith⟩

/-! ### 3. Extreme-point pursuit exact penalty over the unit box -/

/-- Extreme-point pursuit penalty $F_\lambda(x) = \varphi(x) - \lambda \|x\|_2^2$. -/
noncomputable def penaltyObj (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (x : Fin N → ℝ) : ℝ := smoothedObj ρ a₁ a₂ x - lam * ‖WithLp.toLp 2 x‖ ^ 2
theorem penaltyObj_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) (x : Fin N → ℝ) :
    penaltyObj ρ a₁ a₂ lam x = smoothedObj ρ a₁ a₂ x - lam * ‖WithLp.toLp 2 x‖ ^ 2 := by rfl
/-- Gradient $\nabla F_\lambda(x) = \nabla \varphi(x) - 2\lambda x$ of `penaltyObj`. -/
noncomputable def penaltyGrad (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (x : Fin N → ℝ) : Fin N → ℝ := smoothedGrad ρ a₁ a₂ x - (2 * lam) • x
theorem penaltyGrad_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) (x : Fin N → ℝ) :
    penaltyGrad ρ a₁ a₂ lam x = smoothedGrad ρ a₁ a₂ x - (2 * lam) • x := by rfl
private lemma norm_sq_toLp_eq_add_sub (x y : Fin N → ℝ) : ‖WithLp.toLp 2 y‖ ^ 2 =
    ‖WithLp.toLp 2 x‖ ^ 2 + 2 * dotProduct x (y - x) + ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
  simp only [norm_sq_toLp, dotProduct, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma setOf_isBoxVec_eq_Icc : {x : Fin N → ℝ | IsBoxVec x} = Set.Icc (-1) 1 := by
  ext x; simp [Set.mem_Icc, Pi.le_def, isBoxVec_iff, forall_and]
theorem penaltyObj_le_add_dotProduct_add_quad {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) (x y : Fin N → ℝ) :
    penaltyObj ρ a₁ a₂ lam y ≤ penaltyObj ρ a₁ a₂ lam x +
      dotProduct (penaltyGrad ρ a₁ a₂ lam x) (y - x) +
      (lipschitzConst ρ a₁ a₂ / 2 - lam) * ‖WithLp.toLp 2 (y - x)‖ ^ 2 := by
  have hsm := smoothedObj_le_add_dotProduct_add_half_lipschitz hρ a₁ a₂ x y
  rw [penaltyObj_def, penaltyObj_def, norm_sq_toLp_eq_add_sub x y, penaltyGrad_def,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
/-- Fréchet gradient `HasGradientAt` of `penaltyObj` on `EuclideanSpace ℝ (Fin N)`. -/
theorem hasGradientAt_penaltyObj {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ penaltyObj ρ a₁ a₂ lam y.ofLp)
      (WithLp.toLp 2 (penaltyGrad ρ a₁ a₂ lam x.ofLp)) x := by
  refine hasGradientAt_of_abs_rem_le_sq
    (add_nonneg (div_nonneg (lipschitzConst_nonneg hρ.le a₁ a₂) zero_le_two) (abs_nonneg lam))
    fun h ↦ ?_
  have hn := norm_sq_toLp_eq_add_sub x.ofLp (x + h).ofLp; rw [ofLp_add_sub] at hn
  rw [show penaltyObj ρ a₁ a₂ lam (x + h).ofLp - penaltyObj ρ a₁ a₂ lam x.ofLp -
      inner ℝ (WithLp.toLp 2 (penaltyGrad ρ a₁ a₂ lam x.ofLp)) h =
    (smoothedObj ρ a₁ a₂ (x + h).ofLp - smoothedObj ρ a₁ a₂ x.ofLp -
      dotProduct (smoothedGrad ρ a₁ a₂ x.ofLp) h.ofLp) - lam * ‖h‖ ^ 2 by
    rw [penaltyObj_def, penaltyObj_def, hn, inner_toLp_eq_dotProduct, penaltyGrad_def,
      sub_dotProduct, smul_dotProduct, smul_eq_mul]; simp only [WithLp.toLp_ofLp]; ring]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), add_mul]
  linarith [abs_smoothedObj_rem_le hρ a₁ a₂ x h]
theorem convexOn_penaltyObj_zero {ρ : ℝ} (hρ : 0 < ρ) (a₁ a₂ : Fin M → Fin N → ℝ) :
    ConvexOn ℝ {x : Fin N → ℝ | IsBoxVec x} (penaltyObj ρ a₁ a₂ 0) := by
  have heq : penaltyObj ρ a₁ a₂ 0 = smoothedObj ρ a₁ a₂ :=
    funext fun _ ↦ by simp [penaltyObj_def]
  rw [setOf_isBoxVec_eq_Icc, heq]
  exact (convexOn_smoothedObj hρ a₁ a₂).subset (Set.subset_univ _) (convex_Icc _ _)
theorem arPenaltyGrad_eq (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (ρ lam : ℝ) (x : Fin N → ℝ) :
    penaltyGrad ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) lam x =
      -(∑ i : Fin M, optTheta1 ρ (-signedRow H r i) 0 x • signedRow H r i) - (2 * lam) • x := by
  rw [penaltyGrad_def, smoothedGrad_eq_sum_smul, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_zero, add_zero, smul_neg]
theorem convex_comb_penaltyObj_update_le {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) (x : Fin N → ℝ) (j : Fin N)
    (hj : x j ∈ Set.Icc (-1 : ℝ) 1) :
    ((1 + x j) / 2) * penaltyObj ρ a₁ a₂ lam (Function.update x j 1) +
      ((1 - x j) / 2) * penaltyObj ρ a₁ a₂ lam (Function.update x j (-1)) ≤
      penaltyObj ρ a₁ a₂ lam x + (lipschitzConst ρ a₁ a₂ / 2 - lam) * (1 - (x j) ^ 2) := by
  let xPos := Function.update x j 1; let xNeg := Function.update x j (-1)
  let p := (1 + x j) / 2; let q := (1 - x j) / 2
  have hupd : ∀ c : ℝ, ‖WithLp.toLp 2 (Function.update x j c - x)‖ ^ 2 = (c - x j) ^ 2 :=
    fun c ↦ by
      rw [norm_sq_toLp, Finset.sum_eq_single j]; · simp [Function.update_self]
      · exact fun k _ hkj ↦ by simp [Function.update_of_ne hkj]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hpos := mul_le_mul_of_nonneg_left
    (penaltyObj_le_add_dotProduct_add_quad hρ a₁ a₂ lam x xPos)
    (show 0 ≤ p by dsimp [p]; linarith [hj.1])
  have hneg := mul_le_mul_of_nonneg_left
    (penaltyObj_le_add_dotProduct_add_quad hρ a₁ a₂ lam x xNeg)
    (show 0 ≤ q by dsimp [q]; linarith [hj.2])
  have hlin : p * dotProduct (penaltyGrad ρ a₁ a₂ lam x) (xPos - x) +
      q * dotProduct (penaltyGrad ρ a₁ a₂ lam x) (xNeg - x) = 0 := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases hkj : k = j
    · subst hkj; simp only [xPos, xNeg, Function.update_self, p, q]; ring
    · simp only [xPos, xNeg, Function.update_of_ne hkj, sub_self, mul_zero, add_zero]
  have hquad : p * ‖WithLp.toLp 2 (xPos - x)‖ ^ 2 + q * ‖WithLp.toLp 2 (xNeg - x)‖ ^ 2 =
      1 - (x j) ^ 2 := by rw [hupd 1, hupd (-1)]; dsimp [p, q]; ring
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  change p * penaltyObj ρ a₁ a₂ lam xPos + q * penaltyObj ρ a₁ a₂ lam xNeg ≤ _
  linarith [show p * (penaltyObj ρ a₁ a₂ lam x + dotProduct (penaltyGrad ρ a₁ a₂ lam x)
      (xPos - x) + (lipschitzConst ρ a₁ a₂ / 2 - lam) * ‖WithLp.toLp 2 (xPos - x)‖ ^ 2) +
    q * (penaltyObj ρ a₁ a₂ lam x + dotProduct (penaltyGrad ρ a₁ a₂ lam x) (xNeg - x) +
      (lipschitzConst ρ a₁ a₂ / 2 - lam) * ‖WithLp.toLp 2 (xNeg - x)‖ ^ 2) =
    penaltyObj ρ a₁ a₂ lam x + (lipschitzConst ρ a₁ a₂ / 2 - lam) * (1 - (x j) ^ 2) by
      linear_combination penaltyObj ρ a₁ a₂ lam x * hpq + hlin +
        (lipschitzConst ρ a₁ a₂ / 2 - lam) * hquad]
/-- Global optimality predicate for the smoothed binary problem over `{-1, 1}^N`. -/
def IsSmoothedBinaryOptimal (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ) (xStar : Fin N → ℝ) : Prop :=
  IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ, IsBinaryVec x →
    smoothedObj ρ a₁ a₂ xStar ≤ smoothedObj ρ a₁ a₂ x
theorem isSmoothedBinaryOptimal_iff {ρ : ℝ} {a₁ a₂ : Fin M → Fin N → ℝ} {xStar : Fin N → ℝ} :
    IsSmoothedBinaryOptimal ρ a₁ a₂ xStar ↔ IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ,
      IsBinaryVec x → smoothedObj ρ a₁ a₂ xStar ≤ smoothedObj ρ a₁ a₂ x := by rfl
/-- Global optimality predicate for the penalized box problem over `[-1, 1]^N`. -/
def IsPenaltyBoxOptimal (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (xStar : Fin N → ℝ) : Prop :=
  IsBoxVec xStar ∧ ∀ x : Fin N → ℝ, IsBoxVec x →
    penaltyObj ρ a₁ a₂ lam xStar ≤ penaltyObj ρ a₁ a₂ lam x
theorem isPenaltyBoxOptimal_iff {ρ : ℝ} {a₁ a₂ : Fin M → Fin N → ℝ} {lam : ℝ}
    {xStar : Fin N → ℝ} : IsPenaltyBoxOptimal ρ a₁ a₂ lam xStar ↔ IsBoxVec xStar ∧
      ∀ x : Fin N → ℝ, IsBoxVec x →
        penaltyObj ρ a₁ a₂ lam xStar ≤ penaltyObj ρ a₁ a₂ lam x := by rfl
/-- For $\lambda > L_\varphi / 2$, every optimal penalized box solution is binary. -/
theorem isBinaryVec_of_isPenaltyBoxOptimal {ρ lam : ℝ} (hρ : 0 < ρ)
    {a₁ a₂ : Fin M → Fin N → ℝ} (hlam : lipschitzConst ρ a₁ a₂ / 2 < lam)
    {xStar : Fin N → ℝ} (hOpt : IsPenaltyBoxOptimal ρ a₁ a₂ lam xStar) : IsBinaryVec xStar := by
  rcases isPenaltyBoxOptimal_iff.mp hOpt with ⟨hbox, hmin⟩
  have hupd : ∀ j (c : ℝ), c ∈ Set.Icc (-1 : ℝ) 1 → IsBoxVec (Function.update xStar j c) :=
    fun j c hc ↦ isBoxVec_iff.mpr fun k ↦ by
      by_cases hkj : k = j; · subst hkj; simpa using hc
      · rw [Function.update_of_ne hkj]; exact isBoxVec_iff.mp hbox k
  refine isBinaryVec_iff.mpr fun j ↦ ?_; by_contra hnot; push Not at hnot
  have hmem := isBoxVec_iff.mp hbox j
  have hlt1 : -1 < xStar j := lt_of_le_of_ne hmem.1 (Ne.symm hnot.1)
  have hlt2 : xStar j < 1 := lt_of_le_of_ne hmem.2 hnot.2
  have hcomb := convex_comb_penaltyObj_update_le hρ a₁ a₂ lam xStar j hmem
  have hpos := hmin (Function.update xStar j 1) (hupd j 1 ⟨by norm_num, le_rfl⟩)
  have hneg := hmin (Function.update xStar j (-1)) (hupd j (-1) ⟨le_rfl, by norm_num⟩)
  nlinarith [mul_neg_of_neg_of_pos (show lipschitzConst ρ a₁ a₂ / 2 - lam < 0 by linarith)
    (show 0 < 1 - (xStar j) ^ 2 by nlinarith)]
/-- Extreme-point pursuit exact penalty equivalence for $\lambda > L_\varphi / 2$. -/
theorem isPenaltyBoxOptimal_iff_isSmoothedBinaryOptimal {ρ lam : ℝ} (hρ : 0 < ρ)
    {a₁ a₂ : Fin M → Fin N → ℝ} (hlam : lipschitzConst ρ a₁ a₂ / 2 < lam) (xStar : Fin N → ℝ) :
    IsPenaltyBoxOptimal ρ a₁ a₂ lam xStar ↔ IsSmoothedBinaryOptimal ρ a₁ a₂ xStar := by
  have hbox_eq : ∀ y : Fin N → ℝ, y ∈ Set.Icc (-1 : Fin N → ℝ) 1 ↔ IsBoxVec y := fun y ↦ by
    rw [← setOf_isBoxVec_eq_Icc]; rfl
  refine ⟨fun hOpt ↦ ?_, fun hBinOpt ↦ ?_⟩
  · have hxBin := isBinaryVec_of_isPenaltyBoxOptimal hρ hlam hOpt
    refine isSmoothedBinaryOptimal_iff.mpr ⟨hxBin, fun x hx ↦ ?_⟩
    have hpen := (isPenaltyBoxOptimal_iff.mp hOpt).2 x hx.isBoxVec
    rw [penaltyObj_def, penaltyObj_def, hxBin.norm_sq_toLp_eq, hx.norm_sq_toLp_eq] at hpen
    linarith
  · rcases isSmoothedBinaryOptimal_iff.mp hBinOpt with ⟨hxStarBin, hminBin⟩
    have hcont : Continuous (penaltyObj ρ a₁ a₂ lam) :=
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasGradientAt_penaltyObj hρ a₁ a₂ lam z).continuousAt).comp (PiLp.continuous_toLp 2 _)
    obtain ⟨yStar, hyMem, hyMin⟩ := isCompact_Icc.exists_isMinOn
      ⟨xStar, (hbox_eq xStar).mpr hxStarBin.isBoxVec⟩ hcont.continuousOn
    have hyOpt : IsPenaltyBoxOptimal ρ a₁ a₂ lam yStar := isPenaltyBoxOptimal_iff.mpr
      ⟨(hbox_eq yStar).mp hyMem, fun y hy ↦ hyMin ((hbox_eq y).mpr hy)⟩
    have hyBin := isBinaryVec_of_isPenaltyBoxOptimal hρ hlam hyOpt
    refine isPenaltyBoxOptimal_iff.mpr ⟨hxStarBin.isBoxVec, fun x hxBox ↦ ?_⟩
    have hxy : penaltyObj ρ a₁ a₂ lam xStar ≤ penaltyObj ρ a₁ a₂ lam yStar := by
      rw [penaltyObj_def, penaltyObj_def, hxStarBin.norm_sq_toLp_eq, hyBin.norm_sq_toLp_eq]
      linarith [hminBin yStar hyBin]
    exact hxy.trans ((isPenaltyBoxOptimal_iff.mp hyOpt).2 x hxBox)

/-! ### 4. Alternate Barzilai–Borwein method and GLL nonmonotone line search -/

/-- Alternate Barzilai–Borwein (ABB) step size $\alpha_\ell$. -/
noncomputable def abbStepSize (ell : ℕ) (s beta : Fin N → ℝ) : ℝ :=
  if Even ell then ‖WithLp.toLp 2 s‖ ^ 2 / |dotProduct s beta|
  else |dotProduct s beta| / ‖WithLp.toLp 2 beta‖ ^ 2
theorem abbStepSize_def (ell : ℕ) (s beta : Fin N → ℝ) : abbStepSize ell s beta =
    if Even ell then ‖WithLp.toLp 2 s‖ ^ 2 / |dotProduct s beta|
    else |dotProduct s beta| / ‖WithLp.toLp 2 beta‖ ^ 2 := by rfl
theorem abbStepSize_of_even {ell : ℕ} (hell : Even ell) (s beta : Fin N → ℝ) :
    abbStepSize ell s beta = ‖WithLp.toLp 2 s‖ ^ 2 / |dotProduct s beta| := by
  simp [abbStepSize_def, hell]
theorem abbStepSize_of_odd {ell : ℕ} (hell : Odd ell) (s beta : Fin N → ℝ) :
    abbStepSize ell s beta = |dotProduct s beta| / ‖WithLp.toLp 2 beta‖ ^ 2 := by
  simp [abbStepSize_def, Nat.not_even_iff_odd.mpr hell]
theorem abbStepSize_nonneg (ell : ℕ) (s beta : Fin N → ℝ) : 0 ≤ abbStepSize ell s beta := by
  rw [abbStepSize_def]; split_ifs <;> positivity
theorem abbStepSize_pos (ell : ℕ) {s beta : Fin N → ℝ} (hdot : dotProduct s beta ≠ 0) :
    0 < abbStepSize ell s beta := by
  have hs : WithLp.toLp 2 s ≠ 0 := fun h ↦
    hdot (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct z.ofLp beta) h)
  have hb : WithLp.toLp 2 beta ≠ 0 := fun h ↦
    hdot (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ dotProduct s z.ofLp) h)
  rw [abbStepSize_def]; split_ifs
  · exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hs)) (abs_pos.mpr hdot)
  · exact div_pos (abs_pos.mpr hdot) (sq_pos_of_pos (norm_pos_iff.mpr hb))
/-- Coordinatewise projection $[x]_{-1}^1$ onto $[-1, 1]^N$. -/
def vecProjBox (x : Fin N → ℝ) : Fin N → ℝ := fun j ↦ projIcc (-1) 1 (x j)
theorem vecProjBox_def (x : Fin N → ℝ) : vecProjBox x = fun j ↦ projIcc (-1) 1 (x j) := by rfl
@[simp] theorem vecProjBox_apply (x : Fin N → ℝ) (j : Fin N) :
    vecProjBox x j = projIcc (-1) 1 (x j) := by rfl
theorem isBoxVec_vecProjBox (x : Fin N → ℝ) : IsBoxVec (vecProjBox x) :=
  isBoxVec_iff.mpr fun j ↦ projIcc_mem_Icc (by norm_num) (x j)
theorem vecProjBox_eq_self_of_isBoxVec {x : Fin N → ℝ} (hx : IsBoxVec x) : vecProjBox x = x :=
  funext fun j ↦ projIcc_eq_self (isBoxVec_iff.mp hx j)
/-- Projected gradient point $\bar{x}_{\ell+1} = [x_\ell - \alpha_\ell g_\ell]_{-1}^1$. -/
def abbProjectedPoint (x grad : Fin N → ℝ) (α : ℝ) : Fin N → ℝ := vecProjBox (x - α • grad)
theorem abbProjectedPoint_def (x grad : Fin N → ℝ) (α : ℝ) :
    abbProjectedPoint x grad α = vecProjBox (x - α • grad) := by rfl
/-- ABB search direction $d_\ell = \bar{x}_{\ell+1} - x_\ell$. -/
def abbSearchDir (x grad : Fin N → ℝ) (α : ℝ) : Fin N → ℝ := abbProjectedPoint x grad α - x
theorem abbSearchDir_def (x grad : Fin N → ℝ) (α : ℝ) :
    abbSearchDir x grad α = abbProjectedPoint x grad α - x := by rfl
theorem isBoxVec_abbStep {x : Fin N → ℝ} (hx : IsBoxVec x)
    (grad : Fin N → ℝ) (α : ℝ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    IsBoxVec (x + η • abbSearchDir x grad α) := by
  refine isBoxVec_iff.mpr fun j ↦ ?_; have hxj := isBoxVec_iff.mp hx j
  have hproj := isBoxVec_iff.mp (isBoxVec_vecProjBox (x - α • grad)) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abbSearchDir_def, abbProjectedPoint_def,
    Pi.sub_apply]
  exact ⟨by nlinarith [hη.1, hη.2, hxj.1, hproj.1], by nlinarith [hη.1, hη.2, hxj.2, hproj.2]⟩
theorem dotProduct_abbSearchDir_le {α : ℝ} (hα : 0 < α)
    {x : Fin N → ℝ} (hx : IsBoxVec x) (grad : Fin N → ℝ) :
    dotProduct grad (abbSearchDir x grad α) ≤
      -(1 / α) * ‖WithLp.toLp 2 (abbSearchDir x grad α)‖ ^ 2 := by
  have hsum : dotProduct (x - α • grad - abbProjectedPoint x grad α)
      (x - abbProjectedPoint x grad α) ≤ 0 := by
    rw [dotProduct]; refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [Pi.sub_apply, abbProjectedPoint_def, vecProjBox_apply]
    exact mul_sub_projIcc_nonpos (by norm_num) (isBoxVec_iff.mp hx j)
  rw [show dotProduct (x - α • grad - abbProjectedPoint x grad α)
      (x - abbProjectedPoint x grad α) = α * dotProduct grad (abbSearchDir x grad α) +
        ‖WithLp.toLp 2 (abbSearchDir x grad α)‖ ^ 2 by
    simp only [dotProduct, norm_sq_toLp, abbSearchDir_def, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  rw [show -(1 / α) * ‖WithLp.toLp 2 (abbSearchDir x grad α)‖ ^ 2 =
    -‖WithLp.toLp 2 (abbSearchDir x grad α)‖ ^ 2 / α by ring, le_div_iff₀ hα]
  linarith [mul_comm (dotProduct grad (abbSearchDir x grad α)) α]
theorem dotProduct_abbSearchDir_nonpos {α : ℝ} (hα : 0 < α)
    {x : Fin N → ℝ} (hx : IsBoxVec x) (grad : Fin N → ℝ) :
    dotProduct grad (abbSearchDir x grad α) ≤ 0 :=
  (dotProduct_abbSearchDir_le hα hx grad).trans
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [one_div_pos.mpr hα]) (sq_nonneg _))
/-- Stationary-point characterization of `abbSearchDir x grad α = 0` over $[-1, 1]^N$. -/
theorem abbSearchDir_eq_zero_iff {x : Fin N → ℝ} (hx : IsBoxVec x)
    (grad : Fin N → ℝ) {α : ℝ} (hα : 0 < α) :
    abbSearchDir x grad α = 0 ↔ ∀ y : Fin N → ℝ, IsBoxVec y → 0 ≤ dotProduct grad (y - x) := by
  refine ⟨fun hd y hy ↦ ?_, fun hvi ↦ ?_⟩
  · have hproj : abbProjectedPoint x grad α = x :=
      sub_eq_zero.mp (by rwa [abbSearchDir_def] at hd)
    rw [dotProduct]; refine Finset.sum_nonneg fun j _ ↦ ?_
    have hvar := mul_sub_projIcc_nonpos (a := -1) (b := 1) (x := x j - α * grad j)
      (by norm_num) (isBoxVec_iff.mp hy j)
    rw [show projIcc (-1) 1 (x j - α * grad j) = x j by
      simpa [abbProjectedPoint_def] using congrFun hproj j] at hvar
    exact nonneg_of_mul_nonneg_right (show 0 ≤ α * (grad j * (y j - x j)) by nlinarith) hα
  · have hge : 0 ≤ dotProduct grad (abbSearchDir x grad α) := by
      rw [abbSearchDir_def]; exact hvi (abbProjectedPoint x grad α) (isBoxVec_vecProjBox _)
    have hle := dotProduct_abbSearchDir_le hα hx grad
    have hsq0 : ‖WithLp.toLp 2 (abbSearchDir x grad α)‖ ^ 2 = 0 := by
      nlinarith [one_div_pos.mpr hα, sq_nonneg ‖WithLp.toLp 2 (abbSearchDir x grad α)‖]
    exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
/-- Grippo–Lampariello–Lucidi (GLL) nonmonotone line-search acceptance predicate. -/
def IsGLLAcceptable (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (x d : Fin N → ℝ) (fr τ η : ℝ) : Prop :=
  penaltyObj ρ a₁ a₂ lam (x + η • d) ≤ fr + τ * η * dotProduct (penaltyGrad ρ a₁ a₂ lam x) d
theorem isGLLAcceptable_iff {ρ : ℝ} {a₁ a₂ : Fin M → Fin N → ℝ} {lam : ℝ} {x d : Fin N → ℝ}
    {fr τ η : ℝ} : IsGLLAcceptable ρ a₁ a₂ lam x d fr τ η ↔ penaltyObj ρ a₁ a₂ lam (x + η • d) ≤
      fr + τ * η * dotProduct (penaltyGrad ρ a₁ a₂ lam x) d := by rfl
/-- GLL line-search termination: some $\eta \in (0, 1]$ preserves box feasibility and GLL. -/
theorem exists_isGLLAcceptable {ρ : ℝ} (hρ : 0 < ρ)
    (a₁ a₂ : Fin M → Fin N → ℝ) (lam : ℝ) {x : Fin N → ℝ} (hx : IsBoxVec x) {α fr τ : ℝ}
    (hα : 0 < α) (hfr : penaltyObj ρ a₁ a₂ lam x ≤ fr) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let d := abbSearchDir x (penaltyGrad ρ a₁ a₂ lam x) α
    ∃ η ∈ Set.Ioc (0 : ℝ) 1,
      IsBoxVec (x + η • d) ∧ IsGLLAcceptable ρ a₁ a₂ lam x d fr τ η := by
  intro d; let g := penaltyGrad ρ a₁ a₂ lam x
  let L := max (0 : ℝ) (lipschitzConst ρ a₁ a₂ - 2 * lam); have hL_nn : 0 ≤ L := le_max_left 0 _
  let η := min (1 : ℝ) (2 * (1 - τ) / (α * (L + 1))); have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by linarith) (mul_pos hα (by linarith)))
  have hη_le : η ≤ 1 := min_le_left _ _
  refine ⟨η, ⟨hη_pos, hη_le⟩, isBoxVec_abbStep hx g α ⟨hη_pos.le, hη_le⟩, ?_⟩
  rw [isGLLAcceptable_iff]
  have hquad := penaltyObj_le_add_dotProduct_add_quad hρ a₁ a₂ lam x (x + η • d)
  rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul, norm_toLp_smul, abs_of_pos hη_pos,
    mul_pow] at hquad
  have hLη : (L / 2) * η ≤ (1 - τ) / α := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 _)
      (div_nonneg hL_nn zero_le_two)).trans ?_
    rw [show (L / 2) * (2 * (1 - τ) / (α * (L + 1))) = L * (1 - τ) / (α * (L + 1)) by ring,
      div_le_div_iff₀ (mul_pos hα (by linarith)) hα]; nlinarith
  have hstep : (1 - τ) * dotProduct g d + (L / 2) * η * ‖WithLp.toLp 2 d‖ ^ 2 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (dotProduct_abbSearchDir_le hα hx g) h1τ.le
    have h2 := mul_le_mul_of_nonneg_right hLη (sq_nonneg ‖WithLp.toLp 2 d‖)
    linarith [show (1 - τ) * (-(1 / α) * ‖WithLp.toLp 2 d‖ ^ 2) +
      ((1 - τ) / α) * ‖WithLp.toLp 2 d‖ ^ 2 = 0 by ring]
  have hquad2 := mul_le_mul_of_nonneg_right
    (show lipschitzConst ρ a₁ a₂ / 2 - lam ≤ L / 2 by
      linarith [le_max_right 0 (lipschitzConst ρ a₁ a₂ - 2 * lam)])
    (show 0 ≤ η ^ 2 * ‖WithLp.toLp 2 d‖ ^ 2 by positivity)
  have hmulη := mul_nonpos_of_nonneg_of_nonpos hη_pos.le hstep
  change penaltyObj ρ a₁ a₂ lam (x + η • d) ≤ fr + τ * η * dotProduct g d; nlinarith
/-- Nonmonotone GLL reference value `f_r = max_{0 ≤ i < min κ (ℓ + 1)} F_λ(x_{ℓ - i})`. -/
noncomputable def penaltyGllRefVal (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (xSeq : ℕ → Fin N → ℝ) (ell kappa : ℕ) : ℝ :=
  if h : 0 < min kappa (ell + 1) then
    (Finset.range (min kappa (ell + 1))).sup' (Finset.nonempty_range_iff.mpr h.ne')
      fun i ↦ penaltyObj ρ a₁ a₂ lam (xSeq (ell - i))
  else penaltyObj ρ a₁ a₂ lam (xSeq ell)
theorem penaltyGllRefVal_def (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (xSeq : ℕ → Fin N → ℝ) (ell kappa : ℕ) :
    penaltyGllRefVal ρ a₁ a₂ lam xSeq ell kappa = if h : 0 < min kappa (ell + 1) then
        (Finset.range (min kappa (ell + 1))).sup' (Finset.nonempty_range_iff.mpr h.ne')
          fun i ↦ penaltyObj ρ a₁ a₂ lam (xSeq (ell - i))
      else penaltyObj ρ a₁ a₂ lam (xSeq ell) := by rfl
/-- The current iterate value `F_λ(x_ℓ)` always satisfies `F_λ(x_ℓ) ≤ f_r`. -/
theorem penaltyObj_le_penaltyGllRefVal (ρ : ℝ) (a₁ a₂ : Fin M → Fin N → ℝ)
    (lam : ℝ) (xSeq : ℕ → Fin N → ℝ) (ell kappa : ℕ) :
    penaltyObj ρ a₁ a₂ lam (xSeq ell) ≤ penaltyGllRefVal ρ a₁ a₂ lam xSeq ell kappa := by
  rw [penaltyGllRefVal_def]; split_ifs with h
  · exact Finset.le_sup' (f := fun i ↦ penaltyObj ρ a₁ a₂ lam (xSeq (ell - i)))
      (Finset.mem_range.mpr h)
  · exact le_rfl
/-- Genuine-carrier counterexample to the literal $\lambda d_\ell$ step in the GLL display. -/
theorem not_literal_gll_lambda_step_witness :
    let a₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 20; let a₂ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -20
    let x : Fin 1 → ℝ := fun _ ↦ -1 / 2; let lam : ℝ := 2
    let fr : ℝ := penaltyObj 1 a₁ a₂ lam x
    let d : Fin 1 → ℝ := abbSearchDir x (penaltyGrad 1 a₁ a₂ lam x) 1
    IsBoxVec x ∧ 0 < lam ∧ d ≠ 0 ∧ ¬ IsBoxVec (x + lam • d) ∧
      (∀ η : ℝ, 0 < η → fr + (1 / 2) * η * dotProduct (penaltyGrad 1 a₁ a₂ lam x) d <
        penaltyObj 1 a₁ a₂ lam (x + lam • d)) ∧
      (∃ η ∈ Set.Ioc (0 : ℝ) 1,
        IsBoxVec (x + η • d) ∧ IsGLLAcceptable 1 a₁ a₂ lam x d fr (1 / 2) η) := by
  intro a₁ a₂ x lam fr d
  have hx : IsBoxVec x := isBoxVec_iff.mpr fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have hg_val : penaltyGrad 1 a₁ a₂ lam x 0 = -18 := by
    simp only [penaltyGrad_def, smoothedGrad_eq_sum_smul, optTheta1_def, projUnit_def,
      projIcc_def, Fin.sum_univ_one, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, a₁, a₂, lam, x]; norm_num
  have hd_val : d 0 = 3 / 2 := by
    simp only [d, abbSearchDir_def, abbProjectedPoint_def, vecProjBox_apply, projIcc_def,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, hg_val, x]; norm_num
  let f (t : ℝ) : ℝ := 20 * t * projIcc 0 1 ((1 + 40 * t) / 2) -
    20 * t * (1 - projIcc 0 1 ((1 + 40 * t) / 2)) -
    (1 / 2) * (projIcc 0 1 ((1 + 40 * t) / 2) ^ 2 +
      (1 - projIcc 0 1 ((1 + 40 * t) / 2)) ^ 2) - 2 * t ^ 2
  have heval : ∀ z : Fin 1 → ℝ, penaltyObj 1 a₁ a₂ lam z = f (z 0) := fun z ↦ by
    simp only [penaltyObj_def, smoothedObj_def, smoothedInnerTerm_def, norm_sq_toLp,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mulVec, matrixRowPair_apply_zero,
      matrixRowPair_apply_one, optTheta_zero, optTheta_one, optTheta1_def, projUnit_def,
      dotProduct, Pi.sub_apply, a₁, a₂, lam, f]
    rw [show (1 + (20 - -20 : ℝ) * z 0) / (2 * 1) = (1 + 40 * z 0) / 2 by ring]; ring
  have hfr_val : fr = 9 := by
    change penaltyObj 1 a₁ a₂ lam x = 9; rw [heval]; norm_num [f, projIcc_def, x]
  have hpen_y : penaltyObj 1 a₁ a₂ lam (x + lam • d) = 37 := by
    rw [heval]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_val, lam, x]
    norm_num [f, projIcc_def]
  have hdot_gd : dotProduct (penaltyGrad 1 a₁ a₂ lam x) d = -27 := by
    rw [dotProduct, Fin.sum_univ_one, hg_val, hd_val]; norm_num
  refine ⟨hx, by norm_num [lam], fun h0 ↦ by have h := congrFun h0 0; simp [hd_val] at h,
    fun hall ↦ by have h0 := (isBoxVec_iff.mp hall 0).2; simp [hd_val, lam, x] at h0; linarith,
    fun η hη ↦ by rw [hfr_val, hdot_gd, hpen_y]; linarith,
    exists_isGLLAcceptable one_pos a₁ a₂ lam hx one_pos le_rfl ⟨by norm_num, by norm_num⟩⟩
end Papers.arxiv_2407_11079
