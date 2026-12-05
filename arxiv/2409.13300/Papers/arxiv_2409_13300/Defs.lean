module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationMoments
public import PaperLib.Probability.Distributions.TruncatedGaussianQuantiles
public import PaperLib.Statistics.LinearModel.RobustVariance
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Sample LATE Inference under CRE, ReM, and Regression Adjustment

Formalizes all standing assumptions, regularity conditions, experimental designs (`creSubsetMeasure`
and Mahalanobis-distance rerandomization `remMeasure`), point estimators, variance and correlation
estimators (`V_A`, `V_A^{ReM}`, `R_A^2`, `R_A^{*2}`, `V_Q^{\dagger}`), Wald confidence intervals,
Fieller-Anderson-Rubin (FAR) confidence sets, and two-stage confidence sets from Sections 2-6 of
Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Potential Outcomes, Compliers, Sample LATE, and Adjusted Outcomes -/

/-- Indicator function converting a Boolean potential treatment `W i` to `{0, 1}` in `ℝ`. -/
def wReal {ι : Type*} (W : ι → Bool) (i : ι) : ℝ := if W i then 1 else 0

lemma wReal_def {ι : Type*} (W : ι → Bool) :
    wReal W = fun i ↦ if W i then (1 : ℝ) else 0 := by rfl

@[simp] theorem wReal_apply {ι : Type*} (W : ι → Bool) (i : ι) :
    wReal W i = if W i then (1 : ℝ) else 0 := by rfl

/-- Observed real quantity under treatment assignment `Z : ι → Bool`. -/
def obsValue {ι : Type*} (Z : ι → Bool) (q₁ q₀ : ι → ℝ) (i : ι) : ℝ :=
  if Z i then q₁ i else q₀ i

lemma obsValue_def {ι : Type*} (Z : ι → Bool) (q₁ q₀ : ι → ℝ) :
    obsValue Z q₁ q₀ = fun i ↦ if Z i then q₁ i else q₀ i := by rfl

@[simp] theorem obsValue_apply {ι : Type*} (Z : ι → Bool) (q₁ q₀ : ι → ℝ) (i : ι) :
    obsValue Z q₁ q₀ i = if Z i then q₁ i else q₀ i := by rfl

/-- Assumption 1 (Section 2): existence of at least one complier and monotonicity
(no defiers), expressed on Boolean potential treatments `W₁, W₀ : ι → Bool`. -/
def Assumption1 {ι : Type*} (W₁ W₀ : ι → Bool) : Prop :=
  (∃ i : ι, W₁ i ≠ W₀ i) ∧ ∀ i : ι, W₀ i ≤ W₁ i

lemma Assumption1_def {ι : Type*} (W₁ W₀ : ι → Bool) :
    Assumption1 W₁ W₀ ↔ (∃ i : ι, W₁ i ≠ W₀ i) ∧ ∀ i : ι, W₀ i ≤ W₁ i := by rfl

/-- Exclusion restriction (Section 2): potential outcomes depend on assignment only through
treatment received (`Y_i(1) = Y_i(0)` whenever `W_i(1) = W_i(0)`). -/
def ExclusionRestriction {ι : Type*} (W₁ W₀ : ι → Bool) (Y₁ Y₀ : ι → ℝ) : Prop :=
  ∀ i : ι, W₁ i = W₀ i → Y₁ i = Y₀ i

lemma ExclusionRestriction_def {ι : Type*} (W₁ W₀ : ι → Bool) (Y₁ Y₀ : ι → ℝ) :
    ExclusionRestriction W₁ W₀ Y₁ Y₀ ↔ ∀ i : ι, W₁ i = W₀ i → Y₁ i = Y₀ i := by rfl

/-- Finset of complier units `{i | W₁ i = true ∧ W₀ i = false}`. -/
def complierSet {ι : Type*} [Fintype ι] (W₁ W₀ : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ W₁ i = true ∧ W₀ i = false

lemma complierSet_def {ι : Type*} [Fintype ι] (W₁ W₀ : ι → Bool) :
    complierSet W₁ W₀ = Finset.univ.filter fun i ↦ W₁ i = true ∧ W₀ i = false := by rfl

@[simp] theorem mem_complierSet {ι : Type*} [Fintype ι] (W₁ W₀ : ι → Bool) (i : ι) :
    i ∈ complierSet W₁ W₀ ↔ W₁ i = true ∧ W₀ i = false := by
  rw [complierSet_def]; simp

/-- Sample average effect of assignment on treatment receipt `τ_W = n_co / n`. -/
def tauW {ι : Type*} [Fintype ι] (W₁ W₀ : ι → Bool) : ℝ :=
  fpMean (wReal W₁) - fpMean (wReal W₀)

lemma tauW_def {ι : Type*} [Fintype ι] (W₁ W₀ : ι → Bool) :
    tauW W₁ W₀ = fpMean (wReal W₁) - fpMean (wReal W₀) := by rfl

/-- Sample average effect of assignment on outcome `τ_Y = Ȳ(1) - Ȳ(0)`. -/
def tauY {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) : ℝ := fpMean Y₁ - fpMean Y₀

lemma tauY_def {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) :
    tauY Y₁ Y₀ = fpMean Y₁ - fpMean Y₀ := by rfl

/-- Sample Local Average Treatment Effect (LATE) `τ = τ_Y / τ_W`. -/
def complierLATE {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  tauY Y₁ Y₀ / tauW W₁ W₀

lemma complierLATE_def {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    complierLATE Y₁ Y₀ W₁ W₀ = tauY Y₁ Y₀ / tauW W₁ W₀ := by rfl

/-- Direct sample LATE formula `(1 / n_co) * ∑_{i ∈ co} (Y_i(1) - Y_i(0))`. -/
def complierDirectLATE {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  (∑ i ∈ complierSet W₁ W₀, (Y₁ i - Y₀ i)) / ((complierSet W₁ W₀).card : ℝ)

lemma complierDirectLATE_def {ι : Type*} [Fintype ι] (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    complierDirectLATE Y₁ Y₀ W₁ W₀ =
      (∑ i ∈ complierSet W₁ W₀, (Y₁ i - Y₀ i)) / ((complierSet W₁ W₀).card : ℝ) := by rfl

/-- Adjusted potential outcome `A_i(z; c) = Y_i(z) - c * W_i(z)`. -/
def adjPot {ι : Type*} (Y : ι → ℝ) (W : ι → Bool) (c : ℝ) (i : ι) : ℝ :=
  Y i - c * wReal W i

lemma adjPot_def {ι : Type*} (Y : ι → ℝ) (W : ι → Bool) (c : ℝ) :
    adjPot Y W c = fun i ↦ Y i - c * wReal W i := by rfl

@[simp] theorem adjPot_apply {ι : Type*} (Y : ι → ℝ) (W : ι → Bool) (c : ℝ) (i : ι) :
    adjPot Y W c i = Y i - c * wReal W i := by rfl

/-- Exact Neyman variance `𝕍_A` of `τ̂_A = τ̂_Y - τ τ̂_W` under CRE (`\eqref{def_bV_A}`). -/
def popVarA {ι : Type*} [Fintype ι] (n₁ : ℕ) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  let τ := complierLATE Y₁ Y₀ W₁ W₀
  neymanVar n₁ (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ)

lemma popVarA_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popVarA n₁ Y₁ Y₀ W₁ W₀ =
      neymanVar n₁ (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) := by rfl

/-- Conservative super-population-style variance bound `𝕍_A^+ = S²_{A(1)} / n₁ + S²_{A(0)} / n₀`. -/
def popVarAPlus {ι : Type*} [Fintype ι] (n₁ : ℕ) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  let τ := complierLATE Y₁ Y₀ W₁ W₀
  fpVar (adjPot Y₁ W₁ τ) / (n₁ : ℝ) +
    fpVar (adjPot Y₀ W₀ τ) / ((Fintype.card ι - n₁ : ℕ) : ℝ)

lemma popVarAPlus_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popVarAPlus n₁ Y₁ Y₀ W₁ W₀ =
      fpVar (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀)) / (n₁ : ℝ) +
        fpVar (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) /
          ((Fintype.card ι - n₁ : ℕ) : ℝ) := by rfl

/-! ### 2. Covariates, Mahalanobis Rerandomization (ReM), and Projection Variances -/

/-- Centered covariate condition `x̄ = 0` (`\overline{x} = 0`, Section 3). -/
def IsCenteredCovariates {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : Prop :=
  ∀ k : Fin K, fpMean (fun i ↦ x i k) = 0

lemma IsCenteredCovariates_def {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    IsCenteredCovariates x ↔ ∀ k : Fin K, fpMean (fun i ↦ x i k) = 0 := by rfl

/-- Finite-population covariate covariance matrix `𝕊_{xx}` (`\eqref{eq:Cov}`). -/
def covMatrixX {ι : Type*} [Fintype ι] {K : ℕ} (x : ι → EuclideanSpace ℝ (Fin K)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦ fpCov (fun i ↦ x i a) (fun i ↦ x i b)

lemma covMatrixX_def {ι : Type*} [Fintype ι] {K : ℕ} (x : ι → EuclideanSpace ℝ (Fin K)) :
    covMatrixX x = Matrix.of fun a b ↦ fpCov (fun i ↦ x i a) (fun i ↦ x i b) := by rfl

@[simp] theorem covMatrixX_apply {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) (a b : Fin K) :
    covMatrixX x a b = fpCov (fun i ↦ x i a) (fun i ↦ x i b) := by rfl

/-- Finite-population covariance vector `𝕊_{Q, x}` between potential vector `q` and `x`. -/
def fpCovQX {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin K)) :
    Fin K → ℝ :=
  fun k ↦ fpCov q (fun i ↦ x i k)

lemma fpCovQX_def {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    fpCovQX q x = fun k ↦ fpCov q (fun i ↦ x i k) := by rfl

@[simp] theorem fpCovQX_apply {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    fpCovQX q x k = fpCov q (fun i ↦ x i k) := by rfl

/-- Finite-population linear-projection variance `𝕊_{Q|x}² = 𝕊_{Q,x}ᵀ 𝕊_{xx}⁻¹ 𝕊_{Q,x}`. -/
def fpVarProj {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin K)) :
    ℝ :=
  fpCovQX q x ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ fpCovQX q x)

lemma fpVarProj_def {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    fpVarProj q x = fpCovQX q x ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ fpCovQX q x) := by rfl

/-- Difference-in-means vector `τ̂_x` of covariates under assignment `Z`. -/
def diffInMeansX {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) : Fin K → ℝ :=
  fun k ↦ fpDiffInMeans Z (fun i ↦ x i k) (fun i ↦ x i k)

lemma diffInMeansX_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    diffInMeansX Z x = fun k ↦ fpDiffInMeans Z (fun i ↦ x i k) (fun i ↦ x i k) := by rfl

@[simp] theorem diffInMeansX_apply {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    diffInMeansX Z x k = fpDiffInMeans Z (fun i ↦ x i k) (fun i ↦ x i k) := by rfl

/-- Mahalanobis distance `M(Z, X) = (n₁ n₀ / n) τ̂_xᵀ 𝕊_{xx}⁻¹ τ̂_x` (`\eqref{eq:MD}`). -/
def mahaDist {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Z : ι → Bool) : ℝ :=
  ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) *
    (diffInMeansX Z x ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ diffInMeansX Z x))

lemma mahaDist_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Z : ι → Bool) :
    mahaDist n₁ x Z = ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) *
      (diffInMeansX Z x ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ diffInMeansX Z x)) := by rfl

/-- Rerandomization acceptance event `{Z | M(Z, X) ≤ a}` under threshold `a`. -/
def remEvent {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (a : ℝ) : Set (ι → Bool) :=
  {Z : ι → Bool | mahaDist n₁ x Z ≤ a}

lemma remEvent_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (a : ℝ) : remEvent n₁ x a = {Z : ι → Bool | mahaDist n₁ x Z ≤ a} := by rfl

@[simp] theorem mem_remEvent {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (a : ℝ) (Z : ι → Bool) :
    Z ∈ remEvent n₁ x a ↔ mahaDist n₁ x Z ≤ a := by rfl

/-- Mahalanobis-distance rerandomization (ReM) probability measure `ℙ_CRE[· | M(Z, X) ≤ a]`. -/
def remMeasure {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (a : ℝ) : Measure (ι → Bool) :=
  (creSubsetMeasure ι n₁)[|remEvent n₁ x a]

lemma remMeasure_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (a : ℝ) : remMeasure n₁ x a = (creSubsetMeasure ι n₁)[|remEvent n₁ x a] := by rfl

/-- Covariate-explained finite-population variance `𝕍_{A|x}` (`\eqref{def_bR2_A}`). -/
def popVarAx {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  let τ := complierLATE Y₁ Y₀ W₁ W₀
  let A₁ := adjPot Y₁ W₁ τ
  let A₀ := adjPot Y₀ W₀ τ
  fpVarProj A₁ x / (n₁ : ℝ) + fpVarProj A₀ x / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
    fpVarProj (fun i ↦ A₁ i - A₀ i) x / (Fintype.card ι : ℝ)

lemma popVarAx_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popVarAx n₁ x Y₁ Y₀ W₁ W₀ =
      fpVarProj (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀)) x / (n₁ : ℝ) +
        fpVarProj (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) x /
          ((Fintype.card ι - n₁ : ℕ) : ℝ) -
        fpVarProj (fun i ↦ adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀) i -
          adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀) i) x / (Fintype.card ι : ℝ) := by rfl

/-- Squared multiple correlation `ℝ_A^2 = 𝕍_{A|x} / 𝕍_A` (`\eqref{def_bR2_A}`). -/
def popR2A {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  popVarAx n₁ x Y₁ Y₀ W₁ W₀ / popVarA n₁ Y₁ Y₀ W₁ W₀

lemma popR2A_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popR2A n₁ x Y₁ Y₀ W₁ W₀ =
      popVarAx n₁ x Y₁ Y₀ W₁ W₀ / popVarA n₁ Y₁ Y₀ W₁ W₀ := by rfl

/-- Upper-bound finite-population ReM variance `𝕍_A^{+, ReM}` (`\eqref{def_bV_A_ReM_plus}`). -/
def popVarAReMPlus {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  let τ := complierLATE Y₁ Y₀ W₁ W₀
  let A₁ := adjPot Y₁ W₁ τ
  let A₀ := adjPot Y₀ W₀ τ
  fpVar A₁ / (n₁ : ℝ) + fpVar A₀ / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
    fpVarProj (fun i ↦ A₁ i - A₀ i) x / (Fintype.card ι : ℝ)

lemma popVarAReMPlus_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ =
      fpVar (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀)) / (n₁ : ℝ) +
        fpVar (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
        fpVarProj (fun i ↦ adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀) i -
          adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀) i) x / (Fintype.card ι : ℝ) := by rfl

/-- Lower bound `ℝ_A^{2-} = 𝕍_{A|x} / 𝕍_A^{+, ReM}` (`\eqref{def_bR2_A_minus}`). -/
def popR2AMinus {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (x : ι → EuclideanSpace ℝ (Fin K))
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  popVarAx n₁ x Y₁ Y₀ W₁ W₀ / popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀

lemma popR2AMinus_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    popR2AMinus n₁ x Y₁ Y₀ W₁ W₀ =
      popVarAx n₁ x Y₁ Y₀ W₁ W₀ / popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ := by rfl

/-! ### 3. Regularity Conditions (Conditions 1-3 and Non-Degenerate Variance Guards) -/

/-- Condition 1: strong-instrument condition `liminf_{n → ∞} τ_W > 0`. -/
def Condition1 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (W₁ W₀ : ∀ n, ι n → Bool) : Prop :=
  ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ tauW (W₁ n) (W₀ n)

lemma Condition1_def {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (W₁ W₀ : ∀ n, ι n → Bool) :
    Condition1 W₁ W₀ ↔ ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ tauW (W₁ n) (W₀ n) := by rfl

/-- Condition 2: CRE finite-population Lindeberg-Feller regularity
conditions `(1)` treatment proportion limit in `(0, 1)`, `(2)` bounded scaled variance `n 𝕍_A`,
and `(3)` Lindeberg max-square decay (with positivity of `𝕍_A` guarding division). -/
structure Condition2 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) : Prop where
  prop_limit : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)
  var_upper : ∃ M : ℝ, ∀ᶠ n in atTop,
    (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ≤ M
  var_pos : ∀ᶠ n in atTop, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  lindeberg_true : Tendsto (fun n ↦
    let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    fpMaxSq (fun i ↦ A₁ i - fpMean A₁) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 0)
  lindeberg_false : Tendsto (fun n ↦
    let A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    fpMaxSq (fun i ↦ A₀ i - fpMean A₀) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 0)

/-- Condition 3: ReM regularity conditions from Li and Ding (2020),
consisting of `(1)` treatment proportion limit in `(0, 1)`, `(2)` finite limits of finite-population
second moments with non-singular covariate covariance limit, and `(3)` `max / n → 0` decay. -/
structure Condition3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ)
    (W₁ W₀ : ∀ n, ι n → Bool) : Prop where
  prop_limit : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)
  var_A₁_limit : ∃ s₁ : ℝ, Tendsto (fun n ↦
    fpVar (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁)
  var_A₀_limit : ∃ s₀ : ℝ, Tendsto (fun n ↦
    fpVar (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀)
  var_Adiff_limit : ∃ sd : ℝ, Tendsto (fun n ↦
    let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd)
  cov_X_limit : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
    Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx)
  cov_A₁X_limit : ∃ sx₁ : Fin K → ℝ, Tendsto (fun n ↦
    fpCovQX (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
    atTop (𝓝 sx₁)
  cov_A₀X_limit : ∃ sx₀ : Fin K → ℝ, Tendsto (fun n ↦
    fpCovQX (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
    atTop (𝓝 sx₀)
  max_A₁_decay : Tendsto (fun n ↦
    let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    fpMaxSq (fun i ↦ A₁ i - fpMean A₁) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0)
  max_A₀_decay : Tendsto (fun n ↦
    let A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    fpMaxSq (fun i ↦ A₀ i - fpMean A₀) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0)
  max_X_decay : Tendsto (fun n ↦
    fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0)

/-- Non-degenerate limiting finite-population variance `liminf_{n → ∞} n 𝕍_A > 0`
(repaired guard missing from Condition 3 in `arXiv:2409.13300v1`). -/
def NonDegenerateVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) : Prop :=
  ∃ δ > 0, ∀ᶠ n in atTop,
    δ ≤ (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)

lemma NonDegenerateVarA_def {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) :
    NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ ↔ ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by rfl

/-- Non-degenerate limiting regression-adjusted residual variance
`liminf_{n → ∞} n 𝕍_A (1 - ℝ_A^2) > 0` (repaired guard for Section 6). -/
def NonDegenerateResidualVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ)
    (W₁ W₀ : ∀ n, ι n → Bool) : Prop :=
  ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ (Fintype.card (ι n) : ℝ) *
    (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
      popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))

lemma NonDegenerateResidualVarA_def {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ)
    (W₁ W₀ : ∀ n, ι n → Bool) :
    NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀ ↔ ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ (Fintype.card (ι n) : ℝ) *
        (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by rfl

/-! ### 4. Estimators, Variance Estimators, and Correlation Bounds (CRE, ReM, Reg) -/

/-- Wald estimator `τ̂_Wald = τ̂_Y / τ̂_W` (`\eqref{est_Wald}`). -/
def tauHatWald {ι : Type*} [Fintype ι] (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  fpDiffInMeans Z Y₁ Y₀ / fpDiffInMeans Z (wReal W₁) (wReal W₀)

lemma tauHatWald_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    tauHatWald Z Y₁ Y₀ W₁ W₀ =
      fpDiffInMeans Z Y₁ Y₀ / fpDiffInMeans Z (wReal W₁) (wReal W₀) := by rfl

/-- CRE sample covariance estimator `C_QR = S_{Q(1), R(1)} / n₁ + S_{Q(0), R(0)} / n₀`. -/
def creCovEst {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ r₁ r₀ : ι → ℝ) : ℝ :=
  armCov Z q₁ r₁ true / (n₁ : ℝ) +
    armCov Z q₀ r₀ false / ((Fintype.card ι - n₁ : ℕ) : ℝ)

lemma creCovEst_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    creCovEst n₁ Z q₁ q₀ r₁ r₀ =
      armCov Z q₁ r₁ true / (n₁ : ℝ) +
        armCov Z q₀ r₀ false / ((Fintype.card ι - n₁ : ℕ) : ℝ) := by rfl

/-- CRE sample variance estimator `V_Q = S²_{Q(1)} / n₁ + S²_{Q(0)} / n₀`. -/
def creVarEst {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ : ι → ℝ) : ℝ :=
  creCovEst n₁ Z q₁ q₀ q₁ q₀

lemma creVarEst_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ : ι → ℝ) :
    creVarEst n₁ Z q₁ q₀ = creCovEst n₁ Z q₁ q₀ q₁ q₀ := by rfl

/-- Sample arm-`z` covariate covariance matrix `S_{xx, z}` (Section 5). -/
def armCovX {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K))
    (z : Bool) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦ armCov Z (fun i ↦ x i a) (fun i ↦ x i b) z

lemma armCovX_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovX Z x z = Matrix.of fun a b ↦ armCov Z (fun i ↦ x i a) (fun i ↦ x i b) z := by rfl

@[simp] theorem armCovX_apply {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) (a b : Fin K) :
    armCovX Z x z a b = armCov Z (fun i ↦ x i a) (fun i ↦ x i b) z := by rfl

/-- Arm-`z` sample cross-covariance vector `S_{Q(z), x}` (Section 5). -/
def armCovQX {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) : Fin K → ℝ :=
  fun k ↦ armCov Z q (fun i ↦ x i k) z

lemma armCovQX_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovQX Z q x z = fun k ↦ armCov Z q (fun i ↦ x i k) z := by rfl

@[simp] theorem armCovQX_apply {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) (k : Fin K) :
    armCovQX Z q x z k = armCov Z q (fun i ↦ x i k) z := by rfl

/-- Arm-`z` projection variance estimator `S²_{Q(z)|x} = S_{Q(z),x}ᵀ S_{xx,z}⁻¹ S_{Q(z),x}`. -/
def armVarProjEst {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) : ℝ :=
  armCovQX Z q x z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armCovQX Z q x z)

lemma armVarProjEst_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armVarProjEst Z q x z = armCovQX Z q x z ⬝ᵥ ((armCovX Z x z)⁻¹ *ᵥ armCovQX Z q x z) := by rfl

/-- ReM sample covariance estimator `C_{QR}^{ReM}` (`\eqref{def V_W_prime}`). -/
def remCovEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ r₁ r₀ : ι → ℝ) : ℝ :=
  let dq : Fin K → ℝ := fun k ↦ armCovQX Z q₁ x true k - armCovQX Z q₀ x false k
  let dr : Fin K → ℝ := fun k ↦ armCovQX Z r₁ x true k - armCovQX Z r₀ x false k
  creCovEst n₁ Z q₁ q₀ r₁ r₀ - (dq ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ dr)) / (Fintype.card ι : ℝ)

lemma remCovEst_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    remCovEst n₁ Z x q₁ q₀ r₁ r₀ = creCovEst n₁ Z q₁ q₀ r₁ r₀ -
      ((fun k ↦ armCovQX Z q₁ x true k - armCovQX Z q₀ x false k) ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ
        (fun k ↦ armCovQX Z r₁ x true k - armCovQX Z r₀ x false k))) /
        (Fintype.card ι : ℝ) := by rfl

/-- ReM sample variance estimator `V_Q^{ReM}` (`\eqref{def_VA_ReM}`, `\eqref{def V_W_prime}`). -/
def remVarEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) : ℝ :=
  remCovEst n₁ Z x q₁ q₀ q₁ q₀

lemma remVarEst_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) :
    remVarEst n₁ Z x q₁ q₀ = remCovEst n₁ Z x q₁ q₀ q₁ q₀ := by rfl

/-- Estimated covariate-explained covariance `C_{QR|x}` (`\eqref{def_VAx}`, Appendix S1). -/
def remProjCovEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ r₁ r₀ : ι → ℝ) : ℝ :=
  let dq : Fin K → ℝ := fun k ↦ armCovQX Z q₁ x true k - armCovQX Z q₀ x false k
  let dr : Fin K → ℝ := fun k ↦ armCovQX Z r₁ x true k - armCovQX Z r₀ x false k
  (armCovQX Z q₁ x true ⬝ᵥ ((armCovX Z x true)⁻¹ *ᵥ armCovQX Z r₁ x true)) / (n₁ : ℝ) +
    (armCovQX Z q₀ x false ⬝ᵥ ((armCovX Z x false)⁻¹ *ᵥ armCovQX Z r₀ x false)) /
      ((Fintype.card ι - n₁ : ℕ) : ℝ) -
    (dq ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ dr)) / (Fintype.card ι : ℝ)

lemma remProjCovEst_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    remProjCovEst n₁ Z x q₁ q₀ r₁ r₀ =
      (armCovQX Z q₁ x true ⬝ᵥ ((armCovX Z x true)⁻¹ *ᵥ armCovQX Z r₁ x true)) / (n₁ : ℝ) +
        (armCovQX Z q₀ x false ⬝ᵥ ((armCovX Z x false)⁻¹ *ᵥ armCovQX Z r₀ x false)) /
          ((Fintype.card ι - n₁ : ℕ) : ℝ) -
        ((fun k ↦ armCovQX Z q₁ x true k - armCovQX Z q₀ x false k) ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ
          (fun k ↦ armCovQX Z r₁ x true k - armCovQX Z r₀ x false k))) /
          (Fintype.card ι : ℝ) := by rfl

/-- Estimated covariate-explained variance `V_{Q|x}` (`\eqref{def_VAx}`). -/
def remProjVarEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) : ℝ :=
  remProjCovEst n₁ Z x q₁ q₀ q₁ q₀

lemma remProjVarEst_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) :
    remProjVarEst n₁ Z x q₁ q₀ = remProjCovEst n₁ Z x q₁ q₀ q₁ q₀ := by rfl

/-- Raw ratio `R²_A(t) = V_{A|x}(t) / V_A^{ReM}(t)` as a function of candidate `t`
(`\eqref{def_R2A_tau}`). -/
def remR2Ratio {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (t : ℝ) : ℝ :=
  let vYx := remProjVarEst n₁ Z x Y₁ Y₀
  let vWx := remProjVarEst n₁ Z x (wReal W₁) (wReal W₀)
  let cYWx := remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
  let vY := remVarEst n₁ Z x Y₁ Y₀
  let vW := remVarEst n₁ Z x (wReal W₁) (wReal W₀)
  let cYW := remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
  (vYx - 2 * t * cYWx + t ^ 2 * vWx) / (vY - 2 * t * cYW + t ^ 2 * vW)

lemma remR2Ratio_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (t : ℝ) :
    remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t =
      (remProjVarEst n₁ Z x Y₁ Y₀ -
          2 * t * remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
          t ^ 2 * remProjVarEst n₁ Z x (wReal W₁) (wReal W₀)) /
        (remVarEst n₁ Z x Y₁ Y₀ -
          2 * t * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
          t ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀)) := by rfl

/-- Clamped ReM plug-in squared correlation `R̂²_A` at `t = τ̂_Wald`, clamped to `[0, 1]`
(Section 5.1, L372). -/
def remR2Hat {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀)))

lemma remR2Hat_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀ =
      min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀))) := by rfl

/-- First-stage treatment squared correlation `R̂²_W` (`\eqref{def_R2A}` applied to `W`),
clamped to `[0, 1]`. -/
def remR2W {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) : ℝ :=
  min 1 (max 0 (remProjVarEst n₁ Z x (wReal W₁) (wReal W₀) /
    remVarEst n₁ Z x (wReal W₁) (wReal W₀)))

lemma remR2W_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) :
    remR2W n₁ Z x W₁ W₀ = min 1 (max 0 (remProjVarEst n₁ Z x (wReal W₁) (wReal W₀) /
      remVarEst n₁ Z x (wReal W₁) (wReal W₀))) := by rfl

/-- Global infimum `R^{*2}_A` of clamped `R_A^2(t)` over `t ∈ ℝ` (Section 5.2). -/
def remR2Star {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  sInf (Set.range fun t : ℝ ↦ min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t)))

lemma remR2Star_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ =
      sInf (Set.range fun t : ℝ ↦ min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t))) := by rfl

/-- Lin (2013) regression-adjusted OLS coefficient `τ̂_{Q|x}` (`Sum.inl 1` of
`interactionDesign Z x`, Section 6). -/
def regEst {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) : ℝ :=
  multipleOlsEstimate (interactionDesign Z x) q (Sum.inl 1)

lemma regEst_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) :
    regEst Z x q = multipleOlsEstimate (interactionDesign Z x) q (Sum.inl 1) := by rfl

/-- Regression-adjusted Wald estimator `τ̂_{Wald|x} = τ̂_{Y|x} / τ̂_{W|x}` (`\eqref{est_adj}`). -/
def tauHatWaldReg {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) : ℝ :=
  regEst Z x (obsValue Z Y₁ Y₀) / regEst Z x (obsValue Z (wReal W₁) (wReal W₀))

lemma tauHatWaldReg_def {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    tauHatWaldReg Z x Y₁ Y₀ W₁ W₀ =
      regEst Z x (obsValue Z Y₁ Y₀) /
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) := by rfl

/-- Heteroskedasticity-consistent covariance estimator `C_{QR}^†` (`m = 0` EHW, `1` HC2, `2` HC3)
for `regEst Z x` (`(1, 1)` treatment entry of `hcCrossCovMatrix`). -/
def regCovEst {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q r : ι → ℝ) : ℝ :=
  hcCrossCovMatrix m (interactionDesign Z x) q r (Sum.inl 1) (Sum.inl 1)

lemma regCovEst_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q r : ι → ℝ) :
    regCovEst m Z x q r =
      hcCrossCovMatrix m (interactionDesign Z x) q r (Sum.inl 1) (Sum.inl 1) := by rfl

/-- Heteroskedasticity-consistent variance estimator `V_Q^†` (`m = 0` EHW, `1` HC2, `2` HC3). -/
def regVarEst {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) : ℝ :=
  hcCovMatrix m (interactionDesign Z x) q (Sum.inl 1) (Sum.inl 1)

lemma regVarEst_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) :
    regVarEst m Z x q =
      hcCovMatrix m (interactionDesign Z x) q (Sum.inl 1) (Sum.inl 1) := by rfl

/-! ### 5. Confidence Intervals, FAR Confidence Sets, and Two-Stage Procedures -/

/-- Wald confidence interval `[τ̂ - z * se, τ̂ + z * se]`. -/
def waldInterval (τHat se z : ℝ) : Set ℝ :=
  Icc (τHat - z * se) (τHat + z * se)

lemma waldInterval_def (τHat se z : ℝ) :
    waldInterval τHat se z = Icc (τHat - z * se) (τHat + z * se) := by rfl

@[simp] theorem mem_waldInterval (τHat se z t : ℝ) :
    t ∈ waldInterval τHat se z ↔ τHat - z * se ≤ t ∧ t ≤ τHat + z * se := by
  rw [waldInterval_def]; exact mem_Icc

/-- Generic Fieller-Anderson-Rubin (FAR) confidence set
`{t | (τ̂_Y - t τ̂_W)^2 ≤ z^2 (vY - 2 t cYW + t^2 vW)}`. -/
def farSet (τHatY τHatW vY cYW vW z : ℝ) : Set ℝ :=
  {t : ℝ | (τHatY - t * τHatW) ^ 2 ≤ z ^ 2 * (vY - 2 * t * cYW + t ^ 2 * vW)}

lemma farSet_def (τHatY τHatW vY cYW vW z : ℝ) :
    farSet τHatY τHatW vY cYW vW z =
      {t : ℝ | (τHatY - t * τHatW) ^ 2 ≤ z ^ 2 * (vY - 2 * t * cYW + t ^ 2 * vW)} := by rfl

@[simp] theorem mem_farSet (τHatY τHatW vY cYW vW z t : ℝ) :
    t ∈ farSet τHatY τHatW vY cYW vW z ↔
      (τHatY - t * τHatW) ^ 2 ≤ z ^ 2 * (vY - 2 * t * cYW + t ^ 2 * vW) := by rfl

/-- CRE Wald confidence interval (`\eqref{ci_CRE}`). -/
def creWaldCI {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (α : ℝ) : Set ℝ :=
  let τHat := tauHatWald Z Y₁ Y₀ W₁ W₀
  let w₁ := wReal W₁
  let w₀ := wReal W₀
  let vY := creVarEst n₁ Z Y₁ Y₀
  let vW := creVarEst n₁ Z w₁ w₀
  let cYW := creCovEst n₁ Z Y₁ Y₀ w₁ w₀
  let vAHat := max 0 (vY - 2 * τHat * cYW + τHat ^ 2 * vW)
  waldInterval τHat (√vAHat / |fpDiffInMeans Z w₁ w₀|) (stdNormalUpperQuantile (α / 2))

lemma creWaldCI_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (α : ℝ) :
    creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α =
      waldInterval (tauHatWald Z Y₁ Y₀ W₁ W₀)
        (√(max 0 (creVarEst n₁ Z Y₁ Y₀ -
            2 * tauHatWald Z Y₁ Y₀ W₁ W₀ * creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀) +
            tauHatWald Z Y₁ Y₀ W₁ W₀ ^ 2 * creVarEst n₁ Z (wReal W₁) (wReal W₀))) /
          |fpDiffInMeans Z (wReal W₁) (wReal W₀)|)
        (stdNormalUpperQuantile (α / 2)) := by rfl

/-- CRE FAR confidence set (`\eqref{confidence_set_cre}`). -/
def creFarSet {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (α : ℝ) : Set ℝ :=
  let w₁ := wReal W₁
  let w₀ := wReal W₀
  farSet (fpDiffInMeans Z Y₁ Y₀) (fpDiffInMeans Z w₁ w₀)
    (creVarEst n₁ Z Y₁ Y₀) (creCovEst n₁ Z Y₁ Y₀ w₁ w₀) (creVarEst n₁ Z w₁ w₀)
    (stdNormalUpperQuantile (α / 2))

lemma creFarSet_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (α : ℝ) :
    creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α =
      farSet (fpDiffInMeans Z Y₁ Y₀) (fpDiffInMeans Z (wReal W₁) (wReal W₀))
        (creVarEst n₁ Z Y₁ Y₀) (creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀))
        (creVarEst n₁ Z (wReal W₁) (wReal W₀)) (stdNormalUpperQuantile (α / 2)) := by rfl

/-- CRE first-stage test statistic `T = (τ̂_W - p₊) / √V_W`. -/
def creTestStat {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (W₁ W₀ : ι → Bool)
    (pPlus : ℝ) : ℝ :=
  (fpDiffInMeans Z (wReal W₁) (wReal W₀) - pPlus) /
    √(creVarEst n₁ Z (wReal W₁) (wReal W₀))

lemma creTestStat_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (W₁ W₀ : ι → Bool)
    (pPlus : ℝ) :
    creTestStat n₁ Z W₁ W₀ pPlus = (fpDiffInMeans Z (wReal W₁) (wReal W₀) - pPlus) /
      √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) := by rfl

/-- CRE two-stage confidence set `Î_CRE` (Section 4.2, `\eqref{CI_inf1}`): uses `creWaldCI`
when `p₊ + z_γ √V_W < τ̂_W` (equivalent to `T > z_γ` whenever `V_W > 0` and guarding `/ 0`
totalization when `V_W = 0`), and otherwise uses `creFarSet`. -/
def creTwoStageSet {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (pPlus α γ : ℝ) : Set ℝ :=
  let vW := creVarEst n₁ Z (wReal W₁) (wReal W₀)
  if pPlus + stdNormalUpperQuantile γ * √vW < fpDiffInMeans Z (wReal W₁) (wReal W₀)
  then creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α
  else creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α

lemma creTwoStageSet_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (pPlus α γ : ℝ) :
    creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ =
      if pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) <
          fpDiffInMeans Z (wReal W₁) (wReal W₀)
      then creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α
      else creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α := by rfl

/-- ReM Wald confidence interval (`\eqref{ci_ReM}`). -/
def remWaldCI {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) : Set ℝ :=
  let τHat := tauHatWald Z Y₁ Y₀ W₁ W₀
  let w₁ := wReal W₁
  let w₀ := wReal W₀
  let vY := remVarEst n₁ Z x Y₁ Y₀
  let vW := remVarEst n₁ Z x w₁ w₀
  let cYW := remCovEst n₁ Z x Y₁ Y₀ w₁ w₀
  let vAHat := max 0 (vY - 2 * τHat * cYW + τHat ^ 2 * vW)
  waldInterval τHat (√vAHat / |fpDiffInMeans Z w₁ w₀|)
    (truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀))

lemma remWaldCI_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) :
    remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α =
      waldInterval (tauHatWald Z Y₁ Y₀ W₁ W₀)
        (√(max 0 (remVarEst n₁ Z x Y₁ Y₀ -
            2 * tauHatWald Z Y₁ Y₀ W₁ W₀ * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
            tauHatWald Z Y₁ Y₀ W₁ W₀ ^ 2 *
              remVarEst n₁ Z x (wReal W₁) (wReal W₀))) /
          |fpDiffInMeans Z (wReal W₁) (wReal W₀)|)
        (truncGaussianMixQuantile K a α (remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀)) := by rfl

/-- ReM closed-form FAR confidence set using `R^{*2}_A` (`\eqref{confidence_set_rem2}`). -/
def remFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) : Set ℝ :=
  let w₁ := wReal W₁
  let w₀ := wReal W₀
  farSet (fpDiffInMeans Z Y₁ Y₀) (fpDiffInMeans Z w₁ w₀)
    (remVarEst n₁ Z x Y₁ Y₀) (remCovEst n₁ Z x Y₁ Y₀ w₁ w₀) (remVarEst n₁ Z x w₁ w₀)
    (truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀))

lemma remFarSet_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) :
    remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α =
      farSet (fpDiffInMeans Z Y₁ Y₀) (fpDiffInMeans Z (wReal W₁) (wReal W₀))
        (remVarEst n₁ Z x Y₁ Y₀) (remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀))
        (remVarEst n₁ Z x (wReal W₁) (wReal W₀))
        (truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀)) := by rfl

/-- ReM exact implicit FAR confidence set using `R_A^2(t)` (`\eqref{confidence_set_rem}`). -/
def remImplicitFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) : Set ℝ :=
  let w₁ := wReal W₁
  let w₀ := wReal W₀
  let vY := remVarEst n₁ Z x Y₁ Y₀
  let vW := remVarEst n₁ Z x w₁ w₀
  let cYW := remCovEst n₁ Z x Y₁ Y₀ w₁ w₀
  {t : ℝ | (fpDiffInMeans Z Y₁ Y₀ - t * fpDiffInMeans Z w₁ w₀) ^ 2 ≤
    truncGaussianMixQuantile K a α (min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t))) ^ 2 *
      (vY - 2 * t * cYW + t ^ 2 * vW)}

lemma remImplicitFarSet_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a α : ℝ) :
    remImplicitFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α =
      {t : ℝ | (fpDiffInMeans Z Y₁ Y₀ - t * fpDiffInMeans Z (wReal W₁) (wReal W₀)) ^ 2 ≤
        truncGaussianMixQuantile K a α (min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t))) ^ 2 *
          (remVarEst n₁ Z x Y₁ Y₀ -
            2 * t * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
            t ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀))} := by rfl

/-- ReM first-stage test statistic `T^{ReM} = (τ̂_W - p₊) / √(max 0 V_W^{ReM})`. -/
def remTestStat {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) (pPlus : ℝ) : ℝ :=
  (fpDiffInMeans Z (wReal W₁) (wReal W₀) - pPlus) /
    √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀)))

lemma remTestStat_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) (pPlus : ℝ) :
    remTestStat n₁ Z x W₁ W₀ pPlus = (fpDiffInMeans Z (wReal W₁) (wReal W₀) - pPlus) /
      √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) := by rfl

/-- ReM two-stage confidence set `Î_ReM` (Section 5.3, cleared-denominator `\eqref{CI_inf1}`
form guarding `V_W^{ReM} ≤ 0`). Note the one-sided level-`γ` quantile `λ_γ(R_W^2)` equals
`truncGaussianMixQuantile K a (2 * γ) (remR2W ...)` and has upper-tail probability `γ`. -/
def remTwoStageSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a pPlus α γ : ℝ) : Set ℝ :=
  let vW := max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))
  if pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) * √vW <
      fpDiffInMeans Z (wReal W₁) (wReal W₀)
  then remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α
  else remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α

lemma remTwoStageSet_def {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (a pPlus α γ : ℝ) :
    remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ =
      if pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
            √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) <
          fpDiffInMeans Z (wReal W₁) (wReal W₀)
      then remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α
      else remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α := by rfl

/-- Regression-adjusted Wald confidence interval (`\eqref{ci_Reg}`, `m = 0` EHW, `1` HC2,
`2` HC3). -/
def regWaldCI {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (α : ℝ) : Set ℝ :=
  let Yobs := obsValue Z Y₁ Y₀
  let Wobs := obsValue Z (wReal W₁) (wReal W₀)
  let τHat := tauHatWaldReg Z x Y₁ Y₀ W₁ W₀
  let vY := regVarEst m Z x Yobs
  let vW := regVarEst m Z x Wobs
  let cYW := regCovEst m Z x Yobs Wobs
  let vAHat := max 0 (vY - 2 * τHat * cYW + τHat ^ 2 * vW)
  waldInterval τHat (√vAHat / |regEst Z x Wobs|) (stdNormalUpperQuantile (α / 2))

lemma regWaldCI_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (α : ℝ) :
    regWaldCI m Z x Y₁ Y₀ W₁ W₀ α =
      waldInterval (tauHatWaldReg Z x Y₁ Y₀ W₁ W₀)
        (√(max 0 (regVarEst m Z x (obsValue Z Y₁ Y₀) -
            2 * tauHatWaldReg Z x Y₁ Y₀ W₁ W₀ *
              regCovEst m Z x (obsValue Z Y₁ Y₀) (obsValue Z (wReal W₁) (wReal W₀)) +
            tauHatWaldReg Z x Y₁ Y₀ W₁ W₀ ^ 2 *
              regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)))) /
          |regEst Z x (obsValue Z (wReal W₁) (wReal W₀))|)
        (stdNormalUpperQuantile (α / 2)) := by rfl

/-- Regression-adjusted FAR confidence set (`\eqref{confidence_set_reg}`). -/
def regFarSet {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (α : ℝ) : Set ℝ :=
  let Yobs := obsValue Z Y₁ Y₀
  let Wobs := obsValue Z (wReal W₁) (wReal W₀)
  farSet (regEst Z x Yobs) (regEst Z x Wobs)
    (regVarEst m Z x Yobs) (regCovEst m Z x Yobs Wobs) (regVarEst m Z x Wobs)
    (stdNormalUpperQuantile (α / 2))

lemma regFarSet_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (α : ℝ) :
    regFarSet m Z x Y₁ Y₀ W₁ W₀ α =
      farSet (regEst Z x (obsValue Z Y₁ Y₀)) (regEst Z x (obsValue Z (wReal W₁) (wReal W₀)))
        (regVarEst m Z x (obsValue Z Y₁ Y₀))
        (regCovEst m Z x (obsValue Z Y₁ Y₀) (obsValue Z (wReal W₁) (wReal W₀)))
        (regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)))
        (stdNormalUpperQuantile (α / 2)) := by rfl

/-- Regression-adjusted first-stage test statistic `T^† = (τ̂_{W|x} - p₊) / √V_W^†`. -/
def regTestStat {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) (pPlus : ℝ) : ℝ :=
  let Wobs := obsValue Z (wReal W₁) (wReal W₀)
  (regEst Z x Wobs - pPlus) / √(regVarEst m Z x Wobs)

lemma regTestStat_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) (pPlus : ℝ) :
    regTestStat m Z x W₁ W₀ pPlus =
      (regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) - pPlus) /
        √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) := by rfl

/-- Regression-adjusted two-stage confidence set `Î_Reg^†` (Section 6.3, using the repaired
standard error denominator `|τ̂_{W|x}|` matching `\eqref{ci_Reg}` and Theorem 9(ii), and the
cleared-denominator first-stage test `p₊ + z_γ √V_W^† < τ̂_{W|x}` guarding `/ 0`). -/
def regTwoStageSet {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (pPlus α γ : ℝ) : Set ℝ :=
  let Wobs := obsValue Z (wReal W₁) (wReal W₀)
  if pPlus + stdNormalUpperQuantile γ * √(regVarEst m Z x Wobs) < regEst Z x Wobs
  then regWaldCI m Z x Y₁ Y₀ W₁ W₀ α
  else regFarSet m Z x Y₁ Y₀ W₁ W₀ α

lemma regTwoStageSet_def {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (pPlus α γ : ℝ) :
    regTwoStageSet m Z x Y₁ Y₀ W₁ W₀ pPlus α γ =
      if pPlus + stdNormalUpperQuantile γ *
            √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) <
          regEst Z x (obsValue Z (wReal W₁) (wReal W₀))
      then regWaldCI m Z x Y₁ Y₀ W₁ W₀ α
      else regFarSet m Z x Y₁ Y₀ W₁ W₀ α := by rfl

end Papers.arxiv_2409_13300

end

end
