module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v2),
   https://arxiv.org/abs/2407.12225v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2407_12225.LtiComparison
public import Papers.arxiv_2407_12225.StochasticDeviation
public import Papers.arxiv_2407_12225.TimeVaryingGaussian

import PaperLib.Probability.LinearQuadraticGaussian.Picard
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted-Norm Stochastic Deviation, Ellipsoidal $\delta$-PRS, and LTI Tightness

Formalizes Sections V-D (`\eqref{sys: Pss}`, `\eqref{sys: Pds}`, `\eqref{eq: P weighted sto vib}`),
V-E (`\eqref{eq: exam tight}` and comparison to `ltiGaussianRadius`), and Section VI (weighted
ellipsoid `\delta`-PRS) of `arXiv:2407.12225v2`.

## Main declarations

* `weightedLogNorm_eq_matrixMeasure_conj`, `tendsto_weightedLogNorm`, `covSqrt_mul_le_smul_one_iff`
* `weightedStateTransform`, `weightedDriftTransform`, `weightedDiffusionTransform`
* `isDetTrajectory_weightedTransform`, `isStochTrajectory_weightedTransform`,
  `hasBoundedSystemRates_weightedTransform`
* `weighted_stochastic_deviation`, `prop_separation_weighted`, `weighted_prob_reachable_set`
* `stochDevBound_lti_eq`, `lti_stochastic_deviation_tightness`,
  `lti_stochastic_deviation_tightness_zero`, `stochDevBound_lti_half_le_ltiGaussianRadius`,
  `ltiGaussianRadius_le_two_mul_stochDevBound_lti_half`, `weighted_contraction_nonvacuity_witness`

## Source correspondence & errata

`main.tex` (`arXiv:2407.12225v2`): Sections V-D, V-E, and VI.
Errata: None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Weighted Matrix Measure and Conjugation Identity -/

private lemma posSemidef_covSqrt_conj_iff {n : ℕ} {P : Mat n} (hP : P.PosDef) {M₁ M₂ : Mat n}
    (hH₁ : M₁.IsHermitian) (hH₂ : M₂.IsHermitian)
    (hconj : Matrix.covSqrt P * M₂ * Matrix.covSqrt P = M₁) :
    M₁.PosSemidef ↔ M₂.PosSemidef := by
  have mp {T A B : Mat n} (hT : Tᵀ = T) (hB : B.IsHermitian) (h : T * A * T = B)
      (hA : A.PosSemidef) : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hB]; intro w
    have hid : w ⬝ᵥ (B *ᵥ w) = (T *ᵥ w) ⬝ᵥ (A *ᵥ (T *ᵥ w)) := by
      calc w ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (T *ᵥ (A *ᵥ (T *ᵥ w))) := by
            simp only [← h, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (w ᵥ* T) ⬝ᵥ (A *ᵥ (T *ᵥ w)) := Matrix.dotProduct_mulVec w T _
        _ = (T *ᵥ w) ⬝ᵥ (A *ᵥ (T *ᵥ w)) := by rw [← Matrix.mulVec_transpose, hT]
    simpa only [star_trivial, hid] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (T *ᵥ w)
  refine ⟨mp hP.isSymm_posDefInvSqrt hH₂ ?_, mp (Matrix.isSymm_covSqrt P) hH₁ hconj⟩
  calc Matrix.posDefInvSqrt P * M₁ * Matrix.posDefInvSqrt P
      = (Matrix.posDefInvSqrt P * Matrix.covSqrt P) * M₂ *
          (Matrix.covSqrt P * Matrix.posDefInvSqrt P) := by simp only [← hconj, Matrix.mul_assoc]
    _ = M₂ := by
      rw [hP.posDefInvSqrt_mul_covSqrt, hP.covSqrt_mul_posDefInvSqrt,
        Matrix.one_mul, Matrix.mul_one]

private lemma weighted_lmi_iff_conj {n : ℕ} {P : Mat n} (hP : P.PosDef) (A : Mat n) (b : ℝ) :
    P * A + Aᵀ * P ≤ (2 * b) • P ↔
      (1 : Mat n) * (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P) +
        (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P)ᵀ * 1 ≤ (2 * b) • (1 : Mat n) := by
  let S := Matrix.covSqrt P; let Sinv := Matrix.posDefInvSqrt P; let B := S * A * Sinv
  have hS : Sᵀ = S := Matrix.isSymm_covSqrt P; have hSinv : Sinvᵀ = Sinv := hP.isSymm_posDefInvSqrt
  have hSS : S * S = P := hP.posSemidef.covSqrt_mul_self
  have hB_tr : Bᵀ = Sinv * Aᵀ * S := by
    simp only [B, Matrix.transpose_mul, hS, hSinv, Matrix.mul_assoc]
  have hconj : S * ((2 * b) • (1 : Mat n) - ((1 : Mat n) * B + Bᵀ * 1)) * S =
      (2 * b) • P - (P * A + Aᵀ * P) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, hSS, Matrix.mul_add, Matrix.add_mul]
    rw [show S * B * S = P * A from by
        calc S * (S * A * Sinv) * S = (S * S) * A * (Sinv * S) := by simp only [Matrix.mul_assoc]
          _ = P * A := by rw [hSS, hP.posDefInvSqrt_mul_covSqrt, Matrix.mul_one],
      show S * Bᵀ * S = Aᵀ * P from by
        calc S * Bᵀ * S = (S * Sinv) * Aᵀ * (S * S) := by simp only [hB_tr, Matrix.mul_assoc]
          _ = Aᵀ * P := by rw [hP.covSqrt_mul_posDefInvSqrt, hSS, Matrix.one_mul]]
  have hH₂ : ((2 * b) • (1 : Mat n) - ((1 : Mat n) * B + Bᵀ * 1)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.transpose_transpose, add_comm Bᵀ B]
  rw [Matrix.le_iff, Matrix.le_iff]
  exact posSemidef_covSqrt_conj_iff hP
    (by simp [Matrix.IsHermitian, show Pᵀ = P from hP.isHermitian, add_comm (Aᵀ * P) (P * A)])
    hH₂ hconj

/-- Conjugation formula `\mu_P(A) = \mu(P^{1/2} A P^{-1/2})` (`main.tex:632`, citing Bullo). -/
theorem weightedLogNorm_eq_matrixMeasure_conj {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    hP.weightedLogNorm A = matrixMeasure (Matrix.covSqrt P * A * Matrix.posDefInvSqrt P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let B := Matrix.covSqrt P * A * Matrix.posDefInvSqrt P
  rw [matrixMeasure_def, ← Matrix.weightedLogNorm_one_eq_lpLogNorm_two B]
  refine le_antisymm ?_ ?_
  · rw [hP.weightedLogNorm_le_iff A, weighted_lmi_iff_conj hP A,
      ← Matrix.PosDef.one.weightedLogNorm_le_iff B]
  · rw [Matrix.PosDef.one.weightedLogNorm_le_iff B, ← weighted_lmi_iff_conj hP A,
      ← hP.weightedLogNorm_le_iff A]

/-- Limit definition `\mu_P(A) = \lim_{\varepsilon \to 0^+} (\|I_n + \varepsilon A\|_P - 1) /
\varepsilon` (`main.tex:630`). -/
theorem tendsto_weightedLogNorm {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact P.PosDef := ⟨hP⟩
    Tendsto (fun ε : ℝ ↦ (‖(1 : Matrix.WeightedEuclidean P →L[ℝ] Matrix.WeightedEuclidean P) +
        ε • Matrix.toWeightedCLM P A‖ - 1) / ε) (𝓝[>] 0) (𝓝 (hP.weightedLogNorm A)) := by
  let _ : Fact P.PosDef := ⟨hP⟩; exact hP.tendsto_div_norm_one_add_smul_sub_one_weightedLogNorm A

/-- Equivalence between `P^{1/2} M P^{1/2} \preceq a I_n` (`main.tex:632`) and
`M \preceq a P^{-1}`. -/
theorem covSqrt_mul_le_smul_one_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (a : ℝ) :
    Matrix.covSqrt P * M * Matrix.covSqrt P ≤ a • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ M ≤ a • P⁻¹ := by
  let S := Matrix.covSqrt P; let Sinv := Matrix.posDefInvSqrt P
  have hS : Sᵀ = S := Matrix.isSymm_covSqrt P
  have hconj : S * (a • P⁻¹ - M) * S = a • (1 : Mat n) - S * M * S := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
    calc a • (S * P⁻¹ * S) = a • (S * (Sinv * Sinv) * S) := by rw [hP.posDefInvSqrt_mul_self]
      _ = a • (1 : Mat n) := by simp only [Matrix.mul_assoc]; rw [hP.posDefInvSqrt_mul_covSqrt,
          Matrix.mul_one, hP.covSqrt_mul_posDefInvSqrt]
  rw [Matrix.le_iff, Matrix.le_iff]
  exact posSemidef_covSqrt_conj_iff hP (by simp [Matrix.IsHermitian,
    show (Matrix.covSqrt P)ᵀ = Matrix.covSqrt P from hS, show Mᵀ = M from hM, Matrix.mul_assoc])
    (by simp [Matrix.IsHermitian, show (P⁻¹)ᵀ = P⁻¹ from hP.inv.isHermitian, show Mᵀ = M from hM])
    hconj

/-! ### 2. Whitening Coordinate Transformation -/

/-- Whitening state transformation `\hat{x} = P^{1/2} x` from Section V-D. -/
def weightedStateTransform {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Matrix.covSqrt P *ᵥ x.ofLp)

/-- Definitional unfolding of `weightedStateTransform`. -/
theorem weightedStateTransform_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedStateTransform P x = WithLp.toLp 2 (Matrix.covSqrt P *ᵥ x.ofLp) := by rfl

@[simp, grind =] theorem weightedStateTransform_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (weightedStateTransform P x).ofLp i = (Matrix.covSqrt P *ᵥ x.ofLp) i := by rfl

private lemma weightedStateTransform_eq_toLpCLM {n : ℕ} (P : Mat n) (x : Euc n) :
    weightedStateTransform P x = Matrix.toLpCLM 2 (Matrix.covSqrt P) x := by
  ext i; rw [weightedStateTransform_apply, Matrix.toLpCLM_apply]

/-- Linearity of `weightedStateTransform` under subtraction. -/
theorem weightedStateTransform_sub {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedStateTransform P (x - y) = weightedStateTransform P x - weightedStateTransform P y := by
  simp only [weightedStateTransform_eq_toLpCLM, map_sub]

/-- Norm identity `‖P^{1/2} x‖ = ‖x‖_P` for positive-definite `P`. -/
theorem norm_weightedStateTransform {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : ‖weightedStateTransform P x‖ = Matrix.weightedNorm P x := by
  have hgram : (Matrix.covSqrt P)ᵀ * Matrix.covSqrt P = P := by
    rw [Matrix.isSymm_covSqrt P]; exact hP.posSemidef.covSqrt_mul_self
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hgram x]; rfl

/-- Transformed drift `\hat{f}(\hat{x}, v, t) = P^{1/2} f(P^{-1/2} \hat{x}, v, t)`
(`\eqref{sys: Pds}`). -/
def weightedDriftTransform {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (xhat : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.covSqrt P *ᵥ
    (f (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp)) v t).ofLp)

/-- Definitional unfolding of `weightedDriftTransform`. -/
theorem weightedDriftTransform_def {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (xhat : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (t : ℝ≥0) :
    weightedDriftTransform P f xhat v t = WithLp.toLp 2 (Matrix.covSqrt P *ᵥ
      (f (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp)) v t).ofLp) := by rfl

@[simp, grind =] theorem weightedDriftTransform_apply {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (xhat : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (t : ℝ≥0) (i : Fin n) :
    (weightedDriftTransform P f xhat v t).ofLp i = (Matrix.covSqrt P *ᵥ
      (f (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp)) v t).ofLp) i := by rfl

/-- Transformed diffusion `\hat{g}_t(\hat{x}) = P^{1/2} g_t(P^{-1/2} \hat{x})`
(`\eqref{sys: Pss}`). -/
def weightedDiffusionTransform {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ≥0) (xhat : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.covSqrt P * g t (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp))

/-- Definitional unfolding of `weightedDiffusionTransform`. -/
theorem weightedDiffusionTransform_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (t : ℝ≥0)
    (xhat : EuclideanSpace ℝ (Fin n)) : weightedDiffusionTransform P g t xhat =
      Matrix.covSqrt P * g t (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp)) := by rfl

@[simp, grind =] theorem weightedDiffusionTransform_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (t : ℝ≥0)
    (xhat : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    weightedDiffusionTransform P g t xhat i j =
      (Matrix.covSqrt P * g t (WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp))) i j := by rfl

private lemma inv_weightedStateTransform_eq {n : ℕ} {P : Mat n} (hP : P.PosDef) (x : Euc n) :
    WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ (weightedStateTransform P x).ofLp) = x := by
  ext i; change (Matrix.posDefInvSqrt P *ᵥ (weightedStateTransform P x).ofLp) i = x.ofLp i
  rw [show (weightedStateTransform P x).ofLp = Matrix.covSqrt P *ᵥ x.ofLp from
    funext (weightedStateTransform_apply P x), Matrix.mulVec_mulVec,
    hP.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec]

private lemma weightedDriftTransform_eq_toLpCLM {n p : ℕ} (P : Mat n)
    (f : Euc n → Euc p → ℝ≥0 → Euc n) (xhat : Euc n) (v : Euc p) (t : ℝ≥0) :
    weightedDriftTransform P f xhat v t = Matrix.toLpCLM 2 (Matrix.covSqrt P)
      (f (Matrix.toLpCLM 2 (Matrix.posDefInvSqrt P) xhat) v t) := by
  ext i; rw [weightedDriftTransform_apply, Matrix.toLpCLM_apply]; congr 2; ext j
  rw [Matrix.toLpCLM_apply]

private lemma toLpCLM_two_injective {n : ℕ} :
    Function.Injective (Matrix.toLpCLM 2 : Mat n → (Euc n →L[ℝ] Euc n)) := by
  intro A B h; ext i j
  have hij := congrArg (fun T : Euc n →L[ℝ] Euc n ↦ (T (EuclideanSpace.single j 1)).ofLp i) h
  simpa [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single] using hij

/-- Deterministic trajectory preservation under whitening (`\eqref{sys: Pds}`). -/
theorem isDetTrajectory_weightedTransform {n p : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) :
    IsDetTrajectory (weightedDriftTransform P f) u (weightedStateTransform P x₀)
      (fun t ↦ weightedStateTransform P (x t)) := by
  let L : Euc n →L[ℝ] Euc n := Matrix.toLpCLM 2 (Matrix.covSqrt P)
  have hf_eq (s : ℝ≥0) : weightedDriftTransform P f (weightedStateTransform P (x s)) (u s) s =
      L (f (x s) (u s) s) := by
    rw [weightedDriftTransform_def, inv_weightedStateTransform_eq hP]
    exact weightedStateTransform_eq_toLpCLM P _
  rw [isDetTrajectory_iff]
  refine ⟨by rw [hx.init_eq], (L.continuous.comp hx.continuous).congr fun t ↦
      (weightedStateTransform_eq_toLpCLM P (x t)).symm, fun T ↦
      (L.integrable_comp (hx.integrableOn T).integrable).congr
        (Eventually.of_forall fun s ↦ (hf_eq s).symm), fun t ↦ ?_⟩
  rw [weightedStateTransform_eq_toLpCLM, hx.eq_add_integral t, map_add,
    ← L.integral_comp_comm (hx.integrableOn t), ← weightedStateTransform_eq_toLpCLM]
  congr 1; exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (hf_eq s).symm

/-- Stochastic trajectory preservation under whitening (`\eqref{sys: Pss}`). -/
theorem isStochTrajectory_weightedTransform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P_meas) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStochTrajectory hW f g u x₀ X) :
    IsStochTrajectory hW (weightedDriftTransform P f) (weightedDiffusionTransform P g) u
      (weightedStateTransform P x₀) (fun t ω ↦ weightedStateTransform P (X t ω)) := by
  have := hW.isProbabilityMeasure
  let S := Matrix.covSqrt P; let L : Euc n →L[ℝ] Euc n := Matrix.toLpCLM 2 S
  have hf_eq (s : ℝ≥0) (ω : Ω) : weightedDriftTransform P f (weightedStateTransform P (X s ω))
      (u s) s = L (f (X s ω) (u s) s) := by
    rw [weightedDriftTransform_def, inv_weightedStateTransform_eq hP]
    exact weightedStateTransform_eq_toLpCLM P _
  have hg_eq (s : ℝ≥0) (ω : Ω) (i : Fin n) (j : Fin m) :
      weightedDiffusionTransform P g s (weightedStateTransform P (X s ω)) i j =
        ∑ k : Fin n, S i k * g s (X s ω) k j := by
    dsimp only [weightedDiffusionTransform]; rw [inv_weightedStateTransform_eq hP, Matrix.mul_apply]
  have hX_pred : (fun t ω ↦ weightedStateTransform P (X t ω)) = fun t ω ↦ L (X t ω) := by
    ext t ω i; exact congrArg (fun z : Euc n ↦ z.ofLp i) (weightedStateTransform_eq_toLpCLM P _)
  refine ⟨hX.continuous_driver, ?_, hX.ae_continuous.mono fun _ hω ↦
      (L.continuous.comp hω).congr fun t ↦ (weightedStateTransform_eq_toLpCLM P _).symm,
    fun i j ↦ ?_, fun T ↦ ?_, ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [hX_pred]; exact L.continuous.comp_stronglyMeasurable hX.isStronglyPredictable
  · have hsum : ∀ s : Finset (Fin n), LocallyBrownianIntegrable ℱ P_meas
        (fun t ω ↦ ∑ k ∈ s, S i k * g t (X t ω) k j) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P_meas)
          (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_zero
      | insert k s' hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((hX.locallyBrownianIntegrable_diffusion k j).const_mul (S i k)).add ih
    rw [show (fun s ω ↦ weightedDiffusionTransform P g s (weightedStateTransform P (X s ω)) i j) =
      fun t ω ↦ ∑ k : Fin n, S i k * g t (X t ω) k j from funext fun s ↦ funext fun ω ↦
        hg_eq s ω i j]; exact hsum Finset.univ
  · filter_upwards [hX.ae_integrableOn_drift T] with ω hω
    exact (L.integrable_comp hω.integrable).congr (Eventually.of_forall fun s ↦ (hf_eq s ω).symm)
  · have hcoord (i : Fin n) : ∀ᵐ ω ∂P_meas, ∀ t : ℝ≥0,
        (weightedStateTransform P (X t ω)).ofLp i = (weightedStateTransform P x₀).ofLp i +
          multiLocalItoIntegral hW (fun j s ω' ↦
            weightedDiffusionTransform P g s (weightedStateTransform P (X s ω')) i j) t ω +
          ∫ s in Set.Iic t, (weightedDriftTransform P f
            (weightedStateTransform P (X s ω)) (u s) s).ofLp i ∂nnvolume := by
      have hsum := multiLocalIto_finset_sum hW hX.continuous_driver Finset.univ
        (H := fun (k : Fin n) (j : Fin m) s ω' ↦ S i k * g s (X s ω') k j)
        (fun k _ j ↦ (hX.locallyBrownianIntegrable_diffusion k j).const_mul (S i k))
      have hmul (k : Fin n) := hW.multiLocalItoIntegral_const_mul_indist hX.continuous_driver
        (S i k) (fun j ↦ hX.locallyBrownianIntegrable_diffusion k j)
      have hdrift_all : ∀ᵐ ω ∂P_meas, ∀ T : ℝ≥0,
          IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume := by
        filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hX.ae_integrableOn_drift (N : ℝ≥0)]
          with ω hω T
        obtain ⟨N, hN⟩ := exists_nat_ge T; exact (hω N).mono_set (Set.Iic_subset_Iic.mpr hN)
      filter_upwards [hX.ae_eq_sde, hsum, ae_all_iff.mpr hmul, hdrift_all] with ω hsde hsm hm hd t
      have h_int (k : Fin n) :
          IntegrableOn (fun s ↦ (f (X s ω) (u s) s).ofLp k) (Set.Iic t) nnvolume :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hd t).integrable
      have hito_eq : multiLocalItoIntegral hW (fun j s ω' ↦ weightedDiffusionTransform P g s
            (weightedStateTransform P (X s ω')) i j) t ω =
          ∑ k : Fin n, S i k * multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') k j) t ω := by
        rw [show (fun j s ω' ↦ weightedDiffusionTransform P g s
            (weightedStateTransform P (X s ω')) i j) = fun j s ω' ↦ ∑ k : Fin n,
            S i k * g s (X s ω') k j from funext fun j ↦ funext fun s ↦ funext fun ω' ↦
            hg_eq s ω' i j, hsm t]; exact Finset.sum_congr rfl fun k _ ↦ hm k t
      have hdrift_eq : (∫ s in Set.Iic t, (weightedDriftTransform P f
            (weightedStateTransform P (X s ω)) (u s) s).ofLp i ∂nnvolume) =
          ∑ k : Fin n, S i k * ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp k ∂nnvolume := by
        rw [show (fun s ↦ (weightedDriftTransform P f
            (weightedStateTransform P (X s ω)) (u s) s).ofLp i) = fun s ↦ ∑ k : Fin n,
            S i k * (f (X s ω) (u s) s).ofLp k from funext fun s ↦ by
            rw [hf_eq s ω]; simp [L, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct],
          integral_finsetSum Finset.univ fun k _ ↦ (h_int k).const_mul (S i k)]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      rw [hito_eq, hdrift_eq]; simp only [weightedStateTransform_apply, Matrix.mulVec, dotProduct]
      simp_rw [hsde t, mul_add, Finset.sum_add_distrib]; rfl
    exact ae_all_iff.mpr hcoord |>.mono fun ω hω t i ↦ hω i t

/-- Verification of `HasBoundedSystemRates` for the whitened system (`main.tex:632, 640-641`). -/
theorem hasBoundedSystemRates_weightedTransform {n p m : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hf_diff : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x)
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    (hμ : ∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, hP.weightedLogNorm (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t)
    (hg : ∀ t : ℝ≥0, ∀ x, Matrix.covSqrt P * (g t x * (g t x)ᵀ) * Matrix.covSqrt P ≤
      (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    HasBoundedSystemRates (weightedDriftTransform P f) (weightedDiffusionTransform P g) 𝒰 c σ := by
  let L : Euc n →L[ℝ] Euc n := Matrix.toLpCLM 2 (Matrix.covSqrt P)
  let Linv : Euc n →L[ℝ] Euc n := Matrix.toLpCLM 2 (Matrix.posDefInvSqrt P)
  have hdiff (xhat : Euc n) (v : Euc p) (hv : v ∈ 𝒰) (t : ℝ≥0) :
      HasFDerivAt (fun w ↦ weightedDriftTransform P f w v t)
        (L ∘L fderiv ℝ (fun z ↦ f z v t) (Linv xhat) ∘L Linv) xhat := by
    rw [show (fun w ↦ weightedDriftTransform P f w v t) = fun w ↦ L (f (Linv w) v t) from
      funext fun w ↦ weightedDriftTransform_eq_toLpCLM P f w v t]
    exact L.hasFDerivAt.comp xhat ((hf_diff (Linv xhat) v hv t).hasFDerivAt.comp xhat
      Linv.hasFDerivAt)
  refine ⟨fun x v hv t ↦ (hdiff x v hv t).differentiableAt, hc, hσ, hσ_sq, fun t v hv xhat ↦ ?_,
    fun t xhat ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [Subsingleton.elim (jacobianMatrix (fun z ↦
        weightedDriftTransform P f z v t) xhat) 0, matrixMeasure_zero]
      have h0 := hμ t v hv 0
      rwa [Subsingleton.elim (jacobianMatrix (fun z ↦ f z v t) 0) 0, hP.weightedLogNorm_zero] at h0
    · have : NeZero n := ⟨hn⟩
      have hjac : jacobianMatrix (fun z ↦ weightedDriftTransform P f z v t) xhat =
          Matrix.covSqrt P * jacobianMatrix (fun z ↦ f z v t) (Linv xhat) *
            Matrix.posDefInvSqrt P := toLpCLM_two_injective (by
        rw [toLpCLM_jacobianMatrix, (hdiff xhat v hv t).fderiv, Matrix.toLpCLM_mul,
          Matrix.toLpCLM_mul, toLpCLM_jacobianMatrix, ContinuousLinearMap.comp_assoc])
      rw [hjac, ← weightedLogNorm_eq_matrixMeasure_conj hP]; exact hμ t v hv (Linv xhat)
  · dsimp only [weightedDiffusionTransform]
    rw [show WithLp.toLp 2 (Matrix.posDefInvSqrt P *ᵥ xhat.ofLp) = Linv xhat from by
        ext i; rw [Matrix.toLpCLM_apply],
      Matrix.transpose_mul, Matrix.isSymm_covSqrt P]
    simpa only [Matrix.mul_assoc] using hg t (Linv xhat)

/-! ### 3. Weighted Stochastic Deviation Bound and Ellipsoidal $\delta$-PRS -/

/-- Weighted stochastic deviation bound (`\eqref{eq: P weighted sto vib}`, Section V-D):
`P(\|X_t - x_t\|_P \le stochDevBound c \sigma n \delta \varepsilon t) \ge 1 - \delta`. -/
theorem weighted_stochastic_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P_meas : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P_meas)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {c σ : ℝ≥0 → ℝ} (hf_diff : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x)
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    (hμ : ∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, hP.weightedLogNorm (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t)
    (hg : ∀ t : ℝ≥0, ∀ x, Matrix.covSqrt P * (g t x * (g t x)ᵀ) * Matrix.covSqrt P ≤
      (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u x₀ x) (hX : IsStochTrajectory hW f g u x₀ X) {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P_meas.real {ω | Matrix.weightedNorm P (X t ω - x t) ≤ stochDevBound c σ n δ ε t} ≥ 1 - δ := by
  have h := thm_stochastic_deviation hW
    (hasBoundedSystemRates_weightedTransform hP hf_diff hc hσ hσ_sq hμ hg) hu_mem
    (isDetTrajectory_weightedTransform hP hx) (isStochTrajectory_weightedTransform hW hP hX) hδ hε t
  refine h.trans_eq (congrArg P_meas.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, ← weightedStateTransform_sub, norm_weightedStateTransform hP]

/-- Weighted separation strategy for `Matrix.weightedClosedBall P 0 r` (Section VI). -/
theorem prop_separation_weighted {Ω : Type*} {mΩ : MeasurableSpace Ω} {P_meas : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P_meas)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    (P : Matrix (Fin n) (Fin n) ℝ) {δ r : ℝ} {t : ℝ≥0} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hδ : δ ∈ Set.Ioc 0 1) (hR_bar : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar)
    (hex_det : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) → ∃ x, IsDetTrajectory f u x₀ x)
    (hdev : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) →
      ∀ x, IsDetTrajectory f u x₀ x → ∀ X, IsStochTrajectory hW f g u x₀ X →
      P_meas.real {ω | Matrix.weightedNorm P (X t ω - x t) ≤ r} ≥ 1 - δ) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t (R_bar + Matrix.weightedClosedBall P 0 r) := by
  have := hW.isProbabilityMeasure; rw [isProbReachableSet_iff]
  refine ⟨hδ, fun x₀ hx₀ u hu_pc hu_mem X hX ↦ ?_⟩
  obtain ⟨x, hx⟩ := hex_det x₀ hx₀ u hu_pc hu_mem
  refine (hdev x₀ hx₀ u hu_pc hu_mem x hx X hX).trans (measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top P_meas _))
  refine Set.mem_add.mpr ⟨x t, hR_bar (mem_detReachableSet_of_isDetTrajectory hx₀ hu_mem hx t),
    X t ω - x t, ?_, add_sub_cancel _ _⟩
  rwa [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def, zero_sub,
    Matrix.weightedNorm_neg]

/-- Weighted ellipsoidal `\delta`-probabilistic reachable set (Section VI, `main.tex:708-714`):
`\overline{\mathcal{R}}_t \oplus \mathcal{B}_P^n(r_{\delta,t}, 0)` is a `\delta`-PRS. -/
theorem weighted_prob_reachable_set {Ω : Type*} {mΩ : MeasurableSpace Ω} {P_meas : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P_meas)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {c σ : ℝ≥0 → ℝ}
    (hf_diff : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x)
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    (hμ : ∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, hP.weightedLogNorm (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t)
    (hg : ∀ t : ℝ≥0, ∀ x, Matrix.covSqrt P * (g t x * (g t x)ᵀ) * Matrix.covSqrt P ≤
      (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) {t : ℝ≥0}
    {R_bar : Set (EuclideanSpace ℝ (Fin n))} (hR_bar : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar)
    (hex_det : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) → ∃ x, IsDetTrajectory f u x₀ x) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t
      (R_bar + Matrix.weightedClosedBall P 0 (stochDevBound c σ n δ ε t)) :=
  prop_separation_weighted hW P ⟨hδ.1, hδ.2.le⟩ hR_bar hex_det fun _ _ _ _ hu_mem _ hx _ hX ↦
    weighted_stochastic_deviation hW hP hf_diff hc hσ hσ_sq hμ hg hu_mem hx hX hδ hε t

/-! ### 4. LTI Tightness and Explicit Constant Equivalence -/

/-- Closed-form identity for `stochDevBound` on the LTI system when `\mu(A) \ne 0`. -/
theorem stochDevBound_lti_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hμ : matrixMeasure A ≠ 0) (δ ε : ℝ) (t : ℝ≥0) :
    stochDevBound (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) n δ ε t =
      Real.sqrt (σ ^ 2 * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) /
        (2 * matrixMeasure A) * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))) := by
  rw [stochDevBound_def, varianceFactor_const_of_ne_zero hμ σ t]

/-- Equation `\eqref{eq: exam tight}` (Section V-E): specialization of `thm_stochastic_deviation`
to the LTI system `ltiDrift A B`, `ltiDiffusion n \sigma` when `\mu(A) \ne 0`. -/
theorem lti_stochastic_deviation_tightness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A ≠ 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (σ ^ 2 * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) /
        (2 * matrixMeasure A) * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)))} ≥ 1 - δ :=
  remark_time_invariant_deviation hW hμ (hasBoundedSystemRates_lti A B σ Set.univ)
    (fun _ ↦ Set.mem_univ _) hx hX hδ hε t

/-- Degenerate-rate `\mu(A) = 0` companion to `\eqref{eq: exam tight}`. -/
theorem lti_stochastic_deviation_tightness_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {σ : ℝ} (hμ : matrixMeasure A = 0)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (ltiDrift A B) u x₀ x)
    (hX : IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion n σ) u x₀ X)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤
      Real.sqrt (σ ^ 2 * (t : ℝ) * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)))} ≥ 1 - δ :=
  remark_time_invariant_deviation_zero hW (hμ ▸ hasBoundedSystemRates_lti A B σ Set.univ)
    (fun _ ↦ Set.mem_univ _) hx hX hδ hε t

private lemma lti_factor_rw {n : ℕ} (A : Mat n) (σ : ℝ) (hμ : matrixMeasure A ≠ 0)
    (δ : ℝ) (t : ℝ≥0) :
    let V := σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1)
    0 ≤ V ∧
      stochDevBound (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) n δ (1 / 2) t =
        Real.sqrt V * Real.sqrt (8 * Real.log 5 * (n : ℝ) + 8 * Real.log (1 / δ)) ∧
      ltiGaussianRadius A σ δ t =
        Real.sqrt V * (4 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (2 * Real.log (1 / δ))) := by
  intro V
  have hvf := varianceFactor_nonneg (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) t
  rw [varianceFactor_const_of_ne_zero hμ σ t] at hvf
  have hV : 0 ≤ V := hvf.trans_eq (by ring)
  have he1 : eps1 (1 / 2) = 8 * Real.log 5 := by
    rw [eps1_def, show (1 + 2 / (1 / 2 : ℝ)) = 5 by norm_num,
      show (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]; ring
  have he2 : eps2 (1 / 2) = 8 := by rw [eps2_def]; norm_num
  refine ⟨hV, ?_, ltiGaussianRadius_def A σ δ t⟩
  rw [stochDevBound_lti_eq A σ hμ, he1, he2,
    show σ ^ 2 * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1) / (2 * matrixMeasure A) = V by
      dsimp only [V]; ring, Real.sqrt_mul hV]

/-- Explicit upper comparison (`\varepsilon = 1 / 2`):
`stochDevBound (fun _ ↦ \mu(A)) (fun _ ↦ \sigma) n \delta (1/2) t \le ltiGaussianRadius`. -/
theorem stochDevBound_lti_half_le_ltiGaussianRadius {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (hμ : matrixMeasure A ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    stochDevBound (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) n δ (1 / 2) t ≤
      ltiGaussianRadius A σ δ t := by
  obtain ⟨_, hs, hg⟩ := lti_factor_rw A σ hμ δ t
  have hlogd : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
  have hlog5 : Real.log 5 < 2 := Real.log_five_lt_d9.trans (by norm_num)
  rw [hs, hg]; refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity))
    (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), add_pow_two,
    show (4 * Real.sqrt (n : ℝ)) ^ 2 = 16 * (n : ℝ) by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring,
    show (2 * Real.sqrt (2 * Real.log (1 / δ))) ^ 2 = 8 * Real.log (1 / δ) by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Real.sqrt_nonneg (n : ℝ),
    Real.sqrt_nonneg (2 * Real.log (1 / δ))]

/-- Explicit reverse comparison (`\varepsilon = 1 / 2`):
`ltiGaussianRadius A \sigma \delta t \le 2 * stochDevBound ...`. -/
theorem ltiGaussianRadius_le_two_mul_stochDevBound_lti_half {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (hμ : matrixMeasure A ≠ 0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    ltiGaussianRadius A σ δ t ≤
      2 * stochDevBound (fun _ ↦ matrixMeasure A) (fun _ ↦ σ) n δ (1 / 2) t := by
  obtain ⟨_, hs, hg⟩ := lti_factor_rw A σ hμ δ t
  have hlogd : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
  have hlog5 : 1 < Real.log 5 := by linarith [Real.log_five_gt_d9]
  let a := 4 * Real.sqrt (n : ℝ); let b := 2 * Real.sqrt (2 * Real.log (1 / δ))
  have hrad : a + b ≤ 2 * Real.sqrt (8 * Real.log 5 * (n : ℝ) + 8 * Real.log (1 / δ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have ha : a ^ 2 = 16 * (n : ℝ) := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have hb : b ^ 2 = 8 * Real.log (1 / δ) := by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a - b), Nat.cast_nonneg (α := ℝ) n]
  let V := σ ^ 2 / (2 * matrixMeasure A) * (Real.exp (2 * matrixMeasure A * (t : ℝ)) - 1)
  have hmul := mul_le_mul_of_nonneg_left
    (show 4 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (2 * Real.log (1 / δ)) ≤
        2 * Real.sqrt (8 * Real.log 5 * (n : ℝ) + 8 * Real.log (1 / δ)) from hrad)
    (Real.sqrt_nonneg V)
  rw [hs, hg]; linarith [hmul]

/-! ### 5. Joint Non-Vacuity Witness Separating Weighted and Unweighted Contraction -/

/-- Non-degenerate `2 × 2` Wiener-space witness on `MultiWienerSpace (Fin 2)` with
`P = diagonal ![1, 16]` and `A = Matrix.upperTriangularContractionMatrix`, separating
`hP.weightedLogNorm A ≤ -1 / 2 < 1 = matrixMeasure A`. -/
theorem weighted_contraction_nonvacuity_witness (x₀ : EuclideanSpace ℝ (Fin 2))
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 16]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.upperTriangularContractionMatrix
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0) → ℝ≥0 →
        EuclideanSpace ℝ (Fin 2) := ltiDrift A (0 : Matrix (Fin 2) (Fin 0) ℝ)
    let g : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ Matrix.posDefInvSqrt P
    ∃ hP : P.PosDef, hP.weightedLogNorm A ≤ -1 / 2 ∧ matrixMeasure A = 1 ∧
      ∃ (x : ℝ≥0 → EuclideanSpace ℝ (Fin 2))
        (X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsDetTrajectory f (fun _ ↦ 0) x₀ x ∧
        IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin 2)) f g
          (fun _ ↦ 0) x₀ X ∧
        (multiWienerMeasure (Fin 2)).real {ω | Matrix.weightedNorm P (X t ω - x t) ≤
            stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 1) 2 δ ε t} ≥ 1 - δ := by
  intro P A f g
  obtain ⟨hP, -, hμ_le⟩ := Matrix.weightedLogNorm_upperTriangularContractionMatrix_le
  have hμ_A : matrixMeasure A = 1 := by
    rw [matrixMeasure_def, Matrix.lpLogNorm_two_upperTriangularContractionMatrix]
  have hf_lin (u : Euc 0) (s : ℝ≥0) : (fun x : Euc 2 ↦ f x u s) = Matrix.toLpCLM 2 A := by
    ext x i; simp [f, ltiDrift_apply, Matrix.toLpCLM_apply]
  have hf_cont : Continuous (fun q : Euc 2 × Euc 0 × ℝ≥0 ↦ f q.1 q.2.1 q.2.2) := by
    rw [show (fun q : Euc 2 × Euc 0 × ℝ≥0 ↦ f q.1 q.2.1 q.2.2) = fun q ↦ Matrix.toLpCLM 2 A q.1
      from funext fun q ↦ congrFun (hf_lin q.2.1 q.2.2) q.1]
    exact (Matrix.toLpCLM 2 A).continuous.comp continuous_fst
  obtain ⟨x, hx, -⟩ := existsUnique_isDetTrajectory_of_lipschitz hf_cont
    (fun _ ↦ ⟨‖Matrix.toLpCLM 2 A‖₊, fun τ _ v _ ↦
      hf_lin v τ ▸ (Matrix.toLpCLM 2 A).lipschitzWith⟩) x₀
    (IsPiecewiseContinuous.const 0) (fun _ ↦ Set.mem_univ _)
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hW_cont (k : Fin 2) : ∀ᵐ ω ∂multiWienerMeasure (Fin 2),
      Continuous (fun s ↦ multiWienerCoord k s ω) :=
    Eventually.of_forall (continuous_multiWienerCoord k)
  have hbi (r : ℝ) : BrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2)) ↦ r) :=
    ⟨(show StronglyAdapted (multiWienerFiltration (Fin 2)) (fun _ _ ↦ r) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous
      (fun _ ↦ continuous_const), fun T ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
        have : IsFiniteMeasure ((nnvolume.restrict (Set.Ioc 0 T)).prod
            (multiWienerMeasure (Fin 2))) := ⟨by simp [Measure.prod_apply_symm, nnvolume_Ioc]⟩
        exact memLp_const r⟩
  let B : ℝ≥0 → Matrix (Fin 2) (Fin 0) ℝ := fun _ ↦ 0
  let C : Fin 2 → ℝ≥0 → Mat 2 := fun _ _ ↦ 0
  let σ_vec : Fin 2 → ℝ≥0 → Euc 2 := fun j _ ↦ WithLp.toLp 2 (fun k ↦ Matrix.posDefInvSqrt P k j)
  obtain ⟨X, hsol, -⟩ := exists_isLinearItoSDESolution hW.coord_isFilteredPreBrownianReal hW_cont
    (A := fun _ ↦ A) (by fun_prop)
    (fun _ i j ↦ ⟨|A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ by simpa [B] using hbi 0 : ∀ i : Fin 2, BrownianIntegrable _ _
      (fun s _ ↦ (WithLp.toLp 2 (B s *ᵥ (0 : Euc 0).ofLp)).ofLp i))
    (fun _ ↦ (measurable_const : Measurable (C _)))
    (fun _ _ _ _ ↦ ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by simp⟩)
    (fun j i ↦ by simpa [σ_vec] using hbi (Matrix.posDefInvSqrt P i j) :
      ∀ j i : Fin 2, BrownianIntegrable _ _ (fun s _ ↦ (σ_vec j s).ofLp i))
    stronglyMeasurable_const (memLp_const x₀)
  have hX_raw := isStochTrajectory_of_isLinearItoSDESolution hW hW_cont (u := fun _ ↦ 0) hsol
  rw [show (fun x (v : Euc 0) s ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) +
        WithLp.toLp 2 (B s *ᵥ v.ofLp)) = f from by ext z v s i; simp [f, B, ltiDrift_apply],
      show (fun (s : ℝ≥0) (x : Euc 2) i j ↦ ((0 : Mat 2) *ᵥ x.ofLp) i + (σ_vec j s).ofLp i) = g
        from by ext s z i j; simp [σ_vec, g]] at hX_raw
  have hfin (T : ℝ≥0) : nnvolume (Set.Iic T) ≠ ∞ := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top
  exact ⟨hP, hμ_le, hμ_A, x, X, hx, hX_raw, weighted_stochastic_deviation hW hP
    (fun _ u _ s ↦ hf_lin u s ▸ (Matrix.toLpCLM 2 A).differentiableAt)
    (fun T ↦ integrableOn_const (hs := hfin T)) (fun T ↦ integrableOn_const (hs := hfin T))
    (fun T ↦ integrableOn_const (hs := hfin T))
    (fun s u _ z ↦ by
      have hjac : jacobianMatrix (fun w ↦ f w u s) z = A := toLpCLM_two_injective (by
        rw [toLpCLM_jacobianMatrix, hf_lin u s, ContinuousLinearMap.fderiv])
      simpa only [hjac] using hμ_le)
    (fun _ _ ↦ by
      have hgt : (Matrix.posDefInvSqrt P)ᵀ = Matrix.posDefInvSqrt P := hP.isSymm_posDefInvSqrt
      dsimp only [g]
      rw [hgt, show Matrix.covSqrt P * (Matrix.posDefInvSqrt P * Matrix.posDefInvSqrt P) *
          Matrix.covSqrt P = (Matrix.covSqrt P * Matrix.posDefInvSqrt P) *
          (Matrix.posDefInvSqrt P * Matrix.covSqrt P) from by simp only [Matrix.mul_assoc],
        hP.covSqrt_mul_posDefInvSqrt, hP.posDefInvSqrt_mul_covSqrt, Matrix.mul_one, one_pow,
        one_smul])
    (fun _ ↦ Set.mem_univ _) hx hX_raw hδ hε t⟩

end Papers.arxiv_2407_12225
end
