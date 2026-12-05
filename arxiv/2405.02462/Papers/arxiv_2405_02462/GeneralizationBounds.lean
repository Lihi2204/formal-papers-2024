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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_02462.SampleGramQuartic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Section 3: Generalization Error Variance and Finite-Sample Concentration Bounds

Formalizes Section 3 (`\label{sec:bounds}`, `\label{thm:BB}`) of Karthik Duraisamy, "Finite
Sample Analysis and Bounds of Generalization Error of Gradient Descent in In-Context Linear
Regression" (`arXiv:2405.02462v1`): exact second moments and variances of the noiseless
multi-output and scalar systematic loss and the noisy scalar (`m = 1`) pointwise test loss,
Chebyshev concentration inequalities, Theorem 3.1 (`\label{thm:BB}`), and the large-`n` and
iterated `n → ∞`, `N → ∞` asymptotics of the noiseless bound factor. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».integrable_sq_gdPointwiseLoss_zero_noise`,
  `expected_sq_gdPointwiseLoss_zero_noise`: Integrability and exact second moment of the
  multi-output noiseless gradient descent loss.
* `Papers.«arxiv-2405.02462».integrable_sq_gdSystematicLoss`, `expected_sq_gdSystematicLoss`,
  `variance_gdSystematicLoss_one`, `chebyshev_gdSystematicLoss_one`,
  `chebyshev_gdSystematicLoss_one_upper`: Scalar systematic second moment, unit-step variance,
  and Chebyshev concentration bounds.
* `Papers.«arxiv-2405.02462».integrable_sq_gdScalarPointwiseLoss`,
  `expected_sq_gdScalarPointwiseLoss`, `expected_sq_gdScalarPointwiseLoss_one`,
  `variance_gdScalarPointwiseLoss_one`, `chebyshev_gdScalarPointwiseLoss_one`,
  `thm_BB_generalization_bound`: Noisy scalar second moment, unit-step variance matching
  `gdVarianceBound`, and Theorem 3.1 (`\label{thm:BB}`).
* `Papers.«arxiv-2405.02462».noiselessBoundFactor`, `noiselessBoundFactor_def`,
  `tendsto_noiselessBoundFactor_div_ratio`, `lt_noiselessBoundFactor_fixed_N_limit`,
  `tendsto_noiselessBoundFactor_iterated_limit`: Fixed-`N` large-`n` limit, strict gap against
  the paper's `1 + √(2 / δ)` heuristic, and iterated `N → ∞` limit.

## Source correspondence

* `arXiv:2405.02462v1` (`ex_article.tex`):
  * Theorem 3.1 (`\label{thm:BB}`, lines 162–173), noiseless bound and large-`n` asymptotics
    (lines 176–186), and proof of Section 3 (lines 201–326).

* Formalization notes (`README.md#formalization-notes`):
  * For fixed `N > 0`, `noiselessBoundFactor n N δ / (n / N) → 1 + √((2 + 6 / N) / δ) >
    1 + √(2 / δ)` as `n → ∞` (`tendsto_noiselessBoundFactor_div_ratio`,
    `lt_noiselessBoundFactor_fixed_N_limit`), recovering `1 + √(2 / δ)` only in the iterated limit
    `N → ∞` (`tendsto_noiselessBoundFactor_iterated_limit`).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

variable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Linear-combination integral, Gaussian, and Chebyshev helpers -/

private def IntEq (P : Measure Ω) (f : Ω → ℝ) (v : ℝ) : Prop :=
  Integrable f P ∧ ∫ ω, f ω ∂P = v

private lemma IntEq.const [IsProbabilityMeasure P] (c : ℝ) : IntEq P (fun _ ↦ c) c :=
  ⟨integrable_const c, by simp⟩

private lemma IntEq.smul {f : Ω → ℝ} {v : ℝ} (h : IntEq P f v) (c : ℝ) :
    IntEq P (fun ω ↦ c * f ω) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

private lemma IntEq.add {f g : Ω → ℝ} {u v : ℝ} (hf : IntEq P f u) (hg : IntEq P g v) :
    IntEq P (fun ω ↦ f ω + g ω) (u + v) :=
  ⟨hf.1.fun_add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma IntEq.sub {f g : Ω → ℝ} {u v : ℝ} (hf : IntEq P f u) (hg : IntEq P g v) :
    IntEq P (fun ω ↦ f ω - g ω) (u - v) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma IntEq.congr_val {f : Ω → ℝ} {u v : ℝ} (h : IntEq P f u) (huv : u = v) :
    IntEq P f v := huv ▸ h

private lemma IntEq.congr {f g : Ω → ℝ} {u v : ℝ} (h : IntEq P f u) (hfg : ∀ ω, f ω = g ω)
    (huv : u = v) : IntEq P g v := by
  have hf : f = g := funext hfg
  subst hf; subst huv; exact h

private lemma integrable_pow_gaussianReal (d : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ d) (gaussianReal 0 1) := by
  rcases eq_zero_or_pos d with rfl | hd
  · simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (d : ℝ≥0)).integrable_norm_pow
      (by positivity)).mono' (continuous_pow d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simp [norm_pow])

private lemma integrable_norm_pow_stdGaussian (k : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rcases eq_zero_or_pos k with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin n))) (k : ℝ≥0)
      ENNReal.coe_ne_top).integrable_norm_pow (by positivity)

private lemma integrable_norm_pow_affine_stdGaussian {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin q) ↦ ‖M.toEuclideanLin u + b‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) := by
  let CL := M.toEuclideanLin.toContinuousLinearMap
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ ‖M.toEuclideanLin u + b‖ ^ k :=
    ((CL.continuous.add continuous_const).norm).pow k
  refine (((integrable_norm_pow_stdGaussian (n := q) k).const_mul ((2 * ‖CL‖) ^ k)).add
    (integrable_const ((2 * ‖b‖) ^ k))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : ‖M.toEuclideanLin u + b‖ ≤ ‖CL‖ * ‖u‖ + ‖b‖ :=
    (norm_add_le _ _).trans (by gcongr; exact CL.le_opNorm u)
  rcases le_total (‖CL‖ * ‖u‖) ‖b‖ with h | h
  · exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
      (le_add_of_nonneg_left (by positivity))
  · have hle : ‖M.toEuclideanLin u + b‖ ^ k ≤ (2 * ‖CL‖ * ‖u‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    rw [mul_pow] at hle
    exact hle.trans (le_add_of_nonneg_right (by positivity))

private lemma integral_norm_sq_affine_stdGaussian {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    IntEq (stdGaussian (EuclideanSpace ℝ (Fin q)))
      (fun u ↦ ‖M.toEuclideanLin u + b‖ ^ 2) ((M * Mᵀ).trace + ‖b‖ ^ 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin q))
  have hquad (u : EuclideanSpace ℝ (Fin q)) :
      ‖M.toEuclideanLin u‖ ^ 2 = ⟪u, (Mᵀ * M).toEuclideanLin u⟫_ℝ := by
    have hid : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (M.toEuclideanLin u) =
        M.toEuclideanLin u := by ext i; simp
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix (Fin p) (Fin p) ℝ) u
    simpa [hid, real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have e1 : IntEq μ (fun u ↦ ‖M.toEuclideanLin u‖ ^ 2) (M * Mᵀ).trace := by
    refine ⟨by simpa only [add_zero] using integrable_norm_pow_affine_stdGaussian M 0 2, ?_⟩
    simp_rw [hquad]
    have hq := integral_quadForm_stdGaussian (HasLaw.id (μ := μ)) (Mᵀ * M)
    dsimp only [id_eq] at hq
    rw [hq, Matrix.trace_mul_comm Mᵀ M]
  have e2 : IntEq μ (fun u ↦ ⟪M.toEuclideanLin u, b⟫_ℝ) 0 := by
    let CL := M.toEuclideanLin.toContinuousLinearMap
    refine ⟨((integrable_norm_pow_stdGaussian (n := q) 1).const_mul (‖CL‖ * ‖b‖)).mono'
        (CL.continuous.inner continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ?_), ?_⟩
    · rw [Real.norm_eq_abs, pow_one]
      have h := (abs_real_inner_le_norm (M.toEuclideanLin u) b).trans
        (mul_le_mul_of_nonneg_right (CL.le_opNorm u) (norm_nonneg b))
      linarith
    · let f : StrongDual ℝ (EuclideanSpace ℝ (Fin q)) := (innerSL ℝ b).comp CL
      have hf (u : EuclideanSpace ℝ (Fin q)) : ⟪M.toEuclideanLin u, b⟫_ℝ = f u := by
        simp [f, CL, real_inner_comm]
      simp_rw [hf]; exact integral_strongDual_stdGaussian f
  exact ((e1.add (e2.smul 2)).add (IntEq.const (‖b‖ ^ 2))).congr
    (fun u ↦ (norm_add_sq_real _ _).symm) (by ring)

private lemma rowMatrix_transpose_mul_self (b : EuclideanSpace ℝ (Fin n)) :
    (rowMatrix b)ᵀ * rowMatrix b = outerProd b := by
  ext i j; simp [Matrix.mul_apply, outerProd_apply]

private lemma trace_outerProd (b : EuclideanSpace ℝ (Fin n)) : (outerProd b).trace = ‖b‖ ^ 2 := by
  rw [← rowMatrix_transpose_mul_self, trace_transpose_mul_rowMatrix]

private lemma trace_rowMatrix_mul_transpose (u : EuclideanSpace ℝ (Fin n)) :
    (rowMatrix u * (rowMatrix u)ᵀ).trace = ‖u‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, trace_transpose_mul_rowMatrix]

private lemma trace_sq_rowMatrix_mul_transpose (u : EuclideanSpace ℝ (Fin n)) :
    (rowMatrix u * (rowMatrix u)ᵀ * (rowMatrix u * (rowMatrix u)ᵀ)).trace = ‖u‖ ^ 4 := by
  have h1 : rowMatrix u * (rowMatrix u)ᵀ = Matrix.of fun _ _ ↦ ‖u‖ ^ 2 := by
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.trace, Fin.sum_univ_one] using trace_rowMatrix_mul_transpose u
  rw [h1]
  simp [Matrix.trace, Matrix.mul_apply]; ring

private lemma prob_le_mean_add_sqrt_variance_div [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | f ω ≤ (∫ ω', f ω' ∂P) + Real.sqrt (variance f P / δ)} := by
  by_cases hδ1 : 1 ≤ δ
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
  push Not at hδ1
  let μ := ∫ ω', f ω' ∂P; let V := variance f P
  by_cases hV : V = 0
  · have hae : ∀ᵐ ω ∂P, f ω = μ := ae_eq_integral_of_variance_eq_zero hf hV
    have hc : P ({ω | f ω = μ}ᶜ) = 0 := by rw [Set.compl_ofPred]; exact hae
    have hsub : {ω | f ω = μ} ⊆ {ω | f ω ≤ μ + Real.sqrt (V / δ)} := fun ω hω ↦ by
      change f ω = μ at hω; change f ω ≤ μ + Real.sqrt (V / δ)
      rw [hω, hV, zero_div, Real.sqrt_zero, add_zero]
    have h1 : (1 : ℝ≥0∞) ≤ P {ω | f ω ≤ μ + Real.sqrt (V / δ)} := calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω | f ω = μ} ∪ {ω | f ω = μ}ᶜ) := by rw [Set.union_compl_self]
      _ ≤ P {ω | f ω = μ} + P ({ω | f ω = μ}ᶜ) := measure_union_le _ _
      _ = P {ω | f ω = μ} := by rw [hc, add_zero]
      _ ≤ P {ω | f ω ≤ μ + Real.sqrt (V / δ)} := measure_mono hsub
    exact (ENNReal.ofReal_le_one.mpr (by linarith)).trans h1
  · have hVpos : 0 < V := lt_of_le_of_ne (variance_nonneg f P) (Ne.symm hV)
    let ε := Real.sqrt (V / δ)
    have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hVpos hδ)
    have hcheb : P {ω | ε ≤ |f ω - μ|} ≤ ENNReal.ofReal δ := by
      have h := meas_ge_le_variance_div_sq hf hε
      have hsq : V / ε ^ 2 = δ := by
        dsimp only [ε]; rw [Real.sq_sqrt (div_nonneg hVpos.le hδ.le)]
        field_simp [hVpos.ne', hδ.ne']
      simpa only [μ, V, hsq] using h
    have huniv : Set.univ ⊆ {ω | ε ≤ |f ω - μ|} ∪ {ω | f ω ≤ μ + ε} := fun ω _ ↦ by
      by_cases h : ε ≤ |f ω - μ|
      · exact Or.inl h
      · right; push Not at h; change f ω ≤ μ + ε; linarith [le_abs_self (f ω - μ)]
    have hsum : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ + P {ω | f ω ≤ μ + ε} := calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | ε ≤ |f ω - μ|} ∪ {ω | f ω ≤ μ + ε}) := measure_mono huniv
      _ ≤ P {ω | ε ≤ |f ω - μ|} + P {ω | f ω ≤ μ + ε} := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ + P {ω | f ω ≤ μ + ε} := by gcongr
    have h1eq : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add (by linarith) hδ.le, sub_add_cancel, ENNReal.ofReal_one]
    rw [← h1eq, add_comm (ENNReal.ofReal δ)] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum

/-! ### 2. Systematic (noiseless) second moment, variance, and Chebyshev bounds -/

private noncomputable def sysInner (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : ℝ :=
  let M := A * (1 - (η / (N : ℝ)) • sampleGramMatrix X)
  2 * (M * Mᵀ * (M * Mᵀ)).trace + (M * Mᵀ).trace ^ 2

private lemma sysInner_expand (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    let a := η / (N : ℝ); let B := Aᵀ * A; let Q := sampleGramMatrix X
    sysInner A η X =
      2 * ((B * B).trace - 4 * a * ((B * B) * Q).trace +
          2 * a ^ 2 * ((B * B) * Q * Q).trace + 4 * a ^ 2 * (B * Q * B * Q).trace -
          4 * a ^ 3 * (B * Q * B * (Q * Q)).trace + a ^ 4 * (B * (Q * Q) * B * (Q * Q)).trace) +
        (B.trace ^ 2 - 4 * a * B.trace * (B * Q).trace +
          2 * a ^ 2 * B.trace * (B * Q * Q).trace + 4 * a ^ 2 * (B * Q).trace ^ 2 -
          4 * a ^ 3 * ((B * Q).trace * (B * (Q * Q)).trace) +
          a ^ 4 * (B * (Q * Q)).trace ^ 2) := by
  intro a B Q
  let S : Matrix (Fin n) (Fin n) ℝ := 1 - a • Q
  have hS : Sᵀ = S := by
    dsimp only [S, Q]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      sampleGramMatrix_transpose]
  have hS2 : S * S = 1 - (2 * a) • Q + a ^ 2 • (Q * Q) := by
    dsimp only [S]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr1 : (A * S * (A * S)ᵀ).trace = (B * (S * S)).trace := by
    rw [Matrix.transpose_mul, hS,
      show A * S * (S * Aᵀ) = (A * (S * S)) * Aᵀ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm _ Aᵀ]; simp only [B, Matrix.mul_assoc]
  have htr2 : (A * S * (A * S)ᵀ * (A * S * (A * S)ᵀ)).trace =
      (B * (S * S) * B * (S * S)).trace := by
    rw [Matrix.transpose_mul, hS,
      show A * S * (S * Aᵀ) * (A * S * (S * Aᵀ)) =
        (A * (S * S) * Aᵀ * A * (S * S)) * Aᵀ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm _ Aᵀ]; simp only [B, Matrix.mul_assoc]
  have hBS2 : (B * (S * S)).trace =
      B.trace - 2 * a * (B * Q).trace + a ^ 2 * (B * (Q * Q)).trace := by
    rw [hS2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
  have hBS2_sq : (B * (S * S) * B * (S * S)).trace =
      (B * B).trace - 4 * a * ((B * B) * Q).trace + 2 * a ^ 2 * ((B * B) * Q * Q).trace +
        4 * a ^ 2 * (B * Q * B * Q).trace - 4 * a ^ 3 * (B * Q * B * (Q * Q)).trace +
        a ^ 4 * (B * (Q * Q) * B * (Q * Q)).trace := by
    have hC : B * (S * S) = B - (2 * a) • (B * Q) + a ^ 2 • (B * (Q * Q)) := by
      rw [hS2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
    rw [Matrix.mul_assoc (B * (S * S)) B (S * S), hC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [show (B * Q * B).trace = (B * B * Q).trace by
          rw [Matrix.trace_mul_comm (B * Q) B, ← Matrix.mul_assoc],
      show (B * (Q * Q) * B).trace = (B * B * Q * Q).trace by
          rw [Matrix.trace_mul_comm (B * (Q * Q)) B]; simp only [Matrix.mul_assoc],
      show (B * (Q * Q) * (B * Q)).trace = (B * Q * B * (Q * Q)).trace by
          rw [Matrix.trace_mul_comm (B * (Q * Q)) (B * Q)]; simp only [Matrix.mul_assoc],
      show (B * (B * Q)).trace = (B * B * Q).trace by simp only [Matrix.mul_assoc],
      show (B * (B * (Q * Q))).trace = (B * B * Q * Q).trace by simp only [Matrix.mul_assoc],
      show (B * Q * (B * Q)).trace = (B * Q * B * Q).trace by simp only [Matrix.mul_assoc],
      show (B * Q * (B * (Q * Q))).trace = (B * Q * B * (Q * Q)).trace by
          simp only [Matrix.mul_assoc],
      show (B * (Q * Q) * (B * (Q * Q))).trace = (B * (Q * Q) * B * (Q * Q)).trace by
          simp only [Matrix.mul_assoc]]; ring
  dsimp only [sysInner]
  rw [htr1, htr2, hBS2_sq, hBS2, Matrix.mul_assoc B Q Q]; ring

private lemma intEq_sysInner [IsProbabilityMeasure P] (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    IntEq P (fun ω ↦ sysInner A η (X ω))
      ((1 + (η / (N : ℝ)) * (N : ℝ) * (-4 + (η / (N : ℝ)) * (2 * (5 + (n : ℝ) + 3 * (N : ℝ)) +
        (η / (N : ℝ)) * (2 + (N : ℝ)) * (3 + (n : ℝ) + (N : ℝ)) *
          (-4 + (η / (N : ℝ)) * (5 + (n : ℝ) + (N : ℝ)))))) *
        (2 * (Aᵀ * A * (Aᵀ * A)).trace + (Aᵀ * A).trace ^ 2)) := by
  let a := η / (N : ℝ); let B := Aᵀ * A
  have hB : B.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e1 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix (B * B) hX,
    integral_trace_mul_sampleGramMatrix (B * B) hX⟩
  have e2 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_sq (B * B) hX,
    integral_trace_mul_sampleGramMatrix_sq (B * B) hX⟩
  have e3 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix B hX,
    integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix hB hX⟩
  have e4 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix_sq B hX,
    integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix_sq hB hX⟩
  have e5 : IntEq P _ _ :=
    ⟨integrable_trace_mul_sampleGramMatrix_sq_mul_mul_sampleGramMatrix_sq B hX,
      integral_trace_mul_sampleGramMatrix_sq_mul_mul_sampleGramMatrix_sq hB hX⟩
  have e6 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix B hX,
    integral_trace_mul_sampleGramMatrix B hX⟩
  have e7 : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_sq B hX,
    integral_trace_mul_sampleGramMatrix_sq B hX⟩
  have e8 : IntEq P _ _ := ⟨integrable_sq_trace_mul_sampleGramMatrix B hX,
    integral_sq_trace_mul_sampleGramMatrix hB hX⟩
  have e9 : IntEq P _ _ :=
    ⟨integrable_trace_mul_sampleGramMatrix_mul_trace_mul_sampleGramMatrix_sq B hX,
      integral_trace_mul_sampleGramMatrix_mul_trace_mul_sampleGramMatrix_sq hB hX⟩
  have e10 : IntEq P _ _ := ⟨integrable_sq_trace_mul_sampleGramMatrix_sq B hX,
    integral_sq_trace_mul_sampleGramMatrix_sq hB hX⟩
  have p1 := (((((IntEq.const (B * B).trace).sub (e1.smul (4 * a))).add (e2.smul (2 * a ^ 2))).add
    (e3.smul (4 * a ^ 2))).sub (e4.smul (4 * a ^ 3))).add (e5.smul (a ^ 4))
  have p2 := (((((IntEq.const (B.trace ^ 2)).sub (e6.smul (4 * a * B.trace))).add
    (e7.smul (2 * a ^ 2 * B.trace))).add (e8.smul (4 * a ^ 2))).sub
    (e9.smul (4 * a ^ 3))).add (e10.smul (a ^ 4))
  exact ((p1.smul 2).add p2).congr (fun ω ↦ (sysInner_expand A η (X ω)).symm)
    (by dsimp only [a, B]; ring)

private lemma sys_prod_bridge (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    Integrable (fun ω ↦
        ‖(A * (1 - (η / (N : ℝ)) • sampleGramMatrix (X ω))).toEuclideanLin (xHat ω)‖ ^ 4) P ∧
      (∫ ω, ‖(A * (1 - (η / (N : ℝ)) • sampleGramMatrix (X ω))).toEuclideanLin (xHat ω)‖ ^ 4 ∂P) =
        ∫ ω, sysInner A η (X ω) ∂P := by
  let μX := matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1
  let μx := stdGaussian (EuclideanSpace ℝ (Fin n))
  let F : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    gdPointwiseLoss (0 : Matrix (Fin m) (Fin n) ℝ) A 0 η p.1 0 p.2 0 ^ 2
  have hF_meas : Measurable F :=
    (measurable_gdPointwiseLoss (N := N) (0 : Matrix (Fin m) (Fin n) ℝ) A 0 η
      measurable_fst (measurable_const (a := (0 : Matrix (Fin m) (Fin N) ℝ))) measurable_snd
      (measurable_const (a := (0 : EuclideanSpace ℝ (Fin m))))).pow_const 2
  have hF_eq (p : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin n)) :
      F p = ‖(A * (1 - (η / (N : ℝ)) • sampleGramMatrix p.1)).toEuclideanLin p.2‖ ^ 4 := by
    dsimp only [F]
    rw [gdPointwiseLoss_eq_norm_gdResidualMatrix, gdResidualMatrix_def]
    simp only [sub_zero, zero_mul, zero_smul, smul_zero, add_zero, ← pow_mul]
  have hinner (X₀ : Matrix (Fin n) (Fin N) ℝ) :
      IntEq μx (fun u ↦ F (X₀, u)) (sysInner A η X₀) := by
    simp_rw [hF_eq]
    refine ⟨?_, ?_⟩
    · simpa only [add_zero] using integrable_norm_pow_affine_stdGaussian
        (A * (1 - (η / (N : ℝ)) • sampleGramMatrix X₀)) 0 4
    · have h4 := integral_norm_pow_four_affine_stdGaussian (HasLaw.id (μ := μx))
        (A * (1 - (η / (N : ℝ)) • sampleGramMatrix X₀)) 0
      simpa only [id_eq, add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sysInner] using h4
  have hF_int : Integrable F (μX.prod μx) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun X₀ ↦ (hinner X₀).1, ?_⟩
    have hae : (fun X₀ ↦ ∫ u, ‖F (X₀, u)‖ ∂μx) = fun X₀ ↦ sysInner A η X₀ := by
      ext X₀
      simp_rw [show ∀ u, ‖F (X₀, u)‖ = F (X₀, u) from fun u ↦ Real.norm_of_nonneg (sq_nonneg _)]
      exact (hinner X₀).2
    rw [hae]; exact (intEq_sysInner A η (HasLaw.id (μ := μX))).1
  have hX : HasLaw X μX P := measurePreserving_fst.fun_comp_hasLaw hLaw
  have hsys_meas : Measurable (sysInner (N := N) A η) := by
    rw [show sysInner (N := N) A η = fun X₀ ↦ ∫ u, F (X₀, u) ∂μx from
      funext fun X₀ ↦ (hinner X₀).2.symm]
    exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hcomp : Integrable (fun ω ↦ F (X ω, xHat ω)) P := by
    rw [← hLaw.map_eq] at hF_int
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hLaw.aemeasurable).mp hF_int
  have hcomp_eq (ω : Ω) : F (X ω, xHat ω) =
      ‖(A * (1 - (η / (N : ℝ)) • sampleGramMatrix (X ω))).toEuclideanLin (xHat ω)‖ ^ 4 :=
    hF_eq (X ω, xHat ω)
  refine ⟨by simpa only [hcomp_eq] using hcomp, ?_⟩
  simp_rw [← hcomp_eq]
  calc ∫ ω, F (X ω, xHat ω) ∂P
      = ∫ p, F p ∂(μX.prod μx) := hLaw.integral_comp hF_meas.aestronglyMeasurable
    _ = ∫ X₀, (∫ u, F (X₀, u) ∂μx) ∂μX := integral_prod F hF_int
    _ = ∫ X₀, sysInner A η X₀ ∂μX := by simp_rw [fun X₀ ↦ (hinner X₀).2]
    _ = ∫ ω, sysInner A η (X ω) ∂P := (hX.integral_comp hsys_meas.aestronglyMeasurable).symm

private lemma hasLaw_proj_Xx_multi {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P :=
  ((MeasurePreserving.id _).prod (measurePreserving_fst.comp measurePreserving_snd)).fun_comp_hasLaw
    hLaw

private lemma gdPointwiseLoss_zero_noise_sq (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    gdPointwiseLoss W₀ W₁ 0 η X Z xHat zHat ^ 2 =
      ‖((W₁ - W₀) * (1 - (η / (N : ℝ)) • sampleGramMatrix X)).toEuclideanLin xHat‖ ^ 4 := by
  rw [gdPointwiseLoss_eq_norm_gdResidualMatrix, gdResidualMatrix_def]
  simp only [zero_mul, zero_smul, sub_zero, add_zero, ← pow_mul]

/-- Integrability of the squared noiseless multi-output pointwise generalization loss. -/
theorem integrable_sq_gdPointwiseLoss_zero_noise
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    Integrable (fun ω ↦ gdPointwiseLoss W₀ W₁ 0 η (X ω) (Z ω) (xHat ω) (zHat ω) ^ 2) P := by
  simp_rw [gdPointwiseLoss_zero_noise_sq]
  exact (sys_prod_bridge (W₁ - W₀) η (hasLaw_proj_Xx_multi hLaw)).1

/-- Exact second moment of the noiseless multi-output pointwise generalization loss (`0 < N`). -/
theorem expected_sq_gdPointwiseLoss_zero_noise [IsProbabilityMeasure P] (hN : 0 < N)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    ∫ ω, gdPointwiseLoss W₀ W₁ 0 η (X ω) (Z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      (1 + η * (-4 + (η / (N : ℝ)) * (2 * (5 + (n : ℝ) + 3 * (N : ℝ)) +
        (η / (N : ℝ)) * (2 + (N : ℝ)) * (3 + (n : ℝ) + (N : ℝ)) *
          (-4 + (η / (N : ℝ)) * (5 + (n : ℝ) + (N : ℝ)))))) *
        (2 * ((W₁ - W₀)ᵀ * (W₁ - W₀) * ((W₁ - W₀)ᵀ * (W₁ - W₀))).trace +
          (((W₁ - W₀)ᵀ * (W₁ - W₀)).trace) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hXx := hasLaw_proj_Xx_multi hLaw
  have hX : HasLaw X (matrixNormalMeasure 0 1 1) P := measurePreserving_fst.fun_comp_hasLaw hXx
  simp_rw [gdPointwiseLoss_zero_noise_sq]
  rw [(sys_prod_bridge (W₁ - W₀) η hXx).2, (intEq_sysInner (W₁ - W₀) η hX).2,
    div_mul_cancel₀ _ hN0]

private lemma gdSystematicLoss_sq_eq_rowMatrix (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    gdSystematicLoss w₀ w₁ η X xHat ^ 2 =
      ‖(rowMatrix (w₁ - w₀) * (1 - (η / (N : ℝ)) • sampleGramMatrix X)).toEuclideanLin
        xHat‖ ^ 4 := by
  rw [gdSystematicLoss_def, gdScalarPointwiseLoss_eq_gdPointwiseLoss, gdPointwiseLoss_zero_noise_sq,
    ← rowMatrix_sub]

/-- Integrability of the squared noiseless scalar systematic loss `gdSystematicLoss`. -/
theorem integrable_sq_gdSystematicLoss
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    Integrable (fun ω ↦ gdSystematicLoss w₀ w₁ η (X ω) (xHat ω) ^ 2) P := by
  simp_rw [gdSystematicLoss_sq_eq_rowMatrix]
  exact (sys_prod_bridge (rowMatrix (w₁ - w₀)) η hLaw).1

/-- Exact second moment of the noiseless scalar systematic loss `gdSystematicLoss` (`0 < N`). -/
theorem expected_sq_gdSystematicLoss [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    ∫ ω, gdSystematicLoss w₀ w₁ η (X ω) (xHat ω) ^ 2 ∂P =
      3 * ‖w₁ - w₀‖ ^ 4 * (1 + η * (-4 + (η / (N : ℝ)) * (2 * (5 + (n : ℝ) + 3 * (N : ℝ)) +
        (η / (N : ℝ)) * (2 + (N : ℝ)) * (3 + (n : ℝ) + (N : ℝ)) *
          (-4 + (η / (N : ℝ)) * (5 + (n : ℝ) + (N : ℝ)))))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hX : HasLaw X (matrixNormalMeasure 0 1 1) P := measurePreserving_fst.fun_comp_hasLaw hLaw
  simp_rw [gdSystematicLoss_sq_eq_rowMatrix]
  rw [(sys_prod_bridge (rowMatrix (w₁ - w₀)) η hLaw).2,
    (intEq_sysInner (rowMatrix (w₁ - w₀)) η hX).2, div_mul_cancel₀ _ hN0,
    rowMatrix_transpose_mul_self, outerProd_mul_self, Matrix.trace_smul, smul_eq_mul,
    trace_outerProd]; ring

private lemma memLp_two_gdSystematicLoss
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    MemLp (fun ω ↦ gdSystematicLoss w₀ w₁ η (X ω) (xHat ω)) 2 P :=
  (memLp_two_iff_integrable_sq
    ((measurable_gdSystematicLoss (N := N) w₀ w₁ η measurable_fst measurable_snd).comp_aemeasurable
      hLaw.aemeasurable).aestronglyMeasurable).mpr (integrable_sq_gdSystematicLoss w₀ w₁ η hLaw)

/-- Exact variance of the unit-step (`η = 1`) noiseless scalar systematic loss (`0 < N`). -/
theorem variance_gdSystematicLoss_one [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    variance (fun ω ↦ gdSystematicLoss w₀ w₁ 1 (X ω) (xHat ω)) P =
      ‖w₁ - w₀‖ ^ 4 * ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
        (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [variance_eq_sub (memLp_two_gdSystematicLoss w₀ w₁ 1 hLaw)]
  change (∫ ω, gdSystematicLoss w₀ w₁ 1 (X ω) (xHat ω) ^ 2 ∂P) -
      (∫ ω, gdSystematicLoss w₀ w₁ 1 (X ω) (xHat ω) ∂P) ^ 2 = _
  rw [expected_sq_gdSystematicLoss hN w₀ w₁ 1 hLaw, expected_gdSystematicLoss hN w₀ w₁ 1 hLaw]
  field_simp [hN0]; ring

/-- Chebyshev two-sided deviation bound for the unit-step noiseless systematic loss (`0 < N`). -/
theorem chebyshev_gdSystematicLoss_one [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |gdSystematicLoss w₀ w₁ 1 (X ω) (xHat ω) -
        ((n : ℝ) + 1) / (N : ℝ) * ‖w₁ - w₀‖ ^ 2|} ≤
      ENNReal.ofReal (gdVarianceBound w₀ w₁ 0 N / ε ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_two_gdSystematicLoss w₀ w₁ 1 hLaw) hε
  rw [expected_gdSystematicLoss hN w₀ w₁ 1 hLaw, variance_gdSystematicLoss_one hN w₀ w₁ hLaw] at h
  have hmean : ‖w₁ - w₀‖ ^ 2 * ((1 - 1) ^ 2 + 1 ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) =
      ((n : ℝ) + 1) / (N : ℝ) * ‖w₁ - w₀‖ ^ 2 := by ring
  simpa only [hmean, gdVarianceBound_zero_noise] using h

/-- High-probability (`1 - δ`) upper bound for the unit-step noiseless systematic loss (`0 < N`,
`0 < δ`). -/
theorem chebyshev_gdSystematicLoss_one_upper [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | gdSystematicLoss w₀ w₁ 1 (X ω) (xHat ω) ≤
        (((n : ℝ) + 1) / (N : ℝ) +
          Real.sqrt (((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
            (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) / δ)) * ‖w₁ - w₀‖ ^ 2} := by
  have h := prob_le_mean_add_sqrt_variance_div (memLp_two_gdSystematicLoss w₀ w₁ 1 hLaw) hδ
  rw [expected_gdSystematicLoss hN w₀ w₁ 1 hLaw, variance_gdSystematicLoss_one hN w₀ w₁ hLaw] at h
  have hrhs : ‖w₁ - w₀‖ ^ 2 * ((1 - 1) ^ 2 + 1 ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
      Real.sqrt ((‖w₁ - w₀‖ ^ 4 * ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
        (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2)) / δ) =
      (((n : ℝ) + 1) / (N : ℝ) +
        Real.sqrt (((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) / δ)) * ‖w₁ - w₀‖ ^ 2 := by
    rw [mul_div_assoc (‖w₁ - w₀‖ ^ 4), Real.sqrt_mul (by positivity),
      show ‖w₁ - w₀‖ ^ 4 = (‖w₁ - w₀‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  simpa only [hrhs] using h

/-! ### 3. Noisy scalar (`m = 1`) second moment, variance, and Theorem `thm:BB` -/

private noncomputable def scalarResidualVec (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  ((-(σ * (η / (N : ℝ)))) • X).toEuclideanLin z +
    (1 - (η / (N : ℝ)) • sampleGramMatrix X).toEuclideanLin (w₁ - w₀)

private lemma gdScalarPointwiseLoss_eq_sq_inner_add (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    gdScalarPointwiseLoss w₀ w₁ σ η X z xHat zHat =
      (⟪scalarResidualVec w₀ w₁ σ η X z, xHat⟫_ℝ + σ * zHat) ^ 2 := by
  rw [gdScalarPointwiseLoss_eq_gdPointwiseLoss, gdPointwiseLoss_eq_norm_gdResidualMatrix]
  have hres : gdResidualMatrix (rowMatrix w₀) (rowMatrix w₁) σ η X (rowMatrix z) =
      rowMatrix (scalarResidualVec w₀ w₁ σ η X z) := by
    ext i j; fin_cases i
    simp only [gdResidualMatrix_apply, rowMatrix_apply, scalarResidualVec, PiLp.add_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, PiLp.sub_apply, sampleGramMatrix_apply]
    have h1 : ∑ k : Fin n, (w₁ k - w₀ k) *
        ((if k = j then (1 : ℝ) else 0) - η / (N : ℝ) * ∑ r : Fin N, X k r * X j r) =
        ∑ k : Fin n, ((if j = k then (1 : ℝ) else 0) -
          η / (N : ℝ) * ∑ r : Fin N, X j r * X k r) * (w₁ k - w₀ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [mul_comm]
      · have hjk : j ≠ k := Ne.symm hkj
        simp [hkj, hjk, mul_comm]
    have h2 : ∑ r : Fin N, -(σ * (η / (N : ℝ))) * X j r * z r =
        -(σ * (η / (N : ℝ)) * ∑ r : Fin N, z r * X j r) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, h2]; ring
  rw [hres, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    Real.norm_eq_abs, sq_abs]
  congr 1; congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma intEq_zHat_pow_four (t σ : ℝ) :
    IntEq (gaussianReal 0 1) (fun zHat : ℝ ↦ (t + σ * zHat) ^ 4)
      (t ^ 4 + 6 * σ ^ 2 * t ^ 2 + 3 * σ ^ 4) := by
  have e1 : IntEq (gaussianReal 0 1) (fun z : ℝ ↦ z ^ 1) 0 :=
    ⟨integrable_pow_gaussianReal 1, by simp⟩
  have e2 : IntEq (gaussianReal 0 1) (fun z : ℝ ↦ z ^ 2) 1 :=
    ⟨integrable_pow_gaussianReal 2, integral_pow_two_gaussianReal_zero_one⟩
  have e3 : IntEq (gaussianReal 0 1) (fun z : ℝ ↦ z ^ 3) 0 :=
    ⟨integrable_pow_gaussianReal 3, integral_pow_three_gaussianReal_zero_one⟩
  have e4 : IntEq (gaussianReal 0 1) (fun z : ℝ ↦ z ^ 4) 3 :=
    ⟨integrable_pow_gaussianReal 4, integral_pow_four_gaussianReal_zero_one⟩
  have h := ((((IntEq.const (t ^ 4)).add (e1.smul (4 * t ^ 3 * σ))).add
    (e2.smul (6 * t ^ 2 * σ ^ 2))).add (e3.smul (4 * t * σ ^ 3))).add (e4.smul (σ ^ 4))
  exact h.congr (fun z ↦ by ring) (by ring)

private lemma intEq_test_scalar (u : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    IntEq ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (⟪u, p.1⟫_ℝ + σ * p.2) ^ 4)
      (3 * ‖u‖ ^ 4 + 6 * σ ^ 2 * ‖u‖ ^ 2 + 3 * σ ^ 4) := by
  let μx := stdGaussian (EuclideanSpace ℝ (Fin n)); let μz := gaussianReal 0 1
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (⟪u, p.1⟫_ℝ + σ * p.2) ^ 4 :=
    ((((innerSL ℝ u).continuous.comp continuous_fst).add
      (continuous_const.mul continuous_snd)).pow 4).measurable
  have hrow_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖(rowMatrix u).toEuclideanLin x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hrow_norm4 (x : EuclideanSpace ℝ (Fin n)) :
      ‖(rowMatrix u).toEuclideanLin x‖ ^ 4 = ⟪u, x⟫_ℝ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hrow_norm]
  have e4 : IntEq μx (fun x ↦ ⟪u, x⟫_ℝ ^ 4) (3 * ‖u‖ ^ 4) := by
    refine ⟨?_, ?_⟩
    · simp_rw [← hrow_norm4]
      simpa only [add_zero] using integrable_norm_pow_affine_stdGaussian (rowMatrix u) 0 4
    · simp_rw [← hrow_norm4]
      have h4 := integral_norm_pow_four_affine_stdGaussian (HasLaw.id (μ := μx)) (rowMatrix u) 0
      simp only [id_eq, add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, trace_rowMatrix_mul_transpose,
        trace_sq_rowMatrix_mul_transpose] at h4
      linarith
  have e2 : IntEq μx (fun x ↦ ⟪u, x⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
    have h2 := integral_norm_sq_affine_stdGaussian (rowMatrix u) 0
    simpa [hrow_norm, trace_rowMatrix_mul_transpose] using h2
  have houter := (e4.add (e2.smul (6 * σ ^ 2))).add (IntEq.const (3 * σ ^ 4))
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (⟪u, p.1⟫_ℝ + σ * p.2) ^ 4) (μx.prod μz) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun x ↦ (intEq_zHat_pow_four ⟪u, x⟫_ℝ σ).1, ?_⟩
    have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∫ zHat, ‖(⟪u, x⟫_ℝ + σ * zHat) ^ 4‖ ∂μz) =
        fun x ↦ ⟪u, x⟫_ℝ ^ 4 + 6 * σ ^ 2 * ⟪u, x⟫_ℝ ^ 2 + 3 * σ ^ 4 := by
      ext x; simp_rw [Real.norm_of_nonneg (by positivity : 0 ≤ (⟪u, x⟫_ℝ + σ * _) ^ 4)]
      exact (intEq_zHat_pow_four ⟪u, x⟫_ℝ σ).2
    rw [hae]; exact houter.1
  refine ⟨hprod, ?_⟩
  rw [integral_prod _ hprod]
  dsimp only [μz]
  simp_rw [fun x ↦ (intEq_zHat_pow_four ⟪u, x⟫_ℝ σ).2]
  exact houter.2

private noncomputable def noisyInner (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : ℝ :=
  let a := η / (N : ℝ); let b := w₁ - w₀; let B := outerProd b; let Q := sampleGramMatrix X
  6 * a ^ 4 * σ ^ 4 * (Q * Q).trace +
    12 * a ^ 2 * σ ^ 2 * ((B * Q).trace - 2 * a * (B * Q * Q).trace +
      a ^ 2 * (B * Q * Q * Q).trace) +
    3 * a ^ 4 * σ ^ 4 * Q.trace ^ 2 +
    6 * a ^ 2 * σ ^ 2 * (‖b‖ ^ 2 * Q.trace - 2 * a * (Q.trace * ⟪b, Q.toEuclideanLin b⟫_ℝ) +
      a ^ 2 * (Q.trace * ⟪b, (Q * Q).toEuclideanLin b⟫_ℝ)) +
    6 * σ ^ 4 * a ^ 2 * Q.trace +
    6 * σ ^ 2 * (B.trace - 2 * a * (B * Q).trace + a ^ 2 * (B * Q * Q).trace) +
    3 * σ ^ 4 + sysInner (rowMatrix b) η X

private lemma intEq_z_step (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    IntEq (stdGaussian (EuclideanSpace ℝ (Fin N)))
      (fun z ↦ 3 * ‖scalarResidualVec w₀ w₁ σ η X z‖ ^ 4 +
        6 * σ ^ 2 * ‖scalarResidualVec w₀ w₁ σ η X z‖ ^ 2 + 3 * σ ^ 4)
      (noisyInner w₀ w₁ σ η X) := by
  let μz := stdGaussian (EuclideanSpace ℝ (Fin N))
  let a := η / (N : ℝ); let b := w₁ - w₀; let B := outerProd b; let Q := sampleGramMatrix X
  let S := 1 - a • Q; let C := (-(σ * a)) • X; let c := S.toEuclideanLin b
  have hS : Sᵀ = S := by
    dsimp only [S, Q]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      sampleGramMatrix_transpose]
  have e4 : IntEq μz (fun z ↦ ‖C.toEuclideanLin z + c‖ ^ 4)
      (2 * (C * Cᵀ * (C * Cᵀ)).trace + 4 * ‖Cᵀ.toEuclideanLin c‖ ^ 2 +
        ((C * Cᵀ).trace + ‖c‖ ^ 2) ^ 2) :=
    ⟨integrable_norm_pow_affine_stdGaussian C c 4,
      by simpa using integral_norm_pow_four_affine_stdGaussian (HasLaw.id (μ := μz)) C c⟩
  have e2 := integral_norm_sq_affine_stdGaussian C c
  have htot := ((e4.smul 3).add (e2.smul (6 * σ ^ 2))).add (IntEq.const (3 * σ ^ 4))
  have hCCT : C * Cᵀ = (a ^ 2 * σ ^ 2) • Q := by
    simp only [C, Q, sampleGramMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]; congr 1; ring
  have htrCCT : (C * Cᵀ).trace = a ^ 2 * σ ^ 2 * Q.trace := by
    rw [hCCT, Matrix.trace_smul, smul_eq_mul]
  have htrCCT2 : (C * Cᵀ * (C * Cᵀ)).trace = a ^ 4 * σ ^ 4 * (Q * Q).trace := by
    rw [hCCT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1; ring
  have hquad_tr (M : Matrix (Fin n) (Fin n) ℝ) : ⟪b, M.toEuclideanLin b⟫_ℝ = (B * M).trace := by
    rw [Matrix.trace_mul_comm, trace_mul_outerProd]
  have hS2 : S * S = 1 - (2 * a) • Q + a ^ 2 • (Q * Q) := by
    dsimp only [S]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hc2_tr : ‖c‖ ^ 2 = B.trace - 2 * a * (B * Q).trace + a ^ 2 * (B * Q * Q).trace := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin S (1 : Matrix (Fin n) (Fin n) ℝ) b
    have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin c = c := by ext i; simp
    have hq : ‖c‖ ^ 2 = ⟪b, (S * S).toEuclideanLin b⟫_ℝ := by
      simpa [c, hid, real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial, hS]
        using h
    rw [hq, hquad_tr, hS2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Matrix.mul_assoc]
  have hc2_inner : ‖c‖ ^ 2 =
      ‖b‖ ^ 2 - 2 * a * ⟪b, Q.toEuclideanLin b⟫_ℝ + a ^ 2 * ⟪b, (Q * Q).toEuclideanLin b⟫_ℝ := by
    rw [hc2_tr, hquad_tr Q, hquad_tr (Q * Q), Matrix.mul_assoc, trace_outerProd]
  have hCTc : ‖Cᵀ.toEuclideanLin c‖ ^ 2 =
      a ^ 2 * σ ^ 2 * ((B * Q).trace - 2 * a * (B * Q * Q).trace +
        a ^ 2 * (B * Q * Q * Q).trace) := by
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Cᵀ (1 : Matrix (Fin N) (Fin N) ℝ) c
    have hid : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin (Cᵀ.toEuclideanLin c) =
        Cᵀ.toEuclideanLin c := by ext i; simp
    have h2 : ‖Cᵀ.toEuclideanLin c‖ ^ 2 = ⟪c, (C * Cᵀ).toEuclideanLin c⟫_ℝ := by
      simpa [hid, real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have h3 := Matrix.inner_toEuclideanLin_toEuclideanLin S (C * Cᵀ) b
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS] at h3
    rw [h2, h3, hquad_tr, hCCT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hSQS : S * Q * S = Q - (2 * a) • (Q * Q) + a ^ 2 • (Q * Q * Q) := by
      dsimp only [S]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hSQS, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have h3c4 : 3 * ‖c‖ ^ 4 = sysInner (rowMatrix b) η X := by
    have hrow : rowMatrix b * S = rowMatrix c := by
      ext i j; fin_cases i
      simp only [rowMatrix_apply, Matrix.mul_apply, c, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : S k j = S j k := by
        simpa only [Matrix.transpose_apply] using congrFun (congrFun hS j) k
      rw [hkj, mul_comm]
    dsimp only [sysInner]
    rw [show rowMatrix b * (1 - (η / (N : ℝ)) • sampleGramMatrix X) = rowMatrix c from hrow,
      trace_rowMatrix_mul_transpose, trace_sq_rowMatrix_mul_transpose]; ring
  refine htot.congr_val ?_
  dsimp only [noisyInner]; rw [htrCCT2, hCTc, htrCCT, ← h3c4]
  calc 3 * (2 * (a ^ 4 * σ ^ 4 * (Q * Q).trace) +
          4 * (a ^ 2 * σ ^ 2 * ((B * Q).trace - 2 * a * (B * Q * Q).trace +
            a ^ 2 * (B * Q * Q * Q).trace)) + (a ^ 2 * σ ^ 2 * Q.trace + ‖c‖ ^ 2) ^ 2) +
        6 * σ ^ 2 * (a ^ 2 * σ ^ 2 * Q.trace + ‖c‖ ^ 2) + 3 * σ ^ 4
      = 6 * a ^ 4 * σ ^ 4 * (Q * Q).trace +
          12 * a ^ 2 * σ ^ 2 * ((B * Q).trace - 2 * a * (B * Q * Q).trace +
            a ^ 2 * (B * Q * Q * Q).trace) + 3 * a ^ 4 * σ ^ 4 * Q.trace ^ 2 +
          6 * a ^ 2 * σ ^ 2 * (Q.trace * ‖c‖ ^ 2) + 6 * σ ^ 4 * a ^ 2 * Q.trace +
          6 * σ ^ 2 * ‖c‖ ^ 2 + 3 * σ ^ 4 + 3 * ‖c‖ ^ 4 := by ring
    _ = _ := by
      rw [show Q.trace * ‖c‖ ^ 2 = ‖b‖ ^ 2 * Q.trace -
          2 * a * (Q.trace * ⟪b, Q.toEuclideanLin b⟫_ℝ) +
          a ^ 2 * (Q.trace * ⟪b, (Q * Q).toEuclideanLin b⟫_ℝ) from by rw [hc2_inner]; ring,
        hc2_tr]

private lemma intEq_noisyInner [IsProbabilityMeasure P]
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    let a := η / (N : ℝ); let b := w₁ - w₀
    IntEq P (fun ω ↦ noisyInner w₀ w₁ σ η (X ω))
      (6 * a ^ 4 * σ ^ 4 * (N : ℝ) * (n : ℝ) * ((N : ℝ) + (n : ℝ) + 1) +
        12 * a ^ 2 * σ ^ 2 * ‖b‖ ^ 2 * ((N : ℝ) - 2 * a * (N : ℝ) * ((N : ℝ) + (n : ℝ) + 1) +
          a ^ 2 * (N : ℝ) * (4 + (n : ℝ) ^ 2 + 3 * (n : ℝ) * (1 + (N : ℝ)) +
            (N : ℝ) * (3 + (N : ℝ)))) +
        3 * a ^ 4 * σ ^ 4 * (N : ℝ) * (2 * (n : ℝ) + (N : ℝ) * (n : ℝ) ^ 2) +
        6 * a ^ 2 * σ ^ 2 * ‖b‖ ^ 2 *
          ((N : ℝ) * (n : ℝ) - 2 * a * (N : ℝ) * (2 + (N : ℝ) * (n : ℝ)) +
            a ^ 2 * (N : ℝ) * (1 + (n : ℝ) + (N : ℝ)) * (4 + (n : ℝ) * (N : ℝ))) +
        6 * σ ^ 4 * a ^ 2 * (n : ℝ) * (N : ℝ) +
        6 * σ ^ 2 * ‖b‖ ^ 2 *
          (1 - 2 * a * (N : ℝ) + a ^ 2 * (N : ℝ) * ((N : ℝ) + (n : ℝ) + 1)) +
        3 * σ ^ 4 +
        3 * ‖b‖ ^ 4 * (1 + a * (N : ℝ) * (-4 + a * (2 * (5 + (n : ℝ) + 3 * (N : ℝ)) +
          a * (2 + (N : ℝ)) * (3 + (n : ℝ) + (N : ℝ)) *
            (-4 + a * (5 + (n : ℝ) + (N : ℝ))))))) := by
  let a := η / (N : ℝ); let b := w₁ - w₀; let B := outerProd b
  have eQ : IntEq P (fun ω ↦ (sampleGramMatrix (X ω)).trace) ((N : ℝ) * (n : ℝ)) :=
    ⟨by simpa only [Matrix.one_mul] using
        integrable_trace_mul_sampleGramMatrix (1 : Matrix (Fin n) (Fin n) ℝ) hX,
      by simpa only [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using
        integral_trace_mul_sampleGramMatrix (1 : Matrix (Fin n) (Fin n) ℝ) hX⟩
  have eQQ : IntEq P _ _ := ⟨integrable_trace_sampleGramMatrix_sq hX,
    integral_trace_sampleGramMatrix_sq hX⟩
  have eBQ : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix B hX,
    integral_trace_mul_sampleGramMatrix B hX⟩
  have eBQQ : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_sq B hX,
    integral_trace_mul_sampleGramMatrix_sq B hX⟩
  have eBQQQ : IntEq P _ _ := ⟨integrable_trace_mul_sampleGramMatrix_cube B hX,
    integral_trace_mul_sampleGramMatrix_cube B hX⟩
  have eQ2 : IntEq P _ _ := ⟨integrable_sq_trace_sampleGramMatrix hX,
    integral_sq_trace_sampleGramMatrix hX⟩
  have eQq1 : IntEq P _ _ := ⟨integrable_trace_sampleGramMatrix_mul_quadForm hX b,
    integral_trace_sampleGramMatrix_mul_quadForm hX b⟩
  have eQq2 : IntEq P _ _ := ⟨integrable_trace_sampleGramMatrix_mul_sq_quadForm hX b,
    integral_trace_sampleGramMatrix_mul_sq_quadForm hX b⟩
  have eSys := intEq_sysInner (rowMatrix b) η hX
  have t1 := eQQ.smul (6 * a ^ 4 * σ ^ 4)
  have t2 := ((eBQ.sub (eBQQ.smul (2 * a))).add (eBQQQ.smul (a ^ 2))).smul (12 * a ^ 2 * σ ^ 2)
  have t3 := eQ2.smul (3 * a ^ 4 * σ ^ 4)
  have t4 := (((eQ.smul (‖b‖ ^ 2)).sub (eQq1.smul (2 * a))).add
    (eQq2.smul (a ^ 2))).smul (6 * a ^ 2 * σ ^ 2)
  have t5 := eQ.smul (6 * σ ^ 4 * a ^ 2)
  have t6 := (((IntEq.const B.trace).sub (eBQ.smul (2 * a))).add
    (eBQQ.smul (a ^ 2))).smul (6 * σ ^ 2)
  have h := ((((((t1.add t2).add t3).add t4).add t5).add t6).add
    (IntEq.const (3 * σ ^ 4))).add eSys
  refine h.congr_val ?_
  dsimp only [a, B]
  rw [rowMatrix_transpose_mul_self, outerProd_mul_self, Matrix.trace_smul, smul_eq_mul,
    trace_outerProd]; ring

private lemma scalar_sq_prod_bridge
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    Integrable (fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P ∧
      HasLaw X (matrixNormalMeasure 0 1 1) P ∧
      (∫ ω, gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) =
        ∫ ω, noisyInner w₀ w₁ σ η (X ω) ∂P := by
  let μX := matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1
  let μz := stdGaussian (EuclideanSpace ℝ (Fin N))
  let μx := stdGaussian (EuclideanSpace ℝ (Fin n)); let μzH := gaussianReal 0 1
  let F : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
    gdScalarPointwiseLoss w₀ w₁ σ η q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2
  have hF_meas : Measurable F :=
    (measurable_gdScalarPointwiseLoss w₀ w₁ σ η measurable_fst
      (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).pow_const 2
  have hF_eq (q : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin n) × ℝ) :
      F q = (⟪scalarResidualVec w₀ w₁ σ η q.1 q.2.1, q.2.2.1⟫_ℝ + σ * q.2.2.2) ^ 4 := by
    dsimp only [F]; rw [gdScalarPointwiseLoss_eq_sq_inner_add, ← pow_mul]
  let G : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun p ↦
    3 * ‖scalarResidualVec w₀ w₁ σ η p.1 p.2‖ ^ 4 +
      6 * σ ^ 2 * ‖scalarResidualVec w₀ w₁ σ η p.1 p.2‖ ^ 2 + 3 * σ ^ 4
  have hinner_xz (X₀ : Matrix (Fin n) (Fin N) ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) :
      IntEq (μx.prod μzH) (fun r ↦ F (X₀, z₀, r)) (G (X₀, z₀)) := by
    simp_rw [hF_eq]; exact intEq_test_scalar (scalarResidualVec w₀ w₁ σ η X₀ z₀) σ
  have hslice_int (X₀ : Matrix (Fin n) (Fin N) ℝ) :
      IntEq (μz.prod (μx.prod μzH)) (fun t ↦ F (X₀, t)) (noisyInner w₀ w₁ σ η X₀) := by
    have hms : Measurable fun t : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        F (X₀, t) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun t ↦ F (X₀, t)) (μz.prod (μx.prod μzH)) := by
      refine (integrable_prod_iff hms.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun z₀ ↦ (hinner_xz X₀ z₀).1, ?_⟩
      have hae : (fun z₀ ↦ ∫ r, ‖F (X₀, z₀, r)‖ ∂(μx.prod μzH)) = fun z₀ ↦ G (X₀, z₀) := by
        ext z₀; simp_rw [show ∀ r, ‖F (X₀, z₀, r)‖ = F (X₀, z₀, r) from fun r ↦
          Real.norm_of_nonneg (sq_nonneg _)]
        exact (hinner_xz X₀ z₀).2
      rw [hae]; exact (intEq_z_step w₀ w₁ σ η X₀).1
    refine ⟨hint, ?_⟩
    rw [integral_prod _ hint]; simp_rw [fun z₀ ↦ (hinner_xz X₀ z₀).2]
    exact (intEq_z_step w₀ w₁ σ η X₀).2
  have hF_int : Integrable F (μX.prod (μz.prod (μx.prod μzH))) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun X₀ ↦ (hslice_int X₀).1, ?_⟩
    have hae : (fun X₀ ↦ ∫ t, ‖F (X₀, t)‖ ∂(μz.prod (μx.prod μzH))) =
        fun X₀ ↦ noisyInner w₀ w₁ σ η X₀ := by
      ext X₀; simp_rw [show ∀ t, ‖F (X₀, t)‖ = F (X₀, t) from fun t ↦
        Real.norm_of_nonneg (sq_nonneg _)]
      exact (hslice_int X₀).2
    rw [hae]; exact (intEq_noisyInner w₀ w₁ σ η (HasLaw.id (μ := μX))).1
  have hX : HasLaw X μX P := measurePreserving_fst.fun_comp_hasLaw hLaw
  have hnoisy_meas : Measurable (noisyInner (N := N) w₀ w₁ σ η) := by
    rw [show noisyInner (N := N) w₀ w₁ σ η = fun X₀ ↦ ∫ t, F (X₀, t) ∂(μz.prod (μx.prod μzH)) from
      funext fun X₀ ↦ (hslice_int X₀).2.symm]
    exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨?_, hX, ?_⟩
  · rw [← hLaw.map_eq] at hF_int
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hLaw.aemeasurable).mp hF_int
  · calc ∫ ω, F (X ω, z ω, xHat ω, zHat ω) ∂P
        = ∫ q, F q ∂(μX.prod (μz.prod (μx.prod μzH))) :=
          hLaw.integral_comp hF_meas.aestronglyMeasurable
      _ = ∫ X₀, (∫ t, F (X₀, t) ∂(μz.prod (μx.prod μzH))) ∂μX := integral_prod F hF_int
      _ = ∫ X₀, noisyInner w₀ w₁ σ η X₀ ∂μX := by simp_rw [fun X₀ ↦ (hslice_int X₀).2]
      _ = ∫ ω, noisyInner w₀ w₁ σ η (X ω) ∂P :=
          (hX.integral_comp hnoisy_meas.aestronglyMeasurable).symm

/-- Integrability of the squared scalar-output (`m = 1`) pointwise generalization loss. -/
theorem integrable_sq_gdScalarPointwiseLoss
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    Integrable (fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P :=
  (scalar_sq_prod_bridge w₀ w₁ σ η hLaw).1

/-- Exact second moment of the noisy scalar-output (`m = 1`) pointwise generalization loss
for arbitrary step size `η` (`0 < N`). -/
theorem expected_sq_gdScalarPointwiseLoss [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    let a := η / (N : ℝ); let b := w₁ - w₀
    ∫ ω, gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      6 * a ^ 4 * σ ^ 4 * (N : ℝ) * (n : ℝ) * ((N : ℝ) + (n : ℝ) + 1) +
        12 * a ^ 2 * σ ^ 2 * ‖b‖ ^ 2 * ((N : ℝ) - 2 * a * (N : ℝ) * ((N : ℝ) + (n : ℝ) + 1) +
          a ^ 2 * (N : ℝ) * (4 + (n : ℝ) ^ 2 + 3 * (n : ℝ) * (1 + (N : ℝ)) +
            (N : ℝ) * (3 + (N : ℝ)))) +
        3 * a ^ 4 * σ ^ 4 * (N : ℝ) * (2 * (n : ℝ) + (N : ℝ) * (n : ℝ) ^ 2) +
        6 * a ^ 2 * σ ^ 2 * ‖b‖ ^ 2 *
          ((N : ℝ) * (n : ℝ) - 2 * a * (N : ℝ) * (2 + (N : ℝ) * (n : ℝ)) +
            a ^ 2 * (N : ℝ) * (1 + (n : ℝ) + (N : ℝ)) * (4 + (n : ℝ) * (N : ℝ))) +
        6 * σ ^ 4 * a ^ 2 * (n : ℝ) * (N : ℝ) +
        6 * σ ^ 2 * ‖b‖ ^ 2 *
          (1 - 2 * a * (N : ℝ) + a ^ 2 * (N : ℝ) * ((N : ℝ) + (n : ℝ) + 1)) +
        3 * σ ^ 4 +
        3 * ‖b‖ ^ 4 * (1 + η * (-4 + a * (2 * (5 + (n : ℝ) + 3 * (N : ℝ)) +
          a * (2 + (N : ℝ)) * (3 + (n : ℝ) + (N : ℝ)) *
            (-4 + a * (5 + (n : ℝ) + (N : ℝ)))))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rcases scalar_sq_prod_bridge w₀ w₁ σ η hLaw with ⟨_, hX, hval⟩
  rw [hval, (intEq_noisyInner w₀ w₁ σ η hX).2, div_mul_cancel₀ _ hN0]

/-- Unit-step (`η = 1`) specialization of the noisy scalar second moment (`0 < N`). -/
theorem expected_sq_gdScalarPointwiseLoss_one [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    ∫ ω, gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      σ ^ 4 * (3 + (12 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (6 * (n : ℝ) + 3 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 + (6 * (n : ℝ)) / (N : ℝ)) +
        ‖w₁ - w₀‖ ^ 2 * σ ^ 2 * ((72 + 60 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (12 + 18 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 +
          (6 * (n : ℝ)) / (N : ℝ) + 6 / (N : ℝ)) +
        ‖w₁ - w₀‖ ^ 4 * ((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (21 + 12 * (n : ℝ) + 3 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [expected_sq_gdScalarPointwiseLoss hN w₀ w₁ σ 1 hLaw]
  field_simp [hN0]; ring

private lemma memLp_two_gdScalarPointwiseLoss
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    MemLp (fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω)) 2 P :=
  (memLp_two_iff_integrable_sq
    ((measurable_gdScalarPointwiseLoss w₀ w₁ σ η measurable_fst
      (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp_aemeasurable
      hLaw.aemeasurable).aestronglyMeasurable).mpr
    (integrable_sq_gdScalarPointwiseLoss w₀ w₁ σ η hLaw)

/-- Exact variance of the unit-step (`η = 1`) noisy scalar pointwise loss (`0 < N`), matching
`gdVarianceBound`. -/
theorem variance_gdScalarPointwiseLoss_one [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    variance (fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω)) P =
      gdVarianceBound w₀ w₁ σ N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [variance_eq_sub (memLp_two_gdScalarPointwiseLoss w₀ w₁ σ 1 hLaw)]
  change (∫ ω, gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) -
      (∫ ω, gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω) ∂P) ^ 2 = _
  rw [expected_sq_gdScalarPointwiseLoss_one hN w₀ w₁ σ hLaw,
    expected_gdScalarPointwiseLoss hN w₀ w₁ σ 1 hLaw, gdVarianceBound_def]
  field_simp [hN0]; ring

/-- Chebyshev two-sided deviation bound for the unit-step noisy scalar pointwise loss (`0 < N`). -/
theorem chebyshev_gdScalarPointwiseLoss_one [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω) -
        (‖w₁ - w₀‖ ^ 2 * ((n : ℝ) + 1) + σ ^ 2 * ((n : ℝ) + (N : ℝ))) / (N : ℝ)|} ≤
      ENNReal.ofReal (gdVarianceBound w₀ w₁ σ N / ε ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := meas_ge_le_variance_div_sq (memLp_two_gdScalarPointwiseLoss w₀ w₁ σ 1 hLaw) hε
  rw [expected_gdScalarPointwiseLoss hN w₀ w₁ σ 1 hLaw,
    variance_gdScalarPointwiseLoss_one hN w₀ w₁ σ hLaw] at h
  have hmean : ‖w₁ - w₀‖ ^ 2 * ((1 - 1) ^ 2 + 1 ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
      σ ^ 2 * (1 + 1 ^ 2 * (n : ℝ) / (N : ℝ)) =
      (‖w₁ - w₀‖ ^ 2 * ((n : ℝ) + 1) + σ ^ 2 * ((n : ℝ) + (N : ℝ))) / (N : ℝ) := by
    field_simp [hN0]; ring
  simpa only [hmean] using h

/-- Finite-sample high-probability generalization error bound for unit-step scalar gradient
descent (`0 < N`, `0 < δ`). -/
theorem thm_BB_generalization_bound [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | gdScalarPointwiseLoss w₀ w₁ σ 1 (X ω) (z ω) (xHat ω) (zHat ω) ≤
        (‖w₁ - w₀‖ ^ 2 * ((n : ℝ) + 1) + σ ^ 2 * ((n : ℝ) + (N : ℝ))) / (N : ℝ) +
          Real.sqrt (gdVarianceBound w₀ w₁ σ N / δ)} := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := prob_le_mean_add_sqrt_variance_div (memLp_two_gdScalarPointwiseLoss w₀ w₁ σ 1 hLaw) hδ
  rw [expected_gdScalarPointwiseLoss hN w₀ w₁ σ 1 hLaw,
    variance_gdScalarPointwiseLoss_one hN w₀ w₁ σ hLaw] at h
  have hmean : ‖w₁ - w₀‖ ^ 2 * ((1 - 1) ^ 2 + 1 ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
      σ ^ 2 * (1 + 1 ^ 2 * (n : ℝ) / (N : ℝ)) =
      (‖w₁ - w₀‖ ^ 2 * ((n : ℝ) + 1) + σ ^ 2 * ((n : ℝ) + (N : ℝ))) / (N : ℝ) := by
    field_simp [hN0]; ring
  simpa only [hmean] using h

/-! ### 4. Asymptotics of the noiseless bound factor -/

/-- Dimensionless factor multiplying `‖w₁ - w₀‖²` in the unit-step noiseless Chebyshev upper
bound. -/
noncomputable def noiselessBoundFactor (n N : ℕ) (δ : ℝ) : ℝ :=
  ((n : ℝ) + 1) / (N : ℝ) +
    Real.sqrt (((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
      (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) / δ)

/-- Definitional unfolding lemma for `noiselessBoundFactor`. -/
theorem noiselessBoundFactor_def (n N : ℕ) (δ : ℝ) :
    noiselessBoundFactor n N δ =
      ((n : ℝ) + 1) / (N : ℝ) +
        Real.sqrt (((90 + 48 * (n : ℝ) + 6 * (n : ℝ) ^ 2) / (N : ℝ) ^ 3 +
          (20 + 10 * (n : ℝ) + 2 * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) / δ) := by rfl

/-- For fixed `N > 0` and `δ > 0`, the normalized noiseless bound factor converges to
`1 + √((2 + 6 / N) / δ)` as `n → ∞`. -/
theorem tendsto_noiselessBoundFactor_div_ratio (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ ↦ noiselessBoundFactor n N δ / ((n : ℝ) / (N : ℝ))) Filter.atTop
      (nhds (1 + Real.sqrt ((2 + 6 / (N : ℝ)) / δ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), div_pow, one_pow] using hinv.pow 2
  have hpart1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hrad : Filter.Tendsto (fun n : ℕ ↦
      ((90 * ((1 : ℝ) / (n : ℝ) ^ 2) + 48 * ((1 : ℝ) / (n : ℝ)) + 6) / (N : ℝ) +
        (20 * ((1 : ℝ) / (n : ℝ) ^ 2) + 10 * ((1 : ℝ) / (n : ℝ)) + 2)) / δ)
      Filter.atTop (nhds ((2 + 6 / (N : ℝ)) / δ)) := by
    have h1 := ((hinv2.const_mul 90).add (hinv.const_mul 48)).add
      (tendsto_const_nhds (x := (6 : ℝ)))
    have h2 := ((hinv2.const_mul 20).add (hinv.const_mul 10)).add
      (tendsto_const_nhds (x := (2 : ℝ)))
    have hlim := ((h1.div_const (N : ℝ)).add h2).div_const δ
    convert hlim using 2; ring
  refine (hpart1.add (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrat : (0 : ℝ) < (k : ℝ) / (N : ℝ) := div_pos hkpos hNpos
  rw [noiselessBoundFactor_def, add_div]
  dsimp only [Function.comp_apply]
  congr 1
  · field_simp
  · rw [← Real.sqrt_sq hrat.le, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp

/-- For every finite `N > 0` and `δ > 0`, the fixed-`N` large-`n` limit strictly exceeds
`1 + √(2 / δ)`. -/
theorem lt_noiselessBoundFactor_fixed_N_limit (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    1 + Real.sqrt (2 / δ) < 1 + Real.sqrt ((2 + 6 / (N : ℝ)) / δ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt : 2 / δ < (2 + 6 / (N : ℝ)) / δ :=
    div_lt_div_of_pos_right (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hNpos]) hδ
  linarith [Real.sqrt_lt_sqrt (by positivity) hlt]

/-- In the iterated limit `N → ∞`, the fixed-`N` large-`n` limit converges to `1 + √(2 / δ)`. -/
theorem tendsto_noiselessBoundFactor_iterated_limit {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun N : ℕ ↦ 1 + Real.sqrt ((2 + 6 / (N : ℝ)) / δ)) Filter.atTop
      (nhds (1 + Real.sqrt (2 / δ))) := by
  have h6 : Filter.Tendsto (fun N : ℕ ↦ (6 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, mul_one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (6 : ℝ)
  have hrad : Filter.Tendsto (fun N : ℕ ↦ (2 + (6 : ℝ) / (N : ℝ)) / δ) Filter.atTop
      (nhds (2 / δ)) := by
    simpa only [Pi.div_def, add_zero] using
      (tendsto_const_nhds.add h6).div tendsto_const_nhds hδ.ne'
  exact tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)

end Papers.arxiv_2405_02462
