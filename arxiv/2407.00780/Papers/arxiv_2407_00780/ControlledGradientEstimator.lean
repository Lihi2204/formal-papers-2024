module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Revati Gunjal, Syed Shadab Nayyer, Sushama
   Wagh, Navdeep Singh, "Unified Control Framework: A Novel Perspective on Constrained
   Optimization, Optimization-based Control, and Parameter Estimation", arXiv:2407.00780,
   https://arxiv.org/abs/2407.00780. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Gradient Estimator (Section 4.1)

Formalization under standard Lean axioms of the parameter-estimation and Controlled Gradient
Estimator (CGE) framework of Section 4.1 of Gunjal, Nayyer, Wagh, and Singh
(`arXiv:2407.00780`, `2024-06-30`), using `Fin q → ℝ`, `EuclideanSpace ℝ (Fin q)`, and
`Matrix (Fin q) (Fin q) ℝ`:

1. **LRE, Classical GE, and PE**: `lreOutput`, `outputEstimate`, `regressorOuter`,
   `IsPersistentlyExciting`, Loewner-order equivalence (`isPersistentlyExciting_iff_loewner`),
   and exponential convergence of the classical PEE under PE (`classicalPEE_energy_step_le`,
   `classicalPEE_dotProduct_nat_mul_le`, `classicalPEE_exp_decay_euclidean`,
   `classicalPEE_exp_decay`, `classicalPEE_tendsto_zero`).
2. **Filtered LRE**: exact filter ODE error identity
   `Y t - Ω t *ᵥ θ = Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ)` (`filteredLRE_error_eq_Ici`,
   `filteredLRE_eq_mulVec_of_eq_zero`, `filteredLRE_eq_mulVec_of_zero_init`).
3. **CGE for `q = 2`, `q = 3`, and general `q = n`**: `cgeScalingMatrix`, explicit `2 × 2` and
   `3 × 3` forms, multi-manifold decomposition (`cgePEE_eq_controlled_basePEE`), update-law
   equivalence (`cgePEE_of_correctedEstimator`), symmetric-part coercivity under `(n - 1)β² < 8`
   (`cgeScalingMatrix_symmPart_quadratic_lower_bound`), and global exponential stability for
   constant positive-definite `Ω` (`cgePEE_lyapunov_exp_decay`, `cgePEE_posDef_exp_decay`).
4. **Verified source discrepancy counterexamples**:
   - Update-law sign discrepancy in `(\ref{GDPE})`, filtered GE, `(\ref{CGE_Estimator_q2})`, and
     `(\ref{CGE_para_3})` (`erratum_gdpe_sign_divergence`,
     `erratum_filteredGE_and_cge_sign_divergence_one`, `erratum_cge_sign_divergence_ge_two`,
     `erratum_cge_sign_divergence_zero_init_two`).
   - `q = 2` manifold non-invariance under `(\ref{CGE_PEE})`
     (`erratum_cge_q2_manifold_not_invariant`, `manifoldPreservingControl_q2_leaves_S_alt_const`).
   - Large-`β` instability for `Ω > 0` (`erratum_cge_q2_large_beta_blowup`,
     `erratum_cge_q2_beta6_unbounded`).

## Main declarations

* LRE & PE: `lreOutput`, `outputEstimate`, `regressorOuter`, `regressorOuter_posSemidef`,
  `classicalPEE_of_correctedGE`, `IsPersistentlyExciting`, `isPersistentlyExciting_iff_loewner`,
  `classicalPEE_energy_step_le`, `classicalPEE_dotProduct_nat_mul_le`,
  `classicalPEE_exp_decay_euclidean`, `classicalPEE_exp_decay`, `classicalPEE_tendsto_zero`.
* Filtered LRE: `filteredLRE_error_eq_Ici`, `filteredLRE_error_eq`,
  `filteredLRE_eq_mulVec_of_eq_zero`, `filteredLRE_eq_mulVec_of_zero_init`,
  `filteredLRE_error_tendsto_zero`.
* CGE scaling & stability: `cgeScalingMatrix`, `cgeScalingMatrix_two_eq`,
  `cgeScalingMatrix_three_eq`, `cgePEE_eq_controlled_basePEE`, `cgePEE_of_correctedEstimator`,
  `cgeScalingMatrix_symmPart_quadratic_lower_bound`, `cgeScalingMatrix_symmPart_loewner`,
  `cgeScalingMatrix_symmPart_posDef`, `cgePEE_lyapunov_exp_decay`, `cgePEE_posDef_exp_decay`.
* Errata witnesses: `erratum_gdpe_sign_divergence`,
  `erratum_filteredGE_and_cge_sign_divergence_one`, `erratum_cge_sign_divergence_ge_two`,
  `erratum_cge_sign_divergence_zero_init_two`, `manifoldPreservingControl_q2_leaves_S_alt_const`,
  `erratum_cge_q2_manifold_not_invariant`, `erratum_cge_q2_witnessMatrix_posDef`,
  `erratum_cge_q2_large_beta_blowup`, `erratum_cge_q2_beta6_unbounded`.

## Source correspondence

- `main.tex`, Section 4.1:
  - `(\ref{LRE})`–`(\ref{PEE})` and Definition 2 (PE): Section 1 declarations.
  - `(\ref{new LRE})` and first-order filter $\mathbb{L}(s) = \frac{1}{s+1}$: Section 2.
  - `(\ref{CGE_Estimator_q2})`–`(\ref{CGE_PEE_q2})`, `(\ref{CGE_para_3})`–`(\ref{cge_pee_3})`,
    and general `n`-parameter CGE: Section 3.

## Formalization Notes

1. **Sign errors in estimator update laws**: `(\ref{GDPE})` (line 699), the unnumbered filtered GE
   (line 744), `(\ref{CGE_Estimator_q2})` (line 795), `(\ref{CGE_para_3})` (line 892), and the
   general `n`-parameter update (line 928) write `-\gamma ... (Y - \Omega \hat{\theta})` instead of
   `+\gamma ... (Y - \Omega \hat{\theta})`, causing exponential divergence even when `q = 1`,
   `\phi = 1` or `\Omega = I_n` (contradicting the componentwise forms at lines 788–789 and
   883–885).
2. **`q = 2` manifold and `S` notation discrepancies**: line 762 writes `\tilde{\theta}_1 -
   \beta \tilde{\theta}_2 = 0` and line 768 writes `\dot{S} = \frac{1}{2}(\tilde{\theta}_1 -
   \beta \tilde{\theta}_2)^2`, whereas line 771 yields `\dot{\tilde{\theta}}_2 = \beta
   \dot{\tilde{\theta}}_1` (leaving `\tilde{\theta}_2 - \beta \tilde{\theta}_1` constant), and
   `(\ref{CGE_PEE})` preserves neither `\tilde{\theta}_1 - \beta \tilde{\theta}_2 = 0` nor
   `\tilde{\theta}_2 - \beta \tilde{\theta}_1 = 0`.
3. **Unstated smallness condition on `\beta`**: the general CGE PEE `\dot{\tilde{\theta}} =
   -\gamma \mathcal{P} \Omega \tilde{\theta}` is unconditionally exponentially stable for every
   constant `\Omega > 0` when `(n - 1)\beta^2 < 8`, whereas for `n = 2` and positive-definite
   `\Omega = [[1, 1], [1, 2]]` it becomes unstable for large `\beta` (e.g. `\beta = 6` or
   `\beta = 10`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2407_00780

private lemma dotProduct_self_nonneg {q : ℕ} (v : Fin q → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma euclidean_norm_sq_eq {q : ℕ} (v : Fin q → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma continuousOn_dotProduct_of {q : ℕ} {f g : ℝ → Fin q → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun r ↦ f r ⬝ᵥ g r) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

private lemma tendsto_const_mul_exp_neg_atTop (c r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (-r * t)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)).const_mul c

/-! ### 1. LRE, Classical GE & PEE, and Persistent Excitation -/

section LREAndPE

/-- Linear Regression Equation (LRE) scalar output `y(t) = φ(t) ⬝ᵥ θ + ε(t)` for regressor
`φ : ℝ → Fin q → ℝ`, constant parameter vector `θ : Fin q → ℝ`, and disturbance `ε : ℝ → ℝ`. -/
def lreOutput {q : ℕ} (φ : ℝ → Fin q → ℝ) (θ : Fin q → ℝ) (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ t ⬝ᵥ θ) + ε t

/-- Definitional equation for `lreOutput`. -/
lemma lreOutput_def {q : ℕ} (φ : ℝ → Fin q → ℝ) (θ : Fin q → ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    lreOutput φ θ ε t = (φ t ⬝ᵥ θ) + ε t := rfl

/-- Evaluation of `lreOutput`. -/
@[simp, grind =]
theorem lreOutput_apply {q : ℕ} (φ : ℝ → Fin q → ℝ) (θ : Fin q → ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    lreOutput φ θ ε t = (φ t ⬝ᵥ θ) + ε t := rfl

/-- Noise-free LRE output reduces to `φ t ⬝ᵥ θ`. -/
theorem lreOutput_zero_noise {q : ℕ} (φ : ℝ → Fin q → ℝ) (θ : Fin q → ℝ) (t : ℝ) :
    lreOutput φ θ 0 t = φ t ⬝ᵥ θ := by simp [lreOutput]

/-- Online output estimate `ŷ(t) = φ(t) ⬝ᵥ θHat(t)`. -/
def outputEstimate {q : ℕ} (φ : ℝ → Fin q → ℝ) (θHat : ℝ → Fin q → ℝ) (t : ℝ) : ℝ :=
  φ t ⬝ᵥ θHat t

/-- Definitional equation for `outputEstimate`. -/
lemma outputEstimate_def {q : ℕ} (φ : ℝ → Fin q → ℝ) (θHat : ℝ → Fin q → ℝ) (t : ℝ) :
    outputEstimate φ θHat t = φ t ⬝ᵥ θHat t := rfl

/-- Evaluation of `outputEstimate`. -/
@[simp, grind =]
theorem outputEstimate_apply {q : ℕ} (φ : ℝ → Fin q → ℝ) (θHat : ℝ → Fin q → ℝ) (t : ℝ) :
    outputEstimate φ θHat t = φ t ⬝ᵥ θHat t := rfl

/-- In the noise-free LRE, the output estimation error `y(t) - ŷ(t)` equals
`φ(t) ⬝ᵥ (θ - θHat(t))`. -/
theorem outputError_eq_dotProduct_paramError {q : ℕ} (φ : ℝ → Fin q → ℝ) (θ : Fin q → ℝ)
    (θHat : ℝ → Fin q → ℝ) (t : ℝ) :
    lreOutput φ θ 0 t - outputEstimate φ θHat t = φ t ⬝ᵥ (θ - θHat t) := by
  simp [lreOutput, outputEstimate, dotProduct_sub]

/-- Rank-one regressor outer product matrix `φ * φᵀ` with entries `φ i * φ j`. -/
def regressorOuter {q : ℕ} (φ : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ φ i * φ j

/-- Definitional equation for `regressorOuter`. -/
lemma regressorOuter_def {q : ℕ} (φ : Fin q → ℝ) :
    regressorOuter φ = Matrix.of fun i j ↦ φ i * φ j := rfl

/-- Entrywise evaluation of `regressorOuter`. -/
@[simp, grind =] theorem regressorOuter_apply {q : ℕ} (φ : Fin q → ℝ) (i j : Fin q) :
    regressorOuter φ i j = φ i * φ j := rfl

/-- `regressorOuter φ` is symmetric. -/
theorem regressorOuter_isSymm {q : ℕ} (φ : Fin q → ℝ) : (regressorOuter φ).IsSymm := by
  ext i j; simp [mul_comm]

/-- `regressorOuter φ` is Hermitian (real symmetric). -/
theorem regressorOuter_isHermitian {q : ℕ} (φ : Fin q → ℝ) : (regressorOuter φ).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using regressorOuter_isSymm φ

/-- Action of `regressorOuter φ` on a vector `v`: `(φ φᵀ) v = (φ ⬝ᵥ v) • φ`. -/
@[simp] theorem regressorOuter_mulVec {q : ℕ} (φ v : Fin q → ℝ) :
    regressorOuter φ *ᵥ v = (φ ⬝ᵥ v) • φ := by
  ext i; simp only [Matrix.mulVec, dotProduct, regressorOuter_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of `regressorOuter φ`: `vᵀ (φ φᵀ) v = (φ ⬝ᵥ v) ^ 2`. -/
theorem dotProduct_regressorOuter_mulVec {q : ℕ} (φ v : Fin q → ℝ) :
    v ⬝ᵥ (regressorOuter φ *ᵥ v) = (φ ⬝ᵥ v) ^ 2 := by
  rw [regressorOuter_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v φ, sq]

/-- `regressorOuter φ` is positive semidefinite for every `φ : Fin q → ℝ`. -/
theorem regressorOuter_posSemidef {q : ℕ} (φ : Fin q → ℝ) : (regressorOuter φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (regressorOuter_isHermitian φ) fun v ↦ ?_
  simp only [star_trivial, dotProduct_regressorOuter_mulVec]; exact sq_nonneg _

/-- Loewner upper bound `regressorOuter φ ≤ B • 1` whenever `φ ⬝ᵥ φ ≤ B`. -/
theorem regressorOuter_loewner_bound {q : ℕ} {φ : Fin q → ℝ} {B : ℝ} (hB : φ ⬝ᵥ φ ≤ B) :
    regressorOuter φ ≤ B • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all B)).sub (regressorOuter_isHermitian φ))
    fun v ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_regressorOuter_mulVec, sub_nonneg]
  have hcs : (φ ⬝ᵥ v) ^ 2 ≤ (φ ⬝ᵥ φ) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) φ v
  exact hcs.trans (mul_le_mul_of_nonneg_right hB (dotProduct_self_nonneg v))

/-- Equivalence between the corrected classical Gradient Estimator `θHat' = +γ φ (y - φᵀ θHat)`
(with noise-free output `y = φᵀ θ`) and the Parametric Error Equation `θErr' = -γ (φ φᵀ) θErr`
for `θErr = θ - θHat`. -/
theorem classicalPEE_of_correctedGE {q : ℕ} {φ θHat : ℝ → Fin q → ℝ} {θ : Fin q → ℝ}
    {γ t : ℝ} (hθHat : HasDerivAt θHat
      (γ • ((lreOutput φ θ 0 t - outputEstimate φ θHat t) • φ t)) t) :
    HasDerivAt (fun s ↦ θ - θHat s) (-γ • (regressorOuter (φ t) *ᵥ (θ - θHat t))) t := by
  refine ((hasDerivAt_const t θ).fun_sub hθHat).congr_deriv ?_
  rw [zero_sub, outputError_eq_dotProduct_paramError, ← regressorOuter_mulVec, neg_smul]

/-- Persistent Excitation (PE) of a regressor `φ : ℝ → Fin q → ℝ` with window length `T > 0` and
excitation level `α > 0`. -/
def IsPersistentlyExciting {q : ℕ} (φ : ℝ → Fin q → ℝ) (T α : ℝ) : Prop :=
  0 < T ∧ 0 < α ∧
    ∀ t : ℝ, 0 ≤ t → ∀ v : Fin q → ℝ, α * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2

/-- Definitional equation for `IsPersistentlyExciting`. -/
lemma isPersistentlyExciting_def {q : ℕ} (φ : ℝ → Fin q → ℝ) (T α : ℝ) :
    IsPersistentlyExciting φ T α ↔ 0 < T ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ v : Fin q → ℝ, α * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 :=
  Iff.rfl

/-- Characterization of `IsPersistentlyExciting`. -/
@[simp, grind =] theorem isPersistentlyExciting_iff {q : ℕ} (φ : ℝ → Fin q → ℝ) (T α : ℝ) :
    IsPersistentlyExciting φ T α ↔ 0 < T ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ v : Fin q → ℝ, α * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 :=
  Iff.rfl

private lemma intervalIntegral_dotProduct_outer_sq {q : ℕ} {φ : ℝ → Fin q → ℝ}
    (hφ : Continuous φ) (t T : ℝ) (v : Fin q → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j ↦ ∫ τ in t..(t + T), φ τ i * φ τ j) *ᵥ v) =
      ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 := by
  have hentry : ∀ i j : Fin q,
      IntervalIntegrable (fun τ ↦ φ τ i * φ τ j) volume t (t + T) := fun i j ↦
    (((continuous_apply i).comp hφ).mul ((continuous_apply j).comp hφ)).intervalIntegrable t (t + T)
  have hint_c : ∀ i : Fin q, Continuous (fun τ ↦ ∑ j : Fin q, v i * (φ τ i * φ τ j) * v j) :=
    fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul (((continuous_apply i).comp hφ).mul
        ((continuous_apply j).comp hφ))).mul continuous_const
  have hsum_in : ∀ i : Fin q,
      ∑ j : Fin q, (∫ τ in t..(t + T), φ τ i * φ τ j) * v j =
        ∫ τ in t..(t + T), ∑ j : Fin q, φ τ i * φ τ j * v j := fun i ↦ by
    have h1 : ∀ j : Fin q, (∫ τ in t..(t + T), φ τ i * φ τ j) * v j =
        ∫ τ in t..(t + T), φ τ i * φ τ j * v j :=
      fun j ↦ (intervalIntegral.integral_mul_const (v j) _).symm
    simp_rw [h1]
    exact (intervalIntegral.integral_finsetSum fun j _ ↦ (hentry i j).mul_const (v j)).symm
  calc v ⬝ᵥ ((Matrix.of fun i j ↦ ∫ τ in t..(t + T), φ τ i * φ τ j) *ᵥ v)
      = ∑ i : Fin q, v i * ∑ j : Fin q, (∫ τ in t..(t + T), φ τ i * φ τ j) * v j := by
          simp [dotProduct, Matrix.mulVec]
    _ = ∑ i : Fin q, ∫ τ in t..(t + T), ∑ j : Fin q, v i * (φ τ i * φ τ j) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsum_in i, ← intervalIntegral.integral_const_mul]
          congr 1; ext τ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∫ τ in t..(t + T), ∑ i : Fin q, ∑ j : Fin q, v i * (φ τ i * φ τ j) * v j :=
          (intervalIntegral.integral_finsetSum fun i _ ↦
            (hint_c i).intervalIntegrable t (t + T)).symm
    _ = ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 := by
          congr 1; ext τ; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between `IsPersistentlyExciting φ T α` and the Loewner matrix inequality
`α • 1 ≤ ∫_t^{t+T} φ(τ) φ(τ)ᵀ dτ` whenever `φ` is continuous. -/
theorem isPersistentlyExciting_iff_loewner {q : ℕ} {φ : ℝ → Fin q → ℝ} (hφ : Continuous φ)
    (T α : ℝ) :
    IsPersistentlyExciting φ T α ↔
      0 < T ∧ 0 < α ∧
        ∀ t : ℝ, 0 ≤ t →
          α • (1 : Matrix (Fin q) (Fin q) ℝ) ≤
            Matrix.of fun i j ↦ ∫ τ in t..(t + T), φ τ i * φ τ j := by
  have hsymm : ∀ t : ℝ, (Matrix.of fun i j ↦ ∫ τ in t..(t + T), φ τ i * φ τ j).IsHermitian :=
    fun t ↦ by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [mul_comm]
  constructor
  · rintro ⟨hT, hα, hPE⟩
    refine ⟨hT, hα, fun t ht ↦ ?_⟩
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hsymm t).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α))) fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    rw [intervalIntegral_dotProduct_outer_sq hφ t T v]; exact hPE t ht v
  · rintro ⟨hT, hα, hL⟩
    refine ⟨hT, hα, fun t ht v ↦ ?_⟩
    have hv := (Matrix.le_iff.mp (hL t ht)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
    rwa [intervalIntegral_dotProduct_outer_sq hφ t T v] at hv

private lemma sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s * g s) ^ 2 ≤ (∫ s in a..b, f s ^ 2) * ∫ s in a..b, g s ^ 2 := by
  have hff_i : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hfg_i : IntervalIntegrable (fun s ↦ f s * g s) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hgg_i : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  set A := ∫ s in a..b, f s ^ 2; set B := ∫ s in a..b, f s * g s; set C := ∫ s in a..b, g s ^ 2
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * B + c ^ 2 * C := fun c ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (f s - c * g s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hcon : (∫ s in a..b, (f s - c * g s) ^ 2) = A - 2 * c * B + c ^ 2 * C := by
      rw [show (fun s ↦ (f s - c * g s) ^ 2) =
          fun s ↦ f s ^ 2 - (2 * c) * (f s * g s) + c ^ 2 * g s ^ 2 by ext s; ring,
        intervalIntegral.integral_add (hff_i.sub (hfg_i.const_mul (2 * c)))
          (hgg_i.const_mul (c ^ 2)),
        intervalIntegral.integral_sub hff_i (hfg_i.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  by_cases hC : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hbad := hquad ((A + 1) / (2 * B))
      rw [hC, mul_zero, add_zero] at hbad
      have heq : A - 2 * ((A + 1) / (2 * B)) * B = -1 := by
        field_simp [mul_ne_zero two_ne_zero hne]; ring
      linarith
    simp [hB0, hC]
  · have hC_pos : 0 < C :=
      lt_of_le_of_ne (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) (Ne.symm hC)
    have hmin := hquad (B / C)
    rw [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C by
      field_simp [hC_pos.ne']; ring, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Euclidean quadratic bound from sup-norm bound: `v ⬝ᵥ v ≤ q * ‖v‖ ^ 2`. -/
theorem dotProduct_self_le_card_mul_norm_sq {q : ℕ} (v : Fin q → ℝ) :
    v ⬝ᵥ v ≤ (q : ℝ) * ‖v‖ ^ 2 := by
  calc v ⬝ᵥ v = ∑ i : Fin q, v i ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _i : Fin q, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = (q : ℝ) * ‖v‖ ^ 2 := by simp

/-- Sup-norm to Euclidean norm bound: `‖v‖ ≤ √(v ⬝ᵥ v)`. -/
theorem norm_le_sqrt_dotProduct_self {q : ℕ} (v : Fin q → ℝ) : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <| Finset.single_le_sum (f := fun j : Fin q ↦ v j ^ 2)
    (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i) |>.trans_eq (by simp [dotProduct, sq])

/-- Energy contraction over one PE horizon `[t, t + T]` for the classical PEE
`θErr' = -γ (φ φᵀ) θErr`. -/
theorem classicalPEE_energy_step_le {q : ℕ} {φ θErr : ℝ → Fin q → ℝ} {γ T α B : ℝ}
    (hγ : 0 < γ) (hφ : Continuous φ) (hφ_bd : ∀ t ≥ 0, φ t ⬝ᵥ φ t ≤ B)
    (hPE : IsPersistentlyExciting φ T α)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (regressorOuter (φ t) *ᵥ θErr t)) t) :
    let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (θErr t ⬝ᵥ θErr t)
    let μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
    (0 < μ ∧ μ ≤ 1 / 2) ∧ AntitoneOn V (Ici 0) ∧ ∀ t ≥ 0, V (t + T) ≤ (1 - μ) * V t := by
  rcases hPE with ⟨hT, hα, hPE_int⟩
  have hB_nonneg : 0 ≤ B := (dotProduct_self_nonneg (φ 0)).trans (hφ_bd 0 le_rfl)
  have hθ_cont : ContinuousOn θErr (Ici 0) :=
    fun s hs ↦ (hODE s hs).continuousAt.continuousWithinAt
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (θErr t ⬝ᵥ θErr t)
  have hcomp : ∀ s ≥ 0, ∀ i : Fin q,
      HasDerivAt (fun r ↦ θErr r i) (-γ * (φ s i * (φ s ⬝ᵥ θErr s))) s := fun s hs i ↦ by
    refine ((hasDerivAt_pi.mp (hODE s hs)) i).congr_deriv ?_
    simp only [Pi.smul_apply, regressorOuter_mulVec, smul_eq_mul, neg_mul]; ring
  have hVd : ∀ s ≥ 0, HasDerivAt V (-γ * (φ s ⬝ᵥ θErr s) ^ 2) s := fun s hs ↦ by
    refine ((HasDerivAt.fun_sum fun i _ ↦ (hcomp s hs i).mul (hcomp s hs i)).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    have hid : ∀ i : Fin q, (-γ * (φ s i * (φ s ⬝ᵥ θErr s))) * θErr s i +
        θErr s i * (-γ * (φ s i * (φ s ⬝ᵥ θErr s))) =
        (-2 * γ * (φ s ⬝ᵥ θErr s)) * (φ s i * θErr s i) := fun i ↦ by ring
    simp_rw [hid, ← Finset.mul_sum]; simp only [dotProduct, sq]; ring
  have hV_ftc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      V a - V b = γ * ∫ s in a..b, (φ s ⬝ᵥ θErr s) ^ 2 := fun {a b} ha hab ↦ by
    have hd_sub : ∀ s ∈ uIcc a b, HasDerivAt V (-γ * (φ s ⬝ᵥ θErr s) ^ 2) s := fun s hs ↦ by
      rw [uIcc_of_le hab] at hs; exact hVd s (ha.trans hs.1)
    have hsub : Icc a b ⊆ Ici 0 := fun _ hr ↦ ha.trans hr.1
    have hcont_g : ContinuousOn (fun s ↦ -γ * (φ s ⬝ᵥ θErr s) ^ 2) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul ((continuousOn_dotProduct_of hφ.continuousOn
        (hθ_cont.mono hsub)).pow 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hcont_g.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc; linarith
  have hV_anti : AntitoneOn V (Ici 0) := fun a ha b _ hab ↦ by
    have hnn : 0 ≤ γ * ∫ s in a..b, (φ s ⬝ᵥ θErr s) ^ 2 :=
      mul_nonneg hγ.le (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
    linarith [hV_ftc ha hab]
  let c : ℝ := γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)
  let μ : ℝ := min c (1 / 2 : ℝ)
  have hden_pos : 0 < 1 + γ ^ 2 * B ^ 2 * T ^ 2 := by positivity
  refine ⟨⟨lt_min (div_pos (mul_pos hγ hα) hden_pos) (by norm_num), min_le_right _ _⟩,
    hV_anti, fun t ht ↦ ?_⟩
  have hsub_tT : Icc t (t + T) ⊆ Ici 0 := fun _ hr ↦ ht.trans hr.1
  have h_sub_bound : ∀ τ ∈ Icc t (t + T),
      (θErr t - θErr τ) ⬝ᵥ (θErr t - θErr τ) ≤
        γ ^ 2 * B * T * ∫ s in t..(t + T), (φ s ⬝ᵥ θErr s) ^ 2 := fun τ hτ ↦ by
    have hcont_dot : ContinuousOn (fun s ↦ φ s ⬝ᵥ θErr s) (Icc t τ) :=
      continuousOn_dotProduct_of hφ.continuousOn (hθ_cont.mono fun _ hr ↦ ht.trans hr.1)
    have hcs_i : ∀ i : Fin q, (θErr t i - θErr τ i) ^ 2 ≤
        (∫ s in t..τ, (γ * φ s i) ^ 2) * ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 := fun i ↦ by
      have hd_i : ∀ s ∈ uIcc t τ,
          HasDerivAt (fun r ↦ θErr r i) (-γ * (φ s i * (φ s ⬝ᵥ θErr s))) s := fun s hs ↦ by
        rw [uIcc_of_le hτ.1] at hs; exact hcomp s (ht.trans hs.1) i
      have hcont_i : ContinuousOn (fun s ↦ -γ * (φ s i * (φ s ⬝ᵥ θErr s))) (uIcc t τ) := by
        rw [uIcc_of_le hτ.1]
        exact continuousOn_const.mul (((continuous_apply i).comp hφ).continuousOn.mul hcont_dot)
      have hi_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_i hcont_i.intervalIntegrable
      have heq_sq : (θErr t i - θErr τ i) ^ 2 =
          (∫ s in t..τ, (γ * φ s i) * (φ s ⬝ᵥ θErr s)) ^ 2 := by
        have hcon : (fun s ↦ -γ * (φ s i * (φ s ⬝ᵥ θErr s))) =
            fun s ↦ -((γ * φ s i) * (φ s ⬝ᵥ θErr s)) := by ext s; ring
        rw [show θErr t i - θErr τ i = -(θErr τ i - θErr t i) by ring, neg_sq, ← hi_ftc,
          hcon, intervalIntegral.integral_neg, neg_sq]
      rw [heq_sq]
      exact sq_intervalIntegral_mul_le hτ.1
        ((continuous_const.mul ((continuous_apply i).comp hφ)).continuousOn) hcont_dot
    have hsum_i : (θErr t - θErr τ) ⬝ᵥ (θErr t - θErr τ) ≤
        (∫ s in t..τ, γ ^ 2 * (φ s ⬝ᵥ φ s)) * ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 := by
      calc (θErr t - θErr τ) ⬝ᵥ (θErr t - θErr τ)
          = ∑ i : Fin q, (θErr t i - θErr τ i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : Fin q, (∫ s in t..τ, (γ * φ s i) ^ 2) * ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hcs_i i
        _ = (∑ i : Fin q, ∫ s in t..τ, (γ * φ s i) ^ 2) * ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 := by
              rw [Finset.sum_mul]
        _ = (∫ s in t..τ, γ ^ 2 * (φ s ⬝ᵥ φ s)) * ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 := by
              congr 1; rw [← intervalIntegral.integral_finsetSum]
              · congr 1; ext s; simp only [dotProduct, sq]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · exact fun i _ ↦ ((continuous_const.mul
                  ((continuous_apply i).comp hφ)).pow 2).intervalIntegrable t τ
    have hI1 : ∫ s in t..τ, γ ^ 2 * (φ s ⬝ᵥ φ s) ≤ γ ^ 2 * B * T := by
      have h1 := intervalIntegral.integral_mono_on hτ.1
        ((continuousOn_const.mul (continuousOn_dotProduct_of hφ.continuousOn
          hφ.continuousOn)).intervalIntegrable_of_Icc (μ := volume) hτ.1)
        intervalIntegrable_const fun s hs ↦
          mul_le_mul_of_nonneg_left (hφ_bd s (ht.trans hs.1)) (sq_nonneg γ)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ∫ s in t..τ, γ ^ 2 * (φ s ⬝ᵥ φ s) ≤ (τ - t) * (γ ^ 2 * B) := h1
        _ ≤ T * (γ ^ 2 * B) := mul_le_mul_of_nonneg_right (by linarith [hτ.2]) (by positivity)
        _ = γ ^ 2 * B * T := by ring
    have hI2 : ∫ s in t..τ, (φ s ⬝ᵥ θErr s) ^ 2 ≤ ∫ s in t..(t + T), (φ s ⬝ᵥ θErr s) ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((continuousOn_dotProduct_of hφ.continuousOn
          (hθ_cont.mono hsub_tT)).pow 2).intervalIntegrable_of_Icc (by linarith [hT.le]))
    exact hsum_i.trans (mul_le_mul hI1 hI2
      (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ sq_nonneg _) (by positivity))
  have hcont_tT : ContinuousOn (fun τ ↦ (φ τ ⬝ᵥ θErr τ) ^ 2) (Icc t (t + T)) :=
    (continuousOn_dotProduct_of hφ.continuousOn (hθ_cont.mono hsub_tT)).pow 2
  have hcont_diff : ContinuousOn (fun τ ↦ (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2) (Icc t (t + T)) :=
    (continuousOn_dotProduct_of hφ.continuousOn
      (continuousOn_const.sub (hθ_cont.mono hsub_tT))).pow 2
  have hcont_constv : ContinuousOn (fun τ ↦ (φ τ ⬝ᵥ θErr t) ^ 2) (Icc t (t + T)) :=
    (continuousOn_dotProduct_of hφ.continuousOn continuousOn_const).pow 2
  set J := ∫ τ in t..(t + T), (φ τ ⬝ᵥ θErr τ) ^ 2
  have hdiff_int : ∫ τ in t..(t + T), (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2 ≤
      γ ^ 2 * B ^ 2 * T ^ 2 * J := by
    have h1 : ∀ τ ∈ Icc t (t + T),
        (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2 ≤ γ ^ 2 * B ^ 2 * T * J := fun τ hτ ↦ by
      have hcs : (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2 ≤
          (φ τ ⬝ᵥ φ τ) * ((θErr t - θErr τ) ⬝ᵥ (θErr t - θErr τ)) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Fin q)) (φ τ) (θErr t - θErr τ)
      calc (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2
          ≤ B * ((θErr t - θErr τ) ⬝ᵥ (θErr t - θErr τ)) := hcs.trans
              (mul_le_mul_of_nonneg_right (hφ_bd τ (ht.trans hτ.1)) (dotProduct_self_nonneg _))
        _ ≤ B * (γ ^ 2 * B * T * J) := mul_le_mul_of_nonneg_left (h_sub_bound τ hτ) hB_nonneg
        _ = γ ^ 2 * B ^ 2 * T * J := by ring
    have hi_diff : IntervalIntegrable (fun τ ↦ (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2) volume t (t + T) :=
      hcont_diff.intervalIntegrable_of_Icc (by linarith [hT.le])
    have h2 := intervalIntegral.integral_mono_on (by linarith [hT.le]) hi_diff
      intervalIntegrable_const h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith [show (t + T - t) * (γ ^ 2 * B ^ 2 * T * J) = γ ^ 2 * B ^ 2 * T ^ 2 * J by ring]
  have hPE_split : α * (θErr t ⬝ᵥ θErr t) ≤ 2 * (1 + γ ^ 2 * B ^ 2 * T ^ 2) * J := by
    have hpt : ∀ τ, (φ τ ⬝ᵥ θErr t) ^ 2 ≤
        2 * (φ τ ⬝ᵥ θErr τ) ^ 2 + 2 * (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2 := fun τ ↦ by
      have hid : φ τ ⬝ᵥ θErr t = φ τ ⬝ᵥ θErr τ + φ τ ⬝ᵥ (θErr t - θErr τ) := by
        rw [← dotProduct_add, add_sub_cancel]
      rw [hid]; nlinarith [sq_nonneg (φ τ ⬝ᵥ θErr τ - φ τ ⬝ᵥ (θErr t - θErr τ))]
    have hi1 : IntervalIntegrable (fun τ ↦ (φ τ ⬝ᵥ θErr τ) ^ 2) volume t (t + T) :=
      hcont_tT.intervalIntegrable_of_Icc (by linarith [hT.le])
    have hi2 : IntervalIntegrable (fun τ ↦ (φ τ ⬝ᵥ (θErr t - θErr τ)) ^ 2) volume t (t + T) :=
      hcont_diff.intervalIntegrable_of_Icc (by linarith [hT.le])
    have hic : IntervalIntegrable (fun τ ↦ (φ τ ⬝ᵥ θErr t) ^ 2) volume t (t + T) :=
      hcont_constv.intervalIntegrable_of_Icc (by linarith [hT.le])
    have hint_mono := intervalIntegral.integral_mono_on (by linarith [hT.le]) hic
      ((hi1.const_mul 2).add (hi2.const_mul 2)) fun τ _ ↦ hpt τ
    rw [intervalIntegral.integral_add (hi1.const_mul 2) (hi2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
    linarith [hPE_int t ht (θErr t), hdiff_int]
  have hdiff_V : V t - V (t + T) = γ * J := hV_ftc ht (by linarith [hT.le])
  rw [show θErr t ⬝ᵥ θErr t = 2 * V t by dsimp [V]; ring] at hPE_split
  have hJ_lower : (α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) * V t ≤ J := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith
  have hc_le : c * V t ≤ V t - V (t + T) := by
    rw [hdiff_V]
    calc c * V t = γ * ((α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) * V t) := by dsimp [c]; ring
      _ ≤ γ * J := mul_le_mul_of_nonneg_left hJ_lower hγ.le
  calc V (t + T) ≤ (1 - c) * V t := by linarith
    _ ≤ (1 - μ) * V t := mul_le_mul_of_nonneg_right (by linarith [min_le_left c (1 / 2 : ℝ)])
        (mul_nonneg (by norm_num) (dotProduct_self_nonneg _))

/-- Geometric decay of `θErr (k * T) ⬝ᵥ θErr (k * T)` across PE intervals
`[k * T, (k + 1) * T]`. -/
theorem classicalPEE_dotProduct_nat_mul_le {q : ℕ} {φ θErr : ℝ → Fin q → ℝ} {γ T α B : ℝ}
    (hγ : 0 < γ) (hφ : Continuous φ) (hφ_bd : ∀ t ≥ 0, φ t ⬝ᵥ φ t ≤ B)
    (hPE : IsPersistentlyExciting φ T α)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (regressorOuter (φ t) *ᵥ θErr t)) t) (k : ℕ) :
    let μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
    θErr ((k : ℝ) * T) ⬝ᵥ θErr ((k : ℝ) * T) ≤ (1 - μ) ^ k * (θErr 0 ⬝ᵥ θErr 0) := by
  have hT := hPE.1
  have hstep := classicalPEE_energy_step_le hγ hφ hφ_bd hPE hODE
  set V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (θErr t ⬝ᵥ θErr t)
  set μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
  have hV_nat : ∀ m : ℕ, V ((m : ℝ) * T) ≤ (1 - μ) ^ m * V 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℝ) * T = (m : ℝ) * T + T by push_cast; ring]
        calc V ((m : ℝ) * T + T) ≤ (1 - μ) * V ((m : ℝ) * T) :=
              hstep.2.2 ((m : ℝ) * T) (mul_nonneg (Nat.cast_nonneg m) hT.le)
          _ ≤ (1 - μ) * ((1 - μ) ^ m * V 0) :=
              mul_le_mul_of_nonneg_left ih (by linarith [hstep.1.2])
          _ = (1 - μ) ^ (m + 1) * V 0 := by rw [pow_succ']; ring
  have hk := hV_nat k; dsimp [V] at hk; linarith

/-- Continuous-time exponential decay in Euclidean norm `‖WithLp.toLp 2 (θErr t)‖` for the
classical PEE under Persistent Excitation. -/
theorem classicalPEE_exp_decay_euclidean {q : ℕ} {φ θErr : ℝ → Fin q → ℝ} {γ T α B : ℝ}
    (hγ : 0 < γ) (hφ : Continuous φ) (hφ_bd : ∀ t ≥ 0, φ t ⬝ᵥ φ t ≤ B)
    (hPE : IsPersistentlyExciting φ T α)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (regressorOuter (φ t) *ᵥ θErr t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
    let rate : ℝ := -Real.log (1 - μ) / T
    0 < rate ∧ ‖WithLp.toLp 2 (θErr t)‖ ≤
      Real.sqrt (1 - μ)⁻¹ * Real.exp (-(rate / 2) * t) * ‖WithLp.toLp 2 (θErr 0)‖ := by
  have hT := hPE.1
  have hstep := classicalPEE_energy_step_le hγ hφ hφ_bd hPE hODE
  set μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
  set rate : ℝ := -Real.log (1 - μ) / T
  have h1μ_pos : 0 < 1 - μ := by linarith [hstep.1.2]
  have hrate_pos : 0 < rate :=
    div_pos (neg_pos.mpr (Real.log_neg h1μ_pos (by linarith [hstep.1.1]))) hT
  refine ⟨hrate_pos, ?_⟩
  let k : ℕ := Nat.floor (t / T)
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hk_gt : t - T < (k : ℝ) * T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hV_le := hstep.2.1 (mul_nonneg (Nat.cast_nonneg k) hT.le) ht hk_le
  have hnat_le := classicalPEE_dotProduct_nat_mul_le hγ hφ hφ_bd hPE hODE k
  have hpow_exp : (1 - μ) ^ k = Real.exp (-rate * ((k : ℝ) * T)) := by
    rw [← Real.exp_log h1μ_pos, ← Real.exp_nat_mul]; congr 1; dsimp [rate]; field_simp [hT.ne']
  have hexp_le : Real.exp (-rate * ((k : ℝ) * T)) ≤ (1 - μ)⁻¹ * Real.exp (-rate * t) := by
    rw [show (1 - μ)⁻¹ = Real.exp (rate * T) by
        rw [← Real.exp_log h1μ_pos, ← Real.exp_neg]; congr 1; dsimp [rate]; field_simp [hT.ne'],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hrate_pos])
  have hdot_le : θErr t ⬝ᵥ θErr t ≤ (1 - μ)⁻¹ * Real.exp (-rate * t) * (θErr 0 ⬝ᵥ θErr 0) :=
    calc θErr t ⬝ᵥ θErr t ≤ θErr ((k : ℝ) * T) ⬝ᵥ θErr ((k : ℝ) * T) := by linarith
      _ ≤ (1 - μ) ^ k * (θErr 0 ⬝ᵥ θErr 0) := hnat_le
      _ = Real.exp (-rate * ((k : ℝ) * T)) * (θErr 0 ⬝ᵥ θErr 0) := by rw [hpow_exp]
      _ ≤ ((1 - μ)⁻¹ * Real.exp (-rate * t)) * (θErr 0 ⬝ᵥ θErr 0) :=
            mul_le_mul_of_nonneg_right hexp_le (dotProduct_self_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [euclidean_norm_sq_eq (θErr t), mul_pow, mul_pow, euclidean_norm_sq_eq (θErr 0),
    Real.sq_sqrt (inv_nonneg.mpr h1μ_pos.le), ← Real.exp_nat_mul,
    show Real.exp ((2 : ℕ) * (-(rate / 2) * t)) = Real.exp (-rate * t) by
      congr 1; dsimp [rate]; ring]
  exact hdot_le

/-- Continuous-time exponential decay in sup norm `‖θErr t‖` for the classical PEE under PE. -/
theorem classicalPEE_exp_decay {q : ℕ} {φ θErr : ℝ → Fin q → ℝ} {γ T α B : ℝ}
    (hγ : 0 < γ) (hφ : Continuous φ) (hφ_bd : ∀ t ≥ 0, φ t ⬝ᵥ φ t ≤ B)
    (hPE : IsPersistentlyExciting φ T α)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (regressorOuter (φ t) *ᵥ θErr t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
    let rate : ℝ := -Real.log (1 - μ) / T
    0 < rate ∧
      ‖θErr t‖ ≤ Real.sqrt ((q : ℝ) * (1 - μ)⁻¹) * Real.exp (-(rate / 2) * t) * ‖θErr 0‖ := by
  have heuc := classicalPEE_exp_decay_euclidean hγ hφ hφ_bd hPE hODE ht
  refine ⟨heuc.1, ?_⟩
  set μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
  set rate : ℝ := -Real.log (1 - μ) / T
  have hn1 : ‖θErr t‖ ≤ ‖WithLp.toLp 2 (θErr t)‖ :=
    (norm_le_sqrt_dotProduct_self (θErr t)).trans_eq
      (by rw [EuclideanSpace.norm_eq]; simp [dotProduct, sq])
  have hn0 : ‖WithLp.toLp 2 (θErr 0)‖ ≤ Real.sqrt q * ‖θErr 0‖ :=
    calc ‖WithLp.toLp 2 (θErr 0)‖ = Real.sqrt (θErr 0 ⬝ᵥ θErr 0) := by
            rw [EuclideanSpace.norm_eq]; simp [dotProduct, sq]
      _ ≤ Real.sqrt ((q : ℝ) * ‖θErr 0‖ ^ 2) :=
            Real.sqrt_le_sqrt (dotProduct_self_le_card_mul_norm_sq (θErr 0))
      _ = Real.sqrt q * ‖θErr 0‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq (norm_nonneg _)]
  calc ‖θErr t‖ ≤ ‖WithLp.toLp 2 (θErr t)‖ := hn1
    _ ≤ Real.sqrt (1 - μ)⁻¹ * Real.exp (-(rate / 2) * t) * ‖WithLp.toLp 2 (θErr 0)‖ := heuc.2
    _ ≤ Real.sqrt (1 - μ)⁻¹ * Real.exp (-(rate / 2) * t) * (Real.sqrt q * ‖θErr 0‖) :=
          mul_le_mul_of_nonneg_left hn0 (by positivity)
    _ = Real.sqrt ((q : ℝ) * (1 - μ)⁻¹) * Real.exp (-(rate / 2) * t) * ‖θErr 0‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q)]; ring

/-- Asymptotic convergence `θErr t → 0` as `t → +∞` for the classical PEE under PE. -/
theorem classicalPEE_tendsto_zero {q : ℕ} {φ θErr : ℝ → Fin q → ℝ} {γ T α B : ℝ}
    (hγ : 0 < γ) (hφ : Continuous φ) (hφ_bd : ∀ t ≥ 0, φ t ⬝ᵥ φ t ≤ B)
    (hPE : IsPersistentlyExciting φ T α)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (regressorOuter (φ t) *ᵥ θErr t)) t) :
    Tendsto θErr atTop (𝓝 0) := by
  set μ : ℝ := min (γ * α / (1 + γ ^ 2 * B ^ 2 * T ^ 2)) (1 / 2 : ℝ)
  set rate : ℝ := -Real.log (1 - μ) / T
  have hrate : 0 < rate := (classicalPEE_exp_decay hγ hφ hφ_bd hPE hODE le_rfl).1
  have hup : Tendsto (fun t : ℝ ↦
      Real.sqrt ((q : ℝ) * (1 - μ)⁻¹) * Real.exp (-(rate / 2) * t) * ‖θErr 0‖) atTop (𝓝 0) :=
    (tendsto_const_mul_exp_neg_atTop (Real.sqrt ((q : ℝ) * (1 - μ)⁻¹) * ‖θErr 0‖)
      (rate / 2) (half_pos hrate)).congr fun t ↦ by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (classicalPEE_exp_decay hγ hφ hφ_bd hPE hODE ht).2)

end LREAndPE

/-! ### 2. Filtered LRE -/

section FilteredLRE

private lemma hasDerivAt_mulVec_const {q : ℕ} {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ}
    (θ : Fin q → ℝ) {t : ℝ}
    (hΩ : ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t) :
    HasDerivAt (fun s ↦ Ω s *ᵥ θ) (Ω' t *ᵥ θ) t := by
  rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hΩ i j).mul_const (θ j)

/-- Exact first-order filter error identity on `[0, ∞)`: if `Y' + Y = (φ ⬝ᵥ θ) • φ` and
`Ω' + Ω = φ φᵀ` entrywise on `[0, ∞)` with constant `θ`, then
`Y t - Ω t *ᵥ θ = exp (-t) • (Y 0 - Ω 0 *ᵥ θ)` for all `t ≥ 0`. -/
theorem filteredLRE_error_eq_Ici {q : ℕ} {φ Y Y' : ℝ → Fin q → ℝ}
    {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ} {θ : Fin q → ℝ}
    (hYd : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hΩd : ∀ t ≥ 0, ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t)
    (hY_eq : ∀ t ≥ 0, Y' t + Y t = (φ t ⬝ᵥ θ) • φ t)
    (hΩ_eq : ∀ t ≥ 0, Ω' t + Ω t = regressorOuter (φ t)) {t : ℝ} (ht : 0 ≤ t) :
    Y t - Ω t *ᵥ θ = Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ) := by
  let E : ℝ → Fin q → ℝ := fun s ↦ Y s - Ω s *ᵥ θ
  let Z : ℝ → Fin q → ℝ := fun s ↦ Real.exp s • E s
  have hE_d : ∀ s ≥ 0, HasDerivAt E (Y' s - Ω' s *ᵥ θ) s := fun s hs ↦
    (hYd s hs).fun_sub (hasDerivAt_mulVec_const θ (hΩd s hs))
  have hZ_cont : ContinuousOn Z (Icc 0 t) := fun s hs ↦
    ((Real.hasDerivAt_exp s).smul (hE_d s hs.1)).continuousAt.continuousWithinAt
  have hZ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Z 0 (Ici s) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    refine ((Real.hasDerivAt_exp s).smul (hE_d s hs0)).hasDerivWithinAt.congr_deriv ?_
    have hE_sum : (Y' s - Ω' s *ᵥ θ) + E s = 0 := by
      calc (Y' s - Ω' s *ᵥ θ) + (Y s - Ω s *ᵥ θ)
          = (Y' s + Y s) - (Ω' s + Ω s) *ᵥ θ := by rw [Matrix.add_mulVec]; abel
        _ = 0 := by rw [hY_eq s hs0, hΩ_eq s hs0, regressorOuter_mulVec, sub_self]
    rw [← smul_add, hE_sum, smul_zero]
  have hZt : Real.exp t • (Y t - Ω t *ᵥ θ) = Y 0 - Ω 0 *ᵥ θ := by
    simpa [Z, E] using constant_of_has_deriv_right_zero hZ_cont hZ_deriv t ⟨ht, le_rfl⟩
  calc Y t - Ω t *ᵥ θ = Real.exp (-t) • (Real.exp t • (Y t - Ω t *ᵥ θ)) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ) := by rw [hZt]

/-- Global `ℝ` version of `filteredLRE_error_eq_Ici` when the filter ODEs hold on all of `ℝ`. -/
theorem filteredLRE_error_eq {q : ℕ} {φ Y Y' : ℝ → Fin q → ℝ}
    {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ} {θ : Fin q → ℝ}
    (hYd : ∀ t, HasDerivAt Y (Y' t) t)
    (hΩd : ∀ t, ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t)
    (hY_eq : ∀ t, Y' t + Y t = (φ t ⬝ᵥ θ) • φ t)
    (hΩ_eq : ∀ t, Ω' t + Ω t = regressorOuter (φ t)) (t : ℝ) :
    Y t - Ω t *ᵥ θ = Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ) := by
  let E : ℝ → Fin q → ℝ := fun s ↦ Y s - Ω s *ᵥ θ
  let Z : ℝ → Fin q → ℝ := fun s ↦ Real.exp s • E s
  have hZ_deriv : ∀ s, HasDerivAt Z 0 s := fun s ↦ by
    refine ((Real.hasDerivAt_exp s).smul
      ((hYd s).fun_sub (hasDerivAt_mulVec_const θ (hΩd s)))).congr_deriv ?_
    have hE_sum : (Y' s - Ω' s *ᵥ θ) + E s = 0 := by
      calc (Y' s - Ω' s *ᵥ θ) + (Y s - Ω s *ᵥ θ)
          = (Y' s + Y s) - (Ω' s + Ω s) *ᵥ θ := by rw [Matrix.add_mulVec]; abel
        _ = 0 := by rw [hY_eq s, hΩ_eq s, regressorOuter_mulVec, sub_self]
    rw [← smul_add, hE_sum, smul_zero]
  have hZt : Real.exp t • (Y t - Ω t *ᵥ θ) = Y 0 - Ω 0 *ᵥ θ := by
    simpa [Z, E] using is_const_of_deriv_eq_zero
      (fun s ↦ (hZ_deriv s).differentiableAt) (fun s ↦ (hZ_deriv s).deriv) t 0
  calc Y t - Ω t *ᵥ θ = Real.exp (-t) • (Real.exp t • (Y t - Ω t *ᵥ θ)) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ) := by rw [hZt]

/-- Exact filtered LRE `Y t = Ω t *ᵥ θ` on `[0, ∞)` whenever `Y 0 = Ω 0 *ᵥ θ`. -/
theorem filteredLRE_eq_mulVec_of_eq_zero {q : ℕ} {φ Y Y' : ℝ → Fin q → ℝ}
    {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ} {θ : Fin q → ℝ}
    (hYd : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hΩd : ∀ t ≥ 0, ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t)
    (hY_eq : ∀ t ≥ 0, Y' t + Y t = (φ t ⬝ᵥ θ) • φ t)
    (hΩ_eq : ∀ t ≥ 0, Ω' t + Ω t = regressorOuter (φ t))
    (hinit : Y 0 = Ω 0 *ᵥ θ) {t : ℝ} (ht : 0 ≤ t) : Y t = Ω t *ᵥ θ := by
  have h := filteredLRE_error_eq_Ici hYd hΩd hY_eq hΩ_eq ht
  rw [hinit, sub_self, smul_zero, sub_eq_zero] at h; exact h

/-- Exact filtered LRE `Y t = Ω t *ᵥ θ` on `[0, ∞)` for zero initial filter states `Y 0 = 0`,
`Ω 0 = 0`. -/
theorem filteredLRE_eq_mulVec_of_zero_init {q : ℕ} {φ Y Y' : ℝ → Fin q → ℝ}
    {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ} {θ : Fin q → ℝ}
    (hYd : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hΩd : ∀ t ≥ 0, ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t)
    (hY_eq : ∀ t ≥ 0, Y' t + Y t = (φ t ⬝ᵥ θ) • φ t)
    (hΩ_eq : ∀ t ≥ 0, Ω' t + Ω t = regressorOuter (φ t))
    (hY0 : Y 0 = 0) (hΩ0 : Ω 0 = 0) {t : ℝ} (ht : 0 ≤ t) : Y t = Ω t *ᵥ θ :=
  filteredLRE_eq_mulVec_of_eq_zero hYd hΩd hY_eq hΩ_eq (by simp [hY0, hΩ0]) ht

/-- For arbitrary initial filter conditions, `Y t - Ω t *ᵥ θ → 0` exponentially as `t → +∞`. -/
theorem filteredLRE_error_tendsto_zero {q : ℕ} {φ Y Y' : ℝ → Fin q → ℝ}
    {Ω Ω' : ℝ → Matrix (Fin q) (Fin q) ℝ} {θ : Fin q → ℝ}
    (hYd : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hΩd : ∀ t ≥ 0, ∀ i j : Fin q, HasDerivAt (fun s ↦ Ω s i j) (Ω' t i j) t)
    (hY_eq : ∀ t ≥ 0, Y' t + Y t = (φ t ⬝ᵥ θ) • φ t)
    (hΩ_eq : ∀ t ≥ 0, Ω' t + Ω t = regressorOuter (φ t)) :
    Tendsto (fun t ↦ Y t - Ω t *ᵥ θ) atTop (𝓝 0) := by
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t) • (Y 0 - Ω 0 *ᵥ θ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const (Y 0 - Ω 0 *ᵥ θ)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (filteredLRE_error_eq_Ici hYd hΩd hY_eq hΩ_eq ht).symm

end FilteredLRE

/-! ### 3. CGE Scaling Matrix `P` and Exponential Stability -/

section CGEScalingAndStability

/-- Controlled Gradient Estimator (CGE) scaling matrix `P` of size `n × n` with manifold slope
parameter `β`: `P 0 0 = 1`, `P i 0 = -β` (`i.val ≠ 0`), `P i i = 2` (`i.val ≠ 0`), and `0`
elsewhere. -/
def cgeScalingMatrix (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1
    else if i.val ≠ 0 ∧ j.val = 0 then -β else if i.val ≠ 0 ∧ i = j then 2 else 0

/-- Definitional equation for `cgeScalingMatrix`. -/
lemma cgeScalingMatrix_def (n : ℕ) (β : ℝ) :
    cgeScalingMatrix n β = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1
      else if i.val ≠ 0 ∧ j.val = 0 then -β else if i.val ≠ 0 ∧ i = j then 2 else 0 := rfl

/-- Entrywise evaluation of `cgeScalingMatrix`. -/
@[simp, grind =] theorem cgeScalingMatrix_apply (n : ℕ) (β : ℝ) (i j : Fin n) :
    cgeScalingMatrix n β i j = if i.val = 0 ∧ j.val = 0 then 1
      else if i.val ≠ 0 ∧ j.val = 0 then -β else if i.val ≠ 0 ∧ i = j then 2 else 0 := rfl

/-- Explicit `2 × 2` matrix form of `cgeScalingMatrix 2 β`. -/
theorem cgeScalingMatrix_two_eq (β : ℝ) :
    cgeScalingMatrix 2 β = Matrix.of ![![1, 0], ![-β, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` matrix form of `cgeScalingMatrix 3 β`. -/
theorem cgeScalingMatrix_three_eq (β : ℝ) :
    cgeScalingMatrix 3 β = Matrix.of ![![1, 0, 0], ![-β, 2, 0], ![-β, 0, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Zeroth coordinate of `cgeScalingMatrix n β *ᵥ x` equals `x 0` for `n ≥ 1`. -/
@[simp] theorem cgeScalingMatrix_mulVec_zero {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ) :
    (cgeScalingMatrix n β *ᵥ x) 0 = x 0 := by
  have hsum : ∀ j : Fin n, cgeScalingMatrix n β 0 j * x j = if j = 0 then x 0 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_congr rfl fun j _ ↦ hsum j]; simp

/-- Nonzero coordinate `i ≠ 0` of `cgeScalingMatrix n β *ᵥ x` equals `2 * x i - β * x 0`. -/
@[simp] theorem cgeScalingMatrix_mulVec_ne_zero {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ)
    {i : Fin n} (hi : i ≠ 0) : (cgeScalingMatrix n β *ᵥ x) i = 2 * x i - β * x 0 := by
  have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hsum : ∀ j : Fin n, cgeScalingMatrix n β i j * x j =
      (if j = 0 then -β * x 0 else 0) + (if j = i then 2 * x i else 0) := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0; simp [hiv, hi.symm]
    · have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      by_cases hji : j = i
      · subst hji; simp [hj0, hiv]
      · simp [hj0, hjv, hji, Ne.symm hji]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun j _ ↦ hsum j, Finset.sum_add_distrib]
  simp [sub_eq_add_neg, add_comm]

/-- Explicit `2`-parameter componentwise expansion of `cgeScalingMatrix 2 β *ᵥ x`. -/
theorem cgeScalingMatrix_two_mulVec (β : ℝ) (x : Fin 2 → ℝ) :
    cgeScalingMatrix 2 β *ᵥ x = ![x 0, 2 * x 1 - β * x 0] := by ext i; fin_cases i <;> simp

/-- Explicit `3`-parameter componentwise expansion of `cgeScalingMatrix 3 β *ᵥ x`. -/
theorem cgeScalingMatrix_three_mulVec (β : ℝ) (x : Fin 3 → ℝ) :
    cgeScalingMatrix 3 β *ᵥ x = ![x 0, 2 * x 1 - β * x 0, 2 * x 2 - β * x 0] := by
  ext i; fin_cases i <;> simp

/-- Multi-manifold control identity: `-γ • (cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr))` equals the
base gradient PEE `-γ • (Ω *ᵥ θErr)` augmented on coordinates `i ≠ 0` by
`-γ (Ω_{i·} θErr - β Ω_{0·} θErr)`. -/
theorem cgePEE_eq_controlled_basePEE {n : ℕ} [NeZero n] (γ β : ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (θErr : Fin n → ℝ) :
    -γ • (cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr)) =
      fun i ↦ -γ * (Ω *ᵥ θErr) i -
        if i = 0 then 0 else γ * ((Ω *ᵥ θErr) i - β * (Ω *ᵥ θErr) 0) := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
  by_cases hi : i = 0
  · subst hi; simp [cgeScalingMatrix_mulVec_zero]
  · simp [cgeScalingMatrix_mulVec_ne_zero β (Ω *ᵥ θErr) hi, hi]; ring

/-- Exact equivalence between the corrected CGE update law
`θHat' t = +γ • (cgeScalingMatrix n β *ᵥ (Y t - Ω t *ᵥ θHat t))` (when `Y t = Ω t *ᵥ θ`) and the
CGE Parametric Error Equation `θErr' t = -γ • (cgeScalingMatrix n β *ᵥ (Ω t *ᵥ θErr t))` for
`θErr t := θ - θHat t`. -/
theorem cgePEE_of_correctedEstimator {n : ℕ} {Y θHat : ℝ → Fin n → ℝ}
    {Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ} {γ β t : ℝ}
    (hLRE : Y t = Ω t *ᵥ θ)
    (hθHat : HasDerivAt θHat (γ • (cgeScalingMatrix n β *ᵥ (Y t - Ω t *ᵥ θHat t))) t) :
    HasDerivAt (fun s ↦ θ - θHat s)
      (-γ • (cgeScalingMatrix n β *ᵥ (Ω t *ᵥ (θ - θHat t)))) t := by
  refine ((hasDerivAt_const t θ).fun_sub hθHat).congr_deriv ?_
  rw [zero_sub, hLRE, ← Matrix.mulVec_sub, neg_smul]

/-- Symmetric-part Schur-complement coercivity lemma: for `n ≥ 1` and `((n : ℝ) - 1) * β ^ 2 < 8`,
`cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ` has quadratic form bounded below by
`c_β * (v ⬝ᵥ v)` with `c_β = (8 - ((n : ℝ) - 1) * β ^ 2) / 6 > 0`. -/
theorem cgeScalingMatrix_symmPart_quadratic_lower_bound {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : ((n : ℝ) - 1) * β ^ 2 < 8) :
    let c_β : ℝ := (8 - ((n : ℝ) - 1) * β ^ 2) / 6
    0 < c_β ∧ ∀ v : Fin n → ℝ,
      c_β * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ) *ᵥ v) := by
  have : NeZero n := ⟨by omega⟩
  set c_β : ℝ := (8 - ((n : ℝ) - 1) * β ^ 2) / 6
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hc_pos : 0 < c_β := by dsimp [c_β]; linarith
  have h4c_pos : 0 < 4 - c_β := by
    have hnn := mul_nonneg hn1_nonneg (sq_nonneg β); dsimp [c_β]; linarith
  have hschur : (2 - c_β) * (4 - c_β) - ((n : ℝ) - 1) * β ^ 2 = c_β ^ 2 := by
    have h8 : ((n : ℝ) - 1) * β ^ 2 = 8 - 6 * c_β := by dsimp [c_β]; ring
    rw [h8]; ring
  refine ⟨hc_pos, fun v ↦ ?_⟩
  let I : Finset (Fin n) := Finset.univ.erase (0 : Fin n)
  have hI_card : (I.card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_fin,
      Nat.cast_sub hn, Nat.cast_one]
  have hsplit_vv : v ⬝ᵥ v = v 0 ^ 2 + ∑ i ∈ I, v i ^ 2 := by
    simp only [dotProduct, sq]
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ v i * v i)
      (Finset.mem_univ (0 : Fin n))]
  have hsplit_Pv : v ⬝ᵥ (cgeScalingMatrix n β *ᵥ v) =
      v 0 ^ 2 + ∑ i ∈ I, (2 * v i ^ 2 - β * v 0 * v i) := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ v i * (cgeScalingMatrix n β *ᵥ v) i) (Finset.mem_univ (0 : Fin n)),
      cgeScalingMatrix_mulVec_zero, sq]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cgeScalingMatrix_mulVec_ne_zero β v (Finset.mem_erase.mp hi).1]; ring
  have hprod_id : (4 - c_β) *
      (v ⬝ᵥ ((cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ) *ᵥ v) - c_β * (v ⬝ᵥ v)) =
      ((2 - c_β) * (4 - c_β) - (I.card : ℝ) * β ^ 2) * v 0 ^ 2 +
        ∑ i ∈ I, ((4 - c_β) * v i - β * v 0) ^ 2 := by
    rw [show v ⬝ᵥ ((cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ) *ᵥ v) =
        2 * (v ⬝ᵥ (cgeScalingMatrix n β *ᵥ v)) by
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, two_mul],
      hsplit_Pv, hsplit_vv]
    have hsum_sq : ∑ i ∈ I, ((4 - c_β) * v i - β * v 0) ^ 2 =
        (4 - c_β) ^ 2 * (∑ i ∈ I, v i ^ 2) - 2 * (4 - c_β) * β * v 0 * (∑ i ∈ I, v i) +
          (I.card : ℝ) * β ^ 2 * v 0 ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ show ((4 - c_β) * v i - β * v 0) ^ 2 =
          (4 - c_β) ^ 2 * v i ^ 2 - (2 * (4 - c_β) * β * v 0) * v i + β ^ 2 * v 0 ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_sq, show ∑ i ∈ I, (2 * v i ^ 2 - β * v 0 * v i) =
      2 * (∑ i ∈ I, v i ^ 2) - β * v 0 * (∑ i ∈ I, v i) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]]; ring
  rw [hI_card, hschur] at hprod_id
  have hnonneg : 0 ≤ (4 - c_β) *
      (v ⬝ᵥ ((cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ) *ᵥ v) - c_β * (v ⬝ᵥ v)) := by
    rw [hprod_id]; exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [nonneg_of_mul_nonneg_right hnonneg h4c_pos]

/-- Loewner-order version of `cgeScalingMatrix_symmPart_quadratic_lower_bound`. -/
theorem cgeScalingMatrix_symmPart_loewner {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : ((n : ℝ) - 1) * β ^ 2 < 8) :
    ((8 - ((n : ℝ) - 1) * β ^ 2) / 6) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ := by
  rw [Matrix.le_iff]
  have hsymm : (cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [add_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hsymm.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun v ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact (cgeScalingMatrix_symmPart_quadratic_lower_bound hn hβ).2 v

/-- Positive definiteness of `cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ` whenever `n ≥ 1`
and `(n - 1) * β^2 < 8`. -/
theorem cgeScalingMatrix_symmPart_posDef {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : ((n : ℝ) - 1) * β ^ 2 < 8) :
    (cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ).PosDef := by
  have hsymm : (cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [add_comm]
  have hquad := cgeScalingMatrix_symmPart_quadratic_lower_bound hn hβ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hvv : 0 < v ⬝ᵥ v := by
    by_contra hle
    exact hv (dotProduct_self_eq_zero.mp (le_antisymm (not_lt.mp hle) (dotProduct_self_nonneg v)))
  exact lt_of_lt_of_le (mul_pos hquad.1 hvv) (hquad.2 v)

private lemma mulVec_norm_sq_ge_of_loewner {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hΩ : α • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Ω) (x : Fin n → ℝ) :
    α * (x ⬝ᵥ (Ω *ᵥ x)) ≤ (Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x) := by
  have hpsd := (Matrix.le_iff.mp hΩ).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  have hcs : (x ⬝ᵥ (Ω *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x)) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x (Ω *ᵥ x)
  by_cases hx : x = 0
  · subst hx; simp
  · have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotProduct_self_nonneg x)
      (fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm))
    have hxOx : 0 ≤ x ⬝ᵥ (Ω *ᵥ x) := (mul_nonneg hα (dotProduct_self_nonneg x)).trans hpsd
    exact le_of_mul_le_mul_left (calc (x ⬝ᵥ x) * (α * (x ⬝ᵥ (Ω *ᵥ x)))
        = (α * (x ⬝ᵥ x)) * (x ⬝ᵥ (Ω *ᵥ x)) := by ring
      _ ≤ (x ⬝ᵥ (Ω *ᵥ x)) * (x ⬝ᵥ (Ω *ᵥ x)) := mul_le_mul_of_nonneg_right hpsd hxOx
      _ = (x ⬝ᵥ (Ω *ᵥ x)) ^ 2 := (sq _).symm
      _ ≤ (x ⬝ᵥ x) * ((Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x)) := hcs) hxx

private lemma mulVec_dotProduct_le_frobenius {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x) ≤ (∑ i : Fin n, ∑ j : Fin n, Ω i j ^ 2) * (x ⬝ᵥ x) := by
  calc (Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x) = ∑ i : Fin n, ((Ω *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, Ω i j ^ 2) * (x ⬝ᵥ x) := Finset.sum_le_sum fun i _ ↦ by
        simpa only [Matrix.mulVec, dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (Ω i) x
    _ = (∑ i : Fin n, ∑ j : Fin n, Ω i j ^ 2) * (x ⬝ᵥ x) := by rw [← Finset.sum_mul]

/-- Global exponential stability of the constant-regressor CGE PEE `θErr' = -γ P Ω θErr`
when `n ≥ 1`, `0 < γ`, `0 < α_Ω`, `α_Ω • 1 ≤ Ω`, and `(n - 1) * β^2 < 8`: the quadratic
Lyapunov function `V t = (1 / 2) * (θErr t ⬝ᵥ (Ω *ᵥ θErr t))` decays at rate
`γ * α_Ω * (8 - (n - 1) * β^2) / 6`, and `‖WithLp.toLp 2 (θErr t)‖` and `θErr t` decay
exponentially to `0`. -/
theorem cgePEE_lyapunov_exp_decay {n : ℕ} (hn : 1 ≤ n)
    {Ω : Matrix (Fin n) (Fin n) ℝ} {θErr : ℝ → Fin n → ℝ} {γ β α_Ω : ℝ}
    (hγ : 0 < γ) (hα : 0 < α_Ω) (hΩ : α_Ω • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Ω)
    (hβ : ((n : ℝ) - 1) * β ^ 2 < 8)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr t))) t) :
    let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (θErr t ⬝ᵥ (Ω *ᵥ θErr t))
    let c_β : ℝ := (8 - ((n : ℝ) - 1) * β ^ 2) / 6
    let rate : ℝ := γ * α_Ω * c_β
    0 < rate ∧ (∀ t ≥ 0, V t ≤ V 0 * Real.exp (-rate * t)) ∧
      (∀ t ≥ 0, θErr t ⬝ᵥ θErr t ≤ (2 / α_Ω) * V 0 * Real.exp (-rate * t)) ∧
      (∀ t ≥ 0, ‖WithLp.toLp 2 (θErr t)‖ ≤ Real.sqrt (Real.sqrt (∑ i, ∑ j, Ω i j ^ 2) / α_Ω) *
        Real.exp (-(rate / 2) * t) * ‖WithLp.toLp 2 (θErr 0)‖) ∧
      Tendsto θErr atTop (𝓝 0) := by
  have hΩ_symm : Ω.IsHermitian := by
    have hdiff := (Matrix.le_iff.mp hΩ).isHermitian
    simpa [sub_add_cancel] using hdiff.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α_Ω))
  have hΩ_trans : Ωᵀ = Ω := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ_symm.eq
  have hcoerc := cgeScalingMatrix_symmPart_quadratic_lower_bound hn hβ
  set c_β : ℝ := (8 - ((n : ℝ) - 1) * β ^ 2) / 6; set rate : ℝ := γ * α_Ω * c_β
  have hrate_pos : 0 < rate := mul_pos (mul_pos hγ hα) hcoerc.1
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (θErr t ⬝ᵥ (Ω *ᵥ θErr t))
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V
      (-γ * ((cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr t)) ⬝ᵥ (Ω *ᵥ θErr t))) (Ici t) t :=
    fun t ht ↦ by
      set w : Fin n → ℝ := cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr t)
      have hd_i : ∀ i : Fin n, HasDerivAt (fun s ↦ θErr s i) (-γ * w i) t := fun i ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, neg_mul] using (hasDerivAt_pi.mp (hODE t ht)) i
      have hd_Ωi : ∀ i : Fin n, HasDerivAt (fun s ↦ (Ω *ᵥ θErr s) i) ((Ω *ᵥ (-γ • w)) i) t :=
        fun i ↦ (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (hd_i j).const_mul (Ω i j)).congr_deriv
          (by simp [Matrix.mulVec, dotProduct, smul_eq_mul, mul_left_comm])
      refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hd_i i).mul (hd_Ωi i)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt.congr_deriv ?_
      have hsym_dot : θErr t ⬝ᵥ (Ω *ᵥ (-γ • w)) = (-γ • w) ⬝ᵥ (Ω *ᵥ θErr t) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Ω (θErr t),
          hΩ_trans, dotProduct_comm]
      have hsum_eq : ∑ i : Fin n, ((-γ * w i) * (Ω *ᵥ θErr t) i +
          θErr t i * (Ω *ᵥ (-γ • w)) i) =
          (-γ • w) ⬝ᵥ (Ω *ᵥ θErr t) + θErr t ⬝ᵥ (Ω *ᵥ (-γ • w)) := by
        rw [Finset.sum_add_distrib]; rfl
      rw [hsum_eq, hsym_dot, ← two_mul, smul_dotProduct, smul_eq_mul]; ring
  have hV_cont : ContinuousOn V (Ici 0) := fun t ht ↦ by
    have hc_i : ∀ i : Fin n, ContinuousAt (fun s ↦ θErr s i) t :=
      fun i ↦ ((hasDerivAt_pi.mp (hODE t ht)) i).continuousAt
    exact (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      (hc_i i).mul (tendsto_finsetSum Finset.univ fun j _ ↦
        continuousAt_const.mul (hc_i j)))).continuousWithinAt
  have hV_le : ∀ s ≥ 0,
      -γ * ((cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr s)) ⬝ᵥ (Ω *ᵥ θErr s)) ≤ -rate * V s := fun s _ ↦ by
    set v : Fin n → ℝ := Ω *ᵥ θErr s
    have hc1 : c_β * (v ⬝ᵥ v) ≤ 2 * ((cgeScalingMatrix n β *ᵥ v) ⬝ᵥ v) := by
      rw [show 2 * ((cgeScalingMatrix n β *ᵥ v) ⬝ᵥ v) =
          v ⬝ᵥ ((cgeScalingMatrix n β + (cgeScalingMatrix n β)ᵀ) *ᵥ v) by
        rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
          dotProduct_comm v (cgeScalingMatrix n β *ᵥ v), two_mul]]
      exact hcoerc.2 v
    calc -γ * ((cgeScalingMatrix n β *ᵥ v) ⬝ᵥ v)
        = -(γ / 2) * (2 * ((cgeScalingMatrix n β *ᵥ v) ⬝ᵥ v)) := by ring
      _ ≤ -(γ / 2) * (c_β * (v ⬝ᵥ v)) := mul_le_mul_of_nonpos_left hc1 (by linarith)
      _ ≤ -(γ / 2) * (c_β * (α_Ω * (θErr s ⬝ᵥ v))) := mul_le_mul_of_nonpos_left
            (mul_le_mul_of_nonneg_left (mulVec_norm_sq_ge_of_loewner hα.le hΩ (θErr s))
              hcoerc.1.le) (by linarith)
      _ = -rate * V s := by dsimp [rate, V, v]; ring
  have hdecay : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-rate * t) := fun t ht ↦ by
    simpa only [sub_zero] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
  have hdot_decay : ∀ t ≥ 0, θErr t ⬝ᵥ θErr t ≤ (2 / α_Ω) * V 0 * Real.exp (-rate * t) :=
    fun t ht ↦ by
      have hpsd := (Matrix.le_iff.mp hΩ).dotProduct_mulVec_nonneg (θErr t)
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
      have h1 : (α_Ω / 2) * (θErr t ⬝ᵥ θErr t) ≤ V 0 * Real.exp (-rate * t) :=
        le_trans (by dsimp [V]; linarith) (hdecay t ht)
      calc θErr t ⬝ᵥ θErr t = (2 / α_Ω) * ((α_Ω / 2) * (θErr t ⬝ᵥ θErr t)) := by
            field_simp [hα.ne']
        _ ≤ (2 / α_Ω) * (V 0 * Real.exp (-rate * t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / α_Ω) * V 0 * Real.exp (-rate * t) := by ring
  set frob : ℝ := Real.sqrt (∑ i : Fin n, ∑ j : Fin n, Ω i j ^ 2)
  have hΩ_bound : ∀ x : Fin n → ℝ, x ⬝ᵥ (Ω *ᵥ x) ≤ frob * (x ⬝ᵥ x) := fun x ↦ by
    have hcs : (x ⬝ᵥ (Ω *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x)) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x (Ω *ᵥ x)
    have hfrob_sq : frob ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Ω i j ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul : (x ⬝ᵥ x) * ((Ω *ᵥ x) ⬝ᵥ (Ω *ᵥ x)) ≤ (x ⬝ᵥ x) * (frob ^ 2 * (x ⬝ᵥ x)) :=
      mul_le_mul_of_nonneg_left
        (by rw [hfrob_sq]; exact mulVec_dotProduct_le_frobenius Ω x) (dotProduct_self_nonneg x)
    have hsq : (x ⬝ᵥ (Ω *ᵥ x)) ^ 2 ≤ (frob * (x ⬝ᵥ x)) ^ 2 := by
      calc (x ⬝ᵥ (Ω *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * (frob ^ 2 * (x ⬝ᵥ x)) := hcs.trans hmul
        _ = (frob * (x ⬝ᵥ x)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (dotProduct_self_nonneg x))
  have heuc_decay : ∀ t ≥ 0, ‖WithLp.toLp 2 (θErr t)‖ ≤
      Real.sqrt (frob / α_Ω) * Real.exp (-(rate / 2) * t) * ‖WithLp.toLp 2 (θErr 0)‖ :=
    fun t ht ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [euclidean_norm_sq_eq (θErr t), mul_pow, mul_pow, euclidean_norm_sq_eq (θErr 0),
        Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hα.le), ← Real.exp_nat_mul,
        show Real.exp ((2 : ℕ) * (-(rate / 2) * t)) = Real.exp (-rate * t) by
          congr 1; dsimp [rate]; ring]
      have hV0 : V 0 ≤ (frob / 2) * (θErr 0 ⬝ᵥ θErr 0) := by
        dsimp [V]; linarith [hΩ_bound (θErr 0)]
      calc θErr t ⬝ᵥ θErr t ≤ (2 / α_Ω) * V 0 * Real.exp (-rate * t) := hdot_decay t ht
        _ ≤ (2 / α_Ω) * ((frob / 2) * (θErr 0 ⬝ᵥ θErr 0)) * Real.exp (-rate * t) := by gcongr
        _ = frob / α_Ω * Real.exp (-rate * t) * (θErr 0 ⬝ᵥ θErr 0) := by field_simp [hα.ne']
  have htend : Tendsto θErr atTop (𝓝 0) := by
    have hup : Tendsto (fun t : ℝ ↦ Real.sqrt (frob / α_Ω) *
        Real.exp (-(rate / 2) * t) * ‖WithLp.toLp 2 (θErr 0)‖) atTop (𝓝 0) :=
      (tendsto_const_mul_exp_neg_atTop (Real.sqrt (frob / α_Ω) * ‖WithLp.toLp 2 (θErr 0)‖)
        (rate / 2) (half_pos hrate_pos)).congr fun t ↦ by ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    exact ((norm_le_sqrt_dotProduct_self (θErr t)).trans_eq
      (by rw [EuclideanSpace.norm_eq]; simp [dotProduct, sq])).trans (heuc_decay t ht)
  exact ⟨hrate_pos, hdecay, hdot_decay, heuc_decay, htend⟩

/-- Exponential stability of the constant-regressor CGE PEE for any positive-definite
`Ω : Matrix (Fin n) (Fin n) ℝ` (`Ω.PosDef`) when `n ≥ 1` and `(n - 1) * β^2 < 8`. -/
theorem cgePEE_posDef_exp_decay {n : ℕ} (hn : 1 ≤ n)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.PosDef) {θErr : ℝ → Fin n → ℝ} {γ β : ℝ}
    (hγ : 0 < γ) (hβ : ((n : ℝ) - 1) * β ^ 2 < 8)
    (hODE : ∀ t ≥ 0, HasDerivAt θErr (-γ • (cgeScalingMatrix n β *ᵥ (Ω *ᵥ θErr t))) t) :
    ∃ rate > 0, ∀ t ≥ 0,
      θErr t ⬝ᵥ (Ω *ᵥ θErr t) ≤ (θErr 0 ⬝ᵥ (Ω *ᵥ θErr 0)) * Real.exp (-rate * t) ∧
        Tendsto θErr atTop (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let α_Ω : ℝ := Finset.univ.inf' Finset.univ_nonempty hΩ.isHermitian.eigenvalues
  have hα_pos : 0 < α_Ω := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hΩ.isHermitian.eigenvalues
    dsimp [α_Ω]; rw [hi]; exact hΩ.eigenvalues_pos i
  have hΩ_loew : α_Ω • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Ω := by
    rw [Matrix.le_iff]
    let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      hΩ.isHermitian.eigenvectorUnitary
    have hspec : Ω = Φ (Matrix.diagonal hΩ.isHermitian.eigenvalues) := by
      rw [Unitary.conjStarAlgAut_apply]
      simpa [RCLike.ofReal_real_eq_id] using hΩ.isHermitian.spectral_theorem
    have heq : Ω - α_Ω • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Φ (Matrix.diagonal fun i ↦ hΩ.isHermitian.eigenvalues i - α_Ω) := by
      have hdiag : Matrix.diagonal (fun i : Fin n ↦ hΩ.isHermitian.eigenvalues i - α_Ω) =
          Matrix.diagonal hΩ.isHermitian.eigenvalues - α_Ω • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, map_sub, map_smul, map_one, ← hspec]
    rw [heq, Unitary.conjStarAlgAut_apply]
    refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hΩ.isHermitian.eigenvectorUnitary))).2 ?_
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
  have hres := cgePEE_lyapunov_exp_decay hn hγ hα_pos hΩ_loew hβ hODE
  exact ⟨_, hres.1, fun t ht ↦ ⟨by linarith [hres.2.1 t ht], hres.2.2.2.2⟩⟩

end CGEScalingAndStability

/-! ### 4. Verified Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma norm_pi_single_one {n : ℕ} (j : Fin n) :
    ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
    (by simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : Fin n → ℝ) j)
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma witness_cge_step (β : ℝ) (x : Fin 2 → ℝ) :
    -(1 : ℝ) • (cgeScalingMatrix 2 β *ᵥ (Matrix.of ![![1, 1], ![1, 2]] *ᵥ x)) =
      ![-(x 0 + x 1), -(2 * (x 0 + 2 * x 1) - β * (x 0 + x 1))] := by
  rw [cgeScalingMatrix_two_mulVec]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Erratum (a.1) — literal negative-sign GDPE update**: for `q = 1`, `γ = 1`, `φ = 1`,
`θ = 0`, `ε = 0`, the diverging trajectory `θHat(t) = exp(t)` satisfies the literal GD update
`θHat' = -γ φ (y - φᵀ θHat)` globally, so `θErr(t) = -exp(t)` diverges exponentially. -/
theorem erratum_gdpe_sign_divergence :
    let φ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let θ : Fin 1 → ℝ := fun _ ↦ 0
    let ε : ℝ → ℝ := fun _ ↦ 0
    let γ : ℝ := 1
    let θHat : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp t
    (∀ t : ℝ, HasDerivAt θHat (-γ • ((lreOutput φ θ ε t - outputEstimate φ θHat t) • φ t)) t) ∧
      (∀ t : ℝ, ‖θ - θHat t‖ = Real.exp t) ∧ Tendsto (fun t : ℝ ↦ ‖θ - θHat t‖) atTop atTop := by
  intro φ θ ε γ θHat
  refine ⟨fun t ↦ ?_, fun t ↦ by simp [θ, θHat, Pi.norm_def],
    by simpa [θ, θHat, Pi.norm_def] using Real.tendsto_exp_atTop⟩
  rw [hasDerivAt_pi]; intro i; fin_cases i
  exact (Real.hasDerivAt_exp t).congr_deriv
    (by simp [φ, θ, ε, γ, θHat, lreOutput, outputEstimate, dotProduct])

/-- **Erratum (a.2) — literal filtered GE and `n = 1` CGE sign discrepancy**: for `n = 1`,
`γ = 1`, `φ = 1`, `θ = 0`, `Y = 0`, `Ω = 1` satisfy the filter ODEs and `Y = Ω *ᵥ θ`, yet
`θHat(t) = exp(t)` solves both `-γ (Y - Ω θHat)` and `-γ P (Y - Ω θHat)` with
`‖θ - θHat(t)‖ → +∞`. -/
theorem erratum_filteredGE_and_cge_sign_divergence_one (β : ℝ) :
    let φ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let θ : Fin 1 → ℝ := fun _ ↦ 0
    let Y : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    let Ω : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let γ : ℝ := 1
    let θHat : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp t
    (∀ t : ℝ, HasDerivAt Y ((φ t ⬝ᵥ θ) • φ t - Y t) t) ∧
      (∀ t : ℝ, ∀ i j : Fin 1,
        HasDerivAt (fun s ↦ Ω s i j) (regressorOuter (φ t) i j - Ω t i j) t) ∧
      (∀ t : ℝ, Y t = Ω t *ᵥ θ) ∧
      (∀ t : ℝ, HasDerivAt θHat (-γ • (Y t - Ω t *ᵥ θHat t)) t) ∧
      (∀ t : ℝ, HasDerivAt θHat (-γ • (cgeScalingMatrix 1 β *ᵥ (Y t - Ω t *ᵥ θHat t))) t) ∧
      Tendsto (fun t : ℝ ↦ ‖θ - θHat t‖) atTop atTop := by
  intro φ θ Y Ω γ θHat
  refine ⟨fun t ↦ ?_, fun t i j ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    by simpa [θ, θHat, Pi.norm_def] using Real.tendsto_exp_atTop⟩
  · refine (hasDerivAt_const t (0 : Fin 1 → ℝ)).congr_deriv ?_
    ext i; fin_cases i; simp [φ, θ, Y, dotProduct]
  · fin_cases i; fin_cases j; exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp [φ, Ω])
  · ext i; fin_cases i; simp [Y, Ω, θ]
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    exact (Real.hasDerivAt_exp t).congr_deriv (by simp [Y, Ω, γ, θHat])
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    exact (Real.hasDerivAt_exp t).congr_deriv (by simp [Y, Ω, γ, θHat, Matrix.mulVec, dotProduct])

/-- **Erratum (a.3) — literal negative-sign CGE update (`n ≥ 2`)**: for any `n ≥ 2` and `β : ℝ`,
taking `γ = 1`, `θ = 0`, `Y = 0`, `Ω = 1` (`PosDef`, `Y = Ω θ`), `θHat(t) = exp(2t) • e₁`
solves `-γ P (Y - Ω θHat)` globally yet `‖θ - θHat(t)‖ → +∞`. -/
theorem erratum_cge_sign_divergence_ge_two {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    let θ : Fin n → ℝ := 0
    let Y : ℝ → Fin n → ℝ := fun _ ↦ 0
    let Ω : ℝ → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ 1
    let γ : ℝ := 1
    let e₁ : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
    let θHat : ℝ → Fin n → ℝ := fun t ↦ Real.exp (2 * t) • e₁
    (∀ t : ℝ, (Ω t).PosDef ∧ Y t = Ω t *ᵥ θ) ∧
      (∀ t : ℝ, HasDerivAt θHat (-γ • (cgeScalingMatrix n β *ᵥ (Y t - Ω t *ᵥ θHat t))) t) ∧
      (∀ t : ℝ, ‖θ - θHat t‖ = Real.exp (2 * t)) ∧
      Tendsto (fun t : ℝ ↦ ‖θ - θHat t‖) atTop atTop := by
  intro θ Y Ω γ e₁ θHat
  have : NeZero n := ⟨by omega⟩
  let idx₁ : Fin n := ⟨1, by omega⟩
  have hidx₁_ne : idx₁ ≠ 0 := by simp [idx₁, Fin.ext_iff]
  have hPe₁ : cgeScalingMatrix n β *ᵥ e₁ = (2 : ℝ) • e₁ := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [e₁]
    · by_cases hi1 : i = idx₁
      · subst hi1; simp [e₁, hidx₁_ne]
      · simp [hi0, e₁]
  have hnorm_t : ∀ t : ℝ, ‖θ - θHat t‖ = Real.exp (2 * t) := fun t ↦ by
    rw [show θ - θHat t = -θHat t by simp [θ], norm_neg]
    simp only [θHat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_pi_single_one idx₁, mul_one]
  refine ⟨fun _ ↦ ⟨Matrix.PosDef.one, by simp [Y, Ω, θ]⟩, fun t ↦ ?_, hnorm_t, ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
    refine (hexp.smul_const e₁).congr_deriv ?_
    simp only [Y, Ω, γ, θHat, Matrix.one_mulVec, zero_sub, Matrix.mulVec_neg,
      Matrix.mulVec_smul, hPe₁, neg_smul, smul_neg, neg_neg, one_smul]
    rw [smul_smul, mul_comm (Real.exp (2 * t)) 2]
  · simp_rw [hnorm_t]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))

/-- **Erratum (a.4) — zero-initial-filter-state CGE sign divergence**: for `n = 2`, starting from
`Y 0 = 0`, `Ω 0 = 0` with `φ(t) = ![0, 1]` and `θ = 0`, `(Y, Ω)` satisfies the exact filter ODEs,
yet `θHat(t) = ![0, exp(2t + 2(exp(-t) - 1))]` solves `-γ P (Y - Ω θHat)` globally and diverges
exponentially (`‖θ - θHat(t)‖ → +∞`). -/
theorem erratum_cge_sign_divergence_zero_init_two (β : ℝ) :
    let φ : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let θ : Fin 2 → ℝ := 0
    let Y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ (1 - Real.exp (-t)) • Matrix.diagonal ![0, 1]
    let γ : ℝ := 1
    let θHat : ℝ → Fin 2 → ℝ := fun t ↦ ![0, Real.exp (2 * t + 2 * (Real.exp (-t) - 1))]
    Y 0 = 0 ∧ Ω 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt Y ((φ t ⬝ᵥ θ) • φ t - Y t) t) ∧
      (∀ t : ℝ, ∀ i j : Fin 2,
        HasDerivAt (fun s ↦ Ω s i j) (regressorOuter (φ t) i j - Ω t i j) t) ∧
      (∀ t : ℝ, HasDerivAt θHat (-γ • (cgeScalingMatrix 2 β *ᵥ (Y t - Ω t *ᵥ θHat t))) t) ∧
      Tendsto (fun t : ℝ ↦ ‖θ - θHat t‖) atTop atTop := by
  intro φ θ Y Ω γ θHat
  refine ⟨rfl, by simp [Ω], fun t ↦ ?_, fun t i j ↦ ?_, fun t ↦ ?_, ?_⟩
  · refine (hasDerivAt_const t (0 : Fin 2 → ℝ)).congr_deriv ?_
    ext i; fin_cases i <;> simp [φ, θ, Y]
  · by_cases hij : i = 1 ∧ j = 1
    · rcases hij with ⟨rfl, rfl⟩
      simpa [φ, Ω] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t).fun_neg.exp
    · have h0 : (fun s ↦ Ω s i j) = fun _ ↦ 0 := by
        ext s; fin_cases i <;> fin_cases j <;> simp_all [Ω]
      rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by fin_cases i <;> fin_cases j <;> simp_all [φ, Ω])
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by simp [Y, Ω, γ, θHat, Matrix.mulVec, dotProduct])
    · have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (Real.exp (-s) - 1)) (-2 * Real.exp (-t)) t := by
        simpa [mul_comm] using
          (((hasDerivAt_id' t).fun_neg.exp.sub_const 1).const_mul (2 : ℝ)).congr_deriv (by ring)
      refine (h1.fun_add h2).exp.congr_deriv ?_
      simp [Y, Ω, γ, θHat, Matrix.mulVec, dotProduct]; ring
  · have hbound : ∀ t ≥ (0 : ℝ), Real.exp (2 * t - 2) ≤ ‖θ - θHat t‖ := fun t _ ↦ by
      have h1 : |(θ - θHat t) 1| ≤ ‖θ - θHat t‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ - θHat t) 1
      have heq : |(θ - θHat t) 1| = Real.exp (2 * t + 2 * (Real.exp (-t) - 1)) := by
        simp [θ, θHat, abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-t)] :
        2 * t - 2 ≤ 2 * t + 2 * (Real.exp (-t) - 1))]
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hbound)
      (Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (by norm_num)).atTop_add
        tendsto_const_nhds))

/-- **Contrast for Erratum (b.1)**: for `q = 2`, the control law
`u(t) = γ (Ω *ᵥ θErr)_1 - β γ (Ω *ᵥ θErr)_0` in `θErr₁' = -γ (Ω *ᵥ θErr)_0`,
`θErr₂' = -γ (Ω *ᵥ θErr)_1 + u` leaves `S(t) = θErr₂(t) - β θErr₁(t)` constant (`S'(t) = 0`),
not `θErr₁ - β θErr₂`. -/
theorem manifoldPreservingControl_q2_leaves_S_alt_const {Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {θErr : ℝ → Fin 2 → ℝ} {γ β t : ℝ}
    (h1 : HasDerivAt (fun s ↦ θErr s 0) (-γ * (Ω t *ᵥ θErr t) 0) t)
    (h2 : HasDerivAt (fun s ↦ θErr s 1)
      (-γ * (Ω t *ᵥ θErr t) 1 + (γ * (Ω t *ᵥ θErr t) 1 - β * γ * (Ω t *ᵥ θErr t) 0)) t) :
    HasDerivAt (fun s ↦ θErr s 1 - β * θErr s 0) 0 t := by
  refine (h2.fun_sub (h1.const_mul β)).congr_deriv ?_; ring

/-- **Erratum (b.1) — `q = 2` CGE manifold non-invariance**: under the `q = 2` CGE PEE
`θErr' = -γ P Ω θErr` with `β = 1`, `γ = 1`, `Ω = diag(1, 2)` (`Ω.PosDef`), and `θErr₀ = ![1, 1]`
(lying on both `θErr₁ - β θErr₂ = 0` and `θErr₂ - β θErr₁ = 0`):
1. Every solution `θErr` starting at `θErr₀` satisfies `(θErr₁ - β θErr₂)'(0) = 2 ≠ 0` and
   `(θErr₂ - β θErr₁)'(0) = -2 ≠ 0`, so neither manifold is invariant.
2. The explicit global solution `θErr t = ![exp(-t), (1/3) exp(-t) + (2/3) exp(-4t)]` satisfies
   the CGE PEE everywhere with `θErr 0 = θErr₀`, `θErr 1 0 - β * θErr 1 1 > 0`, and
   `θErr 1 1 - β * θErr 1 0 < 0`. -/
theorem erratum_cge_q2_manifold_not_invariant :
    let β : ℝ := 1
    let γ : ℝ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let θErr₀ : Fin 2 → ℝ := ![1, 1]
    Ω.PosDef ∧ (θErr₀ 0 - β * θErr₀ 1 = 0 ∧ θErr₀ 1 - β * θErr₀ 0 = 0) ∧
      (∀ θErr : ℝ → Fin 2 → ℝ, θErr 0 = θErr₀ →
        (∀ t : ℝ, HasDerivAt θErr (-γ • (cgeScalingMatrix 2 β *ᵥ (Ω *ᵥ θErr t))) t) →
        HasDerivAt (fun t ↦ θErr t 0 - β * θErr t 1) 2 0 ∧
        HasDerivAt (fun t ↦ θErr t 1 - β * θErr t 0) (-2) 0 ∧
        ¬ (∀ t ≥ (0 : ℝ), θErr t 0 - β * θErr t 1 = 0) ∧
        ¬ (∀ t ≥ (0 : ℝ), θErr t 1 - β * θErr t 0 = 0)) ∧
      (∃ θErr : ℝ → Fin 2 → ℝ, θErr 0 = θErr₀ ∧
        (∀ t : ℝ, HasDerivAt θErr (-γ • (cgeScalingMatrix 2 β *ᵥ (Ω *ᵥ θErr t))) t) ∧
        0 < θErr 1 0 - β * θErr 1 1 ∧ θErr 1 1 - β * θErr 1 0 < 0) := by
  intro β γ Ω θErr₀
  have hΩ_pos : Ω.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  refine ⟨hΩ_pos, ⟨by norm_num [θErr₀, β], by norm_num [θErr₀, β]⟩, ?_, ?_⟩
  · intro θErr h0 hODE
    have hd := hasDerivAt_pi.mp (hODE 0)
    have hd0 : HasDerivAt (fun t ↦ θErr t 0) (-1) 0 :=
      (hd 0).congr_deriv (by simp [Ω, γ, β, h0, θErr₀, Matrix.mulVec, dotProduct])
    have hd1 : HasDerivAt (fun t ↦ θErr t 1) (-3) 0 :=
      (hd 1).congr_deriv (by simp [Ω, γ, β, h0, θErr₀, Matrix.mulVec, dotProduct]; norm_num)
    have hdiff1 : HasDerivAt (fun t ↦ θErr t 0 - β * θErr t 1) 2 0 :=
      (hd0.fun_sub (hd1.const_mul β)).congr_deriv (by norm_num [β])
    have hdiff2 : HasDerivAt (fun t ↦ θErr t 1 - β * θErr t 0) (-2) 0 :=
      (hd1.fun_sub (hd0.const_mul β)).congr_deriv (by norm_num [β])
    refine ⟨hdiff1, hdiff2, fun hzero ↦ ?_, fun hzero ↦ ?_⟩
    · have hz := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) 0).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht ↦ hzero t ht) (hzero 0 le_rfl)
      have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hdiff1.hasDerivWithinAt hz
      norm_num at huniq
    · have hz := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) 0).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht ↦ hzero t ht) (hzero 0 le_rfl)
      have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hdiff2.hasDerivWithinAt hz
      norm_num at huniq
  · let θErr : ℝ → Fin 2 → ℝ :=
      fun t ↦ ![Real.exp (-t), (1 / 3 : ℝ) * Real.exp (-t) + (2 / 3 : ℝ) * Real.exp (-4 * t)]
    have hexp : Real.exp (-4 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    refine ⟨θErr, by ext i; fin_cases i <;> norm_num [θErr, θErr₀], fun t ↦ ?_,
      by dsimp [θErr, β]; linarith, by dsimp [θErr, β]; linarith⟩
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (hasDerivAt_id' t).fun_neg.exp.congr_deriv
        (by simp [θErr, Ω, γ, β, Matrix.mulVec, dotProduct])
    · refine (((hasDerivAt_id' t).fun_neg.exp.const_mul (1 / 3 : ℝ)).fun_add
        (((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp.const_mul (2 / 3 : ℝ))).congr_deriv ?_
      simp [θErr, Ω, γ, β, Matrix.mulVec, dotProduct]; ring

/-- Positive definiteness (and explicit Loewner lower bound `(1/3) • 1 ≤ Ω`) of the witness matrix
`Ω = !![1, 1; 1, 2]`. -/
theorem erratum_cge_q2_witnessMatrix_posDef :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    Ω.PosDef ∧ (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Ω := by
  intro Ω
  have hsymm : Ω.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_, ?_⟩
  · have hquad : v ⬝ᵥ (Ω *ᵥ v) = (v 0 + v 1) ^ 2 + v 1 ^ 2 := by
      simp [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [star_trivial]; rw [hquad]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv1, add_zero, zero_pow two_ne_zero, add_zero]; exact sq_pos_of_ne_zero hv0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv1)
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hsymm.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun v ↦ ?_
    have hquad : v ⬝ᵥ ((Ω - (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
        (2 / 3 : ℝ) * (v 0 + (3 / 2 : ℝ) * v 1) ^ 2 + (1 / 6 : ℝ) * v 1 ^ 2 := by
      simp [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [star_trivial]; rw [hquad]; positivity

/-- **Erratum (b.2) — large-`β` instability of CGE PEE at `β = 10`**: for `n = 2`, `γ = 1`,
`β = 10`, and the symmetric positive-definite matrix `Ω = !![1, 1; 1, 2]`, the CGE PEE has an
explicit nonzero real-eigenvalue trajectory growing monotonically at rate `(5 + √17) / 2 > 0`. -/
theorem erratum_cge_q2_large_beta_blowup :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let γ : ℝ := 1
    let β : ℝ := 10
    let r : ℝ := (5 + Real.sqrt 17) / 2
    let θErr : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (r * t) • ![1, -(r + 1)]
    Ω.PosDef ∧ 0 < r ∧ θErr 0 ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt θErr (-γ • (cgeScalingMatrix 2 β *ᵥ (Ω *ᵥ θErr t))) t) ∧
      (∀ t : ℝ, ‖θErr t‖ = Real.exp (r * t) * (r + 1)) ∧
      Tendsto (fun t : ℝ ↦ ‖θErr t‖) atTop atTop := by
  intro Ω γ β r θErr
  have hr_pos : 0 < r := by
    have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num); dsimp [r]; linarith
  have hr_poly : r ^ 2 - 5 * r + 2 = 0 := by
    have h2r : 2 * r - 5 = Real.sqrt 17 := by dsimp [r]; ring
    have hs2 : (2 * r - 5) ^ 2 = 17 := by rw [h2r, Real.sq_sqrt (by norm_num)]
    linarith
  have hθ0 : θErr 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) h; simp [θErr] at h0
  have hvec : ‖(![1, -(r + 1)] : Fin 2 → ℝ)‖ = r + 1 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by linarith), Fin.forall_fin_two]
      exact ⟨by simp; linarith, by rw [Real.norm_eq_abs,
        show (![1, -(r + 1)] : Fin 2 → ℝ) 1 = -(r + 1) from rfl,
        abs_of_neg (by linarith)]; linarith⟩
    · have h := norm_le_pi_norm (![1, -(r + 1)] : Fin 2 → ℝ) 1
      rw [show (![1, -(r + 1)] : Fin 2 → ℝ) 1 = -(r + 1) from rfl, Real.norm_eq_abs,
        abs_of_neg (by linarith)] at h; linarith
  have hnorm_t : ∀ t : ℝ, ‖θErr t‖ = Real.exp (r * t) * (r + 1) := fun t ↦ by
    dsimp [θErr]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hvec]
  refine ⟨erratum_cge_q2_witnessMatrix_posDef.1, hr_pos, hθ0, fun t ↦ ?_, hnorm_t, ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul r).exp
    refine (hexp.smul_const ![1, -(r + 1)]).congr_deriv ?_
    dsimp [θErr, Ω, γ, β]; rw [witness_cge_step 10 (Real.exp (r * t) • ![1, -(r + 1)])]
    apply funext; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -Real.exp (r * t) * hr_poly
  · simp_rw [hnorm_t]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr_pos)).atTop_mul_const
      (by linarith)

/-- **Erratum (b.3) — oscillatory instability of CGE PEE at `β = 6`**: for `n = 2`, `γ = 1`,
`β = 6`, and `Ω = !![1, 1; 1, 2]` (`Ω.PosDef`), the CGE PEE has an explicit nonzero trajectory
growing in amplitude like `exp(t / 2)` (`∀ M, ∃ t ≥ 0, M ≤ ‖θErr t‖` and
`¬ Tendsto θErr atTop (𝓝 0)`). -/
theorem erratum_cge_q2_beta6_unbounded :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let γ : ℝ := 1
    let β : ℝ := 6
    let ω : ℝ := Real.sqrt 7 / 2
    let θErr : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (t / 2) •
      ![Real.cos (ω * t), -(3 / 2 : ℝ) * Real.cos (ω * t) + ω * Real.sin (ω * t)]
    Ω.PosDef ∧ θErr 0 ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt θErr (-γ • (cgeScalingMatrix 2 β *ᵥ (Ω *ᵥ θErr t))) t) ∧
      (∀ M : ℝ, ∃ t ≥ (0 : ℝ), M ≤ ‖θErr t‖) ∧
      ¬ Tendsto θErr atTop (𝓝 0) := by
  intro Ω γ β ω θErr
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  have hω_sq : ω ^ 2 = 7 / 4 := by dsimp [ω]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hθ0 : θErr 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) h; simp [θErr] at h0
  have hODE : ∀ t : ℝ, HasDerivAt θErr (-γ • (cgeScalingMatrix 2 β *ᵥ (Ω *ᵥ θErr t))) t :=
    fun t ↦ by
      have hhalf : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2))
          ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' t).div_const (2 : ℝ)).exp
      have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id' t).const_mul ω
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
        simpa [mul_comm, neg_mul] using hωt.cos
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
        simpa [mul_comm] using hωt.sin
      have hcomb : HasDerivAt
          (fun s : ℝ ↦
            ![Real.cos (ω * s), -(3 / 2 : ℝ) * Real.cos (ω * s) + ω * Real.sin (ω * s)])
          ![-ω * Real.sin (ω * t),
            -(3 / 2 : ℝ) * (-ω * Real.sin (ω * t)) + ω * (ω * Real.cos (ω * t))] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hcos
        · exact (hcos.const_mul _).fun_add (hsin.const_mul ω)
      refine (hhalf.fun_smul hcomb).congr_deriv ?_
      dsimp [θErr, Ω, γ, β]; rw [witness_cge_step 6]
      have hω2 : ω * ω = 7 / 4 := by nlinarith [hω_sq]
      apply funext; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; linear_combination (Real.exp (t / 2) * Real.cos (ω * t)) * hω2
  have hsample : ∀ A : ℝ, ∃ t ≥ A, Real.exp (t / 2) ≤ ‖θErr t‖ := fun A ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max A 0 * ω / (4 * Real.pi))
    let t : ℝ := 4 * (n : ℝ) * Real.pi / ω; have h4pi : 0 < 4 * Real.pi := by positivity
    have hle : max A 0 ≤ t := by
      rw [le_div_iff₀ hω_pos]
      calc max A 0 * ω = (max A 0 * ω / (4 * Real.pi)) * (4 * Real.pi) := by
            field_simp [h4pi.ne']
        _ ≤ (n : ℝ) * (4 * Real.pi) := mul_le_mul_of_nonneg_right hn.le h4pi.le
        _ = 4 * (n : ℝ) * Real.pi := by ring
    have hcos1 : Real.cos (ω * t) = 1 := by
      rw [show ω * t = ↑(2 * n) * (2 * Real.pi) by
          dsimp [t]; field_simp [hω_pos.ne']; push_cast; ring, Real.cos_nat_mul_two_pi]
    have h0 : |(θErr t) 0| ≤ ‖θErr t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (θErr t) 0
    rw [show (θErr t) 0 = Real.exp (t / 2) by simp [θErr, hcos1],
      abs_of_pos (Real.exp_pos _)] at h0
    exact ⟨t, (le_max_left A 0).trans hle, h0⟩
  refine ⟨erratum_cge_q2_witnessMatrix_posDef.1, hθ0, hODE, fun M ↦ ?_, fun htend ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Real.tendsto_exp_atTop.eventually_ge_atTop M |>.exists_forall_of_atTop
    obtain ⟨t, _, hnorm⟩ := hsample (2 * max k 0)
    exact ⟨t, by linarith [le_max_right k 0],
      (hk (t / 2) (by linarith [le_max_left k 0])).trans hnorm⟩
  · have hnorm := htend.norm; rw [norm_zero, Metric.tendsto_atTop] at hnorm
    obtain ⟨T₀, hT₀⟩ := hnorm (1 / 2 : ℝ) (by norm_num)
    obtain ⟨s, hs, hns⟩ := hsample (max T₀ 0)
    have h1 : 1 ≤ ‖θErr s‖ := (Real.one_le_exp (by linarith [le_max_right T₀ 0])).trans hns
    have hdist := hT₀ s ((le_max_left T₀ 0).trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist; linarith

end ErrataCounterexamples

end Papers.arxiv_2407_00780
