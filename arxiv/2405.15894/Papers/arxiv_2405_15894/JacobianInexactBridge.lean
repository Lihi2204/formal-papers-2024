module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15894.InexactSGD
public import Papers.arxiv_2405_15894.ParametricOpt
public import Papers.arxiv_2405_15894.SgdRecursion
public import Papers.arxiv_2405_15894.TechnicalLemmas

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Inexact SGD Bridges for Parametric SGD Iterates and Parameter Jacobians

Bridges connecting the parametric SGD sequence `sgdIter` and its parameter Jacobian sequence
`sgdIterJacobian` to the general inexact SGD convergence framework (`inexactSgdIter`,
`inexactSgdRmsError`, `IsInexactSgdNoise`), including sample measurability, adaptedness,
square-integrability, the perturbation term `derSgdError`, the Euclidean-Frobenius perturbation
bound `(eq:boundErrorDerivatives)`, and one-step root-mean-square error recursions from Franck
Iutzeler, Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent in
parametric optimization* (`arXiv:2405.15894`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_15894.sgdIter_eq_inexactSgdIter`,
  `Papers.arxiv_2405_15894.adapted_sgdIter`,
  `Papers.arxiv_2405_15894.memLp_two_sgdIter`,
  `Papers.arxiv_2405_15894.sgdIter_rmsError_succ_sq_le`: exact-SGD identification, adaptedness,
  `L^2` integrability, and one-step RMS recursion for the state iterates `sgdIter`.
* `Papers.arxiv_2405_15894.sgdIter_limsup_le`,
  `Papers.arxiv_2405_15894.sgdIter_sublinear_sq_le`,
  `Papers.arxiv_2405_15894.sgdIter_interpolation_sq_le`: general `limsup`, harmonic sublinear,
  and linear interpolation bounds for the state iterates `sgdIter`.
* `Papers.arxiv_2405_15894.adapted_sgdIterJacobian`,
  `Papers.arxiv_2405_15894.derSgdError`,
  `Papers.arxiv_2405_15894.sgdIterJacobian_eq_inexactSgdIter`,
  `Papers.arxiv_2405_15894.adapted_derSgdError`: Jacobian adaptedness, perturbation sequence,
  and exact inexact-SGD representation of `sgdIterJacobian`.
* `Papers.arxiv_2405_15894.norm_derSgdError_succ_le_of_bound`,
  `Papers.arxiv_2405_15894.norm_derSgdError_succ_le`,
  `Papers.arxiv_2405_15894.memLp_two_derSgdError_succ`,
  `Papers.arxiv_2405_15894.integral_norm_derSgdError_succ_sq_le_of_bound`,
  `Papers.arxiv_2405_15894.sgdIterJacobian_rmsError_succ_sq_le`: perturbation error estimates,
  `L^2` integrability, and one-step RMS recursion for `sgdIterJacobian`.

## Source correspondence

* `Parts/setup.tex`:
  * Section 2, Eq. (3): `derSgdError`, `sgdIterJacobian_eq_inexactSgdIter`.
* `Parts/cv_sgd.tex`:
  * Section 3.2, Eq. (16) and proof of Theorem 2.2:
    `norm_derSgdError_succ_le`, `integral_norm_derSgdError_succ_sq_le_of_bound`,
    `sgdIterJacobian_rmsError_succ_sq_le`, `sgdIter_limsup_le`, `sgdIter_sublinear_sq_le`,
    `sgdIter_interpolation_sq_le`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-! ### 1. State Iterate Inexact-SGD Bridge and Convergence Estimates -/

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] : Nonempty α := by
  by_contra h
  have hemp : (Set.univ : Set α) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a _ ↦ h ⟨a⟩
  have h1 : Q Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

section StateBridge

variable {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
  {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}

omit [MeasurableSpace Ξ] [MeasurableSpace Ω] in
/-- The parametric state SGD sequence `sgdIter` coincides identically with `inexactSgdIter` on
`(x, s) ↦ f x θ s` with zero error perturbation. -/
theorem sgdIter_eq_inexactSgdIter (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sgdIter f x₀ η ξ k θ ω =
      inexactSgdIter (fun x s ↦ f x θ s) (fun _ ↦ x₀ θ) η ξ (fun _ _ ↦ 0) k ω := by
  induction k with
  | zero => rw [sgdIter_zero, inexactSgdIter_zero]
  | succ k ih =>
    rw [sgdIter_succ, inexactSgdIter_succ_apply, ih, add_zero, paramGrad_def]

omit [MeasurableSpace Ξ] [MeasurableSpace Ω] in
private lemma sgdIter_fun_eq_inexactSgdIter (θ : EuclideanSpace ℝ (Fin m)) :
    (fun k ω ↦ sgdIter f x₀ η ξ k θ ω) =
      inexactSgdIter (fun x s ↦ f x θ s) (fun _ ↦ x₀ θ) η ξ (fun _ _ ↦ 0) :=
  funext fun k ↦ funext fun ω ↦ sgdIter_eq_inexactSgdIter k θ ω

variable [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μΩ] in
/-- For every `θ ∈ Θ`, `k ↦ sgdIter f x₀ η ξ k θ` is adapted to `sampleFiltration`. -/
theorem adapted_sgdIter (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MeasureTheory.Adapted (sampleFiltration ξ hNoise.measurable_sample)
      (fun k ω ↦ sgdIter f x₀ η ξ k θ ω) := by
  rw [sgdIter_fun_eq_inexactSgdIter (f := f) (x₀ := x₀) (η := η) (ξ := ξ) θ]
  exact adapted_inexactSgdIter η (isInexactSgdObjective_opt hObj hNoise hθ)
    (IsInexactSgdNoise.zero_error hNoise.iIndepFun hNoise.hasLaw) measurable_const

/-- For every `θ ∈ Θ` and `k : ℕ`, `ω ↦ sgdIter f x₀ η ξ k θ ω` belongs to `L^2(μΩ)`. -/
theorem memLp_two_sgdIter (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (k : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ sgdIter f x₀ η ξ k θ ω) 2 μΩ := by
  rw [show (fun ω ↦ sgdIter f x₀ η ξ k θ ω) =
      inexactSgdIter (fun x s ↦ f x θ s) (fun _ ↦ x₀ θ) η ξ (fun _ _ ↦ 0) k from
    funext fun ω ↦ sgdIter_eq_inexactSgdIter k θ ω]
  exact memLp_two_inexactSgdIter η (isInexactSgdObjective_opt hObj hNoise hθ)
    (IsInexactSgdNoise.zero_error (hξ := hNoise.measurable_sample) hNoise.iIndepFun hNoise.hasLaw)
    measurable_const (MeasureTheory.memLp_const (x₀ θ)) k

/-- One-step root-mean-square error recursion for `sgdIter` around `optSol f P θ` whenever
`0 ≤ η k` and `4 * L ^ 2 * η k ≤ μ`. -/
theorem sgdIter_rmsError_succ_sq_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {k : ℕ} (hη : 0 ≤ η k) (hη_step : 4 * L ^ 2 * η k ≤ μ) :
    inexactSgdRmsError μΩ (fun k ω ↦ sgdIter f x₀ η ξ k θ ω) (optSol f P θ) (k + 1) ^ 2 ≤
      (1 - μ * η k) *
          inexactSgdRmsError μΩ (fun k ω ↦ sgdIter f x₀ η ξ k θ ω) (optSol f P θ) k ^ 2 +
        4 * η k ^ 2 * σ ^ 2 := by
  rw [sgdIter_fun_eq_inexactSgdIter (f := f) (x₀ := x₀) (η := η) (ξ := ξ) θ]
  have hrec := inexactSgdRmsError_succ_sq_le_const_init (x₀ θ)
    (isInexactSgdObjective_opt hObj hNoise hθ)
    (IsInexactSgdNoise.zero_error (hξ := hNoise.measurable_sample) hNoise.iIndepFun hNoise.hasLaw)
    hη hη_step
  linarith

/-- Uniform boundedness and asymptotic `limsup` bound `limsup_k D_k^x ≤ 2 σ √(ηLim / μ)` for the
state RMS error of `sgdIter` under non-increasing non-summable step sizes with
`η 0 ≤ μ / (4 * L ^ 2)`. -/
theorem sgdIter_limsup_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηLim : ℝ} (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hη_ns : ¬ Summable η)
    (hη₀ : η 0 ≤ μ / (4 * L ^ 2)) (hη_lim : Tendsto η atTop (𝓝 ηLim)) :
    let Dx := fun k ↦ inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k
    (∃ Mx ≥ 0, ∀ k, Dx k ≤ Mx) ∧
      Filter.limsup Dx atTop ≤ 2 * σ * Real.sqrt (ηLim / μ) := by
  intro Dx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hDx0 : ∀ k, Dx k = 0 := fun k ↦ by
      simp [Dx, inexactSgdRmsError_apply, Subsingleton.elim _ (optSol f P θ)]
    refine ⟨⟨0, le_rfl, fun k ↦ (hDx0 k).le⟩, ?_⟩
    rw [show Dx = fun _ ↦ (0 : ℝ) from funext hDx0, Filter.limsup_const]
    exact mul_nonneg (mul_nonneg zero_le_two hNoise.σ_nonneg) (Real.sqrt_nonneg _)
  · have hL := hObj.L_pos
    have hη_step : ∀ k, 4 * L ^ 2 * η k ≤ μ := fun k ↦ by
      have hk := (hη_anti (Nat.zero_le k)).trans hη₀
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)).mp hk]
    have hη_le_inv : ∀ k, η k ≤ 1 / μ := fun k ↦ by
      have hk := (hη_anti (Nat.zero_le k)).trans hη₀
      have hdiv : μ / (4 * L ^ 2) ≤ 1 / μ := by
        rw [div_le_div_iff₀ (by positivity) hObj.μ_pos]
        have : Nonempty Ξ := nonempty_of_prob P
        have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
        nlinarith [hObj.μ_pos]
      exact hk.trans hdiv
    have hrec : ∀ k, Dx (k + 1) ^ 2 ≤ (1 - μ * η k) * Dx k ^ 2 +
        2 * η k ^ 2 * ((0 : ℝ) ^ 2 + 2 * σ ^ 2) + 2 * η k * 0 * Dx k := fun k ↦ by
      have h := sgdIter_rmsError_succ_sq_le (x₀ := x₀) hObj hNoise hθ (hη_pos k).le (hη_step k)
      linarith
    have hDx_nn : ∀ k, 0 ≤ Dx k := fun _ ↦ inexactSgdRmsError_nonneg _ _ _ _
    have hbdd := isBoundedUnder_of_inexactSgdRecursion hObj.μ_pos (fun k ↦ (hη_pos k).le)
      hη_le_inv hη_anti (fun _ ↦ le_rfl) antitone_const hDx_nn hrec
    have hlim := limsup_le_inexactSgdBoundDelta hObj.μ_pos hη_pos hη_le_inv hη_anti hη_ns
      (fun _ ↦ le_rfl) antitone_const hDx_nn hrec hη_lim tendsto_const_nhds
    have hηLim_nn : 0 ≤ ηLim := ge_of_tendsto hη_lim (Eventually.of_forall fun k ↦ (hη_pos k).le)
    rw [inexactSgdBoundDelta_zero_error hObj.μ_pos hNoise.σ_nonneg hηLim_nn] at hlim
    exact ⟨hbdd.1, hlim⟩

/-- All-index explicit sublinear bound for `sgdIter` under the harmonic step-size schedule
`harmonicStepSize μ L`. -/
theorem sgdIter_sublinear_sq_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (hη_eq : ∀ k, η k = harmonicStepSize μ L k) (k : ℕ) :
    inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k ^ 2 ≤
      ((16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 / L ^ 2) +
          (32 * σ ^ 2 / μ ^ 2) * Real.log ((k : ℝ) + 8 * (L / μ) ^ 2)) /
        ((k : ℝ) + 8 * (L / μ) ^ 2) := by
  have hL := hObj.L_pos
  have hμ := hObj.μ_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k =
        0 := by
      simp [inexactSgdRmsError_apply, Subsingleton.elim _ (optSol f P θ)]
    rw [hzero, zero_pow two_ne_zero]
    let s : ℝ := 8 * (L / μ) ^ 2
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hlog_inv : Real.log (1 / s) ≤ 1 / s - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hs_pos)
    rw [one_div, Real.log_inv] at hlog_inv
    have h1_le : 1 ≤ 1 / s + Real.log s := by rw [one_div]; linarith
    have hlog_le : Real.log s ≤ Real.log ((k : ℝ) + s) :=
      Real.log_le_log hs_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hinv_s : (32 * σ ^ 2 / μ ^ 2) * (1 / s) = 4 * σ ^ 2 / L ^ 2 := by
      dsimp [s]; have hL0 : L ≠ 0 := hL.ne'; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp; ring
    have hsum_nn : 0 ≤ 4 * σ ^ 2 / L ^ 2 + (32 * σ ^ 2 / μ ^ 2) * Real.log ((k : ℝ) + s) := by
      have hmul : 32 * σ ^ 2 / μ ^ 2 * 1 ≤
          32 * σ ^ 2 / μ ^ 2 * (1 / s + Real.log ((k : ℝ) + s)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hmul_nn : 0 ≤ 32 * σ ^ 2 / μ ^ 2 * 1 := by positivity
      rw [mul_add, hinv_s] at hmul
      exact hmul_nn.trans hmul
    have hnum_nn : 0 ≤ (16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 / L ^ 2) +
        (32 * σ ^ 2 / μ ^ 2) * Real.log ((k : ℝ) + s) :=
      by linarith [show 0 ≤ 16 * (L / μ) ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 by positivity]
    exact div_nonneg hnum_nn (by positivity)
  · have : Nonempty Ξ := nonempty_of_prob P
    have hμL : μ ≤ L := hObj.le_smooth hd ⟨θ, hθ⟩
    let Dx := fun j ↦ inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) j
    have hrec : ∀ j, Dx (j + 1) ^ 2 ≤
        (1 - μ * harmonicStepSize μ L j) * Dx j ^ 2 + 4 * harmonicStepSize μ L j ^ 2 * σ ^ 2 :=
      fun j ↦ by
        have hηj := hη_eq j
        have hstep : 4 * L ^ 2 * η j ≤ μ := by
          rw [hηj, harmonicStepSize_def]
          have hden : 0 < μ ^ 2 * (j : ℝ) + 8 * L ^ 2 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]
          have hμ2j : 0 ≤ μ ^ 2 * (j : ℝ) := by positivity
          nlinarith [hμ]
        have h1 := sgdIter_rmsError_succ_sq_le (x₀ := x₀) hObj hNoise hθ
          (hηj ▸ harmonicStepSize_nonneg hμ.le L j) hstep
        rwa [← hηj]
    have hbase := convergence_one_over_k_x_all hμ hμL hrec k
    have hDx0 : Dx 0 = ‖x₀ θ - optSol f P θ‖ := by
      dsimp only [Dx]
      rw [inexactSgdRmsError_apply]
      simp [sgdIter_zero, Real.sqrt_sq (norm_nonneg _)]
    rwa [hDx0] at hbase

/-- Exponential convergence bound for `sgdIter` in the interpolation regime (`σ = 0`, constant step
size `η k = ηConst` with `0 ≤ ηConst` and `4 * L ^ 2 * ηConst ≤ μ`). -/
theorem sgdIter_interpolation_sq_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηConst : ℝ} (hη_nonneg : 0 ≤ ηConst) (hη_step : 4 * L ^ 2 * ηConst ≤ μ)
    (hη_eq : ∀ k, η k = ηConst) (hρ_nn : 0 ≤ 1 - μ * ηConst / 2) (k : ℕ) :
    inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k ^ 2 ≤
      ‖x₀ θ - optSol f P θ‖ ^ 2 * (1 - μ * ηConst / 2) ^ k := by
  let Dx := fun j ↦ inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) j
  have hrec : ∀ j, Dx (j + 1) ^ 2 ≤ (1 - μ * ηConst / 2) * Dx j ^ 2 := fun j ↦ by
    have h1 := sgdIter_rmsError_succ_sq_le (x₀ := x₀) hObj hNoise hθ
      (hη_eq j ▸ hη_nonneg) (hη_eq j ▸ hη_step)
    rw [hη_eq j] at h1
    have hμ_nn : 0 ≤ μ * ηConst / 2 := mul_nonneg (mul_nonneg hObj.μ_nonneg hη_nonneg) (by norm_num)
    have hle : (1 - μ * ηConst) * Dx j ^ 2 ≤ (1 - μ * ηConst / 2) * Dx j ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [h1]
  have hind : Dx k ^ 2 ≤ Dx 0 ^ 2 * (1 - μ * ηConst / 2) ^ k := by
    induction k with
    | zero => simp
    | succ j ih =>
      calc
        Dx (j + 1) ^ 2 ≤ (1 - μ * ηConst / 2) * Dx j ^ 2 := hrec j
        _ ≤ (1 - μ * ηConst / 2) * (Dx 0 ^ 2 * (1 - μ * ηConst / 2) ^ j) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = Dx 0 ^ 2 * (1 - μ * ηConst / 2) ^ (j + 1) := by ring
  have hDx0 : Dx 0 = ‖x₀ θ - optSol f P θ‖ := by
    dsimp only [Dx]
    rw [inexactSgdRmsError_apply]
    simp [sgdIter_zero, Real.sqrt_sq (norm_nonneg _)]
  rwa [hDx0] at hind

end StateBridge

/-! ### 2. Joint Hessian Measurability and Adaptedness of `sgdIterJacobian` -/

section HessianMeasurability

private noncomputable def frobEquiv (d m : ℕ) :
    Matrix (Fin d) (Fin m) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin m) where
  toFun A := WithLp.toLp 2 (fun p : Fin d × Fin m ↦ A p.1 p.2)
  invFun v i j := v.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' A := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

private lemma measurable_frobEquiv (d m : ℕ) : Measurable (frobEquiv d m) :=
  (WithLp.measurable_toLp 2 (Fin d × Fin m → ℝ)).comp
    (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

private lemma measurable_frobEquiv_symm (d m : ℕ) : Measurable (frobEquiv d m).symm :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d × Fin m ↦ ℝ) (i, j)).measurable

private lemma measurable_uncurry_frob_matrix {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Φ : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin m) ℝ} {M : ℝ}
    (hLip : ∀ x₁ x₂ s, ‖Φ x₁ s - Φ x₂ s‖ ≤ M * ‖x₁ - x₂‖)
    (hMeas : ∀ x, Measurable (Φ x)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ Φ p.1 p.2) := by
  let Ψ : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d × Fin m) :=
    fun x s ↦ frobEquiv d m (Φ x s)
  have hCont : ∀ s, Continuous (fun x ↦ Ψ x s) := fun s ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max M 0)) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right M 0),
        ← map_sub, (frobEquiv d m).norm_map]
      exact (hLip x y s).trans
        (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))).continuous
  have hΨ_meas : ∀ x, Measurable (Ψ x) := fun x ↦ (measurable_frobEquiv d m).comp (hMeas x)
  have hUncurry : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ Ψ p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hCont hΨ_meas
  have hEq : (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ Φ p.1 p.2) =
      fun p ↦ (frobEquiv d m).symm (Ψ p.1 p.2) := by
    ext p i j
    simp [Ψ]
  rw [hEq]
  exact (measurable_frobEquiv_symm d m).comp hUncurry

/-- Carathéodory joint measurability of `(x, s) ↦ paramHessianXX f x θ s` on
`EuclideanSpace ℝ (Fin d) × Ξ` for every `θ ∈ Θ`. -/
theorem measurable_paramHessianXX_uncurry {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {M L μ : ℝ}
    (hObj : IsParametricSgdObj Θ f M L μ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ paramHessianXX f p.1 θ p.2) :=
  measurable_uncurry_frob_matrix
    (fun x₁ x₂ s ↦ hObj.lipschitz_paramHessianXX_x x₁ x₂ hθ s)
    (fun x ↦ hObj.measurable_paramHessianXX x hθ)

/-- Carathéodory joint measurability of `(x, s) ↦ paramHessianXTheta f x θ s` on
`EuclideanSpace ℝ (Fin d) × Ξ` for every `θ ∈ Θ`. -/
theorem measurable_paramHessianXTheta_uncurry {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {M L μ : ℝ}
    (hObj : IsParametricSgdObj Θ f M L μ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ paramHessianXTheta f p.1 θ p.2) :=
  measurable_uncurry_frob_matrix
    (fun x₁ x₂ s ↦ hObj.lipschitz_paramHessianXTheta_x x₁ x₂ hθ s)
    (fun x ↦ hObj.measurable_paramHessianXTheta x hθ)

private lemma measurable_matrix_sub {d m : ℕ} {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {A B : Ω → Matrix (Fin d) (Fin m) ℝ} (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) :
    Measurable[mΩ] (fun ω ↦ A ω - B ω) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    (hA.eval_matrix).sub (hB.eval_matrix)

private lemma measurable_matrix_add {d m : ℕ} {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {A B : Ω → Matrix (Fin d) (Fin m) ℝ} (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) :
    Measurable[mΩ] (fun ω ↦ A ω + B ω) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    (hA.eval_matrix).add (hB.eval_matrix)

private lemma measurable_matrix_smul {d m : ℕ} {Ω : Type*} (mΩ : MeasurableSpace Ω) (c : ℝ)
    {A : Ω → Matrix (Fin d) (Fin m) ℝ} (hA : Measurable[mΩ] A) :
    Measurable[mΩ] (fun ω ↦ c • A ω) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul hA.eval_matrix

private lemma measurable_matrix_mul {d k m : ℕ} {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {A : Ω → Matrix (Fin d) (Fin k) ℝ} {B : Ω → Matrix (Fin k) (Fin m) ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) :
    Measurable[mΩ] (fun ω ↦ A ω * B ω) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  rw [show (fun ω ↦ (A ω * B ω) i j) = fun ω ↦ ∑ l : Fin k, A ω i l * B ω l j by
    ext ω; simp [Matrix.mul_apply]]
  exact Finset.measurable_sum _ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma measurable_comp_prodMk {α β γ Ω : Type*} (mΩ : MeasurableSpace Ω)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {h : α × β → γ} (hh : Measurable h)
    {u : Ω → α} {v : Ω → β} (hu : Measurable[mΩ] u) (hv : Measurable[mΩ] v) :
    Measurable[mΩ] (fun ω ↦ h (u ω, v ω)) := by
  let _ := mΩ
  exact hh.comp (hu.prodMk hv)

private lemma measurable_comp_left {α γ Ω : Type*} (mΩ : MeasurableSpace Ω)
    [MeasurableSpace α] [MeasurableSpace γ]
    {h : α → γ} (hh : Measurable h) {v : Ω → α} (hv : Measurable[mΩ] v) :
    Measurable[mΩ] (fun ω ↦ h (v ω)) := by
  let _ := mΩ
  exact hh.comp hv

private lemma measurable_sampleFiltration_succ {α Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [MeasurableSpace α] {ξ : ℕ → Ω → Ξ} {hξ : ∀ k, Measurable (ξ k)}
    {k : ℕ} {u : Ω → α} (hu : Measurable[sampleFiltration ξ hξ k] u) :
    Measurable[sampleFiltration ξ hξ (k + 1)] u :=
  @Measurable.mono Ω α (sampleFiltration ξ hξ k) (sampleFiltration ξ hξ (k + 1)) _ _ u hu
    ((sampleFiltration ξ hξ).mono (Nat.le_succ k)) le_rfl

end HessianMeasurability

/-! ### 3. Perturbation Sequence `derSgdError`, Bounds, and Jacobian Recursion -/

section JacobianBridge

variable {d m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
  {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}

omit [MeasurableSpace Ω] in
/-- Adapted perturbation sequence driving `sgdIterJacobian` as an inexact SGD recursion for the
quadratic derivative problem `optDerSampleObj`: `e 0 ω = 0` and
`e (k + 1) ω = (∇²_{xx} f(x_k, θ; ξ_{k+1}) - ∇²_{xx} f(x⋆, θ; ξ_{k+1})) ∂_θ x_k +
(∇²_{xθ} f(x_k, θ; ξ_{k+1}) - ∇²_{xθ} f(x⋆, θ; ξ_{k+1}))`. -/
@[expose] noncomputable def derSgdError
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (P : Measure Ξ) (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (θ : EuclideanSpace ℝ (Fin m)) :
    ℕ → Ω → Matrix (Fin d) (Fin m) ℝ
  | 0, _ => 0
  | k + 1, ω =>
      (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
          paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω)) *
        sgdIterJacobian f x₀ η ξ k θ ω +
      (paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
        paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω))

omit [MeasurableSpace Ω] in
/-- Defining recursion for `derSgdError`. -/
theorem derSgdError_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (P : Measure Ξ) (x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (θ : EuclideanSpace ℝ (Fin m)) :
    derSgdError f P x₀ η ξ θ 0 = 0 ∧
      ∀ k : ℕ, derSgdError f P x₀ η ξ θ (k + 1) = fun ω ↦
        (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
            paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω)) *
          sgdIterJacobian f x₀ η ξ k θ ω +
        (paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
          paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω)) :=
  ⟨rfl, fun _ ↦ rfl⟩

omit [MeasurableSpace Ω] in
/-- Initial error `derSgdError f P x₀ η ξ θ 0 ω = 0`. -/
@[simp, grind =]
theorem derSgdError_zero (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    derSgdError f P x₀ η ξ θ 0 ω = 0 :=
  rfl

omit [MeasurableSpace Ω] in
/-- Successor perturbation `derSgdError f P x₀ η ξ θ (k + 1) ω`. -/
@[simp, grind =]
theorem derSgdError_succ (k : ℕ) (θ : EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    derSgdError f P x₀ η ξ θ (k + 1) ω =
      (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
          paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω)) *
        sgdIterJacobian f x₀ η ξ k θ ω +
      (paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
        paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω)) :=
  rfl

attribute [-instance] Matrix.module Matrix.frobeniusNormedSpace Matrix.smul
  Matrix.distribMulAction in
private lemma frobenius_smul_apply {d m : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin m) :
    (@HSMul.hSMul ℝ (Matrix (Fin d) (Fin m) ℝ) (Matrix (Fin d) (Fin m) ℝ)
      (@instHSMul ℝ (Matrix (Fin d) (Fin m) ℝ)
        Matrix.frobeniusInnerProductSpace.toModule.toSMul) c A) i j = c * A i j := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin m) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix (Fin d) (Fin m) ℝ) := Matrix.frobeniusInnerProductSpace
  have hInner : ∀ B : Matrix (Fin d) (Fin m) ℝ,
      ⟪Matrix.single i j (1 : ℝ), B⟫_ℝ = B i j := fun B ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq, ite_and]
  change (c • A) i j = c * A i j
  rw [← hInner (c • A), real_inner_smul_right, hInner A]

omit [MeasurableSpace Ω] in
/-- Exact representation of `sgdIterJacobian` as an `inexactSgdIter` on `optDerSampleObj f P θ`
with perturbation sequence `derSgdError`. -/
theorem sgdIterJacobian_eq_inexactSgdIter (hObj : IsParametricSgdObj Θ f M L μ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (k : ℕ) (ω : Ω) :
    sgdIterJacobian f x₀ η ξ k θ ω =
      inexactSgdIter (optDerSampleObj f P θ) (fun _ ↦ jacobianMatrix x₀ θ) η ξ
        (derSgdError f P x₀ η ξ θ) k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω, inexactSgdIter_succ_apply, ← ih,
      gradient_optDerSampleObj hObj hθ _ (ξ (k + 1) ω), derSgdError_succ]
    have hEq : paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω) * sgdIterJacobian f x₀ η ξ k θ ω +
        paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω) +
        ((paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
            paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω)) *
          sgdIterJacobian f x₀ η ξ k θ ω +
        (paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) -
          paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω))) =
        paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
          sgdIterJacobian f x₀ η ξ k θ ω +
        paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) := by
      rw [Matrix.sub_mul]
      abel
    rw [hEq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      frobenius_smul_apply]
    ring

omit [MeasurableSpace Ω] in
private lemma sgdIterJacobian_fun_eq_inexactSgdIter (hObj : IsParametricSgdObj Θ f M L μ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    (fun k ω ↦ sgdIterJacobian f x₀ η ξ k θ ω) =
      inexactSgdIter (optDerSampleObj f P θ) (fun _ ↦ jacobianMatrix x₀ θ) η ξ
        (derSgdError f P x₀ η ξ θ) :=
  funext fun k ↦ funext fun ω ↦ sgdIterJacobian_eq_inexactSgdIter hObj hx₀ hθ k ω

/-- Under `IsParametricSgdObj`, `DifferentiableOn ℝ x₀ Θ`, and measurable i.i.d. samples, the
Jacobian iterate sequence `k ↦ sgdIterJacobian f x₀ η ξ k θ` is adapted to `sampleFiltration`. -/
theorem adapted_sgdIterJacobian [IsProbabilityMeasure P]
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MeasureTheory.Adapted (sampleFiltration ξ hNoise.measurable_sample)
      (fun k ω ↦ sgdIterJacobian f x₀ η ξ k θ ω) := by
  have hX := adapted_sgdIter (x₀ := x₀) (η := η) hObj hNoise hθ
  have hHxx := measurable_paramHessianXX_uncurry hObj hθ
  have hHxt := measurable_paramHessianXTheta_uncurry hObj hθ
  intro k
  induction k with
  | zero =>
    simp_rw [sgdIterJacobian_zero]
    exact measurable_const
  | succ k ih =>
    let mk : MeasurableSpace Ω := sampleFiltration ξ hNoise.measurable_sample (k + 1)
    have hJk : Measurable[mk] (fun ω ↦ sgdIterJacobian f x₀ η ξ k θ ω) :=
      measurable_sampleFiltration_succ ih
    have hXk : Measurable[mk] (fun ω ↦ sgdIter f x₀ η ξ k θ ω) :=
      measurable_sampleFiltration_succ (hX k)
    have hξk : Measurable[mk] (ξ (k + 1)) := measurable_sampleFiltration_of_le le_rfl
    have hXX : Measurable[mk]
        (fun ω ↦ paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) :=
      measurable_comp_prodMk mk hHxx hXk hξk
    have hXT : Measurable[mk]
        (fun ω ↦ paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) :=
      measurable_comp_prodMk mk hHxt hXk hξk
    have hStep : Measurable[mk] (fun ω ↦
        sgdIterJacobian f x₀ η ξ k θ ω -
          η k • (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
            sgdIterJacobian f x₀ η ξ k θ ω) -
          η k • paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) :=
      measurable_matrix_sub mk
        (measurable_matrix_sub mk hJk
          (measurable_matrix_smul mk (η k) (measurable_matrix_mul mk hXX hJk)))
        (measurable_matrix_smul mk (η k) hXT)
    dsimp only
    rw [show (fun ω ↦ sgdIterJacobian f x₀ η ξ (k + 1) θ ω) = fun ω ↦
        sgdIterJacobian f x₀ η ξ k θ ω -
          η k • (paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) *
            sgdIterJacobian f x₀ η ξ k θ ω) -
          η k • paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω) from
      funext fun ω ↦ sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω]
    exact hStep

/-- Under `IsParametricSgdObj` and `IsParametricSgdNoise`, the perturbation sequence `derSgdError`
is adapted to `sampleFiltration`. -/
theorem adapted_derSgdError [IsProbabilityMeasure P]
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    MeasureTheory.Adapted (sampleFiltration ξ hNoise.measurable_sample)
      (derSgdError f P x₀ η ξ θ) := by
  have hX := adapted_sgdIter (x₀ := x₀) (η := η) hObj hNoise hθ
  have hJ := adapted_sgdIterJacobian (x₀ := x₀) (η := η) hObj hNoise hx₀ hθ
  have hHxx := measurable_paramHessianXX_uncurry hObj hθ
  have hHxt := measurable_paramHessianXTheta_uncurry hObj hθ
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k =>
    let mk : MeasurableSpace Ω := sampleFiltration ξ hNoise.measurable_sample (k + 1)
    have hXk : Measurable[mk] (fun ω ↦ sgdIter f x₀ η ξ k θ ω) :=
      measurable_sampleFiltration_succ (hX k)
    have hJk : Measurable[mk] (fun ω ↦ sgdIterJacobian f x₀ η ξ k θ ω) :=
      measurable_sampleFiltration_succ (hJ k)
    have hξk : Measurable[mk] (ξ (k + 1)) := measurable_sampleFiltration_of_le le_rfl
    have hXX_x : Measurable[mk]
        (fun ω ↦ paramHessianXX f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) :=
      measurable_comp_prodMk mk hHxx hXk hξk
    have hXX_opt : Measurable[mk] (fun ω ↦ paramHessianXX f (optSol f P θ) θ (ξ (k + 1) ω)) :=
      measurable_comp_left mk (hObj.measurable_paramHessianXX (optSol f P θ) hθ) hξk
    have hXT_x : Measurable[mk]
        (fun ω ↦ paramHessianXTheta f (sgdIter f x₀ η ξ k θ ω) θ (ξ (k + 1) ω)) :=
      measurable_comp_prodMk mk hHxt hXk hξk
    have hXT_opt : Measurable[mk]
        (fun ω ↦ paramHessianXTheta f (optSol f P θ) θ (ξ (k + 1) ω)) :=
      measurable_comp_left mk (hObj.measurable_paramHessianXTheta (optSol f P θ) hθ) hξk
    exact measurable_matrix_add mk
      (measurable_matrix_mul mk (measurable_matrix_sub mk hXX_x hXX_opt) hJk)
      (measurable_matrix_sub mk hXT_x hXT_opt)

omit [MeasurableSpace Ω] in
/-- Pointwise Frobenius-norm error bound `eq:boundErrorDerivatives` from any pointwise bound
`‖sgdIterJacobian f x₀ η ξ k θ ω‖_F ≤ R`:
`‖derSgdError ... (k + 1) ω‖_F ≤ M * ‖sgdIter ... k θ ω - optSol f P θ‖ * (1 + R)`. -/
theorem norm_derSgdError_succ_le_of_bound (hObj : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) {k : ℕ} {ω : Ω} {R : ℝ}
    (hJ : ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ R) :
    ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ≤
      M * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ * (1 + R) := by
  rw [derSgdError_succ]
  set xk := sgdIter f x₀ η ξ k θ ω
  set xStar := optSol f P θ
  set ξk := ξ (k + 1) ω
  have h1 : ‖(paramHessianXX f xk θ ξk - paramHessianXX f xStar θ ξk) *
      sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ M * ‖xk - xStar‖ * R :=
    (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul (hObj.lipschitz_paramHessianXX_x xk xStar hθ ξk) hJ (norm_nonneg _)
        (mul_nonneg hObj.M_nonneg (norm_nonneg _)))
  have h2 : ‖paramHessianXTheta f xk θ ξk - paramHessianXTheta f xStar θ ξk‖ ≤
      M * ‖xk - xStar‖ :=
    hObj.lipschitz_paramHessianXTheta_x xk xStar hθ ξk
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

omit [MeasurableSpace Ω] in
/-- Pointwise Frobenius-norm error bound `eq:boundErrorDerivatives` when `0 ≤ η j ≤ μ / L ^ 2`
and `jacobianMatrix x₀ θ = 0`:
`‖derSgdError ... (k + 1) ω‖_F ≤ M * ‖sgdIter ... k θ ω - optSol f P θ‖ * (1 + 2 √m (L/μ + 1)^2)`.
-/
theorem norm_derSgdError_succ_le (hObj : IsParametricSgdObj Θ f M L μ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) (hη_nonneg : ∀ j, 0 ≤ η j) (hη_le : ∀ j, η j ≤ μ / L ^ 2)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (hJx₀ : jacobianMatrix x₀ θ = 0)
    (k : ℕ) (ω : Ω) :
    ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ≤
      M * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ *
        (1 + 2 * Real.sqrt m * (L / μ + 1) ^ 2) := by
  have hJ := norm_sgdIterJacobian_le hObj hx₀ η ξ hη_nonneg hη_le hθ k ω
  rw [hJx₀, norm_zero, max_eq_right (by positivity)] at hJ
  exact norm_derSgdError_succ_le_of_bound hObj hθ hJ

/-- Square-integrability (`MemLp · 2 μΩ`) of `derSgdError ... (k + 1)` for any nonnegative step
sizes `∀ i < k, 0 ≤ η i` (even without requiring `η i ≤ μ / L ^ 2`). -/
theorem memLp_two_derSgdError_succ [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (k : ℕ) (hη : ∀ i < k, 0 ≤ η i) :
    MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (k + 1)) 2 μΩ := by
  obtain ⟨R, _, hR⟩ := exists_norm_sgdIterJacobian_le hObj hx₀ η ξ k hη hθ
  have hDiffLp : MeasureTheory.MemLp (fun ω ↦ sgdIter f x₀ η ξ k θ ω - optSol f P θ) 2 μΩ :=
    (memLp_two_sgdIter hObj hNoise hθ k).sub (MeasureTheory.memLp_const (optSol f P θ))
  have hDomLp : MeasureTheory.MemLp
      (fun ω ↦ M * (1 + R) * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖) 2 μΩ :=
    hDiffLp.norm.const_mul (M * (1 + R))
  have hMeas : Measurable (derSgdError f P x₀ η ξ θ (k + 1)) :=
    Measurable.mono (adapted_derSgdError hObj hNoise hx₀ hθ (k + 1))
      ((sampleFiltration ξ hNoise.measurable_sample).le (k + 1)) le_rfl
  have hAE : AEStronglyMeasurable (derSgdError f P x₀ η ξ θ (k + 1)) μΩ :=
    ((measurable_frobEquiv d m).comp hMeas).aestronglyMeasurable |>
      fun h ↦ ((frobEquiv d m).symm.continuous.comp_aestronglyMeasurable h).congr
        (Eventually.of_forall fun ω ↦ (frobEquiv d m).left_inv _)
  refine hDomLp.mono' hAE (Eventually.of_forall fun ω ↦ ?_)
  exact (norm_derSgdError_succ_le_of_bound hObj hθ (hR ω)).trans_eq (by ring)

/-- Mean-squared perturbation bound from a uniform Jacobian norm bound `R`:
`∫ ω, ‖derSgdError ... (k + 1) ω‖_F^2 dμΩ ≤ (M * (1 + R))^2 * (D_k^x)^2`. -/
theorem integral_norm_derSgdError_succ_sq_le_of_bound [IsProbabilityMeasure μΩ]
    [IsProbabilityMeasure P] (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ) (hx₀ : DifferentiableOn ℝ x₀ Θ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) {k : ℕ} {R : ℝ}
    (hJ : ∀ ω : Ω, ‖sgdIterJacobian f x₀ η ξ k θ ω‖ ≤ R) :
    ∫ ω, ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ^ 2 ∂μΩ ≤
      (M * (1 + R)) ^ 2 *
        inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k ^ 2 := by
  have hDiffLp : MeasureTheory.MemLp (fun ω ↦ sgdIter f x₀ η ξ k θ ω - optSol f P θ) 2 μΩ :=
    (memLp_two_sgdIter hObj hNoise hθ k).sub (MeasureTheory.memLp_const (optSol f P θ))
  have hIntX : Integrable (fun ω ↦ ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ ^ 2) μΩ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hDiffLp.aestronglyMeasurable).1 hDiffLp
  have hIntRhs :
      Integrable (fun ω ↦ (M * (1 + R)) ^ 2 * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ ^ 2) μΩ :=
    hIntX.const_mul ((M * (1 + R)) ^ 2)
  have hMeas : Measurable (derSgdError f P x₀ η ξ θ (k + 1)) :=
    Measurable.mono (adapted_derSgdError hObj hNoise hx₀ hθ (k + 1))
      ((sampleFiltration ξ hNoise.measurable_sample).le (k + 1)) le_rfl
  have hAE : AEStronglyMeasurable (derSgdError f P x₀ η ξ θ (k + 1)) μΩ :=
    ((measurable_frobEquiv d m).comp hMeas).aestronglyMeasurable |>
      fun h ↦ ((frobEquiv d m).symm.continuous.comp_aestronglyMeasurable h).congr
        (Eventually.of_forall fun ω ↦ (frobEquiv d m).left_inv _)
  have hErrLp : MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (k + 1)) 2 μΩ :=
    (hDiffLp.norm.const_mul (M * (1 + R))).mono' hAE (Eventually.of_forall fun ω ↦
      (norm_derSgdError_succ_le_of_bound hObj hθ (hJ ω)).trans_eq (by ring))
  have hIntErr : Integrable (fun ω ↦ ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ^ 2) μΩ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hErrLp.aestronglyMeasurable).1 hErrLp
  calc
    ∫ ω, ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ^ 2 ∂μΩ
        ≤ ∫ ω, (M * (1 + R)) ^ 2 * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ ^ 2 ∂μΩ := by
          refine integral_mono hIntErr hIntRhs fun ω ↦ ?_
          have hpt := norm_derSgdError_succ_le_of_bound (P := P) hObj hθ (hJ ω)
          calc
            ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ^ 2
                ≤ (M * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ * (1 + R)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hpt 2
            _ = (M * (1 + R)) ^ 2 * ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ ^ 2 := by ring
    _ = (M * (1 + R)) ^ 2 * ∫ ω, ‖sgdIter f x₀ η ξ k θ ω - optSol f P θ‖ ^ 2 ∂μΩ :=
        integral_const_mul _ _
    _ = (M * (1 + R)) ^ 2 *
          inexactSgdRmsError μΩ (fun j ω ↦ sgdIter f x₀ η ξ j θ ω) (optSol f P θ) k ^ 2 := by
        rw [inexactSgdRmsError_sq]

private lemma topologicalSpace_matrix_frobenius_eq (d m : ℕ) :
    (Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace :
      TopologicalSpace (Matrix (Fin d) (Fin m) ℝ)) =
      (inferInstance : TopologicalSpace (Matrix (Fin d) (Fin m) ℝ)) := by
  let tF : TopologicalSpace (Matrix (Fin d) (Fin m) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  let tP : TopologicalSpace (Matrix (Fin d) (Fin m) ℝ) :=
    (inferInstance : TopologicalSpace (Matrix (Fin d) (Fin m) ℝ))
  have h1 : @Continuous (Matrix (Fin d) (Fin m) ℝ) (Fin d → Fin m → ℝ)
      tF (inferInstance : TopologicalSpace (Fin d → Fin m → ℝ)) id := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin d × Fin m ↦ ℝ) (i, j)).comp
      (frobEquiv d m).continuous
  have h2 : @Continuous (Fin d → Fin m → ℝ) (Matrix (Fin d) (Fin m) ℝ)
      (inferInstance : TopologicalSpace (Fin d → Fin m → ℝ)) tF id := by
    let inv := (frobEquiv d m).symm.continuous
    have hto : Continuous (fun (f : Fin d → Fin m → ℝ) ↦
        WithLp.toLp 2 (fun p : Fin d × Fin m ↦ f p.1 p.2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m ↦ ℝ)).comp
        (continuous_pi fun p : Fin d × Fin m ↦ (continuous_apply p.2).comp (continuous_apply p.1))
    exact inv.comp hto
  exact le_antisymm (continuous_id_iff_le.mp h1) (continuous_id_iff_le.mp h2)

attribute [-instance] Matrix.module Matrix.frobeniusNormedSpace Matrix.smul
  Matrix.distribMulAction in
private lemma finiteDimensional_matrix_frobenius (d m : ℕ) :
    @FiniteDimensional ℝ (Matrix (Fin d) (Fin m) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusInnerProductSpace.toModule := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin m) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix (Fin d) (Fin m) ℝ) := Matrix.frobeniusInnerProductSpace
  let toM : EuclideanSpace ℝ (Fin d × Fin m) → Matrix (Fin d) (Fin m) ℝ :=
    fun v i j ↦ v.ofLp (i, j)
  have hInner : ∀ (i : Fin d) (j : Fin m) (A : Matrix (Fin d) (Fin m) ℝ),
      ⟪Matrix.single i j (1 : ℝ), A⟫_ℝ = A i j := fun i j A ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq, ite_and]
  let e : LinearEquiv (RingHom.id ℝ) (EuclideanSpace ℝ (Fin d × Fin m))
      (Matrix (Fin d) (Fin m) ℝ) :=
    { toFun := toM
      invFun := fun A ↦ WithLp.toLp 2 (fun p ↦ A p.1 p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun u v ↦ by
        ext i j
        change toM (u + v) i j = (toM u + toM v) i j
        rw [← hInner i j (toM u + toM v), inner_add_right, hInner i j (toM u), hInner i j (toM v)]
        rfl
      map_smul' := fun c u ↦ by
        ext i j
        change toM (c • u) i j = (c • toM u) i j
        rw [← hInner i j (c • toM u), real_inner_smul_right, hInner i j (toM u)]
        rfl }
  exact Module.Finite.equiv e

/-- One-step root-mean-square error recursion for `sgdIterJacobian` around `optSolJacobian f P θ`
for any nonnegative antitone sequence `B` dominating `derSgdError` in `L^2(μΩ)` and any step `k`
satisfying `0 ≤ η k` and `4 * L ^ 2 * η k ≤ μ`. -/
theorem sgdIterJacobian_rmsError_succ_sq_le [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {B : ℕ → ℝ} (hB_nn : ∀ j, 0 ≤ B j) (hB_anti : Antitone B)
    (hB_lp : ∀ j, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (j + 1)) 2 μΩ)
    (hB_sq : ∀ j, ∫ ω, ‖derSgdError f P x₀ η ξ θ (j + 1) ω‖ ^ 2 ∂μΩ ≤ B j ^ 2)
    {k : ℕ} (hη : 0 ≤ η k) (hη_step : 4 * L ^ 2 * η k ≤ μ) :
    inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω) (optSolJacobian f P θ)
        (k + 1) ^ 2 ≤
      (1 - μ * η k) *
          inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω)
            (optSolJacobian f P θ) k ^ 2 +
        2 * η k ^ 2 * (B k ^ 2 + 2 * σ ^ 2) +
        2 * η k * B k *
          inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω)
            (optSolJacobian f P θ) k := by
  have hBorel : @BorelSpace (Matrix (Fin d) (Fin m) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (inferInstance : MeasurableSpace (Matrix (Fin d) (Fin m) ℝ)) := by
    rw [topologicalSpace_matrix_frobenius_eq d m]
    exact inferInstance
  have hFin : @FiniteDimensional ℝ (Matrix (Fin d) (Fin m) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusInnerProductSpace.toModule :=
    finiteDimensional_matrix_frobenius d m
  let hNoise' : IsInexactSgdNoise μΩ P ξ hNoise.measurable_sample
      (derSgdError f P x₀ η ξ θ) B :=
    isInexactSgdNoise_iff.2 ⟨hNoise.iIndepFun, hNoise.hasLaw,
      adapted_derSgdError hObj hNoise hx₀ hθ, hB_nn, hB_anti, hB_lp, hB_sq⟩
  have hrec := @inexactSgdRmsError_succ_sq_le Ω (Matrix (Fin d) (Fin m) ℝ) Ξ _
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace hFin
    inferInstance hBorel _ μΩ P _ _
    (optDerSampleObj f P θ) (optSolJacobian f P θ) L μ σ
    (fun _ ↦ jacobianMatrix x₀ θ) η B ξ hNoise.measurable_sample
    (derSgdError f P x₀ η ξ θ)
    (isInexactSgdObjective_optDer hObj hNoise hθ) hNoise'
    measurable_const (MeasureTheory.memLp_const (jacobianMatrix x₀ θ)) k hη hη_step
  rw [sgdIterJacobian_fun_eq_inexactSgdIter hObj hx₀ hθ]
  exact hrec

end JacobianBridge

end Papers.arxiv_2405_15894
