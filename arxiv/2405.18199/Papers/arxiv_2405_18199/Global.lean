module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_18199.Conversion
public import Papers.arxiv_2405_18199.Stationarity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Nonconvex Optimization via Discounted Scale-Free FTRL

This module formalizes Section 5 and Appendix B.1
of Ahn and Cutkosky (`arXiv:2405.18199v1`), under standard Lean axioms.

## Main declarations

* `scaleFreeFTRLAlg`, `scaleFreeFTRLAlg_def`, `measurable_scaleFreeFTRLAlg`,
  `norm_scaleFreeFTRLAlg_le`, `o2ncZ_scaleFreeFTRLAlg_eq_discountedFTRL`,
  `norm_o2ncZ_scaleFreeFTRLAlg_le`, `integrable_o2ncZ_scaleFreeFTRLAlg`: Algorithm 1 instantiated
  with scale-free discounted FTRL (`\ref{dftrl}`).
* `integral_discountedRegret_scaleFreeFTRL_le_seven_halves`,
  `integral_discountedRegret_scaleFreeFTRL_le`,
  `integral_discountedRegret_scaleFreeFTRL_le_sqrt_sub`: expected discounted regret bounds.
* `averaged_emaVariance_scaleFreeFTRL_le`, `averaged_emaVariance_scaleFreeFTRL_le_twelve`:
  averaged EMA variance bounds.
* `integrable_regStationNorm_o2ncXBar`, `averaged_regStationNorm_scaleFreeFTRL_le`:
  integrability of regularized stationarity along EMA iterates and combined master bound.
* `global_discountedFTRL_stationarity_paper_params`, `global_discountedFTRL_stationarity`:
  main `(λ, ε)`-stationarity guarantees.
* `global_discountedFTRL_optimal_complexity`,
  `global_discountedFTRL_optimal_complexity_large_lam`: optimal complexity.
* `global_discountedFTRL_smooth_complexity`, `global_discountedFTRL_hessian_smooth_complexity`:
  `O(ε⁻⁴)` smooth and `O(ε⁻⁷/²)` second-order smooth corollaries (Section 5.2.1).
* `global_discountedFTRL_unknown_params_complexity`,
  `global_discountedFTRL_unknown_params_complexity_large_lam`: unknown-`(G, σ)` gradient-adaptive
  `C = 1` complexity (Section 5.2.2).

## Formalization Notes

In `\label{thm:global}` and Appendix B.1 of `arXiv:2405.18199v1`, the
EMA variance contribution `λ E[‖y_t - x̄_t‖²]` is bounded separately before the gradient-norm
terms and omitted from the final sum, yielding `(1 + (G + σ) / C) ε`. Here
`global_discountedFTRL_stationarity_paper_params` establishes `(9 / 8 + (G + σ) / C) ε` under the
paper's exact parameters, while `global_discountedFTRL_stationarity` recovers the exact target
`(1 + (G + σ) / C) ε` by tightening the first branch of `T` from `4` to `8`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

local notation "TauCeti.HasLipschitzHessian" => PaperLib.Optimization.HasLipschitzHessian

/-! ### Online Learner Wrapper (`\ref{dftrl}`) and Averaged EMA Variance -/

section ScaleFreeFTRLAlg

/-- Causal online learner wrapper feeding discounted stochastic gradients directly to
`Optimization.scaleFreeFTRL D` (`o2ncPrefix`/`o2ncZ` already applies the `(β^(s+1))⁻¹` factor). -/
def scaleFreeFTRLAlg {d : ℕ} (D : ℝ) (k : ℕ) (vs : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.scaleFreeFTRL D (fun s ↦ if h : s < k then vs ⟨s, h⟩ else 0) k

/-- Definitional formula for `scaleFreeFTRLAlg`. -/
theorem scaleFreeFTRLAlg_def {d : ℕ} (D : ℝ) (k : ℕ) (vs : Fin k → EuclideanSpace ℝ (Fin d)) :
    scaleFreeFTRLAlg D k vs =
      Optimization.scaleFreeFTRL D (fun s ↦ if h : s < k then vs ⟨s, h⟩ else 0) k := rfl

/-- Borel measurability of `scaleFreeFTRLAlg D k`. -/
theorem measurable_scaleFreeFTRLAlg {d : ℕ} (D : ℝ) (k : ℕ) :
    Measurable (scaleFreeFTRLAlg (d := d) D k) :=
  Optimization.measurable_scaleFreeFTRL D k

/-- Norm bound `‖scaleFreeFTRLAlg D k vs‖ ≤ D` for `0 ≤ D`. -/
theorem norm_scaleFreeFTRLAlg_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (k : ℕ)
    (vs : Fin k → EuclideanSpace ℝ (Fin d)) :
    ‖scaleFreeFTRLAlg D k vs‖ ≤ D :=
  Optimization.norm_scaleFreeFTRL_le hD _ k

/-- Algorithm 1 run with `scaleFreeFTRLAlg D` produces exactly the `Optimization.discountedFTRL`
increments along its own stochastic gradient stream `o2ncG`. -/
theorem o2ncZ_scaleFreeFTRLAlg_eq_discountedFTRL {d : ℕ} {𝒵 : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (β D : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) k ω =
      Optimization.discountedFTRL D β
        (fun s ↦ o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) k := by
  rw [o2ncZ_eq, scaleFreeFTRLAlg_def, Optimization.discountedFTRL_def]
  exact Optimization.scaleFreeFTRL_congr fun s hs ↦ by simp [hs]

/-- Uniform norm bound `‖o2ncZ ... (scaleFreeFTRLAlg D) k ω‖ ≤ D` for `0 ≤ D`. -/
theorem norm_o2ncZ_scaleFreeFTRLAlg_le {d : ℕ} {𝒵 : Type*} {D : ℝ} (hD : 0 ≤ D)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    ‖o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) k ω‖ ≤ D := by
  rw [o2ncZ_eq]
  exact norm_scaleFreeFTRLAlg_le hD k _

/-- Integrability of the increment `o2ncZ ... (scaleFreeFTRLAlg D) k` under `o2ncMeasure ν`. -/
theorem integrable_o2ncZ_scaleFreeFTRLAlg {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {D : ℝ} (hD : 0 ≤ D) (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    (β : ℝ) (k : ℕ) :
    Integrable (o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) k) (o2ncMeasure ν) :=
  Integrable.of_bound
    (measurable_o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) (measurable_scaleFreeFTRLAlg D)
      hsto k).aestronglyMeasurable
    D (Eventually.of_forall fun ω ↦ norm_o2ncZ_scaleFreeFTRLAlg_le hD x₀ stoGrad β k ω)

/-- **Averaged EMA variance bound for `scaleFreeFTRLAlg` (sharp constant `2`)**:
`T⁻¹ ∑_{k < T} E[∫ ‖y - x̄_{k+1}‖² ∂y_{k+1}] ≤ 2 * D² / (1 - β)²`. -/
theorem averaged_emaVariance_scaleFreeFTRL_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T,
        ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω‖ ^ 2
          ∂(emaPointMeasure β
            (fun s ↦ o2ncX x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) (k + 1)))
          ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      2 * D ^ 2 / (1 - β) ^ 2 := by
  have hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) k ω‖ ≤ D :=
    fun k _ ω ↦ norm_o2ncZ_scaleFreeFTRLAlg_le hD x₀ stoGrad β k ω
  rw [div_le_iff₀ (Nat.cast_pos.2 hT)]
  calc ∑ k ∈ Finset.range T, _
      ≤ ∑ _k ∈ Finset.range T, (2 * D ^ 2 / (1 - β) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ integral_emaVariance_o2nc_le x₀ stoGrad hsto ν hβ0 hβ1
          (scaleFreeFTRLAlg D) (measurable_scaleFreeFTRLAlg D) hbd (Finset.mem_range.1 hk)
    _ = 2 * D ^ 2 / (1 - β) ^ 2 * (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- **Averaged EMA variance bound for `scaleFreeFTRLAlg` (paper constant `12`)**:
`T⁻¹ ∑_{k < T} E[∫ ‖y - x̄_{k+1}‖² ∂y_{k+1}] ≤ 12 * D² / (1 - β)²`. -/
theorem averaged_emaVariance_scaleFreeFTRL_le_twelve {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T,
        ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω‖ ^ 2
          ∂(emaPointMeasure β
            (fun s ↦ o2ncX x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) (k + 1)))
          ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      12 * D ^ 2 / (1 - β) ^ 2 :=
  (averaged_emaVariance_scaleFreeFTRL_le x₀ stoGrad hsto ν hD hβ0 hβ1 hT).trans
    (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg D]) (sq_nonneg (1 - β)))

end ScaleFreeFTRLAlg

/-! ### Expected Regret, Master Bound, Main Theorem, and Complexity Corollaries -/

section GlobalAnalysis

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
  {ν : Measure 𝒵} {G σ : ℝ}

private lemma sum_sq_pow_reflect_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) ≤ 1 / (1 - β ^ 2) := by
  have hβ2_lt : β ^ 2 < 1 := by nlinarith
  have h1β2_pos : 0 < 1 - β ^ 2 := sub_pos.2 hβ2_lt
  have hrewrite :
      ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) = ∑ j ∈ Finset.range n, (β ^ 2) ^ j := by
    calc ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t))
        = ∑ t ∈ Finset.range n, (β ^ 2) ^ (n - 1 - t) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [pow_mul]
      _ = ∑ j ∈ Finset.range n, (β ^ 2) ^ j := by
          simpa using Finset.sum_range_reflect (fun j ↦ (β ^ 2) ^ j) n
  have hgeom : ∑ j ∈ Finset.range n, (β ^ 2) ^ j = (1 - (β ^ 2) ^ n) / (1 - β ^ 2) := by
    rw [geom_sum_eq hβ2_lt.ne]; field_simp [sub_ne_zero.2 hβ2_lt.ne, h1β2_pos.ne']; ring
  rw [hrewrite, hgeom]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg β) n]) h1β2_pos.le

/-- **Expected discounted regret bound (sharp `7 / 2` constant)**: for any measurable comparator
`u` with `‖u ω‖ ≤ D`, `0 ≤ D`, and `0 < β < 1`, Algorithm 1 with `scaleFreeFTRLAlg D` achieves
`E[dReg_n(u)] ≤ (7 / 2) * D * (G + σ) / √(1 - β²)`. -/
theorem integral_discountedRegret_scaleFreeFTRL_le_seven_halves (hF : Assump F x₀ stoGrad ν G σ)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω, ‖u ω‖ ≤ D) :
    ∫ ω, Optimization.discountedRegret β
        (fun s ↦ o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      (7 / 2 : ℝ) * D * (G + σ) / Real.sqrt (1 - β ^ 2) := by
  have _ := hF.isProb
  let g := o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D)
  let z := o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D)
  let S : (ℕ → ℝ × 𝒵) → ℝ :=
    fun ω ↦ ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) * ‖g t ω‖ ^ 2
  have hreg_int : Integrable (fun ω ↦ Optimization.discountedRegret β
      (fun s ↦ g s ω) (fun s ↦ z s ω) n (u ω)) (o2ncMeasure ν) :=
    integrable_discountedRegret_o2nc hF β (scaleFreeFTRLAlg D) (measurable_scaleFreeFTRLAlg D) n
      (fun k _ ↦ integrable_o2ncZ_scaleFreeFTRLAlg hD x₀ stoGrad hF.measurable_stoGrad ν β k)
      hu_meas hu_bd
  have hS_meas : Measurable S :=
    Finset.measurable_sum (Finset.range n) fun t _ ↦
      measurable_const.mul ((measurable_o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D)
        (measurable_scaleFreeFTRLAlg D) hF.measurable_stoGrad t).norm.pow_const 2)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hβ0.le _) (sq_nonneg _)
  have hterm_int : ∀ t ∈ Finset.range n,
      Integrable (fun ω ↦ β ^ (2 * (n - 1 - t)) * ‖g t ω‖ ^ 2) (o2ncMeasure ν) := fun t _ ↦
    (integrable_norm_sq_o2ncG hF β (scaleFreeFTRLAlg D) (measurable_scaleFreeFTRLAlg D)
      t).const_mul _
  have hS_int : Integrable S (o2ncMeasure ν) := integrable_finsetSum (Finset.range n) hterm_int
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (S ω)) (o2ncMeasure ν) := by
    refine ((integrable_const (1 : ℝ)).add hS_int).mono'
      (Real.continuous_sqrt.measurable.comp hS_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (S ω) ≤ 1 + S ω
    exact Real.sqrt_le_iff.2 ⟨by linarith [hS_nn ω], by nlinarith [hS_nn ω]⟩
  have hmono : ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) n (u ω)
        ∂(o2ncMeasure ν) ≤ (7 / 2 : ℝ) * D * ∫ ω, Real.sqrt (S ω) ∂(o2ncMeasure ν) := by
    rw [← integral_const_mul]
    refine integral_mono hreg_int (hsqrt_int.const_mul _) fun ω ↦ ?_
    have hz_eq : (fun s ↦ z s ω) = Optimization.discountedFTRL D β (fun s ↦ g s ω) :=
      funext fun s ↦ o2ncZ_scaleFreeFTRLAlg_eq_discountedFTRL x₀ stoGrad β D s ω
    rw [hz_eq]
    exact Optimization.discountedFTRL_regret_le_seven_halves hD hβ0 n (fun s ↦ g s ω) (hu_bd ω)
  have hjensen : ∫ ω, Real.sqrt (S ω) ∂(o2ncMeasure ν) ≤
      Real.sqrt (∫ ω, S ω ∂(o2ncMeasure ν)) := by
    have hsq_eq : (fun ω ↦ Real.sqrt (S ω) ^ 2) = S := funext fun ω ↦ Real.sq_sqrt (hS_nn ω)
    have hsq := sq_integral_le_integral_sq hsqrt_int (hsq_eq.symm ▸ hS_int)
    rw [hsq_eq] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hS_bound : ∫ ω, S ω ∂(o2ncMeasure ν) ≤ (G + σ) ^ 2 / (1 - β ^ 2) := by
    calc ∫ ω, S ω ∂(o2ncMeasure ν)
        = ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) * ∫ ω, ‖g t ω‖ ^ 2 ∂(o2ncMeasure ν) := by
          rw [integral_finsetSum (Finset.range n) hterm_int]
          exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
      _ ≤ (∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t))) * (G ^ 2 + σ ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
            (integral_norm_sq_o2ncG_le hF β (scaleFreeFTRLAlg D) (measurable_scaleFreeFTRLAlg D) t)
            (pow_nonneg hβ0.le _)
      _ ≤ (1 / (1 - β ^ 2)) * (G + σ) ^ 2 :=
          (mul_le_mul_of_nonneg_right (sum_sq_pow_reflect_le hβ0 hβ1 n) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [hF.gradNorm_nonneg, hF.sigma_nonneg])
              (div_nonneg zero_le_one (by nlinarith)))
      _ = (G + σ) ^ 2 / (1 - β ^ 2) := by ring
  have hsqrt_bound : Real.sqrt (∫ ω, S ω ∂(o2ncMeasure ν)) ≤ (G + σ) / Real.sqrt (1 - β ^ 2) :=
    (Real.sqrt_le_sqrt hS_bound).trans_eq <| by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg)]
  exact (hmono.trans (mul_le_mul_of_nonneg_left (hjensen.trans hsqrt_bound)
    (by positivity))).trans_eq (by ring)

/-- **Expected discounted regret bound (paper `4` constant, first inequality of
`\label{exp:regret_bound}`)**: `E[dReg_n(u)] ≤ 4 * D * (G + σ) / √(1 - β²)`. -/
theorem integral_discountedRegret_scaleFreeFTRL_le (hF : Assump F x₀ stoGrad ν G σ)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω, ‖u ω‖ ≤ D) :
    ∫ ω, Optimization.discountedRegret β
        (fun s ↦ o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      4 * D * (G + σ) / Real.sqrt (1 - β ^ 2) := by
  have hbase :=
    integral_discountedRegret_scaleFreeFTRL_le_seven_halves hF hD hβ0 hβ1 n hu_meas hu_bd
  have hnn : 0 ≤ D * (G + σ) / Real.sqrt (1 - β ^ 2) :=
    div_nonneg (mul_nonneg hD (add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg)) (Real.sqrt_nonneg _)
  linarith [show 4 * D * (G + σ) / Real.sqrt (1 - β ^ 2) -
      (7 / 2 : ℝ) * D * (G + σ) / Real.sqrt (1 - β ^ 2) =
      (1 / 2 : ℝ) * (D * (G + σ) / Real.sqrt (1 - β ^ 2)) by ring]

/-- **Expected discounted regret bound**:
`E[dReg_n(u)] ≤ 4 * D * (G + σ) / √(1 - β)`. -/
theorem integral_discountedRegret_scaleFreeFTRL_le_sqrt_sub (hF : Assump F x₀ stoGrad ν G σ)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω, ‖u ω‖ ≤ D) :
    ∫ ω, Optimization.discountedRegret β
        (fun s ↦ o2ncG x₀ stoGrad β (scaleFreeFTRLAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (scaleFreeFTRLAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      4 * D * (G + σ) / Real.sqrt (1 - β) :=
  (integral_discountedRegret_scaleFreeFTRL_le hF hD hβ0 hβ1 n hu_meas hu_bd).trans
    (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num) hD) (add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg))
      (Real.sqrt_pos.2 (sub_pos.2 hβ1)) (Real.sqrt_le_sqrt (by nlinarith)))

/-- Integrability of `ω ↦ regStationNorm lam F (o2ncXBar ... k ω)` under `Assump` (without
requiring continuity of `gradient F`). -/
theorem integrable_regStationNorm_o2ncXBar (hF : Assump F x₀ stoGrad ν G σ)
    {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ regStationNorm lam F (o2ncXBar x₀ stoGrad β alg k ω))
      (o2ncMeasure ν) := by
  have _ := hF.isProb
  have hm := (measurable_regStationNorm_of_wellBehaved hlam hF.differentiable hF.wellBehaved
    hF.gradNorm_le).comp (measurable_o2ncXBar x₀ stoGrad β alg halg hF.measurable_stoGrad k)
  refine Integrable.of_bound hm.aestronglyMeasurable G (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regStationNorm_nonneg hlam F _)]
  exact (regStationNorm_le_norm_gradient hlam F _).trans (hF.gradNorm_le _)

/-- **Combined master stationarity bound for Algorithm 1 with `scaleFreeFTRLAlg D`**:
combines `o2nc_averaged_grad_norm_le`, `integral_discountedRegret_scaleFreeFTRL_le_sqrt_sub`,
and `averaged_emaVariance_scaleFreeFTRL_le` into an explicit upper bound on averaged expected
`(λ, ·)`-stationarity. -/
theorem averaged_regStationNorm_scaleFreeFTRL_le (hF : Assump F x₀ stoGrad ν G σ)
    {lam β D : ℝ} (hlam : 0 ≤ lam) (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T,
        ∫ ω, regStationNorm lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + (6 * G + 5 * σ) / ((1 - β) * (T : ℝ)) +
        (4 * G + 5 * σ) * Real.sqrt (1 - β) + 2 * lam * D ^ 2 / (1 - β) ^ 2 := by
  have _ := hF.isProb
  let alg := scaleFreeFTRLAlg (d := d) D
  have halg := measurable_scaleFreeFTRLAlg (d := d) D
  have hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β alg k ω‖ ≤ D :=
    fun k _ ω ↦ norm_o2ncZ_scaleFreeFTRLAlg_le hD.le x₀ stoGrad β k ω
  have hz_int : ∀ k < T, Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν) := fun k _ ↦
    integrable_o2ncZ_scaleFreeFTRLAlg hD.le x₀ stoGrad hF.measurable_stoGrad ν β k
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
  have hsqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.2 h1β_pos
  let reg (n : ℕ) : ℝ :=
    ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
      (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) n
      (o2ncComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) n) ∂(o2ncMeasure ν)
  let eGrad (k : ℕ) : ℝ :=
    ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))‖
      ∂(o2ncMeasure ν)
  let eVar (k : ℕ) : ℝ :=
    ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) ∂(o2ncMeasure ν)
  have hsplit :
      (∑ k ∈ Finset.range T, ∫ ω, regStationNorm lam F (o2ncXBar x₀ stoGrad β alg (k + 1) ω)
          ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        (∑ k ∈ Finset.range T, eGrad k) / (T : ℝ) +
          lam * ((∑ k ∈ Finset.range T, eVar k) / (T : ℝ)) := by
    have hsum : ∑ k ∈ Finset.range T, ∫ ω, regStationNorm lam F
          (o2ncXBar x₀ stoGrad β alg (k + 1) ω) ∂(o2ncMeasure ν) ≤
        ∑ k ∈ Finset.range T, eGrad k + lam * ∑ k ∈ Finset.range T, eVar k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1 := integrable_regStationNorm_o2ncXBar hF hlam β alg halg (k + 1)
      have h2 := integrable_emaGradNorm_o2nc hF β hβ0 hβ1 alg halg k
      have h3 := integrable_emaVariance_o2nc x₀ stoGrad hF.measurable_stoGrad ν hβ0 hβ1 alg halg
        hbd (Finset.mem_range.1 hk)
      refine (integral_mono h1 (h2.add (h3.const_mul lam)) fun ω ↦
        regStationNorm_o2ncXBar_le hlam hβ0 hβ1 F x₀ stoGrad alg k ω).trans_eq ?_
      dsimp only [Pi.add_apply]; rw [integral_add h2 (h3.const_mul lam), integral_const_mul]
    simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hsum hT_pos.le
  have hvar : lam * ((∑ k ∈ Finset.range T, eVar k) / (T : ℝ)) ≤ 2 * lam * D ^ 2 / (1 - β) ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (averaged_emaVariance_scaleFreeFTRL_le x₀ stoGrad hF.measurable_stoGrad ν hD.le hβ0 hβ1 hT)
      hlam).trans_eq (by ring)
  let R : ℝ := 4 * D * (G + σ) / Real.sqrt (1 - β)
  have hGσ_nn : 0 ≤ G + σ := add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD.le) hGσ_nn)
    hsqrt_pos.le
  have hreg_le : ∀ n, reg n ≤ R := fun n ↦
    integral_discountedRegret_scaleFreeFTRL_le_sqrt_sub hF hD.le hβ0 hβ1 n
      (measurable_o2ncComparator_o2nc D β hF.differentiable x₀ stoGrad hF.measurable_stoGrad
        alg halg n) (fun ω ↦ norm_o2ncComparator_le hD.le β F _ n)
  have hreg_combo :
      (β * reg T + (1 - β) * ∑ k ∈ Finset.range T, reg (k + 1)) / (D * (T : ℝ)) ≤
        4 * (G + σ) / ((1 - β) * (T : ℝ)) + 4 * (G + σ) * Real.sqrt (1 - β) := by
    have hp1 : β * reg T ≤ R := (mul_le_mul_of_nonneg_left (hreg_le T) hβ0.le).trans
      ((mul_le_mul_of_nonneg_right hβ1.le hR_nn).trans_eq (one_mul R))
    have hp2 : (1 - β) * ∑ k ∈ Finset.range T, reg (k + 1) ≤ (1 - β) * ((T : ℝ) * R) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ hreg_le (k + 1)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) h1β_pos.le
    have hdiv1 : R / (D * (T : ℝ)) ≤ 4 * (G + σ) / ((1 - β) * (T : ℝ)) := by
      rw [show R / (D * (T : ℝ)) = 4 * (G + σ) / (Real.sqrt (1 - β) * (T : ℝ)) by
        dsimp [R]; field_simp [hD.ne', hT_pos.ne', hsqrt_pos.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hGσ_nn) (mul_pos h1β_pos hT_pos)
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith)) hT_pos.le)
    have hdiv2 : (1 - β) * ((T : ℝ) * R) / (D * (T : ℝ)) = 4 * (G + σ) * Real.sqrt (1 - β) := by
      dsimp [R]; field_simp [hD.ne', hT_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt h1β_pos.le]; ring
    calc (β * reg T + (1 - β) * ∑ k ∈ Finset.range T, reg (k + 1)) / (D * (T : ℝ))
        ≤ R / (D * (T : ℝ)) + (1 - β) * ((T : ℝ) * R) / (D * (T : ℝ)) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (add_le_add hp1 hp2) (by positivity)
      _ ≤ 4 * (G + σ) / ((1 - β) * (T : ℝ)) + 4 * (G + σ) * Real.sqrt (1 - β) := by
          rw [hdiv2]; exact add_le_add hdiv1 le_rfl
  have hgrad : (∑ k ∈ Finset.range T, eGrad k) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + (2 * G + σ) / ((1 - β) * (T : ℝ)) + σ * Real.sqrt (1 - β) +
        (β * reg T + (1 - β) * ∑ k ∈ Finset.range T, reg (k + 1)) / (D * (T : ℝ)) :=
    o2nc_averaged_grad_norm_le hF alg halg hT hD hβ0 hβ1 hz_int
  have hcomb : (2 * G + σ) / ((1 - β) * (T : ℝ)) + 4 * (G + σ) / ((1 - β) * (T : ℝ)) =
      (6 * G + 5 * σ) / ((1 - β) * (T : ℝ)) := by
    field_simp [hT_pos.ne', h1β_pos.ne']; ring
  linarith

private lemma beta_D_pos_of_params {lam C ε β D : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε)
    (hεC : ε < 10 * C) (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt lam)) :
    0 < β ∧ β < 1 ∧ 0 < 1 - β ∧ 0 < D := by
  have hr_pos : 0 < ε / (10 * C) := by positivity
  have hr_lt : ε / (10 * C) < 1 := (div_lt_one (by positivity)).2 hεC
  have h1β_eq : 1 - β = (ε / (10 * C)) ^ 2 := by rw [hβ]; ring
  have h1β_pos : 0 < 1 - β := by rw [h1β_eq]; positivity
  exact ⟨by nlinarith, by linarith, h1β_pos, by rw [hD]; positivity⟩

private lemma global_discountedFTRL_stationarity_aux (hF : Assump F x₀ stoGrad ν G σ)
    {lam C ε β D c : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hc : 0 < c) (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ *
        max (c * hF.delta * Real.sqrt lam / (ε * Real.sqrt ε)) (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T,
        ∫ ω, regStationNorm lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (4 / c + 1 / 8 + (G + σ) / C) * ε := by
  obtain ⟨hβ0, hβ1, h1β_pos, hD_pos⟩ := beta_D_pos_of_params hlam hC hε hεC hβ hD
  have hsqrt_1β : Real.sqrt (1 - β) = ε / (10 * C) := by
    rw [show 1 - β = (ε / (10 * C)) ^ 2 by rw [hβ]; ring, Real.sqrt_sq (by positivity)]
  have hsqrt_ε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrt_lam : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hT_ge1 : (1 - β)⁻¹ * (c * hF.delta * Real.sqrt lam / (ε * Real.sqrt ε)) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.2 h1β_pos.le)).trans hT
  have hT_ge2 : (1 - β)⁻¹ * (12 * C / ε) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.2 h1β_pos.le)).trans hT
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge2
  have hmaster := averaged_regStationNorm_scaleFreeFTRL_le hF hlam.le hD_pos hβ0 hβ1
    (Nat.cast_pos.1 hT_pos_real)
  have hterm1 : hF.delta / (D * (T : ℝ)) ≤ (4 / c) * ε := by
    have hmul : c * hF.delta * Real.sqrt lam / (ε * Real.sqrt ε) ≤ (1 - β) * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT_ge1 h1β_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1β_pos.ne', one_mul] at h
    have hmul' := (div_le_iff₀ (mul_pos hε hsqrt_ε)).1 hmul
    have hrew : hF.delta / (D * (T : ℝ)) =
        (4 / c) * (c * hF.delta * Real.sqrt lam) / ((1 - β) * Real.sqrt ε * (T : ℝ)) := by
      rw [hD]; field_simp [h1β_pos.ne', hsqrt_ε.ne', hsqrt_lam.ne', hT_pos_real.ne', hc.ne']
    rw [hrew]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul' (by positivity))
      (by positivity)).trans_eq (by field_simp [h1β_pos.ne', hsqrt_ε.ne', hT_pos_real.ne'])
  have hterm2 : (6 * G + 5 * σ) / ((1 - β) * (T : ℝ)) ≤ ((G + σ) / (2 * C)) * ε := by
    have hmul : 12 * C / ε ≤ (1 - β) * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT_ge2 h1β_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1β_pos.ne', one_mul] at h
    calc (6 * G + 5 * σ) / ((1 - β) * (T : ℝ))
        ≤ (6 * (G + σ)) / ((1 - β) * (T : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [hF.sigma_nonneg])
            (mul_pos h1β_pos hT_pos_real).le
      _ ≤ (6 * (G + σ)) / (12 * C / ε) := div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) (add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg))
          (by positivity) hmul
      _ = ((G + σ) / (2 * C)) * ε := by field_simp [hC.ne', hε.ne']; ring
  have hterm3 : (4 * G + 5 * σ) * Real.sqrt (1 - β) ≤ ((G + σ) / (2 * C)) * ε := by
    rw [hsqrt_1β]
    exact (mul_le_mul_of_nonneg_right (by linarith [hF.gradNorm_nonneg] : 4 * G + 5 * σ ≤
      5 * (G + σ)) (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
  have hterm4 : 2 * lam * D ^ 2 / (1 - β) ^ 2 = (1 / 8 : ℝ) * ε := by
    rw [hD, div_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hlam.le]
    field_simp [h1β_pos.ne', hlam.ne']; ring
  have hsum_eq : (4 / c) * ε + ((G + σ) / (2 * C)) * ε + ((G + σ) / (2 * C)) * ε +
      (1 / 8 : ℝ) * ε = (4 / c + 1 / 8 + (G + σ) / C) * ε := by
    field_simp [hC.ne', hc.ne']; ring
  linarith

/-- **Main Theorem `\label{thm:global}` with the paper's exact parameters**:
with `β = 1 - (ε / (10 C))²`, `D = (1 - β) √ε / (4 √λ)`, and
`T ≥ (1 - β)⁻¹ max(4 Δ √λ / (ε √ε), 12 C / ε)`, Algorithm 1 with `scaleFreeFTRLAlg D` yields
averaged expected `(λ, (9 / 8 + (G + σ) / C) ε)`-stationarity (accounting for the sharp
`ε / 8` EMA variance contribution omitted in the paper's stated `1 + (G + σ) / C` factor). -/
theorem global_discountedFTRL_stationarity_paper_params (hF : Assump F x₀ stoGrad ν G σ)
    {lam C ε β D : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ *
        max (4 * hF.delta * Real.sqrt lam / (ε * Real.sqrt ε)) (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T,
        ∫ ω, regStationNorm lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (9 / 8 + (G + σ) / C) * ε :=
  (global_discountedFTRL_stationarity_aux hF hlam hC hε hεC (by norm_num : (0 : ℝ) < 4) hβ hD
    hT).trans_eq (by ring)

/-- **Main Theorem `\label{thm:global}` (repaired horizon achieving the exact target bound)**:
keeping the paper's exact `β = 1 - (ε / (10 C))²` and `D = (1 - β) √ε / (4 √λ)` while tightening
the first branch of `T` from `4` to `8`, Algorithm 1 with `scaleFreeFTRLAlg D` achieves the exact
averaged expected `(λ, (1 + (G + σ) / C) ε)`-stationarity bound. -/
theorem global_discountedFTRL_stationarity (hF : Assump F x₀ stoGrad ν G σ)
    {lam C ε β D : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ *
        max (8 * hF.delta * Real.sqrt lam / (ε * Real.sqrt ε)) (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T,
        ∫ ω, regStationNorm lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (1 + (G + σ) / C) * ε :=
  (global_discountedFTRL_stationarity_aux hF hlam hC hε hεC
    (by norm_num : (0 : ℝ) < 8) hβ hD hT).trans (by nlinarith)

private lemma rpow_seven_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (7 / 2 : ℝ) = x ^ 3 * Real.sqrt x := by
  rw [show (7 / 2 : ℝ) = (3 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

private lemma integrable_norm_gradient_o2ncXBar (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradient F (o2ncXBar x₀ stoGrad β alg k ω)‖) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have hm := ((measurable_gradient_of_differentiable hF.differentiable).comp
    (measurable_o2ncXBar x₀ stoGrad β alg halg hF.measurable_stoGrad k)).norm
  refine Integrable.of_bound hm.aestronglyMeasurable G (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hF.gradNorm_le _

private lemma global_discountedFTRL_ceil_bound (hF : Assump F x₀ stoGrad ν G σ)
    {lam C ε' : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε' : 0 < ε') (hε'C : ε' < 10 * C) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 100 * max
        (8 * C ^ 2 * hF.delta * Real.sqrt lam / ε' ^ (7 / 2 : ℝ))
        (12 * C ^ 3 / ε' ^ 3) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        (1 + (G + σ) / C) * ε' := by
  let β : ℝ := 1 - (ε' / (10 * C)) ^ 2
  let D : ℝ := (1 - β) * Real.sqrt ε' / (4 * Real.sqrt lam)
  let B₁ : ℝ := 8 * C ^ 2 * hF.delta * Real.sqrt lam / ε' ^ (7 / 2 : ℝ)
  let B₂ : ℝ := 12 * C ^ 3 / ε' ^ 3
  let T₀ : ℝ := 100 * max B₁ B₂
  obtain ⟨hβ0, hβ1, h1β_pos, hD_pos⟩ := beta_D_pos_of_params hlam hC hε' hε'C rfl rfl
  have hT₀_eq : (1 - β)⁻¹ *
      max (8 * hF.delta * Real.sqrt lam / (ε' * Real.sqrt ε')) (12 * C / ε') = T₀ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 h1β_pos.le)]
    have hinv : (1 - β)⁻¹ = 100 * C ^ 2 / ε' ^ 2 := by
      have : 1 - β = (ε' / (10 * C)) ^ 2 := by dsimp [β]; ring
      rw [this]; field_simp [hε'.ne', hC.ne']; ring
    have hb1 : (1 - β)⁻¹ * (8 * hF.delta * Real.sqrt lam / (ε' * Real.sqrt ε')) = 100 * B₁ := by
      rw [hinv]; dsimp [B₁]; rw [rpow_seven_halves_eq hε']
      field_simp [hε'.ne', (Real.sqrt_pos.2 hε').ne']
    have hb2 : (1 - β)⁻¹ * (12 * C / ε') = 100 * B₂ := by
      rw [hinv]; dsimp [B₂]; field_simp [hε'.ne']
    rw [hb1, hb2, ← mul_max_of_nonneg B₁ B₂ (by norm_num : (0 : ℝ) ≤ 100)]
  have hT₀_pos : 0 < T₀ := mul_pos (by norm_num)
    (lt_of_lt_of_le (by dsimp [B₂]; positivity) (le_max_right _ _))
  refine ⟨Nat.ceil T₀, β, D, Nat.ceil_pos.2 hT₀_pos, hβ0, hβ1, hD_pos,
    by linarith [Nat.ceil_lt_add_one hT₀_pos.le], ?_⟩
  have hT_ge : (1 - β)⁻¹ *
      max (8 * hF.delta * Real.sqrt lam / (ε' * Real.sqrt ε')) (12 * C / ε') ≤
      (Nat.ceil T₀ : ℝ) := by
    rw [hT₀_eq]; exact Nat.le_ceil T₀
  exact global_discountedFTRL_stationarity hF hlam hC hε' hε'C rfl rfl hT_ge

/-- **Optimal iteration complexity**: choosing `C = G + σ` in
`global_discountedFTRL_stationarity` at internal target `ε / 2` yields an explicit horizon `T`
with `T ≤ 1 + 400 * max(16 √2 (G + σ)² Δ √λ / ε^(7/2), 24 (G + σ)³ / ε³)` achieving averaged
expected `(λ, ε)`-stationarity. -/
theorem global_discountedFTRL_optimal_complexity (hF : Assump F x₀ stoGrad ν G σ)
    {lam ε : ℝ} (hGσ : 0 < G + σ) (hlam : 0 < lam) (hε : 0 < ε) (hε_lt : ε < 20 * (G + σ)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 400 * max
        (16 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ))
        (24 * (G + σ) ^ 3 / ε ^ 3) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  have hε'_pos : 0 < ε / 2 := by positivity
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_ceil_bound hF hlam hGσ hε'_pos (by linarith)
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, ?_⟩
  · have hb1 : 8 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam / (ε / 2) ^ (7 / 2 : ℝ) =
        4 * (16 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ)) := by
      rw [rpow_seven_halves_eq hε'_pos, rpow_seven_halves_eq hε, Real.sqrt_div hε.le 2]
      field_simp [hε.ne', (Real.sqrt_pos.2 hε).ne', (Real.sqrt_pos.2 two_pos).ne']; ring
    have hb2 : 12 * (G + σ) ^ 3 / (ε / 2) ^ 3 = 4 * (24 * (G + σ) ^ 3 / ε ^ 3) := by
      field_simp [hε.ne']; ring
    rw [hb1, hb2, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)] at hT_le
    linarith
  · exact hstat.trans_eq (by rw [div_self hGσ.ne']; ring)

/-- **Optimal `λ ≳ ε` specialization of `\label{cor:global}`**: whenever
`9 (G + σ)² ε ≤ 8 Δ² λ`, the first complexity branch dominates, giving the optimal
`O((G + σ)² Δ √λ ε⁻⁷/²)` iteration complexity. -/
theorem global_discountedFTRL_optimal_complexity_large_lam (hF : Assump F x₀ stoGrad ν G σ)
    {lam ε : ℝ} (hGσ : 0 < G + σ) (hlam : 0 < lam) (hε : 0 < ε) (hε_lt : ε < 20 * (G + σ))
    (hdom : 9 * (G + σ) ^ 2 * ε ≤ 8 * hF.delta ^ 2 * lam) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 6400 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam /
        ε ^ (7 / 2 : ℝ) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_optimal_complexity hF hGσ hlam hε hε_lt
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, hstat⟩
  have hsqrt_le : 3 * (G + σ) * Real.sqrt ε ≤ 2 * Real.sqrt 2 * hF.delta * Real.sqrt lam := by
    refine nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (mul_nonneg (by positivity) hF.delta_nonneg) (Real.sqrt_nonneg _)) ?_
    calc (3 * (G + σ) * Real.sqrt ε) * (3 * (G + σ) * Real.sqrt ε)
        = 9 * (G + σ) ^ 2 * Real.sqrt ε ^ 2 := by ring
      _ = 9 * (G + σ) ^ 2 * ε := by rw [Real.sq_sqrt hε.le]
      _ ≤ 8 * hF.delta ^ 2 * lam := hdom
      _ = 4 * Real.sqrt 2 ^ 2 * hF.delta ^ 2 * Real.sqrt lam ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hlam.le]; ring
      _ = _ := by ring
  have hbranch : 24 * (G + σ) ^ 3 / ε ^ 3 ≤
      16 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ) := by
    rw [rpow_seven_halves_eq hε, div_le_div_iff₀ (pow_pos hε 3) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : (0 : ℝ) ≤ 8 * (G + σ) ^ 2 * ε ^ 3)]
  rw [max_eq_left hbranch] at hT_le
  exact hT_le.trans_eq (by ring)

/-- **Smooth-settings corollary (Section 5.2.1, `L`-Lipschitz gradient)**: under
`TauCeti.HasLipschitzGrad L F (gradient F)` with `0 < L`, choosing `λ = L² / (ε / 2)` yields
averaged expected first-order stationarity `E[‖∇F(x̄_t)‖] ≤ ε` in
`O(max((G + σ)² Δ L / ε⁴, (G + σ)³ / ε³))` iterations. -/
theorem global_discountedFTRL_smooth_complexity (hF : Assump F x₀ stoGrad ν G σ)
    {L ε : ℝ} (hL : TauCeti.HasLipschitzGrad L F (gradient F)) (hL_pos : 0 < L)
    (hGσ : 0 < G + σ) (hε : 0 < ε) (hε_lt : ε < 40 * (G + σ)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 400 * max
        (256 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * L / ε ^ 4)
        (192 * (G + σ) ^ 3 / ε ^ 3) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, ‖gradient F (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω)‖
            ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  have _ := hF.isProb
  let ε' : ℝ := ε / 2
  let lam : ℝ := L ^ 2 / ε'
  have hε'_pos : 0 < ε' := by positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_optimal_complexity hF hGσ hlam_pos hε'_pos (by dsimp [ε']; linarith)
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, ?_⟩
  · have hb1 : 16 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt lam / ε' ^ (7 / 2 : ℝ) =
        256 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * L / ε ^ 4 := by
      rw [rpow_seven_halves_eq hε'_pos]; dsimp [lam, ε']
      rw [Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL_pos.le, Real.sqrt_div hε.le 2]
      field_simp [hε.ne', (Real.sqrt_pos.2 hε).ne', (Real.sqrt_pos.2 two_pos).ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hε.le]; ring
    have hb2 : 24 * (G + σ) ^ 3 / ε' ^ 3 = 192 * (G + σ) ^ 3 / ε ^ 3 := by
      dsimp [ε']; field_simp [hε.ne']; ring
    rwa [hb1, hb2] at hT_le
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
    have hsum : ∑ k ∈ Finset.range T, ∫ ω, ‖gradient F (o2ncXBar x₀ stoGrad β
          (scaleFreeFTRLAlg D) (k + 1) ω)‖ ∂(o2ncMeasure ν) ≤
        ∑ k ∈ Finset.range T, ∫ ω, regStationNorm lam F (o2ncXBar x₀ stoGrad β
          (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν) + (T : ℝ) * ε' := by
      rw [show (T : ℝ) * ε' = ∑ _k ∈ Finset.range T, ε' by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := integrable_norm_gradient_o2ncXBar hF β (scaleFreeFTRLAlg D)
        (measurable_scaleFreeFTRLAlg D) (k + 1)
      have h2 := integrable_regStationNorm_o2ncXBar hF hlam_pos.le β (scaleFreeFTRLAlg D)
        (measurable_scaleFreeFTRLAlg D) (k + 1)
      refine (integral_mono h1 (h2.add (integrable_const ε')) fun ω ↦
        norm_gradient_le_regStationNorm_add_of_hasLipschitzGrad hL hε'_pos _).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add h2 (integrable_const ε'), integral_const, probReal_univ, one_smul]
    have hdiv := div_le_div_of_nonneg_right hsum hT_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hT_pos.ne'] at hdiv
    dsimp [ε'] at hdiv hstat; linarith

/-- **Smooth-settings corollary (Section 5.2.1, `ρ`-Lipschitz Hessian)**: under
`TauCeti.HasLipschitzHessian ρ F` with `0 < ρ`, choosing `λ = ρ / 2` yields averaged expected
first-order stationarity `E[‖∇F(x̄_t)‖] ≤ ε` in
`O(max((G + σ)² Δ √ρ / ε^(7/2), (G + σ)³ / ε³))` iterations. -/
theorem global_discountedFTRL_hessian_smooth_complexity (hF : Assump F x₀ stoGrad ν G σ)
    {ρ ε : ℝ} (hρ : TauCeti.HasLipschitzHessian ρ F) (hρ_pos : 0 < ρ)
    (hGσ : 0 < G + σ) (hε : 0 < ε) (hε_lt : ε < 20 * (G + σ)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 400 * max
        (16 * (G + σ) ^ 2 * hF.delta * Real.sqrt ρ / ε ^ (7 / 2 : ℝ))
        (24 * (G + σ) ^ 3 / ε ^ 3) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, ‖gradient F (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω)‖
            ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  have _ := hF.isProb
  have hlam_pos : 0 < ρ / 2 := by positivity
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_optimal_complexity hF hGσ hlam_pos hε hε_lt
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, ?_⟩
  · have hb1 : 16 * Real.sqrt 2 * (G + σ) ^ 2 * hF.delta * Real.sqrt (ρ / 2) / ε ^ (7 / 2 : ℝ) =
        16 * (G + σ) ^ 2 * hF.delta * Real.sqrt ρ / ε ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_div hρ_pos.le 2]; field_simp [(Real.sqrt_pos.2 two_pos).ne']
    rwa [hb1] at hT_le
  · refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦
      integral_mono (integrable_norm_gradient_o2ncXBar hF β (scaleFreeFTRLAlg D)
          (measurable_scaleFreeFTRLAlg D) (k + 1))
        (integrable_regStationNorm_o2ncXBar hF hlam_pos.le β (scaleFreeFTRLAlg D)
          (measurable_scaleFreeFTRLAlg D) (k + 1))
        fun ω ↦ norm_gradient_le_regStationNorm_of_hasLipschitzHessian hρ _)
      (Nat.cast_pos.2 hT).le).trans hstat

/-- **Gradient-adaptive complexity without knowledge of `G, σ` (Section 5.2.2)**: choosing `C = 1`
in `global_discountedFTRL_stationarity` at internal target `ε / (1 + G + σ)` achieves averaged
expected `(λ, ε)`-stationarity in
`O(max((1 + G + σ)^(7/2) Δ √λ / ε^(7/2), (1 + G + σ)³ / ε³))` iterations. -/
theorem global_discountedFTRL_unknown_params_complexity (hF : Assump F x₀ stoGrad ν G σ)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hε_lt : ε < 10 * (1 + G + σ)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 100 * max
        (8 * (1 + G + σ) ^ (7 / 2 : ℝ) * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ))
        (12 * (1 + G + σ) ^ 3 / ε ^ 3) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  let M : ℝ := 1 + G + σ
  have hM_pos : 0 < M := by dsimp [M]; linarith [hF.gradNorm_nonneg, hF.sigma_nonneg]
  have hε'_pos : 0 < ε / M := by positivity
  have hε'C : ε / M < 10 * 1 := by rw [mul_one]; exact (div_lt_iff₀ hM_pos).2 hε_lt
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_ceil_bound hF hlam one_pos hε'_pos hε'C
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, ?_⟩
  · have hb1 : 8 * (1 : ℝ) ^ 2 * hF.delta * Real.sqrt lam / (ε / M) ^ (7 / 2 : ℝ) =
        8 * M ^ (7 / 2 : ℝ) * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ) := by
      rw [rpow_seven_halves_eq hε'_pos, rpow_seven_halves_eq hM_pos, rpow_seven_halves_eq hε,
        Real.sqrt_div hε.le M]
      field_simp [hε.ne', hM_pos.ne', (Real.sqrt_pos.2 hε).ne', (Real.sqrt_pos.2 hM_pos).ne']
    have hb2 : 12 * (1 : ℝ) ^ 3 / (ε / M) ^ 3 = 12 * M ^ 3 / ε ^ 3 := by
      field_simp [hε.ne', hM_pos.ne']
    rwa [hb1, hb2] at hT_le
  · refine hstat.trans_eq ?_
    have hM_ne : 1 + G + σ ≠ 0 := hM_pos.ne'
    dsimp [M]; rw [div_one]; field_simp [hM_ne]; ring

/-- **`λ ≳ ε` specialization of `global_discountedFTRL_unknown_params_complexity` (Section 5.2.2)**:
whenever `9 ε ≤ 4 (1 + G + σ) Δ² λ`, the first branch dominates, giving
`O((1 + G + σ)^(7/2) Δ √λ ε^(-7/2))` iteration complexity without knowing `G, σ`. -/
theorem global_discountedFTRL_unknown_params_complexity_large_lam (hF : Assump F x₀ stoGrad ν G σ)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hε_lt : ε < 10 * (1 + G + σ))
    (hdom : 9 * ε ≤ 4 * (1 + G + σ) * hF.delta ^ 2 * lam) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 800 * (1 + G + σ) ^ (7 / 2 : ℝ) * hF.delta * Real.sqrt lam /
        ε ^ (7 / 2 : ℝ) ∧
      (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_discountedFTRL_unknown_params_complexity hF hlam hε hε_lt
  refine ⟨T, β, D, hT, hβ0, hβ1, hD, ?_, hstat⟩
  let M : ℝ := 1 + G + σ
  have hM_pos : 0 < M := by dsimp [M]; linarith [hF.gradNorm_nonneg, hF.sigma_nonneg]
  have hsqrt_le : 3 * Real.sqrt ε ≤ 2 * Real.sqrt M * hF.delta * Real.sqrt lam := by
    refine nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (mul_nonneg (by positivity) hF.delta_nonneg) (Real.sqrt_nonneg _)) ?_
    calc (3 * Real.sqrt ε) * (3 * Real.sqrt ε) = 9 * Real.sqrt ε ^ 2 := by ring
      _ = 9 * ε := by rw [Real.sq_sqrt hε.le]
      _ ≤ 4 * M * hF.delta ^ 2 * lam := hdom
      _ = 4 * Real.sqrt M ^ 2 * hF.delta ^ 2 * Real.sqrt lam ^ 2 := by
          rw [Real.sq_sqrt hM_pos.le, Real.sq_sqrt hlam.le]
      _ = _ := by ring
  have hbranch : 12 * M ^ 3 / ε ^ 3 ≤
      8 * M ^ (7 / 2 : ℝ) * hF.delta * Real.sqrt lam / ε ^ (7 / 2 : ℝ) := by
    rw [rpow_seven_halves_eq hM_pos, rpow_seven_halves_eq hε,
      div_le_div_iff₀ (pow_pos hε 3) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 4 * M ^ 3 * ε ^ 3)]
  rw [max_eq_left hbranch] at hT_le
  exact hT_le.trans_eq (by ring)

end GlobalAnalysis

end Papers.arxiv_2405_18199

end
