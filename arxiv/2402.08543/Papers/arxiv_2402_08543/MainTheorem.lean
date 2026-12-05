module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v1), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_08543.ConvexTools
public import Papers.arxiv_2402_08543.Examples
public import Papers.arxiv_2402_08543.RiskBoundV1

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Main Leave-One-Out Risk Consistency Theorem, Smoothing Bridge, Errata, and Non-Vacuity

Completes the Lean 4 formalization of Zou, Auddy, Rahnama Rad, and Maleki (`arXiv:2402.08543v1`):
- **Smoothing bridge** (`SmoothingBridge`): `tendsto_rermMinimizerSubset_gaussianSmooth`,
  `tendsto_rermMinimizer_gaussianSmooth`, `tendsto_rermMinimizerLeaveOne_gaussianSmooth`,
  `tendsto_rermMinimizerSubset_gaussianSmooth_seminorm`,
  `rermMinimizer_gaussianSmooth_eq_metricProj`.
- **Main theorem (`\label{thm:main}`, `MainResult`)**: `cvConst`, `cvConst_def`, `cvConst_nonneg`,
  `memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le`,
  `integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le`,
  `integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le_of_lipschitz`.
- **Remarks (`Remarks`)**: `variance_leaveOneOutRisk_sub_outOfSampleRisk_le`,
  `prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge_le`,
  `tendsto_prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge`.
- **Errata & joint non-vacuity**: `exists_counterexample_thm_main_without_zero_mem`,
  `exists_counterexample_thm_main_without_r0_zero`, `exists_counterexample_thm_main_missing_C`,
  `exists_counterexample_poisson_intermediate_log_bound`,
  `exists_lasso_linearRegression_satisfying_thm_main`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2402_08543

/-! ### 1. Smoothing-Projection Bridge -/

section SmoothingBridge

private lemma continuous_and_polyBound_of_holder {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {L k : ℝ} (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1)
    (hr₀_holder : ∀ u v, |r₀ u - r₀ v| ≤ L * ‖u - v‖ ^ k) :
    Continuous r₀ ∧ ∃ (C : ℝ) (m : ℕ), ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m) := by
  have hcont : Continuous r₀ := continuous_iff_continuousAt.mpr fun x ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y - x‖) (𝓝 x) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin p) ↦ L * ‖y - x‖ ^ k) (𝓝 x) (𝓝 0) := by
      simpa [Real.zero_rpow hk.1.ne'] using (ht.rpow_const (.inr hk.1.le)).const_mul L
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hr₀_holder y x) hlim
  refine ⟨hcont, |r₀ 0| + L, 1, fun z ↦ ?_⟩
  have h0 : |r₀ z - r₀ 0| ≤ L * ‖z‖ ^ k := by simpa using hr₀_holder z 0
  have hz : |r₀ z| ≤ |r₀ 0| + L * ‖z‖ ^ k := by linarith [abs_sub_abs_le_abs_sub (r₀ z) (r₀ 0)]
  have hrpow : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ 1 := by
    rw [pow_one]; rcases le_total ‖z‖ 1 with hle | hge
    · exact (Real.rpow_le_one (norm_nonneg z) hle hk.1.le).trans (by linarith [norm_nonneg z])
    · exact (Real.rpow_le_rpow_of_exponent_le hge hk.2).trans (by rw [Real.rpow_one]; linarith)
  linarith [mul_le_mul_of_nonneg_left hrpow hL,
    mul_nonneg (abs_nonneg (r₀ 0)) (pow_nonneg (norm_nonneg z) 1)]

/-- Convergence of the Gaussian-smoothed subset R-ERM minimizer `β̂_S^α → β̂_S` as `α → ∞`
(`lem:beta_smooth_error` + `lem:gaussian_smooth`) for any convex nonnegative `(L, k)`-Hölder
penalty `r₀` with `k ∈ (0, 1]`. -/
theorem tendsto_rermMinimizerSubset_gaussianSmooth {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {lam η L k : ℝ} (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β)
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀_holder : ∀ u v, |r₀ u - r₀ v| ≤ L * ‖u - v‖ ^ k)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Filter.Tendsto (fun α : ℝ ↦ rermMinimizerSubset S Θ ℓ (gaussianSmooth r₀ α) lam η y x)
      Filter.atTop (𝓝 (rermMinimizerSubset S Θ ℓ r₀ lam η y x)) := by
  obtain ⟨hr₀_cont, hpoly⟩ := continuous_and_polyBound_of_holder hL hk hr₀_holder
  set M_k := ∫ u : EuclideanSpace ℝ (Fin p), ‖u‖ ^ k ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiv : Tendsto (fun α : ℝ ↦ (L / α ^ k) * M_k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hk.1)).mul_const M_k
  have hinner : Tendsto (fun α : ℝ ↦ 2 * (1 - η) / η * ((L / α ^ k) * M_k)) atTop (𝓝 0) := by
    simpa using hdiv.const_mul (2 * (1 - η) / η)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hinner)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact norm_rermMinimizerSubset_sub_le_of_sup_diff S y x hΘ_closed hΘ_conv hΘ_ne
    hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont
    (convexOn_gaussianSmooth_of_polyBound hr₀_cont hr₀_conv hpoly α)
    (gaussianSmooth_nonneg hr₀_nn α)
    (contDiff_gaussianSmooth_of_holder hL hk hr₀_holder hα).continuous
    hlam hη_pos hη_lt (fun β _ ↦ abs_gaussianSmooth_sub_le hL hk hr₀_holder hα β)

/-- Convergence of the full-sample Gaussian-smoothed R-ERM minimizer `β̂^α → β̂` as `α → ∞`. -/
theorem tendsto_rermMinimizer_gaussianSmooth {n p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {lam η L k : ℝ} (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β)
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀_holder : ∀ u v, |r₀ u - r₀ v| ≤ L * ‖u - v‖ ^ k)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Filter.Tendsto (fun α : ℝ ↦ rermMinimizer Θ ℓ (gaussianSmooth r₀ α) lam η y x)
      Filter.atTop (𝓝 (rermMinimizer Θ ℓ r₀ lam η y x)) := by
  simpa only [rermMinimizer_eq_subset] using tendsto_rermMinimizerSubset_gaussianSmooth Finset.univ
    y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hL hk hr₀_holder hlam
    hη_pos hη_lt

/-- Convergence of the leave-one-out Gaussian-smoothed R-ERM minimizer `β̂_{/i}^α → β̂_{/i}`. -/
theorem tendsto_rermMinimizerLeaveOne_gaussianSmooth {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {lam η L k : ℝ} (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β)
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀_holder : ∀ u v, |r₀ u - r₀ v| ≤ L * ‖u - v‖ ^ k)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Filter.Tendsto (fun α : ℝ ↦ rermMinimizerLeaveOne i Θ ℓ (gaussianSmooth r₀ α) lam η y x)
      Filter.atTop (𝓝 (rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x)) := by
  simpa only [rermMinimizerLeaveOne_eq_subset] using
    tendsto_rermMinimizerSubset_gaussianSmooth (Finset.univ.erase i) y x hΘ_closed hΘ_conv hΘ_ne
      hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hL hk hr₀_holder hlam hη_pos hη_lt

/-- Convergence of the Gaussian-smoothed subset R-ERM minimizer `β̂_S^α → β̂_S` as `α → ∞`
for any seminorm regularizer `r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))` (Appendix D.1 remark on
norm/seminorm regularizers applied to `\label{lem:beta_smooth_error}`). -/
theorem tendsto_rermMinimizerSubset_gaussianSmooth_seminorm {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    (r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) {lam η : ℝ}
    (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Filter.Tendsto (fun α : ℝ ↦ rermMinimizerSubset S Θ ℓ (gaussianSmooth r₀ α) lam η y x)
      Filter.atTop (𝓝 (rermMinimizerSubset S Θ ℓ r₀ lam η y x)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_seminorm r₀
  have hr₀_conv : ConvexOn ℝ Set.univ r₀ :=
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ (map_add_le_add r₀ _ _).trans_eq (by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)⟩
  exact tendsto_rermMinimizerSubset_gaussianSmooth S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
    hℓ_cont hr₀_conv (apply_nonneg r₀) L.coe_nonneg ⟨zero_lt_one, le_rfl⟩
    (fun u v ↦ by simpa [Real.dist_eq, dist_eq_norm, Real.rpow_one] using hL.dist_le_mul u v)
    hlam hη_pos hη_lt

/-- Metric-projection fixed-point characterization (`\label{eq:fix_eq_proj}`) of the
Gaussian-smoothed R-ERM minimizer `β̂^α`: for every `α > 0`, the smoothed objective is globally
differentiable and `β̂^α = Π_Θ(β̂^α - ∇ L^α(β̂^α))`. -/
theorem rermMinimizer_gaussianSmooth_eq_metricProj {n p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {α lam η L k : ℝ} (y : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (hα : 0 < α)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_diff : ∀ a, Differentiable ℝ (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β)
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀_holder : ∀ u v, |r₀ u - r₀ v| ≤ L * ‖u - v‖ ^ k)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Differentiable ℝ (rermObjective ℓ (gaussianSmooth r₀ α) lam η y x) ∧
      let β_α := rermMinimizer Θ ℓ (gaussianSmooth r₀ α) lam η y x
      β_α = Optimization.metricProj Θ
        (β_α - gradient (rermObjective ℓ (gaussianSmooth r₀ α) lam η y x) β_α) := by
  obtain ⟨hr₀_cont, hpoly⟩ := continuous_and_polyBound_of_holder hL hk hr₀_holder
  let rα := gaussianSmooth r₀ α
  have hrα_conv := convexOn_gaussianSmooth_of_polyBound hr₀_cont hr₀_conv hpoly α
  have hrα_nn := gaussianSmooth_nonneg hr₀_nn α
  have hrα_diff : Differentiable ℝ rα :=
    (contDiff_gaussianSmooth_of_holder hL hk hr₀_holder hα).differentiable (by simp)
  have hobj_eq : rermObjective ℓ rα lam η y x = fun β ↦
      (∑ j : Fin n, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * ((1 - η) * rα β + η * ‖β‖ ^ 2) := by
    ext β; rw [rermObjective_def, rermObjectiveSubset_def]
  have hobj_diff : Differentiable ℝ (rermObjective ℓ rα lam η y x) := by
    rw [hobj_eq]
    have hsum_diff : Differentiable ℝ (fun β : EuclideanSpace ℝ (Fin p) ↦
        ∑ j ∈ (Finset.univ : Finset (Fin n)), ℓ (y j) ⟪x j, β⟫_ℝ) :=
      Differentiable.fun_sum fun j _ ↦ (hℓ_diff (y j)).comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (x j) :
          EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).differentiable
    have hnorm_diff : Differentiable ℝ (fun β : EuclideanSpace ℝ (Fin p) ↦ ‖β‖ ^ 2) :=
      (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
    exact hsum_diff.add
      (((hrα_diff.const_mul (1 - η)).add (hnorm_diff.const_mul η)).const_mul lam)
  refine ⟨hobj_diff, ?_⟩
  intro β_α
  have hobj_conv : ConvexOn ℝ Θ (rermObjective ℓ rα lam η y x) := by
    have hsc := strongConvexOn_rermObjectiveSubset Finset.univ y x hΘ_conv hℓ_conv hrα_conv
      hlam.le hη_lt.le
    refine ⟨hΘ_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hle := hsc.2 hu hv ha hb hab
    have hnn : 0 ≤ a * b * (2 * lam * η / 2 * ‖u - v‖ ^ 2) := by positivity
    simp only [rermObjective_def, smul_eq_mul, rα] at hle ⊢; linarith
  have hℓ_cont : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_diff a).continuous
  exact (mem_and_isMinOn_iff_eq_metricProj hΘ_ne hΘ_closed hΘ_conv hobj_conv (hobj_diff β_α)).mp
    ⟨rermMinimizer_mem y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
        hrα_conv hrα_nn hrα_diff.continuous hlam hη_pos hη_lt,
      rermMinimizer_isMinOn y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
        hrα_conv hrα_nn hrα_diff.continuous hlam hη_pos hη_lt⟩

end SmoothingBridge

/-! ### 2. Main Theorem (`\label{thm:main}`) -/

section MainResult

/-- Explicit constant `C_v = 2 * (C_{v1} + C_{v2})` in Theorem `\label{thm:main}`. -/
def cvConst (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) : ℝ :=
  2 * (cv1Const γ₀ lam η C C_X s C_Y + cv2Const γ₀ lam η C C_X s C_Y)

/-- Definitional unfolding of `cvConst`. -/
theorem cvConst_def (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) :
    cvConst γ₀ lam η C C_X s C_Y =
      2 * (cv1Const γ₀ lam η C C_X s C_Y + cv2Const γ₀ lam η C C_X s C_Y) := rfl

/-- Nonnegativity of `cvConst` under nonnegative parameters. -/
theorem cvConst_nonneg {γ₀ lam η C C_X : ℝ} {s : ℕ} (C_Y : ℕ → ℝ)
    (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    0 ≤ cvConst γ₀ lam η C C_X s C_Y :=
  mul_nonneg zero_le_two
    (add_nonneg (cv1Const_nonneg C_Y hγ₀ hlam hη hC) (cv2Const_nonneg C_Y hγ₀ hlam hη hC))

/-- **Main Theorem (`\label{thm:main}`, `L²` membership and risk bound)**: under Assumptions A1–A5
with `0 ∈ Θ` and `r₀ 0 = 0`, `LO - OO ∈ L²(P)` and `𝔼[(LO - OO)²] ≤ cvConst / n`. -/
theorem memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ φ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_growth : IsPolyGrowthLoss C s φ) (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P) (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    MemLp (fun ω ↦ leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) 2 P ∧
    ∫ ω, (leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P ≤
      cvConst γ₀ lam η C C_X s C_Y / n := by
  let βHat := fun ω ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  let βLO := fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  obtain ⟨hV1_L2, hV1_bd⟩ := memLp_cvTermV1_and_integral_sq_le hn hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hφ_meas hφ_growth
    hCov_psd hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas hX_meas hident hX₀_law hY₀_mom
  obtain ⟨hV2_L2, hV2_bd⟩ := memLp_cvTermV2_and_integral_sq_le hn hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hφ_meas hφ_growth
    hCov_psd hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas hX_meas hident hX₀_law hY₀_mom
  have hdecomp := funext (leaveOneOutRisk_sub_outOfSampleRisk_eq P φ Y₀ X₀ Y X βHat βLO)
  refine ⟨by rw [hdecomp]; exact hV1_L2.add hV2_L2,
    (integral_lo_sub_oo_sq_le_two_mul_add hV1_L2 hV2_L2 (Eventually.of_forall
      (leaveOneOutRisk_sub_outOfSampleRisk_eq P φ Y₀ X₀ Y X βHat βLO))).trans ?_⟩
  rw [cvConst_def, mul_add, add_div, mul_div_assoc, mul_div_assoc]; linarith

/-- Non-asymptotic mean-squared error bound `𝔼[(LO - OO)²] ≤ C_v / n` (`\label{thm:main}`). -/
theorem integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ φ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_growth : IsPolyGrowthLoss C s φ) (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P) (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    ∫ ω, (leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P ≤
      cvConst γ₀ lam η C C_X s C_Y / n :=
  (memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le hn hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hφ_meas hφ_growth
    hCov_psd hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas hX_meas hident hX₀_law hY₀_mom).2

/-- Specialization of Theorem `\label{thm:main}` directly under Lipschitz continuity of `r₀`
(Assumption A4) and positive definiteness of `Cov` (Assumption A2). -/
theorem integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le_of_lipschitz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {L : ℝ≥0} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ φ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_lip : LipschitzWith L r₀)
    (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_growth : IsPolyGrowthLoss C s φ) (hCov_def : Cov.PosDef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P) (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    ∫ ω, (leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P ≤
      cvConst γ₀ lam η C C_X s C_Y / n :=
  integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le hn hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_lip.continuous hr₀_zero hℓ_meas hℓ_growth
    hφ_meas hφ_growth hCov_def.posSemidef hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas hX_meas
    hident hX₀_law hY₀_mom

end MainResult

/-! ### 3. Remarks and High-Dimensional Asymptotic Consistency -/

section Remarks

/-- Variance bound `Var(LO - OO) ≤ C_v / n` following Theorem `\label{thm:main}`. -/
theorem variance_leaveOneOutRisk_sub_outOfSampleRisk_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ φ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_growth : IsPolyGrowthLoss C s φ) (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P) (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    Var[fun ω ↦ leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω; P] ≤
      cvConst γ₀ lam η C C_X s C_Y / n := by
  have : IsProbabilityMeasure P := hX₀_law.isProbabilityMeasure
  obtain ⟨hL2, hsq⟩ := memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le
    hn hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero
    hℓ_meas hℓ_growth hφ_meas hφ_growth hCov_psd hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas
    hX_meas hident hX₀_law hY₀_mom
  exact (variance_le_expectation_sq hL2.aestronglyMeasurable).trans hsq

/-- Chebyshev/Markov tail bound `P(|LO - OO| ≥ ε) ≤ C_v / (n * ε²)` for any `ε > 0`. -/
theorem prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X ε : ℝ} {s : ℕ} {C_Y : ℕ → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ φ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_growth : IsPolyGrowthLoss C s ℓ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_growth : IsPolyGrowthLoss C s φ) (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) (hε : 0 < ε) :
    P.real {ω | ε ≤ |leaveOneOutRisk φ Y X
        (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
      outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω|} ≤
      cvConst γ₀ lam η C C_X s C_Y / (n * ε ^ 2) := by
  let D : Ω → ℝ := fun ω ↦ leaveOneOutRisk φ Y X
      (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
    outOfSampleRisk P φ Y₀ X₀ Y X
      (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω
  obtain ⟨hL2, hsq⟩ := memLp_leaveOneOutRisk_sub_outOfSampleRisk_and_integral_sq_le
    hn hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero
    hℓ_meas hℓ_growth hφ_meas hφ_growth hCov_psd hCX hCov_le hiid hY₀_meas hX₀_meas hY_meas
    hX_meas hident hX₀_law hY₀_mom
  have hset : {ω | ε ≤ |D ω|} = {ω | ε ^ 2 ≤ (D ω) ^ 2} := by
    ext ω; change ε ≤ |D ω| ↔ ε ^ 2 ≤ (D ω) ^ 2
    rw [← sq_abs (D ω)]; exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω ↦ sq_nonneg (D ω)) hL2.integrable_sq (ε ^ 2)
  change P.real {ω | ε ≤ |D ω|} ≤ _
  rw [hset, ← div_div, le_div_iff₀' (pow_pos hε 2)]; exact hmarkov.trans hsq

/-- High-dimensional consistency in probability (`LO - OO →ᵖ 0`) along any sequence `n_seq → ∞`
and `p_seq` with `n_seq k / p_seq k ≤ γ₀` and uniform `(γ₀, lam, η, C, C_X, s, C_Y)`. -/
theorem tendsto_prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge
    {Ω_seq : ℕ → Type*} [∀ k, MeasurableSpace (Ω_seq k)]
    {P_seq : ∀ k, Measure (Ω_seq k)} {n_seq p_seq : ℕ → ℕ} {γ₀ lam η C C_X : ℝ} {s : ℕ}
    {C_Y : ℕ → ℝ} {Θ_seq : ∀ k, Set (EuclideanSpace ℝ (Fin (p_seq k)))}
    {ℓ_seq φ_seq : ℕ → ℝ → ℝ → ℝ} {r₀_seq : ∀ k, EuclideanSpace ℝ (Fin (p_seq k)) → ℝ}
    {Cov_seq : ∀ k, Matrix (Fin (p_seq k)) (Fin (p_seq k)) ℝ}
    {Y₀_seq : ∀ k, Ω_seq k → ℝ} {X₀_seq : ∀ k, Ω_seq k → EuclideanSpace ℝ (Fin (p_seq k))}
    {Y_seq : ∀ k, Fin (n_seq k) → Ω_seq k → ℝ}
    {X_seq : ∀ k, Fin (n_seq k) → Ω_seq k → EuclideanSpace ℝ (Fin (p_seq k))}
    (hn_tendsto : Filter.Tendsto n_seq Filter.atTop Filter.atTop)
    (hn : ∀ k, 1 ≤ n_seq k) (hp : ∀ k, 1 ≤ p_seq k) (hγ₀ : 0 < γ₀)
    (hnp : ∀ k, (n_seq k : ℝ) / p_seq k ≤ γ₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : ∀ k, IsClosed (Θ_seq k)) (hΘ_conv : ∀ k, Convex ℝ (Θ_seq k))
    (hΘ₀ : ∀ k, (0 : EuclideanSpace ℝ (Fin (p_seq k))) ∈ Θ_seq k)
    (hr₀_conv : ∀ k, ConvexOn ℝ Set.univ (r₀_seq k)) (hr₀_nn : ∀ k β, 0 ≤ r₀_seq k β)
    (hr₀_cont : ∀ k, Continuous (r₀_seq k)) (hr₀_zero : ∀ k, r₀_seq k 0 = 0)
    (hℓ_meas : ∀ k, Measurable (Function.uncurry (ℓ_seq k)))
    (hℓ_growth : ∀ k, IsPolyGrowthLoss C s (ℓ_seq k))
    (hφ_meas : ∀ k, Measurable (Function.uncurry (φ_seq k)))
    (hφ_growth : ∀ k, IsPolyGrowthLoss C s (φ_seq k))
    (hCov_psd : ∀ k, (Cov_seq k).PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ k (v : EuclideanSpace ℝ (Fin (p_seq k))),
      ⟪v, (Cov_seq k).toEuclideanLin v⟫_ℝ ≤ (C_X / p_seq k) * ‖v‖ ^ 2)
    (hiid : ∀ k, iIndepFun (fun m : Option (Fin (n_seq k)) ↦
      Option.elim m (fun ω ↦ (Y₀_seq k ω, X₀_seq k ω))
        (fun j ω ↦ (Y_seq k j ω, X_seq k j ω))) (P_seq k))
    (hY₀_meas : ∀ k, Measurable (Y₀_seq k)) (hX₀_meas : ∀ k, Measurable (X₀_seq k))
    (hY_meas : ∀ k j, Measurable (Y_seq k j)) (hX_meas : ∀ k j, Measurable (X_seq k j))
    (hident : ∀ k j, IdentDistrib (fun ω ↦ (Y_seq k j ω, X_seq k j ω))
      (fun ω ↦ (Y₀_seq k ω, X₀_seq k ω)) (P_seq k) (P_seq k))
    (hX₀_law : ∀ k, HasLaw (X₀_seq k) (multivariateGaussian 0 (Cov_seq k)) (P_seq k))
    (hY₀_mom : ∀ k, HasBoundedMoments (P_seq k) (Y₀_seq k) C_Y) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k ↦ (P_seq k).real {ω | ε ≤
      |leaveOneOutRisk (φ_seq k) (Y_seq k) (X_seq k)
          (fun i ω' ↦ rermMinimizerLeaveOne i (Θ_seq k) (ℓ_seq k) (r₀_seq k) lam η
            (fun j ↦ Y_seq k j ω') (fun j ↦ X_seq k j ω')) ω -
        outOfSampleRisk (P_seq k) (φ_seq k) (Y₀_seq k) (X₀_seq k) (Y_seq k) (X_seq k)
          (fun ω' ↦ rermMinimizer (Θ_seq k) (ℓ_seq k) (r₀_seq k) lam η
            (fun j ↦ Y_seq k j ω') (fun j ↦ X_seq k j ω')) ω|}) Filter.atTop (𝓝 0) := by
  have hrhs : Tendsto (fun k ↦ (cvConst γ₀ lam η C C_X s C_Y / ε ^ 2) / (n_seq k : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  exact (prob_abs_leaveOneOutRisk_sub_outOfSampleRisk_ge_le (hn k) (hp k) hγ₀ (hnp k)
    hlam hη_pos hη_lt (hΘ_closed k) (hΘ_conv k) (hΘ₀ k) (hr₀_conv k) (hr₀_nn k) (hr₀_cont k)
    (hr₀_zero k) (hℓ_meas k) (hℓ_growth k) (hφ_meas k) (hφ_growth k) (hCov_psd k) hCX
    (hCov_le k) (hiid k) (hY₀_meas k) (hX₀_meas k) (hY_meas k) (hX_meas k) (hident k)
    (hX₀_law k) (hY₀_mom k) hε).trans_eq (by rw [div_div, mul_comm (n_seq k : ℝ) (ε ^ 2)])

end Remarks

/-! ### 4. Theorem-Level Errata Counterexamples -/

section ErrataCounterexamples

private lemma iIndepFun_option_fin_one_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → β} (hg : Measurable g) :
    iIndepFun (fun k : Option (Fin 1) ↦
      Option.elim k (fun ω : α × α ↦ g ω.1) (fun _ ω ↦ g ω.2)) (ν.prod ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have huniv : ∀ k : Option (Fin 1), k = none ∨ k = some 0 := fun k ↦ by
    cases k with | none => exact .inl rfl | some j => exact .inr (congrArg some (Fin.eq_zero j))
  by_cases hnone : (none : Option (Fin 1)) ∈ S
  · by_cases hsome : (some (0 : Fin 1)) ∈ S
    · have hS : S = {none, some 0} := by
        ext k; rcases huniv k with rfl | rfl <;> simp [hnone, hsome]
      have hinter : (⋂ i ∈ ({none, some 0} : Finset (Option (Fin 1))),
          (Option.elim i (fun ω : α × α ↦ g ω.1) (fun _ ω ↦ g ω.2)) ⁻¹' sets i) =
          ((fun ω : α × α ↦ g ω.1) ⁻¹' sets none) ∩
            ((fun ω : α × α ↦ g ω.2) ⁻¹' sets (some 0)) := by ext ω; simp
      rw [hS, hinter, Finset.prod_pair (by simp)]
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_prod hg hg)
        (sets none) (sets (some 0)) (hsets _ hnone) (hsets _ hsome)
    · have hS : S = {none} := by ext k; rcases huniv k with rfl | rfl <;> simp [hnone, hsome]
      simp [hS]
  · by_cases hsome : (some (0 : Fin 1)) ∈ S
    · have hS : S = {some 0} := by ext k; rcases huniv k with rfl | rfl <;> simp [hnone, hsome]
      simp [hS]
    · have hS : S = ∅ := by ext k; rcases huniv k with rfl | rfl <;> simp [hnone, hsome]
      simp [hS]

private lemma half_id_fin2_setup :
    let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Cov
    let P := μ₂.prod μ₂
    Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, Cov.toEuclideanLin v⟫_ℝ = (1 / 2 : ℝ) * ‖v‖ ^ 2) ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (gaussianReal 0 (1 / 2 : ℝ≥0)) μ₂ ∧
      iIndepFun (fun k : Option (Fin 1) ↦
        Option.elim k (fun ω ↦ ((0 : ℝ), ω.1)) (fun _ ω ↦ ((0 : ℝ), ω.2))) P ∧
      (∀ _ : Fin 1, IdentDistrib (fun ω ↦ ((0 : ℝ), ω.2)) (fun ω ↦ ((0 : ℝ), ω.1)) P P) ∧
      HasLaw Prod.fst μ₂ P ∧ HasBoundedMoments P (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Cov
  have hCov_def : Cov.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hquad : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, Cov.toEuclideanLin v⟫_ℝ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [show Cov.toEuclideanLin v = (1 / 2 : ℝ) • v by simp [Cov, map_smul],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hMP0 := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) hCov_def.posSemidef (i := (0 : Fin 2))
  have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := by fun_prop
  exact ⟨hCov_def, hquad, ⟨hm0.aemeasurable, hMP0.map_eq.trans
      (congrArg₂ gaussianReal rfl (by ext; simp [Cov]))⟩,
    iIndepFun_option_fin_one_prod (ν := μ₂) (measurable_const.prodMk measurable_id),
    fun _ ↦ (IdentDistrib.mk measurable_snd.aemeasurable measurable_fst.aemeasurable
      ((measurePreserving_snd (μ := μ₂)).map_eq.trans
        (measurePreserving_fst (ν := μ₂)).map_eq.symm)).comp
      (measurable_const.prodMk measurable_id),
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (ν := μ₂)).map_eq⟩,
    fun m ↦ ⟨integrable_const _, by cases m <;> simp [probReal_univ]⟩⟩

private lemma condExp_fst_dataSigmaAlg_prod_one {α : Type*} [mα : MeasurableSpace α] {p : ℕ}
    {ν : Measure α} [IsProbabilityMeasure ν] {yOf : α → ℝ} {xOf : α → EuclideanSpace ℝ (Fin p)}
    (hy : Measurable yOf) (hx : Measurable xOf) {g : α → ℝ} (hg : Measurable g) :
    (ν.prod ν)[fun ω : α × α ↦ g ω.1 |
      dataSigmaAlg (fun _ : Fin 1 ↦ fun ω : α × α ↦ yOf ω.2)
        (fun _ : Fin 1 ↦ fun ω : α × α ↦ xOf ω.2)] =ᵐ[ν.prod ν] fun _ ↦ ∫ a, g a ∂ν := by
  let yS : Fin 1 → α × α → ℝ := fun _ ω ↦ yOf ω.2
  let xS : Fin 1 → α × α → EuclideanSpace ℝ (Fin p) := fun _ ω ↦ xOf ω.2
  have hlaw_fst : HasLaw (Prod.fst : α × α → α) ν (ν.prod ν) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := ν) (ν := ν)).map_eq⟩
  have hm₂_le_snd : dataSigmaAlg yS xS ≤ MeasurableSpace.comap Prod.snd mα := by
    let pack : α → (j : ↥(Finset.univ : Finset (Fin 1))) → ℝ × EuclideanSpace ℝ (Fin p) :=
      fun a _ ↦ (yOf a, xOf a)
    exact MeasurableSpace.comap_le_comap_of_eq_comp pack (Measurable.of_eval fun _ ↦ hy.prodMk hx)
      rfl
  have hle₂ : dataSigmaAlg yS xS ≤ Prod.instMeasurableSpace :=
    hm₂_le_snd.trans measurable_snd.comap_le
  have hind : Indep (MeasurableSpace.comap Prod.fst mα) (dataSigmaAlg yS xS) (ν.prod ν) :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep Prod.fst Prod.snd (ν.prod ν)).mp
      (indepFun_prod (μ := ν) (ν := ν) measurable_id measurable_id)) hm₂_le_snd
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap Prod.fst mα] (fun ω : α × α ↦ g ω.1) :=
    (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable
  exact (condExp_indep_eq (μ := ν.prod ν) measurable_fst.comap_le hle₂ hf_meas hind).mono
    fun _ hω ↦ hω.trans (hlaw_fst.integral_comp hg.aestronglyMeasurable)

private lemma integral_sq_sub_var_sq_gaussianReal (v : ℝ≥0) :
    ∫ u : ℝ, (u ^ 2 - (v : ℝ)) ^ 2 ∂(gaussianReal 0 v) = 2 * (v : ℝ) ^ 2 ∧
      ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hmom2 : ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 1
  have hmom4 : ∫ u : ℝ, u ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * 3 := by
    have h3 : (((2 * 2 - 1 : ℕ).doubleFactorial : ℕ) : ℝ) = 3 := by norm_num
    simpa [h3] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 2
  have hu2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 v) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := v) (2 : ℝ≥0∞) (by simp)).integrable_norm_pow
        (by decide)
  have hu4 : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := v) (4 : ℝ≥0∞) (by simp)).integrable_norm_pow
      (by decide)).congr (Eventually.of_forall fun u ↦ by
        simp only [id_eq, Real.norm_eq_abs]
        calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
          _ = u ^ 4 := by rw [sq_abs]; ring)
  refine ⟨?_, hmom2⟩
  have h2u2 := hu2.const_mul (2 * (v : ℝ))
  have hsub : Integrable (fun u : ℝ ↦ u ^ 4 - 2 * (v : ℝ) * u ^ 2) (gaussianReal 0 v) :=
    hu4.sub h2u2
  have hpoly : (fun u : ℝ ↦ (u ^ 2 - (v : ℝ)) ^ 2) =
      fun u ↦ (u ^ 4 - 2 * (v : ℝ) * u ^ 2) + (v : ℝ) ^ 2 := by ext u; ring
  rw [hpoly, integral_add hsub (integrable_const ((v : ℝ) ^ 2)), integral_sub hu4 h2u2,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hmom4, hmom2]; ring

private lemma integral_lo_sub_oo_sq_prod_one {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {yOf : α → ℝ} {xOf : α → EuclideanSpace ℝ (Fin 2)}
    {g : α → ℝ} {v : ℝ≥0} {c : ℝ} {φ : ℝ → ℝ → ℝ} {βHat : α × α → EuclideanSpace ℝ (Fin 2)}
    {βLO : Fin 1 → α × α → EuclideanSpace ℝ (Fin 2)} (hy : Measurable yOf) (hx : Measurable xOf)
    (hg : Measurable g) (hlaw : HasLaw g (gaussianReal 0 v) ν)
    (hHat : ∀ ω : α × α, φ (yOf ω.1) ⟪xOf ω.1, βHat ω⟫_ℝ = c * (g ω.1) ^ 2)
    (hLO : ∀ ω : α × α, φ (yOf ω.2) ⟪xOf ω.2, βLO 0 ω⟫_ℝ = c * (g ω.2) ^ 2) :
    ∫ ω : α × α, (leaveOneOutRisk φ (fun _ : Fin 1 ↦ fun ω' ↦ yOf ω'.2)
        (fun _ : Fin 1 ↦ fun ω' ↦ xOf ω'.2) βLO ω -
      outOfSampleRisk (ν.prod ν) φ (fun ω' ↦ yOf ω'.1) (fun ω' ↦ xOf ω'.1)
        (fun _ : Fin 1 ↦ fun ω' ↦ yOf ω'.2) (fun _ : Fin 1 ↦ fun ω' ↦ xOf ω'.2) βHat ω) ^ 2
      ∂(ν.prod ν) = 2 * c ^ 2 * (v : ℝ) ^ 2 := by
  let yS : Fin 1 → α × α → ℝ := fun _ ω' ↦ yOf ω'.2
  let xS : Fin 1 → α × α → EuclideanSpace ℝ (Fin 2) := fun _ ω' ↦ xOf ω'.2
  obtain ⟨hvar4, hmom2⟩ := integral_sq_sub_var_sq_gaussianReal v
  have hLO_eq : ∀ ω, leaveOneOutRisk φ yS xS βLO ω = c * (g ω.2) ^ 2 := fun ω ↦ by
    rw [leaveOneOutRisk_def, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hLO ω]
  have hmean : ∫ a : α, c * (g a) ^ 2 ∂ν = c * (v : ℝ) := by
    have hc := hlaw.integral_comp (f := fun u : ℝ ↦ c * u ^ 2) (by fun_prop)
    change ∫ a : α, c * (g a) ^ 2 ∂ν = ∫ u : ℝ, c * u ^ 2 ∂(gaussianReal 0 v) at hc
    rw [hc, integral_const_mul, hmom2]
  have hOO_ae : outOfSampleRisk (ν.prod ν) φ (fun ω' ↦ yOf ω'.1) (fun ω' ↦ xOf ω'.1) yS xS βHat
      =ᵐ[ν.prod ν] fun _ ↦ c * (v : ℝ) :=
    (condExp_fst_dataSigmaAlg_prod_one (ν := ν) hy hx (g := fun a ↦ c * (g a) ^ 2)
      (by fun_prop)).mono fun _ hω ↦ by rw [outOfSampleRisk_def, funext hHat]; exact hω.trans hmean
  have hae_sq : (fun ω ↦ (leaveOneOutRisk φ yS xS βLO ω -
      outOfSampleRisk (ν.prod ν) φ (fun ω' ↦ yOf ω'.1) (fun ω' ↦ xOf ω'.1) yS xS βHat ω) ^ 2)
      =ᵐ[ν.prod ν] fun ω ↦ c ^ 2 * ((g ω.2) ^ 2 - (v : ℝ)) ^ 2 := by
    filter_upwards [hOO_ae] with ω hω; rw [hLO_eq ω, hω]; ring
  have hlaw_snd : HasLaw (fun ω : α × α ↦ g ω.2) (gaussianReal 0 v) (ν.prod ν) :=
    hlaw.comp ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := ν) (ν := ν)).map_eq⟩
  rw [integral_congr_ae hae_sq]
  have hcomp := hlaw_snd.integral_comp
    (f := fun u : ℝ ↦ c ^ 2 * (u ^ 2 - (v : ℝ)) ^ 2) (by fun_prop)
  change ∫ ω : α × α, c ^ 2 * ((g ω.2) ^ 2 - (v : ℝ)) ^ 2 ∂(ν.prod ν) =
    ∫ u : ℝ, c ^ 2 * (u ^ 2 - (v : ℝ)) ^ 2 ∂(gaussianReal 0 v) at hcomp
  rw [hcomp, integral_const_mul, hvar4]; ring

private lemma isPolyGrowthLoss_zero_const {C : ℝ} (hC : 0 < C) :
    IsPolyGrowthLoss C 2 (fun _ _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨hC, fun _ _ ↦ le_rfl, fun _ ↦ convexOn_const 0 convex_univ,
    fun _ ↦ ⟨differentiable_const 0, (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).congr
      fun z ↦ (deriv_const z 0).symm⟩, fun y z ↦ ?_⟩
  have hpos : (0 : ℝ) ≤ C * (1 + |y| ^ 2 + |z| ^ 2) := by positivity
  exact ⟨by simpa using hpos, by simpa [deriv_const'] using hpos⟩

/-- **Erratum counterexample for Theorem `\label{thm:main}` (omitted `0 ∈ Θ`)**: for fixed `n = 1`,
`p = 2`, `γ₀ = 1/2`, `lam = 1`, `η = 1/2`, `C = 1`, `c_X = 1`, `C_X = 1`, `s = 2`, `C_Y = 1`,
`r₀ = 0`, `ℓ = φ = linearLoss`, and `Θ = {v₀}` (`0 ∉ Θ`), `𝔼[(LO - OO)²]` exceeds any `M`. -/
theorem exists_counterexample_thm_main_without_zero_mem :
    ∀ M : ℝ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (n p : ℕ)
      (γ₀ lam η C c_X C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin p)))
      (ℓ φ : ℝ → ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (Cov : Matrix (Fin p) (Fin p) ℝ)
      (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (Y : Fin n → Ω → ℝ)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      IsProbabilityMeasure P ∧ n = 1 ∧ p = 2 ∧ γ₀ = 1 / 2 ∧ lam = 1 ∧ η = 1 / 2 ∧ C = 1 ∧
      c_X = 1 ∧ C_X = 1 ∧ s = 2 ∧ C_Y = (fun _ ↦ 1) ∧ (n : ℝ) / p ≤ γ₀ ∧ Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p), (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      IsClosed Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ (0 : EuclideanSpace ℝ (Fin p)) ∉ Θ ∧
      ConvexOn ℝ Set.univ r₀ ∧ (∀ β, 0 ≤ r₀ β) ∧ LipschitzWith 0 r₀ ∧ r₀ 0 = 0 ∧
      Measurable (Function.uncurry ℓ) ∧ IsPolyGrowthLoss C s ℓ ∧
      Measurable (Function.uncurry φ) ∧ IsPolyGrowthLoss C s φ ∧
      iIndepFun (fun k : Option (Fin n) ↦
        Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P ∧
      Measurable Y₀ ∧ Measurable X₀ ∧ (∀ j, Measurable (Y j)) ∧ (∀ j, Measurable (X j)) ∧
      (∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P) ∧
      HasLaw X₀ (multivariateGaussian 0 Cov) P ∧ HasBoundedMoments P Y₀ C_Y ∧
      M < ∫ ω, (leaveOneOutRisk φ Y X
          (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
        outOfSampleRisk P φ Y₀ X₀ Y X
          (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P := by
  intro M; let R : ℝ := max M 0 + 2
  have hR_ge2 : 2 ≤ R := by dsimp only [R]; linarith [le_max_right M 0]
  have hR_gt_M : M < R := by dsimp only [R]; linarith [le_max_left M 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := R • EuclideanSpace.single 0 1
  have hv₀_ne0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({v₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.mem_singleton_iff]; intro h0
    have hval : v₀ 0 = 0 := by rw [← h0]; simp
    simp only [v₀, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one] at hval; linarith
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hCov_def, hCov_quad, hlaw0, hiid, hident, hX₀_law, hY₀_mom⟩ := half_id_fin2_setup
  let μ₂ := multivariateGaussian 0 Cov; let P := μ₂.prod μ₂
  refine ⟨_, inferInstance, P, 1, 2, 1 / 2, 1, 1 / 2, 1, 1, 1, 2, fun _ ↦ 1, {v₀}, linearLoss,
    linearLoss, fun _ ↦ 0, Cov, fun _ ↦ 0, Prod.fst, fun _ _ ↦ 0, fun _ ↦ Prod.snd, inferInstance,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by norm_num, hCov_def,
    fun v ↦ by rw [hCov_quad v]; norm_num, isClosed_singleton, convex_singleton v₀,
    Set.singleton_nonempty v₀, hv₀_ne0, convexOn_const 0 convex_univ, fun _ ↦ le_rfl,
    LipschitzWith.const 0, rfl, measurable_uncurry_linearLoss, isPolyGrowthLoss_linearLoss,
    measurable_uncurry_linearLoss, isPolyGrowthLoss_linearLoss, hiid, measurable_const,
    measurable_fst, fun _ ↦ measurable_const, fun _ ↦ measurable_snd, hident, hX₀_law, hY₀_mom, ?_⟩
  have hmem_S : ∀ (S : Finset (Fin 1)) (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      rermMinimizerSubset S ({v₀} : Set (EuclideanSpace ℝ (Fin 2))) linearLoss (fun _ ↦ 0)
        1 (1 / 2) (fun _ ↦ 0) (fun _ ↦ ω.2) = v₀ := fun S ω ↦
    Set.mem_singleton_iff.mp (rermMinimizerSubset_mem S (fun _ ↦ 0) (fun _ ↦ ω.2)
      isClosed_singleton (convex_singleton v₀) (Set.singleton_nonempty v₀) convexOn_linearLoss
      linearLoss_nonneg (fun a ↦ (isPolyGrowthLoss_linearLoss.differentiable a).continuous)
      (convexOn_const 0 convex_univ) (fun _ ↦ le_rfl) continuous_const
      (by norm_num) (by norm_num) (by norm_num))
  have hloss : ∀ z : EuclideanSpace ℝ (Fin 2),
      linearLoss 0 ⟪z, v₀⟫_ℝ = (R ^ 2 / 2) * (z 0) ^ 2 := fun z ↦ by
    rw [linearLoss_def, show ⟪z, v₀⟫_ℝ = R * z 0 by
      simp [v₀, real_inner_smul_right, EuclideanSpace.inner_single_right]]; ring
  have hval : ∫ ω, (leaveOneOutRisk linearLoss (fun _ _ ↦ 0) (fun _ ↦ Prod.snd)
        (fun i ω' ↦ rermMinimizerLeaveOne i {v₀} linearLoss (fun _ ↦ 0) 1 (1 / 2)
          (fun _ ↦ 0) (fun _ ↦ ω'.2)) ω -
      outOfSampleRisk P linearLoss (fun _ ↦ 0) Prod.fst (fun _ _ ↦ 0) (fun _ ↦ Prod.snd)
        (fun ω' ↦ rermMinimizer {v₀} linearLoss (fun _ ↦ 0) 1 (1 / 2)
          (fun _ ↦ 0) (fun _ ↦ ω'.2)) ω) ^ 2 ∂P =
      2 * (R ^ 2 / 2) ^ 2 * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 :=
    integral_lo_sub_oo_sq_prod_one (ν := μ₂) (yOf := fun _ ↦ 0) (xOf := id)
      measurable_const measurable_id (by fun_prop) hlaw0
      (fun ω ↦ by rw [rermMinimizer_eq_subset, hmem_S _ ω]; exact hloss ω.1)
      (fun ω ↦ by rw [rermMinimizerLeaveOne_eq_subset, hmem_S _ ω]; exact hloss ω.2)
  rw [hval]; push_cast
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ R) (by linarith : 0 ≤ R - 2))
    (by nlinarith [sq_nonneg R] : 0 ≤ R ^ 2 + 2 * R + 4)]

/-- **Erratum counterexample for Theorem `\label{thm:main}` (omitted `r₀ 0 = 0`)**: with `0 ∈ Θ`
(`Θ = Set.univ`), `ℓ = 0`, `φ = linearLoss`, and `r₀ β = 2 * R * |β 0 - R|` (`r₀ 0 ≠ 0`), all
stated Assumptions A1–A5 hold with fixed parameters while `𝔼[(LO - OO)²]` exceeds any `M`. -/
theorem exists_counterexample_thm_main_without_r0_zero :
    ∀ M : ℝ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (n p : ℕ)
      (γ₀ lam η C c_X C_X : ℝ) (L : ℝ≥0) (s : ℕ) (C_Y : ℕ → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ φ : ℝ → ℝ → ℝ)
      (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (Cov : Matrix (Fin p) (Fin p) ℝ)
      (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (Y : Fin n → Ω → ℝ)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      IsProbabilityMeasure P ∧ n = 1 ∧ p = 2 ∧ γ₀ = 1 / 2 ∧ lam = 1 ∧ η = 1 / 2 ∧ C = 1 ∧
      c_X = 1 ∧ C_X = 1 ∧ s = 2 ∧ C_Y = (fun _ ↦ 1) ∧ (n : ℝ) / p ≤ γ₀ ∧ Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p), (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      IsClosed Θ ∧ Convex ℝ Θ ∧ (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ ∧
      ConvexOn ℝ Set.univ r₀ ∧ (∀ β, 0 ≤ r₀ β) ∧ LipschitzWith L r₀ ∧ r₀ 0 ≠ 0 ∧
      Measurable (Function.uncurry ℓ) ∧ IsPolyGrowthLoss C s ℓ ∧
      Measurable (Function.uncurry φ) ∧ IsPolyGrowthLoss C s φ ∧
      iIndepFun (fun k : Option (Fin n) ↦
        Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P ∧
      Measurable Y₀ ∧ Measurable X₀ ∧ (∀ j, Measurable (Y j)) ∧ (∀ j, Measurable (X j)) ∧
      (∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P) ∧
      HasLaw X₀ (multivariateGaussian 0 Cov) P ∧ HasBoundedMoments P Y₀ C_Y ∧
      M < ∫ ω, (leaveOneOutRisk φ Y X
          (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
        outOfSampleRisk P φ Y₀ X₀ Y X
          (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P := by
  intro M; let R : ℝ := max M 0 + 2
  have hR_ge2 : 2 ≤ R := by dsimp only [R]; linarith [le_max_right M 0]
  have hR_pos : 0 < R := by linarith
  have hR_gt_M : M < R := by dsimp only [R]; linarith [le_max_left M 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := R • EuclideanSpace.single 0 1
  have hv₀_0 : v₀ 0 = R := by simp [v₀]
  have hv₀_norm : ‖v₀‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one]
  let r₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun β ↦ 2 * R * |β 0 - R|
  have hr₀_conv : ConvexOn ℝ Set.univ r₀ := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • β₁ + b • β₂) 0 - R = a * (β₁ 0 - R) + b * (β₂ 0 - R) := by
      have : (a • β₁ + b • β₂) 0 = a * β₁ 0 + b * β₂ 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
      nlinarith
    have habs : |(a • β₁ + b • β₂) 0 - R| ≤ a * |β₁ 0 - R| + b * |β₂ 0 - R| := by
      rw [hlin]; simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * (β₁ 0 - R)) (b * (β₂ 0 - R))
    simpa only [r₀, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (2 * R)] using
      mul_le_mul_of_nonneg_left habs (by linarith : 0 ≤ 2 * R)
  have hr₀_lip : LipschitzWith (2 * R).toNNReal r₀ := by
    rw [lipschitzWith_iff_dist_le_mul]; intro β₁ β₂
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
    have h1 : |r₀ β₁ - r₀ β₂| = 2 * R * |(|β₁ 0 - R| - |β₂ 0 - R|)| := by
      dsimp only [r₀]; rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    have h2 : |(|β₁ 0 - R| - |β₂ 0 - R|)| ≤ |β₁ 0 - β₂ 0| := by
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (β₁ 0 - R) (β₂ 0 - R)
    have h3 : |β₁ 0 - β₂ 0| ≤ ‖β₁ - β₂‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (β₁ - β₂) (0 : Fin 2)
    exact h1.le.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith))
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hCov_def, hCov_quad, hlaw0, hiid, hident, hX₀_law, hY₀_mom⟩ := half_id_fin2_setup
  let μ₂ := multivariateGaussian 0 Cov; let P := μ₂.prod μ₂
  refine ⟨_, inferInstance, P, 1, 2, 1 / 2, 1, 1 / 2, 1, 1, 1, (2 * R).toNNReal, 2, fun _ ↦ 1,
    Set.univ, fun _ _ ↦ 0, linearLoss, r₀, Cov, fun _ ↦ 0, Prod.fst, fun _ _ ↦ 0,
    fun _ ↦ Prod.snd, inferInstance, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, hCov_def, fun v ↦ by rw [hCov_quad v]; norm_num, isClosed_univ, convex_univ,
    Set.mem_univ 0, hr₀_conv, fun _ ↦ mul_nonneg (by linarith) (abs_nonneg _), hr₀_lip,
    by dsimp only [r₀]; simp [abs_of_pos hR_pos, hR_pos.ne'], measurable_const,
    isPolyGrowthLoss_zero_const zero_lt_one, measurable_uncurry_linearLoss,
    isPolyGrowthLoss_linearLoss, hiid, measurable_const, measurable_fst, fun _ ↦ measurable_const,
    fun _ ↦ measurable_snd, hident, hX₀_law, hY₀_mom, ?_⟩
  have hmin_S : ∀ (S : Finset (Fin 1)) (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      rermMinimizerSubset S (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ _ ↦ 0) r₀
        1 (1 / 2) (fun _ ↦ 0) (fun _ ↦ ω.2) = v₀ := fun S ω ↦ by
    refine rermMinimizerSubset_unique S convex_univ
      (isPolyGrowthLoss_zero_const zero_lt_one).convexOn hr₀_conv
      (by norm_num) (by norm_num) (by norm_num) (Set.mem_univ v₀) fun β _ ↦ ?_
    change rermObjectiveSubset S (fun _ _ ↦ 0) r₀ 1 (1 / 2) (fun _ ↦ 0) (fun _ ↦ ω.2) v₀ ≤
      rermObjectiveSubset S (fun _ _ ↦ 0) r₀ 1 (1 / 2) (fun _ ↦ 0) (fun _ ↦ ω.2) β
    simp only [rermObjectiveSubset_def, Finset.sum_const_zero, zero_add, one_mul]
    have hv₀_val : (1 - 1 / 2 : ℝ) * r₀ v₀ + (1 / 2 : ℝ) * ‖v₀‖ ^ 2 = R ^ 2 / 2 := by
      dsimp only [r₀]; rw [hv₀_0, hv₀_norm, sub_self, abs_zero]; ring
    have hβ0_sq : (β 0) ^ 2 ≤ ‖β‖ ^ 2 := by
      have h0 : |β 0| ≤ ‖β‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le β (0 : Fin 2)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
    rw [hv₀_val, show (1 - 1 / 2 : ℝ) * r₀ β = R * |β 0 - R| by dsimp only [r₀]; ring]
    rcases le_or_gt (β 0) R with hle | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; nlinarith [sq_nonneg (β 0 - R)]
    · nlinarith [mul_nonneg hR_pos.le (abs_nonneg (β 0 - R)), show R ^ 2 ≤ (β 0) ^ 2 by nlinarith]
  have hloss : ∀ z : EuclideanSpace ℝ (Fin 2),
      linearLoss 0 ⟪z, v₀⟫_ℝ = (R ^ 2 / 2) * (z 0) ^ 2 := fun z ↦ by
    rw [linearLoss_def, show ⟪z, v₀⟫_ℝ = R * z 0 by
      simp [v₀, real_inner_smul_right, EuclideanSpace.inner_single_right]]; ring
  have hval : ∫ ω, (leaveOneOutRisk linearLoss (fun _ _ ↦ 0) (fun _ ↦ Prod.snd)
        (fun i ω' ↦ rermMinimizerLeaveOne i Set.univ (fun _ _ ↦ 0) r₀ 1 (1 / 2)
          (fun _ ↦ 0) (fun _ ↦ ω'.2)) ω -
      outOfSampleRisk P linearLoss (fun _ ↦ 0) Prod.fst (fun _ _ ↦ 0) (fun _ ↦ Prod.snd)
        (fun ω' ↦ rermMinimizer Set.univ (fun _ _ ↦ 0) r₀ 1 (1 / 2)
          (fun _ ↦ 0) (fun _ ↦ ω'.2)) ω) ^ 2 ∂P =
      2 * (R ^ 2 / 2) ^ 2 * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 :=
    integral_lo_sub_oo_sq_prod_one (ν := μ₂) (yOf := fun _ ↦ 0) (xOf := id)
      measurable_const measurable_id (by fun_prop) hlaw0
      (fun ω ↦ by rw [rermMinimizer_eq_subset, hmin_S _ ω]; exact hloss ω.1)
      (fun ω ↦ by rw [rermMinimizerLeaveOne_eq_subset, hmin_S _ ω]; exact hloss ω.2)
  rw [hval]; push_cast
  nlinarith [mul_nonneg (mul_nonneg hR_pos.le (by linarith : 0 ≤ R - 2))
    (by nlinarith [sq_nonneg R] : 0 ≤ R ^ 2 + 2 * R + 4)]

/-- **Erratum counterexample for Theorem `\label{thm:main}` (omitted dependence of `C_v` on `C`)**:
with fixed `(n, p, γ₀, lam, η, c_X, C_X, s, C_Y)`, `Θ = Set.univ`, `r₀ = 0`, `ℓ = 0`, and
`φ y z = K * linearLoss y z` (`IsPolyGrowthLoss K 2 φ`), `𝔼[(LO - OO)²] = K² / 2 > M`. -/
theorem exists_counterexample_thm_main_missing_C :
    ∀ M : ℝ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (n p : ℕ)
      (γ₀ lam η C c_X C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin p)))
      (ℓ φ : ℝ → ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (Cov : Matrix (Fin p) (Fin p) ℝ)
      (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (Y : Fin n → Ω → ℝ)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      IsProbabilityMeasure P ∧ n = 1 ∧ p = 2 ∧ γ₀ = 1 / 2 ∧ lam = 1 ∧ η = 1 / 2 ∧
      c_X = 1 ∧ C_X = 1 ∧ s = 2 ∧
      C_Y = (fun m : ℕ ↦ (1 + 1 * (0 : ℝ) ^ 2) ^ ((m : ℝ) / 2) *
        (2 ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi)) ∧
      (n : ℝ) / p ≤ γ₀ ∧ Cov.PosDef ∧
      (∀ v : EuclideanSpace ℝ (Fin p), (c_X / p) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2) ∧
      IsClosed Θ ∧ Convex ℝ Θ ∧ (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ ∧
      ConvexOn ℝ Set.univ r₀ ∧ (∀ β, 0 ≤ r₀ β) ∧ LipschitzWith 0 r₀ ∧ r₀ 0 = 0 ∧
      Measurable (Function.uncurry ℓ) ∧ IsPolyGrowthLoss C s ℓ ∧
      Measurable (Function.uncurry φ) ∧ IsPolyGrowthLoss C s φ ∧
      iIndepFun (fun k : Option (Fin n) ↦
        Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P ∧
      Measurable Y₀ ∧ Measurable X₀ ∧ (∀ j, Measurable (Y j)) ∧ (∀ j, Measurable (X j)) ∧
      (∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P) ∧
      HasLaw X₀ (multivariateGaussian 0 Cov) P ∧ HasBoundedMoments P Y₀ C_Y ∧
      M < ∫ ω, (leaveOneOutRisk φ Y X
          (fun i ω' ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
        outOfSampleRisk P φ Y₀ X₀ Y X
          (fun ω' ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P := by
  intro M; let K : ℝ := max M 0 + 2
  have hK_ge2 : 2 ≤ K := by dsimp only [K]; linarith [le_max_right M 0]
  have hK_pos : 0 < K := by linarith
  have hK_gt_M : M < K := by dsimp only [K]; linarith [le_max_left M 0]
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hCov_def, hCov_quad, _, _, _, _, _⟩ := half_id_fin2_setup
  let μ_Y : Measure ℝ := gaussianReal 0 1
  let μ_X : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Cov
  let ν := μ_Y.prod μ_X
  let Ω := (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2))
  let P : Measure Ω := ν.prod ν
  let Y₀ : Ω → ℝ := fun ω ↦ ω.1.1; let X₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.2
  let Y : Fin 1 → Ω → ℝ := fun _ ω ↦ ω.2.1
  let X : Fin 1 → Ω → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω.2.2
  let ℓ : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let φ : ℝ → ℝ → ℝ := fun y z ↦ K * linearLoss y z
  have hφ_growth : IsPolyGrowthLoss K 2 φ := by
    refine ⟨hK_pos, fun y z ↦ mul_nonneg hK_pos.le (linearLoss_nonneg y z),
      fun y ↦ (convexOn_linearLoss y).smul hK_pos.le, fun y ↦ ?_, fun y z ↦ ?_⟩
    · have hd : ∀ z, HasDerivAt (φ y) (K * deriv (linearLoss y) z) z := fun z ↦
        ((isPolyGrowthLoss_linearLoss.differentiable y z).hasDerivAt).const_mul K
      exact ⟨fun z ↦ (hd z).differentiableAt, by
        rw [show deriv (φ y) = fun z ↦ K * deriv (linearLoss y) z from funext fun z ↦ (hd z).deriv]
        exact continuous_const.mul (isPolyGrowthLoss_linearLoss.continuous_deriv y)⟩
    · have hd_z : deriv (φ y) z = K * deriv (linearLoss y) z :=
        (((isPolyGrowthLoss_linearLoss.differentiable y z).hasDerivAt).const_mul K).deriv
      refine ⟨?_, ?_⟩
      · rw [abs_mul, abs_of_pos hK_pos]; exact mul_le_mul_of_nonneg_left
          ((isPolyGrowthLoss_linearLoss.abs_le y z).trans_eq (one_mul _)) hK_pos.le
      · rw [hd_z, abs_mul, abs_of_pos hK_pos]; exact mul_le_mul_of_nonneg_left
          ((isPolyGrowthLoss_linearLoss.abs_deriv_le y z).trans_eq (one_mul _)) hK_pos.le
  have hMP_fst_Ω := measurePreserving_fst (μ := ν) (ν := ν)
  have hMP_snd_Ω := measurePreserving_snd (μ := ν) (ν := ν)
  have hY₀_law : HasLaw Y₀ (gaussianReal 0 ⟨1 + 0, by norm_num⟩) P :=
    ⟨(measurable_fst.comp measurable_fst).aemeasurable, ((measurePreserving_fst (μ := μ_Y)
      (ν := μ_X)).comp hMP_fst_Ω).map_eq.trans (congrArg (gaussianReal 0)
        (by ext; exact (add_zero 1).symm))⟩
  have hX₀_law : HasLaw X₀ μ_X P := ⟨(measurable_snd.comp measurable_fst).aemeasurable,
    ((measurePreserving_snd (μ := μ_Y) (ν := μ_X)).comp hMP_fst_Ω).map_eq⟩
  have hY₀_mom := hasBoundedMoments_linear_gaussian (σ_sq := 1) (v := 0) (C_X := 1) (ξ := 0)
    zero_le_one le_rfl hY₀_law (by norm_num)
  refine ⟨Ω, inferInstance, P, 1, 2, 1 / 2, 1, 1 / 2, K, 1, 1, 2, _, Set.univ, ℓ, φ, fun _ ↦ 0,
    Cov, Y₀, X₀, Y, X, inferInstance, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, hCov_def, fun v ↦ by rw [hCov_quad v]; norm_num, isClosed_univ, convex_univ,
    Set.mem_univ 0, convexOn_const 0 convex_univ, fun _ ↦ le_rfl, LipschitzWith.const 0, rfl,
    measurable_const, isPolyGrowthLoss_zero_const hK_pos,
    measurable_const.mul measurable_uncurry_linearLoss, hφ_growth,
    iIndepFun_option_fin_one_prod (ν := ν) measurable_id,
    measurable_fst.comp measurable_fst, measurable_snd.comp measurable_fst,
    fun _ ↦ measurable_fst.comp measurable_snd, fun _ ↦ measurable_snd.comp measurable_snd,
    fun _ ↦ ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
      hMP_snd_Ω.map_eq.trans hMP_fst_Ω.map_eq.symm⟩, hX₀_law, hY₀_mom, ?_⟩
  have hmin0 : ∀ (S : Finset (Fin 1)) (ω : Ω), rermMinimizerSubset S
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ℓ (fun _ ↦ 0) 1 (1 / 2)
      (fun j ↦ Y j ω) (fun j ↦ X j ω) = 0 := fun S ω ↦ by
    refine rermMinimizerSubset_unique S convex_univ (isPolyGrowthLoss_zero_const hK_pos).convexOn
      (convexOn_const 0 convex_univ) (by norm_num) (by norm_num) (by norm_num) (Set.mem_univ 0)
      fun β _ ↦ ?_
    change rermObjectiveSubset S ℓ (fun _ ↦ 0) 1 (1 / 2) (fun j ↦ Y j ω) (fun j ↦ X j ω) 0 ≤
      rermObjectiveSubset S ℓ (fun _ ↦ 0) 1 (1 / 2) (fun j ↦ Y j ω) (fun j ↦ X j ω) β
    simp only [rermObjectiveSubset_def, ℓ, Finset.sum_const_zero, zero_add, mul_zero, norm_zero]
    linarith [sq_nonneg ‖β‖]
  have hlaw_q1 : HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (gaussianReal 0 1) ν :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μ_Y) (ν := μ_X)).map_eq⟩
  have hval : ∫ ω : Ω, (leaveOneOutRisk φ Y X (fun i ω' ↦ rermMinimizerLeaveOne i Set.univ ℓ
        (fun _ ↦ 0) 1 (1 / 2) (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω - outOfSampleRisk P φ Y₀ X₀ Y X
        (fun ω' ↦ rermMinimizer Set.univ ℓ (fun _ ↦ 0) 1 (1 / 2)
          (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P = 2 * (K / 2) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ 2 :=
    integral_lo_sub_oo_sq_prod_one (ν := ν) (yOf := Prod.fst) (xOf := Prod.snd)
      measurable_fst measurable_snd measurable_fst hlaw_q1
      (fun ω ↦ by rw [rermMinimizer_eq_subset, hmin0 _ ω, inner_zero_right]; dsimp only [φ]
                  rw [linearLoss_def]; ring)
      (fun ω ↦ by rw [rermMinimizerLeaveOne_eq_subset, hmin0 _ ω, inner_zero_right]; dsimp only [φ]
                  rw [linearLoss_def]; ring)
  rw [hval]; push_cast; nlinarith

/-- **Erratum counterexample for the Appendix C.2 intermediate Poisson display inequality**:
at `y = 1` and `z = -4`, `|y * log(log 2 + |z|)| < |y * log(log(1 + exp z))|`. -/
theorem exists_counterexample_poisson_intermediate_log_bound :
    ∃ (y : ℕ) (z : ℝ), |(y : ℝ) * Real.log (Real.log 2 + |z|)| <
      |(y : ℝ) * Real.log (Real.log (1 + Real.exp z))| := by
  refine ⟨1, -4, ?_⟩
  simp only [Nat.cast_one, one_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp2_gt5 : (5 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    have hval : (∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (Nat.factorial k : ℝ)) = 19 / 3 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  have hlhs_pos : 0 < Real.log (Real.log 2 + 4) := Real.log_pos (by linarith)
  have hlhs_lt2 : Real.log (Real.log 2 + 4) < 2 :=
    (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith)
  have hsoft_pos : 0 < Real.log (1 + Real.exp (-4)) :=
    Real.log_pos (by linarith [Real.exp_pos (-4)])
  have hsoft_lt : Real.log (1 + Real.exp (-4)) < Real.exp (-2) :=
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-4))] :
      Real.log (1 + Real.exp (-4)) ≤ Real.exp (-4)).trans_lt (Real.exp_lt_exp.mpr (by norm_num))
  have hrhs_lt_neg2 : Real.log (Real.log (1 + Real.exp (-4))) < -2 := by
    simpa [Real.log_exp] using Real.log_lt_log hsoft_pos hsoft_lt
  rw [abs_of_pos hlhs_pos, abs_of_neg (by linarith)]; linarith

end ErrataCounterexamples

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

section JointNonVacuity

private lemma not_differentiableAt_lassoPenalty_zero {p : ℕ} (hp : 1 ≤ p) :
    ¬ DifferentiableAt ℝ (lassoPenalty (p := p)) 0 := by
  intro hd; let i₀ : Fin p := ⟨0, hp⟩; let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
  have hd0 : DifferentiableAt ℝ (lassoPenalty (p := p)) ((0 : ℝ) • e₀) := by
    simpa only [zero_smul] using hd
  have hcomp : DifferentiableAt ℝ ((lassoPenalty (p := p)) ∘ fun t : ℝ ↦ t • e₀) 0 :=
    DifferentiableAt.comp (0 : ℝ) hd0 (differentiableAt_id.smul_const e₀)
  have heq_abs : ((lassoPenalty (p := p)) ∘ fun t : ℝ ↦ t • e₀) = (abs : ℝ → ℝ) := by
    ext t; rw [Function.comp_apply, lassoPenalty_def]
    have hterm : ∀ j : Fin p, |(t • e₀) j| = if j = i₀ then |t| else 0 := fun j ↦ by
      simp only [e₀, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hterm]; simp
  rw [heq_abs] at hcomp; have hslope := hcomp.hasDerivAt.tendsto_slope_zero
  have hinv := (tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hpos_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
      (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
  have hneg_seq : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hinv.neg)
      (Eventually.of_forall fun _ ↦ neg_ne_zero.mpr (inv_ne_zero (by positivity)))
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (deriv (abs : ℝ → ℝ) 0)) :=
    (hslope.comp hpos_seq).congr fun k ↦ by
      have hk : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [Function.comp_def, smul_eq_mul]
      rw [zero_add, abs_zero, sub_zero, abs_of_pos hk, inv_mul_cancel₀ hk.ne']
  have hlim2 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (deriv (abs : ℝ → ℝ) 0)) :=
    (hslope.comp hneg_seq).congr fun k ↦ by
      have hk : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [Function.comp_def, smul_eq_mul]
      rw [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos hk]; field_simp [hk.ne']
  linarith [tendsto_nhds_unique hlim1 tendsto_const_nhds,
    tendsto_nhds_unique hlim2 tendsto_const_nhds]

/-- **Intended-domain joint non-vacuity witness**: for every `n ≥ 2` and `p ≥ 2`, exhibits a
Gaussian linear regression model `Y_k = ⟪X_k, β_star⟫_ℝ + ε_k` (`‖β_star‖ = 1`, `X_k ∼ N(0, p⁻¹ I)`,
`ε_k ∼ N(0, 1)`) where `lassoPenalty` is non-differentiable at `0`, every hypothesis of Theorem
`\label{thm:main}` holds simultaneously, and the `O(1 / n)` LOO risk bound holds. -/
theorem exists_lasso_linearRegression_satisfying_thm_main (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    let Cov : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (β_star : EuclideanSpace ℝ (Fin p)) (C_Y : ℕ → ℝ) (ε₀ : Ω → ℝ) (ε : Fin n → Ω → ℝ)
      (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) (Y : Fin n → Ω → ℝ)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      IsProbabilityMeasure P ∧ ‖β_star‖ = 1 ∧ ¬ DifferentiableAt ℝ (lassoPenalty (p := p)) 0 ∧
      (∀ ω, Y₀ ω = ⟪X₀ ω, β_star⟫_ℝ + ε₀ ω) ∧ (∀ j ω, Y j ω = ⟪X j ω, β_star⟫_ℝ + ε j ω) ∧
      HasLaw ε₀ (gaussianReal 0 1) P ∧ (X₀ ⟂ᵢ[P] ε₀) ∧ 1 ≤ n ∧ 1 ≤ p ∧ 0 < (n : ℝ) / p ∧
      Cov.PosDef ∧ (∀ v : EuclideanSpace ℝ (Fin p),
        (1 / (p : ℝ)) * ‖v‖ ^ 2 ≤ ⟪v, Cov.toEuclideanLin v⟫_ℝ ∧
        ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (1 / (p : ℝ)) * ‖v‖ ^ 2) ∧
      IsClosed (Set.univ : Set (EuclideanSpace ℝ (Fin p))) ∧
      Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin p))) ∧
      (0 : EuclideanSpace ℝ (Fin p)) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin p))) ∧
      ConvexOn ℝ Set.univ (lassoPenalty (p := p)) ∧ (∀ β, 0 ≤ lassoPenalty (p := p) β) ∧
      LipschitzWith ⟨Real.sqrt p, Real.sqrt_nonneg p⟩ (lassoPenalty (p := p)) ∧
      lassoPenalty (0 : EuclideanSpace ℝ (Fin p)) = 0 ∧
      Measurable (Function.uncurry linearLoss) ∧ IsPolyGrowthLoss 1 2 linearLoss ∧
      iIndepFun (fun k : Option (Fin n) ↦
        Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P ∧
      Measurable Y₀ ∧ Measurable X₀ ∧ (∀ j, Measurable (Y j)) ∧ (∀ j, Measurable (X j)) ∧
      (∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P) ∧
      HasLaw X₀ (multivariateGaussian 0 Cov) P ∧ HasBoundedMoments P Y₀ C_Y ∧
      ∫ ω, (leaveOneOutRisk linearLoss Y X
          (fun i ω' ↦ rermMinimizerLeaveOne i Set.univ linearLoss (lassoPenalty (p := p))
            1 (1 / 2) (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω -
        outOfSampleRisk P linearLoss Y₀ X₀ Y X
          (fun ω' ↦ rermMinimizer Set.univ linearLoss (lassoPenalty (p := p))
            1 (1 / 2) (fun j ↦ Y j ω') (fun j ↦ X j ω')) ω) ^ 2 ∂P ≤
        cvConst ((n : ℝ) / p) 1 (1 / 2) 1 1 2 C_Y / n := by
  intro Cov; have hn1 : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  have hCov_def : Cov.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hp_pos)
  have hCov_quad : ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, Cov.toEuclideanLin v⟫_ℝ = (1 / (p : ℝ)) * ‖v‖ ^ 2 := fun v ↦ by
    rw [show Cov.toEuclideanLin v = (p : ℝ)⁻¹ • v by simp [Cov, map_smul],
      real_inner_smul_right, real_inner_self_eq_norm_sq, one_div]
  let β_star : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp1⟩ 1
  have hβ_norm : ‖β_star‖ = 1 := by simp [β_star, EuclideanSpace.single, PiLp.norm_single]
  let μ_ε : Measure ℝ := gaussianReal 0 1
  let μ_X : Measure (EuclideanSpace ℝ (Fin p)) := multivariateGaussian 0 Cov
  let ν := μ_ε.prod μ_X; let Ω := Option (Fin n) → ℝ × EuclideanSpace ℝ (Fin p)
  let P : Measure Ω := Measure.pi (fun _ : Option (Fin n) ↦ ν)
  let T : ℝ × EuclideanSpace ℝ (Fin p) → ℝ × EuclideanSpace ℝ (Fin p) :=
    fun q ↦ (⟪q.2, β_star⟫_ℝ + q.1, q.2)
  have hT_meas : Measurable T := (((continuous_id.inner continuous_const).measurable.comp
    measurable_snd).add measurable_fst).prodMk measurable_snd
  let ε₀ : Ω → ℝ := fun ω ↦ (ω none).1; let ε : Fin n → Ω → ℝ := fun j ω ↦ (ω (some j)).1
  let X₀ : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ (ω none).2
  let X : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun j ω ↦ (ω (some j)).2
  let Y₀ : Ω → ℝ := fun ω ↦ ⟪X₀ ω, β_star⟫_ℝ + ε₀ ω
  let Y : Fin n → Ω → ℝ := fun j ω ↦ ⟪X j ω, β_star⟫_ℝ + ε j ω
  have hMP_eval : ∀ k : Option (Fin n), MeasurePreserving (Function.eval k) P ν :=
    fun k ↦ measurePreserving_eval (μ := fun _ : Option (Fin n) ↦ ν) k
  have hε₀_meas : Measurable ε₀ := measurable_fst.comp (measurable_pi_apply none)
  have hX₀_meas : Measurable X₀ := measurable_snd.comp (measurable_pi_apply none)
  have hY₀_meas : Measurable Y₀ :=
    ((continuous_id.inner continuous_const).measurable.comp hX₀_meas).add hε₀_meas
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ measurable_snd.comp (measurable_pi_apply (some j))
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦
    ((continuous_id.inner continuous_const).measurable.comp (hX_meas j)).add
      (measurable_fst.comp (measurable_pi_apply (some j)))
  have hε₀_law : HasLaw ε₀ μ_ε P := ⟨hε₀_meas.aemeasurable,
    ((measurePreserving_fst (μ := μ_ε) (ν := μ_X)).comp (hMP_eval none)).map_eq⟩
  have hX₀_law : HasLaw X₀ μ_X P := ⟨hX₀_meas.aemeasurable,
    ((measurePreserving_snd (μ := μ_ε) (ν := μ_X)).comp (hMP_eval none)).map_eq⟩
  have hind_X₀_ε₀ : X₀ ⟂ᵢ[P] ε₀ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₀_meas.aemeasurable hε₀_meas.aemeasurable,
      hX₀_law.map_eq, hε₀_law.map_eq,
      show (fun ω : Ω ↦ (X₀ ω, ε₀ ω)) = Prod.swap ∘ Function.eval none from rfl,
      ← Measure.map_map measurable_swap (measurable_pi_apply none), (hMP_eval none).map_eq]
    exact Measure.prod_swap
  have hind_proj_ε₀ : (fun ω ↦ ⟪X₀ ω, β_star⟫_ℝ) ⟂ᵢ[P] ε₀ :=
    hind_X₀_ε₀.comp (continuous_id.inner continuous_const).measurable measurable_id
  have hproj_law := hasLaw_inner_of_hasLaw_multivariateGaussian hCov_def.posSemidef hX₀_law β_star
  let v_sig : ℝ := ⟪β_star, Cov.toEuclideanLin β_star⟫_ℝ
  have hv_sig_nn : 0 ≤ v_sig :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hCov_def.posSemidef).inner_nonneg_right β_star
  have hv_sig_le : v_sig ≤ 1 * (1 : ℝ) ^ 2 := by
    rw [show v_sig = (1 / (p : ℝ)) * ‖β_star‖ ^ 2 from hCov_quad β_star, hβ_norm]
    simpa using inv_le_one_of_one_le₀ (by exact_mod_cast hp1 : (1 : ℝ) ≤ p)
  have hY₀_law : HasLaw Y₀ (gaussianReal 0 ⟨1 + v_sig, add_nonneg zero_le_one hv_sig_nn⟩) P :=
    ⟨hY₀_meas.aemeasurable, (gaussianReal_add_gaussianReal_of_indepFun hind_proj_ε₀ hproj_law
      hε₀_law).trans (congrArg₂ gaussianReal (add_zero 0) (by ext; exact add_comm v_sig 1))⟩
  have hY₀_mom := hasBoundedMoments_linear_gaussian (σ_sq := 1) (v := v_sig) (C_X := 1) (ξ := 1)
    zero_le_one hv_sig_nn hY₀_law hv_sig_le
  have hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P := by
    rw [show (fun k : Option (Fin n) ↦
        Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) =
        fun k ω ↦ T (ω k) by funext k; funext ω; cases k <;> rfl]
    exact iIndepFun_pi (μ := fun _ : Option (Fin n) ↦ ν) (fun _ ↦ hT_meas.aemeasurable)
  have hident : ∀ j : Fin n,
      IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P := fun j ↦ by
    refine ⟨(hT_meas.comp (measurable_pi_apply (some j))).aemeasurable,
      (hT_meas.comp (measurable_pi_apply none)).aemeasurable, ?_⟩
    change P.map (T ∘ Function.eval (some j)) = P.map (T ∘ Function.eval none)
    rw [← Measure.map_map hT_meas (measurable_pi_apply (some j)),
      ← Measure.map_map hT_meas (measurable_pi_apply none),
      (hMP_eval (some j)).map_eq, (hMP_eval none).map_eq]
  have hmain := integral_leaveOneOutRisk_sub_outOfSampleRisk_sq_le_of_lipschitz
    hn1 hp1 (div_pos hn_pos hp_pos) le_rfl zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    isClosed_univ convex_univ (Set.mem_univ 0)
    (convexOn_lassoPenalty p) lassoPenalty_nonneg (lipschitzWith_lassoPenalty p) lassoPenalty_zero
    measurable_uncurry_linearLoss isPolyGrowthLoss_linearLoss
    measurable_uncurry_linearLoss isPolyGrowthLoss_linearLoss
    hCov_def zero_le_one (fun v ↦ (hCov_quad v).le)
    hiid hY₀_meas hX₀_meas hY_meas hX_meas hident hX₀_law hY₀_mom
  exact ⟨Ω, inferInstance, P, β_star, _, ε₀, ε, Y₀, X₀, Y, X, inferInstance, hβ_norm,
    not_differentiableAt_lassoPenalty_zero hp1, fun _ ↦ rfl, fun _ _ ↦ rfl, hε₀_law, hind_X₀_ε₀,
    hn1, hp1, div_pos hn_pos hp_pos, hCov_def, fun v ↦ ⟨(hCov_quad v).ge, (hCov_quad v).le⟩,
    isClosed_univ, convex_univ, Set.mem_univ 0, convexOn_lassoPenalty p, lassoPenalty_nonneg,
    lipschitzWith_lassoPenalty p, lassoPenalty_zero, measurable_uncurry_linearLoss,
    isPolyGrowthLoss_linearLoss, hiid, hY₀_meas, hX₀_meas, hY_meas, hX_meas, hident, hX₀_law,
    hY₀_mom, hmain⟩

end JointNonVacuity

end Papers.arxiv_2402_08543
