module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, Claudia Totzeck,
   "Localized KBO with genetic dynamics for multi-modal optimization", arXiv:2411.04840,
   https://arxiv.org/abs/2411.04840. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.Benchmarks
public import Papers.arxiv_2411_04840.LocalizedModel

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Diffusion Operators, Localized Binary Interactions, and Unlogged Laplace Counterexamples

Lean 4 formalization of Section 2.1 (Equations (2.8)–(2.10), Remark 1) and the Laplace discrepancy
counterexamples on the validation hypercube $[-10, 10]^d$ of Federica Ferrarese and Claudia
Totzeck, *Localized KBO with genetic dynamics for multi-modal optimization* (`arXiv:2411.04840v1`),
inside `namespace Papers.arxiv_2411_04840`.

## Main declarations

- `Papers.arxiv_2411_04840.benchmarkCube`, `uniformCubeDensity`,
  `integral_uniformCubeDensity`, `tendsto_unlogged_laplace_norm_sq_add_one_zero`,
  `not_tendsto_unlogged_laplace_norm_sq_add_one`,
  `tendsto_unlogged_laplace_rastriginNormalized_atBot`,
  `not_tendsto_unlogged_laplace_rastriginNormalized`.
- `Papers.arxiv_2411_04840.isotropicDiffusionMatrix`, `isotropicDiffusion`,
  `anisotropicDiffusionMatrix`, `anisotropicDiffusion`, `nearestLeaderBall`,
  `localizedBinaryUpdate`, `dist_localizedBinaryUpdate_false_true_zero_noise`,
  `dist_localizedBinaryUpdate_false_true_lt`, `norm_isotropicDiffusion_eq_dist_mul_norm`,
  `clusterConsensus_congr_on_leaderCluster`, `localizedBinaryUpdate_true_eq_of_eq_on_leaderCluster`.

## Source correspondence

- Section 2.1 (Equation (2.7)) and Section 6 (Equation (6.2)): `benchmarkCube`,
  `uniformCubeDensity`, `tendsto_unlogged_laplace_norm_sq_add_one_zero`,
  `not_tendsto_unlogged_laplace_norm_sq_add_one`,
  `tendsto_unlogged_laplace_rastriginNormalized_atBot`,
  `not_tendsto_unlogged_laplace_rastriginNormalized`.
- Section 2.1 (Equations (2.8)–(2.10), Remark 1): `isotropicDiffusion`, `anisotropicDiffusion`,
  `nearestLeaderBall`, `localizedBinaryUpdate`, and their follower/leader regime and contraction
  properties.
-/

@[expose] public section

namespace Papers.arxiv_2411_04840

open Filter Function MeasureTheory Set WithLp
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Hypercube Probability Density and Unlogged Laplace Discrepancies -/
section LaplaceCounterexamples
/-- Validation hypercube $[-10, 10]^d$ in `EuclideanSpace ℝ (Fin d)` for initial agent sampling. -/
def benchmarkCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Icc (-10 : ℝ) 10}
lemma benchmarkCube_def (d : ℕ) :
    benchmarkCube d = {x | ∀ i : Fin d, x.ofLp i ∈ Icc (-10 : ℝ) 10} := rfl
private lemma benchmarkCube_eq_preimage (d : ℕ) :
    benchmarkCube d = ofLp ⁻¹' Icc (fun _ : Fin d ↦ (-10 : ℝ)) (fun _ : Fin d ↦ 10) := by
  ext x; simp [benchmarkCube_def, mem_Icc, Pi.le_def, forall_and]
@[simp] theorem zero_mem_benchmarkCube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ benchmarkCube d := fun i ↦ by
  simp only [ofLp_zero, Pi.zero_apply, mem_Icc]; norm_num
/-- Measurability of `benchmarkCube d`. -/
theorem measurableSet_benchmarkCube (d : ℕ) : MeasurableSet (benchmarkCube d) := by
  rw [benchmarkCube_eq_preimage]
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable measurableSet_Icc
private lemma volume_benchmarkCube (d : ℕ) :
    volume (benchmarkCube d) = ENNReal.ofReal (20 ^ d) := by
  rw [benchmarkCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have h20 : ((10 : ℝ) - -10) = 20 := by norm_num
  simp [h20, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 20)]

/-- Uniform probability density $20^{-d}\,\mathbf{1}_{[-10, 10]^d}$ on `benchmarkCube d`. -/
noncomputable def uniformCubeDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (benchmarkCube d).indicator (fun _ ↦ (20 : ℝ)⁻¹ ^ d) x
lemma uniformCubeDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    uniformCubeDensity d x = (benchmarkCube d).indicator (fun _ ↦ (20 : ℝ)⁻¹ ^ d) x := rfl
/-- Pointwise nonnegativity of `uniformCubeDensity d`. -/
theorem uniformCubeDensity_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ uniformCubeDensity d x := indicator_nonneg (fun _ _ ↦ by positivity) x
@[simp, grind =] theorem support_uniformCubeDensity (d : ℕ) :
    Function.support (uniformCubeDensity d) = benchmarkCube d := by
  ext x; simp [uniformCubeDensity_def]
/-- Integrability of `uniformCubeDensity d` over `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_uniformCubeDensity (d : ℕ) : Integrable (uniformCubeDensity d) := by
  rw [funext (uniformCubeDensity_def d), integrable_indicator_iff (measurableSet_benchmarkCube d)]
  exact integrableOn_const ((volume_benchmarkCube d).trans_lt ENNReal.ofReal_lt_top).ne
/-- `uniformCubeDensity d` integrates to `1` over `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =] theorem integral_uniformCubeDensity (d : ℕ) : ∫ x, uniformCubeDensity d x = 1 := by
  rw [funext (uniformCubeDensity_def d), integral_indicator (measurableSet_benchmarkCube d),
    setIntegral_const, Measure.real, volume_benchmarkCube d, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
/-- On `support (uniformCubeDensity d)`, the smooth objective `x ↦ ‖x‖ ^ 2 + 1` has infimum `1`. -/
theorem sInf_norm_sq_add_one_support_uniformCubeDensity (d : ℕ) :
    sInf ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + 1) ''
      Function.support (uniformCubeDensity d)) = 1 := by
  rw [support_uniformCubeDensity]
  refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨0, zero_mem_benchmarkCube d, by simp⟩)
    (le_csInf ⟨1, 0, zero_mem_benchmarkCube d, by simp⟩ ?_) <;>
  · rintro _ ⟨y, _, rfl⟩; linarith [sq_nonneg ‖y‖]
/-- **Unlogged Laplace discrepancy (a)**: for `uniformCubeDensity d` and `E_obj x = ‖x‖ ^ 2 + 1`,
`-(1 / α) * ∫ x, Real.exp (-α * E_obj x) * uniformCubeDensity d x → 0` as `α → ∞`. -/
theorem tendsto_unlogged_laplace_norm_sq_add_one_zero (d : ℕ) :
    Tendsto (fun α : ℝ ↦ -(1 / α) * ∫ x, Real.exp (-α * (‖x‖ ^ 2 + 1)) * uniformCubeDensity d x)
      atTop (nhds 0) := by
  simp_rw [one_div, fun α ↦ integral_gibbs_eq_gibbsPartition_univ
    (integrable_uniformCubeDensity d).aemeasurable (uniformCubeDensity_nonneg d) α
    (fun x ↦ ‖x‖ ^ 2 + 1)]
  exact Optimization.tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min
    (densityMeasure_ne_top_of_integrableOn (integrable_uniformCubeDensity d).integrableOn) one_pos
    fun x _ ↦ by linarith [sq_nonneg ‖x‖]
/-- Corollary of `tendsto_unlogged_laplace_norm_sq_add_one_zero`: the unlogged Laplace expression
fails to converge to `sInf ((fun x ↦ ‖x‖ ^ 2 + 1) '' Function.support (uniformCubeDensity d))`. -/
theorem not_tendsto_unlogged_laplace_norm_sq_add_one (d : ℕ) :
    ¬ Tendsto (fun α : ℝ ↦ -(1 / α) * ∫ x, Real.exp (-α * (‖x‖ ^ 2 + 1)) * uniformCubeDensity d x)
      atTop (nhds (sInf ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + 1) ''
        Function.support (uniformCubeDensity d)))) := by
  rw [sInf_norm_sq_add_one_support_uniformCubeDensity]; exact fun h ↦
    one_ne_zero (tendsto_nhds_unique h (tendsto_unlogged_laplace_norm_sq_add_one_zero d))
private lemma rastriginNormalized_le_neg_four_of_mem_ball {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 (1 / 6)) :
    Optimization.rastriginNormalized x ≤ -4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hnorm : ‖x‖ ≤ 1 / 6 := (mem_ball_zero_iff.mp hx).le
  have hcoord : ∀ i : Fin d, Optimization.rastriginCoord (x.ofLp i) ≤ -4 := fun i ↦ by
    have habs : |x.ofLp i| ≤ 1 / 6 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans hnorm
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs; have hsq : (x.ofLp i) ^ 2 ≤ 1 := by nlinarith
    have harg_le : |2 * Real.pi * x.ofLp i| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
      linarith [Real.pi_pos, mul_le_mul_of_nonneg_left habs (mul_pos zero_lt_two Real.pi_pos).le]
    have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * x.ofLp i) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
    rw [Optimization.rastriginCoord_def]; linarith
  have hsum : ∑ i : Fin d, Optimization.rastriginCoord (x i) ≤ (d : ℝ) * (-4) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [Optimization.rastriginNormalized_def]
  calc (d : ℝ)⁻¹ * ∑ i : Fin d, Optimization.rastriginCoord (x i)
      ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (-4)) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
    _ = -4 := by rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
/-- For `d ≥ 1`, `rastriginNormalized` has infimum `-10` on `support (uniformCubeDensity d)`. -/
theorem sInf_rastriginNormalized_support_uniformCubeDensity {d : ℕ} [NeZero d] :
    sInf (Optimization.rastriginNormalized '' Function.support (uniformCubeDensity d)) = -10 := by
  rw [support_uniformCubeDensity]
  refine le_antisymm
    (csInf_le ⟨-10, ?_⟩ ⟨0, zero_mem_benchmarkCube d, Optimization.rastriginNormalized_zero⟩)
    (le_csInf ⟨-10, 0, zero_mem_benchmarkCube d, Optimization.rastriginNormalized_zero⟩ ?_) <;>
  · rintro _ ⟨y, _, rfl⟩; exact Optimization.neg_ten_le_rastriginNormalized y
/-- **Unlogged Laplace discrepancy (b), divergence to `-∞`**: for `d ≥ 1`, `uniformCubeDensity d`,
and `Optimization.rastriginNormalized`, the literal unlogged expression diverges to `-∞`. -/
theorem tendsto_unlogged_laplace_rastriginNormalized_atBot {d : ℕ} [NeZero d] :
    Tendsto (fun α : ℝ ↦ -(1 / α) * ∫ x,
      Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x) atTop atBot := by
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 6)
  have hB_pos : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  set c : ℝ := volume.real B * (20 : ℝ)⁻¹ ^ d; have hc_pos : 0 < c := mul_pos hB_pos (by positivity)
  have hlin_bot : Tendsto (fun α : ℝ ↦ -(8 * c) * α) atTop atBot := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (mul_pos (by norm_num) hc_pos))
  refine tendsto_atBot_mono' atTop ?_ hlin_bot
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hB_sub : B ⊆ benchmarkCube d := fun x hx i ↦ by
    have habs : |x.ofLp i| ≤ 1 / 6 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp hx).le
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
  have hF_int : Integrable (fun x ↦
      Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x) := by
    refine Integrable.mono' ((integrable_uniformCubeDensity d).const_mul (Real.exp (10 * α)))
      ((Real.continuous_exp.comp
        (Optimization.continuous_rastriginNormalized.const_mul (-α))).aestronglyMeasurable.mul
        (integrable_uniformCubeDensity d).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (uniformCubeDensity_nonneg d x))]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (uniformCubeDensity_nonneg d x)
    nlinarith [Optimization.neg_ten_le_rastriginNormalized x]
  have hlow_int : c * Real.exp (4 * α) ≤
      ∫ x, Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x := by
    calc c * Real.exp (4 * α)
        = ∫ _ in B, Real.exp (4 * α) * (20 : ℝ)⁻¹ ^ d := by
          rw [setIntegral_const, smul_eq_mul]; dsimp [c]; ring
      _ ≤ ∫ x in B,
          Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          hF_int.integrableOn Metric.isOpen_ball.measurableSet fun x hxB ↦ ?_
        rw [uniformCubeDensity_def, indicator_of_mem (hB_sub hxB)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [rastriginNormalized_le_neg_four_of_mem_ball hxB]
      _ ≤ ∫ x, Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x :=
        setIntegral_le_integral hF_int (Eventually.of_forall fun x ↦
          mul_nonneg (Real.exp_pos _).le (uniformCubeDensity_nonneg d x))
  have hexp_quad : 8 * α ^ 2 ≤ Real.exp (4 * α) := by
    linarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 4 * α)]
  have hsimpl : -(1 / α) * (8 * c * α ^ 2) = -(8 * c) * α := by field_simp [hα.ne']
  have hprod : 8 * c * α ^ 2 ≤ ∫ x,
      Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x := by nlinarith
  linarith [mul_le_mul_of_nonpos_left hprod (neg_nonpos.mpr (one_div_nonneg.mpr hα.le))]
/-- Corollary of `tendsto_unlogged_laplace_rastriginNormalized_atBot`: for `d ≥ 1`, the literal
unlogged Laplace limit does not converge to `-10` (the global minimum of `rastriginNormalized`). -/
theorem not_tendsto_unlogged_laplace_rastriginNormalized {d : ℕ} [NeZero d] :
    ¬ Tendsto (fun α : ℝ ↦ -(1 / α) * ∫ x,
      Real.exp (-α * Optimization.rastriginNormalized x) * uniformCubeDensity d x)
      atTop (nhds (-10)) :=
  not_tendsto_nhds_of_tendsto_atBot tendsto_unlogged_laplace_rastriginNormalized_atBot (-10)
end LaplaceCounterexamples

/-! ### 2. Diffusion Operators and Localized Binary Interactions (Equation (2.8)) -/
section DiffusionOperators
variable {d : ℕ} (xHat x ξ : EuclideanSpace ℝ (Fin d))
/-- Scalar matrix representation $\|\hat{x} - x\|\,I_d$ of isotropic CBO diffusion. -/
noncomputable def isotropicDiffusionMatrix : Matrix (Fin d) (Fin d) ℝ :=
  ‖xHat - x‖ • (1 : Matrix (Fin d) (Fin d) ℝ)
lemma isotropicDiffusionMatrix_def :
    isotropicDiffusionMatrix xHat x = ‖xHat - x‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
/-- Isotropic CBO diffusion operator $D(x) = \|\hat{x} - x\|\,\mathrm{Id}_d$. -/
noncomputable def isotropicDiffusion : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ‖xHat - x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
lemma isotropicDiffusion_def : isotropicDiffusion xHat x =
    ‖xHat - x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := rfl
theorem isotropicDiffusion_apply : isotropicDiffusion xHat x ξ = ‖xHat - x‖ • ξ := rfl
@[simp, grind =] theorem isotropicDiffusion_ofLp (i : Fin d) :
    (isotropicDiffusion xHat x ξ).ofLp i = ‖xHat - x‖ * ξ.ofLp i := rfl
@[simp, grind =] theorem isotropicDiffusion_self : isotropicDiffusion x x = 0 := by ext η i; simp
/-- Bridge between `isotropicDiffusion` and `Matrix.toEuclideanLin ∘ isotropicDiffusionMatrix`. -/
theorem isotropicDiffusion_toLinearMap_eq_toEuclideanLin : (isotropicDiffusion xHat x).toLinearMap =
    Matrix.toEuclideanLin (isotropicDiffusionMatrix xHat x) := by
  ext η i; simp [isotropicDiffusionMatrix_def, Matrix.toEuclideanLin]
/-- Norm of `isotropicDiffusion xHat x ξ`. -/
theorem norm_isotropicDiffusion_apply : ‖isotropicDiffusion xHat x ξ‖ = ‖xHat - x‖ * ‖ξ‖ := by
  rw [isotropicDiffusion_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
/-- Diagonal matrix $\mathrm{diag}((\hat{x} - x)_1, \ldots, (\hat{x} - x)_d)$ of anisotropic CBO. -/
def anisotropicDiffusionMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ xHat.ofLp i - x.ofLp i
lemma anisotropicDiffusionMatrix_def : anisotropicDiffusionMatrix xHat x =
    Matrix.diagonal fun i : Fin d ↦ xHat.ofLp i - x.ofLp i := rfl
/-- Anisotropic coordinate-wise CBO diffusion operator on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def anisotropicDiffusion : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ toLp 2 fun i : Fin d ↦ (xHat.ofLp i - x.ofLp i) * η.ofLp i
      map_add' := fun η ζ ↦ by ext i; simp [mul_add]
      map_smul' := fun c η ↦ by ext i; simp [mul_left_comm] }
lemma anisotropicDiffusion_apply : anisotropicDiffusion xHat x ξ =
    toLp 2 fun i : Fin d ↦ (xHat.ofLp i - x.ofLp i) * ξ.ofLp i := rfl
@[simp, grind =] theorem anisotropicDiffusion_ofLp (i : Fin d) :
    (anisotropicDiffusion xHat x ξ).ofLp i = (xHat.ofLp i - x.ofLp i) * ξ.ofLp i := rfl
@[simp, grind =] theorem anisotropicDiffusion_self : anisotropicDiffusion x x = 0 := by
  ext η i; simp
/-- Bridge between `anisotropicDiffusion` and `toEuclideanLin ∘ anisotropicDiffusionMatrix`. -/
theorem anisotropicDiffusion_toLinearMap_eq_toEuclideanLin :
    (anisotropicDiffusion xHat x).toLinearMap =
      Matrix.toEuclideanLin (anisotropicDiffusionMatrix xHat x) := by
  ext η i; simp [anisotropicDiffusionMatrix_def, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
/-- Norm bound `‖anisotropicDiffusion xHat x ξ‖ ≤ ‖xHat - x‖ * ‖ξ‖` in every dimension `d`. -/
theorem norm_anisotropicDiffusion_le : ‖anisotropicDiffusion xHat x ξ‖ ≤ ‖xHat - x‖ * ‖ξ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [anisotropicDiffusion_ofLp, ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (xHat.ofLp j - x.ofLp j)) (Finset.mem_univ i)
end DiffusionOperators

section DiffusionFinOneAndBall
/-- In dimension `d = 1`, `‖anisotropicDiffusion xHat x ξ‖ = ‖xHat - x‖ * ‖ξ‖`. -/
theorem norm_anisotropicDiffusion_fin_one (xHat x ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖anisotropicDiffusion xHat x ξ‖ = ‖xHat - x‖ * ‖ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [mul_pow]
/-- In `d = 1`, `anisotropicDiffusion` and `isotropicDiffusion` have equal squared norm. -/
theorem norm_sq_anisotropicDiffusion_fin_one_eq_isotropicDiffusion
    (xHat x ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖anisotropicDiffusion xHat x ξ‖ ^ 2 = ‖isotropicDiffusion xHat x ξ‖ ^ 2 := by
  rw [norm_anisotropicDiffusion_fin_one, norm_isotropicDiffusion_apply]
/-- Closed ball $\overline{B}(x, \|x - x_*\|)$ containing `x`'s nearest leader `x_star`. -/
noncomputable def nearestLeaderBall {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x (dist x x_star)
lemma nearestLeaderBall_def {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    nearestLeaderBall x x_star = Metric.closedBall x (dist x x_star) := rfl
@[simp, grind =] theorem mem_nearestLeaderBall_iff {d : ℕ}
    {x x_star y : EuclideanSpace ℝ (Fin d)} :
    y ∈ nearestLeaderBall x x_star ↔ dist y x ≤ dist x x_star := Metric.mem_closedBall
/-- The nearest leader `x_star` lies on the boundary of `nearestLeaderBall x x_star`. -/
theorem right_mem_nearestLeaderBall {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    x_star ∈ nearestLeaderBall x x_star := Metric.mem_closedBall.mpr (dist_comm x_star x).le
/-- The center `x` belongs to `nearestLeaderBall x x_star`. -/
theorem left_mem_nearestLeaderBall {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    x ∈ nearestLeaderBall x x_star := Metric.mem_closedBall_self dist_nonneg
end DiffusionFinOneAndBall

section LocalizedBinaryUpdateBasic
variable {d : ℕ} (ν_F ν_L σ_F : ℝ)
  (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
  (x x_star ξ : EuclideanSpace ℝ (Fin d))
/-- Localized two-population GKBO binary interaction map sending `(x, x_star)` with labels
`(b, b_star)` to `(x', x_star)`, gating follower drift/diffusion by `x_star ∈ B1 x`. -/
noncomputable def localizedBinaryUpdate (b b_star : Bool) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + (labelVal b_star * (1 - labelVal b)) •
      (B1 x).indicator (fun _ ↦ ν_F • (x_star - x) + σ_F • D x ξ) x_star +
    labelVal b • (ν_L • (xHat x - x)), x_star)
lemma localizedBinaryUpdate_def (b b_star : Bool) :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ b b_star =
      (x + (labelVal b_star * (1 - labelVal b)) •
          (B1 x).indicator (fun _ ↦ ν_F • (x_star - x) + σ_F • D x ξ) x_star +
        labelVal b • (ν_L • (xHat x - x)), x_star) := rfl
@[simp, grind =] theorem localizedBinaryUpdate_snd (b b_star : Bool) :
    (localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ b b_star).2 = x_star := rfl
@[simp, grind =] theorem localizedBinaryUpdate_false_true :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ false true =
      (x + (B1 x).indicator (fun _ ↦ ν_F • (x_star - x) + σ_F • D x ξ) x_star, x_star) := by
  simp [localizedBinaryUpdate_def]
@[simp, grind =] theorem localizedBinaryUpdate_false_false :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ false false = (x, x_star) := by
  simp [localizedBinaryUpdate_def]
/-- Leader regime (`b = true`): leaders relax deterministically toward `xHat x` independently of
`b_star`, `B1`, `σ_F`, `D`, and `ξ`. -/
@[simp, grind =] theorem localizedBinaryUpdate_true (b_star : Bool) :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ true b_star =
      (x + ν_L • (xHat x - x), x_star) := by simp [localizedBinaryUpdate_def]
end LocalizedBinaryUpdateBasic

section FollowerLeaderRegimes
variable {d : ℕ} (ν_F ν_L σ_F : ℝ)
  (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
/-- Follower-leader regime when `x_star ∈ B1 x`. -/
theorem localizedBinaryUpdate_false_true_of_mem
    {B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {x x_star : EuclideanSpace ℝ (Fin d)} (ξ : EuclideanSpace ℝ (Fin d)) (hx : x_star ∈ B1 x) :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ false true =
      (x + (ν_F • (x_star - x) + σ_F • D x ξ), x_star) := by
  rw [localizedBinaryUpdate_false_true, indicator_of_mem hx]
/-- Follower-leader regime when `x_star ∉ B1 x`. -/
theorem localizedBinaryUpdate_false_true_of_notMem
    {B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {x x_star : EuclideanSpace ℝ (Fin d)} (ξ : EuclideanSpace ℝ (Fin d)) (hx : x_star ∉ B1 x) :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star ξ false true = (x, x_star) := by
  rw [localizedBinaryUpdate_false_true, indicator_of_notMem hx, add_zero]
/-- On `nearestLeaderBall · x_star`, the follower-leader update unconditionally equals
`(x + (ν_F • (x_star - x) + σ_F • D x ξ), x_star)`. -/
theorem localizedBinaryUpdate_nearestLeaderBall_false_true (x x_star ξ : EuclideanSpace ℝ (Fin d)) :
    localizedBinaryUpdate ν_F ν_L σ_F D xHat (fun y ↦ nearestLeaderBall y x_star)
        x x_star ξ false true = (x + (ν_F • (x_star - x) + σ_F • D x ξ), x_star) :=
  localizedBinaryUpdate_false_true_of_mem ν_F ν_L σ_F D xHat ξ
    (right_mem_nearestLeaderBall x x_star)
end FollowerLeaderRegimes

section ContractionAndClusterLocality
variable {d : ℕ}
/-- Unlocalized specialization: with `B1 = fun _ ↦ Set.univ` and constant `xHat = fun _ ↦ c`,
`localizedBinaryUpdate` reduces to `gkboBinaryUpdate`. -/
theorem localizedBinaryUpdate_univ_eq_gkboBinaryUpdate (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c x x_star ξ : EuclideanSpace ℝ (Fin d)) (b b_star : Bool) :
    localizedBinaryUpdate ν_F ν_L σ_F D (fun _ ↦ c) (fun _ ↦ Set.univ) x x_star ξ b b_star =
      gkboBinaryUpdate ν_F ν_L σ_F D c x x_star ξ b b_star := by
  simp [localizedBinaryUpdate_def, gkboBinaryUpdate_def]
/-- Deterministic follower contraction: when `b = false`, `b_star = true`, `x_star ∈ B1 x`,
`ν_F ≤ 1`, and `ξ = 0`, post-interaction distance to `x_star` equals `(1 - ν_F) * dist x x_star`. -/
theorem dist_localizedBinaryUpdate_false_true_zero_noise {ν_F : ℝ} (hν : ν_F ≤ 1) (ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {x x_star : EuclideanSpace ℝ (Fin d)} (hx : x_star ∈ B1 x) :
    dist (localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star 0 false true).1 x_star =
      (1 - ν_F) * dist x x_star := by
  rw [localizedBinaryUpdate_false_true_of_mem ν_F ν_L σ_F D xHat 0 hx, map_zero, smul_zero,
    add_zero, dist_eq_norm, dist_eq_norm]
  have hdiff : x + ν_F • (x_star - x) - x_star = (1 - ν_F) • (x - x_star) := by module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hν)]
/-- Strict deterministic follower contraction for `ν_F ∈ Set.Ioo 0 1`, `x_star ∈ B1 x`, and
`x ≠ x_star`. -/
theorem dist_localizedBinaryUpdate_false_true_lt {ν_F : ℝ} (hν : ν_F ∈ Ioo (0 : ℝ) 1) (ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {x x_star : EuclideanSpace ℝ (Fin d)} (hx : x_star ∈ B1 x) (hne : x ≠ x_star) :
    dist (localizedBinaryUpdate ν_F ν_L σ_F D xHat B1 x x_star 0 false true).1 x_star <
      dist x x_star := by
  rw [dist_localizedBinaryUpdate_false_true_zero_noise hν.2.le ν_L σ_F D xHat hx]
  nlinarith [dist_pos.mpr hne, hν.1]
/-- Distance-proportional diffusion scaling: when `xHat x = x_star`,
`‖isotropicDiffusion (xHat x) x ξ‖ = dist x x_star * ‖ξ‖`. -/
theorem norm_isotropicDiffusion_eq_dist_mul_norm
    {xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x x_star : EuclideanSpace ℝ (Fin d)} (hxHat : xHat x = x_star) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖isotropicDiffusion (xHat x) x ξ‖ = dist x x_star * ‖ξ‖ := by
  rw [hxHat, norm_isotropicDiffusion_apply, ← dist_eq_norm, dist_comm]
/-- In dimension `d = 1`, when `xHat x = x_star`, `anisotropicDiffusion` also scales in norm as
`dist x x_star * ‖ξ‖`. -/
theorem norm_anisotropicDiffusion_fin_one_eq_dist_mul_norm
    {xHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x x_star : EuclideanSpace ℝ (Fin 1)} (hxHat : xHat x = x_star) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖anisotropicDiffusion (xHat x) x ξ‖ = dist x x_star * ‖ξ‖ := by
  rw [hxHat, norm_anisotropicDiffusion_fin_one, ← dist_eq_norm, dist_comm]
/-- Cluster-locality of `clusterConsensus`: densities agreeing on `leaderCluster leaders k`
determine the same `clusterConsensus ... k`. -/
theorem clusterConsensus_congr_on_leaderCluster {J_c : ℕ}
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d)) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) {k : Fin J_c}
    (h_eq : ∀ y ∈ leaderCluster leaders k, g₁ y = g₂ y) :
    clusterConsensus leaders g₁ α E_obj k = clusterConsensus leaders g₂ α E_obj k := by
  have hrest : (densityMeasure g₁).restrict (leaderCluster leaders k) =
      (densityMeasure g₂).restrict (leaderCluster leaders k) := by
    ext T hT; have hTC := hT.inter (measurableSet_leaderCluster leaders k)
    rw [Measure.restrict_apply hT, Measure.restrict_apply hT, densityMeasure_def,
      densityMeasure_def, withDensity_apply _ hTC, withDensity_apply _ hTC]
    exact setLIntegral_congr_fun hTC fun y hy ↦ by rw [h_eq y hy.2]
  rw [clusterConsensus_def, clusterConsensus_def, Optimization.consensusPoint_def,
    Optimization.consensusPoint_def, Optimization.gibbsPartition_def,
    Optimization.gibbsPartition_def, hrest]
/-- Cluster-local dependence of leader updates (`b = true`): for `x ∈ leaderCluster leaders k`, the
post-interaction leader position depends solely on `ν_L` and `g` restricted to `leaderCluster`. -/
theorem localizedBinaryUpdate_true_eq_of_eq_on_leaderCluster {J_c : ℕ}
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d)) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (α : ℝ) (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) {k : Fin J_c}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ leaderCluster leaders k)
    (h_eq : ∀ y ∈ leaderCluster leaders k, g₁ y = g₂ y) (ν_F₁ ν_F₂ ν_L σ_F₁ σ_F₂ : ℝ)
    (D₁ D₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B1₁ B1₂ : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x_star₁ x_star₂ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (b_star₁ b_star₂ : Bool) :
    (localizedBinaryUpdate ν_F₁ ν_L σ_F₁ D₁ (localizedConsensus leaders g₁ α E_obj)
        B1₁ x x_star₁ ξ₁ true b_star₁).1 =
      (localizedBinaryUpdate ν_F₂ ν_L σ_F₂ D₂ (localizedConsensus leaders g₂ α E_obj)
        B1₂ x x_star₂ ξ₂ true b_star₂).1 := by
  rw [localizedBinaryUpdate_true, localizedBinaryUpdate_true,
    localizedConsensus_eq_clusterConsensus g₁ α E_obj hx,
    localizedConsensus_eq_clusterConsensus g₂ α E_obj hx,
    clusterConsensus_congr_on_leaderCluster leaders α E_obj h_eq]
end ContractionAndClusterLocality

end Papers.arxiv_2411_04840
