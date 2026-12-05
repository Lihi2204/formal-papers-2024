module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicBridge
public import Papers.arxiv_2405_15532.ParabolicLyapunov

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shared Parabolic Energy, Polarization, Exit-Time, and Asymptotic Dissipation Toolkit

This module factors out shared `IsLinearNeumannParabolicSolution`, `L²(𝒰)`, `H¹(𝒰)`,
time-shift/constant-shift, polarized energy, exit-time trapping, exponential-integral decay,
improper `Ici` integrability, and integral-averaging Barbălat lemmas for `arXiv:2405.15532v1`,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».lp_const_zero_eq`, `w1p_const_zero_eq`,
  `w1p_value_sub_const_eq`, `firstOrder_wkpConst_eq`, `wkp_value_sub_wkpConst_eq`,
  `w1p_value_sub_mean_sq_eq`: basic `Lp`/`W1p`/`Wkp` constant and orthogonal mean identities.
- `Papers.«arxiv-2405.15532».linearNeumannParabolic_sub_const`,
  `linearNeumannParabolic_add`, `linearNeumannParabolic_sub`, `linearNeumannParabolic_smul`,
  `linearNeumannParabolic_congr_forcing`, `linearNeumannParabolic_polarized_energy_eq`,
  `integral_linearNeumannParabolic_eq`: linearity, polarized energy identity, and spatial
  integral balance for `IsLinearNeumannParabolicSolution`.
- `Papers.«arxiv-2405.15532».exists_linear_shift_sub_const_of_isGlobalStrong`,
  `memLp_w1p_value_sub_const_of_isGlobalStrong`, `damped_component_sol_of_isGlobalStrong`:
  time-shifted componentwise extraction from `IsGlobalStrongReactionDiffusionSolution`.
- `Papers.«arxiv-2405.15532».tendsto_zero_and_le_of_dissipative`,
  `forall_lt_of_dissipative_below`, `tendsto_zero_of_exp_integral_bound`,
  `damped_parabolic_uniform_bound_and_tendsto`, `integrableOn_Ici_of_nonneg_integral_le`,
  `tendsto_zero_of_intervalIntegral_tendsto_and_lip`: dissipation, exit-time, and Barbălat
  convergence tools.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Sections 5, 6, and 7.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_pd (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-! ### `Lp`, `W1p`, and `Wkp` Constant and Orthogonal Mean Identities -/

/-- `Lp.const 2 μ 0 = 0` on any finite measure space. -/
theorem lp_const_zero_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] : (Lp.const 2 μ (0 : ℝ) : Lp ℝ 2 μ) = 0 :=
  Lp.ext ((Lp.coeFn_const 2 μ (0 : ℝ)).trans (Lp.coeFn_zero ℝ 2 μ).symm)

/-- Constant `0` in `W1p volume 𝒰 2` equals `0`. -/
theorem w1p_const_zero_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))] :
    (W1p.const (0 : ℝ) : W1p volume 𝒰 2) = 0 := by
  refine W1p.ext_value (Lp.ext ?_)
  have hz : W1p.value (0 : W1p volume 𝒰 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  rw [W1p.value_const, hz]
  exact (Lp.coeFn_const 2 _ (0 : ℝ)).trans (Lp.coeFn_zero ℝ 2 _).symm

/-- `W1p.value (w - W1p.const c) = W1p.value w - Lp.const 2 μ c`. -/
theorem w1p_value_sub_const_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    W1p.value (w - W1p.const c) =
      W1p.value w - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c := by
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]

/-- `Wkp.firstOrder 1 (wkpConst hBdd 2 c) = W1p.const c`. -/
theorem firstOrder_wkpConst_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (c : ℝ) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded hBdd
    Wkp.firstOrder 1 (wkpConst hBdd 2 c) = W1p.const c := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded hBdd
  refine W1p.ext_value (Lp.ext ?_)
  rw [Wkp.value_firstOrder 1, W1p.value_const]
  exact (wkpConst_value_ae hBdd 2 c).trans
    (Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c).symm

/-- `Wkp.value 2 (w - wkpConst hBdd 2 c) = Wkp.value 2 w - Lp.const 2 μ c`. -/
theorem wkp_value_sub_wkpConst_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (w : Wkp volume 𝒰 2 2) (c : ℝ) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded hBdd
    Wkp.value 2 (w - wkpConst hBdd 2 c) =
      Wkp.value 2 w - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded hBdd
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hsub : Wkp.value 2 (w - wkpConst hBdd 2 c) =
      Wkp.value 2 w - Wkp.value 2 (wkpConst hBdd 2 c) := by
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  have hc : Wkp.value 2 (wkpConst hBdd 2 c) = Lp.const 2 μ c :=
    Lp.ext ((wkpConst_value_ae hBdd 2 c).trans (Lp.coeFn_const 2 μ c).symm)
  rw [hsub, hc]

/-- Inner product with `Lp.const 2 μ 1` equals the spatial integral over `𝒰`. -/
theorem inner_spatialL2_const_one {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : SpatialL2 𝒰) :
    ⟪Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ), w⟫_ℝ =
      ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), w x := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]

/-- Cauchy–Schwarz bound on the spatial integral `∫_𝒰 w ≤ ‖1‖_{L²} ‖w‖_{L²}`. -/
theorem integral_spatialL2_le_const_mul_norm {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : SpatialL2 𝒰) :
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), w x ≤
      ‖Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)‖ * ‖w‖ := by
  rw [← inner_spatialL2_const_one]
  exact real_inner_le_norm _ _

/-- Absolute integral bound `|∫_𝒰 w| ≤ ‖1‖_{L²} ‖w‖_{L²}`. -/
theorem abs_integral_spatialL2_le_const_mul_norm {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : SpatialL2 𝒰) :
    |∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), w x| ≤
      ‖Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)‖ * ‖w‖ := by
  rw [← inner_spatialL2_const_one]
  exact abs_real_inner_le_norm _ _

/-- Pythagorean decomposition around the spatial average on a positive-measure bounded domain. -/
theorem w1p_value_sub_mean_sq_eq {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (hvol : 0 < volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (v : W1p volume 𝒰 2) :
    ‖W1p.value v - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
        (⨍ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v x)‖ ^ 2 =
      ‖W1p.value v‖ ^ 2 -
        (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ *
          (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v x) ^ 2 := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let avg : ℝ := ⨍ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v x
  let intV : ℝ := ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v x
  let vol : ℝ := volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have havg : avg = vol⁻¹ * intV := by
    dsimp only [avg, vol, intV]
    rw [setAverage_eq, smul_eq_mul]
  have hinner : ⟪W1p.value v, Lp.const 2 μ avg⟫_ℝ = avg * intV := by
    have hc : Lp.const 2 μ avg = avg • Lp.const 2 μ (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_const 2 μ avg, Lp.coeFn_smul avg (Lp.const 2 μ (1 : ℝ)),
        Lp.coeFn_const 2 μ (1 : ℝ)] with x ha hsm h1
      rw [ha, hsm, Pi.smul_apply, h1, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [hc, real_inner_smul_right, real_inner_comm, inner_spatialL2_const_one]
  have hnorm_c : ‖Lp.const 2 μ avg‖ ^ 2 = avg ^ 2 * vol := by
    have hμ_univ : μ.real Set.univ = vol := by
      dsimp only [μ, vol]; rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real]
    have hμ0 : μ ≠ 0 := fun h ↦ hvol.ne' (by
      have h0 : μ Set.univ = 0 := by simp [h]
      have h0r : μ.real Set.univ = 0 := by rw [Measure.real, h0, ENNReal.toReal_zero]
      rwa [hμ_univ] at h0r)
    have : NeZero μ := ⟨hμ0⟩
    rw [Lp.norm_const 2 μ avg (by norm_num), ENNReal.toReal_ofNat, Real.norm_eq_abs,
      ← Real.sqrt_eq_rpow, hμ_univ, mul_pow, sq_abs, Real.sq_sqrt hvol.le, mul_comm]
  rw [norm_sub_sq_real, hinner, hnorm_c, havg]
  dsimp only [vol]
  have hne : volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 := hvol.ne'
  field_simp [hne]
  ring

/-! ### Linearity, Energy, and Integral Identities for `IsLinearNeumannParabolicSolution` -/

/-- Subtracting a spatial constant `W1p.const c` preserves `IsLinearNeumannParabolicSolution`. -/
theorem linearNeumannParabolic_sub_const
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {b κ : ℝ} (c : ℝ) {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰}
    {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 b κ u₀ h u u') :
    IsLinearNeumannParabolicSolution 𝒰 b κ (u₀ - W1p.const c) h
      (fun t ↦ u t - W1p.const c) u' := by
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨hu_cont.sub continuousOn_const, by rw [hu0], hu'_mem, fun t ht ↦ ?_, ?_⟩
  · have hv_sub : ∀ w : W1p volume 𝒰 2,
        W1p.value (w - W1p.const c) = W1p.value w - W1p.value (W1p.const c) := fun w ↦ by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    rw [hv_sub, hv_sub, hu_ftc t ht]
    abel
  · filter_upwards [hpde] with t ht v
    have hg_sub : W1p.gradient (u t - W1p.const c) = W1p.gradient (u t) := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, sub_zero]
    rw [hg_sub]
    exact ht v

/-- Sum of two `IsLinearNeumannParabolicSolution`s with the same diffusion coefficient. -/
theorem linearNeumannParabolic_add
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b κ : ℝ}
    {u₀ v₀ : W1p volume 𝒰 2} {h₁ h₂ u' v' : ℝ → SpatialL2 𝒰} {u v : ℝ → W1p volume 𝒰 2}
    (hu : IsLinearNeumannParabolicSolution 𝒰 b κ u₀ h₁ u u')
    (hv : IsLinearNeumannParabolicSolution 𝒰 b κ v₀ h₂ v v') :
    IsLinearNeumannParabolicSolution 𝒰 b κ (u₀ + v₀) (fun t ↦ h₁ t + h₂ t)
      (fun t ↦ u t + v t) (fun t ↦ u' t + v' t) := by
  have := isFiniteMeasure_restrict_Ioo_pd 0 b
  rcases isLinearNeumannParabolicSolution_iff.mp hu with ⟨hu_c, hu0, hu'_m, hu_ftc, hu_pde⟩
  rcases isLinearNeumannParabolicSolution_iff.mp hv with ⟨hv_c, hv0, hv'_m, hv_ftc, hv_pde⟩
  have hval : ∀ x y : W1p volume 𝒰 2, W1p.value (x + y) = W1p.value x + W1p.value y :=
    fun x y ↦ by rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  have hgrad : ∀ x y : W1p volume 𝒰 2,
      W1p.gradient (x + y) = W1p.gradient x + W1p.gradient y := fun x y ↦ by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨hu_c.add hv_c, by rw [hu0, hv0], hu'_m.add hv'_m, fun t ht ↦ ?_, ?_⟩
  · have hi1 : IntervalIntegrable u' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (hu'_m.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
    have hi2 : IntervalIntegrable v' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (hv'_m.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
    rw [hval, hval, hu_ftc t ht, hv_ftc t ht, intervalIntegral.integral_add hi1 hi2]
    abel
  · filter_upwards [hu_pde, hv_pde] with t ht1 ht2 w
    rw [hgrad, inner_add_left, inner_add_left, inner_add_left]
    linarith [ht1 w, ht2 w]

/-- Difference of two `IsLinearNeumannParabolicSolution`s with the same diffusion coefficient. -/
theorem linearNeumannParabolic_sub
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b κ : ℝ}
    {u₀ v₀ : W1p volume 𝒰 2} {h₁ h₂ u' v' : ℝ → SpatialL2 𝒰} {u v : ℝ → W1p volume 𝒰 2}
    (hu : IsLinearNeumannParabolicSolution 𝒰 b κ u₀ h₁ u u')
    (hv : IsLinearNeumannParabolicSolution 𝒰 b κ v₀ h₂ v v') :
    IsLinearNeumannParabolicSolution 𝒰 b κ (u₀ - v₀) (fun t ↦ h₁ t - h₂ t)
      (fun t ↦ u t - v t) (fun t ↦ u' t - v' t) := by
  have := isFiniteMeasure_restrict_Ioo_pd 0 b
  rcases isLinearNeumannParabolicSolution_iff.mp hu with ⟨hu_c, hu0, hu'_m, hu_ftc, hu_pde⟩
  rcases isLinearNeumannParabolicSolution_iff.mp hv with ⟨hv_c, hv0, hv'_m, hv_ftc, hv_pde⟩
  have hval : ∀ x y : W1p volume 𝒰 2, W1p.value (x - y) = W1p.value x - W1p.value y :=
    fun x y ↦ by rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hgrad : ∀ x y : W1p volume 𝒰 2,
      W1p.gradient (x - y) = W1p.gradient x - W1p.gradient y := fun x y ↦ by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨hu_c.sub hv_c, by rw [hu0, hv0], hu'_m.sub hv'_m, fun t ht ↦ ?_, ?_⟩
  · have hi1 : IntervalIntegrable u' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (hu'_m.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
    have hi2 : IntervalIntegrable v' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set (hv'_m.integrable one_le_two) (Ioo_subset_Ioo_right ht.2))
    rw [hval, hval, hu_ftc t ht, hv_ftc t ht, intervalIntegral.integral_sub hi1 hi2]
    abel
  · filter_upwards [hu_pde, hv_pde] with t ht1 ht2 w
    rw [hgrad, inner_sub_left, inner_sub_left, inner_sub_left]
    linarith [ht1 w, ht2 w]

/-- Scalar multiple of an `IsLinearNeumannParabolicSolution`. -/
theorem linearNeumannParabolic_smul
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b κ : ℝ} (c : ℝ)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hu : IsLinearNeumannParabolicSolution 𝒰 b κ u₀ h u u') :
    IsLinearNeumannParabolicSolution 𝒰 b κ (c • u₀) (fun t ↦ c • h t)
      (fun t ↦ c • u t) (fun t ↦ c • u' t) := by
  have := isFiniteMeasure_restrict_Ioo_pd 0 b
  rcases isLinearNeumannParabolicSolution_iff.mp hu with ⟨hu_c, hu0, hu'_m, hu_ftc, hu_pde⟩
  have hval : ∀ x : W1p volume 𝒰 2, W1p.value (c • x) = c • W1p.value x := fun x ↦ by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  have hgrad : ∀ x : W1p volume 𝒰 2, W1p.gradient (c • x) = c • W1p.gradient x := fun x ↦ by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨(continuousOn_const (c := c)).smul hu_c, by rw [hu0], hu'_m.const_smul c, fun t ht ↦ ?_, ?_⟩
  · rw [hval, hval, hu_ftc t ht, intervalIntegral.integral_smul, smul_add]
  · filter_upwards [hu_pde] with t ht w
    rw [hgrad, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    linarith [congrArg (c * ·) (ht w)]

/-- Replaces the forcing term in `IsLinearNeumannParabolicSolution` by an a.e.-equal function. -/
theorem linearNeumannParabolic_congr_forcing
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {T κ : ℝ}
    {u₀ : W1p volume 𝒰 2} {h₁ h₂ u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T κ u₀ h₁ u u')
    (heq : h₁ =ᵐ[volume.restrict (Ioo 0 T)] h₂) :
    IsLinearNeumannParabolicSolution 𝒰 T κ u₀ h₂ u u' := by
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_c, hu0, hu'_m, hu_ftc, hpde⟩
  refine isLinearNeumannParabolicSolution_iff.mpr ⟨hu_c, hu0, hu'_m, hu_ftc, ?_⟩
  filter_upwards [hpde, heq] with t ht hteq v
  rw [← hteq]
  exact ht v

private lemma intervalIntegrable_inner_forcing_pd {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b d : ℝ} (hd : 0 < d) {w₀ : W1p volume 𝒰 2} {g w' : ℝ → SpatialL2 𝒰}
    {w : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀ (fun s ↦ d⁻¹ • g s) w w')
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    IntervalIntegrable (fun s ↦ ⟪g s, W1p.value (w s)⟫_ℝ) volume 0 t := by
  have := isFiniteMeasure_restrict_Ioo_pd 0 b
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hw_cont, _, hw'_mem, _, hpde⟩
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (w s)) (Icc 0 b) :=
    ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn hw_cont).congr
      fun s _ ↦ (W1p.valueL_apply (w s)).symm
  have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (w s)‖ ^ 2) (Icc 0 b) :=
    ((((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      hw_cont).congr fun s _ ↦ (W1p.gradientL_apply (w s)).symm).norm).pow 2
  have hval_mem : MemLp (fun s ↦ W1p.value (w s)) 2 (volume.restrict (Ioo 0 b)) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have h1 : IntervalIntegrable (fun s ↦ ⟪w' s, W1p.value (w s)⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hw'_mem.integrable_inner hval_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have h2 : IntervalIntegrable (fun s ↦ d * ‖W1p.gradient (w s)‖ ^ 2) volume 0 t :=
    ((continuousOn_const.mul hgrad_cont).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hsum := h1.add h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1] at hsum ⊢
  refine hsum.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hpde] with s hs
  have hsp := hs (w s)
  rw [real_inner_self_eq_norm_sq, real_inner_smul_left] at hsp
  have hmul := congrArg (d * ·) hsp
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hmul
  exact hmul

private lemma scaled_l2_energy_of_linear_pd {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) {w₀ : W1p volume 𝒰 2} {g w' : ℝ → SpatialL2 𝒰}
    {w : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀ (fun s ↦ d⁻¹ • g s) w w')
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖W1p.value (w t)‖ ^ 2 + 2 * d * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w s)‖ ^ 2 =
      ‖W1p.value w₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, ⟪g s, W1p.value (w s)⟫_ℝ := by
  have hen := linearNeumannParabolic_l2_energy_identity hb hsol ht
  have hin : ∫ s in (0 : ℝ)..t, ⟪d⁻¹ • g s, W1p.value (w s)⟫_ℝ =
      d⁻¹ * ∫ s in (0 : ℝ)..t, ⟪g s, W1p.value (w s)⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ real_inner_smul_left _ _ _
  change (d⁻¹ / 2) * ‖W1p.value (w t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w s)‖ ^ 2 =
    (d⁻¹ / 2) * ‖W1p.value w₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪d⁻¹ • g s, W1p.value (w s)⟫_ℝ at hen
  rw [hin] at hen
  have hmul := congrArg ((2 * d) * ·) hen
  have h1 : 2 * d * (d⁻¹ / 2) = 1 := by field_simp [hd.ne']
  have h2 : 2 * d * d⁻¹ = 2 := by field_simp [hd.ne']
  rw [mul_add, ← mul_assoc, h1, one_mul, mul_add, ← mul_assoc, h1, one_mul,
    ← mul_assoc, h2] at hmul
  exact hmul

private lemma polarized_alg_helper_pd {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ x y z w two_d : ℝ}
    (h1 : a₁ + two_d * b₁ = c₁ + 2 * d₁) (h2 : a₂ + two_d * b₂ = c₂ + 2 * d₂)
    (ha : a₁ - a₂ = 4 * x) (hb : b₁ - b₂ = 4 * y)
    (hc : c₁ - c₂ = 4 * z) (hd : d₁ - d₂ = 2 * w) :
    x + two_d * y = z + w := by
  have h : 4 * (x + two_d * y) = 4 * (z + w) := by
    linear_combination h1 - h2 - ha - two_d * hb + hc + 2 * hd
  linarith

/-- Polarized `L²` parabolic energy identity for pairs of linear Neumann parabolic solutions. -/
theorem linearNeumannParabolic_polarized_energy_eq
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    {w₀₁ w₀₂ : W1p volume 𝒰 2} {g₁ g₂ w₁' w₂' : ℝ → SpatialL2 𝒰}
    {w₁ w₂ : ℝ → W1p volume 𝒰 2}
    (hsol₁ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀₁ (fun s ↦ d⁻¹ • g₁ s) w₁ w₁')
    (hsol₂ : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀₂ (fun s ↦ d⁻¹ • g₂ s) w₂ w₂')
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ⟪W1p.value (w₁ t), W1p.value (w₂ t)⟫_ℝ +
      2 * d * ∫ s in (0 : ℝ)..t, ⟪W1p.gradient (w₁ s), W1p.gradient (w₂ s)⟫_ℝ =
      ⟪W1p.value w₀₁, W1p.value w₀₂⟫_ℝ +
        ∫ s in (0 : ℝ)..t, (⟪g₁ s, W1p.value (w₂ s)⟫_ℝ + ⟪g₂ s, W1p.value (w₁ s)⟫_ℝ) := by
  have hsol_sum : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (w₀₁ + w₀₂)
      (fun s ↦ d⁻¹ • (g₁ s + g₂ s)) (fun s ↦ w₁ s + w₂ s) (fun s ↦ w₁' s + w₂' s) :=
    linearNeumannParabolic_congr_forcing (linearNeumannParabolic_add hsol₁ hsol₂)
      (.of_forall fun s ↦ (smul_add d⁻¹ (g₁ s) (g₂ s)).symm)
  have hsol_diff : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (w₀₁ - w₀₂)
      (fun s ↦ d⁻¹ • (g₁ s - g₂ s)) (fun s ↦ w₁ s - w₂ s) (fun s ↦ w₁' s - w₂' s) :=
    linearNeumannParabolic_congr_forcing (linearNeumannParabolic_sub hsol₁ hsol₂)
      (.of_forall fun s ↦ (smul_sub d⁻¹ (g₁ s) (g₂ s)).symm)
  have hs1 := scaled_l2_energy_of_linear_pd hb hd hsol_sum ht
  have hs2 := scaled_l2_energy_of_linear_pd hb hd hsol_diff ht
  have hg_cont : ∀ w : ℝ → W1p volume 𝒰 2, ContinuousOn w (Icc 0 b) →
      ContinuousOn (fun s ↦ ‖W1p.gradient (w s)‖ ^ 2) (Icc 0 b) := fun w hw ↦
    ((((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      hw).congr fun s _ ↦ (W1p.gradientL_apply (w s)).symm).norm).pow 2
  have hc_sum := (isLinearNeumannParabolicSolution_iff.mp hsol_sum).1
  have hc_diff := (isLinearNeumannParabolicSolution_iff.mp hsol_diff).1
  have hig_sum : IntervalIntegrable (fun s ↦ ‖W1p.gradient (w₁ s + w₂ s)‖ ^ 2) volume 0 t :=
    ((hg_cont _ hc_sum).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hig_diff : IntervalIntegrable (fun s ↦ ‖W1p.gradient (w₁ s - w₂ s)‖ ^ 2) volume 0 t :=
    ((hg_cont _ hc_diff).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hif_sum := intervalIntegrable_inner_forcing_pd hd hsol_sum ht
  have hif_diff := intervalIntegrable_inner_forcing_pd hd hsol_diff ht
  have hv_add : ∀ a b : W1p volume 𝒰 2, W1p.value (a + b) = W1p.value a + W1p.value b :=
    fun a b ↦ by rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  have hv_sub : ∀ a b : W1p volume 𝒰 2, W1p.value (a - b) = W1p.value a - W1p.value b :=
    fun a b ↦ by rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hg_add : ∀ a b : W1p volume 𝒰 2,
      W1p.gradient (a + b) = W1p.gradient a + W1p.gradient b := fun a b ↦ by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  have hg_sub : ∀ a b : W1p volume 𝒰 2,
      W1p.gradient (a - b) = W1p.gradient a - W1p.gradient b := fun a b ↦ by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
  have hgrad_pol : (∫ s in (0 : ℝ)..t, ‖W1p.gradient (w₁ s + w₂ s)‖ ^ 2) -
      ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w₁ s - w₂ s)‖ ^ 2 =
      4 * ∫ s in (0 : ℝ)..t, ⟪W1p.gradient (w₁ s), W1p.gradient (w₂ s)⟫_ℝ := by
    rw [← intervalIntegral.integral_sub hig_sum hig_diff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hg_add, hg_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hfor_pol : (∫ s in (0 : ℝ)..t, ⟪g₁ s + g₂ s, W1p.value (w₁ s + w₂ s)⟫_ℝ) -
      ∫ s in (0 : ℝ)..t, ⟪g₁ s - g₂ s, W1p.value (w₁ s - w₂ s)⟫_ℝ =
      2 * ∫ s in (0 : ℝ)..t, (⟪g₁ s, W1p.value (w₂ s)⟫_ℝ + ⟪g₂ s, W1p.value (w₁ s)⟫_ℝ) := by
    rw [← intervalIntegral.integral_sub hif_sum hif_diff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hv_add, hv_sub]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hval_t : ‖W1p.value (w₁ t + w₂ t)‖ ^ 2 - ‖W1p.value (w₁ t - w₂ t)‖ ^ 2 =
      4 * ⟪W1p.value (w₁ t), W1p.value (w₂ t)⟫_ℝ := by
    rw [hv_add, hv_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hval_0 : ‖W1p.value (w₀₁ + w₀₂)‖ ^ 2 - ‖W1p.value (w₀₁ - w₀₂)‖ ^ 2 =
      4 * ⟪W1p.value w₀₁, W1p.value w₀₂⟫_ℝ := by
    rw [hv_add, hv_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  exact polarized_alg_helper_pd hs1 hs2 hval_t hgrad_pol hval_0 hfor_pol

/-- Spatial integral balance over `s..t` for `IsLinearNeumannParabolicSolution`. -/
theorem integral_linearNeumannParabolic_eq
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d : ℝ} (_hb : 0 ≤ b) (hd : 0 < d)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ u₀ (fun τ ↦ d⁻¹ • h τ) u u')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u t) x) -
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u s) x) =
      ∫ τ in s..t, ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), h τ x := by
  have := isFiniteMeasure_restrict_of_isBounded hBdd
  have := isFiniteMeasure_restrict_Ioo_pd 0 b
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let oneL2 : SpatialL2 𝒰 := Lp.const 2 μ (1 : ℝ)
  let L : SpatialL2 𝒰 →L[ℝ] ℝ := innerSL ℝ oneL2
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨_, _, hu'_m, hu_ftc, hpde⟩
  have hu'_int_0s : IntervalIntegrable u' volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mpr
      (IntegrableOn.mono_set (hu'_m.integrable one_le_two) (Ioo_subset_Ioo_right (hst.trans ht)))
  have hu'_int_0t : IntervalIntegrable u' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hs.trans hst)).mpr
      (IntegrableOn.mono_set (hu'_m.integrable one_le_two) (Ioo_subset_Ioo_right ht))
  have hu'_int_st : IntervalIntegrable u' volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
      (IntegrableOn.mono_set (hu'_m.integrable one_le_two) (Ioo_subset_Ioo hs ht))
  have hsub_val : W1p.value (u t) - W1p.value (u s) = ∫ τ in s..t, u' τ := by
    rw [hu_ftc t ⟨hs.trans hst, ht⟩, hu_ftc s ⟨hs, hst.trans ht⟩]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hu'_int_0t hu'_int_0s]
  have hpde_one : ∀ᵐ τ ∂volume.restrict (Ioo 0 b), L (u' τ) = L (h τ) := by
    filter_upwards [hpde] with τ hτ
    have htest := hτ (W1p.const (1 : ℝ))
    rw [W1p.value_const, W1p.gradient_const, inner_zero_right, add_zero,
      real_inner_smul_left] at htest
    have heq_inner : ⟪u' τ, oneL2⟫_ℝ = ⟪h τ, oneL2⟫_ℝ :=
      mul_left_cancel₀ (inv_pos.mpr hd).ne' htest
    dsimp only [L]
    rw [innerSL_apply_apply, innerSL_apply_apply]
    exact (real_inner_comm _ _).trans (heq_inner.trans (real_inner_comm _ _))
  have hsub_int : (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u t) x) -
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (u s) x) =
      ∫ τ in s..t, L (u' τ) := by
    rw [← inner_spatialL2_const_one, ← inner_spatialL2_const_one]
    change L (W1p.value (u t)) - L (W1p.value (u s)) = _
    rw [← map_sub, hsub_val, L.intervalIntegral_comp_comm hu'_int_st]
  rw [hsub_int, intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) hpde_one] with τ hτ
  rw [hτ]
  exact inner_spatialL2_const_one (h τ)

/-! ### Extraction from Global Strong Reaction-Diffusion Trajectories -/

/-- Extracts shifted, constant-subtracted componentwise `IsLinearNeumannParabolicSolution`
witnesses on `[0, T]` from a global strong reaction-diffusion trajectory starting at `t₀ ≥ 0`. -/
theorem exists_linear_shift_sub_const_of_isGlobalStrong
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} {d : ℝ} (hd : 0 < d) (F : (Fin m → ℝ) → Fin m → ℝ)
    {u₀ : Fin m → W1p volume 𝒰 2} {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 < T) (c : Fin m → ℝ) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    ∃ (h u' : Fin m → ℝ → SpatialL2 𝒰),
      (∀ i, MemLp (h i) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ i, IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ (u i t₀ - W1p.const (c i))
        (fun s ↦ d⁻¹ • h i s) (fun s ↦ u i (t₀ + s) - W1p.const (c i)) (u' i)) ∧
      (∀ i, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        (h i s : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ F (fun j ↦ (W1p.value (u j (t₀ + s)) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hb_pos : 0 < t₀ + T := by linarith
  obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu (t₀ + T) hb_pos
  obtain ⟨h₀, u₀', hh₀_mem, hsol₀, hF₀, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb_pos hd hs
  have hmp_base : MeasurePreserving (fun s : ℝ ↦ t₀ + s) volume volume :=
    measurePreserving_add_left volume t₀
  have hpre : (fun s : ℝ ↦ t₀ + s) ⁻¹' Ioo t₀ (t₀ + T) = Ioo 0 T := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hs <;>
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmp_rest : MeasurePreserving (fun s : ℝ ↦ t₀ + s)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo t₀ (t₀ + T))) := by
    rw [← hpre]
    exact hmp_base.restrict_preimage measurableSet_Ioo
  have hsub_Ioo : Ioo t₀ (t₀ + T) ⊆ Ioo 0 (t₀ + T) := Ioo_subset_Ioo_left ht₀
  refine ⟨fun i s ↦ h₀ i (t₀ + s), fun i s ↦ u₀' i (t₀ + s), fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ((hh₀_mem i).mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)).comp_measurePreserving
      hmp_rest
  · exact linearNeumannParabolic_sub_const (c i)
      (isLinearNeumannParabolicSolution_shift ht₀ hT.le (hsol₀ i))
  · exact hmp_rest.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_Ioo (hF₀ i))

/-- `MemLp` regularity on `Ioo 0 b` of `s ↦ W1p.value (u i s - W1p.const c)` for any global strong
reaction-diffusion solution. -/
theorem memLp_w1p_value_sub_const_of_isGlobalStrong
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} {d : ℝ} (hd : 0 < d) {F : (Fin m → ℝ) → Fin m → ℝ}
    {u₀ : Fin m → W1p volume 𝒰 2} {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u)
    (i : Fin m) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    MemLp (fun s ↦ W1p.value (u i s - W1p.const c)) 2 (volume.restrict (Ioo 0 b)) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
  obtain ⟨_, _, _, hsol, _, _⟩ := exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd hs
  exact (((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
    ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).1.sub continuousOn_const)).congr
      fun s _ ↦ (W1p.valueL_apply (u i s - W1p.const c)).symm).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Rewrites component `i` of a global strong reaction-diffusion solution (shifted by equilibrium
constant `c`) into damped linear form `∂_t w - d Δ w = -α w + g` on `[0, b]`. -/
theorem damped_component_sol_of_isGlobalStrong
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} {d : ℝ} (hd : 0 < d) {F : (Fin m → ℝ) → Fin m → ℝ}
    {u₀ : Fin m → W1p volume 𝒰 2} {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u)
    (i : Fin m) (c α : ℝ) (g : ℝ → SpatialL2 𝒰) {b : ℝ} (hb : 0 < b)
    (hg_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        F (fun j ↦ (W1p.value (u j s) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i =
          -α * ((W1p.value (u i s) : EuclideanSpace ℝ (Fin 2) → ℝ) x - c) + g s x) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    MemLp g 2 (volume.restrict (Ioo 0 b)) ∧
    ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ (u₀ i - W1p.const c)
        (fun s ↦ d⁻¹ • (-(α • W1p.value (u i s - W1p.const c)) + g s))
        (fun s ↦ u i s - W1p.const c) w' := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
  obtain ⟨h_f, u', hh_mem, hsol, hF, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd hs
  have hsum_mem : MemLp (fun s ↦ h_f i s + α • W1p.value (u i s - W1p.const c)) 2
      (volume.restrict (Ioo 0 b)) :=
    (hh_mem i).add ((memLp_w1p_value_sub_const_of_isGlobalStrong h𝒰 hd hu i c hb).const_smul α)
  have hsum_ae : (fun s ↦ h_f i s + α • W1p.value (u i s - W1p.const c))
      =ᵐ[volume.restrict (Ioo 0 b)] g := by
    filter_upwards [hF i, hg_ae] with s hs_F hs_g
    refine Lp.ext ?_
    filter_upwards [hs_F, hs_g,
      Lp.coeFn_add (h_f i s) (α • W1p.value (u i s - W1p.const c)),
      Lp.coeFn_smul α (W1p.value (u i s - W1p.const c)),
      W1p.value_sub_ae (u i s) (W1p.const c),
      Lp.coeFn_const 2 μ c] with x hx1 hx2 ha hsm hsub hc
    rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hx1, hx2, hsub, Pi.sub_apply,
      W1p.value_const, hc, Function.const_apply]
    ring
  have heq : (fun s ↦ d⁻¹ • h_f i s) =ᵐ[volume.restrict (Ioo 0 b)]
      fun s ↦ d⁻¹ • (-(α • W1p.value (u i s - W1p.const c)) + g s) := by
    filter_upwards [hsum_ae] with s hs
    congr 1
    rw [← hs]
    abel
  exact ⟨hsum_mem.ae_eq hsum_ae, u' i,
    linearNeumannParabolic_congr_forcing (linearNeumannParabolic_sub_const c (hsol i)) heq⟩

/-! ### Exponential Damping, Exit-Time Trapping, and Barbălat Lemmas -/

/-- Bound `∫_0^t exp(-α (t - s)) ds ≤ α⁻¹` for `α > 0` and `0 ≤ t`. -/
theorem integral_exp_damped_le {α : ℝ} (hα : 0 < α) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) ≤ α⁻¹ := by
  have hexp_cont : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ α⁻¹ * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s := by
    intro s _
    have hd1 : HasDerivAt (fun r ↦ -α * (t - r)) α s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
    exact (hd1.exp.const_mul α⁻¹).congr_deriv (by field_simp [hα.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable 0 t),
    sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  linarith [mul_nonneg (inv_pos.mpr hα).le (Real.exp_pos (-α * t)).le]

/-- Non-negative continuous dissipative functional satisfying `G t - G s ≤ -c ∫_s^t G` on `[t₀, ∞)`
satisfies `G t ≤ G t₀` and `G t → 0` as `t → ∞`. -/
theorem tendsto_zero_and_le_of_dissipative
    {G : ℝ → ℝ} {t₀ c : ℝ} (hc : 0 < c)
    (hG_nn : ∀ t ≥ t₀, 0 ≤ G t)
    (hG_cont : ContinuousOn G (Ici t₀))
    (hG_diss : ∀ s t, t₀ ≤ s → s ≤ t → G t - G s ≤ -c * ∫ τ in s..t, G τ) :
    (∀ t ≥ t₀, G t ≤ G t₀) ∧ Tendsto G atTop (𝓝 0) := by
  have hanti : ∀ s t, t₀ ≤ s → s ≤ t → G t ≤ G s := fun s t hs hst ↦ by
    have hint_nn : 0 ≤ ∫ τ in s..t, G τ :=
      intervalIntegral.integral_nonneg hst fun τ hτ ↦ hG_nn τ (hs.trans hτ.1)
    have hle := hG_diss s t hs hst
    have hmul : -c * ∫ τ in s..t, G τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_nn
    linarith
  refine ⟨fun t ht ↦ hanti t₀ t le_rfl ht, ?_⟩
  have hbound : ∀ t > t₀, G t ≤ (G t₀ / c) / (t - t₀) := fun t ht ↦ by
    have hG_int : IntervalIntegrable G volume t₀ t :=
      (hG_cont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.le
    have hmono : (t - t₀) * G t ≤ ∫ τ in t₀..t, G τ := by
      have h1 : ∫ _ in t₀..t, G t = (t - t₀) * G t := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← h1]
      exact intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hG_int
        fun τ hτ ↦ hanti τ t hτ.1 hτ.2
    have hdiss := hG_diss t₀ t le_rfl ht.le
    have hint_le : ∫ τ in t₀..t, G τ ≤ G t₀ / c :=
      (le_div_iff₀ hc).mpr (by linarith [hG_nn t ht.le])
    exact (le_div_iff₀ (sub_pos.mpr ht)).mpr (by linarith)
  have hsub_top : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + t₀, fun t ht ↦ by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := G t₀ / c)).div_atTop hsub_top) ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hG_nn t ht
  · filter_upwards [eventually_gt_atTop t₀] with t ht
    exact hbound t ht

/-- Exit-time trapping: a non-negative continuous functional `E` with `E 0 < B` that satisfies
dissipation `E t - E s ≤ -k ∫_s^t E` whenever `E ≤ B` on `[0, T]` stays strictly below `B`
globally, satisfies `E t ≤ E 0`, and converges to `0` as `t → ∞`. -/
theorem forall_lt_of_dissipative_below
    {E : ℝ → ℝ} {B k : ℝ} (hk : 0 < k) (hE0 : E 0 < B)
    (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    (hE_cont : ContinuousOn E (Ici 0))
    (hdiss_below : ∀ T : ℝ, 0 < T → (∀ τ ∈ Icc 0 T, E τ ≤ B) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → E t - E s ≤ -k * ∫ τ in s..t, E τ) :
    (∀ t ≥ 0, E t < B) ∧ (∀ t ≥ 0, E t ≤ E 0) ∧ Tendsto E atTop (𝓝 0) := by
  have hlt : ∀ t ≥ 0, E t < B := by
    intro t₀ ht₀
    by_contra hge
    push Not at hge
    let S : Set ℝ := Icc 0 t₀ ∩ E ⁻¹' Ici B
    have hS_closed : IsClosed S :=
      (hE_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
    have hS_ne : S.Nonempty := ⟨t₀, ⟨ht₀, le_rfl⟩, hge⟩
    let tStar : ℝ := sInf S
    have htStar_mem : tStar ∈ S := hS_compact.sInf_mem hS_ne
    have htStar_B : B ≤ E tStar := htStar_mem.2
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
      · exfalso; rw [← h0] at htStar_B; linarith
      · exact hpos
    have hbelow : ∀ τ ∈ Icc 0 tStar, E τ ≤ B := fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt_star
      · have hlim : ContinuousWithinAt E (Ico 0 tStar) tStar :=
          (hE_cont.continuousWithinAt htStar_mem.1.1).mono Ico_subset_Ici_self
        have hmem_cl : tStar ∈ closure (Ico 0 tStar) := by
          rw [closure_Ico htStar_pos.ne]
          exact ⟨htStar_pos.le, le_rfl⟩
        have : (𝓝[Ico 0 tStar] tStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        by_contra hy_gt
        push Not at hy_gt
        have hy_S : y ∈ S := ⟨⟨hy.1, hy.2.le.trans htStar_mem.1.2⟩, hy_gt.le⟩
        exact (notMem_of_lt_csInf hy.2 hS_compact.bddBelow) hy_S
      · have hnot : τ ∉ S := notMem_of_lt_csInf hlt_star hS_compact.bddBelow
        by_contra hgt
        push Not at hgt
        exact hnot ⟨⟨hτ.1, hlt_star.le.trans htStar_mem.1.2⟩, hgt.le⟩
    have hd := hdiss_below tStar htStar_pos hbelow 0 tStar le_rfl htStar_pos.le le_rfl
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..tStar, E τ :=
      intervalIntegral.integral_nonneg htStar_pos.le fun τ hτ ↦ hE_nn τ hτ.1
    have hm : -k * ∫ τ in (0 : ℝ)..tStar, E τ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_nn
    linarith
  have hdiss_all : ∀ s t, 0 ≤ s → s ≤ t → E t - E s ≤ -k * ∫ τ in s..t, E τ := fun s t hs hst ↦
    hdiss_below (t + 1) (by linarith) (fun τ hτ ↦ (hlt τ hτ.1).le) s t hs hst (by linarith)
  obtain ⟨hle, htend⟩ := tendsto_zero_and_le_of_dissipative hk hE_nn hE_cont hdiss_all
  exact ⟨hlt, hle, htend⟩

/-- Any non-negative `E` bounded by `exp(-α t) E₀ + ∫_0^t exp(-α(t - s)) g(s) ds` with `α > 0`
and `g(t) → 0` converges to `0` as `t → ∞`. -/
theorem tendsto_zero_of_exp_integral_bound
    {E g : ℝ → ℝ} {α E₀ : ℝ} (hα : 0 < α)
    (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    (hg_int : ∀ T : ℝ, 0 < T → IntervalIntegrable g volume 0 T)
    (hg_tend : Tendsto g atTop (𝓝 0))
    (hbd : ∀ t : ℝ, 0 < t →
      E t ≤ Real.exp (-α * t) * E₀ + ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * g s) :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := α * ε / 6
  have hδ : 0 < δ := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tend δ hδ
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_le : ∀ s ≥ T₁, g s ≤ δ := fun s hs ↦ by
    have hlt := hT₀ s ((le_max_left _ _).trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn s (hT₁_pos.le.trans hs))] at hlt
    exact hlt.le
  have hexp_cont : ∀ T : ℝ, Continuous fun s ↦ Real.exp (α * s) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hC1_int : IntervalIntegrable (fun s ↦ Real.exp (α * s) * g s) volume 0 T₁ :=
    (hg_int T₁ hT₁_pos).continuousOn_mul (hexp_cont T₁).continuousOn
  let C₁ : ℝ := E₀ + ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * g s
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-α * t) * (|C₁| + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))).mul_const (|C₁| + 1)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_zero (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := hT₁_pos.trans_le ht₁
  have hint_full : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * g s) volume 0 t :=
    (hg_int t ht_pos).continuousOn_mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hsub1 : uIcc 0 T₁ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hT₁_pos.le, uIcc_of_le ht_pos.le]
    exact Icc_subset_Icc_right ht₁
  have hsub2 : uIcc T₁ t ⊆ uIcc 0 t := by
    rw [uIcc_of_le ht₁, uIcc_of_le ht_pos.le]
    exact Icc_subset_Icc_left hT₁_pos.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set hsub1) (hint_full.mono_set hsub2)
  have hpart1 : ∫ s in (0 : ℝ)..T₁, Real.exp (-α * (t - s)) * g s =
      Real.exp (-α * t) * ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_back : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hpart2 : ∫ s in T₁..t, Real.exp (-α * (t - s)) * g s ≤ α⁻¹ * δ := by
    have hmono : ∫ s in T₁..t, Real.exp (-α * (t - s)) * g s ≤
        ∫ s in T₁..t, Real.exp (-α * (t - s)) * δ :=
      intervalIntegral.integral_mono_on ht₁ (hint_full.mono_set hsub2)
        ((hexp_back.mul continuous_const).intervalIntegrable T₁ t) fun s hs ↦
          mul_le_mul_of_nonneg_left (hg_le s hs.1) (Real.exp_pos _).le
    have hexp_int : ∫ s in T₁..t, Real.exp (-α * (t - s)) =
        α⁻¹ * (1 - Real.exp (-α * (t - T₁))) := by
      have hderiv : ∀ s ∈ uIcc T₁ t,
          HasDerivAt (fun r ↦ α⁻¹ * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s := by
        intro s _
        have hd1 : HasDerivAt (fun r ↦ -α * (t - r)) α s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
        exact (hd1.exp.const_mul α⁻¹).congr_deriv (by field_simp [hα.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_back.intervalIntegrable T₁ t)]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one, ← mul_one_sub]
    rw [intervalIntegral.integral_mul_const, hexp_int] at hmono
    have hle1 : 1 - Real.exp (-α * (t - T₁)) ≤ 1 := by linarith [Real.exp_pos (-α * (t - T₁))]
    have hle2 : α⁻¹ * (1 - Real.exp (-α * (t - T₁))) * δ ≤ α⁻¹ * 1 * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (inv_pos.mpr hα).le) hδ.le
    linarith
  have hdec : Real.exp (-α * t) * C₁ < ε / 2 := by
    have hlt := hT₂ t ht₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
      at hlt
    exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₁] : C₁ ≤ |C₁| + 1)
      (Real.exp_pos _).le).trans_lt hlt
  have hcomb : Real.exp (-α * t) * E₀ +
      ((∫ s in (0 : ℝ)..T₁, Real.exp (-α * (t - s)) * g s) +
        ∫ s in T₁..t, Real.exp (-α * (t - s)) * g s) < ε := by
    have h2 : α⁻¹ * δ = ε / 6 := by dsimp only [δ]; field_simp [hα.ne']
    have hE1 : Real.exp (-α * t) * E₀ + Real.exp (-α * t) *
        ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * g s = Real.exp (-α * t) * C₁ := by
      dsimp only [C₁]; ring
    linarith
  have hEt := hbd t ht_pos
  rw [← hsplit] at hEt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn t ht_pos.le)]
  linarith

/-- Uniform `L²(𝒰)` bound and asymptotic decay `‖w(t)‖ → 0` for damped linear parabolic equations
`∂_t w - d Δ w = -α w + g` with bounded forcing `‖g s‖ ≤ B` tending to `0`. -/
theorem damped_parabolic_uniform_bound_and_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {d α B : ℝ} (hd : 0 < d) (hα : 0 < α) (_hB : 0 ≤ B)
    {w₀ : W1p volume 𝒰 2} {g : ℝ → SpatialL2 𝒰} {w : ℝ → W1p volume 𝒰 2}
    (hsol : ∀ b : ℝ, 0 < b → ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀
        (fun t ↦ d⁻¹ • (-(α • W1p.value (w t)) + g t)) w w')
    (hg_mem : ∀ b : ℝ, 0 < b → MemLp g 2 (volume.restrict (Ioo 0 b)))
    (hg_bd : ∀ s : ℝ, 0 ≤ s → ‖g s‖ ≤ B)
    (hg_tendsto : Tendsto (fun t ↦ ‖g t‖) atTop (𝓝 0)) :
    (∀ t : ℝ, 0 ≤ t → ‖W1p.value (w t)‖ ^ 2 ≤ ‖W1p.value w₀‖ ^ 2 + α⁻¹ ^ 2 * B ^ 2) ∧
      Tendsto (fun t ↦ ‖W1p.value (w t)‖) atTop (𝓝 0) := by
  refine ⟨fun t ht ↦ ?_, tendsto_norm_zero_of_damped_linear_parabolic hd hα hsol hg_mem hg_tendsto⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨w', hw'⟩ := hsol 1 zero_lt_one
    rw [(isLinearNeumannParabolicSolution_iff.mp hw').2.1]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have := isFiniteMeasure_restrict_Ioo_pd 0 t
    obtain ⟨w', hw'⟩ := hsol t ht_pos
    have hbd := norm_sq_le_of_damped_linear_parabolic ht_pos.le hd hα hw' (hg_mem t ht_pos)
      ⟨ht_pos.le, le_rfl⟩
    have hexp_cont : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hexp_mem : MemLp (fun s ↦ Real.exp (-α * (t - s))) ∞ (volume.restrict (Ioo 0 t)) :=
      hexp_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self ∞
    have hg1 : MemLp (fun s ↦ ‖g s‖ ^ 2) 1 (volume.restrict (Ioo 0 t)) :=
      memLp_one_iff_integrable.mpr ((hg_mem t ht_pos).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    have hint_lhs : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖ ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
        ((hexp_mem.smul hg1).integrable le_rfl)
    have hint_mono : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s))) * B ^ 2 := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht_pos.le hint_lhs
        ((hexp_cont.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hg_bd s hs.1) 2) (Real.exp_pos _).le
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤ α⁻¹ * B ^ 2 :=
      hint_mono.trans (mul_le_mul_of_nonneg_right (integral_exp_damped_le hα ht_pos.le)
        (sq_nonneg _))
    have h2 : Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 ≤ ‖W1p.value w₀‖ ^ 2 := by
      have he : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simpa using mul_le_mul_of_nonneg_right he (sq_nonneg _)
    have h3 : α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤ α⁻¹ ^ 2 * B ^ 2 := by
      calc α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2
          ≤ α⁻¹ * (α⁻¹ * B ^ 2) := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hα).le
        _ = α⁻¹ ^ 2 * B ^ 2 := by ring
    linarith

/-- Non-negative locally integrable function on `[t₀, ∞)` with uniformly bounded integrals
`∫_{t₀}^T f ≤ B` is integrable on `Ici t₀`. -/
theorem integrableOn_Ici_of_nonneg_integral_le
    {f : ℝ → ℝ} {t₀ B : ℝ}
    (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_int : ∀ T ≥ t₀, IntegrableOn f (Ioc t₀ T) volume)
    (hf_bd : ∀ T ≥ t₀, ∫ t in t₀..T, f t ≤ B) :
    IntegrableOn f (Ici t₀) volume := by
  have hioi : IntegrableOn f (Ioi t₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀ (fun n : ℕ ↦ hf_int (t₀ + n)
      (by linarith)) (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hn : t₀ ≤ t₀ + (n : ℝ) := by linarith
    have heq : ∫ x in t₀..(t₀ + (n : ℝ)), ‖f x‖ = ∫ x in t₀..(t₀ + (n : ℝ)), f x := by
      rw [intervalIntegral.integral_of_le hn, intervalIntegral.integral_of_le hn]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      exact Real.norm_of_nonneg (hf_nn x hx.1.le)
    rw [heq]
    exact hf_bd (t₀ + n) hn
  refine (hioi.union (integrableOn_singleton (hx := by simp))).mono_set fun x hx ↦ ?_
  rcases lt_or_eq_of_le (mem_Ici.mp hx) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

/-- If `Y` is continuous and uniformly Lipschitz on `[t₀, ∞)` and every fixed-step average
`∫_t^{t+h} Y → 0`, then `Y t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_intervalIntegral_tendsto_and_lip
    {Y : ℝ → ℝ} {t₀ M : ℝ} (hM : 0 ≤ M)
    (hY_cont : ContinuousOn Y (Ici t₀))
    (hY_lip : ∀ s t, t₀ ≤ s → s ≤ t → |Y t - Y s| ≤ M * (t - s))
    (hY_avg : ∀ h : ℝ, 0 < h → Tendsto (fun t ↦ ∫ τ in t..(t + h), Y τ) atTop (𝓝 0)) :
    Tendsto Y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h : ℝ := min 1 (ε / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos hε (by positivity))
  have hMh_le : M * h ≤ ε / 2 := by
    have h1 : h ≤ ε / (2 * (M + 1)) := min_le_right _ _
    have h2 : M * h ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hM
    have h3 : M * (ε / (2 * (M + 1))) ≤ (M + 1) * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by positivity)).le
    have h4 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
    linarith
  obtain ⟨T₁, hT₁⟩ :=
    Metric.tendsto_atTop.mp (hY_avg h hh_pos) (h * (ε / 2)) (mul_pos hh_pos (half_pos hε))
  refine ⟨max t₀ T₁, fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := (le_max_right _ _).trans ht
  have havg_lt : |∫ τ in t..(t + h), Y τ| < h * (ε / 2) := by
    simpa [Real.dist_eq, sub_zero] using hT₁ t ht1
  have hY_int : IntervalIntegrable Y volume t (t + h) :=
    (hY_cont.mono (fun _ (hτ : _ ∈ Icc t (t + h)) ↦ ht0.trans hτ.1)).intervalIntegrable_of_Icc
      (by linarith)
  have hdiff_int : IntervalIntegrable (fun τ ↦ Y t - Y τ) volume t (t + h) :=
    intervalIntegrable_const.sub hY_int
  have hid : h * Y t - ∫ τ in t..(t + h), Y τ = ∫ τ in t..(t + h), (Y t - Y τ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hY_int,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  have hdiff_abs : |h * Y t - ∫ τ in t..(t + h), Y τ| ≤ h * (M * h) := by
    rw [hid]
    calc |∫ τ in t..(t + h), (Y t - Y τ)|
        = ‖∫ τ in t..(t + h), (Y t - Y τ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in t..(t + h), ‖Y t - Y τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ _ in t..(t + h), M * h := by
          refine intervalIntegral.integral_mono_on (by linarith) hdiff_int.norm
            intervalIntegrable_const fun τ hτ ↦ ?_
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hY_lip t τ ht0 hτ.1).trans
            (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hM)
      _ = h * (M * h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  have htri : |h * Y t| ≤
      |h * Y t - ∫ τ in t..(t + h), Y τ| + |∫ τ in t..(t + h), Y τ| := by
    simpa only [sub_add_cancel] using
      abs_add_le (h * Y t - ∫ τ in t..(t + h), Y τ) (∫ τ in t..(t + h), Y τ)
  have hmul_lt : h * |Y t| < h * ε := by
    calc h * |Y t|
        = |h * Y t| := by rw [abs_mul, abs_of_pos hh_pos]
      _ ≤ |h * Y t - ∫ τ in t..(t + h), Y τ| + |∫ τ in t..(t + h), Y τ| := htri
      _ < h * (M * h) + h * (ε / 2) := by linarith
      _ ≤ h * (ε / 2) + h * (ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hMh_le hh_pos.le) le_rfl
      _ = h * ε := by ring
  rw [Real.dist_eq, sub_zero]
  exact (mul_lt_mul_iff_right₀ hh_pos).mp hmul_lt

/-- Extracts componentwise `H²(𝒰)`, `L²(𝒰)`, and a.e. `L^∞(𝒰)` perturbation bounds from an
`h2EquilibriumDist < δ` assumption. -/
theorem initial_linfty_and_l2_of_h2EquilibriumDist_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {C_H2 : ℝ} (hC_pos : 0 < C_H2)
    (hSob : ∀ u : Wkp volume 𝒰 2 2,
      ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        |(Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ C_H2 * ‖u‖)
    {m : ℕ} {ψ₀ : Fin m → Wkp volume 𝒰 2 2} {eqPt : Fin m → ℝ} {δ : ℝ}
    (hdist : h2EquilibriumDist 𝒰 h𝒰.isBounded m ψ₀ eqPt < δ) :
    (∀ i : Fin m, ‖ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)‖ < δ) ∧
    (∀ i : Fin m,
      let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
        isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
      ‖W1p.value (Wkp.firstOrder 1 (ψ₀ i) - W1p.const (eqPt i))‖ < δ) ∧
    (∀ i : Fin m, ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      |(Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x - eqPt i| ≤ C_H2 * δ) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hnorm_lt : ∀ i : Fin m, ‖ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)‖ < δ := fun i ↦ by
    have hle : ‖ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)‖ ^ 2 ≤
        ∑ j : Fin m, ‖ψ₀ j - wkpConst h𝒰.isBounded 2 (eqPt j)‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m ↦ ‖ψ₀ j - wkpConst h𝒰.isBounded 2 (eqPt j)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    calc ‖ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)‖
        = Real.sqrt (‖ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ h2EquilibriumDist 𝒰 h𝒰.isBounded m ψ₀ eqPt := by
          rw [h2EquilibriumDist_def]; exact Real.sqrt_le_sqrt hle
      _ < δ := hdist
  refine ⟨hnorm_lt, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hfo : Wkp.firstOrder 1 (ψ₀ i) - W1p.const (eqPt i) =
        Wkp.firstOrder 1 (ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)) := by
      rw [← firstOrder_wkpConst_eq h𝒰.isBounded (eqPt i), ← Wkp.firstOrderL_apply 1,
        ← Wkp.firstOrderL_apply 1, ← Wkp.firstOrderL_apply 1, map_sub]
    rw [hfo, Wkp.value_firstOrder 1]
    exact (Wkp.norm_value_le 2 _).trans_lt (hnorm_lt i)
  · have hv_sub : Wkp.value 2 (ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)) =
        Wkp.value 2 (ψ₀ i) - Wkp.value 2 (wkpConst h𝒰.isBounded 2 (eqPt i)) := by
      rw [← Wkp.valueL_apply 2, map_sub, Wkp.valueL_apply 2, Wkp.valueL_apply 2]
    filter_upwards [hSob (ψ₀ i - wkpConst h𝒰.isBounded 2 (eqPt i)),
      Lp.coeFn_sub (Wkp.value 2 (ψ₀ i)) (Wkp.value 2 (wkpConst h𝒰.isBounded 2 (eqPt i))),
      wkpConst_value_ae h𝒰.isBounded 2 (eqPt i)] with x hx hsub hcw
    rw [hv_sub, hsub, Pi.sub_apply, hcw] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (hnorm_lt i).le hC_pos.le)

end Papers.arxiv_2405_15532
