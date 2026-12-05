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

public import Papers.arxiv_2405_15532.ParabolicComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Exponentially Damped `L²` Decay and Parabolic Volterra Dissipation Identity

This module establishes the exponentially damped `L²(𝒰)` variation-of-constants energy inequality
and asymptotic `L²(𝒰)` decay as `t → ∞`, together with the scalar Volterra function
`z - z* - z* log(z / z*)` and its Bochner–Sobolev parabolic dissipation identity along uniformly
positive bounded `IsLinearNeumannParabolicSolution` trajectories for `arXiv:2405.15532v1`, proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».norm_sq_le_of_damped_linear_parabolic`,
  `tendsto_norm_zero_of_damped_linear_parabolic`: exponentially damped `L²(𝒰)`
  variation-of-constants energy inequality and asymptotic decay as `t → ∞`.
- `Papers.«arxiv-2405.15532».volterraFun`, `volterra_parabolic_dissipation_eq`: the scalar
  Volterra function `z - z* - z* log(z / z*)` and exact Bochner–Sobolev parabolic dissipation
  identity along uniformly positive bounded trajectories.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 5 (`\label{S5}`), Section 6 (`\label{S6}`, `\label{E6.1}`), Section 7.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_aux (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-! ### Exponentially damped linear `L²(𝒰)` energy bound and asymptotic decay -/

/-- Exponentially damped `L²(𝒰)` energy inequality for `∂_t w - d Δ w = -α w + g` with
homogeneous Neumann boundary conditions on `[0, T]`. -/
theorem norm_sq_le_of_damped_linear_parabolic
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {T d α : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hα : 0 < α)
    {w₀ : W1p volume 𝒰 2} {g w' : ℝ → SpatialL2 𝒰} {w : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ w₀
      (fun t ↦ d⁻¹ • (-(α • W1p.value (w t)) + g t)) w w')
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W1p.value (w t)‖ ^ 2 ≤
      Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 +
        α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 := by
  have := isFiniteMeasure_restrict_Ioo_aux 0 T
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hw_cont, _, _, _, _⟩
  have hv_sol := isLinearNeumannParabolicSolution_exp_mul hT (α / 2) hsol
  have hen := linearNeumannParabolic_l2_energy_identity hT hv_sol ht
  let v : ℝ → W1p volume 𝒰 2 := fun s ↦ Real.exp ((α / 2) * s) • w s
  let H : ℝ → SpatialL2 𝒰 := fun s ↦ Real.exp ((α / 2) * s) •
    (d⁻¹ • (-(α • W1p.value (w s)) + g s) + (d⁻¹ * (α / 2)) • W1p.value (w s))
  have hv_val : ∀ s, W1p.value (v s) = Real.exp ((α / 2) * s) • W1p.value (w s) := fun s ↦ by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  have hexp_sq : ∀ s, Real.exp ((α / 2) * s) ^ 2 = Real.exp (α * s) := fun s ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hinner_le : ∀ s, ⟪H s, W1p.value (v s)⟫_ℝ ≤
      (d⁻¹ / (2 * α)) * (Real.exp (α * s) * ‖g s‖ ^ 2) := fun s ↦ by
    simp only [H, hv_val, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm (g s) (W1p.value (w s))
    have hyoung : ‖g s‖ * ‖W1p.value (w s)‖ ≤
        (α / 2) * ‖W1p.value (w s)‖ ^ 2 + (2 * α)⁻¹ * ‖g s‖ ^ 2 := by
      have hdiv := div_nonneg (sq_nonneg (α * ‖W1p.value (w s)‖ - ‖g s‖))
        (by positivity : 0 ≤ 2 * α)
      have heq : (α * ‖W1p.value (w s)‖ - ‖g s‖) ^ 2 / (2 * α) =
          (α / 2) * ‖W1p.value (w s)‖ ^ 2 + (2 * α)⁻¹ * ‖g s‖ ^ 2 -
            ‖g s‖ * ‖W1p.value (w s)‖ := by field_simp; ring
      linarith
    have hle := mul_le_mul_of_nonneg_left (hcs.trans hyoung)
      (by positivity : 0 ≤ d⁻¹ * Real.exp ((α / 2) * s) ^ 2)
    have hid1 : Real.exp ((α / 2) * s) *
        (d⁻¹ * (-(α * (Real.exp ((α / 2) * s) * ‖W1p.value (w s)‖ ^ 2)) +
          Real.exp ((α / 2) * s) * ⟪g s, W1p.value (w s)⟫_ℝ) +
        d⁻¹ * (α / 2) * (Real.exp ((α / 2) * s) * ‖W1p.value (w s)‖ ^ 2)) =
        -(d⁻¹ * (α / 2) * Real.exp ((α / 2) * s) ^ 2 * ‖W1p.value (w s)‖ ^ 2) +
          (d⁻¹ * Real.exp ((α / 2) * s) ^ 2) * ⟪g s, W1p.value (w s)⟫_ℝ := by ring
    have hid2 : -(d⁻¹ * (α / 2) * Real.exp ((α / 2) * s) ^ 2 * ‖W1p.value (w s)‖ ^ 2) +
        (d⁻¹ * Real.exp ((α / 2) * s) ^ 2) *
          ((α / 2) * ‖W1p.value (w s)‖ ^ 2 + (2 * α)⁻¹ * ‖g s‖ ^ 2) =
        (d⁻¹ / (2 * α)) * (Real.exp (α * s) * ‖g s‖ ^ 2) := by
      rw [← hexp_sq s]; field_simp; ring
    linarith
  have hw_mem : MemLp (fun s ↦ W1p.value (w s)) 2 (volume.restrict (Ioo 0 T)) :=
    (((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
      hw_cont).congr fun s _ ↦ (W1p.valueL_apply (w s)).symm).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hexp_bdd : ∀ c : ℝ, MemLp (fun s ↦ Real.exp (c * s)) ∞ (volume.restrict (Ioo 0 T)) :=
    fun c ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ∞
  have hH_mem : MemLp H 2 (volume.restrict (Ioo 0 T)) := (hexp_bdd (α / 2)).smul
    ((((hw_mem.const_smul α).neg.add hg).const_smul d⁻¹).add (hw_mem.const_smul (d⁻¹ * (α / 2))))
  have hv_mem : MemLp (fun s ↦ W1p.value (v s)) 2 (volume.restrict (Ioo 0 T)) :=
    (funext hv_val : (fun s ↦ W1p.value (v s)) = _) ▸ (hexp_bdd (α / 2)).smul hw_mem
  have hint_lhs : IntervalIntegrable (fun s ↦ ⟪H s, W1p.value (v s)⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (IntegrableOn.mono_set (hH_mem.integrable_inner hv_mem) (Ioo_subset_Ioo_right ht.2))
  have hg_sq_int : IntegrableOn (fun s ↦ Real.exp (α * s) * ‖g s‖ ^ 2) (Ioo 0 T) volume :=
    ((hexp_bdd α).smul (memLp_one_iff_integrable.mpr
      (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))).integrable le_rfl
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (d⁻¹ / (2 * α)) * (Real.exp (α * s) * ‖g s‖ ^ 2)) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (hg_sq_int.mono_set (Ioo_subset_Ioo_right ht.2))).const_mul _
  have hint_le : ∫ s in (0 : ℝ)..t, ⟪H s, W1p.value (v s)⟫_ℝ ≤
      (d⁻¹ / (2 * α)) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * ‖g s‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s _ ↦ hinner_le s
  have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
  have hvt_norm : ‖W1p.value (v t)‖ ^ 2 = Real.exp (α * t) * ‖W1p.value (w t)‖ ^ 2 := by
    rw [hv_val t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hexp_sq t]
  change (d⁻¹ / 2) * ‖W1p.value (v t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2 =
    (d⁻¹ / 2) * ‖W1p.value w₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪H s, W1p.value (v s)⟫_ℝ at hen
  rw [hvt_norm] at hen
  have hbase : (d⁻¹ / 2) * (Real.exp (α * t) * ‖W1p.value (w t)‖ ^ 2) ≤
      (d⁻¹ / 2) * ‖W1p.value w₀‖ ^ 2 +
        (d⁻¹ / (2 * α)) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * ‖g s‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2 * d * Real.exp (-α * t))
  have hlhs_eq : (2 * d * Real.exp (-α * t)) *
      ((d⁻¹ / 2) * (Real.exp (α * t) * ‖W1p.value (w t)‖ ^ 2)) = ‖W1p.value (w t)‖ ^ 2 := by
    have hexp0 : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
    calc (2 * d * Real.exp (-α * t)) * ((d⁻¹ / 2) * (Real.exp (α * t) * ‖W1p.value (w t)‖ ^ 2))
        = (d * d⁻¹) * (Real.exp (-α * t) * Real.exp (α * t)) * ‖W1p.value (w t)‖ ^ 2 := by ring
      _ = ‖W1p.value (w t)‖ ^ 2 := by rw [mul_inv_cancel₀ hd.ne', hexp0]; ring
  have hrhs_eq : (2 * d * Real.exp (-α * t)) *
      ((d⁻¹ / 2) * ‖W1p.value w₀‖ ^ 2 +
        (d⁻¹ / (2 * α)) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * ‖g s‖ ^ 2) =
      Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 +
        α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 := by
    have hd1 : (2 * d * Real.exp (-α * t)) * ((d⁻¹ / 2) * ‖W1p.value w₀‖ ^ 2) =
        Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 := by field_simp
    have hd2 : (2 * d * Real.exp (-α * t)) *
        ((d⁻¹ / (2 * α)) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * ‖g s‖ ^ 2) =
        α⁻¹ * (Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * ‖g s‖ ^ 2) := by
      field_simp
    rw [mul_add, hd1, hd2, ← intervalIntegral.integral_const_mul]
    congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- Asymptotic `L²(𝒰)` norm convergence `‖w(t)‖_{L²} → 0` as `t → ∞` for a global solution of
`∂_t w - d Δ w = -α w + g` (`d > 0`, `α > 0`) when `‖g(t)‖_{L²} → 0`. -/
theorem tendsto_norm_zero_of_damped_linear_parabolic
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {d α : ℝ} (hd : 0 < d) (hα : 0 < α)
    {w₀ : W1p volume 𝒰 2} {g : ℝ → SpatialL2 𝒰} {w : ℝ → W1p volume 𝒰 2}
    (hsol : ∀ b : ℝ, 0 < b → ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 b d⁻¹ w₀
        (fun t ↦ d⁻¹ • (-(α • W1p.value (w t)) + g t)) w w')
    (hg_mem : ∀ b : ℝ, 0 < b → MemLp g 2 (volume.restrict (Ioo 0 b)))
    (hg_tendsto : Tendsto (fun t ↦ ‖g t‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖W1p.value (w t)‖) atTop (𝓝 0) := by
  suffices hsq : Tendsto (fun t ↦ ‖W1p.value (w t)‖ ^ 2) atTop (𝓝 0) by
    exact ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsq).congr fun t ↦
      Real.sqrt_sq (norm_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := α * Real.sqrt (ε / 6)
  have hδ : 0 < δ := mul_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hδ_sq : α⁻¹ * (α⁻¹ * δ ^ 2) = ε / 6 := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tendsto δ hδ
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_le : ∀ s ≥ T₁, ‖g s‖ ^ 2 ≤ δ ^ 2 := fun s hs ↦ by
    have hlt := hT₀ s ((le_max_left _ _).trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  let C₁ : ℝ := ‖W1p.value w₀‖ ^ 2 + α⁻¹ * ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * ‖g s‖ ^ 2
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-α * t) * (|C₁| + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))).mul_const (|C₁| + 1)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_zero (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := hT₁_pos.trans_le ht₁
  obtain ⟨w', hw'_sol⟩ := hsol t ht_pos
  have hbd := norm_sq_le_of_damped_linear_parabolic ht_pos.le hd hα hw'_sol
    (hg_mem t ht_pos) ⟨ht_pos.le, le_rfl⟩
  have hint_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖ ^ 2) volume a b := by
    intro a b ha hab hbt
    have := isFiniteMeasure_restrict_Ioo_aux 0 t
    have hg1 : MemLp (fun s ↦ ‖g s‖ ^ 2) 1 (volume.restrict (Ioo 0 t)) :=
      memLp_one_iff_integrable.mpr ((hg_mem t ht_pos).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    have hexp_b : MemLp (fun s ↦ Real.exp (-α * (t - s))) ∞ (volume.restrict (Ioo 0 t)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ∞
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (IntegrableOn.mono_set ((hexp_b.smul hg1).integrable le_rfl) (Ioo_subset_Ioo ha hbt))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_int 0 T₁ le_rfl hT₁_pos.le ht₁) (hint_int T₁ t hT₁_pos.le ht₁ le_rfl)] at hbd
  have hpart1 : ∫ s in (0 : ℝ)..T₁, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 =
      Real.exp (-α * t) * ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * ‖g s‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_cont : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hpart2 : ∫ s in T₁..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤ α⁻¹ * δ ^ 2 := by
    have hmono : ∫ s in T₁..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤
        ∫ s in T₁..t, Real.exp (-α * (t - s)) * δ ^ 2 :=
      intervalIntegral.integral_mono_on ht₁ (hint_int T₁ t hT₁_pos.le ht₁ le_rfl)
        ((hexp_cont.mul continuous_const).intervalIntegrable T₁ t) fun s hs ↦
          mul_le_mul_of_nonneg_left (hg_le s hs.1) (Real.exp_pos _).le
    have hexp_int : ∫ s in T₁..t, Real.exp (-α * (t - s)) =
        α⁻¹ * (1 - Real.exp (-α * (t - T₁))) := by
      have hderiv : ∀ s ∈ uIcc T₁ t,
          HasDerivAt (fun r ↦ α⁻¹ * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s := by
        intro s _
        have hd1 : HasDerivAt (fun r ↦ -α * (t - r)) α s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
        exact (hd1.exp.const_mul α⁻¹).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable T₁ t)]
      simp [sub_self, mul_sub, mul_one]
    rw [intervalIntegral.integral_mul_const, hexp_int] at hmono
    have hle1 : 1 - Real.exp (-α * (t - T₁)) ≤ 1 := by linarith [Real.exp_pos (-α * (t - T₁))]
    have hle2 : α⁻¹ * (1 - Real.exp (-α * (t - T₁))) * δ ^ 2 ≤ α⁻¹ * 1 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (inv_pos.mpr hα).le) (sq_nonneg δ)
    linarith
  have hdec : Real.exp (-α * t) * C₁ < ε / 2 := by
    have hlt := hT₂ t ht₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
      at hlt
    exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₁] : C₁ ≤ |C₁| + 1)
      (Real.exp_pos _).le).trans_lt hlt
  have hcomb : Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 +
      α⁻¹ * ((∫ s in (0 : ℝ)..T₁, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2) +
        ∫ s in T₁..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2) < ε := by
    rw [hpart1, mul_add]
    have h1 : Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 +
        α⁻¹ * (Real.exp (-α * t) * ∫ s in (0 : ℝ)..T₁, Real.exp (α * s) * ‖g s‖ ^ 2) =
        Real.exp (-α * t) * C₁ := by dsimp only [C₁]; ring
    have h2 : α⁻¹ * ∫ s in T₁..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤ ε / 6 :=
      hδ_sq ▸ mul_le_mul_of_nonneg_left hpart2 (inv_pos.mpr hα).le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  exact hbd.trans_lt hcomb

/-! ### Volterra function and Bochner–Sobolev parabolic dissipation identity -/

/-- Scalar Volterra Lyapunov function `z - z* - z* log(z / z*)`. -/
noncomputable def volterraFun (zStar z : ℝ) : ℝ :=
  z - zStar - zStar * Real.log (z / zStar)

/-- Unfolding identity for `volterraFun`. -/
theorem volterraFun_def (zStar z : ℝ) :
    volterraFun zStar z = z - zStar - zStar * Real.log (z / zStar) := by
  rfl

/-- Non-negativity `0 ≤ volterraFun zStar z` on `(0, ∞) × (0, ∞)`. -/
theorem volterraFun_nonneg {zStar z : ℝ} (hzStar : 0 < zStar) (hz : 0 < z) :
    0 ≤ volterraFun zStar z := by
  rw [volterraFun_def]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hz hzStar)
  have hmul := mul_le_mul_of_nonneg_left hlog hzStar.le
  have hcancel : zStar * (z / zStar - 1) = z - zStar := by
    rw [mul_sub, mul_one, mul_div_cancel₀ z hzStar.ne']
  linarith

/-- Strict minimizer characterization `volterraFun zStar z = 0 ↔ z = zStar` on `(0, ∞)`. -/
theorem volterraFun_eq_zero_iff {zStar z : ℝ} (hzStar : 0 < zStar) (hz : 0 < z) :
    volterraFun zStar z = 0 ↔ z = zStar := by
  rw [volterraFun_def]
  constructor
  · intro h0
    by_contra hne
    have hq_pos : 0 < z / zStar := div_pos hz hzStar
    have hq_ne : z / zStar - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hzStar.ne').mp hne)
    have hlog_eq : Real.log (z / zStar) = z / zStar - 1 := by
      apply mul_left_cancel₀ hzStar.ne'
      have hcancel : zStar * (z / zStar - 1) = z - zStar := by
        rw [mul_sub, mul_one, mul_div_cancel₀ z hzStar.ne']
      linarith
    have hexp_lt := Real.add_one_lt_exp hq_ne
    rw [← hlog_eq, Real.exp_log hq_pos] at hexp_lt
    linarith
  · rintro rfl
    rw [div_self hzStar.ne', Real.log_one, mul_zero, sub_self, sub_zero]

private noncomputable def volterraDerivClamp (zStar m₁ r : ℝ) : ℝ :=
  if m₁ ≤ r then 1 - zStar / r else (1 - zStar / m₁) + (zStar / m₁ ^ 2) * (r - m₁)

private lemma hasDerivAt_volterraDerivClamp {zStar m₁ : ℝ} (hm₁ : 0 < m₁) (r : ℝ) :
    HasDerivAt (volterraDerivClamp zStar m₁) (zStar / max r m₁ ^ 2) r := by
  have hd_left : ∀ x ≤ m₁,
      HasDerivWithinAt (volterraDerivClamp zStar m₁) (zStar / m₁ ^ 2) (Iic m₁) x := fun x hx ↦ by
    have haff : HasDerivAt (fun y ↦ (1 - zStar / m₁) + (zStar / m₁ ^ 2) * (y - m₁))
        (zStar / m₁ ^ 2) x :=
      ((((hasDerivAt_id x).sub_const m₁).const_mul (zStar / m₁ ^ 2)).const_add
        (1 - zStar / m₁)).congr_deriv (by ring)
    refine haff.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · dsimp only [volterraDerivClamp]; split_ifs with hmy
      · rw [le_antisymm hy hmy]; ring
      · rfl
    · dsimp only [volterraDerivClamp]; split_ifs with hmx
      · rw [le_antisymm hx hmx]; ring
      · rfl
  have hd_right : ∀ x ≥ m₁,
      HasDerivWithinAt (volterraDerivClamp zStar m₁) (zStar / x ^ 2) (Ici m₁) x := fun x hx ↦ by
    have hinv : HasDerivAt (fun y ↦ 1 - zStar * y⁻¹) (zStar / x ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_inv (hm₁.trans_le hx).ne').const_mul zStar)).congr_deriv (by ring)
    refine hinv.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · simp [volterraDerivClamp, show m₁ ≤ y from hy, div_eq_mul_inv]
    · simp [volterraDerivClamp, hx, div_eq_mul_inv]
  rcases lt_trichotomy r m₁ with hlt | heq | hgt
  · rw [max_eq_right hlt.le]; exact (hd_left r hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · subst heq; rw [max_self]
    have hunion : Iic r ∪ Ici r = univ := by ext y; simp
    exact hasDerivWithinAt_univ.mp (hunion ▸ (hd_left r le_rfl).union (hd_right r le_rfl))
  · rw [max_eq_left hgt.le]; exact (hd_right r hgt.le).hasDerivAt (Ici_mem_nhds hgt)

private lemma contDiff_volterraDerivClamp {zStar m₁ : ℝ} (hm₁ : 0 < m₁) :
    ContDiff ℝ 1 (volterraDerivClamp zStar m₁) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hasDerivAt_volterraDerivClamp hm₁ r).differentiableAt, ?_⟩
  rw [show deriv (volterraDerivClamp zStar m₁) = fun r ↦ zStar / max r m₁ ^ 2 from
    funext fun r ↦ (hasDerivAt_volterraDerivClamp hm₁ r).deriv]
  exact continuous_const.div ((continuous_id.max continuous_const).pow 2) fun r ↦
    pow_ne_zero 2 (hm₁.trans_le (le_max_right r m₁)).ne'

private lemma nnnorm_deriv_volterraDerivClamp_le {zStar m₁ : ℝ} (hz : 0 < zStar) (hm₁ : 0 < m₁)
    (r : ℝ) : ‖deriv (volterraDerivClamp zStar m₁) r‖₊ ≤ (zStar / m₁ ^ 2).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (div_nonneg hz.le (sq_nonneg m₁)),
    (hasDerivAt_volterraDerivClamp hm₁ r).deriv,
    Real.norm_of_nonneg (div_nonneg hz.le (pow_pos (hm₁.trans_le (le_max_right r m₁)) 2).le)]
  exact div_le_div_of_nonneg_left hz.le (pow_pos hm₁ 2)
    (pow_le_pow_left₀ hm₁.le (le_max_right r m₁) 2)

private lemma hasDerivAt_volterraFun {zStar r : ℝ} (hz : 0 < zStar) (hr : 0 < r) :
    HasDerivAt (volterraFun zStar) (1 - zStar / r) r := by
  have hd_log : HasDerivAt (fun y ↦ Real.log (y / zStar)) r⁻¹ r :=
    (((hasDerivAt_id' r).div_const zStar).log (div_pos hr hz).ne').congr_deriv (by field_simp)
  change HasDerivAt (fun y ↦ y - zStar - zStar * Real.log (y / zStar)) (1 - zStar / r) r
  exact (((hasDerivAt_id' r).sub_const zStar).sub (hd_log.const_mul zStar)).congr_deriv (by ring)

private lemma integral_volterraDerivClamp_eq_sub {zStar m₁ y : ℝ} (hz : 0 < zStar)
    (hm₁ : 0 < m₁) (hy : m₁ ≤ y) :
    ∫ r in m₁..y, volterraDerivClamp zStar m₁ r =
      volterraFun zStar y - volterraFun zStar m₁ := by
  have hcongr : ∫ r in m₁..y, volterraDerivClamp zStar m₁ r = ∫ r in m₁..y, (1 - zStar / r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hy] at hr; simp [volterraDerivClamp, hr.1]
  have hcont : ContinuousOn (fun r ↦ 1 - zStar / r) (Icc m₁ y) :=
    continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun r hr ↦ (hm₁.trans_le hr.1).ne')
  rw [hcongr]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_volterraFun hz (hm₁.trans_le ((uIcc_of_le hy ▸ hr).1)))
    (hcont.intervalIntegrable_of_Icc hy)

/-- Quadratic coercivity lower bound `(z* / (2 M²)) (z - z*)² ≤ volterraFun z* z` for all
`0 < z ≤ M` and `0 < z* ≤ M`. -/
theorem sq_sub_le_volterraFun_of_le {zStar z M : ℝ} (hzStar : 0 < zStar) (hz : 0 < z)
    (hzStarM : zStar ≤ M) (hzM : z ≤ M) :
    (zStar / (2 * M ^ 2)) * (z - zStar) ^ 2 ≤ volterraFun zStar z := by
  have hM : 0 < M := hzStar.trans_le hzStarM
  let g : ℝ → ℝ := fun y ↦ volterraFun zStar y - (zStar / (2 * M ^ 2)) * (y - zStar) ^ 2
  have hg_star : g zStar = 0 := by
    simp [g, (volterraFun_eq_zero_iff hzStar hzStar).mpr rfl]
  have hg_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt g ((y - zStar) * (M ^ 2 - y * zStar) / (y * M ^ 2)) y := fun y hy ↦ by
    have hd_sq : HasDerivAt (fun r ↦ (zStar / (2 * M ^ 2)) * (r - zStar) ^ 2)
        ((zStar / M ^ 2) * (y - zStar)) y :=
      ((((hasDerivAt_id' y).sub_const zStar).pow 2).const_mul
        (zStar / (2 * M ^ 2))).congr_deriv (by norm_num; field_simp [hM.ne'])
    exact ((hasDerivAt_volterraFun hzStar hy).sub hd_sq).congr_deriv (by
      have hy0 := hy.ne'; have hM0 := hM.ne'; field_simp)
  suffices h0 : 0 ≤ g z by dsimp only [g] at h0; linarith
  rcases lt_trichotomy z zStar with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y ↦ (y - zStar) * (M ^ 2 - y * zStar) / (y * M ^ 2)) hlt
      (fun y hy ↦ (hg_deriv y (hz.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg_deriv y (hz.trans hy.1))
    have hc_pos : 0 < c := hz.trans hc.1
    have hc_nonpos : (c - zStar) * (M ^ 2 - c * zStar) / (c * M ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2])
        (by nlinarith [hc.2])) (by positivity)
    rw [hg_star, zero_sub] at hslope
    have h1 : -g z ≤ 0 := by
      have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hc_nonpos); linarith
    linarith
  · rw [hg_star]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y ↦ (y - zStar) * (M ^ 2 - y * zStar) / (y * M ^ 2)) hgt
      (fun y hy ↦ (hg_deriv y (hzStar.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg_deriv y (hzStar.trans hy.1))
    have hc_pos : 0 < c := hzStar.trans hc.1
    have hc_nonneg : 0 ≤ (c - zStar) * (M ^ 2 - c * zStar) / (c * M ^ 2) :=
      div_nonneg (mul_nonneg (by linarith [hc.1]) (by nlinarith [hc.2])) (by positivity)
    rw [hg_star, sub_zero] at hslope
    exact ((div_nonneg_iff.mp (hslope ▸ hc_nonneg)).resolve_right
      fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hgt))).1

/-- Quadratic upper bound `volterraFun z* z ≤ (z* / (2 m₁²)) (z - z*)²` for all `0 < m₁ ≤ z*` and
`m₁ ≤ z`. -/
theorem volterraFun_le_sq_sub_of_ge {zStar z m₁ : ℝ} (hm₁ : 0 < m₁)
    (hmStar : m₁ ≤ zStar) (hmz : m₁ ≤ z) :
    volterraFun zStar z ≤ (zStar / (2 * m₁ ^ 2)) * (z - zStar) ^ 2 := by
  have hzStar : 0 < zStar := hm₁.trans_le hmStar
  have hz : 0 < z := hm₁.trans_le hmz
  let g : ℝ → ℝ := fun y ↦ (zStar / (2 * m₁ ^ 2)) * (y - zStar) ^ 2 - volterraFun zStar y
  have hg_star : g zStar = 0 := by
    simp [g, (volterraFun_eq_zero_iff hzStar hzStar).mpr rfl]
  have hg_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt g ((y - zStar) * (y * zStar - m₁ ^ 2) / (y * m₁ ^ 2)) y := fun y hy ↦ by
    have hd_sq : HasDerivAt (fun r ↦ (zStar / (2 * m₁ ^ 2)) * (r - zStar) ^ 2)
        ((zStar / m₁ ^ 2) * (y - zStar)) y :=
      ((((hasDerivAt_id' y).sub_const zStar).pow 2).const_mul
        (zStar / (2 * m₁ ^ 2))).congr_deriv (by norm_num; field_simp [hm₁.ne'])
    exact (hd_sq.sub (hasDerivAt_volterraFun hzStar hy)).congr_deriv (by
      have hy0 := hy.ne'; have hm0 := hm₁.ne'; field_simp)
  suffices h0 : 0 ≤ g z by dsimp only [g] at h0; linarith
  rcases lt_trichotomy z zStar with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y ↦ (y - zStar) * (y * zStar - m₁ ^ 2) / (y * m₁ ^ 2)) hlt
      (fun y hy ↦ (hg_deriv y (hz.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg_deriv y (hz.trans hy.1))
    have hc_pos : 0 < c := hz.trans hc.1
    have hc_nonpos : (c - zStar) * (c * zStar - m₁ ^ 2) / (c * m₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2])
        (by nlinarith [hc.1])) (by positivity)
    rw [hg_star, zero_sub] at hslope
    have h1 : -g z ≤ 0 := by
      have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hc_nonpos); linarith
    linarith
  · rw [hg_star]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y ↦ (y - zStar) * (y * zStar - m₁ ^ 2) / (y * m₁ ^ 2)) hgt
      (fun y hy ↦ (hg_deriv y (hzStar.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hg_deriv y (hzStar.trans hy.1))
    have hc_pos : 0 < c := hzStar.trans hc.1
    have hc_nonneg : 0 ≤ (c - zStar) * (c * zStar - m₁ ^ 2) / (c * m₁ ^ 2) :=
      div_nonneg (mul_nonneg (by linarith [hc.1]) (by nlinarith [hc.1])) (by positivity)
    rw [hg_star, sub_zero] at hslope
    exact ((div_nonneg_iff.mp (hslope ▸ hc_nonneg)).resolve_right
      fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hgt))).1

/-- Bochner–Sobolev parabolic Volterra dissipation identity along uniformly positive bounded
solutions of `∂_t u - d Δ u = h` with homogeneous Neumann boundary conditions. -/
theorem volterra_parabolic_dissipation_eq
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {T d zStar m₁ M₁ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hz : 0 < zStar)
    (hm₁ : 0 < m₁) (hmM : m₁ ≤ M₁)
    {u₀ : W1p volume 𝒰 2} {h u' : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hsol : IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ u₀ (fun t ↦ d⁻¹ • h t) u u')
    (hbds : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      m₁ ≤ W1p.value (u t) x ∧ W1p.value (u t) x ≤ M₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), volterraFun zStar (W1p.value (u t) x)) -
      (∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), volterraFun zStar (W1p.value u₀ x)) =
      ∫ s in (0 : ℝ)..t,
        ((∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            (1 - zStar / W1p.value (u s) x) * h s x) -
          d * zStar * ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
            ‖W1p.gradient (u s) x‖ ^ 2 / (W1p.value (u s) x) ^ 2) := by
  have := isFiniteMeasure_restrict_of_isBounded hBdd
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨_, hu0, hu'_mem, hu_ftc, hpde⟩
  let ψ : ℝ → ℝ := volterraDerivClamp zStar m₁
  let K : ℝ≥0 := (zStar / m₁ ^ 2).toNNReal
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_volterraDerivClamp hm₁
  have hψ_K : ∀ r, ‖deriv ψ r‖₊ ≤ K := nnnorm_deriv_volterraDerivClamp_le hz hm₁
  have hψ_lip : LipschitzWith K ψ :=
    lipschitzWith_of_nnNorm_deriv_le (hψ_cd.differentiable one_ne_zero) hψ_K
  let ψ₀ : ℝ → ℝ := fun r ↦ ψ r - ψ 0
  have hψ₀_cd : ContDiff ℝ 1 ψ₀ := hψ_cd.sub contDiff_const
  have hψ₀_K : ∀ r, ‖deriv ψ₀ r‖₊ ≤ K := fun r ↦ by rw [deriv_sub_const]; exact hψ_K r
  have hψ₀_0 : ψ₀ 0 = 0 := sub_self (ψ 0)
  let v : W1p volume 𝒰 2 → W1p volume 𝒰 2 := fun w ↦
    W1p.contDiffComp ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w + W1p.const (ψ 0)
  have hv_ae : ∀ w : W1p volume 𝒰 2,
      (W1p.value (v w) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦ ψ (W1p.value w x) :=
    fun w ↦ by
      have hv_add : W1p.value (v w) =
          W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w) +
            W1p.value (W1p.const (ψ 0)) := by
        rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      rw [hv_add, W1p.value_const]
      filter_upwards [Lp.coeFn_add
          (W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w))
          (Lp.const 2 μ (ψ 0)),
        W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w,
        Lp.coeFn_const 2 μ (ψ 0)] with x hadd hcomp hc
      rw [hadd, Pi.add_apply, hcomp, hc, Function.const_apply]; dsimp only [ψ₀]; ring
  have hv_eq_lip : ∀ w : W1p volume 𝒰 2,
      lipschitzCompLp hψ_lip (W1p.value w) = W1p.value (v w) := fun w ↦
    Lp.ext_iff.mpr ((coeFn_lipschitzCompLp hψ_lip (W1p.value w)).trans (hv_ae w).symm)
  have hg_ae : ∀ w : W1p volume 𝒰 2, (∀ᵐ x ∂μ, m₁ ≤ W1p.value w x) →
      (W1p.gradient (v w) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ]
        fun x ↦ (zStar / W1p.value w x ^ 2) • W1p.gradient w x := fun w hw ↦ by
    have hg_add : W1p.gradient (v w) =
        W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w) := by
      rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, add_zero]
    rw [hg_add]
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hψ₀_cd hψ₀_K hψ₀_0 w, hw]
      with x hcomp hwx
    rw [hcomp, deriv_sub_const, (hasDerivAt_volterraDerivClamp hm₁ (W1p.value w x)).deriv,
      max_eq_left hwx]
  have hint_vol : ∀ w : W1p volume 𝒰 2,
      (∀ᵐ x ∂μ, m₁ ≤ W1p.value w x ∧ W1p.value w x ≤ M₁) →
        Integrable (fun x ↦ volterraFun zStar (W1p.value w x)) μ := fun w hw ↦ by
    have hcont : ContinuousOn (volterraFun zStar) (Icc m₁ M₁) :=
      (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul
        ((continuousOn_id.div_const zStar).log fun y hy ↦ (div_pos (hm₁.trans_le hy.1) hz).ne'))
    obtain ⟨ymax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM) hcont.norm
    have hmeas : Measurable (volterraFun zStar) := (measurable_id.sub measurable_const).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const zStar)))
    refine Integrable.of_bound
      (hmeas.comp_aemeasurable (Lp.aestronglyMeasurable (W1p.value w)).aemeasurable
        |>.aestronglyMeasurable) ‖volterraFun zStar ymax‖ ?_
    filter_upwards [hw] with x hx
    exact isMaxOn_iff.mp hmax (W1p.value w x) hx
  have hprim_eq : ∀ w : W1p volume 𝒰 2,
      (∀ᵐ x ∂μ, m₁ ≤ W1p.value w x ∧ W1p.value w x ≤ M₁) →
        ∫ x, (∫ r in m₁..(W1p.value w x), ψ r) ∂μ =
          (∫ x, volterraFun zStar (W1p.value w x) ∂μ) - ∫ x, volterraFun zStar m₁ ∂μ := by
    intro w hw
    have hcongr : ∫ x, (∫ r in m₁..(W1p.value w x), ψ r) ∂μ =
        ∫ x, (volterraFun zStar (W1p.value w x) - volterraFun zStar m₁) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hw] with x hx
      exact integral_volterraDerivClamp_eq_sub hz hm₁ hx.1
    rw [hcongr, integral_sub (hint_vol w hw) (integrable_const _)]
  have hbds0 : ∀ᵐ x ∂μ, m₁ ≤ W1p.value u₀ x ∧ W1p.value u₀ x ≤ M₁ := hu0 ▸ hbds 0 ⟨le_rfl, hT⟩
  have hchain := integral_lipschitz_primitive_bochner_eq hT hψ_lip m₁ hu'_mem hu_ftc ht
  rw [hprim_eq (u t) (hbds t ht), hprim_eq u₀ hbds0] at hchain
  have hlhs_sub : (∫ x, volterraFun zStar (W1p.value (u t) x) ∂μ) -
      (∫ x, volterraFun zStar (W1p.value u₀ x) ∂μ) =
      ∫ s in (0 : ℝ)..t, ⟪u' s, lipschitzCompLp hψ_lip (W1p.value (u s))⟫_ℝ := by linarith
  rw [hlhs_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hpde_ae : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → ∀ w : W1p volume 𝒰 2,
      d⁻¹ * ⟪u' s, W1p.value w⟫_ℝ + ⟪W1p.gradient (u s), W1p.gradient w⟫_ℝ =
        ⟪d⁻¹ • h s, W1p.value w⟫_ℝ := (ae_restrict_iff' measurableSet_Ioo).mp hpde
  have hne_t : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hpde_ae, hne_t] with s hs_pde hs_ne hs_mem
  rw [uIoc_of_le ht.1] at hs_mem
  have hs_Ioo : s ∈ Ioo 0 T := ⟨hs_mem.1, (lt_of_le_of_ne hs_mem.2 hs_ne).trans_le ht.2⟩
  have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_Ioo
  rw [hv_eq_lip (u s)]
  have hmul_d := congr_arg (d * ·) (hs_pde hs_Ioo (v (u s)))
  have hu'_eq : ⟪u' s, W1p.value (v (u s))⟫_ℝ =
      d * ⟪d⁻¹ • h s, W1p.value (v (u s))⟫_ℝ -
        d * ⟪W1p.gradient (u s), W1p.gradient (v (u s))⟫_ℝ := by
    have : d * (d⁻¹ * ⟪u' s, W1p.value (v (u s))⟫_ℝ) = ⟪u' s, W1p.value (v (u s))⟫_ℝ := by
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    linarith
  have hh_term : d * ⟪d⁻¹ • h s, W1p.value (v (u s))⟫_ℝ =
      ∫ x, (1 - zStar / W1p.value (u s) x) * h s x ∂μ := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul,
      real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae (u s), hbds s hs_Icc] with x hvx hbx
    rw [RCLike.inner_apply, conj_trivial, hvx]
    dsimp only [ψ, volterraDerivClamp]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hbx.1 hnot, mul_comm]
  have hgrad_term : ⟪W1p.gradient (u s), W1p.gradient (v (u s))⟫_ℝ =
      zStar * ∫ x, ‖W1p.gradient (u s) x‖ ^ 2 / (W1p.value (u s) x) ^ 2 ∂μ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae (u s) ((hbds s hs_Icc).mono fun x hx ↦ hx.1)] with x hgx
    rw [hgx, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [hu'_eq, hh_term, hgrad_term]; ring

end Papers.arxiv_2405_15532
