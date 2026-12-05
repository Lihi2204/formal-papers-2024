module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.ContinuousSDDI

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SumIntegralComparisons

/-!
# Continuous Motsch–Tadmor Flocking, Asymptotic Velocities, and Section 2.2 Errata

This module establishes asymptotic mono-cluster flocking and asymptotic velocity convergence for the
continuous Motsch–Tadmor model (`eq: conti_MT` / `B-0-0-0`), both unconditionally under
`IsMTKernel a c₁ c₂ Lₐ` and in the `[MT14]` setting, proves agreement of asymptotic flocking
velocities, and records
compiled-source counterexamples for Section 2.2 (`\label{B-0-6}`, `\label{B-0-5}` line 2).

## Main declarations

- `continuousMT_flocking_of_isMTKernel`, `continuousMT_v_limit_of_isMTKernel`: unconditional
  continuous flocking and velocity convergence under `IsMTKernel a c₁ c₂ Lₐ` and `0 < κ`.
- `continuousMT_flocking_mt14_of_integral`, `continuousMT_flocking_mt14_of_power`,
  `continuousMT_flocking_mt14`, `continuousMT_v_limit_mt14`: `[MT14]` continuous flocking and
  velocity convergence with explicit `0 < a ≤ 1`, antitonicity, and continuity hypotheses.
- `continuousMT_v_limit_agree`: equality of asymptotic particle velocities under mono-cluster
  flocking.
- `not_lyapunov_B06`, `not_sddi_vel_B05_of_isMTKernel`, `not_conti_flocking_of_isMTKernel`,
  `not_continuous_v_limit_of_isMTKernel`: Section 2.2 counterexamples on genuine `IsMTKernel`
  models.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`), Section 2.2:
  - `\label{B-0-6}`: `not_lyapunov_B06`.
  - `\label{B-0-5}`: `not_sddi_vel_B05_of_isMTKernel`.
  - `\label{thm: conti_flocking}`:
    `continuousMT_flocking_mt14_of_integral`, `continuousMT_flocking_mt14_of_power`,
    `continuousMT_flocking_mt14`, `continuousMT_flocking_of_isMTKernel`,
    `not_conti_flocking_of_isMTKernel`.
  - `\label{cor: continuous_v_limit}` and trailing Remark:
    `continuousMT_v_limit_mt14`, `continuousMT_v_limit_of_isMTKernel`,
    `continuousMT_v_limit_agree`, `not_continuous_v_limit_of_isMTKernel`.

## Formalization Notes

- `\label{B-0-6}` omits `+ κ ∫_0^{𝒟(X^0)} a(η) dη` from the right-hand side (`not_lyapunov_B06`).
- `\label{B-0-5}` (second inequality), and
  `\label{cor: continuous_v_limit}` omit the `[MT14]` hypotheses `a ≤ 1` and antitonicity on
  `[0, ∞)`, failing under standing `\label{as: a}` alone even for `a ≡ 2`
  (`not_sddi_vel_B05_of_isMTKernel`, `not_conti_flocking_of_isMTKernel`,
  `not_continuous_v_limit_of_isMTKernel`); `\label{B-2}` writes `ϕ(s)` in place of `a(s)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

section ContinuousFlocking

private lemma uIcc_subset_Ici_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Set.uIcc u v ⊆ Set.Ici 0 :=
  fun _ hx ↦ (le_min hu hv).trans hx.1

private lemma continuousMT_v_limit_of_decay {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ rate : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 < κ) (hrate : 0 < rate)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hdecay : ∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-rate * t)) :
    ∃ V_inf : ParticleEnsemble N d,
      (∀ i : Fin N, Tendsto (fun t ↦ V t i) atTop (𝓝 (V_inf i))) ∧
      ∀ t ≥ 0, ∀ i : Fin N,
        ‖V t i - V_inf i‖ ≤ (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * t) := by
  have h_mtVel_cont : ∀ i : Fin N,
      ContinuousOn (fun τ ↦ mtVelRHS a κ (X τ) (V τ) i) (Set.Ici 0) := fun i ↦ by
    simp only [mtVelRHS_apply]
    refine ContinuousOn.const_smul (continuousOn_finsetSum _ fun j _ ↦ ?_) κ
    have hw_cont : ContinuousOn (fun s ↦ commWeight a (X s) i j) (Set.Ici 0) := by
      simp_rw [commWeight_def]
      refine ContinuousOn.div ?_ (continuousOn_finsetSum _ fun k _ ↦ ?_) fun s _ ↦ ?_
      · refine ha_cont.comp ((continuousMT_pos_coord_continuousOn hsol i).sub
            (continuousMT_pos_coord_continuousOn hsol j)).norm fun s _ ↦ norm_nonneg _
      · refine ha_cont.comp ((continuousMT_pos_coord_continuousOn hsol i).sub
            (continuousMT_pos_coord_continuousOn hsol k)).norm fun s _ ↦ norm_nonneg _
      · exact (Finset.sum_pos (fun k _ ↦ ha_pos _ (norm_nonneg _)) Finset.univ_nonempty).ne'
    exact hw_cont.smul ((continuousMT_vel_coord_continuousOn hsol j).sub
      (continuousMT_vel_coord_continuousOn hsol i))
  have hint_vel : ∀ i : Fin N, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      V t i - V s i = ∫ τ in s..t, mtVelRHS a κ (X τ) (V τ) i := by
    intro i s t hs hst
    have hcont_V : ContinuousOn (fun τ ↦ V τ i) (Set.Icc s t) :=
      (continuousMT_vel_coord_continuousOn hsol i).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
    have hderiv : ∀ τ ∈ Set.Ioo s t,
        HasDerivAt (fun r ↦ V r i) (mtVelRHS a κ (X τ) (V τ) i) τ := fun τ hτ ↦ by
      have hd := (isContinuousMTSol_iff_forall.mp hsol τ (hs.trans hτ.1.le) i).2.hasDerivAt
        (Ici_mem_nhds (hs.trans_lt hτ.1))
      simpa only [← mtVelRHS_apply] using hd
    have hint_rhs : IntervalIntegrable (fun τ ↦ mtVelRHS a κ (X τ) (V τ) i) volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hst]
      exact (h_mtVel_cont i).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont_V hderiv hint_rhs).symm
  have hnorm_rhs : ∀ i : Fin N, ∀ τ ≥ 0,
      ‖mtVelRHS a κ (X τ) (V τ) i‖ ≤ κ * diamEnsemble (V 0) * Real.exp (-rate * τ) := by
    intro i τ hτ
    rw [mtVelRHS_apply, norm_smul, Real.norm_of_nonneg hκ.le]
    have hsum : ‖∑ j : Fin N, commWeight a (X τ) i j • (V τ j - V τ i)‖ ≤
        diamEnsemble (V τ) := by
      calc
        ‖∑ j : Fin N, commWeight a (X τ) i j • (V τ j - V τ i)‖
            ≤ ∑ j : Fin N, ‖commWeight a (X τ) i j • (V τ j - V τ i)‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, commWeight a (X τ) i j * ‖V τ j - V τ i‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg
                (commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) (X τ) i j)]
        _ ≤ ∑ j : Fin N, commWeight a (X τ) i j * diamEnsemble (V τ) := by
              gcongr with j
              · exact commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) (X τ) i j
              · exact norm_sub_le_diamEnsemble (V τ) j i
        _ = (∑ j : Fin N, commWeight a (X τ) i j) * diamEnsemble (V τ) := by rw [← Finset.sum_mul]
        _ = diamEnsemble (V τ) := by rw [sum_commWeight_eq_one ha_pos (X τ) i, one_mul]
    calc
      κ * ‖∑ j : Fin N, commWeight a (X τ) i j • (V τ j - V τ i)‖ ≤ κ * diamEnsemble (V τ) :=
        mul_le_mul_of_nonneg_left hsum hκ.le
      _ ≤ κ * (diamEnsemble (V 0) * Real.exp (-rate * τ)) :=
        mul_le_mul_of_nonneg_left (hdecay τ hτ) hκ.le
      _ = κ * diamEnsemble (V 0) * Real.exp (-rate * τ) := by ring
  have hdiff_bound : ∀ i : Fin N, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖V t i - V s i‖ ≤ (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * s) := by
    intro i s t hs hst
    rw [hint_vel i s t hs hst]
    have hint_exp : IntervalIntegrable (fun τ ↦ κ * diamEnsemble (V 0) * Real.exp (-rate * τ))
        volume s t :=
      (Continuous.continuousOn (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
    have hint_lhs : IntervalIntegrable (fun τ ↦ ‖mtVelRHS a κ (X τ) (V τ) i‖) volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hst]
      exact ((h_mtVel_cont i).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).norm
    have hm : ∫ τ in s..t, ‖mtVelRHS a κ (X τ) (V τ) i‖ ≤
        ∫ τ in s..t, κ * diamEnsemble (V 0) * Real.exp (-rate * τ) :=
      intervalIntegral.integral_mono_on hst hint_lhs hint_exp fun τ hτ ↦
        hnorm_rhs i τ (hs.trans hτ.1)
    have h_int_exp : ∫ τ in s..t, κ * diamEnsemble (V 0) * Real.exp (-rate * τ) =
        (κ * diamEnsemble (V 0) / rate) * (Real.exp (-rate * s) - Real.exp (-rate * t)) := by
      have hderiv_F : ∀ τ ∈ Set.uIcc s t,
          HasDerivAt (fun r ↦ -(κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * r))
            (κ * diamEnsemble (V 0) * Real.exp (-rate * τ)) τ := fun τ _ ↦ by
        have h1 := ((hasDerivAt_id' τ).const_mul (-rate)).exp.const_mul
          (-(κ * diamEnsemble (V 0) / rate))
        refine h1.congr_deriv ?_
        field_simp [hrate.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hint_exp]
      ring
    have h_exp_pos : 0 ≤ Real.exp (-rate * t) := (Real.exp_pos _).le
    have hC_nn : 0 ≤ κ * diamEnsemble (V 0) / rate :=
      div_nonneg (mul_nonneg hκ.le (diamEnsemble_nonneg _)) hrate.le
    calc
      ‖∫ τ in s..t, mtVelRHS a κ (X τ) (V τ) i‖ ≤ ∫ τ in s..t, ‖mtVelRHS a κ (X τ) (V τ) i‖ :=
        intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ (κ * diamEnsemble (V 0) / rate) * (Real.exp (-rate * s) - Real.exp (-rate * t)) :=
          hm.trans_eq h_int_exp
      _ ≤ (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * s) := by nlinarith
  have hex_lim : ∀ i : Fin N, ∃ l : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ V t i) atTop (𝓝 l) := by
    intro i
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    have htend0 : Tendsto (fun t : ℝ ↦ (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * t))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using
        Tendsto.const_mul (κ * diamEnsemble (V 0) / rate)
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((tendsto_order.1 htend0).2 (ε / 2) (half_pos hε))
    refine ⟨max M₀ 0, fun s hs t ht ↦ ?_⟩
    have hT0 : 0 ≤ max M₀ 0 := le_max_right M₀ 0
    have hT_exp : (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * max M₀ 0) < ε / 2 :=
      hM₀ (max M₀ 0) (le_max_left _ _)
    have hs_b := hdiff_bound i (max M₀ 0) s hT0 hs
    have ht_b := hdiff_bound i (max M₀ 0) t hT0 ht
    rw [dist_eq_norm]
    calc
      ‖V s i - V t i‖ = ‖(V s i - V (max M₀ 0) i) - (V t i - V (max M₀ 0) i)‖ := by
        congr 1; abel
      _ ≤ ‖V s i - V (max M₀ 0) i‖ + ‖V t i - V (max M₀ 0) i‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hs_b.trans_lt hT_exp) (ht_b.trans_lt hT_exp)
      _ = ε := add_halves ε
  choose l hl using hex_lim
  refine ⟨WithLp.toLp 2 l, hl, fun t ht i ↦ ?_⟩
  have h_tend : Tendsto (fun s ↦ ‖V s i - V t i‖) atTop (𝓝 ‖l i - V t i‖) :=
    ((hl i).sub_const _).norm
  have hev : ∀ᶠ s in atTop,
      ‖V s i - V t i‖ ≤ (κ * diamEnsemble (V 0) / rate) * Real.exp (-rate * t) := by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hdiff_bound i t s ht hs
  have hle := le_of_tendsto h_tend hev
  simpa only [norm_sub_rev] using hle

/-- Agreement of asymptotic flocking velocities: whenever all particle velocities converge to a
limiting ensemble `V_inf` and `𝒟(V(t)) → 0`, every particle approaches the same asymptotic
velocity `V_inf i = V_inf j`. -/
theorem continuousMT_v_limit_agree {N d : ℕ} [NeZero N] {V : ℝ → ParticleEnsemble N d}
    {V_inf : ParticleEnsemble N d}
    (hlim : ∀ i : Fin N, Tendsto (fun t ↦ V t i) atTop (𝓝 (V_inf i)))
    (hdiam : Tendsto (fun t ↦ diamEnsemble (V t)) atTop (𝓝 0))
    (i j : Fin N) : V_inf i = V_inf j := by
  have h_tend_diff : Tendsto (fun t ↦ ‖V t i - V t j‖) atTop (𝓝 ‖V_inf i - V_inf j‖) :=
    ((hlim i).sub (hlim j)).norm
  have h_le : ‖V_inf i - V_inf j‖ ≤ 0 :=
    le_of_tendsto_of_tendsto h_tend_diff hdiam
      (Filter.Eventually.of_forall fun t ↦ norm_sub_le_diamEnsemble (V t) i j)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h_le)

/-- Unconditional mono-cluster flocking for the continuous Motsch–Tadmor model under standing
`Assumption 2.1` (`IsMTKernel a c₁ c₂ Lₐ`) and `0 < κ`: exponential velocity alignment at rate
`κ * (c₁ / c₂)` and uniform spatial diameter bound `𝒟(X(t)) ≤ 𝒟(X(0)) + (c₂ / (κ * c₁)) 𝒟(V(0))`.
-/
theorem continuousMT_flocking_of_isMTKernel {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * (c₁ / c₂) * t))) ∧
      (∀ t ≥ 0, diamEnsemble (X t) ≤
        diamEnsemble (X 0) + (c₂ / (κ * c₁)) * diamEnsemble (V 0)) ∧
      IsMonoClusterFlocking X V := by
  set rate : ℝ := κ * (c₁ / c₂)
  have hrate : 0 < rate := mul_pos hκ (div_pos ha.c₁_pos ha.c₂_pos)
  have hv : ∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-rate * t) := by
    intro t ht
    simpa only [sub_zero, neg_mul, rate] using
      continuousMT_diam_vel_le_of_isMTKernel ha hκ.le hsol le_rfl ht
  have hx : ∀ t ≥ 0, diamEnsemble (X t) ≤
      diamEnsemble (X 0) + (c₂ / (κ * c₁)) * diamEnsemble (V 0) := by
    intro t ht
    have hlip := continuousMT_diam_pos_lip_integral hsol le_rfl ht
    have hV_int : IntervalIntegrable (fun τ ↦ diamEnsemble (V τ)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht]
      exact (continuousMT_diam_vel_continuousOn hsol).mono Icc_subset_Ici_self
    have hexp_int : IntervalIntegrable (fun τ ↦ diamEnsemble (V 0) * Real.exp (-rate * τ))
        volume 0 t :=
      (Continuous.continuousOn (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
    have hmono : ∫ τ in (0 : ℝ)..t, diamEnsemble (V τ) ≤
        ∫ τ in (0 : ℝ)..t, diamEnsemble (V 0) * Real.exp (-rate * τ) :=
      intervalIntegral.integral_mono_on ht hV_int hexp_int fun τ hτ ↦ hv τ hτ.1
    have h_int_exp : ∫ τ in (0 : ℝ)..t, diamEnsemble (V 0) * Real.exp (-rate * τ) =
        (diamEnsemble (V 0) / rate) * (1 - Real.exp (-rate * t)) := by
      have hderiv_F : ∀ τ ∈ Set.uIcc 0 t,
          HasDerivAt (fun r ↦ -(diamEnsemble (V 0) / rate) * Real.exp (-rate * r))
            (diamEnsemble (V 0) * Real.exp (-rate * τ)) τ := fun τ _ ↦ by
        have h1 := ((hasDerivAt_id' τ).const_mul (-rate)).exp.const_mul
          (-(diamEnsemble (V 0) / rate))
        refine h1.congr_deriv ?_
        field_simp [hrate.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hexp_int]
      simp only [mul_zero, Real.exp_zero]
      ring
    have h1_le : (diamEnsemble (V 0) / rate) * (1 - Real.exp (-rate * t)) ≤
        (c₂ / (κ * c₁)) * diamEnsemble (V 0) := by
      have hrate_eq : diamEnsemble (V 0) / rate = (c₂ / (κ * c₁)) * diamEnsemble (V 0) := by
        dsimp [rate]
        field_simp [hκ.ne', ha.c₁_pos.ne', ha.c₂_pos.ne']
      rw [hrate_eq]
      have h_le1 : 1 - Real.exp (-rate * t) ≤ 1 := by linarith [Real.exp_pos (-rate * t)]
      exact mul_le_of_le_one_right
        (mul_nonneg (div_nonneg ha.c₂_pos.le (mul_pos hκ ha.c₁_pos).le) (diamEnsemble_nonneg (V 0)))
        h_le1
    linarith [(abs_le.mp hlip).2]
  have hflock : IsMonoClusterFlocking X V := by
    rw [isMonoClusterFlocking_iff]
    refine ⟨⟨diamEnsemble (X 0) + (c₂ / (κ * c₁)) * diamEnsemble (V 0), hx⟩, ?_⟩
    have htend0 : Tendsto (fun t : ℝ ↦ diamEnsemble (V 0) * Real.exp (-rate * t))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using Tendsto.const_mul
        (diamEnsemble (V 0))
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)))
    exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun t _ ↦ diamEnsemble_nonneg (V t)⟩)
      (eventually_atTop.mpr ⟨0, hv⟩) htend0
  exact ⟨fun t ht ↦ (hv t ht).trans_eq (by ring_nf), hx, hflock⟩

/-- Unconditional asymptotic velocity convergence for the continuous Motsch–Tadmor model under
`IsMTKernel a c₁ c₂ Lₐ` and `0 < κ`. -/
theorem continuousMT_v_limit_of_isMTKernel {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    ∃ V_inf : ParticleEnsemble N d,
      (∀ i : Fin N, Tendsto (fun t ↦ V t i) atTop (𝓝 (V_inf i))) ∧
      ∀ t ≥ 0, ∀ i : Fin N,
        ‖V t i - V_inf i‖ ≤
          (N * diamEnsemble (V 0) / (c₁ / c₂)) * Real.exp (-(κ * (c₁ / c₂) * t)) := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  have ha_cont : ContinuousOn a (Set.Ici 0) := fun r hr ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / Lₐ, div_pos hε ha.Lₐ_pos, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc
      |a s - a r| ≤ Lₐ * |s - r| := ha.lipschitz s hs r hr
      _ < Lₐ * (ε / Lₐ) := mul_lt_mul_of_pos_left hdist ha.Lₐ_pos
      _ = ε := mul_div_cancel₀ ε ha.Lₐ_pos.ne'
  set rate : ℝ := κ * (c₁ / c₂)
  have hrate : 0 < rate := mul_pos hκ (div_pos ha.c₁_pos ha.c₂_pos)
  obtain ⟨V_inf, hlim, hbound⟩ := continuousMT_v_limit_of_decay ha_pos ha_cont hκ hrate hsol
    fun t ht ↦ ((continuousMT_flocking_of_isMTKernel ha hκ hsol).1 t ht).trans_eq
      (by dsimp [rate]; ring_nf)
  refine ⟨V_inf, hlim, fun t ht i ↦ (hbound t ht i).trans ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hrate_eq : κ * diamEnsemble (V 0) / rate = diamEnsemble (V 0) / (c₁ / c₂) := by
    dsimp [rate]
    field_simp [hκ.ne', ha.c₁_pos.ne', ha.c₂_pos.ne']
  rw [hrate_eq]
  have hdiv_nn : 0 ≤ diamEnsemble (V 0) / (c₁ / c₂) :=
    div_nonneg (diamEnsemble_nonneg _) (div_pos ha.c₁_pos ha.c₂_pos).le
  have hexp_nn : 0 ≤ Real.exp (-(κ * (c₁ / c₂) * t)) := (Real.exp_pos _).le
  have hnum : diamEnsemble (V 0) / (c₁ / c₂) ≤ N * diamEnsemble (V 0) / (c₁ / c₂) := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left hdiv_nn hN1
  simpa only [rate, neg_mul] using mul_le_mul_of_nonneg_right hnum hexp_nn

private lemma sum_min_commWeight_ge_of_diam_ge {N d : ℕ} [NeZero N] (hN2 : 2 ≤ N) {a : ℝ → ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {X : ParticleEnsemble N d} (hX : R₀ ≤ diamEnsemble X) (i j : Fin N) :
    ((N : ℝ) / ((N : ℝ) - 1 + a (R₀ / 2))) * a (diamEnsemble X) ≤
      ∑ l : Fin N, min (commWeight a X i l) (commWeight a X j l) := by
  have h_cell : ∀ k l : Fin N,
      a (diamEnsemble X) / ((N : ℝ) - 1 + a (R₀ / 2)) ≤ commWeight a X k l := by
    intro k l
    rw [commWeight_def]
    have hnum : a (diamEnsemble X) ≤ a ‖X k - X l‖ :=
      ha_anti (norm_nonneg _) (diamEnsemble_nonneg X) (norm_sub_le_diamEnsemble X k l)
    obtain ⟨p, q, hpq⟩ := exists_norm_sub_eq_diamEnsemble X
    have htri : diamEnsemble X ≤ ‖X k - X p‖ + ‖X k - X q‖ := by
      have hid : X p - X q = (X k - X q) - (X k - X p) := by abel
      rw [← hpq, hid]
      exact (norm_sub_le _ _).trans (add_comm _ _).le
    have hfar : ∃ m : Fin N, R₀ / 2 ≤ ‖X k - X m‖ := by
      rcases le_or_gt (R₀ / 2) ‖X k - X p‖ with hp_ge | hp_lt
      · exact ⟨p, hp_ge⟩
      · exact ⟨q, by linarith⟩
    obtain ⟨m, hm⟩ := hfar
    have ham : a ‖X k - X m‖ ≤ a (R₀ / 2) := ha_anti (half_pos hR₀).le (norm_nonneg _) hm
    have hden : ∑ r : Fin N, a ‖X k - X r‖ ≤ (N : ℝ) - 1 + a (R₀ / 2) := by
      rw [← Finset.add_sum_erase Finset.univ (fun r : Fin N ↦ a ‖X k - X r‖) (Finset.mem_univ m)]
      have hrest : ∑ r ∈ Finset.univ.erase m, a ‖X k - X r‖ ≤ (N : ℝ) - 1 := by
        calc
          ∑ r ∈ Finset.univ.erase m, a ‖X k - X r‖
              ≤ ∑ _r ∈ Finset.univ.erase m, (1 : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ ha_le _ (norm_nonneg _)
          _ = ((Finset.univ.erase m).card : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = (N : ℝ) - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
                  Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hden_pos : 0 < ∑ r : Fin N, a ‖X k - X r‖ :=
      Finset.sum_pos (fun r _ ↦ ha_pos _ (norm_nonneg _)) Finset.univ_nonempty
    exact div_le_div₀ (ha_pos _ (norm_nonneg _)).le hnum hden_pos hden
  calc
    ((N : ℝ) / ((N : ℝ) - 1 + a (R₀ / 2))) * a (diamEnsemble X)
        = ∑ _l : Fin N, a (diamEnsemble X) / ((N : ℝ) - 1 + a (R₀ / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ ∑ l : Fin N, min (commWeight a X i l) (commWeight a X j l) :=
          Finset.sum_le_sum fun l _ ↦ le_min (h_cell i l) (h_cell j l)

private lemma bddAbove_diam_pos_of_mt14_eq {N d : ℕ} [NeZero N] (hN2 : 2 ≤ N) {a : ℝ → ℝ} {κ : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 < κ) {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hint_ioi : IntegrableOn a (Set.Ioi (diamEnsemble (X 0))))
    (heq_ioi : diamEnsemble (V 0) = κ * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s) :
    BddAbove (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ diamEnsemble (X t.1))) := by
  by_contra h_unbdd
  have ha_int_0 : IntegrableOn a (Set.Ioi 0) := by
    have h_ioc : IntegrableOn a (Set.Ioc 0 (diamEnsemble (X 0))) :=
      (ha_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h_un : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (diamEnsemble (X 0)) ∪
        Set.Ioi (diamEnsemble (X 0)) := fun x hx ↦ by
      rcases le_or_gt x (diamEnsemble (X 0)) with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
    exact (h_ioc.union hint_ioi).mono_set h_un
  have ha_tend0 : Tendsto a atTop (𝓝 0) :=
    AntitoneOn.tendsto_zero_of_integrableOn_Ioi ha_anti ha_int_0 fun r hr ↦ (ha_pos r hr.le).le
  obtain ⟨R_a, hRa⟩ := eventually_atTop.1 ((tendsto_order.1 ha_tend0).2 (1 / 2) (by norm_num))
  set R₀ : ℝ := max (2 * max R_a 0) (diamEnsemble (X 0) + 1)
  have hR₀_gt : diamEnsemble (X 0) < R₀ := by
    dsimp [R₀]; linarith [le_max_right (2 * max R_a 0) (diamEnsemble (X 0) + 1)]
  have hR₀_pos : 0 < R₀ := (diamEnsemble_nonneg _).trans_lt hR₀_gt
  have ha_half_le : a (R₀ / 2) ≤ 1 / 2 := by
    have h1 : max R_a 0 ≤ R₀ / 2 := by
      dsimp [R₀]; linarith [le_max_left (2 * max R_a 0) (diamEnsemble (X 0) + 1)]
    exact (hRa (R₀ / 2) ((le_max_left _ _).trans h1)).le
  have ha_half_pos : 0 < a (R₀ / 2) := ha_pos _ (by positivity)
  set c_N : ℝ := (N : ℝ) / ((N : ℝ) - 1 + a (R₀ / 2))
  have h_den_pos : 0 < (N : ℝ) - 1 + a (R₀ / 2) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hcN_gt1 : 1 < c_N := by
    dsimp [c_N]
    rw [one_lt_div h_den_pos]
    linarith
  have hint_R₀ : IntegrableOn a (Set.Ioi R₀) := hint_ioi.mono_set (Ioi_subset_Ioi hR₀_gt.le)
  have h_int_R₀_pos : 0 < ∫ η in Set.Ioi R₀, a η := by
    have h_ioc_pos : 0 < ∫ η in R₀..(R₀ + 1), a η := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · exact eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun η hη ↦
          (ha_pos η (hR₀_pos.le.trans hη.1.le)).le
      · exact (ha_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hR₀_pos.le))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · have hsub : Set.Ioc R₀ (R₀ + 1) ⊆ Function.support a ∩ Set.Ioc R₀ (R₀ + 1) :=
          fun η hη ↦ ⟨(ha_pos η (hR₀_pos.le.trans hη.1.le)).ne', hη⟩
        have hvol : 0 < volume (Set.Ioc R₀ (R₀ + 1)) := by rw [Real.volume_Ioc]; norm_num
        exact hvol.trans_le (measure_mono hsub)
    have hint_R₀1 : IntegrableOn a (Set.Ioi (R₀ + 1)) :=
      hint_R₀.mono_set (Ioi_subset_Ioi (by linarith))
    have h_split := intervalIntegral.integral_interval_add_Ioi hint_R₀ hint_R₀1
    have h_tail_nn : 0 ≤ ∫ η in Set.Ioi (R₀ + 1), a η :=
      setIntegral_nonneg measurableSet_Ioi fun η hη ↦ (ha_pos η (by linarith [hη.out])).le
    linarith
  have h_tend_fwd : Tendsto (fun R ↦ (c_N - 1) * ∫ η in R₀..R, a η)
      atTop (𝓝 ((c_N - 1) * ∫ η in Set.Ioi R₀, a η)) :=
    (intervalIntegral_tendsto_integral_Ioi R₀ hint_R₀ tendsto_id).const_mul (c_N - 1)
  have h_tend_tail : Tendsto (fun R ↦ ∫ η in Set.Ioi R, a η) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  set gap : ℝ := (c_N - 1) * ∫ η in Set.Ioi R₀, a η
  have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hcN_gt1) h_int_R₀_pos
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((tendsto_order.1 h_tend_fwd).1 (gap / 2) (by linarith))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((tendsto_order.1 h_tend_tail).2 (gap / 4) (by linarith))
  set R₁ : ℝ := max (max M₁ M₂) (R₀ + 1)
  have hR₁_gt : R₀ < R₁ := by dsimp [R₁]; linarith [le_max_right (max M₁ M₂) (R₀ + 1)]
  have h_win : ∫ η in Set.Ioi R₁, a η < (c_N - 1) * ∫ η in R₀..R₁, a η := by
    have h1 : gap / 2 < (c_N - 1) * ∫ η in R₀..R₁, a η :=
      hM₁ R₁ ((le_max_left M₁ M₂).trans (le_max_left _ _))
    have h2 : ∫ η in Set.Ioi R₁, a η < gap / 4 :=
      hM₂ R₁ ((le_max_right M₁ M₂).trans (le_max_left _ _))
    linarith
  obtain ⟨T, hT0, hXT⟩ : ∃ T ≥ 0, R₁ < diamEnsemble (X T) := by
    rw [bddAbove_def] at h_unbdd
    push Not at h_unbdd
    obtain ⟨_, ⟨⟨T, hT0⟩, rfl⟩, hy⟩ := h_unbdd R₁
    exact ⟨T, hT0, hy⟩
  let S : Set ℝ := Set.Icc 0 T ∩ (fun t ↦ diamEnsemble (X t)) ⁻¹' Set.Iic R₀
  have hS_closed : IsClosed S :=
    ((continuousMT_diam_pos_continuousOn hsol).mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc hS_closed fun _ ht ↦ ht.1
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ :=
    hS_compact.exists_isMaxOn ⟨0, ⟨le_rfl, hT0⟩, hR₀_gt.le⟩ continuousOn_id
  have ht₁_lt_T : t₁ < T := by
    rcases ht₁_mem.1.2.eq_or_lt with rfl | hlt
    · have hle : diamEnsemble (X t₁) ≤ R₀ := ht₁_mem.2
      linarith [hR₁_gt, hXT]
    · exact hlt
  have ht₁_eq : diamEnsemble (X t₁) = R₀ := by
    refine le_antisymm ht₁_mem.2 ?_
    by_contra! hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (continuousMT_diam_pos_continuousOn hsol t₁ ht₁_mem.1.1) (R₀ - diamEnsemble (X t₁))
      (sub_pos.mpr hlt)
    set t₂ : ℝ := min T (t₁ + δ / 2)
    have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁_lt_T (by linarith)
    have ht₂_in : t₂ ∈ S := by
      refine ⟨⟨ht₁_mem.1.1.trans ht₁_lt_t₂.le, min_le_left _ _⟩, ?_⟩
      have hdist : dist t₂ t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_lt_t₂)]
        linarith [min_le_right T (t₁ + δ / 2)]
      have hxt₂ := hδ (ht₁_mem.1.1.trans ht₁_lt_t₂.le) hdist
      rw [Real.dist_eq] at hxt₂
      change diamEnsemble (X t₂) ≤ R₀
      linarith [(abs_lt.mp hxt₂).2]
    have ht₂_le : t₂ ≤ t₁ := ht₁_max ht₂_in
    linarith
  have h_above_R₀ : ∀ τ ∈ Set.Icc t₁ T, R₀ ≤ diamEnsemble (X τ) := by
    intro τ hτ
    by_contra! hlt
    have hτ_in : τ ∈ S := ⟨⟨ht₁_mem.1.1.trans hτ.1, hτ.2⟩, hlt.le⟩
    have hτ_le : τ ≤ t₁ := ht₁_max hτ_in
    rcases hτ.1.eq_or_lt with rfl | hgt <;> linarith [ht₁_eq]
  have h_step1 := (continuousMT_lyapunov_bound_repaired ha_pos ha_le ha_anti ha_cont
    hκ.le hsol le_rfl ht₁_mem.1.1).1
  have hμ_cont2 : ContinuousOn (fun τ ↦ c_N * a (diamEnsemble (X τ))) (Set.Ici 0) :=
    continuousOn_const.mul (ha_cont.comp (continuousMT_diam_pos_continuousOn hsol)
      fun τ _ ↦ diamEnsemble_nonneg _)
  have h_step2 := lyapunov_variation_bound_of_lower ha_pos ha_cont hκ.le
    (zero_le_one.trans hcN_gt1.le) hsol ht₁_mem.1.1 ht₁_lt_T.le hμ_cont2
    fun τ hτ i j ↦ sum_min_commWeight_ge_of_diam_ge hN2 ha_pos ha_le ha_anti hR₀_pos
      (h_above_R₀ τ hτ) i j
  have h_int1_nn : 0 ≤ ∫ η in diamEnsemble (X 0)..R₀, a η :=
    intervalIntegral.integral_nonneg hR₀_gt.le fun η hη ↦
      (ha_pos η ((diamEnsemble_nonneg _).trans hη.1)).le
  have h_int2_nn : 0 ≤ ∫ η in R₀..diamEnsemble (X T), a η :=
    intervalIntegral.integral_nonneg (hR₁_gt.trans hXT).le fun η hη ↦
      (ha_pos η (hR₀_pos.le.trans hη.1)).le
  set I0 : ℝ := ∫ η in diamEnsemble (X 0)..R₀, a η
  set I1 : ℝ := ∫ η in R₀..R₁, a η
  set IT : ℝ := ∫ η in R₀..diamEnsemble (X T), a η
  set Itail : ℝ := ∫ η in Set.Ioi R₁, a η
  rw [ht₁_eq, abs_of_nonneg h_int1_nn] at h_step1
  rw [ht₁_eq, abs_of_nonneg h_int2_nn] at h_step2
  have hint_R₀R₁ : IntervalIntegrable a volume R₀ R₁ :=
    ContinuousOn.intervalIntegrable
      (ha_cont.mono (uIcc_subset_Ici_of_nonneg hR₀_pos.le (hR₀_pos.le.trans hR₁_gt.le)))
  have hint_R₁X : IntervalIntegrable a volume R₁ (diamEnsemble (X T)) :=
    ContinuousOn.intervalIntegrable (ha_cont.mono
      (uIcc_subset_Ici_of_nonneg (hR₀_pos.le.trans hR₁_gt.le) (diamEnsemble_nonneg _)))
  have hI1_le_IT : I1 ≤ IT := by
    dsimp [I1, IT]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_R₀R₁ hint_R₁X]
    have hnn : 0 ≤ ∫ η in R₁..diamEnsemble (X T), a η :=
      intervalIntegral.integral_nonneg hXT.le fun η hη ↦
        (ha_pos η ((hR₀_pos.le.trans hR₁_gt.le).trans hη.1)).le
    linarith
  have h_ioi_split : ∫ η in Set.Ioi (diamEnsemble (X 0)), a η = I0 + I1 + Itail := by
    have hint_d0R₁ : IntervalIntegrable a volume (diamEnsemble (X 0)) R₁ :=
      ContinuousOn.intervalIntegrable (ha_cont.mono
        (uIcc_subset_Ici_of_nonneg (diamEnsemble_nonneg _) (hR₀_pos.le.trans hR₁_gt.le)))
    have hint_d0R₀ : IntervalIntegrable a volume (diamEnsemble (X 0)) R₀ :=
      ContinuousOn.intervalIntegrable
        (ha_cont.mono (uIcc_subset_Ici_of_nonneg (diamEnsemble_nonneg _) hR₀_pos.le))
    have hint_Ioi_R₁ : IntegrableOn a (Set.Ioi R₁) :=
      hint_ioi.mono_set (Ioi_subset_Ioi (hR₀_gt.trans hR₁_gt).le)
    have h1 := intervalIntegral.integral_interval_add_Ioi' hint_d0R₁ hint_Ioi_R₁
    have h2 := intervalIntegral.integral_add_adjacent_intervals hint_d0R₀ hint_R₀R₁
    dsimp [I0, I1, Itail]
    linarith
  have h_le_cN : c_N * κ * I1 ≤ c_N * κ * IT :=
    mul_le_mul_of_nonneg_left hI1_le_IT (mul_nonneg (zero_le_one.trans hcN_gt1.le) hκ.le)
  have h_comb_v : diamEnsemble (V T) + κ * I0 + c_N * κ * I1 ≤ diamEnsemble (V 0) := by
    linarith [h_step1, h_step2, h_le_cN]
  have h_cancel : κ * ((c_N - 1) * I1) ≤ κ * Itail := by
    have hvT_nn : 0 ≤ diamEnsemble (V T) := diamEnsemble_nonneg _
    nlinarith [heq_ioi, h_ioi_split]
  have h_bad : (c_N - 1) * I1 ≤ Itail := (mul_le_mul_iff_right₀ hκ).mp h_cancel
  linarith

/-- Repaired `[MT14]` continuous flocking theorem (`\label{thm: conti_flocking}`, condition
`\label{B-1}`): assuming `0 < a ≤ 1`, `AntitoneOn a (Ici 0)`, `ContinuousOn a (Ici 0)`, `0 < κ`,
and the integral initial condition `𝒟(V(0)) ≤ κ ∫_{𝒟(X(0))}^∞ a(s) ds` (including the case
where `a` is not integrable on `(𝒟(X(0)), ∞)`), mono-cluster flocking holds with some finite
`𝒟^∞ ≥ 𝒟(X(0))` and exponential rate `κ a(𝒟^∞)`. -/
theorem continuousMT_flocking_mt14_of_integral {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 < κ) {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hinit : IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
      diamEnsemble (V 0) ≤ κ * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s) :
    ∃ D_inf : ℝ, diamEnsemble (X 0) ≤ D_inf ∧
      (∀ t ≥ 0, diamEnsemble (X t) ≤ D_inf) ∧
      (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t))) ∧
      IsMonoClusterFlocking X V := by
  have hfinish : ∀ D_inf : ℝ, diamEnsemble (X 0) ≤ D_inf →
      (∀ t ≥ 0, diamEnsemble (X t) ≤ D_inf) →
      ∃ D' : ℝ, diamEnsemble (X 0) ≤ D' ∧
        (∀ t ≥ 0, diamEnsemble (X t) ≤ D') ∧
        (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D' * t))) ∧
        IsMonoClusterFlocking X V := by
    intro D_inf hD0 hDx
    have hD_nn : 0 ≤ D_inf := (diamEnsemble_nonneg _).trans hD0
    have haD_pos : 0 < a D_inf := ha_pos D_inf hD_nn
    have hv : ∀ t ≥ 0,
        diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t)) := by
      intro t ht
      have hint_mono : a D_inf * t ≤ ∫ τ in (0 : ℝ)..t, a (diamEnsemble (X τ)) := by
        have h_cont_comp : ContinuousOn (fun τ ↦ a (diamEnsemble (X τ))) (Set.Icc 0 t) :=
          (ha_cont.comp (continuousMT_diam_pos_continuousOn hsol)
            fun τ _ ↦ diamEnsemble_nonneg _).mono Icc_subset_Ici_self
        have h_int : IntervalIntegrable (fun τ ↦ a (diamEnsemble (X τ))) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
          exact h_cont_comp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hm := intervalIntegral.integral_mono_on ht intervalIntegrable_const h_int fun τ hτ ↦
          ha_anti (diamEnsemble_nonneg (X τ)) hD_nn (hDx τ hτ.1)
        simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t] using hm
      have hdec := continuousMT_diam_vel_le_integral ha_pos ha_le ha_anti ha_cont hκ.le hsol
        le_rfl ht
      have hexp : Real.exp (-κ * ∫ τ in (0 : ℝ)..t, a (diamEnsemble (X τ))) ≤
          Real.exp (-(κ * a D_inf * t)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hdec.trans (mul_le_mul_of_nonneg_left hexp (diamEnsemble_nonneg _))
    have hflock : IsMonoClusterFlocking X V := by
      rw [isMonoClusterFlocking_iff]
      refine ⟨⟨D_inf, hDx⟩, ?_⟩
      have hrate : 0 < κ * a D_inf := mul_pos hκ haD_pos
      have htend0 : Tendsto (fun t : ℝ ↦ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t)))
          atTop (𝓝 0) := by
        have h1 : (fun t : ℝ ↦ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t))) =
            (fun t : ℝ ↦ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf) * t)) := by
          funext t; ring_nf
        rw [h1]
        simpa only [mul_zero, Function.comp_apply, id_eq] using
          Tendsto.const_mul (diamEnsemble (V 0))
            (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)))
      exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun t _ ↦ diamEnsemble_nonneg (V t)⟩)
        (eventually_atTop.mpr ⟨0, hv⟩) htend0
    exact ⟨D_inf, hD0, hDx, hv, hflock⟩
  have h_from_strict :
      (∃ D_inf ≥ diamEnsemble (X 0),
        diamEnsemble (V 0) < κ * ∫ η in diamEnsemble (X 0)..D_inf, a η) →
      ∃ D' : ℝ, diamEnsemble (X 0) ≤ D' ∧
        (∀ t ≥ 0, diamEnsemble (X t) ≤ D') ∧
        (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D' * t))) ∧
        IsMonoClusterFlocking X V := by
    rintro ⟨D_inf, hD0, hstrict⟩
    refine hfinish D_inf hD0 fun t ht ↦ ?_
    by_contra! hgt
    have hlyap := (continuousMT_lyapunov_bound_repaired ha_pos ha_le ha_anti ha_cont hκ.le hsol
      le_rfl ht).1
    have h_int_pos : ∫ η in diamEnsemble (X 0)..D_inf, a η ≤
        |∫ η in diamEnsemble (X 0)..diamEnsemble (X t), a η| := by
      have hint1 : IntervalIntegrable a volume (diamEnsemble (X 0)) D_inf :=
        ContinuousOn.intervalIntegrable (ha_cont.mono (uIcc_subset_Ici_of_nonneg
          (diamEnsemble_nonneg _) ((diamEnsemble_nonneg _).trans hD0)))
      have hint2 : IntervalIntegrable a volume D_inf (diamEnsemble (X t)) :=
        ContinuousOn.intervalIntegrable (ha_cont.mono (uIcc_subset_Ici_of_nonneg
          ((diamEnsemble_nonneg _).trans hD0) (diamEnsemble_nonneg _)))
      have h_add := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have h2_nn : 0 ≤ ∫ η in D_inf..diamEnsemble (X t), a η :=
        intervalIntegral.integral_nonneg hgt.le fun η hη ↦
          (ha_pos η (((diamEnsemble_nonneg _).trans hD0).trans hη.1)).le
      have hle_sum : ∫ η in diamEnsemble (X 0)..D_inf, a η ≤
          ∫ η in diamEnsemble (X 0)..diamEnsemble (X t), a η := by linarith
      exact hle_sum.trans (le_abs_self _)
    have hbad : diamEnsemble (V 0) < κ * |∫ η in diamEnsemble (X 0)..diamEnsemble (X t), a η| :=
      hstrict.trans_le (mul_le_mul_of_nonneg_left h_int_pos hκ.le)
    linarith [diamEnsemble_nonneg (V t)]
  by_cases hV0 : diamEnsemble (V 0) = 0
  · refine hfinish (diamEnsemble (X 0)) le_rfl fun t ht ↦ ?_
    have hlip := continuousMT_diam_pos_lip_integral hsol le_rfl ht
    have hv_zero : ∀ τ ∈ Set.Icc 0 t, diamEnsemble (V τ) = 0 := fun τ hτ ↦ by
      have h1 := continuousMT_diam_vel_antitone ha_pos hκ.le hsol le_rfl hτ.1 hτ.1
      linarith [diamEnsemble_nonneg (V τ)]
    have hint0 : ∫ τ in (0 : ℝ)..t, diamEnsemble (V τ) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hv_zero τ ⟨hτ.1.le, hτ.2⟩
    rw [hint0] at hlip
    linarith [(abs_le.mp hlip).2]
  have hV0_pos : 0 < diamEnsemble (V 0) := (diamEnsemble_nonneg (V 0)).lt_of_ne' hV0
  by_cases hint_ioi : IntegrableOn a (Set.Ioi (diamEnsemble (X 0)))
  · rcases (hinit hint_ioi).eq_or_lt with heq_ioi | hlt_ioi
    · have hN2 : 2 ≤ N := by
        by_contra hlt2
        have hN1 : N = 1 := by have := NeZero.pos N; omega
        subst hN1
        obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_diamEnsemble (V 0)
        rw [Subsingleton.elim i j] at hij
        simp at hij
        linarith
      obtain ⟨D_inf, hD_bdd⟩ := bddAbove_diam_pos_of_mt14_eq hN2 ha_pos ha_le ha_anti ha_cont hκ
        hsol hint_ioi heq_ioi
      exact hfinish D_inf (hD_bdd ⟨⟨0, le_rfl⟩, rfl⟩) fun t ht ↦ hD_bdd ⟨⟨t, ht⟩, rfl⟩
    · have htend : Tendsto (fun R ↦ κ * ∫ η in diamEnsemble (X 0)..R, a η)
          atTop (𝓝 (κ * ∫ η in Set.Ioi (diamEnsemble (X 0)), a η)) :=
        (intervalIntegral_tendsto_integral_Ioi (diamEnsemble (X 0)) hint_ioi tendsto_id).const_mul κ
      obtain ⟨R_b, hRb⟩ := eventually_atTop.1 ((tendsto_order.1 htend).1 (diamEnsemble (V 0))
        hlt_ioi)
      exact h_from_strict ⟨max R_b (diamEnsemble (X 0)), le_max_right _ _,
        hRb _ (le_max_left _ _)⟩
  · have h_unbdd_int : ∃ D_inf ≥ diamEnsemble (X 0),
        diamEnsemble (V 0) < κ * ∫ η in diamEnsemble (X 0)..D_inf, a η := by
      by_contra! hle_all
      apply hint_ioi
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (diamEnsemble (V 0) / κ)
        (diamEnsemble (X 0)) (b := fun R : ℝ ↦ R) (fun R ↦ ?_) tendsto_id ?_
      · by_cases hR : diamEnsemble (X 0) ≤ R
        · exact (ha_cont.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr (diamEnsemble_nonneg _)))).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        · rw [Set.Ioc_eq_empty (by linarith)]
          exact integrableOn_empty
      · filter_upwards [eventually_ge_atTop (diamEnsemble (X 0))] with R hR
        have h_eq : ∫ η in diamEnsemble (X 0)..R, ‖a η‖ = ∫ η in diamEnsemble (X 0)..R, a η := by
          refine intervalIntegral.integral_congr fun η hη ↦ ?_
          rw [Set.uIcc_of_le hR] at hη
          rw [Real.norm_of_nonneg (ha_pos η ((diamEnsemble_nonneg _).trans hη.1)).le]
        rw [h_eq, le_div_iff₀ hκ]
        linarith [hle_all R hR]
    exact h_from_strict h_unbdd_int

/-- Repaired `[MT14]` continuous flocking theorem (`\label{thm: conti_flocking}`, condition
`\label{B-2}`): for polynomial kernel `a(s) = (1 + s)^{-β}` with `β ≥ 0` and
`𝒟(V(0)) ≤ (κ / N) ∫_{𝒟(X(0))}^∞ a(s) ds`, mono-cluster flocking holds. -/
theorem continuousMT_flocking_mt14_of_power {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ β : ℝ}
    (hβ : 0 ≤ β) (ha_eq : ∀ s ≥ 0, a s = (1 + s) ^ (-β)) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hinit : IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
      diamEnsemble (V 0) ≤ (κ / (N : ℝ)) * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s) :
    ∃ D_inf : ℝ, diamEnsemble (X 0) ≤ D_inf ∧
      (∀ t ≥ 0, diamEnsemble (X t) ≤ D_inf) ∧
      (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t))) ∧
      IsMonoClusterFlocking X V := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ by
    rw [ha_eq r hr]
    exact Real.rpow_pos_of_pos (by linarith) _
  have ha_le : ∀ r, 0 ≤ r → a r ≤ 1 := fun r hr ↦ by
    rw [ha_eq r hr]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have ha_anti : AntitoneOn a (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    rw [ha_eq r₁ hr₁, ha_eq r₂ hr₂]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hr₁]) (by linarith) (by linarith)
  have ha_cont : ContinuousOn a (Set.Ici 0) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (Set.Ici 0) := fun s hs ↦
      ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by dsimp; linarith [mem_Ici.mp hs]))).continuousWithinAt
    exact hpow.congr fun s hs ↦ ha_eq s hs
  refine continuousMT_flocking_mt14_of_integral ha_pos ha_le ha_anti ha_cont hκ hsol fun hi ↦ ?_
  have h1 := hinit hi
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have h_int_nn : 0 ≤ ∫ s in Set.Ioi (diamEnsemble (X 0)), a s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      (ha_pos s ((diamEnsemble_nonneg _).trans hs.out.le)).le
  have hκ_le : κ / (N : ℝ) ≤ κ := div_le_self hκ.le hN1
  exact h1.trans (mul_le_mul_of_nonneg_right hκ_le h_int_nn)

/-- Repaired `[MT14]` continuous flocking theorem combining both
conditions `\label{B-1}` and `\label{B-2}` (with `a(s)` in `\label{B-2}`). -/
theorem continuousMT_flocking_mt14 {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hcond :
      ((∀ r, 0 ≤ r → 0 < a r ∧ a r ≤ 1) ∧ AntitoneOn a (Set.Ici 0) ∧
        ContinuousOn a (Set.Ici 0) ∧
        (IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
          diamEnsemble (V 0) ≤ κ * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s)) ∨
      (∃ β : ℝ, 0 ≤ β ∧ (∀ s ≥ 0, a s = (1 + s) ^ (-β)) ∧
        (IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
          diamEnsemble (V 0) ≤ (κ / (N : ℝ)) * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s))) :
    ∃ D_inf : ℝ, diamEnsemble (X 0) ≤ D_inf ∧
      (∀ t ≥ 0, diamEnsemble (X t) ≤ D_inf) ∧
      (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t))) ∧
      IsMonoClusterFlocking X V := by
  rcases hcond with ⟨ha_b, ha_anti, ha_cont, hinit⟩ | ⟨β, hβ, ha_eq, hinit⟩
  · exact continuousMT_flocking_mt14_of_integral (fun r hr ↦ (ha_b r hr).1)
      (fun r hr ↦ (ha_b r hr).2) ha_anti ha_cont hκ hsol hinit
  · exact continuousMT_flocking_mt14_of_power hβ ha_eq hκ hsol hinit

/-- Repaired `[MT14]` asymptotic velocity convergence (`\label{cor: continuous_v_limit}` and
`\label{eq: conti_velocity}`). -/
theorem continuousMT_v_limit_mt14 {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (hcond :
      ((∀ r, 0 ≤ r → 0 < a r ∧ a r ≤ 1) ∧ AntitoneOn a (Set.Ici 0) ∧
        ContinuousOn a (Set.Ici 0) ∧
        (IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
          diamEnsemble (V 0) ≤ κ * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s)) ∨
      (∃ β : ℝ, 0 ≤ β ∧ (∀ s ≥ 0, a s = (1 + s) ^ (-β)) ∧
        (IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
          diamEnsemble (V 0) ≤ (κ / (N : ℝ)) * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s))) :
    ∃ D_inf : ℝ, diamEnsemble (X 0) ≤ D_inf ∧
      ∃ V_inf : ParticleEnsemble N d,
        (∀ i : Fin N, Tendsto (fun t ↦ V t i) atTop (𝓝 (V_inf i))) ∧
        ∀ t ≥ 0, ∀ i : Fin N,
          ‖V t i - V_inf i‖ ≤
            ((N : ℝ) * diamEnsemble (V 0) / a D_inf) * Real.exp (-(κ * a D_inf * t)) := by
  have ha_props : (∀ r, 0 ≤ r → 0 < a r) ∧ ContinuousOn a (Set.Ici 0) := by
    rcases hcond with ⟨ha_b, _, ha_cont, _⟩ | ⟨β, _, ha_eq, _⟩
    · exact ⟨fun r hr ↦ (ha_b r hr).1, ha_cont⟩
    · refine ⟨fun r hr ↦ ?_, ?_⟩
      · rw [ha_eq r hr]; exact Real.rpow_pos_of_pos (by linarith) _
      · have hpow : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (Set.Ici 0) := fun s hs ↦
          ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
            (Or.inl (by dsimp; linarith [mem_Ici.mp hs]))).continuousWithinAt
        exact hpow.congr fun s hs ↦ ha_eq s hs
  obtain ⟨D_inf, hD0, _, hdecay, _⟩ := continuousMT_flocking_mt14 hκ hsol hcond
  have hD_nn : 0 ≤ D_inf := (diamEnsemble_nonneg _).trans hD0
  have haD_pos : 0 < a D_inf := ha_props.1 D_inf hD_nn
  have hrate : 0 < κ * a D_inf := mul_pos hκ haD_pos
  obtain ⟨V_inf, hlim, hbound⟩ := continuousMT_v_limit_of_decay ha_props.1 ha_props.2 hκ hrate hsol
    (fun t ht ↦ (hdecay t ht).trans_eq (by ring_nf))
  refine ⟨D_inf, hD0, V_inf, hlim, fun t ht i ↦ ?_⟩
  have hrate_eq : κ * diamEnsemble (V 0) / (κ * a D_inf) = diamEnsemble (V 0) / a D_inf := by
    field_simp [hκ.ne', haD_pos.ne']
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hdiv_nn : 0 ≤ diamEnsemble (V 0) / a D_inf :=
    div_nonneg (diamEnsemble_nonneg _) haD_pos.le
  have hnum : diamEnsemble (V 0) / a D_inf ≤ (N : ℝ) * diamEnsemble (V 0) / a D_inf := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left hdiv_nn hN1
  calc
    ‖V t i - V_inf i‖
        ≤ (κ * diamEnsemble (V 0) / (κ * a D_inf)) * Real.exp (-(κ * a D_inf) * t) :=
          hbound t ht i
    _ = (diamEnsemble (V 0) / a D_inf) * Real.exp (-(κ * a D_inf * t)) := by
          rw [hrate_eq, neg_mul, mul_assoc]
    _ ≤ ((N : ℝ) * diamEnsemble (V 0) / a D_inf) * Real.exp (-(κ * a D_inf * t)) :=
          mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le

end ContinuousFlocking

section Section22Counterexamples

private noncomputable def unitVec1D (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

private lemma norm_unitVec1D (c : ℝ) : ‖unitVec1D c‖ = |c| := by
  have hsq : ‖unitVec1D c‖ ^ 2 = |c| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [unitVec1D, sq_abs]
  exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg c))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma hasDerivAt_unitVec1D {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ unitVec1D (f s)) (unitVec1D f') t := by
  let I : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s (_ : Fin 1) ↦ f s) (fun _ : Fin 1 ↦ f') t :=
    hasDerivAt_pi.2 fun _ ↦ hf
  exact I.hasFDerivAt.comp_hasDerivAt t hpi

private noncomputable def expCounterX (t : ℝ) : ParticleEnsemble 2 1 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ unitVec1D (if i = 0 then -Real.exp (-t) else Real.exp (-t)))

private noncomputable def expCounterV (t : ℝ) : ParticleEnsemble 2 1 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ unitVec1D (if i = 0 then Real.exp (-t) else -Real.exp (-t)))

private lemma expCounter_isMTKernel : IsMTKernel (fun _ : ℝ ↦ (2 : ℝ)) 2 2 1 :=
  ⟨by norm_num, by norm_num, zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ _ _ ↦ by simp⟩

private lemma expCounter_isSol :
    IsContinuousMTSol (fun _ : ℝ ↦ (2 : ℝ)) 1 expCounterX expCounterV := by
  have hw_half : ∀ Z : ParticleEnsemble 2 1, ∀ i j : Fin 2,
      commWeight (fun _ : ℝ ↦ (2 : ℝ)) Z i j = 1 / 2 := fun Z i j ↦ by
    rw [commWeight_def, Fin.sum_univ_two]
    norm_num
  rw [isContinuousMTSol_iff_forall]
  intro t _ i
  refine ⟨?_, ?_⟩
  · fin_cases i
    · have hdx0 : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
        ((hasDerivAt_id' t).neg.exp.neg).congr_deriv (by dsimp; ring)
      exact (hasDerivAt_unitVec1D hdx0).hasDerivWithinAt
    · have hdx1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id' t).neg.exp).congr_deriv (by dsimp; ring)
      exact (hasDerivAt_unitVec1D hdx1).hasDerivWithinAt
  · have hrhs : (1 : ℝ) • ∑ j : Fin 2, commWeight (fun _ : ℝ ↦ (2 : ℝ)) (expCounterX t) i j •
          (expCounterV t j - expCounterV t i) =
        unitVec1D (if i = 0 then -Real.exp (-t) else Real.exp (-t)) := by
      rw [one_smul, Fin.sum_univ_two, hw_half, hw_half]
      apply PiLp.ext
      intro k
      fin_cases k
      fin_cases i <;> simp [expCounterV, unitVec1D] <;> ring
    rw [hrhs]
    fin_cases i
    · have hdv0 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id' t).neg.exp).congr_deriv (by dsimp; ring)
      exact (hasDerivAt_unitVec1D hdv0).hasDerivWithinAt
    · have hdv1 : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
        ((hasDerivAt_id' t).neg.exp.neg).congr_deriv (by dsimp; ring)
      exact (hasDerivAt_unitVec1D hdv1).hasDerivWithinAt

private lemma expCounter_diam_vel (t : ℝ) :
    diamEnsemble (expCounterV t) = 2 * Real.exp (-t) := by
  have hdiff : ∀ c₁ c₂ : ℝ, ‖unitVec1D c₁ - unitVec1D c₂‖ = |c₁ - c₂| := fun c₁ c₂ ↦ by
    rw [show unitVec1D c₁ - unitVec1D c₂ = unitVec1D (c₁ - c₂) from rfl, norm_unitVec1D]
  refine le_antisymm ?_ ?_
  · rw [diamEnsemble_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change ‖expCounterV t 0 - expCounterV t 0‖ ≤ 2 * Real.exp (-t)
      rw [sub_self, norm_zero]
      exact mul_nonneg zero_le_two (Real.exp_pos (-t)).le
    · change ‖unitVec1D (Real.exp (-t)) - unitVec1D (-Real.exp (-t))‖ ≤ 2 * Real.exp (-t)
      rw [hdiff, sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos zero_lt_two (Real.exp_pos (-t)))]
    · change ‖unitVec1D (-Real.exp (-t)) - unitVec1D (Real.exp (-t))‖ ≤ 2 * Real.exp (-t)
      rw [hdiff, neg_sub_left, ← two_mul, abs_neg,
        abs_of_pos (mul_pos zero_lt_two (Real.exp_pos (-t)))]
    · change ‖expCounterV t 1 - expCounterV t 1‖ ≤ 2 * Real.exp (-t)
      rw [sub_self, norm_zero]
      exact mul_nonneg zero_le_two (Real.exp_pos (-t)).le
  · have h01 := norm_sub_le_diamEnsemble (expCounterV t) 0 1
    have h01_eq : ‖expCounterV t 0 - expCounterV t 1‖ = 2 * Real.exp (-t) := by
      change ‖unitVec1D (Real.exp (-t)) - unitVec1D (-Real.exp (-t))‖ = 2 * Real.exp (-t)
      rw [hdiff, sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos zero_lt_two (Real.exp_pos (-t)))]
    linarith

/-- Counterexample refuting `\label{B-0-6}` (`𝒟(V(t)) + κ ∫_0^{𝒟(X(t))} a(η) dη ≤ 𝒟(V(0))`):
with `N = 2`, `d = 1`, `a ≡ 1`, `κ = 1`, `X₀ = (0, 1)`, and `V₀ = (0, 0)`, the constant trajectory
satisfies all kernel and solution hypotheses, yet at `t = 0` the left-hand side of `\label{B-0-6}`
equals `1 > 0 = 𝒟(V(0))`. -/
theorem not_lyapunov_B06 :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble 2 1),
      IsMTKernel a 1 1 1 ∧
      (∀ r, 0 ≤ r → 0 < a r ∧ a r ≤ 1) ∧
      AntitoneOn a (Set.Ici 0) ∧
      ContinuousOn a (Set.Ici 0) ∧
      0 < κ ∧
      IsContinuousMTSol a κ X V ∧
      diamEnsemble (V 0) < diamEnsemble (V 0) + κ * ∫ η in (0 : ℝ)..diamEnsemble (X 0), a η := by
  let a : ℝ → ℝ := fun _ ↦ 1
  let X₀ : ParticleEnsemble 2 1 :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : EuclideanSpace ℝ (Fin 1)) else unitVec1D 1)
  let X : ℝ → ParticleEnsemble 2 1 := fun _ ↦ X₀
  let V : ℝ → ParticleEnsemble 2 1 := fun _ ↦ 0
  have ha_kern : IsMTKernel a 1 1 1 :=
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ _ _ ↦ by simp [a]⟩
  have hsol : IsContinuousMTSol a 1 X V := by
    intro t _
    refine ⟨hasDerivWithinAt_const t (Set.Ici 0) X₀, ?_⟩
    have h0 : mtVelRHS a 1 (X t) (V t) = 0 := by
      apply PiLp.ext
      intro i
      simp [mtVelRHS_apply, V]
    rw [h0]
    exact hasDerivWithinAt_const t (Set.Ici 0) 0
  have hdx : diamEnsemble (X 0) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [diamEnsemble_def]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [X, X₀, norm_unitVec1D]
    · have h01 := norm_sub_le_diamEnsemble (X 0) 0 1
      simpa [X, X₀, norm_unitVec1D] using h01
  have hdv : diamEnsemble (V 0) = 0 := by simp [diamEnsemble_def, V]
  refine ⟨a, 1, X, V, ha_kern, fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩,
    fun _ _ _ _ _ ↦ le_rfl, continuousOn_const, zero_lt_one, hsol, ?_⟩
  simp [hdv, hdx, a]

/-- Counterexample refuting `\label{B-0-5}` (second inequality) under standing `Assumption 2.1`
alone: for `N = 2`, `d = 1`, `a ≡ 2`, and `κ = 1`, the exact continuous MT solution
`x₁(t) = -e^{-t}`, `x₂(t) = e^{-t}`, `v₁(t) = e^{-t}`, `v₂(t) = -e^{-t}` satisfies
`IsMTKernel a 2 2 1`, yet `d/dt 𝒟(V)(1) = -2 e^{-1} > -4 e^{-1} = -κ a(𝒟(X(1))) 𝒟(V(1))`. -/
theorem not_sddi_vel_B05_of_isMTKernel :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble 2 1),
      IsMTKernel a 2 2 1 ∧ 0 < κ ∧ IsContinuousMTSol a κ X V ∧
      HasDerivWithinAt (fun t ↦ diamEnsemble (V t)) (-2 * Real.exp (-1)) (Set.Ici 0) 1 ∧
      -κ * a (diamEnsemble (X 1)) * diamEnsemble (V 1) < -2 * Real.exp (-1) := by
  have hderiv1 : HasDerivWithinAt (fun t ↦ diamEnsemble (expCounterV t))
      (-2 * Real.exp (-1)) (Set.Ici 0) 1 := by
    have hfun : (fun t ↦ diamEnsemble (expCounterV t)) = fun t ↦ 2 * Real.exp (-t) :=
      funext expCounter_diam_vel
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t)) (-2 * Real.exp (-1)) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).neg.exp).const_mul 2).congr_deriv (by dsimp; ring)
    exact hd.hasDerivWithinAt
  refine ⟨fun _ ↦ 2, 1, expCounterX, expCounterV, expCounter_isMTKernel, zero_lt_one,
    expCounter_isSol, hderiv1, ?_⟩
  rw [expCounter_diam_vel 1]
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Counterexample refuting `\label{thm: conti_flocking}` under standing
`Assumption 2.1` (`IsMTKernel a 2 2 1`, where `(B-1)` holds vacuously because `a ≡ 2` is not
integrable on `Ioi`). -/
theorem not_conti_flocking_of_isMTKernel :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble 2 1),
      IsMTKernel a 2 2 1 ∧ 0 < κ ∧ IsContinuousMTSol a κ X V ∧
      (IntegrableOn a (Set.Ioi (diamEnsemble (X 0))) →
        diamEnsemble (V 0) ≤ κ * ∫ s in Set.Ioi (diamEnsemble (X 0)), a s) ∧
      ∀ D_inf : ℝ,
        ¬ (∀ t ≥ 0, diamEnsemble (V t) ≤ diamEnsemble (V 0) * Real.exp (-(κ * a D_inf * t))) := by
  let a : ℝ → ℝ := fun _ ↦ 2
  refine ⟨a, 1, expCounterX, expCounterV, expCounter_isMTKernel, zero_lt_one, expCounter_isSol,
    fun hi ↦ ?_, fun D_inf hbound ↦ ?_⟩
  · exfalso
    have h_not : ¬ IntegrableOn a (Set.Ioi (diamEnsemble (expCounterX 0))) := by
      intro hint
      have h_inf : ∀ n : ℕ,
          (n : ℝ) ≤ ∫ _x in diamEnsemble (expCounterX 0)..(diamEnsemble (expCounterX 0) + n),
            (2 : ℝ) := by
        intro n
        rw [intervalIntegral.integral_const, smul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have htend := intervalIntegral_tendsto_integral_Ioi (diamEnsemble (expCounterX 0)) hint
        tendsto_id
      set J : ℝ := ∫ x in Set.Ioi (diamEnsemble (expCounterX 0)), a x
      obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 (J + 1) (by linarith))
      obtain ⟨n, hn⟩ := exists_nat_gt (max B (J + 1) + 1)
      have h_le := hB (diamEnsemble (expCounterX 0) + n)
        (by linarith [diamEnsemble_nonneg (expCounterX 0), le_max_left B (J + 1)])
      have h_contr : (n : ℝ) ≤ J + 1 := (h_inf n).trans (by simpa [a, J] using h_le.le)
      linarith [le_max_right B (J + 1)]
    exact h_not hi
  · have h1 := hbound 1 zero_le_one
    rw [expCounter_diam_vel 0, expCounter_diam_vel 1] at h1
    simp only [neg_zero, Real.exp_zero, mul_one, one_mul, a] at h1
    have hexp_lt : Real.exp (-2 : ℝ) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith

/-- Counterexample refuting `\label{cor: continuous_v_limit}` under
standing `Assumption 2.1` alone: in the same `N = 2`, `d = 1`, `a ≡ 2`, `κ = 1` model,
`v₁(t) = e^{-t} → 0 = v₁^∞`, yet `‖v₁(1) - v₁^∞‖ = e^{-1} > 2 e^{-2}`. -/
theorem not_continuous_v_limit_of_isMTKernel :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble 2 1) (V_inf : ParticleEnsemble 2 1),
      IsMTKernel a 2 2 1 ∧ 0 < κ ∧ IsContinuousMTSol a κ X V ∧
      (∀ i : Fin 2, Tendsto (fun t ↦ V t i) atTop (𝓝 (V_inf i))) ∧
      ∀ D_inf : ℝ,
        ((2 : ℝ) * diamEnsemble (V 0) / a D_inf) * Real.exp (-(κ * a D_inf * 1)) <
          ‖V 1 0 - V_inf 0‖ := by
  have hlim : ∀ i : Fin 2,
      Tendsto (fun t ↦ expCounterV t i) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((tendsto_order.1 hexp).2 ε hε)
    refine ⟨M₀, fun t ht ↦ ?_⟩
    rw [dist_zero_right]
    have hn : ‖expCounterV t i‖ = Real.exp (-t) := by
      fin_cases i
      · change ‖unitVec1D (Real.exp (-t))‖ = Real.exp (-t)
        rw [norm_unitVec1D, abs_of_pos (Real.exp_pos _)]
      · change ‖unitVec1D (-Real.exp (-t))‖ = Real.exp (-t)
        rw [norm_unitVec1D, abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [hn]
    exact hM₀ t ht
  refine ⟨fun _ ↦ 2, 1, expCounterX, expCounterV, 0, expCounter_isMTKernel, zero_lt_one,
    expCounter_isSol, hlim, fun D_inf ↦ ?_⟩
  have hnorm1 : ‖expCounterV 1 0 - (0 : ParticleEnsemble 2 1) 0‖ = Real.exp (-1) := by
    change ‖unitVec1D (Real.exp (-1)) - 0‖ = Real.exp (-1)
    rw [sub_zero, norm_unitVec1D, abs_of_pos (Real.exp_pos _)]
  rw [hnorm1, expCounter_diam_vel 0]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul : 2 * Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    have hinv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hlt1 : 2 * (Real.exp 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      exact he
    nlinarith [Real.exp_pos (-1 : ℝ)]
  simpa using hmul

end Section22Counterexamples

end Papers.arxiv_2408_10213
