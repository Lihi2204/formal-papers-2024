module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.PhaseBoundVel
public import Papers.arxiv_2406_01703.System

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Counterexample to Unconstrained Initial-Interval Differential Inequality

This module constructs an explicit 2-oscillator counterexample showing that the almost-everywhere
differential inequality for $q_\theta(t)$ in Lemma 2.3 (`\label{Main_Strong}`) of Carty, Choi,
Cicolani, and Pignotti (`arXiv:2406.01703v1`, Section 2) fails on a positive-measure subset
$(0, \tau / 2) \subset [0, \tau)$ when the initial history velocities on $(-\tau, 0)$ exceed
$R_\omega$, even when all stated hypotheses of Lemma 2.3 hold.

## Main declarations

* `Papers.«arxiv-2406.01703».exists_counterexample_mainStrong_Ici_zero`: explicit 2-oscillator
  witness on the complete digraph `Fin 2` demonstrating failure of the differential inequality
  on `(0, τ / 2)` without the `|deriv (θ₀ k) s| ≤ velBound Ω κ` hypothesis.

## Source correspondence

* Section 2, Lemma 2.3 (`\label{Main_Strong}`): counterexample motivating the hypothesis split
  between `mainStrong_ae_Ici_tau` (unconditional on $[\tau, \infty)$) and `mainStrong_ae_Ici_zero`
  (requiring $|\dot{\theta}_i^0(s)| \le R_\omega$ on $(-\tau, 0)$); see `README.md` (`##
  Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset MeasureTheory Metric Real Set
open scoped Topology

private lemma counterexample_sin_u_gt {u : ℝ} (hu_lb : 4 / 100 < u) (hu_lt : u < 1) :
    (2 / 100 : ℝ) < Real.sin u := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h1_lt : (1 : ℝ) < Real.pi / 2 := by
    rw [lt_div_iff₀ zero_lt_two, one_mul]
    linarith only [hpi3]
  have hu_ub : u < Real.pi / 2 := hu_lt.trans h1_lt
  have hjordan := Real.mul_le_sin (by linarith only [hu_lb]) hu_ub.le
  have hpi_lt : (1 / 2 : ℝ) * u < (2 / Real.pi) * u := by
    rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left two_pos Real.pi_pos hpi4) (by linarith only [hu_lb])
  have h2_100 : (2 / 100 : ℝ) < (1 / 2 : ℝ) * u := by linarith only [hu_lb]
  exact h2_100.trans (hpi_lt.trans_le hjordan)

private lemma counterexample_deriv_ineq {dq sin1 posNegSin0 : ℝ}
    (hdq : dq = (39 / 41) * (-sin1 + posNegSin0))
    (hsin1 : sin1 ≤ 1 / 100 + (10 : ℝ)⁻¹ ^ 6 / 2)
    (hsin0 : (2 / 100 : ℝ) < posNegSin0) :
    2 * Real.sin ((10 : ℝ)⁻¹ ^ 6) < dq := by
  have htau_sin : Real.sin ((10 : ℝ)⁻¹ ^ 6) ≤ (10 : ℝ)⁻¹ ^ 6 :=
    Real.sin_le (by positivity)
  have hdq_gt : (8 / 1000 : ℝ) < dq := by
    rw [hdq]
    linarith only [hsin1, hsin0]
  have htau_small : (2 : ℝ) * (10 : ℝ)⁻¹ ^ 6 < 8 / 1000 := by norm_num
  linarith only [hdq_gt, htau_sin, htau_small]

private lemma ce_tan_bound {Rω τmax τ2 D0 η2 dInf2 C2 : ℝ}
    (hRω : Rω = 1) (hmax : τmax = τ2) (hτ2_eq : τ2 = (10 : ℝ)⁻¹ ^ 6)
    (hcosτ2 : 1 / 2 ≤ Real.cos τ2) (hsinτ2 : 0 ≤ Real.sin τ2 ∧ Real.sin τ2 ≤ τ2)
    (hD0_high : D0 ≤ 21 / 100)
    (hc2_pos : 0 < C2) (hc2_ub : C2 ≤ 164)
    (hη2_eq : η2 = 10) (hdInf2_eq : dInf2 = 1 / 200) :
    Real.tan (Rω * τmax) <
      (1 - 2 / η2) * dInf2 / ((1 + 1 / (1 - D0)) * 2 * ((2 - 1 : ℕ) : ℝ) * C2) := by
  rw [hRω, hmax, one_mul, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
  have htan_le : Real.tan τ2 ≤ 2 * τ2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hdiv : Real.sin τ2 / Real.cos τ2 ≤ Real.sin τ2 / (1 / 2) :=
      div_le_div_of_nonneg_left hsinτ2.1 (by norm_num) hcosτ2
    have hdiv2 : Real.sin τ2 / (1 / 2) = 2 * Real.sin τ2 := by ring
    linarith only [hdiv, hdiv2, hsinτ2.2]
  have hfrac_le : 1 / (1 - D0) ≤ 100 / 79 := by
    rw [div_le_iff₀ (by linarith only [hD0_high])]
    linarith only [hD0_high]
  have hden_pos : 0 < (1 + 1 / (1 - D0)) * 2 * C2 := by
    have : 0 ≤ 1 / (1 - D0) := div_nonneg zero_le_one (by linarith only [hD0_high])
    positivity [hc2_pos]
  have hden_lt : (1 + 1 / (1 - D0)) * 2 * C2 < 1000 := by
    have h1p_nn : 0 ≤ 1 + 1 / (1 - D0) := by
      have : 0 ≤ 1 / (1 - D0) := div_nonneg zero_le_one (by linarith only [hD0_high])
      linarith
    have h1p_le : 1 + 1 / (1 - D0) ≤ 179 / 79 := by linarith only [hfrac_le]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h1p_le zero_le_two)
      hc2_ub hc2_pos.le (by positivity)
    linarith only [hmul]
  have hnum_eq : (1 - 2 / η2) * dInf2 = 4 / 1000 := by
    rw [hη2_eq, hdInf2_eq]; norm_num
  have hrhs_gt :
      (4 / 1000 : ℝ) / 1000 < (1 - 2 / η2) * dInf2 / ((1 + 1 / (1 - D0)) * 2 * C2) := by
    rw [hnum_eq]
    exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
  have h2τ2 : 2 * τ2 < (4 / 1000 : ℝ) / 1000 := by
    rw [hτ2_eq]; norm_num
  linarith only [htan_le, h2τ2, hrhs_gt]

private lemma ce_kappa_bound {Rω τmax τ2 DΩ D0 η2 dInf2 C2 : ℝ}
    (hRω : Rω = 1) (hmax : τmax = τ2) (hτ2_eq : τ2 = (10 : ℝ)⁻¹ ^ 6) (hDΩ : DΩ = 0)
    (hcosτ2 : 1 / 2 ≤ Real.cos τ2) (hsinτ2 : 0 ≤ Real.sin τ2 ∧ Real.sin τ2 ≤ τ2)
    (hD0_high : D0 ≤ 21 / 100)
    (hc2_pos : 0 < C2) (hc2_ub : C2 ≤ 164)
    (hη2_eq : η2 = 10) (hdInf2_eq : dInf2 = 1 / 200) :
    (1 + 1 / (1 - D0)) *
      ((DΩ + 2 * 1 * Real.sin (Rω * τmax)) * ((2 - 1 : ℕ) : ℝ) * C2 /
        (2 * Real.cos (Rω * τmax))) *
      (1 / ((1 - 2 / η2) * dInf2)) < 1 := by
  rw [hRω, hmax, hDΩ, one_mul, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
  have hfrac_le : 1 / (1 - D0) ≤ 100 / 79 := by
    rw [div_le_iff₀ (by linarith only [hD0_high])]
    linarith only [hD0_high]
  have h1plus_lt : 1 + 1 / (1 - D0) < 3 := by linarith only [hfrac_le]
  have hmid_le : (0 + 2 * 1 * Real.sin τ2) * C2 / (2 * Real.cos τ2) ≤ 2 * τ2 * 164 := by
    have hnum_le : (0 + 2 * 1 * Real.sin τ2) * C2 ≤ 2 * τ2 * 164 := by
      nlinarith only [hsinτ2.1, hsinτ2.2, hc2_pos, hc2_ub]
    exact (div_le_div_of_nonneg_left (by positivity [hsinτ2.1, hc2_pos]) (by norm_num)
      (by linarith only [hcosτ2] : 1 ≤ 2 * Real.cos τ2)).trans (by simpa using hnum_le)
  have htail_eq : (1 : ℝ) / ((1 - 2 / η2) * dInf2) = 250 := by
    rw [hη2_eq, hdInf2_eq]; norm_num
  rw [htail_eq]
  have hmid_nn : 0 ≤ (0 + 2 * 1 * Real.sin τ2) * C2 / (2 * Real.cos τ2) := by
    positivity [hsinτ2.1, hc2_pos, hcosτ2]
  have h1 :
      (1 + 1 / (1 - D0)) * ((0 + 2 * 1 * Real.sin τ2) * C2 / (2 * Real.cos τ2)) ≤
        3 * (2 * τ2 * 164) :=
    mul_le_mul h1plus_lt.le hmid_le hmid_nn (by norm_num)
  have h3tau : 3 * (2 * τ2 * 164) * 250 < 1 := by
    rw [hτ2_eq]; norm_num
  linarith only [h1, h3tau]

private lemma ce_strict_Ioo {G2 : Digraph (Fin 2)} {Ω2 : Fin 2 → ℝ} {κ2 τ2 ξ2 η2 : ℝ}
    {τMat2 : Fin 2 → Fin 2 → ℝ} {θ02 θ2 : Fin 2 → ℝ → ℝ}
    (hG2_eq : G2 = ⟨fun i j => i ≠ j⟩) (hΩ2_eq : Ω2 = fun _ => 0) (hκ2_eq : κ2 = 1)
    (hτ2_eq : τ2 = (10 : ℝ)⁻¹ ^ 6) (hτ2_pos : 0 < τ2)
    (hτMat2_eq : τMat2 = fun i j => if i = j then 0 else τ2)
    (hθ02_0 : θ02 0 = fun _ => 0)
    (hθ02_1 : θ02 1 = fun s => 1 / 100 - (21 / 100) * (s / τ2) ^ 2)
    (hη2_eq : η2 = 10) (hmax2 : maxDelay τMat2 = τ2)
    (hτ2_nonneg : IsNonnegDelayMatrix τMat2)
    (hsol2 : IsKuramotoSolution G2 Ω2 κ2 τMat2 θ02 θ2)
    (hRω2 : velBound Ω2 κ2 = 1) (hDΩ2 : natFreqDiam Ω2 = 0)
    (hcosτ2 : 1 / 2 ≤ Real.cos τ2) (hc2_pos : 0 < kuramotoC 2 η2 ξ2) :
    ∀ t ∈ Set.Ioo 0 (τ2 / 2),
      natFreqDiam Ω2 + 2 * κ2 * Real.sin (velBound Ω2 κ2 * maxDelay τMat2) -
          (2 * κ2 * Real.cos (velBound Ω2 κ2 * maxDelay τMat2) /
            (((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η2 ξ2)) *
            qFunc η2 (fun i => θ2 i t) <
        deriv (fun s => qFunc η2 (fun i => θ2 i s)) t := by
  have hperm_refl :
      ∀ x : Fin 2 → ℝ, permQ η2 (Equiv.refl (Fin 2)) x = (39 / 41) * (x 1 - x 0) := by
    intro x
    rw [permQ_def, upperEnsemble_of_lt (by omega), upperEnsemble_last (by omega),
      lowerEnsemble_succ (by omega), lowerEnsemble_zero (by omega)]
    have huc : upperCoeff 2 η2 0 = 40 := by
      rw [upperCoeff_of_lt (by omega), upperCoeff_of_le (by omega), hη2_eq]; norm_num
    have hlc : lowerCoeff 2 η2 1 = 40 := by
      rw [lowerCoeff_succ, lowerCoeff_zero, hη2_eq]; norm_num
    rw [huc, hlc]
    simp only [Function.comp_apply, Equiv.refl_apply]
    have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have e1 : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [e0, e1]
    ring
  have hphase_bounds : ∀ s ∈ Set.Ioo 0 (τ2 / 2),
      |θ2 0 s| < τ2 / 2 ∧ |θ2 1 s - 1 / 100| < τ2 / 2 := by
    intro s hs
    obtain ⟨hs0, hs2⟩ := hs
    have hκ2_pos : 0 < κ2 := by rw [hκ2_eq]; exact zero_lt_one
    have h0 : |θ2 0 s - θ2 0 0| ≤ 1 * |s - 0| :=
      hRω2 ▸ abs_phase_sub_le hτ2_nonneg hsol2 hκ2_pos.le 0 le_rfl hs0.le
    have h1 : |θ2 1 s - θ2 1 0| ≤ 1 * |s - 0| :=
      hRω2 ▸ abs_phase_sub_le hτ2_nonneg hsol2 hκ2_pos.le 1 le_rfl hs0.le
    have e0 : θ2 0 0 = 0 := by
      rw [hsol2.eqOn 0 ⟨by rw [hmax2]; linarith only [hτ2_pos], le_rfl⟩, hθ02_0]
    have e1 : θ2 1 0 = 1 / 100 := by
      rw [hsol2.eqOn 1 ⟨by rw [hmax2]; linarith only [hτ2_pos], le_rfl⟩, hθ02_1]; norm_num
    rw [e0, sub_zero, sub_zero, abs_of_pos hs0, one_mul] at h0
    rw [e1, sub_zero, abs_of_pos hs0, one_mul] at h1
    exact ⟨h0.trans_lt hs2, h1.trans_lt hs2⟩
  have hq_Ioo : ∀ s ∈ Set.Ioo 0 (τ2 / 2),
      qFunc η2 (fun i => θ2 i s) = (39 / 41) * (θ2 1 s - θ2 0 s) := by
    intro s hs
    obtain ⟨h0, h1⟩ := hphase_bounds s hs
    have hτ2_lt : τ2 < 1 / 100 := by rw [hτ2_eq]; norm_num
    have hle : θ2 0 s ≤ θ2 1 s := by
      linarith only [(abs_lt.mp h0).2, (abs_lt.mp h1).1, hτ2_lt]
    have hmono : Monotone (fun k : Fin 2 => θ2 (Equiv.refl (Fin 2) k) s) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact hle
      · exact absurd hab (by decide)
      · exact le_rfl
    have hη2_one : 1 < η2 := by rw [hη2_eq]; norm_num
    rw [qFunc_eq_permQ_of_monotone hη2_one _ hmono, hperm_refl]
  intro t ht
  obtain ⟨ht0, ht2⟩ := ht
  have ht_lt_τ2 : t < τ2 := lt_trans ht2 (half_lt_self hτ2_pos)
  have hev : (fun s => qFunc η2 (fun i => θ2 i s)) =ᶠ[𝓝 t]
      (fun s => (39 / 41) * (θ2 1 s - θ2 0 s)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨ht0, ht2⟩) hq_Ioo
  have hd0 := hsol2.hasDerivAt 0 t ht0
  have hd1 := hsol2.hasDerivAt 1 t ht0
  have hmem_delay : t - τ2 ∈ Set.Icc (-maxDelay τMat2) 0 := by
    rw [hmax2]; constructor <;> linarith only [ht0, ht_lt_τ2]
  have hvel0 :
      kuramotoRHS G2 Ω2 κ2 τMat2 (ODE.historySegment (fun s j => θ2 j s) t) 0 =
        Real.sin (θ02 1 (t - τ2) - θ2 0 t) := by
    rw [kuramotoRHS_historySegment, Fin.sum_univ_two]
    have hadj01 : adjIndicator G2 0 1 = 1 := by
      classical
      have h01 : G2.Adj 0 1 := by rw [hG2_eq]; decide
      rw [adjIndicator_def, ite_eq_left h01]
    have hτ01 : τMat2 0 1 = τ2 := by rw [hτMat2_eq]; simp
    have heq1 : θ2 1 (t - τ2) = θ02 1 (t - τ2) := hsol2.eqOn 1 hmem_delay
    rw [hΩ2_eq, hκ2_eq, hadj01, hτ01, heq1]
    norm_num
  have hvel1 :
      kuramotoRHS G2 Ω2 κ2 τMat2 (ODE.historySegment (fun s j => θ2 j s) t) 1 =
        -Real.sin (θ2 1 t) := by
    rw [kuramotoRHS_historySegment, Fin.sum_univ_two]
    have hadj10 : adjIndicator G2 1 0 = 1 := by
      classical
      have h10 : G2.Adj 1 0 := by rw [hG2_eq]; decide
      rw [adjIndicator_def, ite_eq_left h10]
    have hτ10 : τMat2 1 0 = τ2 := by rw [hτMat2_eq]; simp
    have heq0 : θ2 0 (t - τ2) = 0 := by
      rw [hsol2.eqOn 0 hmem_delay, hθ02_0]
    rw [hΩ2_eq, hκ2_eq, hadj10, hτ10, heq0]
    norm_num [Real.sin_neg]
  have hderiv_q :
      deriv (fun s => qFunc η2 (fun i => θ2 i s)) t =
        (39 / 41) * (-Real.sin (θ2 1 t) + (-Real.sin (θ02 1 (t - τ2) - θ2 0 t))) := by
    have hd_sub : HasDerivAt (fun s => (39 / 41) * (θ2 1 s - θ2 0 s))
        ((39 / 41) * (-Real.sin (θ2 1 t) + (-Real.sin (θ02 1 (t - τ2) - θ2 0 t)))) t := by
      have hsub_d := (hd1.fun_sub hd0).const_mul (39 / 41)
      rw [hvel1, hvel0] at hsub_d
      exact hsub_d.congr_deriv (by ring)
    rw [hev.deriv_eq, hd_sub.deriv]
  obtain ⟨hb0, hb1⟩ := hphase_bounds t ⟨ht0, ht2⟩
  have hθ1_pos : 0 < θ2 1 t := by
    have hτ_small : τ2 / 2 < 1 / 100 := by rw [hτ2_eq]; norm_num
    linarith only [(abs_lt.mp hb1).1, hτ_small]
  have hsin1_le : Real.sin (θ2 1 t) ≤ 1 / 100 + τ2 / 2 :=
    (Real.sin_le hθ1_pos.le).trans (by linarith only [(abs_lt.mp hb1).2])
  have hsq_lb : (1 / 4 : ℝ) < ((t - τ2) / τ2) ^ 2 := by
    have hneg : (1 / 2 : ℝ) < (τ2 - t) / τ2 :=
      (lt_div_iff₀ hτ2_pos).mpr (by linarith only [ht2])
    have hsq : (1 / 2 : ℝ) ^ 2 < ((τ2 - t) / τ2) ^ 2 := by gcongr
    have heq : ((t - τ2) / τ2) ^ 2 = ((τ2 - t) / τ2) ^ 2 := by ring
    linarith only [hsq, heq]
  have hsq_ub : ((t - τ2) / τ2) ^ 2 < 1 := by
    refine (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨?_, ?_⟩)
    · exact (lt_div_iff₀ hτ2_pos).mpr (by linarith only [ht0])
    · exact (div_lt_one hτ2_pos).mpr (by linarith only [ht_lt_τ2, hτ2_pos])
  let u : ℝ := θ2 0 t - θ02 1 (t - τ2)
  have hu_lb : 4 / 100 < u := by
    have hτ2_400 : τ2 / 2 < 1 / 400 := by rw [hτ2_eq]; norm_num
    change 4 / 100 < θ2 0 t - θ02 1 (t - τ2)
    rw [hθ02_1]
    dsimp only
    linarith only [(abs_lt.mp hb0).1, hsq_lb, hτ2_400]
  have hu_lt_one : u < 1 := by
    have hτ2_1 : 20 / 100 + τ2 / 2 < 1 := by rw [hτ2_eq]; norm_num
    change θ2 0 t - θ02 1 (t - τ2) < 1
    rw [hθ02_1]
    dsimp only
    linarith only [(abs_lt.mp hb0).2, hsq_ub, hτ2_1]
  have hsin_u : (2 / 100 : ℝ) < -Real.sin (θ02 1 (t - τ2) - θ2 0 t) := by
    have hneg : -Real.sin (θ02 1 (t - τ2) - θ2 0 t) = Real.sin u := by
      have hu_neg : θ02 1 (t - τ2) - θ2 0 t = -u := by dsimp only [u]; ring
      rw [hu_neg, Real.sin_neg, neg_neg]
    rw [hneg]
    exact counterexample_sin_u_gt hu_lb hu_lt_one
  have hq_nn : 0 ≤ qFunc η2 (fun i => θ2 i t) :=
    qFunc_nonneg (by rw [hη2_eq]; norm_num) (fun i => θ2 i t)
  have hcos_pos : 0 < Real.cos (1 * (10 : ℝ)⁻¹ ^ 6) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.cos (1 * (10 : ℝ)⁻¹ ^ 6) := by
      simpa [← hτ2_eq] using hcosτ2
    linarith only [h1]
  have hsub_nn :
      0 ≤ (2 * 1 * Real.cos (1 * (10 : ℝ)⁻¹ ^ 6) /
        (((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η2 ξ2)) * qFunc η2 (fun i => θ2 i t) := by
    positivity [hc2_pos, hcos_pos, hq_nn]
  rw [hDΩ2, hRω2, hmax2, one_mul, hκ2_eq, zero_add, hτ2_eq]
  have hsin1_le' : Real.sin (θ2 1 t) ≤ 1 / 100 + (10 : ℝ)⁻¹ ^ 6 / 2 := hτ2_eq ▸ hsin1_le
  have hineq := counterexample_deriv_ineq hderiv_q hsin1_le' hsin_u
  linarith only [hineq, hsub_nn]

/-- Explicit 2-oscillator counterexample on a strongly connected digraph showing that the
almost-everywhere differential inequality for `qFunc η (fun i => θ i t)` on `[0, ∞)` fails on a
positive-measure subset when the initial-history derivative bound
`|deriv (θ₀ k) s| ≤ velBound Ω κ` on `(-maxDelay τMat, 0)` is omitted, even when
`IsKuramotoDelayMatrix`, `IsKuramotoInitialData`, `IsKuramotoSolution`, and all phase-confinement
and coupling-strength parameter inequalities hold. -/
theorem exists_counterexample_mainStrong_Ici_zero :
    ∃ (G : Digraph (Fin 2)) (Ω : Fin 2 → ℝ) (κ : ℝ) (τMat : Fin 2 → Fin 2 → ℝ)
      (θ₀ θ : Fin 2 → ℝ → ℝ) (ζ ξ dInf η : ℝ),
      G.IsStronglyConnected ∧
      IsKuramotoDelayMatrix G τMat ∧
      0 < κ ∧
      IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
      IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
      initPhaseDiam θ₀ (maxDelay τMat) < ζ ∧
      ζ < ξ ∧
      ξ < Real.pi ∧
      0 < dInf ∧
      dInf < min (Real.pi / 2) (phaseDiam θ 0) ∧
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η ∧
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η ξ) ∧
      dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2 ∧
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ ∧
      ¬ (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
          deriv (fun s => qFunc η (fun i => θ i s)) t ≤
            natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
              (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
                (((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η ξ)) *
                qFunc η (fun i => θ i t)) := by
  let G2 : Digraph (Fin 2) := ⟨fun i j => i ≠ j⟩
  let Ω2 : Fin 2 → ℝ := fun _ => 0
  let κ2 : ℝ := 1
  let τ2 : ℝ := (10 : ℝ)⁻¹ ^ 6
  have hτ2_pos : (0 : ℝ) < τ2 := by dsimp only [τ2]; positivity
  have hτ2_le_one : τ2 ≤ 1 := by dsimp only [τ2]; norm_num
  let τMat2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else τ2
  let θ02 : Fin 2 → ℝ → ℝ :=
    fun i s => if i = 0 then 0 else 1 / 100 - (21 / 100) * (s / τ2) ^ 2
  let ζ2 : ℝ := 1
  let ξ2 : ℝ := 2
  let dInf2 : ℝ := 1 / 200
  let η2 : ℝ := 10
  have hG2 : G2.IsStronglyConnected := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hij
  have hτ2_nonneg : IsNonnegDelayMatrix τMat2 := by
    refine ⟨fun i => by simp [τMat2], fun i j => ?_⟩
    by_cases hij : i = j <;> simp [τMat2, hij, hτ2_pos.le]
  have hτ2_kur : IsKuramotoDelayMatrix G2 τMat2 := by
    refine ⟨hτ2_nonneg, fun i j hij => ?_⟩
    dsimp only [τMat2]
    split_ifs with h
    · exact absurd h hij
    · exact hτ2_pos
  have hmax2 : maxDelay τMat2 = τ2 := by
    apply le_antisymm
    · refine maxDelay_le hτ2_pos.le fun i j => ?_
      by_cases hij : i = j <;> simp [τMat2, hij, hτ2_pos.le]
    · exact (by simp [τMat2] : τ2 = τMat2 0 1) ▸ le_maxDelay τMat2 0 1
  have hθ02_0 : θ02 0 = fun _ => 0 := rfl
  have hθ02_1 : θ02 1 = fun s => 1 / 100 - (21 / 100) * (s / τ2) ^ 2 := rfl
  have hd_θ02_1 : ∀ s : ℝ, HasDerivAt (θ02 1) (-(42 / 100) * s / τ2 ^ 2) s := by
    intro s
    have h1 := (hasDerivAt_const s (1 / 100)).fun_sub
      ((((hasDerivAt_id s).div_const τ2).fun_mul
        ((hasDerivAt_id s).div_const τ2)).const_mul (21 / 100))
    have hfn : (fun i : ℝ => 1 / 100 - (21 / 100) * (id i / τ2 * (id i / τ2))) = θ02 1 :=
      funext fun x => by dsimp only [id, θ02]; simp; ring
    rw [hfn] at h1
    refine h1.congr_deriv ?_
    dsimp only [id]; ring
  have hinit2 : IsKuramotoInitialData (maxDelay τMat2) θ02 := by
    rw [hmax2]
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ⟨0, ?_⟩⟩
    · fin_cases i
      · exact continuousOn_const
      · change ContinuousOn (fun s => 1 / 100 - (21 / 100) * (s / τ2) ^ 2) _; fun_prop
    · fin_cases i
      · exact differentiableOn_const 0
      · change DifferentiableOn ℝ (fun s => 1 / 100 - (21 / 100) * (s / τ2) ^ 2) _
        have hsq_eq : (fun s : ℝ => 1 / 100 - (21 / 100) * (s / τ2) ^ 2) =
            fun s : ℝ => 1 / 100 - (21 / 100) * ((s / τ2) * (s / τ2)) :=
          funext fun s => by ring
        rw [hsq_eq]
        exact (differentiableOn_const _).sub
          (((differentiableOn_id.div_const τ2).mul
            (differentiableOn_id.div_const τ2)).const_mul _)
    · fin_cases i
      · refine ⟨0, fun y ⟨s, hs⟩ => ?_⟩
        change |deriv (θ02 0) s.1| = y at hs
        simp [← hs, θ02]
      · refine ⟨(42 / 100) / τ2, fun y ⟨s, hs⟩ => ?_⟩
        change |deriv (θ02 1) s.1| = y at hs
        rw [← hs, (hd_θ02_1 s.1).deriv, abs_div, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 42 / 100), abs_of_pos (sq_pos_of_pos hτ2_pos)]
        have hs_abs : |s.1| ≤ τ2 := abs_le.mpr ⟨s.2.1.le, by linarith [s.2.2, hτ2_pos]⟩
        have hmul : (42 / 100) * |s.1| / τ2 ^ 2 ≤ (42 / 100) * τ2 / τ2 ^ 2 := by gcongr
        exact hmul.trans_eq (by rw [sq, mul_div_mul_right _ _ hτ2_pos.ne'])
    · fin_cases i
      · change Tendsto (deriv (θ02 0)) (𝓝[<] 0) (𝓝 0)
        simp [θ02]
      · change Tendsto (deriv (θ02 1)) (𝓝[<] 0) (𝓝 0)
        have hd_eq : deriv (θ02 1) = fun s => -(42 / 100) * s / τ2 ^ 2 :=
          funext fun s => (hd_θ02_1 s).deriv
        rw [hd_eq]
        have hcont : Continuous (fun s : ℝ => -(42 / 100) * s / τ2 ^ 2) := by fun_prop
        have h0 : Tendsto (fun s : ℝ => -(42 / 100) * s / τ2 ^ 2) (𝓝 0) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := 0)).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨θ2, hsol2, _⟩ :=
    existsUnique_kuramotoSolution (by decide : 2 ≤ 2) G2 Ω2 κ2 hτ2_nonneg hinit2.1
  have hD0_low : 1 / 100 ≤ initPhaseDiam θ02 (maxDelay τMat2) := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-maxDelay τMat2) 0 := by rw [hmax2]; exact ⟨by linarith, le_rfl⟩
    have habs := abs_sub_le_initPhaseDiam hinit2.1 1 0 h0 h0
    have hval : |θ02 1 0 - θ02 0 0| = 1 / 100 := by simp [θ02]
    linarith
  have hD0_high : initPhaseDiam θ02 (maxDelay τMat2) ≤ 21 / 100 := by
    rw [hmax2, initPhaseDiam_def]
    refine Finset.sup'_le _ _ fun q _ => csSup_le
      (Set.Nonempty.image _ ⟨(0, 0), ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩) ?_
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hsq : ∀ u ∈ Set.Icc (-τ2) 0, 0 ≤ (u / τ2) ^ 2 ∧ (u / τ2) ^ 2 ≤ 1 := by
      intro u hu
      refine ⟨sq_nonneg _, ?_⟩
      have habs : |u / τ2| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ2_pos, div_le_one hτ2_pos, abs_le]
        exact ⟨hu.1, by linarith [hu.2, hτ2_pos]⟩
      rw [← sq_abs (u / τ2)]
      exact (sq_le_one_iff₀ (abs_nonneg _)).mpr habs
    have hval0 : ∀ u, θ02 0 u = 0 := fun _ => rfl
    have hval1 : ∀ u, θ02 1 u = 1 / 100 - (21 / 100) * (u / τ2) ^ 2 := fun _ => rfl
    rcases q with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change |θ02 0 s - θ02 0 t| ≤ 21 / 100
      rw [hval0 s, hval0 t, sub_self, abs_zero]
      norm_num
    · change |θ02 0 s - θ02 1 t| ≤ 21 / 100
      rw [hval0 s, hval1 t, abs_le]
      constructor <;> linarith [(hsq t ht).1, (hsq t ht).2]
    · change |θ02 1 s - θ02 0 t| ≤ 21 / 100
      rw [hval1 s, hval0 t, abs_le]
      constructor <;> linarith [(hsq s hs).1, (hsq s hs).2]
    · change |θ02 1 s - θ02 1 t| ≤ 21 / 100
      rw [hval1 s, hval1 t, abs_le]
      constructor <;> linarith [(hsq s hs).1, (hsq s hs).2, (hsq t ht).1, (hsq t ht).2]
  have hRω2 : velBound Ω2 κ2 = 1 := by simp [velBound_def, Ω2, κ2]
  have hDΩ2 : natFreqDiam Ω2 = 0 := by simp [natFreqDiam_def, vecDiam_def, Ω2]
  have hp0_2 : phaseDiam θ2 0 = 1 / 100 := by
    apply le_antisymm
    · rw [phaseDiam_def, vecDiam_def]
      refine Finset.sup'_le _ _ fun p _ => ?_
      rcases p with ⟨i, j⟩
      rw [hsol2.eqOn i ⟨by rw [hmax2]; linarith, le_rfl⟩,
        hsol2.eqOn j ⟨by rw [hmax2]; linarith, le_rfl⟩]
      fin_cases i <;> fin_cases j <;> simp [θ02]
    · have h01 := abs_sub_le_phaseDiam θ2 0 1 0
      rw [hsol2.eqOn 0 ⟨by rw [hmax2]; linarith, le_rfl⟩,
        hsol2.eqOn 1 ⟨by rw [hmax2]; linarith, le_rfl⟩] at h01
      simp [θ02] at h01
      linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hsin2 : 1 / 2 ≤ Real.sin 2 := by
    have hle : Real.sin (5 * Real.pi / 6) ≤ Real.sin 2 := by
      rw [← Real.sin_pi_sub (5 * Real.pi / 6), ← Real.sin_pi_sub 2]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith) (by nlinarith) (by nlinarith)
    have hval : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [← Real.sin_pi_sub, show Real.pi - 5 * Real.pi / 6 = Real.pi / 6 by ring,
        Real.sin_pi_div_six]
    linarith
  have hcosτ2 : 1 / 2 ≤ Real.cos τ2 := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (y := Real.pi / 3)
      hτ2_pos.le (by linarith) (by linarith)
    rwa [Real.cos_pi_div_three] at hle
  have hsinτ2 : 0 ≤ Real.sin τ2 ∧ Real.sin τ2 ≤ τ2 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hτ2_pos.le (by linarith), Real.sin_le hτ2_pos.le⟩
  have hc2 : 82 ≤ kuramotoC 2 η2 ξ2 ∧ kuramotoC 2 η2 ξ2 ≤ 164 := by
    have huc : upperCoeff 2 η2 0 = 40 := by
      rw [upperCoeff_of_lt (by omega), upperCoeff_of_le (by omega)]; norm_num [η2]
    rw [kuramotoC_def, huc]
    dsimp only [ξ2]
    constructor
    · exact (div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (Real.sin_le_one 2)).trans_eq' (by norm_num)
    · exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsin2).trans_eq (by norm_num)
  have hη_sin2 : 1 / Real.sin ξ2 < η2 := by
    have hsin2_pos : 0 < Real.sin 2 := lt_of_lt_of_le (by norm_num) hsin2
    dsimp only [ξ2, η2]
    rw [div_lt_iff₀ hsin2_pos]
    calc
      (1 : ℝ) < 10 * (1 / 2) := by norm_num
      _ ≤ 10 * Real.sin 2 := mul_le_mul_of_nonneg_left hsin2 (by norm_num)
  have hη_cos2 : 1 / Real.cos (velBound Ω2 κ2 * maxDelay τMat2) < η2 := by
    rw [hRω2, hmax2, one_mul]
    have hcosτ2_pos : 0 < Real.cos τ2 := lt_of_lt_of_le (by norm_num) hcosτ2
    rw [div_lt_iff₀ hcosτ2_pos]
    calc
      (1 : ℝ) < 10 * (1 / 2) := by norm_num
      _ ≤ 10 * Real.cos τ2 := mul_le_mul_of_nonneg_left hcosτ2 (by norm_num)
      _ = η2 * Real.cos τ2 := rfl
  have hη2 :
      max (1 / Real.sin ξ2)
        (max (1 / Real.cos (velBound Ω2 κ2 * maxDelay τMat2)) (2 / (1 - ζ2 / ξ2))) < η2 :=
    max_lt hη_sin2 (max_lt hη_cos2 (by norm_num [ζ2, ξ2, η2]))
  have htan2 := ce_tan_bound hRω2 hmax2 rfl hcosτ2 hsinτ2
    hD0_high (by linarith [hc2.1]) hc2.2 rfl rfl
  have hκ2 := ce_kappa_bound hRω2 hmax2 rfl hDΩ2 hcosτ2 hsinτ2 hD0_high
    (by linarith [hc2.1]) hc2.2 rfl rfl
  refine ⟨G2, Ω2, κ2, τMat2, θ02, θ2, ζ2, ξ2, dInf2, η2, hG2, hτ2_kur, zero_lt_one,
    hinit2, hsol2, by dsimp only [ζ2]; linarith, by norm_num [ζ2, ξ2],
    by dsimp only [ξ2]; linarith, by norm_num [dInf2], ?_, hη2, htan2, ?_, hκ2, ?_⟩
  · rw [hp0_2]
    exact lt_min (by dsimp only [dInf2]; linarith [Real.two_le_pi]) (by norm_num [dInf2])
  · rw [hRω2, hmax2]
    have hdτ : dInf2 + 1 * τ2 < 1 := by dsimp only [dInf2, τ2]; norm_num
    have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    linarith only [hdτ, hpi2]
  · intro hae
    have hstrict := ce_strict_Ioo rfl rfl rfl rfl hτ2_pos rfl hθ02_0 hθ02_1 rfl hmax2
      hτ2_nonneg hsol2 hRω2 hDΩ2 hcosτ2 (by linarith [hc2.1])
    rw [ae_restrict_iff' measurableSet_Ici, ae_iff] at hae
    have hsub : Set.Ioo 0 (τ2 / 2) ⊆
        {t | ¬ (t ∈ Set.Ici (0 : ℝ) →
          deriv (fun s => qFunc η2 (fun i => θ2 i s)) t ≤
            natFreqDiam Ω2 + 2 * κ2 * Real.sin (velBound Ω2 κ2 * maxDelay τMat2) -
              (2 * κ2 * Real.cos (velBound Ω2 κ2 * maxDelay τMat2) /
                (((2 - 1 : ℕ) : ℝ) * kuramotoC 2 η2 ξ2)) *
                qFunc η2 (fun i => θ2 i t))} :=
      fun t ht hmem => not_le.mpr (hstrict t ht) (hmem ht.1.le)
    have hnull := measure_mono_null hsub hae
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith only [hnull, hτ2_pos]

end Papers.arxiv_2406_01703
