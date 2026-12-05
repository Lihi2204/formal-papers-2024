module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.PassiveTargetSystem
public import PaperLib.Analysis.ODE.BarbalatSplit

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Krstic Lemma B.6 and Passive Observer Target Lyapunov Estimates

This module formalizes Krstic's comparison lemma (Krstic–Kanellakopoulos–Kokotović 1995,
Lemma B.6) and the Section 6 Part A observer target Lyapunov derivative estimates of
Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

- **Krstic Lemma B.6 (`krstic_lemma_B6`)**: time-integrability, boundedness, and convergence
  $V(t) \to 0$ for $\dot{V} \le -a V + l_1 V + l_2$ on $[0, \infty)$ with $a > 0$ and
  nonnegative continuous $l_1, l_2 \in L^1([0, \infty))$.
- **Observer target Lyapunov bounds (`passive_lyapunov_vdot_bound`)**: boundary perturbation bound
  $|w(1, t)| \le \varepsilon (1 + B) \|w(\cdot, t)\|$, exact Lyapunov
  derivative inequality (`\label{eq:V_dot_final_bound_identifier}`, eqs. 1016–1021), and the
  strengthened form retaining $\frac{1}{2} w(0, t)^2$.

## Main declarations

- `Papers.arxiv_2401_07862.krstic_lemma_B6`
- `Papers.arxiv_2401_07862.passive_lyapunov_vdot_bound`

## Source correspondence

- Section 6 lines 994–1033 and 1123–1126 (`arXiv:2401.07862v1`): `krstic_lemma_B6`,
  `passive_lyapunov_vdot_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### Krstic Lemma B.6 and Observer Target Lyapunov Estimates -/

section ObserverLyapunovAnalysis

private lemma uIcc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    uIcc a b ⊆ Ici t₀ := fun _ hx ↦ (le_min ha hb).trans hx.1

private lemma intervalIntegral_le_setIntegral_Ici {q : ℝ → ℝ} {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hq_nn : ∀ s ≥ 0, 0 ≤ q s)
    (hq_int : IntegrableOn q (Ici (0 : ℝ)) volume) :
    ∫ s in t₀..t, q s ≤ ∫ s in Ici (0 : ℝ), q s := by
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hq_int (ae_restrict_of_forall_mem measurableSet_Ici hq_nn)
    (Eventually.of_forall fun s (hs : s ∈ Ioc t₀ t) ↦ (ht₀.trans hs.1.le : s ∈ Ici 0))

/-- **Krstic–Kanellakopoulos–Kokotović (1995), Lemma B.6** (used in Section 6, lines 1029–1033
and 1123–1126):
If $V \ge 0$ on $[0, \infty)$ satisfies $\dot{V}(t) \le -a V(t) + l_1(t) V(t) + l_2(t)$ with $a > 0$
and nonnegative continuous $l_1, l_2 \in L^1([0, \infty))$, then $V$ satisfies the two-point and
global comparison bounds, $V \in L^1([0, \infty))$, and
$V(t) \to 0$ as $t \to \infty$. -/
theorem krstic_lemma_B6 {a : ℝ} {V V' l₁ l₂ : ℝ → ℝ}
    (ha : 0 < a) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hl₁_nn : ∀ t ≥ 0, 0 ≤ l₁ t) (hl₂_nn : ∀ t ≥ 0, 0 ≤ l₂ t)
    (hl₁_cont : ContinuousOn l₁ (Ici (0 : ℝ))) (hl₂_cont : ContinuousOn l₂ (Ici (0 : ℝ)))
    (hl₁_int : IntegrableOn l₁ (Ici (0 : ℝ)) volume)
    (hl₂_int : IntegrableOn l₂ (Ici (0 : ℝ)) volume)
    (hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV_le : ∀ t ≥ 0, V' t ≤ -a * V t + l₁ t * V t + l₂ t) :
    (∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t →
      V t ≤ (Real.exp (-a * (t - t₀)) * V t₀ + ∫ s in t₀..t, l₂ s) *
        Real.exp (∫ s in t₀..t, l₁ s)) ∧
    (∀ t ≥ 0,
      V t ≤ (Real.exp (-a * t) * V 0 + ∫ s in Ici (0 : ℝ), l₂ s) *
        Real.exp (∫ s in Ici (0 : ℝ), l₁ s)) ∧
    IntegrableOn V (Ici (0 : ℝ)) volume ∧
    Tendsto V atTop (𝓝 0) := by
  let L₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, l₁ s
  let W : ℝ → ℝ := fun t ↦ Real.exp (a * t - L₁ t)
  let Ψ : ℝ → ℝ := fun t ↦ W t * V t - ∫ s in (0 : ℝ)..t, W s * l₂ s
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := fun t ht ↦ (hV_deriv t ht).continuousWithinAt
  have hW_cont : ContinuousOn W (Ici (0 : ℝ)) := Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul continuousOn_id).sub (continuousOn_intervalIntegral_Ici hl₁_cont))
  have hWl₂_cont : ContinuousOn (fun s ↦ W s * l₂ s) (Ici (0 : ℝ)) := hW_cont.mul hl₂_cont
  have hΨ_anti : AntitoneOn Ψ (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ W t * (V' t + a * V t - l₁ t * V t - l₂ t)) (convex_Ici 0)
      ((hW_cont.mul hV_cont).sub (continuousOn_intervalIntegral_Ici hWl₂_cont))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht ⊢
      have hdW : HasDerivAt W (W t * (a - l₁ t)) t := by
        simpa [W, Function.comp_def] using (Real.hasDerivAt_exp (a * t - L₁ t)).comp t
          ((((hasDerivAt_id t).const_mul a).sub
            (hasDerivAt_intervalIntegral_of_gt hl₁_cont ht)).congr_deriv (by ring))
      exact (((hdW.mul ((hV_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).sub
        (hasDerivAt_intervalIntegral_of_gt hWl₂_cont ht)).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ici] at ht; have hW_pos : 0 < W t := Real.exp_pos _; nlinarith [hV_le t ht.le]
  have hbound2 : ∀ ⦃t₀ t : ℝ⦄, 0 ≤ t₀ → t₀ ≤ t →
      V t ≤ (Real.exp (-a * (t - t₀)) * V t₀ + ∫ s in t₀..t, l₂ s) *
        Real.exp (∫ s in t₀..t, l₁ s) := by
    intro t₀ t ht₀ ht₀t; have hΨ_le := hΨ_anti ht₀ (ht₀.trans ht₀t) ht₀t
    have hadj₂ := intervalIntegral.integral_add_adjacent_intervals
      ((hWl₂_cont.mono (uIcc_subset_Ici_of_le le_rfl ht₀)).intervalIntegrable (μ := volume))
      ((hWl₂_cont.mono (uIcc_subset_Ici_of_le ht₀ (ht₀.trans ht₀t))).intervalIntegrable
        (μ := volume))
    have hWV_le : W t * V t ≤ W t₀ * V t₀ + ∫ s in t₀..t, W s * l₂ s := by
      dsimp [Ψ] at hΨ_le; linarith
    have hL₁_sub : ∀ ⦃s : ℝ⦄, 0 ≤ s → s ≤ t → L₁ t - L₁ s = ∫ τ in s..t, l₁ τ := fun s hs hst ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hl₁_cont.mono (uIcc_subset_Ici_of_le le_rfl hs)).intervalIntegrable (μ := volume))
        ((hl₁_cont.mono (uIcc_subset_Ici_of_le hs (hs.trans hst))).intervalIntegrable (μ := volume))
      dsimp [L₁]; linarith
    have hE_mul : ∀ ⦃s : ℝ⦄, 0 ≤ s → s ≤ t →
        Real.exp (L₁ t - a * t) * W s = Real.exp (-a * (t - s) + ∫ τ in s..t, l₁ τ) :=
      fun s hs hst ↦ by
        dsimp [W]; rw [← Real.exp_add, show L₁ t - a * t + (a * s - L₁ s) =
          -a * (t - s) + (L₁ t - L₁ s) by ring, hL₁_sub hs hst]
    have hmul_le := mul_le_mul_of_nonneg_left hWV_le (Real.exp_pos (L₁ t - a * t)).le
    have hlhs_eq : Real.exp (L₁ t - a * t) * (W t * V t) = V t := by
      rw [← mul_assoc, hE_mul (ht₀.trans ht₀t) le_rfl, sub_self, mul_zero,
        intervalIntegral.integral_same, add_zero, Real.exp_zero, one_mul]
    have ht₀_eq : Real.exp (L₁ t - a * t) * (W t₀ * V t₀) =
        Real.exp (-a * (t - t₀)) * V t₀ * Real.exp (∫ τ in t₀..t, l₁ τ) := by
      rw [← mul_assoc, hE_mul ht₀ ht₀t, Real.exp_add]; ring
    have hint_le : Real.exp (L₁ t - a * t) * ∫ s in t₀..t, W s * l₂ s ≤
        (∫ s in t₀..t, l₂ s) * Real.exp (∫ τ in t₀..t, l₁ τ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht₀t
        (((hWl₂_cont.mono (uIcc_subset_Ici_of_le ht₀ (ht₀.trans ht₀t))).intervalIntegrable
          (μ := volume)).const_mul _)
        (((hl₂_cont.mono (uIcc_subset_Ici_of_le ht₀ (ht₀.trans ht₀t))).intervalIntegrable
          (μ := volume)).mul_const _) fun s hs ↦ ?_
      rw [show Real.exp (L₁ t - a * t) * (W s * l₂ s) = (Real.exp (L₁ t - a * t) * W s) * l₂ s by
        ring, hE_mul (ht₀.trans hs.1) hs.2, mul_comm _ (Real.exp (∫ τ in t₀..t, l₁ τ))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hl₂_nn s (ht₀.trans hs.1))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hl₁_cont.mono (uIcc_subset_Ici_of_le ht₀ (ht₀.trans hs.1))).intervalIntegrable
          (μ := volume))
        ((hl₁_cont.mono (uIcc_subset_Ici_of_le (ht₀.trans hs.1)
          (ht₀.trans ht₀t))).intervalIntegrable (μ := volume))
      have hnn1 : 0 ≤ ∫ τ in t₀..s, l₁ τ := intervalIntegral.integral_nonneg (μ := volume) hs.1
        fun τ hτ ↦ hl₁_nn τ (ht₀.trans hτ.1)
      have hnp : -a * (t - s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.2])
      linarith
    rw [mul_add, hlhs_eq, ht₀_eq] at hmul_le; linarith
  have hglobal : ∀ t ≥ 0,
      V t ≤ (Real.exp (-a * t) * V 0 + ∫ s in Ici (0 : ℝ), l₂ s) *
        Real.exp (∫ s in Ici (0 : ℝ), l₁ s) := fun t ht ↦ by
    have hbase := hbound2 le_rfl ht; rw [sub_zero] at hbase
    have h1 := intervalIntegral_le_setIntegral_Ici le_rfl ht hl₁_nn hl₁_int
    have h2 := intervalIntegral_le_setIntegral_Ici le_rfl ht hl₂_nn hl₂_int
    have hnn : 0 ≤ Real.exp (-a * t) * V 0 + ∫ s in (0 : ℝ)..t, l₂ s :=
      add_nonneg (mul_nonneg (Real.exp_pos (-a * t)).le (hV_nn 0 le_rfl))
        (intervalIntegral.integral_nonneg (μ := volume) ht fun s hs ↦ hl₂_nn s hs.1)
    exact hbase.trans (mul_le_mul (add_le_add_right h2 _) (Real.exp_le_exp.mpr h1)
      (Real.exp_pos _).le (hnn.trans (add_le_add_right h2 _)))
  have hint_V : IntegrableOn V (Ici (0 : ℝ)) volume := by
    let I₁ : ℝ := ∫ s in Ici (0 : ℝ), l₁ s; let I₂ : ℝ := ∫ s in Ici (0 : ℝ), l₂ s
    let M_V : ℝ := (V 0 + I₂) * Real.exp I₁
    have hV_bdd : ∀ t ≥ 0, V t ≤ M_V := fun t ht ↦ by
      have hexp1 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hle : Real.exp (-a * t) * V 0 ≤ V 0 := by nlinarith [hV_nn 0 le_rfl]
      exact (hglobal t ht).trans (mul_le_mul_of_nonneg_right (add_le_add_left hle I₂)
        (Real.exp_pos _).le)
    let q : ℝ → ℝ := fun t ↦ a * V t - (M_V * l₁ t + l₂ t)
    have hanti := antitoneOn_add_integral_of_hasDerivWithinAt_le hV_deriv
      (((continuousOn_const (c := a)).mul hV_cont).sub
        (((continuousOn_const (c := M_V)).mul hl₁_cont).add hl₂_cont)) fun t ht ↦ by
        have := mul_le_mul_of_nonneg_left (hV_bdd t ht) (hl₁_nn t ht)
        dsimp [q]; linarith [hV_le t ht]
    refine (integrableOn_Ici_and_integral_le_of_intervalIntegral_le hV_cont hV_nn
      (C := (V 0 + M_V * I₁ + I₂) / a) fun T hT ↦ ?_).1
    have hV_i := (hV_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have hl1_i := (hl₁_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have hl2_i := (hl₂_cont.mono (uIcc_subset_Ici_of_le le_rfl hT)).intervalIntegrable (μ := volume)
    have ha_le := hanti le_rfl hT; change V T + ∫ s in (0 : ℝ)..T, q s ≤ V 0 at ha_le
    have hsplit : ∫ s in (0 : ℝ)..T, q s = a * (∫ s in (0 : ℝ)..T, V s) -
        (M_V * (∫ s in (0 : ℝ)..T, l₁ s) + ∫ s in (0 : ℝ)..T, l₂ s) := by
      dsimp [q]; rw [intervalIntegral.integral_sub (hV_i.const_mul a)
        ((hl1_i.const_mul M_V).add hl2_i), intervalIntegral.integral_add (hl1_i.const_mul M_V)
        hl2_i, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hMV0 : 0 ≤ M_V := mul_nonneg (add_nonneg (hV_nn 0 le_rfl)
      (setIntegral_nonneg measurableSet_Ici fun s hs ↦ hl₂_nn s hs)) (Real.exp_pos _).le
    have hmul_hi1 := mul_le_mul_of_nonneg_left
      (intervalIntegral_le_setIntegral_Ici le_rfl hT hl₁_nn hl₁_int) hMV0
    have hi2 := intervalIntegral_le_setIntegral_Ici le_rfl hT hl₂_nn hl₂_int
    exact (le_div_iff₀ ha).mpr (by linarith [hV_nn T hT])
  have htend_V : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let E₁ : ℝ := Real.exp (∫ s in Ici (0 : ℝ), l₁ s); have hE₁ : 0 < E₁ := Real.exp_pos _
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (intervalIntegral_tendsto_integral_Ioi 0 (hl₂_int.mono_set Ioi_subset_Ici_self) tendsto_id)
      (ε / (4 * E₁)) (by positivity)
    set t₀ : ℝ := max N₁ 0; have ht₀ : 0 ≤ t₀ := le_max_right _ _
    set K₀ : ℝ := V t₀ * E₁ + 1; have hK₀ : 0 < K₀ := by linarith [mul_nonneg (hV_nn t₀ ht₀) hE₁.le]
    set T₁ : ℝ := t₀ + (max 0 (Real.log (2 * K₀ / ε)) + 1) / a
    refine ⟨T₁, fun t htT₁ ↦ ?_⟩
    have ht₀_le : t₀ ≤ t := le_trans (by
      dsimp [T₁]
      linarith [show (0 : ℝ) < (max 0 (Real.log (2 * K₀ / ε)) + 1) / a by positivity]) htT₁
    have h_sub : max 0 (Real.log (2 * K₀ / ε)) + 1 ≤ a * (t - t₀) :=
      ((div_le_iff₀ ha).mp (by dsimp [T₁] at htT₁; linarith)).trans_eq (mul_comm _ _)
    have hexp_lt : Real.exp (-a * (t - t₀)) < ε / (2 * K₀) := by
      have hlog : -a * (t - t₀) < Real.log (ε / (2 * K₀)) := by
        rw [show ε / (2 * K₀) = (2 * K₀ / ε)⁻¹ by rw [inv_div], Real.log_inv]
        linarith [le_max_right 0 (Real.log (2 * K₀ / ε))]
      exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (by positivity))
    have hE_le : Real.exp (∫ s in t₀..t, l₁ s) ≤ E₁ :=
      Real.exp_le_exp.mpr (intervalIntegral_le_setIntegral_Ici ht₀ ht₀_le hl₁_nn hl₁_int)
    have hl2_tail : ∫ s in t₀..t, l₂ s < ε / (2 * E₁) := by
      have hdt : |(∫ s in (0 : ℝ)..t, l₂ s) - ∫ s in Ioi (0 : ℝ), l₂ s| < ε / (4 * E₁) := by
        simpa [Real.dist_eq] using hN₁ t (le_trans (le_max_left N₁ 0) ht₀_le)
      have hdt₀ : |(∫ s in Ioi (0 : ℝ), l₂ s) - ∫ s in (0 : ℝ)..t₀, l₂ s| < ε / (4 * E₁) := by
        rw [abs_sub_comm]; simpa [Real.dist_eq] using hN₁ t₀ (le_max_left N₁ 0)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hl₂_cont.mono (uIcc_subset_Ici_of_le le_rfl ht₀)).intervalIntegrable (μ := volume))
        ((hl₂_cont.mono (uIcc_subset_Ici_of_le ht₀ (ht₀.trans ht₀_le))).intervalIntegrable
          (μ := volume))
      have habs : |(∫ s in (0 : ℝ)..t, l₂ s) - ∫ s in (0 : ℝ)..t₀, l₂ s| < ε / (2 * E₁) :=
        lt_of_le_of_lt (abs_sub_le (∫ s in (0 : ℝ)..t, l₂ s)
          (∫ s in Ioi (0 : ℝ), l₂ s) (∫ s in (0 : ℝ)..t₀, l₂ s))
          ((add_lt_add hdt hdt₀).trans_eq (by ring))
      linarith [(le_abs_self _).trans_lt habs]
    have h_p1 : Real.exp (-a * (t - t₀)) * V t₀ * Real.exp (∫ s in t₀..t, l₁ s) < ε / 2 := by
      have h1 : Real.exp (-a * (t - t₀)) * V t₀ * Real.exp (∫ s in t₀..t, l₁ s) ≤
          Real.exp (-a * (t - t₀)) * K₀ := by
        nlinarith [mul_le_mul_of_nonneg_left hE_le (hV_nn t₀ ht₀), Real.exp_pos (-a * (t - t₀))]
      linarith [(mul_lt_mul_of_pos_right hexp_lt hK₀).trans_eq
        (by field_simp [hK₀.ne'] : (ε / (2 * K₀)) * K₀ = ε / 2)]
    have h_p2 : (∫ s in t₀..t, l₂ s) * Real.exp (∫ s in t₀..t, l₁ s) < ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE_le (intervalIntegral.integral_nonneg (μ := volume)
        ht₀_le fun s hs ↦ hl₂_nn s (ht₀.trans hs.1))
      linarith [(mul_lt_mul_of_pos_right hl2_tail hE₁).trans_eq
        (by field_simp [hE₁.ne'] : (ε / (2 * E₁)) * E₁ = ε / 2)]
    have hVt := hbound2 ht₀ ht₀_le; rw [add_mul] at hVt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn t (ht₀.trans ht₀_le))]; linarith
  exact ⟨hbound2, hglobal, hint_V, htend_V⟩

/-- **Section 6 Part A (`\label{eq:gamma_bound}` & `\label{eq:V_dot_final_bound_identifier}`,
lines 994–1028)**:
For the observer target state $w(x, t) = \mathcal{B}(\hat{u}(\cdot, t), \breve{k}(\cdot, t))(x)$ and
weighted Lyapunov functional $V(t) = \int_0^1 e^{3x} w(x, t)^2\,dx$ under kernel-approximation
accuracy $|\breve{k}(x, t) - \hat{k}(x, t)| \le \varepsilon$, proves the boundary perturbation bound
$|w(1, t)| \le \varepsilon (1 + B) \|w(\cdot, t)\|$, the exact Lyapunov
derivative inequality, and the strengthened form
retaining $\frac{1}{2} w(0, t)^2$. -/
theorem passive_lyapunov_vdot_bound {B γ₀ ε : ℝ}
    {u uhat uhatt uhatx βhat βhat_t khat : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B) (_hγ₀ : 0 ≤ γ₀) (hε0 : 0 ≤ ε)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhat_cont : ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (huhatx_cont : ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_cont : ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hβhat_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B)
    (hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1))
    (hkhat_approx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| ≤ ε)
    (huhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici (0 : ℝ)) t)
    (huhat_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc (0 : ℝ) 1) x)
    (huhat_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2)
    (huhat_bc : ∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t)
    (hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ βhat x s) (βhat_t x t) (Ici (0 : ℝ)) t)
    (hβhatt_meas : ∀ t ≥ 0,
      AEStronglyMeasurable (fun x ↦ βhat_t x t) (volume.restrict (Icc (0 : ℝ) 1)))
    (hβhatt_bdd : ∀ T > 0, ∃ Bt : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |βhat_t x t| ≤ Bt) :
    let e : ℝ → ℝ → ℝ := fun x t ↦ u x t - uhat x t
    let kbreve : ℝ → ℝ → ℝ := fun x t ↦ exactKernelOp (fun y ↦ βhat y t) x
    let kbreve_t : ℝ → ℝ → ℝ := fun x t ↦
      kernelDerivOp (fun y ↦ βhat y t) (fun y ↦ βhat_t y t) x
    let w : ℝ → ℝ → ℝ := fun x t ↦
      backsteppingOp (fun y ↦ uhat y t) (fun y ↦ kbreve y t) x
    let V : ℝ → ℝ := fun t ↦ weightedL2Sq01 3 (fun x ↦ w x t)
    let l₁ : ℝ → ℝ := fun t ↦
      2 * (1 + B * Real.exp B) ^ 2 * γ₀ ^ 2 * Real.exp 6 *
        l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2 +
      Real.exp 3 * (1 + B) ^ 2 * l2Sq01 (fun x ↦ kbreve_t x t)
    let l₂ : ℝ → ℝ := fun t ↦ (Real.exp 3 * (B * Real.exp B) ^ 2 + 1) * (e 0 t) ^ 2
    (∀ t ≥ 0, |w 1 t| ≤ ε * (1 + B) * l2Norm01 (fun x ↦ w x t)) ∧
    ∃ V' : ℝ → ℝ, ∀ t ≥ 0,
      HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t ∧
      V' t ≤ -(1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2) * V t + l₁ t * V t + l₂ t ∧
      V' t + (1 / 2) * (w 0 t) ^ 2 ≤
        -(1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2) * V t + 2 * l₁ t * V t + l₂ t := by
  intro e kbreve kbreve_t w V l₁ l₂
  obtain ⟨_, hw0, hw1, hwx_deriv, hwt_deriv, hpde⟩ := passive_observer_target_system
    hB hu_cont huhat_cont huhatx_cont hβhat_cont hβhat_bdd hkhat_cont huhat_t huhat_x huhat_pde
    huhat_bc hβhat_t hβhatt_meas hβhatt_bdd
  have hw_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1) := fun t ht ↦
    continuousOn_backsteppingOp
      (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht))
      (continuousOn_exactKernelOp
        (intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)))
  have hw1_bdd : ∀ t ≥ 0, |w 1 t| ≤ ε * (1 + B) * l2Norm01 (fun x ↦ w x t) := fun t ht ↦ by
    have hβ_sl := intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)
    have Bw_sl := continuousOn_backsteppingOp (hw_cont t ht) hβ_sl
    have h1y_c : ContinuousOn (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) :=
      continuousOn_const.sub continuousOn_id
    have h1y_m : MapsTo (fun y : ℝ ↦ 1 - y) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdk_c := ((continuousOn_exactKernelOp hβ_sl).comp h1y_c h1y_m).sub
      ((hkhat_cont t ht).comp h1y_c h1y_m)
    rw [show w 1 t = -∫ y in (0 : ℝ)..1, (kbreve (1 - y) t - khat (1 - y) t) *
        backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) y from hw1 t ht, abs_neg]
    exact (abs_integral_mul_le_l2Norm01
      ((hdk_c.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((Bw_sl.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((hdk_c.mul Bw_sl).intervalIntegrable_of_Icc (μ := volume) zero_le_one)).trans
      ((mul_le_mul (l2Norm01_le_of_bdd hε0 (hdk_c.aestronglyMeasurable (μ := volume)
        measurableSet_Icc) fun y hy ↦ hkhat_approx (1 - y) (h1y_m hy) t ht)
        (l2Norm01_backsteppingOp_le_of_continuousOn hB (hw_cont t ht) hβ_sl
          fun z hz ↦ hβhat_bdd z hz t ht) (l2Norm01_nonneg _) hε0).trans_eq (by ring))
  have huhatt_cont := continuousOn_uhatt_of_pde hu_cont huhat_cont huhatx_cont hβhat_cont huhat_pde
  obtain ⟨hwt_m, hCw_wt_bdd⟩ := passive_wt_meas_and_bdd hB huhat_cont huhatt_cont hβhat_cont
    hβhat_bdd hβhatt_meas hβhatt_bdd
  let wt : ℝ → ℝ → ℝ := fun x t ↦
    uhatt x t - halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatt y t) x -
      halfLineConv (fun y ↦ kbreve_t y t) (fun y ↦ uhat y t) x
  let V' : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, Real.exp (3 * x) * (2 * w x t * wt x t)
  have hexp_c : ContinuousOn (fun x : ℝ ↦ Real.exp (3 * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t := fun t₀ ht₀ ↦ by
    let F : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (3 * x) * (w x s) ^ 2
    let Ft : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (3 * x) * (2 * w x s * wt x s)
    simpa [F, V, weightedL2Sq01_apply, Ft, V'] using hasDerivWithinAt_integral01_Ici_of_dominated
      (F := F) (Ft := Ft)
      (fun s hs ↦ (hexp_c.mul ((hw_cont s hs).pow 2)).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one)
      (fun x hx s hs ↦ by
        have hd := hwt_deriv x hx s hs
        exact (((hd.mul hd).congr (fun _ _ ↦ sq _) (sq _)).const_mul
          (Real.exp (3 * x))).congr_deriv (by dsimp [Ft]; ring))
      (fun T hT ↦ by
        obtain ⟨Cw, Cwt, _, _, hbd⟩ := hCw_wt_bdd T hT
        refine ⟨Real.exp 3 * (2 * Cw * Cwt), fun x hx s hs ↦ ?_⟩
        obtain ⟨hw_b, hwt_b⟩ := hbd x hx s hs
        have hexp_b : |Real.exp (3 * x)| ≤ Real.exp 3 := by
          rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [hx.2])
        dsimp [Ft]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul hexp_b (mul_le_mul (mul_le_mul_of_nonneg_left hw_b (by norm_num)) hwt_b
          (abs_nonneg _) (by positivity)) (by positivity) (Real.exp_pos 3).le) ht₀
  refine ⟨hw1_bdd, V', fun t ht ↦ ⟨hV_deriv t ht, ?_⟩⟩
  have he_sl : ContinuousOn (fun x ↦ e x t) (Icc (0 : ℝ) 1) :=
    (intervalIntegral.continuousOn_slice_left hu_cont (mem_Ici.mpr ht)).sub
      (intervalIntegral.continuousOn_slice_left huhat_cont (mem_Ici.mpr ht))
  have hβ_sl := intervalIntegral.continuousOn_slice_left hβhat_cont (mem_Ici.mpr ht)
  have hkb_sl := continuousOn_exactKernelOp hβ_sl
  let Be : ℝ → ℝ := fun x ↦ backsteppingOp (fun y ↦ e y t) (fun y ↦ kbreve y t) x
  let Bw : ℝ → ℝ := fun x ↦ backsteppingOp (fun z ↦ w z t) (fun z ↦ βhat z t) x
  let H : ℝ → ℝ := fun x ↦ halfLineConv (fun y ↦ kbreve_t y t) Bw x
  have hBe_c := continuousOn_backsteppingOp he_sl hkb_sl
  have hBw_c := continuousOn_backsteppingOp (hw_cont t ht) hβ_sl
  have hH_bdd : ∀ x ∈ Icc (0 : ℝ) 1,
      (H x) ^ 2 ≤ (1 + B) ^ 2 * l2Sq01 (fun y ↦ kbreve_t y t) * V t := fun x hx ↦ by
    have hkbt_m := aestronglyMeasurable_kernelDerivOp hβ_sl (hβhatt_meas t ht)
    obtain ⟨Ckbt, _, hCkbt⟩ :=
      kernelDerivOp_bdd_on hB hβhat_cont hβhat_bdd hβhatt_meas hβhatt_bdd (by linarith : 0 < t + 1)
    have hle := (abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hkbt_m
      (hBw_c.aestronglyMeasurable (μ := volume) measurableSet_Icc)
      (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hkbt_m
        fun y hy ↦ hCkbt y hy t ⟨ht, by linarith⟩)
      ((hBw_c.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one) hx).trans
      (mul_le_mul_of_nonneg_left
        (l2Norm01_backsteppingOp_le_of_continuousOn hB (hw_cont t ht) hβ_sl
          fun z hz ↦ hβhat_bdd z hz t ht) (l2Norm01_nonneg _))
    have hsq : (H x) ^ 2 ≤ (1 + B) ^ 2 * l2Sq01 (fun y ↦ kbreve_t y t) *
        l2Sq01 (fun z ↦ w z t) := by
      rw [← sq_abs (H x), ← l2Norm01_sq (fun y ↦ kbreve_t y t), ← l2Norm01_sq (fun z ↦ w z t)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by ring)
    exact hsq.trans (mul_le_mul_of_nonneg_left
      (l2Sq01_le_weightedL2Sq01_of_continuousOn (c := (3 : ℝ)) (by norm_num) (hw_cont t ht))
      (mul_nonneg (sq_nonneg _) (l2Sq01_nonneg _)))
  let wx_fn : ℝ → ℝ := fun x ↦
    uhatx x t - kbreve x t * uhat 0 t - halfLineConv (fun y ↦ kbreve y t) (fun y ↦ uhatx y t) x
  have hwx_fn_c : ContinuousOn wx_fn (Icc (0 : ℝ) 1) :=
    ((intervalIntegral.continuousOn_slice_left huhatx_cont (mem_Ici.mpr ht)).sub
      (hkb_sl.mul (continuousOn_const (c := uhat 0 t)))).sub
      (continuousOn_halfLineConv hkb_sl
        (intervalIntegral.continuousOn_slice_left huhatx_cont (mem_Ici.mpr ht)))
  let lhs_m : ℝ → ℝ := fun x ↦ Real.exp (3 * x) * (2 * w x t * wt x t)
  let rhs1 : ℝ → ℝ := fun x ↦ Real.exp (3 * x) * (2 * w x t * wx_fn x) +
    2 * Real.exp (3 * x) * (w x t) ^ 2 + 2 * γ₀ * (u 0 t) ^ 2 * (Real.exp (3 * x) * w x t * Be x)
  let Kterm : ℝ := Real.exp 3 * (1 + B) ^ 2 * l2Sq01 (fun y ↦ kbreve_t y t)
  let Cconst : ℝ := Real.exp 3 * (B * Real.exp B) ^ 2 * (e 0 t) ^ 2 + Kterm * V t
  have hlhs_int : IntervalIntegrable lhs_m volume 0 1 := by
    obtain ⟨Cw, Cwt, _, _, hbd⟩ := hCw_wt_bdd (t + 1) (by linarith)
    refine intervalIntegrable_of_aestronglyMeasurable_bdd
      ((hexp_c.aestronglyMeasurable (μ := volume) measurableSet_Icc).mul
        ((((continuousOn_const (c := (2 : ℝ))).mul (hw_cont t ht)).aestronglyMeasurable
          (μ := volume) measurableSet_Icc).mul (hwt_m t ht)))
      (C := Real.exp 3 * (2 * Cw * Cwt)) fun x hx ↦ ?_
    obtain ⟨hw_b, hwt_b⟩ := hbd x hx t ⟨ht, by linarith⟩
    have hexp_b : |Real.exp (3 * x)| ≤ Real.exp 3 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [hx.2])
    dsimp [lhs_m]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul hexp_b (mul_le_mul (mul_le_mul_of_nonneg_left hw_b (by norm_num)) hwt_b
      (abs_nonneg _) (by positivity)) (by positivity) (Real.exp_pos 3).le
  have hrhs1_c : ContinuousOn rhs1 (Icc (0 : ℝ) 1) :=
    ((hexp_c.mul (((continuousOn_const (c := (2 : ℝ))).mul (hw_cont t ht)).mul hwx_fn_c)).add
      (((continuousOn_const (c := (2 : ℝ))).mul hexp_c).mul ((hw_cont t ht).pow 2))).add
      ((continuousOn_const (c := 2 * γ₀ * (u 0 t) ^ 2)).mul
        ((hexp_c.mul (hw_cont t ht)).mul hBe_c))
  have hint_le : V' t ≤ (∫ x in (0 : ℝ)..1, rhs1 x) + Cconst := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, lhs_m x ≤ rhs1 x + Cconst := fun x hx ↦ by
      have hexp_pos : 0 ≤ Real.exp (3 * x) := (Real.exp_pos _).le
      have hexp_le : Real.exp (3 * x) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith [hx.2])
      have hk_sq : (kbreve x t * e 0 t) ^ 2 ≤ (B * Real.exp B) ^ 2 * (e 0 t) ^ 2 := by
        rw [mul_pow]; refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
        rw [abs_of_nonneg (by positivity : 0 ≤ B * Real.exp B)]
        exact abs_exactKernelOp_le_exp hB (fun z hz ↦ hβhat_bdd z hz t ht) hx
      have hH := hH_bdd x hx; have hpde_x := hpde x hx t ht
      change wt x t = wx_fn x - kbreve x t * e 0 t + γ₀ * (u 0 t) ^ 2 * Be x - H x at hpde_x
      dsimp [lhs_m, rhs1, Cconst, Kterm]; rw [hpde_x]
      nlinarith [mul_le_mul_of_nonneg_left hk_sq hexp_pos, mul_le_mul_of_nonneg_left hH hexp_pos,
        mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ (B * Real.exp B) ^ 2 * (e 0 t) ^ 2),
        mul_le_mul_of_nonneg_right hexp_le
          (mul_nonneg (by positivity) (weightedL2Sq01_nonneg 3 (fun y ↦ w y t))),
        mul_nonneg hexp_pos (sq_nonneg (w x t + kbreve x t * e 0 t)),
        mul_nonneg hexp_pos (sq_nonneg (w x t + H x))]
    have h := intervalIntegral.integral_mono_on zero_le_one hlhs_int
      ((hrhs1_c.add (continuousOn_const (c := Cconst))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one) hpt
    have hadd : ∫ x in (0 : ℝ)..1, (rhs1 x + Cconst) = (∫ x in (0 : ℝ)..1, rhs1 x) + Cconst := by
      rw [intervalIntegral.integral_add
          (hrhs1_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
    exact h.trans_eq hadd
  let I₂ : ℝ := ∫ x in (0 : ℝ)..1, (Real.exp (3 * x) * w x t) * Be x
  have hrhs1_eval : ∫ x in (0 : ℝ)..1, rhs1 x =
      Real.exp 3 * (w 1 t) ^ 2 - (w 0 t) ^ 2 - V t + 2 * γ₀ * (u 0 t) ^ 2 * I₂ := by
    have hiA : IntervalIntegrable (fun x ↦ Real.exp (3 * x) * (2 * w x t * wx_fn x)) volume 0 1 :=
      (hexp_c.mul (((continuousOn_const (c := (2 : ℝ))).mul (hw_cont t ht)).mul
        hwx_fn_c)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hiB : IntervalIntegrable (fun x ↦ 2 * Real.exp (3 * x) * (w x t) ^ 2) volume 0 1 :=
      (((continuousOn_const (c := (2 : ℝ))).mul hexp_c).mul
        ((hw_cont t ht).pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hiC : IntervalIntegrable
        (fun x ↦ 2 * γ₀ * (u 0 t) ^ 2 * (Real.exp (3 * x) * w x t * Be x)) volume 0 1 :=
      ((continuousOn_const (c := 2 * γ₀ * (u 0 t) ^ 2)).mul
        ((hexp_c.mul (hw_cont t ht)).mul hBe_c)).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hibp : ∫ x in (0 : ℝ)..1, Real.exp (3 * x) * (2 * w x t * wx_fn x) =
        Real.exp 3 * (w 1 t) ^ 2 - (w 0 t) ^ 2 - 3 * V t := by
      have hd : ∀ x ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun y ↦ Real.exp (3 * y) * (w y t) ^ 2)
            (3 * Real.exp (3 * x) * (w x t) ^ 2 + Real.exp (3 * x) * (2 * w x t * wx_fn x))
            (Icc (0 : ℝ) 1) x := fun x hx ↦ by
        have hde : HasDerivWithinAt (fun y : ℝ ↦ Real.exp (3 * y)) (3 * Real.exp (3 * x))
            (Icc (0 : ℝ) 1) x :=
          ((((Real.hasDerivAt_exp (3 * x)).comp x ((hasDerivAt_id x).const_mul 3)).congr_deriv
            (by simp [mul_comm])).hasDerivWithinAt)
        have hdw2 : HasDerivWithinAt (fun y ↦ (w y t) ^ 2) (2 * w x t * wx_fn x)
            (Icc (0 : ℝ) 1) x :=
          (((hwx_deriv x hx t ht).pow 2).congr (fun _ _ ↦ rfl) rfl).congr_deriv
            (by dsimp [wx_fn]; ring)
        exact (hde.mul hdw2).congr_deriv (by ring)
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc01 hd
        ((((continuousOn_const (c := (3 : ℝ))).mul hexp_c).mul ((hw_cont t ht).pow 2)).add
          (hexp_c.mul (((continuousOn_const (c := (2 : ℝ))).mul (hw_cont t ht)).mul hwx_fn_c)))
      have hi3 : IntervalIntegrable (fun x ↦ 3 * Real.exp (3 * x) * (w x t) ^ 2) volume 0 1 :=
        (((continuousOn_const (c := (3 : ℝ))).mul hexp_c).mul
          ((hw_cont t ht).pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hV3 : ∫ x in (0 : ℝ)..1, 3 * Real.exp (3 * x) * (w x t) ^ 2 = 3 * V t := by
        rw [show (fun x ↦ 3 * Real.exp (3 * x) * (w x t) ^ 2) =
            fun x ↦ 3 * (Real.exp (3 * x) * (w x t) ^ 2) from funext fun _ ↦ by ring,
          intervalIntegral.integral_const_mul]
        exact congrArg (3 * ·) (weightedL2Sq01_apply 3 _).symm
      have hsplit := (intervalIntegral.integral_add hi3 hiA).symm
      rw [hV3] at hsplit; simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hftc; linarith
    have hV2 : ∫ x in (0 : ℝ)..1, 2 * Real.exp (3 * x) * (w x t) ^ 2 = 2 * V t := by
      rw [show (fun x ↦ 2 * Real.exp (3 * x) * (w x t) ^ 2) =
          fun x ↦ 2 * (Real.exp (3 * x) * (w x t) ^ 2) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul]
      exact congrArg (2 * ·) (weightedL2Sq01_apply 3 _).symm
    have hsplit_rhs : ∫ x in (0 : ℝ)..1, rhs1 x =
        ((∫ x in (0 : ℝ)..1, Real.exp (3 * x) * (2 * w x t * wx_fn x)) +
          ∫ x in (0 : ℝ)..1, 2 * Real.exp (3 * x) * (w x t) ^ 2) +
          ∫ x in (0 : ℝ)..1, 2 * γ₀ * (u 0 t) ^ 2 * (Real.exp (3 * x) * w x t * Be x) :=
      (intervalIntegral.integral_add (hiA.add hiB) hiC).trans
        (congrArg (· + _) (intervalIntegral.integral_add hiA hiB))
    rw [hsplit_rhs, hibp, hV2, show (fun x ↦ 2 * γ₀ * (u 0 t) ^ 2 *
        (Real.exp (3 * x) * w x t * Be x)) =
        fun x ↦ (2 * γ₀ * (u 0 t) ^ 2) * (Real.exp (3 * x) * w x t * Be x) from funext fun _ ↦ rfl,
      intervalIntegral.integral_const_mul]; ring
  have hI₂_sq : I₂ ^ 2 ≤ (1 + B * Real.exp B) ^ 2 * Real.exp 6 * l2Sq01 (fun x ↦ e x t) * V t := by
    have hcs := sq_integral_mul_le_l2Sq01
      (((hexp_c.mul (hw_cont t ht)).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((hBe_c.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((hexp_c.mul (hw_cont t ht)).mul hBe_c).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    have h1 : l2Sq01 (fun x ↦ Real.exp (3 * x) * w x t) ≤ Real.exp 6 * V t := by
      rw [l2Sq01_apply, show V t = ∫ x in (0 : ℝ)..1, Real.exp (3 * x) * (w x t) ^ 2 from
          weightedL2Sq01_apply 3 _, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hexp_c.mul (hw_cont t ht)).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (((hexp_c.mul ((hw_cont t ht).pow 2)).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one).const_mul _)
        fun x hx ↦ ?_
      have hexp_le6 : Real.exp (3 * x) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith [hx.2])
      calc (Real.exp (3 * x) * w x t) ^ 2 = Real.exp (3 * x) * (Real.exp (3 * x) * (w x t) ^ 2) :=
            by ring
        _ ≤ Real.exp 6 * (Real.exp (3 * x) * (w x t) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le6 (by positivity)
    have h2 : l2Sq01 Be ≤ (1 + B * Real.exp B) ^ 2 * l2Sq01 (fun x ↦ e x t) := by
      have hnorm := l2Norm01_backsteppingOp_le_of_continuousOn
        (by positivity : 0 ≤ B * Real.exp B) he_sl hkb_sl
        fun y hy ↦ abs_exactKernelOp_le_exp hB (fun z hz ↦ hβhat_bdd z hz t ht) hy
      rw [← l2Norm01_sq Be, ← l2Norm01_sq (fun x ↦ e x t)]
      exact (pow_le_pow_left₀ (l2Norm01_nonneg _) hnorm 2).trans_eq (by ring)
    exact hcs.trans ((mul_le_mul h1 h2 (l2Sq01_nonneg _)
      (mul_nonneg (Real.exp_pos 6).le (weightedL2Sq01_nonneg 3 _))).trans_eq (by ring))
  have hw1_sq : Real.exp 3 * (w 1 t) ^ 2 ≤ Real.exp 3 * ε ^ 2 * (1 + B) ^ 2 * V t := by
    have hw_V :=
      l2Sq01_le_weightedL2Sq01_of_continuousOn (c := (3 : ℝ)) (by norm_num) (hw_cont t ht)
    have hsq : (w 1 t) ^ 2 ≤ ε ^ 2 * (1 + B) ^ 2 * V t := by
      rw [← sq_abs (w 1 t)]
      calc |w 1 t| ^ 2 ≤ (ε * (1 + B) * l2Norm01 (fun x ↦ w x t)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hw1_bdd t ht) 2
        _ = ε ^ 2 * (1 + B) ^ 2 * l2Sq01 (fun x ↦ w x t) := by rw [← l2Norm01_sq]; ring
        _ ≤ ε ^ 2 * (1 + B) ^ 2 * V t := mul_le_mul_of_nonneg_left hw_V (by positivity)
    exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos 3).le).trans_eq (by ring)
  have hu0_eq : u 0 t = w 0 t + e 0 t := by
    have h := hw0 t ht; dsimp only [w] at h ⊢; dsimp only [e]; linarith
  set A : ℝ := 2 * (1 + B * Real.exp B) ^ 2 * γ₀ ^ 2 * Real.exp 6 *
    l2Sq01 (fun x ↦ e x t) * (u 0 t) ^ 2
  have hI2_le : 2 * γ₀ ^ 2 * (u 0 t) ^ 2 * I₂ ^ 2 ≤ A * V t :=
    (mul_le_mul_of_nonneg_left hI₂_sq (by positivity)).trans_eq (by dsimp [A]; ring)
  have hyoung1 : 2 * γ₀ * (u 0 t) ^ 2 * I₂ ≤ (1 / 2) * (u 0 t) ^ 2 + A * V t := by
    nlinarith [mul_nonneg (sq_nonneg (u 0 t)) (sq_nonneg (1 / 2 - γ₀ * I₂))]
  have hyoung2 : 2 * γ₀ * (u 0 t) ^ 2 * I₂ ≤ (1 / 4) * (u 0 t) ^ 2 + 2 * A * V t := by
    nlinarith [mul_nonneg (sq_nonneg (u 0 t)) (sq_nonneg (1 / 4 - γ₀ * I₂))]
  have hsq1 : -(w 0 t) ^ 2 + (1 / 2) * (u 0 t) ^ 2 ≤ (e 0 t) ^ 2 := by
    rw [hu0_eq]; nlinarith [sq_nonneg (w 0 t - e 0 t)]
  have hsq2 : -(w 0 t) ^ 2 + (1 / 4) * (u 0 t) ^ 2 + (1 / 2) * (w 0 t) ^ 2 ≤ (e 0 t) ^ 2 := by
    rw [hu0_eq]; nlinarith [sq_nonneg (w 0 t - e 0 t), sq_nonneg (e 0 t)]
  have hKV_nn : 0 ≤ Kterm * V t :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (sq_nonneg _)) (l2Sq01_nonneg _))
      (weightedL2Sq01_nonneg 3 _)
  have hl1_eq : l₁ t * V t = A * V t + Kterm * V t := by dsimp [l₁, A, Kterm]; ring
  have hl2_eq : l₂ t = Real.exp 3 * (B * Real.exp B) ^ 2 * (e 0 t) ^ 2 + (e 0 t) ^ 2 := by
    dsimp [l₂]; ring
  have hexpV : -(1 - Real.exp 3 * ε ^ 2 * (1 + B) ^ 2) * V t =
      Real.exp 3 * ε ^ 2 * (1 + B) ^ 2 * V t - V t := by ring
  have hCc : Cconst = Real.exp 3 * (B * Real.exp B) ^ 2 * (e 0 t) ^ 2 + Kterm * V t := rfl
  exact ⟨by linarith, by linarith⟩

end ObserverLyapunovAnalysis

end Papers.arxiv_2401_07862
