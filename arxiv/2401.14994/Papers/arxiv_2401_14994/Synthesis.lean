module

public import Papers.arxiv_2401_14994.FullSolution

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lady in the Lake: End-to-End Trajectory Synthesis and Intended-Domain Benchmark

Formalization of end-to-end trajectories reaching the antipodal point $E = (\mu, \pi)$ from the
lake center, Focal Line (FL) tributaries, and Universal Line (UL) regions, integration with the
classical barrier escape trajectory from $E$ to $(1, \theta_T(\mu))$ (`arXiv:2401.14994`), and an
intended-domain benchmark at $\mu = 3 / 10$.

## Main declarations

- `Papers.arxiv_2401_14994.center_reach_antipodalPoint`: minimum-time Focal Line ascent from the
  lake
  center $(0, \pi)$ to $E = (\mu, \pi)$ in time $\pi / 2$.
- `Papers.arxiv_2401_14994.flTrib_reach_antipodalPoint`: constructive FL tributary + Focal Line
  trajectory
  from any point in `flRegion μ \ focalLine μ` to $E = (\mu, \pi)$ in exact time `minTimeValue`.
- `Papers.arxiv_2401_14994.ulRegion_reach_antipodalPoint`: constructive three-phase UL tributary +
  UL + FL
  trajectory reaching $E = (\mu, \pi)$ in exact time $\pi / 2 + r_0 / \mu$.
- `Papers.arxiv_2401_14994.classicalBarrierTraj_from_antipodalPoint`: classical escape trajectory
  from $E$
  along the barrier $B(r)$ to $(1, \theta_T(\mu))$ for $\mu_{\mathrm{crit}} < \mu < 1$.
- `Papers.arxiv_2401_14994.complete_game_benchmark_three_tenths`: joint intended-domain benchmark
  at the
  paper's figure speed $\mu = 3 / 10$.
- `Papers.arxiv_2401_14994.flRegion_not_gt_mu_div_r_counterexample`: counterexample to the prose
  typo
  $\theta > \mu / r$ in the proof of `\label{lem:FL_UL_boundary}`.

## Source correspondence

- Section `\label{sec:Introduction}` (Question 1 from Ba{\c s}ar–Olsder for $r_0 = 0$) and
  Section `\label{sec:Full_Solution}`: `Papers.arxiv_2401_14994.center_reach_antipodalPoint`,
  `Papers.arxiv_2401_14994.flTrib_reach_antipodalPoint`,
  `Papers.arxiv_2401_14994.ulRegion_reach_antipodalPoint`,
  `Papers.arxiv_2401_14994.classicalBarrierTraj_from_antipodalPoint`,
  `Papers.arxiv_2401_14994.complete_game_benchmark_three_tenths`.
- Lemma `\label{lem:FL_UL_boundary}` prose typo ($\theta > \mu / r$ vs $\theta > r / \mu$):
  `Papers.arxiv_2401_14994.flRegion_not_gt_mu_div_r_counterexample`.

## Formalization Notes

- In the proof of `\label{lem:FL_UL_boundary}`, the condition for the FL region strictly above
  $\mathcal{P}$ is printed in prose as $\theta > \mu / r$ instead of $\theta > r / \mu$. At
  $\mu = 3 / 10$, $(1 / 10, 2)$ lies in `flRegion μ` ($1 / 3 < 2 \le \pi$), yet
  $2 \le 3 = \mu / (1 / 10)$; see
  `Papers.arxiv_2401_14994.flRegion_not_gt_mu_div_r_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

/-! ### 1. End-to-End Trajectory Synthesis to the Antipodal Point -/

/-- From the center of the lake $(0, \pi)$ ($\mu > 0$), `minTimeValue μ 0 π = π / 2` and the
$s = 0$ Focal Line trajectory `(fun t ↦ flTrajR μ 0 t, fun _ ↦ π)` reaches $E = (\mu, \pi)$ at
$t = \pi / 2$, solving the relative polar dynamics on $[\varepsilon, \pi / 2]$ for every
$\varepsilon \in (0, \pi / 2)$ with $(r(0), \pi) = (0, \pi)$. -/
theorem center_reach_antipodalPoint {μ : ℝ} (hμ : 0 < μ) :
    let r : ℝ → ℝ := fun t ↦ flTrajR μ 0 t
    minTimeValue μ 0 Real.pi = Real.pi / 2 ∧
      flTerminalCost μ 0 = Real.pi / 2 ∧
      (r 0, Real.pi) = (0, Real.pi) ∧
      (∀ ε ∈ Set.Ioo 0 (Real.pi / 2),
        IsRelativeTrajectoryOn μ ε (Real.pi / 2) r (fun _ ↦ Real.pi)
          (fun t ↦ flHeading μ (r t)) (fun _ ↦ 1)) ∧
      (r (Real.pi / 2), Real.pi) = antipodalPoint μ := by
  intro r
  have hval : minTimeValue μ 0 Real.pi = Real.pi / 2 := by
    rw [(minTime_on_focalLine hμ le_rfl hμ.le).2.2.2, flTerminalCost_zero_right]
  have hr0 : r 0 = 0 := by
    dsimp only [r]; rw [flTrajR_def, zero_add, zero_div, Real.arcsin_zero, Real.sin_zero, mul_zero]
  have hrT : r (Real.pi / 2) = μ := by
    dsimp only [r]
    rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero, Real.sin_pi_div_two, mul_one]
  have htraj : ∀ ε ∈ Set.Ioo 0 (Real.pi / 2),
      IsRelativeTrajectoryOn μ ε (Real.pi / 2) r (fun _ ↦ Real.pi)
        (fun t ↦ flHeading μ (r t)) (fun _ ↦ 1) := by
    intro ε hε
    rw [isRelativeTrajectoryOn_iff_Icc hε.2.le]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_pos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos
        (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))
      dsimp only [r]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      exact mul_pos hμ hsin_pos
    · have hfn : r = fun x ↦ μ * Real.sin x := by
        ext x; dsimp only [r]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      have ht_lo : -(Real.pi / 2) ≤ t := by linarith [hε.1, ht.1, Real.pi_pos]
      have harg : Real.arcsin (r t / μ) = t := by
        dsimp only [r]
        rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero, mul_div_cancel_left₀ _ hμ.ne']
        exact Real.arcsin_sin ht_lo ht.2
      rw [rDot_def, flHeading_def, harg, hfn]
      simpa using (Real.hasDerivAt_sin t).const_mul μ
    · have ht_pos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos
        (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))
      dsimp only [r]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      rw [fl_thetaDot_eq_zero hμ (mul_pos hμ hsin_pos) (mul_le_of_le_one_right hμ.le
        (Real.sin_le_one t))]
      exact hasDerivAt_const t Real.pi
  exact ⟨hval, flTerminalCost_zero_right μ, Prod.ext hr0 rfl, htraj,
    by rw [hrT, antipodalPoint_def]⟩

/-- Constructive end-to-end FL trajectory synthesis: starting from any
$(r_0, \theta_0) \in \mathrm{flRegion}\,\mu \setminus \mathcal{F}$ ($\mu > 0$), the concatenated
FL tributary on $[0, \tau^*]$ followed by the Focal Line trajectory on $[\tau^*, t_f^*]$ solves
the relative polar dynamics under `(minTimeHeading μ (r t) (θ t), 1)`, meets $\mathcal{F}$ at
$(s^*, \pi)$ at $t = \tau^*$, and reaches $E = (\mu, \pi)$ at exact total time
$t_f^* = \mathrm{minTimeValue}\,\mu\,r_0\,\theta_0$. -/
theorem flTrib_reach_antipodalPoint {μ r₀ θ₀ : ℝ} (hμ : 0 < μ)
    (hp : (r₀, θ₀) ∈ flRegion μ \ focalLine μ) :
    let s := flEntryPoint μ r₀ θ₀
    let τ := flTransitTime μ r₀ θ₀
    let T := minTimeValue μ r₀ θ₀
    let r₁ : ℝ → ℝ := fun t ↦ flFlowR μ s (τ - t)
    let θ₁ : ℝ → ℝ := fun t ↦ flFlowTheta μ s (τ - t)
    let r₂ : ℝ → ℝ := fun t ↦ flTrajR μ s (t - τ)
    0 < τ ∧ τ < T ∧ T = τ + flTerminalCost μ s ∧
      IsRelativeTrajectoryOn μ 0 τ r₁ θ₁ (fun t ↦ minTimeHeading μ (r₁ t) (θ₁ t)) (fun _ ↦ 1) ∧
      (r₁ 0, θ₁ 0) = (r₀, θ₀) ∧ (r₁ τ, θ₁ τ) = (s, Real.pi) ∧
      IsRelativeTrajectoryOn μ τ T r₂ (fun _ ↦ Real.pi)
        (fun t ↦ minTimeHeading μ (r₂ t) Real.pi) (fun _ ↦ 1) ∧
      (r₂ τ, Real.pi) = (s, Real.pi) ∧ (r₂ T, Real.pi) = antipodalPoint μ := by
  intro s τ T r₁ θ₁ r₂
  have hnot_fl : ¬ (r₀ ≤ μ ∧ θ₀ = Real.pi) := fun h ↦ hp.2 ⟨hp.1.1, h.1, h.2⟩
  have hflt : r₀ ≤ μ → θ₀ < Real.pi :=
    fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hnot_fl ⟨hrμ, hθ⟩
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt
  dsimp only at hs₀ hsμ hτ₀ hr_eq hθ_eq
  change 0 < s at hs₀; change s < μ at hsμ; change 0 < τ at hτ₀
  change flFlowR μ s τ = r₀ at hr_eq; change flFlowTheta μ s τ = θ₀ at hθ_eq
  have hT_eq : T = τ + flTerminalCost μ s := by
    dsimp only [T]
    rw [minTimeValue_def, ite_eq_right hnot_fl, ite_eq_right (not_le.mpr hp.1.2.2.1),
      flTotalValue_def]
    ring
  have hΦ_pos : 0 < flTerminalCost μ s := flTerminalCost_pos hμ hs₀.le hsμ
  have hτ_lt : τ < T := by linarith
  have h1_base : IsRelativeTrajectoryOn μ 0 τ r₁ θ₁
      (fun t ↦ flFlowHeading μ s (τ - t)) (fun _ ↦ 1) :=
    (flFlow_forward_isRelativeTrajectoryOn hμ hs₀ hsμ τ).1
  have h1 : IsRelativeTrajectoryOn μ 0 τ r₁ θ₁
      (fun t ↦ minTimeHeading μ (r₁ t) (θ₁ t)) (fun _ ↦ 1) := by
    rw [isRelativeTrajectoryOn_iff_Icc hτ₀.le] at h1_base ⊢
    refine ⟨h1_base.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases htτ : t = τ
      · subst htτ
        have hhd := h1_base.2.1 τ ⟨hτ₀.le, le_rfl⟩
        have hflow : r₁ τ = s ∧ θ₁ τ = Real.pi := by
          dsimp only [r₁, θ₁]
          rw [sub_self, flFlowR_zero hs₀.le, flFlowTheta_zero]
          exact ⟨rfl, rfl⟩
        have hmin_h : minTimeHeading μ (r₁ τ) (θ₁ τ) = flHeading μ s := by
          rw [hflow.1, hflow.2, minTimeHeading_def, ite_eq_left ⟨hsμ.le, rfl⟩]
        have hcos_eq : Real.cos (flFlowHeading μ s (τ - τ)) = Real.cos (flHeading μ s) := by
          rw [sub_self, (cos_flFlowHeading hμ hs₀ hsμ 0).1, flFlowR_zero hs₀.le, mul_zero,
            sub_zero, cos_flHeading]
          have hsub : 0 ≤ μ ^ 2 - s ^ 2 := by nlinarith
          have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'
          rw [show 1 - s ^ 2 / μ ^ 2 = (μ ^ 2 - s ^ 2) / μ ^ 2 by field_simp,
            Real.sqrt_div hsub, Real.sqrt_sq hμ.le]
          field_simp
        rw [hmin_h, rDot_def, ← hcos_eq, ← rDot_def]
        exact hhd
      · have hτt_pos : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htτ)
        obtain ⟨he1, he2⟩ := flEntryPoint_flFlow hμ hs₀ hsμ hτt_pos
        change flEntryPoint μ (r₁ t) (θ₁ t) = s at he1
        change flTransitTime μ (r₁ t) (θ₁ t) = τ - t at he2
        have hnot_on : ¬ (r₁ t ≤ μ ∧ θ₁ t = Real.pi) := by
          rintro ⟨hrμ, hθπ⟩
          rw [hθπ, flTransitTime_on_focalLine hrμ] at he2
          linarith
        have hnot_ul : ¬ (θ₁ t ≤ r₁ t / μ) :=
          not_le.mpr (flFlow_above_partition hμ hs₀ hsμ hτt_pos)
        have hmin_h : minTimeHeading μ (r₁ t) (θ₁ t) = flFlowHeading μ s (τ - t) := by
          rw [minTimeHeading_def, ite_eq_right hnot_on, ite_eq_right hnot_ul, he1, he2]
        rw [hmin_h]; exact h1_base.2.1 t ht
    · by_cases htτ : t = τ
      · subst htτ
        have hhd := h1_base.2.2 τ ⟨hτ₀.le, le_rfl⟩
        have hflow : r₁ τ = s ∧ θ₁ τ = Real.pi := by
          dsimp only [r₁, θ₁]
          rw [sub_self, flFlowR_zero hs₀.le, flFlowTheta_zero]
          exact ⟨rfl, rfl⟩
        have hmin_h : minTimeHeading μ (r₁ τ) (θ₁ τ) = flHeading μ s := by
          rw [hflow.1, hflow.2, minTimeHeading_def, ite_eq_left ⟨hsμ.le, rfl⟩]
        have hsin_eq : Real.sin (flFlowHeading μ s (τ - τ)) = Real.sin (flHeading μ s) := by
          rw [sub_self, sin_flFlowHeading hμ hs₀ hsμ 0, flFlowR_zero hs₀.le, flTribSinPsi_def,
            sin_flHeading hμ hs₀.le hsμ.le]
          field_simp [hs₀.ne']
        rw [hmin_h, hflow.1, thetaDot_def, ← hsin_eq, ← thetaDot_def]
        rwa [hflow.1] at hhd
      · have hτt_pos : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htτ)
        obtain ⟨he1, he2⟩ := flEntryPoint_flFlow hμ hs₀ hsμ hτt_pos
        change flEntryPoint μ (r₁ t) (θ₁ t) = s at he1
        change flTransitTime μ (r₁ t) (θ₁ t) = τ - t at he2
        have hnot_on : ¬ (r₁ t ≤ μ ∧ θ₁ t = Real.pi) := by
          rintro ⟨hrμ, hθπ⟩
          rw [hθπ, flTransitTime_on_focalLine hrμ] at he2
          linarith
        have hnot_ul : ¬ (θ₁ t ≤ r₁ t / μ) :=
          not_le.mpr (flFlow_above_partition hμ hs₀ hsμ hτt_pos)
        have hmin_h : minTimeHeading μ (r₁ t) (θ₁ t) = flFlowHeading μ s (τ - t) := by
          rw [minTimeHeading_def, ite_eq_right hnot_on, ite_eq_right hnot_ul, he1, he2]
        rw [hmin_h]; exact h1_base.2.2 t ht
  obtain ⟨h2_base, h2_mem, h2_start, h2_end⟩ := flTraj_isRelativeTrajectoryOn hμ hs₀ hsμ
  have h2 : IsRelativeTrajectoryOn μ τ T r₂ (fun _ ↦ Real.pi)
      (fun t ↦ minTimeHeading μ (r₂ t) Real.pi) (fun _ ↦ 1) := by
    rw [isRelativeTrajectoryOn_iff_Icc hτ_lt.le]
    rw [isRelativeTrajectoryOn_iff_Icc hΦ_pos.le] at h2_base
    have hshift : ∀ t ∈ Set.Icc τ T, t - τ ∈ Set.Icc 0 (flTerminalCost μ s) := fun t ht ↦
      ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, hT_eq]⟩
    have hfl_r : ∀ t ∈ Set.Icc τ T, r₂ t ≤ μ := fun t ht ↦
      (h2_mem (t - τ) (hshift t ht)).2.1
    refine ⟨fun t ht ↦ h2_base.1 (t - τ) (hshift t ht), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hmin_h : minTimeHeading μ (r₂ t) Real.pi = flHeading μ (r₂ t) := by
        rw [minTimeHeading_def, ite_eq_left ⟨hfl_r t ht, rfl⟩]
      rw [hmin_h]
      have hd := (h2_base.2.1 (t - τ) (hshift t ht)).comp t ((hasDerivAt_id' t).sub_const τ)
      simpa only [Function.comp_def, mul_one] using hd
    · have hmin_h : minTimeHeading μ (r₂ t) Real.pi = flHeading μ (r₂ t) := by
        rw [minTimeHeading_def, ite_eq_left ⟨hfl_r t ht, rfl⟩]
      rw [hmin_h]
      have hd := (h2_base.2.2 (t - τ) (hshift t ht)).comp t ((hasDerivAt_id' t).sub_const τ)
      simpa only [Function.comp_def, mul_one] using hd
  refine ⟨hτ₀, hτ_lt, hT_eq, h1, ?_, ?_, h2, ?_, ?_⟩
  · exact Prod.ext (by simpa [r₁] using hr_eq) (by simpa [θ₁] using hθ_eq)
  · dsimp only [r₁, θ₁]
    rw [sub_self, flFlowR_zero hs₀.le, flFlowTheta_zero]
  · simpa [r₂] using h2_start
  · dsimp only [r₂]
    rw [show T - τ = flTerminalCost μ s by linarith [hT_eq]]
    exact h2_end

/-- Constructive end-to-end UL trajectory synthesis: from $(r_0, \theta_0) \in
\mathrm{ulRegion}\,\mu$ ($\mu > 0$, $0 < \theta_0$, $\mu \theta_0 < r_0$), the UL tributary on
$[0, \theta_0]$ reaches $(r_0 - \mu \theta_0, 0) \in \mathcal{U}$, the UL segment on
$[\theta_0, r_0 / \mu]$ reaches the origin at $t = r_0 / \mu$, and the $s = 0$ FL segment on
$[r_0 / \mu, \pi / 2 + r_0 / \mu]$ reaches $E = (\mu, \pi)$ at exact time
$\pi / 2 + r_0 / \mu = \mathrm{minTimeValue}\,\mu\,r_0\,\theta_0$. -/
theorem ulRegion_reach_antipodalPoint {μ r₀ θ₀ : ℝ} (hμ : 0 < μ)
    (hp : (r₀, θ₀) ∈ ulRegion μ) (hθ₀ : 0 < θ₀) (hrem : 0 < r₀ - μ * θ₀) :
    let r₁ := r₀ - μ * θ₀
    let t₁ := θ₀
    let t₂ := r₀ / μ
    let T := minTimeValue μ r₀ θ₀
    let rad₁ : ℝ → ℝ := fun t ↦ ulFlowR μ r₁ (t₁ - t)
    let ang₁ : ℝ → ℝ := fun t ↦ ulFlowTheta (t₁ - t)
    let rad₂ : ℝ → ℝ := fun t ↦ ulTrajR μ r₁ (t - t₁)
    let rad₃ : ℝ → ℝ := fun t ↦ flTrajR μ 0 (t - t₂)
    T = Real.pi / 2 + r₀ / μ ∧ t₁ < t₂ ∧ t₂ < T ∧
      IsRelativeTrajectoryOn μ 0 t₁ rad₁ ang₁ (fun _ ↦ ulHeading) (fun _ ↦ 1) ∧
      (rad₁ 0, ang₁ 0) = (r₀, θ₀) ∧ (rad₁ t₁, ang₁ t₁) = (r₁, 0) ∧
      (r₁, (0 : ℝ)) ∈ universalTerminalManifold ∧
      (∀ ε ∈ Set.Ioo 0 (r₁ / μ),
        IsRelativeTrajectoryOn μ t₁ (t₂ - ε) rad₂ (fun _ ↦ 0) (fun _ ↦ ulHeading) (fun _ ↦ 0)) ∧
      rad₂ t₂ = 0 ∧
      (∀ ε ∈ Set.Ioo 0 (Real.pi / 2),
        IsRelativeTrajectoryOn μ (t₂ + ε) T rad₃ (fun _ ↦ Real.pi)
          (fun t ↦ flHeading μ (rad₃ t)) (fun _ ↦ 1)) ∧
      rad₃ t₂ = 0 ∧ (rad₃ T, Real.pi) = antipodalPoint μ := by
  intro r₁ t₁ t₂ T rad₁ ang₁ rad₂ rad₃
  have hT_eq : T = Real.pi / 2 + r₀ / μ := (minTime_on_ulRegion hμ hp).2.2.2
  have ht₁₂ : t₁ < t₂ := by
    dsimp only [t₁, t₂]; rw [lt_div_iff₀ hμ]; linarith
  have ht₂T : t₂ < T := by rw [hT_eq]; linarith [Real.pi_pos]
  have h1 := ulFlow_forward_isRelativeTrajectoryOn hμ hrem hθ₀.le
  have hr₁_le : r₁ ≤ 1 := by
    have := hp.2.1
    dsimp only [r₁]; nlinarith [mul_nonneg hμ.le hθ₀.le]
  have h2_mem : (r₁, (0 : ℝ)) ∈ universalTerminalManifold := ⟨hrem, hr₁_le, rfl⟩
  have hphase2 : ∀ ε ∈ Set.Ioo 0 (r₁ / μ),
      IsRelativeTrajectoryOn μ t₁ (t₂ - ε) rad₂ (fun _ ↦ 0) (fun _ ↦ ulHeading) (fun _ ↦ 0) := by
    intro ε hε
    have hr₁_sub : r₁ / μ = t₂ - t₁ := by dsimp only [r₁, t₁, t₂]; field_simp
    have hle : t₁ ≤ t₂ - ε := by linarith [hε.2, hr₁_sub]
    have hbase := ulTraj_isRelativeTrajectoryOn hμ (sub_nonneg.mpr hle)
      (by rw [hr₁_sub]; linarith [hε.1])
    rw [isRelativeTrajectoryOn_iff_Icc hle]
    rw [isRelativeTrajectoryOn_iff_Icc (sub_nonneg.mpr hle)] at hbase
    refine ⟨fun t ht ↦ hbase.1 (t - t₁) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hd := (hbase.2.1 (t - t₁) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).comp t
        ((hasDerivAt_id' t).sub_const t₁)
      simpa only [Function.comp_def, mul_one] using hd
    · have hd := (hbase.2.2 (t - t₁) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).comp t
        ((hasDerivAt_id' t).sub_const t₁)
      simpa only [Function.comp_def, mul_one] using hd
  have hphase3 : ∀ ε ∈ Set.Ioo 0 (Real.pi / 2),
      IsRelativeTrajectoryOn μ (t₂ + ε) T rad₃ (fun _ ↦ Real.pi)
        (fun t ↦ flHeading μ (rad₃ t)) (fun _ ↦ 1) := by
    intro ε hε
    have hle : t₂ + ε ≤ T := by linarith [hε.2, hT_eq]
    rw [isRelativeTrajectoryOn_iff_Icc hle]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hu_lo : 0 < t - t₂ := by linarith [ht.1, hε.1]
      have hu_hi : t - t₂ ≤ Real.pi / 2 := by linarith [ht.2, hT_eq]
      have hsin_pos : 0 < Real.sin (t - t₂) :=
        Real.sin_pos_of_pos_of_lt_pi hu_lo (by linarith [Real.pi_pos])
      dsimp only [rad₃]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      exact mul_pos hμ hsin_pos
    · have hu_lo : 0 < t - t₂ := by linarith [ht.1, hε.1]
      have hu_hi : t - t₂ ≤ Real.pi / 2 := by linarith [ht.2, hT_eq]
      have harg : Real.arcsin (rad₃ t / μ) = t - t₂ := by
        dsimp only [rad₃]
        rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero, mul_div_cancel_left₀ _ hμ.ne']
        exact Real.arcsin_sin (by linarith [Real.pi_pos]) hu_hi
      have hlin : HasDerivAt (fun x ↦ x - t₂) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const t₂
      have hfn : rad₃ = fun x ↦ μ * Real.sin (x - t₂) := by
        ext x; dsimp only [rad₃]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      rw [rDot_def, flHeading_def, harg, hfn]
      simpa using ((Real.hasDerivAt_sin (t - t₂)).comp t hlin).const_mul μ
    · have hu_lo : 0 < t - t₂ := by linarith [ht.1, hε.1]
      have hu_hi : t - t₂ ≤ Real.pi / 2 := by linarith [ht.2, hT_eq]
      have hsin_pos : 0 < Real.sin (t - t₂) :=
        Real.sin_pos_of_pos_of_lt_pi hu_lo (by linarith [Real.pi_pos])
      have hsin_le : Real.sin (t - t₂) ≤ 1 := Real.sin_le_one _
      dsimp only [rad₃]; rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero]
      rw [fl_thetaDot_eq_zero hμ (mul_pos hμ hsin_pos) (mul_le_of_le_one_right hμ.le hsin_le)]
      exact hasDerivAt_const t Real.pi
  refine ⟨hT_eq, ht₁₂, ht₂T, h1, ?_, ?_, h2_mem, hphase2, ?_, hphase3, ?_, ?_⟩
  · exact Prod.ext (by dsimp only [rad₁, r₁, t₁]; rw [ulFlowR_def]; ring)
      (by simp [ang₁, ulFlowTheta_def, t₁])
  · simp [rad₁, ang₁, ulFlowR_def, ulFlowTheta_def]
  · dsimp only [rad₂, r₁, t₁, t₂]; rw [ulTrajR_def]; field_simp; ring
  · simp [rad₃, flTrajR_def]
  · dsimp only [rad₃]
    rw [flTrajR_def, zero_div, Real.arcsin_zero, add_zero,
      show T - t₂ = Real.pi / 2 by rw [hT_eq]; ring,
      Real.sin_pi_div_two, mul_one, antipodalPoint_def]

/-! ### 2. Classical Escape Synthesis Along the Barrier from $E$ -/

private lemma arccos_inv_sqrt_one_add_sq_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.arccos (1 / Real.sqrt (u ^ 2 + 1)) = Real.arctan u := by
  have hcos : Real.cos (Real.arctan u) = 1 / Real.sqrt (u ^ 2 + 1) := by
    rw [Real.cos_arctan, add_comm]
  rw [← hcos, Real.arccos_cos (Real.arctan_nonneg.mpr hu)
    (by linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos])]

private lemma abs_sub_arctan_abs_bounds (t : ℝ) :
    0 ≤ |t| - Real.arctan |t| ∧ |t| - Real.arctan |t| ≤ t ^ 2 / 2 := by
  set u := |t|
  have hu : 0 ≤ u := abs_nonneg t
  have hmono1 : MonotoneOn (fun x ↦ x - Real.arctan x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun x _ ↦ (differentiableAt_id.sub (Real.differentiableAt_arctan x)).differentiableWithinAt)
      ?_
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
      (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)
    rw [hd.deriv, show 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) by field_simp; ring]
    positivity
  have hmono2 : MonotoneOn (fun x ↦ x ^ 2 / 2 - (x - Real.arctan x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow 2).div_const 2).sub
        (continuous_id.sub Real.continuous_arctan)).continuousOn
      (fun x _ ↦ (((differentiableAt_pow 2).div_const 2).sub
        (differentiableAt_id.sub (Real.differentiableAt_arctan x))).differentiableWithinAt)
      ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
      (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)
    rw [(hd1.fun_sub hd2).deriv]
    have hnum : x - (1 - 1 / (1 + x ^ 2)) = x * ((x - 1 / 2) ^ 2 + 3 / 4) / (1 + x ^ 2) := by
      field_simp; ring
    rw [hnum]; positivity
  have h01 : 0 ≤ u - Real.arctan u := by simpa using hmono1 Set.self_mem_Ici hu hu
  have h02 : 0 ≤ u ^ 2 / 2 - (u - Real.arctan u) := by
    simpa using hmono2 Set.self_mem_Ici hu hu
  rw [sq_abs] at h02
  exact ⟨h01, by linarith⟩

private lemma hasDerivAt_classicalTrajTheta_at_zero {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (classicalTrajTheta μ μ Real.pi)
      (thetaDot μ (classicalTrajR μ μ 0) (classicalHeading μ (classicalTrajR μ μ 0)) 1) 0 := by
  have hderiv_zero : thetaDot μ (classicalTrajR μ μ 0)
      (classicalHeading μ (classicalTrajR μ μ 0)) 1 = 0 := by
    rw [classicalTrajR_zero hμ.le le_rfl, thetaDot_def, sin_classicalHeading hμ.le le_rfl hμ,
      classicalSinPsi_self hμ.ne', div_self hμ.ne', mul_one, sub_self]
  rw [hderiv_zero]
  have hθ_eq : ∀ t : ℝ, classicalTrajTheta μ μ Real.pi t =
      Real.pi - (|t| - Real.arctan |t|) := by
    intro t
    have hrt : classicalTrajR μ μ t = μ * Real.sqrt (t ^ 2 + 1) := by
      rw [classicalTrajR_def, sub_self, Real.sqrt_zero, zero_add,
        show (μ * t) ^ 2 + μ ^ 2 = μ ^ 2 * (t ^ 2 + 1) by ring,
        Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
    have hsub : classicalTrajR μ μ t ^ 2 - μ ^ 2 = (μ * |t|) ^ 2 := by
      rw [hrt, mul_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs]; ring
    have harc : Real.arccos (μ / classicalTrajR μ μ t) = Real.arctan |t| := by
      rw [hrt, show μ / (μ * Real.sqrt (t ^ 2 + 1)) = 1 / Real.sqrt (|t| ^ 2 + 1) by
        rw [sq_abs]; field_simp [hμ.ne']]
      exact arccos_inv_sqrt_one_add_sq_of_nonneg (abs_nonneg t)
    rw [classicalTrajTheta_def, classicalAntideriv_self hμ.ne', sub_zero, classicalAntideriv_def,
      hsub, Real.sqrt_sq (mul_nonneg hμ.le (abs_nonneg t)), harc]
    field_simp [hμ.ne']
  rw [show classicalTrajTheta μ μ Real.pi = fun t ↦ Real.pi - (|t| - Real.arctan |t|) from
    funext hθ_eq]
  have hbound : ∀ t : ℝ, ‖(|t| - Real.arctan |t|) - 0‖ ≤ (1 / 2 : ℝ) * ‖t - 0‖ ^ 2 := by
    intro t
    obtain ⟨h0, h1⟩ := abs_sub_arctan_abs_bounds t
    rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, sq_abs]
    linarith
  have h0_zero : HasDerivAt (fun t : ℝ ↦ |t| - Real.arctan |t|) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hO :
        (fun h : ℝ ↦ |0 + h| - Real.arctan |0 + h| - (|0| - Real.arctan |0|) - h • 0) =O[nhds 0]
          fun h ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun h ↦ ?_)
      simpa [norm_pow, Real.norm_eq_abs, abs_sq] using hbound h
    exact hO.trans_isLittleO (by simpa using (Asymptotics.isLittleO_pow_id (by decide : 1 < 2)))
  simpa using (hasDerivAt_const (0 : ℝ) Real.pi).fun_sub h0_zero

/-- Complete game synthesis from the antipodal point $E = (\mu, \pi)$ along the barrier $B$:
for $\mu_{\mathrm{crit}} < \mu < 1$, the classical equilibrium trajectory starting at $E$ solves
`IsRelativeTrajectoryOn` on ALL of $[0, T_{\mathrm{exit}}]$ (including $t = 0$), stays on the
barrier curve $(r(t), B(r(t))) \in \mathcal{R}$, and exits at $(1, \theta_T(\mu))$ with
$\theta_T(\mu) > 0$. -/
theorem classicalBarrierTraj_from_antipodalPoint {μ : ℝ} (hμ_crit : criticalSpeed < μ)
    (hμ₁ : μ < 1) :
    let T := classicalTrajExitTime μ μ
    let r := classicalTrajR μ μ
    let θ := classicalTrajTheta μ μ Real.pi
    0 < T ∧ 0 < escapeAngle μ ∧
      IsRelativeTrajectoryOn μ 0 T r θ (fun t ↦ classicalHeading μ (r t)) (fun _ ↦ 1) ∧
      (r 0, θ 0) = antipodalPoint μ ∧
      (∀ t ∈ Set.Icc 0 T, θ t = barrier μ (r t) ∧ (r t, θ t) ∈ stateSpace) ∧
      (r T, θ T) = (1, escapeAngle μ) := by
  intro T r θ
  have hμ₀ : 0 < μ := criticalSpeed_pos.trans hμ_crit
  have hT_pos : 0 < T := by
    dsimp only [T]
    rw [classicalTrajExitTime_def, sub_self, Real.sqrt_zero, sub_zero]
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hμ₀
  have hθT_pos : 0 < escapeAngle μ := (escapeAngle_pos_iff ⟨hμ₀, hμ₁.le⟩).mpr hμ_crit
  have htraj : IsRelativeTrajectoryOn μ 0 T r θ
      (fun t ↦ classicalHeading μ (r t)) (fun _ ↦ 1) := by
    rw [isRelativeTrajectoryOn_iff_Icc hT_pos.le]
    refine ⟨fun t _ ↦ lt_of_lt_of_le hμ₀ (classicalTrajR_ge_mu hμ₀.le t),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hrt_pos : 0 < r t := lt_of_lt_of_le hμ₀ (classicalTrajR_ge_mu hμ₀.le t)
      have hsub_pos : 0 < (μ * t) ^ 2 + μ ^ 2 := by positivity
      have hlin : HasDerivAt (fun u ↦ Real.sqrt (μ ^ 2 - μ ^ 2) + μ * u) μ t := by
        simpa using ((hasDerivAt_id' t).const_mul μ).const_add 0
      have hsq_d : HasDerivAt (fun u ↦ (Real.sqrt (μ ^ 2 - μ ^ 2) + μ * u) ^ 2 + μ ^ 2)
          (2 * (μ * t) * μ) t := by
        convert ((hlin.pow 2).add_const (μ ^ 2)) using 1
        rw [sub_self, Real.sqrt_zero, zero_add]; ring
      have hcos_eq : classicalCosPsi μ (r t) = (μ * t) / r t := by
        rw [classicalCosPsi_def]
        have hsq : r t ^ 2 = (μ * t) ^ 2 + μ ^ 2 := by
          dsimp only [r]; rw [classicalTrajR_def, sub_self, Real.sqrt_zero, zero_add,
            Real.sq_sqrt hsub_pos.le]
        rw [show 1 - μ ^ 2 / r t ^ 2 = ((μ * t) / r t) ^ 2 by rw [div_pow, hsq]; field_simp; ring,
          Real.sqrt_sq (div_nonneg (mul_nonneg hμ₀.le ht.1) hrt_pos.le)]
      have hrt_def : r t = Real.sqrt ((Real.sqrt (μ ^ 2 - μ ^ 2) + μ * t) ^ 2 + μ ^ 2) := rfl
      refine ((Real.hasDerivAt_sqrt ?_).comp t hsq_d).congr_deriv ?_
      · rw [sub_self, Real.sqrt_zero, zero_add]; exact hsub_pos.ne'
      · rw [rDot_def, cos_classicalHeading, hcos_eq, ← hrt_def]
        have hrt_ne := hrt_pos.ne'; field_simp
    · by_cases ht0 : t = 0
      · subst ht0; exact hasDerivAt_classicalTrajTheta_at_zero hμ₀
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hrt_gt : μ < r t := by
          dsimp only [r]; rw [classicalTrajR_def, Real.lt_sqrt hμ₀.le, sub_self, Real.sqrt_zero,
            zero_add]
          nlinarith [sq_pos_of_pos (mul_pos hμ₀ ht_pos)]
        have h_eq : ∀ u ∈ Set.Ioo (t / 2) (t + 1),
            θ u = Real.pi - classicalValue μ (r u) 0 + classicalValue μ μ 0 := by
          intro u _
          dsimp only [θ]
          rw [classicalTrajTheta_def, classicalAntideriv_self hμ₀.ne', sub_zero,
            classicalValue_eq_sub_antideriv hμ₀, classicalValue_eq_sub_antideriv hμ₀,
            classicalAntideriv_self hμ₀.ne']
          ring
        have hcomp : HasDerivAt (fun u ↦ Real.pi - classicalValue μ (r u) 0 +
            classicalValue μ μ 0)
            (-classicalLambdaR μ (r t) * rDot μ (classicalHeading μ (r t))) t := by
          have hr_d : HasDerivAt r (rDot μ (classicalHeading μ (r t))) t := by
            have hrt_pos : 0 < r t := lt_trans hμ₀ hrt_gt
            have hsub_pos : 0 < (μ * t) ^ 2 + μ ^ 2 := by positivity
            have hlin : HasDerivAt (fun u ↦ Real.sqrt (μ ^ 2 - μ ^ 2) + μ * u) μ t := by
              simpa using ((hasDerivAt_id' t).const_mul μ).const_add 0
            have hsq_d : HasDerivAt (fun u ↦ (Real.sqrt (μ ^ 2 - μ ^ 2) + μ * u) ^ 2 + μ ^ 2)
                (2 * (μ * t) * μ) t := by
              convert ((hlin.pow 2).add_const (μ ^ 2)) using 1
              rw [sub_self, Real.sqrt_zero, zero_add]; ring
            have hcos_eq : classicalCosPsi μ (r t) = (μ * t) / r t := by
              rw [classicalCosPsi_def]
              have hsq : r t ^ 2 = (μ * t) ^ 2 + μ ^ 2 := by
                dsimp only [r]; rw [classicalTrajR_def, sub_self, Real.sqrt_zero, zero_add,
                  Real.sq_sqrt hsub_pos.le]
              rw [show 1 - μ ^ 2 / r t ^ 2 = ((μ * t) / r t) ^ 2 by
                rw [div_pow, hsq]; field_simp; ring,
                Real.sqrt_sq (div_nonneg (mul_nonneg hμ₀.le ht.1) hrt_pos.le)]
            refine ((Real.hasDerivAt_sqrt ?_).comp t hsq_d).congr_deriv ?_
            · rw [sub_self, Real.sqrt_zero, zero_add]; exact hsub_pos.ne'
            · rw [rDot_def, cos_classicalHeading, hcos_eq]
              dsimp only [r]
              rw [classicalTrajR_def, sub_self, Real.sqrt_zero, zero_add]
              have hrt_ne := hrt_pos.ne'; field_simp
          refine (((hasDerivAt_const t Real.pi).fun_sub
            ((hasDerivAt_classicalValue_r hμ₀ hrt_gt 0).comp t hr_d)).add_const _).congr_deriv
            ?_
          ring
        have hderiv_eq : -classicalLambdaR μ (r t) * rDot μ (classicalHeading μ (r t)) =
            thetaDot μ (r t) (classicalHeading μ (r t)) 1 := by
          have hrt_pos : 0 < r t := lt_trans hμ₀ hrt_gt
          have hcos_eq : classicalCosPsi μ (r t) = μ * classicalLambdaR μ (r t) := by
            rw [classicalCosPsi_def, classicalLambdaR_def,
              show μ * Real.sqrt (1 / μ ^ 2 - 1 / r t ^ 2) =
                Real.sqrt (μ ^ 2 * (1 / μ ^ 2 - 1 / r t ^ 2)) by
                rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ₀.le]]
            congr 1; field_simp
          rw [rDot_def, cos_classicalHeading, hcos_eq, thetaDot_def,
            sin_classicalHeading hμ₀.le hrt_gt.le hrt_pos, classicalSinPsi_def]
          have hsq : classicalLambdaR μ (r t) ^ 2 = 1 / μ ^ 2 - 1 / r t ^ 2 :=
            classicalLambdaR_sq hμ₀ hrt_gt.le
          calc
            -classicalLambdaR μ (r t) * (μ * (μ * classicalLambdaR μ (r t))) =
                -(μ ^ 2 * classicalLambdaR μ (r t) ^ 2) := by ring
            _ = -(μ ^ 2 * (1 / μ ^ 2 - 1 / r t ^ 2)) := by rw [hsq]
            _ = μ / r t * (μ / r t) - 1 := by field_simp [hμ₀.ne', hrt_pos.ne']; ring
        rw [hderiv_eq] at hcomp
        exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioo_mem_nhds (by linarith) (by linarith)) h_eq)
  have hmem_bar : ∀ t ∈ Set.Icc 0 T, θ t = barrier μ (r t) ∧ (r t, θ t) ∈ stateSpace := by
    intro t ht
    have hθ_bar : θ t = barrier μ (r t) := by
      dsimp only [θ]; rw [classicalTrajTheta_def, classicalAntideriv_self hμ₀.ne', sub_zero,
        barrier_eq_pi_sub_antideriv hμ₀]
    have hr_ge : μ ≤ r t := classicalTrajR_ge_mu hμ₀.le t
    have hr_le : r t ≤ 1 := by
      have hle_mul : μ * t ≤ Real.sqrt (1 - μ ^ 2) := by
        have ht_le := ht.2
        dsimp only [T] at ht_le
        rw [classicalTrajExitTime_def, sub_self, Real.sqrt_zero, sub_zero] at ht_le
        have := mul_le_mul_of_nonneg_left ht_le hμ₀.le
        rwa [mul_div_cancel₀ _ hμ₀.ne'] at this
      dsimp only [r]
      rw [classicalTrajR_def, sub_self, Real.sqrt_zero, zero_add, Real.sqrt_le_left zero_le_one]
      calc
        (μ * t) ^ 2 + μ ^ 2 ≤ (Real.sqrt (1 - μ ^ 2)) ^ 2 + μ ^ 2 := by
          gcongr; exact mul_nonneg hμ₀.le ht.1
        _ = 1 ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; ring
    have hθ_le : θ t ≤ Real.pi := by
      rw [hθ_bar]
      rcases hr_ge.eq_or_lt with h_eq | h_lt
      · rw [← h_eq, barrier_at_mu hμ₀.ne']
      · exact (barrier_lt_pi hμ₀ h_lt).le
    have hθ_ge : 0 ≤ θ t := by
      have hpos := hθT_pos
      rw [← barrier_at_one μ] at hpos
      have hanti := (strictAntiOn_barrier hμ₀).antitoneOn hr_ge (by linarith : μ ≤ 1) hr_le
      linarith
    exact ⟨hθ_bar, ⟨hμ₀.le.trans hr_ge, hr_le, hθ_ge, hθ_le⟩⟩
  have hterm := classicalTraj_terminal_state (r₀ := μ) (θ₀ := Real.pi) hμ₀ hμ₁.le
  rw [classicalValue_antipodalPoint hμ₀] at hterm
  refine ⟨hT_pos, hθT_pos, htraj, ?_, hmem_bar, Prod.ext hterm.1 hterm.2⟩
  exact Prod.ext (classicalTrajR_zero hμ₀.le le_rfl) (classicalTrajTheta_zero hμ₀.le le_rfl)

/-! ### 3. Intended-Domain Benchmark and Partition Prose Erratum -/

/-- Intended-domain benchmark at the paper's figure speed $\mu = 3 / 10$ ($\mu_{\mathrm{crit}} <
3 / 10 < 1$): establishes non-vacuity and joint consistency across the classical barrier escape,
Focal Line $\mathcal{F}$, FL Case 1 and Case 2 regions, partition line $\mathcal{P}$, and
Universal Line region (`ulRegion`). -/
theorem complete_game_benchmark_three_tenths :
    let μ : ℝ := 3 / 10
    criticalSpeed < μ ∧ μ < 1 ∧ 0 < escapeAngle μ ∧
      (1 / 5, Real.pi) ∈ focalLine μ ∩ subBarrierRegion μ ∧
      (1 / 5, (2 : ℝ)) ∈ flRegion μ \ focalLine μ ∧
      IsFLCase1 μ (1 / 5) 2 ∧
      (1 / 10, (3 : ℝ)) ∈ flRegion μ \ focalLine μ ∧
      ¬ IsFLCase1 μ (1 / 10) 3 ∧
      (3 / 10, (1 : ℝ)) ∈ partitionLine μ ∩ stateSpace ∧
      (3 / 5, (1 : ℝ)) ∈ ulRegion μ ∩ subBarrierRegion μ ∧
      minTimeValue μ (3 / 5) 1 = Real.pi / 2 + 2 ∧
      flTotalValue μ (1 / 5) 2 < ulTotalValue μ (1 / 5) := by
  dsimp only; set μ : ℝ := 3 / 10
  have hμ₀ : 0 < μ := by norm_num [μ]
  have hμ_crit : criticalSpeed < μ := by dsimp only [μ]; linarith [criticalSpeed_bounds.2]
  have hμ₁ : μ < 1 := by norm_num [μ]
  have hθT : 0 < escapeAngle μ := (escapeAngle_pos_iff ⟨hμ₀, hμ₁.le⟩).mpr hμ_crit
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hfl_line : (1 / 5, Real.pi) ∈ focalLine μ ∩ subBarrierRegion μ :=
    ⟨⟨by norm_num, by norm_num [μ], rfl⟩,
      ⟨⟨by norm_num, by norm_num, Real.pi_nonneg, le_rfl⟩, Or.inl (by norm_num [μ])⟩⟩
  have hmem1 : (1 / 5, (2 : ℝ)) ∈ flRegion μ \ focalLine μ :=
    ⟨⟨by norm_num, by norm_num, by norm_num [μ], by linarith⟩,
      fun h ↦ by linarith [h.2.2]⟩
  have hcase1 : IsFLCase1 μ (1 / 5) 2 := by
    rw [isFLCase1_iff, (flCaseThreshold_of_le hμ₀ (by norm_num) (by norm_num [μ])).1]
    set s₀ := Real.sqrt (μ * (1 / 5))
    have hs₀_sq : s₀ ^ 2 = 3 / 50 := by
      dsimp only [s₀, μ]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hdiv_sq : (s₀ / μ) ^ 2 = 2 / 3 := by
      rw [div_pow, hs₀_sq]; norm_num [μ]
    have hdiv_gt : Real.sqrt 2 / 2 < s₀ / μ := by
      have hsq : (Real.sqrt 2 / 2) ^ 2 < (s₀ / μ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), hdiv_sq]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg (Real.sqrt_nonneg _) hμ₀.le) hsq
    have harc_lt : Real.arccos (s₀ / μ) < Real.pi / 4 := by
      have hq : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [← hq]
      exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg (2 : ℝ)]) hdiv_gt
        ((div_le_one hμ₀).mpr ((Real.sqrt_le_left hμ₀.le).mpr (by norm_num [μ])))
    have ht_gt : (1 / 3 : ℝ) < flTurnTime μ s₀ := by
      rw [flTurnTime_def, hs₀_sq, show (3 / 50 : ℝ) / μ ^ 2 = 2 / 3 by norm_num [μ]]
      have hsq_eq : (s₀ / μ * Real.sqrt (1 - 2 / 3)) ^ 2 = 2 / 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hdiv_sq]; norm_num
      have hnn : 0 ≤ s₀ / μ * Real.sqrt (1 - 2 / 3) := by positivity
      nlinarith [sq_nonneg (s₀ / μ * Real.sqrt (1 - 2 / 3) - 1 / 3)]
    have hfl_val : flAngleCase1 μ (1 / 5) s₀ =
        flTurnTime μ s₀ - Real.arccos (s₀ / μ) + Real.pi := by
      rw [flAngleCase1_def, (flAngleCase1_eq_flAngleCase2_at_sqrt hμ₀ (by norm_num)).2.1,
        hs₀_sq, show (3 / 50 : ℝ) / (μ * (1 / 5)) = 1 by norm_num [μ], Real.arccos_one]
      ring
    linarith
  have hmem2 : (1 / 10, (3 : ℝ)) ∈ flRegion μ \ focalLine μ :=
    ⟨⟨by norm_num, by norm_num, by norm_num [μ], by linarith⟩,
      fun h ↦ by linarith [h.2.2]⟩
  have hcase2 : ¬ IsFLCase1 μ (1 / 10) 3 := by
    rw [isFLCase1_iff, not_le, (flCaseThreshold_of_le hμ₀ (by norm_num) (by norm_num [μ])).1]
    set s₀ := Real.sqrt (μ * (1 / 10))
    have hs₀_sq : s₀ ^ 2 = 3 / 100 := by
      dsimp only [s₀, μ]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hdiv_sq : (s₀ / μ) ^ 2 = 1 / 3 := by
      rw [div_pow, hs₀_sq]; norm_num [μ]
    have ht_lt : flTurnTime μ s₀ < 1 / 2 := by
      rw [flTurnTime_def, hs₀_sq, show (3 / 100 : ℝ) / μ ^ 2 = 1 / 3 by norm_num [μ]]
      have hsq_eq : (s₀ / μ * Real.sqrt (1 - 1 / 3)) ^ 2 = 2 / 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hdiv_sq]; norm_num
      have hnn : 0 ≤ s₀ / μ * Real.sqrt (1 - 1 / 3) := by positivity
      nlinarith [sq_nonneg (1 / 2 - s₀ / μ * Real.sqrt (1 - 1 / 3))]
    have hdiv_lt : s₀ / μ < Real.sqrt 2 / 2 := by
      have hsq : (s₀ / μ) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
        rw [hdiv_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have harc_gt : Real.pi / 4 < Real.arccos (s₀ / μ) := by
      have hq : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [← hq]
      have hnn : 0 ≤ s₀ / μ := div_nonneg (Real.sqrt_nonneg _) hμ₀.le
      exact Real.arccos_lt_arccos (by linarith) hdiv_lt
        (by rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num)
    have hfl_val : flAngleCase1 μ (1 / 10) s₀ =
        flTurnTime μ s₀ - Real.arccos (s₀ / μ) + Real.pi := by
      rw [flAngleCase1_def, (flAngleCase1_eq_flAngleCase2_at_sqrt hμ₀ (by norm_num)).2.1,
        hs₀_sq, show (3 / 100 : ℝ) / (μ * (1 / 10)) = 1 by norm_num [μ], Real.arccos_one]
      ring
    change flAngleCase1 μ (1 / 10) s₀ < 3
    linarith
  have hpart : (3 / 10, (1 : ℝ)) ∈ partitionLine μ ∩ stateSpace :=
    ⟨⟨by norm_num, by norm_num, by norm_num [μ]⟩,
      ⟨by norm_num, by norm_num, by norm_num, by linarith⟩⟩
  have hul : (3 / 5, (1 : ℝ)) ∈ ulRegion μ ∩ subBarrierRegion μ :=
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num [μ], by linarith⟩,
      ⟨⟨by norm_num, by norm_num, by norm_num, by linarith⟩, by
        right; rw [barrier_def]
        have hsq : Real.sqrt ((3 / 5 : ℝ) ^ 2 / μ ^ 2 - 1) = Real.sqrt 3 := by
          rw [show (3 / 5 : ℝ) ^ 2 / μ ^ 2 - 1 = 3 by norm_num [μ]]
        have hsqrt3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have harc : (1 : ℝ) < Real.arccos (μ / (3 / 5)) := by
          rw [show μ / (3 / 5) = 1 / 2 by norm_num [μ], ← Real.cos_pi_div_three,
            Real.arccos_cos (by positivity) (by linarith)]
          linarith
        linarith⟩⟩
  have hval_ul : minTimeValue μ (3 / 5) 1 = Real.pi / 2 + 2 := by
    rw [(minTime_on_ulRegion hμ₀ hul.1).2.2.2, ulTotalValue_def]
    norm_num [μ]
  exact ⟨hμ_crit, hμ₁, hθT, hfl_line, hmem1, hcase1, hmem2, hcase2, hpart, hul, hval_ul,
    flTotalValue_lt_ulTotalValue hμ₀ hmem1.1⟩

/-- Concrete counterexample to the printed prose condition $\theta > \mu / r$ in the proof of
`\label{lem:FL_UL_boundary}`: at $\mu = 3 / 10$, the point $(1 / 10, 2)$ lies strictly above
$\mathcal{P}$ inside `flRegion μ` ($1 / 3 < 2 \le \pi$), yet fails $2 > \mu / (1 / 10) = 3$. -/
theorem flRegion_not_gt_mu_div_r_counterexample :
    let μ : ℝ := 3 / 10; let r : ℝ := 1 / 10; let θ : ℝ := 2
    criticalSpeed < μ ∧ μ < 1 ∧ (r, θ) ∈ flRegion μ ∩ subBarrierRegion μ ∧
      ¬ (μ / r < θ) := by
  dsimp only; set μ : ℝ := 3 / 10; set r : ℝ := 1 / 10; set θ : ℝ := 2
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  refine ⟨by dsimp only [μ]; linarith [criticalSpeed_bounds.2], by norm_num [μ],
    ⟨⟨by norm_num, by norm_num, by norm_num [μ, r, θ], by linarith⟩,
      ⟨⟨by norm_num, by norm_num, by norm_num, by linarith⟩, Or.inl (by norm_num [μ, r])⟩⟩,
    by norm_num [μ, r, θ]⟩

end Papers.arxiv_2401_14994

end
