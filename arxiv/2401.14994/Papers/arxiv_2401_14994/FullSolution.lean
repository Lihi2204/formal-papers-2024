module

public import Papers.arxiv_2401_14994.Classical
public import Papers.arxiv_2401_14994.EntryPoint
public import Papers.arxiv_2401_14994.UniversalLine

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lady in the Lake: Full Solution, Value Function, and HJI Verification

Formalization of Section 3.3 of `arXiv:2401.14994`: limiting Focal Line (FL) dynamics onto the
partition line $\mathcal{P}$, global mutually exclusive partition of the state space into FL and
Universal Line (UL) regions, smoothness and Hamilton–Jacobi–Isaacs (HJI) saddle-point optimality
of the FL tributary value function, and the complete piecewise equilibrium strategies
$(\psi^*, \omega^*)$ and Value function $t_f^*$.

## Main declarations

- `Papers.arxiv_2401_14994.flFlow_rDot_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlow_thetaDot_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlowR_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlowTheta_tendsto_zero`,
  `Papers.arxiv_2401_14994.ulFlow_zero_mem_partitionLine`,
  `Papers.arxiv_2401_14994.fullSolution_region_partition`:
  limiting FL behavior as $s \to 0^+$ along $\mathcal{P}$ and complete bijective partition of
  $\{(r, \theta) \in \mathcal{R} \mid 0 < r\}$ into FL and UL regions.
- `Papers.arxiv_2401_14994.flTotalValue`, `Papers.arxiv_2401_14994.hasFDerivAt_flTotalValue`,
  `Papers.arxiv_2401_14994.continuousAt_flTotalValue`,
  `Papers.arxiv_2401_14994.hasDerivAt_flTotalValue_along_traj`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_monotone_of_omega_one`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_antitone_of_equilibrium_psi`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_const_of_equilibrium`,
  `Papers.arxiv_2401_14994.minTime_hji_flRegion`,
  `Papers.arxiv_2401_14994.flTotalValue_lt_ulTotalValue`: FL value function, $C^1$
  inverse-function
  gradient $(\lambda_r, \nu)$, HJI PDE chain rule, saddle-point optimality bounds, and strict
  comparison $V_{\mathrm{FL}} < V_{\mathrm{UL}}$.
- `Papers.arxiv_2401_14994.minTimeHeading`, `Papers.arxiv_2401_14994.minTimeCosPsi`,
  `Papers.arxiv_2401_14994.minTimeSinPsi`,
  `Papers.arxiv_2401_14994.minTimeOmega`, `Papers.arxiv_2401_14994.minTimeValue`,
  `Papers.arxiv_2401_14994.minTimeHeading_eq_case1_sign`,
  `Papers.arxiv_2401_14994.minTimeHeading_eq_case2_sign`,
  `Papers.arxiv_2401_14994.minTimeValue_eq_printed_on_subBarrierRegion`: complete equilibrium
  strategies and
  Value function of the min-max time differential game.

## Source correspondence

- Lemma `\label{lem:FL_UL_boundary}`:
  `Papers.arxiv_2401_14994.flFlow_rDot_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlow_thetaDot_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlowR_tendsto_zero`,
  `Papers.arxiv_2401_14994.flFlowTheta_tendsto_zero`,
  `Papers.arxiv_2401_14994.ulFlow_zero_mem_partitionLine`,
  `Papers.arxiv_2401_14994.fullSolution_region_partition`.
- Theorem `\label{eq:ψ_equilibrium}`–`\label{eq:Value_solution}` and Remark 2 (HJI PDE):
  `Papers.arxiv_2401_14994.flTotalValue`, `Papers.arxiv_2401_14994.hasFDerivAt_flTotalValue`,
  `Papers.arxiv_2401_14994.hasDerivAt_flTotalValue_along_traj`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_monotone_of_omega_one`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_antitone_of_equilibrium_psi`,
  `Papers.arxiv_2401_14994.flTotalValue_add_time_const_of_equilibrium`,
  `Papers.arxiv_2401_14994.minTime_hji_flRegion`,
  `Papers.arxiv_2401_14994.minTimeHeading`, `Papers.arxiv_2401_14994.minTimeCosPsi`,
  `Papers.arxiv_2401_14994.minTimeSinPsi`,
  `Papers.arxiv_2401_14994.minTimeOmega`, `Papers.arxiv_2401_14994.minTimeValue`,
  `Papers.arxiv_2401_14994.minTimeHeading_eq_case1_sign`,
  `Papers.arxiv_2401_14994.minTimeHeading_eq_case2_sign`,
  `Papers.arxiv_2401_14994.minTimeValue_eq_printed_on_subBarrierRegion`.

## Formalization Notes

- None beyond the typographical note in the proof of `\label{lem:FL_UL_boundary}` (writing
  $\theta > \mu / r$ in prose where the partition $\mathcal{P}$ defines $\theta = r / \mu$;
  addressed in `Synthesis.lean`) and the implicit Focal Line restriction $r \le \mu$ in the
  $\theta = \pi$ branch of `\label{eq:ψ_equilibrium}` / `\label{eq:Value_solution}`, which holds
  automatically on the sub-barrier region
  (`Papers.arxiv_2401_14994.minTimeValue_eq_printed_on_subBarrierRegion`).
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

open Filter ContinuousLinearMap

/-! ### 1. Limiting Behavior as $s \to 0^+$ and Complete State-Space Partition -/

/-- Limiting radial retrograde rate at fixed $r > 0$ as $s \to 0^+$:
$(\mu / r) \sqrt{r^2 - s^4 / \mu^2} \to \mu$. -/
theorem flFlow_rDot_tendsto_zero {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    Tendsto (fun s ↦ (μ / r) * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds μ) := by
  have hcont : Continuous (fun s : ℝ ↦ (μ / r) * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) := by
    fun_prop
  have h0 : (μ / r) * Real.sqrt (r ^ 2 - (0 : ℝ) ^ 4 / μ ^ 2) = μ := by
    rw [zero_pow (by decide : 4 ≠ 0), zero_div, sub_zero, Real.sqrt_sq hr.le]
    field_simp
  have htend : Tendsto (fun s : ℝ ↦ (μ / r) * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((μ / r) * Real.sqrt (r ^ 2 - (0 : ℝ) ^ 4 / μ ^ 2))) :=
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rwa [h0] at htend

/-- Limiting angular retrograde rate at fixed $r > 0$ as $s \to 0^+$:
$1 - s^2 / r^2 \to 1$. -/
theorem flFlow_thetaDot_tendsto_zero (r : ℝ) :
    Tendsto (fun s ↦ 1 - s ^ 2 / r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun s ↦ 1 - s ^ 2 / r ^ 2) := by fun_prop
  have h0 : 1 - (0 : ℝ) ^ 2 / r ^ 2 = 1 := by simp
  have htend : Tendsto (fun s : ℝ ↦ 1 - s ^ 2 / r ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - (0 : ℝ) ^ 2 / r ^ 2)) :=
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rwa [h0] at htend

/-- Along a fixed retrograde time $\tau > 0$ ($\mu > 0$), $r(\tau; s) \to \mu \tau$ as
$s \to 0^+$. -/
theorem flFlowR_tendsto_zero {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    Tendsto (fun s ↦ flFlowR μ s τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ * τ)) := by
  have hcont : Continuous (fun s : ℝ ↦ flFlowR μ s τ) := by
    simp_rw [flFlowR_def]; fun_prop
  have h0 : flFlowR μ 0 τ = μ * τ := by
    rw [flFlowR_def, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, zero_add,
      show μ ^ 2 * τ ^ 2 = (μ * τ) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hμ.le hτ.le)]
  have htend : Tendsto (fun s ↦ flFlowR μ s τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (flFlowR μ 0 τ)) :=
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rwa [h0] at htend

private lemma tendsto_sqrt_div_sq_sub_one_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : ℝ ↦ Real.sqrt (μ ^ 2 / s ^ 2 - 1))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 0
  set δ : ℝ := μ / Real.sqrt (M ^ 2 + 1)
  have hδ : 0 < δ := div_pos hμ (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hs_pos : 0 < s := hs.1
  have hsq : s ^ 2 < δ ^ 2 := by nlinarith [hs.1, hs.2]
  have hδ_sq : δ ^ 2 = μ ^ 2 / (M ^ 2 + 1) := by
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hdiv : M ^ 2 + 1 < μ ^ 2 / s ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)]
    have hmul : s ^ 2 * (M ^ 2 + 1) < (μ ^ 2 / (M ^ 2 + 1)) * (M ^ 2 + 1) :=
      mul_lt_mul_of_pos_right (hδ_sq ▸ hsq) (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity : M ^ 2 + 1 ≠ 0), mul_comm] at hmul
  have hle_sqrt : M ≤ Real.sqrt (μ ^ 2 / s ^ 2 - 1) :=
    (Real.le_sqrt (le_max_right B 0) (by linarith [sq_nonneg M])).mpr (by linarith)
  exact (le_max_left B 0).trans hle_sqrt

private lemma tendsto_arctan_arg_atTop {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    Tendsto (fun s : ℝ ↦ (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 0
  set c : ℝ := μ ^ 2 * τ / 2
  have hc : 0 < c := by positivity
  set δ₁ : ℝ := μ ^ 2 * τ / (2 * μ)
  set δ₂ : ℝ := Real.sqrt (c / (M + 1))
  have hδ : 0 < min μ (min δ₁ δ₂) :=
    lt_min hμ (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hs₀ : 0 < s := hs.1
  have hsμ : s < μ := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hs₁ : s < δ₁ := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hs₂ : s < δ₂ := lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt_le : s * Real.sqrt (μ ^ 2 - s ^ 2) ≤ s * μ :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨hμ.le, by nlinarith [sq_nonneg s]⟩) hs₀.le
  have hsμ_lt : s * μ < μ ^ 2 * τ / 2 := by
    have h1 := mul_lt_mul_of_pos_right hs₁ hμ
    dsimp only [δ₁] at h1
    rwa [div_mul_cancel₀ _ (by positivity : (2 * μ) ≠ 0) |> fun _ ↦
      show (μ ^ 2 * τ / (2 * μ)) * μ = μ ^ 2 * τ / 2 by field_simp] at h1
  have hnum : c ≤ μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2) := by
    dsimp only [c]; linarith
  have hs2_lt : s ^ 2 < c / (M + 1) := by
    have hsq := mul_self_lt_mul_self hs₀.le hs₂
    rw [← sq, ← sq, show δ₂ ^ 2 = c / (M + 1) by
      dsimp only [δ₂]; rw [Real.sq_sqrt (by positivity)]] at hsq
    exact hsq
  have hfrac : M + 1 < c / s ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hs₀)]
    have := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hs2_lt
    linarith
  have hdiv_ge : c / s ^ 2 ≤ (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1) := by
    have hsqrt_div : Real.sqrt (μ ^ 2 / s ^ 2 - 1) = Real.sqrt (μ ^ 2 - s ^ 2) / s := by
      rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
        Real.sqrt_div (by nlinarith), Real.sqrt_sq hs₀.le]
    have hs_ne := hs₀.ne'
    rw [hsqrt_div, show (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 - s ^ 2) / s =
      (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / s ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg s)
  linarith [le_max_left B 0]

/-- Along a fixed retrograde time $\tau > 0$ ($\mu > 0$), $\theta(\tau; s) \to \tau$ as
$s \to 0^+$. -/
theorem flFlowTheta_tendsto_zero {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    Tendsto (fun s ↦ flFlowTheta μ s τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds τ) := by
  have h1 : Tendsto (fun s ↦ Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_arctan_arg_atTop hμ hτ)
  have h2 : Tendsto (fun s ↦ Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_sqrt_div_sq_sub_one_atTop hμ)
  have hlim : Tendsto (fun s ↦ flFlowTheta μ s τ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi + τ - Real.pi / 2 - Real.pi / 2)) :=
    (tendsto_const_nhds.sub h1).sub h2
  rwa [show Real.pi + τ - Real.pi / 2 - Real.pi / 2 = τ by ring] at hlim

/-- The limiting $r_0 = 0$ UL flowfield traces the partition line $\mathcal{P}$ whenever
$0 \le \tau$ and $\mu \tau \le 1$. -/
theorem ulFlow_zero_mem_partitionLine {μ τ : ℝ} (hμ : 0 < μ) (hτ₀ : 0 ≤ τ) (hτ₁ : μ * τ ≤ 1) :
    (ulFlowR μ 0 τ, ulFlowTheta τ) ∈ partitionLine μ := by
  rw [mem_partitionLine, ulFlowR_def, ulFlowTheta_def, zero_add]
  exact ⟨mul_nonneg hμ.le hτ₀, hτ₁, by field_simp⟩

/-- Complete bijective partition theorem (Lemma `\label{lem:FL_UL_boundary}`): for $\mu > 0$,
`flRegion μ` and `ulRegion μ` are disjoint and partition $\{p \in \mathcal{R} \mid 0 < p.1\}$,
each FL tributary stays in `flRegion μ` and hits each point of `flRegion μ \ focalLine μ`
uniquely, and each point of `ulRegion μ` is hit uniquely by the repaired UL flowfield. -/
theorem fullSolution_region_partition {μ : ℝ} (hμ : 0 < μ) :
    Disjoint (flRegion μ) (ulRegion μ) ∧
      {p ∈ stateSpace | 0 < p.1} = flRegion μ ∪ {p ∈ ulRegion μ | 0 < p.1} ∧
      (∀ s τ : ℝ, 0 < s → s < μ → 0 < τ → flFlowR μ s τ ≤ 1 →
        (flFlowR μ s τ, flFlowTheta μ s τ) ∉ ulRegion μ) ∧
      (∀ p ∈ flRegion μ \ focalLine μ,
        ∃! q : ℝ × ℝ, (0 < q.1 ∧ q.1 < μ ∧ 0 < q.2) ∧
          flFlowR μ q.1 q.2 = p.1 ∧ flFlowTheta μ q.1 q.2 = p.2) ∧
      (∀ p ∈ ulRegion μ,
        ∃! q : ℝ × ℝ, q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) Real.pi ∧
          ulFlowR μ q.1 q.2 = p.1 ∧ ulFlowTheta q.2 = p.2) := by
  refine ⟨disjoint_flRegion_ulRegion μ, stateSpace_diff_origin_eq_union hμ, ?_,
    fun p hp ↦ existsUnique_flFlow_of_mem_flRegion_diff_focalLine hμ hp,
    fun p hp ↦ existsUnique_ulFlow_of_mem_ulRegion hμ hp⟩
  intro s τ hs₀ hsμ hτ _ hp_ul
  exact not_le_of_gt (flFlow_above_partition hμ hs₀ hsμ hτ) hp_ul.2.2.2.1

/-! ### 2. FL Total Value Function, $C^1$ Inverse-Function Gradient, and HJI Verification -/

/-- Total min-max time-to-antipodal value function in the FL region:
$V_{\mathrm{FL}}(r, \theta) = \Phi(s^*) + \tau^* = \frac{\pi}{2} - \arcsin(s^* / \mu) + \tau^*$. -/
noncomputable def flTotalValue (μ r θ : ℝ) : ℝ :=
  flTerminalCost μ (flEntryPoint μ r θ) + flTransitTime μ r θ

theorem flTotalValue_def (μ r θ : ℝ) :
    flTotalValue μ r θ = flTerminalCost μ (flEntryPoint μ r θ) + flTransitTime μ r θ := rfl

@[simp, grind =] theorem flTotalValue_on_focalLine {μ r : ℝ} (hr₀ : 0 < r) (hrμ : r ≤ μ) :
    flTotalValue μ r Real.pi = flTerminalCost μ r := by
  rw [flTotalValue_def, flEntryPoint_on_focalLine hr₀ hrμ, flTransitTime_on_focalLine hrμ,
    add_zero]

/-- At $E = (\mu, \pi)$ ($\mu > 0$), `flTotalValue μ μ π = 0`. -/
theorem flTotalValue_antipodalPoint {μ : ℝ} (hμ : 0 < μ) :
    flTotalValue μ μ Real.pi = 0 := by
  rw [flTotalValue_on_focalLine hμ le_rfl, flTerminalCost_def, div_self hμ.ne', Real.arcsin_one,
    sub_self]

@[simp, grind =] theorem flTotalValue_flFlow {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ : 0 < τ) :
    flTotalValue μ (flFlowR μ s τ) (flFlowTheta μ s τ) = flTerminalCost μ s + τ := by
  obtain ⟨h1, h2⟩ := flEntryPoint_flFlow hμ hs₀ hsμ hτ
  rw [flTotalValue_def, h1, h2]

private noncomputable def flFlowMap (μ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (flFlowR μ q.1 q.2, flFlowTheta μ q.1 q.2)

private noncomputable def flFlowInv (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (flEntryPoint μ p.1 p.2, flTransitTime μ p.1 p.2)

private noncomputable def flFlowJacMap (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • fst ℝ ℝ ℝ + b • snd ℝ ℝ ℝ).prod (c • fst ℝ ℝ ℝ + d • snd ℝ ℝ ℝ)

private noncomputable def flFlowJacInv (a b c d Δ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((d / Δ) • fst ℝ ℝ ℝ + (-b / Δ) • snd ℝ ℝ ℝ).prod
    ((-c / Δ) • fst ℝ ℝ ℝ + (a / Δ) • snd ℝ ℝ ℝ)

private noncomputable def flFlowJacCLE {a b c d Δ : ℝ} (hΔ : a * d - b * c = Δ) (hΔ₀ : Δ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (flFlowJacMap a b c d) (flFlowJacInv a b c d Δ)
    (fun ⟨x, y⟩ ↦ by
      ext
      · simp only [flFlowJacMap, flFlowJacInv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, coe_fst', coe_snd', smul_eq_mul]
        field_simp; linear_combination x * hΔ
      · simp only [flFlowJacMap, flFlowJacInv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, coe_fst', coe_snd', smul_eq_mul]
        field_simp; linear_combination y * hΔ)
    (fun ⟨x, y⟩ ↦ by
      ext
      · simp only [flFlowJacMap, flFlowJacInv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, coe_fst', coe_snd', smul_eq_mul]
        field_simp; linear_combination x * hΔ
      · simp only [flFlowJacMap, flFlowJacInv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, coe_fst', coe_snd', smul_eq_mul]
        field_simp; linear_combination y * hΔ)

private lemma flFlowJacCLE_apply {a b c d Δ : ℝ} (hΔ : a * d - b * c = Δ) (hΔ₀ : Δ ≠ 0)
    (v : ℝ × ℝ) :
    flFlowJacCLE hΔ hΔ₀ v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  ext <;> simp [flFlowJacCLE, flFlowJacMap, coe_fst', coe_snd']

private lemma flFlowR_radicand_nonneg {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (τ : ℝ) :
    0 ≤ s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2 := by
  have hsq : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hμ_ne := hμ.ne'
  rw [show s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2 =
      (s ^ 2 / μ) ^ 2 + (μ * τ - (s / μ) * Real.sqrt (μ ^ 2 - s ^ 2)) ^ 2 by
      field_simp; linear_combination -s ^ 2 * hsq]
  positivity

private lemma contDiffAt_sqrt_mu_sq_sub_fst (μ s τ : ℝ) (hsμ : s < μ) (hs₀ : 0 < s) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (μ ^ 2 - q.1 ^ 2)) (s, τ) := by
  have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
  exact (((contDiffAt_const (c := μ ^ 2)).sub (contDiffAt_fst.pow 2)).sqrt hsub)

private lemma hasFDerivAt_sqrt_mu_sq_sub_fst (μ s τ : ℝ) (hs₀ : 0 < s) (hsμ : s < μ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (μ ^ 2 - q.1 ^ 2))
      ((-s / Real.sqrt (μ ^ 2 - s ^ 2)) • fst ℝ ℝ ℝ) (s, τ) := by
  set W := Real.sqrt (μ ^ 2 - s ^ 2)
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hW_ne : W ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hinner : HasFDerivAt (fun q : ℝ × ℝ ↦ μ ^ 2 - q.1 ^ 2) ((-2 * s) • fst ℝ ℝ ℝ) (s, τ) := by
    have h2 := (hasFDerivAt_pow 2 (x := s)).comp (s, τ)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine ((hasFDerivAt_const (μ ^ 2) (s, τ)).sub h2).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [sub_apply, zero_apply, comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      coe_fst', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine ((Real.hasDerivAt_sqrt hsub_pos.ne').comp_hasFDerivAt (s, τ) hinner).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
  simp only [smul_apply, coe_fst', smul_eq_mul]
  change 1 / (2 * W) * ((-2 * s) * dx) = -s / W * dx
  field_simp

private lemma flFlowR_prod_smooth_deriv {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    let W := Real.sqrt (μ ^ 2 - s ^ 2)
    let r := flFlowR μ s τ
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ flFlowR μ q.1 q.2) (s, τ) ∧
      HasFDerivAt (fun q : ℝ × ℝ ↦ flFlowR μ q.1 q.2)
        (((s * W + τ * (2 * s ^ 2 - μ ^ 2)) / (r * W)) • fst ℝ ℝ ℝ +
          ((μ ^ 2 * τ - s * W) / r) • snd ℝ ℝ ℝ) (s, τ) := by
  intro W r
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hW_ne : W ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hW_sq : W ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
  have hr_pos : 0 < r := flFlowR_pos hμ hs₀ hsμ τ
  have hr_sq : s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2 = r ^ 2 := by
    dsimp only [r, W]
    rw [flFlowR_def, Real.sq_sqrt (flFlowR_radicand_nonneg hμ hs₀ hsμ τ)]
  have hrad_ne : s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2 ≠ 0 := by
    rw [hr_sq]; exact (pow_pos hr_pos 2).ne'
  have hW_cd := contDiffAt_sqrt_mu_sq_sub_fst μ s τ hsμ hs₀
  have hrad_cd : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ ↦ q.1 ^ 2 - 2 * q.2 * q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2) + μ ^ 2 * q.2 ^ 2)
      (s, τ) :=
    ((contDiffAt_fst.pow 2).sub
      ((((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).mul hW_cd))).add
        (contDiffAt_const.mul (contDiffAt_snd.pow 2))
  have hW_fd := hasFDerivAt_sqrt_mu_sq_sub_fst μ s τ hs₀ hsμ
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, τ))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, τ))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * s) • fst ℝ ℝ ℝ) (s, τ) := by
    refine ((hasFDerivAt_pow 2 (x := s)).comp (s, τ) hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, coe_fst', smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h2a : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.2 * q.1)
      ((2 * τ) • fst ℝ ℝ ℝ + (2 * s) • snd ℝ ℝ ℝ) (s, τ) := by
    refine ((hsnd.const_mul 2).fun_mul hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.2 * q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2))
      ((2 * τ * (W - s ^ 2 / W)) • fst ℝ ℝ ℝ + (2 * s * W) • snd ℝ ℝ ℝ) (s, τ) := by
    refine (h2a.fun_mul hW_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    change 2 * τ * s * (-s / W * dx) + W * (2 * τ * dx + 2 * s * dy) =
      2 * τ * (W - s ^ 2 / W) * dx + 2 * s * W * dy
    ring
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ μ ^ 2 * q.2 ^ 2) ((2 * μ ^ 2 * τ) • snd ℝ ℝ ℝ) (s, τ) := by
    refine (((hasFDerivAt_pow 2 (x := τ)).comp (s, τ) hsnd).const_mul (μ ^ 2)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, coe_snd', smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hrad_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ q.1 ^ 2 - 2 * q.2 * q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2) + μ ^ 2 * q.2 ^ 2)
      ((2 * (s * W + τ * (2 * s ^ 2 - μ ^ 2)) / W) • fst ℝ ℝ ℝ +
        (2 * (μ ^ 2 * τ - s * W)) • snd ℝ ℝ ℝ) (s, τ) := by
    refine ((h1.fun_sub h2).fun_add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    field_simp; ring_nf; simp only [hW_sq]; ring
  have hsqrt_fd := (Real.hasDerivAt_sqrt hrad_ne).comp_hasFDerivAt (s, τ) hrad_fd
  refine ⟨?_, ?_⟩
  · simp_rw [flFlowR_def]; exact hrad_cd.sqrt hrad_ne
  · simp_rw [flFlowR_def]
    refine hsqrt_fd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    have hsqrt_r : Real.sqrt (s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2) = r := by
      dsimp only [r, W]; rw [flFlowR_def]
    rw [hsqrt_r]
    have hr_ne := hr_pos.ne'; field_simp

private lemma flFlowTheta_prod_smooth_deriv {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    let W := Real.sqrt (μ ^ 2 - s ^ 2)
    let r := flFlowR μ s τ
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ flFlowTheta μ q.1 q.2) (s, τ) ∧
      HasFDerivAt (fun q : ℝ × ℝ ↦ flFlowTheta μ q.1 q.2)
        ((μ ^ 2 * τ ^ 2 / (r ^ 2 * W)) • fst ℝ ℝ ℝ +
          ((r ^ 2 - s ^ 2) / r ^ 2) • snd ℝ ℝ ℝ) (s, τ) := by
  intro W r
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hW_ne : W ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hW_sq : W ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
  have hr_pos : 0 < r := flFlowR_pos hμ hs₀ hsμ τ
  have hr_ne := hr_pos.ne'
  have hs_ne := hs₀.ne'
  have hμ_ne := hμ.ne'
  have hr2 : r ^ 2 = s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2 := by
    dsimp only [r, W]
    rw [flFlowR_def, Real.sq_sqrt (flFlowR_radicand_nonneg hμ hs₀ hsμ τ)]
  let altTheta : ℝ × ℝ → ℝ := fun q ↦
    Real.pi + q.2 -
      Real.arctan ((μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) / q.1 ^ 2) -
      Real.arctan (Real.sqrt (μ ^ 2 - q.1 ^ 2) / q.1)
  have hev : (fun q : ℝ × ℝ ↦ flFlowTheta μ q.1 q.2) =ᶠ[nhds (s, τ)] altTheta := by
    have hmem : {q : ℝ × ℝ | 0 < q.1} ∈ nhds (s, τ) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hs₀
    filter_upwards [hmem] with q hq
    have hq_pos : 0 < q.1 := hq
    have hq_ne := hq_pos.ne'
    have hsub_q : μ ^ 2 / q.1 ^ 2 - 1 = (μ ^ 2 - q.1 ^ 2) / q.1 ^ 2 := by field_simp
    have hsq_root : Real.sqrt (μ ^ 2 / q.1 ^ 2 - 1) = Real.sqrt (μ ^ 2 - q.1 ^ 2) / q.1 := by
      rw [hsub_q, Real.sqrt_div' _ (sq_nonneg q.1), Real.sqrt_sq hq_pos.le]
    have hu_q : (μ ^ 2 / q.1 ^ 2) * q.2 - Real.sqrt (μ ^ 2 / q.1 ^ 2 - 1) =
        (μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) / q.1 ^ 2 := by
      rw [hsq_root]; field_simp
    dsimp only [altTheta]; rw [flFlowTheta_def, hu_q, hsq_root]
  have hW_cd := contDiffAt_sqrt_mu_sq_sub_fst μ s τ hsμ hs₀
  have ha_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (μ ^ 2 - q.1 ^ 2) / q.1) (s, τ) :=
    hW_cd.div contDiffAt_fst hs_ne
  have hu_cd : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ ↦ (μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) / q.1 ^ 2) (s, τ) :=
    ((contDiffAt_const.mul contDiffAt_snd).sub (contDiffAt_fst.mul hW_cd)).div
      (contDiffAt_fst.pow 2) (pow_ne_zero 2 hs_ne)
  have halt_cd : ContDiffAt ℝ 1 altTheta (s, τ) :=
    (((contDiffAt_const.add contDiffAt_snd).sub hu_cd.arctan).sub ha_cd.arctan)
  have hW_fd := hasFDerivAt_sqrt_mu_sq_sub_fst μ s τ hs₀ hsμ
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, τ))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, τ))
  have ha_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (μ ^ 2 - q.1 ^ 2) / q.1)
      ((-μ ^ 2 / (s ^ 2 * W)) • fst ℝ ℝ ℝ) (s, τ) := by
    have hinv_s : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1⁻¹) ((-(s ^ 2)⁻¹) • fst ℝ ℝ ℝ) (s, τ) :=
      (hasDerivAt_inv hs_ne).comp_hasFDerivAt (s, τ) hfst
    have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (μ ^ 2 - q.1 ^ 2) * q.1⁻¹)
        ((-μ ^ 2 / (s ^ 2 * W)) • fst ℝ ℝ ℝ) (s, τ) := by
      refine (hW_fd.fun_mul hinv_s).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
      simp only [add_apply, smul_apply, coe_fst', smul_eq_mul]
      change W * ((-(s ^ 2)⁻¹) * dx) + s⁻¹ * ((-s / W) * dx) = (-μ ^ 2 / (s ^ 2 * W)) * dx
      field_simp; rw [hW_sq]; ring
    simpa only [div_eq_mul_inv] using hmul
  have harca_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.arctan (Real.sqrt (μ ^ 2 - q.1 ^ 2) / q.1))
      ((-1 / W) • fst ℝ ℝ ℝ) (s, τ) := by
    have h1a : 1 + (W / s) ^ 2 = μ ^ 2 / s ^ 2 := by
      rw [div_pow, hW_sq]; field_simp; ring
    refine ((Real.hasDerivAt_arctan (W / s)).comp_hasFDerivAt (s, τ) ha_fd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [smul_apply, coe_fst', smul_eq_mul]
    rw [h1a]; field_simp
  have hs2_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * s) • fst ℝ ℝ ℝ) (s, τ) := by
    refine ((hasFDerivAt_pow 2 (x := s)).comp (s, τ) hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, coe_fst', smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hnum_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2))
      (((2 * s ^ 2 - μ ^ 2) / W) • fst ℝ ℝ ℝ + (μ ^ 2) • snd ℝ ℝ ℝ) (s, τ) := by
    refine ((hsnd.const_mul (μ ^ 2)).fun_sub (hfst.fun_mul hW_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    change μ ^ 2 * dy - (s * ((-s / W) * dx) + W * dx) =
      ((2 * s ^ 2 - μ ^ 2) / W) * dx + μ ^ 2 * dy
    field_simp; rw [hW_sq]; ring
  have hu_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) / q.1 ^ 2)
      ((μ ^ 2 * (s - 2 * τ * W) / (s ^ 3 * W)) • fst ℝ ℝ ℝ + (μ ^ 2 / s ^ 2) • snd ℝ ℝ ℝ)
      (s, τ) := by
    have hinv_s2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 ^ 2)⁻¹)
        ((-(s ^ 2) ^ 2)⁻¹ • ((2 * s) • fst ℝ ℝ ℝ)) (s, τ) := by
      refine ((hasDerivAt_inv (pow_ne_zero 2 hs_ne)).comp_hasFDerivAt (s, τ) hs2_fd).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
      simp [coe_fst']
    have hmul : HasFDerivAt
        (fun q : ℝ × ℝ ↦ (μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) * (q.1 ^ 2)⁻¹)
        ((μ ^ 2 * (s - 2 * τ * W) / (s ^ 3 * W)) • fst ℝ ℝ ℝ + (μ ^ 2 / s ^ 2) • snd ℝ ℝ ℝ)
        (s, τ) := by
      refine (hnum_fd.fun_mul hinv_s2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
      simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
      have hW_eq : Real.sqrt (μ ^ 2 - s ^ 2) = W := rfl
      rw [hW_eq]
      field_simp; ring_nf; simp only [hW_sq]; ring
    simpa only [div_eq_mul_inv] using hmul
  have harcu_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ Real.arctan ((μ ^ 2 * q.2 - q.1 * Real.sqrt (μ ^ 2 - q.1 ^ 2)) / q.1 ^ 2))
      ((s * (s - 2 * τ * W) / (r ^ 2 * W)) • fst ℝ ℝ ℝ + (s ^ 2 / r ^ 2) • snd ℝ ℝ ℝ) (s, τ) := by
    have h1u : 1 + ((μ ^ 2 * τ - s * W) / s ^ 2) ^ 2 = (μ * r / s ^ 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, hr2]; field_simp; ring_nf; simp only [hW_sq]; ring
    refine ((Real.hasDerivAt_arctan ((μ ^ 2 * τ - s * W) / s ^ 2)).comp_hasFDerivAt
      (s, τ) hu_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    rw [h1u]; field_simp
  have halt_fd : HasFDerivAt altTheta
      ((μ ^ 2 * τ ^ 2 / (r ^ 2 * W)) • fst ℝ ℝ ℝ + ((r ^ 2 - s ^ 2) / r ^ 2) • snd ℝ ℝ ℝ)
      (s, τ) := by
    have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.pi + q.2) (snd ℝ ℝ ℝ) (s, τ) := by
      simpa using (hasFDerivAt_const Real.pi (s, τ)).fun_add hsnd
    refine ((hlin.fun_sub harcu_fd).fun_sub harca_fd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
    field_simp; rw [hr2]; ring
  exact ⟨halt_cd.congr_of_eventuallyEq hev, halt_fd.congr_of_eventuallyEq hev⟩

private lemma flFlowMap_hasStrictFDerivAt_and_inv {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s)
    (hsμ : s < μ) (hτ : 0 < τ) :
    let W := Real.sqrt (μ ^ 2 - s ^ 2)
    let r := flFlowR μ s τ
    let a := (s * W + τ * (2 * s ^ 2 - μ ^ 2)) / (r * W)
    let b := (μ ^ 2 * τ - s * W) / r
    let c := μ ^ 2 * τ ^ 2 / (r ^ 2 * W)
    let d := (r ^ 2 - s ^ 2) / r ^ 2
    let Δ := -2 * τ * W / r
    ∃ (hΔ : a * d - b * c = Δ) (hΔ₀ : Δ ≠ 0),
      HasStrictFDerivAt (flFlowInv μ)
        ((flFlowJacCLE hΔ hΔ₀).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (flFlowR μ s τ, flFlowTheta μ s τ) := by
  intro W r a b c d Δ
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hW_pos : 0 < W := Real.sqrt_pos.mpr hsub_pos
  have hW_ne := hW_pos.ne'
  have hW_sq : W ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
  have hr_pos : 0 < r := flFlowR_pos hμ hs₀ hsμ τ
  have hr_ne := hr_pos.ne'
  have hr2 : r ^ 2 = s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2 := by
    dsimp only [r, W]
    rw [flFlowR_def, Real.sq_sqrt (flFlowR_radicand_nonneg hμ hs₀ hsμ τ)]
  have hnum : (s * W + τ * (2 * s ^ 2 - μ ^ 2)) * (r ^ 2 - s ^ 2) -
      (μ ^ 2 * τ - s * W) * (μ ^ 2 * τ ^ 2) = -2 * τ * W ^ 2 * r ^ 2 := by
    rw [hr2]
    linear_combination (2 * μ ^ 2 * τ ^ 3 - 4 * s * τ ^ 2 * W) * hW_sq
  have hΔ : a * d - b * c = Δ := by
    dsimp only [a, b, c, d, Δ]; field_simp; linear_combination hnum
  have hΔ₀ : Δ ≠ 0 := by
    dsimp only [Δ]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hτ.ne') hW_ne) hr_ne
  obtain ⟨hr_cd, hr_fd⟩ := flFlowR_prod_smooth_deriv hμ hs₀ hsμ
  obtain ⟨hθ_cd, hθ_fd⟩ := flFlowTheta_prod_smooth_deriv hμ hs₀ hsμ
  have hmap_cd : ContDiffAt ℝ 1 (flFlowMap μ) (s, τ) := hr_cd.prodMk hθ_cd
  have hmap_fd : HasFDerivAt (flFlowMap μ)
      ((flFlowJacCLE hΔ hΔ₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s, τ) := by
    refine (hr_fd.prodMk hθ_fd).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    ext <;> simp [flFlowJacCLE, flFlowJacMap, coe_fst', coe_snd'] <;> ring
  have hmap_strict := hmap_cd.hasStrictFDerivAt hmap_fd one_ne_zero
  have hev_left : ∀ᶠ q in nhds (s, τ), flFlowInv μ (flFlowMap μ q) = q := by
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < μ ∧ 0 < q.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const continuous_snd))
    filter_upwards [hopen.mem_nhds ⟨hs₀, hsμ, hτ⟩] with q hq
    obtain ⟨h1, h2⟩ := flEntryPoint_flFlow hμ hq.1 hq.2.1 hq.2.2
    exact Prod.ext h1 h2
  exact ⟨hΔ, hΔ₀, hmap_strict.to_local_left_inverse hev_left⟩

/-- Exact Fréchet derivative (gradient) of `flTotalValue` on the FL tributary region:
at $(r, \theta) = (r(\tau; s), \theta(\tau; s))$ ($0 < s < \mu$, $\tau > 0$),
$\nabla_{(r, \theta)} V_{\mathrm{FL}}(r, \theta) = (\lambda_r(\tau; s), \nu(s))$. -/
theorem hasFDerivAt_flTotalValue {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ : 0 < τ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ flTotalValue μ p.1 p.2)
      (flFlowLambdaR μ s τ • fst ℝ ℝ ℝ + flNu μ s • snd ℝ ℝ ℝ)
      (flFlowR μ s τ, flFlowTheta μ s τ) := by
  set W := Real.sqrt (μ ^ 2 - s ^ 2)
  set r := flFlowR μ s τ
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hW_ne : W ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hW_sq : W ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
  have hr_ne := (flFlowR_pos hμ hs₀ hsμ τ).ne'
  have hr2 : r ^ 2 = s ^ 2 - 2 * τ * s * W + μ ^ 2 * τ ^ 2 := by
    dsimp only [r, W]
    rw [flFlowR_def, Real.sq_sqrt (flFlowR_radicand_nonneg hμ hs₀ hsμ τ)]
  obtain ⟨hΔ, hΔ₀, hinv⟩ := flFlowMap_hasStrictFDerivAt_and_inv hμ hs₀ hsμ hτ
  let h : ℝ × ℝ → ℝ := fun q ↦ flTerminalCost μ q.1 + q.2
  have hh_fd : HasFDerivAt h ((-1 / W) • fst ℝ ℝ ℝ + (1 : ℝ) • snd ℝ ℝ ℝ) (s, τ) := by
    have h1 : HasFDerivAt (flTerminalCost μ ∘ Prod.fst) ((-1 / W) • fst ℝ ℝ ℝ) (s, τ) :=
      ((hasDerivAt_flTerminalCost hμ hs₀ hsμ).comp_hasFDerivAt (s, τ)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
          simp only [smul_apply, coe_fst', smul_eq_mul, W])
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (snd ℝ ℝ ℝ) (s, τ) := hasFDerivAt_snd
    exact (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp)
  have hinv_eq : flFlowInv μ (flFlowR μ s τ, flFlowTheta μ s τ) = (s, τ) := by
    obtain ⟨h1, h2⟩ := flEntryPoint_flFlow hμ hs₀ hsμ hτ
    exact Prod.ext h1 h2
  have hh_fd' : HasFDerivAt h ((-1 / W) • fst ℝ ℝ ℝ + (1 : ℝ) • snd ℝ ℝ ℝ)
      (flFlowInv μ (flFlowR μ s τ, flFlowTheta μ s τ)) := hinv_eq.symm ▸ hh_fd
  have hcomp := hh_fd'.comp (flFlowR μ s τ, flFlowTheta μ s τ) hinv.hasFDerivAt
  have hlin : ((-1 / W) • fst ℝ ℝ ℝ + (1 : ℝ) • snd ℝ ℝ ℝ).comp
      ((flFlowJacCLE hΔ hΔ₀).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      flFlowLambdaR μ s τ • fst ℝ ℝ ℝ + flNu μ s • snd ℝ ℝ ℝ := by
    symm
    rw [(flFlowJacCLE hΔ hΔ₀).eq_comp_toContinuousLinearMap_symm]
    refine ContinuousLinearMap.ext fun ⟨ds, dτ⟩ ↦ ?_
    simp only [comp_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul, one_mul,
      ContinuousLinearEquiv.coe_coe, flFlowJacCLE_apply, flFlowLambdaR_def, flNu_def]
    have hsub_ne : μ ^ 2 - s ^ 2 ≠ 0 := hsub_pos.ne'
    have hr_ne' : r ≠ 0 := hr_ne
    have hds : (μ ^ 2 * τ - s * W) * (s * W + τ * (2 * s ^ 2 - μ ^ 2)) - s ^ 2 * μ ^ 2 * τ ^ 2 =
        -(μ ^ 2 - s ^ 2) * r ^ 2 := by
      rw [hr2]; linear_combination -s ^ 2 * hW_sq
    have hdτ : (μ ^ 2 * τ - s * W) ^ 2 - s ^ 2 * (r ^ 2 - s ^ 2) = (μ ^ 2 - s ^ 2) * r ^ 2 := by
      rw [hr2]; linear_combination s ^ 2 * hW_sq
    have hcoeff_ds :
        (μ ^ 2 * τ - s * W) / ((μ ^ 2 - s ^ 2) * r) *
            ((s * W + τ * (2 * s ^ 2 - μ ^ 2)) / (r * W)) +
          -(s ^ 2) / (μ ^ 2 - s ^ 2) * (μ ^ 2 * τ ^ 2 / (r ^ 2 * W)) = -1 / W := by
      rw [show (μ ^ 2 * τ - s * W) / ((μ ^ 2 - s ^ 2) * r) *
            ((s * W + τ * (2 * s ^ 2 - μ ^ 2)) / (r * W)) +
            -(s ^ 2) / (μ ^ 2 - s ^ 2) * (μ ^ 2 * τ ^ 2 / (r ^ 2 * W)) =
          ((μ ^ 2 * τ - s * W) * (s * W + τ * (2 * s ^ 2 - μ ^ 2)) - s ^ 2 * μ ^ 2 * τ ^ 2) /
            ((μ ^ 2 - s ^ 2) * r ^ 2 * W) by field_simp; ring,
        hds]
      field_simp
    have hcoeff_dτ :
        (μ ^ 2 * τ - s * W) / ((μ ^ 2 - s ^ 2) * r) * ((μ ^ 2 * τ - s * W) / r) +
          -(s ^ 2) / (μ ^ 2 - s ^ 2) * ((r ^ 2 - s ^ 2) / r ^ 2) = 1 := by
      rw [show (μ ^ 2 * τ - s * W) / ((μ ^ 2 - s ^ 2) * r) * ((μ ^ 2 * τ - s * W) / r) +
            -(s ^ 2) / (μ ^ 2 - s ^ 2) * ((r ^ 2 - s ^ 2) / r ^ 2) =
          ((μ ^ 2 * τ - s * W) ^ 2 - s ^ 2 * (r ^ 2 - s ^ 2)) / ((μ ^ 2 - s ^ 2) * r ^ 2) by
          field_simp; ring,
        hdτ]
      field_simp
    change (μ ^ 2 * τ - s * W) / ((μ ^ 2 - s ^ 2) * r) *
        ((s * W + τ * (2 * s ^ 2 - μ ^ 2)) / (r * W) * ds + (μ ^ 2 * τ - s * W) / r * dτ) +
        -(s ^ 2) / (μ ^ 2 - s ^ 2) *
          (μ ^ 2 * τ ^ 2 / (r ^ 2 * W) * ds + (r ^ 2 - s ^ 2) / r ^ 2 * dτ) =
      -1 / W * ds + dτ
    linear_combination ds * hcoeff_ds + dτ * hcoeff_dτ
  have hfun : (fun p : ℝ × ℝ ↦ flTotalValue μ p.1 p.2) = h ∘ flFlowInv μ := rfl
  rwa [hfun, ← hlin]

/-- Continuity of `flTotalValue` at every point $(r, \theta) \in \mathrm{flRegion}\,\mu \setminus
\mathcal{F}$ ($\mu > 0$). -/
theorem continuousAt_flTotalValue {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ flRegion μ \ focalLine μ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ flTotalValue μ p.1 p.2) (r, θ) := by
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2
    fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hp.2 ⟨hp.1.1, hrμ, hθ⟩
  have hfd := hasFDerivAt_flTotalValue hμ hs₀ hsμ hτ₀
  rw [hr_eq, hθ_eq] at hfd
  exact hfd.continuousAt

/-- HJI chain rule along any relative trajectory $(r, \theta)$: at any time $t$ where
$(r(t), \theta(t)) \in \mathrm{flRegion}\,\mu \setminus \mathcal{F}$,
$\frac{\mathrm{d}}{\mathrm{d}t}(V_{\mathrm{FL}}(r(t), \theta(t)) + t) =
\mathscr{H}_{\mathrm{minTime}}(\mu, r(t), \lambda_r^*(t), \nu^*(t), \psi(t), \omega(t))$. -/
theorem hasDerivAt_flTotalValue_along_traj {μ t₀ t₁ t : ℝ} {r θ ψ ω : ℝ → ℝ} (hμ : 0 < μ)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω) (ht : t ∈ Set.uIcc t₀ t₁)
    (hmem : (r t, θ t) ∈ flRegion μ \ focalLine μ) :
    let s := flEntryPoint μ (r t) (θ t)
    let τ := flTransitTime μ (r t) (θ t)
    HasDerivAt (fun u ↦ flTotalValue μ (r u) (θ u) + u)
      (minTimeHamiltonian μ (r t) (flFlowLambdaR μ s τ) (flNu μ s) (ψ t) (ω t)) t := by
  intro s τ
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hmem.1.1 hmem.1.2.2.1 hmem.1.2.2.2
    fun hrμ ↦ lt_of_le_of_ne hmem.1.2.2.2 fun hθ ↦ hmem.2 ⟨hmem.1.1, hrμ, hθ⟩
  have hfd := hasFDerivAt_flTotalValue hμ hs₀ hsμ hτ₀
  rw [hr_eq, hθ_eq] at hfd
  have hcomp := hfd.comp_hasDerivAt t ((htraj.hasDerivAt_r ht).prodMk (htraj.hasDerivAt_theta ht))
  refine (hcomp.fun_add (hasDerivAt_id' t)).congr_deriv ?_
  change (flFlowLambdaR μ s τ • fst ℝ ℝ ℝ + flNu μ s • snd ℝ ℝ ℝ)
      (rDot μ (ψ t), thetaDot μ (r t) (ψ t) (ω t)) + 1 =
    minTimeHamiltonian μ (r t) (flFlowLambdaR μ s τ) (flNu μ s) (ψ t) (ω t)
  simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
    minTimeHamiltonian_eq_pairing_add_one]

/-- HJI lower bound along FL tributaries: when $M$ plays $\omega \equiv 1$ along any trajectory
staying in $\mathrm{flRegion}\,\mu \setminus \mathcal{F}$ on $[t_0, t_1]$ ($t_0 \le t_1$),
$t \mapsto V_{\mathrm{FL}}(r(t), \theta(t)) + t$ is monotone nondecreasing (so $L$ cannot beat
$V_{\mathrm{FL}}(r(t_0), \theta(t_0))$). -/
theorem flTotalValue_add_time_monotone_of_omega_one {μ t₀ t₁ : ℝ} {r θ ψ : ℝ → ℝ} (hμ : 0 < μ)
    (ht : t₀ ≤ t₁) (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ (fun _ ↦ 1))
    (hmem : ∀ t ∈ Set.Icc t₀ t₁, (r t, θ t) ∈ flRegion μ \ focalLine μ) :
    MonotoneOn (fun t ↦ flTotalValue μ (r t) (θ t) + t) (Set.Icc t₀ t₁) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
  · intro t ht'
    exact (hasDerivAt_flTotalValue_along_traj hμ htraj (Set.uIcc_of_le ht ▸ ht')
      (hmem t ht')).continuousAt.continuousWithinAt
  · intro t ht'
    exact (hasDerivAt_flTotalValue_along_traj hμ htraj (Set.uIcc_of_le ht ▸ interior_subset ht')
      (hmem t (interior_subset ht'))).hasDerivWithinAt
  · intro t ht'
    have hp := hmem t (interior_subset ht')
    obtain ⟨hs₀, hsμ, hτ₀, hr_eq, _⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2
      fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hp.2 ⟨hp.1.1, hrμ, hθ⟩
    dsimp only at hr_eq
    set s := flEntryPoint μ (r t) (θ t)
    set τ := flTransitTime μ (r t) (θ t)
    have hprop := flFlowLambdaR_properties hμ hs₀ hsμ τ
    rw [hr_eq] at hprop
    have hge := minTimeHamiltonian_ge hμ.le (r t) (flFlowLambdaR μ s τ) (flNu μ s) (ψ t) 1
    rw [hprop.2.2.1, fl_saddle_denom hμ hs₀ hsμ] at hge
    have hzero : -μ * (μ / (μ ^ 2 - s ^ 2)) - flNu μ s * 1 + 1 = 0 := by
      rw [flNu_def]
      have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    linarith

/-- HJI upper bound along FL tributaries: when $L$ plays the equilibrium FL feedback heading
$\psi^*(t) = \mathrm{flFlowHeading}(\mu, s^*(r(t), \theta(t)), \tau^*(r(t), \theta(t)))$ along any
trajectory in $\mathrm{flRegion}\,\mu \setminus \mathcal{F}$ on $[t_0, t_1]$ ($t_0 \le t_1$),
$t \mapsto V_{\mathrm{FL}}(r(t), \theta(t)) + t$ is antitone against any $\omega(t) \in [-1, 1]$
(so $M$ cannot delay $L$ beyond $V_{\mathrm{FL}}(r(t_0), \theta(t_0))$). -/
theorem flTotalValue_add_time_antitone_of_equilibrium_psi {μ t₀ t₁ : ℝ} {r θ ω : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ
      (fun t ↦ flFlowHeading μ (flEntryPoint μ (r t) (θ t)) (flTransitTime μ (r t) (θ t))) ω)
    (hω : ∀ t ∈ Set.Icc t₀ t₁, ω t ∈ admissibleOmega)
    (hmem : ∀ t ∈ Set.Icc t₀ t₁, (r t, θ t) ∈ flRegion μ \ focalLine μ) :
    AntitoneOn (fun t ↦ flTotalValue μ (r t) (θ t) + t) (Set.Icc t₀ t₁) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
  · intro t ht'
    exact (hasDerivAt_flTotalValue_along_traj hμ htraj (Set.uIcc_of_le ht ▸ ht')
      (hmem t ht')).continuousAt.continuousWithinAt
  · intro t ht'
    exact (hasDerivAt_flTotalValue_along_traj hμ htraj (Set.uIcc_of_le ht ▸ interior_subset ht')
      (hmem t (interior_subset ht'))).hasDerivWithinAt
  · intro t ht'
    have hp := hmem t (interior_subset ht')
    obtain ⟨hs₀, hsμ, hτ₀, hr_eq, _⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2
      fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hp.2 ⟨hp.1.1, hrμ, hθ⟩
    dsimp only at hr_eq
    set s := flEntryPoint μ (r t) (θ t)
    set τ := flTransitTime μ (r t) (θ t)
    have hprop := flFlowLambdaR_properties hμ hs₀ hsμ τ
    have hsin := sin_flFlowHeading hμ hs₀ hsμ τ
    have hdenom_ne : (flFlowLambdaR μ s τ) ^ 2 + (flNu μ s) ^ 2 / (r t) ^ 2 ≠ 0 := by
      rw [← hr_eq]
      exact sq_add_div_sq_ne_zero (flFlowR_pos hμ hs₀ hsμ τ).ne' (Or.inr (flNu_neg hμ hs₀ hsμ).ne)
    have hcos_saddle : Real.cos (flFlowHeading μ s τ) =
        -(flFlowLambdaR μ s τ) /
          Real.sqrt ((flFlowLambdaR μ s τ) ^ 2 + (flNu μ s) ^ 2 / (r t) ^ 2) := by
      rw [← hr_eq, hprop.2.2.1, hprop.2.2.2.1]
    have hsin_saddle : Real.sin (flFlowHeading μ s τ) =
        -(flNu μ s) /
          (r t * Real.sqrt ((flFlowLambdaR μ s τ) ^ 2 + (flNu μ s) ^ 2 / (r t) ^ 2)) := by
      rw [← hr_eq, hprop.2.2.1, hsin, flTribSinPsi_def, fl_saddle_denom hμ hs₀ hsμ, flNu_def]
      have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
      have hrt_ne := (flFlowR_pos hμ hs₀ hsμ τ).ne'
      field_simp
    have hsaddle := (minTimeHamiltonian_saddle_one (ψ := 0) hμ.le (flNu_neg hμ hs₀ hsμ).le
      hdenom_ne hcos_saddle hsin_saddle (hω t (interior_subset ht'))).1
    have hzero : minTimeHamiltonian μ (r t) (flFlowLambdaR μ s τ) (flNu μ s)
        (flFlowHeading μ s τ) 1 = 0 := by
      rw [minTimeHamiltonian_at_saddle_one hdenom_ne hcos_saddle hsin_saddle μ,
        ← hr_eq, hprop.2.2.1, fl_saddle_denom hμ hs₀ hsμ, flNu_def]
      have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    linarith

/-- HJI constancy along equilibrium FL tributary trajectories: when both players adopt their
equilibrium strategies $(\psi^*, 1)$ in $\mathrm{flRegion}\,\mu \setminus \mathcal{F}$ on
$[t_0, t_1]$ ($t_0 \le t_1$), $t \mapsto V_{\mathrm{FL}}(r(t), \theta(t)) + t$ is constant on
$[t_0, t_1]$. -/
theorem flTotalValue_add_time_const_of_equilibrium {μ t₀ t₁ : ℝ} {r θ : ℝ → ℝ} (hμ : 0 < μ)
    (ht : t₀ ≤ t₁)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ
      (fun t ↦ flFlowHeading μ (flEntryPoint μ (r t) (θ t)) (flTransitTime μ (r t) (θ t)))
      (fun _ ↦ 1))
    (hmem : ∀ t ∈ Set.Icc t₀ t₁, (r t, θ t) ∈ flRegion μ \ focalLine μ) :
    ∀ t ∈ Set.Icc t₀ t₁, flTotalValue μ (r t) (θ t) + t = flTotalValue μ (r t₀) (θ t₀) + t₀ := by
  have hmono := flTotalValue_add_time_monotone_of_omega_one hμ ht htraj hmem
  have hanti := flTotalValue_add_time_antitone_of_equilibrium_psi hμ ht htraj
    (fun _ _ ↦ by rw [mem_admissibleOmega]; norm_num) hmem
  intro t ht'
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ht' ht'.1) (hmono ⟨le_rfl, ht⟩ ht' ht'.1)

/-- Strict value comparison $V_{\mathrm{FL}}(r, \theta) < V_{\mathrm{UL}}(r)$ throughout
`flRegion μ`: every FL trajectory reaches $E$ strictly faster than passing through the origin. -/
theorem flTotalValue_lt_ulTotalValue {μ r θ : ℝ} (hμ : 0 < μ) (hp : (r, θ) ∈ flRegion μ) :
    flTotalValue μ r θ < ulTotalValue μ r := by
  by_cases hfl : r ≤ μ ∧ θ = Real.pi
  · rw [hfl.2, flTotalValue_on_focalLine hp.1 hfl.1, flTerminalCost_def, ulTotalValue_def]
    have hlt : 0 < r / μ + Real.arcsin (r / μ) :=
      add_pos (div_pos hp.1 hμ) (Real.arcsin_pos.mpr (div_pos hp.1 hμ))
    linarith
  · have hflt : r ≤ μ → θ < Real.pi := fun hrμ ↦ lt_of_le_of_ne hp.2.2.2 fun hθ ↦ hfl ⟨hrμ, hθ⟩
    obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hp.1 hp.2.2.1 hp.2.2.2 hflt
    set s := flEntryPoint μ r θ
    set τ := flTransitTime μ r θ
    rw [flTotalValue_def, flTerminalCost_def, ulTotalValue_def]
    have hx_pos : 0 < s / μ := div_pos hs₀ hμ
    have hx_lt : s / μ < 1 := (div_lt_one hμ).mpr hsμ
    have harc_pos : 0 < Real.arcsin (s / μ) := Real.arcsin_pos.mpr hx_pos
    have harc_lt : Real.arcsin (s / μ) < Real.pi / 2 := by
      rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hx_lt le_rfl
    have hsin_lt : s / μ < Real.arcsin (s / μ) := by
      have := Real.sin_lt harc_pos
      rwa [Real.sin_arcsin (by linarith) hx_lt.le] at this
    have hτ_lt : τ < r / μ + s / μ := by
      have hsq_s : Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) < s := by
        rw [Real.sqrt_lt' hs₀]
        have : 0 < s ^ 4 / μ ^ 2 := div_pos (pow_pos hs₀ 4) (sq_pos_of_pos hμ)
        linarith
      rcases le_or_gt θ (flCaseThreshold μ r) with hcase1 | hcase2
      · obtain ⟨_, _, hτ_eq, _⟩ := flTransitTime_eq_tLCase1 hμ hp.1 hp.2.2.1 hp.2.2.2 hflt hcase1
        dsimp only at hτ_eq
        have hsq_r : Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) < r := by
          rw [Real.sqrt_lt' hp.1]
          have : 0 < s ^ 4 / μ ^ 2 := div_pos (pow_pos hs₀ 4) (sq_pos_of_pos hμ)
          linarith
        dsimp only [s, τ]; rw [hτ_eq, tLCase1_def]
        have hsum := mul_lt_mul_of_pos_left (add_lt_add hsq_r hsq_s) (one_div_pos.mpr hμ)
        linarith [show (1 / μ) * (r + s) = r / μ + s / μ by ring]
      · obtain ⟨_, _, _, _, hτ_eq, _⟩ :=
          flTransitTime_eq_tLCase2 hμ hp.1 hp.2.2.1 hp.2.2.2 hflt (not_le.mpr hcase2)
        dsimp only at hτ_eq
        dsimp only [s, τ]; rw [hτ_eq, tLCase2_def]
        have hsub :
            Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) - Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) < r + s := by
          linarith [Real.sqrt_nonneg (r ^ 2 - s ^ 4 / μ ^ 2), hp.1]
        have hsum := mul_lt_mul_of_pos_left hsub (one_div_pos.mpr hμ)
        linarith [show (1 / μ) * (r + s) = r / μ + s / μ by ring]
    linarith

/-! ### 3. Complete Piecewise Equilibrium Controls, Value Function, and Reachability -/

/-- Complete equilibrium relative heading $\psi^*(\mu, r, \theta)$:
`flHeading` on $\mathcal{F}$, `ulHeading` on $\theta \le r/\mu$, and `flFlowHeading` on FL
tributaries. -/
noncomputable def minTimeHeading (μ r θ : ℝ) : ℝ :=
  if r ≤ μ ∧ θ = Real.pi then flHeading μ r
  else if θ ≤ r / μ then ulHeading
  else flFlowHeading μ (flEntryPoint μ r θ) (flTransitTime μ r θ)

/-- Equilibrium heading cosine $\cos \psi^*(\mu, r, \theta)$. -/
noncomputable def minTimeCosPsi (μ r θ : ℝ) : ℝ := Real.cos (minTimeHeading μ r θ)

/-- Equilibrium heading sine $\sin \psi^*(\mu, r, \theta)$. -/
noncomputable def minTimeSinPsi (μ r θ : ℝ) : ℝ := Real.sin (minTimeHeading μ r θ)

/-- Complete equilibrium control $\omega^*(\mu, r, \theta)$ for $M$:
`some 1` for $\theta > r / \mu$, `some 0` for $\theta = 0$, and `none` (`undef.`) for
$0 < \theta \le r / \mu$. -/
noncomputable def minTimeOmega (μ r θ : ℝ) : Option ℝ :=
  if r / μ < θ then some 1
  else if θ = 0 then some 0
  else none

/-- Complete equilibrium Value function $t_f^*(\mu, r, \theta)$. -/
noncomputable def minTimeValue (μ r θ : ℝ) : ℝ :=
  if r ≤ μ ∧ θ = Real.pi then flTerminalCost μ r
  else if θ ≤ r / μ then ulTotalValue μ r
  else flTotalValue μ r θ

theorem minTimeHeading_def (μ r θ : ℝ) : minTimeHeading μ r θ =
    if r ≤ μ ∧ θ = Real.pi then flHeading μ r
    else if θ ≤ r / μ then ulHeading
    else flFlowHeading μ (flEntryPoint μ r θ) (flTransitTime μ r θ) := rfl

theorem minTimeCosPsi_def (μ r θ : ℝ) :
    minTimeCosPsi μ r θ = Real.cos (minTimeHeading μ r θ) := rfl

theorem minTimeSinPsi_def (μ r θ : ℝ) :
    minTimeSinPsi μ r θ = Real.sin (minTimeHeading μ r θ) := rfl

theorem minTimeOmega_def (μ r θ : ℝ) : minTimeOmega μ r θ =
    if r / μ < θ then some 1 else if θ = 0 then some 0 else none := rfl

theorem minTimeValue_def (μ r θ : ℝ) : minTimeValue μ r θ =
    if r ≤ μ ∧ θ = Real.pi then flTerminalCost μ r
    else if θ ≤ r / μ then ulTotalValue μ r
    else flTotalValue μ r θ := rfl

@[simp, grind =] theorem minTimeCosPsi_sq_add_sinPsi_sq (μ r θ : ℝ) :
    minTimeCosPsi μ r θ ^ 2 + minTimeSinPsi μ r θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- The equilibrium heading `minTimeHeading μ r θ` is admissible in $[-\pi, \pi]$ whenever
$\mu > 0$ and $r \ge 0$. -/
theorem minTimeHeading_mem_admissiblePsi {μ r θ : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r) :
    minTimeHeading μ r θ ∈ admissiblePsi := by
  rw [minTimeHeading_def]
  split_ifs
  · exact flHeading_mem_admissiblePsi hμ hr₀
  · exact ulHeading_mem_admissiblePsi
  · exact (flFlowHeading_mem_admissiblePsi μ _ _).2

/-- On the Focal Line ($0 \le r \le \mu$, $\theta = \pi$), `minTimeHeading`, `minTimeCosPsi`,
`minTimeSinPsi`, and `minTimeValue` match the Focal Line equilibrium branch. -/
theorem minTime_on_focalLine {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r) (hrμ : r ≤ μ) :
    minTimeHeading μ r Real.pi = flHeading μ r ∧
      minTimeCosPsi μ r Real.pi = Real.sqrt (1 - r ^ 2 / μ ^ 2) ∧
      minTimeSinPsi μ r Real.pi = r / μ ∧
      minTimeValue μ r Real.pi = flTerminalCost μ r := by
  have hif : r ≤ μ ∧ Real.pi = Real.pi := ⟨hrμ, rfl⟩
  refine ⟨ite_eq_left hif, ?_, ?_, ite_eq_left hif⟩
  · rw [minTimeCosPsi_def, minTimeHeading_def, ite_eq_left hif, cos_flHeading]
  · rw [minTimeSinPsi_def, minTimeHeading_def, ite_eq_left hif, sin_flHeading hμ hr₀ hrμ]

/-- On the UL region ($0 < \mu$, $(r, \theta) \in \mathrm{ulRegion}\,\mu$),
`minTimeHeading = π`, $(\cos\psi^*, \sin\psi^*) = (-1, 0)$, and
$t_f^* = \pi / 2 + r / \mu$. -/
theorem minTime_on_ulRegion {μ r θ : ℝ} (hμ : 0 < μ) (hp : (r, θ) ∈ ulRegion μ) :
    minTimeHeading μ r θ = ulHeading ∧
      minTimeCosPsi μ r θ = -1 ∧ minTimeSinPsi μ r θ = 0 ∧
      minTimeValue μ r θ = ulTotalValue μ r := by
  have hnot_fl : ¬ (r ≤ μ ∧ θ = Real.pi) := by
    rintro ⟨hrμ, rfl⟩
    have hdiv : r / μ ≤ 1 := (div_le_one hμ).mpr hrμ
    linarith [hp.2.2.2.1, Real.two_le_pi]
  have hle : θ ≤ r / μ := hp.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_left hle]
  · rw [minTimeCosPsi_def, minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_left hle,
      cos_ulHeading]
  · rw [minTimeSinPsi_def, minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_left hle,
      sin_ulHeading]
  · rw [minTimeValue_def, ite_eq_right hnot_fl, ite_eq_left hle]

/-- Exact $\cos\psi^*$ and $\sin\psi^*$ formulas in Case 1 on `flRegion μ \ focalLine μ`:
$\cos\psi^* = -\sqrt{1 - (s^*)^4 / (\mu^2 r^2)} \le 0$ and
$\sin\psi^* = (s^*)^2 / (\mu r)$. -/
theorem minTimeHeading_eq_case1_sign {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ flRegion μ \ focalLine μ) (hcase : IsFLCase1 μ r θ) :
    let s := flEntryPoint μ r θ
    minTimeHeading μ r θ = flFlowHeading μ s (flTransitTime μ r θ) ∧
      minTimeCosPsi μ r θ = -flTribCosPsiMag μ s r ∧
      minTimeSinPsi μ r θ = flTribSinPsi μ s r ∧
      minTimeValue μ r θ = flTerminalCost μ s + tLCase1 μ r s := by
  have hnot_fl : ¬ (r ≤ μ ∧ θ = Real.pi) := fun h ↦ hp.2 ⟨hp.1.1, h.1, h.2⟩
  have hnot_ul : ¬ (θ ≤ r / μ) := not_le.mpr hp.1.2.2.1
  have hflt : r ≤ μ → θ < Real.pi := fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hnot_fl ⟨hrμ, hθ⟩
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, _⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt
  obtain ⟨_, hge, htL, _⟩ := flTransitTime_eq_tLCase1 hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt hcase
  dsimp only at hr_eq
  have hh : minTimeHeading μ r θ = flFlowHeading μ (flEntryPoint μ r θ) (flTransitTime μ r θ) := by
    rw [minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_right hnot_ul]
  have hval : minTimeValue μ r θ = flTotalValue μ r θ := by
    rw [minTimeValue_def, ite_eq_right hnot_fl, ite_eq_right hnot_ul]
  have hcos := (cos_flFlowHeading hμ hs₀ hsμ (flTransitTime μ r θ)).2.2 hge
  have hsin := sin_flFlowHeading hμ hs₀ hsμ (flTransitTime μ r θ)
  rw [hr_eq] at hcos hsin
  refine ⟨hh, ?_, ?_, ?_⟩
  · rwa [minTimeCosPsi_def, hh]
  · rwa [minTimeSinPsi_def, hh]
  · rw [hval, flTotalValue_def, htL]

/-- Exact $\cos\psi^*$ and $\sin\psi^*$ formulas in Case 2 on `flRegion μ \ focalLine μ`:
$\cos\psi^* = +\sqrt{1 - (s^*)^4 / (\mu^2 r^2)} > 0$ and
$\sin\psi^* = (s^*)^2 / (\mu r)$. -/
theorem minTimeHeading_eq_case2_sign {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ flRegion μ \ focalLine μ) (hcase : ¬ IsFLCase1 μ r θ) :
    let s := flEntryPoint μ r θ
    minTimeHeading μ r θ = flFlowHeading μ s (flTransitTime μ r θ) ∧
      minTimeCosPsi μ r θ = flTribCosPsiMag μ s r ∧
      minTimeSinPsi μ r θ = flTribSinPsi μ s r ∧
      minTimeValue μ r θ = flTerminalCost μ s + tLCase2 μ r s := by
  have hnot_fl : ¬ (r ≤ μ ∧ θ = Real.pi) := fun h ↦ hp.2 ⟨hp.1.1, h.1, h.2⟩
  have hnot_ul : ¬ (θ ≤ r / μ) := not_le.mpr hp.1.2.2.1
  have hflt : r ≤ μ → θ < Real.pi := fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hnot_fl ⟨hrμ, hθ⟩
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, _⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt
  obtain ⟨_, _, _, hlt, htL, _⟩ :=
    flTransitTime_eq_tLCase2 hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt hcase
  dsimp only at hr_eq
  have hh : minTimeHeading μ r θ = flFlowHeading μ (flEntryPoint μ r θ) (flTransitTime μ r θ) := by
    rw [minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_right hnot_ul]
  have hval : minTimeValue μ r θ = flTotalValue μ r θ := by
    rw [minTimeValue_def, ite_eq_right hnot_fl, ite_eq_right hnot_ul]
  have hcos := (cos_flFlowHeading hμ hs₀ hsμ (flTransitTime μ r θ)).2.1 hlt.le
  have hsin := sin_flFlowHeading hμ hs₀ hsμ (flTransitTime μ r θ)
  rw [hr_eq] at hcos hsin
  refine ⟨hh, ?_, ?_, ?_⟩
  · rwa [minTimeCosPsi_def, hh]
  · rwa [minTimeSinPsi_def, hh]
  · rw [hval, flTotalValue_def, htL]

/-- Characterization of $M$'s equilibrium control `minTimeOmega`:
whenever `minTimeOmega μ r θ = some ω`, `ω ∈ admissibleOmega`, and `minTimeOmega μ r θ = none`
iff `0 < θ ∧ θ ≤ r / μ`. -/
theorem minTimeOmega_mem_admissibleOmega {μ r θ ω : ℝ}
    (h : minTimeOmega μ r θ = some ω) : ω ∈ admissibleOmega := by
  rw [minTimeOmega_def] at h
  split_ifs at h with h1 h2
  · cases h; rw [mem_admissibleOmega]; norm_num
  · cases h; rw [mem_admissibleOmega]; norm_num

theorem minTimeOmega_eq_none_iff (μ r θ : ℝ) :
    minTimeOmega μ r θ = none ↔ θ ≤ r / μ ∧ θ ≠ 0 := by
  rw [minTimeOmega_def]
  split_ifs with h1 h2
  · simp [not_le.mpr h1]
  · simp [h2]
  · simp [not_lt.mp h1, h2]

/-- On `subBarrierRegion μ` (`0 < μ`), the unguarded condition $\theta = \pi$ printed in the Focal
Line branch agrees verbatim with `minTimeValue μ r θ`. -/
theorem minTimeValue_eq_printed_on_subBarrierRegion {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ subBarrierRegion μ) :
    minTimeValue μ r θ =
      if θ = Real.pi then flTerminalCost μ r
      else if θ ≤ r / μ then ulTotalValue μ r
      else flTotalValue μ r θ := by
  rw [minTimeValue_def]
  by_cases hθ : θ = Real.pi
  · subst hθ
    have hrμ : r ≤ μ := le_mu_of_mem_subBarrierRegion_of_theta_eq_pi hμ hp
    rw [ite_eq_left ⟨hrμ, rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h ↦ hθ h.2), ite_eq_right hθ]

/-- Throughout `{p ∈ stateSpace | 0 < p.1}` ($0 < \mu$), $0 \le t_f^*(\mu, r, \theta) \le
\pi / 2 + r / \mu$. -/
theorem minTimeValue_nonneg_and_le_ulTotalValue {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ stateSpace) (hr₀ : 0 < r) :
    0 ≤ minTimeValue μ r θ ∧ minTimeValue μ r θ ≤ ulTotalValue μ r := by
  rcases lt_or_ge (r / μ) θ with hfl | hul
  · have hmem : (r, θ) ∈ flRegion μ := ⟨hr₀, hp.2.1, hfl, hp.2.2.2⟩
    by_cases hline : r ≤ μ ∧ θ = Real.pi
    · rw [hline.2, (minTime_on_focalLine hμ hr₀.le hline.1).2.2.2, flTerminalCost_def,
        ulTotalValue_def]
      have hle : Real.arcsin (r / μ) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (r / μ)
      refine ⟨by linarith, ?_⟩
      linarith [Real.arcsin_nonneg.mpr (div_nonneg hr₀.le hμ.le), div_nonneg hr₀.le hμ.le]
    · obtain ⟨hs₀, hsμ, hτ₀, _, _⟩ := flEntryPoint_spec hμ hr₀ hfl hp.2.2.2
        fun hrμ ↦ lt_of_le_of_ne hp.2.2.2 fun hθ ↦ hline ⟨hrμ, hθ⟩
      have hval : minTimeValue μ r θ = flTotalValue μ r θ := by
        rw [minTimeValue_def, ite_eq_right hline, ite_eq_right (not_le.mpr hfl)]
      rw [hval]
      refine ⟨?_, (flTotalValue_lt_ulTotalValue hμ hmem).le⟩
      rw [flTotalValue_def]
      exact add_nonneg (flTerminalCost_pos hμ hs₀.le hsμ).le hτ₀.le
  · have hmem : (r, θ) ∈ ulRegion μ := ⟨hp.1, hp.2.1, hp.2.2.1, hul, hp.2.2.2⟩
    rw [(minTime_on_ulRegion hμ hmem).2.2.2, ulTotalValue_def]
    exact ⟨add_nonneg (by positivity) (div_nonneg hp.1 hμ.le), le_rfl⟩

/-- Pointwise HJI PDE verification throughout `flRegion μ \ focalLine μ` ($0 < \mu$):
for $s = \mathrm{flEntryPoint}\,\mu\,r\,\theta$, $\tau = \mathrm{flTransitTime}\,\mu\,r\,\theta$,
the gradient $\nabla V_{\mathrm{FL}}(r, \theta) = (\lambda_r(\tau; s), \nu(s))$ satisfies the
Isaacs HJI equation $\min_\psi \max_\omega \mathscr{H}_{\mathrm{minTime}} = 0$ at
$(\psi^*, \omega^*) = (\mathrm{minTimeHeading}\,\mu\,r\,\theta, 1)$. -/
theorem minTime_hji_flRegion {μ r θ : ℝ} (hμ : 0 < μ)
    (hp : (r, θ) ∈ flRegion μ \ focalLine μ) :
    let s := flEntryPoint μ r θ
    let τ := flTransitTime μ r θ
    let lamR := flFlowLambdaR μ s τ
    let ν := flNu μ s
    HasFDerivAt (fun p : ℝ × ℝ ↦ minTimeValue μ p.1 p.2)
        (lamR • fst ℝ ℝ ℝ + ν • snd ℝ ℝ ℝ) (r, θ) ∧
      minTimeHamiltonian μ r lamR ν (minTimeHeading μ r θ) 1 = 0 ∧
      (∀ ω ∈ admissibleOmega,
        minTimeHamiltonian μ r lamR ν (minTimeHeading μ r θ) ω ≤ 0) ∧
      (∀ ψ : ℝ, 0 ≤ minTimeHamiltonian μ r lamR ν ψ 1) := by
  intro s τ lamR ν
  have hnot_fl : ¬ (r ≤ μ ∧ θ = Real.pi) := fun h ↦ hp.2 ⟨hp.1.1, h.1, h.2⟩
  have hnot_ul : ¬ (θ ≤ r / μ) := not_le.mpr hp.1.2.2.1
  have hflt : r ≤ μ → θ < Real.pi := fun hrμ ↦ lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hnot_fl ⟨hrμ, hθ⟩
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 hflt
  dsimp only at hs₀ hsμ hτ₀ hr_eq hθ_eq
  change 0 < s at hs₀; change s < μ at hsμ; change 0 < τ at hτ₀
  change flFlowR μ s τ = r at hr_eq; change flFlowTheta μ s τ = θ at hθ_eq
  have hfd_val : HasFDerivAt (fun p : ℝ × ℝ ↦ minTimeValue μ p.1 p.2)
      (lamR • fst ℝ ℝ ℝ + ν • snd ℝ ℝ ℝ) (r, θ) := by
    have hopen : {p : ℝ × ℝ | p.1 / μ < p.2 ∧ p.2 < Real.pi} ∪
        {p : ℝ × ℝ | μ < p.1 ∧ p.1 / μ < p.2} ∈ nhds (r, θ) := by
      have ho1 : IsOpen {p : ℝ × ℝ | p.1 / μ < p.2 ∧ p.2 < Real.pi} :=
        (isOpen_lt (continuous_fst.div_const μ) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      have ho2 : IsOpen {p : ℝ × ℝ | μ < p.1 ∧ p.1 / μ < p.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt (continuous_fst.div_const μ) continuous_snd)
      refine (ho1.union ho2).mem_nhds ?_
      rcases lt_or_ge μ r with hgt | hle
      · exact Or.inr ⟨hgt, hp.1.2.2.1⟩
      · exact Or.inl ⟨hp.1.2.2.1, hflt hle⟩
    have hev : (fun p : ℝ × ℝ ↦ minTimeValue μ p.1 p.2) =ᶠ[nhds (r, θ)]
        fun p : ℝ × ℝ ↦ flTotalValue μ p.1 p.2 := by
      filter_upwards [hopen] with p hp'
      have hnp : ¬ (p.1 ≤ μ ∧ p.2 = Real.pi) := by
        rintro ⟨hpμ, hpπ⟩
        rcases hp' with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
      have hnul : ¬ (p.2 ≤ p.1 / μ) := by
        rcases hp' with ⟨h, _⟩ | ⟨_, h⟩ <;> exact not_le.mpr h
      rw [minTimeValue_def, ite_eq_right hnp, ite_eq_right hnul]
    have hfd := hasFDerivAt_flTotalValue hμ hs₀ hsμ hτ₀
    rw [hr_eq, hθ_eq] at hfd
    exact hfd.congr_of_eventuallyEq hev
  have hh : minTimeHeading μ r θ = flFlowHeading μ s τ := by
    rw [minTimeHeading_def, ite_eq_right hnot_fl, ite_eq_right hnot_ul]
  have hprop := flFlowLambdaR_properties hμ hs₀ hsμ τ
  have hsin := sin_flFlowHeading hμ hs₀ hsμ τ
  have hdenom_ne : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0 := by
    dsimp only [lamR, ν]; rw [← hr_eq]
    exact sq_add_div_sq_ne_zero (flFlowR_pos hμ hs₀ hsμ τ).ne' (Or.inr (flNu_neg hμ hs₀ hsμ).ne)
  have hcos_saddle : Real.cos (flFlowHeading μ s τ) =
      -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) := by
    dsimp only [lamR, ν]; rw [← hr_eq, hprop.2.2.1, hprop.2.2.2.1]
  have hsin_saddle : Real.sin (flFlowHeading μ s τ) =
      -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)) := by
    dsimp only [lamR, ν]
    rw [← hr_eq, hprop.2.2.1, hsin, flTribSinPsi_def, fl_saddle_denom hμ hs₀ hsμ, flNu_def]
    have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
    have hrt_ne := (flFlowR_pos hμ hs₀ hsμ τ).ne'
    field_simp
  have hzero : minTimeHamiltonian μ r lamR ν (minTimeHeading μ r θ) 1 = 0 := by
    rw [hh, minTimeHamiltonian_at_saddle_one hdenom_ne hcos_saddle hsin_saddle μ]
    dsimp only [lamR, ν]
    rw [← hr_eq, hprop.2.2.1, fl_saddle_denom hμ hs₀ hsμ, flNu_def]
    have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  refine ⟨hfd_val, hzero, fun ω hω ↦ ?_, fun ψ ↦ ?_⟩
  · have hsaddle := (minTimeHamiltonian_saddle_one (ψ := 0) hμ.le (flNu_neg hμ hs₀ hsμ).le
      hdenom_ne hcos_saddle hsin_saddle hω).1
    dsimp only [lamR, ν] at hzero hsaddle ⊢
    rw [hh] at hzero ⊢; linarith
  · have hsaddle := (minTimeHamiltonian_saddle_one (ψ := ψ) (ω := 1) hμ.le
      (flNu_neg hμ hs₀ hsμ).le hdenom_ne hcos_saddle hsin_saddle
      (by rw [mem_admissibleOmega]; norm_num)).2
    dsimp only [lamR, ν] at hzero hsaddle ⊢
    rw [hh] at hzero; linarith

end Papers.arxiv_2401_14994

end
