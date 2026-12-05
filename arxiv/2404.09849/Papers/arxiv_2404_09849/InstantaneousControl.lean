module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2404_09849.ModelFormulation

/-!
# Instantaneous Control of Opinion Dynamics (`arXiv:2404.09849v1`, Section 3.2 & Appendix C)

This module formalizes Section 3.2 (*Instantaneous control*, `main.tex` lines 386–475) and
Appendix C (*Additional Examples of Instantaneous Control*, `main.tex` lines 796–835) of
Andrew Nugent, Susana N. Gomes, and Marie-Therese Wolfram,
*"Steering opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`), proved
under standard Lean axioms.

## Source correspondence

- `main.tex` lines 392–428: `degreeWeightedMean`,
  `reachesConsensusAt_iff_tendsto_degreeWeightedMean`, `instantaneousCost`,
  `hasDerivWithinAt_instantaneousCost`, `instantaneousControl`,
  `instantaneousControl_minimizes_control_term`, `exists_pos_instantaneousControl_of_ne`,
  `exists_offDiag_pos_instantaneousControl_of_ne`.
- `main.tex` lines 444–471: `maxTargetDist`,
  `maxTargetDist_le_one_add_abs`, `interactionPotential`, `networkEnergy`.
- `main.tex` lines 457–458, 823–835:
  `appendixCInitialOpinions`, `appendixCTarget`, `appendixCInitialNetwork`,
  `appendixCTarget_lt_degreeWeightedMean_of_isNetworkWeight`,
  `appendixC_weight_drift_eq_zero_for_all_speeds`, `appendixC_closedLoop_failure_for_all_speeds`.

## Formalization Notes

- `main.tex` equation `(19)` (line 417) omits `k_i^{\mathrm{out}} / k_i` from the interaction sum
  in `dV/dt`; `hasDerivWithinAt_instantaneousCost` gives the exact `instantaneousCostDeriv`,
  `instantaneousCostDeriv_eq_paper_of_outDegree_eq_inDegree` recovers equation `(19)` when
  `k_i^{\mathrm{out}} = k_i`, and `instantaneousCostDeriv_ne_balanced_example` witnesses their
  inequality on an asymmetric two-agent network.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Degree-Weighted Mean Opinion and Proposition 3.3 (`main.tex` lines 390–410) -/

/-- Out-degree-weighted mean opinion
`\bar{x} = (∑_{i=1}^N k_i^{\mathrm{out}} x_i) / (∑_{i=1}^N k_i^{\mathrm{out}})`
(`main.tex` equation `(16)`, line 392). -/
noncomputable def degreeWeightedMean {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, outDegree w i * x i) / ∑ i : Fin N, outDegree w i

theorem degreeWeightedMean_def {N : ℕ} (w : Fin N → Fin N → ℝ) :
    degreeWeightedMean w = fun x ↦
      (∑ i : Fin N, outDegree w i * x i) / ∑ i : Fin N, outDegree w i := by rfl

@[simp]
theorem degreeWeightedMean_apply {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    degreeWeightedMean w x =
      (∑ i : Fin N, outDegree w i * x i) / ∑ i : Fin N, outDegree w i := by rfl

/-- Because `\bar{x}` is an out-degree-weighted convex combination of `x_i`, the weighted
deviations `k_i^{\mathrm{out}} (x_i - \bar{x})` sum to zero (`main.tex` line 427). -/
theorem sum_outDegree_mul_sub_degreeWeightedMean_eq_zero {N : ℕ} [NeZero N]
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) (x : Fin N → ℝ) :
    (∑ i : Fin N, outDegree w i * (x i - degreeWeightedMean w x)) = 0 := by
  have hsum_ne : (∑ i : Fin N, outDegree w i) ≠ 0 := hw.sum_outDegree_pos.ne'
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, degreeWeightedMean_apply]
  rw [mul_div_cancel₀ _ hsum_ne, sub_self]

/-- The degree-weighted mean opinion `\bar{x}(t)` is bounded below by `x_m(t)`. -/
theorem minOpinion_le_degreeWeightedMean {N : ℕ} [NeZero N] {w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {t : ℝ} (hw : IsNetworkWeight (w t)) :
    minOpinion x t ≤ degreeWeightedMean (w t) (x t) := by
  rw [degreeWeightedMean_apply, le_div_iff₀ hw.sum_outDegree_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_comm (minOpinion x t) _ ▸ mul_le_mul_of_nonneg_left (minOpinion_le x t i)
      (hw.outDegree_pos i).le

/-- The degree-weighted mean opinion `\bar{x}(t)` is bounded above by `x^M(t)`. -/
theorem degreeWeightedMean_le_maxOpinion {N : ℕ} [NeZero N] {w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {t : ℝ} (hw : IsNetworkWeight (w t)) :
    degreeWeightedMean (w t) (x t) ≤ maxOpinion x t := by
  rw [degreeWeightedMean_apply, div_le_iff₀ hw.sum_outDegree_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_comm (maxOpinion x t) _ ▸ mul_le_mul_of_nonneg_left (le_maxOpinion x t i)
      (hw.outDegree_pos i).le

theorem degreeWeightedMean_mem_Icc {N : ℕ} [NeZero N] {w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {t : ℝ} (hw : IsNetworkWeight (w t)) :
    degreeWeightedMean (w t) (x t) ∈ Icc (minOpinion x t) (maxOpinion x t) :=
  ⟨minOpinion_le_degreeWeightedMean hw, degreeWeightedMean_le_maxOpinion hw⟩

/-- **Proposition 3.3 (`\label{Proposition: Sufficient to control mean}`,
`main.tex` lines 400–410)**:
If the population reaches consensus at `x^*` and `w(t)` is a valid network for all `t ≥ 0`, then
`\lim_{t → ∞} \bar{x}(t) = x^*` (and thus `\lim_{t → ∞} x_i(t) = \lim_{t → ∞} \bar{x}(t)` for all
`i ∈ Λ`). Proved via the squeeze theorem without assuming `\lim k_i^{\mathrm{out}}(t)` exists. -/
theorem tendsto_degreeWeightedMean_of_reachesConsensusAt {N : ℕ} [NeZero N]
    {w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ} {x_star : ℝ}
    (hw : ∀ t ≥ 0, IsNetworkWeight (w t)) (hcons : ReachesConsensusAt x x_star) :
    Tendsto (fun t ↦ degreeWeightedMean (w t) (x t)) atTop (𝓝 x_star) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Tendsto.minOpinion (reachesConsensusAt_iff.mp hcons))
    (Tendsto.maxOpinion (reachesConsensusAt_iff.mp hcons))
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ minOpinion_le_degreeWeightedMean (hw _ ht))
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ degreeWeightedMean_le_maxOpinion (hw _ ht))

/-- **Proposition 3.3 (equivalence form, `main.tex` lines 400–415)**:
When the population reaches consensus (`ReachesConsensus x`), reaching consensus at a target `x^*`
is equivalent to `\lim_{t → ∞} \bar{x}(t) = x^*`. -/
theorem reachesConsensusAt_iff_tendsto_degreeWeightedMean {N : ℕ} [NeZero N]
    {w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ} {x_star : ℝ}
    (hw : ∀ t ≥ 0, IsNetworkWeight (w t)) (hcons : ReachesConsensus x) :
    ReachesConsensusAt x x_star ↔
      Tendsto (fun t ↦ degreeWeightedMean (w t) (x t)) atTop (𝓝 x_star) := by
  refine ⟨tendsto_degreeWeightedMean_of_reachesConsensusAt hw, fun hmean ↦ ?_⟩
  obtain ⟨c, hc⟩ := reachesConsensus_iff.mp hcons
  rw [← tendsto_nhds_unique (tendsto_degreeWeightedMean_of_reachesConsensusAt hw
    (reachesConsensusAt_iff.mpr hc)) hmean]
  exact reachesConsensusAt_iff.mpr hc

/-! ### 2. Instantaneous Cost `V(t)` and its Time Derivative (`main.tex` lines 411–419) -/

/-- Instantaneous quadratic cost function `V(t) = \frac{1}{2}(\bar{x}(t) - x^*)^2`
(`\label{Eqn: Degree-weighted mean}`, `main.tex` line 413). -/
noncomputable def instantaneousCost {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) : ℝ := (1 / 2) * (degreeWeightedMean w x - x_star) ^ 2

theorem instantaneousCost_def {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    instantaneousCost w x = fun x_star ↦ (1 / 2) * (degreeWeightedMean w x - x_star) ^ 2 := by
  rfl

@[simp]
theorem instantaneousCost_apply {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) :
    instantaneousCost w x x_star = (1 / 2) * (degreeWeightedMean w x - x_star) ^ 2 := by rfl

theorem instantaneousCost_nonneg {N : ℕ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) :
    0 ≤ instantaneousCost w x x_star := by rw [instantaneousCost_apply]; positivity

theorem instantaneousCost_eq_zero_iff {N : ℕ} {w : Fin N → Fin N → ℝ} {x : Fin N → ℝ}
    {x_star : ℝ} : instantaneousCost w x x_star = 0 ↔ degreeWeightedMean w x = x_star := by
  rw [instantaneousCost_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; norm_num

/-- Controlling `V(t) → 0` as `t → ∞` is equivalent to controlling the population to consensus
at `x^*` once consensus is reached (`main.tex` lines 411–415). -/
theorem reachesConsensusAt_iff_tendsto_instantaneousCost {N : ℕ} [NeZero N]
    {w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ} {x_star : ℝ}
    (hw : ∀ t ≥ 0, IsNetworkWeight (w t)) (hcons : ReachesConsensus x) :
    ReachesConsensusAt x x_star ↔
      Tendsto (fun t ↦ instantaneousCost (w t) (x t) x_star) atTop (𝓝 0) := by
  rw [reachesConsensusAt_iff_tendsto_degreeWeightedMean hw hcons]
  refine ⟨fun h ↦ by simpa [instantaneousCost_apply] using
    ((h.sub_const x_star).pow 2).const_mul (1 / 2 : ℝ), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := reachesConsensus_iff.mp hcons
  have hc_mean :=
    tendsto_degreeWeightedMean_of_reachesConsensusAt hw (reachesConsensusAt_iff.mpr hc)
  have hzero : (1 / 2 : ℝ) * (c - x_star) ^ 2 = 0 := tendsto_nhds_unique (by
    simpa [instantaneousCost_apply] using
      ((hc_mean.sub_const x_star).pow 2).const_mul (1 / 2 : ℝ)) h
  have hc_eq : c = x_star := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rwa [← hc_eq]

/-- General time-derivative expression for `V(t) = \frac{1}{2}(\bar{x}(t) - x^*)^2`. -/
noncomputable def instantaneousCostDeriv {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) : ℝ :=
  ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) * ∑ i : Fin N, ∑ j : Fin N,
    ((outDegree w i / inDegree w i) * w i j * φ |x j - x i| * (x j - x i) +
      (x i - degreeWeightedMean w x) * f (u j i) (w j i))

theorem instantaneousCostDeriv_def {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    instantaneousCostDeriv φ f u w x = fun x_star ↦
      ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) *
        ∑ i : Fin N, ∑ j : Fin N, ((outDegree w i / inDegree w i) * w i j *
          φ |x j - x i| * (x j - x i) + (x i - degreeWeightedMean w x) * f (u j i) (w j i)) := by
  rfl

@[simp]
theorem instantaneousCostDeriv_apply {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) :
    instantaneousCostDeriv φ f u w x x_star =
      ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) *
        ∑ i : Fin N, ∑ j : Fin N, ((outDegree w i / inDegree w i) * w i j *
          φ |x j - x i| * (x j - x i) + (x i - degreeWeightedMean w x) * f (u j i) (w j i)) := by
  rfl

/-- Paper's equation `(19)` (`main.tex` line 417) for `dV/dt` in the degree-balanced case
`k_i^{\mathrm{out}} = k_i`. -/
noncomputable def instantaneousCostDerivBalanced {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) : ℝ :=
  ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) * ∑ i : Fin N, ∑ j : Fin N,
    (w i j * φ |x j - x i| * (x j - x i) + (x i - degreeWeightedMean w x) * f (u j i) (w j i))

theorem instantaneousCostDerivBalanced_def {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    instantaneousCostDerivBalanced φ f u w x = fun x_star ↦
      ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) *
        ∑ i : Fin N, ∑ j : Fin N, (w i j * φ |x j - x i| * (x j - x i) +
          (x i - degreeWeightedMean w x) * f (u j i) (w j i)) := by rfl

@[simp]
theorem instantaneousCostDerivBalanced_apply {N : ℕ} (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : Fin N → Fin N → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) :
    instantaneousCostDerivBalanced φ f u w x x_star =
      ((degreeWeightedMean w x - x_star) / ∑ i : Fin N, outDegree w i) *
        ∑ i : Fin N, ∑ j : Fin N, (w i j * φ |x j - x i| * (x j - x i) +
          (x i - degreeWeightedMean w x) * f (u j i) (w j i)) := by rfl

/-- When `k_i^{\mathrm{out}} = k_i` for all `i ∈ Λ`, `instantaneousCostDeriv` reduces to equation
`(19)` (`main.tex` line 417). -/
theorem instantaneousCostDeriv_eq_paper_of_outDegree_eq_inDegree {N : ℕ}
    (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (u : Fin N → Fin N → ℝ)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (hbal : ∀ i : Fin N, outDegree w i = inDegree w i) (x : Fin N → ℝ) (x_star : ℝ) :
    instantaneousCostDeriv φ f u w x x_star =
      instantaneousCostDerivBalanced φ f u w x x_star := by
  simp only [instantaneousCostDeriv_apply, instantaneousCostDerivBalanced_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hbal i, div_self (hw.inDegree_ne_zero i), one_mul]

/-- Explicit asymmetric two-agent `IsNetworkWeight` counterexample showing that equation `(19)`
(`main.tex` line 417) differs from the exact time derivative `instantaneousCostDeriv` when
`k_i^{\mathrm{out}} ≠ k_i`. -/
theorem instantaneousCostDeriv_ne_balanced_example :
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]
    let x : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let u : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ := memoryControl (quadRate 1) linearTarget
    IsNetworkWeight w ∧ IsBoundedOpinion x ∧
      instantaneousCostDeriv expInteraction f u w x 0 ≠
        instantaneousCostDerivBalanced expInteraction f u w x 0 := by
  intro w x u f
  have hmean : degreeWeightedMean w x = -1 / 6 := by
    simp [degreeWeightedMean_apply, outDegree_apply, Fin.sum_univ_two, w, x]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isNetworkWeight_iff]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w],
      fun i ↦ by fin_cases i <;> simp [w]⟩
  · rw [isBoundedOpinion_iff]; intro i
    fin_cases i <;> simp [x] <;> constructor <;> norm_num
  · rw [instantaneousCostDeriv_apply, instantaneousCostDerivBalanced_apply, hmean]
    simp [outDegree_apply, inDegree_apply, Fin.sum_univ_two, w, x, u, f,
      memoryControl_apply, quadRate_apply, expInteraction_apply]
    norm_num

/-- Exact quotient-rule differentiation of `V(t) = \frac{1}{2}(\bar{x}(t) - x^*)^2` along any
differentiable trajectory `(x, w)` satisfying `\dot{x}_i = opinionDrift φ (w t) (x t) i` and
`\dot{w}_{ji} = f(u_{ji}(t), w_{ji}(t))` (`main.tex` lines 415–418). -/
theorem hasDerivWithinAt_instantaneousCost {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ} {x_star t : ℝ} {s : Set ℝ}
    (hw : IsNetworkWeight (w t))
    (hx_deriv : ∀ i : Fin N,
      HasDerivWithinAt (fun r ↦ x r i) (opinionDrift φ (w t) (x t) i) s t)
    (hw_deriv : ∀ i j : Fin N,
      HasDerivWithinAt (fun r ↦ w r j i) (f (u t j i) (w t j i)) s t) :
    HasDerivWithinAt (fun r ↦ instantaneousCost (w r) (x r) x_star)
      (instantaneousCostDeriv φ f (u t) (w t) (x t) x_star) s t := by
  have hout : ∀ i : Fin N, HasDerivWithinAt (fun r ↦ outDegree (w r) i)
      (∑ j : Fin N, f (u t j i) (w t j i)) s t := fun i ↦ by
    simpa only [outDegree_apply] using
      HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hw_deriv i j
  have hnum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hout i).mul (hx_deriv i)
  have hS_ne : (∑ i : Fin N, outDegree (w t) i) ≠ 0 := hw.sum_outDegree_pos.ne'
  refine (((((hnum.div (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hout i)
      hS_ne).sub_const x_star).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ by simp [instantaneousCost_apply])
    (by simp [instantaneousCost_apply])).congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Nat.reduceSub, pow_one]
  set S : ℝ := ∑ i : Fin N, outDegree (w t) i
  set xbar : ℝ := degreeWeightedMean (w t) (x t)
  have hnum_eq : (∑ i : Fin N, outDegree (w t) i * x t i) = xbar * S := by
    dsimp [xbar, S]; rw [degreeWeightedMean_apply]; exact (div_mul_cancel₀ _ hS_ne).symm
  have hinner :
      (∑ i : Fin N, ((∑ j : Fin N, f (u t j i) (w t j i)) * x t i +
          outDegree (w t) i * opinionDrift φ (w t) (x t) i)) -
        xbar * (∑ i : Fin N, ∑ j : Fin N, f (u t j i) (w t j i)) =
      ∑ i : Fin N, ∑ j : Fin N, ((outDegree (w t) i / inDegree (w t) i) * w t i j *
          φ |x t j - x t i| * (x t j - x t i) + (x t i - xbar) * f (u t j i) (w t j i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [opinionDrift_apply, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [instantaneousCostDeriv_apply, ← hinner, hnum_eq,
    show (∑ i : Fin N, outDegree (w t) i) = S from rfl,
    show degreeWeightedMean (w t) (x t) = xbar from rfl]
  field_simp [hS_ne]; ring

/-! ### 3. Instantaneous Minimization Strategy (`main.tex` lines 419–428) -/

/-- Instantaneous control strategy
(`\label{Eqn: instantaneous minimusation of V control strategy}`, `main.tex` lines 420–426) for
controls `u_{ij} ∈ [-M, M]` when `f(u, w)` is non-decreasing in `u`. -/
noncomputable def instantaneousControl {N : ℕ} (M : ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) (_i j : Fin N) : ℝ :=
  let sgn := (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j)
  if 0 < sgn then M else if sgn < 0 then -M else 0

theorem instantaneousControl_def {N : ℕ} (M : ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) : instantaneousControl M w x x_star = fun _i j ↦
      if 0 < (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) then M
      else if (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) < 0 then -M
      else 0 := by rfl

@[simp]
theorem instantaneousControl_apply {N : ℕ} (M : ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) (i j : Fin N) : instantaneousControl M w x x_star i j =
      if 0 < (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) then M
      else if (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) < 0 then -M
      else 0 := by rfl

theorem instantaneousControl_mem_Icc {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (x_star : ℝ) (i j : Fin N) :
    instantaneousControl M w x x_star i j ∈ Icc (-M) M := by
  rw [instantaneousControl_apply]; split_ifs <;> constructor <;> linarith

theorem instantaneousControl_of_pos {N : ℕ} (M : ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) (i j : Fin N)
    (h : 0 < (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j)) :
    instantaneousControl M w x x_star i j = M := by
  rw [instantaneousControl_apply, ite_eq_left h]

theorem instantaneousControl_of_neg {N : ℕ} (M : ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (x_star : ℝ) (i j : Fin N)
    (h : (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) < 0) :
    instantaneousControl M w x x_star i j = -M := by
  rw [instantaneousControl_apply, ite_eq_right (not_lt_of_gt h), ite_eq_left h]

/-- Pointwise minimization of `(x_j - \bar{x})(\bar{x} - x^*) f(u_{ij}, w_{ij})` over
`u_{ij} ∈ [-M, M]` by `instantaneousControl` whenever `u ↦ f(u, w_{ij})` is monotone on
`[-M, M]` (`main.tex` lines 419–426). -/
theorem instantaneousControl_minimizes_control_term {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ → ℝ} (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (x_star : ℝ) (i j : Fin N)
    (hf_mono : MonotoneOn (fun u ↦ f u (w i j)) (Icc (-M) M))
    {u : ℝ} (hu : u ∈ Icc (-M) M) :
    (degreeWeightedMean w x - x_star) * (x j - degreeWeightedMean w x) *
        f (instantaneousControl M w x x_star i j) (w i j) ≤
      (degreeWeightedMean w x - x_star) * (x j - degreeWeightedMean w x) * f u (w i j) := by
  set sgn := (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j)
  rw [show (degreeWeightedMean w x - x_star) * (x j - degreeWeightedMean w x) = -sgn by
    dsimp [sgn]; ring]
  by_cases hpos : 0 < sgn
  · rw [instantaneousControl_of_pos M w x x_star i j hpos]
    nlinarith [hf_mono hu ⟨by linarith, le_rfl⟩ hu.2]
  · by_cases hneg : sgn < 0
    · rw [instantaneousControl_of_neg M w x x_star i j hneg]
      nlinarith [hf_mono ⟨le_rfl, by linarith⟩ hu hu.1]
    · rw [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]; simp

/-- **Convex-combination sign property (`main.tex` line 427)**:
Whenever `\bar{x} ≠ x^*` and the opinion profile is non-constant, there exists `j ∈ Λ` with
`(\bar{x} - x^*)(\bar{x} - x_j) > 0`, so `instantaneousControl M w x x_star i j = M` for all
`i ∈ Λ`. -/
theorem exists_pos_instantaneousControl_of_ne {N : ℕ} [NeZero N] (M : ℝ)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) {x : Fin N → ℝ} {x_star : ℝ}
    (hne_star : degreeWeightedMean w x ≠ x_star)
    (hnonconst : ∃ i₁ i₂ : Fin N, x i₁ < x i₂) :
    ∃ j : Fin N,
      0 < (degreeWeightedMean w x - x_star) * (degreeWeightedMean w x - x j) ∧
        ∀ i : Fin N, instantaneousControl M w x x_star i j = M := by
  obtain ⟨i₁, i₂, hi₁₂⟩ := hnonconst
  have hsum_zero := sum_outDegree_mul_sub_degreeWeightedMean_eq_zero hw x
  rcases lt_or_gt_of_ne hne_star with hlt | hgt
  · have ⟨j, hj⟩ : ∃ j : Fin N, degreeWeightedMean w x < x j := by
      by_contra hall
      have hle : ∀ j : Fin N, x j ≤ degreeWeightedMean w x :=
        fun j ↦ not_lt.mp (not_exists.mp hall j)
      linarith [(Finset.sum_lt_sum (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (hw.outDegree_pos j).le (sub_nonpos.mpr (hle j)))
        ⟨i₁, Finset.mem_univ _, mul_neg_of_pos_of_neg (hw.outDegree_pos i₁)
          (sub_neg.mpr (hi₁₂.trans_le (hle i₂)))⟩).trans_eq
        (by simp : (∑ _ : Fin N, (0 : ℝ)) = 0)]
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hj)
    exact ⟨j, hp, fun i ↦ instantaneousControl_of_pos M w x x_star i j hp⟩
  · have ⟨j, hj⟩ : ∃ j : Fin N, x j < degreeWeightedMean w x := by
      by_contra hall
      have hge : ∀ j : Fin N, degreeWeightedMean w x ≤ x j :=
        fun j ↦ not_lt.mp (not_exists.mp hall j)
      linarith [Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw.outDegree_pos j).le
          (sub_nonneg.mpr (hge j)))
        ⟨i₂, Finset.mem_univ _, mul_pos (hw.outDegree_pos i₂)
          (sub_pos.mpr ((hge i₁).trans_lt hi₁₂))⟩]
    have hp := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hj)
    exact ⟨j, hp, fun i ↦ instantaneousControl_of_pos M w x x_star i j hp⟩

/-- **At least `N - 1` off-diagonal edges receive `+M` (`main.tex` line 427)**:
Whenever `\bar{x} ≠ x^*` and opinions are non-constant, there exists `j : Fin N` such that all
`N - 1` off-diagonal incoming edges `(i, j)` (`i ≠ j`) satisfy
`instantaneousControl M w x x_star i j = M`. -/
theorem exists_offDiag_pos_instantaneousControl_of_ne {N : ℕ} [NeZero N] (M : ℝ)
    {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w) {x : Fin N → ℝ} {x_star : ℝ}
    (hne_star : degreeWeightedMean w x ≠ x_star)
    (hnonconst : ∃ i₁ i₂ : Fin N, x i₁ < x i₂) :
    ∃ j : Fin N,
      (Finset.univ.erase j).card = N - 1 ∧
      ∀ i : Fin N, i ≠ j → instantaneousControl M w x x_star i j = M := by
  obtain ⟨j, _, hj⟩ := exists_pos_instantaneousControl_of_ne M hw hne_star hnonconst
  exact ⟨j, by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin], fun i _ ↦ hj i⟩

/-! ### 4. Terminal Distance Bound and Fixed-Network Energy (`main.tex` lines 442–473) -/

/-- Maximum distance from the consensus target `d(x^*) = \max_{i ∈ Λ} |x_i(T) - x^*|`
(`main.tex` line 444), defaulting to `0` when `N = 0`. -/
def maxTargetDist {N : ℕ} (x : Fin N → ℝ) (x_star : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h (fun i ↦ |x i - x_star|)
  else 0

theorem maxTargetDist_def {N : ℕ} (x : Fin N → ℝ) : maxTargetDist x = fun x_star ↦
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      Finset.univ.sup' h (fun i ↦ |x i - x_star|)
    else 0 := by rfl

@[simp]
theorem maxTargetDist_apply {N : ℕ} (x : Fin N → ℝ) (x_star : ℝ) : maxTargetDist x x_star =
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      Finset.univ.sup' h (fun i ↦ |x i - x_star|)
    else 0 := by rfl

/-- For any valid opinion vector `x ∈ [-1, 1]^N`, the maximum distance from `x^*` cannot exceed
`1 + |x^*|` (`main.tex` line 446). -/
theorem maxTargetDist_le_one_add_abs {N : ℕ} {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    (x_star : ℝ) : maxTargetDist x x_star ≤ 1 + |x_star| := by
  by_cases h : (Finset.univ : Finset (Fin N)).Nonempty
  · rw [maxTargetDist_apply, dite_eq_left h]
    exact Finset.sup'_le h _ fun i _ ↦ (abs_sub _ _).trans
      (add_le_add (abs_le.mpr (isBoundedOpinion_iff.mp hx i)) le_rfl)
  · rw [maxTargetDist_apply, dite_eq_right h]; positivity

/-- Interaction potential `φ_pot(r) = ∫_0^r s φ(s) ds` (`main.tex` line 470). -/
noncomputable def interactionPotential (φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, s * φ s

theorem interactionPotential_def (φ : ℝ → ℝ) :
    interactionPotential φ = fun r ↦ ∫ s in (0 : ℝ)..r, s * φ s := by rfl

@[simp]
theorem interactionPotential_apply (φ : ℝ → ℝ) (r : ℝ) :
    interactionPotential φ r = ∫ s in (0 : ℝ)..r, s * φ s := by rfl

/-- Fixed-network energy functional `\mathcal{E}(t) = ∑_{i, j} w_{ij} φ_pot(|x_i(t) - x_j(t)|)`
(`main.tex` line 470). -/
noncomputable def networkEnergy {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, w i j * interactionPotential φ |x i - x j|

theorem networkEnergy_def {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) : networkEnergy φ w =
    fun x ↦ ∑ i : Fin N, ∑ j : Fin N, w i j * interactionPotential φ |x i - x j| := by rfl

@[simp]
theorem networkEnergy_apply {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    networkEnergy φ w x =
      ∑ i : Fin N, ∑ j : Fin N, w i j * interactionPotential φ |x i - x j| := by rfl

theorem interactionPotential_nonneg {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    0 ≤ interactionPotential φ r := by
  rw [interactionPotential_apply]
  exact intervalIntegral.integral_nonneg hr.1 fun s hs ↦
    mul_nonneg hs.1 (hφ.nonneg ⟨hs.1, hs.2.trans hr.2⟩)

theorem networkEnergy_nonneg {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    {x : Fin N → ℝ} (hx : IsBoundedOpinion x) : 0 ≤ networkEnergy φ w x := by
  rw [networkEnergy_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hw.nonneg i j) (interactionPotential_nonneg hφ ⟨abs_nonneg _, abs_le.mpr
      ⟨by linarith [(isBoundedOpinion_iff.mp hx i).1, (isBoundedOpinion_iff.mp hx j).2],
       by linarith [(isBoundedOpinion_iff.mp hx i).2, (isBoundedOpinion_iff.mp hx j).1]⟩⟩)

/-! ### 5. Appendix C Speed-Independent Failure Witness (`main.tex` lines 457–458, 823–835) -/

/-- Appendix C initial opinion vector `x(0) = (-0.85, -0.5, 0.9)` for `N = 3`
(`main.tex` line 823). -/
noncomputable def appendixCInitialOpinions : Fin 3 → ℝ := ![-17 / 20, -1 / 2, 9 / 10]

theorem appendixCInitialOpinions_def :
    appendixCInitialOpinions = ![-17 / 20, -1 / 2, 9 / 10] := by rfl

@[simp]
theorem appendixCInitialOpinions_apply (i : Fin 3) :
    appendixCInitialOpinions i = (![-17 / 20, -1 / 2, 9 / 10] : Fin 3 → ℝ) i := by rfl

/-- Appendix C consensus target `x^* = -0.8` (`main.tex` line 823). -/
noncomputable def appendixCTarget : ℝ := -4 / 5

theorem appendixCTarget_def : appendixCTarget = -4 / 5 := by rfl

/-- Appendix C initial network `w(0)` (`main.tex` lines 825–830):
`[[1, 1, 0], [1, 1, 0], [1, 1, 1]]`. -/
def appendixCInitialNetwork : Fin 3 → Fin 3 → ℝ := ![![1, 1, 0], ![1, 1, 0], ![1, 1, 1]]

theorem appendixCInitialNetwork_def :
    appendixCInitialNetwork = ![![1, 1, 0], ![1, 1, 0], ![1, 1, 1]] := by rfl

@[simp]
theorem appendixCInitialNetwork_apply (i j : Fin 3) : appendixCInitialNetwork i j =
    (![![1, 1, 0], ![1, 1, 0], ![1, 1, 1]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem isBoundedOpinion_appendixCInitialOpinions :
    IsBoundedOpinion appendixCInitialOpinions := by
  rw [isBoundedOpinion_iff]; intro i
  fin_cases i <;> simp <;> constructor <;> norm_num

theorem isOrderedOpinion_appendixCInitialOpinions :
    IsOrderedOpinion appendixCInitialOpinions := by
  rw [isOrderedOpinion_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

theorem isNetworkWeight_appendixCInitialNetwork :
    IsNetworkWeight appendixCInitialNetwork := by
  rw [isNetworkWeight_iff]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i ↦ by fin_cases i <;> simp⟩

theorem isAdmissibleInitial_appendixC :
    IsAdmissibleInitial expInteraction appendixCInitialOpinions appendixCTarget := by
  rw [isAdmissibleInitial_iff, isRChain_iff, rStar_expInteraction]
  refine ⟨isBoundedOpinion_appendixCInitialOpinions, isOrderedOpinion_appendixCInitialOpinions,
    ⟨(vecMin_le _ 0).trans (by simp [appendixCTarget_def]; norm_num),
      le_trans (by simp [appendixCTarget_def]; norm_num) (le_vecMax _ 2)⟩,
    by norm_num, fun i hi ↦ ?_⟩
  have hi2 : i < 2 := by omega
  interval_cases i <;> simp <;> norm_num

/-- At `appendixCInitialNetwork` and `appendixCInitialOpinions`, the degree-weighted mean opinion
is `\bar{x}(0) = -9/20 = -0.45 > -0.8 = x^*` (`main.tex` line 832). -/
theorem degreeWeightedMean_appendixC :
    degreeWeightedMean appendixCInitialNetwork appendixCInitialOpinions = -9 / 20 := by
  simp [degreeWeightedMean_apply, outDegree_apply, Fin.sum_univ_three]; norm_num

/-- **Unit-diagonal barrier on `\bar{x}` (`main.tex` lines 457–458, 832)**:
Unit self-weights force `1 ≤ k_i^{\mathrm{out}} ≤ 3`, so
`\bar{x} ≥ -9/20 > -4/5 = x^*` for every valid network at `appendixCInitialOpinions`. -/
theorem appendixCTarget_lt_degreeWeightedMean_of_isNetworkWeight
    {w : Fin 3 → Fin 3 → ℝ} (hw : IsNetworkWeight w) :
    -9 / 20 ≤ degreeWeightedMean w appendixCInitialOpinions ∧
      appendixCTarget < degreeWeightedMean w appendixCInitialOpinions := by
  have hsum_pos : 0 < outDegree w 0 + outDegree w 1 + outDegree w 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using hw.sum_outDegree_pos
  have hle : -9 / 20 ≤ degreeWeightedMean w appendixCInitialOpinions := by
    rw [degreeWeightedMean_apply, Fin.sum_univ_three, Fin.sum_univ_three, add_assoc,
      le_div_iff₀ hsum_pos]
    simp only [appendixCInitialOpinions_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith [hw.outDegree_pos 0, hw.outDegree_pos 1, hw.one_le_outDegree 2,
      show outDegree w 0 ≤ 3 from by simpa using hw.outDegree_le_card 0,
      show outDegree w 1 ≤ 3 from by simpa using hw.outDegree_le_card 1]
  exact ⟨hle, by rw [appendixCTarget_def]; linarith⟩

private lemma appendixC_drift_control_zero (S : ℝ) {x : Fin 3 → ℝ}
    (hstar : appendixCTarget < degreeWeightedMean appendixCInitialNetwork x)
    (h0 : x 0 < degreeWeightedMean appendixCInitialNetwork x)
    (h1 : x 1 < degreeWeightedMean appendixCInitialNetwork x)
    (h2 : degreeWeightedMean appendixCInitialNetwork x < x 2)
    {i j : Fin 3} (hij : i ≠ j) :
    memoryControl (quadRate S) linearTarget
      (instantaneousControl 1 appendixCInitialNetwork x appendixCTarget i j)
      (appendixCInitialNetwork i j) = 0 := by
  have hval : instantaneousControl 1 appendixCInitialNetwork x appendixCTarget i j =
      if j = 0 then 1 else if j = 1 then 1 else -1 := by
    fin_cases j <;> dsimp
    · exact instantaneousControl_of_pos 1 _ _ _ i 0 (mul_pos (sub_pos.mpr hstar) (sub_pos.mpr h0))
    · exact instantaneousControl_of_pos 1 _ _ _ i 1 (mul_pos (sub_pos.mpr hstar) (sub_pos.mpr h1))
    · exact instantaneousControl_of_neg 1 _ _ _ i 2
        (mul_neg_of_pos_of_neg (sub_pos.mpr hstar) (sub_neg.mpr h2))
  rw [hval]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | simp [memoryControl_apply, linearTarget_apply]

/-- **Speed-independent stationarity of `appendixCInitialNetwork` (`main.tex` lines 823–833)**:
At `t = 0`, `instantaneousControl 1` matches the steady state of `appendixCInitialNetwork`
(`w_{ij}(0) = ℓ(u_{ij}(0))`), so the controlled weight drift vanishes for all `i ≠ j` and all
`S ∈ ℝ`. -/
theorem appendixC_weight_drift_eq_zero_for_all_speeds (S : ℝ) (i j : Fin 3) (hij : i ≠ j) :
    memoryControl (quadRate S) linearTarget
      (instantaneousControl 1 appendixCInitialNetwork
        appendixCInitialOpinions appendixCTarget i j)
      (appendixCInitialNetwork i j) = 0 :=
  appendixC_drift_control_zero S
    (by rw [degreeWeightedMean_appendixC, appendixCTarget_def]; norm_num)
    (by rw [degreeWeightedMean_appendixC]; simp; norm_num)
    (by rw [degreeWeightedMean_appendixC]; simp; norm_num)
    (by rw [degreeWeightedMean_appendixC]; simp; norm_num) hij

private lemma appendixC_drift_0 (x : Fin 3 → ℝ) :
    opinionDrift expInteraction appendixCInitialNetwork x 0 =
      (1 / 2) * Real.exp (-|x 1 - x 0|) * (x 1 - x 0) := by
  simp [opinionDrift_apply, inDegree_apply, Fin.sum_univ_three, expInteraction_apply]; ring

private lemma appendixC_drift_1 (x : Fin 3 → ℝ) :
    opinionDrift expInteraction appendixCInitialNetwork x 1 =
      (1 / 2) * Real.exp (-|x 0 - x 1|) * (x 0 - x 1) := by
  simp [opinionDrift_apply, inDegree_apply, Fin.sum_univ_three, expInteraction_apply]; ring

private lemma appendixC_drift_2 (x : Fin 3 → ℝ) :
    opinionDrift expInteraction appendixCInitialNetwork x 2 =
      (1 / 3) * (Real.exp (-|x 0 - x 2|) * (x 0 - x 2) +
        Real.exp (-|x 1 - x 2|) * (x 1 - x 2)) := by
  simp only [opinionDrift_apply, inDegree_apply, Fin.sum_univ_three,
    appendixCInitialNetwork_apply, expInteraction_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_self, abs_zero, neg_zero, Real.exp_zero, mul_zero,
    add_zero, one_mul]; ring

private lemma appendixC_mean_eq (x : Fin 3 → ℝ) :
    degreeWeightedMean appendixCInitialNetwork x = (3 * (x 0 + x 1) + x 2) / 7 := by
  simp [degreeWeightedMean_apply, outDegree_apply, Fin.sum_univ_three]; ring

private lemma appendixC_hasDerivAt (t : ℝ) (ht : 0 ≤ t) (i : Fin 3) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    HasDerivAt (fun s ↦ opinionTrajectory expInteraction w appendixCInitialOpinions s i)
      (opinionDrift expInteraction appendixCInitialNetwork
        (opinionTrajectory expInteraction w appendixCInitialOpinions t) i) t :=
  hasDerivAt_opinionTrajectory isInteractionFunction_expInteraction
    (fun _ _ ↦ isNetworkWeight_appendixCInitialNetwork)
    (fun _ _ ↦ continuousOn_const) isBoundedOpinion_appendixCInitialOpinions ht i

private lemma appendixC_drift_2_ge (x : Fin 3 → ℝ) :
    -1 / 4 ≤ opinionDrift expInteraction appendixCInitialNetwork x 2 := by
  rw [appendixC_drift_2]
  have hb : ∀ y : ℝ, -Real.exp (-1) ≤ Real.exp (-|y|) * y := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (mul_nonneg (Real.exp_pos _).le hy)
    · rw [abs_of_nonpos hy, neg_neg]
      linarith [show (-y) * Real.exp y ≤ Real.exp (-1) by
        simpa using Real.mul_exp_neg_le_exp_neg_one (-y)]
  linarith [hb (x 0 - x 2), hb (x 1 - x 2), Real.exp_neg_one_lt_d9]

private lemma appendixC_x0_add_x1 (t : ℝ) (ht : 0 ≤ t) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    let x : ℝ → Fin 3 → ℝ := opinionTrajectory expInteraction w appendixCInitialOpinions
    x t 0 + x t 1 = -27 / 20 := by
  intro w x
  let g : ℝ → ℝ := fun s ↦ x s 0 + x s 1
  have hg : ∀ s ≥ 0, HasDerivAt g 0 s := fun s hs ↦ by
    have hsum := (appendixC_hasDerivAt s hs 0).add (appendixC_hasDerivAt s hs 1)
    rwa [show opinionDrift expInteraction appendixCInitialNetwork (x s) 0 +
      opinionDrift expInteraction appendixCInitialNetwork (x s) 1 = 0 by
      rw [appendixC_drift_0, appendixC_drift_1, abs_sub_comm (x s 0) (x s 1)]; ring] at hsum
  have hgc : ContinuousOn g (Icc 0 t) := fun s hs ↦ (hg s hs.1).continuousAt.continuousWithinAt
  have hgd : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt g 0 (interior (Icc 0 t)) s :=
    fun s hs ↦ (hg s (interior_subset hs).1).hasDerivWithinAt
  have hconst : g t = g 0 := le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hgc hgd (fun _ _ ↦ le_rfl)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hgc hgd (fun _ _ ↦ le_rfl)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  linarith [hconst, show g 0 = -27 / 20 by
    dsimp [g, x]; rw [opinionTrajectory_zero]; simp; norm_num]

private lemma appendixC_x0_le_x1 (t : ℝ) (ht : 0 ≤ t) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    let x : ℝ → Fin 3 → ℝ := opinionTrajectory expInteraction w appendixCInitialOpinions
    x t 0 ≤ x t 1 := by
  intro w x
  linarith [finite_barrier_le_zero (ι := Unit) (δ := 1) zero_lt_one
    (g := fun _ s ↦ x s 0 - x s 1) (t₁ := 0) (T := t)
    (fun _ s hs ↦ ((appendixC_hasDerivAt s hs.1 0).sub
      (appendixC_hasDerivAt s hs.1 1)).continuousAt.continuousWithinAt)
    (fun _ ↦ by dsimp [x]; rw [opinionTrajectory_zero]; simp; norm_num)
    (fun τ hτ _ _ _ _ ↦ ⟨_, by
      rw [appendixC_drift_0, appendixC_drift_1, abs_sub_comm (x τ 0) (x τ 1)]
      nlinarith [(Real.exp_pos (-|x τ 1 - x τ 0|)).le],
      ((appendixC_hasDerivAt τ hτ.1.le 0).sub
        (appendixC_hasDerivAt τ hτ.1.le 1)).hasDerivWithinAt⟩)
    t ⟨ht, le_rfl⟩ ()]

private lemma appendixC_x1_sub_x0_le (t : ℝ) (ht : 0 ≤ t) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    let x : ℝ → Fin 3 → ℝ := opinionTrajectory expInteraction w appendixCInitialOpinions
    x t 1 - x t 0 ≤ (7 / 20) * Real.exp (-(7 / 10 : ℝ) * t) := by
  intro w x
  let d : ℝ → ℝ := fun s ↦ x s 1 - x s 0
  let F : ℝ → ℝ := fun s ↦ d s * Real.exp ((7 / 10 : ℝ) * s)
  have hd0 : d 0 = 7 / 20 := by dsimp [d, x]; rw [opinionTrajectory_zero]; simp; norm_num
  have hd_deriv : ∀ s ≥ 0, HasDerivAt d (-Real.exp (-d s) * d s) s := fun s hs ↦ by
    have hsub := (appendixC_hasDerivAt s hs 1).sub (appendixC_hasDerivAt s hs 0)
    rwa [show opinionDrift expInteraction appendixCInitialNetwork (x s) 1 -
        opinionDrift expInteraction appendixCInitialNetwork (x s) 0 = -Real.exp (-d s) * d s by
      rw [appendixC_drift_1, appendixC_drift_0, abs_sub_comm (x s 0) (x s 1),
        abs_of_nonneg (sub_nonneg.mpr (appendixC_x0_le_x1 s hs))]; dsimp [d]; ring] at hsub
  have hd_le : ∀ s ≥ 0, d s ≤ 7 / 20 := fun s hs ↦ by
    rw [← hd0]
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) s)
      (fun r hr ↦ (hd_deriv r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd_deriv r (interior_subset hr).1).hasDerivWithinAt)
      (fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le)
        (sub_nonneg.mpr (appendixC_x0_le_x1 r (interior_subset hr).1)))
      ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hF_exp_lb : 7 / 10 < Real.exp (-(7 / 20 : ℝ)) := by
    have h1 :=
      Real.exp_bound' (x := (7 / 20 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    rw [Real.exp_neg, show (7 / 10 : ℝ) = (10 / 7 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)
  have hF_deriv : ∀ s ≥ 0, HasDerivAt F
      (d s * Real.exp ((7 / 10 : ℝ) * s) * (7 / 10 - Real.exp (-d s))) s := fun s hs ↦
    ((hd_deriv s hs).mul (by
      simpa using ((hasDerivAt_id s).const_mul (7 / 10 : ℝ)).exp)).congr_deriv (by ring)
  have hF_le : F t ≤ 7 / 20 := by
    rw [← show F 0 = 7 / 20 by simp [F, hd0]]
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) t)
      (fun s hs ↦ (hF_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hF_deriv s (interior_subset hs).1).hasDerivWithinAt)
      (fun s hs ↦ by
        have hexp : 7 / 10 ≤ Real.exp (-d s) :=
          hF_exp_lb.le.trans (Real.exp_le_exp.mpr (by linarith [hd_le s (interior_subset hs).1]))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
          (sub_nonneg.mpr (appendixC_x0_le_x1 s (interior_subset hs).1)) (Real.exp_pos _).le)
          (by linarith))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  change d t ≤ _; dsimp [F] at hF_le
  rw [show d t = d t * Real.exp ((7 / 10 : ℝ) * t) * Real.exp (-(7 / 10 : ℝ) * t) by
    rw [neg_mul, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]]
  exact mul_le_mul_of_nonneg_right hF_le (Real.exp_pos _).le

private lemma appendixC_x2_ge (t : ℝ) (ht : 0 ≤ t) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    let x : ℝ → Fin 3 → ℝ := opinionTrajectory expInteraction w appendixCInitialOpinions
    9 / 10 - (1 / 4) * t ≤ x t 2 := by
  intro w x
  let g : ℝ → ℝ := fun s ↦ x s 2 + (1 / 4) * s
  have hg_mono : g 0 ≤ g t := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) t)
    (fun s hs ↦ (appendixC_hasDerivAt s hs.1 2).continuousAt.continuousWithinAt.add
      (continuous_const.mul continuous_id).continuousWithinAt)
    (f' := fun s ↦ opinionDrift expInteraction appendixCInitialNetwork (x s) 2 + 1 / 4)
    (fun s hs ↦ ((appendixC_hasDerivAt s (interior_subset hs).1 2).add
      (((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).congr_deriv (mul_one _))).hasDerivWithinAt)
    (fun s _ ↦ by linarith [appendixC_drift_2_ge (x s)])
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 9 / 10 := by dsimp [g, x]; rw [opinionTrajectory_zero]; simp
  rw [hg0] at hg_mono; dsimp [g] at hg_mono; linarith

/-- **Full speed-independent closed-loop trajectory failure in Appendix C (`main.tex`
lines 823–835)**:
For **every** control speed `S > 0`, taking constant network `w(t) = appendixCInitialNetwork`,
`x = opinionTrajectory expInteraction w appendixCInitialOpinions`, and closed-loop control
`u t i j = instantaneousControl 1 (w t) (x t) appendixCTarget i j`:
(a) `(x, w)` is an exact controlled ODE solution on `[0, ∞)` and on `[0, 1/2]` satisfies
`x t 0 ≤ x t 1 < degreeWeightedMean (w t) (x t) < x t 2` and
`appendixCTarget < degreeWeightedMean (w t) (x t)` (keeping `f(u t i j, w t i j) = 0`),
(b) `appendixCTarget < x (1/2) 0` and `appendixCTarget < minOpinion x (1/2)`, so
(c) by Proposition 2.1 (`reachesConsensusAt_iff_mem_Icc`) no controlled ODE extension agreeing
with `(x, w)` at `t = 1/2` can ever reach consensus at `appendixCTarget`. -/
theorem appendixC_closedLoop_failure_for_all_speeds {S : ℝ} (_hS : 0 < S) :
    let w : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ appendixCInitialNetwork
    let x : ℝ → Fin 3 → ℝ := opinionTrajectory expInteraction w appendixCInitialOpinions
    let u : ℝ → Fin 3 → Fin 3 → ℝ :=
      fun t i j ↦ instantaneousControl 1 (w t) (x t) appendixCTarget i j
    let f : ℝ → ℝ → ℝ := memoryControl (quadRate S) linearTarget
    (∀ t ≥ 0, ∀ i j : Fin 3, i ≠ j → f (u 0 i j) (w 0 i j) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2),
      x t 0 ≤ x t 1 ∧
      x t 1 < degreeWeightedMean (w t) (x t) ∧
      degreeWeightedMean (w t) (x t) < x t 2 ∧
      appendixCTarget < degreeWeightedMean (w t) (x t) ∧
      ∀ i j : Fin 3, i ≠ j →
        f (u t i j) (w t i j) = 0 ∧
        w t i j = w 0 i j + ∫ s in (0 : ℝ)..t, f (u s i j) (w s i j)) ∧
    IsControlledODESolution expInteraction f
      (fun t i j ↦ if t ≤ 1 / 2 then u t i j else u 0 i j) x w ∧
    appendixCTarget < minOpinion x (1 / 2) ∧
    ∀ (f_ext : ℝ → ℝ → ℝ) (u_ext w_ext : ℝ → Fin 3 → Fin 3 → ℝ) (x_ext : ℝ → Fin 3 → ℝ),
      IsControlledODESolution expInteraction f_ext u_ext x_ext w_ext →
      x_ext (1 / 2) = x (1 / 2) →
      ¬ ReachesConsensusAt x_ext appendixCTarget := by
  intro w x u f
  have hbounds : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      x t 0 ≤ x t 1 ∧ x t 1 ≤ -1 / 2 ∧ 31 / 40 ≤ x t 2 ∧
      -47 / 100 ≤ degreeWeightedMean (w t) (x t) ∧
      degreeWeightedMean (w t) (x t) < x t 2 ∧
      appendixCTarget < degreeWeightedMean (w t) (x t) := fun t ht ↦ by
    have hx_sum := appendixC_x0_add_x1 t ht.1
    have hx_le := appendixC_x0_le_x1 t ht.1
    have hx_diff : x t 1 - x t 0 ≤ 7 / 20 := by
      nlinarith [appendixC_x1_sub_x0_le t ht.1,
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -(7 / 10 : ℝ) * t ≤ 0)]
    have hx2_ge : 31 / 40 ≤ x t 2 := by linarith [appendixC_x2_ge t ht.1, ht.2]
    rw [show degreeWeightedMean (w t) (x t) = (3 * (x t 0 + x t 1) + x t 2) / 7 from
      appendixC_mean_eq (x t), appendixCTarget_def]
    exact ⟨hx_le, by linarith, hx2_ge, by linarith, by linarith, by linarith⟩
  have hu_on_half : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i j : Fin 3, i ≠ j →
      f (u t i j) (w t i j) = 0 := fun t ht i j hij ↦ by
    obtain ⟨_, _, _, _, hmhi, hstar⟩ := hbounds t ht
    exact appendixC_drift_control_zero S hstar (by linarith) (by linarith) hmhi hij
  have hu0_eq : ∀ i j : Fin 3, i ≠ j → f (u 0 i j) (w 0 i j) = 0 :=
    hu_on_half 0 ⟨le_rfl, by norm_num⟩
  have hsol : IsControlledODESolution expInteraction f
      (fun t i j ↦ if t ≤ 1 / 2 then u t i j else u 0 i j) x w := by
    refine isControlledODESolution_opinionTrajectory isInteractionFunction_expInteraction f
      isBoundedOpinion_appendixCInitialOpinions
      (fun _ _ ↦ isNetworkWeight_appendixCInitialNetwork)
      (fun _ _ ↦ continuousOn_const) (fun t ht i j hij ↦ ?_)
    have hz : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        f (if s ≤ 1 / 2 then u s i j else u 0 i j) (w s i j) = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      split_ifs with hsh
      · exact hu_on_half s ⟨hs.1, hsh⟩ i j hij
      · exact hu0_eq i j hij
    exact ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun s hs ↦ (hz s (uIoc_subset_uIcc hs)).symm),
      by rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, add_zero]⟩
  have hx_half_gt : appendixCTarget < minOpinion x (1 / 2) := by
    have hsum := appendixC_x0_add_x1 (1 / 2) (by norm_num)
    have hdiff := appendixC_x1_sub_x0_le (1 / 2) (by norm_num)
    rw [show (-(7 / 10 : ℝ)) * (1 / 2) = -(7 / 20 : ℝ) by norm_num] at hdiff
    have hexp_bound : Real.exp (-(7 / 20 : ℝ)) < 5 / 7 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 20) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      rw [Real.exp_neg, show (5 / 7 : ℝ) = (7 / 5 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have hx0_gt : -4 / 5 < x (1 / 2) 0 := by nlinarith
    have hx1_gt : -4 / 5 < x (1 / 2) 1 := by linarith [appendixC_x0_le_x1 (1 / 2) (by norm_num)]
    have hx2_gt : -4 / 5 < x (1 / 2) 2 := by linarith [appendixC_x2_ge (1 / 2) (by norm_num)]
    rw [appendixCTarget_def]
    obtain ⟨i_min, hi_min⟩ := exists_eq_minOpinion x (1 / 2)
    rw [← hi_min]
    fin_cases i_min <;> dsimp <;> assumption
  refine ⟨fun _ _ i j hij ↦ hu0_eq i j hij, fun t ht ↦ ?_, hsol, hx_half_gt, ?_⟩
  · obtain ⟨hx01, _, _, _, hmhi, hstar⟩ := hbounds t ht
    refine ⟨hx01, by linarith, hmhi, hstar, fun i j hij ↦ ⟨hu_on_half t ht i j hij, ?_⟩⟩
    have hz : ∀ s ∈ Set.uIcc (0 : ℝ) t, f (u s i j) (w s i j) = 0 := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hu_on_half s ⟨hs.1, hs.2.trans ht.2⟩ i j hij
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, add_zero]
  · intro f_ext u_ext w_ext x_ext hsol_ext heq hcons_ext
    have hmem := (reachesConsensusAt_iff_mem_Icc isInteractionFunction_expInteraction hsol_ext
      hcons_ext.reachesConsensus appendixCTarget).mp hcons_ext (1 / 2) (by norm_num)
    rw [minOpinion_apply, heq, ← minOpinion_apply] at hmem
    linarith [hmem.1]

end Papers.arxiv_2404_09849
