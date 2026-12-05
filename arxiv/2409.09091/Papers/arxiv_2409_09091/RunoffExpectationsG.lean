module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.StationaryLindley
public import Papers.arxiv_2409_09091.ConditionalBacklog

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Unconditional, Conditional, and Delayed Backlog Runoff Expectations

This module formalizes Section 7 of Lindskog and Wüthrich (`arXiv:2409.09091v1`) under standard
Lean axioms: deterministic single-period factors `detUnprocessedReported` and
`detBacklogRetention`, expectation functionals `uncondBacklogFactorExp` ($g_j$),
`condBacklogFactorExp` ($g_j(b; c)$), and `delayedCondBacklogFactorExp` ($h_j(b, m; c)$),
the lower bound `condBacklogFactorExp_zero_ge_mean`, stationary averaging
`stationary_uncondBacklogFactorExp_eq_integral`, conditional-expectation bridges
(`condExp_prod_retention_eq_delayed`, `condExp_unprocessed_prod_retention_eq_delayed`,
`cor_cond_backlog_exp_eq_delayed`), and the Markov tower identity
(`delayedCondBacklogFactorExp_succ_eq_integral`, `condExp_condBacklogFactorExp_eq_delayed`).

## Source correspondence

- `Backlog_v5.tex:849-864` (`\eqref{G expectations}`, `\eqref{G expectations 2}`):
  `uncondBacklogFactorExp`, `condBacklogFactorExp`.
- `Backlog_v5.tex:955-962`: `detUnprocessedReported_of_lt`,
  `detUnprocessedReported_eq_self_of_le`, `condBacklogFactorExp_zero_ge_mean`.
- `Backlog_v5.tex:976-981` (`\eqref{G expectations 2B}`):
  `stationary_uncondBacklogFactorExp_eq_integral`.
- `Backlog_v5.tex:1032-1046` (`\eqref{G expectations 3B}`, `\eqref{G expectations 3A}`,
  `\eqref{eq:cond_exp_mu_term}`–`\eqref{eq:cond_exp_G_term}`):
  `delayedCondBacklogFactorExp`, `condExp_prod_retention_eq_delayed`,
  `condExp_unprocessed_prod_retention_eq_delayed`, `cor_cond_backlog_exp_eq_delayed`.
- `Backlog_v5.tex:1058-1062`: `delayedCondBacklogFactorExp_succ_eq_integral`,
  `condExp_condBacklogFactorExp_eq_delayed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators

/-! ### 1. Deterministic Single-Period Runoff Factors -/

section DeterministicFactors

/-- Deterministic single-period unprocessed reported claims factor `F(b, r, c)`. -/
def detUnprocessedReported (b r c : ℝ) : ℝ :=
  r * (if b ≤ c then (if b + r ≤ c then 0 else 1 - (c - b) / r) else 1)

/-- Unapplied definitional equation for `detUnprocessedReported`. -/
theorem detUnprocessedReported_def :
    detUnprocessedReported = fun b r c ↦
      r * (if b ≤ c then (if b + r ≤ c then 0 else 1 - (c - b) / r) else 1) := by rfl

/-- Pointwise evaluation of `detUnprocessedReported`. -/
@[simp, grind =]
theorem detUnprocessedReported_apply (b r c : ℝ) :
    detUnprocessedReported b r c =
      r * (if b ≤ c then (if b + r ≤ c then 0 else 1 - (c - b) / r) else 1) := by rfl

/-- Deterministic single-period backlog retention factor `G(b, c)`. -/
def detBacklogRetention (b c : ℝ) : ℝ :=
  if b ≤ c then 0 else 1 - c / b

/-- Unapplied definitional equation for `detBacklogRetention`. -/
theorem detBacklogRetention_def :
    detBacklogRetention = fun b c ↦ if b ≤ c then 0 else 1 - c / b := by rfl

/-- Pointwise evaluation of `detBacklogRetention`. -/
@[simp, grind =]
theorem detBacklogRetention_apply (b c : ℝ) :
    detBacklogRetention b c = if b ≤ c then 0 else 1 - c / b := by rfl

/-- Matching `unprocessedReported` with `detUnprocessedReported` pointwise. -/
theorem unprocessedReported_eq_det {Ω : Type*} (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    unprocessedReported i₀ J B R C t ω =
      detUnprocessedReported (backlogAgg i₀ B t ω) (reportedAgg J R t ω) (C t ω) := by
  rw [unprocessedReported_apply, reportedUnprocProb_apply, detUnprocessedReported_apply]
  by_cases hbc : backlogAgg i₀ B t ω ≤ C t ω
  · have hscb : ω ∈ scbEvent i₀ B C t := (mem_scbEvent_iff i₀ B C t ω).mpr hbc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbc h,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb), zero_add]
    by_cases hbrc : backlogAgg i₀ B t ω + reportedAgg J R t ω ≤ C t ω
    · have hnot : ω ∉ (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t :=
        fun h ↦ h.1 ((mem_scEvent_iff i₀ J B R C t ω).mpr hbrc)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hbrc h, Set.indicator_of_notMem hnot]
    · have hmem : ω ∈ (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t :=
        ⟨fun h ↦ hbrc ((mem_scEvent_iff i₀ J B R C t ω).mp h), hscb⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbrc, Set.indicator_of_mem hmem]
  · have hscbc : ω ∈ (scbEvent i₀ B C t)ᶜ := fun h ↦ hbc ((mem_scbEvent_iff i₀ B C t ω).mp h)
    have hnot : ω ∉ (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t :=
      fun h ↦ hbc ((mem_scbEvent_iff i₀ B C t ω).mp h.2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbc, Set.indicator_of_mem hscbc,
      Set.indicator_of_notMem hnot, add_zero]

/-- Matching `backlogRetention` with `detBacklogRetention` pointwise. -/
theorem backlogRetention_eq_det {Ω : Type*} (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) :
    backlogRetention i₀ B C t ω = detBacklogRetention (backlogAgg i₀ B t ω) (C t ω) := by
  rw [backlogRetention_apply, detBacklogRetention_apply]
  by_cases hbc : backlogAgg i₀ B t ω ≤ C t ω
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbc h,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ((mem_scbEvent_iff i₀ B C t ω).mpr hbc))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbc,
      Set.indicator_of_mem fun h ↦ hbc ((mem_scbEvent_iff i₀ B C t ω).mp h)]

/-- For nonnegative `r`, `detUnprocessedReported` agrees with testing `b + r ≤ c` first. -/
theorem detUnprocessedReported_eq_of_nonneg (b : ℝ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    detUnprocessedReported b r c =
      r * (if b + r ≤ c then 0 else if b ≤ c then 1 - (c - b) / r else 1) := by
  rw [detUnprocessedReported_apply]
  by_cases hbrc : b + r ≤ c
  · simp [show b ≤ c by linarith, hbrc]
  · by_cases hbc : b ≤ c <;> simp [hbc, hbrc]

/-- When `b ≤ c`, only the second indicator contributes to `detUnprocessedReported`. -/
theorem detUnprocessedReported_of_le {b : ℝ} (r : ℝ) {c : ℝ} (hbc : b ≤ c) :
    detUnprocessedReported b r c = if c < b + r then r - (c - b) else 0 := by
  rw [detUnprocessedReported_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbc h]
  by_cases hbrc : b + r ≤ c
  · simp [hbrc, not_lt.mpr hbrc]
  · have hrpos : 0 < r := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbrc,
      ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_not_ge hbrc) h]
    field_simp [hrpos.ne']

/-- When `b < c`, the excess-backlog indicator vanishes and only the second regime remains. -/
theorem detUnprocessedReported_of_lt {b : ℝ} (r : ℝ) {c : ℝ} (hbc : b < c) :
    detUnprocessedReported b r c = if c < b + r then r - (c - b) else 0 :=
  detUnprocessedReported_of_le r hbc.le

/-- When `c ≤ b` and `0 ≤ r`, all newly reported claims remain unprocessed:
`detUnprocessedReported b r c = r`. -/
theorem detUnprocessedReported_eq_self_of_le {b r c : ℝ} (hcb : c ≤ b) (hr : 0 ≤ r) :
    detUnprocessedReported b r c = r := by
  rw [detUnprocessedReported_apply]; by_cases hbc : b ≤ c
  · have hbeq : b = c := le_antisymm hbc hcb; subst hbeq
    rcases hr.eq_or_lt with rfl | hrpos
    · simp
    · simp [show ¬ b + r ≤ b by linarith]
  · simp [hbc]

/-- Nonnegativity of `detUnprocessedReported` for nonnegative `r`. -/
theorem detUnprocessedReported_nonneg (b : ℝ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    0 ≤ detUnprocessedReported b r c := by
  by_cases hbc : b ≤ c
  · rw [detUnprocessedReported_of_le r hbc]; split_ifs <;> linarith
  · simp [detUnprocessedReported_apply, hbc, hr]

/-- Universal absolute bound `|detUnprocessedReported b r c| ≤ |r|`. -/
theorem abs_detUnprocessedReported_le (b r c : ℝ) :
    |detUnprocessedReported b r c| ≤ |r| := by
  by_cases hbc : b ≤ c
  · rw [detUnprocessedReported_of_le r hbc]; split_ifs with hlt
    · rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith : 0 < r)]; linarith
    · simp
  · simp [detUnprocessedReported_apply, hbc]

/-- Nonnegativity of `detBacklogRetention` whenever `0 ≤ c`. -/
theorem detBacklogRetention_nonneg (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ detBacklogRetention b c := by
  rw [detBacklogRetention_apply]; split_ifs with hbc
  · exact le_rfl
  · exact sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt hc (lt_of_not_ge hbc))).mpr
      (le_of_not_ge hbc))

/-- Upper bound `detBacklogRetention b c ≤ 1` whenever `0 ≤ c`. -/
theorem detBacklogRetention_le_one (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    detBacklogRetention b c ≤ 1 := by
  rw [detBacklogRetention_apply]; split_ifs with hbc
  · exact zero_le_one
  · linarith [div_nonneg hc (lt_of_le_of_lt hc (lt_of_not_ge hbc)).le]

/-- Joint measurability of `detUnprocessedReported`. -/
@[fun_prop]
theorem measurable_detUnprocessedReported :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ detUnprocessedReported p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × ℝ × ℝ ↦ detUnprocessedReported p.1 p.2.1 p.2.2) = fun p ↦ p.2.1 *
      (if p.1 ≤ p.2.2 then (if p.1 + p.2.1 ≤ p.2.2 then 0 else 1 - (p.2.2 - p.1) / p.2.1) else 1)
      from funext fun p ↦ detUnprocessedReported_apply p.1 p.2.1 p.2.2]
  exact measurable_snd.fst.mul (Measurable.ite (measurableSet_le measurable_fst measurable_snd.snd)
    (Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd.fst) measurable_snd.snd)
      measurable_const (measurable_const.sub ((measurable_snd.snd.sub measurable_fst).div
        measurable_snd.fst))) measurable_const)

/-- Joint measurability of `detBacklogRetention`. -/
@[fun_prop]
theorem measurable_detBacklogRetention :
    Measurable (Function.uncurry detBacklogRetention) := by
  rw [show Function.uncurry detBacklogRetention =
      fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then 0 else 1 - p.2 / p.1 from
      funext fun p ↦ detBacklogRetention_apply p.1 p.2]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    (measurable_const.sub (measurable_snd.div measurable_fst))

end DeterministicFactors

/-! ### 2. Unconditional, Conditional, and Delayed Factor Expectations -/

section FactorExpectations

/-- Unconditional runoff factor expectation `g_j = E[F_t ∏_{l=1}^j G_{t+l}]`. -/
def uncondBacklogFactorExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ) (J : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (j : ℕ) : ℝ :=
  ∫ ω, unprocessedReported i₀ J B R C t ω *
    ∏ l ∈ Finset.Icc 1 j, backlogRetention i₀ B C (t + (l : ℤ)) ω ∂μ

/-- Unapplied definitional equation for `uncondBacklogFactorExp`. -/
theorem uncondBacklogFactorExp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (j : ℕ) :
    uncondBacklogFactorExp μ i₀ J B R C t j =
      ∫ ω, unprocessedReported i₀ J B R C t ω *
        ∏ l ∈ Finset.Icc 1 j, backlogRetention i₀ B C (t + (l : ℤ)) ω ∂μ := by rfl

/-- Pointwise evaluation of `uncondBacklogFactorExp`. -/
@[simp, grind =]
theorem uncondBacklogFactorExp_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (j : ℕ) :
    uncondBacklogFactorExp μ i₀ J B R C t j =
      ∫ ω, unprocessedReported i₀ J B R C t ω *
        ∏ l ∈ Finset.Icc 1 j, backlogRetention i₀ B C (t + (l : ℤ)) ω ∂μ := by rfl

/-- Conditional runoff factor expectation `g_j(b; c) = E[F_1 ∏_{l=2}^{j+1} G_l | B_1 = b]`
under `walkStepLaw μR` with constant capacity `c`. -/
def condBacklogFactorExp (μR : Measure ℝ) (b c : ℝ) (j : ℕ) : ℝ :=
  ∫ u : WalkStepSpace, detUnprocessedReported b (u 0) c *
    ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c ∂(walkStepLaw μR)

/-- Unapplied definitional equation for `condBacklogFactorExp`. -/
theorem condBacklogFactorExp_def (μR : Measure ℝ) (b c : ℝ) (j : ℕ) :
    condBacklogFactorExp μR b c j = ∫ u : WalkStepSpace, detUnprocessedReported b (u 0) c *
      ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c
      ∂(walkStepLaw μR) := by rfl

/-- Pointwise evaluation of `condBacklogFactorExp`. -/
@[simp, grind =]
theorem condBacklogFactorExp_apply (μR : Measure ℝ) (b c : ℝ) (j : ℕ) :
    condBacklogFactorExp μR b c j = ∫ u : WalkStepSpace, detUnprocessedReported b (u 0) c *
      ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c
      ∂(walkStepLaw μR) := by rfl

/-- Time-advanced (`m = 0`) and time-delayed (`m ≥ 1`) conditional runoff factor expectations
`h_j(b, m; c)` under `walkStepLaw μR` with constant capacity `c`. -/
def delayedCondBacklogFactorExp (μR : Measure ℝ) (b : ℝ) (m : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  match m with
  | 0 => ∫ u : WalkStepSpace,
      ∏ l ∈ Finset.range j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c ∂(walkStepLaw μR)
  | m' + 1 => ∫ u : WalkStepSpace,
      detUnprocessedReported (lindleyWait b u (fun _ ↦ c) m') (u m') c *
        ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) (m' + l)) c
      ∂(walkStepLaw μR)

/-- Unapplied definitional equation for `delayedCondBacklogFactorExp`. -/
theorem delayedCondBacklogFactorExp_def (μR : Measure ℝ) (b : ℝ) (m : ℕ) (c : ℝ) (j : ℕ) :
    delayedCondBacklogFactorExp μR b m c j = match m with
      | 0 => ∫ u : WalkStepSpace, ∏ l ∈ Finset.range j,
          detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c ∂(walkStepLaw μR)
      | m' + 1 => ∫ u : WalkStepSpace,
          detUnprocessedReported (lindleyWait b u (fun _ ↦ c) m') (u m') c *
            ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) (m' + l)) c
          ∂(walkStepLaw μR) := by rfl

/-- Evaluation of `delayedCondBacklogFactorExp` at `m = 0`. -/
@[simp, grind =]
theorem delayedCondBacklogFactorExp_zero (μR : Measure ℝ) (b c : ℝ) (j : ℕ) :
    delayedCondBacklogFactorExp μR b 0 c j = ∫ u : WalkStepSpace,
      ∏ l ∈ Finset.range j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) l) c
      ∂(walkStepLaw μR) := by rfl

/-- Evaluation of `delayedCondBacklogFactorExp` at `m' + 1`. -/
@[simp, grind =]
theorem delayedCondBacklogFactorExp_succ (μR : Measure ℝ) (b : ℝ) (m' : ℕ) (c : ℝ) (j : ℕ) :
    delayedCondBacklogFactorExp μR b (m' + 1) c j = ∫ u : WalkStepSpace,
      detUnprocessedReported (lindleyWait b u (fun _ ↦ c) m') (u m') c *
        ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) (m' + l)) c
      ∂(walkStepLaw μR) := by rfl

/-- At delay `m = 1`, `h_j(b, 1; c)` coincides identically with `g_j(b; c)`. -/
theorem delayedCondBacklogFactorExp_one_eq (μR : Measure ℝ) (b c : ℝ) (j : ℕ) :
    delayedCondBacklogFactorExp μR b 1 c j = condBacklogFactorExp μR b c j := by
  simp [delayedCondBacklogFactorExp_succ, condBacklogFactorExp_apply]

/-- When `b ≥ c` and `μR` is supported on `[0, ∞)`, `g_0(b; c) = E[R_1]`. -/
theorem condBacklogFactorExp_zero_eq_integral_of_le {μR : Measure ℝ} [IsProbabilityMeasure μR]
    (hnn : 0 ≤ᵐ[μR] id) {b c : ℝ} (hcb : c ≤ b) :
    condBacklogFactorExp μR b c 0 = ∫ r, r ∂μR := by
  have hlaw0 := hasLaw_eval_walkStepLaw μR 0
  have h1 : μR (Set.Ici (0 : ℝ))ᶜ = 0 := ae_iff.mp hnn
  have hu0 : ∀ᵐ u : WalkStepSpace ∂(walkStepLaw μR), (0 : ℝ) ≤ u 0 := by
    have h2 : (walkStepLaw μR) ((fun u : WalkStepSpace ↦ u 0) ⁻¹' (Set.Ici (0 : ℝ))ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici.compl, hlaw0.map_eq, h1]
    exact ae_iff.mpr h2
  have hae : ∀ᵐ u : WalkStepSpace ∂(walkStepLaw μR),
      detUnprocessedReported b (u 0) c = u 0 :=
    hu0.mono fun u hu ↦ detUnprocessedReported_eq_self_of_le hcb hu
  rw [condBacklogFactorExp_apply]
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, mul_one]
  rw [integral_congr_ae hae, ← hlaw0.integral_eq]

/-- When `b ≥ c`, `c > 0`, and `μR` is supported on `[0, ∞)` with integrable identity,
`E[R_1] ≤ g_0(b; c)`. -/
theorem condBacklogFactorExp_zero_ge_mean {μR : Measure ℝ} [IsProbabilityMeasure μR]
    {c : ℝ} (_hc : 0 < c) (hnn : 0 ≤ᵐ[μR] id) (_hint : Integrable id μR) {b : ℝ} (hcb : c ≤ b) :
    ∫ r, r ∂μR ≤ condBacklogFactorExp μR b c 0 :=
  (condBacklogFactorExp_zero_eq_integral_of_le hnn hcb).ge

end FactorExpectations

/-! ### 3. Markov Shift Bridges, Stationary Averaging, and Tower Property -/

section MarkovBridges

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}

private lemma measurable_detUnproc_comp {α : Type*} [MeasurableSpace α]
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a ↦ detUnprocessedReported (f a) (g a) (h a)) :=
  measurable_detUnprocessedReported.comp (hf.prodMk (hg.prodMk hh))

private lemma hasLaw_future_reportedAgg_walkStepLaw
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ : ℤ} (ht₀ : i₀ + (J : ℤ) ≤ t₀) :
    HasLaw (fun ω (n : ℕ) ↦ reportedAgg J R (t₀ + (n : ℤ)) ω)
      (walkStepLaw (μ.map (reportedAgg J R (i₀ + (J : ℤ))))) μ := by
  let k₀ : ℕ := (t₀ - (i₀ + (J : ℤ))).toNat
  have hk₀ : (k₀ : ℤ) = t₀ - (i₀ + (J : ℤ)) := Int.toNat_of_nonneg (sub_nonneg.mpr ht₀)
  have hshift : ∀ n : ℕ, t₀ + (n : ℤ) = i₀ + (J : ℤ) + ((k₀ + n : ℕ) : ℤ) := fun n ↦ by
    push_cast; linarith
  have hinj : Function.Injective (fun n : ℕ ↦ k₀ + n) := fun _ _ h ↦ Nat.add_left_cancel h
  have hind : iIndepFun (fun n : ℕ ↦ reportedAgg J R (t₀ + (n : ℤ))) μ := by
    convert hStat.reported_iid.precomp hinj using 2 with n ω; rw [hshift n]
  have hlaw : ∀ n : ℕ,
      HasLaw (reportedAgg J R (t₀ + (n : ℤ))) (μ.map (reportedAgg J R (i₀ + (J : ℤ)))) μ :=
    fun n ↦ ⟨(measurable_reportedAgg hAx _).aemeasurable,
      (hStat.identDistrib_reportedAgg (by omega : i₀ + (J : ℤ) ≤ t₀ + (n : ℤ))).map_eq⟩
  rw [walkStepLaw_def]
  exact hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun n ↦ (hlaw n).aemeasurable)

private lemma indep_future_walkStep_backlogAgg
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) < t) :
    Indep (MeasurableSpace.comap (fun ω (n : ℕ) ↦ reportedAgg J R (t + (n : ℤ)) ω) inferInstance)
      (MeasurableSpace.comap (backlogAgg i₀ B t) inferInstance) μ := by
  have hmB : MeasurableSpace.comap (backlogAgg i₀ B t) inferInstance ≤ calH B R P (t - 1) := by
    have hbm := measurable_backlogAgg_add_one_calF hAx (t - 1)
    rw [show (t - 1 : ℤ) + 1 = t by omega] at hbm
    exact (measurable_iff_comap_le.mp hbm).trans (calF_le_calH i₀ J B R P (t - 1))
  have hmY : MeasurableSpace.comap (fun ω (n : ℕ) ↦ reportedAgg J R (t + (n : ℤ)) ω)
      inferInstance ≤ futureAggSigma J R C (t - 1) := by
    rw [← measurable_iff_comap_le, (@measurable_pi_iff _ _ _ (futureAggSigma J R C (t - 1)) _)]
    exact fun n ↦ ((futureAggSigma_le_iff J R C (t - 1) _).mp le_rfl _ (by omega)).1
  exact indep_of_indep_of_le (hStat.indep_calH_futureAgg (t - 1) (by omega)).symm hmY hmB

private lemma measurable_lindleyWait_const_pi (c : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × WalkStepSpace ↦ lindleyWait p.1 p.2 (fun _ ↦ c) n) :=
  measurable_lindleyWait measurable_fst
    (fun k _ ↦ (measurable_pi_apply k).comp measurable_snd) (fun _ _ ↦ measurable_const)

private lemma backlogAgg_shift_eq_lindleyWait (hAx : IsClaimsRunoff i₀ J B R P C)
    {t₀ : ℤ} (ht₀ : i₀ ≤ t₀) {c : ℝ} (hC : ∀ t ω, C t ω = c) (n : ℕ) (ω : Ω) :
    backlogAgg i₀ B (t₀ + (n : ℤ)) ω =
      lindleyWait (backlogAgg i₀ B t₀ ω) (fun k ↦ reportedAgg J R (t₀ + (k : ℤ)) ω)
        (fun _ ↦ c) n := by
  rw [backlogAgg_eq_lindleyWait hAx ht₀ ω n]; congr 1; ext k; exact hC (t₀ + (k : ℤ)) ω

private lemma norm_detFactorProd_le (b' r c : ℝ) (hc : 0 ≤ c) (w : ℕ → ℝ) (j : ℕ) :
    ‖detUnprocessedReported b' r c * ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (w l) c‖ ≤
      ‖r‖ := by
  have hnn : 0 ≤ ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (w l) c :=
    Finset.prod_nonneg fun l _ ↦ detBacklogRetention_nonneg _ hc
  have hprod_le : ‖∏ l ∈ Finset.Icc 1 j, detBacklogRetention (w l) c‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hnn]
    exact Finset.prod_le_one₀ (fun l _ ↦ detBacklogRetention_nonneg _ hc)
      (fun l _ ↦ detBacklogRetention_le_one _ hc)
  rw [norm_mul]
  calc ‖detUnprocessedReported b' r c‖ * ‖∏ l ∈ Finset.Icc 1 j, detBacklogRetention (w l) c‖
      ≤ ‖detUnprocessedReported b' r c‖ * 1 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ ≤ ‖r‖ := by
        rw [mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_detUnprocessedReported_le _ _ _

private lemma integrable_unproc_prod_retention
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t₀ t₁ : ℤ} (ht₀ : i₀ ≤ t₀) (ht₁ : i₀ + (J : ℤ) ≤ t₁) (S : Finset ℕ)
    (hS : ∀ l ∈ S, 1 ≤ l) :
    Integrable (fun ω ↦ unprocessedReported i₀ J B R C t₀ ω *
      ∏ l ∈ S, backlogRetention i₀ B C (t₁ + (l : ℤ)) ω) μ :=
  integrable_mul_of_mem_Icc
    (integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all ht₀)
    ((measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C S (t := t₁)
      (fun l hl ↦ by have := hS l hl; omega)).mono (futureSystemSigma_le hAx t₁) le_rfl)
    (prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega)

/-- Conditional expectation of a future `backlogRetention` product given `σ(B_{τ+1})` under
constant capacity `C_t = c` expressed via `delayedCondBacklogFactorExp` at delay `m = 0`. -/
theorem condExp_prod_retention_eq_delayed [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c) {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) (k : ℕ) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
        MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] =ᵐ[μ]
      fun ω ↦ delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k := by
  intro μR
  let X : Ω → ℝ := backlogAgg i₀ B (τ + 1)
  let Y : Ω → WalkStepSpace := fun ω (n : ℕ) ↦ reportedAgg J R (τ + 1 + (n : ℤ)) ω
  let f : ℝ × WalkStepSpace → ℝ := fun p ↦
    ∏ r ∈ Finset.range k, detBacklogRetention (lindleyWait p.1 p.2 (fun _ ↦ c) r) c
  have hf_meas : Measurable f := Finset.measurable_prod (Finset.range k) fun r _ ↦
    measurable_detBacklogRetention.comp
      ((measurable_lindleyWait_const_pi c r).prodMk measurable_const)
  have hcomp : (fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω') =
      fun ω' ↦ f (X ω', Y ω') := by
    ext ω'; dsimp only [f]
    refine Finset.prod_nbij' (fun l ↦ l - 1) (fun r ↦ r + 1)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
      (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega) (fun r _ ↦ by omega) (fun l hl ↦ ?_)
    rw [Finset.mem_Icc] at hl
    rw [backlogRetention_eq_det, hC, show τ + (l : ℤ) = (τ + 1) + ((l - 1 : ℕ) : ℤ) by omega,
      backlogAgg_shift_eq_lindleyWait hAx (t₀ := τ + 1) (by omega) hC]
  have hint : Integrable (fun ω' ↦ f (X ω', Y ω')) μ := by
    rw [← hcomp]
    refine integrable_of_mem_Icc
      ((measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Icc 1 k)
        (t := τ) fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega).mono
        (futureSystemSigma_le hAx τ) le_rfl)
      (prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega)
  have hlawY := hasLaw_future_reportedAgg_walkStepLaw hAx hStat (t₀ := τ + 1) (by omega)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (measurable_iff_comap_le.mp (measurable_backlogAgg hAx (τ + 1)))
    (measurable_iff_comap_le.mpr le_rfl)
    (measurable_pi_iff.mpr fun n ↦ measurable_reportedAgg hAx _)
    (indep_future_walkStep_backlogAgg hAx hStat (by omega)) hf_meas.stronglyMeasurable hint
  rw [hcomp]
  filter_upwards [hce] with ω hω
  rw [hlawY.map_eq] at hω; rw [hω, delayedCondBacklogFactorExp_zero]

/-- Conditional expectation of a future `unprocessedReported` times `backlogRetention` product
given `σ(B_{τ+1})` under constant capacity `C_t = c` expressed via
`delayedCondBacklogFactorExp` at delay `m ≥ 1`. -/
theorem condExp_unprocessed_prod_retention_eq_delayed [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c) {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ)
    {m k : ℕ} (hm1 : 1 ≤ m) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
        MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] =ᵐ[μ]
      fun ω ↦ delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m) := by
  intro μR
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  let X : Ω → ℝ := backlogAgg i₀ B (τ + 1)
  let Y : Ω → WalkStepSpace := fun ω (n : ℕ) ↦ reportedAgg J R (τ + 1 + (n : ℤ)) ω
  let f : ℝ × WalkStepSpace → ℝ := fun p ↦
    detUnprocessedReported (lindleyWait p.1 p.2 (fun _ ↦ c) m') (p.2 m') c *
      ∏ r ∈ Finset.Icc 1 (k - (m' + 1)),
        detBacklogRetention (lindleyWait p.1 p.2 (fun _ ↦ c) (m' + r)) c
  have hf_meas : Measurable f :=
    (measurable_detUnproc_comp (measurable_lindleyWait_const_pi c m')
      ((measurable_pi_apply m').comp measurable_snd) measurable_const).mul
      (Finset.measurable_prod _ fun r _ ↦ measurable_detBacklogRetention.comp
        ((measurable_lindleyWait_const_pi c (m' + r)).prodMk measurable_const))
  have hcomp : (fun ω' ↦ unprocessedReported i₀ J B R C (τ + ((m' + 1 : ℕ) : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m' + 1 + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω') =
      fun ω' ↦ f (X ω', Y ω') := by
    ext ω'; dsimp only [f]; congr 1
    · rw [unprocessedReported_eq_det, hC,
        show τ + ((m' + 1 : ℕ) : ℤ) = (τ + 1) + (m' : ℤ) by omega,
        backlogAgg_shift_eq_lindleyWait hAx (t₀ := τ + 1) (by omega) hC]
    · refine Finset.prod_nbij' (fun l ↦ l - (m' + 1)) (fun r ↦ m' + 1 + r)
        (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega) (fun r _ ↦ by omega) (fun l hl ↦ ?_)
      rw [Finset.mem_Icc] at hl
      rw [backlogRetention_eq_det, hC,
        show τ + (l : ℤ) = (τ + 1) + ((m' + (l - (m' + 1)) : ℕ) : ℤ) by omega,
        backlogAgg_shift_eq_lindleyWait hAx (t₀ := τ + 1) (by omega) hC]
  have hint : Integrable (fun ω' ↦ f (X ω', Y ω')) μ := by
    rw [← hcomp]
    exact integrable_unproc_prod_retention hAx hStat (by omega) hτ _
      fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega
  have hlawY := hasLaw_future_reportedAgg_walkStepLaw hAx hStat (t₀ := τ + 1) (by omega)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (measurable_iff_comap_le.mp (measurable_backlogAgg hAx (τ + 1)))
    (measurable_iff_comap_le.mpr le_rfl)
    (measurable_pi_iff.mpr fun n ↦ measurable_reportedAgg hAx _)
    (indep_future_walkStep_backlogAgg hAx hStat (by omega)) hf_meas.stronglyMeasurable hint
  rw [hcomp]
  filter_upwards [hce] with ω hω
  rw [hlawY.map_eq] at hω; rw [hω, delayedCondBacklogFactorExp_succ]

/-- **Repaired Corollary 5.9 in delayed-factor form**: under deterministic capacity `C_t = c`
and `hCellPast`, `cor_cond_backlog_exp` is expressed via `delayedCondBacklogFactorExp`. -/
theorem cor_cond_backlog_exp_eq_delayed [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) {k : ℕ} (hik : i ≤ τ + (k : ℤ))
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (∑ m ∈ Finset.Icc 1 k,
        if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m)
        else 0) +
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k
       else 0) +
      (if i ≤ τ then
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k
       else 0) := by
  intro μR
  have hall : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.Icc 1 k,
      μ[fun ω' ↦ unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' *
        ∏ l ∈ Finset.Icc (m + 1) k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
          MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω =
      delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm ↦
      condExp_unprocessed_prod_retention_eq_delayed hAx hStat hC hτ (Finset.mem_Icc.mp hm).1
  filter_upwards [cor_cond_backlog_exp hAx hProc hStat hC hi hτ hik hCellPast,
    condExp_prod_retention_eq_delayed hAx hStat hC hτ k, hall] with ω hcor h0 hm
  rw [hcor, h0]; congr 2
  refine Finset.sum_congr rfl fun m hmem ↦ ?_
  split_ifs <;> [rw [hm m hmem]; rfl]

/-- Averaging `condBacklogFactorExp` over any marginal law `ν` of `B_t` independent of
future reportings `(R_{t+n})_{n ≥ 0}` recovers `uncondBacklogFactorExp`. -/
theorem uncondBacklogFactorExp_eq_integral_of_indep [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) (j : ℕ)
    {ν : Measure ℝ} (hB_law : HasLaw (backlogAgg i₀ B t) ν μ)
    (hInd : IndepFun (backlogAgg i₀ B t) (fun ω (n : ℕ) ↦ reportedAgg J R (t + (n : ℤ)) ω) μ) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    uncondBacklogFactorExp μ i₀ J B R C t j = ∫ w, condBacklogFactorExp μR w c j ∂ν := by
  intro μR
  let X : Ω → ℝ := backlogAgg i₀ B t
  let Y : Ω → WalkStepSpace := fun ω (n : ℕ) ↦ reportedAgg J R (t + (n : ℤ)) ω
  let Φ : ℝ × WalkStepSpace → ℝ := fun p ↦
    detUnprocessedReported p.1 (p.2 0) c *
      ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait p.1 p.2 (fun _ ↦ c) l) c
  have hX_meas : Measurable X := measurable_backlogAgg hAx t
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun n ↦ measurable_reportedAgg hAx _
  have hΦ_meas : Measurable Φ :=
    (measurable_detUnproc_comp measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
      measurable_const).mul
      (Finset.measurable_prod _ fun l _ ↦ measurable_detBacklogRetention.comp
        ((measurable_lindleyWait_const_pi c l).prodMk measurable_const))
  have hcomp : (fun ω ↦ unprocessedReported i₀ J B R C t ω *
        ∏ l ∈ Finset.Icc 1 j, backlogRetention i₀ B C (t + (l : ℤ)) ω) =
      fun ω ↦ Φ (X ω, Y ω) := by
    ext ω; dsimp only [Φ]; congr 1
    · rw [unprocessedReported_eq_det, hC]; simp [X, Y]
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [backlogRetention_eq_det, hC,
        backlogAgg_shift_eq_lindleyWait hAx (t₀ := t) (by omega) hC]
  have hint_μ : Integrable (fun ω ↦ Φ (X ω, Y ω)) μ := by
    rw [← hcomp]
    exact integrable_unproc_prod_retention hAx hStat (by omega) ht _
      fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega
  have hprod_map : μ.map (fun ω ↦ (X ω, Y ω)) = ν.prod (walkStepLaw μR) := by
    rw [hInd.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable,
      hB_law.map_eq, (hasLaw_future_reportedAgg_walkStepLaw hAx hStat ht).map_eq]
  have _ : IsProbabilityMeasure ν :=
    hB_law.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff (measurable_reportedAgg hAx _).aemeasurable).mpr
      inferInstance
  have hint_prod : Integrable Φ (ν.prod (walkStepLaw μR)) := by
    rw [← hprod_map, integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hX_meas.prodMk hY_meas).aemeasurable]
    exact hint_μ
  calc uncondBacklogFactorExp μ i₀ J B R C t j
      = ∫ ω, Φ (X ω, Y ω) ∂μ := by rw [uncondBacklogFactorExp_apply, hcomp]
    _ = ∫ p, Φ p ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (hX_meas.prodMk hY_meas).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂(ν.prod (walkStepLaw μR)) := by rw [hprod_map]
    _ = ∫ w, (∫ u, Φ (w, u) ∂(walkStepLaw μR)) ∂ν := integral_prod Φ hint_prod
    _ = ∫ w, condBacklogFactorExp μR w c j ∂ν := rfl

/-- Stationary identity `g_j = ∫ g_j(w; c) dπ(w)` when `B_t` has the stationary Lindley law
`π := lindleyStationaryMeasure (μR.map (· - c))` for `t > i₀ + J`. -/
theorem stationary_uncondBacklogFactorExp_eq_integral [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c) {t : ℤ} (ht : i₀ + (J : ℤ) < t) (j : ℕ)
    (hStatB : HasLaw (backlogAgg i₀ B t)
      (lindleyStationaryMeasure ((μ.map (reportedAgg J R (i₀ + (J : ℤ)))).map (fun r ↦ r - c)))
      μ) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    let π := lindleyStationaryMeasure (μR.map (fun r ↦ r - c))
    uncondBacklogFactorExp μ i₀ J B R C t j = ∫ w, condBacklogFactorExp μR w c j ∂π :=
  uncondBacklogFactorExp_eq_integral_of_indep hAx hStat hC (by omega) j hStatB
    ((IndepFun_iff_Indep _ _ μ).mpr (indep_future_walkStep_backlogAgg hAx hStat ht).symm)

/-- **Markov tower identity for `delayedCondBacklogFactorExp`**: for `m ≥ 1`,
`h_j(b, m; c) = E[g_j(B_m; c) | B_1 = b]` under `walkStepLaw μR`. -/
theorem delayedCondBacklogFactorExp_succ_eq_integral {μR : Measure ℝ} [IsProbabilityMeasure μR]
    (b : ℝ) {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) (hInt : Integrable id μR) (j : ℕ) :
    delayedCondBacklogFactorExp μR b m c j =
      ∫ u : WalkStepSpace, condBacklogFactorExp μR (lindleyWait b u (fun _ ↦ c) (m - 1)) c j
        ∂(walkStepLaw μR) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  simp only [delayedCondBacklogFactorExp_succ]
  let P : Measure WalkStepSpace := walkStepLaw μR
  let pref : WalkStepSpace → (Fin k → ℝ) := fun u i ↦ u i
  let tail : WalkStepSpace → WalkStepSpace := (shift ℝ)^[k]
  let w0 : (Fin k → ℝ) → ℝ := fun p ↦
    lindleyWait b (fun n ↦ if h : n < k then p ⟨n, h⟩ else 0) (fun _ ↦ c) k
  let F : (Fin k → ℝ) × WalkStepSpace → ℝ := fun q ↦
    detUnprocessedReported (w0 q.1) (q.2 0) c *
      ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait (w0 q.1) q.2 (fun _ ↦ c) l) c
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have htail_meas : Measurable tail := measurable_shift_iterate k
  have hInd : IndepFun pref tail P := by
    have hindep_coord : iIndepFun (fun n (u : WalkStepSpace) ↦ u n) P := by
      change iIndepFun (fun n (u : WalkStepSpace) ↦ u n) (walkStepLaw μR)
      rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
    have hset := hindep_coord.indepFun_set (Set.Iio k) (Set.Ici k)
      (Set.disjoint_left.mpr fun n hn1 hn2 ↦
        not_lt_of_ge (Set.mem_Ici.mp hn2) (Set.mem_Iio.mp hn1)) measurable_pi_apply
    have heq1 : pref = (fun (z : ∀ _ : Set.Iio k, ℝ) (i : Fin k) ↦ z ⟨i.val, i.isLt⟩) ∘
        fun u (i : Set.Iio k) ↦ u i := rfl
    have heq2 : tail = (fun (z : ∀ _ : Set.Ici k, ℝ) (n : ℕ) ↦
        z ⟨n + k, Nat.le_add_left k n⟩) ∘ fun u (i : Set.Ici k) ↦ u i := by
      ext u n; exact shift_iterate_apply k n u
    rw [heq1, heq2]
    exact hset.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.val, i.isLt⟩ : Set.Iio k))
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (⟨n + k, Nat.le_add_left k n⟩ : Set.Ici k))
  have htail_mp : MeasurePreserving tail P P := by
    change MeasurePreserving ((shift ℝ)^[k]) (walkStepLaw μR) (walkStepLaw μR)
    rw [walkStepLaw_def]
    exact (Measure.ergodic_shift_infinitePi_const μR).toMeasurePreserving.iterate k
  have hprod_map : P.map (fun u ↦ (pref u, tail u)) = (P.map pref).prod P := by
    rw [hInd.map_prod_eq_prod_map_map hpref_meas.aemeasurable htail_meas.aemeasurable,
      htail_mp.map_eq]
  have hw0_eq : ∀ u : WalkStepSpace, w0 (pref u) = lindleyWait b u (fun _ ↦ c) k := fun u ↦
    lindleyWait_congr_of_lt (fun n hn ↦ by simp [pref, hn]) (fun _ _ ↦ rfl)
  have hF_comp : (fun u : WalkStepSpace ↦
      detUnprocessedReported (lindleyWait b u (fun _ ↦ c) k) (u k) c *
        ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) (k + l)) c) =
      fun u ↦ F (pref u, tail u) := by
    ext u; dsimp only [F]; rw [hw0_eq u]
    have hwait (l : ℕ) :
        lindleyWait (lindleyWait b u (fun _ ↦ c) k) (tail u) (fun _ ↦ c) l =
          lindleyWait b u (fun _ ↦ c) (k + l) := by
      rw [lindleyWait_add]
      exact lindleyWait_congr_of_lt (fun r _ ↦ by simp [tail, Nat.add_comm]) (fun _ _ ↦ rfl)
    rw [show tail u 0 = u k by simp [tail]]; congr 1
    exact Finset.prod_congr rfl fun l _ ↦ by rw [hwait l]
  have hw0_meas : Measurable w0 :=
    measurable_lindleyWait measurable_const
      (fun n _ ↦ by
        by_cases hn : n < k
        · simp only [hn, ↓reduceDIte]; exact measurable_pi_apply (⟨n, hn⟩ : Fin k)
        · simp [hn])
      (fun _ _ ↦ measurable_const)
  have hF_meas : Measurable F :=
    (measurable_detUnproc_comp (hw0_meas.comp measurable_fst)
      ((measurable_pi_apply 0).comp measurable_snd) measurable_const).mul
      (Finset.measurable_prod _ fun l _ ↦ measurable_detBacklogRetention.comp
        ((measurable_lindleyWait (hw0_meas.comp measurable_fst)
          (fun r _ ↦ (measurable_pi_apply r).comp measurable_snd)
          (fun _ _ ↦ measurable_const)).prodMk measurable_const))
  have hint_k : Integrable (fun u : WalkStepSpace ↦ u k) P := by
    have hlawk := hasLaw_eval_walkStepLaw μR k
    exact (integrable_map_measure aestronglyMeasurable_id hlawk.aemeasurable).mp
      (by rwa [hlawk.map_eq])
  have hint_P : Integrable (fun u ↦ F (pref u, tail u)) P :=
    hint_k.norm.mono' ((hF_meas.comp (hpref_meas.prodMk htail_meas)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ by
        rw [← congrFun hF_comp u]; exact norm_detFactorProd_le _ _ _ hc _ j)
  have _ : IsProbabilityMeasure (P.map pref) :=
    (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
  have hint_prod : Integrable F ((P.map pref).prod P) := by
    rw [← hprod_map, integrable_map_measure hF_meas.aestronglyMeasurable
      (hpref_meas.prodMk htail_meas).aemeasurable]; exact hint_P
  calc ∫ u : WalkStepSpace, detUnprocessedReported (lindleyWait b u (fun _ ↦ c) k) (u k) c *
        ∏ l ∈ Finset.Icc 1 j, detBacklogRetention (lindleyWait b u (fun _ ↦ c) (k + l)) c ∂P
      = ∫ u, F (pref u, tail u) ∂P := by simp_rw [hF_comp]
    _ = ∫ q, F q ∂(P.map (fun u ↦ (pref u, tail u))) :=
        (integral_map (hpref_meas.prodMk htail_meas).aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂((P.map pref).prod P) := by rw [hprod_map]
    _ = ∫ p, (∫ v, F (p, v) ∂P) ∂(P.map pref) := integral_prod F hint_prod
    _ = ∫ u, (∫ v, F (pref u, v) ∂P) ∂P := integral_map hpref_meas.aemeasurable
          (hF_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    _ = ∫ u, condBacklogFactorExp μR (lindleyWait b u (fun _ ↦ c) k) c j ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
          simp only [F, hw0_eq u, condBacklogFactorExp_apply, P])

private lemma abs_condBacklogFactorExp_le {μR : Measure ℝ} [IsProbabilityMeasure μR]
    (hInt : Integrable id μR) {c : ℝ} (hc : 0 ≤ c) (b' : ℝ) (j : ℕ) :
    |condBacklogFactorExp μR b' c j| ≤ ∫ r, |r| ∂μR := by
  rw [condBacklogFactorExp_apply, ← Real.norm_eq_abs]
  have hlaw0 := hasLaw_eval_walkStepLaw μR 0
  have habs : Integrable abs μR := hInt.abs
  have hint_norm : Integrable (fun u : WalkStepSpace ↦ |u 0|) (walkStepLaw μR) :=
    (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
      hlaw0.aemeasurable).mp (by rw [hlaw0.map_eq]; exact habs)
  have hmap := integral_map hlaw0.aemeasurable continuous_abs.measurable.aestronglyMeasurable
  rw [hlaw0.map_eq] at hmap
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_norm
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq hmap.symm)
  simpa only [Real.norm_eq_abs] using norm_detFactorProd_le b' (u 0) c hc _ j

/-- Conditional-expectation Markov tower bridge:
`E[g_j(B_{t+m-1}; c) | σ(B_t)] = h_j(B_t, m; c)` almost surely for `t > i₀ + J` and `m ≥ 1`. -/
theorem condExp_condBacklogFactorExp_eq_delayed [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c) {t : ℤ} (ht : i₀ + (J : ℤ) < t)
    {m : ℕ} (hm1 : 1 ≤ m) (j : ℕ) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    μ[fun ω' ↦ condBacklogFactorExp μR (backlogAgg i₀ B (t + ((m - 1 : ℕ) : ℤ)) ω') c j |
        MeasurableSpace.comap (backlogAgg i₀ B t) inferInstance] =ᵐ[μ]
      fun ω ↦ delayedCondBacklogFactorExp μR (backlogAgg i₀ B t ω) m c j := by
  intro μR
  let X : Ω → ℝ := backlogAgg i₀ B t
  let Y : Ω → WalkStepSpace := fun ω (n : ℕ) ↦ reportedAgg J R (t + (n : ℤ)) ω
  let Φ : (ℝ × WalkStepSpace) × WalkStepSpace → ℝ := fun q ↦
    detUnprocessedReported (lindleyWait q.1.1 q.1.2 (fun _ ↦ c) (m - 1)) (q.2 0) c *
      ∏ l ∈ Finset.Icc 1 j, detBacklogRetention
        (lindleyWait (lindleyWait q.1.1 q.1.2 (fun _ ↦ c) (m - 1)) q.2 (fun _ ↦ c) l) c
  let f : ℝ × WalkStepSpace → ℝ := fun p ↦
    condBacklogFactorExp μR (lindleyWait p.1 p.2 (fun _ ↦ c) (m - 1)) c j
  have hwait1 : Measurable (fun q : (ℝ × WalkStepSpace) × WalkStepSpace ↦
      lindleyWait q.1.1 q.1.2 (fun _ ↦ c) (m - 1)) :=
    (measurable_lindleyWait_const_pi c (m - 1)).comp measurable_fst
  have hΦ_meas : Measurable Φ :=
    (measurable_detUnproc_comp hwait1 ((measurable_pi_apply 0).comp measurable_snd)
      measurable_const).mul (Finset.measurable_prod _ fun l _ ↦ measurable_detBacklogRetention.comp
      ((measurable_lindleyWait hwait1 (fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)
        (fun _ _ ↦ measurable_const)).prodMk measurable_const))
  have hf_sm : StronglyMeasurable f := by
    have hf_eq : f = fun p ↦ ∫ v, Φ (p, v) ∂(walkStepLaw μR) := by
      ext p; simp [f, Φ, condBacklogFactorExp_apply]
    rw [hf_eq]; exact hΦ_meas.stronglyMeasurable.integral_prod_right'
  have hcomp : (fun ω' ↦ condBacklogFactorExp μR (backlogAgg i₀ B (t + ((m - 1 : ℕ) : ℤ)) ω') c j) =
      fun ω' ↦ f (X ω', Y ω') := by
    ext ω'; simp only [f, X, Y]; rw [backlogAgg_shift_eq_lindleyWait hAx (t₀ := t) (by omega) hC]
  have hR_meas : Measurable (reportedAgg J R (i₀ + (J : ℤ))) :=
    measurable_reportedAgg hAx (i₀ + (J : ℤ))
  have _ : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff hR_meas.aemeasurable).mpr inferInstance
  have hR_int : Integrable id μR :=
    (integrable_map_measure aestronglyMeasurable_id hR_meas.aemeasurable).mpr
      hStat.integrable_reported
  have hc_nn : 0 ≤ c := by
    have hNon : Nonempty Ω := by
      by_contra h
      have hu : μ Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
      simp [measure_univ] at hu
    have hpos := hAx.capacity_pos (i₀ + (J : ℤ)) (by omega) (Classical.arbitrary Ω)
    rw [hC] at hpos; exact hpos.le
  have hYm : Measurable Y := measurable_pi_iff.mpr fun n ↦ measurable_reportedAgg hAx _
  have hint_μ : Integrable (fun ω' ↦ f (X ω', Y ω')) μ :=
    (integrable_const (∫ r, |r| ∂μR)).mono'
      (hf_sm.comp_measurable ((measurable_backlogAgg hAx t).prodMk hYm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]; exact abs_condBacklogFactorExp_le hR_int hc_nn _ j)
  have hlawY := hasLaw_future_reportedAgg_walkStepLaw hAx hStat (t₀ := t) (by omega)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (measurable_iff_comap_le.mp (measurable_backlogAgg hAx t))
    (measurable_iff_comap_le.mpr le_rfl) hYm (indep_future_walkStep_backlogAgg hAx hStat ht)
    hf_sm hint_μ
  rw [hcomp]
  filter_upwards [hce] with ω hω
  rw [hω, hlawY.map_eq]
  exact (delayedCondBacklogFactorExp_succ_eq_integral (X ω) hm1 hc_nn hR_int j).symm

end MarkovBridges

end Papers.arxiv_2409_09091

end
