module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10785.ConditionalPrediction

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional Mean Hedging in a Jump-Diffusion Model with Transaction Costs

This module formalizes the discrete-time trading framework, Riemann--Stieltjes proportional
transaction-cost integral limit, conditional gain formulas, and Conditional Mean Hedging (CMH)
characterization from Sections 2, 3, and 4 of Almani, Shokrollahi, and Sottinen, *Hedging in
Jump Diffusion Model with Transaction Costs* (`arXiv:2408.10785v1`), proved under standard Lean
axioms on canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* `Papers.«arxiv-2408.10785».TradingGrid`, `Papers.«arxiv-2408.10785».DiscreteStrategy`,
  `Papers.«arxiv-2408.10785».strategyAt`, `Papers.«arxiv-2408.10785».discreteHoldingProcess`,
  `Papers.«arxiv-2408.10785».IsAdaptedDiscreteStrategy`, and
  `Papers.«arxiv-2408.10785».IsPredictableDiscreteStrategy` — discrete rebalancing schedules and
  piecewise constant trading strategies.
* `Papers.«arxiv-2408.10785».TaggedPartition`,
  `Papers.«arxiv-2408.10785».riemannStieltjesCostSum`,
  `Papers.«arxiv-2408.10785».riemannStieltjesCostSum_eq`,
  `Papers.«arxiv-2408.10785».tendsto_riemannStieltjesCostSum`, and
  `Papers.«arxiv-2408.10785».ae_leftContinuousAt_jdPrice` — partition evaluation and mesh-zero
  limit of the total-variation transaction cost integral together with almost-sure left-continuity
  of the jump-diffusion spot price at fixed trading dates.
* `Papers.«arxiv-2408.10785».portfolioValue`, `Papers.«arxiv-2408.10785».condMeanSpot`,
  `Papers.«arxiv-2408.10785».condSecondMomentSpot`, `Papers.«arxiv-2408.10785».condMeanBSValue`,
  `Papers.«arxiv-2408.10785».condSpotMulBSValue`, and
  `Papers.«arxiv-2408.10785».condExp_portfolioValue_succ` — self-financing portfolio dynamics with
  proportional transaction costs and conditional gain identities (`lmm: Gains`, `eq: VNi`,
  `eq: hat_VNi`).
* `Papers.«arxiv-2408.10785».IsCMHStrategy`, `Papers.«arxiv-2408.10785».cmh_step_iff`,
  `Papers.«arxiv-2408.10785».cmh_iff`, `Papers.«arxiv-2408.10785».cmh_long_of_gt`,
  `Papers.«arxiv-2408.10785».cmh_short_of_lt`, `Papers.«arxiv-2408.10785».cmhEmpiricalTheta`,
  `Papers.«arxiv-2408.10785».cmhTheoreticalTheta`, and
  `Papers.«arxiv-2408.10785».not_cmh_of_theta_lt` — definition and explicit characterization of CMH
  strategies (`dfn: CMH`, `thm: CMH`), long/short branches (`eq: Long`, `eq: Short`), and the
  feasibility obstruction when `θ^N_{t_i} < θ^π_{t_i}` (`eq: theta_N`, `eq: theta_p`).

## Source correspondence

* `HedgingWJ.tex` lines 199--217 (Section 2): piecewise constant strategy, `eq:kappa`, `dfn: CMH`,
  `eq:cm-hedge`.
* `HedgingWJ.tex` lines 306--393 (Section 3): `lmm: Gains` (`eq: hat_Si`, `eq: hat_S2i`,
  `eq: hat_Vi`, `eq: hat_SVi`, `eq: VNi`, `eq: hat_VNi`, `eq: V_lim`), `thm: CMH`
  (`eq: recursive`), and Remark 3.1 (`eq: Long`, `eq: Short`).
* `HedgingWJ.tex` lines 395--405 (Section 4): Remark 4.1 (`eq: theta_N`, `eq: theta_p`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

/-! ### 1. Trading Grids and Discrete-Time Strategies -/

section TradingStrategy

/-- A discrete trading schedule `0 = t_0 < t_1 < ⋯ < t_n = T` with `n` trading intervals
`[t_i, t_{i+1})`. -/
structure TradingGrid (n : ℕ) where
  /-- Trading time points `t_0, t_1, …, t_n`. -/
  times : Fin (n + 1) → ℝ≥0
  /-- Trading begins at `t_0 = 0`. -/
  zero_eq : times 0 = 0
  /-- Trading times are strictly increasing. -/
  strictMono : StrictMono times

/-- Extensionality for `TradingGrid`. -/
theorem TradingGrid.ext {n : ℕ} {g₁ g₂ : TradingGrid n} (h : g₁.times = g₂.times) :
    g₁ = g₂ := by
  cases g₁; cases g₂; subst h; rfl

/-- The terminal maturity `T = t_n` of a trading grid. -/
def TradingGrid.maturity {n : ℕ} (grid : TradingGrid n) : ℝ≥0 :=
  grid.times (Fin.last n)

/-- Unfolding lemma for `TradingGrid.maturity`. -/
theorem TradingGrid.maturity_def {n : ℕ} (grid : TradingGrid n) :
    grid.maturity = grid.times (Fin.last n) := by rfl

/-- Each trading step `i : Fin n` satisfies `t_i < t_{i+1}`. -/
theorem TradingGrid.times_lt_succ {n : ℕ} (grid : TradingGrid n) (i : Fin n) :
    grid.times i.castSucc < grid.times i.succ :=
  grid.strictMono i.castSucc_lt_succ

/-- Each trading step `i : Fin n` satisfies `t_i ≤ t_{i+1}`. -/
theorem TradingGrid.times_le_succ {n : ℕ} (grid : TradingGrid n) (i : Fin n) :
    grid.times i.castSucc ≤ grid.times i.succ :=
  (grid.times_lt_succ i).le

/-- Each right endpoint `t_{i+1}` (`i : Fin n`) is strictly positive. -/
theorem TradingGrid.times_succ_pos {n : ℕ} (grid : TradingGrid n) (i : Fin n) :
    0 < grid.times i.succ := by
  rw [← grid.zero_eq]
  exact grid.strictMono (Fin.succ_pos i)

/-- A discrete-time trading strategy `π^N` on an `n`-period grid, recording the risky-asset
holdings `π^N_{t_i}` held on `[t_i, t_{i+1})` for `i : Fin n` and the terminal holding
`π^N_{t_n}` chosen at `t_n`. -/
structure DiscreteStrategy (n : ℕ) (Ω : Type*) where
  /-- Risky-asset position `π^N_{t_i}` held on `[t_i, t_{i+1})` for `i = 0, …, n - 1`. -/
  holdings : Fin n → Ω → ℝ
  /-- Risky-asset position `π^N_{t_n}` at the terminal trading time `t_n`. -/
  terminalHolding : Ω → ℝ

/-- The discrete-time holding `π^N_{t_i}` indexed by `i : Fin (n + 1)`, returning
`holdings j` for `i = j.castSucc` and `terminalHolding` for `i = Fin.last n`. -/
def strategyAt {n : ℕ} {Ω : Type*} (πN : DiscreteStrategy n Ω) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  Fin.lastCases (πN.terminalHolding ω) (fun j ↦ πN.holdings j ω) i

/-- Unfolding lemma for `strategyAt`. -/
theorem strategyAt_def {n : ℕ} {Ω : Type*} (πN : DiscreteStrategy n Ω) (i : Fin (n + 1))
    (ω : Ω) :
    strategyAt πN i ω = Fin.lastCases (πN.terminalHolding ω) (fun j ↦ πN.holdings j ω) i := by
  rfl

/-- Evaluation of `strategyAt` on an interior trading index `i.castSucc`. -/
@[simp]
theorem strategyAt_castSucc {n : ℕ} {Ω : Type*} (πN : DiscreteStrategy n Ω) (i : Fin n)
    (ω : Ω) :
    strategyAt πN i.castSucc ω = πN.holdings i ω := by
  rw [strategyAt_def, Fin.lastCases_castSucc]

/-- Evaluation of `strategyAt` at the terminal trading index `Fin.last n`. -/
@[simp]
theorem strategyAt_last {n : ℕ} {Ω : Type*} (πN : DiscreteStrategy n Ω) (ω : Ω) :
    strategyAt πN (Fin.last n) ω = πN.terminalHolding ω := by
  rw [strategyAt_def, Fin.lastCases_last]

/-- Continuous-time piecewise constant holding process
`π^N_u = ∑_{i=0}^{n-1} π^N_{t_i} 𝟙_{[t_i, t_{i+1})}(u)`. -/
def discreteHoldingProcess {n : ℕ} {Ω : Type*} (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n,
    Set.indicator (Set.Ico (grid.times i.castSucc) (grid.times i.succ))
      (fun _ ↦ πN.holdings i ω) u

/-- Unfolding lemma for `discreteHoldingProcess`. -/
theorem discreteHoldingProcess_def {n : ℕ} {Ω : Type*} (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (u : ℝ≥0) (ω : Ω) :
    discreteHoldingProcess grid πN u ω =
      ∑ i : Fin n,
        Set.indicator (Set.Ico (grid.times i.castSucc) (grid.times i.succ))
          (fun _ ↦ πN.holdings i ω) u := by rfl

/-- Pointwise evaluation lemma for `discreteHoldingProcess`. -/
@[simp]
theorem discreteHoldingProcess_apply {n : ℕ} {Ω : Type*} (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (u : ℝ≥0) (ω : Ω) :
    discreteHoldingProcess grid πN u ω =
      ∑ i : Fin n,
        Set.indicator (Set.Ico (grid.times i.castSucc) (grid.times i.succ))
          (fun _ ↦ πN.holdings i ω) u := by rfl

/-- On each half-open trading interval `[t_i, t_{i+1})`, `discreteHoldingProcess` equals
`π^N_{t_i}`. -/
theorem discreteHoldingProcess_eq_of_mem_Ico {n : ℕ} {Ω : Type*} (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (i : Fin n) {u : ℝ≥0}
    (hu : u ∈ Set.Ico (grid.times i.castSucc) (grid.times i.succ)) (ω : Ω) :
    discreteHoldingProcess grid πN u ω = πN.holdings i ω := by
  rw [discreteHoldingProcess_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hu _
  · intro j _ hji
    refine Set.indicator_of_notMem (fun hj ↦ hji ?_) _
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      exact absurd (hj.2.trans_le (grid.strictMono.monotone hle)) (not_lt_of_ge hu.1)
    · exact rfl
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      exact absurd (hu.2.trans_le (grid.strictMono.monotone hle)) (not_lt_of_ge hj.1)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Adaptedness of a discrete strategy `π^N` to a filtration `ℱ`: `π^N_{t_i}` is
`ℱ_{t_i}`-measurable for every `i : Fin (n + 1)`. -/
def IsAdaptedDiscreteStrategy {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) : Prop :=
  ∀ i : Fin (n + 1), Measurable[ℱ (grid.times i)] (strategyAt πN i)

/-- Unfolding equivalence for `IsAdaptedDiscreteStrategy`. -/
theorem isAdaptedDiscreteStrategy_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} :
    IsAdaptedDiscreteStrategy ℱ grid πN ↔
      ∀ i : Fin (n + 1), Measurable[ℱ (grid.times i)] (strategyAt πN i) := by
  rfl

/-- Predictability of a discrete strategy `π^N` relative to `ℱ`: `π^N_{t_0}` is
`ℱ_{t_0}`-measurable, and at each time `t_i` the next target position `π^N_{t_{i+1}}` is chosen
`ℱ_{t_i}`-measurably. -/
def IsPredictableDiscreteStrategy {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) : Prop :=
  Measurable[ℱ (grid.times 0)] (strategyAt πN 0) ∧
    ∀ i : Fin n, Measurable[ℱ (grid.times i.castSucc)] (strategyAt πN i.succ)

/-- Unfolding equivalence for `IsPredictableDiscreteStrategy`. -/
theorem isPredictableDiscreteStrategy_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} :
    IsPredictableDiscreteStrategy ℱ grid πN ↔
      Measurable[ℱ (grid.times 0)] (strategyAt πN 0) ∧
        ∀ i : Fin n, Measurable[ℱ (grid.times i.castSucc)] (strategyAt πN i.succ) := by
  rfl

/-- Every predictable discrete strategy is adapted. -/
theorem IsPredictableDiscreteStrategy.isAdapted {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω}
    (hpred : IsPredictableDiscreteStrategy ℱ grid πN) :
    IsAdaptedDiscreteStrategy ℱ grid πN := by
  intro i
  refine Fin.cases hpred.1 (fun j ↦ ?_) i
  exact (hpred.2 j).mono (ℱ.mono (grid.times_le_succ j)) le_rfl

end TradingStrategy

/-! ### 2. Riemann--Stieltjes Transaction Cost Limit and Left-Continuity -/

section RiemannStieltjesCost

/-- A tagged partition `a = u_0 < u_1 < ⋯ < u_m = b` of `[a, b]` with `m` subintervals and sample
tags `u^*_j ∈ [u_j, u_{j+1}]`. -/
structure TaggedPartition (a b : ℝ≥0) (m : ℕ) where
  /-- Partition nodes `u_0 < u_1 < ⋯ < u_m`. -/
  points : Fin (m + 1) → ℝ≥0
  /-- Sample tags `u^*_j ∈ [u_j, u_{j+1}]` for `j = 0, …, m - 1`. -/
  tags : Fin m → ℝ≥0
  /-- Left endpoint `u_0 = a`. -/
  left_eq : points 0 = a
  /-- Right endpoint `u_m = b`. -/
  right_eq : points (Fin.last m) = b
  /-- Strictly increasing partition nodes. -/
  strictMono : StrictMono points
  /-- Sample tags belong to their subintervals. -/
  tag_mem : ∀ j : Fin m, tags j ∈ Set.Icc (points j.castSucc) (points j.succ)

/-- The mesh `|Λ| = max_{0 ≤ j < m} (u_{j+1} - u_j)` of a tagged partition. -/
def TaggedPartition.mesh {a b : ℝ≥0} {m : ℕ} (Λ : TaggedPartition a b m) : ℝ≥0 :=
  Finset.univ.sup fun j : Fin m ↦ Λ.points j.succ - Λ.points j.castSucc

/-- Unfolding lemma for `TaggedPartition.mesh`. -/
theorem TaggedPartition.mesh_def {a b : ℝ≥0} {m : ℕ} (Λ : TaggedPartition a b m) :
    Λ.mesh = Finset.univ.sup fun j : Fin m ↦ Λ.points j.succ - Λ.points j.castSucc := by rfl

/-- Each subinterval length `u_{j+1} - u_j` is bounded by `Λ.mesh`. -/
theorem TaggedPartition.sub_le_mesh {a b : ℝ≥0} {m : ℕ} (Λ : TaggedPartition a b m) (j : Fin m) :
    Λ.points j.succ - Λ.points j.castSucc ≤ Λ.mesh := by
  rw [TaggedPartition.mesh_def]
  exact Finset.le_sup (f := fun i : Fin m ↦ Λ.points i.succ - Λ.points i.castSucc)
    (Finset.mem_univ j)

/-- For a nonempty partition (`m = k + 1`), the final sample tag `u^*_k` satisfies `u^*_k ≤ b`
and `dist (u^*_k) b ≤ Λ.mesh`. -/
theorem TaggedPartition.last_tag_bounds {a b : ℝ≥0} {k : ℕ} (Λ : TaggedPartition a b (k + 1)) :
    Λ.tags (Fin.last k) ≤ b ∧ dist (Λ.tags (Fin.last k)) b ≤ (Λ.mesh : ℝ) := by
  let jLast : Fin (k + 1) := Fin.last k
  have hmem := Λ.tag_mem jLast
  have hright : Λ.points jLast.succ = b := by
    simpa [jLast] using Λ.right_eq
  have hle_b : Λ.tags jLast ≤ b := le_trans hmem.2 (le_of_eq hright)
  have hsub : b - Λ.points jLast.castSucc ≤ Λ.mesh := by
    calc b - Λ.points jLast.castSucc
        = Λ.points jLast.succ - Λ.points jLast.castSucc := by rw [hright]
      _ ≤ Λ.mesh := Λ.sub_le_mesh jLast
  refine ⟨hle_b, ?_⟩
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle_b)), neg_sub]
  have hlow : (b : ℝ) - (Λ.mesh : ℝ) ≤ (Λ.points jLast.castSucc : ℝ) := by
    have h1 : ((b - Λ.points jLast.castSucc : ℝ≥0) : ℝ) ≤ (Λ.mesh : ℝ) :=
      NNReal.coe_le_coe.mpr hsub
    have hle_pt : Λ.points jLast.castSucc ≤ b := hmem.1.trans hle_b
    rw [NNReal.coe_sub hle_pt] at h1
    linarith
  have htag_low : (Λ.points jLast.castSucc : ℝ) ≤ (Λ.tags jLast : ℝ) :=
    NNReal.coe_le_coe.mpr hmem.1
  linarith

/-- The Riemann--Stieltjes total-variation transaction cost sum over a tagged partition `Λ` of
`[a, b]` for a right-continuous step strategy taking value `πCur` on `[a, b)` and `πNext` at `b`:
`∑_{j=0}^{m-1} κ * S_{u^*_j} * |π^N_{u_{j+1}} - π^N_{u_j}|` (`eq: V_lim`). -/
def riemannStieltjesCostSum (S : ℝ≥0 → ℝ) (κ πCur πNext : ℝ) {a b : ℝ≥0} {m : ℕ}
    (Λ : TaggedPartition a b m) : ℝ :=
  let hold : ℝ≥0 → ℝ := fun u ↦ if u < b then πCur else πNext
  ∑ j : Fin m, κ * S (Λ.tags j) * |hold (Λ.points j.succ) - hold (Λ.points j.castSucc)|

/-- Unfolding lemma for `riemannStieltjesCostSum`. -/
theorem riemannStieltjesCostSum_def (S : ℝ≥0 → ℝ) (κ πCur πNext : ℝ) {a b : ℝ≥0} {m : ℕ}
    (Λ : TaggedPartition a b m) :
    riemannStieltjesCostSum S κ πCur πNext Λ =
      let hold : ℝ≥0 → ℝ := fun u ↦ if u < b then πCur else πNext
      ∑ j : Fin m, κ * S (Λ.tags j) * |hold (Λ.points j.succ) - hold (Λ.points j.castSucc)| := by
  rfl

/-- Exact collapse of `riemannStieltjesCostSum` for every partition with `m = k + 1 ≥ 1`
subintervals: all interior jumps vanish and only the final jump at `b` contributes, giving
`κ * S (u^*_k) * |πNext - πCur|`. -/
theorem riemannStieltjesCostSum_eq (S : ℝ≥0 → ℝ) (κ πCur πNext : ℝ) {a b : ℝ≥0} {k : ℕ}
    (Λ : TaggedPartition a b (k + 1)) :
    riemannStieltjesCostSum S κ πCur πNext Λ =
      κ * S (Λ.tags (Fin.last k)) * |πNext - πCur| := by
  rw [riemannStieltjesCostSum_def]
  dsimp only
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hcast : Λ.points (Fin.last k).castSucc < b :=
      lt_of_lt_of_eq (Λ.strictMono (Fin.lt_def.mpr (by simp))) Λ.right_eq
    have hsucc : Λ.points (Fin.last (k + 1)) = b := Λ.right_eq
    simp [hcast, hsucc]
  · intro j _ hj
    have hcast : Λ.points j.castSucc < b :=
      lt_of_lt_of_eq
        (Λ.strictMono (lt_of_lt_of_le (Fin.lt_def.mpr (by simp)) (Fin.le_last j.succ)))
        Λ.right_eq
    have hsucc_lt : j.succ < Fin.last (k + 1) := by
      rw [Fin.lt_def, Fin.val_succ, Fin.val_last]
      have hjv : j.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (Fin.val_ne_of_ne hj)
      omega
    have hsucc : Λ.points j.succ < b :=
      lt_of_lt_of_eq (Λ.strictMono hsucc_lt) Λ.right_eq
    simp [hcast, hsucc]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last k)) hmem

/-- **Mesh-zero limit of the transaction-cost Riemann--Stieltjes sum (`eq: V_lim` → `eq: VNi`)**:
if `S` is left-continuous at `b`, then along any filter of nonempty tagged partitions `Λ_r` of
`[a, b]` whose mesh `|Λ_r| → 0`, the Riemann--Stieltjes cost sum converges to
`κ * S b * |πNext - πCur|`. -/
theorem tendsto_riemannStieltjesCostSum {ι : Type*} {l : Filter ι}
    {S : ℝ≥0 → ℝ} (κ πCur πNext : ℝ) {a b : ℝ≥0}
    (hS : Filter.Tendsto S (𝓝[<] b) (𝓝 (S b)))
    {m : ι → ℕ} (Λ : ∀ r : ι, TaggedPartition a b (m r + 1))
    (hmesh : Filter.Tendsto (fun r ↦ (Λ r).mesh) l (𝓝 0)) :
    Filter.Tendsto (fun r ↦ riemannStieltjesCostSum S κ πCur πNext (Λ r)) l
      (𝓝 (κ * S b * |πNext - πCur|)) := by
  have hS_le : Filter.Tendsto S (𝓝[≤] b) (𝓝 (S b)) := by
    rw [← Set.Iio_union_right, nhdsWithin_union, nhdsWithin_singleton, Filter.tendsto_sup]
    exact ⟨hS, tendsto_pure_nhds S b⟩
  have htag_nhds : Filter.Tendsto (fun r ↦ (Λ r).tags (Fin.last (m r))) l (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun r ↦ ((Λ r).last_tag_bounds).2) ?_
    simpa using NNReal.tendsto_coe.mpr hmesh
  have htag_le : Filter.Tendsto (fun r ↦ (Λ r).tags (Fin.last (m r))) l (𝓝[≤] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htag_nhds
      (Eventually.of_forall fun r ↦ ((Λ r).last_tag_bounds).1)
  have hS_tag : Filter.Tendsto (fun r ↦ S ((Λ r).tags (Fin.last (m r)))) l (𝓝 (S b)) :=
    hS_le.comp htag_le
  have hlim : Filter.Tendsto
      (fun r ↦ κ * S ((Λ r).tags (Fin.last (m r))) * |πNext - πCur|) l
      (𝓝 (κ * S b * |πNext - πCur|)) :=
    (tendsto_const_nhds.mul hS_tag).mul tendsto_const_nhds
  refine hlim.congr fun r ↦ ?_
  exact (riemannStieltjesCostSum_eq S κ πCur πNext (Λ r)).symm

section LeftContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

private lemma tendsto_prob_poisson_sub_ne_zero (hJD : IsJumpDiffusion P lam F W N ξ)
    {t : ℝ≥0} {u : ℕ → ℝ≥0} (hut : ∀ k : ℕ, u k ≤ t)
    (hu_lim : Filter.Tendsto u atTop (𝓝 t)) :
    Filter.Tendsto (fun k : ℕ ↦ P {ω | N (u k) ω ≠ N t ω}) atTop (𝓝 0) := by
  have hP_prob : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have hmeas_eq : ∀ k : ℕ,
      P {ω | N (u k) ω ≠ N t ω} =
        1 - ENNReal.ofReal (Real.exp (-((lam * (t - u k) : ℝ≥0) : ℝ))) := by
    intro k
    let diffN : Ω → ℕ := fun ω ↦ N t ω - N (u k) ω
    have hdiff_meas : Measurable diffN :=
      (hJD.isPoisson.measurable t).sub (hJD.isPoisson.measurable (u k))
    have hset : {ω | N (u k) ω ≠ N t ω} = (diffN ⁻¹' ({0} : Set ℕ))ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
        diffN]
      have hle : N (u k) ω ≤ N t ω := hJD.isPoisson.monotone ω (hut k)
      omega
    have hlaw : HasLaw diffN (poissonMeasure (lam * (t - u k))) P :=
      hJD.isPoisson.hasLaw_sub (hut k)
    have hmeas0 : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton 0
    have hmap0 : P (diffN ⁻¹' ({0} : Set ℕ)) = poissonMeasure (lam * (t - u k)) {0} := by
      rw [← hlaw.map_eq, Measure.map_apply hdiff_meas hmeas0]
    rw [hset, prob_compl_eq_one_sub (hdiff_meas hmeas0), hmap0, poissonMeasure_singleton]
    simp
  simp_rw [hmeas_eq]
  have hsub_lim : Filter.Tendsto (fun k : ℕ ↦ ((lam * (t - u k) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((t - u k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      have hsub : Filter.Tendsto (fun k : ℕ ↦ (t : ℝ) - (u k : ℝ)) atTop (𝓝 ((t : ℝ) - (t : ℝ))) :=
        tendsto_const_nhds.sub (NNReal.tendsto_coe.mpr hu_lim)
      rw [sub_self] at hsub
      refine hsub.congr fun k ↦ ?_
      exact (NNReal.coe_sub (hut k)).symm
    simpa using tendsto_const_nhds.mul h1
  have hexp_lim : Filter.Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-((lam * (t - u k) : ℝ≥0) : ℝ)))) atTop (𝓝 1) := by
    have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
    have hcomp := (hcont.tendsto 0).comp hsub_lim
    simpa [Function.comp_def] using hcomp
  have hsub1 : Continuous (fun y : ℝ≥0∞ ↦ 1 - y) := ENNReal.continuous_sub_left (by simp)
  have hcomp2 := (hsub1.tendsto 1).comp hexp_lim
  simpa [Function.comp_def] using hcomp2

/-- Almost surely, the jump-diffusion asset price `S_s = jdPrice S₀ μ σ W N ξ s` is
left-continuous at any fixed positive time `t > 0` (`lmm: Gains`). -/
theorem ae_leftContinuousAt_jdPrice (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun s : ℝ≥0 ↦ jdPrice S₀ μ σ W N ξ s ω) (𝓝[<] t)
      (𝓝 (jdPrice S₀ μ σ W N ξ t ω)) := by
  let u : ℕ → ℝ≥0 := fun k ↦ t * (k : ℝ≥0) / ((k : ℝ≥0) + 1)
  have hu_lt : ∀ k : ℕ, u k < t := by
    intro k
    dsimp only [u]
    rw [div_lt_iff₀ (by positivity)]
    have hlt : (k : ℝ≥0) < (k : ℝ≥0) + 1 := lt_add_of_pos_right _ zero_lt_one
    simpa [mul_comm] using mul_lt_mul_of_pos_left hlt ht
  have hu_lim : Filter.Tendsto u atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hreal : Filter.Tendsto (fun k : ℕ ↦ (t : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) atTop
        (𝓝 ((t : ℝ) * 1)) := by
      refine tendsto_const_nhds.mul ?_
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine (by simpa using h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1))
        atTop (𝓝 1)).congr fun k ↦ ?_
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [mul_one] at hreal
    refine hreal.congr fun k ↦ ?_
    dsimp only [u]
    push_cast
    ring
  let bad : Set Ω := ⋂ k : ℕ, {ω | N (u k) ω ≠ N t ω}
  have hbad_zero : P bad = 0 := by
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto' (tendsto_prob_poisson_sub_ne_zero hJD (fun k ↦ (hu_lt k).le) hu_lim)
      fun k ↦ ?_
    exact measure_mono (Set.iInter_subset _ k)
  have hae_nojump : ∀ᵐ ω ∂P, ∃ k : ℕ, N (u k) ω = N t ω := by
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ k : ℕ, N (u k) ω = N t ω} = bad := by
      ext ω
      simp [bad]
    rw [hcompl]
    exact hbad_zero
  filter_upwards [hJD.isBrownian.cont, hae_nojump] with ω hW_cont ⟨k, hNk⟩
  have hBS_cont : Continuous (fun s : ℝ≥0 ↦ bsPrice S₀ μ σ W s ω) := by
    have heq : (fun s : ℝ≥0 ↦ bsPrice S₀ μ σ W s ω) =
        fun s : ℝ≥0 ↦ S₀ * Real.exp ((μ - σ ^ 2 / 2) * (s : ℝ) + σ * W s ω) :=
      funext (bsPrice_apply S₀ μ σ W · ω)
    rw [heq]
    fun_prop
  have hBS_lt : Filter.Tendsto (fun s : ℝ≥0 ↦ bsPrice S₀ μ σ W s ω) (𝓝[<] t)
      (𝓝 (bsPrice S₀ μ σ W t ω)) :=
    (hBS_cont.tendsto t).mono_left nhdsWithin_le_nhds
  have hJF_ev : ∀ᶠ s in 𝓝[<] t, jumpFactor N ξ s ω = jumpFactor N ξ t ω := by
    filter_upwards [Ioo_mem_nhdsLT (hu_lt k)] with s hs
    have hNs : N s ω = N t ω := by
      have h1 : N (u k) ω ≤ N s ω := hJD.isPoisson.monotone ω hs.1.le
      have h2 : N s ω ≤ N t ω := hJD.isPoisson.monotone ω hs.2.le
      omega
    simp [hNs]
  have hJF_lt : Filter.Tendsto (fun s : ℝ≥0 ↦ jumpFactor N ξ s ω) (𝓝[<] t)
      (𝓝 (jumpFactor N ξ t ω)) :=
    tendsto_const_nhds.congr' (hJF_ev.mono fun _ h ↦ h.symm)
  have heq_jd : (fun s : ℝ≥0 ↦ jdPrice S₀ μ σ W N ξ s ω) =
      fun s : ℝ≥0 ↦ bsPrice S₀ μ σ W s ω * jumpFactor N ξ s ω :=
    funext (jdPrice_def S₀ μ σ W N ξ · ω)
  rw [heq_jd, jdPrice_def]
  exact hBS_lt.mul hJF_lt

/-- Almost surely, the jump-diffusion asset price `S_s` is left-continuous at every positive
trading date `t_{i+1}` (`i : Fin n`) of a `TradingGrid n`. -/
theorem ae_forall_leftContinuousAt_jdPrice_grid (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {n : ℕ} (grid : TradingGrid n) :
    ∀ᵐ ω ∂P, ∀ i : Fin n,
      Filter.Tendsto (fun s : ℝ≥0 ↦ jdPrice S₀ μ σ W N ξ s ω)
        (𝓝[<] (grid.times i.succ)) (𝓝 (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω)) := by
  rw [ae_all_iff]
  exact fun i ↦ ae_leftContinuousAt_jdPrice hJD S₀ μ σ (grid.times_succ_pos i)

end LeftContinuity

end RiemannStieltjesCost

/-! ### 3. Portfolio Value Dynamics and Conditional Gain Identities (`lmm: Gains`) -/

section PortfolioGains

/-- Self-financing portfolio value `V^{π^N, κ}_{t_k}` at trading grid nodes `k : Fin (n + 1)`
under proportional transaction cost rate `κ` (`eq:kappa`, `eq: VNi`). -/
def portfolioValue {n : ℕ} {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V₀ : ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) : Fin (n + 1) → Ω → ℝ :=
  Fin.induction (fun _ ↦ V₀) fun i prev ω ↦
    prev ω + πN.holdings i ω * (S (grid.times i.succ) ω - S (grid.times i.castSucc) ω) -
      κ * S (grid.times i.succ) ω * |strategyAt πN i.succ ω - πN.holdings i ω|

/-- Initial portfolio value at `t_0` equals `V₀`. -/
@[simp]
theorem portfolioValue_zero {n : ℕ} {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V₀ : ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (ω : Ω) :
    portfolioValue S κ V₀ grid πN 0 ω = V₀ := by
  simp [portfolioValue]

/-- **One-step portfolio value increment (`eq: VNi`, Lemma 3.1)**:
`V^{π^N, κ}_{t_{i+1}} = V^{π^N, κ}_{t_i} + π^N_{t_i} ΔS_{t_{i+1}} - κ S_{t_{i+1}} |Δπ^N_{t_{i+1}}|`.
-/
@[simp]
theorem portfolioValue_succ {n : ℕ} {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V₀ : ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    portfolioValue S κ V₀ grid πN i.succ ω =
      portfolioValue S κ V₀ grid πN i.castSucc ω +
        πN.holdings i ω * (S (grid.times i.succ) ω - S (grid.times i.castSucc) ω) -
        κ * S (grid.times i.succ) ω * |strategyAt πN i.succ ω - πN.holdings i ω| := by
  simp [portfolioValue]

/-- Adaptedness of `portfolioValue` at every grid date `t_k` for an adapted discrete strategy
and an adapted asset price process. -/
theorem measurable_portfolioValue {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0 → Ω → ℝ} {grid : TradingGrid n}
    (hS : ∀ k : Fin (n + 1), Measurable[ℱ (grid.times k)] (S (grid.times k)))
    (κ V₀ : ℝ) {πN : DiscreteStrategy n Ω}
    (hadapt : IsAdaptedDiscreteStrategy ℱ grid πN) (k : Fin (n + 1)) :
    Measurable[ℱ (grid.times k)] (portfolioValue S κ V₀ grid πN k) := by
  refine Fin.induction ?_ ?_ k
  · rw [show portfolioValue S κ V₀ grid πN 0 = fun _ ↦ V₀ from
      funext (portfolioValue_zero _ _ _ _ _)]
    exact measurable_const
  · intro i ih
    have hle : ℱ (grid.times i.castSucc) ≤ ℱ (grid.times i.succ) :=
      ℱ.mono (grid.times_le_succ i)
    have hVi : Measurable[ℱ (grid.times i.succ)] (portfolioValue S κ V₀ grid πN i.castSucc) :=
      ih.mono hle le_rfl
    have hhold : Measurable[ℱ (grid.times i.succ)] (πN.holdings i) := by
      have h0 : Measurable[ℱ (grid.times i.castSucc)] (strategyAt πN i.castSucc) :=
        hadapt i.castSucc
      rw [show strategyAt πN i.castSucc = πN.holdings i from
        funext (strategyAt_castSucc πN i)] at h0
      exact h0.mono hle le_rfl
    have hSc : Measurable[ℱ (grid.times i.succ)] (S (grid.times i.castSucc)) :=
      (hS i.castSucc).mono hle le_rfl
    have hSn : Measurable[ℱ (grid.times i.succ)] (S (grid.times i.succ)) := hS i.succ
    have hnext : Measurable[ℱ (grid.times i.succ)] (strategyAt πN i.succ) := hadapt i.succ
    have heq : portfolioValue S κ V₀ grid πN i.succ =
        fun ω ↦ portfolioValue S κ V₀ grid πN i.castSucc ω +
          πN.holdings i ω * (S (grid.times i.succ) ω - S (grid.times i.castSucc) ω) -
          κ * S (grid.times i.succ) ω * |strategyAt πN i.succ ω - πN.holdings i ω| :=
      funext (portfolioValue_succ S κ V₀ grid πN i)
    rw [heq]
    exact (hVi.add (m := ℱ (grid.times i.succ))
      (hhold.mul (m := ℱ (grid.times i.succ))
        (hSn.sub (m := ℱ (grid.times i.succ)) hSc))).sub (m := ℱ (grid.times i.succ))
      ((measurable_const.mul (m := ℱ (grid.times i.succ)) hSn).mul
        (m := ℱ (grid.times i.succ))
        (continuous_norm.measurable.comp (hnext.sub (m := ℱ (grid.times i.succ)) hhold)))

/-- Integrability of `portfolioValue` at step `i.succ` from step `i.castSucc` integrability. -/
theorem integrable_portfolioValue_succ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ≥0 → Ω → ℝ} {κ V₀ : ℝ} {grid : TradingGrid n}
    {πN : DiscreteStrategy n Ω} {i : Fin n}
    (hIntVi : Integrable (portfolioValue S κ V₀ grid πN i.castSucc) P)
    (hIntCur : Integrable (fun ω ↦ πN.holdings i ω * S (grid.times i.castSucc) ω) P)
    (hIntNext : Integrable (fun ω ↦ πN.holdings i ω * S (grid.times i.succ) ω) P)
    (hIntCost : Integrable (fun ω ↦
      |strategyAt πN i.succ ω - πN.holdings i ω| * S (grid.times i.succ) ω) P) :
    Integrable (portfolioValue S κ V₀ grid πN i.succ) P := by
  have heq : portfolioValue S κ V₀ grid πN i.succ =
      fun ω ↦ (portfolioValue S κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * S (grid.times i.castSucc) ω) +
        (πN.holdings i ω * S (grid.times i.succ) ω -
          κ * (|strategyAt πN i.succ ω - πN.holdings i ω| * S (grid.times i.succ) ω)) := by
    ext ω
    rw [portfolioValue_succ]
    ring
  rw [heq]
  exact (hIntVi.sub hIntCur).add (hIntNext.sub (hIntCost.const_mul κ))

/-- Conditional mean spot price `Ŝ_t(u) = S_u exp((μ + λ ε_1)(t - u))` (`eq: hat_S`,
`eq: hat_Si`). -/
def condMeanSpot {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) : ℝ :=
  jdPrice S₀ μ σ W N ξ u ω *
    Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * ((t : ℝ) - (u : ℝ)))

/-- Unfolding lemma for `condMeanSpot`. -/
theorem condMeanSpot_def {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) :
    condMeanSpot S₀ μ σ lam F W N ξ u t ω =
      jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * ((t : ℝ) - (u : ℝ))) := by rfl

/-- Pointwise evaluation lemma for `condMeanSpot`. -/
@[simp]
theorem condMeanSpot_apply {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) :
    condMeanSpot S₀ μ σ lam F W N ξ u t ω =
      jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * ((t : ℝ) - (u : ℝ))) := by rfl

/-- Positivity of `condMeanSpot` whenever `S₀ > 0` and `ξ j ω > -1`. -/
theorem condMeanSpot_pos {Ω : Type*} {S₀ : ℝ} (hS₀ : 0 < S₀) (μ σ : ℝ) (lam : ℝ≥0)
    (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (u t : ℝ≥0) (ω : Ω) :
    0 < condMeanSpot S₀ μ σ lam F W N ξ u t ω :=
  mul_pos (jdPrice_pos hS₀ μ σ hξ u ω) (Real.exp_pos _)

/-- Conditional second moment of the spot price
`Ŝ²_t(u) = S_u² exp((2 μ + σ² + 2 λ ε_1 + λ ε_2)(t - u))` (`eq: hat_S2`, `eq: hat_S2i`). -/
def condSecondMomentSpot {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) : ℝ :=
  (jdPrice S₀ μ σ W N ξ u ω) ^ 2 *
    Real.exp ((2 * μ + σ ^ 2 + 2 * (lam : ℝ) * jumpMoment F 1 +
      (lam : ℝ) * jumpMoment F 2) * ((t : ℝ) - (u : ℝ)))

/-- Unfolding lemma for `condSecondMomentSpot`. -/
theorem condSecondMomentSpot_def {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) :
    condSecondMomentSpot S₀ μ σ lam F W N ξ u t ω =
      (jdPrice S₀ μ σ W N ξ u ω) ^ 2 *
        Real.exp ((2 * μ + σ ^ 2 + 2 * (lam : ℝ) * jumpMoment F 1 +
          (lam : ℝ) * jumpMoment F 2) * ((t : ℝ) - (u : ℝ))) := by rfl

/-- Pointwise evaluation lemma for `condSecondMomentSpot`. -/
@[simp]
theorem condSecondMomentSpot_apply {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) :
    condSecondMomentSpot S₀ μ σ lam F W N ξ u t ω =
      (jdPrice S₀ μ σ W N ξ u ω) ^ 2 *
        Real.exp ((2 * μ + σ ^ 2 + 2 * (lam : ℝ) * jumpMoment F 1 +
          (lam : ℝ) * jumpMoment F 2) * ((t : ℝ) - (u : ℝ))) := by rfl

/-- Conditional mean of the background Black--Scholes replicating portfolio `g(t, S^BS_t)` given
`ℱ_u` (`eq: hat_f`, `eq: hat_Vi`). -/
def condMeanBSValue {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ z, g t (bsPrice S₀ μ σ W u ω *
    Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u)

/-- Unfolding lemma for `condMeanBSValue`. -/
theorem condMeanBSValue_def {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) :
    condMeanBSValue S₀ μ σ W g u t ω =
      ∫ z, g t (bsPrice S₀ μ σ W u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by rfl

/-- Pointwise evaluation lemma for `condMeanBSValue`. -/
@[simp]
theorem condMeanBSValue_apply {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) :
    condMeanBSValue S₀ μ σ W g u t ω =
      ∫ z, g t (bsPrice S₀ μ σ W u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by rfl

/-- Gaussian density representation of `condMeanBSValue` for `u < t` (`eq: hat_Vi`). -/
theorem condMeanBSValue_eq_integral_pdf {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) {u t : ℝ≥0} (hut : u < t) (ω : Ω) :
    condMeanBSValue S₀ μ σ W g u t ω =
      ∫ z, g t (bsPrice S₀ μ σ W u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) *
          gaussianPDFReal 0 (t - u) z := by
  have hv : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  rw [condMeanBSValue_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (E := ℝ) hv]
  congr 1 with z
  simp only [smul_eq_mul]
  rw [mul_comm]

/-- Conditional expectation of the cross-product `S_t · g(t, S^BS_t)` given `ℱ_u`
(`eq: hat_sf`, `eq: hat_SVi`). -/
def condSpotMulBSValue {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) : ℝ :=
  jdPrice S₀ μ σ W N ξ u ω *
    Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
    ∫ z, Real.exp (σ * z) * g t (bsPrice S₀ μ σ W u ω *
      Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u)

/-- Unfolding lemma for `condSpotMulBSValue`. -/
theorem condSpotMulBSValue_def {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) :
    condSpotMulBSValue S₀ μ σ lam F W N ξ g u t ω =
      jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ∫ z, Real.exp (σ * z) * g t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
  rfl

/-- Pointwise evaluation lemma for `condSpotMulBSValue`. -/
@[simp]
theorem condSpotMulBSValue_apply {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (u t : ℝ≥0) (ω : Ω) :
    condSpotMulBSValue S₀ μ σ lam F W N ξ g u t ω =
      jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ∫ z, Real.exp (σ * z) * g t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) ∂gaussianReal 0 (t - u) := by
  rfl

/-- Gaussian density representation of `condSpotMulBSValue` for `u < t` (`eq: hat_SVi`). -/
theorem condSpotMulBSValue_eq_integral_pdf {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    {u t : ℝ≥0} (hut : u < t) (ω : Ω) :
    condSpotMulBSValue S₀ μ σ lam F W N ξ g u t ω =
      jdPrice S₀ μ σ W N ξ u ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ))) *
        ∫ z, Real.exp (σ * z) * g t (bsPrice S₀ μ σ W u ω *
          Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * z)) *
            gaussianPDFReal 0 (t - u) z := by
  have hv : t - u ≠ 0 := (tsub_pos_of_lt hut).ne'
  rw [condSpotMulBSValue_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (E := ℝ) hv]
  congr 1; congr 1 with z
  simp only [smul_eq_mul]
  ring

section ConditionalStepLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

/-- Conditional mean spot identity on a trading step `[t_i, t_{i+1}]` (`eq: hat_Si`). -/
theorem condExp_jdPrice_step (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {n : ℕ} (grid : TradingGrid n) (i : Fin n)
    (hmom : Integrable (fun x : ℝ ↦ x) F) :
    P[jdPrice S₀ μ σ W N ξ (grid.times i.succ) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) :=
  hJD.condExp_jdPrice_one S₀ μ σ (grid.times_le_succ i) hmom

/-- Conditional second moment spot identity on a trading step `[t_i, t_{i+1}]` (`eq: hat_S2i`). -/
theorem condExp_jdPrice_sq_step (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {n : ℕ} (grid : TradingGrid n) (i : Fin n)
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F) :
    P[fun ω ↦ (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2 |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) :=
  hJD.condExp_jdPrice_two S₀ μ σ (grid.times_le_succ i) hmom1 hmom2

/-- Conditional Black--Scholes portfolio value on a trading step `[t_i, t_{i+1}]`
(`eq: hat_Vi`). -/
theorem condExp_bsValue_step (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {n : ℕ} (grid : TradingGrid n) (i : Fin n) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (g (grid.times i.succ : ℝ)))
    (hint : Integrable (fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P) :
    P[fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) :=
  hJD.condExp_comp_bsPrice S₀ μ σ (grid.times_le_succ i) hg hint

/-- Conditional cross-product `S_{t_{i+1}} · g(t_{i+1}, S^BS_{t_{i+1}})` on a trading step
`[t_i, t_{i+1}]` (`eq: hat_SVi`). -/
theorem condExp_jdPrice_mul_bsValue_step (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ : ℝ) {n : ℕ} (grid : TradingGrid n) (i : Fin n) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (g (grid.times i.succ : ℝ)))
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hint : Integrable (fun ω ↦ jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
      g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P) :
    P[fun ω ↦ jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) :=
  hJD.condExp_jdPrice_mul_comp_bsPrice S₀ μ σ (grid.times_le_succ i) hg hmom hint

/-- **Conditional expected portfolio value (`eq: hat_VNi`, Lemma 3.1)**:
for a predictable step `i : Fin n` where `π^N_{t_i}` and `π^N_{t_{i+1}}` are `ℱ_{t_i}`-measurable,
`E[V^{π^N, κ}_{t_{i+1}} | ℱ_{t_i}]` equals
`V^{π^N, κ}_{t_i} + π^N_{t_i}(Ŝ_{t_{i+1}}(t_i) - S_{t_i}) - κ Ŝ_{t_{i+1}}(t_i) |Δπ^N_{t_{i+1}}|`
almost surely. -/
theorem condExp_portfolioValue_succ (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ κ V₀ : ℝ) {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hnext_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (strategyAt πN i.succ))
    (hIntVi : Integrable (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc) P)
    (hIntCur : Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) P)
    (hIntNext : Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCost : Integrable (fun ω ↦ |strategyAt πN i.succ ω - πN.holdings i ω| *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P) :
    P[portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.succ |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      fun ω ↦ portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) -
        κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω *
          |strategyAt πN i.succ ω - πN.holdings i ω| := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let baseFn : Ω → ℝ := fun ω ↦
    portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
      πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω
  let coeffFn : Ω → ℝ := fun ω ↦
    πN.holdings i ω - κ * |strategyAt πN i.succ ω - πN.holdings i ω|
  let spotNext : Ω → ℝ := jdPrice S₀ μ σ W N ξ (grid.times i.succ)
  have hsplit : portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.succ =
      baseFn + coeffFn * spotNext := by
    ext ω
    simp only [Pi.add_apply, Pi.mul_apply, baseFn, coeffFn, spotNext, portfolioValue_succ]
    ring
  have hbase_meas : StronglyMeasurable[ℱ (grid.times i.castSucc)] baseFn :=
    (hVi_meas.sub (m := ℱ (grid.times i.castSucc))
      (hcur_meas.mul (m := ℱ (grid.times i.castSucc))
        (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.castSucc)))).stronglyMeasurable
  have hcoeff_meas : StronglyMeasurable[ℱ (grid.times i.castSucc)] coeffFn :=
    (hcur_meas.sub (m := ℱ (grid.times i.castSucc))
      (measurable_const.mul (m := ℱ (grid.times i.castSucc))
        (continuous_norm.measurable.comp
          (hnext_meas.sub (m := ℱ (grid.times i.castSucc)) hcur_meas)))).stronglyMeasurable
  have hbase_int : Integrable baseFn P := hIntVi.sub hIntCur
  have hprod_int : Integrable (coeffFn * spotNext) P := by
    have heq : coeffFn * spotNext =
        fun ω ↦ πN.holdings i ω * spotNext ω -
          κ * (|strategyAt πN i.succ ω - πN.holdings i ω| * spotNext ω) := by
      ext ω
      simp only [Pi.mul_apply, coeffFn]
      ring
    rw [heq]
    exact hIntNext.sub (hIntCost.const_mul κ)
  have hspot_int : Integrable spotNext P :=
    hJD.integrable_jdPrice S₀ μ σ (grid.times i.succ) hmom
  rw [hsplit]
  have hce_add := condExp_add (μ := P) hbase_int hprod_int (ℱ (grid.times i.castSucc))
  have hce_base : P[baseFn | ℱ (grid.times i.castSucc)] = baseFn :=
    condExp_of_stronglyMeasurable (ℱ.le _) hbase_meas hbase_int
  have hce_mul := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := ℱ (grid.times i.castSucc)) hcoeff_meas hprod_int hspot_int
  have hce_spot := condExp_jdPrice_step hJD S₀ μ σ grid i hmom
  filter_upwards [hce_add, hce_mul, hce_spot] with ω h1 h2 h3
  rw [h1, Pi.add_apply, hce_base, h2, Pi.mul_apply, h3]
  simp only [baseFn, coeffFn]
  ring

end ConditionalStepLemmas

end PortfolioGains

/-! ### 4. Conditional Mean Hedging (`dfn: CMH`, `thm: CMH`, Remarks 3.1 & 4.1) -/

section ConditionalMeanHedging

/-- **Conditional Mean Hedging (`dfn: CMH`, `eq:cm-hedge`)**: a discrete-time strategy `π^N` is a
conditional mean hedging (CMH) strategy relative to the background Black--Scholes option value
function `g` if at every trading interval `[t_i, t_{i+1})`,
`E[V^{π^N, κ}_{t_{i+1}} | ℱ_{t_i}] = E[g(t_{i+1}, S^BS_{t_{i+1}}) | ℱ_{t_i}]` a.s. -/
def IsCMHStrategy {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) : Prop :=
  ∀ i : Fin n,
    P[portfolioValue S κ V₀ grid πN i.succ | ℱ (grid.times i.castSucc)] =ᵐ[P]
      P[fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
        ℱ (grid.times i.castSucc)]

/-- Unfolding equivalence for `IsCMHStrategy`. -/
theorem isCMHStrategy_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {S₀ μ σ κ V₀ : ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} :
    IsCMHStrategy P ℱ S W S₀ μ σ κ V₀ g grid πN ↔
      ∀ i : Fin n,
        P[portfolioValue S κ V₀ grid πN i.succ | ℱ (grid.times i.castSucc)] =ᵐ[P]
          P[fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
            ℱ (grid.times i.castSucc)] := by
  rfl

section CMHCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

/-- **One-step CMH characterization (`thm: CMH`, `eq: recursive`)**: for `S₀ > 0`, `κ > 0`, and
predictable holdings at step `i`, the CMH conditional-mean matching condition holds at step `i`
if and only if `|π^N_{t_{i+1}} - π^N_{t_i}|` equals
`(V^{π^N, κ}_{t_i} - V̂^π_{t_{i+1}}(t_i) + π^N_{t_i} ΔŜ_{t_{i+1}}(t_i)) / (κ Ŝ_{t_{i+1}}(t_i))`
almost surely. -/
theorem cmh_step_iff (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hg_int : Integrable (fun ω ↦
      g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hnext_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (strategyAt πN i.succ))
    (hIntVi : Integrable (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc) P)
    (hIntCur : Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) P)
    (hIntNext : Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCost : Integrable (fun ω ↦ |strategyAt πN i.succ ω - πN.holdings i ω| *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P) :
    P[portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.succ |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      P[fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] ↔
      ∀ᵐ ω ∂P,
        |strategyAt πN i.succ ω - πN.holdings i ω| =
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
            πN.holdings i ω *
              (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) /
            (κ *
              condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hLHS := condExp_portfolioValue_succ hJD S₀ μ σ κ V₀ grid πN i hmom
    hVi_meas hcur_meas hnext_meas hIntVi hIntCur hIntNext hIntCost
  have hRHS := condExp_bsValue_step hJD S₀ μ σ grid i hg_meas hg_int
  have h_ae_iff :
      (P[portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.succ |
          (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
            hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
        P[fun ω ↦ g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) |
          (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
            hJD.measurable_xi) (grid.times i.castSucc)]) ↔
      ∀ᵐ ω ∂P,
        portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω +
          πN.holdings i ω *
            (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
              jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) -
          κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω *
            |strategyAt πN i.succ ω - πN.holdings i ω| =
          condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω := by
    constructor
    · intro h
      filter_upwards [hLHS, hRHS, h] with ω h1 h2 h3
      rw [← h1, ← h2, h3]
    · intro h
      filter_upwards [hLHS, hRHS, h] with ω h1 h2 h3
      rw [h1, h2, h3]
  rw [h_ae_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    have hspot_pos : 0 < condMeanSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω :=
      condMeanSpot_pos hS₀ μ σ lam F hJD.jump_gt_neg_one _ _ ω
    have hden_ne : κ * condMeanSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω ≠ 0 :=
      mul_ne_zero hκ.ne' hspot_pos.ne'
    rw [eq_div_iff hden_ne]
    linarith
  · filter_upwards [h] with ω hω
    have hspot_pos : 0 < condMeanSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω :=
      condMeanSpot_pos hS₀ μ σ lam F hJD.jump_gt_neg_one _ _ ω
    have hden_ne : κ * condMeanSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω ≠ 0 :=
      mul_ne_zero hκ.ne' hspot_pos.ne'
    rw [eq_div_iff hden_ne] at hω
    linarith

/-- **Theorem 3.1 (`thm: CMH`, `eq: recursive`)**: for a predictable discrete strategy `π^N`,
`S₀ > 0`, and `κ > 0`, `π^N` is a Conditional Mean Hedging (CMH) strategy if and only if for
every trading step `i : Fin n`, `|π^N_{t_{i+1}} - π^N_{t_i}|` equals
`(V^{π^N, κ}_{t_i} - V̂^π_{t_{i+1}}(t_i) + π^N_{t_i} ΔŜ_{t_{i+1}}(t_i)) / (κ Ŝ_{t_{i+1}}(t_i))`
almost surely. -/
theorem cmh_iff (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (hpred : IsPredictableDiscreteStrategy
      (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
        hJD.measurable_xi) grid πN)
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ i : Fin n, Measurable (g (grid.times i.succ : ℝ)))
    (hg_int : ∀ i : Fin n, Integrable (fun ω ↦
      g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hmom : Integrable (fun x : ℝ ↦ x) F)
    (hIntVi : ∀ i : Fin n,
      Integrable (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc) P)
    (hIntCur : ∀ i : Fin n, Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) P)
    (hIntNext : ∀ i : Fin n, Integrable (fun ω ↦ πN.holdings i ω *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCost : ∀ i : Fin n, Integrable (fun ω ↦ |strategyAt πN i.succ ω - πN.holdings i ω| *
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P) :
    IsCMHStrategy P
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi)
        (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN ↔
      ∀ i : Fin n, ∀ᵐ ω ∂P,
        |strategyAt πN i.succ ω - πN.holdings i ω| =
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
            πN.holdings i ω *
              (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) /
            (κ *
              condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) := by
  rw [isCMHStrategy_iff]
  refine forall_congr' fun i ↦ ?_
  have hVi_meas := measurable_portfolioValue
    (fun k ↦ hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times k))
    κ V₀ hpred.isAdapted i.castSucc
  have hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i) := by
    have h0 := hpred.isAdapted i.castSucc
    rwa [show strategyAt πN i.castSucc = πN.holdings i from
      funext (strategyAt_castSucc πN i)] at h0
  exact cmh_step_iff hJD hS₀ hκ grid πN i (hg_meas i) (hg_int i) hmom
    hVi_meas hcur_meas (hpred.2 i) (hIntVi i) (hIntCur i) (hIntNext i) (hIntCost i)

end CMHCharacterization

/-! ### 5. Long/Short CMH Branches (`eq: Long`, `eq: Short`) and Feasibility (`Remark 4.1`) -/

section BranchesAndFeasibility

/-- **Long-position CMH update (`eq: Long`, Remark 3.1)**: if `π^N_{t_{i+1}} > π^N_{t_i}` and the
CMH modulus equation holds at `ω`, then `π^N_{t_{i+1}}` equals
`π^N_{t_i} + (V^{π^N, κ}_{t_i} - V̂^π_{t_{i+1}}(t_i) + π^N_{t_i} ΔŜ_{t_{i+1}}(t_i))`
divided by `κ Ŝ_{t_{i+1}}(t_i)`. -/
theorem cmh_long_of_gt {n : ℕ} {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {S₀ μ σ κ V₀ : ℝ} {lam : ℝ≥0} {F : Measure ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hgt : πN.holdings i ω < strategyAt πN i.succ ω)
    (hrec : |strategyAt πN i.succ ω - πN.holdings i ω| =
      (portfolioValue S κ V₀ grid πN i.castSucc ω -
        condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            S (grid.times i.castSucc) ω)) /
        (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω)) :
    strategyAt πN i.succ ω =
      πN.holdings i ω +
        (portfolioValue S κ V₀ grid πN i.castSucc ω -
          condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
          πN.holdings i ω *
            (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
              S (grid.times i.castSucc) ω)) /
          (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) := by
  rw [abs_of_pos (sub_pos.mpr hgt)] at hrec
  linarith

/-- **Short-position CMH update (`eq: Short`, Remark 3.1)**: if `π^N_{t_{i+1}} < π^N_{t_i}` and the
CMH modulus equation holds at `ω`, then `π^N_{t_{i+1}}` equals
`π^N_{t_i} - (V^{π^N, κ}_{t_i} - V̂^π_{t_{i+1}}(t_i) + π^N_{t_i} ΔŜ_{t_{i+1}}(t_i))`
divided by `κ Ŝ_{t_{i+1}}(t_i)`. -/
theorem cmh_short_of_lt {n : ℕ} {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {S₀ μ σ κ V₀ : ℝ} {lam : ℝ≥0} {F : Measure ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hlt : strategyAt πN i.succ ω < πN.holdings i ω)
    (hrec : |strategyAt πN i.succ ω - πN.holdings i ω| =
      (portfolioValue S κ V₀ grid πN i.castSucc ω -
        condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            S (grid.times i.castSucc) ω)) /
        (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω)) :
    strategyAt πN i.succ ω =
      πN.holdings i ω -
        (portfolioValue S κ V₀ grid πN i.castSucc ω -
          condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
          πN.holdings i ω *
            (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
              S (grid.times i.castSucc) ω)) /
          (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) := by
  rw [abs_of_neg (sub_neg.mpr hlt)] at hrec
  linarith

/-- Empirical conditional portfolio value before transaction costs
`θ^N_{t_i} = V^{π^N, κ}_{t_i} + π^N_{t_i} (Ŝ_{t_{i+1}}(t_i) - S_{t_i})` (`eq: theta_N`,
Remark 4.1(1)). -/
def cmhEmpiricalTheta {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω +
    πN.holdings i ω *
      (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
        jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)

/-- Unfolding lemma for `cmhEmpiricalTheta`. -/
theorem cmhEmpiricalTheta_def {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    cmhEmpiricalTheta S₀ μ σ κ V₀ lam F W N ξ grid πN i ω =
      portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) := by rfl

/-- Pointwise evaluation lemma for `cmhEmpiricalTheta`. -/
@[simp]
theorem cmhEmpiricalTheta_apply {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0)
    (F : Measure ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    cmhEmpiricalTheta S₀ μ σ κ V₀ lam F W N ξ grid πN i ω =
      portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) := by rfl

/-- Theoretical conditional Black--Scholes portfolio value
`θ^π_{t_i} = V̂^π_{t_{i+1}}(t_i)` (`eq: theta_p`, Remark 4.1(1)). -/
def cmhTheoreticalTheta {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) : ℝ :=
  condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω

/-- Unfolding lemma for `cmhTheoreticalTheta`. -/
theorem cmhTheoreticalTheta_def {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    cmhTheoreticalTheta S₀ μ σ W g grid i ω =
      condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω := by rfl

/-- Pointwise evaluation lemma for `cmhTheoreticalTheta`. -/
@[simp]
theorem cmhTheoreticalTheta_apply {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    cmhTheoreticalTheta S₀ μ σ W g grid i ω =
      condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω := by rfl

/-- **Infeasibility of CMH when `θ^N_{t_i} < θ^π_{t_i}` (Remark 4.1(1))**: if `S₀ > 0`, `κ > 0`,
`ξ j ω > -1`, and `θ^N_{t_i}(ω) < θ^π_{t_i}(ω)`, then the right-hand side of `eq: recursive` is
strictly negative while `|x - π^N_{t_i}(ω)| ≥ 0`, so no real choice `x ∈ ℝ` of `π^N_{t_{i+1}}(ω)`
can satisfy the CMH equation at `ω`. -/
theorem not_cmh_of_theta_lt {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {lam : ℝ≥0} {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) {g : ℝ → ℝ → ℝ} {grid : TradingGrid n}
    {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hlt : cmhEmpiricalTheta S₀ μ σ κ V₀ lam F W N ξ grid πN i ω <
      cmhTheoreticalTheta S₀ μ σ W g grid i ω) (x : ℝ) :
    |x - πN.holdings i ω| ≠
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) /
        (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hspot_pos : 0 < condMeanSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω :=
    condMeanSpot_pos hS₀ μ σ lam F hξ _ _ ω
  have hden_pos : 0 < κ * condMeanSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω :=
    mul_pos hκ hspot_pos
  have hnum_neg :
      portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) < 0 := by
    rw [cmhEmpiricalTheta_def, cmhTheoreticalTheta_def] at hlt
    linarith
  have hrhs_neg :
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        condMeanBSValue S₀ μ σ W g (grid.times i.castSucc) (grid.times i.succ) ω +
        πN.holdings i ω *
          (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) /
        (κ * condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω) < 0 :=
    div_neg_of_neg_of_pos hnum_neg hden_pos
  have habs_nonneg : 0 ≤ |x - πN.holdings i ω| := abs_nonneg _
  linarith

end BranchesAndFeasibility

end ConditionalMeanHedging

end Papers.arxiv_2408_10785
