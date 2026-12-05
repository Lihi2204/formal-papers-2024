/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mohamed Abouelmaati, Sylvester
   Aboagye, Hina Tabassum, "Joint Spectrum Partitioning and Power Allocation for Energy
   Efficient Semi-Integrated Sensing and Communications", arXiv:2404.18187 (v1),
   https://arxiv.org/abs/2404.18187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Papers.arxiv_2404_18187.ConvexOptimization

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Efficiency Maximization and Dinkelbach Parametric Reformulation

Formalization of the Section III.B fractional energy efficiency (EE) problem (\ref{eepp1}),
non-convexity of the EE objective, and Dinkelbach parametric subproblem (\ref{eepp3}) of
Abouelmaati, Aboagye, and Tabassum (`arXiv:2404.18187v1`) under standard Lean axioms:

* **Problem (\ref{eepp1}) regularity** (`Writeup.tex:82,252-273`): positivity and uniform
  two-sided bounds on `totalPower` over `feasibleSet net`, continuity and global attainment of
  `energyEfficiency` on `feasibleSet net`, and power-budget monotonicity.
* **Non-convexity of EE** (`Writeup.tex:82,292`): explicit proofs that `energyEfficiency` is
  neither concave nor convex on `posOrthant`.
* **Parametric subproblem (\ref{eepp3})** (`Writeup.tex:292-311`): `dinkelbachMaxObj net η` and
  master value function `dinkelbachMaxVal net η`, exact duality bridges with
  `Optimization.dinkelbachObj` / `Optimization.dinkelbachVal`, concavity, continuity, and
  global attainment of every parametric subproblem.

## Main declarations

* `Papers.«arxiv-2404.18187».totalPower_pos_of_mem_feasibleSet`,
  `Papers.«arxiv-2404.18187».totalPower_ge_lowerBound`,
  `Papers.«arxiv-2404.18187».totalPower_le_upperBound`: denominator bounds on `feasibleSet net`.
* `Papers.«arxiv-2404.18187».exists_isMaxOn_energyEfficiency`,
  `Papers.«arxiv-2404.18187».sSup_energyEfficiency_mono_pMax`: EE attainment and budget
  monotonicity.
* `Papers.«arxiv-2404.18187».not_concaveOn_energyEfficiency`,
  `Papers.«arxiv-2404.18187».not_convexOn_energyEfficiency`: non-convexity of EE on `posOrthant`.
* `Papers.«arxiv-2404.18187».dinkelbachMaxObj`, `Papers.«arxiv-2404.18187».dinkelbachMaxVal`:
  parametric subproblem objective $\mathcal{A}(P, \tau) - \eta \mathcal{B}(P)$ and value
  function $F(\eta)$ of (\ref{eepp3}).
* `Papers.«arxiv-2404.18187».concaveOn_dinkelbachMaxObj`,
  `Papers.«arxiv-2404.18187».exists_isMaxOn_dinkelbachMaxObj`,
  `Papers.«arxiv-2404.18187».isGreatest_dinkelbachMaxVal`: concavity and attainment of
  (\ref{eepp3}).
-/

public section

namespace Papers.arxiv_2404_18187

open Filter Set Topology
open scoped Pointwise

open SemiISaCNetwork

/-! ### 1. Fractional Energy Efficiency Problem (\ref{eepp1}): Bounds and Attainment -/

section FractionalProblem

/-- Total power `net.totalPower x.1` is strictly positive on `posOrthant` under `IsPhysical`. -/
theorem totalPower_pos_of_mem_posOrthant {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ posOrthant) :
    0 < net.totalPower x.1 :=
  totalPower_pos hnet ((mem_posOrthant_iff x).1 hx).1

/-- Total power `net.totalPower x.1` is strictly positive on `feasibleSet net` under
`IsPhysical`. -/
theorem totalPower_pos_of_mem_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) :
    0 < net.totalPower x.1 :=
  totalPower_pos_of_mem_posOrthant hnet (feasibleSet_subset_posOrthant net hx)

/-- Uniform lower bound `3 * powMin net + net.circuitPower ≤ net.totalPower x.1` on
`feasibleSet net`. -/
theorem totalPower_ge_lowerBound {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) :
    3 * powMin net + net.circuitPower ≤ net.totalPower x.1 := by
  have h0 := feasibleSet_pow_ge_powMin hnet hg hx 0
  have h1 := feasibleSet_pow_ge_powMin hnet hg hx 1
  have h2 := feasibleSet_pow_ge_powMin hnet hg hx 2
  rw [totalPower_def]
  linarith

/-- Positivity of the lower power bound `3 * powMin net + net.circuitPower` under `IsPhysical`,
`HasPosGains`, and positive QoS thresholds. -/
theorem lowerPowerBound_pos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm) :
    0 < 3 * powMin net + net.circuitPower := by
  have hpm := powMin_pos hnet hg hr hc
  have hcp := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.1
  linarith

/-- Uniform upper bound `net.totalPower x.1 ≤ net.pMax + net.circuitPower` on `feasibleSet net`. -/
theorem totalPower_le_upperBound {J : ℕ} {net : SemiISaCNetwork J}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) :
    net.totalPower x.1 ≤ net.pMax + net.circuitPower := by
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  rw [totalPower_def]
  linarith [hx.2.2.2.2.2.2.2]

/-- Continuity of `totalPower` on `feasibleSet net`. -/
theorem continuousOn_totalPower_feasibleSet {J : ℕ} (net : SemiISaCNetwork J) :
    ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) (feasibleSet net) :=
  (continuousOn_totalPower net).mono (feasibleSet_subset_posOrthant net)

/-- Continuity of `energyEfficiency` on `feasibleSet net`. -/
theorem continuousOn_energyEfficiency_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) :
    ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
      (feasibleSet net) :=
  (continuousOn_energyEfficiency hnet).mono (feasibleSet_subset_posOrthant net)

/-- Nonnegativity of `energyEfficiency` on `feasibleSet net`. -/
theorem energyEfficiency_nonneg_of_mem_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) :
    0 ≤ net.energyEfficiency x.1 x.2 := by
  have hxPos := (mem_posOrthant_iff x).1 (feasibleSet_subset_posOrthant net hx)
  exact energyEfficiency_nonneg hnet (fun s ↦ (hxPos.1 s).le) (fun s ↦ (hxPos.2 s).le)

/-- **Global attainment of EE problem (\ref{eepp1})**: on a nonempty feasible set under
`IsPhysical`, `HasPosGains`, and positive QoS thresholds, `energyEfficiency` attains its global
maximum on `feasibleSet net`. -/
theorem exists_isMaxOn_energyEfficiency {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    ∃ x ∈ feasibleSet net,
      IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
        (feasibleSet net) x :=
  (isCompact_feasibleSet hnet hg hr hc).exists_isMaxOn hne
    (continuousOn_energyEfficiency_feasibleSet hnet)

/-- Existence of a greatest element for `energyEfficiency '' feasibleSet net`. -/
theorem exists_isGreatest_energyEfficiency {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    ∃ ηStar, IsGreatest
      ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
        feasibleSet net) ηStar :=
  ((isCompact_feasibleSet hnet hg hr hc).image_of_continuousOn
    (continuousOn_energyEfficiency_feasibleSet hnet)).exists_isGreatest (hne.image _)

/-- Boundedness above of `energyEfficiency` on `feasibleSet net` under `IsPhysical`,
`HasPosGains`, and positive QoS thresholds. -/
theorem bddAbove_energyEfficiency_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) :
    BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
      feasibleSet net) :=
  ((isCompact_feasibleSet hnet hg hr hc).image_of_continuousOn
    (continuousOn_energyEfficiency_feasibleSet hnet)).bddAbove

/-- Modifying `pMax` leaves `energyEfficiency` unchanged. -/
@[simp, grind =] lemma energyEfficiency_with_pMax {J : ℕ} (net : SemiISaCNetwork J) (p : ℝ)
    (P τ : Fin 3 → ℝ) :
    ({net with pMax := p} : SemiISaCNetwork J).energyEfficiency P τ =
      net.energyEfficiency P τ := by
  simp [energyEfficiency_def, aggregateUtility_with_pMax, totalPower_def]

private lemma isPhysical_with_pMax' {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {p : ℝ} (hp : 0 < p) : ({net with pMax := p} : SemiISaCNetwork J).IsPhysical := by
  rw [isPhysical_iff] at hnet ⊢
  rcases hnet with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hp, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩

private lemma hasPosGains_with_pMax' {J : ℕ} {net : SemiISaCNetwork J} (hg : net.HasPosGains)
    (p : ℝ) : ({net with pMax := p} : SemiISaCNetwork J).HasPosGains := by
  rw [hasPosGains_iff] at hg ⊢
  exact hg

/-- Increasing the power budget $P_{\max}$ increases the optimal energy efficiency of
(\ref{eepp1}). -/
theorem sSup_energyEfficiency_mono_pMax {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) :
    sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
        feasibleSet {net with pMax := p₁}) ≤
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
        feasibleSet {net with pMax := p₂}) := by
  have hnet₂ := isPhysical_with_pMax' hnet (hp₁.trans_le hp)
  have hg₂ := hasPosGains_with_pMax' hg p₂
  have hr₂ : 0 < ({net with pMax := p₂} : SemiISaCNetwork J).qosRadar := hr
  have hc₂ : 0 < ({net with pMax := p₂} : SemiISaCNetwork J).qosComm := hc
  have hbdd₂ : BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
      feasibleSet {net with pMax := p₂}) := by
    simpa [energyEfficiency_with_pMax] using
      bddAbove_energyEfficiency_feasibleSet hnet₂ hg₂ hr₂ hc₂
  by_cases hne₁ : (feasibleSet {net with pMax := p₁}).Nonempty
  · exact csSup_le_csSup hbdd₂ (hne₁.image _)
      (Set.image_mono (feasibleSet_mono_pMax net hp))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne₁, Set.image_empty, Real.sSup_empty]
    by_cases hne₂ : (feasibleSet {net with pMax := p₂}).Nonempty
    · obtain ⟨y, hy⟩ := hne₂
      have h0 : 0 ≤ net.energyEfficiency y.1 y.2 := by
        simpa [energyEfficiency_with_pMax] using energyEfficiency_nonneg_of_mem_feasibleSet hnet₂ hy
      exact h0.trans (le_csSup hbdd₂ ⟨y, hy, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne₂, Set.image_empty, Real.sSup_empty]

/-- Modifying `qosRadar` and `qosComm` leaves `energyEfficiency` unchanged. -/
@[simp, grind =] lemma energyEfficiency_with_qos {J : ℕ} (net : SemiISaCNetwork J)
    (r c : ℝ) (P τ : Fin 3 → ℝ) :
    ({net with qosRadar := r, qosComm := c} : SemiISaCNetwork J).energyEfficiency P τ =
      net.energyEfficiency P τ := by
  simp [energyEfficiency_def, aggregateUtility_with_qos, totalPower_def]

private lemma isPhysical_with_qos' {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ({net with qosRadar := r, qosComm := c} : SemiISaCNetwork J).IsPhysical := by
  rw [isPhysical_iff] at hnet ⊢
  rcases hnet with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr, hc, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩

private lemma hasPosGains_with_qos' {J : ℕ} {net : SemiISaCNetwork J} (hg : net.HasPosGains)
    (r c : ℝ) : ({net with qosRadar := r, qosComm := c} : SemiISaCNetwork J).HasPosGains := by
  rw [hasPosGains_iff] at hg ⊢
  exact hg

/-- Higher QoS thresholds `(R_r, R_c)` decrease the optimal energy efficiency
(`Writeup.tex:428`). -/
theorem sSup_energyEfficiency_anti_qos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) {r₁ r₂ c₁ c₂ : ℝ} (hr₁ : 0 < r₁) (hc₁ : 0 < c₁) (hr : r₁ ≤ r₂)
    (hc : c₁ ≤ c₂) :
    sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
        feasibleSet {net with qosRadar := r₂, qosComm := c₂}) ≤
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
        feasibleSet {net with qosRadar := r₁, qosComm := c₁}) := by
  have hnet₁ := isPhysical_with_qos' hnet hr₁.le hc₁.le
  have hg₁ := hasPosGains_with_qos' hg r₁ c₁
  have hr₁' : 0 < ({net with qosRadar := r₁, qosComm := c₁} : SemiISaCNetwork J).qosRadar := hr₁
  have hc₁' : 0 < ({net with qosRadar := r₁, qosComm := c₁} : SemiISaCNetwork J).qosComm := hc₁
  have hbdd₁ : BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
      feasibleSet {net with qosRadar := r₁, qosComm := c₁}) := by
    simpa [energyEfficiency_with_qos] using
      bddAbove_energyEfficiency_feasibleSet hnet₁ hg₁ hr₁' hc₁'
  by_cases hne₂ : (feasibleSet {net with qosRadar := r₂, qosComm := c₂}).Nonempty
  · exact csSup_le_csSup hbdd₁ (hne₂.image _)
      (Set.image_mono (feasibleSet_anti_qos net hr hc))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne₂, Set.image_empty, Real.sSup_empty]
    by_cases hne₁ : (feasibleSet {net with qosRadar := r₁, qosComm := c₁}).Nonempty
    · obtain ⟨y, hy⟩ := hne₁
      have h0 : 0 ≤ net.energyEfficiency y.1 y.2 := by
        simpa [energyEfficiency_with_qos] using energyEfficiency_nonneg_of_mem_feasibleSet hnet₁ hy
      exact h0.trans (le_csSup hbdd₁ ⟨y, hy, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne₁, Set.image_empty, Real.sSup_empty]

/-- Unconditional joint non-vacuity and global EE attainment witness on Section IV
`benchmarkNetwork`. -/
theorem benchmarkNetwork_exists_isMaxOn_energyEfficiency :
    benchmarkNetwork.IsPhysical ∧ benchmarkNetwork.HasPosGains ∧
      0 < benchmarkNetwork.qosRadar ∧ 0 < benchmarkNetwork.qosComm ∧
      ∃ x ∈ feasibleSet benchmarkNetwork,
        IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ benchmarkNetwork.energyEfficiency y.1 y.2)
          (feasibleSet benchmarkNetwork) x :=
  ⟨benchmarkNetwork_isPhysical.1, benchmarkNetwork_isPhysical.2,
    by dsimp [benchmarkNetwork]; norm_num, by dsimp [benchmarkNetwork]; norm_num,
    exists_isMaxOn_energyEfficiency benchmarkNetwork_isPhysical.1 benchmarkNetwork_isPhysical.2
      (by dsimp [benchmarkNetwork]; norm_num) (by dsimp [benchmarkNetwork]; norm_num)
      benchmarkNetwork_feasibleSet_nonempty⟩

end FractionalProblem

/-! ### 2. Non-Concavity and Non-Convexity of (\ref{eepp1}) on `posOrthant` -/

section NonConvexity

private lemma miFun_pos_of_pos {W a b c x q : ℝ} (hW : 0 < W) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq : 0 < q) : 0 < miFun W a b c x q := by
  have hden : 0 < b * q + c * x := by positivity
  have hrat : 0 < a * q / (b * q + c * x) := div_pos (mul_pos ha hq) hden
  have hlog : 0 < Real.logb 2 (1 + a * q / (b * q + c * x)) :=
    Real.logb_pos one_lt_two (by linarith)
  rw [miFun_apply]
  positivity

private lemma aggregateUtility_const_pos {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains)
    (hprio : 0 < net.priority 0 + net.priority 1 + net.priority 2) :
    0 < net.aggregateUtility (fun _ ↦ 1) (fun _ ↦ 1 / 3) := by
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have hΓ := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : 0 < net.mi1 1 (1 / 3) := by
    rw [mi1_eq_miFun]
    exact miFun_pos_of_pos hW (radarCoeffA1_pos hnet hg) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (by norm_num) (by norm_num)
  have h2d : 0 < net.rate2d 1 (1 / 3) := by
    rw [rate2d_eq_rateFun, rateFun_eq_miFun_zero]
    exact miFun_pos_of_pos hW (commCoeffD2_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (by norm_num) (by norm_num)
  have h2u : 0 < net.mi2u 1 (1 / 3) := by
    rw [mi2u_eq_miFun]
    exact miFun_pos_of_pos hW (radarCoeffA2_pos hnet hg) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (by norm_num) (by norm_num)
  have h3 : 0 < net.rate3 1 (1 / 3) := by
    rw [rate3_eq_rateFun, rateFun_eq_miFun_zero]
    exact miFun_pos_of_pos hW (commCoeffD3_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (by norm_num) (by norm_num)
  rw [aggregateUtility_def]
  have hp0 := hΓ 0
  have hp1 := hΓ 1
  have hp2 := hΓ 2
  by_cases h0 : 0 < net.priority 0
  · nlinarith
  · by_cases h1p : 0 < net.priority 1
    · nlinarith
    · have h2p : 0 < net.priority 2 := by linarith
      nlinarith

private lemma miFun_ray_le_sqrt {W a b c t : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    miFun W a b c (1 / 3) t ≤
      (2 * W * Real.sqrt (1 + 3 * a / c) / (3 * Real.log 2)) * Real.sqrt t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc3 : 0 < c / 3 := by positivity
  have hden_le : c / 3 ≤ b * t + c * (1 / 3) := by
    have : 0 ≤ b * t := mul_nonneg hb (by linarith)
    linarith
  have harg1 : 1 ≤ 1 + a * t / (b * t + c * (1 / 3)) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg ha (by linarith)) (by positivity))
  have harg_le : 1 + a * t / (b * t + c * (1 / 3)) ≤ (1 + 3 * a / c) * t := by
    have h1 : a * t / (b * t + c * (1 / 3)) ≤ a * t / (c / 3) :=
      div_le_div_of_nonneg_left (by positivity) hc3 hden_le
    have h2 : a * t / (c / 3) = (3 * a / c) * t := by field_simp [hc.ne']
    nlinarith
  have hK : 0 < (1 + 3 * a / c) * t := by positivity
  have hlog_le : Real.log (1 + a * t / (b * t + c * (1 / 3))) ≤
      Real.log ((1 + 3 * a / c) * t) :=
    Real.log_le_log (by positivity) harg_le
  have hsqrt_log : Real.log ((1 + 3 * a / c) * t) ≤ 2 * Real.sqrt ((1 + 3 * a / c) * t) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hK)
    have hsq := Real.log_sqrt hK.le
    linarith
  have hsqrt_mul : Real.sqrt ((1 + 3 * a / c) * t) =
      Real.sqrt (1 + 3 * a / c) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  rw [miFun_apply, Real.logb]
  have hmul : W * (1 / 3) * (Real.log (1 + a * t / (b * t + c * (1 / 3))) / Real.log 2) ≤
      W * (1 / 3) * ((2 * (Real.sqrt (1 + 3 * a / c) * Real.sqrt t)) / Real.log 2) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlog2.le) (by positivity)
    exact hlog_le.trans (hsqrt_log.trans_eq (by rw [hsqrt_mul]))
  exact hmul.trans_eq (by ring)

/-- **Non-concavity of the EE objective (\ref{EE_def})** (`Writeup.tex:82,292`): for every physical
network with positive channel gains and nontrivial priority sum, `energyEfficiency` is not
concave on `posOrthant`. -/
theorem not_concaveOn_energyEfficiency {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains)
    (hprio : 0 < net.priority 0 + net.priority 1 + net.priority 2) :
    ¬ ConcaveOn ℝ posOrthant (fun x ↦ net.energyEfficiency x.1 x.2) := by
  intro hconc
  let P₀ : Fin 3 → ℝ := fun _ ↦ 1
  let τ₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let x₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (P₀, τ₀)
  have hx₀ : x₀ ∈ posOrthant := (mem_posOrthant_iff x₀).2 ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hA₀ : 0 < net.aggregateUtility P₀ τ₀ := aggregateUtility_const_pos hnet hg hprio
  have hB₀ : 0 < net.totalPower P₀ := totalPower_pos hnet (fun _ ↦ by norm_num)
  let EE₀ : ℝ := net.energyEfficiency P₀ τ₀
  have hEE₀_pos : 0 < EE₀ := by
    dsimp [EE₀]
    rw [energyEfficiency_def]
    exact div_pos hA₀ hB₀
  have hW : 0 ≤ net.bandwidth := ((isPhysical_iff net).1 hnet).1.le
  have hΓ := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  let c1 := 2 * net.bandwidth * Real.sqrt (1 + 3 * net.radarCoeffA1 / net.radarCoeffC) /
    (3 * Real.log 2)
  let c2d := 2 * net.bandwidth * Real.sqrt (1 + 3 * net.commCoeffD2 / net.commCoeffE) /
    (3 * Real.log 2)
  let c2u := 2 * net.bandwidth * Real.sqrt (1 + 3 * net.radarCoeffA2 / net.radarCoeffC) /
    (3 * Real.log 2)
  let c3 := 2 * net.bandwidth * Real.sqrt (1 + 3 * net.commCoeffD3 / net.commCoeffE) /
    (3 * Real.log 2)
  let C : ℝ := net.priority 0 * c1 + net.priority 1 * (c2d + c2u) + net.priority 2 * c3
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcR := radarCoeffC_pos hnet
  have hcE := commCoeffE_pos hnet
  have hC_nn : 0 ≤ C := by
    have hc1 : 0 ≤ c1 := by positivity
    have hc2d : 0 ≤ c2d := by positivity
    have hc2u : 0 ≤ c2u := by positivity
    have hc3 : 0 ≤ c3 := by positivity
    have hp0 := hΓ 0; have hp1 := hΓ 1; have hp2 := hΓ 2
    positivity
  have hray_ub : ∀ t ≥ 1,
      net.energyEfficiency (fun _ ↦ t) τ₀ ≤ (C / 3) / Real.sqrt t := by
    intro t ht
    have hA_ub : net.aggregateUtility (fun _ ↦ t) τ₀ ≤ C * Real.sqrt t := by
      have b1 : net.mi1 t (1 / 3) ≤ c1 * Real.sqrt t := by
        rw [mi1_eq_miFun]
        exact miFun_ray_le_sqrt hW (radarCoeffA1_nonneg hnet) (radarCoeffB_nonneg hnet) hcR ht
      have b2d : net.rate2d t (1 / 3) ≤ c2d * Real.sqrt t := by
        rw [rate2d_eq_rateFun, rateFun_eq_miFun_zero]
        exact miFun_ray_le_sqrt hW (commCoeffD2_nonneg hnet) le_rfl hcE ht
      have b2u : net.mi2u t (1 / 3) ≤ c2u * Real.sqrt t := by
        rw [mi2u_eq_miFun]
        exact miFun_ray_le_sqrt hW (radarCoeffA2_nonneg hnet) (radarCoeffB_nonneg hnet) hcR ht
      have b3 : net.rate3 t (1 / 3) ≤ c3 * Real.sqrt t := by
        rw [rate3_eq_rateFun, rateFun_eq_miFun_zero]
        exact miFun_ray_le_sqrt hW (commCoeffD3_nonneg hnet) le_rfl hcE ht
      rw [aggregateUtility_def]
      dsimp only [τ₀]
      have m0 := mul_le_mul_of_nonneg_left b1 (hΓ 0)
      have m1 := mul_le_mul_of_nonneg_left (add_le_add b2d b2u) (hΓ 1)
      have m2 := mul_le_mul_of_nonneg_left b3 (hΓ 2)
      linarith
    have hB_lb : 3 * t ≤ net.totalPower (fun _ ↦ t) := by
      rw [totalPower_def]
      have hcp := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.1
      linarith
    have hB_pos : 0 < net.totalPower (fun _ ↦ t) := by linarith
    have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
    have hsq_t : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    rw [energyEfficiency_def]
    calc net.aggregateUtility (fun _ ↦ t) τ₀ / net.totalPower (fun _ ↦ t)
        ≤ (C * Real.sqrt t) / (3 * t) :=
          div_le_div₀ (by positivity) hA_ub (by linarith) hB_lb
      _ = (C / 3) / Real.sqrt t := by
          field_simp [hsqrt_t.ne']
          rw [Real.sq_sqrt (by linarith : 0 ≤ t)]
  let M : ℝ := 2 * (C / 3) / EE₀ + 1
  let t₂ : ℝ := max 2 (M ^ 2)
  have ht₂_gt : 1 < t₂ := by
    have : 2 ≤ t₂ := le_max_left _ _
    linarith
  have hM_pos : 0 < M := by positivity
  have hM_le_sqrt : M ≤ Real.sqrt t₂ := by
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hEE₂_lt : net.energyEfficiency (fun _ ↦ t₂) τ₀ < EE₀ / 2 := by
    have h1 := hray_ub t₂ ht₂_gt.le
    have h2 : (C / 3) / Real.sqrt t₂ < EE₀ / 2 := by
      have hsq : 0 < Real.sqrt t₂ := Real.sqrt_pos.2 (by linarith)
      rw [div_lt_div_iff₀ hsq (by norm_num)]
      have hCM : 2 * (C / 3) < M * EE₀ := by
        dsimp [M]
        rw [add_mul, div_mul_cancel₀ _ hEE₀_pos.ne']
        linarith
      nlinarith [hCM, hM_le_sqrt]
    exact h1.trans_lt h2
  let t₃ : ℝ := 2 * t₂
  let x₂ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (fun _ ↦ t₂, τ₀)
  let x₃ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (fun _ ↦ t₃, τ₀)
  have hx₃ : x₃ ∈ posOrthant :=
    (mem_posOrthant_iff x₃).2 ⟨fun _ ↦ by dsimp [x₃, t₃]; linarith, fun _ ↦ by norm_num⟩
  let a : ℝ := t₂ / (2 * t₂ - 1)
  let b : ℝ := (t₂ - 1) / (2 * t₂ - 1)
  have hden_pos : 0 < 2 * t₂ - 1 := by linarith
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := div_nonneg (by linarith) hden_pos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_eq_iff hden_pos.ne']
    ring
  have hcomb : a • x₀ + b • x₃ = x₂ := by
    ext s
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        x₀, x₃, x₂, P₀, t₃, a, b]
      have hnum : t₂ * 1 + (t₂ - 1) * (2 * t₂) = t₂ * (2 * t₂ - 1) := by ring
      calc t₂ / (2 * t₂ - 1) * 1 + (t₂ - 1) / (2 * t₂ - 1) * (2 * t₂)
          = (t₂ * 1 + (t₂ - 1) * (2 * t₂)) / (2 * t₂ - 1) := by ring
        _ = (t₂ * (2 * t₂ - 1)) / (2 * t₂ - 1) := by rw [hnum]
        _ = t₂ := mul_div_cancel_right₀ t₂ hden_pos.ne'
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        x₀, x₃, x₂, τ₀]
      linarith [hab]
  have hineq := hconc.2 hx₀ hx₃ ha_nn hb_nn hab
  rw [hcomb] at hineq
  have hEE₃_nn : 0 ≤ net.energyEfficiency x₃.1 x₃.2 :=
    energyEfficiency_nonneg hnet (fun _ ↦ by dsimp [x₃, t₃]; linarith) (fun _ ↦ by norm_num)
  have ha_gt : 1 / 2 < a := by
    dsimp [a]
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hmid : EE₀ / 2 < a * EE₀ + b * net.energyEfficiency x₃.1 x₃.2 := by
    have h1 : EE₀ / 2 < a * EE₀ := by nlinarith
    have h2 : 0 ≤ b * net.energyEfficiency x₃.1 x₃.2 := mul_nonneg hb_nn hEE₃_nn
    linarith
  dsimp only [smul_eq_mul, x₀, x₂] at hineq
  linarith

private lemma miFun_midpoint_lt {W a b c x q : ℝ} (hW : 0 < W) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq : 0 < q) :
    (1 / 2 : ℝ) * miFun W a b c x q + (1 / 2 : ℝ) * miFun W a b c (3 * x) q <
      miFun W a b c (2 * x) q := by
  have hden1 : 0 < b * q + c * x := by positivity
  have hden2 : 0 < b * q + c * (2 * x) := by positivity
  have hden3 : 0 < b * q + c * (3 * x) := by positivity
  let u : ℝ := 1 + a * q / (b * q + c * x)
  let v : ℝ := 1 + a * q / (b * q + c * (3 * x))
  let m : ℝ := 1 + a * q / (b * q + c * (2 * x))
  have huv : v < u := by
    dsimp [u, v]
    have h1 : b * q + c * x < b * q + c * (3 * x) := by nlinarith
    exact add_lt_add_right (div_lt_div_of_pos_left (mul_pos ha hq) hden1 h1) 1
  have hmean : (1 / 4 : ℝ) * u + (3 / 4 : ℝ) * v ≤ m := by
    dsimp [u, v, m]
    have hdiff : ((1 / 4 : ℝ) * (1 + a * q / (b * q + c * x)) +
        (3 / 4 : ℝ) * (1 + a * q / (b * q + c * (3 * x)))) -
        (1 + a * q / (b * q + c * (2 * x))) =
        -(a * q * (2 * (b * q) * c * x)) /
          (4 * (b * q + c * x) * (b * q + c * (2 * x)) * (b * q + c * (3 * x))) := by
      field_simp [hden1.ne', hden2.ne', hden3.ne']
      ring
    have hnonpos : -(a * q * (2 * (b * q) * c * x)) /
        (4 * (b * q + c * x) * (b * q + c * (2 * x)) * (b * q + c * (3 * x))) ≤ 0 := by
      have hnum : 0 ≤ a * q * (2 * (b * q) * c * x) := by positivity
      have hden : 0 < 4 * (b * q + c * x) * (b * q + c * (2 * x)) * (b * q + c * (3 * x)) := by
        positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    linarith
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hpoly : u * v ^ 3 < ((u + 3 * v) / 4) ^ 4 := by
    have hsub : ((u + 3 * v) / 4) ^ 4 - u * v ^ 3 =
        (u - v) ^ 2 * (96 * v ^ 2 + 16 * v * (u - v) + (u - v) ^ 2) / 256 := by
      ring
    have h0 : 0 < u - v := sub_pos.mpr huv
    have hpos : 0 < (u - v) ^ 2 * (96 * v ^ 2 + 16 * v * (u - v) + (u - v) ^ 2) / 256 := by
      positivity
    linarith
  have hpow_lt : u * v ^ 3 < m ^ 4 :=
    hpoly.trans_le (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hlog : Real.log u + 3 * Real.log v < 4 * Real.log m := by
    have h1 := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [miFun_apply, miFun_apply, miFun_apply, Real.logb, Real.logb, Real.logb]
  have hmul : W * x / (2 * Real.log 2) * (Real.log u + 3 * Real.log v) <
      W * x / (2 * Real.log 2) * (4 * Real.log m) :=
    mul_lt_mul_of_pos_left hlog (by positivity)
  linarith [show (1 / 2 : ℝ) * (W * x * (Real.log u / Real.log 2)) +
    (1 / 2 : ℝ) * (W * (3 * x) * (Real.log v / Real.log 2)) =
    W * x / (2 * Real.log 2) * (Real.log u + 3 * Real.log v) by ring,
    show W * (2 * x) * (Real.log m / Real.log 2) =
    W * x / (2 * Real.log 2) * (4 * Real.log m) by ring]

/-- **Non-convexity of the EE objective (\ref{EE_def})** (`Writeup.tex:82,292`): for every physical
network with positive channel gains and nontrivial priority sum, `energyEfficiency` is not
convex on `posOrthant`. -/
theorem not_convexOn_energyEfficiency {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains)
    (hprio : 0 < net.priority 0 + net.priority 1 + net.priority 2) :
    ¬ ConvexOn ℝ posOrthant (fun x ↦ net.energyEfficiency x.1 x.2) := by
  intro hconv
  let P₀ : Fin 3 → ℝ := fun _ ↦ 1
  let τ₁ : Fin 3 → ℝ := fun _ ↦ 1 / 6
  let τ₂ : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let τm : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let x₁ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (P₀, τ₁)
  let x₂ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (P₀, τ₂)
  let xm : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (P₀, τm)
  have hx₁ : x₁ ∈ posOrthant := (mem_posOrthant_iff x₁).2 ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hx₂ : x₂ ∈ posOrthant := (mem_posOrthant_iff x₂).2 ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hcomb : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = xm := by
    ext s
    · simp [x₁, x₂, xm, P₀]; norm_num
    · simp [x₁, x₂, xm, τ₁, τ₂, τm]; norm_num
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have hΓ := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3x : (3 * (1 / 6 : ℝ)) = 1 / 2 := by norm_num
  have h2x : (2 * (1 / 6 : ℝ)) = 1 / 3 := by norm_num
  have lt1 : (1 / 2 : ℝ) * net.mi1 1 (1 / 6) + (1 / 2 : ℝ) * net.mi1 1 (1 / 2) <
      net.mi1 1 (1 / 3) := by
    rw [mi1_eq_miFun, mi1_eq_miFun, mi1_eq_miFun]
    have hlt := miFun_midpoint_lt hW (radarCoeffA1_pos hnet hg)
      (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) (x := 1 / 6) (q := 1)
      (by norm_num) (by norm_num)
    rwa [h3x, h2x] at hlt
  have lt2d : (1 / 2 : ℝ) * net.rate2d 1 (1 / 6) + (1 / 2 : ℝ) * net.rate2d 1 (1 / 2) <
      net.rate2d 1 (1 / 3) := by
    rw [rate2d_eq_rateFun, rate2d_eq_rateFun, rate2d_eq_rateFun,
      rateFun_eq_miFun_zero, rateFun_eq_miFun_zero, rateFun_eq_miFun_zero]
    have hlt := miFun_midpoint_lt hW (commCoeffD2_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (x := 1 / 6) (q := 1) (by norm_num) (by norm_num)
    rwa [h3x, h2x] at hlt
  have lt2u : (1 / 2 : ℝ) * net.mi2u 1 (1 / 6) + (1 / 2 : ℝ) * net.mi2u 1 (1 / 2) <
      net.mi2u 1 (1 / 3) := by
    rw [mi2u_eq_miFun, mi2u_eq_miFun, mi2u_eq_miFun]
    have hlt := miFun_midpoint_lt hW (radarCoeffA2_pos hnet hg)
      (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) (x := 1 / 6) (q := 1)
      (by norm_num) (by norm_num)
    rwa [h3x, h2x] at hlt
  have lt3 : (1 / 2 : ℝ) * net.rate3 1 (1 / 6) + (1 / 2 : ℝ) * net.rate3 1 (1 / 2) <
      net.rate3 1 (1 / 3) := by
    rw [rate3_eq_rateFun, rate3_eq_rateFun, rate3_eq_rateFun,
      rateFun_eq_miFun_zero, rateFun_eq_miFun_zero, rateFun_eq_miFun_zero]
    have hlt := miFun_midpoint_lt hW (commCoeffD3_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (x := 1 / 6) (q := 1) (by norm_num) (by norm_num)
    rwa [h3x, h2x] at hlt
  have hA_lt : (1 / 2 : ℝ) * net.aggregateUtility P₀ τ₁ +
      (1 / 2 : ℝ) * net.aggregateUtility P₀ τ₂ < net.aggregateUtility P₀ τm := by
    rw [aggregateUtility_def, aggregateUtility_def, aggregateUtility_def]
    dsimp only [P₀, τ₁, τ₂, τm]
    have hp0 := hΓ 0; have hp1 := hΓ 1; have hp2 := hΓ 2
    by_cases h0 : 0 < net.priority 0
    · nlinarith
    · by_cases h1p : 0 < net.priority 1
      · nlinarith
      · have h2p : 0 < net.priority 2 := by linarith
        nlinarith
  have hB_pos : 0 < net.totalPower P₀ := totalPower_pos hnet (fun _ ↦ by norm_num)
  have hineq := hconv.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hcomb] at hineq
  dsimp only [smul_eq_mul, x₁, x₂, xm] at hineq
  rw [energyEfficiency_def, energyEfficiency_def, energyEfficiency_def] at hineq
  have hdiv :
      ((1 / 2 : ℝ) * net.aggregateUtility P₀ τ₁ +
        (1 / 2 : ℝ) * net.aggregateUtility P₀ τ₂) / net.totalPower P₀ <
      net.aggregateUtility P₀ τm / net.totalPower P₀ :=
    div_lt_div_of_pos_right hA_lt hB_pos
  have hadd : ((1 / 2 : ℝ) * net.aggregateUtility P₀ τ₁ +
      (1 / 2 : ℝ) * net.aggregateUtility P₀ τ₂) / net.totalPower P₀ =
      1 / 2 * (net.aggregateUtility P₀ τ₁ / net.totalPower P₀) +
        1 / 2 * (net.aggregateUtility P₀ τ₂ / net.totalPower P₀) := by ring
  linarith

/-- Unconditional joint non-vacuity witness showing Section IV `benchmarkNetwork` satisfies
all hypotheses of `not_concaveOn_energyEfficiency` and `not_convexOn_energyEfficiency`
simultaneously (`0 < priority 0 + priority 1 + priority 2`). -/
theorem benchmarkNetwork_not_concaveOn_and_not_convexOn_energyEfficiency :
    benchmarkNetwork.IsPhysical ∧ benchmarkNetwork.HasPosGains ∧
      0 < benchmarkNetwork.priority 0 + benchmarkNetwork.priority 1 +
        benchmarkNetwork.priority 2 ∧
      ¬ ConcaveOn ℝ posOrthant (fun x ↦ benchmarkNetwork.energyEfficiency x.1 x.2) ∧
      ¬ ConvexOn ℝ posOrthant (fun x ↦ benchmarkNetwork.energyEfficiency x.1 x.2) := by
  have hprio : 0 < benchmarkNetwork.priority 0 + benchmarkNetwork.priority 1 +
      benchmarkNetwork.priority 2 := by
    dsimp [benchmarkNetwork]; norm_num
  exact ⟨benchmarkNetwork_isPhysical.1, benchmarkNetwork_isPhysical.2, hprio,
    not_concaveOn_energyEfficiency benchmarkNetwork_isPhysical.1 benchmarkNetwork_isPhysical.2
      hprio,
    not_convexOn_energyEfficiency benchmarkNetwork_isPhysical.1 benchmarkNetwork_isPhysical.2
      hprio⟩

end NonConvexity

/-! ### 3. Parametric Subproblem (\ref{eepp3}) and Dinkelbach Equivalence -/

section DinkelbachParametric

/-- Parametric Dinkelbach maximization objective for (\ref{eepp3}):
$F_\eta(P, \tau) = \mathcal{A}(P, \tau) - \eta \mathcal{B}(P)$. -/
noncomputable def dinkelbachMaxObj {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  net.aggregateUtility x.1 x.2 - η * net.totalPower x.1

/-- Definitional unfolding of `dinkelbachMaxObj`. -/
lemma dinkelbachMaxObj_def {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) :
    dinkelbachMaxObj net η = fun x ↦ net.aggregateUtility x.1 x.2 - η * net.totalPower x.1 := by
  ext x; rw [dinkelbachMaxObj]

/-- Evaluation lemma for `dinkelbachMaxObj`. -/
@[simp, grind =] lemma dinkelbachMaxObj_apply {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    dinkelbachMaxObj net η x = net.aggregateUtility x.1 x.2 - η * net.totalPower x.1 := by
  rw [dinkelbachMaxObj]

/-- Parametric master value function of (\ref{eepp3}):
$F(\eta) = \sup_{(P, \tau) \in \mathcal{F}} (\mathcal{A}(P, \tau) - \eta \mathcal{B}(P))$. -/
noncomputable def dinkelbachMaxVal {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) : ℝ :=
  sSup (dinkelbachMaxObj net η '' feasibleSet net)

/-- Definitional unfolding of `dinkelbachMaxVal`. -/
lemma dinkelbachMaxVal_def {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) :
    dinkelbachMaxVal net η = sSup (dinkelbachMaxObj net η '' feasibleSet net) := by
  rw [dinkelbachMaxVal]

/-- Exact duality bridge: `dinkelbachMaxObj net η x` is the negation of
`Optimization.dinkelbachObj (-aggregateUtility) totalPower (-η) x`. -/
theorem dinkelbachMaxObj_eq_neg_dinkelbachObj {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    dinkelbachMaxObj net η x =
      -Optimization.dinkelbachObj
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
        (fun y ↦ net.totalPower y.1) (-η) x := by
  simp only [dinkelbachMaxObj_apply, Optimization.dinkelbachObj_apply]
  ring

/-- Maximizing `dinkelbachMaxObj net η` over `K` is equivalent to minimizing
`Optimization.dinkelbachObj (-aggregateUtility) totalPower (-η)` over `K`. -/
theorem isMaxOn_dinkelbachMaxObj_iff_isMinOn_dinkelbachObj {J : ℕ} (net : SemiISaCNetwork J)
    (K : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (η : ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    IsMaxOn (dinkelbachMaxObj net η) K x ↔
      IsMinOn
        (Optimization.dinkelbachObj
          (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
          (fun y ↦ net.totalPower y.1) (-η)) K x := by
  simp only [isMaxOn_iff, isMinOn_iff, dinkelbachMaxObj_eq_neg_dinkelbachObj, neg_le_neg_iff]

/-- Exact duality bridge: `dinkelbachMaxVal net η` is the negation of
`Optimization.dinkelbachVal (-aggregateUtility) totalPower (feasibleSet net) (-η)`. -/
theorem dinkelbachMaxVal_eq_neg_dinkelbachVal {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) :
    dinkelbachMaxVal net η =
      -Optimization.dinkelbachVal
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
        (fun y ↦ net.totalPower y.1) (feasibleSet net) (-η) := by
  rw [dinkelbachMaxVal_def, Optimization.dinkelbachVal_def]
  have him : dinkelbachMaxObj net η '' feasibleSet net =
      -(Optimization.dinkelbachObj
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
        (fun y ↦ net.totalPower y.1) (-η) '' feasibleSet net) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [dinkelbachMaxObj_eq_neg_dinkelbachObj, neg_neg]⟩
    · rintro ⟨y, hy, hyr⟩
      exact ⟨y, hy, by rw [dinkelbachMaxObj_eq_neg_dinkelbachObj, hyr, neg_neg]⟩
  rw [him, Real.sSup_neg]

private lemma concaveOn_neg_mul_totalPower {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) :
    ConcaveOn ℝ posOrthant (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -(η * net.totalPower x.1)) := by
  refine ⟨convex_posOrthant, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [totalPower_def, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
  linear_combination -(η * net.circuitPower * hab)

/-- For every `η : ℝ`, the parametric objective `dinkelbachMaxObj net η` of (\ref{eepp3}) is
jointly concave on `posOrthant`. -/
theorem concaveOn_dinkelbachMaxObj {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (η : ℝ) : ConcaveOn ℝ posOrthant (dinkelbachMaxObj net η) :=
  ((concaveOn_aggregateUtility hnet).add (concaveOn_neg_mul_totalPower net η)).congr
    fun x _ ↦ by simp [dinkelbachMaxObj_apply, sub_eq_add_neg]

/-- For every `η : ℝ`, `dinkelbachMaxObj net η` is jointly concave on `feasibleSet net`. -/
theorem concaveOn_dinkelbachMaxObj_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (η : ℝ) :
    ConcaveOn ℝ (feasibleSet net) (dinkelbachMaxObj net η) :=
  (concaveOn_dinkelbachMaxObj hnet η).subset (feasibleSet_subset_posOrthant net)
    (convex_feasibleSet hnet)

/-- For every `η : ℝ`, the negated parametric objective `-dinkelbachMaxObj net η` is jointly
convex on `posOrthant`. -/
theorem convexOn_neg_dinkelbachMaxObj {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (η : ℝ) : ConvexOn ℝ posOrthant (fun x ↦ -dinkelbachMaxObj net η x) :=
  (concaveOn_dinkelbachMaxObj hnet η).neg

/-- Continuity of `dinkelbachMaxObj net η` on `posOrthant`. -/
theorem continuousOn_dinkelbachMaxObj {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (η : ℝ) : ContinuousOn (dinkelbachMaxObj net η) posOrthant :=
  ((continuousOn_aggregateUtility hnet).sub
    (continuousOn_const.mul (continuousOn_totalPower net))).congr
    fun x _ ↦ (dinkelbachMaxObj_apply net η x).symm

/-- Continuity of `dinkelbachMaxObj net η` on `feasibleSet net`. -/
theorem continuousOn_dinkelbachMaxObj_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (η : ℝ) :
    ContinuousOn (dinkelbachMaxObj net η) (feasibleSet net) :=
  (continuousOn_dinkelbachMaxObj hnet η).mono (feasibleSet_subset_posOrthant net)

/-- Global attainment of the parametric subproblem (\ref{eepp3}) on `feasibleSet net`. -/
theorem exists_isMaxOn_dinkelbachMaxObj {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    ∃ x ∈ feasibleSet net, IsMaxOn (dinkelbachMaxObj net η) (feasibleSet net) x :=
  (isCompact_feasibleSet hnet hg hr hc).exists_isMaxOn hne
    (continuousOn_dinkelbachMaxObj_feasibleSet hnet η)

/-- Any local maximizer of `dinkelbachMaxObj net η` on `feasibleSet net` is globally optimal for
(\ref{eepp3}). -/
theorem isMaxOn_dinkelbachMaxObj_of_isLocalMaxOn {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (η : ℝ) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net)
    (hloc : IsLocalMaxOn (dinkelbachMaxObj net η) (feasibleSet net) x) :
    IsMaxOn (dinkelbachMaxObj net η) (feasibleSet net) x :=
  IsMaxOn.of_isLocalMaxOn_of_concaveOn hx hloc (concaveOn_dinkelbachMaxObj_feasibleSet hnet η)

/-- `dinkelbachMaxVal net η` is the greatest element of `dinkelbachMaxObj net η '' feasibleSet net`
on a nonempty compact feasible set. -/
theorem isGreatest_dinkelbachMaxVal {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    IsGreatest (dinkelbachMaxObj net η '' feasibleSet net) (dinkelbachMaxVal net η) := by
  have hleast := Optimization.isLeast_dinkelbachVal hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_aggregateUtility_feasibleSet hnet).neg
    (continuousOn_totalPower_feasibleSet net) (-η)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal]
  have him : dinkelbachMaxObj net η '' feasibleSet net =
      Neg.neg ''
        (Optimization.dinkelbachObj
          (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
          (fun y ↦ net.totalPower y.1) (-η) '' feasibleSet net) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun y _ ↦ dinkelbachMaxObj_eq_neg_dinkelbachObj net η y
  rw [him]
  refine ⟨⟨_, hleast.1, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact neg_le_neg (hleast.2 hv)

end DinkelbachParametric

end Papers.arxiv_2404_18187
