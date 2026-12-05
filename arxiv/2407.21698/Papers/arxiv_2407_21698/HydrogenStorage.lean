

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun
   Xu, "Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A
   Prediction-Free Coordinated Optimization Framework", arXiv:2407.21698v2,
   https://arxiv.org/abs/2407.21698v2, DOI: https://doi.org/10.1016/j.apenergy.2024.124485.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Piecewise-Linear Equivalent Hydrogen Storage Model

Formalizes the piecewise-linear MILP equivalent hydrogen storage formulation from Section 2.4
(`\eqref{hydrogen}`, `\eqref{E-power}`–`\eqref{piecepowerbound}`) of Qi–Huang–Fan–Xu
(`arXiv:2407.21698`), building directly on `Optimization.IsBinary` from
`PaperLib.Optimization.BigM.IntervalIndicator`.

## Main declarations

- `Papers.arxiv_2407_21698.HydrogenStorageParams`, `Papers.arxiv_2407_21698.HydrogenSchedule`:
  parameter and dispatch trajectory records for the $P$-segment piecewise-linear hydrogen storage
  model.
- `Papers.arxiv_2407_21698.IsBinarySegmentChoice`,
  `Papers.arxiv_2407_21698.existsUnique_active_segment`,
  `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible`: binary segment selection (Eq. (6f)),
  unique active segment collapse, and full MILP feasibility (Eqs. (6a)–(6g)).
- `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_charge`,
  `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_discharge`: exact reduction of
  Eqs. (6d)–(6g) to a single affine segment per period.
- `Papers.arxiv_2407_21698.hydrogen_soc_telescope`,
  `Papers.arxiv_2407_21698.hydrogen_sustainable_iff`: multi-period SoC balance telescoping and
  sustainability equivalence (Eq. (6a), Eq. (6c)).
- `Papers.arxiv_2407_21698.IsHydrogenStorageFixedSegFeasible`,
  `Papers.arxiv_2407_21698.convex_isHydrogenStorageFixedSegFeasible`: convexity of the
  fixed-segment hydrogen storage polytope used during online dispatch.
- `Papers.arxiv_2407_21698.hydrogenBenchmarkParams`,
  `Papers.arxiv_2407_21698.hydrogenBenchmarkSchedule`,
  `Papers.arxiv_2407_21698.hydrogenBenchmark_feasible`: concrete 2-segment, 2-period
  non-degenerate witness.

## Source correspondence

From `LDES.tex` (Section 2, subsection 2.4):

- Eq. (6a): `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.soc_step`,
  `Papers.arxiv_2407_21698.hydrogen_soc_telescope`
- Eq. (6b): `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.soc_bounds`
- Eq. (6c): `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.soc_cycle`,
  `Papers.arxiv_2407_21698.hydrogen_sustainable_iff`
- Eqs. (6d)–(6g): `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible`,
  `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_charge`,
  `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_discharge`
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_21698

/-! ### Binary SOS1 segment selection -/

/-- A binary indicator vector `z : Fin P → ℝ` selects a unique segment (`z p ∈ {0, 1}` and
`∑ p, z p = 1`). -/
def IsBinarySegmentChoice {P : ℕ} (z : Fin P → ℝ) : Prop :=
  (∀ p, Optimization.IsBinary (z p)) ∧ ∑ p : Fin P, z p = 1

theorem isBinarySegmentChoice_def {P : ℕ} (z : Fin P → ℝ) :
    IsBinarySegmentChoice z = ((∀ p, Optimization.IsBinary (z p)) ∧ ∑ p : Fin P, z p = 1) :=
  rfl

@[simp, grind =]
theorem isBinarySegmentChoice_iff {P : ℕ} (z : Fin P → ℝ) :
    IsBinarySegmentChoice z ↔ (∀ p, Optimization.IsBinary (z p)) ∧ ∑ p : Fin P, z p = 1 :=
  Iff.rfl

private lemma eq_zero_of_sum_eq_one_of_eq_one {P : ℕ} {z : Fin P → ℝ}
    (hbin : ∀ p, Optimization.IsBinary (z p)) (hsum : ∑ p : Fin P, z p = 1)
    {p₀ : Fin P} (hp₀ : z p₀ = 1) :
    ∀ p ≠ p₀, z p = 0 := by
  intro p hp
  have hnonneg : ∀ j ∈ Finset.univ.erase p₀, 0 ≤ z j := fun j _ ↦ (hbin j).nonneg
  have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ p₀)
  have hrest : ∑ j ∈ Finset.univ.erase p₀, z j = 0 := by linarith
  have hp_mem : p ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
  have hp_le : z p ≤ 0 := by
    have := Finset.single_le_sum hnonneg hp_mem
    linarith
  exact le_antisymm hp_le (hbin p).nonneg

/-- **Unique active segment lemma**: any vector satisfying `IsBinarySegmentChoice z` activates a
unique segment `p₀ : Fin P` with `z p₀ = 1` and `z p = 0` for all `p ≠ p₀`. -/
theorem existsUnique_active_segment {P : ℕ} {z : Fin P → ℝ} (hz : IsBinarySegmentChoice z) :
    ∃! p₀ : Fin P, z p₀ = 1 ∧ ∀ p ≠ p₀, z p = 0 := by
  have hex : ∃ p₀ : Fin P, z p₀ = 1 := by
    by_contra hall
    push Not at hall
    have hz0 : ∀ p : Fin P, z p = 0 := fun p ↦ (hz.1 p).eq_zero_of_ne_one (hall p)
    have hsum0 : ∑ p : Fin P, z p = 0 := Finset.sum_eq_zero fun p _ ↦ hz0 p
    linarith [hz.2]
  obtain ⟨p₀, hp₀⟩ := hex
  refine ⟨p₀, ⟨hp₀, eq_zero_of_sum_eq_one_of_eq_one hz.1 hz.2 hp₀⟩, fun p ⟨hp, _⟩ ↦ ?_⟩
  by_contra hne
  have := eq_zero_of_sum_eq_one_of_eq_one hz.1 hz.2 hp₀ p hne
  linarith

/-! ### Hydrogen storage parameters, schedule, and MILP formulation (`\eqref{hydrogen}`) -/

/-- Parameter specification for the $P$-segment piecewise-linear hydrogen storage model. -/
@[ext]
structure HydrogenStorageParams (P : ℕ) where
  /-- Time step duration $\Delta t$ (h). -/
  dt : ℝ
  /-- Lower SoC bound $\underline{E}^{\mathrm{H}}$. -/
  eMin : ℝ
  /-- Upper SoC bound $\overline{E}^{\mathrm{H}}$. -/
  eMax : ℝ
  /-- Lower charging power bound $\underline{P}_p^{\mathrm{H}}$ on segment $p$. -/
  pMin : Fin P → ℝ
  /-- Upper power bound $\overline{P}_p^{\mathrm{H}}$ on segment $p$. -/
  pMax : Fin P → ℝ
  /-- Charging piecewise-linear slopes $A_p$. -/
  slopeC : Fin P → ℝ
  /-- Charging piecewise-linear intercepts $B_p$. -/
  interceptC : Fin P → ℝ
  /-- Discharging piecewise-linear slopes $C_p$. -/
  slopeD : Fin P → ℝ
  /-- Discharging piecewise-linear intercepts $D_p$. -/
  interceptD : Fin P → ℝ

/-- Decision variables for the piecewise-linear hydrogen storage model over discrete time steps. -/
@[ext]
structure HydrogenSchedule (P : ℕ) where
  /-- State of charge $E_t^{\mathrm{H}}$ at step $t$. -/
  soc : ℕ → ℝ
  /-- Aggregate charging power $P_t^{\mathrm{H,c}}$. -/
  powerC : ℕ → ℝ
  /-- Aggregate discharging power $P_t^{\mathrm{H,d}}$. -/
  powerD : ℕ → ℝ
  /-- Segmentwise charging power $P_{p,t}^{\mathrm{H,c}}$. -/
  segPowerC : ℕ → Fin P → ℝ
  /-- Segmentwise discharging power $P_{p,t}^{\mathrm{H,d}}$. -/
  segPowerD : ℕ → Fin P → ℝ
  /-- Binary charging segment indicators $z_{p,t}^{\mathrm{c}}$. -/
  segBinC : ℕ → Fin P → ℝ
  /-- Binary discharging segment indicators $z_{p,t}^{\mathrm{d}}$. -/
  segBinD : ℕ → Fin P → ℝ
  /-- Hydrogen production rate $h_t^{\mathrm{c}}$. -/
  hC : ℕ → ℝ
  /-- Hydrogen consumption rate $h_t^{\mathrm{d}}$. -/
  hD : ℕ → ℝ

/-- Feasibility predicate for the piecewise-linear equivalent hydrogen storage model over horizon
`T` with hydrogen demand `E_HL`. -/
structure IsHydrogenStorageFeasible {P : ℕ} (spec : HydrogenStorageParams P)
    (sched : HydrogenSchedule P) (T : ℕ) (E_HL : ℕ → ℝ) : Prop where
  /-- SoC transition balance for $t < T$. -/
  soc_step : ∀ t < T,
    sched.soc (t + 1) = sched.soc t + spec.dt * (sched.hC t - sched.hD t) - E_HL t
  /-- SoC bounds for $t \le T$. -/
  soc_bounds : ∀ t ≤ T, spec.eMin ≤ sched.soc t ∧ sched.soc t ≤ spec.eMax
  /-- Cycle sustainability `sched.soc 0 ≤ sched.soc T`. -/
  soc_cycle : sched.soc 0 ≤ sched.soc T
  /-- Piecewise-linear charging production. -/
  pwl_charge : ∀ t < T,
    sched.hC t = ∑ p : Fin P, (spec.slopeC p * sched.segPowerC t p +
      spec.interceptC p * sched.segBinC t p)
  /-- Piecewise-linear discharging consumption. -/
  pwl_discharge : ∀ t < T,
    sched.hD t = ∑ p : Fin P, (spec.slopeD p * sched.segPowerD t p +
      spec.interceptD p * sched.segBinD t p)
  /-- Aggregate charging power equality. -/
  sum_powerC : ∀ t < T, sched.powerC t = ∑ p : Fin P, sched.segPowerC t p
  /-- Aggregate discharging power equality. -/
  sum_powerD : ∀ t < T, sched.powerD t = ∑ p : Fin P, sched.segPowerD t p
  /-- Binary charging segment choice. -/
  bin_charge : ∀ t < T, IsBinarySegmentChoice (sched.segBinC t)
  /-- Binary discharging segment choice. -/
  bin_discharge : ∀ t < T, IsBinarySegmentChoice (sched.segBinD t)
  /-- Segmentwise charging power bounds. -/
  segPowerC_bounds : ∀ t < T, ∀ p : Fin P,
    spec.pMin p * sched.segBinC t p ≤ sched.segPowerC t p ∧
      sched.segPowerC t p ≤ spec.pMax p * sched.segBinC t p
  /-- Segmentwise discharging power bounds. -/
  segPowerD_bounds : ∀ t < T, ∀ p : Fin P,
    0 ≤ sched.segPowerD t p ∧ sched.segPowerD t p ≤ spec.pMax p * sched.segBinD t p

/-- Collapsing charging constraints at period `t < T`: a unique active segment `p₀` carries all
charging power and fixes `h_t^c = A_{p₀} P_t^{H,c} + B_{p₀}`. -/
theorem IsHydrogenStorageFeasible.collapse_charge {P : ℕ} {spec : HydrogenStorageParams P}
    {sched : HydrogenSchedule P} {T : ℕ} {E_HL : ℕ → ℝ}
    (hfeas : IsHydrogenStorageFeasible spec sched T E_HL) {t : ℕ} (ht : t < T) :
    ∃! p₀ : Fin P, sched.segBinC t p₀ = 1 ∧ (∀ p ≠ p₀, sched.segBinC t p = 0) ∧
      (∀ p ≠ p₀, sched.segPowerC t p = 0) ∧
      sched.powerC t = sched.segPowerC t p₀ ∧
      spec.pMin p₀ ≤ sched.powerC t ∧ sched.powerC t ≤ spec.pMax p₀ ∧
      sched.hC t = spec.slopeC p₀ * sched.powerC t + spec.interceptC p₀ := by
  obtain ⟨p₀, ⟨hp₀1, hp₀0⟩, huniq⟩ := existsUnique_active_segment (hfeas.bin_charge t ht)
  have hseg0 : ∀ p ≠ p₀, sched.segPowerC t p = 0 := fun p hp ↦ by
    have hb := hfeas.segPowerC_bounds t ht p
    rw [hp₀0 p hp, mul_zero, mul_zero] at hb
    exact le_antisymm hb.2 hb.1
  have hpow : sched.powerC t = sched.segPowerC t p₀ := by
    rw [hfeas.sum_powerC t ht, Finset.sum_eq_single p₀]
    · intro p _ hp; exact hseg0 p hp
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  have hbd := hfeas.segPowerC_bounds t ht p₀
  rw [hp₀1, mul_one, mul_one, ← hpow] at hbd
  have hhc : sched.hC t = spec.slopeC p₀ * sched.powerC t + spec.interceptC p₀ := by
    rw [hfeas.pwl_charge t ht, Finset.sum_eq_single p₀]
    · rw [hp₀1, mul_one, hpow]
    · intro p _ hp; rw [hp₀0 p hp, hseg0 p hp, mul_zero, mul_zero, add_zero]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  refine ⟨p₀, ⟨hp₀1, hp₀0, hseg0, hpow, hbd.1, hbd.2, hhc⟩, fun p ⟨hp1, hp0, _⟩ ↦
    huniq p ⟨hp1, hp0⟩⟩

/-- Collapsing discharging constraints at period `t < T`: a unique active segment `p₀` carries all
discharging power and fixes `h_t^d = C_{p₀} P_t^{H,d} + D_{p₀}`. -/
theorem IsHydrogenStorageFeasible.collapse_discharge {P : ℕ} {spec : HydrogenStorageParams P}
    {sched : HydrogenSchedule P} {T : ℕ} {E_HL : ℕ → ℝ}
    (hfeas : IsHydrogenStorageFeasible spec sched T E_HL) {t : ℕ} (ht : t < T) :
    ∃! p₀ : Fin P, sched.segBinD t p₀ = 1 ∧ (∀ p ≠ p₀, sched.segBinD t p = 0) ∧
      (∀ p ≠ p₀, sched.segPowerD t p = 0) ∧
      sched.powerD t = sched.segPowerD t p₀ ∧
      0 ≤ sched.powerD t ∧ sched.powerD t ≤ spec.pMax p₀ ∧
      sched.hD t = spec.slopeD p₀ * sched.powerD t + spec.interceptD p₀ := by
  obtain ⟨p₀, ⟨hp₀1, hp₀0⟩, huniq⟩ := existsUnique_active_segment (hfeas.bin_discharge t ht)
  have hseg0 : ∀ p ≠ p₀, sched.segPowerD t p = 0 := fun p hp ↦ by
    have hb := hfeas.segPowerD_bounds t ht p
    rw [hp₀0 p hp, mul_zero] at hb
    exact le_antisymm hb.2 hb.1
  have hpow : sched.powerD t = sched.segPowerD t p₀ := by
    rw [hfeas.sum_powerD t ht, Finset.sum_eq_single p₀]
    · intro p _ hp; exact hseg0 p hp
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  have hbd := hfeas.segPowerD_bounds t ht p₀
  rw [hp₀1, mul_one, ← hpow] at hbd
  have hhd : sched.hD t = spec.slopeD p₀ * sched.powerD t + spec.interceptD p₀ := by
    rw [hfeas.pwl_discharge t ht, Finset.sum_eq_single p₀]
    · rw [hp₀1, mul_one, hpow]
    · intro p _ hp; rw [hp₀0 p hp, hseg0 p hp, mul_zero, mul_zero, add_zero]
    · intro hm; exact absurd (Finset.mem_univ p₀) hm
  refine ⟨p₀, ⟨hp₀1, hp₀0, hseg0, hpow, hbd.1, hbd.2, hhd⟩, fun p ⟨hp1, hp0, _⟩ ↦
    huniq p ⟨hp1, hp0⟩⟩

/-- Multi-period telescoping identity for the hydrogen SoC dynamics:
`E_T^H = E_0^H + Δt * ∑_{t < T} (h_t^c - h_t^d) - ∑_{t < T} E_t^{H,L}`. -/
theorem hydrogen_soc_telescope (dt : ℝ) (soc hC hD E_HL : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t < T, soc (t + 1) = soc t + dt * (hC t - hD t) - E_HL t) :
    soc T = soc 0 + dt * ∑ t ∈ Finset.range T, (hC t - hD t) - ∑ t ∈ Finset.range T, E_HL t := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
    have hlast := hstep k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    linarith

/-- Equivalence of the sustainability constraint `soc 0 ≤ soc T` with net cumulative hydrogen
production exceeding cumulative hydrogen demand. -/
theorem hydrogen_sustainable_iff (dt : ℝ) (soc hC hD E_HL : ℕ → ℝ) (T : ℕ)
    (hstep : ∀ t < T, soc (t + 1) = soc t + dt * (hC t - hD t) - E_HL t) :
    soc 0 ≤ soc T ↔ ∑ t ∈ Finset.range T, E_HL t ≤ dt * ∑ t ∈ Finset.range T, (hC t - hD t) := by
  rw [hydrogen_soc_telescope dt soc hC hD E_HL T hstep]
  constructor <;> intro h <;> linarith

/-! ### Fixed-segment convex relaxation for online reference-guided dispatch -/

/-- Linearized hydrogen storage feasibility over horizon `T` when the charging and discharging
efficiency segments `segC t, segD t : Fin P` are prescribed at each period. -/
def IsHydrogenStorageFixedSegFeasible {P : ℕ} (spec : HydrogenStorageParams P)
    (segC segD : ℕ → Fin P) (T : ℕ) (E_HL : ℕ → ℝ)
    (soc powerC powerD : ℕ → ℝ) : Prop :=
  (∀ t < T,
    soc (t + 1) = soc t + spec.dt *
      ((spec.slopeC (segC t) * powerC t + spec.interceptC (segC t)) -
       (spec.slopeD (segD t) * powerD t + spec.interceptD (segD t))) - E_HL t) ∧
  (∀ t ≤ T, spec.eMin ≤ soc t ∧ soc t ≤ spec.eMax) ∧
  soc 0 ≤ soc T ∧
  (∀ t < T, spec.pMin (segC t) ≤ powerC t ∧ powerC t ≤ spec.pMax (segC t)) ∧
  (∀ t < T, 0 ≤ powerD t ∧ powerD t ≤ spec.pMax (segD t))

theorem isHydrogenStorageFixedSegFeasible_def {P : ℕ} (spec : HydrogenStorageParams P)
    (segC segD : ℕ → Fin P) (T : ℕ) (E_HL : ℕ → ℝ) (soc powerC powerD : ℕ → ℝ) :
    IsHydrogenStorageFixedSegFeasible spec segC segD T E_HL soc powerC powerD =
      ((∀ t < T,
        soc (t + 1) = soc t + spec.dt *
          ((spec.slopeC (segC t) * powerC t + spec.interceptC (segC t)) -
           (spec.slopeD (segD t) * powerD t + spec.interceptD (segD t))) - E_HL t) ∧
      (∀ t ≤ T, spec.eMin ≤ soc t ∧ soc t ≤ spec.eMax) ∧
      soc 0 ≤ soc T ∧
      (∀ t < T, spec.pMin (segC t) ≤ powerC t ∧ powerC t ≤ spec.pMax (segC t)) ∧
      (∀ t < T, 0 ≤ powerD t ∧ powerD t ≤ spec.pMax (segD t))) :=
  rfl

@[simp, grind =]
theorem isHydrogenStorageFixedSegFeasible_iff {P : ℕ} (spec : HydrogenStorageParams P)
    (segC segD : ℕ → Fin P) (T : ℕ) (E_HL : ℕ → ℝ) (soc powerC powerD : ℕ → ℝ) :
    IsHydrogenStorageFixedSegFeasible spec segC segD T E_HL soc powerC powerD ↔
      ((∀ t < T,
        soc (t + 1) = soc t + spec.dt *
          ((spec.slopeC (segC t) * powerC t + spec.interceptC (segC t)) -
           (spec.slopeD (segD t) * powerD t + spec.interceptD (segD t))) - E_HL t) ∧
      (∀ t ≤ T, spec.eMin ≤ soc t ∧ soc t ≤ spec.eMax) ∧
      soc 0 ≤ soc T ∧
      (∀ t < T, spec.pMin (segC t) ≤ powerC t ∧ powerC t ≤ spec.pMax (segC t)) ∧
      (∀ t < T, 0 ≤ powerD t ∧ powerD t ≤ spec.pMax (segD t))) :=
  Iff.rfl

/-- Every MILP-feasible hydrogen schedule over `P ≥ 1` segments induces a fixed-segment-feasible
trajectory along its uniquely activated segments. -/
theorem IsHydrogenStorageFeasible.toFixedSeg {P : ℕ} (hP : 0 < P)
    {spec : HydrogenStorageParams P} {sched : HydrogenSchedule P} {T : ℕ} {E_HL : ℕ → ℝ}
    (hfeas : IsHydrogenStorageFeasible spec sched T E_HL) :
    ∃ segC segD : ℕ → Fin P,
      IsHydrogenStorageFixedSegFeasible spec segC segD T E_HL
        sched.soc sched.powerC sched.powerD := by
  classical
  choose segC hsegC using fun t ↦ show ∃ p : Fin P, t < T →
      spec.pMin p ≤ sched.powerC t ∧ sched.powerC t ≤ spec.pMax p ∧
        sched.hC t = spec.slopeC p * sched.powerC t + spec.interceptC p from by
    by_cases ht : t < T
    · obtain ⟨p₀, hp₀, -⟩ := hfeas.collapse_charge ht
      exact ⟨p₀, fun _ ↦ ⟨hp₀.2.2.2.2.1, hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2⟩⟩
    · exact ⟨⟨0, hP⟩, fun h ↦ absurd h ht⟩
  choose segD hsegD using fun t ↦ show ∃ p : Fin P, t < T →
      0 ≤ sched.powerD t ∧ sched.powerD t ≤ spec.pMax p ∧
        sched.hD t = spec.slopeD p * sched.powerD t + spec.interceptD p from by
    by_cases ht : t < T
    · obtain ⟨p₀, hp₀, -⟩ := hfeas.collapse_discharge ht
      exact ⟨p₀, fun _ ↦ ⟨hp₀.2.2.2.2.1, hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2⟩⟩
    · exact ⟨⟨0, hP⟩, fun h ↦ absurd h ht⟩
  refine ⟨segC, segD, fun t ht ↦ ?_, hfeas.soc_bounds, hfeas.soc_cycle,
    fun t ht ↦ ⟨(hsegC t ht).1, (hsegC t ht).2.1⟩,
    fun t ht ↦ ⟨(hsegD t ht).1, (hsegD t ht).2.1⟩⟩
  rw [hfeas.soc_step t ht, (hsegC t ht).2.2, (hsegD t ht).2.2]

/-- Convexity of the fixed-segment hydrogen storage feasible set in `(soc, powerC, powerD)`. -/
theorem convex_isHydrogenStorageFixedSegFeasible {P : ℕ} (spec : HydrogenStorageParams P)
    (segC segD : ℕ → Fin P) (T : ℕ) (E_HL : ℕ → ℝ) :
    Convex ℝ {triple : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
      IsHydrogenStorageFixedSegFeasible spec segC segD T E_HL
        triple.1 triple.2.1 triple.2.2} := by
  rintro ⟨s₁, c₁, d₁⟩ ⟨hs1, hb1, hcyc1, hc1, hd1⟩
    ⟨s₂, c₂, d₂⟩ ⟨hs2, hb2, hcyc2, hc2, hd2⟩ a b ha hb hab
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have e1 := hs1 t ht
    have e2 := hs2 t ht
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    rw [e1, e2]
    calc
      a * (s₁ t + spec.dt *
            ((spec.slopeC (segC t) * c₁ t + spec.interceptC (segC t)) -
             (spec.slopeD (segD t) * d₁ t + spec.interceptD (segD t))) - E_HL t) +
          b * (s₂ t + spec.dt *
            ((spec.slopeC (segC t) * c₂ t + spec.interceptC (segC t)) -
             (spec.slopeD (segD t) * d₂ t + spec.interceptD (segD t))) - E_HL t)
        = (a * s₁ t + b * s₂ t) + spec.dt *
            ((spec.slopeC (segC t) * (a * c₁ t + b * c₂ t) +
              (a + b) * spec.interceptC (segC t)) -
             (spec.slopeD (segD t) * (a * d₁ t + b * d₂ t) +
              (a + b) * spec.interceptD (segD t))) - (a + b) * E_HL t := by ring
      _ = (a * s₁ t + b * s₂ t) + spec.dt *
            ((spec.slopeC (segC t) * (a * c₁ t + b * c₂ t) + spec.interceptC (segC t)) -
             (spec.slopeD (segD t) * (a * d₁ t + b * d₂ t) + spec.interceptD (segD t))) -
            E_HL t := by rw [hab, one_mul, one_mul, one_mul]
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heMin : spec.eMin = a * spec.eMin + b * spec.eMin := by rw [← add_mul, hab, one_mul]
    have heMax : spec.eMax = a * spec.eMax + b * spec.eMax := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hb1 t ht).1, (hb2 t ht).1], by nlinarith [(hb1 t ht).2, (hb2 t ht).2]⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hmin : spec.pMin (segC t) = a * spec.pMin (segC t) + b * spec.pMin (segC t) := by
      rw [← add_mul, hab, one_mul]
    have hmax : spec.pMax (segC t) = a * spec.pMax (segC t) + b * spec.pMax (segC t) := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hc1 t ht).1, (hc2 t ht).1], by nlinarith [(hc1 t ht).2, (hc2 t ht).2]⟩
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmax : spec.pMax (segD t) = a * spec.pMax (segD t) + b * spec.pMax (segD t) := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(hd1 t ht).1, (hd2 t ht).1], by nlinarith [(hd1 t ht).2, (hd2 t ht).2]⟩

/-! ### Concrete 2-segment, 2-period witness -/

/-- Concrete 2-segment hydrogen storage parameters (50 kW rated power, 20,000 kWh / 600 kg
capacity scale). -/
noncomputable def hydrogenBenchmarkParams : HydrogenStorageParams 2 where
  dt := 1
  eMin := 100
  eMax := 1000
  pMin := ![10, 25]
  pMax := ![25, 50]
  slopeC := ![0.02, 0.018]
  interceptC := ![0, 0.05]
  slopeD := ![0.05, 0.06]
  interceptD := ![0, -0.25]

/-- Concrete 2-period feasible schedule activating segment 0 for charging at `t = 0` (`20` kW),
segment 1 for charging at `t = 1` (`25` kW), and segment 0 for discharging at `t = 1` (`18` kW).
-/
noncomputable def hydrogenBenchmarkSchedule : HydrogenSchedule 2 where
  soc := fun t ↦ match t with
    | 0 => 500
    | 1 => 500.4
    | _ => 500
  powerC := fun t ↦ if t = 0 then 20 else 25
  powerD := fun t ↦ if t = 0 then 0 else 18
  segPowerC := fun t p ↦ if t = 0 then (if p = 0 then 20 else 0) else (if p = 1 then 25 else 0)
  segPowerD := fun t p ↦ if t = 0 then 0 else (if p = 0 then 18 else 0)
  segBinC := fun t p ↦ if t = 0 then (if p = 0 then 1 else 0) else (if p = 1 then 1 else 0)
  segBinD := fun _ p ↦ if p = 0 then 1 else 0
  hC := fun t ↦ if t = 0 then 0.4 else 0.5
  hD := fun t ↦ if t = 0 then 0 else 0.9

@[simp]
theorem hydrogenBenchmarkParams_dt : hydrogenBenchmarkParams.dt = 1 := rfl

@[simp]
theorem hydrogenBenchmarkSchedule_powerC (t : ℕ) :
    hydrogenBenchmarkSchedule.powerC t = if t = 0 then 20 else 25 := rfl

@[simp]
theorem hydrogenBenchmarkSchedule_powerD (t : ℕ) :
    hydrogenBenchmarkSchedule.powerD t = if t = 0 then 0 else 18 := rfl

/-- Verification that `hydrogenBenchmarkSchedule` satisfies all MILP constraints of
`IsHydrogenStorageFeasible` over `T = 2` with zero external hydrogen load. -/
theorem hydrogenBenchmark_feasible :
    IsHydrogenStorageFeasible hydrogenBenchmarkParams hydrogenBenchmarkSchedule 2 (fun _ ↦ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    interval_cases t <;> simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule] <;> norm_num
  · intro t ht
    interval_cases t <;> simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule] <;> norm_num
  · simp [hydrogenBenchmarkSchedule]
  · intro t ht
    interval_cases t <;> simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule, Fin.sum_univ_two]
      <;> norm_num
  · intro t ht
    interval_cases t
    · simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule]
    · simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule, Fin.sum_univ_two]
      norm_num
  · intro t ht
    interval_cases t <;> simp [hydrogenBenchmarkSchedule]
  · intro t ht
    interval_cases t <;> simp [hydrogenBenchmarkSchedule]
  · intro t ht
    interval_cases t
    · refine ⟨fun p ↦ ?_, by simp [hydrogenBenchmarkSchedule]⟩
      fin_cases p <;> simp [hydrogenBenchmarkSchedule]
    · refine ⟨fun p ↦ ?_, by simp [hydrogenBenchmarkSchedule]⟩
      fin_cases p <;> simp [hydrogenBenchmarkSchedule]
  · intro t _
    refine ⟨fun p ↦ ?_, by simp [hydrogenBenchmarkSchedule]⟩
    fin_cases p <;> simp [hydrogenBenchmarkSchedule]
  · intro t ht p
    interval_cases t <;> fin_cases p <;>
      simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule] <;> norm_num
  · intro t ht p
    interval_cases t
    · fin_cases p <;> simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule]
    · fin_cases p
      · simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule]
        norm_num
      · simp [hydrogenBenchmarkParams, hydrogenBenchmarkSchedule]

end Papers.arxiv_2407_21698
