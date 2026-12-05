module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Restart.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Core Definitions for Timing, Resetting, Growing, and Haircut Processes

This module defines the stochastic processes and quantities studied in `arXiv:2412.14066`
(*Computing Your Ideal Haircut Routine* by Blake Pehrson) on top of `TauCeti`'s renewal process
and exponential distribution primitives.

## Main declarations

* `Papers.«arxiv-2412.14066».deterministicProcess`: deterministic process `(d(t))_{t ≥ 0}`.
* `Papers.«arxiv-2412.14066».renewalTimes`: cumulative renewal times `Y_n = ∑_{i < n} X_i`.
* `Papers.«arxiv-2412.14066».timingProcess`: backward recurrence / stopwatch process
  `Z_t = inf {t - Y_n | n ∈ ℕ, Y_n ≤ t}`.
* `Papers.«arxiv-2412.14066».resettingProcess`: resetting process `(d(Z_t))_{t ≥ 0}`.
* `Papers.«arxiv-2412.14066».firstHittingTime`,
  `Papers.«arxiv-2412.14066».startedTimingProcess`: first hitting time `τ_α` and shifted timing
  process `(Z_t^α)_{t ≥ 0} = (Z_{τ_α + t})_{t ≥ 0}`.
* `Papers.«arxiv-2412.14066».deterministicHairLength`: ODE solution for mean hair length.
* `Papers.«arxiv-2412.14066».growingProcess`,
  `Papers.«arxiv-2412.14066».startedGrowingProcess`: linearly growing hair-length processes.
* `Papers.«arxiv-2412.14066».applyHaircut`, `Papers.«arxiv-2412.14066».haircutSeq`,
  `Papers.«arxiv-2412.14066».haircutProcess`, `Papers.«arxiv-2412.14066».regularHaircut`:
  single-haircut and inductive haircut operators preserving the renewal structure.
* `Papers.«arxiv-2412.14066».rattiness`, `Papers.«arxiv-2412.14066».rattinessScale`:
  coefficient of variation `R(K)` and normalized scale function `g`.
* `Papers.«arxiv-2412.14066».expRenewalMeasure`, `Papers.«arxiv-2412.14066».expCoord`:
  canonical infinite-product exponential renewal space witnessing joint non-vacuity.

## Source correspondence

* `main.tex`:
  * `\label{def: deterministic process}` (`main.tex:75-77`): `deterministicProcess`.
  * `\label{def:timing process}` (`main.tex:81-93`): `renewalTimes`, `timingProcess`,
    `measurable_timingProcess`.
  * `\label{def:resetting process}` (`main.tex:192-194`): `resettingProcess`.
  * `\label{def:timing starting at alpha}` (`main.tex:240-251`): `firstHittingTime`,
    `startedTimingProcess`.
  * Section 3.2 (`main.tex:378-387`): `deterministicHairLength`.
  * `\label{def:growing process}` (`main.tex:399-405`): `growingProcess`.
  * `\label{rem:growing remark}` (`main.tex:406-422`): `startedGrowingProcess`.
  * `\label{def:haircuts and haircut processes}` (`main.tex:432-447`): `applyHaircut`,
    `haircutSeq`, `haircutProcess`, `regularHaircut`.
  * `\label{def:rattiness}` (`main.tex:530-535`): `rattiness`.
  * `\label{prop:rattiness of growing process}` (`main.tex:548-562`): `rattinessScale`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

section Definitions

variable {Ω : Type*}

/-- Deterministic process `(d(t))_{t ≥ 0}` lifted to a sample space `Ω`. -/
def deterministicProcess (d : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Ω) : ℝ :=
  d t

lemma deterministicProcess_def (d : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    deterministicProcess d t ω = d t :=
  (rfl)

@[simp]
lemma deterministicProcess_apply (d : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    deterministicProcess d t ω = d t :=
  (rfl)

/-- Renewal times `Y_n = ∑_{i < n} X_i` associated with inter-renewal times `X : ℕ → Ω → ℝ≥0`. -/
def renewalTimes (X : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  arrival X n ω

lemma renewalTimes_def (X : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    renewalTimes X n ω = arrival X n ω :=
  (rfl)

@[simp]
lemma renewalTimes_eq_arrival (X : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    renewalTimes X n ω = arrival X n ω :=
  (rfl)

lemma renewalTimes_zero (X : ℕ → Ω → ℝ≥0) (ω : Ω) :
    renewalTimes X 0 ω = 0 :=
  arrival_zero X ω

lemma renewalTimes_succ (X : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    renewalTimes X (n + 1) ω = renewalTimes X n ω + X n ω :=
  arrival_succ X n ω

/-- Timing process `(Z_t)_{t ≥ 0}` recording elapsed time since the most recent renewal,
`Z_t = inf {t - Y_n | n ∈ ℕ, Y_n ≤ t}`. -/
def timingProcess (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf {u : ℝ≥0 | ∃ n : ℕ, arrival X n ω ≤ t ∧ u = t - arrival X n ω}

lemma timingProcess_def (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    timingProcess X t ω =
      sInf {u : ℝ≥0 | ∃ n : ℕ, arrival X n ω ≤ t ∧ u = t - arrival X n ω} :=
  (rfl)

/-- Resetting process `(d(Z_t))_{t ≥ 0}` induced by `d : ℝ≥0 → ℝ` and a timing process. -/
def resettingProcess (d : ℝ≥0 → ℝ) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  d (timingProcess X t ω)

lemma resettingProcess_def (d : ℝ≥0 → ℝ) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    resettingProcess d X t ω = d (timingProcess X t ω) :=
  (rfl)

@[simp]
lemma resettingProcess_apply (d : ℝ≥0 → ℝ) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    resettingProcess d X t ω = d (timingProcess X t ω) :=
  (rfl)

/-- First hitting time `τ_α = inf {t ≥ 0 | Z_t = α}` of level `α : ℝ≥0`. -/
def firstHittingTime (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf {t : ℝ≥0 | timingProcess X t ω = α}

lemma firstHittingTime_def (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) :
    firstHittingTime X α ω = sInf {t : ℝ≥0 | timingProcess X t ω = α} :=
  (rfl)

/-- Timing process started at `α`, given by `Z_t^α = Z_{τ_α + t}`. -/
def startedTimingProcess (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  timingProcess X (firstHittingTime X α ω + t) ω

lemma startedTimingProcess_def (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) :
    startedTimingProcess X α t ω = timingProcess X (firstHittingTime X α ω + t) ω :=
  (rfl)

@[simp]
lemma startedTimingProcess_apply (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) :
    startedTimingProcess X α t ω = timingProcess X (firstHittingTime X α ω + t) ω :=
  (rfl)

/-- Deterministic average hair length solving `X'(t) = r - λ X(t)` with `X(0) = X₀`. -/
def deterministicHairLength (r lam X₀ t : ℝ) : ℝ :=
  (r / lam) * (1 - Real.exp (-(lam * t))) + X₀ * Real.exp (-(lam * t))

lemma deterministicHairLength_def (r lam X₀ t : ℝ) :
    deterministicHairLength r lam X₀ t =
      (r / lam) * (1 - Real.exp (-(lam * t))) + X₀ * Real.exp (-(lam * t)) :=
  (rfl)

/-- Growing process `G_t = r Z_t` with growth rate `r` and inter-renewal times `X`. -/
def growingProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  r * timingProcess X t ω

lemma growingProcess_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    growingProcess r X t ω = r * timingProcess X t ω :=
  (rfl)

@[simp]
lemma growingProcess_apply (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    growingProcess r X t ω = r * timingProcess X t ω :=
  (rfl)

/-- Growing process started at hair length `α`, matching `r Z_t^{α / r}`. -/
def startedGrowingProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  r * startedTimingProcess X (α / r) t ω

lemma startedGrowingProcess_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) :
    startedGrowingProcess r X α t ω = r * startedTimingProcess X (α / r) t ω :=
  (rfl)

@[simp]
lemma startedGrowingProcess_apply (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) :
    startedGrowingProcess r X α t ω = r * startedTimingProcess X (α / r) t ω :=
  (rfl)

/-- Pathwise action of a single haircut `(ℓ, s)` on a hair-length process `H`: before `s` it agrees
with `H`; at `s` it truncates to `min (H s) ℓ`; on `[s, s + renewalExcess X s)` it grows linearly
at rate `r`; after the next shedding time it restarts as `r * timingProcess (renewalRestart X s)`.
-/
def applyHaircut (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (ℓ s : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if t < s then H t ω
  else if t = s ∨ t - s < renewalExcess X s ω then min (H s ω) ℓ + r * (t - s)
  else r * timingProcess (renewalRestart X s) (t - s) ω

lemma applyHaircut_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (ℓ s : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    applyHaircut r X ℓ s H t ω =
      if t < s then H t ω
      else if t = s ∨ t - s < renewalExcess X s ω then min (H s ω) ℓ + r * (t - s)
      else r * timingProcess (renewalRestart X s) (t - s) ω :=
  (rfl)

/-- Inductive sequence obtained by applying the first `n` haircuts `h 0, ..., h (n - 1)` to a
growing process `growingProcess r X`. -/
def haircutSeq (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (h : ℕ → ℝ≥0 × ℝ≥0) : ℕ → ℝ≥0 → Ω → ℝ≥0
  | 0 => growingProcess r X
  | n + 1 => applyHaircut r X (h n).1 (h n).2 (haircutSeq r X h n)

@[simp]
lemma haircutSeq_zero (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (h : ℕ → ℝ≥0 × ℝ≥0) :
    haircutSeq r X h 0 = growingProcess r X :=
  (rfl)

@[simp]
lemma haircutSeq_succ (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (h : ℕ → ℝ≥0 × ℝ≥0) (n : ℕ) :
    haircutSeq r X h (n + 1) = applyHaircut r X (h n).1 (h n).2 (haircutSeq r X h n) :=
  (rfl)

/-- Haircut process induced by a sequence of haircuts `h : ℕ → ℝ≥0 × ℝ≥0` whose haircut times
exceed any fixed time `t` eventually, evaluated after all haircuts with time `≤ t`. -/
def haircutProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (h : ℕ → ℝ≥0 × ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  @dite ℝ≥0 (∃ k : ℕ, t < (h k).2) (Classical.propDecidable _)
    (fun hex ↦ haircutSeq r X h (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex) t ω)
    (fun _ ↦ 0)

lemma haircutProcess_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (h : ℕ → ℝ≥0 × ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    haircutProcess r X h t ω =
      @dite ℝ≥0 (∃ k : ℕ, t < (h k).2) (Classical.propDecidable _)
        (fun hex ↦ haircutSeq r X h (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex) t ω)
        (fun _ ↦ 0) :=
  (rfl)

/-- Regular haircut sequence `(ℓ, s + n * i)_{n ∈ ℕ}` with constant cutoff `ℓ` and period `i`. -/
def regularHaircut (ℓ s i : ℝ≥0) (n : ℕ) : ℝ≥0 × ℝ≥0 :=
  (ℓ, s + n * i)

@[simp]
lemma regularHaircut_apply (ℓ s i : ℝ≥0) (n : ℕ) :
    regularHaircut ℓ s i n = (ℓ, s + n * i) :=
  (rfl)

/-- Rattiness (coefficient of variation) `R(K) = √Var(K) / 𝔼(K)` of a real-valued random variable
`K` with nonzero expectation and finite variance. -/
def rattiness [MeasurableSpace Ω] (K : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Real.sqrt (Var[K; P]) / P[K]

lemma rattiness_def [MeasurableSpace Ω] (K : Ω → ℝ) (P : Measure Ω) :
    rattiness K P = Real.sqrt (Var[K; P]) / P[K] :=
  (rfl)

/-- Scale function `g : [0, ∞) → [0, 1)` giving `R(G_t) = g(λ t)` for `t > 0`. -/
def rattinessScale (x : ℝ) : ℝ :=
  if x = 0 then 0
  else Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) / (1 - Real.exp (-x))

lemma rattinessScale_def (x : ℝ) :
    rattinessScale x =
      if x = 0 then 0
      else Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) / (1 - Real.exp (-x)) :=
  (rfl)

@[simp]
lemma rattinessScale_zero : rattinessScale 0 = 0 := by
  simp [rattinessScale_def]

lemma rattinessScale_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    rattinessScale x =
      Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) / (1 - Real.exp (-x)) := by
  simp [rattinessScale_def, hx]

end Definitions

section PathwiseAPI

variable {Ω : Type*} {X : ℕ → Ω → ℝ≥0}

lemma timingProcess_le_self (t : ℝ≥0) (ω : Ω) : timingProcess X t ω ≤ t := by
  rw [timingProcess_def]
  refine csInf_le (OrderBot.bddBelow _) ⟨0, ?_, ?_⟩
  · simp
  · simp

@[simp]
lemma timingProcess_zero (ω : Ω) : timingProcess X 0 ω = 0 :=
  le_antisymm (timingProcess_le_self 0 ω) bot_le

lemma timingProcess_lt_iff {t r : ℝ≥0} {ω : Ω} :
    timingProcess X t ω < r ↔ ∃ n : ℕ, arrival X n ω ≤ t ∧ t - arrival X n ω < r := by
  rw [timingProcess_def]
  have hne : {u : ℝ≥0 | ∃ n : ℕ, arrival X n ω ≤ t ∧ u = t - arrival X n ω}.Nonempty :=
    ⟨t, 0, by simp, by simp⟩
  rw [csInf_lt_iff (OrderBot.bddBelow _) hne]
  constructor
  · rintro ⟨u, ⟨n, hn, rfl⟩, hur⟩
    exact ⟨n, hn, hur⟩
  · rintro ⟨n, hn, hnr⟩
    exact ⟨t - arrival X n ω, ⟨n, hn, rfl⟩, hnr⟩

lemma timingProcess_eq_sub_of_arrival_le_lt {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (hle : arrival X n ω ≤ t) (hlt : t < arrival X (n + 1) ω) :
    timingProcess X t ω = t - arrival X n ω := by
  rw [timingProcess_def]
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨n, hle, rfl⟩) ?_
  refine le_csInf ⟨t, 0, by simp, by simp⟩ ?_
  rintro u ⟨k, hk, rfl⟩
  have hkn : k ≤ n := by
    by_contra! hnk
    have hk' : n + 1 ≤ k := hnk
    have hlt' : t < arrival X k ω := hlt.trans_le (monotone_arrival X ω hk')
    exact not_le_of_gt hlt' hk
  exact tsub_le_tsub_left (monotone_arrival X ω hkn) t

lemma timingProcess_eq_sub_arrival {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (t : ℝ≥0) :
    timingProcess X t ω = t - arrival X (renewalCountNat X t ω) ω :=
  timingProcess_eq_sub_of_arrival_le_lt
    (arrival_renewalCountNat_le hω t) (lt_arrival_renewalCountNat_succ hω t)

@[simp]
lemma timingProcess_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ≥0) (ω' : Ω') :
    timingProcess (fun n ω ↦ X n (f ω)) t ω' = timingProcess X t (f ω') := by
  simp only [timingProcess_def, arrival_def]

lemma timingProcess_eq_self_of_lt {t : ℝ≥0} {ω : Ω} (ht : t < X 0 ω) :
    timingProcess X t ω = t := by
  have h1 : t < arrival X 1 ω := by simpa [arrival_succ] using ht
  simpa using timingProcess_eq_sub_of_arrival_le_lt (n := 0) (by simp) h1

lemma timingProcess_lt_self_of_le {t : ℝ≥0} {ω : Ω} (h0 : 0 < X 0 ω) (ht : X 0 ω ≤ t) :
    timingProcess X t ω < t := by
  rw [timingProcess_lt_iff]
  refine ⟨1, ?_, ?_⟩
  · simpa [arrival_succ] using ht
  · simp only [arrival_succ, arrival_zero, zero_add]
    exact tsub_lt_self (h0.trans_le ht) h0

lemma timingProcess_eq_self_iff {t : ℝ≥0} {ω : Ω} (h0 : 0 < X 0 ω) :
    timingProcess X t ω = t ↔ t < X 0 ω := by
  constructor
  · intro h
    by_contra! hle
    exact absurd h (ne_of_lt (timingProcess_lt_self_of_le h0 hle))
  · exact timingProcess_eq_self_of_lt

lemma timingProcess_add_eq_renewalRestart {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (s δ : ℝ≥0) :
    timingProcess X (s + δ) ω =
      if δ < renewalExcess X s ω then timingProcess X s ω + δ
      else timingProcess (renewalRestart X s) δ ω := by
  split_ifs with hδ
  · have hk : arrival X (renewalCountNat X s ω) ω ≤ s + δ :=
      (arrival_renewalCountNat_le hω s).trans le_self_add
    have hk1 : s + δ < arrival X (renewalCountNat X s ω + 1) ω := by
      rw [← add_renewalExcess hω s]
      exact add_lt_add_right hδ s
    rw [timingProcess_eq_sub_of_arrival_le_lt hk hk1, timingProcess_eq_sub_arrival hω s]
    exact (tsub_add_eq_add_tsub (arrival_renewalCountNat_le hω s)).symm
  · have hr := tendsto_arrival_renewalRestart hω s
    rw [timingProcess_eq_sub_arrival hω (s + δ), timingProcess_eq_sub_arrival hr δ,
      renewalCountNat_renewalRestart hω s δ]
    have hpos : 0 < renewalCountNat X (s + δ) ω - renewalCountNat X s ω := by
      rw [← renewalCountNat_renewalRestart hω s δ]
      exact Nat.pos_of_ne_zero fun hz ↦ hδ <| by
        have hlt := lt_arrival_renewalCountNat_succ hr δ
        rw [hz, zero_add] at hlt
        simpa [arrival_succ] using hlt
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hj' : renewalCountNat X (s + δ) ω - renewalCountNat X s ω = j + 1 := hj
    rw [hj']
    have hadd : s + arrival (renewalRestart X s) (j + 1) ω =
        arrival X (renewalCountNat X (s + δ) ω) ω := by
      rw [add_arrival_renewalRestart hω s j]
      have hsub : renewalCountNat X s ω + j + 1 = renewalCountNat X (s + δ) ω := by
        have hm : renewalCountNat X s ω ≤ renewalCountNat X (s + δ) ω :=
          monotone_renewalCountNat X ω le_self_add
        omega
      rw [hsub]
    rw [← hadd]
    exact add_tsub_add_eq_tsub_left s δ (arrival (renewalRestart X s) (j + 1) ω)

lemma applyHaircut_of_lt {r : ℝ≥0} {ℓ s t : ℝ≥0} {H : ℝ≥0 → Ω → ℝ≥0} {ω : Ω}
    (ht : t < s) :
    applyHaircut r X ℓ s H t ω = H t ω := by
  simp [applyHaircut_def, ht]

@[simp]
lemma applyHaircut_at_time {r : ℝ≥0} {ℓ s : ℝ≥0} {H : ℝ≥0 → Ω → ℝ≥0} {ω : Ω} :
    applyHaircut r X ℓ s H s ω = min (H s ω) ℓ := by
  simp [applyHaircut_def]

lemma applyHaircut_eq_on_Ici {r : ℝ≥0} {ℓ s t : ℝ≥0} {H : ℝ≥0 → Ω → ℝ≥0} {ω : Ω}
    (ht : s ≤ t) (hω : 0 < renewalExcess X s ω) :
    applyHaircut r X ℓ s H t ω =
      if t - s < renewalExcess X s ω then min (H s ω) ℓ + r * (t - s)
      else r * timingProcess (renewalRestart X s) (t - s) ω := by
  rw [applyHaircut_def, ite_eq_right (not_lt_of_ge ht)]
  by_cases hteq : t = s
  · subst hteq
    simp [hω]
  · simp [hteq]

lemma haircutSeq_eq_of_lt {r : ℝ≥0} {h : ℕ → ℝ≥0 × ℝ≥0} {t : ℝ≥0} {n : ℕ}
    (ht : t < (h n).2) (ω : Ω) :
    haircutSeq r X h (n + 1) t ω = haircutSeq r X h n t ω := by
  rw [haircutSeq_succ, applyHaircut_of_lt ht]

lemma haircutProcess_eq_haircutSeq_of_monotone {r : ℝ≥0} {h : ℕ → ℝ≥0 × ℝ≥0}
    (hmono : Monotone fun j ↦ (h j).2) {t : ℝ≥0} {k : ℕ} (hk : t < (h k).2) (ω : Ω) :
    haircutProcess r X h t ω = haircutSeq r X h k t ω := by
  rw [haircutProcess_def]
  split_ifs with hex
  · set m := Nat.find hex
    have hm_lt : t < (h m).2 := Nat.find_spec hex
    have hm_le : m ≤ k := Nat.find_min' hex hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
    rw [hd]
    clear hd hm_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have hlt : t < (h (m + d)).2 := hm_lt.trans_le (hmono (Nat.le_add_right m d))
      rw [← Nat.add_assoc, haircutSeq_eq_of_lt hlt, ih]
  · exact absurd ⟨k, hk⟩ hex

lemma regularHaircut_time_monotone (ℓ s i : ℝ≥0) :
    Monotone fun j ↦ (regularHaircut ℓ s i j).2 := by
  intro a b hab
  simp only [regularHaircut_apply]
  gcongr

lemma haircutProcess_eq_of_regular {r ℓ s i t : ℝ≥0} (_hi : 0 < i) (n : ℕ)
    (ht : t ∈ Ico (s + n * i) (s + (n + 1) * i)) (ω : Ω) :
    haircutProcess r X (regularHaircut ℓ s i) t ω =
      haircutSeq r X (regularHaircut ℓ s i) (n + 1) t ω :=
  haircutProcess_eq_haircutSeq_of_monotone (regularHaircut_time_monotone ℓ s i)
    (by simpa [regularHaircut_apply] using ht.2) ω

lemma haircutProcess_eq_growing_of_lt {r ℓ s i t : ℝ≥0}
    (ht : t < s) (ω : Ω) :
    haircutProcess r X (regularHaircut ℓ s i) t ω = growingProcess r X t ω := by
  rw [← haircutSeq_zero r X (regularHaircut ℓ s i)]
  exact haircutProcess_eq_haircutSeq_of_monotone (regularHaircut_time_monotone ℓ s i)
    (by simpa [regularHaircut_apply] using ht) ω

lemma firstHittingTime_zero (ω : Ω) : firstHittingTime X 0 ω = 0 := by
  rw [firstHittingTime_def]
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) (timingProcess_zero ω)) bot_le

lemma firstHittingTime_eq_arrival_add_of_min {α : ℝ≥0} {ω : Ω} {m : ℕ}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop)
    (hm : α < X m ω) (hmin : ∀ k < m, X k ω ≤ α) :
    firstHittingTime X α ω = arrival X m ω + α := by
  have hhit_mem : timingProcess X (arrival X m ω + α) ω = α := by
    have hle : arrival X m ω ≤ arrival X m ω + α := le_self_add
    have hlt : arrival X m ω + α < arrival X (m + 1) ω := by
      rw [arrival_succ]
      exact add_lt_add_right hm (arrival X m ω)
    rw [timingProcess_eq_sub_of_arrival_le_lt hle hlt]
    exact add_tsub_cancel_left _ _
  rw [firstHittingTime_def]
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hhit_mem) ?_
  refine le_csInf ⟨arrival X m ω + α, hhit_mem⟩ ?_
  intro t ht
  by_contra! hlt
  have ht_Z : timingProcess X t ω < α := by
    rw [timingProcess_eq_sub_arrival hω t]
    set k := renewalCountNat X t ω
    have hk_le_m : k ≤ m := by
      by_contra! hmk
      have hm1_le_k : m + 1 ≤ k := hmk
      have h_arr : arrival X m ω + α < arrival X k ω := by
        calc arrival X m ω + α < arrival X (m + 1) ω := by
              rw [arrival_succ]; exact add_lt_add_right hm (arrival X m ω)
          _ ≤ arrival X k ω := monotone_arrival X ω hm1_le_k
      exact not_le_of_gt (hlt.trans h_arr) (arrival_renewalCountNat_le hω t)
    rcases lt_or_eq_of_le hk_le_m with hk_lt | hkm
    · have hk1 : t < arrival X k ω + X k ω := by
        simpa [arrival_succ] using lt_arrival_renewalCountNat_succ hω t
      have hsub : t - arrival X k ω < X k ω := by
        have hle := arrival_renewalCountNat_le hω t
        exact tsub_lt_iff_left hle |>.mpr (by simpa [add_comm] using hk1)
      exact hsub.trans_le (hmin k hk_lt)
    · have hle : arrival X k ω ≤ t := arrival_renewalCountNat_le hω t
      rw [hkm] at hle ⊢
      exact tsub_lt_iff_left hle |>.mpr (by simpa [add_comm] using hlt)
  exact absurd ht ht_Z.ne

lemma firstHittingTime_growingProcess_eq {r α : ℝ≥0} (hr : 0 < r) (ω : Ω) :
    sInf {t : ℝ≥0 | growingProcess r X t ω = α} = firstHittingTime X (α / r) ω := by
  rw [firstHittingTime_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq, growingProcess_apply]
  exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hr.ne'],
    fun h ↦ by rw [h, mul_div_cancel₀ _ hr.ne']⟩

/-- First index `m` where `α < X m ω`, when such an index exists, or `0` otherwise. -/
def firstExceedIndex (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) : ℕ :=
  @dite ℕ (∃ n : ℕ, α < X n ω) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)

lemma firstExceedIndex_def (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) :
    firstExceedIndex X α ω =
      @dite ℕ (∃ n : ℕ, α < X n ω) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) :=
  (rfl)

lemma firstExceedIndex_spec {α : ℝ≥0} {ω : Ω} (hhit : ∃ n : ℕ, α < X n ω) :
    α < X (firstExceedIndex X α ω) ω := by
  rw [firstExceedIndex_def, dite_eq_left hhit]
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hhit

lemma firstExceedIndex_min {α : ℝ≥0} {ω : Ω} (hhit : ∃ n : ℕ, α < X n ω)
    {k : ℕ} (hk : k < firstExceedIndex X α ω) : X k ω ≤ α := by
  rw [firstExceedIndex_def, dite_eq_left hhit] at hk
  exact not_lt.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hhit _ hk)

lemma firstExceedIndex_eq_iff {α : ℝ≥0} {ω : Ω} {m : ℕ} :
    (∃ n : ℕ, α < X n ω) ∧ firstExceedIndex X α ω = m ↔
      (∀ k < m, X k ω ≤ α) ∧ α < X m ω := by
  constructor
  · rintro ⟨hhit, rfl⟩
    exact ⟨fun k hk ↦ firstExceedIndex_min hhit hk, firstExceedIndex_spec hhit⟩
  · rintro ⟨hmin, hm⟩
    have hhit : ∃ n : ℕ, α < X n ω := ⟨m, hm⟩
    refine ⟨hhit, ?_⟩
    rw [firstExceedIndex_def, dite_eq_left hhit]
    exact le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hhit _ hm)
      (le_of_not_gt fun hlt ↦ not_le_of_gt
        (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hhit) (hmin _ hlt))

/-- Shifted inter-renewal sequence starting at the hitting index `m = firstExceedIndex X α ω`. -/
def shiftedInterRenewals (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ≥0 :=
  if k = 0 then X (firstExceedIndex X α ω) ω - α
  else X (firstExceedIndex X α ω + k) ω

@[simp]
lemma shiftedInterRenewals_zero (α : ℝ≥0) (ω : Ω) :
    shiftedInterRenewals X α ω 0 = X (firstExceedIndex X α ω) ω - α := by
  simp [shiftedInterRenewals]

@[simp]
lemma shiftedInterRenewals_succ (α : ℝ≥0) (ω : Ω) (k : ℕ) :
    shiftedInterRenewals X α ω (k + 1) = X (firstExceedIndex X α ω + (k + 1)) ω := by
  simp [shiftedInterRenewals]

lemma arrival_shiftedInterRenewals_succ {α : ℝ≥0} {ω : Ω} (hhit : ∃ n : ℕ, α < X n ω) (k : ℕ) :
    arrival (fun n ω ↦ shiftedInterRenewals X α ω n) (k + 1) ω +
        (arrival X (firstExceedIndex X α ω) ω + α) =
      arrival X (firstExceedIndex X α ω + k + 1) ω := by
  set m := firstExceedIndex X α ω
  have hm : α < X m ω := firstExceedIndex_spec hhit
  induction k with
  | zero =>
    simp only [arrival_succ, arrival_zero, zero_add, shiftedInterRenewals_zero, Nat.add_zero]
    have hcomm : X m ω - α + (arrival X m ω + α) = arrival X m ω + (X m ω - α + α) := by ring
    rw [hcomm, tsub_add_cancel_of_le hm.le]
  | succ k ih =>
    rw [arrival_succ]
    have hcomm :
        arrival (fun n ω ↦ shiftedInterRenewals X α ω n) (k + 1) ω +
          shiftedInterRenewals X α ω (k + 1) + (arrival X m ω + α) =
        arrival (fun n ω ↦ shiftedInterRenewals X α ω n) (k + 1) ω +
          (arrival X m ω + α) + shiftedInterRenewals X α ω (k + 1) := by ring
    rw [hcomm, ih, shiftedInterRenewals_succ,
      show m + k + 1 = m + (k + 1) by omega,
      show m + (k + 1) + 1 = m + (k + 1) + 1 by omega, ← arrival_succ]

lemma startedTimingProcess_eq_of_hit {α t : ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop)
    (hhit : ∃ n : ℕ, α < X n ω) :
    let W := fun k ω' ↦ shiftedInterRenewals X α ω' k
    startedTimingProcess X α t ω =
      if t < W 0 ω then α + t else timingProcess W t ω := by
  dsimp only
  set W := fun k ω' ↦ shiftedInterRenewals X α ω' k
  set m := firstExceedIndex X α ω
  have hm : α < X m ω := firstExceedIndex_spec hhit
  have hmin : ∀ k < m, X k ω ≤ α := fun k hk ↦ firstExceedIndex_min hhit hk
  have htau : firstHittingTime X α ω = arrival X m ω + α :=
    firstHittingTime_eq_arrival_add_of_min hω hm hmin
  rw [startedTimingProcess_def, htau]
  split_ifs with ht
  · have ht' : t < X m ω - α := by simpa [W, shiftedInterRenewals_zero] using ht
    have hle : arrival X m ω ≤ arrival X m ω + α + t := by
      rw [add_assoc]; exact le_self_add
    have hlt : arrival X m ω + α + t < arrival X (m + 1) ω := by
      rw [arrival_succ, add_assoc]
      exact add_lt_add_right (lt_tsub_iff_left.mp ht') _
    rw [timingProcess_eq_sub_of_arrival_le_lt hle hlt, add_assoc, add_tsub_cancel_left]
  · have hW_tend : Tendsto (fun n ↦ arrival W n ω) atTop atTop := by
      apply (tendsto_add_atTop_iff_nat 1).1
      refine tendsto_atTop.2 fun b ↦ ?_
      have hlim := hω.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat m))
      filter_upwards [(tendsto_atTop.1 hlim) (b + (arrival X m ω + α))] with n hn
      have hadd := arrival_shiftedInterRenewals_succ hhit n
      have hle' : b + (arrival X m ω + α) ≤ arrival X (m + n + 1) ω := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
      rw [← hadd] at hle'
      exact le_of_add_le_add_right hle'
    have hj_pos : 0 < renewalCountNat W t ω := by
      apply Nat.pos_of_ne_zero
      intro hj0
      have hlt := lt_arrival_renewalCountNat_succ hW_tend t
      rw [hj0, zero_add, arrival_succ, arrival_zero, zero_add] at hlt
      exact absurd hlt (not_lt.mpr (not_lt.mp ht))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have h1 : arrival X (m + k + 1) ω ≤ arrival X m ω + α + t := by
      rw [← arrival_shiftedInterRenewals_succ hhit k, add_comm (arrival X m ω + α) t]
      have ha := arrival_renewalCountNat_le hW_tend t
      rw [hk] at ha
      gcongr
    have h2 : arrival X m ω + α + t < arrival X (m + k + 2) ω := by
      rw [show m + k + 2 = m + (k + 1) + 1 by omega,
        ← arrival_shiftedInterRenewals_succ hhit (k + 1), add_comm (arrival X m ω + α) t]
      have ha := lt_arrival_renewalCountNat_succ hW_tend t
      rw [hk] at ha
      gcongr
    rw [timingProcess_eq_sub_of_arrival_le_lt h1 h2, timingProcess_eq_sub_arrival hW_tend t, hk,
      ← arrival_shiftedInterRenewals_succ hhit k]
    change arrival X m ω + α + t - (arrival W (k + 1) ω + (arrival X m ω + α)) =
      t - arrival W (k + 1) ω
    rw [add_comm (arrival W (k + 1) ω) (arrival X m ω + α)]
    exact add_tsub_add_eq_tsub_left (arrival X m ω + α) t (arrival W (k + 1) ω)

/-- Explicit measurable formula agreeing a.e. with `firstHittingTime X α`. -/
def hittingTimeFormula (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  @dite ℝ≥0 (∃ n : ℕ, α < X n ω) (Classical.propDecidable _)
    (fun _ ↦ arrival X (firstExceedIndex X α ω) ω + α) (fun _ ↦ 0)

lemma hittingTimeFormula_def (X : ℕ → Ω → ℝ≥0) (α : ℝ≥0) (ω : Ω) :
    hittingTimeFormula X α ω =
      @dite ℝ≥0 (∃ n : ℕ, α < X n ω) (Classical.propDecidable _)
        (fun _ ↦ arrival X (firstExceedIndex X α ω) ω + α) (fun _ ↦ 0) :=
  (rfl)

end PathwiseAPI

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ≥0}

@[fun_prop]
lemma measurable_deterministicProcess {d : ℝ≥0 → ℝ} (t : ℝ≥0) :
    Measurable (deterministicProcess d t : Ω → ℝ) :=
  measurable_const

@[fun_prop]
lemma measurable_renewalTimes (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (renewalTimes X n) :=
  measurable_arrival hX n

@[fun_prop]
lemma measurable_timingProcess (hX : ∀ n, Measurable (X n)) (t : ℝ≥0) :
    Measurable (timingProcess X t) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hpre : timingProcess X t ⁻¹' Iio r =
      ⋃ n : ℕ, {ω | arrival X n ω ≤ t} ∩ {ω | t - arrival X n ω < r} := by
    ext ω
    simp only [mem_preimage, mem_Iio, timingProcess_lt_iff, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (measurableSet_le (measurable_arrival hX n) measurable_const).inter
    (measurableSet_lt (measurable_const.sub (measurable_arrival hX n)) measurable_const)

lemma measurable_timingProcess_comp (hX : ∀ n, Measurable (X n)) {T : Ω → ℝ≥0}
    (hT : Measurable T) :
    Measurable (fun ω ↦ timingProcess X (T ω) ω) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hpre : (fun ω ↦ timingProcess X (T ω) ω) ⁻¹' Iio r =
      ⋃ n : ℕ, {ω | arrival X n ω ≤ T ω} ∩ {ω | T ω - arrival X n ω < r} := by
    ext ω
    simp only [mem_preimage, mem_Iio, timingProcess_lt_iff, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (measurableSet_le (measurable_arrival hX n) hT).inter
    (measurableSet_lt (hT.sub (measurable_arrival hX n)) measurable_const)

@[fun_prop]
lemma measurable_resettingProcess {d : ℝ≥0 → ℝ} (hd : Measurable d)
    (hX : ∀ n, Measurable (X n)) (t : ℝ≥0) :
    Measurable (resettingProcess d X t) :=
  hd.comp (measurable_timingProcess hX t)

@[fun_prop]
lemma measurable_growingProcess (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (t : ℝ≥0) :
    Measurable (growingProcess r X t) :=
  (measurable_timingProcess hX t).const_mul r

@[fun_prop]
lemma measurable_applyHaircut (r ℓ s : ℝ≥0) (hX : ∀ n, Measurable (X n))
    {H : ℝ≥0 → Ω → ℝ≥0} (hH : ∀ u, Measurable (H u)) (t : ℝ≥0) :
    Measurable (applyHaircut r X ℓ s H t) := by
  by_cases hlt : t < s
  · have h1 : applyHaircut r X ℓ s H t = H t := funext fun ω ↦ applyHaircut_of_lt hlt
    rw [h1]
    exact hH t
  · by_cases hteq : t = s
    · subst hteq
      have h1 : applyHaircut r X ℓ t H t = fun ω ↦ min (H t ω) ℓ :=
        funext fun ω ↦ applyHaircut_at_time
      rw [h1]
      exact (hH t).min measurable_const
    · have h1 : applyHaircut r X ℓ s H t =
          fun ω ↦ if t - s < renewalExcess X s ω then min (H s ω) ℓ + r * (t - s)
          else r * timingProcess (renewalRestart X s) (t - s) ω := by
        funext ω
        simp [applyHaircut_def, hlt, hteq]
      rw [h1]
      refine Measurable.ite ?_ (((hH s).min measurable_const).add measurable_const) ?_
      · exact measurableSet_lt measurable_const (measurable_renewalExcess hX s)
      · exact (measurable_timingProcess (measurable_renewalRestart hX s) (t - s)).const_mul r

@[fun_prop]
lemma measurable_haircutSeq (r : ℝ≥0) (hX : ∀ n, Measurable (X n))
    (h : ℕ → ℝ≥0 × ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    Measurable (haircutSeq r X h n t) := by
  induction n generalizing t with
  | zero => exact measurable_growingProcess r hX t
  | succ n ih => exact measurable_applyHaircut r (h n).1 (h n).2 hX ih t

@[fun_prop]
lemma measurable_haircutProcess (r : ℝ≥0) (hX : ∀ n, Measurable (X n))
    (h : ℕ → ℝ≥0 × ℝ≥0) (t : ℝ≥0) :
    Measurable (haircutProcess r X h t) := by
  by_cases hex : ∃ k : ℕ, t < (h k).2
  · have heq : haircutProcess r X h t =
        haircutSeq r X h (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex) t := by
      funext ω
      rw [haircutProcess_def, dite_eq_left hex]
    rw [heq]
    exact measurable_haircutSeq r hX h (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex) t
  · have heq : haircutProcess r X h t = fun _ ↦ 0 := by
      funext ω
      rw [haircutProcess_def, dite_eq_right hex]
    rw [heq]
    exact measurable_const

lemma ae_exists_gt_of_iid {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ≥0}
    (hpos : 0 < P {ω | α < X 0 ω}) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, α < X n ω := by
  rw [ae_iff]
  simp only [not_exists, not_lt]
  let E : ℕ → Set Ω := fun n ↦ {ω | X n ω ≤ α}
  have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_le (hX n) measurable_const
  have hE_eq (n : ℕ) : P (E n) = P (E 0) := by
    have h0 := (hid n).measure_mem_eq (s := Iic α) measurableSet_Iic
    simpa [E, preimage] using h0
  have hE_lt_one : P (E 0) < 1 := by
    have hcomp : (E 0)ᶜ = {ω | α < X 0 ω} := by ext ω; simp [E]
    have hsum := prob_add_prob_compl (μ := P) (hEm 0)
    rw [hcomp] at hsum
    have hne : P (E 0) ≠ ⊤ := measure_ne_top P (E 0)
    by_contra! hge
    have h1 : 1 ≤ P (E 0) := hge
    have h2 : P (E 0) < P (E 0) + P {ω | α < X 0 ω} :=
      ENNReal.lt_add_right hne hpos.ne'
    have h3 : 1 < P (E 0) + P {ω | α < X 0 ω} := lt_of_le_of_lt h1 h2
    exact h3.ne' hsum
  have hle_pow (N : ℕ) : P {ω | ∀ n : ℕ, X n ω ≤ α} ≤ (P (E 0)) ^ N := by
    have hsub : {ω | ∀ n : ℕ, X n ω ≤ α} ⊆ ⋂ n ∈ Finset.range N, X n ⁻¹' Iic α := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, mem_Iic]
      exact fun n _ ↦ hω n
    have hprod : P (⋂ n ∈ Finset.range N, X n ⁻¹' Iic α) =
        ∏ n ∈ Finset.range N, P (X n ⁻¹' Iic α) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) (Finset.range N)
        (fun _ _ ↦ measurableSet_Iic)
    calc P {ω | ∀ n : ℕ, X n ω ≤ α}
      _ ≤ P (⋂ n ∈ Finset.range N, X n ⁻¹' Iic α) := measure_mono hsub
      _ = ∏ n ∈ Finset.range N, P (X n ⁻¹' Iic α) := hprod
      _ = (P (E 0)) ^ N := by
        have hEq : ∀ n ∈ Finset.range N, P (X n ⁻¹' Iic α) = P (E 0) := fun n _ ↦ hE_eq n
        rw [Finset.prod_congr rfl hEq, Finset.prod_const, Finset.card_range]
  have htend : Tendsto (fun N : ℕ ↦ (P (E 0)) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hE_lt_one
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle_pow)) bot_le

@[fun_prop]
lemma measurable_firstExceedIndex (hX : ∀ n, Measurable (X n)) (α : ℝ≥0) :
    Measurable (firstExceedIndex X α) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have hpre : firstExceedIndex X α ⁻¹' {0} =
        (⋂ n : ℕ, {ω | X n ω ≤ α}) ∪ {ω | α < X 0 ω} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h0
        by_cases hex : ∃ n : ℕ, α < X n ω
        · right
          simpa [h0] using firstExceedIndex_spec hex
        · left
          exact fun n ↦ not_lt.mp fun h ↦ hex ⟨n, h⟩
      · rintro (hall | h0)
        · have hno : ¬ ∃ n : ℕ, α < X n ω := not_exists.mpr fun n ↦ not_lt.mpr (hall n)
          rw [firstExceedIndex_def, dite_eq_right hno]
        · exact (firstExceedIndex_eq_iff.mpr ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), h0⟩).2
    rw [hpre]
    exact (MeasurableSet.iInter fun n ↦ measurableSet_le (hX n) measurable_const).union
      (measurableSet_lt measurable_const (hX 0))
  · have hpre : firstExceedIndex X α ⁻¹' {m} =
        (⋂ k : ℕ, ⋂ (_ : k < m), {ω | X k ω ≤ α}) ∩ {ω | α < X m ω} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        have hex : ∃ n : ℕ, α < X n ω := by
          by_contra hno
          rw [firstExceedIndex_def, dite_eq_right hno] at h
          exact hm h.symm
        exact firstExceedIndex_eq_iff.mp ⟨hex, h⟩
      · intro ⟨hmin, hlt⟩
        exact (firstExceedIndex_eq_iff.mpr ⟨hmin, hlt⟩).2
    rw [hpre]
    refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hX k) measurable_const).inter ?_
    exact measurableSet_lt measurable_const (hX m)

@[fun_prop]
lemma measurable_shiftedInterRenewals (hX : ∀ n, Measurable (X n)) (α : ℝ≥0) (k : ℕ) :
    Measurable (fun ω ↦ shiftedInterRenewals X α ω k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp_rw [shiftedInterRenewals_zero]
    have hidx : Measurable (fun ω ↦ X (firstExceedIndex X α ω) ω) :=
      (measurable_pi_iff.2 hX).eval_index (measurable_firstExceedIndex hX α)
    exact hidx.sub_const α
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp_rw [shiftedInterRenewals_succ]
    exact (measurable_pi_iff.2 hX).eval_index ((measurable_firstExceedIndex hX α).add_const (j + 1))

@[fun_prop]
lemma measurable_hittingTimeFormula (hX : ∀ n, Measurable (X n)) (α : ℝ≥0) :
    Measurable (hittingTimeFormula X α) := by
  classical
  have h1 : hittingTimeFormula X α =
      fun ω ↦ if ∃ n : ℕ, α < X n ω then
        arrival X (firstExceedIndex X α ω) ω + α else 0 := by
    funext ω
    rw [hittingTimeFormula_def]
    split_ifs <;> rfl
  rw [h1]
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (hX n)
  · have harr : Measurable (fun ω ↦ arrival X (firstExceedIndex X α ω) ω) :=
      (Measurable.of_eval (measurable_arrival hX)).eval_index (measurable_firstExceedIndex hX α)
    exact harr.add_const α

lemma ae_firstHittingTime_eq_formula {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ≥0}
    (hpos : 0 < P {ω | α < X 0 ω}) :
    firstHittingTime X α =ᵐ[P] hittingTimeFormula X α := by
  have hzero : P {ω | X 0 ω = 0} < 1 := by
    have hle : {ω | X 0 ω = 0} ⊆ {ω | α < X 0 ω}ᶜ := by
      intro ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      simp only [mem_ofPred_eq] at hω
      rw [hω]
      exact bot_le
    have hcomp : P ({ω | α < X 0 ω}ᶜ) < 1 := by
      rw [measure_compl (measurableSet_lt measurable_const (hX 0)) (measure_ne_top _ _),
        measure_univ]
      exact ENNReal.sub_lt_self (by simp) one_ne_zero hpos.ne'
    exact (measure_mono hle).trans_lt hcomp
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero,
    ae_exists_gt_of_iid hX hindep hid hpos] with ω hω hhit
  rw [hittingTimeFormula_def, dite_eq_left hhit]
  exact firstHittingTime_eq_arrival_add_of_min hω (firstExceedIndex_spec hhit)
    (fun k hk ↦ firstExceedIndex_min hhit hk)

lemma aemeasurable_firstHittingTime {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ≥0}
    (hpos : 0 < P {ω | α < X 0 ω}) :
    AEMeasurable (firstHittingTime X α) P :=
  (measurable_hittingTimeFormula hX α).aemeasurable.congr
    (ae_firstHittingTime_eq_formula hX hindep hid hpos).symm

lemma aemeasurable_startedTimingProcess {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ≥0}
    (hpos : 0 < P {ω | α < X 0 ω}) (t : ℝ≥0) :
    AEMeasurable (startedTimingProcess X α t) P := by
  refine (measurable_timingProcess_comp hX
    ((measurable_hittingTimeFormula hX α).add_const t)).aemeasurable.congr ?_
  filter_upwards [ae_firstHittingTime_eq_formula hX hindep hid hpos] with ω hω
  simp only [startedTimingProcess_apply, hω]

lemma ae_firstHittingTime_mem {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ≥0}
    (hpos : 0 < P {ω | α < X 0 ω}) :
    ∀ᵐ ω ∂P, timingProcess X (firstHittingTime X α ω) ω = α := by
  have hzero : P {ω | X 0 ω = 0} < 1 := by
    have hle : {ω | X 0 ω = 0} ⊆ {ω | α < X 0 ω}ᶜ := fun ω hω ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      simp only [mem_ofPred_eq] at hω
      rw [hω]; exact bot_le
    have hcomp : P ({ω | α < X 0 ω}ᶜ) < 1 := by
      rw [measure_compl (measurableSet_lt measurable_const (hX 0)) (measure_ne_top _ _),
        measure_univ]
      exact ENNReal.sub_lt_self (by simp) one_ne_zero hpos.ne'
    exact (measure_mono hle).trans_lt hcomp
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero,
    ae_exists_gt_of_iid hX hindep hid hpos] with ω hω hhit
  rw [firstHittingTime_eq_arrival_add_of_min hω (firstExceedIndex_spec hhit)
    (fun k hk ↦ firstExceedIndex_min hhit hk)]
  set m := firstExceedIndex X α ω
  have hm : α < X m ω := firstExceedIndex_spec hhit
  have hlt : arrival X m ω + α < arrival X (m + 1) ω := by
    rw [arrival_succ]; exact add_lt_add_right hm (arrival X m ω)
  rw [timingProcess_eq_sub_of_arrival_le_lt le_self_add hlt]
  exact add_tsub_cancel_left _ _

end Measurability

section CanonicalModel

/-- Canonical infinite-product probability measure for i.i.d. `exp(λ)` inter-renewal times on
`ℕ → ℝ≥0`. -/
def expRenewalMeasure (lam : ℝ) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ ↦ nnrealExpMeasure lam

lemma expRenewalMeasure_def (lam : ℝ) :
    expRenewalMeasure lam = Measure.infinitePi fun _ ↦ nnrealExpMeasure lam :=
  (rfl)

/-- Canonical `n`-th inter-renewal coordinate `ω n` on `ℕ → ℝ≥0`. -/
def expCoord (n : ℕ) (ω : ℕ → ℝ≥0) : ℝ≥0 :=
  ω n

@[simp]
lemma expCoord_apply (n : ℕ) (ω : ℕ → ℝ≥0) : expCoord n ω = ω n :=
  (rfl)

@[fun_prop]
lemma measurable_expCoord (n : ℕ) : Measurable (expCoord n) :=
  measurable_pi_apply n

lemma isProbabilityMeasure_expRenewalMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (expRenewalMeasure lam) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (nnrealExpMeasure lam) :=
    fun _ ↦ isProbabilityMeasure_nnrealExpMeasure hlam
  rw [expRenewalMeasure_def]
  infer_instance

lemma iIndepFun_expCoord {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun expCoord (expRenewalMeasure lam) := by
  rw [expRenewalMeasure_def]
  exact @iIndepFun_infinitePi _ _ _ _ _ (fun _ ↦ nnrealExpMeasure lam)
    (fun _ ↦ isProbabilityMeasure_nnrealExpMeasure hlam) _ (fun _ ↦ measurable_id)

lemma hasLaw_expCoord {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    HasLaw (fun ω ↦ (expCoord n ω : ℝ)) (expMeasure lam) (expRenewalMeasure lam) := by
  have := isProbabilityMeasure_expRenewalMeasure hlam
  have hmap : (expRenewalMeasure lam).map (expCoord n) = nnrealExpMeasure lam := by
    rw [expRenewalMeasure_def]
    exact (@measurePreserving_eval_infinitePi ℕ (fun _ ↦ ℝ≥0) _ (fun _ ↦ nnrealExpMeasure lam)
      (fun _ ↦ isProbabilityMeasure_nnrealExpMeasure hlam) n).map_eq
  have hm : Measurable (fun ω ↦ (expCoord n ω : ℝ)) := (measurable_expCoord n).coe_nnreal_real
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (expCoord n ω : ℝ)) = NNReal.toReal ∘ expCoord n := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_expCoord n), hmap,
    nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure lam] id := by
    filter_upwards [ae_pos_expMeasure lam] with x hx
    simp [hx.le]
  rw [Measure.map_congr hae, Measure.map_id]

lemma identDistrib_expCoord {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IdentDistrib (expCoord n) (expCoord 0) (expRenewalMeasure lam) (expRenewalMeasure lam) := by
  have := isProbabilityMeasure_expRenewalMeasure hlam
  simpa only [Function.comp_def, Real.toNNReal_coe] using
    ((hasLaw_expCoord hlam n).identDistrib (hasLaw_expCoord hlam 0)).comp measurable_real_toNNReal

lemma ae_pos_expCoord {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∀ᵐ ω ∂expRenewalMeasure lam, 0 < expCoord n ω := by
  have := isProbabilityMeasure_expRenewalMeasure hlam
  filter_upwards [ae_pos_of_hasLaw_expMeasure (hasLaw_expCoord hlam n)] with ω hω
  exact_mod_cast hω

end CanonicalModel

end Papers.arxiv_2412_14066
