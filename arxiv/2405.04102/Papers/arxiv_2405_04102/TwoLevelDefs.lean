module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Yige Hong, Mor
   Harchol-Balter, "Analysis of Markovian Arrivals and Service with Applications to Intermittent
   Overload", arXiv:2405.04102 (v1), https://arxiv.org/abs/2405.04102. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04102.Defs

/-!
# Two-Level Arrival Queue, Relative Arrivals, and Drift Lemmas

This module formalizes the two-level Markov-modulated arrival queue with exponential service
from Section 3 (`main.tex:325-584`, Subsections 3.1–3.5) of `arXiv:2405.04102v1`:

1. **Two-level arrival model** (`highPhase`, `lowPhase`, `oppPhase`, `TwoLevelQueue`):
   phases $H, L$ on `Fin 2`, arrival rates $\lambda_H \ge \lambda_L \ge 0$ ($\lambda_H > 0$),
   switching rates $\alpha_H, \alpha_L > 0$, service rate $\mu$, average arrival rate $\lambda$
   (Eq. (1), `main.tex:352-355`), and load $\rho = \lambda / \mu < 1$.
2. **Canonical MAMS embedding and stationary phase laws** (`TwoLevelQueue.toMamsQueue`,
   `TwoLevelQueue.phaseDist`, `TwoLevelQueue.arrivalWeightedDist`): embedding into
   `MamsQueue (Fin 2) Unit` (`main.tex:714-720`, `754-756`) and closed forms for $Y$ and
   $Y^{\mathrm{arrival}}$ (Eqs. (2)–(3), `main.tex:363-380`).
3. **Relative arrivals** (`TwoLevelQueue.expectedArrivals`, `TwoLevelQueue.relArrival`):
   asymptotic bias $\Delta(y) = \lim_{t \to \infty} (\mathbb{E}[A_y(t)] - \lambda t)$
   (Definition 3.1, `main.tex:428-435`), zero stationary mean, Poisson equations
   (Eq. (5), `main.tex:447-451`), and closed forms for $\Delta(H)$, $\Delta(L)$, and
   $\mathbb{E}[\Delta(Y^{\mathrm{arrival}})]$ (Eq. (6), `main.tex:457-461, 599`).
4. **Generator, quadratic test function, and drift lemmas** (`TwoLevelQueue.gen`,
   `TwoLevelQueue.gen_eq`, `TwoLevelQueue.testFunc`, `TwoLevelQueue.gen_testFunc`): generic
   drift formula (Lemma 3.2, `main.tex:504-518`), test function $f_\Delta(q, y) = q(q + 2\Delta(y))$
   (Definition 3.2, `main.tex:474-478`), and exact statewise drift
   (Lemma 3.3, `main.tex:521-584`).

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_04102.highPhase`, `Papers.arxiv_2405_04102.lowPhase`,
  `Papers.arxiv_2405_04102.oppPhase`, `Papers.arxiv_2405_04102.TwoLevelQueue`
* `Papers.arxiv_2405_04102.TwoLevelQueue.toMamsQueue`,
  `Papers.arxiv_2405_04102.TwoLevelQueue.phaseDist`,
  `Papers.arxiv_2405_04102.TwoLevelQueue.arrivalWeightedDist`
* `Papers.arxiv_2405_04102.TwoLevelQueue.relArrival`,
  `Papers.arxiv_2405_04102.TwoLevelQueue.expectedRelArrivalAtArrival_eq`
* `Papers.arxiv_2405_04102.TwoLevelQueue.gen`, `Papers.arxiv_2405_04102.TwoLevelQueue.gen_eq`,
  `Papers.arxiv_2405_04102.TwoLevelQueue.testFunc`,
  `Papers.arxiv_2405_04102.TwoLevelQueue.gen_testFunc`

## Source correspondence

* `arXiv:2405.04102v1`, Section 3.1: Eq. (1) (`main.tex:352-355`),
  Eqs. (2)–(3) (`main.tex:363-380`).
* `arXiv:2405.04102v1`, Section 3.3: Definition 3.1 (`main.tex:428-435`),
  Eqs. (5)–(6) (`main.tex:447-461`).
* `arXiv:2405.04102v1`, Sections 3.4–3.5: Definition 3.2 (`main.tex:474-478`),
  Lemma 3.2 (`main.tex:504-518`), Lemma 3.3 (`main.tex:521-584`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04102

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Two-level arrival phases and model parameters -/

/-- High-intensity arrival phase $H$, represented as state `0 : Fin 2`. -/
abbrev highPhase : Fin 2 := 0
/-- Low-intensity arrival phase $L$, represented as state `1 : Fin 2`. -/
abbrev lowPhase : Fin 2 := 1
/-- Opposite arrival phase $\bar{y}$ swapping $H$ (`0`) and $L$ (`1`). -/
def oppPhase : Fin 2 → Fin 2 | 0 => 1 | 1 => 0

theorem oppPhase_def : oppPhase = fun | 0 => 1 | 1 => 0 := by rfl
@[simp, grind =] theorem oppPhase_zero : oppPhase 0 = 1 := by rfl
@[simp, grind =] theorem oppPhase_one : oppPhase 1 = 0 := by rfl
@[simp, grind =] theorem oppPhase_oppPhase : ∀ y : Fin 2, oppPhase (oppPhase y) = y
  | 0 => by rfl | 1 => by rfl
@[simp] theorem oppPhase_ne_self : ∀ y : Fin 2, oppPhase y ≠ y
  | 0 => by decide | 1 => by decide

/-- Single-server queue with two-level Markov-modulated Poisson arrivals ($\lambda_H, \lambda_L$,
switching rates $\alpha_H, \alpha_L$) and exponential service rate $\mu$ (`sec:model-two`). -/
structure TwoLevelQueue where
  /-- Arrival rate $\lambda_H$ in the high arrival phase $H$. -/
  rateH : ℝ
  /-- Arrival rate $\lambda_L$ in the low arrival phase $L$. -/
  rateL : ℝ
  /-- Switching rate $\alpha_H$ from high phase $H$ to low phase $L$. -/
  switchH : ℝ
  /-- Switching rate $\alpha_L$ from low phase $L$ to high phase $H$. -/
  switchL : ℝ
  /-- Exponential service completion rate $\mu$. -/
  serviceRate : ℝ
  /-- Nonnegativity $\lambda_L \ge 0$ of the low-phase arrival rate. -/
  rateL_nonneg : 0 ≤ rateL
  /-- Ordering $\lambda_L \le \lambda_H$ between low and high arrival rates. -/
  rateL_le_rateH : rateL ≤ rateH
  /-- Strict positivity $\lambda_H > 0$ ensuring non-degenerate arrivals. -/
  rateH_pos : 0 < rateH
  /-- Strict positivity $\alpha_H > 0$ of the $H \to L$ switching rate. -/
  switchH_pos : 0 < switchH
  /-- Strict positivity $\alpha_L > 0$ of the $L \to H$ switching rate. -/
  switchL_pos : 0 < switchL
  /-- Stability condition $(\lambda_H \alpha_L + \lambda_L \alpha_H) / (\alpha_L + \alpha_H)
  < \mu$. -/
  avgArrivalRate_lt_serviceRate :
    (rateH * switchL + rateL * switchH) / (switchL + switchH) < serviceRate

namespace TwoLevelQueue

variable (sys : TwoLevelQueue)

/-- Phase-dependent arrival rate $\lambda_y$ (`0 ↦ rateH`, `1 ↦ rateL`). -/
def phaseArrivalRate : Fin 2 → ℝ | 0 => sys.rateH | 1 => sys.rateL
theorem phaseArrivalRate_def :
    sys.phaseArrivalRate = fun | 0 => sys.rateH | 1 => sys.rateL := by rfl
@[simp, grind =] theorem phaseArrivalRate_zero : sys.phaseArrivalRate 0 = sys.rateH := by rfl
@[simp, grind =] theorem phaseArrivalRate_one : sys.phaseArrivalRate 1 = sys.rateL := by rfl
theorem phaseArrivalRate_nonneg : ∀ y : Fin 2, 0 ≤ sys.phaseArrivalRate y
  | 0 => by rw [phaseArrivalRate_zero]; exact sys.rateH_pos.le
  | 1 => by rw [phaseArrivalRate_one]; exact sys.rateL_nonneg

/-- Phase-dependent switching rate $\alpha_y$ (`0 ↦ switchH`, `1 ↦ switchL`). -/
def phaseSwitchRate : Fin 2 → ℝ | 0 => sys.switchH | 1 => sys.switchL
theorem phaseSwitchRate_def :
    sys.phaseSwitchRate = fun | 0 => sys.switchH | 1 => sys.switchL := by rfl
@[simp, grind =] theorem phaseSwitchRate_zero : sys.phaseSwitchRate 0 = sys.switchH := by rfl
@[simp, grind =] theorem phaseSwitchRate_one : sys.phaseSwitchRate 1 = sys.switchL := by rfl
theorem phaseSwitchRate_pos : ∀ y : Fin 2, 0 < sys.phaseSwitchRate y
  | 0 => by rw [phaseSwitchRate_zero]; exact sys.switchH_pos
  | 1 => by rw [phaseSwitchRate_one]; exact sys.switchL_pos
theorem phaseSwitchRate_nonneg (y : Fin 2) : 0 ≤ sys.phaseSwitchRate y :=
  (sys.phaseSwitchRate_pos y).le
theorem switchH_add_switchL_pos : 0 < sys.switchH + sys.switchL :=
  add_pos sys.switchH_pos sys.switchL_pos
theorem switchL_add_switchH_pos : 0 < sys.switchL + sys.switchH :=
  add_pos sys.switchL_pos sys.switchH_pos

/-- Long-run average arrival rate
$\lambda = (\lambda_H \alpha_L + \lambda_L \alpha_H) / (\alpha_L + \alpha_H)$. -/
noncomputable def avgArrivalRate : ℝ :=
  (sys.rateH * sys.switchL + sys.rateL * sys.switchH) / (sys.switchL + sys.switchH)
theorem avgArrivalRate_def :
    sys.avgArrivalRate =
      (sys.rateH * sys.switchL + sys.rateL * sys.switchH) / (sys.switchL + sys.switchH) := by rfl

/-- System load $\rho = \lambda / \mu$. -/
noncomputable def load : ℝ := sys.avgArrivalRate / sys.serviceRate
theorem load_def : sys.load = sys.avgArrivalRate / sys.serviceRate := by rfl

/-- Holding-time ratio identity (`eq:lambda-two`, `main.tex:353-355`). -/
theorem avgArrivalRate_eq_holding_ratio :
    (sys.rateH / sys.switchH + sys.rateL / sys.switchL) /
      (1 / sys.switchH + 1 / sys.switchL) = sys.avgArrivalRate := by
  have hH : sys.switchH ≠ 0 := sys.switchH_pos.ne'
  have hL : sys.switchL ≠ 0 := sys.switchL_pos.ne'
  have hsum : sys.switchL + sys.switchH ≠ 0 := sys.switchL_add_switchH_pos.ne'
  have hinv : 1 / sys.switchH + 1 / sys.switchL ≠ 0 :=
    (add_pos (one_div_pos.mpr sys.switchH_pos) (one_div_pos.mpr sys.switchL_pos)).ne'
  rw [avgArrivalRate_def]; field_simp [hH, hL, hsum, hinv]

theorem avgArrivalRate_pos : 0 < sys.avgArrivalRate := by
  rw [avgArrivalRate_def]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos sys.rateH_pos sys.switchL_pos)
    (mul_nonneg sys.rateL_nonneg sys.switchH_pos.le)) sys.switchL_add_switchH_pos

theorem serviceRate_pos : 0 < sys.serviceRate := by
  have hlt : sys.avgArrivalRate < sys.serviceRate := by
    rw [avgArrivalRate_def]; exact sys.avgArrivalRate_lt_serviceRate
  exact sys.avgArrivalRate_pos.trans hlt

theorem serviceRate_sub_avgArrivalRate_pos : 0 < sys.serviceRate - sys.avgArrivalRate := by
  rw [avgArrivalRate_def]; exact sub_pos.mpr sys.avgArrivalRate_lt_serviceRate
theorem load_pos : 0 < sys.load := by
  rw [load_def]; exact div_pos sys.avgArrivalRate_pos sys.serviceRate_pos
theorem load_lt_one : sys.load < 1 := by
  rw [load_def, div_lt_one sys.serviceRate_pos, avgArrivalRate_def]
  exact sys.avgArrivalRate_lt_serviceRate
theorem one_sub_load_pos : 0 < 1 - sys.load := sub_pos.mpr sys.load_lt_one

/-! ### 2. Canonical MAMS embedding and stationary phase distributions -/

/-- Event-tagged transition rate table $r_{i,j,a}$ of the two-level arrival process. -/
def arrRateTable : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, 1 => sys.rateH | 1, 1, 1 => sys.rateL
  | 0, 1, 0 => sys.switchH | 1, 0, 0 => sys.switchL | _, _, _ => 0

private lemma arrRateTable_nonneg : ∀ i j a : Fin 2, 0 ≤ sys.arrRateTable i j a
  | 0, 0, 0 | 0, 1, 1 | 1, 0, 1 | 1, 1, 0 => by simp [arrRateTable]
  | 0, 0, 1 => by simp [arrRateTable, sys.rateH_pos.le]
  | 0, 1, 0 => by simp [arrRateTable, sys.switchH_pos.le]
  | 1, 0, 0 => by simp [arrRateTable, sys.switchL_pos.le]
  | 1, 1, 1 => by simp [arrRateTable, sys.rateL_nonneg]

private lemma phaseRateMatrix_arrRateTable :
    phaseRateMatrix sys.arrRateTable = Matrix.twoStateGenerator sys.switchH sys.switchL := by
  have hz0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hz1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  ext i j
  match i, j with
  | 0, 0 =>
    rw [phaseRateMatrix_diag, hz0, Finset.sum_singleton, Matrix.twoStateGenerator_apply]
    simp [arrRateTable]
  | 0, 1 =>
    rw [phaseRateMatrix_offDiag _ (by decide), Matrix.twoStateGenerator_apply]
    simp [arrRateTable]
  | 1, 0 =>
    rw [phaseRateMatrix_offDiag _ (by decide), Matrix.twoStateGenerator_apply]
    simp [arrRateTable]
  | 1, 1 =>
    rw [phaseRateMatrix_diag, hz1, Finset.sum_singleton, Matrix.twoStateGenerator_apply]
    simp [arrRateTable]

/-- Arrival `MarkovEventChain (Fin 2)` of the two-level queue. -/
def arrChain : MarkovEventChain (Fin 2) where
  rate := sys.arrRateTable
  rate_nonneg := sys.arrRateTable_nonneg
  diag_zero := fun | 0 => by rfl | 1 => by rfl
  irreducible := by
    rw [sys.phaseRateMatrix_arrRateTable]
    exact Matrix.isIrreducibleGenerator_twoStateGenerator sys.switchH_pos sys.switchL_pos

theorem arrChain_stateGen :
    sys.arrChain.stateGen = Matrix.twoStateGenerator sys.switchH sys.switchL := by
  rw [MarkovEventChain.stateGen_def]; exact sys.phaseRateMatrix_arrRateTable

@[simp, grind =] theorem arrChain_instRate (y : Fin 2) :
    sys.arrChain.instRate y = sys.phaseArrivalRate y := by
  rw [MarkovEventChain.instRate_def, Fin.sum_univ_two]
  match y with | 0 => simp [arrChain, arrRateTable] | 1 => simp [arrChain, arrRateTable]

private lemma ctmcStationary_congr {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Q₁ Q₂ : Matrix S S ℝ} (h₁ : Q₁.IsIrreducibleGenerator) (h₂ : Q₂.IsIrreducibleGenerator)
    (hQ : Q₁ = Q₂) : h₁.ctmcStationary = h₂.ctmcStationary := by subst hQ; rfl

private lemma ctmcDeviationMatrix_congr {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Q₁ Q₂ : Matrix S S ℝ} (h₁ : Q₁.IsIrreducibleGenerator) (h₂ : Q₂.IsIrreducibleGenerator)
    (hQ : Q₁ = Q₂) : h₁.ctmcDeviationMatrix = h₂.ctmcDeviationMatrix := by subst hQ; rfl

private lemma arrChain_stationary_eq_twoState :
    sys.arrChain.stationary =
      (Matrix.isIrreducibleGenerator_twoStateGenerator
        sys.switchH_pos sys.switchL_pos).ctmcStationary := by
  rw [MarkovEventChain.stationary_def]
  exact ctmcStationary_congr sys.arrChain.irreducible
    (Matrix.isIrreducibleGenerator_twoStateGenerator sys.switchH_pos sys.switchL_pos)
    sys.phaseRateMatrix_arrRateTable

private lemma arrChain_deviationMatrix_eq_twoState :
    sys.arrChain.irreducible.ctmcDeviationMatrix =
      (Matrix.isIrreducibleGenerator_twoStateGenerator sys.switchH_pos
        sys.switchL_pos).ctmcDeviationMatrix := by
  exact ctmcDeviationMatrix_congr sys.arrChain.irreducible
    (Matrix.isIrreducibleGenerator_twoStateGenerator sys.switchH_pos sys.switchL_pos)
    sys.phaseRateMatrix_arrRateTable

@[simp, grind =] theorem arrChain_stationary_zero :
    sys.arrChain.stationary 0 = sys.switchL / (sys.switchH + sys.switchL) := by
  rw [sys.arrChain_stationary_eq_twoState,
    Matrix.ctmcStationary_twoStateGenerator_zero sys.switchH_pos sys.switchL_pos]

@[simp, grind =] theorem arrChain_stationary_one :
    sys.arrChain.stationary 1 = sys.switchH / (sys.switchH + sys.switchL) := by
  rw [sys.arrChain_stationary_eq_twoState,
    Matrix.ctmcStationary_twoStateGenerator_one sys.switchH_pos sys.switchL_pos]

@[simp, grind =] theorem arrChain_avgRate : sys.arrChain.avgRate = sys.avgArrivalRate := by
  rw [MarkovEventChain.avgRate_eq_sum, Fin.sum_univ_two, arrChain_stationary_zero,
    arrChain_stationary_one, arrChain_instRate, arrChain_instRate, phaseArrivalRate_zero,
    phaseArrivalRate_one, avgArrivalRate_def]; ring

/-- Event-tagged transition rate table $s_{(),(),c}$ of exponential service (`main.tex:754-756`). -/
def compRateTable : Unit → Unit → Fin 2 → ℝ | (), (), 0 => 0 | (), (), 1 => sys.serviceRate

/-- Completion `MarkovEventChain Unit` for exponential service at rate $\mu$. -/
def compChain : MarkovEventChain Unit where
  rate := sys.compRateTable
  rate_nonneg := fun | (), (), 0 => le_rfl | (), (), 1 => sys.serviceRate_pos.le
  diag_zero := fun | () => by rfl
  irreducible := by
    have h0 : phaseRateMatrix sys.compRateTable = 0 := by
      ext ⟨⟩ ⟨⟩
      have hempty : (Finset.univ.erase () : Finset Unit) = ∅ := by decide
      rw [phaseRateMatrix_diag, hempty, Finset.sum_empty, neg_zero, Matrix.zero_apply]
    rw [h0]; exact Matrix.isIrreducibleGenerator_zero_of_subsingleton

@[simp, grind =] theorem compChain_stationary (u : Unit) : sys.compChain.stationary u = 1 := by
  rcases u with ⟨⟩; have h := sys.compChain.sum_stationary; rwa [Fintype.sum_unique] at h
@[simp, grind =] theorem compChain_instRate (u : Unit) :
    sys.compChain.instRate u = sys.serviceRate := by
  rcases u with ⟨⟩; rw [MarkovEventChain.instRate_def, Fintype.sum_unique]; rfl
@[simp, grind =] theorem compChain_avgRate : sys.compChain.avgRate = sys.serviceRate := by
  rw [MarkovEventChain.avgRate_eq_sum, Fintype.sum_unique, compChain_stationary,
    compChain_instRate, one_mul]
@[simp, grind =] theorem compChain_relEvents (u : Unit) : sys.compChain.relEvents u = 0 := by
  rcases u with ⟨⟩; have h := sys.compChain.expected_relEvents_eq_zero
  rwa [Fintype.sum_unique, compChain_stationary, one_mul] at h

/-- Canonical embedding of `TwoLevelQueue` as a general `MamsQueue (Fin 2) Unit`. -/
def toMamsQueue : MamsQueue (Fin 2) Unit where
  arr := sys.arrChain
  comp := sys.compChain
  arrRate_pos := by rw [sys.arrChain_avgRate]; exact sys.avgArrivalRate_pos
  arrRate_lt_compRate := by
    rw [sys.arrChain_avgRate, sys.compChain_avgRate, avgArrivalRate_def]
    exact sys.avgArrivalRate_lt_serviceRate

@[simp, grind =] theorem toMamsQueue_arr : sys.toMamsQueue.arr = sys.arrChain := by rfl
@[simp, grind =] theorem toMamsQueue_comp : sys.toMamsQueue.comp = sys.compChain := by rfl
theorem toMamsQueue_arrRate : sys.toMamsQueue.arrRate = sys.avgArrivalRate := by
  rw [MamsQueue.arrRate_def, toMamsQueue_arr, arrChain_avgRate]
theorem toMamsQueue_compRate : sys.toMamsQueue.compRate = sys.serviceRate := by
  rw [MamsQueue.compRate_def, toMamsQueue_comp, compChain_avgRate]
theorem toMamsQueue_load : sys.toMamsQueue.load = sys.load := by
  rw [MamsQueue.load_def, toMamsQueue_arr, toMamsQueue_comp, arrChain_avgRate, compChain_avgRate,
    load_def]

/-- Time-stationary arrival phase distribution $P(Y = y)$ on `Fin 2`. -/
noncomputable def phaseDist (y : Fin 2) : ℝ := sys.arrChain.stationary y
theorem phaseDist_def (y : Fin 2) : sys.phaseDist y = sys.arrChain.stationary y := by rfl
theorem isProbDist_phaseDist : IsProbDist sys.phaseDist := by
  change IsProbDist sys.arrChain.stationary; exact sys.arrChain.isProbDist_stationary

/-- Arrival-rate-weighted phase distribution $P(Y^{\mathrm{arrival}} = y)$ on `Fin 2`. -/
noncomputable def arrivalWeightedDist (y : Fin 2) : ℝ := sys.arrChain.eventWeightedDist y
theorem arrivalWeightedDist_def (y : Fin 2) :
    sys.arrivalWeightedDist y = sys.arrChain.eventWeightedDist y := by rfl
theorem isProbDist_arrivalWeightedDist : IsProbDist sys.arrivalWeightedDist := by
  change IsProbDist sys.arrChain.eventWeightedDist
  exact sys.arrChain.isProbDist_eventWeightedDist
    (by rw [sys.arrChain_avgRate]; exact sys.avgArrivalRate_pos)

/-- Relation $P(Y^{\mathrm{arrival}} = y) = P(Y = y) (\lambda_y / \lambda)$ (`eq:y-arrival-def`). -/
theorem arrivalWeightedDist_eq (y : Fin 2) :
    sys.arrivalWeightedDist y =
      sys.phaseDist y * (sys.phaseArrivalRate y / sys.avgArrivalRate) := by
  rw [arrivalWeightedDist_def, MarkovEventChain.eventWeightedDist_apply, Fin.sum_univ_two,
    arrChain_avgRate, phaseDist_def]
  match y with
  | 0 => simp only [arrChain, arrRateTable, phaseArrivalRate_zero]; ring
  | 1 => simp only [arrChain, arrRateTable, phaseArrivalRate_one]; ring

/-- Stationary high-phase probability $P(Y = H)$ (`eq:y-arrival-two`). -/
theorem phaseDist_high : sys.phaseDist highPhase = sys.switchL / (sys.switchH + sys.switchL) := by
  rw [phaseDist_def]; exact sys.arrChain_stationary_zero

/-- Holding-time form of $P(Y = H)$ (`eq:y-arrival-two`, `main.tex:374`). -/
theorem phaseDist_high_holding :
    sys.phaseDist highPhase = (1 / sys.switchH) / (1 / sys.switchH + 1 / sys.switchL) := by
  have hH : sys.switchH ≠ 0 := sys.switchH_pos.ne'
  have hL : sys.switchL ≠ 0 := sys.switchL_pos.ne'
  have hsum : sys.switchH + sys.switchL ≠ 0 := sys.switchH_add_switchL_pos.ne'
  have hsum' : sys.switchL + sys.switchH ≠ 0 := sys.switchL_add_switchH_pos.ne'
  rw [phaseDist_high]; field_simp [hH, hL, hsum, hsum']; ring

/-- Stationary low-phase probability $P(Y = L)$ (`eq:y-arrival-two`). -/
theorem phaseDist_low : sys.phaseDist lowPhase = sys.switchH / (sys.switchH + sys.switchL) := by
  rw [phaseDist_def]; exact sys.arrChain_stationary_one

/-- Holding-time form of $P(Y = L)$ (`eq:y-arrival-two`, `main.tex:375`). -/
theorem phaseDist_low_holding :
    sys.phaseDist lowPhase = (1 / sys.switchL) / (1 / sys.switchH + 1 / sys.switchL) := by
  have hH : sys.switchH ≠ 0 := sys.switchH_pos.ne'
  have hL : sys.switchL ≠ 0 := sys.switchL_pos.ne'
  have hsum : sys.switchH + sys.switchL ≠ 0 := sys.switchH_add_switchL_pos.ne'
  have hsum' : sys.switchL + sys.switchH ≠ 0 := sys.switchL_add_switchH_pos.ne'
  rw [phaseDist_low]; field_simp [hH, hL, hsum, hsum']; ring

private lemma switch_rate_denom_pos : 0 < sys.switchH * sys.rateL + sys.switchL * sys.rateH :=
  add_pos_of_nonneg_of_pos (mul_nonneg sys.switchH_pos.le sys.rateL_nonneg)
    (mul_pos sys.switchL_pos sys.rateH_pos)
private lemma avgArrivalRate_eq_alt :
    sys.avgArrivalRate =
      (sys.switchH * sys.rateL + sys.switchL * sys.rateH) / (sys.switchH + sys.switchL) := by
  rw [sys.avgArrivalRate_def]; ring

/-- Arrival-weighted high-phase probability (`eq:y-arrival-two`, `main.tex:377-380`). -/
theorem arrivalWeightedDist_high :
    sys.arrivalWeightedDist highPhase =
      sys.switchL * sys.rateH / (sys.switchH * sys.rateL + sys.switchL * sys.rateH) := by
  rw [arrivalWeightedDist_eq, phaseDist_high, phaseArrivalRate_zero, sys.avgArrivalRate_eq_alt]
  field_simp [sys.switchH_add_switchL_pos.ne', sys.switch_rate_denom_pos.ne']

/-- Arrival-weighted low-phase probability (`eq:y-arrival-two`, `main.tex:377-380`). -/
theorem arrivalWeightedDist_low :
    sys.arrivalWeightedDist lowPhase =
      sys.switchH * sys.rateL / (sys.switchH * sys.rateL + sys.switchL * sys.rateH) := by
  rw [arrivalWeightedDist_eq, phaseDist_low, phaseArrivalRate_one, sys.avgArrivalRate_eq_alt]
  field_simp [sys.switchH_add_switchL_pos.ne', sys.switch_rate_denom_pos.ne']

/-! ### 3. Relative arrivals in the two-level queue -/

/-- Expected cumulative arrivals $\mathbb{E}[A_y(t)]$ in $[0, t]$ starting in phase $y$. -/
noncomputable def expectedArrivals (y : Fin 2) (t : ℝ) : ℝ := sys.arrChain.expectedEvents y t
theorem expectedArrivals_def (y : Fin 2) (t : ℝ) :
    sys.expectedArrivals y t = sys.arrChain.expectedEvents y t := by rfl

/-- Relative arrivals $\Delta(y) := \lim_{t \to \infty} (\mathbb{E}[A_y(t)] - \lambda t)$
(`def:rel-arr-comp-two`, `main.tex:428-435`). -/
noncomputable def relArrival (y : Fin 2) : ℝ :=
  limUnder atTop (fun t : ℝ ↦ sys.expectedArrivals y t - sys.avgArrivalRate * t)
theorem relArrival_def (y : Fin 2) :
    sys.relArrival y =
      limUnder atTop (fun t : ℝ ↦ sys.expectedArrivals y t - sys.avgArrivalRate * t) := by rfl

@[simp, grind =] theorem relArrival_eq_arrChain_relEvents (y : Fin 2) :
    sys.relArrival y = sys.arrChain.relEvents y := by
  rw [relArrival_def, MarkovEventChain.relEvents_def]
  simp_rw [expectedArrivals_def, sys.arrChain_avgRate]
theorem toMamsQueue_relArrival (y : Fin 2) :
    sys.toMamsQueue.relArrival y = sys.relArrival y := by
  rw [MamsQueue.relArrival_apply, toMamsQueue_arr, sys.relArrival_eq_arrChain_relEvents]
theorem toMamsQueue_relCompletion (u : Unit) : sys.toMamsQueue.relCompletion u = 0 := by
  rw [MamsQueue.relCompletion_apply, toMamsQueue_comp, sys.compChain_relEvents]

/-- Convergence of $\mathbb{E}[A_y(t)] - \lambda t$ to $\Delta(y)$ (`def:rel-arr-comp-two`). -/
theorem tendsto_expectedArrivals_sub (y : Fin 2) :
    Tendsto (fun t : ℝ ↦ sys.expectedArrivals y t - sys.avgArrivalRate * t)
      atTop (𝓝 (sys.relArrival y)) := by
  rw [sys.relArrival_eq_arrChain_relEvents, sys.arrChain.relEvents_eq_deviationMatrix_mulVec]
  simp_rw [expectedArrivals_def, ← sys.arrChain_avgRate]
  exact sys.arrChain.tendsto_expectedEvents_sub y

/-- Stationary zero-mean property $\mathbb{E}[\Delta(Y)] = 0$ (`main.tex:455`). -/
theorem expected_relArrival_eq_zero : ∑ y : Fin 2, sys.phaseDist y * sys.relArrival y = 0 := by
  simp_rw [phaseDist_def, sys.relArrival_eq_arrChain_relEvents]
  exact sys.arrChain.expected_relEvents_eq_zero

/-- Two-level Poisson relation (`eq:poisson-two`, `main.tex:448-451`). -/
theorem relArrival_eq_poisson (y : Fin 2) :
    sys.relArrival y =
      (sys.phaseArrivalRate y - sys.avgArrivalRate) / sys.phaseSwitchRate y +
        sys.relArrival (oppPhase y) := by
  have hgen := sys.arrChain.stateGen_mulVec_relEvents y
  rw [sys.arrChain_stateGen, sys.arrChain_avgRate, sys.arrChain_instRate, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, ← sys.relArrival_eq_arrChain_relEvents 0,
    ← sys.relArrival_eq_arrChain_relEvents 1] at hgen
  match y with
  | 0 =>
    have hgen0 : -sys.switchH * sys.relArrival 0 + sys.switchH * sys.relArrival 1 =
        sys.avgArrivalRate - sys.rateH := by
      simpa [Matrix.twoStateGenerator_apply, sys.relArrival_eq_arrChain_relEvents] using hgen
    simp only [phaseArrivalRate_zero, phaseSwitchRate_zero, oppPhase_zero]
    field_simp [sys.switchH_pos.ne']; linarith
  | 1 =>
    have hgen1 : sys.switchL * sys.relArrival 0 + -sys.switchL * sys.relArrival 1 =
        sys.avgArrivalRate - sys.rateL := by
      simpa [Matrix.twoStateGenerator_apply, sys.relArrival_eq_arrChain_relEvents] using hgen
    simp only [phaseArrivalRate_one, phaseSwitchRate_one, oppPhase_one]
    field_simp [sys.switchL_pos.ne']; linarith

/-- High-phase specialization of `eq:poisson-two` (`main.tex:449`). -/
theorem relArrival_eq_poisson_high :
    sys.relArrival highPhase =
      (sys.rateH - sys.avgArrivalRate) / sys.switchH + sys.relArrival lowPhase :=
  sys.relArrival_eq_poisson 0

/-- Low-phase specialization of `eq:poisson-two` (`main.tex:450`). -/
theorem relArrival_eq_poisson_low :
    sys.relArrival lowPhase =
      (sys.rateL - sys.avgArrivalRate) / sys.switchL + sys.relArrival highPhase :=
  sys.relArrival_eq_poisson 1

/-- Linearized Poisson relation $\lambda_y + \alpha_y (\Delta(\bar{y}) - \Delta(y)) = \lambda$. -/
theorem avgArrivalRate_eq_add_switch_mul_sub (y : Fin 2) :
    sys.phaseArrivalRate y +
      sys.phaseSwitchRate y * (sys.relArrival (oppPhase y) - sys.relArrival y) =
      sys.avgArrivalRate := by
  have hpoiss := sys.relArrival_eq_poisson y
  field_simp [(sys.phaseSwitchRate_pos y).ne'] at hpoiss; linarith

/-- Closed-form high-phase relative arrivals (`eq:delta-calc-two`, `main.tex:459`). -/
theorem relArrival_high :
    sys.relArrival highPhase =
      sys.switchH * ((sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) ^ 2) := by
  rw [sys.relArrival_eq_arrChain_relEvents,
    congr_fun sys.arrChain.relEvents_eq_deviationMatrix_mulVec 0,
    sys.arrChain_deviationMatrix_eq_twoState,
    Matrix.ctmcDeviationMatrix_twoStateGenerator_mulVec_zero sys.switchH_pos sys.switchL_pos,
    arrChain_instRate, arrChain_instRate, phaseArrivalRate_zero, phaseArrivalRate_one,
    mul_div_assoc]

/-- Closed-form low-phase relative arrivals (`eq:delta-calc-two`, `main.tex:460`). -/
theorem relArrival_low :
    sys.relArrival lowPhase =
      sys.switchL * ((sys.rateL - sys.rateH) / (sys.switchH + sys.switchL) ^ 2) := by
  rw [sys.relArrival_eq_arrChain_relEvents,
    congr_fun sys.arrChain.relEvents_eq_deviationMatrix_mulVec 1,
    sys.arrChain_deviationMatrix_eq_twoState,
    Matrix.ctmcDeviationMatrix_twoStateGenerator_mulVec_one sys.switchH_pos sys.switchL_pos,
    arrChain_instRate, arrChain_instRate, phaseArrivalRate_zero, phaseArrivalRate_one,
    mul_div_assoc]

/-- Phase-gap identity $\Delta(H) - \Delta(L) = (\lambda_H - \lambda_L) / (\alpha_H + \alpha_L)$. -/
theorem relArrival_high_sub_low :
    sys.relArrival highPhase - sys.relArrival lowPhase =
      (sys.rateH - sys.rateL) / (sys.switchH + sys.switchL) := by
  rw [sys.relArrival_high, sys.relArrival_low]
  field_simp [sys.switchH_add_switchL_pos.ne']; ring

/-- Closed-form $\mathbb{E}[\Delta(Y^{\mathrm{arrival}})]$ (`main.tex:599`). -/
theorem expectedRelArrivalAtArrival_eq :
    sys.arrChain.expectedRelEventsAtEvent =
      (sys.rateH - sys.rateL) ^ 2 * sys.switchL * sys.switchH /
        (sys.avgArrivalRate * (sys.switchH + sys.switchL) ^ 3) := by
  rw [MarkovEventChain.expectedRelEventsAtEvent_def, Fin.sum_univ_two,
    ← sys.arrivalWeightedDist_def 0, ← sys.arrivalWeightedDist_def 1,
    ← sys.relArrival_eq_arrChain_relEvents 0, ← sys.relArrival_eq_arrChain_relEvents 1,
    sys.arrivalWeightedDist_eq 0, sys.arrivalWeightedDist_eq 1,
    sys.phaseDist_high, sys.phaseDist_low, phaseArrivalRate_zero, phaseArrivalRate_one,
    sys.relArrival_high, sys.relArrival_low]
  field_simp [sys.switchH_add_switchL_pos.ne', sys.avgArrivalRate_pos.ne']; ring

/-! ### 4. Two-level generator, quadratic test function, and drift lemmas -/

/-- Off-diagonal pure-jump rate kernel of the two-level queue on
$\mathbb{N} \times \mathrm{Fin}\,2$. -/
def jumpKernel (s s' : ℕ × Fin 2) : ℝ :=
  sys.toMamsQueue.jumpKernel (s.1, s.2, ()) (s'.1, s'.2, ())
theorem jumpKernel_def (s s' : ℕ × Fin 2) :
    sys.jumpKernel s s' = sys.toMamsQueue.jumpKernel (s.1, s.2, ()) (s'.1, s'.2, ()) := by rfl

/-- Instantaneous generator $G \circ f(q, y)$ of the two-level queue (`main.tex:398-403`). -/
noncomputable def gen (f : ℕ × Fin 2 → ℝ) (s : ℕ × Fin 2) : ℝ :=
  countableJumpGen sys.jumpKernel f s
theorem gen_def (f : ℕ × Fin 2 → ℝ) (s : ℕ × Fin 2) :
    sys.gen f s = countableJumpGen sys.jumpKernel f s := by rfl

/-- Exact agreement between `TwoLevelQueue.gen` and `MamsQueue.gen` under `toMamsQueue`. -/
theorem gen_eq_toMamsQueue_gen (f : ℕ × Fin 2 → ℝ) (q : ℕ) (y : Fin 2) :
    sys.gen f (q, y) = sys.toMamsQueue.gen (fun s ↦ f (s.1, s.2.1)) (q, y, ()) := by
  let e : (ℕ × Fin 2) ≃ (ℕ × Fin 2 × Unit) :=
    ⟨fun s' ↦ (s'.1, s'.2, ()), fun t ↦ (t.1, t.2.1), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, ⟨⟩⟩ ↦ rfl⟩
  rw [gen_def, MamsQueue.gen_def, countableJumpGen_apply, countableJumpGen_apply]
  exact e.tsum_eq fun t ↦ sys.toMamsQueue.jumpKernel (q, y, ()) t * (f (t.1, t.2.1) - f (q, y))

/-- Generic two-level generator formula (`lem:G-f-two-level`, `main.tex:504-518`). -/
theorem gen_eq (f : ℕ × Fin 2 → ℝ) (q : ℕ) (y : Fin 2) :
    sys.gen f (q, y) =
      sys.phaseArrivalRate y * (f (q + 1, y) - f (q, y)) +
        sys.phaseSwitchRate y * (f (q, oppPhase y) - f (q, y)) +
        sys.serviceRate * (f (postCompQueue q 1, y) - f (q, y)) := by
  rw [sys.gen_eq_toMamsQueue_gen f q y, sys.toMamsQueue.gen_eq]
  simp only [toMamsQueue_arr, toMamsQueue_comp, Fintype.sum_unique, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, add_zero, postCompQueue_zero_right]
  match y with
  | 0 =>
    simp only [arrChain, arrRateTable, compChain, compRateTable, phaseArrivalRate_zero,
      phaseSwitchRate_zero, oppPhase_zero]; ring
  | 1 =>
    simp only [arrChain, arrRateTable, compChain, compRateTable, phaseArrivalRate_one,
      phaseSwitchRate_one, oppPhase_one]; ring

/-- Drift $G \circ \Delta(y) = \lambda - \lambda_y$ of relative arrivals (`main.tex:463`). -/
theorem gen_relArrival (q : ℕ) (y : Fin 2) :
    sys.gen (fun s ↦ sys.relArrival s.2) (q, y) =
      sys.avgArrivalRate - sys.phaseArrivalRate y := by
  rw [sys.gen_eq]; linarith [sys.avgArrivalRate_eq_add_switch_mul_sub y]

/-- Smoothed quadratic test function $f_\Delta(q, y) := (q + \Delta(y))^2 - \Delta(y)^2$
(`def:f-delta-two`, `main.tex:474-478`). -/
noncomputable def testFunc (s : ℕ × Fin 2) : ℝ :=
  ((s.1 : ℝ) + sys.relArrival s.2) ^ 2 - sys.relArrival s.2 ^ 2
theorem testFunc_def (s : ℕ × Fin 2) :
    sys.testFunc s = ((s.1 : ℝ) + sys.relArrival s.2) ^ 2 - sys.relArrival s.2 ^ 2 := by rfl

/-- Factored form $f_\Delta(q, y) = q (q + 2\Delta(y))$ (`def:f-delta-two`, `main.tex:476`). -/
theorem testFunc_eq (q : ℕ) (y : Fin 2) :
    sys.testFunc (q, y) = (q : ℝ) * ((q : ℝ) + 2 * sys.relArrival y) := by
  rw [testFunc_def]; ring

/-- Agreement between `TwoLevelQueue.testFunc` and `MamsQueue.testFunc` under `toMamsQueue`. -/
theorem testFunc_eq_toMamsQueue_testFunc (q : ℕ) (y : Fin 2) :
    sys.testFunc (q, y) = sys.toMamsQueue.testFunc (q, y, ()) := by
  rw [sys.testFunc_eq, MamsQueue.testFunc_apply, sys.toMamsQueue_relArrival,
    sys.toMamsQueue_relCompletion]; ring

private lemma unusedService_one_eq_ite : ∀ q : ℕ, unusedService 1 q = if q = 0 then 1 else 0
  | 0 => by simp | _ + 1 => by simp
private lemma mul_unusedService_one (q : ℕ) : (q : ℝ) * (unusedService 1 q : ℝ) = 0 := by
  rw [unusedService_one_eq_ite]; split_ifs with hq <;> simp [hq]
private lemma one_sub_unusedService_one_sq (q : ℕ) :
    (1 - (unusedService 1 q : ℝ)) ^ 2 = 1 - (unusedService 1 q : ℝ) := by
  rw [unusedService_one_eq_ite]; split_ifs <;> norm_num

/-- Statewise drift of $f_\Delta(q, y)$ (`lem:G-f-Delta-two-level`, `main.tex:521-584`). -/
theorem gen_testFunc (q : ℕ) (y : Fin 2) :
    sys.gen sys.testFunc (q, y) =
      2 * (sys.avgArrivalRate - sys.serviceRate) * (q : ℝ) +
        2 * (sys.phaseArrivalRate y - sys.serviceRate * (1 - (unusedService 1 q : ℝ))) *
          sys.relArrival y +
        sys.phaseArrivalRate y +
        sys.serviceRate * (1 - (unusedService 1 q : ℝ)) := by
  rw [sys.gen_eq]
  have harr : sys.phaseArrivalRate y * (sys.testFunc (q + 1, y) - sys.testFunc (q, y)) =
      2 * sys.phaseArrivalRate y * (q : ℝ) +
        sys.phaseArrivalRate y * (2 * sys.relArrival y + 1) := by
    rw [sys.testFunc_eq (q + 1) y, sys.testFunc_eq q y, Nat.cast_add, Nat.cast_one]; ring
  have hsw : sys.phaseSwitchRate y * (sys.testFunc (q, oppPhase y) - sys.testFunc (q, y)) =
      2 * sys.phaseSwitchRate y * (q : ℝ) * (sys.relArrival (oppPhase y) - sys.relArrival y) := by
    rw [sys.testFunc_eq q (oppPhase y), sys.testFunc_eq q y]; ring
  have hcomp : sys.serviceRate * (sys.testFunc (postCompQueue q 1, y) - sys.testFunc (q, y)) =
      -2 * sys.serviceRate * (q : ℝ) +
        sys.serviceRate * (1 - (unusedService 1 q : ℝ)) * (-2 * sys.relArrival y + 1) := by
    rw [sys.testFunc_eq (postCompQueue q 1) y, sys.testFunc_eq q y, postCompQueue_cast_eq q 1,
      Nat.cast_one]
    linear_combination sys.serviceRate * (2 * mul_unusedService_one q +
      one_sub_unusedService_one_sq q)
  have hlin := congr_arg (fun x ↦ 2 * x * (q : ℝ)) (sys.avgArrivalRate_eq_add_switch_mul_sub y)
  rw [harr, hsw, hcomp]; linear_combination hlin

end TwoLevelQueue

end Papers.arxiv_2405_04102
