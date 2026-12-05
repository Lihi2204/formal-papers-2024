module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Petrocchi, Matthias K. Scharrer,
   Franz Pichler, and Stefan Volkwein, "Optimal Experimental Design for Large-Scale Inverse
   Problems via Multi-PDE-constrained Optimization", arXiv:2404.15797,
   https://arxiv.org/abs/2404.15797. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and properties translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Single Particle Model for Lithium-Ion Cells (`arXiv:2404.15797`)

Formalization of the electrochemical Single Particle Model (SPM) from Section 2.1
(`main.tex`, `arXiv:2404.15797`) of Andrea Petrocchi,
Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein, *Optimal Experimental Design for
Large-Scale Inverse Problems via Multi-PDE-constrained Optimization*.

## Main declarations

* `Papers.«arxiv-2404.15797».Electrode`: two-element electrode index (`anode` and `cathode`) with
  `Fintype`,
  `DecidableEq`, and `Equiv` to `Fin 2`.
* `Papers.«arxiv-2404.15797».SPMParams`, `Papers.«arxiv-2404.15797».benchmarkSPMParams`: physical
  parameters of the SPM
  (final time, particle radii, scaled diffusion constants, densities, maximum concentrations,
  active masses, reaction rates, OCP offsets, Redlich–Kister orders and coefficients, Faraday
  constant, gas constant, temperature, and inner resistance) and a concrete non-degenerate
  benchmark parameter set with $n_A = n_C = 2$.
* `Papers.«arxiv-2404.15797».redlichKisterOCPLiteral`, `Papers.«arxiv-2404.15797».redlichKisterOCP`,
  `Papers.«arxiv-2404.15797».redlichKisterOCP_eq_literal_of_rkOrder_le_one`,
  `Papers.«arxiv-2404.15797».not_intervalIntegrable_redlichKisterOCPLiteral`,
  `Papers.«arxiv-2404.15797».intervalIntegrable_redlichKisterOCP`: literal and Karthikeyan-repaired
  Redlich–Kister open-circuit potentials, their agreement for $n_i \le 1$, a counterexample
  showing non-integrability of the literal formula at $\xi = 1/2$ when $n_A = 2$, and interval
  integrability of the repaired potential on $(0, \xi)$ for $\xi \in (0, 1)$.
* `Papers.«arxiv-2404.15797».exchangeCurrent`,
  `Papers.«arxiv-2404.15797».exchangeCurrent_of_mem_Ioo`,
  `Papers.«arxiv-2404.15797».exchangeCurrent_pos`,
  `Papers.«arxiv-2404.15797».exchangeCurrent_pos_iff`,
  `Papers.«arxiv-2404.15797».butlerVolmerCurrent`,
  `Papers.«arxiv-2404.15797».electrodeOverpotential`, `Papers.«arxiv-2404.15797».cellVoltage`,
  `Papers.«arxiv-2404.15797».butlerVolmer_current_eq_iff`: exchange current density on $(0, 1)$
  (vanishing outside
  $(0, 1)$), Butler–Volmer reaction current, exact inverse overpotential formula via `Real.arsinh`,
  and terminal cell voltage.
* `Papers.«arxiv-2404.15797».IsSPMSolution`, `Papers.«arxiv-2404.15797».not_isSPMSolution_zero`,
  `Papers.«arxiv-2404.15797».not_isSPMSolution_one`,
  `Papers.«arxiv-2404.15797».cellVoltage_eq_of_isSPMSolution`,
  `Papers.«arxiv-2404.15797».isSPMSolution_equilibrium`,
  `Papers.«arxiv-2404.15797».benchmarkSPMParams_equilibrium`,
  `Papers.«arxiv-2404.15797».constantCurrentProfile`,
  `Papers.«arxiv-2404.15797».isSPMSolution_constantCurrent`,
  `Papers.«arxiv-2404.15797».benchmarkSPMParams_constantCurrent_isSPMSolution`,
  `Papers.«arxiv-2404.15797».hasDerivAt_sphericalMass_of_isSPMSolution`: coupled spherical diffusion
  PDE
  solution predicate, algebraic cell-voltage recovery, constant-profile equilibrium and
  non-equilibrium constant-current parabolic PDE solutions, and radial conservation of total
  lithium mass via Leibniz differentiation under the integral.

## Source correspondence

* `main.tex` (`\label{Section:2.1}`, lines 175–227 and 252):
  * Electrode set $i \in \{A, C\}$ (line 177): `Papers.«arxiv-2404.15797».Electrode`.
  * Model parameters and Table 1 conventions (lines 178–226, 252):
    `Papers.«arxiv-2404.15797».SPMParams`,
    `Papers.«arxiv-2404.15797».benchmarkSPMParams`.
  * Spherical diffusion PDE `\eqref{eq:concentrations}`, center symmetry BC, and outer BC
    `\eqref{eq:bc}` (lines 180–194): `Papers.«arxiv-2404.15797».IsSPMSolution`,
    `Papers.«arxiv-2404.15797».hasDerivAt_sphericalMass_of_isSPMSolution`.
  * Butler–Volmer current `\eqref{eq:bv}` (line 197):
    `Papers.«arxiv-2404.15797».butlerVolmerCurrent`.
  * Redlich–Kister open-circuit potential `\eqref{eq:redlich-kister}` (lines 202–208):
    `Papers.«arxiv-2404.15797».redlichKisterOCPLiteral`,
    `Papers.«arxiv-2404.15797».redlichKisterOCP`.
  * Exchange current `\eqref{eq:models:spm:final_exchange_current}` (lines 212–216):
    `Papers.«arxiv-2404.15797».exchangeCurrent`.
  * Applied current `\eqref{eq:current}` and cell voltage `\eqref{eq:voltage}` (lines 220, 224,
    252): `Papers.«arxiv-2404.15797».electrodeOverpotential`,
    `Papers.«arxiv-2404.15797».cellVoltage`,
    `Papers.«arxiv-2404.15797».butlerVolmer_current_eq_iff`,
    `Papers.«arxiv-2404.15797».cellVoltage_eq_of_isSPMSolution`.

## Formalization notes

* **Redlich–Kister denominator exponent** (`Section 2.1`, `\eqref{eq:redlich-kister}`, lines
  202–208): the preprint writes $(2\xi_i - 1)^{k-1}$ in the denominator of the $k$-th
  Redlich–Kister term. When $n_i = 2$ and $A_{i,2} \neq 0$, this produces a non-integrable
  simple pole at $\xi = 1/2 \in (0, 1)$, so `redlichKisterOCPLiteral` fails to be interval
  integrable on $[0, 3/4]$ (`not_intervalIntegrable_redlichKisterOCPLiteral`) and the integral
  in `\eqref{eq:models:spm:final_exchange_current}` is undefined for $\xi > 1/2$. Following
  Karthikeyan–Sikha–White (2008), differentiating $\xi(1-\xi)(2\xi-1)^k$ places
  $(2\xi_i - 1)^{k-1}$ in the numerator (with zero subtracted term for $k = 0$), which agrees
  with the literal expression for $n_i \le 1$ (`redlichKisterOCP_eq_literal_of_rkOrder_le_one`)
  and is interval integrable on $[0, \xi]$ for every $\xi \in (0, 1)$
  (`intervalIntegrable_redlichKisterOCP`).
* **Electrode label prose swap** (`Section 2.1`, line 177): line 177 introduces $A$ and $C$ as
  "cathode and anode, respectively", whereas standard battery terminology, line 210
  ($U_{0,A} = 0$, $U_0 = U_{0,C}$), and Table 1 ($D_A, \xi_A, m_A, \tilde{k}_A$ for anode;
  $D_C, m_C, \tilde{k}_C, U_0$ for cathode) consistently use $A$ for anode and $C$ for cathode;
  `Papers.«arxiv-2404.15797».Electrode` follows Table 1.
-/

@[expose] public section

namespace Papers.arxiv_2404_15797

open MeasureTheory
open scoped BigOperators Interval Topology

/-! ### 1. Electrodes and physical model parameters -/

/-- Battery electrode index: anode ($A$) or cathode ($C$). -/
inductive Electrode where
  | anode
  | cathode
  deriving DecidableEq, Inhabited, Repr

namespace Electrode

/-- Equivalence identifying `Electrode` with `Fin 2` (`anode ↦ 0`, `cathode ↦ 1`). -/
def equivFinTwo : Electrode ≃ Fin 2 where
  toFun | .anode => 0 | .cathode => 1
  invFun i := if i = 0 then .anode else .cathode
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `Electrode.equivFinTwo` on `Electrode.anode`. -/
@[simp, grind =]
theorem equivFinTwo_anode : equivFinTwo .anode = 0 := rfl

/-- Evaluation of `Electrode.equivFinTwo` on `Electrode.cathode`. -/
@[simp, grind =]
theorem equivFinTwo_cathode : equivFinTwo .cathode = 1 := rfl

/-- Evaluation of `Electrode.equivFinTwo.symm` on `0`. -/
@[simp, grind =]
theorem equivFinTwo_symm_zero : equivFinTwo.symm 0 = .anode := rfl

/-- Evaluation of `Electrode.equivFinTwo.symm` on `1`. -/
@[simp, grind =]
theorem equivFinTwo_symm_one : equivFinTwo.symm 1 = .cathode := rfl

/-- Finite enumeration of the two electrodes. -/
instance instFintype : Fintype Electrode where
  elems := {.anode, .cathode}
  complete e := by cases e <;> simp

/-- Explicit enumeration of `Finset.univ : Finset Electrode`. -/
theorem univ_eq : (Finset.univ : Finset Electrode) = {.anode, .cathode} := rfl

/-- Cardinality of `Electrode` is `2`. -/
@[simp]
theorem card_eq : Fintype.card Electrode = 2 := rfl

end Electrode

noncomputable section

/-- Physical parameters for the Single Particle Model (SPM) of a lithium-ion cell. -/
@[ext]
structure SPMParams where
  /-- Final simulation time $t_{\mathsf{f}} > 0$. -/
  tf : ℝ
  /-- Representative particle radius $R_i > 0$ for each electrode $i \in \{A, C\}$. -/
  radius : Electrode → ℝ
  /-- Scaled solid-phase diffusion coefficient $D_i > 0$. -/
  diffCoeff : Electrode → ℝ
  /-- Particle density / scaling constant $\rho_i > 0$. -/
  density : Electrode → ℝ
  /-- Maximum lithium concentration scaling factor $c_{m,i} > 0$. -/
  maxConc : Electrode → ℝ
  /-- Active electrode mass $m_i > 0$. -/
  activeMass : Electrode → ℝ
  /-- Exchange-current reaction rate prefactor $k_i > 0$. -/
  reactionRate : Electrode → ℝ
  /-- Open-circuit potential offset $U_{0,i}$ (with $U_{0,A} = 0$ by paper convention). -/
  ocpOffset : Electrode → ℝ
  /-- Degree $n_i$ of the Redlich–Kister expansion for each electrode. -/
  rkOrder : Electrode → ℕ
  /-- Redlich–Kister expansion coefficients $A_{i,k}$ for $0 \le k \le n_i$. -/
  rkCoeff : (i : Electrode) → Fin (rkOrder i + 1) → ℝ
  /-- Faraday constant $F > 0$. -/
  faradayConst : ℝ
  /-- Universal gas constant $R > 0$. -/
  gasConst : ℝ
  /-- Cell temperature $\vartheta > 0$. -/
  temperature : ℝ
  /-- Total internal resistance $R_I \ge 0$. -/
  innerResistance : ℝ
  /-- Positivity of final time $t_{\mathsf{f}} > 0$. -/
  tf_pos : 0 < tf
  /-- Positivity of particle radii $R_i > 0$. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Positivity of diffusion coefficients $D_i > 0$. -/
  diffCoeff_pos : ∀ i, 0 < diffCoeff i
  /-- Positivity of densities $\rho_i > 0$. -/
  density_pos : ∀ i, 0 < density i
  /-- Positivity of maximum concentrations $c_{m,i} > 0$. -/
  maxConc_pos : ∀ i, 0 < maxConc i
  /-- Positivity of active masses $m_i > 0$. -/
  activeMass_pos : ∀ i, 0 < activeMass i
  /-- Positivity of reaction rate prefactors $k_i > 0$. -/
  reactionRate_pos : ∀ i, 0 < reactionRate i
  /-- Positivity of Faraday constant $F > 0$. -/
  faradayConst_pos : 0 < faradayConst
  /-- Positivity of universal gas constant $R > 0$. -/
  gasConst_pos : 0 < gasConst
  /-- Positivity of temperature $\vartheta > 0$. -/
  temperature_pos : 0 < temperature
  /-- Nonnegativity of total internal resistance $R_I \ge 0$. -/
  innerResistance_nonneg : 0 ≤ innerResistance

/-- Cathode open-circuit potential offset $U_0 = U_{0,C}$. -/
def SPMParams.cathodeOffset (p : SPMParams) : ℝ := p.ocpOffset .cathode

/-- Definitional unfolding of `SPMParams.cathodeOffset`. -/
theorem SPMParams.cathodeOffset_def (p : SPMParams) :
    p.cathodeOffset = p.ocpOffset .cathode := rfl

/-- Logarithmic reaction rate parameter $\tilde{k}_i = \log k_i$. -/
def SPMParams.logReactionRate (p : SPMParams) (i : Electrode) : ℝ :=
  Real.log (p.reactionRate i)

/-- Definitional unfolding of `SPMParams.logReactionRate`. -/
theorem SPMParams.logReactionRate_def (p : SPMParams) (i : Electrode) :
    p.logReactionRate i = Real.log (p.reactionRate i) := rfl

/-- Concrete non-degenerate physical parameter instance with Redlich–Kister order
$n_A = n_C = 2$, $U_{0,A} = 0$, $U_{0,C} = 3.5$, and nonzero coefficients $A_{i,k}$. -/
def benchmarkSPMParams : SPMParams where
  tf := 60
  radius | .anode => 1 / 100000 | .cathode => 1 / 100000
  diffCoeff | .anode => 1 / 500 | .cathode => 1 / 1000
  density | .anode => 2200 | .cathode => 4700
  maxConc | .anode => 30000 | .cathode => 50000
  activeMass | .anode => 1 / 50 | .cathode => 3 / 100
  reactionRate | .anode => 1 / 100 | .cathode => 1 / 1000
  ocpOffset | .anode => 0 | .cathode => 7 / 2
  rkOrder _ := 2
  rkCoeff | .anode => ![1 / 2, -1 / 4, 1 / 8] | .cathode => ![-1, 1 / 2, -1 / 4]
  faradayConst := 96485
  gasConst := 83145 / 10000
  temperature := 29815 / 100
  innerResistance := 1 / 50
  tf_pos := by norm_num
  radius_pos i := by cases i <;> norm_num
  diffCoeff_pos i := by cases i <;> norm_num
  density_pos i := by cases i <;> norm_num
  maxConc_pos i := by cases i <;> norm_num
  activeMass_pos i := by cases i <;> norm_num
  reactionRate_pos i := by cases i <;> norm_num
  faradayConst_pos := by norm_num
  gasConst_pos := by norm_num
  temperature_pos := by norm_num
  innerResistance_nonneg := by norm_num

/-- Every Redlich–Kister coefficient of `benchmarkSPMParams` is nonzero. -/
theorem benchmarkSPMParams_rkCoeff_ne_zero (i : Electrode) (k : Fin 3) :
    benchmarkSPMParams.rkCoeff i k ≠ 0 := by
  cases i <;> fin_cases k <;> simp [benchmarkSPMParams]

/-- The anode open-circuit potential offset of `benchmarkSPMParams` vanishes ($U_{0,A} = 0$). -/
@[simp, grind =]
theorem benchmarkSPMParams_ocpOffset_anode : benchmarkSPMParams.ocpOffset .anode = 0 := rfl

/-- The Redlich–Kister order of `benchmarkSPMParams` is `2` for both electrodes. -/
@[simp, grind =]
theorem benchmarkSPMParams_rkOrder (i : Electrode) : benchmarkSPMParams.rkOrder i = 2 := rfl

/-! ### 2. Redlich–Kister open-circuit potential -/

/-- Literal $k$-th Redlich–Kister polynomial term as printed in the preprint, with
$(2\xi - 1)^{(k : \mathbb{Z}) - 1}$ in the denominator. -/
def redlichKisterTermLiteral (ξ : ℝ) (k : ℕ) : ℝ :=
  (2 * ξ - 1) ^ (k + 1) - (2 * ξ * (k : ℝ) * (1 - ξ)) / (2 * ξ - 1) ^ ((k : ℤ) - 1)

/-- Definitional unfolding of `redlichKisterTermLiteral`. -/
theorem redlichKisterTermLiteral_def (ξ : ℝ) (k : ℕ) :
    redlichKisterTermLiteral ξ k =
      (2 * ξ - 1) ^ (k + 1) - (2 * ξ * (k : ℝ) * (1 - ξ)) / (2 * ξ - 1) ^ ((k : ℤ) - 1) := rfl

/-- Verbatim open-circuit potential $O_i(\xi)$ from the preprint on the physical Nernst domain
`ξ ∈ Set.Ioo (0 : ℝ) 1`, using `redlichKisterTermLiteral`. -/
def redlichKisterOCPLiteral (p : SPMParams) (i : Electrode) (ξ : ℝ) : ℝ :=
  p.ocpOffset i +
    (p.gasConst * p.temperature / p.faradayConst) * Real.log ((1 - ξ) / ξ) +
    (p.gasConst * p.temperature / p.faradayConst) *
      ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTermLiteral ξ k

/-- Definitional unfolding of `redlichKisterOCPLiteral`. -/
theorem redlichKisterOCPLiteral_def (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    redlichKisterOCPLiteral p i ξ =
      p.ocpOffset i +
        (p.gasConst * p.temperature / p.faradayConst) * Real.log ((1 - ξ) / ξ) +
        (p.gasConst * p.temperature / p.faradayConst) *
          ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTermLiteral ξ k := rfl

/-- Karthikeyan–Sikha–White $k$-th Redlich–Kister term
$(2\xi - 1)^{k + 1} - 2\xi k(1 - \xi)(2\xi - 1)^{k - 1}$ (with `0` subtracted at $k = 0$). -/
def redlichKisterTerm (ξ : ℝ) : ℕ → ℝ
  | 0 => 2 * ξ - 1
  | k + 1 =>
    (2 * ξ - 1) ^ (k + 2) - 2 * ξ * ((k + 1 : ℕ) : ℝ) * (1 - ξ) * (2 * ξ - 1) ^ k

/-- Evaluation of `redlichKisterTerm` at `0`. -/
@[simp, grind =]
theorem redlichKisterTerm_zero (ξ : ℝ) : redlichKisterTerm ξ 0 = 2 * ξ - 1 := rfl

/-- Evaluation of `redlichKisterTerm` at `k + 1`. -/
@[simp, grind =]
theorem redlichKisterTerm_succ (ξ : ℝ) (k : ℕ) :
    redlichKisterTerm ξ (k + 1) =
      (2 * ξ - 1) ^ (k + 2) - 2 * ξ * ((k + 1 : ℕ) : ℝ) * (1 - ξ) * (2 * ξ - 1) ^ k := rfl

/-- Closed-form expression for `redlichKisterTerm` valid for all `k : ℕ`. -/
theorem redlichKisterTerm_eq (ξ : ℝ) (k : ℕ) :
    redlichKisterTerm ξ k =
      (2 * ξ - 1) ^ (k + 1) - 2 * ξ * (k : ℝ) * (1 - ξ) * (2 * ξ - 1) ^ (k - 1) := by
  cases k <;> simp

/-- Repaired Redlich–Kister open-circuit potential $O_i(\xi)$ on the physical Nernst domain
`ξ ∈ Set.Ioo (0 : ℝ) 1`, using the polynomial derivative form `redlichKisterTerm` from
Karthikeyan–Sikha–White (2008). -/
def redlichKisterOCP (p : SPMParams) (i : Electrode) (ξ : ℝ) : ℝ :=
  p.ocpOffset i +
    (p.gasConst * p.temperature / p.faradayConst) * Real.log ((1 - ξ) / ξ) +
    (p.gasConst * p.temperature / p.faradayConst) *
      ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTerm ξ k

/-- Definitional unfolding of `redlichKisterOCP`. -/
theorem redlichKisterOCP_def (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    redlichKisterOCP p i ξ =
      p.ocpOffset i +
        (p.gasConst * p.temperature / p.faradayConst) * Real.log ((1 - ξ) / ξ) +
        (p.gasConst * p.temperature / p.faradayConst) *
          ∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * redlichKisterTerm ξ k := rfl

private lemma redlichKisterTerm_eq_literal_of_le_one {ξ : ℝ} {k : ℕ} (hk : k ≤ 1) :
    redlichKisterTerm ξ k = redlichKisterTermLiteral ξ k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp [redlichKisterTermLiteral]

/-- When the Redlich–Kister order satisfies $n_i \le 1$, the repaired and literal
Redlich–Kister open-circuit potentials coincide identically. -/
theorem redlichKisterOCP_eq_literal_of_rkOrder_le_one (p : SPMParams) (i : Electrode)
    (h_ord : p.rkOrder i ≤ 1) (ξ : ℝ) :
    redlichKisterOCP p i ξ = redlichKisterOCPLiteral p i ξ := by
  rw [redlichKisterOCP_def, redlichKisterOCPLiteral_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [redlichKisterTerm_eq_literal_of_le_one (by omega)]

private lemma continuous_redlichKisterTerm (k : ℕ) :
    Continuous (fun x ↦ redlichKisterTerm x k) := by
  cases k with
  | zero => simp only [redlichKisterTerm_zero]; fun_prop
  | succ k => simp only [redlichKisterTerm_succ]; fun_prop

private lemma intervalIntegrable_log_one_sub_div (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun x ↦ Real.log ((1 - x) / x)) volume 0 b := by
  have h_log1 : IntervalIntegrable (fun x ↦ Real.log (1 - x)) volume 0 b := by
    refine IntervalIntegrable.log (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le hb.1.le] at hx
    linarith [hx.2, hb.2]
  have h_diff : IntervalIntegrable (fun x ↦ Real.log (1 - x) - Real.log x) volume 0 b :=
    h_log1.sub intervalIntegral.intervalIntegrable_log'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le] at h_diff ⊢
  refine h_diff.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  rw [Real.log_div (by linarith [hx.2, hb.2]) hx.1.ne']

/-- For any `SPMParams`, electrode `i`, and state of charge $\xi \in (0, 1)$, the repaired
Redlich–Kister open-circuit potential `redlichKisterOCP p i` is interval integrable on
$[0, \xi]$. -/
theorem intervalIntegrable_redlichKisterOCP (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (redlichKisterOCP p i) volume 0 ξ := by
  have h_sum_cont : Continuous (fun x ↦ ∑ k : Fin (p.rkOrder i + 1),
      p.rkCoeff i k * redlichKisterTerm x k) :=
    continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (continuous_redlichKisterTerm (k : ℕ))
  rw [funext (redlichKisterOCP_def p i)]
  exact (intervalIntegrable_const.add ((intervalIntegrable_log_one_sub_div ξ hξ).const_mul _)).add
    ((continuous_const.mul h_sum_cont).intervalIntegrable 0 ξ)

private lemma intervalIntegrable_log_one_sub_div_any (a b : ℝ) :
    IntervalIntegrable (fun x ↦ Real.log ((1 - x) / x)) volume a b := by
  have h_eq : (fun x : ℝ ↦ Real.log ((1 - x) / x)) = fun x ↦ Real.log (1 - x) - Real.log x := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx0; · simp
    rcases eq_or_ne x 1 with rfl | hx1; · simp
    exact Real.log_div (sub_ne_zero.mpr hx1.symm) hx0
  rw [h_eq]
  have h1 : IntervalIntegrable (fun x ↦ Real.log (1 - x)) volume a b := by
    simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
  exact h1.sub intervalIntegral.intervalIntegrable_log'

private lemma redlichKisterTermLiteral_two_eq {x : ℝ} (hx : x ≠ 1 / 2) :
    redlichKisterTermLiteral x 2 =
      ((2 * x - 1) ^ 3 + (2 * x - 1)) - (1 / 2) * (x - 1 / 2)⁻¹ := by
  have h2 : 2 * x - 1 ≠ 0 := by intro h; apply hx; linarith
  have hsub : x - 1 / 2 ≠ 0 := sub_ne_zero.mpr hx
  simp only [redlichKisterTermLiteral, Nat.cast_ofNat]; norm_num; field_simp; ring

private lemma sum_rk_eq_of_rkOrder_eq_two (p : SPMParams) (i : Electrode)
    (h_ord : p.rkOrder i = 2) (f : ℕ → ℝ) :
    (∑ k : Fin (p.rkOrder i + 1), p.rkCoeff i k * f k) =
      p.rkCoeff i ⟨0, by omega⟩ * f 0 + p.rkCoeff i ⟨1, by omega⟩ * f 1 +
        p.rkCoeff i ⟨2, by omega⟩ * f 2 := by
  let e : Fin 3 ≃ Fin (p.rkOrder i + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  change p.rkCoeff i (e 0) * f (e 0 : ℕ) + p.rkCoeff i (e 1) * f (e 1 : ℕ) +
      p.rkCoeff i (e 2) * f (e 2 : ℕ) = _
  rw [show e 0 = ⟨0, by omega⟩ from Fin.ext rfl, show e 1 = ⟨1, by omega⟩ from Fin.ext rfl,
    show e 2 = ⟨2, by omega⟩ from Fin.ext rfl]

/-- Whenever `p.rkOrder i = 2` and `p.rkCoeff i ⟨2, _⟩ ≠ 0`, the literal Redlich–Kister
expression `redlichKisterOCPLiteral p i` has a non-integrable simple pole at $1/2$ and hence
fails to be interval integrable on any nontrivial interval $a..b$ containing $1/2$. -/
theorem not_intervalIntegrable_redlichKisterOCPLiteral_of_rkOrder_eq_two
    (p : SPMParams) (i : Electrode) (h_ord : p.rkOrder i = 2)
    (h_coeff : p.rkCoeff i ⟨2, by omega⟩ ≠ 0) {a b : ℝ} (hab : a ≠ b)
    (hmem : (1 / 2 : ℝ) ∈ [[a, b]]) :
    ¬ IntervalIntegrable (redlichKisterOCPLiteral p i) volume a b := by
  intro h_int
  let tv : ℝ := p.gasConst * p.temperature / p.faradayConst
  let c : ℝ := tv * p.rkCoeff i ⟨2, by omega⟩ / 2
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero
    (div_pos (mul_pos p.gasConst_pos p.temperature_pos) p.faradayConst_pos).ne' h_coeff) two_ne_zero
  let reg : ℝ → ℝ := fun x ↦
    p.ocpOffset i + tv * Real.log ((1 - x) / x) +
      tv * (p.rkCoeff i ⟨0, by omega⟩ * redlichKisterTerm x 0 +
        p.rkCoeff i ⟨1, by omega⟩ * redlichKisterTerm x 1 +
        p.rkCoeff i ⟨2, by omega⟩ * ((2 * x - 1) ^ 3 + (2 * x - 1)))
  have h_reg_poly : Continuous (fun x ↦
      p.rkCoeff i ⟨0, by omega⟩ * redlichKisterTerm x 0 +
        p.rkCoeff i ⟨1, by omega⟩ * redlichKisterTerm x 1 +
        p.rkCoeff i ⟨2, by omega⟩ * ((2 * x - 1) ^ 3 + (2 * x - 1))) :=
    ((continuous_const.mul (continuous_redlichKisterTerm 0)).add
      (continuous_const.mul (continuous_redlichKisterTerm 1))).add
        (continuous_const.mul (by fun_prop))
  have h_diff_int : IntervalIntegrable (fun x ↦ reg x - redlichKisterOCPLiteral p i x) volume a b :=
    ((intervalIntegrable_const.add ((intervalIntegrable_log_one_sub_div_any a b).const_mul tv)).add
      ((continuous_const.mul h_reg_poly).intervalIntegrable a b)).sub h_int
  have h_eq_ae : (fun x ↦ reg x - redlichKisterOCPLiteral p i x) =ᵐ[volume]
      fun x ↦ c * (x - 1 / 2)⁻¹ := by
    filter_upwards [(mem_ae_iff.mpr (by simp) : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ))] with x hx
    rw [redlichKisterOCPLiteral_def, sum_rk_eq_of_rkOrder_eq_two p i h_ord,
      ← redlichKisterTerm_eq_literal_of_le_one (k := 0) (by omega),
      ← redlichKisterTerm_eq_literal_of_le_one (k := 1) (by omega),
      redlichKisterTermLiteral_two_eq hx]; dsimp [reg, tv, c]; ring
  have h_pole : IntervalIntegrable (fun x ↦ (x - 1 / 2)⁻¹) volume a b := by
    simpa [hc_ne] using (h_diff_int.congr_ae h_eq_ae.restrict).const_mul c⁻¹
  exact (intervalIntegrable_sub_inv_iff.mp h_pole).elim hab fun hnot ↦ hnot hmem

/-- Genuine physical `SPMParams` instance with `rkOrder .anode = 2`, `rkCoeff .anode 2 = 1`,
and zero lower-order anode Redlich–Kister coefficients (`0` for `k < 2`). -/
def rkPoleSPMParams : SPMParams where
  tf := 60
  radius _ := 1 / 100000
  diffCoeff _ := 1 / 1000
  density _ := 2200
  maxConc _ := 30000
  activeMass _ := 1 / 50
  reactionRate _ := 1 / 100
  ocpOffset _ := 0
  rkOrder | .anode => 2 | .cathode => 0
  rkCoeff | .anode => ![0, 0, 1] | .cathode => ![0]
  faradayConst := 96485
  gasConst := 83145 / 10000
  temperature := 29815 / 100
  innerResistance := 1 / 50
  tf_pos := by norm_num
  radius_pos _ := by norm_num
  diffCoeff_pos _ := by norm_num
  density_pos _ := by norm_num
  maxConc_pos _ := by norm_num
  activeMass_pos _ := by norm_num
  reactionRate_pos _ := by norm_num
  faradayConst_pos := by norm_num
  gasConst_pos := by norm_num
  temperature_pos := by norm_num
  innerResistance_nonneg := by norm_num

/-- In `rkPoleSPMParams`, the anode Redlich–Kister order is `2`. -/
@[simp, grind =]
theorem rkPoleSPMParams_rkOrder_anode : rkPoleSPMParams.rkOrder .anode = 2 := rfl

/-- In `rkPoleSPMParams`, all anode Redlich–Kister coefficients with `k < 2` vanish. -/
theorem rkPoleSPMParams_rkCoeff_anode_lt_two {k : Fin (rkPoleSPMParams.rkOrder .anode + 1)}
    (hk : (k : ℕ) < 2) : rkPoleSPMParams.rkCoeff .anode k = 0 := by
  rcases k with ⟨k, _⟩
  match k with | 0 => rfl | 1 => rfl | _ + 2 => exact absurd hk (by simp)

/-- In `rkPoleSPMParams`, the degree-`2` anode Redlich–Kister coefficient equals `1`. -/
@[simp, grind =]
theorem rkPoleSPMParams_rkCoeff_anode_two :
    rkPoleSPMParams.rkCoeff .anode ⟨2, by decide⟩ = 1 := rfl

/-- **Erratum 1 counterexample**: for the genuine `SPMParams` instance `rkPoleSPMParams`
(`rkOrder .anode = 2`, `rkCoeff .anode = ![0, 0, 1]`, and strictly positive physical constants
$F, R, \vartheta$), `redlichKisterOCPLiteral rkPoleSPMParams .anode` is not interval integrable
on $[0, 3/4]$ due to the simple pole at $1/2 \in (0, 3/4)$. -/
theorem not_intervalIntegrable_redlichKisterOCPLiteral :
    ¬ IntervalIntegrable (redlichKisterOCPLiteral rkPoleSPMParams .anode) volume 0 (3 / 4 : ℝ) :=
  not_intervalIntegrable_redlichKisterOCPLiteral_of_rkOrder_eq_two
    rkPoleSPMParams .anode rfl (by simp [rkPoleSPMParams])
    (by norm_num) (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)

/-- The literal Redlich–Kister expression is also non-integrable on $[0, 3/4]$ for the
non-degenerate benchmark parameter set `benchmarkSPMParams`. -/
theorem not_intervalIntegrable_redlichKisterOCPLiteral_benchmark :
    ¬ IntervalIntegrable (redlichKisterOCPLiteral benchmarkSPMParams .anode)
      volume 0 (3 / 4 : ℝ) :=
  not_intervalIntegrable_redlichKisterOCPLiteral_of_rkOrder_eq_two
    benchmarkSPMParams .anode rfl (by simp [benchmarkSPMParams])
    (by norm_num) (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)

/-! ### 3. Exchange current, Butler–Volmer kinetics, and cell voltage -/

/-- Exchange current density $j^0_i(\xi)$ on the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`,
given for $\xi \in (0, 1)$ by
$j^0_i(\xi) = \exp\!\left(\log k_i + \frac{F}{R\vartheta}
\left((\xi - \tfrac{1}{2}) O_i(\xi) - \int_0^\xi O_i(x)\,dx\right)\right)$
and extended by $0$ outside $(0, 1)$ (matching the vanishing Karthikeyan–Sikha–White boundary
limit $k_i \sqrt{\xi(1 - \xi)} \exp(\dots) \to 0$ as $\xi \to 0^+$ or $\xi \to 1^-$). -/
def exchangeCurrent (p : SPMParams) (i : Electrode) (ξ : ℝ) : ℝ :=
  if ξ ∈ Set.Ioo (0 : ℝ) 1 then
    Real.exp (Real.log (p.reactionRate i) +
      (p.faradayConst / (p.gasConst * p.temperature)) *
        ((ξ - 1 / 2) * redlichKisterOCP p i ξ - ∫ x in (0 : ℝ)..ξ, redlichKisterOCP p i x))
  else 0

/-- Definitional unfolding of `exchangeCurrent`. -/
theorem exchangeCurrent_def (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    exchangeCurrent p i ξ =
      if ξ ∈ Set.Ioo (0 : ℝ) 1 then
        Real.exp (Real.log (p.reactionRate i) +
          (p.faradayConst / (p.gasConst * p.temperature)) *
            ((ξ - 1 / 2) * redlichKisterOCP p i ξ -
              ∫ x in (0 : ℝ)..ξ, redlichKisterOCP p i x))
      else 0 := rfl

/-- On the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`, `exchangeCurrent` unfolds to the
exponential Nernst integral expression. -/
theorem exchangeCurrent_of_mem_Ioo (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    exchangeCurrent p i ξ =
      Real.exp (Real.log (p.reactionRate i) +
        (p.faradayConst / (p.gasConst * p.temperature)) *
          ((ξ - 1 / 2) * redlichKisterOCP p i ξ -
            ∫ x in (0 : ℝ)..ξ, redlichKisterOCP p i x)) := by
  simp [exchangeCurrent_def, hξ]

/-- Outside `Set.Ioo (0 : ℝ) 1`, `exchangeCurrent` vanishes. -/
theorem exchangeCurrent_eq_zero_of_notMem_Ioo (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∉ Set.Ioo (0 : ℝ) 1) :
    exchangeCurrent p i ξ = 0 := by
  simp [exchangeCurrent_def, hξ]

@[simp, grind =]
theorem exchangeCurrent_zero (p : SPMParams) (i : Electrode) :
    exchangeCurrent p i 0 = 0 := by simp [exchangeCurrent_def]

@[simp, grind =]
theorem exchangeCurrent_one (p : SPMParams) (i : Electrode) :
    exchangeCurrent p i 1 = 0 := by simp [exchangeCurrent_def]

/-- The exchange current density `exchangeCurrent p i ξ` is nonnegative everywhere. -/
theorem exchangeCurrent_nonneg (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    0 ≤ exchangeCurrent p i ξ := by
  rw [exchangeCurrent_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- On the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`, the exchange current density
`exchangeCurrent p i ξ` is strictly positive. -/
theorem exchangeCurrent_pos (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < exchangeCurrent p i ξ := by
  rw [exchangeCurrent_of_mem_Ioo p i hξ]; exact Real.exp_pos _

/-- `exchangeCurrent p i ξ` is strictly positive if and only if `ξ ∈ Set.Ioo (0 : ℝ) 1`. -/
@[simp, grind =]
theorem exchangeCurrent_pos_iff (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    0 < exchangeCurrent p i ξ ↔ ξ ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ?_, exchangeCurrent_pos p i⟩
  by_contra hnot
  rw [exchangeCurrent_eq_zero_of_notMem_Ioo p i hnot] at h
  exact lt_irrefl 0 h

/-- Butler–Volmer reaction current density
$j_i(\xi, u) = j^0_i(\xi) \sinh\!\left(\frac{F}{R\vartheta}(u - O_i(\xi))\right)$,
with physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1` (and vanishing outside `(0, 1)` where
`exchangeCurrent p i ξ = 0`). -/
def butlerVolmerCurrent (p : SPMParams) (i : Electrode) (ξ u : ℝ) : ℝ :=
  exchangeCurrent p i ξ *
    Real.sinh ((p.faradayConst / (p.gasConst * p.temperature)) * (u - redlichKisterOCP p i ξ))

/-- Definitional unfolding of `butlerVolmerCurrent`. -/
theorem butlerVolmerCurrent_def (p : SPMParams) (i : Electrode) (ξ u : ℝ) :
    butlerVolmerCurrent p i ξ u = exchangeCurrent p i ξ *
      Real.sinh ((p.faradayConst / (p.gasConst * p.temperature)) * (u - redlichKisterOCP p i ξ)) :=
  rfl

/-- At the open-circuit potential $u = O_i(\xi)$, the Butler–Volmer reaction current vanishes. -/
@[simp, grind =]
theorem butlerVolmerCurrent_self (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    butlerVolmerCurrent p i ξ (redlichKisterOCP p i ξ) = 0 := by simp [butlerVolmerCurrent_def]

/-- Algebraic inverse of the Butler–Volmer current equation for the electrode potential $u_i$ on
the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`:
$u_i = O_i(\xi) + \frac{R\vartheta}{F}
\mathrm{arsinh}\!\left(-\frac{\rho_i R_i i_{\mathsf{cell}}}{3 m_i F j^0_i(\xi)}\right)$. -/
def electrodeOverpotential (p : SPMParams) (i : Electrode) (ξ icell : ℝ) : ℝ :=
  redlichKisterOCP p i ξ + (p.gasConst * p.temperature / p.faradayConst) *
    Real.arsinh (-p.density i * p.radius i * icell /
      (3 * p.activeMass i * p.faradayConst * exchangeCurrent p i ξ))

/-- Definitional unfolding of `electrodeOverpotential`. -/
theorem electrodeOverpotential_def (p : SPMParams) (i : Electrode) (ξ icell : ℝ) :
    electrodeOverpotential p i ξ icell =
      redlichKisterOCP p i ξ + (p.gasConst * p.temperature / p.faradayConst) *
        Real.arsinh (-p.density i * p.radius i * icell /
          (3 * p.activeMass i * p.faradayConst * exchangeCurrent p i ξ)) := rfl

/-- At zero applied cell current, the recovered electrode potential equals $O_i(\xi)$. -/
@[simp, grind =]
theorem electrodeOverpotential_zero (p : SPMParams) (i : Electrode) (ξ : ℝ) :
    electrodeOverpotential p i ξ 0 = redlichKisterOCP p i ξ := by simp [electrodeOverpotential_def]

/-- Terminal cell voltage $v_{\mathsf{cell}} = u_C + u_A + i_{\mathsf{cell}} R_I$. -/
def cellVoltage (uC uA icell innerResistance : ℝ) : ℝ := uC + uA + icell * innerResistance

/-- Definitional unfolding of `cellVoltage`. -/
theorem cellVoltage_def (uC uA icell innerResistance : ℝ) :
    cellVoltage uC uA icell innerResistance = uC + uA + icell * innerResistance := rfl

/-- Cell voltage at zero applied current reduces to $u_C + u_A$. -/
@[simp, grind =]
theorem cellVoltage_zero (uC uA innerResistance : ℝ) :
    cellVoltage uC uA 0 innerResistance = uC + uA := by simp [cellVoltage_def]

/-- On the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`, the applied current relation
$\frac{3 m_i}{\rho_i R_i} F j_i(\xi, u) = -i_{\mathsf{cell}}$ is equivalent to the explicit
potential recovery formula `u = electrodeOverpotential p i ξ icell`. -/
theorem butlerVolmer_current_eq_iff (p : SPMParams) (i : Electrode) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (u icell : ℝ) :
    (3 * p.activeMass i / (p.density i * p.radius i)) * p.faradayConst *
        butlerVolmerCurrent p i ξ u = -icell ↔
      u = electrodeOverpotential p i ξ icell := by
  have hm := p.activeMass_pos i; have hρ := p.density_pos i; have hR := p.radius_pos i
  have hF := p.faradayConst_pos; have hgas := p.gasConst_pos; have hT := p.temperature_pos
  have hj0 : 0 < exchangeCurrent p i ξ := exchangeCurrent_pos p i hξ
  rw [butlerVolmerCurrent_def, electrodeOverpotential_def]
  constructor
  · intro h
    have hsinh :
        Real.sinh ((p.faradayConst / (p.gasConst * p.temperature)) *
            (u - redlichKisterOCP p i ξ)) =
          -p.density i * p.radius i * icell /
            (3 * p.activeMass i * p.faradayConst * exchangeCurrent p i ξ) := by
      field_simp at h ⊢; linarith
    have harg := congrArg Real.arsinh hsinh
    rw [Real.arsinh_sinh] at harg
    have hmul := congrArg (fun z ↦ (p.gasConst * p.temperature / p.faradayConst) * z) harg
    field_simp at hmul ⊢; linarith
  · rintro rfl
    have harg :
        (p.faradayConst / (p.gasConst * p.temperature)) *
            (redlichKisterOCP p i ξ +
              (p.gasConst * p.temperature / p.faradayConst) *
                Real.arsinh (-p.density i * p.radius i * icell /
                  (3 * p.activeMass i * p.faradayConst * exchangeCurrent p i ξ)) -
              redlichKisterOCP p i ξ) =
          Real.arsinh (-p.density i * p.radius i * icell /
            (3 * p.activeMass i * p.faradayConst * exchangeCurrent p i ξ)) := by
      field_simp; ring
    rw [harg, Real.sinh_arsinh]; field_simp

/-- On the physical Nernst domain `ξ ∈ Set.Ioo (0 : ℝ) 1`, evaluating `butlerVolmerCurrent` at
`electrodeOverpotential p i ξ icell` recovers the target reaction current density
$-\rho_i R_i i_{\mathsf{cell}} / (3 m_i F)$. -/
@[simp, grind =]
theorem butlerVolmerCurrent_electrodeOverpotential (p : SPMParams) (i : Electrode)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (icell : ℝ) :
    butlerVolmerCurrent p i ξ (electrodeOverpotential p i ξ icell) =
      -p.density i * p.radius i * icell / (3 * p.activeMass i * p.faradayConst) := by
  have hm := p.activeMass_pos i; have hρ := p.density_pos i
  have hR := p.radius_pos i; have hF := p.faradayConst_pos
  have h := (butlerVolmer_current_eq_iff p i hξ (electrodeOverpotential p i ξ icell) icell).mpr rfl
  field_simp at h ⊢; linarith

/-! ### 4. Coupled SPM PDE system, classical solutions, and mass conservation -/

/-- Classical solution predicate for the coupled Single Particle Model (SPM) system:
there exist time and radial partial derivatives `ξt` and `ξr` such that $\xi_i$ and
$\partial_r \xi_i$ are continuous on $[0, R_i]$ for $t \in (0, t_{\mathsf{f}})$, $\dot{\xi}_i$ is
jointly continuous on $(0, t_{\mathsf{f}}) \times [0, R_i]$, $\xi_i \in [0, 1]$ on
$[0, t_{\mathsf{f}}] \times [0, R_i]$ with surface state of charge $\xi_i(t, R_i) \in (0, 1)$ on
$[0, t_{\mathsf{f}}]$, the spherical diffusion PDE holds on $(0, t_{\mathsf{f}}) \times (0, R_i)$,
the center symmetry condition $\partial_r \xi_i(t, 0) = 0$ and outer Butler–Volmer Neumann boundary
condition hold on $(0, t_{\mathsf{f}})$, and the applied current and terminal voltage equations
hold on $[0, t_{\mathsf{f}}]$. -/
def IsSPMSolution (p : SPMParams) (ξ : Electrode → ℝ → ℝ → ℝ) (u : Electrode → ℝ → ℝ)
    (icell vcell : ℝ → ℝ) : Prop :=
  ∃ ξt ξr : Electrode → ℝ → ℝ → ℝ,
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ContinuousOn (ξ i t) (Set.Icc 0 (p.radius i))) ∧
    (∀ i, ContinuousOn (fun q : ℝ × ℝ ↦ ξt i q.1 q.2)
      (Set.Ioo 0 p.tf ×ˢ Set.Icc 0 (p.radius i))) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ContinuousOn (ξr i t) (Set.Icc 0 (p.radius i))) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 p.tf, ∀ r ∈ Set.Icc 0 (p.radius i), ξ i t r ∈ Set.Icc 0 1) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 p.tf, ξ i t (p.radius i) ∈ Set.Ioo 0 1) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
      HasDerivAt (fun τ ↦ ξ i τ r) (ξt i t r) t) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
      HasDerivAt (fun ρ ↦ ξ i t ρ) (ξr i t r) r) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
      HasDerivAt (fun ρ ↦ ρ ^ 2 * p.diffCoeff i * ξr i t ρ) (r ^ 2 * ξt i t r) r) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ξr i t 0 = 0) ∧
    (∀ i, ∀ t ∈ Set.Ioo 0 p.tf,
      -p.diffCoeff i * ξr i t (p.radius i) =
        butlerVolmerCurrent p i (ξ i t (p.radius i)) (u i t) /
          (p.density i * p.maxConc i)) ∧
    (∀ i, ∀ t ∈ Set.Icc 0 p.tf,
      (3 * p.activeMass i / (p.density i * p.radius i)) * p.faradayConst *
        butlerVolmerCurrent p i (ξ i t (p.radius i)) (u i t) = -icell t) ∧
    (∀ t ∈ Set.Icc 0 p.tf,
      cellVoltage (u .cathode t) (u .anode t) (icell t) p.innerResistance = vcell t)

/-- Definitional unfolding of `IsSPMSolution`. -/
theorem isSPMSolution_def (p : SPMParams) (ξ : Electrode → ℝ → ℝ → ℝ)
    (u : Electrode → ℝ → ℝ) (icell vcell : ℝ → ℝ) :
    IsSPMSolution p ξ u icell vcell ↔
      ∃ ξt ξr : Electrode → ℝ → ℝ → ℝ,
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ContinuousOn (ξ i t) (Set.Icc 0 (p.radius i))) ∧
        (∀ i, ContinuousOn (fun q : ℝ × ℝ ↦ ξt i q.1 q.2)
          (Set.Ioo 0 p.tf ×ˢ Set.Icc 0 (p.radius i))) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ContinuousOn (ξr i t) (Set.Icc 0 (p.radius i))) ∧
        (∀ i, ∀ t ∈ Set.Icc 0 p.tf, ∀ r ∈ Set.Icc 0 (p.radius i), ξ i t r ∈ Set.Icc 0 1) ∧
        (∀ i, ∀ t ∈ Set.Icc 0 p.tf, ξ i t (p.radius i) ∈ Set.Ioo 0 1) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
          HasDerivAt (fun τ ↦ ξ i τ r) (ξt i t r) t) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
          HasDerivAt (fun ρ ↦ ξ i t ρ) (ξr i t r) r) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ∀ r ∈ Set.Ioo 0 (p.radius i),
          HasDerivAt (fun ρ ↦ ρ ^ 2 * p.diffCoeff i * ξr i t ρ) (r ^ 2 * ξt i t r) r) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf, ξr i t 0 = 0) ∧
        (∀ i, ∀ t ∈ Set.Ioo 0 p.tf,
          -p.diffCoeff i * ξr i t (p.radius i) =
            butlerVolmerCurrent p i (ξ i t (p.radius i)) (u i t) /
              (p.density i * p.maxConc i)) ∧
        (∀ i, ∀ t ∈ Set.Icc 0 p.tf,
          (3 * p.activeMass i / (p.density i * p.radius i)) * p.faradayConst *
            butlerVolmerCurrent p i (ξ i t (p.radius i)) (u i t) = -icell t) ∧
        (∀ t ∈ Set.Icc 0 p.tf,
          cellVoltage (u .cathode t) (u .anode t) (icell t) p.innerResistance = vcell t) :=
  Iff.rfl

/-- The identically zero concentration profile `ξ ≡ 0` cannot satisfy `IsSPMSolution`, since
its surface concentration lies outside the open Nernst domain `(0, 1)`. -/
theorem not_isSPMSolution_zero (p : SPMParams) (u : Electrode → ℝ → ℝ) (icell vcell : ℝ → ℝ) :
    ¬ IsSPMSolution p (fun _ _ _ ↦ 0) u icell vcell := by
  rintro ⟨_, _, _, _, _, _, h_surf, _⟩
  exact (h_surf .anode 0 ⟨le_rfl, p.tf_pos.le⟩).1.false

/-- The identically unit concentration profile `ξ ≡ 1` cannot satisfy `IsSPMSolution`, since
its surface concentration lies outside the open Nernst domain `(0, 1)`. -/
theorem not_isSPMSolution_one (p : SPMParams) (u : Electrode → ℝ → ℝ) (icell vcell : ℝ → ℝ) :
    ¬ IsSPMSolution p (fun _ _ _ ↦ 1) u icell vcell := by
  rintro ⟨_, _, _, _, _, _, h_surf, _⟩
  exact (h_surf .anode 0 ⟨le_rfl, p.tf_pos.le⟩).2.false

/-- For any solution of `IsSPMSolution`, the cell voltage `vcell t` at $t \in [0, t_{\mathsf{f}}]$
is uniquely determined by the boundary concentrations $\xi_A(t, R_A)$, $\xi_C(t, R_C)$, and the
applied current $i_{\mathsf{cell}}(t)$. -/
theorem cellVoltage_eq_of_isSPMSolution {p : SPMParams}
    {ξ : Electrode → ℝ → ℝ → ℝ} {u : Electrode → ℝ → ℝ} {icell vcell : ℝ → ℝ}
    (hsol : IsSPMSolution p ξ u icell vcell) {t : ℝ} (ht : t ∈ Set.Icc 0 p.tf) :
    vcell t = cellVoltage
      (electrodeOverpotential p .cathode (ξ .cathode t (p.radius .cathode)) (icell t))
      (electrodeOverpotential p .anode (ξ .anode t (p.radius .anode)) (icell t))
      (icell t) p.innerResistance := by
  rcases hsol with ⟨_, _, _, _, _, _, h_surf, _, _, _, _, _, h_curr, h_volt⟩
  have hC := (butlerVolmer_current_eq_iff p .cathode (h_surf .cathode t ht) _ _).mp
    (h_curr .cathode t ht)
  have hA := (butlerVolmer_current_eq_iff p .anode (h_surf .anode t ht) _ _).mp
    (h_curr .anode t ht)
  rw [← h_volt t ht, hC, hA]

/-- For any `SPMParams`, zero applied current `icell ≡ 0`, and constant initial concentrations
$\xi_{0,i} \in (0, 1)$, the spatially and temporally constant concentration profiles solve
`IsSPMSolution` with constant open-circuit cell voltage
$O_C(\xi_{0,C}) + O_A(\xi_{0,A})$. -/
theorem isSPMSolution_equilibrium (p : SPMParams) (ξ0 : Electrode → ℝ)
    (hξ0 : ∀ i, ξ0 i ∈ Set.Ioo (0 : ℝ) 1) :
    IsSPMSolution p (fun i _ _ ↦ ξ0 i) (fun i _ ↦ redlichKisterOCP p i (ξ0 i)) (fun _ ↦ 0)
      (fun _ ↦ redlichKisterOCP p .cathode (ξ0 .cathode) +
        redlichKisterOCP p .anode (ξ0 .anode)) := by
  refine ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ _ _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ _ _ ↦ continuousOn_const,
    fun i _ _ _ _ ↦ ⟨(hξ0 i).1.le, (hξ0 i).2.le⟩, fun i _ _ ↦ hξ0 i,
    fun i t _ _ _ ↦ by simpa using hasDerivAt_const t (ξ0 i),
    fun i _ _ r _ ↦ by simpa using hasDerivAt_const r (ξ0 i), ?_,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp [butlerVolmerCurrent_self],
    fun _ _ _ ↦ by simp [butlerVolmerCurrent_self], fun _ _ ↦ by simp [cellVoltage_zero]⟩
  intro i _ _ r _
  simpa [mul_zero] using hasDerivAt_const r (0 : ℝ)

/-- Instantiation of the equilibrium solution theorem on `benchmarkSPMParams` with realistic
states of charge $\xi_{0,A} = 1/10$ and $\xi_{0,C} = 3/4$. -/
theorem benchmarkSPMParams_equilibrium :
    IsSPMSolution benchmarkSPMParams
      (fun i _ _ ↦ match i with | .anode => (1 / 10 : ℝ) | .cathode => (3 / 4 : ℝ))
      (fun i _ ↦ redlichKisterOCP benchmarkSPMParams i
        (match i with | .anode => (1 / 10 : ℝ) | .cathode => (3 / 4 : ℝ)))
      (fun _ ↦ 0)
      (fun _ ↦ redlichKisterOCP benchmarkSPMParams .cathode (3 / 4) +
        redlichKisterOCP benchmarkSPMParams .anode (1 / 10)) := by
  refine isSPMSolution_equilibrium benchmarkSPMParams
    (fun i ↦ match i with | .anode => 1 / 10 | .cathode => 3 / 4) fun i ↦ ?_
  cases i <;> constructor <;> norm_num

/-- Radial-temporal parabolic lithium concentration profile
$\xi_i(t, r) = \xi_{0,i} + \frac{a_i}{2 D_i} r^2 + 3 a_i t$ with
$a_i = \frac{I_0}{3 m_i F c_{m,i}}$, solving the spherical diffusion PDE under constant applied
cell current $I_0$. -/
def constantCurrentProfile (p : SPMParams) (ξ0 : Electrode → ℝ) (I₀ : ℝ)
    (i : Electrode) (t r : ℝ) : ℝ :=
  let a := I₀ / (3 * p.activeMass i * p.faradayConst * p.maxConc i)
  ξ0 i + (a / (2 * p.diffCoeff i)) * r ^ 2 + 3 * a * t

/-- Definitional unfolding of `constantCurrentProfile`. -/
theorem constantCurrentProfile_def (p : SPMParams) (ξ0 : Electrode → ℝ) (I₀ : ℝ)
    (i : Electrode) (t r : ℝ) :
    constantCurrentProfile p ξ0 I₀ i t r =
      let a := I₀ / (3 * p.activeMass i * p.faradayConst * p.maxConc i)
      ξ0 i + (a / (2 * p.diffCoeff i)) * r ^ 2 + 3 * a * t := rfl

@[simp, grind =]
theorem constantCurrentProfile_zero_current (p : SPMParams) (ξ0 : Electrode → ℝ)
    (i : Electrode) (t r : ℝ) :
    constantCurrentProfile p ξ0 0 i t r = ξ0 i := by
  simp [constantCurrentProfile_def]

/-- For any `SPMParams`, baseline concentrations `ξ0`, and constant applied cell current `I₀`
such that `constantCurrentProfile p ξ0 I₀` remains in the open Nernst domain `(0, 1)` on
`[0, p.tf] × [0, R_i]`, the spatially and temporally varying parabolic profile solves the full
coupled `IsSPMSolution` PDE and Butler–Volmer system. -/
theorem isSPMSolution_constantCurrent (p : SPMParams) (ξ0 : Electrode → ℝ) (I₀ : ℝ)
    (h_mem : ∀ i, ∀ t ∈ Set.Icc 0 p.tf, ∀ r ∈ Set.Icc 0 (p.radius i),
      constantCurrentProfile p ξ0 I₀ i t r ∈ Set.Ioo (0 : ℝ) 1) :
    let ξ := constantCurrentProfile p ξ0 I₀
    let u : Electrode → ℝ → ℝ := fun i t ↦
      electrodeOverpotential p i (ξ i t (p.radius i)) I₀
    IsSPMSolution p ξ u (fun _ ↦ I₀)
      (fun t ↦ cellVoltage (u .cathode t) (u .anode t) I₀ p.innerResistance) := by
  dsimp only
  let a : Electrode → ℝ := fun i ↦ I₀ / (3 * p.activeMass i * p.faradayConst * p.maxConc i)
  refine ⟨fun i _ _ ↦ 3 * a i, fun i _ r ↦ (a i / p.diffCoeff i) * r,
    ?_, fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ (continuous_const.mul continuous_id).continuousOn,
    fun i t ht r hr ↦ ⟨(h_mem i t ht r hr).1.le, (h_mem i t ht r hr).2.le⟩,
    fun i t ht ↦ h_mem i t ht (p.radius i) ⟨(p.radius_pos i).le, le_rfl⟩,
    ?_, ?_, ?_, fun _ _ _ ↦ mul_zero _, ?_, ?_, fun _ _ ↦ rfl⟩
  · intro i t _
    have hc : Continuous (fun r ↦ constantCurrentProfile p ξ0 I₀ i t r) := by
      simp only [constantCurrentProfile_def]; fun_prop
    exact hc.continuousOn
  · intro i t _ r _
    simpa [constantCurrentProfile_def, a, mul_one] using
      ((hasDerivAt_id t).const_mul (3 * a i)).const_add
        (ξ0 i + (a i / (2 * p.diffCoeff i)) * r ^ 2)
  · intro i t _ r _
    have hd := (((hasDerivAt_pow 2 r).const_mul (a i / (2 * p.diffCoeff i))).const_add
      (ξ0 i)).add_const (3 * a i * t)
    have hEq : (a i / (2 * p.diffCoeff i)) * ((2 : ℕ) * r ^ (2 - 1)) =
        (a i / p.diffCoeff i) * r := by
      have hD := (p.diffCoeff_pos i).ne'; norm_num; field_simp
    rw [hEq] at hd; exact hd
  · intro i _ _ r _
    have hD := (p.diffCoeff_pos i).ne'
    have hd := (hasDerivAt_pow 3 r).const_mul (a i)
    have hEq : a i * ((3 : ℕ) * r ^ (3 - 1)) = r ^ 2 * (3 * a i) := by norm_num; ring
    rw [hEq] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ ↦ ?_)
    dsimp only; field_simp
  · intro i t ht
    have hsurf := h_mem i t ⟨ht.1.le, ht.2.le⟩ (p.radius i) ⟨(p.radius_pos i).le, le_rfl⟩
    rw [butlerVolmerCurrent_electrodeOverpotential p i hsurf I₀]
    have hD := (p.diffCoeff_pos i).ne'; have hρ := (p.density_pos i).ne'
    have hm := (p.activeMass_pos i).ne'; have hF := p.faradayConst_pos.ne'
    have hcm := (p.maxConc_pos i).ne'
    dsimp only [a]; field_simp
  · intro i t ht
    have hsurf := h_mem i t ht (p.radius i) ⟨(p.radius_pos i).le, le_rfl⟩
    exact (butlerVolmer_current_eq_iff p i hsurf _ I₀).mpr rfl

/-- Non-equilibrium constant-current (`icell ≡ 1`) classical parabolic PDE solution of
`IsSPMSolution` on `benchmarkSPMParams` with baseline states of charge $\xi_{0,A} = 1/10$ and
$\xi_{0,C} = 3/4$. -/
theorem benchmarkSPMParams_constantCurrent_isSPMSolution :
    let ξ0 : Electrode → ℝ := fun i ↦ match i with | .anode => 1 / 10 | .cathode => 3 / 4
    let ξ := constantCurrentProfile benchmarkSPMParams ξ0 1
    let u : Electrode → ℝ → ℝ := fun i t ↦
      electrodeOverpotential benchmarkSPMParams i (ξ i t (benchmarkSPMParams.radius i)) 1
    IsSPMSolution benchmarkSPMParams ξ u (fun _ ↦ 1)
      (fun t ↦ cellVoltage (u .cathode t) (u .anode t) 1 benchmarkSPMParams.innerResistance) := by
  refine isSPMSolution_constantCurrent benchmarkSPMParams
    (fun i ↦ match i with | .anode => 1 / 10 | .cathode => 3 / 4) 1 ?_
  intro i t ht r hr
  have htf : benchmarkSPMParams.tf = 60 := rfl
  rw [htf] at ht
  cases i <;>
    · simp only [constantCurrentProfile_def, benchmarkSPMParams, Set.mem_Icc, Set.mem_Ioo]
        at hr ht ⊢
      have hr2 : r ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by nlinarith [hr.1, hr.2]
      have hr0 : 0 ≤ r ^ 2 := sq_nonneg r
      constructor <;> linarith [ht.1, ht.2]

/-- **Radial mass conservation** for any `IsSPMSolution`: differentiating the spherical volume
integral $\int_0^{R_i} r^2 \xi_i(t, r)\,dr$ with respect to time $t \in (0, t_{\mathsf{f}})$
via Leibniz differentiation under the integral sign and the radial Fundamental Theorem of
Calculus yields $\frac{R_i^3}{3 m_i F c_{m,i}} i_{\mathsf{cell}}(t)$. -/
theorem hasDerivAt_sphericalMass_of_isSPMSolution {p : SPMParams}
    {ξ : Electrode → ℝ → ℝ → ℝ} {u : Electrode → ℝ → ℝ} {icell vcell : ℝ → ℝ}
    (hsol : IsSPMSolution p ξ u icell vcell) (i : Electrode) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 p.tf) :
    HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..p.radius i, r ^ 2 * ξ i τ r)
      ((p.radius i) ^ 3 / (3 * p.activeMass i * p.faradayConst * p.maxConc i) * icell t) t := by
  rcases hsol with
    ⟨ξt, ξr, hξ_cont, hξt_cont, hξr_cont, _, _, h_dt, _, h_flux, _, h_outer, h_curr, _⟩
  let a : ℝ := t / 2; let b : ℝ := (t + p.tf) / 2; let s : Set ℝ := Set.Icc a b
  have ha_pos : 0 < a := by dsimp [a]; linarith [ht.1]
  have hb_tf : b < p.tf := by dsimp [b]; linarith [ht.2]
  have ha_lt : a < t := by dsimp [a]; linarith [ht.1]
  have ht_lt : t < b := by dsimp [b]; linarith [ht.2]
  have hs : s ∈ 𝓝 t := Icc_mem_nhds ha_lt ht_lt
  have hs_sub : s ⊆ Set.Ioo 0 p.tf := fun τ hτ ↦ ⟨ha_pos.trans_le hτ.1, hτ.2.trans_lt hb_tf⟩
  have hR_le : 0 ≤ p.radius i := (p.radius_pos i).le
  have hIoc_sub : Ι 0 (p.radius i) ⊆ Set.Icc 0 (p.radius i) := by
    rw [Set.uIoc_of_le hR_le]; exact Set.Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun r ↦ r ^ 2 * ξ i τ r)
        (volume.restrict (Ι 0 (p.radius i))) := by
    filter_upwards [hs] with τ hτ
    exact (((continuousOn_pow 2).mul (hξ_cont i τ (hs_sub hτ))).mono
      hIoc_sub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun r ↦ r ^ 2 * ξ i t r) volume 0 (p.radius i) :=
    ((continuousOn_pow 2).mul (hξ_cont i t ht)).intervalIntegrable_of_Icc hR_le
  have hξt_t_cont : ContinuousOn (ξt i t) (Set.Icc 0 (p.radius i)) :=
    (hξt_cont i).comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun _ hr ↦ ⟨ht, hr⟩
  have hF'_meas : AEStronglyMeasurable (fun r ↦ r ^ 2 * ξt i t r)
      (volume.restrict (Ι 0 (p.radius i))) :=
    (((continuousOn_pow 2).mul hξt_t_cont).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc
  let K : Set (ℝ × ℝ) := s ×ˢ Set.Icc 0 (p.radius i)
  have hK_ne : K.Nonempty := ⟨(t, 0), Set.mk_mem_prod ⟨ha_lt.le, ht_lt.le⟩ ⟨le_rfl, hR_le⟩⟩
  have hK_sub : K ⊆ Set.Ioo 0 p.tf ×ˢ Set.Icc 0 (p.radius i) := fun q hq ↦ ⟨hs_sub hq.1, hq.2⟩
  have h_norm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ‖q.2 ^ 2 * ξt i q.1 q.2‖) K :=
    continuous_norm.comp_continuousOn ((continuousOn_snd.pow 2).mul ((hξt_cont i).mono hK_sub))
  obtain ⟨q₀, _, hq₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne h_norm_cont
  let M : ℝ := ‖q₀.2 ^ 2 * ξt i q₀.1 q₀.2‖
  have h_bound : ∀ᵐ r ∂volume, r ∈ Ι 0 (p.radius i) → ∀ τ ∈ s, ‖r ^ 2 * ξt i τ r‖ ≤ M :=
    Filter.Eventually.of_forall fun _ hr _ hτ ↦ hq₀_max (Set.mk_mem_prod hτ (hIoc_sub hr))
  have h_ne_ae : ∀ᵐ r ∂volume, r ≠ p.radius i := mem_ae_iff.mpr (by simp)
  have h_diff : ∀ᵐ r ∂volume, r ∈ Ι 0 (p.radius i) → ∀ τ ∈ s,
      HasDerivAt (fun τ' ↦ r ^ 2 * ξ i τ' r) (r ^ 2 * ξt i τ r) τ := by
    filter_upwards [h_ne_ae] with r hr_ne hr_mem τ hτ
    rw [Set.uIoc_of_le hR_le] at hr_mem
    exact (h_dt i τ (hs_sub hτ) r ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr_ne⟩).const_mul (r ^ 2)
  have h_leibniz := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have h_flux_cont :
      ContinuousOn (fun ρ ↦ ρ ^ 2 * p.diffCoeff i * ξr i t ρ) (Set.Icc 0 (p.radius i)) :=
    ((continuousOn_pow 2).mul continuousOn_const).mul (hξr_cont i t ht)
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hR_le h_flux_cont (fun r hr ↦ h_flux i t ht r hr) h_leibniz.1
  have h_eq_deriv :
      ∫ r in (0 : ℝ)..p.radius i, r ^ 2 * ξt i t r =
        (p.radius i) ^ 3 / (3 * p.activeMass i * p.faradayConst * p.maxConc i) * icell t := by
    rw [h_ftc, show (0 : ℝ) ^ 2 * p.diffCoeff i * ξr i t 0 = 0 by ring, sub_zero]
    have h_outer_t := h_outer i t ht; have h_curr_t := h_curr i t ⟨ht.1.le, ht.2.le⟩
    have hρ := p.density_pos i; have hR := p.radius_pos i; have hm := p.activeMass_pos i
    have hF := p.faradayConst_pos; have hcm := p.maxConc_pos i
    field_simp at h_outer_t h_curr_t ⊢
    rw [← h_outer_t] at h_curr_t
    have h_cancel :
        p.density i * (p.diffCoeff i * ξr i t (p.radius i) *
          p.maxConc i * 3 * p.activeMass i * p.faradayConst) =
          p.density i * (p.radius i * icell t) := by linarith
    have h_core := mul_left_cancel₀ hρ.ne' h_cancel
    nlinarith [sq_nonneg (p.radius i)]
  simpa [h_eq_deriv] using h_leibniz.2

end

end Papers.arxiv_2404_15797
