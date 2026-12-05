module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Fred Espen Benth, Giulia
   Pucci, "Installation of renewable capacities to meet emission targets and demand under
   uncertainty", arXiv:2407.05774, https://arxiv.org/abs/2407.05774. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Renewable Capacity Expansion Model and Well-Posedness

Formalizes Section 2 (`\label{problem}`) of Agram, Benth, and Pucci (`arXiv:2407.05774`):

* **Multi-dimensional capacity trajectories and costs**: piecewise-constant renewable capacity
  expansions `installedCapacity`, fixed and proportional installation costs `installationCost`,
  and canonical exponential discounting `canonicalProportionalCost`.
* **Dispatch and emissions**: priority renewable generation `renewablePower`, regulated power
  dispatch `regulatedPower` (`\eqref{eq:regulated-production}`), import-penalized emission rate
  `emissionRate` (`\eqref{1.5}`), and accumulated emissions `accumulatedEmissions` (`\eqref{1.4}`).
* **Penalty and chance-constrained formulations**: `costObjective1` (`\label{problem1}`),
  well-posedness via the do-nothing strategy `lemma2_2_problem1_well_defined` (`\label{lemma2.2}`),
  Hölder moment sufficiency `intervalIntegral_pow_le_mul_integral_pow`, `costObjective2`
  (`\label{problem2}`), repaired feasibility under tail-probability continuity
  `problem2_feasible_of_continuous_tail` (`\label{lemma2.4}`), and a deterministic-process
  counterexample `lemma2_4_counterexample` illustrating why tail continuity is required.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2407_05774

/-- Coordinatewise indicator vector `𝟙(ξ > 0)` equal to `1` in coordinate `j` when `0 < ξ j` and
`0` otherwise. -/
def posExpansionIndicator {d : ℕ} (ξ : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if 0 < ξ j then 1 else 0

/-- Unfolding lemma for `posExpansionIndicator`. -/
theorem posExpansionIndicator_def {d : ℕ} (ξ : Fin d → ℝ) :
    posExpansionIndicator ξ = fun j ↦ if 0 < ξ j then 1 else 0 := rfl

/-- Coordinate evaluation of `posExpansionIndicator`. -/
@[simp]
theorem posExpansionIndicator_apply {d : ℕ} (ξ : Fin d → ℝ) (j : Fin d) :
    posExpansionIndicator ξ j = if 0 < ξ j then 1 else 0 := rfl

/-- Each coordinate of `posExpansionIndicator` is non-negative. -/
theorem posExpansionIndicator_nonneg {d : ℕ} (ξ : Fin d → ℝ) (j : Fin d) :
    0 ≤ posExpansionIndicator ξ j := by
  simp only [posExpansionIndicator_apply]
  split_ifs <;> norm_num

/-- Each coordinate of `posExpansionIndicator` is at most `1`. -/
theorem posExpansionIndicator_le_one {d : ℕ} (ξ : Fin d → ℝ) (j : Fin d) :
    posExpansionIndicator ξ j ≤ 1 := by
  simp only [posExpansionIndicator_apply]
  split_ifs <;> norm_num

/-- Canonical exponentially discounted proportional installation cost `K_v(t) = κ_v exp(-ρ t)`. -/
def canonicalProportionalCost {d : ℕ} (κ_v : Fin d → ℝ) (ρ t : ℝ) : Fin d → ℝ :=
  fun j ↦ κ_v j * Real.exp (-ρ * t)

/-- Unfolding lemma for `canonicalProportionalCost`. -/
theorem canonicalProportionalCost_def {d : ℕ} (κ_v : Fin d → ℝ) (ρ t : ℝ) :
    canonicalProportionalCost κ_v ρ t = fun j ↦ κ_v j * Real.exp (-ρ * t) := rfl

/-- Coordinate evaluation of `canonicalProportionalCost`. -/
@[simp]
theorem canonicalProportionalCost_apply {d : ℕ} (κ_v : Fin d → ℝ) (ρ t : ℝ) (j : Fin d) :
    canonicalProportionalCost κ_v ρ t j = κ_v j * Real.exp (-ρ * t) := rfl

/-- Piecewise-constant installed renewable capacity `C_R(t) = C_R(0⁻) + ∑_{i : t_i ≤ t} ξ_i`. -/
def installedCapacity {d N : ℕ} (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun j ↦ C0 j + ∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ t), caps i j

/-- Unfolding lemma for `installedCapacity`. -/
theorem installedCapacity_def {d N : ℕ} (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (t : ℝ) :
    installedCapacity C0 times caps t =
      fun j ↦ C0 j + ∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ t), caps i j := rfl

/-- Coordinate evaluation of `installedCapacity`. -/
@[simp]
theorem installedCapacity_apply {d N : ℕ} (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (t : ℝ) (j : Fin d) :
    installedCapacity C0 times caps t j =
      C0 j + ∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ t), caps i j := rfl

/-- With zero interventions (`N = 0`), installed capacity stays identically equal to `C0`. -/
@[simp]
theorem installedCapacity_zero_interventions {d : ℕ} (C0 : Fin d → ℝ) (times : Fin 0 → ℝ)
    (caps : Fin 0 → Fin d → ℝ) (t : ℝ) :
    installedCapacity C0 times caps t = C0 := by
  ext j
  simp

/-- Installed capacity is non-negative when initial capacity and all expansions are non-negative. -/
theorem installedCapacity_nonneg {d N : ℕ} {C0 : Fin d → ℝ} {times : Fin N → ℝ}
    {caps : Fin N → Fin d → ℝ} (hC0 : ∀ j, 0 ≤ C0 j) (hcaps : ∀ i j, 0 ≤ caps i j)
    (t : ℝ) (j : Fin d) : 0 ≤ installedCapacity C0 times caps t j := by
  rw [installedCapacity_apply]
  exact add_nonneg (hC0 j) (Finset.sum_nonneg fun i _ ↦ hcaps i j)

/-- Installed capacity is coordinatewise non-decreasing in time when all expansions are
non-negative. -/
theorem installedCapacity_monotone {d N : ℕ} (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    {caps : Fin N → Fin d → ℝ} (hcaps : ∀ i j, 0 ≤ caps i j) {s t : ℝ} (hst : s ≤ t)
    (j : Fin d) : installedCapacity C0 times caps s j ≤ installedCapacity C0 times caps t j := by
  simp only [installedCapacity_apply, add_le_add_iff_left]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hcaps i j)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hst

/-- Cumulative fixed and proportional installation cost up to time `t`. -/
def installationCost {d N : ℕ} (K_f K_v : ℝ → Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ t),
    ((∑ j, K_f (times i) j * posExpansionIndicator (caps i) j) +
      ∑ j, K_v (times i) j * caps i j)

/-- Unfolding lemma for `installationCost`. -/
theorem installationCost_def {d N : ℕ} (K_f K_v : ℝ → Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (t : ℝ) :
    installationCost K_f K_v times caps t =
      ∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ t),
        ((∑ j, K_f (times i) j * posExpansionIndicator (caps i) j) +
          ∑ j, K_v (times i) j * caps i j) := rfl

/-- With zero interventions (`N = 0`), cumulative installation cost is `0`. -/
@[simp]
theorem installationCost_zero_interventions {d : ℕ} (K_f K_v : ℝ → Fin d → ℝ)
    (times : Fin 0 → ℝ) (caps : Fin 0 → Fin d → ℝ) (t : ℝ) :
    installationCost K_f K_v times caps t = 0 := by
  simp [installationCost_def]

/-- Cumulative installation cost is non-negative when unit costs and expansions are non-negative. -/
theorem installationCost_nonneg {d N : ℕ} {K_f K_v : ℝ → Fin d → ℝ} {times : Fin N → ℝ}
    {caps : Fin N → Fin d → ℝ} (hKf : ∀ s j, 0 ≤ K_f s j) (hKv : ∀ s j, 0 ≤ K_v s j)
    (hcaps : ∀ i j, 0 ≤ caps i j) (t : ℝ) : 0 ≤ installationCost K_f K_v times caps t := by
  rw [installationCost_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hKf (times i) j) (posExpansionIndicator_nonneg (caps i) j)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKv (times i) j) (hcaps i j)

/-- Variable renewable power production `P_R(s) = C_R(s)ᵀ V(s)` at time `s`. -/
def renewablePower {d : ℕ} (C_R V : ℝ → Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ j, C_R s j * V s j

/-- Unfolding lemma for `renewablePower`. -/
theorem renewablePower_def {d : ℕ} (C_R V : ℝ → Fin d → ℝ) (s : ℝ) :
    renewablePower C_R V s = ∑ j, C_R s j * V s j := rfl

/-- Renewable power is non-negative when capacities and capacity factors are non-negative. -/
theorem renewablePower_nonneg {d : ℕ} {C_R V : ℝ → Fin d → ℝ} {s : ℝ} (hC : ∀ j, 0 ≤ C_R s j)
    (hV : ∀ j, 0 ≤ V s j) : 0 ≤ renewablePower C_R V s :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j) (hV j)

/-- When capacity factors lie in `[0, 1]`, renewable power is bounded by total installed
capacity. -/
theorem renewablePower_le_sum {d : ℕ} {C_R V : ℝ → Fin d → ℝ} {s : ℝ} (hC : ∀ j, 0 ≤ C_R s j)
    (hV : ∀ j, V s j ≤ 1) : renewablePower C_R V s ≤ ∑ j, C_R s j :=
  Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hC j) (hV j)

/-- Regulated ("fossil") power dispatch `P_F(x)` (`\eqref{eq:regulated-production}`): `0` for
`x ≤ 0`, `x` for `0 < x ≤ C_F`, and `C_F` for `x > C_F`. -/
def regulatedPower (C_F x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ C_F then x else C_F

/-- Unfolding lemma for `regulatedPower`. -/
theorem regulatedPower_def (C_F x : ℝ) :
    regulatedPower C_F x = if x ≤ 0 then 0 else if x ≤ C_F then x else C_F := rfl

/-- Regulated power is `0` whenever residual demand `x ≤ 0`. -/
theorem regulatedPower_of_nonpos (C_F : ℝ) {x : ℝ} (hx : x ≤ 0) : regulatedPower C_F x = 0 := by
  rw [regulatedPower_def]
  split_ifs
  rfl

/-- Regulated power equals `x` when `0 < x ≤ C_F`. -/
theorem regulatedPower_of_mem_Ioc {C_F x : ℝ} (hx0 : 0 < x) (hxC : x ≤ C_F) :
    regulatedPower C_F x = x := by
  rw [regulatedPower_def]
  split_ifs <;> linarith

/-- Regulated power saturates at `C_F` when `C_F < x`. -/
theorem regulatedPower_of_gt {C_F x : ℝ} (hC : 0 ≤ C_F) (hxC : C_F < x) :
    regulatedPower C_F x = C_F := by
  rw [regulatedPower_def]
  split_ifs <;> linarith

/-- Regulated power is non-negative whenever `0 ≤ C_F`. -/
theorem regulatedPower_nonneg {C_F : ℝ} (hC : 0 ≤ C_F) (x : ℝ) : 0 ≤ regulatedPower C_F x := by
  rw [regulatedPower_def]
  split_ifs with hx0 hxC
  · exact le_rfl
  · exact le_of_lt (not_le.mp hx0)
  · exact hC

/-- Regulated power never exceeds the maximum regulated capacity `C_F` when `0 ≤ C_F`. -/
theorem regulatedPower_le_cap {C_F : ℝ} (hC : 0 ≤ C_F) (x : ℝ) : regulatedPower C_F x ≤ C_F := by
  rw [regulatedPower_def]
  split_ifs with hx0 hxC
  · exact hC
  · exact hxC
  · exact le_rfl

/-- Regulated power equals `max 0 (min x C_F)` whenever `0 ≤ C_F`. -/
theorem regulatedPower_eq_max_min {C_F : ℝ} (hC : 0 ≤ C_F) (x : ℝ) :
    regulatedPower C_F x = max 0 (min x C_F) := by
  rw [regulatedPower_def]
  split_ifs with hx0 hxC
  · have hmin : min x C_F = x := min_eq_left (hx0.trans hC)
    rw [hmin, max_eq_left hx0]
  · push Not at hx0
    rw [min_eq_left hxC, max_eq_right hx0.le]
  · push Not at hxC
    rw [min_eq_right hxC.le, max_eq_right hC]

/-- General emission rate function `ℰ(x)` (`\eqref{1.5}`) combining domestic fossil emission
rate `e_F` and import emission factor `e_I`. -/
def emissionRate (e_F e_I C_F x : ℝ) : ℝ :=
  if x < 0 then 0 else if x < C_F then e_F * x else e_I * (x - C_F) + e_F * C_F

/-- Unfolding lemma for `emissionRate`. -/
theorem emissionRate_def (e_F e_I C_F x : ℝ) :
    emissionRate e_F e_I C_F x =
      if x < 0 then 0 else if x < C_F then e_F * x else e_I * (x - C_F) + e_F * C_F := rfl

/-- When import emissions are zero (`e_I = 0`) and `0 ≤ C_F`, `emissionRate` coincides with
`e_F * regulatedPower C_F x` (`\eqref{1.4}`). -/
@[simp]
theorem emissionRate_import_zero (e_F : ℝ) {C_F : ℝ} (hC : 0 ≤ C_F) (x : ℝ) :
    emissionRate e_F 0 C_F x = e_F * regulatedPower C_F x := by
  rw [emissionRate_def, regulatedPower_def]
  by_cases hx0 : x < 0
  · simp [hx0, hx0.le]
  · have hxle : 0 ≤ x := not_lt.mp hx0
    by_cases hxC : x < C_F
    · rcases lt_or_eq_of_le hxle with hpos | rfl
      · simp [hx0, hxC, not_le.mpr hpos, hxC.le]
      · simp [hxC]
    · have hxge : C_F ≤ x := not_lt.mp hxC
      rcases lt_or_eq_of_le hxge with hgt | rfl
      · simp [hx0, hxC, not_le.mpr (hC.trans_lt hgt), not_le.mpr hgt]
      · simp
        split_ifs with h0
        · have : C_F = 0 := le_antisymm h0 hC
          subst this
          ring
        · ring

/-- `emissionRate` is non-negative when `0 ≤ e_F`, `0 ≤ e_I`, and `0 ≤ C_F`. -/
theorem emissionRate_nonneg {e_F e_I C_F : ℝ} (heF : 0 ≤ e_F) (heI : 0 ≤ e_I) (hC : 0 ≤ C_F)
    (x : ℝ) : 0 ≤ emissionRate e_F e_I C_F x := by
  rw [emissionRate_def]
  split_ifs with hx0 hxC
  · exact le_rfl
  · exact mul_nonneg heF (not_lt.mp hx0)
  · exact add_nonneg (mul_nonneg heI (sub_nonneg.mpr (not_lt.mp hxC))) (mul_nonneg heF hC)

/-- `emissionRate` grows at most linearly in `|x|` when `0 ≤ e_F` and `0 ≤ C_F`. -/
theorem emissionRate_le_linear {e_F e_I C_F : ℝ} (heF : 0 ≤ e_F) (hC : 0 ≤ C_F)
    (x : ℝ) : emissionRate e_F e_I C_F x ≤ max e_F e_I * |x| := by
  rw [emissionRate_def]
  split_ifs with hx0 hxC
  · exact mul_nonneg (le_max_of_le_left heF) (abs_nonneg x)
  · have hxNonneg : 0 ≤ x := not_lt.mp hx0
    rw [abs_of_nonneg hxNonneg]
    exact mul_le_mul_of_nonneg_right (le_max_left e_F e_I) hxNonneg
  · have hxGe : C_F ≤ x := not_lt.mp hxC
    have hxNonneg : 0 ≤ x := hC.trans hxGe
    rw [abs_of_nonneg hxNonneg]
    calc
      e_I * (x - C_F) + e_F * C_F ≤ max e_F e_I * (x - C_F) + max e_F e_I * C_F :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right e_F e_I) (sub_nonneg.mpr hxGe))
          (mul_le_mul_of_nonneg_right (le_max_left e_F e_I) hC)
      _ = max e_F e_I * x := by ring

/-- Total accumulated emissions `E(t) = ∫_0^t ℰ(D(s) - P_R(s)) ds` up to time `t`
(`\eqref{1.4}`–`\eqref{1.5}`). -/
def accumulatedEmissions {Ω : Type*} (e_F e_I C_F : ℝ) (D P_R : ℝ → Ω → ℝ) (t : ℝ)
    (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, emissionRate e_F e_I C_F (D s ω - P_R s ω)

/-- Unfolding lemma for `accumulatedEmissions`. -/
theorem accumulatedEmissions_def {Ω : Type*} (e_F e_I C_F : ℝ) (D P_R : ℝ → Ω → ℝ) (t : ℝ)
    (ω : Ω) :
    accumulatedEmissions e_F e_I C_F D P_R t ω =
      ∫ s in (0 : ℝ)..t, emissionRate e_F e_I C_F (D s ω - P_R s ω) := rfl

/-- Accumulated emissions at `t = 0` are `0`. -/
@[simp]
theorem accumulatedEmissions_zero {Ω : Type*} (e_F e_I C_F : ℝ) (D P_R : ℝ → Ω → ℝ) (ω : Ω) :
    accumulatedEmissions e_F e_I C_F D P_R 0 ω = 0 := by
  simp [accumulatedEmissions_def]

/-- Accumulated emissions are non-negative over `[0, t]` (`0 ≤ t`) when emission factors and
maximum regulated capacity are non-negative. -/
theorem accumulatedEmissions_nonneg {Ω : Type*} {e_F e_I C_F t : ℝ} (heF : 0 ≤ e_F)
    (heI : 0 ≤ e_I) (hC : 0 ≤ C_F) (ht : 0 ≤ t) (D P_R : ℝ → Ω → ℝ) (ω : Ω) :
    0 ≤ accumulatedEmissions e_F e_I C_F D P_R t ω := by
  rw [accumulatedEmissions_def]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ emissionRate_nonneg heF heI hC _

/-- Deterministic admissibility predicate for a finite sequence of `N` intervention times and
capacity expansions over horizon `[0, T]`. -/
def AdmissibleSchedule (d N : ℕ) (T : ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) : Prop :=
  StrictMono times ∧ (∀ i, 0 < times i ∧ times i < T) ∧ (∀ i j, 0 ≤ caps i j)

/-- Characterization of `AdmissibleSchedule`. -/
@[simp]
theorem admissibleSchedule_iff {d N : ℕ} {T : ℝ} {times : Fin N → ℝ}
    {caps : Fin N → Fin d → ℝ} :
    AdmissibleSchedule d N T times caps ↔
      StrictMono times ∧ (∀ i, 0 < times i ∧ times i < T) ∧ (∀ i j, 0 ≤ caps i j) := Iff.rfl

/-- The empty schedule (`N = 0`) is always admissible. -/
theorem admissibleSchedule_zero (d : ℕ) (T : ℝ) (times : Fin 0 → ℝ)
    (caps : Fin 0 → Fin d → ℝ) : AdmissibleSchedule d 0 T times caps := by
  refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Objective functional `J(C_R)` for the penalty-based minimization problem (`\label{problem1}`):
expected sum of installation costs, operational integral `∫_0^T f(C_R(t)) dt`, and terminal
emission penalty `g(E(T))`. -/
def costObjective1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d N : ℕ}
    (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (g : ℝ → ℝ) (e_F C_F : ℝ)
    (D : ℝ → Ω → ℝ) (V : ℝ → Ω → Fin d → ℝ) (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (T : ℝ) : ℝ :=
  ∫ ω, (installationCost K_f K_v times caps T +
    (∫ t in (0 : ℝ)..T, f (installedCapacity C0 times caps t)) +
    g (accumulatedEmissions e_F 0 C_F D
      (fun s ω' ↦ renewablePower (installedCapacity C0 times caps) (fun r ↦ V r ω') s) T ω)) ∂μ

/-- Unfolding lemma for `costObjective1`. -/
theorem costObjective1_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d N : ℕ}
    (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (g : ℝ → ℝ) (e_F C_F : ℝ)
    (D : ℝ → Ω → ℝ) (V : ℝ → Ω → Fin d → ℝ) (C0 : Fin d → ℝ) (times : Fin N → ℝ)
    (caps : Fin N → Fin d → ℝ) (T : ℝ) :
    costObjective1 μ K_f K_v f g e_F C_F D V C0 times caps T =
      ∫ ω, (installationCost K_f K_v times caps T +
        (∫ t in (0 : ℝ)..T, f (installedCapacity C0 times caps t)) +
        g (accumulatedEmissions e_F 0 C_F D
          (fun s ω' ↦ renewablePower (installedCapacity C0 times caps) (fun r ↦ V r ω') s)
          T ω)) ∂μ := rfl

/-- Evaluation of `costObjective1` at the do-nothing strategy (`N = 0`, `C_R(t) ≡ C0`). -/
theorem costObjective1_doNothing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (g : ℝ → ℝ) (e_F C_F : ℝ) (D : ℝ → Ω → ℝ) (V : ℝ → Ω → Fin d → ℝ) (C0 : Fin d → ℝ)
    (times : Fin 0 → ℝ) (caps : Fin 0 → Fin d → ℝ) (T : ℝ)
    (hint : Integrable (fun ω ↦ g (accumulatedEmissions e_F 0 C_F D
      (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω)) μ) :
    costObjective1 μ K_f K_v f g e_F C_F D V C0 times caps T =
      f C0 * T + ∫ ω, g (accumulatedEmissions e_F 0 C_F D
        (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω) ∂μ := by
  have hcap : installedCapacity C0 times caps = fun _ ↦ C0 :=
    funext fun t ↦ installedCapacity_zero_interventions C0 times caps t
  rw [costObjective1_def, hcap]
  simp only [installationCost_zero_interventions, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, zero_add]
  have hconst : Integrable (fun _ : Ω ↦ T * f C0) μ := integrable_const (T * f C0)
  rw [integral_add hconst hint, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- The set of achievable objective values in Problem 1 (`\label{problem1}`) over all finite
admissible capacity expansion schedules. -/
def problem1ObjectiveSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (g : ℝ → ℝ) (e_F C_F : ℝ)
    (D : ℝ → Ω → ℝ) (V : ℝ → Ω → Fin d → ℝ) (C0 : Fin d → ℝ) (T : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (N : ℕ) (times : Fin N → ℝ) (caps : Fin N → Fin d → ℝ),
    AdmissibleSchedule d N T times caps ∧
    v = costObjective1 μ K_f K_v f g e_F C_F D V C0 times caps T}

/-- **Lemma 2.2 (`\label{lemma2.2}`)** — Well-posedness of Problem 1 (`\label{problem1}`):
under (i) `0 ≤ f(C_R(0)) < K'`, (ii) `g : ℝ₊ → ℝ₊` with polynomial growth `g(x) ≤ K(1 + x^k)`,
and (iii) finite `k`-th moment of baseline accumulated emissions `E₀(T)`, the infimum objective
value is finite and non-negative (`0 ≤ inf J ≤ K' * T + K * (1 + 𝔼[E₀(T)^k])`). -/
theorem lemma2_2_problem1_well_defined {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d k : ℕ} {K_f K_v : ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {g : ℝ → ℝ} {e_F C_F T K' K : ℝ}
    {D : ℝ → Ω → ℝ} {V : ℝ → Ω → Fin d → ℝ} {C0 : Fin d → ℝ}
    (hT : 0 ≤ T) (heF : 0 ≤ e_F) (hC : 0 ≤ C_F) (hC0 : ∀ j, 0 ≤ C0 j)
    (hKf : ∀ s j, 0 ≤ K_f s j) (hKv : ∀ s j, 0 ≤ K_v s j)
    (hf_nonneg : ∀ x, (∀ j, 0 ≤ x j) → 0 ≤ f x)
    (hg_nonneg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hf0 : f C0 < K')
    (hg_poly : ∀ x, 0 ≤ x → g x ≤ K * (1 + x ^ k))
    (hg0_meas : AEStronglyMeasurable (fun ω ↦ g (accumulatedEmissions e_F 0 C_F D
      (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω)) μ)
    (hE0_mom : Integrable (fun ω ↦ (accumulatedEmissions e_F 0 C_F D
      (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω) ^ k) μ) :
    let S := problem1ObjectiveSet μ K_f K_v f g e_F C_F D V C0 T
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ sInf S ∧
      sInf S ≤ K' * T + K * (1 + ∫ ω, (accumulatedEmissions e_F 0 C_F D
        (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω) ^ k ∂μ) := by
  intro S
  let E0 : Ω → ℝ := fun ω ↦ accumulatedEmissions e_F 0 C_F D
    (fun s ω' ↦ renewablePower (fun _ ↦ C0) (fun r ↦ V r ω') s) T ω
  have hE0_nonneg : ∀ ω, 0 ≤ E0 ω := fun ω ↦
    accumulatedEmissions_nonneg heF le_rfl hC hT _ _ ω
  have hg_dom : ∀ ω, ‖g (E0 ω)‖ ≤ K * (1 + (E0 ω) ^ k) := by
    intro ω
    rw [Real.norm_of_nonneg (hg_nonneg (E0 ω) (hE0_nonneg ω))]
    exact hg_poly (E0 ω) (hE0_nonneg ω)
  have hint_dom : Integrable (fun ω ↦ K * (1 + (E0 ω) ^ k)) μ :=
    ((integrable_const (1 : ℝ)).add hE0_mom).const_mul K
  have hg_int : Integrable (fun ω ↦ g (E0 ω)) μ := hint_dom.mono' hg0_meas (ae_of_all μ hg_dom)
  let t0 : Fin 0 → ℝ := Fin.elim0
  let c0 : Fin 0 → Fin d → ℝ := Fin.elim0
  have hmem0 : costObjective1 μ K_f K_v f g e_F C_F D V C0 t0 c0 T ∈ S :=
    ⟨0, t0, c0, admissibleSchedule_zero d T t0 c0, rfl⟩
  have hS_nonempty : S.Nonempty := ⟨_, hmem0⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro v ⟨N, times, caps, hadm, rfl⟩
    refine integral_nonneg fun ω ↦ add_nonneg (add_nonneg ?_ ?_) ?_
    · exact installationCost_nonneg hKf hKv hadm.2.2 T
    · refine intervalIntegral.integral_nonneg hT fun t _ ↦ hf_nonneg _ ?_
      exact fun j ↦ installedCapacity_nonneg hC0 hadm.2.2 t j
    · exact hg_nonneg _ (accumulatedEmissions_nonneg heF le_rfl hC hT _ _ ω)
  have hInf_nonneg : 0 ≤ sInf S := by
    refine le_csInf hS_nonempty ?_
    intro b hb
    rcases hb with ⟨N, times, caps, hadm, rfl⟩
    refine integral_nonneg fun ω ↦ add_nonneg (add_nonneg ?_ ?_) ?_
    · exact installationCost_nonneg hKf hKv hadm.2.2 T
    · refine intervalIntegral.integral_nonneg hT fun t _ ↦ hf_nonneg _ ?_
      exact fun j ↦ installedCapacity_nonneg hC0 hadm.2.2 t j
    · exact hg_nonneg _ (accumulatedEmissions_nonneg heF le_rfl hC hT _ _ ω)
  have hInf_le : sInf S ≤ K' * T + K * (1 + ∫ ω, (E0 ω) ^ k ∂μ) := by
    refine (csInf_le hS_bdd hmem0).trans ?_
    rw [costObjective1_doNothing μ K_f K_v f g e_F C_F D V C0 t0 c0 T hg_int]
    have hint_g_le : ∫ ω, g (E0 ω) ∂μ ≤ K * (1 + ∫ ω, (E0 ω) ^ k ∂μ) := by
      have hE0_mom' : Integrable (fun ω ↦ (E0 ω) ^ k) μ := hE0_mom
      calc
        ∫ ω, g (E0 ω) ∂μ ≤ ∫ ω, K * (1 + (E0 ω) ^ k) ∂μ :=
          integral_mono hg_int hint_dom fun ω ↦ hg_poly (E0 ω) (hE0_nonneg ω)
        _ = K * ∫ ω, (1 + (E0 ω) ^ k) ∂μ := integral_const_mul K _
        _ = K * (1 + ∫ ω, (E0 ω) ^ k ∂μ) := by
          rw [integral_add (integrable_const (1 : ℝ)) hE0_mom', integral_const]
          simp
    exact add_le_add (mul_le_mul_of_nonneg_right hf0.le hT) hint_g_le
  exact ⟨hS_nonempty, hS_bdd, hInf_nonneg, hInf_le⟩

/-- **Hölder moment bound on `[0, T]` (`lines 233–237`)**: for `0 ≤ T`, `1 ≤ k`, and a
non-negative integrable function `h` on `[0, T]` with integrable `k`-th power,
`(∫ s in 0..T, h s)^k ≤ T^(k - 1) * ∫ s in 0..T, (h s)^k`. -/
theorem intervalIntegral_pow_le_mul_integral_pow {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh_nonneg : ∀ s ∈ Ioc 0 T, 0 ≤ h s)
    (hh_int : IntervalIntegrable h volume 0 T)
    (hhk_int : IntervalIntegrable (fun s ↦ (h s) ^ k) volume 0 T) :
    (∫ s in (0 : ℝ)..T, h s) ^ k ≤ T ^ (k - 1) * ∫ s in (0 : ℝ)..T, (h s) ^ k := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k) :=
      convexOn_pow k
    have hmem : ∀ s ∈ Ioc (0 : ℝ) T, h s ∈ Ici (0 : ℝ) := fun s hs ↦ hh_nonneg s hs
    have hvol_ne0 : volume (Ioc (0 : ℝ) T) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hTpos).ne'
    have hvol_top : volume (Ioc (0 : ℝ) T) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have hjen := hconv.map_set_average_le (continuousOn_pow k) isClosed_Ici
      hvol_ne0 hvol_top (ae_restrict_of_forall_mem measurableSet_Ioc hmem)
      hh_int.1 hhk_int.1
    rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioc_of_le hTpos.le, sub_zero,
      smul_eq_mul, smul_eq_mul] at hjen
    rw [intervalIntegral.integral_of_le hTpos.le, intervalIntegral.integral_of_le hTpos.le]
    have hmul := mul_le_mul_of_nonneg_left hjen (pow_nonneg hTpos.le k)
    have hlhs : T ^ k * (T⁻¹ * ∫ s in Ioc (0 : ℝ) T, h s) ^ k =
        (∫ s in Ioc (0 : ℝ) T, h s) ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hTpos.ne', one_pow, one_mul]
    have hrhs : T ^ k * (T⁻¹ * ∫ s in Ioc (0 : ℝ) T, (h s) ^ k) =
        T ^ (k - 1) * ∫ s in Ioc (0 : ℝ) T, (h s) ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ']
      field_simp [hTpos.ne']
    linarith

/-- Objective functional `J(C_R)` for the probabilistically constrained minimization problem
(`\label{problem2}`): expected sum of installation costs and operational integral
`∫_0^T f(C_R(t)) dt`. -/
def costObjective2 {d N : ℕ} (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (C0 : Fin d → ℝ) (times : Fin N → ℝ) (caps : Fin N → Fin d → ℝ) (T : ℝ) : ℝ :=
  installationCost K_f K_v times caps T +
    ∫ t in (0 : ℝ)..T, f (installedCapacity C0 times caps t)

/-- Unfolding lemma for `costObjective2`. -/
theorem costObjective2_def {d N : ℕ} (K_f K_v : ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (C0 : Fin d → ℝ) (times : Fin N → ℝ) (caps : Fin N → Fin d → ℝ) (T : ℝ) :
    costObjective2 K_f K_v f C0 times caps T =
      installationCost K_f K_v times caps T +
        ∫ t in (0 : ℝ)..T, f (installedCapacity C0 times caps t) := rfl

/-- Integral functional `I(ξ)` used in the feasibility proof of Problem 2 (`\label{lemma2.4}`,
line 278): `I(ξ) = ∫_0^T min(max(D(s) - ξ V(s), 0), C_F) ds`. -/
def uniformExpansionIntegral {Ω : Type*} (C_F T : ℝ) (D V : ℝ → Ω → ℝ) (ξ : ℝ)
    (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..T, regulatedPower C_F (D s ω - ξ * V s ω)

/-- Unfolding lemma for `uniformExpansionIntegral`. -/
theorem uniformExpansionIntegral_def {Ω : Type*} (C_F T : ℝ) (D V : ℝ → Ω → ℝ) (ξ : ℝ)
    (ω : Ω) :
    uniformExpansionIntegral C_F T D V ξ ω =
      ∫ s in (0 : ℝ)..T, regulatedPower C_F (D s ω - ξ * V s ω) := rfl

/-- At `ξ = 0` with `0 ≤ D(s, ω)` and `0 ≤ C_F`, `uniformExpansionIntegral` equals
`∫_0^T min(D(s), C_F) ds`. -/
theorem uniformExpansionIntegral_zero {Ω : Type*} {C_F T : ℝ} (hC : 0 ≤ C_F)
    (D V : ℝ → Ω → ℝ) (hD : ∀ s ω, 0 ≤ D s ω) (ω : Ω) :
    uniformExpansionIntegral C_F T D V 0 ω = ∫ s in (0 : ℝ)..T, min (D s ω) C_F := by
  rw [uniformExpansionIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [zero_mul, sub_zero]
  rw [regulatedPower_eq_max_min hC, max_eq_right (le_min (hD s ω) hC)]

/-- **Repaired Lemma 2.4 (`\label{lemma2.4}`)** — Feasibility of Problem 2 (`\label{problem2}`):
when `0 < e_F`, `0 < L`, `0 < ε`, `0 ≤ C_F`, `0 ≤ D(s, ω)`,
`ε < ℙ(e_F ∫_0^T min(D(s), C_F) ds ≥ L)` (`\eqref{cond2}`), and the tail exceedance map
`ξ ↦ ℙ(I(ξ) ≥ L / e_F)` is continuous on `[0, ∞)` and tends to `0` as `ξ → ∞` (which holds
when `I(ξ)` has an atomless distribution at `L / e_F` and `V(s) > 0` a.e.), there exists a
strictly positive uniform capacity expansion `ξ > 0` achieving `ℙ(e_F I(ξ) ≥ L) = ε`. -/
theorem problem2_feasible_of_continuous_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C_F T e_F L ε : ℝ} {D V : ℝ → Ω → ℝ}
    (heF : 0 < e_F) (hε : 0 < ε) (hC : 0 ≤ C_F)
    (hD : ∀ s ω, 0 ≤ D s ω)
    (hcond2 : ε < μ.real {ω | L ≤ e_F * ∫ s in (0 : ℝ)..T, min (D s ω) C_F})
    (hcont : ContinuousOn (fun ξ ↦ μ.real {ω | L / e_F ≤ uniformExpansionIntegral C_F T D V ξ ω})
      (Ici 0))
    (htend : Tendsto (fun ξ ↦ μ.real {ω | L / e_F ≤ uniformExpansionIntegral C_F T D V ξ ω})
      atTop (𝓝 0)) :
    ∃ ξ > 0, μ.real {ω | L ≤ e_F * uniformExpansionIntegral C_F T D V ξ ω} = ε := by
  let φ : ℝ → ℝ := fun ξ ↦ μ.real {ω | L / e_F ≤ uniformExpansionIntegral C_F T D V ξ ω}
  have hφ0 : ε < φ 0 := by
    have heq : {ω | L / e_F ≤ uniformExpansionIntegral C_F T D V 0 ω} =
        {ω | L ≤ e_F * ∫ s in (0 : ℝ)..T, min (D s ω) C_F} := by
      ext ω
      simp only [mem_ofPred_eq, uniformExpansionIntegral_zero hC D V hD ω]
      exact div_le_iff₀' heF
    dsimp only [φ]
    rwa [heq]
  have hev : ∀ᶠ ξ in atTop, φ ξ < ε := htend.eventually (gt_mem_nhds hε)
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let B := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hφB : φ B < ε := hM B (le_max_left M 1)
  have hcont_Icc : ContinuousOn φ (Icc 0 B) := hcont.mono Icc_subset_Ici_self
  have hmem_Icc : ε ∈ Icc (φ B) (φ 0) := ⟨hφB.le, hφ0.le⟩
  obtain ⟨ξ, hξ_mem, hφξ⟩ := intermediate_value_Icc' hB_pos.le hcont_Icc hmem_Icc
  have hξ_pos : 0 < ξ := by
    refine lt_of_le_of_ne hξ_mem.1 ?_
    intro hzero
    subst hzero
    linarith
  refine ⟨ξ, hξ_pos, ?_⟩
  have heq_set : {ω | L ≤ e_F * uniformExpansionIntegral C_F T D V ξ ω} =
      {ω | L / e_F ≤ uniformExpansionIntegral C_F T D V ξ ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact (div_le_iff₀' heF).symm
  rw [heq_set]
  exact hφξ

/-- **Counterexample to unguarded Lemma 2.4 (`\label{lemma2.4}`, lines 261–281)**: on the standard
one-point probability space `(Unit, Measure.dirac ())` with deterministic predictable demand
`D(s) ≡ 10`, capacity factor `V(s) ≡ 1`, `C_F = 10`, `e_F = 1`, `T = 1`, target `L = 5`, and
threshold `ε = 1 / 2`, condition `\eqref{cond2}` (`1 > 1 / 2`) holds, yet for every admissible
schedule `(times, caps)`, `ℙ(E(T) ≥ L) ∈ {0, 1}`, so no feasible schedule achieves
`ℙ(E(T) ≥ L) = 1 / 2`. -/
theorem lemma2_4_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let D : ℝ → Unit → ℝ := fun _ _ ↦ 10
    let V : ℝ → Unit → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let C_F : ℝ := 10
    let e_F : ℝ := 1
    let T : ℝ := 1
    let L : ℝ := 5
    let ε : ℝ := 1 / 2
    (ε < μ.real {ω | L ≤ e_F * ∫ s in (0 : ℝ)..T, min (D s ω) C_F}) ∧
      (∀ (N : ℕ) (times : Fin N → ℝ) (caps : Fin N → Fin 1 → ℝ),
        μ.real {ω | L ≤ accumulatedEmissions e_F 0 C_F D
          (fun s ω' ↦ renewablePower (installedCapacity (fun _ ↦ 0) times caps)
            (fun r ↦ V r ω') s) T ω} ≠ ε) := by
  intro μ D V C_F e_F T L ε
  constructor
  · have hset : {ω : Unit | L ≤ e_F * ∫ s in (0 : ℝ)..T, min (D s ω) C_F} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, D, C_F, T, e_F, L]
      norm_num
    rw [hset]
    simp only [probReal_univ, ε]
    norm_num
  · intro N times caps
    let E_val := accumulatedEmissions e_F 0 C_F D
      (fun s ω' ↦ renewablePower (installedCapacity (fun _ ↦ 0) times caps)
        (fun r ↦ V r ω') s) T ()
    by_cases hL : L ≤ E_val
    · have hset : {ω : Unit | L ≤ accumulatedEmissions e_F 0 C_F D
          (fun s ω' ↦ renewablePower (installedCapacity (fun _ ↦ 0) times caps)
            (fun r ↦ V r ω') s) T ω} = univ := by
        ext ⟨⟩
        simpa [E_val] using hL
      rw [hset]
      simp only [probReal_univ, ε]
      norm_num
    · have hset : {ω : Unit | L ≤ accumulatedEmissions e_F 0 C_F D
          (fun s ω' ↦ renewablePower (installedCapacity (fun _ ↦ 0) times caps)
            (fun r ↦ V r ω') s) T ω} = ∅ := by
        ext ⟨⟩
        simpa [E_val] using hL
      rw [hset]
      simp only [measureReal_empty, ε]
      norm_num

end Papers.arxiv_2407_05774
