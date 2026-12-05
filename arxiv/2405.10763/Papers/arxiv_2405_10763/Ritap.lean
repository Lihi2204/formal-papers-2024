module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sort

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Frank-Wolfe TAP Subproblem and RITAP Integer Projection

This module formalizes the Frank-Wolfe linearized subproblem, step-size schedule, and duality
lower bound for the continuous Traffic Assignment Problem (TAP), together with the two integer
projection procedures of the Relaxed ITAP (RITAP) solver, from Section 2.4 and Appendix E of
Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`):

- **Frank-Wolfe Linearized Subproblem and Lower Bound**:
  - First-order linearized congestion energy (`fwLinearizedEnergy`), convex combination step update
    (`fwStepUpdate`, `fwStepUpdate_feasible`), and the two-phase step-size schedule
    (`fwStepExponent`, `fwStepSizeSchedule`, `fwStepUpdate_schedule_feasible`).
  - First-order convexity lower bound (`energy_ge_fwLinearizedEnergy`).
  - All-or-nothing shortest-path routing (`fwPathCost`, `fwAllOrNothingPathFlow`,
    `fwAllOrNothingFlow`, `fwAllOrNothingFlow_feasible`, `fwAllOrNothing_minimizes_linearized`) and
    the Frank-Wolfe lower bound `H_LB(t)` (`fwLowerBound`, `fwLowerBound_le_energy`,
    `fwLowerBound_le_tapGlobalMin`).
- **RITAP Integer Projection**:
  - Integer floor flows (`natFloorFlow`), fractional remainder flows (`fracFlow`), and residual
    integer demand units (`remUnits`, `remUnits_cast_eq_sum_fracFlow`,
    `remUnits_le_card_pos_fracFlow`).
  - Demand-grouped descending fractional rounding (`ritapSortedPaths`, `ritapProject`,
    `ritapProject_demand_eq`, `natFloor_le_ritapProject`, `ritapProject_le_natFloor_add_one`,
    `ritapProject_le_natCeil`, `ritapProject_eq_of_fract_eq_zero`,
    `ritapProject_toTapPathFlow_eq_self`, `toTapPathFlow_ritapProject_eq_of_fract_eq_zero`).
  - Commuter-level greedy `argmax` projection (`ritapArgmax`, `ritapGreedyPairStep`,
    `ritapGreedyTable`, `ritapGreedyProject`, `ritapGreedyConfig`,
    `itapPathFlowOfConfig_ritapGreedyConfig`) and exact equivalence with descending fractional
    rounding (`ritapGreedyProject_eq_ritapProject`).
- **Intended-Domain Witness**:
  - Concrete verification on the 4-cycle `C_4` with quadratic congestion cost (`c4RitapWitness`).

## Main declarations

- `Papers.arxiv_2405_10763.fwLinearizedEnergy`, `Papers.arxiv_2405_10763.fwStepUpdate`,
  `Papers.arxiv_2405_10763.fwStepUpdate_feasible`, `Papers.arxiv_2405_10763.fwStepExponent`,
  `Papers.arxiv_2405_10763.fwStepSizeSchedule`,
  `Papers.arxiv_2405_10763.fwStepUpdate_schedule_feasible`,
  `Papers.arxiv_2405_10763.energy_ge_fwLinearizedEnergy`
- `Papers.arxiv_2405_10763.fwPathCost`, `Papers.arxiv_2405_10763.fwAllOrNothingPathFlow`,
  `Papers.arxiv_2405_10763.fwAllOrNothingFlow`,
  `Papers.arxiv_2405_10763.fwAllOrNothingFlow_feasible`,
  `Papers.arxiv_2405_10763.fwAllOrNothing_minimizes_linearized`,
  `Papers.arxiv_2405_10763.fwLowerBound`, `Papers.arxiv_2405_10763.fwLowerBound_le_energy`,
  `Papers.arxiv_2405_10763.fwLowerBound_le_tapGlobalMin`
- `Papers.arxiv_2405_10763.natFloorFlow`, `Papers.arxiv_2405_10763.fracFlow`,
  `Papers.arxiv_2405_10763.remUnits`, `Papers.arxiv_2405_10763.remUnits_cast_eq_sum_fracFlow`,
  `Papers.arxiv_2405_10763.remUnits_le_card_pos_fracFlow`
- `Papers.arxiv_2405_10763.ritapSortedPaths`, `Papers.arxiv_2405_10763.ritapProject`,
  `Papers.arxiv_2405_10763.ritapProject_demand_eq`,
  `Papers.arxiv_2405_10763.natFloor_le_ritapProject`,
  `Papers.arxiv_2405_10763.ritapProject_le_natFloor_add_one`,
  `Papers.arxiv_2405_10763.ritapProject_le_natCeil`,
  `Papers.arxiv_2405_10763.ritapProject_eq_of_fract_eq_zero`,
  `Papers.arxiv_2405_10763.ritapProject_toTapPathFlow_eq_self`,
  `Papers.arxiv_2405_10763.toTapPathFlow_ritapProject_eq_of_fract_eq_zero`
- `Papers.arxiv_2405_10763.ritapArgmax`, `Papers.arxiv_2405_10763.listArgmax`,
  `Papers.arxiv_2405_10763.ritapGreedyPairStep`, `Papers.arxiv_2405_10763.ritapGreedyTable`,
  `Papers.arxiv_2405_10763.ritapGreedyProject`, `Papers.arxiv_2405_10763.ritapGreedyConfig`,
  `Papers.arxiv_2405_10763.itapPathFlowOfConfig_ritapGreedyConfig`,
  `Papers.arxiv_2405_10763.ritapGreedyProject_eq_ritapProject`,
  `Papers.arxiv_2405_10763.c4RitapWitness`

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Section 2.4 & Appendix E):
- Appendix E.1 (`\label{sec:FW4TAP}`, lines 963–994):
  `Papers.arxiv_2405_10763.fwLinearizedEnergy`, `Papers.arxiv_2405_10763.fwStepUpdate`,
  `Papers.arxiv_2405_10763.fwStepUpdate_feasible`, `Papers.arxiv_2405_10763.fwStepExponent`,
  `Papers.arxiv_2405_10763.fwStepSizeSchedule`,
  `Papers.arxiv_2405_10763.fwStepUpdate_schedule_feasible`,
  `Papers.arxiv_2405_10763.energy_ge_fwLinearizedEnergy`,
  `Papers.arxiv_2405_10763.fwAllOrNothingPathFlow`,
  `Papers.arxiv_2405_10763.fwAllOrNothingFlow`,
  `Papers.arxiv_2405_10763.fwAllOrNothing_minimizes_linearized`,
  `Papers.arxiv_2405_10763.fwLowerBound`, `Papers.arxiv_2405_10763.fwLowerBound_le_energy`,
  `Papers.arxiv_2405_10763.fwLowerBound_le_tapGlobalMin`
- Section 2.4 (`\label{alg:relaxed_ITAP_solver}`, lines 356–373) & Appendix E.2
  (`\label{alg:relaxed_ITAP_solver_indep_M}`, lines 998–1032):
  `Papers.arxiv_2405_10763.natFloorFlow`, `Papers.arxiv_2405_10763.fracFlow`,
  `Papers.arxiv_2405_10763.remUnits`, `Papers.arxiv_2405_10763.remUnits_cast_eq_sum_fracFlow`,
  `Papers.arxiv_2405_10763.remUnits_le_card_pos_fracFlow`,
  `Papers.arxiv_2405_10763.ritapProject`, `Papers.arxiv_2405_10763.ritapProject_demand_eq`,
  `Papers.arxiv_2405_10763.natFloor_le_ritapProject`,
  `Papers.arxiv_2405_10763.ritapProject_le_natFloor_add_one`,
  `Papers.arxiv_2405_10763.ritapProject_le_natCeil`,
  `Papers.arxiv_2405_10763.ritapProject_eq_of_fract_eq_zero`,
  `Papers.arxiv_2405_10763.ritapProject_toTapPathFlow_eq_self`,
  `Papers.arxiv_2405_10763.ritapGreedyProject`, `Papers.arxiv_2405_10763.ritapGreedyConfig`,
  `Papers.arxiv_2405_10763.itapPathFlowOfConfig_ritapGreedyConfig`,
  `Papers.arxiv_2405_10763.ritapGreedyProject_eq_ritapProject`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Papers.arxiv_2405_10763

/-! ### Frank-Wolfe linearized subproblem, step-size schedule, and lower bound -/

/-- First-order linear approximation
`\tilde{H}(I; I_t) = H(I_t) + ∑ e ∈ G.edgeFinset, φ'(I_t e) * (I e - I_t e)` of the congestion
energy `energy G φ` around edge flow `I_t`. -/
def Papers.arxiv_2405_10763.fwLinearizedEnergy
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ φ' : ℝ → ℝ) (I_t I : Sym2 V → ℝ) : ℝ :=
  energy G φ I_t + ∑ e ∈ G.edgeFinset, φ' (I_t e) * (I e - I_t e)

theorem Papers.arxiv_2405_10763.fwLinearizedEnergy_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (φ φ' : ℝ → ℝ) (I_t I : Sym2 V → ℝ) :
    fwLinearizedEnergy G φ φ' I_t I =
      energy G φ I_t + ∑ e ∈ G.edgeFinset, φ' (I_t e) * (I e - I_t e) := rfl

@[simp] theorem Papers.arxiv_2405_10763.fwLinearizedEnergy_self {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (φ φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) :
    fwLinearizedEnergy G φ φ' I_t I_t = energy G φ I_t := by
  simp [fwLinearizedEnergy_def]

/-- Frank-Wolfe convex combination update `(1 - η) * I_t e + η * I_tilde e` moving from current
edge flow `I_t` toward direction `I_tilde` with step size `η`. -/
def Papers.arxiv_2405_10763.fwStepUpdate
    {V : Type*} (I_t I_tilde : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) : ℝ :=
  (1 - η) * I_t e + η * I_tilde e

theorem Papers.arxiv_2405_10763.fwStepUpdate_def {V : Type*} (I_t I_tilde : Sym2 V → ℝ) (η : ℝ) :
    fwStepUpdate I_t I_tilde η = fun e ↦ (1 - η) * I_t e + η * I_tilde e := rfl

@[simp] theorem Papers.arxiv_2405_10763.fwStepUpdate_apply
    {V : Type*} (I_t I_tilde : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) :
    fwStepUpdate I_t I_tilde η e = (1 - η) * I_t e + η * I_tilde e := rfl

@[simp] theorem Papers.arxiv_2405_10763.fwStepUpdate_zero {V : Type*} (I_t I_tilde : Sym2 V → ℝ) :
    fwStepUpdate I_t I_tilde 0 = I_t := by ext e; simp

@[simp] theorem Papers.arxiv_2405_10763.fwStepUpdate_one {V : Type*} (I_t I_tilde : Sym2 V → ℝ) :
    fwStepUpdate I_t I_tilde 1 = I_tilde := by ext e; simp

/-- Convexity preservation of TAP feasibility under a Frank-Wolfe step `fwStepUpdate` with step
size `η ∈ [0, 1]`. -/
theorem Papers.arxiv_2405_10763.fwStepUpdate_feasible
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} {I_t I_tilde : Sym2 V → ℝ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hI_t : IsTapFeasibleEdgeFlow G D I_t) (hI_tilde : IsTapFeasibleEdgeFlow G D I_tilde) :
    IsTapFeasibleEdgeFlow G D (fwStepUpdate I_t I_tilde η) := by
  have hconv := isTapFeasibleEdgeFlow_convex G D hI_t hI_tilde
    (sub_nonneg.mpr hη1) hη0 (sub_add_cancel 1 η)
  have heq : (1 - η) • I_t + η • I_tilde = fwStepUpdate I_t I_tilde η := by
    ext e; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rwa [heq] at hconv

/-- Two-phase decay exponent `α(t)` in the Frank-Wolfe step-size schedule:
`α(t) = (1 + t / t_switch) / 2` for `t ≤ t_switch` and `α(t) = 1.35 = 27 / 20` for
`t > t_switch`, where `t_switch = 0.9 * tMax`. -/
noncomputable def Papers.arxiv_2405_10763.fwStepExponent (tMax t : ℕ) : ℝ :=
  let tSwitch : ℝ := (9 / 10 : ℝ) * (tMax : ℝ)
  if (t : ℝ) ≤ tSwitch then (1 / 2 : ℝ) * (1 + (t : ℝ) / tSwitch) else (27 / 20 : ℝ)

theorem Papers.arxiv_2405_10763.fwStepExponent_def (tMax t : ℕ) :
    fwStepExponent tMax t =
      let tSwitch : ℝ := (9 / 10 : ℝ) * (tMax : ℝ)
      if (t : ℝ) ≤ tSwitch then (1 / 2 : ℝ) * (1 + (t : ℝ) / tSwitch) else (27 / 20 : ℝ) := rfl

theorem Papers.arxiv_2405_10763.fwStepExponent_of_le {tMax t : ℕ}
    (hle : (t : ℝ) ≤ (9 / 10 : ℝ) * (tMax : ℝ)) :
    fwStepExponent tMax t = (1 / 2 : ℝ) * (1 + (t : ℝ) / ((9 / 10 : ℝ) * (tMax : ℝ))) :=
  ite_eq_left hle

theorem Papers.arxiv_2405_10763.fwStepExponent_of_gt {tMax t : ℕ}
    (hgt : (9 / 10 : ℝ) * (tMax : ℝ) < (t : ℝ)) :
    fwStepExponent tMax t = (27 / 20 : ℝ) :=
  ite_eq_right (not_le.mpr hgt)

theorem Papers.arxiv_2405_10763.fwStepExponent_pos (tMax t : ℕ) : 0 < fwStepExponent tMax t := by
  rw [fwStepExponent_def]; dsimp only; split_ifs <;> [positivity; norm_num]

/-- Frank-Wolfe step-size schedule `η(t) = t ^ (-α(t))` over horizon `tMax`. -/
noncomputable def Papers.arxiv_2405_10763.fwStepSizeSchedule (tMax t : ℕ) : ℝ :=
  (t : ℝ) ^ (-fwStepExponent tMax t)

theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_def (tMax t : ℕ) :
    fwStepSizeSchedule tMax t = (t : ℝ) ^ (-fwStepExponent tMax t) := rfl

theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_nonneg (tMax t : ℕ) :
    0 ≤ fwStepSizeSchedule tMax t :=
  Real.rpow_nonneg (Nat.cast_nonneg t) _

theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_le_one (tMax t : ℕ) :
    fwStepSizeSchedule tMax t ≤ 1 := by
  rw [fwStepSizeSchedule_def]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (fwStepExponent_pos tMax 0).ne')]
    exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr ht)
      (neg_nonpos.mpr (fwStepExponent_pos tMax t).le)

theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_pos (tMax : ℕ) {t : ℕ} (ht : 0 < t) :
    0 < fwStepSizeSchedule tMax t :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _

@[simp] theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_one (tMax : ℕ) :
    fwStepSizeSchedule tMax 1 = 1 := by
  rw [fwStepSizeSchedule_def, Nat.cast_one, Real.one_rpow]

@[simp] theorem Papers.arxiv_2405_10763.fwStepSizeSchedule_zero (tMax : ℕ) :
    fwStepSizeSchedule tMax 0 = 0 := by
  rw [fwStepSizeSchedule_def, Nat.cast_zero,
    Real.zero_rpow (neg_ne_zero.mpr (fwStepExponent_pos tMax 0).ne')]

/-- Every Frank-Wolfe step using `fwStepSizeSchedule tMax t` preserves TAP feasibility. -/
theorem Papers.arxiv_2405_10763.fwStepUpdate_schedule_feasible
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} {I_t I_tilde : Sym2 V → ℝ} (tMax t : ℕ)
    (hI_t : IsTapFeasibleEdgeFlow G D I_t) (hI_tilde : IsTapFeasibleEdgeFlow G D I_tilde) :
    IsTapFeasibleEdgeFlow G D (fwStepUpdate I_t I_tilde (fwStepSizeSchedule tMax t)) :=
  fwStepUpdate_feasible (fwStepSizeSchedule_nonneg tMax t) (fwStepSizeSchedule_le_one tMax t)
    hI_t hI_tilde

private lemma Papers.arxiv_2405_10763.convexOn_add_deriv_mul_sub_le
    {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConvexOn ℝ s φ)
    {x y f' : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hf' : HasDerivAt φ f' x) :
    φ x + f' * (y - x) ≤ φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hφ.le_slope_of_hasDerivAt hx hy hxy hf'
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
    linarith
  · simp
  · have hsl := hφ.slope_le_of_hasDerivAt hy hx hyx hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

/-- First-order convexity inequality for the congestion energy: whenever `φ` is convex on `[0, ∞)`
and differentiable at `I_t e` with derivative `φ' (I_t e)` on every edge `e ∈ G.edgeFinset`, the
linearized energy `fwLinearizedEnergy G φ φ' I_t I` lower-bounds `energy G φ I`. -/
theorem Papers.arxiv_2405_10763.energy_ge_fwLinearizedEnergy
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ φ' : ℝ → ℝ} {I_t I : Sym2 V → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (hderiv : ∀ e ∈ G.edgeFinset, HasDerivAt φ (φ' (I_t e)) (I_t e))
    (hI_t : ∀ e ∈ G.edgeFinset, 0 ≤ I_t e)
    (hI : ∀ e ∈ G.edgeFinset, 0 ≤ I e) :
    fwLinearizedEnergy G φ φ' I_t I ≤ energy G φ I := by
  rw [fwLinearizedEnergy_def, energy_def, energy_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he ↦
    convexOn_add_deriv_mul_sub_le hφ (hI_t e he) (hI e he) (hderiv e he)

/-- Cost `∑ e ∈ G.edgeFinset, 1_{e ∈ p} * w e` of simple path `p` under edge weights `w`. -/
noncomputable def Papers.arxiv_2405_10763.fwPathCost
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {x y : V} (p : G.Path x y) : ℝ :=
  ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * w e

theorem Papers.arxiv_2405_10763.fwPathCost_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) {x y : V} (p : G.Path x y) :
    fwPathCost G w p = ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * w e := rfl

theorem Papers.arxiv_2405_10763.fwPathCost_one_eq_length {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {x y : V} (p : G.Path x y) :
    fwPathCost G (fun _ ↦ 1) p = ((p : G.Walk x y).length : ℝ) := by
  simp [fwPathCost_def, sum_pathEdgeIndicator_eq_length]

/-- All-or-nothing TAP path flow routing the entire demand `D x y` along a shortest simple path
with respect to edge weights `w : Sym2 V → ℝ`. -/
noncomputable def Papers.arxiv_2405_10763.fwAllOrNothingPathFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (w : Sym2 V → ℝ) : TapPathFlow G D where
  flow x y p := by
    classical
    exact if hpos : 0 < D x y then
      if p = Classical.choose (Finset.exists_min_image
          (Finset.univ : Finset (G.Path x y)) (fun q ↦ fwPathCost G w q)
          (Finset.univ_nonempty_iff.mpr ⟨(hD_conn x y hpos).some⟩))
      then D x y else 0
    else 0
  nonneg x y p := by
    split_ifs
    · exact hD_nonneg x y
    · exact le_rfl
    · exact le_rfl
  demand_eq x y := by
    classical
    by_cases hpos : 0 < D x y
    · let p₀ := Classical.choose (Finset.exists_min_image
        (Finset.univ : Finset (G.Path x y)) (fun q ↦ fwPathCost G w q)
        (Finset.univ_nonempty_iff.mpr ⟨(hD_conn x y hpos).some⟩))
      have hcongr :
          (∑ p : G.Path x y,
            if hpos' : 0 < D x y then
              if p = Classical.choose (Finset.exists_min_image
                  (Finset.univ : Finset (G.Path x y)) (fun q ↦ fwPathCost G w q)
                  (Finset.univ_nonempty_iff.mpr ⟨(hD_conn x y hpos').some⟩))
              then D x y else 0
            else 0) =
            ∑ p : G.Path x y, if p = p₀ then D x y else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by simp [hpos, p₀]
      rw [hcongr, Finset.sum_ite_eq' Finset.univ p₀ (fun _ ↦ D x y)]
      simp
    · have hzero : D x y = 0 := le_antisymm (not_lt.mp hpos) (hD_nonneg x y)
      simp [hzero]

theorem Papers.arxiv_2405_10763.fwAllOrNothingPathFlow_support_le_one
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (w : Sym2 V → ℝ) (x y : V) :
    supportPathCount (fwAllOrNothingPathFlow G D hD_nonneg hD_conn w) x y ≤ 1 := by
  classical
  rw [supportPathCount_def]
  by_cases hpos : 0 < D x y
  · let p₀ := Classical.choose (Finset.exists_min_image
      (Finset.univ : Finset (G.Path x y)) (fun q ↦ fwPathCost G w q)
      (Finset.univ_nonempty_iff.mpr ⟨(hD_conn x y hpos).some⟩))
    have hsub :
        Finset.univ.filter (fun p : G.Path x y ↦
          0 < (fwAllOrNothingPathFlow G D hD_nonneg hD_conn w).flow x y p) ⊆ {p₀} := by
      intro p hp
      have hp_pos := (Finset.mem_filter.mp hp).2
      dsimp only [fwAllOrNothingPathFlow] at hp_pos
      simp only [hpos, ↓reduceDIte] at hp_pos
      split_ifs at hp_pos with heq
      · exact Finset.mem_singleton.mpr heq
      · exact False.elim (lt_irrefl 0 hp_pos)
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  · have hemp :
        Finset.univ.filter (fun p : G.Path x y ↦
          0 < (fwAllOrNothingPathFlow G D hD_nonneg hD_conn w).flow x y p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _
      dsimp only [fwAllOrNothingPathFlow]
      rw [dite_eq_right hpos]
      exact lt_irrefl 0
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le 1

/-- Frank-Wolfe all-or-nothing edge flow `\tilde{I}(t)` induced by routing all demand along
shortest paths under edge weights `φ' (I_t e)`. -/
noncomputable def Papers.arxiv_2405_10763.fwAllOrNothingFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) : Sym2 V → ℝ :=
  (fwAllOrNothingPathFlow G D hD_nonneg hD_conn (fun e ↦ φ' (I_t e))).edgeFlow

theorem Papers.arxiv_2405_10763.fwAllOrNothingFlow_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y)) (φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) :
    fwAllOrNothingFlow G D hD_nonneg hD_conn φ' I_t =
      (fwAllOrNothingPathFlow G D hD_nonneg hD_conn (fun e ↦ φ' (I_t e))).edgeFlow := rfl

theorem Papers.arxiv_2405_10763.fwAllOrNothingFlow_feasible
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) :
    IsTapFeasibleEdgeFlow G D (fwAllOrNothingFlow G D hD_nonneg hD_conn φ' I_t) :=
  ⟨fwAllOrNothingPathFlow G D hD_nonneg hD_conn (fun e ↦ φ' (I_t e)), rfl⟩

private lemma Papers.arxiv_2405_10763.sum_mul_edgeFlow_eq {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (w : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, w e * h.edgeFlow e =
      ∑ x : V, ∑ y : V, ∑ p : G.Path x y, h.flow x y p * fwPathCost G w p := by
  simp_rw [TapPathFlow.edgeFlow_def, fwPathCost_def, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- The all-or-nothing edge flow `fwAllOrNothingFlow` minimizes the linearized Frank-Wolfe
objective `fwLinearizedEnergy G φ φ' I_t I` over all TAP-feasible edge flows `I`. -/
theorem Papers.arxiv_2405_10763.fwAllOrNothing_minimizes_linearized
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (φ φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) {I : Sym2 V → ℝ} (hI : IsTapFeasibleEdgeFlow G D I) :
    fwLinearizedEnergy G φ φ' I_t (fwAllOrNothingFlow G D hD_nonneg hD_conn φ' I_t) ≤
      fwLinearizedEnergy G φ φ' I_t I := by
  classical
  obtain ⟨h, rfl⟩ := (IsTapFeasibleEdgeFlow_def G D I).mp hI
  let w : Sym2 V → ℝ := fun e ↦ φ' (I_t e)
  let hAON := fwAllOrNothingPathFlow G D hD_nonneg hD_conn w
  rw [fwAllOrNothingFlow_def]
  simp_rw [fwLinearizedEnergy_def, mul_sub, Finset.sum_sub_distrib]
  have hmain :
      ∑ e ∈ G.edgeFinset, w e * hAON.edgeFlow e ≤ ∑ e ∈ G.edgeFinset, w e * h.edgeFlow e := by
    rw [sum_mul_edgeFlow_eq G hAON w, sum_mul_edgeFlow_eq G h w]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hpos : 0 < D x y
    · let hex := Finset.exists_min_image (Finset.univ : Finset (G.Path x y))
        (fun q ↦ fwPathCost G w q) (Finset.univ_nonempty_iff.mpr ⟨(hD_conn x y hpos).some⟩)
      let p₀ := Classical.choose hex
      have hp₀_min : ∀ p : G.Path x y, fwPathCost G w p₀ ≤ fwPathCost G w p :=
        fun p ↦ (Classical.choose_spec hex).2 p (Finset.mem_univ p)
      have hAON_sum :
          (∑ p : G.Path x y, hAON.flow x y p * fwPathCost G w p) = D x y * fwPathCost G w p₀ := by
        have hcongr :
            (∑ p : G.Path x y, hAON.flow x y p * fwPathCost G w p) =
              ∑ p : G.Path x y, if p = p₀ then D x y * fwPathCost G w p₀ else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [hAON, fwAllOrNothingPathFlow]
          simp only [hpos, ↓reduceDIte]
          split_ifs with hp
          · subst hp; rfl
          · simp
        rw [hcongr, Finset.sum_ite_eq' Finset.univ p₀ (fun _ ↦ D x y * fwPathCost G w p₀)]
        simp
      rw [hAON_sum, ← h.demand_eq x y, Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hp₀_min p) (h.nonneg x y p)
    · have hzero : D x y = 0 := le_antisymm (not_lt.mp hpos) (hD_nonneg x y)
      have hAON_zero : (∑ p : G.Path x y, hAON.flow x y p * fwPathCost G w p) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [hAON, fwAllOrNothingPathFlow]
        rw [dite_eq_right hpos, zero_mul]
      have hh_zero : (∑ p : G.Path x y, h.flow x y p * fwPathCost G w p) = 0 := by
        have hsum0 : ∑ p : G.Path x y, h.flow x y p = 0 := by rw [h.demand_eq x y, hzero]
        have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ h.nonneg x y p).mp hsum0
        exact Finset.sum_eq_zero fun p hp ↦ by rw [hp0 p hp, zero_mul]
      rw [hAON_zero, hh_zero]
  linarith

/-- Frank-Wolfe lower bound `H_LB(t) = min_{\tilde{I}} \tilde{H}(\tilde{I}; I_t)` evaluated at the
all-or-nothing edge flow `fwAllOrNothingFlow`. -/
noncomputable def Papers.arxiv_2405_10763.fwLowerBound
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    (φ φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) : ℝ :=
  fwLinearizedEnergy G φ φ' I_t (fwAllOrNothingFlow G D hD_nonneg hD_conn φ' I_t)

theorem Papers.arxiv_2405_10763.fwLowerBound_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y)) (φ φ' : ℝ → ℝ) (I_t : Sym2 V → ℝ) :
    fwLowerBound G D hD_nonneg hD_conn φ φ' I_t =
      fwLinearizedEnergy G φ φ' I_t (fwAllOrNothingFlow G D hD_nonneg hD_conn φ' I_t) := rfl

/-- For convex differentiable `φ` on `[0, ∞)`, the Frank-Wolfe lower bound `fwLowerBound` at `I_t`
never exceeds `energy G φ I` for any TAP-feasible edge flow `I`. -/
theorem Papers.arxiv_2405_10763.fwLowerBound_le_energy
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    {φ φ' : ℝ → ℝ} {I_t I : Sym2 V → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (hderiv : ∀ e ∈ G.edgeFinset, HasDerivAt φ (φ' (I_t e)) (I_t e))
    (hI_t : ∀ e ∈ G.edgeFinset, 0 ≤ I_t e) (hI : IsTapFeasibleEdgeFlow G D I) :
    fwLowerBound G D hD_nonneg hD_conn φ φ' I_t ≤ energy G φ I := by
  have hI_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ I e := by
    obtain ⟨h, rfl⟩ := (IsTapFeasibleEdgeFlow_def G D I).mp hI
    exact fun e _ ↦ h.edgeFlow_nonneg e
  exact (fwAllOrNothing_minimizes_linearized G D hD_nonneg hD_conn φ φ' I_t hI).trans
    (energy_ge_fwLinearizedEnergy hφ hderiv hI_t hI_nonneg)

/-- In particular, `fwLowerBound` at `I_t` is a lower bound on the energy of any TAP global minimum
`I_star`. -/
theorem Papers.arxiv_2405_10763.fwLowerBound_le_tapGlobalMin
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    {φ φ' : ℝ → ℝ} {I_t I_star : Sym2 V → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ)
    (hderiv : ∀ e ∈ G.edgeFinset, HasDerivAt φ (φ' (I_t e)) (I_t e))
    (hI_t : ∀ e ∈ G.edgeFinset, 0 ≤ I_t e) (hStar : IsTapGlobalMin G φ D I_star) :
    fwLowerBound G D hD_nonneg hD_conn φ φ' I_t ≤ energy G φ I_star :=
  fwLowerBound_le_energy G D hD_nonneg hD_conn hφ hderiv hI_t hStar.1

/-! ### RITAP integer projection and equivalence of the two projection algorithms -/

/-- Integer floor `⌊h.flow x y p⌋₊` of the continuous TAP flow on simple path `p`. -/
noncomputable def Papers.arxiv_2405_10763.natFloorFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) : ℕ :=
  Nat.floor (h.flow x y p)

theorem Papers.arxiv_2405_10763.natFloorFlow_def {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) :
    natFloorFlow h x y p = Nat.floor (h.flow x y p) := rfl

/-- Fractional part `Int.fract (h.flow x y p) ∈ [0, 1)` of the continuous TAP flow on `p`. -/
noncomputable def Papers.arxiv_2405_10763.fracFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) : ℝ :=
  Int.fract (h.flow x y p)

theorem Papers.arxiv_2405_10763.fracFlow_def {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) :
    fracFlow h x y p = Int.fract (h.flow x y p) := rfl

theorem Papers.arxiv_2405_10763.fracFlow_nonneg {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) :
    0 ≤ fracFlow h x y p := Int.fract_nonneg _

theorem Papers.arxiv_2405_10763.fracFlow_lt_one {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V) (p : G.Path x y) :
    fracFlow h x y p < 1 := Int.fract_lt_one _

theorem Papers.arxiv_2405_10763.natFloorFlow_add_fracFlow {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ} (h : TapPathFlow G D) (x y : V)
    (p : G.Path x y) :
    (natFloorFlow h x y p : ℝ) + fracFlow h x y p = h.flow x y p := by
  rw [natFloorFlow_def, fracFlow_def, natCast_floor_eq_intCast_floor (h.nonneg x y p),
    Int.floor_add_fract]

/-- Residual integer demand units `D x y - ∑ p, ⌊h.flow x y p⌋₊` remaining to be distributed after
flooring each path flow for origin-destination pair `(x, y)`. -/
noncomputable def Papers.arxiv_2405_10763.remUnits
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) : ℕ :=
  D x y - ∑ p : G.Path x y, natFloorFlow h x y p

theorem Papers.arxiv_2405_10763.remUnits_def {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    remUnits h x y = D x y - ∑ p : G.Path x y, natFloorFlow h x y p := rfl

theorem Papers.arxiv_2405_10763.sum_natFloorFlow_le_demand {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    ∑ p : G.Path x y, natFloorFlow h x y p ≤ D x y := by
  rw [← @Nat.cast_le ℝ]; push_cast
  exact (Finset.sum_le_sum fun p _ ↦ Nat.floor_le (h.nonneg x y p)).trans_eq (h.demand_eq x y)

theorem Papers.arxiv_2405_10763.sum_natFloorFlow_add_remUnits {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    (∑ p : G.Path x y, natFloorFlow h x y p) + remUnits h x y = D x y :=
  Nat.add_sub_of_le (sum_natFloorFlow_le_demand h x y)

/-- The real-cast residual unit count `(remUnits h x y : ℝ)` equals the sum of fractional parts
`∑ p, fracFlow h x y p`. -/
theorem Papers.arxiv_2405_10763.remUnits_cast_eq_sum_fracFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    (remUnits h x y : ℝ) = ∑ p : G.Path x y, fracFlow h x y p := by
  rw [remUnits_def, Nat.cast_sub (sum_natFloorFlow_le_demand h x y), ← h.demand_eq x y]
  push_cast; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by linarith [natFloorFlow_add_fracFlow h x y p]

/-- The number of residual units `remUnits h x y` is at most the number of simple paths from `x`
to `y` carrying strictly positive fractional flow. -/
theorem Papers.arxiv_2405_10763.remUnits_le_card_pos_fracFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    remUnits h x y ≤ by classical exact #{p : G.Path x y | 0 < fracFlow h x y p} := by
  classical
  rw [← @Nat.cast_le ℝ, remUnits_cast_eq_sum_fracFlow]
  let S := Finset.univ.filter (fun p : G.Path x y ↦ 0 < fracFlow h x y p)
  have hsum_eq : ∑ p : G.Path x y, fracFlow h x y p = ∑ p ∈ S, fracFlow h x y p := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpS
    exact le_antisymm hpS (fracFlow_nonneg h x y p)
  rw [hsum_eq]
  exact (Finset.sum_le_sum fun p _ ↦ (fracFlow_lt_one h x y p).le).trans_eq (by simp [S])

/-- Canonical list of simple paths from `x` to `y` sorted in descending order of fractional flow
`fracFlow h x y p` (preserving `(Finset.univ : Finset (G.Path x y)).toList` order on ties). -/
noncomputable def Papers.arxiv_2405_10763.ritapSortedPaths
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    List (G.Path x y) := by
  classical
  exact (Finset.univ : Finset (G.Path x y)).toList.insertionSort
    (fun p q ↦ fracFlow h x y q ≤ fracFlow h x y p)

private lemma Papers.arxiv_2405_10763.ritapSortedPaths_nodup {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) : (ritapSortedPaths h x y).Nodup := by
  classical exact (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)

private lemma Papers.arxiv_2405_10763.mem_ritapSortedPaths {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) {x y : V} (p : G.Path x y) :
    p ∈ ritapSortedPaths h x y := by
  classical
  rw [ritapSortedPaths, List.mem_insertionSort, Finset.mem_toList]
  exact Finset.mem_univ p

private lemma Papers.arxiv_2405_10763.ritapSortedPaths_length {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    (ritapSortedPaths h x y).length = Fintype.card (G.Path x y) := by
  classical rw [ritapSortedPaths, List.length_insertionSort, Finset.length_toList, Finset.card_univ]

private lemma Papers.arxiv_2405_10763.ritapSortedPaths_pairwise {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    (ritapSortedPaths h x y).Pairwise (fun p q ↦ fracFlow h x y q ≤ fracFlow h x y p) := by
  classical
  have htot : Std.Total (fun p q : G.Path x y ↦ fracFlow h x y q ≤ fracFlow h x y p) :=
    ⟨fun p q ↦ le_total (fracFlow h x y q) (fracFlow h x y p)⟩
  have htrans : IsTrans (G.Path x y) (fun p q ↦ fracFlow h x y q ≤ fracFlow h x y p) :=
    ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  exact List.pairwise_insertionSort _ _

private lemma Papers.arxiv_2405_10763.remUnits_le_ritapSortedPaths_length
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    remUnits h x y ≤ (ritapSortedPaths h x y).length := by
  classical rw [ritapSortedPaths_length]
  exact (remUnits_le_card_pos_fracFlow h x y).trans (Finset.card_filter_le _ _)

/-- Demand-grouped RITAP integer projection: floors
every path flow to `natFloorFlow h x y p` and adds `1` to each of the top `remUnits h x y` paths
sorted by descending fractional flow `fracFlow h x y p`. -/
noncomputable def Papers.arxiv_2405_10763.ritapProject
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) : ItapPathFlow G D where
  flow x y p := by
    classical
    exact natFloorFlow h x y p +
      if p ∈ (ritapSortedPaths h x y).take (remUnits h x y) then 1 else 0
  demand_eq x y := by
    classical
    let top := (ritapSortedPaths h x y).take (remUnits h x y)
    have hnodup : top.Nodup := (ritapSortedPaths_nodup h x y).take
    have hfilt : Finset.univ.filter (fun p : G.Path x y ↦ p ∈ top) = top.toFinset := by
      ext p; simp
    have hsum_top : (∑ p : G.Path x y, if p ∈ top then 1 else 0) = remUnits h x y := by
      rw [Finset.sum_boole, Nat.cast_id, hfilt, List.toFinset_card_of_nodup hnodup,
        List.length_take, Nat.min_eq_left (remUnits_le_ritapSortedPaths_length h x y)]
    rw [Finset.sum_add_distrib, hsum_top]
    exact sum_natFloorFlow_add_remUnits h x y

theorem Papers.arxiv_2405_10763.ritapProject_flow_def {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (x y : V) (p : G.Path x y) :
    (ritapProject h).flow x y p = natFloorFlow h x y p +
      by classical exact if p ∈ (ritapSortedPaths h x y).take (remUnits h x y) then 1 else 0 :=
  rfl

/-- Exact integer demand conservation for `ritapProject h`. -/
theorem Papers.arxiv_2405_10763.ritapProject_demand_eq {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) :
    ∑ p : G.Path x y, (ritapProject h).flow x y p = D x y :=
  (ritapProject h).demand_eq x y

/-- Lower rounding bound: `(ritapProject h).flow x y p` is at least `⌊h.flow x y p⌋₊`. -/
theorem Papers.arxiv_2405_10763.natFloor_le_ritapProject {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) (p : G.Path x y) :
    Nat.floor (h.flow x y p) ≤ (ritapProject h).flow x y p := by
  classical rw [ritapProject_flow_def, natFloorFlow_def]; exact Nat.le_add_right _ _

/-- Upper rounding bound: `(ritapProject h).flow x y p` is at most `⌊h.flow x y p⌋₊ + 1`. -/
theorem Papers.arxiv_2405_10763.ritapProject_le_natFloor_add_one {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) (p : G.Path x y) :
    (ritapProject h).flow x y p ≤ Nat.floor (h.flow x y p) + 1 := by
  classical rw [ritapProject_flow_def, natFloorFlow_def]; split_ifs <;> omega

private lemma Papers.arxiv_2405_10763.pos_fracFlow_of_mem_take_ritapSortedPaths
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} {q : G.Path x y} (hq : q ∈ (ritapSortedPaths h x y).take (remUnits h x y)) :
    0 < fracFlow h x y q := by
  classical
  by_contra hnot
  have hq0 : fracFlow h x y q = 0 :=
    le_antisymm (not_lt.mp hnot) (fracFlow_nonneg h x y q)
  let S := ritapSortedPaths h x y
  let r := remUnits h x y
  obtain ⟨i, hi_min, hi_eq⟩ := List.mem_take_iff_getElem.mp hq
  have hi_r : i < r := lt_of_lt_of_le hi_min (Nat.min_le_left _ _)
  have hi_S : i < S.length := lt_of_lt_of_le hi_min (Nat.min_le_right _ _)
  let posSet := Finset.univ.filter (fun u : G.Path x y ↦ 0 < fracFlow h x y u)
  have hsub : posSet ⊆ (S.take i).toFinset := by
    intro u hu
    have hu_pos : 0 < fracFlow h x y u := (Finset.mem_filter.mp hu).2
    obtain ⟨j, hj_S, hj_eq⟩ := List.mem_iff_getElem.mp (mem_ritapSortedPaths h u)
    have hij : j < i := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hij_lt
      · rw [← hj_eq, hi_eq] at hu_pos; linarith
      · have hpair := (List.pairwise_iff_getElem.mp (ritapSortedPaths_pairwise h x y))
          i j hi_S hj_S hij_lt
        rw [hi_eq, hj_eq] at hpair; linarith
    exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j, lt_min hij hj_S, hj_eq⟩)
  have hcard : posSet.card ≤ i := by
    calc posSet.card ≤ (S.take i).toFinset.card := Finset.card_le_card hsub
      _ ≤ (S.take i).length := List.toFinset_card_le _
      _ ≤ i := by rw [List.length_take]; exact Nat.min_le_left _ _
  have hr_le : r ≤ posSet.card := remUnits_le_card_pos_fracFlow h x y
  omega

/-- Any path with zero fractional flow receives no rounding increment under `ritapProject`. -/
theorem Papers.arxiv_2405_10763.ritapProject_eq_of_fract_eq_zero
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} {p : G.Path x y} (hp : Int.fract (h.flow x y p) = 0) :
    (ritapProject h).flow x y p = Nat.floor (h.flow x y p) := by
  classical
  have hnot : p ∉ (ritapSortedPaths h x y).take (remUnits h x y) := by
    intro hmem
    have hpos := pos_fracFlow_of_mem_take_ritapSortedPaths h hmem
    rw [fracFlow_def, hp] at hpos; exact lt_irrefl 0 hpos
  rw [ritapProject_flow_def, natFloorFlow_def]; simp [hnot]

/-- Upper ceiling bound: `(ritapProject h).flow x y p ≤ Nat.ceil (h.flow x y p)` for every
path `p`. -/
theorem Papers.arxiv_2405_10763.ritapProject_le_natCeil {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) (x y : V) (p : G.Path x y) :
    (ritapProject h).flow x y p ≤ Nat.ceil (h.flow x y p) := by
  rcases eq_or_lt_of_le (fracFlow_nonneg h x y p) with hzero | hpos
  · rw [ritapProject_eq_of_fract_eq_zero h (by simpa [fracFlow_def] using hzero.symm)]
    exact Nat.floor_le_ceil _
  · have hlt : (Nat.floor (h.flow x y p) : ℝ) < h.flow x y p := by
      have hdecomp := natFloorFlow_add_fracFlow h x y p
      rw [natFloorFlow_def] at hdecomp; linarith
    exact (ritapProject_le_natFloor_add_one h x y p).trans (Nat.lt_ceil.mpr hlt)

/-- `ritapProject` is an exact left inverse to `ItapPathFlow.toTapPathFlow`: projecting an
already-integral ITAP path flow returns the exact same `ItapPathFlow`. -/
theorem Papers.arxiv_2405_10763.ritapProject_toTapPathFlow_eq_self
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : ItapPathFlow G D) :
    ritapProject h.toTapPathFlow = h := by
  ext x y p
  have hfract : Int.fract (h.toTapPathFlow.flow x y p) = 0 := by
    rw [ItapPathFlow.toTapPathFlow_flow]; exact Int.fract_natCast (h.flow x y p)
  rw [ritapProject_eq_of_fract_eq_zero h.toTapPathFlow hfract, ItapPathFlow.toTapPathFlow_flow,
    Nat.floor_natCast]

/-- If every path flow in `h` has zero fractional part, then embedding `ritapProject h` back into
`TapPathFlow` recovers `h` identically. -/
theorem Papers.arxiv_2405_10763.toTapPathFlow_ritapProject_eq_of_fract_eq_zero
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    (hfract : ∀ x y p, Int.fract (h.flow x y p) = 0) :
    (ritapProject h).toTapPathFlow = h := by
  ext x y p
  rw [ItapPathFlow.toTapPathFlow_flow, ritapProject_eq_of_fract_eq_zero h (hfract x y p),
    natCast_floor_eq_intCast_floor (h.nonneg x y p)]
  have hsub := Int.self_sub_floor (h.flow x y p)
  rw [hfract x y p] at hsub; linarith

/-- Deterministic `argmax` over a nonempty list `best :: t`: returns the first element in
`best :: t` achieving the maximum of `score : α → ℝ`. -/
noncomputable def Papers.arxiv_2405_10763.ritapArgmax
    {α : Type*} (score : α → ℝ) (best : α) : List α → α
  | [] => best
  | a :: t => by
    classical exact if score best < score a then ritapArgmax score a t else ritapArgmax score best t

private lemma Papers.arxiv_2405_10763.ritapArgmax_mem
    {α : Type*} (score : α → ℝ) (best : α) (t : List α) :
    ritapArgmax score best t ∈ best :: t := by
  induction t generalizing best with
  | nil => exact List.mem_cons_self
  | cons a t ih =>
    dsimp only [ritapArgmax]; split_ifs
    · exact List.mem_cons_of_mem best (ih a)
    · rcases List.mem_cons.mp (ih best) with hbest | hmem
      · exact List.mem_cons.mpr (Or.inl hbest)
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem a hmem)

private lemma Papers.arxiv_2405_10763.le_score_ritapArgmax
    {α : Type*} (score : α → ℝ) (best : α) (t : List α) :
    ∀ x ∈ best :: t, score x ≤ score (ritapArgmax score best t) := by
  induction t generalizing best with
  | nil => intro x hx; rw [List.mem_singleton.mp hx]; exact le_rfl
  | cons a t ih =>
    intro x hx; dsimp only [ritapArgmax]; split_ifs with hlt
    · rcases List.mem_cons.mp hx with hx_eq | hx'
      · rw [hx_eq]; exact hlt.le.trans (ih a a List.mem_cons_self)
      · exact ih a x hx'
    · rcases List.mem_cons.mp hx with hx_eq | hx'
      · rw [hx_eq]; exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp hx' with hx_eq' | hx''
        · rw [hx_eq']; exact (not_lt.mp hlt).trans (ih best best List.mem_cons_self)
        · exact ih best x (List.mem_cons_of_mem best hx'')

private lemma Papers.arxiv_2405_10763.score_lt_of_ne_ritapArgmax
    {α : Type*} (score : α → ℝ) (best : α) (t : List α)
    (hne : ritapArgmax score best t ≠ best) :
    score best < score (ritapArgmax score best t) := by
  induction t generalizing best with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    dsimp only [ritapArgmax] at hne ⊢; split_ifs at hne ⊢ with hlt
    · exact lt_of_lt_of_le hlt (le_score_ritapArgmax score a t a List.mem_cons_self)
    · exact ih best hne

private lemma Papers.arxiv_2405_10763.lt_score_ritapArgmax_of_getElem
    {α : Type*} (score : α → ℝ) (best : α) (t : List α) (hnodup : (best :: t).Nodup) {i k : ℕ}
    (hi : i < (best :: t).length) (hk : k < (best :: t).length)
    (hres : (best :: t)[k] = ritapArgmax score best t) (hik : i < k) :
    score (best :: t)[i] < score (ritapArgmax score best t) := by
  induction t generalizing best i k with
  | nil => simp only [List.length_singleton] at hk; omega
  | cons a t ih =>
    have hnodup_at : (a :: t).Nodup := hnodup.of_cons
    have hnodup_bt : (best :: t).Nodup := by
      rw [List.nodup_cons] at hnodup ⊢
      exact ⟨fun hmem ↦ hnodup.1 (List.mem_cons_of_mem a hmem), hnodup_at.of_cons⟩
    dsimp only [ritapArgmax] at hres ⊢
    split_ifs with hlt
    · rw [ite_eq_left hlt] at hres
      obtain ⟨k', hk', hk'_eq⟩ := List.mem_iff_getElem.mp (ritapArgmax_mem score a t)
      have hk_len : k' + 1 < (best :: a :: t).length := Nat.succ_lt_succ hk'
      have hk_eq := hnodup.getElem_inj.mp (show (best :: a :: t)[k] = (best :: a :: t)[k' + 1] by
        simpa [hres] using hk'_eq.symm)
      subst hk_eq
      cases i with
      | zero => exact lt_of_lt_of_le hlt (le_score_ritapArgmax score a t a List.mem_cons_self)
      | succ i' =>
        exact ih a hnodup_at (Nat.succ_lt_succ_iff.mp hi) hk' hk'_eq (Nat.succ_lt_succ_iff.mp hik)
    · rw [ite_eq_right hlt] at hres
      by_cases hbest : ritapArgmax score best t = best
      · have hk0 := hnodup.getElem_inj.mp (show (best :: a :: t)[k] = (best :: a :: t)[0] by
          simp [hres, hbest])
        omega
      · have hbest_lt := score_lt_of_ne_ritapArgmax score best t hbest
        have hres_t : ritapArgmax score best t ∈ t :=
          (List.mem_cons.mp (ritapArgmax_mem score best t)).resolve_left hbest
        obtain ⟨m, hm_t, hm_eq⟩ := List.mem_iff_getElem.mp hres_t
        have hm_len : m + 2 < (best :: a :: t).length := Nat.succ_lt_succ (Nat.succ_lt_succ hm_t)
        have hk_eq := hnodup.getElem_inj.mp (show (best :: a :: t)[k] = (best :: a :: t)[m + 2] by
          simpa [hres] using hm_eq.symm)
        subst hk_eq
        rcases i with _ | _ | i'
        · exact hbest_lt
        · exact lt_of_le_of_lt (not_lt.mp hlt) hbest_lt
        · have hi_bt : i' + 1 < (best :: t).length := by
            simp only [List.length_cons] at hi ⊢; omega
          exact ih best hnodup_bt hi_bt (Nat.succ_lt_succ hm_t) (by simpa using hm_eq) (by omega)

private lemma Papers.arxiv_2405_10763.ritapArgmax_eq_of_spec
    {α : Type*} (score : α → ℝ) (best : α) (t : List α)
    (hnodup : (best :: t).Nodup) {k : ℕ} (hk : k < (best :: t).length)
    (hmax : ∀ i (hi : i < (best :: t).length), score (best :: t)[i] ≤ score (best :: t)[k])
    (htie : ∀ i (hi : i < (best :: t).length), i < k →
      score (best :: t)[i] < score (best :: t)[k]) :
    ritapArgmax score best t = (best :: t)[k] := by
  by_contra hne
  obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp (ritapArgmax_mem score best t)
  have heq : score (best :: t)[m] = score (best :: t)[k] := le_antisymm (hmax m hm) (by
    rw [hm_eq]; exact le_score_ritapArgmax score best t _ (List.getElem_mem hk))
  have hmk_ne : m ≠ k := by rintro rfl; exact hne hm_eq.symm
  rcases lt_or_gt_of_ne hmk_ne with hlt | hgt
  · exact (htie m hm hlt).ne heq
  · have hlt' := lt_score_ritapArgmax_of_getElem score best t hnodup hk hm hm_eq hgt
    rw [← hm_eq] at hlt'
    exact hlt'.ne heq.symm

/-- One greedy `argmax` step for OD pair `(x, y)`: selects the path `pStar` maximizing remaining
flow, decrements its remaining flow by `1`, and increments its assigned integer count by `1`. -/
noncomputable def Papers.arxiv_2405_10763.ritapGreedyPairStep
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (x y : V) (state : (G.Path x y → ℝ) × (G.Path x y → ℕ)) :
    (G.Path x y → ℝ) × (G.Path x y → ℕ) := by
  classical
  exact match (Finset.univ : Finset (G.Path x y)).toList with
  | [] => state
  | a :: t =>
    let pStar := ritapArgmax state.1 a t
    (Function.update state.1 pStar (state.1 pStar - 1),
     Function.update state.2 pStar (state.2 pStar + 1))

theorem Papers.arxiv_2405_10763.toList_ne_nil_of_pos
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) :
    (Finset.univ : Finset (G.Path x y)).toList ≠ [] := by
  intro hemp
  have hne : Nonempty (G.Path x y) := by
    by_contra hnot
    have hemp_inst : IsEmpty (G.Path x y) := not_nonempty_iff.mp hnot
    have hsum : (D x y : ℝ) = 0 := by simpa using (h.demand_eq x y).symm
    have hposR : (0 : ℝ) < (D x y : ℝ) := Nat.cast_pos.mpr hpos
    linarith
  obtain ⟨p₀⟩ := hne
  have hmem : p₀ ∈ (Finset.univ : Finset (G.Path x y)).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ p₀)
  rw [hemp] at hmem
  exact List.not_mem_nil hmem

private lemma Papers.arxiv_2405_10763.ritapGreedyPairStep_of_cons
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (x y : V) {a : G.Path x y} {t : List (G.Path x y)}
    (hlist : (Finset.univ : Finset (G.Path x y)).toList = a :: t)
    (state : (G.Path x y → ℝ) × (G.Path x y → ℕ)) :
    ritapGreedyPairStep x y state = by
      classical
      exact (Function.update state.1 (ritapArgmax state.1 a t)
        (state.1 (ritapArgmax state.1 a t) - 1),
       Function.update state.2 (ritapArgmax state.1 a t)
        (state.2 (ritapArgmax state.1 a t) + 1)) := by
  classical
  rw [ritapGreedyPairStep, hlist]

private lemma Papers.arxiv_2405_10763.sum_ritapGreedyPairRun_snd
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) (k : ℕ) :
    ∑ p : G.Path x y, ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 p = k := by
  classical
  obtain ⟨a, t, hlist⟩ := List.exists_cons_of_ne_nil (toList_ne_nil_of_pos h hpos)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ritapGreedyPairStep_of_cons x y hlist]
    dsimp only
    set pStar := ritapArgmax ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 a t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pStar), Function.update_self]
    have hcongr :
        (∑ p ∈ Finset.univ.erase pStar,
          Function.update ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 pStar
            (((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 pStar + 1) p) =
          ∑ p ∈ Finset.univ.erase pStar,
            ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hcongr]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (G.Path x y))
      (fun p ↦ ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 p)
      (Finset.mem_univ pStar)
    omega

/-- Greedy `O(M)` RITAP integer projection: for each
origin-destination pair `(x, y)`, iteratively assigns `D x y` unit path flows by picking the path
with maximum remaining flow and decrementing its remaining flow by `1`. -/
noncomputable def Papers.arxiv_2405_10763.ritapGreedyProject
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) : ItapPathFlow G D where
  flow x y p := ((ritapGreedyPairStep x y)^[D x y] (h.flow x y, fun _ ↦ 0)).2 p
  demand_eq x y := by
    by_cases hpos : 0 < D x y
    · exact sum_ritapGreedyPairRun_snd h hpos (D x y)
    · have hzero : D x y = 0 := Nat.eq_zero_of_not_pos hpos
      simp [hzero]

private lemma Papers.arxiv_2405_10763.ritapGreedyPairRun_invariant
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) (k : ℕ) (p : G.Path x y) :
    ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 p =
      ((natFloorFlow h x y p : ℝ) -
        (((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 p : ℝ)) +
        fracFlow h x y p := by
  classical
  obtain ⟨a, t, hlist⟩ := List.exists_cons_of_ne_nil (toList_ne_nil_of_pos h hpos)
  induction k generalizing p with
  | zero => simp [natFloorFlow_add_fracFlow h x y p]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ritapGreedyPairStep_of_cons x y hlist]
    dsimp only
    set pStar := ritapArgmax ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 a t
    by_cases hp : p = pStar
    · subst hp
      rw [Function.update_self, Function.update_self, ih pStar, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne hp, Function.update_of_ne hp, ih p]

private lemma Papers.arxiv_2405_10763.ritapGreedyPairRun_phase1_le
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) {k : ℕ}
    (hk : k ≤ ∑ p : G.Path x y, natFloorFlow h x y p) (p : G.Path x y) :
    ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 p ≤ natFloorFlow h x y p := by
  classical
  obtain ⟨a, t, hlist⟩ := List.exists_cons_of_ne_nil (toList_ne_nil_of_pos h hpos)
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have ih_k := ih (Nat.le_of_succ_le hk)
    have hex : ∃ q : G.Path x y,
        ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 q < natFloorFlow h x y q := by
      by_contra hnot
      push Not at hnot
      have hsum_eq :
          ∑ q : G.Path x y, ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 q =
            ∑ q : G.Path x y, natFloorFlow h x y q :=
        Finset.sum_congr rfl fun q _ ↦ le_antisymm (ih_k q) (hnot q)
      rw [sum_ritapGreedyPairRun_snd h hpos k] at hsum_eq
      omega
    obtain ⟨q₀, hq₀⟩ := hex
    have hq₀_ge : (1 : ℝ) ≤ ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 q₀ := by
      rw [ritapGreedyPairRun_invariant h hpos k q₀]
      have hcast :
          (((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 q₀ : ℝ) + 1 ≤
            (natFloorFlow h x y q₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq₀
      linarith [fracFlow_nonneg h x y q₀]
    rw [Function.iterate_succ_apply', ritapGreedyPairStep_of_cons x y hlist]
    dsimp only
    set pStar := ritapArgmax ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 a t
    by_cases hp : p = pStar
    · subst hp
      rw [Function.update_self]
      have hmax :
          ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 q₀ ≤
            ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 pStar :=
        le_score_ritapArgmax _ a t q₀ (hlist ▸ Finset.mem_toList.mpr (Finset.mem_univ q₀))
      by_contra hnot
      have heq :
          ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).2 pStar =
            natFloorFlow h x y pStar := le_antisymm (ih_k pStar) (Nat.not_lt.mp hnot)
      have hrem :
          ((ritapGreedyPairStep x y)^[k] (h.flow x y, fun _ ↦ 0)).1 pStar =
            fracFlow h x y pStar := by
        rw [ritapGreedyPairRun_invariant h hpos k pStar, heq, sub_self, zero_add]
      linarith [fracFlow_lt_one h x y pStar]
    · rw [Function.update_of_ne hp]
      exact ih_k p

private lemma Papers.arxiv_2405_10763.ritapGreedyPairRun_phase1_eq
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) (p : G.Path x y) :
    ((ritapGreedyPairStep x y)^[∑ q : G.Path x y, natFloorFlow h x y q]
      (h.flow x y, fun _ ↦ 0)).2 p = natFloorFlow h x y p ∧
    ((ritapGreedyPairStep x y)^[∑ q : G.Path x y, natFloorFlow h x y q]
      (h.flow x y, fun _ ↦ 0)).1 p = fracFlow h x y p := by
  let Q := ∑ q : G.Path x y, natFloorFlow h x y q
  have hle := ritapGreedyPairRun_phase1_le h hpos (le_refl Q)
  have hsum := sum_ritapGreedyPairRun_snd h hpos Q
  have heq :
      ((ritapGreedyPairStep x y)^[Q] (h.flow x y, fun _ ↦ 0)).2 p = natFloorFlow h x y p := by
    by_contra hne
    exact (Finset.sum_lt_sum (fun q _ ↦ hle q)
      ⟨p, Finset.mem_univ p, lt_of_le_of_ne (hle p) hne⟩).ne hsum
  refine ⟨heq, ?_⟩
  rw [ritapGreedyPairRun_invariant h hpos Q p, heq, sub_self, zero_add]

private lemma Papers.arxiv_2405_10763.sublist_pair_of_getElem
    {α : Type*} (l : List α) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    List.Sublist [l[i], l[j]] l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (lt_irrefl 0 hij)
      | succ j' =>
        exact List.Sublist.cons_cons a
          (List.singleton_sublist.mpr (List.getElem_mem (Nat.succ_lt_succ_iff.mp hj)))
    | succ i' =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j' =>
        exact List.Sublist.cons a
          (ih (Nat.succ_lt_succ_iff.mp hij) (Nat.succ_lt_succ_iff.mp hj))

private lemma Papers.arxiv_2405_10763.not_sublist_pair_comm_of_nodup
    {α : Type*} {l : List α} (hnodup : l.Nodup) {a b : α} (hab : a ≠ b)
    (h1 : List.Sublist [a, b] l) : ¬ List.Sublist [b, a] l := by
  induction l with
  | nil => intro h2; cases h2
  | cons x t ih =>
    rw [List.nodup_cons] at hnodup
    intro h2
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hnodup.2 h1' h2'
      | cons_cons _ _ =>
        exact hnodup.1 (List.singleton_sublist.mp (List.Sublist.trans (by simp) h1'))
    | cons_cons _ _ =>
      cases h2 with
      | cons _ h2' =>
        exact hnodup.1 (List.singleton_sublist.mp (List.Sublist.trans (by simp) h2'))
      | cons_cons _ _ => exact hab rfl

private lemma Papers.arxiv_2405_10763.take_succ_eq_append
    {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j' =>
      rw [List.take_succ_cons, List.take_succ_cons, ih (Nat.succ_lt_succ_iff.mp hj)]; rfl

private lemma Papers.arxiv_2405_10763.ritapSortedPaths_idx_lt_of_eq
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) {x y : V} {i j i₀ j₀ : ℕ}
    (hi : i < (ritapSortedPaths h x y).length) (hj : j < (ritapSortedPaths h x y).length)
    (hi₀ : i₀ < (Finset.univ : Finset (G.Path x y)).toList.length)
    (hj₀ : j₀ < (Finset.univ : Finset (G.Path x y)).toList.length)
    (hi_eq : (ritapSortedPaths h x y)[i] = (Finset.univ : Finset (G.Path x y)).toList[i₀])
    (hj_eq : (ritapSortedPaths h x y)[j] = (Finset.univ : Finset (G.Path x y)).toList[j₀])
    (heq : fracFlow h x y (ritapSortedPaths h x y)[i] =
      fracFlow h x y (ritapSortedPaths h x y)[j])
    (hij₀ : i₀ < j₀) : i < j := by
  classical
  have hab : (ritapSortedPaths h x y)[i] ≠ (ritapSortedPaths h x y)[j] := by
    intro h_ab
    have h_nat := (Finset.nodup_toList (Finset.univ : Finset (G.Path x y))).getElem_inj.mp
      (hi_eq.symm.trans (h_ab.trans hj_eq))
    omega
  have hsubL : List.Sublist [(ritapSortedPaths h x y)[i], (ritapSortedPaths h x y)[j]]
      (Finset.univ : Finset (G.Path x y)).toList := by
    rw [hi_eq, hj_eq]; exact sublist_pair_of_getElem _ hij₀ hj₀
  have htot : Std.Total (fun p q : G.Path x y ↦ fracFlow h x y q ≤ fracFlow h x y p) :=
    ⟨fun p q ↦ le_total _ _⟩
  have htrans : IsTrans (G.Path x y) (fun p q ↦ fracFlow h x y q ≤ fracFlow h x y p) :=
    ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have hsubS := List.pair_sublist_insertionSort
    (r := fun p q ↦ fracFlow h x y q ≤ fracFlow h x y p) (le_of_eq heq.symm) hsubL
  by_contra hnot
  rcases lt_or_gt_of_ne (fun (hji : j = i) ↦ hab (by subst hji; rfl)) with hji | hij
  · exact not_sublist_pair_comm_of_nodup (ritapSortedPaths_nodup h x y) hab hsubS
      (sublist_pair_of_getElem _ hji hi)
  · exact hnot hij

private lemma Papers.arxiv_2405_10763.ritapGreedyPairRun_phase2
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ)))
    {x y : V} (hpos : 0 < D x y) (j : ℕ) (hj : j ≤ remUnits h x y) (p : G.Path x y) :
    let Q := ∑ q : G.Path x y, natFloorFlow h x y q
    (p ∈ (ritapSortedPaths h x y).take j →
      ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).2 p =
        natFloorFlow h x y p + 1 ∧
      ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).1 p =
        fracFlow h x y p - 1) ∧
    (p ∉ (ritapSortedPaths h x y).take j →
      ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).2 p =
        natFloorFlow h x y p ∧
      ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).1 p =
        fracFlow h x y p) := by
  classical
  intro Q
  obtain ⟨a, t, hlist⟩ := List.exists_cons_of_ne_nil (toList_ne_nil_of_pos h hpos)
  induction j generalizing p with
  | zero =>
    refine ⟨fun hmem ↦ False.elim (by simp at hmem), fun _ ↦ ritapGreedyPairRun_phase1_eq h hpos p⟩
  | succ j ih =>
    have hj_le : j ≤ remUnits h x y := Nat.le_of_succ_le hj
    have hj_S : j < (ritapSortedPaths h x y).length :=
      lt_of_lt_of_le hj (remUnits_le_ritapSortedPaths_length h x y)
    let S := ritapSortedPaths h x y
    let pStar := S[j]
    have hpStar_notMem : pStar ∉ S.take j := by
      intro hmem
      obtain ⟨m, hm_min, hm_eq⟩ := List.mem_take_iff_getElem.mp hmem
      have hmj := (ritapSortedPaths_nodup h x y).getElem_inj.mp hm_eq
      have hm_j : m < j := lt_of_lt_of_le hm_min (Nat.min_le_left _ _)
      omega
    have hpStar_pos : 0 < fracFlow h x y pStar :=
      pos_fracFlow_of_mem_take_ritapSortedPaths h
        (List.mem_take_iff_getElem.mpr ⟨j, lt_min hj hj_S, rfl⟩)
    have hpStar_at : pStar ∈ a :: t := hlist ▸ Finset.mem_toList.mpr (Finset.mem_univ pStar)
    obtain ⟨kStar, hkStar_len, hkStar_eq⟩ := List.mem_iff_getElem.mp hpStar_at
    have hnodup_at : (a :: t).Nodup := hlist ▸ Finset.nodup_toList _
    have hval_at : ∀ u : G.Path x y,
        ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).1 u =
          if u ∈ S.take j then fracFlow h x y u - 1 else fracFlow h x y u := by
      intro u
      by_cases hu : u ∈ S.take j
      · rw [ite_eq_left hu]; exact (ih hj_le u).1 hu |>.2
      · rw [ite_eq_right hu]; exact (ih hj_le u).2 hu |>.2
    have hargmax :
        ritapArgmax ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).1 a t =
          pStar := by
      rw [← hkStar_eq]
      refine ritapArgmax_eq_of_spec
        ((ritapGreedyPairStep x y)^[Q + j] (h.flow x y, fun _ ↦ 0)).1 a t hnodup_at hkStar_len ?_ ?_
      · intro i hi
        let u := (a :: t)[i]
        rw [hkStar_eq, hval_at u, hval_at pStar, ite_eq_right hpStar_notMem]
        by_cases hu : u ∈ S.take j
        · rw [ite_eq_left hu]; linarith [fracFlow_lt_one h x y u]
        · rw [ite_eq_right hu]
          obtain ⟨m, hm_S, hm_eq⟩ := List.mem_iff_getElem.mp (mem_ritapSortedPaths h u)
          rcases lt_trichotomy m j with hmj | rfl | hjm
          · exact False.elim (hu (List.mem_take_iff_getElem.mpr ⟨m, lt_min hmj hm_S, hm_eq⟩))
          · exact le_of_eq (congrArg (fracFlow h x y) hm_eq.symm)
          · have hpair := (List.pairwise_iff_getElem.mp (ritapSortedPaths_pairwise h x y))
              j m hj_S hm_S hjm
            simpa [pStar, S, hm_eq] using hpair
      · intro i hi hik
        let u := (a :: t)[i]
        rw [hkStar_eq, hval_at u, hval_at pStar, ite_eq_right hpStar_notMem]
        by_cases hu : u ∈ S.take j
        · rw [ite_eq_left hu]; linarith [fracFlow_lt_one h x y u]
        · rw [ite_eq_right hu]
          obtain ⟨m, hm_S, hm_eq⟩ := List.mem_iff_getElem.mp (mem_ritapSortedPaths h u)
          have hmj_ne : m ≠ j := by
            rintro rfl
            have hik_eq := hnodup_at.getElem_inj.mp (hm_eq.symm.trans hkStar_eq.symm)
            omega
          have hjm : j < m := by
            by_contra hnot
            exact hu (List.mem_take_iff_getElem.mpr
              ⟨m, lt_min (lt_of_le_of_ne (not_lt.mp hnot) hmj_ne) hm_S, hm_eq⟩)
          have hpair := (List.pairwise_iff_getElem.mp (ritapSortedPaths_pairwise h x y))
            j m hj_S hm_S hjm
          rcases eq_or_lt_of_le hpair with heq | hlt
          · have hiL : i < (Finset.univ : Finset (G.Path x y)).toList.length := by
              rw [hlist]; exact hi
            have hkL : kStar < (Finset.univ : Finset (G.Path x y)).toList.length := by
              rw [hlist]; exact hkStar_len
            have hkStar_eq' : (Finset.univ : Finset (G.Path x y)).toList[kStar]'hkL =
                (ritapSortedPaths h x y)[j] := by
              simp only [hlist]; exact hkStar_eq
            have hmj_lt := ritapSortedPaths_idx_lt_of_eq h hm_S hj_S hiL hkL
              (by simp [hm_eq, hlist, u]) hkStar_eq'.symm (by simpa [pStar, hm_eq] using heq) hik
            omega
          · simpa [pStar, S, hm_eq] using hlt
    have htake : S.take (j + 1) = S.take j ++ [pStar] := take_succ_eq_append S hj_S
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ritapGreedyPairStep_of_cons x y hlist]
    dsimp only
    rw [hargmax]
    by_cases hp : p = pStar
    · subst hp
      rw [Function.update_self, Function.update_self]
      have hp_in : pStar ∈ S.take (j + 1) := by rw [htake]; simp
      refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hnot ↦ False.elim (hnot hp_in)⟩
      · rw [(ih hj_le pStar).2 hpStar_notMem |>.1]
      · rw [(ih hj_le pStar).2 hpStar_notMem |>.2]
    · have hmem_iff : (p ∈ S.take (j + 1)) ↔ (p ∈ S.take j) := by
        rw [htake, List.mem_append, List.mem_singleton]
        exact ⟨fun h_or ↦ h_or.resolve_right hp, Or.inl⟩
      rw [Function.update_of_ne hp, Function.update_of_ne hp, hmem_iff]
      exact ih hj_le p

/-- Exact equivalence between the greedy `O(M)` RITAP projection `ritapGreedyProject` and the
demand-grouped descending-fraction projection `ritapProject`. -/
theorem Papers.arxiv_2405_10763.ritapGreedyProject_eq_ritapProject
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} (h : TapPathFlow G (fun x y ↦ (D x y : ℝ))) :
    ritapGreedyProject h = ritapProject h := by
  classical
  ext x y p
  by_cases hpos : 0 < D x y
  · have hdem := sum_natFloorFlow_add_remUnits h x y
    have hphase2 := ritapGreedyPairRun_phase2 h hpos (remUnits h x y) le_rfl p
    dsimp only at hphase2
    rw [hdem] at hphase2
    dsimp only [ritapGreedyProject]
    rw [ritapProject_flow_def]
    by_cases hp : p ∈ (ritapSortedPaths h x y).take (remUnits h x y)
    · rw [ite_eq_left hp]; exact (hphase2.1 hp).1
    · rw [ite_eq_right hp]; exact (hphase2.2 hp).1
  · have hzero : D x y = 0 := Nat.eq_zero_of_not_pos hpos
    have hrem : remUnits h x y = 0 := by rw [remUnits_def, hzero]; simp
    have hfloor : natFloorFlow h x y p = 0 := by
      have hsum0 : ∑ q : G.Path x y, h.flow x y q = 0 := by
        rw [h.demand_eq x y, hzero, Nat.cast_zero]
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ h.nonneg x y q).mp hsum0 p
        (Finset.mem_univ p)
      simp [natFloorFlow_def, hp0]
    dsimp only [ritapGreedyProject]
    rw [ritapProject_flow_def, hzero, hrem, hfloor]; simp

theorem Papers.arxiv_2405_10763.demandMatrixOfOD_pos_of_mem
    {V : Type*} {M : ℕ} (od : Fin M → V × V) (μ : Fin M) :
    0 < demandMatrixOfOD od (od μ).1 (od μ).2 := by
  classical
  rw [demandMatrixOfOD_def]
  exact Finset.card_pos.mpr ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Prefix state table of the `O(M)` commuter-level greedy RITAP algorithm after `k` steps. -/
noncomputable def Papers.arxiv_2405_10763.ritapGreedyTable
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ))) :
    ℕ → ∀ x y : V, (G.Path x y → ℝ) × (G.Path x y → ℕ)
  | 0 => fun x y ↦ (h.flow x y, fun _ ↦ 0)
  | k + 1 => fun u v ↦ by
    classical
    exact if hk : k < M then
      if od ⟨k, hk⟩ = (u, v) then ritapGreedyPairStep u v (ritapGreedyTable od h k u v)
      else ritapGreedyTable od h k u v
    else ritapGreedyTable od h k u v

private lemma Papers.arxiv_2405_10763.ritapGreedyTable_succ_of_lt
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ)))
    {k : ℕ} (hk : k < M) (u v : V) [Decidable (od ⟨k, hk⟩ = (u, v))] :
    ritapGreedyTable od h (k + 1) u v =
      if od ⟨k, hk⟩ = (u, v) then ritapGreedyPairStep u v (ritapGreedyTable od h k u v)
      else ritapGreedyTable od h k u v := by
  rw [ritapGreedyTable]; dsimp only; rw [dite_eq_left hk]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma Papers.arxiv_2405_10763.card_filter_lt_succ_of_pos
    {M : ℕ} {P : Fin M → Prop} [DecidablePred P] {k : ℕ} (hk : k < M) (hP : P ⟨k, hk⟩) :
    #{μ : Fin M | μ.1 < k + 1 ∧ P μ} = #{μ : Fin M | μ.1 < k ∧ P μ} + 1 := by
  have hset : Finset.univ.filter (fun μ : Fin M ↦ μ.1 < k + 1 ∧ P μ) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun μ : Fin M ↦ μ.1 < k ∧ P μ)) := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨h_lt, h_p⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h_lt with hlt | heq
      · exact Or.inr ⟨hlt, h_p⟩
      · exact Or.inl heq
    · rintro (heq | ⟨hlt, h_p⟩)
      · obtain rfl : μ = ⟨k, hk⟩ := Fin.ext heq; exact ⟨Nat.lt_succ_self k, hP⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, h_p⟩
  have hnot : (⟨k, hk⟩ : Fin M) ∉ Finset.univ.filter (fun μ : Fin M ↦ μ.1 < k ∧ P μ) := by simp
  rw [hset, Finset.card_insert_of_notMem hnot, add_comm]

private lemma Papers.arxiv_2405_10763.card_filter_lt_succ_of_neg
    {M : ℕ} {P : Fin M → Prop} [DecidablePred P] {k : ℕ} (hk : k < M) (hP : ¬ P ⟨k, hk⟩) :
    #{μ : Fin M | μ.1 < k + 1 ∧ P μ} = #{μ : Fin M | μ.1 < k ∧ P μ} := by
  have hset : Finset.univ.filter (fun μ : Fin M ↦ μ.1 < k + 1 ∧ P μ) =
      Finset.univ.filter (fun μ : Fin M ↦ μ.1 < k ∧ P μ) := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
    · exact hlt
    · obtain rfl : μ = ⟨k, hk⟩ := Fin.ext heq; exact False.elim (hP h2)
  rw [hset]

private lemma Papers.arxiv_2405_10763.ritapGreedyTable_eq_pairRun
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ)))
    {k : ℕ} (hk : k ≤ M) (u v : V) :
    ritapGreedyTable od h k u v =
      (ritapGreedyPairStep u v)^[by classical exact #{μ : Fin M | μ.1 < k ∧ od μ = (u, v)}]
        (h.flow u v, fun _ ↦ 0) := by
  classical
  induction k with
  | zero => simp [ritapGreedyTable]
  | succ k ih =>
    have hk_lt : k < M := Nat.lt_of_succ_le hk
    rw [ritapGreedyTable_succ_of_lt od h hk_lt u v, ih (Nat.le_of_succ_le hk)]
    by_cases hxy : od ⟨k, hk_lt⟩ = (u, v)
    · rw [ite_eq_left hxy, card_filter_lt_succ_of_pos hk_lt hxy, Function.iterate_succ_apply']
    · rw [ite_eq_right hxy, card_filter_lt_succ_of_neg hk_lt hxy]

/-- Evaluates `ritapArgmax score` on a nonempty list `l` witnessed by `hne : l ≠ []`. -/
noncomputable def Papers.arxiv_2405_10763.listArgmax
    {α : Type*} (score : α → ℝ) : (l : List α) → l ≠ [] → α
  | [], hne => False.elim (hne rfl)
  | a :: t, _ => ritapArgmax score a t

/-- Commuter-level greedy RITAP assignment: iterates over
commuters `μ = 0, ..., M - 1`, assigning each commuter `μ` to the path in `G.Path (od μ).1 (od μ).2`
with largest remaining flow and decrementing that path's remaining flow by `1`. -/
noncomputable def Papers.arxiv_2405_10763.ritapGreedyConfig
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ)))
    (μ : Fin M) : G.Path (od μ).1 (od μ).2 :=
  listArgmax (ritapGreedyTable od h μ.1 (od μ).1 (od μ).2).1
    (Finset.univ : Finset (G.Path (od μ).1 (od μ).2)).toList
    (toList_ne_nil_of_pos h (demandMatrixOfOD_pos_of_mem od μ))

private lemma Papers.arxiv_2405_10763.ritapGreedyConfig_eq_of_cons
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ)))
    (μ : Fin M) {a : G.Path (od μ).1 (od μ).2} {t : List (G.Path (od μ).1 (od μ).2)}
    (hlist : (Finset.univ : Finset (G.Path (od μ).1 (od μ).2)).toList = a :: t) :
    ritapGreedyConfig od h μ = ritapArgmax (ritapGreedyTable od h μ.1 (od μ).1 (od μ).2).1 a t := by
  rw [ritapGreedyConfig]
  exact (by rintro _ _ rfl; rfl :
    ∀ (l : List (G.Path (od μ).1 (od μ).2)) (hne : l ≠ []),
      l = a :: t → listArgmax (ritapGreedyTable od h μ.1 (od μ).1 (od μ).2).1 l hne =
        ritapArgmax (ritapGreedyTable od h μ.1 (od μ).1 (od μ).2).1 a t) _ _ hlist

private lemma Papers.arxiv_2405_10763.itapPathFlowOfConfig_ritapGreedyConfig_prefix
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ)))
    {k : ℕ} (hk : k ≤ M) (x y : V) (p : G.Path x y) :
    (by classical exact #{μ : Fin M | μ.1 < k ∧
      (⟨(od μ).1, (od μ).2, ritapGreedyConfig od h μ⟩ :
        (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩}) =
      (ritapGreedyTable od h k x y).2 p := by
  classical
  induction k with
  | zero => simp [ritapGreedyTable]
  | succ k ih =>
    have hk_lt : k < M := Nat.lt_of_succ_le hk
    let μ₀ : Fin M := ⟨k, hk_lt⟩
    rw [ritapGreedyTable_succ_of_lt od h hk_lt x y]
    by_cases hxy : od μ₀ = (x, y)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy; cases h1; cases h2
      obtain ⟨a, t, hlist⟩ :=
        List.exists_cons_of_ne_nil (toList_ne_nil_of_pos h (demandMatrixOfOD_pos_of_mem od μ₀))
      rw [ite_eq_left rfl, ritapGreedyPairStep_of_cons _ _ hlist,
        ← ritapGreedyConfig_eq_of_cons od h μ₀ hlist]
      dsimp only
      by_cases hp : p = ritapGreedyConfig od h μ₀
      · subst hp; rw [Function.update_self, ← ih (Nat.le_of_succ_le hk)]
        exact card_filter_lt_succ_of_pos hk_lt rfl
      · rw [Function.update_of_ne hp, ← ih (Nat.le_of_succ_le hk)]
        refine card_filter_lt_succ_of_neg hk_lt fun h_sig ↦ hp ?_
        exact (eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h_sig).2)).2).symm
    · rw [ite_eq_right hxy, ← ih (Nat.le_of_succ_le hk)]
      refine card_filter_lt_succ_of_neg hk_lt fun h_sig ↦ hxy ?_
      have h1 : (od μ₀).1 = x := (Sigma.ext_iff.mp h_sig).1
      have h2 : (od μ₀).2 = y := by
        have hsnd := (Sigma.ext_iff.mp h_sig).2; cases h1
        exact (Sigma.ext_iff.mp (eq_of_heq hsnd)).1
      exact Prod.ext h1 h2

/-- The commuter-level greedy RITAP assignment `ritapGreedyConfig od h` induces the exact same
integer path flow as `ritapGreedyProject h` (and hence `ritapProject h`). -/
theorem Papers.arxiv_2405_10763.itapPathFlowOfConfig_ritapGreedyConfig
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V) (h : TapPathFlow G (fun x y ↦ (demandMatrixOfOD od x y : ℝ))) :
    itapPathFlowOfConfig od (ritapGreedyConfig od h) = ritapGreedyProject h := by
  classical
  ext x y p; rw [itapPathFlowOfConfig_flow]
  have hpre := itapPathFlowOfConfig_ritapGreedyConfig_prefix od h le_rfl x y p
  have htab := ritapGreedyTable_eq_pairRun od h le_rfl x y
  have hfilt1 : Finset.univ.filter (fun μ : Fin M ↦
        (⟨(od μ).1, (od μ).2, ritapGreedyConfig od h μ⟩ :
          (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩) =
      Finset.univ.filter (fun μ : Fin M ↦ μ.1 < M ∧
        (⟨(od μ).1, (od μ).2, ritapGreedyConfig od h μ⟩ :
          (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩) := by ext μ; simp
  have hfilt2 : Finset.univ.filter (fun μ : Fin M ↦ μ.1 < M ∧ od μ = (x, y)) =
      Finset.univ.filter (fun μ : Fin M ↦ od μ = (x, y)) := by ext μ; simp
  rw [hfilt1, hpre, htab, hfilt2, ← demandMatrixOfOD_def]; dsimp only [ritapGreedyProject]

/-- Intended-domain witness on `C_4` (`SimpleGraph.cycleGraph 4`) with quadratic congestion cost
`φ(x) = x ^ 2` (`φ'(x) = 2 * x`) and fractional TAP flow: verifies non-vacuity of the Frank-Wolfe
linearized bound (`fwLowerBound_le_energy`) and exact agreement of `ritapProject` and
`ritapGreedyProject` (`ritapGreedyProject_eq_ritapProject`) with `remUnits = 1`. -/
theorem Papers.arxiv_2405_10763.c4RitapWitness :
    let G := SimpleGraph.cycleGraph 4
    let D : Fin 4 → Fin 4 → ℕ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
    let DR : Fin 4 → Fin 4 → ℝ := fun x y ↦ (D x y : ℝ)
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let φ' : ℝ → ℝ := fun x ↦ 2 * x
    ∃ (hTap : TapPathFlow G DR) (hD_conn : ∀ x y : Fin 4, 0 < DR x y → Nonempty (G.Path x y)),
      remUnits hTap 0 2 = 1 ∧ ritapGreedyProject hTap = ritapProject hTap ∧
      fwLowerBound G DR (fun x y ↦ Nat.cast_nonneg (D x y)) hD_conn φ φ' hTap.edgeFlow ≤
        energy G φ (ritapProject hTap).toTapPathFlow.edgeFlow := by
  intro G D DR φ φ'
  have hD_nonneg : ∀ x y : Fin 4, 0 ≤ DR x y := fun x y ↦ Nat.cast_nonneg _
  have hD_conn : ∀ x y : Fin 4, 0 < DR x y → Nonempty (G.Path x y) := by
    intro x y hpos; dsimp only [DR, D] at hpos; split_ifs at hpos with hxy
    · obtain ⟨rfl, rfl⟩ := hxy
      exact ⟨⟨@SimpleGraph.Walk.cons _ G 0 1 2 (by decide)
        (@SimpleGraph.Walk.cons _ G 1 2 2 (by decide) SimpleGraph.Walk.nil),
        by simp [G, SimpleGraph.Walk.cons_isPath_iff]⟩⟩
    · norm_num at hpos
  obtain ⟨hTap, hsupp⟩ := exists_tapPathFlow_supportPathCount_eq_card G DR hD_nonneg hD_conn
    (by norm_num [DR, D] : 0 < DR 0 2)
  refine ⟨hTap, hD_conn, ?_, ritapGreedyProject_eq_ritapProject hTap, ?_⟩
  · classical
    let p₁ : G.Path 0 2 := ⟨@SimpleGraph.Walk.cons _ G 0 1 2 (by decide)
      (@SimpleGraph.Walk.cons _ G 1 2 2 (by decide) SimpleGraph.Walk.nil),
      by simp [G, SimpleGraph.Walk.cons_isPath_iff]⟩
    let p₂ : G.Path 0 2 := ⟨@SimpleGraph.Walk.cons _ G 0 3 2 (by decide)
      (@SimpleGraph.Walk.cons _ G 3 2 2 (by decide) SimpleGraph.Walk.nil),
      by simp [G, SimpleGraph.Walk.cons_isPath_iff]⟩
    have hne : p₁ ≠ p₂ := fun heq ↦ by
      have hsnd := congrArg (fun q : G.Path 0 2 ↦ q.1.snd) heq; simp [p₁, p₂] at hsnd
    have hfilt_univ :
        Finset.univ.filter (fun p : G.Path 0 2 ↦ 0 < hTap.flow 0 2 p) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_; rw [← Finset.card_univ, supportPathCount_def] at hsupp
      exact hsupp
    have hpos_all : ∀ p : G.Path 0 2, 0 < hTap.flow 0 2 p := fun p ↦ by
      have hp_univ : p ∈ (Finset.univ : Finset (G.Path 0 2)) := Finset.mem_univ p
      rw [← hfilt_univ, Finset.mem_filter] at hp_univ; exact hp_univ.2
    have hsum_one : ∑ p : G.Path 0 2, hTap.flow 0 2 p = 1 := by
      simpa [DR, D] using hTap.demand_eq 0 2
    have hfloor_zero : ∀ p : G.Path 0 2, natFloorFlow hTap 0 2 p = 0 := fun p ↦ by
      obtain ⟨q, hqp⟩ : ∃ q : G.Path 0 2, q ≠ p :=
        if hp1 : p = p₁ then ⟨p₂, hp1 ▸ hne.symm⟩ else ⟨p₁, Ne.symm hp1⟩
      have hle_sum : hTap.flow 0 2 p + hTap.flow 0 2 q ≤ ∑ r : G.Path 0 2, hTap.flow 0 2 r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)]
        linarith [Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ.erase p).erase q) ↦
          hTap.nonneg 0 2 r]
      rw [natFloorFlow_def, Nat.floor_eq_zero]; linarith [hpos_all q]
    rw [remUnits_def]; simp [D, hfloor_zero]
  · exact fwLowerBound_le_energy G DR hD_nonneg hD_conn (convexOn_pow 2)
      (fun e _ ↦ by simpa [φ, φ'] using hasDerivAt_pow 2 (hTap.edgeFlow e))
      (fun e _ ↦ hTap.edgeFlow_nonneg e) ⟨(ritapProject hTap).toTapPathFlow, rfl⟩

end
