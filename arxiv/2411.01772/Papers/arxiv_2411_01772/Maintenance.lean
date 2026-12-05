module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilan Shen, Boyang Li, Xi Zhang, "Joint
   optimization for production operations considering reworking", arXiv:2411.01772,
   https://arxiv.org/abs/2411.01772v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01772.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preventive Maintenance Suspension Criterion and Proposition 2

Formalizes Section 5.3.2 (Proposition 2 and the PM-suspension period) and Appendix E of
*Joint optimization for production operations considering reworking* (`arXiv:2411.01772`):

1. **PM-suspension ratio and lifecycle fitness**: defines `pmSuspensionRatio`
   (`ς^m = min (T^{pm} / T^c) (C^{pm} / C^c)`), `InPMSuspensionPeriod`
   (`n^{pm} / n^c < ς^m`), and single-machine `lifecycleFitness` (`n^2 / (T * C)`), matching
   the static/rescheduling fitness structure (`reschedFitness` / Eq. `(31)`).
2. **Appendix E proof chain and Proposition 2**: proves each algebraic inequality step from
   Appendix E `(E.2)–(E.7)` and derives `proposition2_fitness_strict`, establishing that
   suspending preventive maintenance strictly maximizes `lifecycleFitness` (and equivalently
   minimizes `1 / lifecycleFitness` when processed job counts are positive) over the binary
   decision `PMDecision` (`suspendPM` vs. `performPM`).
3. **Sharpness, boundary equality, converse, and benchmark witnesses**: proves exact boundary
   equality when `T^{pm} / T^c = C^{pm} / C^c` (`proposition2_boundary_eq`), strict optimality
   of suspending PM at the boundary when `T^{pm} / T^c ≠ C^{pm} / C^c`
   (`proposition2_boundary_strict_of_ne`), strict optimality of performing PM above
   `max (T^{pm} / T^c) (C^{pm} / C^c)` (`proposition2_converse_lt`), ambiguity in the open
   interval between `min` and `max`, necessity of `0 ≤ n^c + n^{pm}`, and concrete numerical
   witnesses on machine `0` of `benchmarkParams4` (`Table 9` in `Appendix I`, equation prefix `D2`).

## Main declarations

- `Papers.arxiv_2411_01772.pmSuspensionRatio`,
  `Papers.arxiv_2411_01772.InPMSuspensionPeriod`,
  `Papers.arxiv_2411_01772.lifecycleFitness`.
- `Papers.arxiv_2411_01772.PMDecision`, `Papers.arxiv_2411_01772.decisionJobs`,
  `Papers.arxiv_2411_01772.decisionTime`, `Papers.arxiv_2411_01772.decisionCost`,
  `Papers.arxiv_2411_01772.decisionFitness`.
- `Papers.arxiv_2411_01772.proposition2_fitness_strict`,
  `Papers.arxiv_2411_01772.suspendPM_strict_max_fitness_of_inPMSuspensionPeriod`,
  `Papers.arxiv_2411_01772.exists_optimal_suspendPM_of_inPMSuspensionPeriod`.
- `Papers.arxiv_2411_01772.proposition2_boundary_eq`,
  `Papers.arxiv_2411_01772.proposition2_boundary_strict_of_ne`,
  `Papers.arxiv_2411_01772.proposition2_converse_lt`,
  `Papers.arxiv_2411_01772.exists_optimal_performPM_of_max_lt`.
- `Papers.arxiv_2411_01772.benchmark_machine0_inPMSuspensionPeriod`,
  `Papers.arxiv_2411_01772.exists_benchmark_inPMSuspensionPeriod`,
  `Papers.arxiv_2411_01772.exists_benchmark_performPM_wins`.

## Source correspondence

Corresponds to `20240927-IISE-PAPER3.tex`: Section 5.3.2
(Proposition 2 and PM-suspension period) and Appendix E (`(E.1)–(E.7)`), instantiated on
`Table 9` in Appendix I (equation prefix `D2`) via `benchmarkParams4`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_01772

open scoped BigOperators

/-! ### PM-Suspension Ratio, Suspension Period, and Lifecycle Fitness -/

/-- Preventive-maintenance suspension threshold ratio `min (Tpm / Tc) (Cpm / Cc)` comparing the
relative time and maintenance-cost overheads of performing PM versus suspending PM until failure. -/
def pmSuspensionRatio (Tpm Tc Cpm Cc : ℝ) : ℝ :=
  min (Tpm / Tc) (Cpm / Cc)

lemma pmSuspensionRatio_def (Tpm Tc Cpm Cc : ℝ) :
    pmSuspensionRatio Tpm Tc Cpm Cc = min (Tpm / Tc) (Cpm / Cc) := rfl

lemma pmSuspensionRatio_nonneg {Tpm Tc Cpm Cc : ℝ}
    (hTpm : 0 ≤ Tpm) (hTc : 0 < Tc) (hCpm : 0 ≤ Cpm) (hCc : 0 < Cc) :
    0 ≤ pmSuspensionRatio Tpm Tc Cpm Cc := by
  rw [pmSuspensionRatio_def]
  exact le_min (div_nonneg hTpm hTc.le) (div_nonneg hCpm hCc.le)

lemma pmSuspensionRatio_le_timeRatio (Tpm Tc Cpm Cc : ℝ) :
    pmSuspensionRatio Tpm Tc Cpm Cc ≤ Tpm / Tc :=
  min_le_left _ _

lemma pmSuspensionRatio_le_costRatio (Tpm Tc Cpm Cc : ℝ) :
    pmSuspensionRatio Tpm Tc Cpm Cc ≤ Cpm / Cc :=
  min_le_right _ _

/-- A machine lies in the PM-suspension period when the relative additional job gain `npm / nc`
from performing PM is strictly less than `pmSuspensionRatio Tpm Tc Cpm Cc`. -/
def InPMSuspensionPeriod (npm nc Tpm Tc Cpm Cc : ℝ) : Prop :=
  npm / nc < pmSuspensionRatio Tpm Tc Cpm Cc

lemma inPMSuspensionPeriod_def (npm nc Tpm Tc Cpm Cc : ℝ) :
    InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc =
      (npm / nc < pmSuspensionRatio Tpm Tc Cpm Cc) := rfl

@[simp, grind =]
lemma inPMSuspensionPeriod_iff (npm nc Tpm Tc Cpm Cc : ℝ) :
    InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc ↔
      npm / nc < pmSuspensionRatio Tpm Tc Cpm Cc := Iff.rfl

/-- Single-machine lifecycle fitness `n ^ 2 / (T * C)`, measuring squared processed-job count
divided by the product of cycle duration `T` and maintenance cost `C`. -/
def lifecycleFitness (n T C : ℝ) : ℝ :=
  n ^ 2 / (T * C)

lemma lifecycleFitness_def (n T C : ℝ) :
    lifecycleFitness n T C = n ^ 2 / (T * C) := rfl

lemma lifecycleFitness_nonneg {n T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 ≤ lifecycleFitness n T C := by
  rw [lifecycleFitness_def]
  positivity

lemma lifecycleFitness_pos {n T C : ℝ} (hn : n ≠ 0) (hT : 0 < T) (hC : 0 < C) :
    0 < lifecycleFitness n T C := by
  rw [lifecycleFitness_def]
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  positivity

/-- Under strictly positive job counts, durations, and costs, maximizing `lifecycleFitness` is
equivalent to minimizing its reciprocal `1 / lifecycleFitness`. -/
lemma lifecycleFitness_lt_iff_inv_lt {n₁ T₁ C₁ n₂ T₂ C₂ : ℝ}
    (hn₁ : 0 < n₁) (hT₁ : 0 < T₁) (hC₁ : 0 < C₁)
    (hn₂ : 0 < n₂) (hT₂ : 0 < T₂) (hC₂ : 0 < C₂) :
    lifecycleFitness n₁ T₁ C₁ < lifecycleFitness n₂ T₂ C₂ ↔
      1 / lifecycleFitness n₂ T₂ C₂ < 1 / lifecycleFitness n₁ T₁ C₁ := by
  have hf₁ : 0 < lifecycleFitness n₁ T₁ C₁ := lifecycleFitness_pos hn₁.ne' hT₁ hC₁
  have hf₂ : 0 < lifecycleFitness n₂ T₂ C₂ := lifecycleFitness_pos hn₂.ne' hT₂ hC₂
  rw [one_div, one_div]
  exact (inv_lt_inv₀ hf₂ hf₁).symm

/-- `reschedFitness` coincides with `lifecycleFitness` evaluated at the total conforming count
`∑ i ∈ Nl, sch.qualInd i`, window duration `Tr`, and window maintenance cost `Cmr`. -/
lemma reschedFitness_eq_lifecycleFitness {J K G : Type*} (sch : QRPSchedule J K G)
    (Nl : Finset J) (Cmr Tr : ℝ) :
    reschedFitness sch Nl Cmr Tr = lifecycleFitness (∑ i ∈ Nl, sch.qualInd i) Tr Cmr := by
  rw [lifecycleFitness_def, mul_comm Tr Cmr]
  rfl

/-! ### Appendix E Inequality Chain and Proposition 2 -/

/-- Squaring step of the suspension derivation: when `0 < nc` and `0 ≤ nc + npm`, the strict
suspension inequality implies `(npm / nc + 1) ^ 2 < (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2`. -/
lemma appendixE_ratio_sq_lt {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hsum : 0 ≤ nc + npm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    (npm / nc + 1) ^ 2 < (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 := by
  have hnonneg : 0 ≤ npm / nc + 1 := by
    have hdiv : 0 ≤ (nc + npm) / nc := div_nonneg hsum hnc.le
    have heq : npm / nc + 1 = (nc + npm) / nc := by field_simp [hnc.ne']; ring
    rwa [heq]
  have hlt : npm / nc + 1 < pmSuspensionRatio Tpm Tc Cpm Cc + 1 := by
    linarith [(inPMSuspensionPeriod_iff _ _ _ _ _ _).mp hsusp]
  exact sq_lt_sq' (by linarith) hlt

private lemma appendixE_ratio_add_one_eq {npm nc : ℝ} (hnc : nc ≠ 0) :
    (npm / nc + 1) ^ 2 = ((nc + npm) / nc) ^ 2 := by
  field_simp [hnc]
  ring

/-- Polynomial expansion of `(pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2`. -/
lemma appendixE_suspensionRatio_sq_expand (Tpm Tc Cpm Cc : ℝ) :
    (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 =
      1 + 2 * pmSuspensionRatio Tpm Tc Cpm Cc + pmSuspensionRatio Tpm Tc Cpm Cc ^ 2 := by
  ring

/-- Upper bound on `(pmSuspensionRatio + 1) ^ 2` by the product `(1 + Tpm / Tc) * (1 + Cpm / Cc)`
using `pmSuspensionRatio ≤ Tpm / Tc`, `pmSuspensionRatio ≤ Cpm / Cc`, and nonnegativity. -/
lemma appendixE_suspensionRatio_sq_le_prod {Tpm Tc Cpm Cc : ℝ}
    (hTpm : 0 ≤ Tpm) (hTc : 0 < Tc) (hCpm : 0 ≤ Cpm) (hCc : 0 < Cc) :
    (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 ≤ (1 + Tpm / Tc) * (1 + Cpm / Cc) := by
  set r := pmSuspensionRatio Tpm Tc Cpm Cc
  have hr_nonneg : 0 ≤ r := pmSuspensionRatio_nonneg hTpm hTc hCpm hCc
  have h1 : r + 1 ≤ 1 + Tpm / Tc := by linarith [pmSuspensionRatio_le_timeRatio Tpm Tc Cpm Cc]
  have h2 : r + 1 ≤ 1 + Cpm / Cc := by linarith [pmSuspensionRatio_le_costRatio Tpm Tc Cpm Cc]
  rw [sq]
  exact mul_le_mul h1 h2 (by linarith) (by linarith [div_nonneg hTpm hTc.le])

/-- Expanded form of `appendixE_suspensionRatio_sq_le_prod` matching the polynomial step in the
suspension proof. -/
lemma appendixE_expanded_le {Tpm Tc Cpm Cc : ℝ}
    (hTpm : 0 ≤ Tpm) (hTc : 0 < Tc) (hCpm : 0 ≤ Cpm) (hCc : 0 < Cc) :
    1 + 2 * pmSuspensionRatio Tpm Tc Cpm Cc + pmSuspensionRatio Tpm Tc Cpm Cc ^ 2 ≤
      1 + Cpm / Cc + Tpm / Tc + (Tpm * Cpm) / (Tc * Cc) := by
  have hle := appendixE_suspensionRatio_sq_le_prod hTpm hTc hCpm hCc
  have hL : (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 =
      1 + 2 * pmSuspensionRatio Tpm Tc Cpm Cc + pmSuspensionRatio Tpm Tc Cpm Cc ^ 2 :=
    appendixE_suspensionRatio_sq_expand _ _ _ _
  have hR : (1 + Tpm / Tc) * (1 + Cpm / Cc) =
      1 + Cpm / Cc + Tpm / Tc + (Tpm * Cpm) / (Tc * Cc) := by
    field_simp [hTc.ne', hCc.ne']
    ring
  linarith

/-- Strict inequality `(pmSuspensionRatio + 1) ^ 2 < (1 + Tpm / Tc) * (1 + Cpm / Cc)` whenever
the time and cost ratios are unequal (`Tpm / Tc ≠ Cpm / Cc`). -/
lemma appendixE_suspensionRatio_sq_lt_prod_of_ne {Tpm Tc Cpm Cc : ℝ}
    (hTpm : 0 ≤ Tpm) (hTc : 0 < Tc) (hCpm : 0 ≤ Cpm) (hCc : 0 < Cc)
    (hne : Tpm / Tc ≠ Cpm / Cc) :
    (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 < (1 + Tpm / Tc) * (1 + Cpm / Cc) := by
  set r := pmSuspensionRatio Tpm Tc Cpm Cc
  have hr_nonneg : 0 ≤ r := pmSuspensionRatio_nonneg hTpm hTc hCpm hCc
  have hr1_pos : 0 < r + 1 := by linarith
  have hT_nonneg : 0 ≤ Tpm / Tc := div_nonneg hTpm hTc.le
  have hC_nonneg : 0 ≤ Cpm / Cc := div_nonneg hCpm hCc.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr_eq : r = Tpm / Tc := min_eq_left hlt.le
    have h2 : r + 1 < 1 + Cpm / Cc := by linarith
    calc
      (r + 1) ^ 2 = (r + 1) * (r + 1) := sq _
      _ < (r + 1) * (1 + Cpm / Cc) := mul_lt_mul_of_pos_left h2 hr1_pos
      _ = (1 + Tpm / Tc) * (1 + Cpm / Cc) := by rw [add_comm r 1, hr_eq]
  · have hr_eq : r = Cpm / Cc := min_eq_right hgt.le
    have h1 : r + 1 < 1 + Tpm / Tc := by linarith
    calc
      (r + 1) ^ 2 = (r + 1) * (r + 1) := sq _
      _ < (1 + Tpm / Tc) * (r + 1) := mul_lt_mul_of_pos_right h1 hr1_pos
      _ = (1 + Tpm / Tc) * (1 + Cpm / Cc) := by rw [add_comm r 1, hr_eq]

private lemma appendixE_prod_expand {Tpm Tc Cpm Cc : ℝ} (hTc : Tc ≠ 0) (hCc : Cc ≠ 0) :
    1 + Cpm / Cc + Tpm / Tc + (Tpm * Cpm) / (Tc * Cc) =
      (Tc * Cc + (Tc * Cpm + Tpm * Cc) + Tpm * Cpm) / (Tc * Cc) := by
  field_simp [hTc, hCc]
  ring

private lemma appendixE_prod_factor {Tpm Tc Cpm Cc : ℝ} (hTc : Tc ≠ 0) (hCc : Cc ≠ 0) :
    (1 + Tpm / Tc) * (1 + Cpm / Cc) = ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) := by
  field_simp [hTc, hCc]

/-- Combined ratio inequality preceding cross-multiplication in the suspension proof. -/
lemma appendixE_combined_lt {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm) (hsum : 0 ≤ nc + npm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    ((nc + npm) / nc) ^ 2 < ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) := by
  calc
    ((nc + npm) / nc) ^ 2 = (npm / nc + 1) ^ 2 := (appendixE_ratio_add_one_eq hnc.ne').symm
    _ < (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 := appendixE_ratio_sq_lt hnc hsum hsusp
    _ = 1 + 2 * pmSuspensionRatio Tpm Tc Cpm Cc + pmSuspensionRatio Tpm Tc Cpm Cc ^ 2 :=
        appendixE_suspensionRatio_sq_expand Tpm Tc Cpm Cc
    _ ≤ 1 + Cpm / Cc + Tpm / Tc + (Tpm * Cpm) / (Tc * Cc) :=
        appendixE_expanded_le hTpm hTc hCpm hCc
    _ = (Tc * Cc + (Tc * Cpm + Tpm * Cc) + Tpm * Cpm) / (Tc * Cc) :=
        appendixE_prod_expand hTc.ne' hCc.ne'
    _ = ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) := by ring

/-- Exact equivalence between comparing lifecycle fitnesses and comparing the squared job ratio
against the product of time and cost inflation factors. -/
lemma lifecycleFitness_lt_iff_ratio_sq_lt {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc) (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm) :
    lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) < lifecycleFitness nc Tc Cc ↔
      ((nc + npm) / nc) ^ 2 < ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) := by
  have hTT : 0 < Tc + Tpm := by linarith
  have hCC : 0 < Cc + Cpm := by linarith
  have hden₁ : 0 < (Tc + Tpm) * (Cc + Cpm) := mul_pos hTT hCC
  have hden₂ : 0 < Tc * Cc := mul_pos hTc hCc
  have hnc2 : 0 < nc ^ 2 := sq_pos_of_ne_zero hnc.ne'
  rw [lifecycleFitness_def, lifecycleFitness_def, div_lt_div_iff₀ hden₁ hden₂, div_pow,
    div_lt_div_iff₀ hnc2 hden₂]
  constructor <;> intro h <;> linarith

/-- Main PM-suspension fitness theorem: under positive baseline quantities `nc, Tc, Cc`,
nonnegative PM overheads `Tpm, Cpm`, and nonnegative PM-branch job count `nc + npm`, belonging
to the PM-suspension period strictly lowers lifecycle fitness if PM is performed rather than
suspended. -/
theorem proposition2_fitness_strict {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm) (hsum : 0 ≤ nc + npm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) < lifecycleFitness nc Tc Cc :=
  (lifecycleFitness_lt_iff_ratio_sq_lt hnc hTc hCc hTpm hCpm).mpr
    (appendixE_combined_lt hnc hTc hCc hTpm hCpm hsum hsusp)

/-- Variant of `proposition2_fitness_strict` assuming `0 ≤ npm` directly in place of
`0 ≤ nc + npm`. -/
theorem proposition2_fitness_strict_of_nonneg {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm) (hnpm : 0 ≤ npm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) < lifecycleFitness nc Tc Cc :=
  proposition2_fitness_strict hnc hTc hCc hTpm hCpm (by linarith) hsusp

/-! ### Binary Maintenance Action Space and Optimality -/

/-- Binary preventive-maintenance decision for a machine in its current life cycle: suspend PM
until failure (`suspendPM`) or perform PM (`performPM`). -/
inductive PMDecision : Type
  | suspendPM
  | performPM
  deriving DecidableEq, Repr

/-- Number of processed jobs `n(d)` under maintenance decision `d`. -/
def decisionJobs (nc npm : ℝ) : PMDecision → ℝ
  | .suspendPM => nc
  | .performPM => nc + npm

/-- Cycle duration `T(d)` under maintenance decision `d`. -/
def decisionTime (Tc Tpm : ℝ) : PMDecision → ℝ
  | .suspendPM => Tc
  | .performPM => Tc + Tpm

/-- Cycle maintenance cost `C(d)` under maintenance decision `d`. -/
def decisionCost (Cc Cpm : ℝ) : PMDecision → ℝ
  | .suspendPM => Cc
  | .performPM => Cc + Cpm

/-- Lifecycle fitness `f(d)` under maintenance decision `d`. -/
def decisionFitness (nc npm Tc Tpm Cc Cpm : ℝ) (d : PMDecision) : ℝ :=
  lifecycleFitness (decisionJobs nc npm d) (decisionTime Tc Tpm d) (decisionCost Cc Cpm d)

@[simp]
lemma decisionJobs_suspendPM (nc npm : ℝ) : decisionJobs nc npm .suspendPM = nc := rfl

@[simp]
lemma decisionJobs_performPM (nc npm : ℝ) : decisionJobs nc npm .performPM = nc + npm := rfl

@[simp]
lemma decisionTime_suspendPM (Tc Tpm : ℝ) : decisionTime Tc Tpm .suspendPM = Tc := rfl

@[simp]
lemma decisionTime_performPM (Tc Tpm : ℝ) : decisionTime Tc Tpm .performPM = Tc + Tpm := rfl

@[simp]
lemma decisionCost_suspendPM (Cc Cpm : ℝ) : decisionCost Cc Cpm .suspendPM = Cc := rfl

@[simp]
lemma decisionCost_performPM (Cc Cpm : ℝ) : decisionCost Cc Cpm .performPM = Cc + Cpm := rfl

@[simp]
lemma decisionFitness_suspendPM (nc npm Tc Tpm Cc Cpm : ℝ) :
    decisionFitness nc npm Tc Tpm Cc Cpm .suspendPM = lifecycleFitness nc Tc Cc := rfl

@[simp]
lemma decisionFitness_performPM (nc npm Tc Tpm Cc Cpm : ℝ) :
    decisionFitness nc npm Tc Tpm Cc Cpm .performPM =
      lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) := rfl

/-- Under `0 ≤ nc + npm` and `InPMSuspensionPeriod`, `PMDecision.suspendPM` strictly maximizes
`decisionFitness` over `{suspendPM, performPM}`. -/
theorem suspendPM_strict_max_fitness_of_inPMSuspensionPeriod {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm) (hsum : 0 ≤ nc + npm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    (∀ d : PMDecision,
      decisionFitness nc npm Tc Tpm Cc Cpm d ≤
        decisionFitness nc npm Tc Tpm Cc Cpm .suspendPM) ∧
    (∀ d : PMDecision, d ≠ .suspendPM →
      decisionFitness nc npm Tc Tpm Cc Cpm d <
        decisionFitness nc npm Tc Tpm Cc Cpm .suspendPM) := by
  have hlt := proposition2_fitness_strict hnc hTc hCc hTpm hCpm hsum hsusp
  refine ⟨fun d ↦ ?_, fun d hd ↦ ?_⟩
  · cases d
    · exact le_rfl
    · exact hlt.le
  · cases d
    · exact absurd rfl hd
    · exact hlt

/-- Schedule optimality in the PM-suspension period: there exists an optimal maintenance decision
`d₀ = PMDecision.suspendPM` that uniquely and strictly maximizes `decisionFitness` and
equivalently uniquely and strictly minimizes `1 / decisionFitness` (under positive PM-branch job
count `0 < nc + npm` so neither reciprocal divides by zero). -/
theorem exists_optimal_suspendPM_of_inPMSuspensionPeriod {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hsum : 0 < nc + npm) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm)
    (hsusp : InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc) :
    ∃ d₀ : PMDecision, d₀ = .suspendPM ∧
      (∀ d : PMDecision,
        decisionFitness nc npm Tc Tpm Cc Cpm d ≤
          decisionFitness nc npm Tc Tpm Cc Cpm d₀) ∧
      (∀ d : PMDecision, d ≠ d₀ →
        decisionFitness nc npm Tc Tpm Cc Cpm d <
          decisionFitness nc npm Tc Tpm Cc Cpm d₀) ∧
      (∀ d : PMDecision,
        1 / decisionFitness nc npm Tc Tpm Cc Cpm d₀ ≤
          1 / decisionFitness nc npm Tc Tpm Cc Cpm d) ∧
      (∀ d : PMDecision, d ≠ d₀ →
        1 / decisionFitness nc npm Tc Tpm Cc Cpm d₀ <
          1 / decisionFitness nc npm Tc Tpm Cc Cpm d) := by
  have hlt := proposition2_fitness_strict hnc hTc hCc hTpm hCpm hsum.le hsusp
  have hinv :
      1 / lifecycleFitness nc Tc Cc <
        1 / lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) :=
    (lifecycleFitness_lt_iff_inv_lt hsum (by linarith) (by linarith) hnc hTc hCc).mp hlt
  refine ⟨.suspendPM, rfl, fun d ↦ ?_, fun d hd ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · cases d <;> [exact le_rfl; exact hlt.le]
  · cases d <;> [exact absurd rfl hd; exact hlt]
  · cases d <;> [exact le_rfl; exact hinv.le]
  · cases d <;> [exact absurd rfl hd; exact hinv]

/-! ### Sharpness, Boundary Equality, Converse, and Witnesses -/

/-- Exact boundary equality: when the time and cost overhead ratios coincide (`Tpm / Tc = Cpm / Cc`)
and `npm / nc = pmSuspensionRatio Tpm Tc Cpm Cc`, suspending and performing PM attain identical
lifecycle fitness. -/
theorem proposition2_boundary_eq {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm)
    (hratio : Tpm / Tc = Cpm / Cc)
    (hbnd : npm / nc = pmSuspensionRatio Tpm Tc Cpm Cc) :
    lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) = lifecycleFitness nc Tc Cc := by
  have hr_eq : pmSuspensionRatio Tpm Tc Cpm Cc = Tpm / Tc := by
    rw [pmSuspensionRatio_def, ← hratio, min_self]
  have hnpm : npm / nc = Tpm / Tc := hbnd.trans hr_eq
  have hTT : 0 < Tc + Tpm := by linarith
  have hCC : 0 < Cc + Cpm := by linarith
  have h1 : npm = (Tpm / Tc) * nc := by
    calc
      npm = (npm / nc) * nc := by field_simp [hnc.ne']
      _ = (Tpm / Tc) * nc := by rw [hnpm]
  have h2 : Cpm = (Tpm / Tc) * Cc := by
    calc
      Cpm = (Cpm / Cc) * Cc := by field_simp [hCc.ne']
      _ = (Tpm / Tc) * Cc := by rw [hratio]
  have hr_nonneg : 0 ≤ Tpm / Tc := div_nonneg hTpm hTc.le
  have h1r : 1 + Tpm / Tc ≠ 0 := by linarith
  rw [lifecycleFitness_def, lifecycleFitness_def, h1, h2]
  field_simp [hTc.ne', hCc.ne', hTT.ne', hCC.ne', h1r]

/-- Boundary strictness when the two ratios differ: if `Tpm / Tc ≠ Cpm / Cc` and
`npm / nc = pmSuspensionRatio Tpm Tc Cpm Cc`, suspending PM still strictly outperforms performing
PM. -/
theorem proposition2_boundary_strict_of_ne {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm)
    (hne : Tpm / Tc ≠ Cpm / Cc)
    (hbnd : npm / nc = pmSuspensionRatio Tpm Tc Cpm Cc) :
    lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) < lifecycleFitness nc Tc Cc := by
  refine (lifecycleFitness_lt_iff_ratio_sq_lt hnc hTc hCc hTpm hCpm).mpr ?_
  calc
    ((nc + npm) / nc) ^ 2 = (npm / nc + 1) ^ 2 := (appendixE_ratio_add_one_eq hnc.ne').symm
    _ = (pmSuspensionRatio Tpm Tc Cpm Cc + 1) ^ 2 := by rw [hbnd]
    _ < (1 + Tpm / Tc) * (1 + Cpm / Cc) :=
        appendixE_suspensionRatio_sq_lt_prod_of_ne hTpm hTc hCpm hCc hne
    _ = ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) := appendixE_prod_factor hTc.ne' hCc.ne'

/-- Converse regime above `max (Tpm / Tc) (Cpm / Cc)`: when the relative additional job gain from
performing PM strictly exceeds both the relative time overhead and the relative cost overhead,
performing PM strictly outperforms suspending PM. -/
theorem proposition2_converse_lt {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm)
    (hgt : max (Tpm / Tc) (Cpm / Cc) < npm / nc) :
    lifecycleFitness nc Tc Cc < lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) := by
  have hTT : 0 < Tc + Tpm := by linarith
  have hCC : 0 < Cc + Cpm := by linarith
  have hT_nonneg : 0 ≤ Tpm / Tc := div_nonneg hTpm hTc.le
  have hC_nonneg : 0 ≤ Cpm / Cc := div_nonneg hCpm hCc.le
  have hlt1 : 1 + Tpm / Tc < 1 + npm / nc := by linarith [le_max_left (Tpm / Tc) (Cpm / Cc)]
  have hlt2 : 1 + Cpm / Cc < 1 + npm / nc := by linarith [le_max_right (Tpm / Tc) (Cpm / Cc)]
  have hprod : (1 + Tpm / Tc) * (1 + Cpm / Cc) < (1 + npm / nc) ^ 2 := by
    rw [sq]
    exact mul_lt_mul' hlt1.le hlt2 (by linarith) (by linarith)
  have hratio_lt : ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) < ((nc + npm) / nc) ^ 2 := by
    have hL : (1 + Tpm / Tc) * (1 + Cpm / Cc) = ((Tc + Tpm) * (Cc + Cpm)) / (Tc * Cc) :=
      appendixE_prod_factor hTc.ne' hCc.ne'
    have hR : (1 + npm / nc) ^ 2 = ((nc + npm) / nc) ^ 2 := by
      rw [add_comm 1 (npm / nc)]
      exact appendixE_ratio_add_one_eq hnc.ne'
    linarith
  have hden₁ : 0 < (Tc + Tpm) * (Cc + Cpm) := mul_pos hTT hCC
  have hden₂ : 0 < Tc * Cc := mul_pos hTc hCc
  have hnc2 : 0 < nc ^ 2 := sq_pos_of_ne_zero hnc.ne'
  rw [lifecycleFitness_def, lifecycleFitness_def, div_lt_div_iff₀ hden₂ hden₁]
  rw [div_pow, div_lt_div_iff₀ hden₂ hnc2] at hratio_lt
  linarith

/-- Dual optimality in the converse regime: when `max (Tpm / Tc) (Cpm / Cc) < npm / nc`,
`PMDecision.performPM` strictly maximizes `decisionFitness` and strictly minimizes
`1 / decisionFitness`. -/
theorem exists_optimal_performPM_of_max_lt {npm nc Tpm Tc Cpm Cc : ℝ}
    (hnc : 0 < nc) (hTc : 0 < Tc) (hCc : 0 < Cc)
    (hTpm : 0 ≤ Tpm) (hCpm : 0 ≤ Cpm)
    (hgt : max (Tpm / Tc) (Cpm / Cc) < npm / nc) :
    ∃ d₀ : PMDecision, d₀ = .performPM ∧
      (∀ d : PMDecision,
        decisionFitness nc npm Tc Tpm Cc Cpm d ≤
          decisionFitness nc npm Tc Tpm Cc Cpm d₀) ∧
      (∀ d : PMDecision, d ≠ d₀ →
        decisionFitness nc npm Tc Tpm Cc Cpm d <
          decisionFitness nc npm Tc Tpm Cc Cpm d₀) ∧
      (∀ d : PMDecision,
        1 / decisionFitness nc npm Tc Tpm Cc Cpm d₀ ≤
          1 / decisionFitness nc npm Tc Tpm Cc Cpm d) ∧
      (∀ d : PMDecision, d ≠ d₀ →
        1 / decisionFitness nc npm Tc Tpm Cc Cpm d₀ <
          1 / decisionFitness nc npm Tc Tpm Cc Cpm d) := by
  have hlt := proposition2_converse_lt hnc hTc hCc hTpm hCpm hgt
  have h_pos_ratio : 0 < npm / nc :=
    lt_of_le_of_lt (le_trans (div_nonneg hTpm hTc.le) (le_max_left _ _)) hgt
  have hnpm_pos : 0 < npm := (div_pos_iff_of_pos_right hnc).mp h_pos_ratio
  have hsum : 0 < nc + npm := by linarith
  have hinv :
      1 / lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) <
        1 / lifecycleFitness nc Tc Cc :=
    (lifecycleFitness_lt_iff_inv_lt hnc hTc hCc hsum (by linarith) (by linarith)).mp hlt
  refine ⟨.performPM, rfl, fun d ↦ ?_, fun d hd ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · cases d <;> [exact hlt.le; exact le_rfl]
  · cases d <;> [exact hlt; exact absurd rfl hd]
  · cases d <;> [exact hinv.le; exact le_rfl]
  · cases d <;> [exact hinv; exact absurd rfl hd]

/-- Sharpness in the open gap between `pmSuspensionRatio` and `max (Tpm / Tc) (Cpm / Cc)`:
both outcomes (suspending PM strictly winning and performing PM strictly winning) occur on
concrete positive instances in `(min, max)`. -/
theorem exists_intermediate_regime_both_outcomes :
    (∃ npm nc Tpm Tc Cpm Cc : ℝ,
      0 < nc ∧ 0 < npm ∧ 0 < Tc ∧ 0 < Cc ∧ 0 < Tpm ∧ 0 < Cpm ∧
      pmSuspensionRatio Tpm Tc Cpm Cc < npm / nc ∧
      npm / nc < max (Tpm / Tc) (Cpm / Cc) ∧
      lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) < lifecycleFitness nc Tc Cc) ∧
    (∃ npm nc Tpm Tc Cpm Cc : ℝ,
      0 < nc ∧ 0 < npm ∧ 0 < Tc ∧ 0 < Cc ∧ 0 < Tpm ∧ 0 < Cpm ∧
      pmSuspensionRatio Tpm Tc Cpm Cc < npm / nc ∧
      npm / nc < max (Tpm / Tc) (Cpm / Cc) ∧
      lifecycleFitness nc Tc Cc < lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm)) := by
  refine ⟨⟨3, 2, 1, 1, 3, 1, ?_⟩, ⟨2, 1, 1, 1, 3, 1, ?_⟩⟩
  · unfold pmSuspensionRatio lifecycleFitness
    norm_num
  · unfold pmSuspensionRatio lifecycleFitness
    norm_num

/-- Necessity of `0 ≤ nc + npm`: without nonnegativity of the PM-branch job count,
`InPMSuspensionPeriod` can hold while `lifecycleFitness` fails to strictly decrease. -/
theorem exists_neg_sum_counterexample_prop2 :
    ∃ npm nc Tpm Tc Cpm Cc : ℝ,
      0 < nc ∧ 0 < Tc ∧ 0 < Cc ∧ 0 < Tpm ∧ 0 < Cpm ∧
      nc + npm < 0 ∧
      InPMSuspensionPeriod npm nc Tpm Tc Cpm Cc ∧
      lifecycleFitness nc Tc Cc ≤ lifecycleFitness (nc + npm) (Tc + Tpm) (Cc + Cpm) := by
  refine ⟨-3, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · rw [inPMSuspensionPeriod_iff, pmSuspensionRatio_def]
    norm_num
  · rw [lifecycleFitness_def, lifecycleFitness_def]
    norm_num

/-! ### Benchmark Witness on `benchmarkParams4` (`Table 9` / `Appendix I` (`D2`)) -/

/-- Concrete PM-suspension witness on machine `0` of `benchmarkParams4` (`Tpm = 12.54`,
`Cpm = 430`, `Cc = Ccm 0 = 1312`, baseline `nc = 10` jobs over `Tc = 40`, PM gain `npm = 2`). -/
theorem benchmark_machine0_inPMSuspensionPeriod :
    InPMSuspensionPeriod 2 10 (benchmarkParams4.Tpm 0) 40
      (benchmarkParams4.Cpm 0) (benchmarkParams4.Ccm 0) ∧
    lifecycleFitness (10 + 2) (40 + benchmarkParams4.Tpm 0)
      (benchmarkParams4.Ccm 0 + benchmarkParams4.Cpm 0) <
      lifecycleFitness 10 40 (benchmarkParams4.Ccm 0) := by
  have hTpm : benchmarkParams4.Tpm 0 = 12.54 := rfl
  have hCpm : benchmarkParams4.Cpm 0 = 430 := rfl
  have hCcm : benchmarkParams4.Ccm 0 = 1312 := rfl
  have hsusp :
      InPMSuspensionPeriod 2 10 (benchmarkParams4.Tpm 0) 40
        (benchmarkParams4.Cpm 0) (benchmarkParams4.Ccm 0) := by
    rw [inPMSuspensionPeriod_iff, pmSuspensionRatio_def, hTpm, hCpm, hCcm]
    norm_num
  refine ⟨hsusp, ?_⟩
  exact proposition2_fitness_strict (by norm_num) (by norm_num) (by rw [hCcm]; norm_num)
    (benchmarkParams4.Tpm_nonneg 0) (benchmarkParams4.Cpm_nonneg 0) (by norm_num) hsusp

/-- Existential non-vacuity witness instantiating `InPMSuspensionPeriod` and the strict
lifecycle fitness inequality directly on `benchmarkParams4`. -/
theorem exists_benchmark_inPMSuspensionPeriod :
    ∃ (k : Fin 4) (npm nc Tc Cc : ℝ),
      0 < nc ∧ 0 ≤ nc + npm ∧ 0 < Tc ∧ 0 < Cc ∧
      InPMSuspensionPeriod npm nc (benchmarkParams4.Tpm k) Tc
        (benchmarkParams4.Cpm k) Cc ∧
      lifecycleFitness (nc + npm) (Tc + benchmarkParams4.Tpm k)
        (Cc + benchmarkParams4.Cpm k) < lifecycleFitness nc Tc Cc := by
  have hCcm : benchmarkParams4.Ccm 0 = 1312 := rfl
  exact ⟨0, 2, 10, 40, benchmarkParams4.Ccm 0, by norm_num, by norm_num, by norm_num,
    by rw [hCcm]; norm_num, benchmark_machine0_inPMSuspensionPeriod.1,
    benchmark_machine0_inPMSuspensionPeriod.2⟩

/-- Converse benchmark witness on machine `0` of `benchmarkParams4`: when performing PM adds
`npm = 4` jobs (`4 / 10 = 0.4 > max (12.54 / 40) (430 / 1312)`), performing PM strictly
outperforms suspending PM. -/
theorem exists_benchmark_performPM_wins :
    ∃ (k : Fin 4) (npm nc Tc Cc : ℝ),
      0 < nc ∧ 0 < Tc ∧ 0 < Cc ∧
      max (benchmarkParams4.Tpm k / Tc) (benchmarkParams4.Cpm k / Cc) < npm / nc ∧
      lifecycleFitness nc Tc Cc <
        lifecycleFitness (nc + npm) (Tc + benchmarkParams4.Tpm k)
          (Cc + benchmarkParams4.Cpm k) := by
  have hTpm : benchmarkParams4.Tpm 0 = 12.54 := rfl
  have hCpm : benchmarkParams4.Cpm 0 = 430 := rfl
  have hCcm : benchmarkParams4.Ccm 0 = 1312 := rfl
  have hgt :
      max (benchmarkParams4.Tpm 0 / 40)
        (benchmarkParams4.Cpm 0 / benchmarkParams4.Ccm 0) < (4 : ℝ) / 10 := by
    rw [hTpm, hCpm, hCcm]
    norm_num
  refine ⟨0, 4, 10, 40, benchmarkParams4.Ccm 0, by norm_num, by norm_num,
    by rw [hCcm]; norm_num, hgt, ?_⟩
  exact proposition2_converse_lt (by norm_num) (by norm_num) (by rw [hCcm]; norm_num)
    (benchmarkParams4.Tpm_nonneg 0) (benchmarkParams4.Cpm_nonneg 0) hgt

end Papers.arxiv_2411_01772
