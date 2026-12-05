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

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Optimization, Idle Spaces, and Proposition 1 (Consecutive Job Interchange)

Formalizes Section 5.1 and Appendix B of *Joint optimization for production operations considering
reworking* (`arXiv:2411.01772`):

1. **Static fitness and idle spaces**: `staticFitness` (Eq. `(31)`), `idleSpacesOfType`,
   `totalIdleSpaces` (Eqs. `(32)–(33)`), and the EMODE control curve `emodeNu` (Eq. `(35)`).
2. **Two-job consecutive interchange model (`TwoJobPair`)**: formalizes the state-dependent
   degradation and processing-time recurrence over two consecutive jobs on a single machine starting
   from degradation `Winit`, with linear workload wear `y(p) = ySlope * p` and nonnegative
   monotone environmental drift `g(p)`.
3. **Proposition 1 under linear and superlinear degradation laws**:
   - Under linear degradation increments `degStep(p) = c * p` (`0 < c`), interchanging `(O₁, O₂)`
     to `(O₂, O₁)` with `O₂ < O₁` preserves total duration `totalTime` and final degradation
     `finalState` identically, while strictly decreasing first-job completion time, total flow time
     `firstProcTime + totalTime`, and intermediate degradation `stateAfterFirst`
     (`proposition1_case1_linear`, `proposition1_case2_linear`).
   - Under strictly superlinear quadratic increments `degStep(p) = α * p²` (`0 < α`, `0 < η`),
     interchanging `(O₁, O₂)` to `(O₂, O₁)` with `O₂ < O₁` strictly decreases both `totalTime`
     and `finalState`, while preserving/improving conformity under Conditions 1 and 2
     (`proposition1_case1_superlinear`, `proposition1_case2_superlinear`).
4. **Appendix B errata and sharpness counterexamples**:
   - `exists_counterexample_prop1_linear_degStep`: under exact linear increments `degStep(p) = c*p`,
     `T_swapped = T_orig` and `W_swapped = W_orig`, falsifying strict `<` in `(B.2)–(B.4)`.
   - `exists_counterexample_prop1_concave_degStep`: under strictly concave sublinear drift
     `g(p) = √p`, swapping `(O₁, O₂) ↦ (O₂, O₁)` strictly increases `totalTime`.
   - `exists_counterexample_prop1_condition2_onesided`: even when `T_swapped < T_orig` and
     `W_swapped < W_orig`, the one-sided quality-margin inequality `(34)` can fail to preserve
     conformity when `a + Γ * ε₁ < 0`.

## Main declarations

- `Papers.arxiv_2411_01772.staticFitness`, `Papers.arxiv_2411_01772.staticFitness_qrpSchedule`,
  `Papers.arxiv_2411_01772.idleSpacesOfType`, `Papers.arxiv_2411_01772.idleSpacesOfType_qrp_eq`,
  `Papers.arxiv_2411_01772.totalIdleSpaces`, `Papers.arxiv_2411_01772.emodeNu`.
- `Papers.arxiv_2411_01772.TwoJobPair`, `Papers.arxiv_2411_01772.TwoJobPair.firstProcTime`,
  `Papers.arxiv_2411_01772.TwoJobPair.stateAfterFirst`,
  `Papers.arxiv_2411_01772.TwoJobPair.secondProcTime`,
  `Papers.arxiv_2411_01772.TwoJobPair.totalTime`,
  `Papers.arxiv_2411_01772.TwoJobPair.finalState`,
  `Papers.arxiv_2411_01772.TwoJobPair.outputQuality`.
- `Papers.arxiv_2411_01772.TwoJobPair.proposition1_case1_linear`,
  `Papers.arxiv_2411_01772.TwoJobPair.proposition1_case2_linear`,
  `Papers.arxiv_2411_01772.TwoJobPair.proposition1_case1_superlinear`,
  `Papers.arxiv_2411_01772.TwoJobPair.proposition1_case2_superlinear`.
- `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_linear_degStep`,
  `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_concave_degStep`,
  `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_condition2_onesided`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_01772

open scoped BigOperators

/-! ### Static Fitness, Idle Space Allocation, and EMODE Control Parameter -/

/-- Static optimization fitness `f^s = (∑_{i ∈ q} qualSum i)^2 / (Cm * Cmax)` (`Eq. (31)`). -/
def staticFitness (q : Finset ℕ) (qualSum : ℕ → ℝ) (Cm Cmax : ℝ) : ℝ :=
  (∑ i ∈ q, qualSum i) ^ 2 / (Cm * Cmax)

lemma staticFitness_def (q : Finset ℕ) (qualSum : ℕ → ℝ) (Cm Cmax : ℝ) :
    staticFitness q qualSum Cm Cmax = (∑ i ∈ q, qualSum i) ^ 2 / (Cm * Cmax) := rfl

lemma staticFitness_nonneg {q : Finset ℕ} {qualSum : ℕ → ℝ} {Cm Cmax : ℝ}
    (hCm : 0 ≤ Cm) (hCmax : 0 ≤ Cmax) :
    0 ≤ staticFitness q qualSum Cm Cmax := by
  rw [staticFitness_def]
  positivity

/-- Static optimization fitness `f^s` from Equation `(31)` evaluated directly on
a `QRPSchedule (Fin n) K G` via its qualification indicators `sch.qualInd`, maintenance cost
`maintCost P sch`, and makespan `makespan sch`. -/
lemma staticFitness_qrpSchedule {n : ℕ} {K G : Type*} [NeZero n] [Fintype K] [Fintype G]
    (P : QRPParams (Fin n) K G) (sch : QRPSchedule (Fin n) K G) :
    staticFitness (Finset.range n)
      (fun i ↦ if h : i < n then sch.qualInd ⟨i, h⟩ else 0)
      (maintCost P sch) (makespan sch) =
      (∑ i : Fin n, sch.qualInd i) ^ 2 / (maintCost P sch * makespan sch) := by
  rw [staticFitness_def]
  have hsum : ∑ i ∈ Finset.range n, (if h : i < n then sch.qualInd ⟨i, h⟩ else 0) =
      ∑ i : Fin n, sch.qualInd i := by
    rw [Finset.sum_fin_eq_sum_range]
  rw [hsum]

/-- Idle spaces `nonConfOfType / capableMachines` allocated for a single job type (`Eq. (32)`). -/
def idleSpacesOfType (nonConfOfType capableMachines : ℝ) : ℝ :=
  nonConfOfType / capableMachines

lemma idleSpacesOfType_def (nonConfOfType capableMachines : ℝ) :
    idleSpacesOfType nonConfOfType capableMachines = nonConfOfType / capableMachines := rfl

/-- Idle spaces allocated for job type `e` on a `QRPSchedule` equals
`(∑ i ∈ jobsOfType, (1 - sch.qualInd i)) / capableMachines` (`Eq. (32)`). -/
lemma idleSpacesOfType_qrp_eq {J K G : Type*} (sch : QRPSchedule J K G)
    (jobsOfType : Finset J) (capableMachines : ℝ) :
    idleSpacesOfType (∑ i ∈ jobsOfType, (1 - sch.qualInd i)) capableMachines =
      (∑ i ∈ jobsOfType, (1 - sch.qualInd i)) / capableMachines := rfl

/-- Total idle spaces summed across all job types (`Eq. (33)`). -/
def totalIdleSpaces {E : Type*} (types : Finset E)
    (nonConfOfType capableMachines : E → ℝ) : ℝ :=
  ∑ e ∈ types, idleSpacesOfType (nonConfOfType e) (capableMachines e)

lemma totalIdleSpaces_def {E : Type*} (types : Finset E)
    (nonConfOfType capableMachines : E → ℝ) :
    totalIdleSpaces types nonConfOfType capableMachines =
      ∑ e ∈ types, idleSpacesOfType (nonConfOfType e) (capableMachines e) := rfl

lemma totalIdleSpaces_nonneg {E : Type*} (types : Finset E)
    (nonConfOfType capableMachines : E → ℝ)
    (hn : ∀ e ∈ types, 0 ≤ nonConfOfType e) (hm : ∀ e ∈ types, 0 ≤ capableMachines e) :
    0 ≤ totalIdleSpaces types nonConfOfType capableMachines := by
  rw [totalIdleSpaces_def]
  exact Finset.sum_nonneg fun e he ↦ div_nonneg (hn e he) (hm e he)

/-- EMODE exploration/exploitation control parameter `ν = 2 * (1 - iter / maxIter)`. -/
def emodeNu (iter maxIter : ℝ) : ℝ :=
  2 * (1 - iter / maxIter)

lemma emodeNu_def (iter maxIter : ℝ) :
    emodeNu iter maxIter = 2 * (1 - iter / maxIter) := rfl

@[simp]
lemma emodeNu_zero (maxIter : ℝ) : emodeNu 0 maxIter = 2 := by
  simp [emodeNu]

@[simp]
lemma emodeNu_self {maxIter : ℝ} (hmax : maxIter ≠ 0) : emodeNu maxIter maxIter = 0 := by
  simp [emodeNu, hmax]

lemma emodeNu_antitone {maxIter : ℝ} (hmax : 0 < maxIter) :
    Antitone (fun iter ↦ emodeNu iter maxIter) := fun a b hab ↦ by
  unfold emodeNu
  have hdiv : a / maxIter ≤ b / maxIter := div_le_div_of_nonneg_right hab hmax.le
  linarith

lemma emodeNu_mem_Icc {iter maxIter : ℝ} (h0 : 0 ≤ iter) (hle : iter ≤ maxIter)
    (hmax : 0 < maxIter) : emodeNu iter maxIter ∈ Set.Icc 0 2 := by
  refine ⟨?_, ?_⟩
  · have : iter / maxIter ≤ 1 := (div_le_one hmax).mpr hle
    unfold emodeNu; linarith
  · have : 0 ≤ iter / maxIter := div_nonneg h0 hmax.le
    unfold emodeNu; linarith

/-! ### Consecutive Two-Job Processing Dynamics and Proposition 1 -/

/-- Exact two-job consecutive execution data on a single machine starting at initial degradation
`Winit`, with nominal times `(O₁, O₂)`, deterioration sensitivity `η`, quality impact parameters
`(a, Γε₁, Γε₂, base1, base2, SL1, SL2, ξ1, ξ2)`, linear workload wear `y(p) = ySlope * p`, and
nonnegative monotone environmental drift `envDrift`. -/
structure TwoJobPair where
  /-- Initial machine degradation state `W_{i'', k}` before the two jobs. -/
  Winit : ℝ
  Winit_nonneg : 0 ≤ Winit
  /-- Deterioration sensitivity `η` of processing time. -/
  η : ℝ
  η_nonneg : 0 ≤ η
  /-- Nominal processing time `O_1` of the first job in the original sequence. -/
  O1 : ℝ
  O1_pos : 0 < O1
  /-- Nominal processing time `O_2` of the second job in the original sequence. -/
  O2 : ℝ
  O2_pos : 0 < O2
  /-- Linear workload wear coefficient (`y(p) = ySlope * p`). -/
  ySlope : ℝ
  ySlope_nonneg : 0 ≤ ySlope
  /-- Environmental degradation drift function `g(Δt)` during interval `Δt`. -/
  envDrift : ℝ → ℝ
  envDrift_nonneg : ∀ t, 0 ≤ t → 0 ≤ envDrift t
  envDrift_mono : Monotone envDrift
  /-- Quality sensitivity coefficient `a_k`. -/
  a : ℝ
  /-- Quality noise interaction `Γ_k * ε_1` for job 1. -/
  Γε1 : ℝ
  /-- Quality noise interaction `Γ_k * ε_2` for job 2. -/
  Γε2 : ℝ
  /-- Baseline plus noise contribution `υ_k^0 + b_k^0 * ε_1` for job 1. -/
  base1 : ℝ
  /-- Baseline plus noise contribution `υ_k^0 + b_k^0 * ε_2` for job 2. -/
  base2 : ℝ
  /-- Specification limit `SL_1^{(+)}` for job 1. -/
  SL1 : ℝ
  /-- Specification limit `SL_2^{(+)}` for job 2. -/
  SL2 : ℝ
  /-- Qualified tolerance threshold `ξ_1 > 0` for job 1. -/
  ξ1 : ℝ
  /-- Qualified tolerance threshold `ξ_2 > 0` for job 2. -/
  ξ2 : ℝ
  ξ1_pos : 0 < ξ1
  ξ2_pos : 0 < ξ2

namespace TwoJobPair

/-- Linear workload wear `y(p) = ySlope * p`. -/
def workloadWear (P : TwoJobPair) (p : ℝ) : ℝ := P.ySlope * p

/-- Combined degradation increment `y(p) + g(p)` over processing duration `p`. -/
def degStep (P : TwoJobPair) (p : ℝ) : ℝ := P.workloadWear p + P.envDrift p

lemma degStep_nonneg (P : TwoJobPair) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ P.degStep p := by
  unfold degStep workloadWear
  exact add_nonneg (mul_nonneg P.ySlope_nonneg hp) (P.envDrift_nonneg p hp)

lemma degStep_mono (P : TwoJobPair) : Monotone P.degStep := fun _ _ hp ↦ by
  unfold degStep workloadWear
  exact add_le_add (mul_le_mul_of_nonneg_left hp P.ySlope_nonneg) (P.envDrift_mono hp)

/-- Actual processing time of the first scheduled job with nominal duration `OA`. -/
def firstProcTime (P : TwoJobPair) (OA : ℝ) : ℝ :=
  OA * (1 + P.η * P.Winit)

/-- Machine degradation after processing the first scheduled job of nominal duration `OA`. -/
def stateAfterFirst (P : TwoJobPair) (OA : ℝ) : ℝ :=
  P.Winit + P.degStep (P.firstProcTime OA)

/-- Actual processing time of the second scheduled job in order `(OA, OB)`. -/
def secondProcTime (P : TwoJobPair) (OA OB : ℝ) : ℝ :=
  OB * (1 + P.η * P.stateAfterFirst OA)

/-- Total completion duration `T` across both consecutive jobs in order `(OA, OB)`. -/
def totalTime (P : TwoJobPair) (OA OB : ℝ) : ℝ :=
  P.firstProcTime OA + P.secondProcTime OA OB

/-- Final machine degradation state `W` after completing both jobs in order `(OA, OB)`. -/
def finalState (P : TwoJobPair) (OA OB : ℝ) : ℝ :=
  P.stateAfterFirst OA + P.degStep (P.secondProcTime OA OB)

lemma firstProcTime_pos (P : TwoJobPair) {OA : ℝ} (hOA : 0 < OA) :
    0 < P.firstProcTime OA := by
  unfold firstProcTime
  have : 0 ≤ P.η * P.Winit := mul_nonneg P.η_nonneg P.Winit_nonneg
  positivity

lemma firstProcTime_swap_lt (P : TwoJobPair) (hO : P.O2 < P.O1) :
    P.firstProcTime P.O2 < P.firstProcTime P.O1 := by
  unfold firstProcTime
  have h1 : 0 < 1 + P.η * P.Winit := by
    have : 0 ≤ P.η * P.Winit := mul_nonneg P.η_nonneg P.Winit_nonneg
    linarith
  exact mul_lt_mul_of_pos_right hO h1

lemma stateAfterFirst_nonneg (P : TwoJobPair) {OA : ℝ} (hOA : 0 < OA) :
    0 ≤ P.stateAfterFirst OA :=
  add_nonneg P.Winit_nonneg (P.degStep_nonneg (P.firstProcTime_pos hOA).le)

lemma stateAfterFirst_le_of_le (P : TwoJobPair) {OA OB : ℝ} (hAB : OA ≤ OB) :
    P.stateAfterFirst OA ≤ P.stateAfterFirst OB := by
  unfold stateAfterFirst
  have hle : P.degStep (P.firstProcTime OA) ≤ P.degStep (P.firstProcTime OB) := by
    refine P.degStep_mono ?_
    unfold firstProcTime
    have h1 : 0 ≤ 1 + P.η * P.Winit := by
      have := mul_nonneg P.η_nonneg P.Winit_nonneg
      linarith
    exact mul_le_mul_of_nonneg_right hAB h1
  linarith

lemma secondProcTime_pos (P : TwoJobPair) {OA OB : ℝ} (hOA : 0 < OA) (hOB : 0 < OB) :
    0 < P.secondProcTime OA OB := by
  unfold secondProcTime
  have : 0 ≤ P.η * P.stateAfterFirst OA := mul_nonneg P.η_nonneg (P.stateAfterFirst_nonneg hOA)
  positivity

/-- Exact algebraic difference in total time between `(O₁, O₂)` and swapped `(O₂, O₁)`. -/
lemma totalTime_sub_swap (P : TwoJobPair) :
    P.totalTime P.O1 P.O2 - P.totalTime P.O2 P.O1 =
      P.η * (P.O2 * P.degStep (P.firstProcTime P.O1) -
        P.O1 * P.degStep (P.firstProcTime P.O2)) := by
  unfold totalTime secondProcTime stateAfterFirst firstProcTime
  ring

/-- Strict makespan contribution reduction when `degStep` is strictly superlinear between `O₂` and
`O₁` and `0 < η`. -/
lemma totalTime_swap_lt_of_superlinear (P : TwoJobPair) (hη : 0 < P.η)
    (hsup : P.O1 * P.degStep (P.firstProcTime P.O2) <
      P.O2 * P.degStep (P.firstProcTime P.O1)) :
    P.totalTime P.O2 P.O1 < P.totalTime P.O1 P.O2 := by
  rw [← sub_pos, P.totalTime_sub_swap]
  exact mul_pos hη (sub_pos.mpr hsup)

/-- Under linear degradation increments `degStep(p) = c * p`, swapping `(O₁, O₂)` and `(O₂, O₁)`
leaves `totalTime` unchanged. -/
lemma totalTime_eq_swap_of_linear_degStep (P : TwoJobPair) (c : ℝ)
    (hlin : ∀ p, P.degStep p = c * p) :
    P.totalTime P.O2 P.O1 = P.totalTime P.O1 P.O2 := by
  apply eq_of_sub_eq_zero
  have h := P.totalTime_sub_swap
  rw [hlin, hlin] at h
  unfold firstProcTime at h
  linarith [show P.η * (P.O2 * (c * (P.O1 * (1 + P.η * P.Winit))) -
    P.O1 * (c * (P.O2 * (1 + P.η * P.Winit)))) = 0 by ring]

/-- Under linear degradation increments `degStep(p) = c * p`, swapping `(O₁, O₂)` and `(O₂, O₁)`
leaves `finalState` unchanged. -/
lemma finalState_eq_swap_of_linear_degStep (P : TwoJobPair) (c : ℝ)
    (hlin : ∀ p, P.degStep p = c * p) :
    P.finalState P.O2 P.O1 = P.finalState P.O1 P.O2 := by
  dsimp only [finalState, stateAfterFirst, secondProcTime, firstProcTime]
  simp only [hlin]
  ring

/-- Under linear degradation increments `degStep(p) = c * p`, swapping `(O₁, O₂)` to `(O₂, O₁)`
with `O₂ < O₁` strictly improves the total flow time `firstProcTime + totalTime`. -/
lemma flowTime_swap_lt_of_linear_degStep (P : TwoJobPair) (c : ℝ)
    (hlin : ∀ p, P.degStep p = c * p) (hO : P.O2 < P.O1) :
    P.firstProcTime P.O2 + P.totalTime P.O2 P.O1 <
      P.firstProcTime P.O1 + P.totalTime P.O1 P.O2 := by
  rw [P.totalTime_eq_swap_of_linear_degStep c hlin]
  exact add_lt_add_left (P.firstProcTime_swap_lt hO) _

/-- Under linear degradation increments `degStep(p) = c * p` with `0 < c`, swapping `(O₁, O₂)`
to `(O₂, O₁)` with `O₂ < O₁` strictly lowers the intermediate degradation `stateAfterFirst`. -/
lemma stateAfterFirst_swap_lt_of_linear_degStep (P : TwoJobPair) (c : ℝ)
    (hc : 0 < c) (hlin : ∀ p, P.degStep p = c * p) (hO : P.O2 < P.O1) :
    P.stateAfterFirst P.O2 < P.stateAfterFirst P.O1 := by
  unfold stateAfterFirst
  rw [hlin, hlin]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (P.firstProcTime_swap_lt hO) hc) P.Winit

/-- Under quadratic degradation increments `degStep(p) = α * p ^ 2` on `[0, ∞)` with `0 < α` and
`0 < η`, `O₂ < O₁` alone strictly lowers `totalTime` upon swapping `(O₁, O₂)` to `(O₂, O₁)`. -/
lemma totalTime_swap_lt_of_quadratic_degStep (P : TwoJobPair) (α : ℝ)
    (hα : 0 < α) (hη : 0 < P.η) (hquad : ∀ p, 0 ≤ p → P.degStep p = α * p ^ 2)
    (hO : P.O2 < P.O1) :
    P.totalTime P.O2 P.O1 < P.totalTime P.O1 P.O2 := by
  refine P.totalTime_swap_lt_of_superlinear hη ?_
  rw [hquad _ (P.firstProcTime_pos P.O2_pos).le, hquad _ (P.firstProcTime_pos P.O1_pos).le]
  unfold firstProcTime
  have hA : 0 < 1 + P.η * P.Winit := by
    have : 0 ≤ P.η * P.Winit := mul_nonneg P.η_nonneg P.Winit_nonneg
    linarith
  have hdiff : P.O2 * (α * (P.O1 * (1 + P.η * P.Winit)) ^ 2) -
      P.O1 * (α * (P.O2 * (1 + P.η * P.Winit)) ^ 2) =
      α * (1 + P.η * P.Winit) ^ 2 * P.O1 * P.O2 * (P.O1 - P.O2) := by ring
  rw [← sub_pos, hdiff]
  have hO1 := P.O1_pos
  have hO2 := P.O2_pos
  have hsub : 0 < P.O1 - P.O2 := sub_pos.mpr hO
  positivity

/-- Under quadratic degradation increments `degStep(p) = α * p ^ 2` on `[0, ∞)` with `0 < α` and
`0 < η`, `O₂ < O₁` alone strictly lowers `finalState` upon swapping `(O₁, O₂)` to `(O₂, O₁)`. -/
lemma finalState_swap_lt_of_quadratic_degStep (P : TwoJobPair) (α : ℝ)
    (hα : 0 < α) (hη : 0 < P.η) (hquad : ∀ p, 0 ≤ p → P.degStep p = α * p ^ 2)
    (hO : P.O2 < P.O1) :
    P.finalState P.O2 P.O1 < P.finalState P.O1 P.O2 := by
  have hp1 : 0 ≤ P.firstProcTime P.O1 := (P.firstProcTime_pos P.O1_pos).le
  have hp2' : 0 ≤ P.firstProcTime P.O2 := (P.firstProcTime_pos P.O2_pos).le
  have hp2 : 0 ≤ P.secondProcTime P.O1 P.O2 :=
    (P.secondProcTime_pos P.O1_pos P.O2_pos).le
  have hp1' : 0 ≤ P.secondProcTime P.O2 P.O1 :=
    (P.secondProcTime_pos P.O2_pos P.O1_pos).le
  change P.stateAfterFirst P.O2 + P.degStep (P.secondProcTime P.O2 P.O1) <
    P.stateAfterFirst P.O1 + P.degStep (P.secondProcTime P.O1 P.O2)
  rw [hquad _ hp1', hquad _ hp2]
  unfold stateAfterFirst
  rw [hquad _ hp2', hquad _ hp1]
  unfold secondProcTime stateAfterFirst
  rw [hquad _ hp2', hquad _ hp1]
  unfold firstProcTime
  have hA : 0 < 1 + P.η * P.Winit := by
    have : 0 ≤ P.η * P.Winit := mul_nonneg P.η_nonneg P.Winit_nonneg
    linarith
  have hO1 := P.O1_pos
  have hO2 := P.O2_pos
  have hsub : 0 < P.O1 - P.O2 := sub_pos.mpr hO
  have hsum : 0 < P.O1 + P.O2 := add_pos hO1 hO2
  let A := 1 + P.η * P.Winit
  have hid :
      (P.Winit + α * (P.O1 * A) ^ 2 +
          α * (P.O2 * (1 + P.η * (P.Winit + α * (P.O1 * A) ^ 2))) ^ 2) -
        (P.Winit + α * (P.O2 * A) ^ 2 +
          α * (P.O1 * (1 + P.η * (P.Winit + α * (P.O2 * A) ^ 2))) ^ 2) =
        α ^ 3 * P.η ^ 2 * A ^ 4 * P.O1 ^ 2 * P.O2 ^ 2 * (P.O1 + P.O2) * (P.O1 - P.O2) := by
    dsimp only [A]
    ring
  rw [← sub_pos]
  change 0 < (P.Winit + α * (P.O1 * A) ^ 2 +
      α * (P.O2 * (1 + P.η * (P.Winit + α * (P.O1 * A) ^ 2))) ^ 2) -
    (P.Winit + α * (P.O2 * A) ^ 2 +
      α * (P.O1 * (1 + P.η * (P.Winit + α * (P.O2 * A) ^ 2))) ^ 2)
  rw [hid]
  positivity

/-- Quality characteristic `D` of a job run on machine state `W`. -/
def outputQuality (base a Γε W : ℝ) : ℝ := base + (a + Γε) * W

lemma outputQuality_diff (base a Γε W1 W2 : ℝ) :
    outputQuality base a Γε W1 - outputQuality base a Γε W2 = (a + Γε) * (W1 - W2) := by
  unfold outputQuality; ring

/-- **Proposition 1 (Condition 1, linear degradation model)**:
When both original jobs are non-conforming (`q₁ = 0, q₂ = 0`), `O₂ < O₁`, and `degStep(p) = c * p`
(`0 < c`), swapping `(O₁, O₂)` to `(O₂, O₁)` preserves `totalTime` and `finalState`, strictly
reduces total flow time and intermediate machine degradation, and cannot decrease the count of
qualified products. -/
theorem proposition1_case1_linear (P : TwoJobPair) (c : ℝ)
    (hc : 0 < c) (hlin : ∀ p, P.degStep p = c * p) (hO : P.O2 < P.O1)
    (hnc1 : qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 = 0)
    (hnc2 : qualityIndicator
      (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 = 0) :
    P.totalTime P.O2 P.O1 = P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 = P.finalState P.O1 P.O2 ∧
      P.firstProcTime P.O2 + P.totalTime P.O2 P.O1 <
        P.firstProcTime P.O1 + P.totalTime P.O1 P.O2 ∧
      P.stateAfterFirst P.O2 < P.stateAfterFirst P.O1 ∧
      qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 +
        qualityIndicator (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 ≤
      qualityIndicator (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2 +
        qualityIndicator
          (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1 := by
  refine ⟨P.totalTime_eq_swap_of_linear_degStep c hlin,
    P.finalState_eq_swap_of_linear_degStep c hlin,
    P.flowTime_swap_lt_of_linear_degStep c hlin hO,
    P.stateAfterFirst_swap_lt_of_linear_degStep c hc hlin hO, ?_⟩
  rw [hnc1, hnc2, add_zero]
  have hq2 := (isBinary_qualityIndicator
    (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2).nonneg
  have hq1 := (isBinary_qualityIndicator
    (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1).nonneg
  exact add_nonneg hq2 hq1

/-- **Proposition 1 (Condition 2, linear degradation model with absolute-value margins)**:
When both original jobs are conforming (`q₁ = 1, q₂ = 1`), `O₂ < O₁`, `degStep(p) = c * p`
(`0 < c`), and the state-shift quality margins lie within tolerance, swapping `(O₁, O₂)` to
`(O₂, O₁)` preserves `totalTime`, `finalState`, and conformity of both jobs while strictly
reducing total flow time and intermediate degradation. -/
theorem proposition1_case2_linear (P : TwoJobPair) (c : ℝ)
    (hc : 0 < c) (hlin : ∀ p, P.degStep p = c * p) (hO : P.O2 < P.O1)
    (hmargin1 : |(P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)| <
      P.ξ1 - |outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1|)
    (hmargin2 : |(P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)| <
      P.ξ2 - |outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2|) :
    P.totalTime P.O2 P.O1 = P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 = P.finalState P.O1 P.O2 ∧
      P.firstProcTime P.O2 + P.totalTime P.O2 P.O1 <
        P.firstProcTime P.O1 + P.totalTime P.O1 P.O2 ∧
      P.stateAfterFirst P.O2 < P.stateAfterFirst P.O1 ∧
      qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 = 1 ∧
      qualityIndicator
        (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 = 1 ∧
      qualityIndicator (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2 = 1 ∧
      qualityIndicator
        (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1 = 1 := by
  refine ⟨P.totalTime_eq_swap_of_linear_degStep c hlin,
    P.finalState_eq_swap_of_linear_degStep c hlin,
    P.flowTime_swap_lt_of_linear_degStep c hlin hO,
    P.stateAfterFirst_swap_lt_of_linear_degStep c hc hlin hO, ?_, ?_, ?_, ?_⟩
  · rw [qualityIndicator_eq_one_iff]
    have habs : 0 ≤ |(P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)| := abs_nonneg _
    linarith
  · rw [qualityIndicator_eq_one_iff]
    have habs : 0 ≤ |(P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)| := abs_nonneg _
    linarith
  · rw [qualityIndicator_eq_one_iff]
    have hdiff : outputQuality P.base2 P.a P.Γε2 P.Winit - P.SL2 =
        (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2) +
          (P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2) := by
      unfold outputQuality; ring
    rw [hdiff]
    calc
      |(outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2) +
          (P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)|
        ≤ |outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2| +
            |(P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)| := abs_add_le _ _
      _ < P.ξ2 := by linarith
  · rw [qualityIndicator_eq_one_iff]
    have hdiff : outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2) - P.SL1 =
        (outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1) +
          (P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1) := by
      unfold outputQuality; ring
    rw [hdiff]
    calc
      |(outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1) +
          (P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)|
        ≤ |outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1| +
            |(P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)| := abs_add_le _ _
      _ < P.ξ1 := by linarith

/-- **Proposition 1 (Condition 1, strictly superlinear quadratic degradation model)**:
When `O₂ < O₁`, `0 < η`, and `degStep(p) = α * p²` on `[0, ∞)` (`0 < α`), swapping `(O₁, O₂)`
to `(O₂, O₁)` strictly reduces both `totalTime` and `finalState` directly from `O₂ < O₁`, while
guaranteeing non-decreasing qualified product count. -/
theorem proposition1_case1_superlinear (P : TwoJobPair) (α : ℝ)
    (hα : 0 < α) (hη : 0 < P.η) (hquad : ∀ p, 0 ≤ p → P.degStep p = α * p ^ 2)
    (hO : P.O2 < P.O1)
    (hnc1 : qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 = 0)
    (hnc2 : qualityIndicator
      (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 = 0) :
    P.totalTime P.O2 P.O1 < P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 < P.finalState P.O1 P.O2 ∧
      qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 +
        qualityIndicator (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 ≤
      qualityIndicator (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2 +
        qualityIndicator
          (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1 := by
  refine ⟨P.totalTime_swap_lt_of_quadratic_degStep α hα hη hquad hO,
    P.finalState_swap_lt_of_quadratic_degStep α hα hη hquad hO, ?_⟩
  rw [hnc1, hnc2, add_zero]
  have hq2 := (isBinary_qualityIndicator
    (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2).nonneg
  have hq1 := (isBinary_qualityIndicator
    (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1).nonneg
  exact add_nonneg hq2 hq1

/-- **Proposition 1 (Condition 2, strictly superlinear quadratic degradation model)**:
When `O₂ < O₁`, `0 < η`, `degStep(p) = α * p²` on `[0, ∞)` (`0 < α`), and the absolute-value
quality-margin bounds hold, swapping `(O₁, O₂)` to `(O₂, O₁)` strictly reduces both `totalTime`
and `finalState` while preserving conformity of both jobs. -/
theorem proposition1_case2_superlinear (P : TwoJobPair) (α : ℝ)
    (hα : 0 < α) (hη : 0 < P.η) (hquad : ∀ p, 0 ≤ p → P.degStep p = α * p ^ 2)
    (hO : P.O2 < P.O1)
    (hmargin1 : |(P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)| <
      P.ξ1 - |outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1|)
    (hmargin2 : |(P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)| <
      P.ξ2 - |outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2|) :
    P.totalTime P.O2 P.O1 < P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 < P.finalState P.O1 P.O2 ∧
      qualityIndicator (outputQuality P.base2 P.a P.Γε2 P.Winit) P.SL2 P.ξ2 = 1 ∧
      qualityIndicator
        (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1 = 1 := by
  refine ⟨P.totalTime_swap_lt_of_quadratic_degStep α hα hη hquad hO,
    P.finalState_swap_lt_of_quadratic_degStep α hα hη hquad hO, ?_, ?_⟩
  · rw [qualityIndicator_eq_one_iff]
    have hdiff : outputQuality P.base2 P.a P.Γε2 P.Winit - P.SL2 =
        (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2) +
          (P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2) := by
      unfold outputQuality; ring
    rw [hdiff]
    calc
      |(outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2) +
          (P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)|
        ≤ |outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1) - P.SL2| +
            |(P.Winit - P.stateAfterFirst P.O1) * (P.a + P.Γε2)| := abs_add_le _ _
      _ < P.ξ2 := by linarith
  · rw [qualityIndicator_eq_one_iff]
    have hdiff : outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2) - P.SL1 =
        (outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1) +
          (P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1) := by
      unfold outputQuality; ring
    rw [hdiff]
    calc
      |(outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1) +
          (P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)|
        ≤ |outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1| +
            |(P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1)| := abs_add_le _ _
      _ < P.ξ1 := by linarith

/-- **Counterexample to Appendix B / Proposition 1 strict `<` under linear increments**:
Under exact linear workload and environmental increments `degStep(p) = 0.6 * p`, swapping two
jobs with `O₂ < O₁` yields zero difference in `totalTime` and `finalState`, falsifying strict `<`
in Appendix B. -/
theorem exists_counterexample_prop1_linear_degStep :
    ∃ (P : TwoJobPair),
      P.O2 < P.O1 ∧ 0 < P.η ∧
      P.totalTime P.O2 P.O1 = P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 = P.finalState P.O1 P.O2 := by
  let P : TwoJobPair :=
    { Winit := 0.1
      Winit_nonneg := by norm_num
      η := 0.2
      η_nonneg := by norm_num
      O1 := 2.616
      O1_pos := by norm_num
      O2 := 1.92
      O2_pos := by norm_num
      ySlope := 0.5
      ySlope_nonneg := by norm_num
      envDrift := fun t ↦ 0.1 * t
      envDrift_nonneg := fun t ht ↦ by positivity
      envDrift_mono := fun a b hab ↦ by linarith
      a := 0.0112
      Γε1 := 0
      Γε2 := 0
      base1 := 42.72
      base2 := 42.72
      SL1 := 42.72
      SL2 := 42.61
      ξ1 := 0.08
      ξ2 := 0.07
      ξ1_pos := by norm_num
      ξ2_pos := by norm_num }
  refine ⟨P, by norm_num [P], by norm_num [P], ?_, ?_⟩
  · exact P.totalTime_eq_swap_of_linear_degStep 0.6 (fun p ↦ by
      unfold degStep workloadWear; simp only [P]; ring)
  · exact P.finalState_eq_swap_of_linear_degStep 0.6 (fun p ↦ by
      unfold degStep workloadWear; simp only [P]; ring)

/-- **Counterexample to Proposition 1 under strictly concave environmental drift**:
When `ySlope = 0` and `envDrift(t) = √t`, placing the shorter job first (`O₂ < O₁`) strictly
*increases* `totalTime` (`totalTime O₁ O₂ < totalTime O₂ O₁`). -/
theorem exists_counterexample_prop1_concave_degStep :
    ∃ (P : TwoJobPair),
      P.O2 < P.O1 ∧ 0 < P.η ∧
      P.totalTime P.O1 P.O2 < P.totalTime P.O2 P.O1 := by
  let P : TwoJobPair :=
    { Winit := 0
      Winit_nonneg := by norm_num
      η := 1
      η_nonneg := by norm_num
      O1 := 4
      O1_pos := by norm_num
      O2 := 1
      O2_pos := by norm_num
      ySlope := 0
      ySlope_nonneg := by norm_num
      envDrift := Real.sqrt
      envDrift_nonneg := fun _ _ ↦ Real.sqrt_nonneg _
      envDrift_mono := fun _ _ hab ↦ Real.sqrt_le_sqrt hab
      a := 0.01
      Γε1 := 0
      Γε2 := 0
      base1 := 42.72
      base2 := 42.72
      SL1 := 42.72
      SL2 := 42.61
      ξ1 := 0.08
      ξ2 := 0.07
      ξ1_pos := by norm_num
      ξ2_pos := by norm_num }
  refine ⟨P, by norm_num [P], by norm_num [P], ?_⟩
  have h1 : P.firstProcTime P.O1 = 4 := by
    unfold firstProcTime; norm_num [P]
  have h2 : P.firstProcTime P.O2 = 1 := by
    unfold firstProcTime; norm_num [P]
  have hd1 : P.degStep (P.firstProcTime P.O1) = 2 := by
    rw [h1]; unfold degStep workloadWear
    simp only [P, zero_mul, zero_add]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd2 : P.degStep (P.firstProcTime P.O2) = 1 := by
    rw [h2]; unfold degStep workloadWear; norm_num [P]
  rw [← sub_neg, P.totalTime_sub_swap, hd1, hd2]
  norm_num [P]

/-- **Counterexample to Condition 2 under the one-sided inequality**:
Even when `O₂ < O₁`, `T_swapped < T_orig`, `W_swapped < W_orig`, both original products are
conforming, and the one-sided inequality `(W_{after 2} - Winit) * (a + Γε₁) < ξ₁ - (D₁ - SL₁)`
holds, the swapped schedule can make job 1 non-conforming when `a + Γε₁ < 0` pushes `D₁` below
`SL₁ - ξ₁`. -/
theorem exists_counterexample_prop1_condition2_onesided :
    ∃ (P : TwoJobPair),
      P.O2 < P.O1 ∧
      P.totalTime P.O2 P.O1 < P.totalTime P.O1 P.O2 ∧
      P.finalState P.O2 P.O1 < P.finalState P.O1 P.O2 ∧
      qualityIndicator (outputQuality P.base1 P.a P.Γε1 P.Winit) P.SL1 P.ξ1 = 1 ∧
      qualityIndicator (outputQuality P.base2 P.a P.Γε2 (P.stateAfterFirst P.O1)) P.SL2 P.ξ2 = 1 ∧
      (P.stateAfterFirst P.O2 - P.Winit) * (P.a + P.Γε1) <
        P.ξ1 - (outputQuality P.base1 P.a P.Γε1 P.Winit - P.SL1) ∧
      qualityIndicator
        (outputQuality P.base1 P.a P.Γε1 (P.stateAfterFirst P.O2)) P.SL1 P.ξ1 = 0 := by
  let P : TwoJobPair :=
    { Winit := 0.1
      Winit_nonneg := by norm_num
      η := 0.2
      η_nonneg := by norm_num
      O1 := 2.616
      O1_pos := by norm_num
      O2 := 1.92
      O2_pos := by norm_num
      ySlope := 0
      ySlope_nonneg := by norm_num
      envDrift := fun t ↦ 0.01 * (max 0 t) ^ 2
      envDrift_nonneg := fun _ _ ↦ by positivity
      envDrift_mono := fun a b hab ↦ by
        have h1 : 0 ≤ max 0 a := le_max_left 0 a
        have h2 : max 0 a ≤ max 0 b := max_le_max_left 0 hab
        nlinarith
      a := -2.0
      Γε1 := 0
      Γε2 := 0
      base1 := 42.87
      base2 := 42.95
      SL1 := 42.72
      SL2 := 42.61
      ξ1 := 0.08
      ξ2 := 0.07
      ξ1_pos := by norm_num
      ξ2_pos := by norm_num }
  have hquad : ∀ p, 0 ≤ p → P.degStep p = 0.01 * p ^ 2 := by
    intro p hp
    unfold degStep workloadWear
    simp only [P, zero_mul, zero_add, max_eq_right hp]
  refine ⟨P, by norm_num [P], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.totalTime_swap_lt_of_quadratic_degStep 0.01 (by norm_num) (by norm_num [P]) hquad
      (by norm_num [P])
  · exact P.finalState_swap_lt_of_quadratic_degStep 0.01 (by norm_num) (by norm_num [P]) hquad
      (by norm_num [P])
  · rw [qualityIndicator_eq_one_iff]; unfold outputQuality; norm_num [P]
  · rw [qualityIndicator_eq_one_iff]
    unfold outputQuality stateAfterFirst firstProcTime degStep workloadWear
    simp only [P, zero_mul, zero_add]
    rw [max_eq_right (by norm_num)]
    norm_num
  · unfold outputQuality stateAfterFirst firstProcTime degStep workloadWear
    simp only [P, zero_mul, zero_add]
    rw [max_eq_right (by norm_num)]
    norm_num
  · rw [qualityIndicator_eq_zero_iff]
    unfold outputQuality stateAfterFirst firstProcTime degStep workloadWear
    simp only [P, zero_mul, zero_add]
    rw [max_eq_right (by norm_num)]
    norm_num

end TwoJobPair

end Papers.arxiv_2411_01772
