module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan
   Li, Jianghua Liu, Zhi-Ming Ma, "Erlang Model for Multi-type Data Flow", arXiv:2411.00792
   (v1), https://arxiv.org/abs/2411.00792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.Probability.Distributions.DiscreteCompoundPoisson

/-!
# Definitions for Multi-Type Data Flow (MDF) and Erlang Multirate Loss Models

This module defines the probabilistic models, overload criteria, delay backlog recursion, and
stationary demand distributions for multi-type data flow (`MDF`) systems and the continuous-time
Erlang Multirate Loss Model (`EMLM`) from `arXiv:2411.00792v1`.

## Main declarations

- `poissonArrivalPMF`: point mass `e^{-r} r^k / k!` of a Poisson arrival count with rate `r ≥ 0`.
- `AgeDemandLaw`: family of age-indexed user demand probability laws on `ℕ` over `[T] = {0, …, T}`,
  together with `AgeDemandLaw.jointLaw` and `AgeDemandLaw.tailProb` for independent active users.
- `isNonTolerantBlocked`, `isTolerantBlocked`: non-tolerance (`C < S`) and tolerance (`C / α < S`)
  overload predicates.
- `delayBacklogStep`, `delayBacklogIter`, `delayUserUpdate`: Lindley-type aggregate backlog
  recursion `S(t) = max 0 (S(t - 1) - C) + arrival` and proportional per-user carryover update.
- `MDFSystem`: parameters `(N, lam, p, t_s, b, a)` for a discrete-time `MDF(λ, p, t_s)` system
  with `K` service classes of positive integer demands `b_k` and class probabilities `a_k`.
- `MDFSystem.stepArrivalRate`, `MDFSystem.stationaryClassLoad`, `MDFSystem.emlmClassLoad`,
  `MDFSystem.stationaryTotalLaw`, `MDFSystem.emlmTotalLaw`, `MDFSystem.blockingProb`, and
  `MDFSystem.emlmBlockingProb`.

## Source correspondence

All labels below refer to `black.tex` (`arXiv:2411.00792v1`):

- Section 2 (`\label{section2}`), `\label{non-to_1}`, `\label{to_1}`, `\label{S in delay}`:
  `poissonArrivalPMF`, `AgeDemandLaw`, `AgeDemandLaw.jointLaw`, `AgeDemandLaw.tailProb`,
  `isNonTolerantBlocked`, `isTolerantBlocked`, `delayBacklogStep`, `delayBacklogIter`,
  `delayUserUpdate`.
- Section 3 (`\label{section3}`), Definition (`black.tex:297-299`), `\label{EMLM}`:
  `MDFSystem`, `MDFSystem.stepArrivalRate`, `MDFSystem.stationaryClassLoad`,
  `MDFSystem.emlmClassLoad`, `MDFSystem.stationaryTotalLaw`, `MDFSystem.emlmTotalLaw`,
  `MDFSystem.blockingProb`, `MDFSystem.emlmBlockingProb`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_00792

/-! ### 1. Poisson arrival probabilities and age-dependent demand families -/

/-- Point mass `e^{-r} r^k / k!` of a Poisson arrival count with rate `r : ℝ`. -/
def poissonArrivalPMF (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `poissonArrivalPMF`. -/
theorem poissonArrivalPMF_def (r : ℝ) (k : ℕ) :
    poissonArrivalPMF r k = Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  unfold poissonArrivalPMF
  rfl

/-- When `0 ≤ r`, `poissonArrivalPMF r k` coincides with the singleton mass of
`ProbabilityTheory.poissonMeasure (Real.toNNReal r)`. -/
theorem poissonArrivalPMF_eq_poissonMeasure_real {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    poissonArrivalPMF r k = (poissonMeasure (Real.toNNReal r)).real {k} := by
  rw [poissonArrivalPMF_def, poissonMeasure_real_singleton, Real.coe_toNNReal r hr]

/-- Nonnegativity of `poissonArrivalPMF r k` for `0 ≤ r`. -/
theorem poissonArrivalPMF_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ poissonArrivalPMF r k := by
  rw [poissonArrivalPMF_def]
  positivity

/-- Family of age-indexed integer user demand distributions `{W(s) : s ∈ {0, …, T}}` on `ℕ`,
representing the demand distribution of a user after `s` time units of active service. -/
structure AgeDemandLaw (T : ℕ) where
  /-- Probability mass function of user demand at active age `s : Fin (T + 1)`. -/
  pmf : Fin (T + 1) → PMF ℕ

/-- The product law of `k` independent active users with age vector `ages : Fin k → Fin (T + 1)`. -/
def AgeDemandLaw.jointLaw {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) : Measure (Fin k → ℕ) :=
  Measure.pi fun i : Fin k ↦ (W.pmf (ages i)).toMeasure

/-- Definitional unfolding of `AgeDemandLaw.jointLaw`. -/
theorem AgeDemandLaw.jointLaw_def {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) :
    W.jointLaw ages = Measure.pi fun i : Fin k ↦ (W.pmf (ages i)).toMeasure := by
  unfold AgeDemandLaw.jointLaw
  rfl

/-- `AgeDemandLaw.jointLaw ages` is always a probability measure. -/
instance AgeDemandLaw.instIsProbabilityMeasureJointLaw {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) : IsProbabilityMeasure (W.jointLaw ages) := by
  rw [AgeDemandLaw.jointLaw_def]
  infer_instance

/-- Tail probability `ℙ(∑_{i=1}^k W_i(t_i) > threshold)` for `k` independent active users with
ages `ages : Fin k → Fin (T + 1)`. -/
def AgeDemandLaw.tailProb {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) (threshold : ℝ) : ℝ :=
  (W.jointLaw ages).real {w : Fin k → ℕ | threshold < ((∑ i : Fin k, w i : ℕ) : ℝ)}

/-- Definitional unfolding of `AgeDemandLaw.tailProb`. -/
theorem AgeDemandLaw.tailProb_def {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) (threshold : ℝ) :
    W.tailProb ages threshold =
      (W.jointLaw ages).real {w : Fin k → ℕ | threshold < ((∑ i : Fin k, w i : ℕ) : ℝ)} := by
  unfold AgeDemandLaw.tailProb
  rfl

/-- Nonnegativity of `AgeDemandLaw.tailProb`. -/
theorem AgeDemandLaw.tailProb_nonneg {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) (threshold : ℝ) :
    0 ≤ W.tailProb ages threshold :=
  MeasureTheory.measureReal_nonneg

/-- Bound `AgeDemandLaw.tailProb ≤ 1`. -/
theorem AgeDemandLaw.tailProb_le_one {T : ℕ} (W : AgeDemandLaw T) {k : ℕ}
    (ages : Fin k → Fin (T + 1)) (threshold : ℝ) :
    W.tailProb ages threshold ≤ 1 := by
  rw [AgeDemandLaw.tailProb_def, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- For `k = 0` and `0 ≤ threshold`, `AgeDemandLaw.tailProb` vanishes. -/
theorem AgeDemandLaw.tailProb_zero_of_nonneg {T : ℕ} (W : AgeDemandLaw T)
    (ages : Fin 0 → Fin (T + 1)) {threshold : ℝ} (hth : 0 ≤ threshold) :
    W.tailProb ages threshold = 0 := by
  rw [AgeDemandLaw.tailProb_def]
  have hemp : {w : Fin 0 → ℕ | threshold < ((∑ i : Fin 0, w i : ℕ) : ℝ)} = ∅ := by
    ext w
    simp [not_lt.mpr hth]
  rw [hemp]
  simp

/-! ### 2. Overload predicates and delay backlog recursion -/

/-- Non-tolerance overload predicate: total demand `S` exceeds available resources `C`. -/
def isNonTolerantBlocked (C S : ℝ) : Prop :=
  C < S

/-- Definitional unfolding of `isNonTolerantBlocked`. -/
@[simp, grind =]
theorem isNonTolerantBlocked_iff (C S : ℝ) : isNonTolerantBlocked C S ↔ C < S := by
  unfold isNonTolerantBlocked
  rfl

/-- Equivalence between `C / S < 1` and `isNonTolerantBlocked C S` for positive demand `S > 0`. -/
theorem div_lt_one_iff_isNonTolerantBlocked {C S : ℝ} (hS : 0 < S) :
    C / S < 1 ↔ isNonTolerantBlocked C S := by
  rw [isNonTolerantBlocked_iff, div_lt_one hS]

/-- Tolerance overload predicate with tolerance parameter `α ∈ (0, 1)`: total demand `S` exceeds
the compressed capacity `C / α`. -/
def isTolerantBlocked (C α S : ℝ) : Prop :=
  C / α < S

/-- Definitional unfolding of `isTolerantBlocked`. -/
@[simp, grind =]
theorem isTolerantBlocked_iff (C α S : ℝ) : isTolerantBlocked C α S ↔ C / α < S := by
  unfold isTolerantBlocked
  rfl

/-- Equivalence between `C / S < α` and `isTolerantBlocked C α S` for `0 < α` and `0 < S`. -/
theorem div_lt_iff_isTolerantBlocked {C α S : ℝ} (hα : 0 < α) (hS : 0 < S) :
    C / S < α ↔ isTolerantBlocked C α S := by
  rw [isTolerantBlocked_iff, div_lt_iff₀ hS, div_lt_iff₀ hα, mul_comm]

/-- One-step Lindley-type aggregate backlog transition `S(t) = max 0 (S(t - 1) - C) + arrival`. -/
def delayBacklogStep (C S_prev arrival : ℝ) : ℝ :=
  max 0 (S_prev - C) + arrival

/-- Definitional unfolding of `delayBacklogStep`. -/
theorem delayBacklogStep_def (C S_prev arrival : ℝ) :
    delayBacklogStep C S_prev arrival = max 0 (S_prev - C) + arrival := by
  unfold delayBacklogStep
  rfl

/-- Multi-step aggregate backlog evolution from initial backlog `S₀` driven by an arrival stream
`arrivals : ℕ → ℝ`. -/
def delayBacklogIter (C S₀ : ℝ) (arrivals : ℕ → ℝ) : ℕ → ℝ
  | 0 => S₀
  | t + 1 => delayBacklogStep C (delayBacklogIter C S₀ arrivals t) (arrivals t)

/-- Base case of `delayBacklogIter`. -/
@[simp]
theorem delayBacklogIter_zero (C S₀ : ℝ) (arrivals : ℕ → ℝ) :
    delayBacklogIter C S₀ arrivals 0 = S₀ := by
  unfold delayBacklogIter
  rfl

/-- Recursive step of `delayBacklogIter`. -/
@[simp]
theorem delayBacklogIter_succ (C S₀ : ℝ) (arrivals : ℕ → ℝ) (t : ℕ) :
    delayBacklogIter C S₀ arrivals (t + 1) =
      delayBacklogStep C (delayBacklogIter C S₀ arrivals t) (arrivals t) := by
  conv_lhs => unfold delayBacklogIter

/-- Proportional per-user demand update under delay:
`Y_i(t) = X_i(t) + Y_i(t - 1) * max (1 - C / S_prev) 0`. -/
def delayUserUpdate (C S_prev Y_prev X_curr : ℝ) : ℝ :=
  X_curr + Y_prev * max (1 - C / S_prev) 0

/-- Definitional unfolding of `delayUserUpdate`. -/
theorem delayUserUpdate_def (C S_prev Y_prev X_curr : ℝ) :
    delayUserUpdate C S_prev Y_prev X_curr = X_curr + Y_prev * max (1 - C / S_prev) 0 := by
  unfold delayUserUpdate
  rfl

/-! ### 3. Memoryless discrete-time `MDF(λ, p, t_s)` and continuous-time `EMLM` systems -/

/-- Parameters of a memoryless multi-type data flow system `MDF(λ, p, t_s)` with `K` service
classes, community size `N`, per-user arrival rate `λ`, step continuation probability `p`,
time step `t_s`, class resource demands `b : Fin K → ℕ`, and class probabilities `a : Fin K → ℝ`. -/
structure MDFSystem (K : ℕ) where
  /-- Number of potential users in the community. -/
  N : ℕ
  /-- Per-user arrival rate `λ > 0`. -/
  lam : ℝ
  /-- Single-step survival probability `p ∈ (0, 1)`. -/
  p : ℝ
  /-- Discrete time step `t_s > 0`. -/
  t_s : ℝ
  /-- Positive integer resource requirement `b_k` of class `k`. -/
  b : Fin K → ℕ
  /-- Class probability distribution `a_k` across `k : Fin K`. -/
  a : Fin K → ℝ
  /-- Community size is positive. -/
  hN : 0 < N
  /-- Arrival rate is positive. -/
  hlam : 0 < lam
  /-- Survival probability is strictly positive. -/
  hp_pos : 0 < p
  /-- Survival probability is strictly less than `1`. -/
  hp_lt_one : p < 1
  /-- Time step is strictly positive. -/
  ht_s : 0 < t_s
  /-- Every class requires at least one resource unit. -/
  hb_pos : ∀ k : Fin K, 0 < b k
  /-- Every class probability is nonnegative. -/
  ha_nonneg : ∀ k : Fin K, 0 ≤ a k
  /-- Class probabilities sum to `1`. -/
  ha_sum : ∑ k : Fin K, a k = 1

/-- Mean number of arriving users per time step `t_s` in `MDFSystem`. -/
def MDFSystem.stepArrivalRate {K : ℕ} (sys : MDFSystem K) : ℝ :=
  sys.lam * (sys.N : ℝ) * sys.t_s

/-- Definitional unfolding of `MDFSystem.stepArrivalRate`. -/
theorem MDFSystem.stepArrivalRate_def {K : ℕ} (sys : MDFSystem K) :
    sys.stepArrivalRate = sys.lam * (sys.N : ℝ) * sys.t_s := by
  unfold MDFSystem.stepArrivalRate
  rfl

/-- Positivity of `MDFSystem.stepArrivalRate`. -/
theorem MDFSystem.stepArrivalRate_pos {K : ℕ} (sys : MDFSystem K) :
    0 < sys.stepArrivalRate := by
  rw [MDFSystem.stepArrivalRate_def]
  have hN : (0 : ℝ) < sys.N := Nat.cast_pos.mpr sys.hN
  have := sys.hlam
  have := sys.ht_s
  positivity

/-- Exact stationary class-`k` offered load `λ N t_s a_k / (1 - p)` of `MDF(λ, p, t_s)`. -/
def MDFSystem.stationaryClassLoad {K : ℕ} (sys : MDFSystem K) (k : Fin K) : ℝ :=
  sys.lam * (sys.N : ℝ) * sys.t_s * sys.a k / (1 - sys.p)

/-- Definitional unfolding of `MDFSystem.stationaryClassLoad`. -/
theorem MDFSystem.stationaryClassLoad_def {K : ℕ} (sys : MDFSystem K) (k : Fin K) :
    sys.stationaryClassLoad k = sys.lam * (sys.N : ℝ) * sys.t_s * sys.a k / (1 - sys.p) := by
  unfold MDFSystem.stationaryClassLoad
  rfl

/-- Nonnegativity of `MDFSystem.stationaryClassLoad`. -/
theorem MDFSystem.stationaryClassLoad_nonneg {K : ℕ} (sys : MDFSystem K) (k : Fin K) :
    0 ≤ sys.stationaryClassLoad k := by
  rw [MDFSystem.stationaryClassLoad_def]
  have h1p : 0 < 1 - sys.p := sub_pos.mpr sys.hp_lt_one
  have := sys.hlam
  have := sys.ht_s
  have := sys.ha_nonneg k
  positivity

/-- Continuous-time `EMLM` class-`k` offered load `λ N a_k / μ` at departure rate `μ > 0`. -/
def MDFSystem.emlmClassLoad {K : ℕ} (sys : MDFSystem K) (mu : ℝ) (k : Fin K) : ℝ :=
  sys.lam * (sys.N : ℝ) * sys.a k / mu

/-- Definitional unfolding of `MDFSystem.emlmClassLoad`. -/
theorem MDFSystem.emlmClassLoad_def {K : ℕ} (sys : MDFSystem K) (mu : ℝ) (k : Fin K) :
    sys.emlmClassLoad mu k = sys.lam * (sys.N : ℝ) * sys.a k / mu := by
  unfold MDFSystem.emlmClassLoad
  rfl

/-- Nonnegativity of `MDFSystem.emlmClassLoad` for `0 < mu`. -/
theorem MDFSystem.emlmClassLoad_nonneg {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu)
    (k : Fin K) : 0 ≤ sys.emlmClassLoad mu k := by
  rw [MDFSystem.emlmClassLoad_def]
  have := sys.hlam
  have := sys.ha_nonneg k
  positivity

/-- Law of the stationary total demand `S_{λ, p, t_s} = ∑_{k=1}^K b_k P_k` where
`P_k ~ Poi(λ N t_s a_k / (1 - p))` are independent. -/
def MDFSystem.stationaryTotalLaw {K : ℕ} (sys : MDFSystem K) : Measure ℕ :=
  (Measure.pi fun k : Fin K ↦
    poissonMeasure (Real.toNNReal (sys.stationaryClassLoad k))).map
      (fun N : Fin K → ℕ ↦ ∑ k : Fin K, sys.b k * N k)

/-- Definitional unfolding of `MDFSystem.stationaryTotalLaw`. -/
theorem MDFSystem.stationaryTotalLaw_def {K : ℕ} (sys : MDFSystem K) :
    sys.stationaryTotalLaw =
      (Measure.pi fun k : Fin K ↦
        poissonMeasure (Real.toNNReal (sys.stationaryClassLoad k))).map
          (fun N : Fin K → ℕ ↦ ∑ k : Fin K, sys.b k * N k) := by
  unfold MDFSystem.stationaryTotalLaw
  rfl

/-- `MDFSystem.stationaryTotalLaw` is a probability measure on `ℕ`. -/
instance MDFSystem.instIsProbabilityMeasureStationaryTotalLaw {K : ℕ} (sys : MDFSystem K) :
    IsProbabilityMeasure sys.stationaryTotalLaw where
  measure_univ := by
    rw [MDFSystem.stationaryTotalLaw_def, Measure.map_apply
      (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _) MeasurableSet.univ]
    simp

/-- Law of the continuous-time `EMLM` total demand `S_{EMLM} = ∑_{k=1}^K b_k M_k` where
`M_k ~ Poi(λ N a_k / μ)` are independent. -/
def MDFSystem.emlmTotalLaw {K : ℕ} (sys : MDFSystem K) (mu : ℝ) : Measure ℕ :=
  (Measure.pi fun k : Fin K ↦
    poissonMeasure (Real.toNNReal (sys.emlmClassLoad mu k))).map
      (fun M : Fin K → ℕ ↦ ∑ k : Fin K, sys.b k * M k)

/-- Definitional unfolding of `MDFSystem.emlmTotalLaw`. -/
theorem MDFSystem.emlmTotalLaw_def {K : ℕ} (sys : MDFSystem K) (mu : ℝ) :
    sys.emlmTotalLaw mu =
      (Measure.pi fun k : Fin K ↦
        poissonMeasure (Real.toNNReal (sys.emlmClassLoad mu k))).map
          (fun M : Fin K → ℕ ↦ ∑ k : Fin K, sys.b k * M k) := by
  unfold MDFSystem.emlmTotalLaw
  rfl

/-- `MDFSystem.emlmTotalLaw mu` is a probability measure on `ℕ`. -/
instance MDFSystem.instIsProbabilityMeasureEmlmTotalLaw {K : ℕ} (sys : MDFSystem K) (mu : ℝ) :
    IsProbabilityMeasure (sys.emlmTotalLaw mu) where
  measure_univ := by
    rw [MDFSystem.emlmTotalLaw_def, Measure.map_apply
      (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _) MeasurableSet.univ]
    simp

/-- Tolerance blocking probability `ℙ(S_{λ, p, t_s} > C / α)` under `sys.stationaryTotalLaw`. -/
def MDFSystem.blockingProb {K : ℕ} (sys : MDFSystem K) (C α : ℝ) : ℝ :=
  sys.stationaryTotalLaw.real {j : ℕ | C / α < (j : ℝ)}

/-- Definitional unfolding of `MDFSystem.blockingProb`. -/
theorem MDFSystem.blockingProb_def {K : ℕ} (sys : MDFSystem K) (C α : ℝ) :
    sys.blockingProb C α = sys.stationaryTotalLaw.real {j : ℕ | C / α < (j : ℝ)} := by
  unfold MDFSystem.blockingProb
  rfl

/-- Tolerance blocking probability `ℙ(S_{EMLM} > C / α)` under `sys.emlmTotalLaw mu`. -/
def MDFSystem.emlmBlockingProb {K : ℕ} (sys : MDFSystem K) (mu C α : ℝ) : ℝ :=
  (sys.emlmTotalLaw mu).real {j : ℕ | C / α < (j : ℝ)}

/-- Definitional unfolding of `MDFSystem.emlmBlockingProb`. -/
theorem MDFSystem.emlmBlockingProb_def {K : ℕ} (sys : MDFSystem K) (mu C α : ℝ) :
    sys.emlmBlockingProb mu C α = (sys.emlmTotalLaw mu).real {j : ℕ | C / α < (j : ℝ)} := by
  unfold MDFSystem.emlmBlockingProb
  rfl

end Papers.arxiv_2411_00792
