module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries

import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Time Windows and Admissible Step Sizes (`arXiv:2405.16954`)

This module formalizes the deterministic time-window machinery and admissible step-size schedules
from Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex
setting: A time window-based analysis*, `arXiv:2405.16954` (2024):

1. **Natural time scales and cumulative algorithmic clock**
   (`Papers.arxiv_2405_16954.timeScale`, `Papers.arxiv_2405_16954.timeClock`): interval sums
   `Δ_{k,n} = ∑ i ∈ Finset.Ico k n, α i` and 1-indexed cumulative sums `Δ_k = ∑ i=1^k α_i`,
   including additivity, monotonicity, and divergence of `timeClock` under non-summability.
2. **Time-window endpoint mapping, time indices, and window partition**
   (`Papers.arxiv_2405_16954.windowEnd`, `Papers.arxiv_2405_16954.windowIndex`,
   `Papers.arxiv_2405_16954.windowSet`): the mapping
   `ϖ(k, T) = max (k + 1) (sSup {n ≥ k | Δ_{k,n} ≤ T})` guarded by `bddAbove_timeScale_le`,
   the strictly increasing index sequence `γ_1 = 1`, `γ_{k+1} = ϖ(γ_k, T)`, the half-open window
   blocks `Γ_k = {t | γ_k < t ≤ γ_{k+1}}` partitioning `{t : ℕ | 1 < t}`, and block-sum
   telescoping `sum_Ico_windowIndex_eq`.
3. **Admissible step sizes and time-window length bounds**
   (`Papers.arxiv_2405_16954.IsAdmissibleStepSize`,
   `Papers.arxiv_2405_16954.IsBasicStepSize`,
   `Papers.arxiv_2405_16954.timeScale_windowIndex_mem_Icc`): weighted and unweighted
   non-increasing positive non-summable square-summable schedules, vanishing of admissible step
   sizes, asymptotic window-length bounds `δ * T ≤ Δ_{γ_k, γ_{k+1}} ≤ T` for `δ ∈ [0, 1)`, and
   linear clock comparison bounds along `γ_k`.

## Main declarations

* `Papers.arxiv_2405_16954.timeScale`: interval sum `∑ i ∈ Finset.Ico k n, α i`.
* `Papers.arxiv_2405_16954.timeClock`: 1-indexed cumulative clock `timeScale α 1 (k + 1)`.
* `Papers.arxiv_2405_16954.windowEnd`, `Papers.arxiv_2405_16954.windowIndex`,
  `Papers.arxiv_2405_16954.windowSet`, `Papers.arxiv_2405_16954.exists_unique_mem_windowSet`,
  `Papers.arxiv_2405_16954.sum_Ico_windowIndex_eq`: time-window mapping and index partition.
* `Papers.arxiv_2405_16954.IsAdmissibleStepSize`, `Papers.arxiv_2405_16954.IsBasicStepSize`,
  `Papers.arxiv_2405_16954.isBasicStepSize_one_div`: step-size conditions and harmonic witness.
* `Papers.arxiv_2405_16954.timeScale_windowIndex_mem_Icc`: asymptotic window-length bounds.

## Source correspondence

* `\label{subsec:time win}` (`sgdm.tex`, lines 474–480):
  `timeScale`, `windowEnd`, `windowIndex`, `windowSet`, `exists_unique_mem_windowSet`,
  `sum_Ico_windowIndex_eq`.
* `\label{lem:time-length}` (`sgdm.tex`, lines 559–565):
  `timeScale_windowIndex_mem_Icc`.
* `\label{step size-1}` (`sgdm.tex`, lines 569–573):
  `IsAdmissibleStepSize`.
* `\label{eq:ass-step}` (`sgdm.tex`, lines 676–678):
  `IsBasicStepSize`.
* `\label{eq:kl-stepsizes}` (`sgdm.tex`, line 841):
  `timeClock`.

## Formalization Notes

None.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2405_16954

/-! ### Natural time scales and cumulative algorithmic clock -/

/-- Natural time scale `∑ i ∈ Finset.Ico k n, α i` between indices `k` and `n` (zero when
`n ≤ k`). -/
def timeScale (α : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico k n, α i

/-- Definitional expansion of `timeScale` as a finite sum over `Finset.Ico k n`. -/
lemma timeScale_def (α : ℕ → ℝ) (k n : ℕ) :
    timeScale α k n = ∑ i ∈ Finset.Ico k n, α i := by
  rfl

/-- At equal endpoints `k`, `timeScale` vanishes. -/
@[simp, grind =]
lemma timeScale_self (α : ℕ → ℝ) (k : ℕ) : timeScale α k k = 0 := by
  simp [timeScale]

/-- Whenever `n ≤ k`, `timeScale α k n` vanishes. -/
lemma timeScale_of_le {α : ℕ → ℝ} {k n : ℕ} (hnk : n ≤ k) : timeScale α k n = 0 := by
  simp [timeScale, Finset.Ico_eq_empty_of_le hnk]

/-- Right-endpoint successor expansion of `timeScale` for `k ≤ n`. -/
lemma timeScale_succ_right {α : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n) :
    timeScale α k (n + 1) = timeScale α k n + α n := by
  rw [timeScale_def, timeScale_def, Finset.sum_Ico_succ_top hkn]

/-- Left-endpoint successor expansion of `timeScale` for `k < n`. -/
lemma timeScale_succ_left {α : ℕ → ℝ} {k n : ℕ} (hkn : k < n) :
    timeScale α k n = α k + timeScale α (k + 1) n := by
  rw [timeScale_def, timeScale_def, Finset.sum_eq_sum_Ico_succ_bot hkn]

/-- Additivity of `timeScale` over consecutive index intervals `k ≤ m ≤ n`. -/
lemma timeScale_add {α : ℕ → ℝ} {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    timeScale α k m + timeScale α m n = timeScale α k n := by
  rw [timeScale_def, timeScale_def, timeScale_def, Finset.sum_Ico_consecutive α hkm hmn]

/-- Nonnegativity of `timeScale α k n` when `0 ≤ α i` for all `i ≥ k`. -/
lemma timeScale_nonneg {α : ℕ → ℝ} {k : ℕ} (hα : ∀ i ≥ k, 0 ≤ α i) (n : ℕ) :
    0 ≤ timeScale α k n :=
  Finset.sum_nonneg fun i hi ↦ hα i (Finset.mem_Ico.mp hi).1

/-- Monotonicity of `timeScale α k` in the right endpoint when `0 ≤ α i` for all `i ≥ k`. -/
lemma timeScale_mono_right {α : ℕ → ℝ} {k : ℕ} (hα : ∀ i ≥ k, 0 ≤ α i) :
    Monotone (timeScale α k) := by
  intro m n hmn
  rcases le_total k m with hkm | hmk
  · rw [← timeScale_add hkm hmn]
    exact le_add_of_nonneg_right (timeScale_nonneg (fun i hi ↦ hα i (hkm.trans hi)) n)
  · rw [timeScale_of_le hmk]
    exact timeScale_nonneg hα n

/-- Strict positivity of `timeScale α k n` when `k < n` and `0 < α i` for all `i ≥ k`. -/
lemma timeScale_pos_of_lt {α : ℕ → ℝ} {k n : ℕ} (hα : ∀ i ≥ k, 0 < α i) (hkn : k < n) :
    0 < timeScale α k n :=
  Finset.sum_pos (fun i hi ↦ hα i (Finset.mem_Ico.mp hi).1) ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hkn⟩⟩

/-- Cumulative 1-indexed algorithmic clock `∑ i ∈ Finset.Ico 1 (k + 1), α i` (zero at `k = 0`). -/
def timeClock (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  timeScale α 1 (k + 1)

/-- Definitional expansion of `timeClock` in terms of `timeScale`. -/
lemma timeClock_def (α : ℕ → ℝ) (k : ℕ) :
    timeClock α k = timeScale α 1 (k + 1) := by
  rfl

/-- At index `0`, the cumulative 1-indexed algorithmic clock `timeClock` vanishes. -/
@[simp, grind =]
lemma timeClock_zero (α : ℕ → ℝ) : timeClock α 0 = 0 := by
  simp [timeClock]

/-- One-step recurrence for `timeClock`: `timeClock α (k + 1) = timeClock α k + α (k + 1)`. -/
@[simp, grind =]
lemma timeClock_succ (α : ℕ → ℝ) (k : ℕ) :
    timeClock α (k + 1) = timeClock α k + α (k + 1) := by
  rw [timeClock_def, timeClock_def, timeScale_succ_right (Nat.le_add_left 1 k)]

/-- Nonnegativity of `timeClock` when `0 ≤ α i` for all `i ≥ 1`. -/
lemma timeClock_nonneg {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 ≤ α i) (k : ℕ) :
    0 ≤ timeClock α k :=
  timeScale_nonneg hα (k + 1)

/-- Positivity of `timeClock α k` when `1 ≤ k` and `0 < α i` for all `i ≥ 1`. -/
lemma timeClock_pos {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) {k : ℕ} (hk : 1 ≤ k) :
    0 < timeClock α k :=
  timeScale_pos_of_lt hα (Nat.lt_succ_of_le hk)

/-- Monotonicity of `timeClock` when `0 ≤ α i` for all `i ≥ 1`. -/
lemma timeClock_mono {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 ≤ α i) : Monotone (timeClock α) :=
  fun _ _ hkn ↦ timeScale_mono_right hα (Nat.succ_le_succ hkn)

/-- Strict monotonicity of `timeClock` when `0 < α i` for all `i ≥ 1`. -/
lemma timeClock_strictMono {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) : StrictMono (timeClock α) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [timeClock_succ]
    exact lt_add_of_pos_right _ (hα (k + 1) (Nat.le_add_left 1 k))

/-- Increment identity relating `timeClock` and `timeScale` for `k ≤ n`. -/
lemma timeClock_sub {α : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n) :
    timeClock α n - timeClock α k = timeScale α (k + 1) (n + 1) := by
  have hadd := timeScale_add (α := α) (Nat.le_add_left 1 k) (Nat.succ_le_succ hkn)
  rw [← timeClock_def, ← timeClock_def] at hadd
  linarith

/-- Divergence of `timeClock α` to `+∞` for a sequence with `0 ≤ α i` for `i ≥ 1` that is not
summable. -/
theorem tendsto_timeClock_atTop_of_not_summable {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 ≤ α i)
    (hns : ¬ Summable α) :
    Tendsto (timeClock α) atTop atTop := by
  have hclock_eq : timeClock α = stepClock (fun i ↦ α (i + 1)) := by
    ext k
    rw [timeClock_def, timeScale_def, stepClock_def, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_comm]
  have hns_shift : ¬ Summable (fun i ↦ α (i + 1)) :=
    mt (summable_nat_add_iff 1).mp hns
  rw [hclock_eq]
  exact (tendsto_stepClock_atTop_iff_not_summable fun i ↦ hα (i + 1) (Nat.le_add_left 1 i)).mpr
    hns_shift

/-! ### Time-window endpoint mapping, time indices, and window partition -/

/-- Time-window endpoint mapping `max (k + 1) (sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T})`. -/
noncomputable def windowEnd (α : ℕ → ℝ) (k : ℕ) (T : ℝ) : ℕ :=
  max (k + 1) (sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T})

/-- Definitional expansion of `windowEnd`. -/
lemma windowEnd_def (α : ℕ → ℝ) (k : ℕ) (T : ℝ) :
    windowEnd α k T = max (k + 1) (sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T}) := by
  rfl

/-- Guard for `sSup` in `windowEnd`: when `1 ≤ k`, `0 < α i` for `i ≥ 1`, and `α` is not
summable, `{n : ℕ | k ≤ n ∧ timeScale α k n ≤ T}` is bounded above for any `T`. -/
lemma bddAbove_timeScale_le {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) (hns : ¬ Summable α)
    {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    BddAbove {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T} := by
  have hα0 : ∀ i ≥ 1, 0 ≤ α i := fun i hi ↦ (hα i hi).le
  have htop : Tendsto (timeClock α) atTop atTop :=
    tendsto_timeClock_atTop_of_not_summable hα0 hns
  have hsub : Tendsto (fun n : ℕ ↦ timeClock α (n - 1) - timeScale α 1 k) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-timeScale α 1 k)
      (htop.comp (tendsto_sub_atTop_nat 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub.eventually (eventually_gt_atTop T))
  refine ⟨max N k, fun n hn ↦ ?_⟩
  by_contra hlt
  have hn_ge : max N k + 1 ≤ n := Nat.lt_of_not_ge hlt
  have hnN : N ≤ n := (le_max_left N k).trans (hn_ge.trans' (Nat.le_succ _))
  have hkn : k ≤ n := hn.1
  have hk1 : 1 ≤ n := hk.trans hkn
  have hadd := timeScale_add (α := α) hk hkn
  have hclk : timeScale α 1 n = timeClock α (n - 1) := by
    rw [timeClock_def, Nat.sub_add_cancel hk1]
  rw [hclk] at hadd
  have hgt : T < timeScale α k n := by
    have h1 := hN n hnN
    linarith
  exact absurd hn.2 (not_le_of_gt hgt)

/-- `windowEnd α k T` is always at least `k + 1`. -/
lemma succ_le_windowEnd (α : ℕ → ℝ) (k : ℕ) (T : ℝ) : k + 1 ≤ windowEnd α k T :=
  le_max_left _ _

/-- `windowEnd α k T` is strictly greater than `k`. -/
lemma lt_windowEnd (α : ℕ → ℝ) (k : ℕ) (T : ℝ) : k < windowEnd α k T :=
  Nat.lt_of_succ_le (succ_le_windowEnd α k T)

/-- When `1 ≤ k`, `0 < α i` for `i ≥ 1`, `α` is not summable, and `α k ≤ T`, `windowEnd α k T`
equals the supremum `sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T}`. -/
lemma windowEnd_eq_sSup {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) (hns : ¬ Summable α)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hαT : α k ≤ T) :
    windowEnd α k T = sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T} := by
  have hmem : k + 1 ∈ {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T} := by
    refine ⟨Nat.le_succ k, ?_⟩
    rw [timeScale_succ_right le_rfl, timeScale_self, zero_add]
    exact hαT
  have hle : k + 1 ≤ sSup {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T} :=
    le_csSup (bddAbove_timeScale_le hα hns hk T) hmem
  rw [windowEnd_def, max_eq_right hle]

/-- Upper window-length bound: when `1 ≤ k`, `0 < α i` for `i ≥ 1`, `α` is not summable, and
`α k ≤ T`, the time scale up to `windowEnd α k T` is at most `T`. -/
lemma timeScale_windowEnd_le {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) (hns : ¬ Summable α)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hαT : α k ≤ T) :
    timeScale α k (windowEnd α k T) ≤ T := by
  let S : Set ℕ := {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T}
  have hne : S.Nonempty := ⟨k + 1, Nat.le_succ k, by
    rw [timeScale_succ_right le_rfl, timeScale_self, zero_add]; exact hαT⟩
  have hmem := Nat.sSup_mem hne (bddAbove_timeScale_le hα hns hk T)
  rw [windowEnd_eq_sSup hα hns hk hαT]
  exact hmem.2

/-- Optimality lower bound for `windowEnd`: when `1 ≤ k`, `0 < α i` for `i ≥ 1`, and `α` is not
summable, advancing one step past `windowEnd α k T` strictly exceeds `T`. -/
lemma lt_timeScale_windowEnd_succ {α : ℕ → ℝ} (hα : ∀ i ≥ 1, 0 < α i) (hns : ¬ Summable α)
    {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    T < timeScale α k (windowEnd α k T + 1) := by
  by_cases hT : 0 ≤ T
  · let S : Set ℕ := {n : ℕ | k ≤ n ∧ timeScale α k n ≤ T}
    have hne : S.Nonempty := ⟨k, le_rfl, by rw [timeScale_self]; exact hT⟩
    have hbdd := bddAbove_timeScale_le hα hns hk T
    have hmem := Nat.sSup_mem hne hbdd
    have hnot : sSup S + 1 ∉ S := fun h ↦ by
      have hle : sSup S + 1 ≤ sSup S := le_csSup hbdd h
      exact Nat.not_succ_le_self _ hle
    have hlt : T < timeScale α k (sSup S + 1) := by
      by_contra hle
      exact hnot ⟨hmem.1.trans (Nat.le_succ _), not_lt.mp hle⟩
    have hmono := timeScale_mono_right (fun i hi ↦ (hα i (hk.trans hi)).le)
      (Nat.succ_le_succ (le_max_right (k + 1) (sSup S)))
    change timeScale α k (sSup S + 1) ≤ timeScale α k (windowEnd α k T + 1) at hmono
    exact lt_of_lt_of_le hlt hmono
  · have hpos : 0 < timeScale α k (windowEnd α k T + 1) :=
      timeScale_pos_of_lt (fun i hi ↦ hα i (hk.trans hi))
        ((lt_windowEnd α k T).trans (Nat.lt_succ_self _))
    exact lt_trans (not_le.mp hT) hpos

/-- Sequence of time-window boundary indices (`windowIndex α T 0 = 0`, `windowIndex α T 1 = 1`,
and `windowIndex α T (k + 1) = windowEnd α (windowIndex α T k) T` for `k ≥ 1`). -/
noncomputable def windowIndex (α : ℕ → ℝ) (T : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => windowEnd α (windowIndex α T (k + 1)) T

/-- At index `0`, `windowIndex` equals `0`. -/
@[simp, grind =]
lemma windowIndex_zero (α : ℕ → ℝ) (T : ℝ) : windowIndex α T 0 = 0 := by
  rfl

/-- At index `1`, `windowIndex` equals `1`. -/
@[simp, grind =]
lemma windowIndex_one (α : ℕ → ℝ) (T : ℝ) : windowIndex α T 1 = 1 := by
  rfl

/-- Two-step recursive relation for `windowIndex`. -/
lemma windowIndex_succ_succ (α : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    windowIndex α T (k + 2) = windowEnd α (windowIndex α T (k + 1)) T := by
  rfl

/-- Recursive relation `windowIndex α T (k + 1) = windowEnd α (windowIndex α T k) T` for `k > 0`. -/
lemma windowIndex_succ_of_pos (α : ℕ → ℝ) (T : ℝ) {k : ℕ} (hk : 0 < k) :
    windowIndex α T (k + 1) = windowEnd α (windowIndex α T k) T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rfl

/-- `windowIndex α T` is strictly increasing on `ℕ`. -/
lemma windowIndex_strictMono (α : ℕ → ℝ) (T : ℝ) : StrictMono (windowIndex α T) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [windowIndex_succ_succ]
      exact lt_windowEnd α (windowIndex α T (m + 1)) T

/-- `windowIndex α T` is strictly increasing on `Set.Ici 1`. -/
lemma windowIndex_strictMonoOn (α : ℕ → ℝ) (T : ℝ) :
    StrictMonoOn (windowIndex α T) (Set.Ici 1) :=
  (windowIndex_strictMono α T).strictMonoOn _

/-- Lower bound `k ≤ windowIndex α T k` for all `k : ℕ`. -/
lemma le_windowIndex (α : ℕ → ℝ) (T : ℝ) (k : ℕ) : k ≤ windowIndex α T k :=
  (windowIndex_strictMono α T).id_le k

/-- One-step inequality `windowIndex α T k + 1 ≤ windowIndex α T (k + 1)` for all `k : ℕ`. -/
lemma windowIndex_succ_ge (α : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    windowIndex α T k + 1 ≤ windowIndex α T (k + 1) :=
  Nat.succ_le_of_lt ((windowIndex_strictMono α T) (Nat.lt_succ_self k))

/-- Half-open window block `{t : ℕ | windowIndex α T k < t ∧ t ≤ windowIndex α T (k + 1)}`. -/
def windowSet (α : ℕ → ℝ) (T : ℝ) (k : ℕ) : Set ℕ :=
  {t : ℕ | windowIndex α T k < t ∧ t ≤ windowIndex α T (k + 1)}

/-- Membership characterization for `windowSet`. -/
@[simp, grind =]
lemma mem_windowSet_iff (α : ℕ → ℝ) (T : ℝ) (k t : ℕ) :
    t ∈ windowSet α T k ↔ windowIndex α T k < t ∧ t ≤ windowIndex α T (k + 1) := by
  rfl

/-- Partition property: every `t > 1` belongs to `windowSet α T k` for a unique index `k ≥ 1`. -/
theorem exists_unique_mem_windowSet (α : ℕ → ℝ) (T : ℝ) {t : ℕ} (ht : 1 < t) :
    ∃! k, 1 ≤ k ∧ t ∈ windowSet α T k := by
  classical
  have hex : ∃ m : ℕ, t ≤ windowIndex α T m := ⟨t, le_windowIndex α T t⟩
  let m := Nat.find hex
  have hm_le : t ≤ windowIndex α T m := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hm_lt)
    have hγm : windowIndex α T m ≤ 1 := by
      have := (windowIndex_strictMono α T).monotone hm1
      simpa using this
    omega
  let k := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = m := Nat.sub_add_cancel (by omega)
  have hk_lt : windowIndex α T k < t := by
    have hnot : ¬ t ≤ windowIndex α T k := Nat.find_min hex (by omega)
    exact not_le.mp hnot
  have htk : t ≤ windowIndex α T (k + 1) := hkm ▸ hm_le
  refine ⟨k, ⟨hk1, (mem_windowSet_iff α T k t).mpr ⟨hk_lt, htk⟩⟩, ?_⟩
  rintro j ⟨_, hj⟩
  rw [mem_windowSet_iff] at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have hle : windowIndex α T (j + 1) ≤ windowIndex α T k :=
      (windowIndex_strictMono α T).monotone (Nat.succ_le_of_lt hjk)
    omega
  · have hle : windowIndex α T (k + 1) ≤ windowIndex α T j :=
      (windowIndex_strictMono α T).monotone (Nat.succ_le_of_lt hkj)
    omega

/-- Block-sum telescoping over time-window index intervals: summing inner `Finset.Ico` blocks over
`k ∈ Finset.Ico 1 K` equals the single `Finset.Ico 1 (windowIndex α T K)` sum. -/
theorem sum_Ico_windowIndex_eq {M : Type*} [AddCommMonoid M] (α : ℕ → ℝ) (T : ℝ)
    (f : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 K,
        ∑ i ∈ Finset.Ico (windowIndex α T k) (windowIndex α T (k + 1)), f i =
      ∑ i ∈ Finset.Ico 1 (windowIndex α T K), f i := by
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    clear hK0
    induction K, hK1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have h1m : 1 ≤ windowIndex α T m := hm.trans (le_windowIndex α T m)
      have hmm : windowIndex α T m ≤ windowIndex α T (m + 1) :=
        (windowIndex_strictMono α T).monotone (Nat.le_succ m)
      exact Finset.sum_Ico_consecutive f h1m hmm

/-! ### Admissible step sizes and time-window length bounds -/

/-- Admissible weighted step-size condition: `α` is positive, non-increasing on `[1, ∞)`, and
non-summable; `β` is positive and non-decreasing on `[1, ∞)`; and `∑ α_k^2 β_k^2 < ∞`. -/
def IsAdmissibleStepSize (α β : ℕ → ℝ) : Prop :=
  (∀ k ≥ 1, 0 < α k) ∧ AntitoneOn α (Set.Ici 1) ∧ ¬ Summable α ∧
    (∀ k ≥ 1, 0 < β k) ∧ MonotoneOn β (Set.Ici 1) ∧ Summable (fun k ↦ α k ^ 2 * β k ^ 2)

/-- Characterization of `IsAdmissibleStepSize`. -/
@[simp, grind =]
lemma isAdmissibleStepSize_iff {α β : ℕ → ℝ} :
    IsAdmissibleStepSize α β ↔
      (∀ k ≥ 1, 0 < α k) ∧ AntitoneOn α (Set.Ici 1) ∧ ¬ Summable α ∧
        (∀ k ≥ 1, 0 < β k) ∧ MonotoneOn β (Set.Ici 1) ∧ Summable (fun k ↦ α k ^ 2 * β k ^ 2) := by
  rfl

/-- An admissible step-size sequence `α` is positive for `k ≥ 1`. -/
lemma IsAdmissibleStepSize.pos {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) {k : ℕ}
    (hk : 1 ≤ k) : 0 < α k :=
  h.1 k hk

/-- An admissible step-size sequence `α` is non-increasing on `Set.Ici 1`. -/
lemma IsAdmissibleStepSize.antitoneOn {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    AntitoneOn α (Set.Ici 1) :=
  h.2.1

/-- An admissible step-size sequence `α` is not summable. -/
lemma IsAdmissibleStepSize.not_summable {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    ¬ Summable α :=
  h.2.2.1

/-- The weight sequence `β` of an admissible step-size pair is positive for `k ≥ 1`. -/
lemma IsAdmissibleStepSize.weight_pos {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) {k : ℕ}
    (hk : 1 ≤ k) : 0 < β k :=
  h.2.2.2.1 k hk

/-- The weight sequence `β` of an admissible step-size pair is non-decreasing on `Set.Ici 1`. -/
lemma IsAdmissibleStepSize.weight_monotoneOn {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    MonotoneOn β (Set.Ici 1) :=
  h.2.2.2.2.1

/-- The weighted squared sequence `k ↦ α k ^ 2 * β k ^ 2` of an admissible step-size pair is
summable. -/
lemma IsAdmissibleStepSize.summable_mul_sq {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    Summable (fun k ↦ α k ^ 2 * β k ^ 2) :=
  h.2.2.2.2.2

/-- For an admissible step-size pair `(α, β)`, the unweighted squares `k ↦ α k ^ 2` are
summable. -/
theorem IsAdmissibleStepSize.summable_sq {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    Summable (fun k ↦ α k ^ 2) := by
  have hβ1 : 0 < β 1 := h.weight_pos le_rfl
  have hβ1_sq : 0 < β 1 ^ 2 := sq_pos_of_pos hβ1
  have hsum_shift : Summable (fun k ↦ α (k + 1) ^ 2 * β (k + 1) ^ 2) :=
    (summable_nat_add_iff (f := fun k ↦ α k ^ 2 * β k ^ 2) 1).mpr h.summable_mul_sq
  have hle : ∀ k : ℕ, α (k + 1) ^ 2 * β 1 ^ 2 ≤ α (k + 1) ^ 2 * β (k + 1) ^ 2 := by
    intro k
    have hk1 : (1 : ℕ) ≤ k + 1 := Nat.le_add_left 1 k
    have hβ_le : β 1 ≤ β (k + 1) := h.weight_monotoneOn (Set.self_mem_Ici) hk1 hk1
    have hsq_le : β 1 ^ 2 ≤ β (k + 1) ^ 2 := by nlinarith [hβ1]
    exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
  have hsum_mul : Summable (fun k ↦ α (k + 1) ^ 2 * β 1 ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) hβ1_sq.le) hle hsum_shift
  have hsum_unshifted : Summable (fun k ↦ α (k + 1) ^ 2) := by
    refine (hsum_mul.mul_right (β 1 ^ 2)⁻¹).congr fun k ↦ ?_
    rw [mul_assoc, mul_inv_cancel₀ hβ1_sq.ne', mul_one]
  exact (summable_nat_add_iff (f := fun k ↦ α k ^ 2) 1).mp hsum_unshifted

/-- Every admissible step-size sequence `α` converges to `0`. -/
theorem IsAdmissibleStepSize.tendsto_zero {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    Tendsto α atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ α k ^ 2) atTop (𝓝 0) := h.summable_sq.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ √(α k ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact Real.sqrt_sq (h.pos hk).le

/-- Unweighted admissible step-size condition (`IsAdmissibleStepSize α (fun _ ↦ 1)`): `α` is
positive, non-increasing on `[1, ∞)`, non-summable, and square-summable. -/
def IsBasicStepSize (α : ℕ → ℝ) : Prop :=
  IsAdmissibleStepSize α (fun _ ↦ 1)

/-- Definitional equivalence between `IsBasicStepSize α` and
`IsAdmissibleStepSize α (fun _ ↦ 1)`. -/
lemma isBasicStepSize_def {α : ℕ → ℝ} :
    IsBasicStepSize α ↔ IsAdmissibleStepSize α (fun _ ↦ 1) := by
  rfl

/-- Characterization of `IsBasicStepSize`. -/
@[simp, grind =]
lemma isBasicStepSize_iff {α : ℕ → ℝ} :
    IsBasicStepSize α ↔
      (∀ k ≥ 1, 0 < α k) ∧ AntitoneOn α (Set.Ici 1) ∧ ¬ Summable α ∧
        Summable (fun k ↦ α k ^ 2) := by
  rw [isBasicStepSize_def, isAdmissibleStepSize_iff]
  constructor
  · rintro ⟨h1, h2, h3, _, _, h6⟩
    exact ⟨h1, h2, h3, by simpa using h6⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, by simpa using h4⟩

/-- Every admissible step-size pair `(α, β)` yields a basic step-size sequence `α`. -/
theorem IsAdmissibleStepSize.isBasicStepSize {α β : ℕ → ℝ} (h : IsAdmissibleStepSize α β) :
    IsBasicStepSize α :=
  isBasicStepSize_iff.mpr ⟨h.1, h.antitoneOn, h.not_summable, h.summable_sq⟩

/-- Reinterpret a basic step-size sequence `α` as an admissible step-size pair `(α, 1)`. -/
lemma IsBasicStepSize.isAdmissibleStepSize {α : ℕ → ℝ} (h : IsBasicStepSize α) :
    IsAdmissibleStepSize α (fun _ ↦ 1) :=
  isBasicStepSize_def.mp h

/-- A basic step-size sequence `α` is positive for `k ≥ 1`. -/
lemma IsBasicStepSize.pos {α : ℕ → ℝ} (h : IsBasicStepSize α) {k : ℕ} (hk : 1 ≤ k) :
    0 < α k :=
  h.isAdmissibleStepSize.pos hk

/-- A basic step-size sequence `α` is non-increasing on `Set.Ici 1`. -/
lemma IsBasicStepSize.antitoneOn {α : ℕ → ℝ} (h : IsBasicStepSize α) :
    AntitoneOn α (Set.Ici 1) :=
  h.isAdmissibleStepSize.antitoneOn

/-- A basic step-size sequence `α` is not summable. -/
lemma IsBasicStepSize.not_summable {α : ℕ → ℝ} (h : IsBasicStepSize α) :
    ¬ Summable α :=
  h.isAdmissibleStepSize.not_summable

/-- The squares of a basic step-size sequence `α` are summable. -/
lemma IsBasicStepSize.summable_sq {α : ℕ → ℝ} (h : IsBasicStepSize α) :
    Summable (fun k ↦ α k ^ 2) :=
  h.isAdmissibleStepSize.summable_sq

/-- Every basic step-size sequence `α` converges to `0`. -/
theorem IsBasicStepSize.tendsto_zero {α : ℕ → ℝ} (h : IsBasicStepSize α) :
    Tendsto α atTop (𝓝 0) :=
  h.isAdmissibleStepSize.tendsto_zero

/-- Non-vacuity witness: the harmonic step-size sequence `k ↦ 1 / (k : ℝ)` is a basic step-size
sequence. -/
theorem isBasicStepSize_one_div : IsBasicStepSize (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  refine isBasicStepSize_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  · intro a ha b hb hab
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    exact one_div_le_one_div_of_le ha_pos (Nat.cast_le.mpr hab)
  · simpa only [one_div] using Real.not_summable_natCast_inv
  · have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    refine hsum.congr fun k ↦ ?_
    simp [inv_pow]

/-- Asymptotic time-window length bounds: if `0 < α k` for `k ≥ 1`, `α k → 0`, `¬ Summable α`,
`0 < T`, and `δ ∈ [0, 1)`, then eventually `δ * T ≤ timeScale α (windowIndex α T k)
(windowIndex α T (k + 1)) ≤ T`. -/
theorem timeScale_windowIndex_mem_Icc {α : ℕ → ℝ} (hα : ∀ k ≥ 1, 0 < α k)
    (hα0 : Tendsto α atTop (𝓝 0)) (hns : ¬ Summable α) {T δ : ℝ} (hT : 0 < T)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ K_δ ≥ 1, ∀ k ≥ K_δ,
      δ * T ≤ timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ∧
        timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T := by
  have h1δ_pos : 0 < (1 - δ) * T := mul_pos (sub_pos.mpr hδ.2) hT
  have h1δ_le : (1 - δ) * T ≤ T := by
    nlinarith [hδ.1, hT]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hα0.eventually (gt_mem_nhds h1δ_pos))
  refine ⟨max K 1, le_max_right K 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  let m := windowIndex α T k
  let n := windowIndex α T (k + 1)
  have hn_eq : n = windowEnd α m T := windowIndex_succ_of_pos α T hk1
  have hm_ge_k : k ≤ m := le_windowIndex α T k
  have hm1 : 1 ≤ m := hk1.trans hm_ge_k
  have hmK : K ≤ m := hkK.trans hm_ge_k
  have hm_le_T : α m ≤ T := (hK m hmK).le.trans h1δ_le
  have hupper : timeScale α m n ≤ T := by
    rw [hn_eq]
    exact timeScale_windowEnd_le hα hns hm1 hm_le_T
  have hmn : m ≤ n := by
    rw [hn_eq]
    exact (lt_windowEnd α m T).le
  have hn_ge_K : K ≤ n := hmK.trans hmn
  have hlt : T < timeScale α m (n + 1) := by
    rw [hn_eq]
    exact lt_timeScale_windowEnd_succ hα hns hm1 T
  have hsucc : timeScale α m (n + 1) = timeScale α m n + α n := timeScale_succ_right hmn
  have hαn : α n ≤ (1 - δ) * T := (hK n hn_ge_K).le
  have hlower : δ * T ≤ timeScale α m n := by
    linarith
  exact ⟨hlower, hupper⟩

/-- Lower linear growth bound along time-window indices: when `K ≥ 1` and
`δ * T ≤ timeScale α (windowIndex α T i) (windowIndex α T (i + 1))` for all `i ≥ K`, the
time scale satisfies `δ * T * (k - i) ≤ timeScale α (windowIndex α T i) (windowIndex α T k)` for
all `K ≤ i ≤ k`. -/
theorem timeScale_windowIndex_sum_ge {α : ℕ → ℝ} {T δ : ℝ} {K : ℕ}
    (hwin : ∀ i ≥ K, δ * T ≤ timeScale α (windowIndex α T i) (windowIndex α T (i + 1)))
    {i k : ℕ} (hi : K ≤ i) (hik : i ≤ k) :
    δ * T * (k - i : ℕ) ≤
      timeScale α (windowIndex α T i) (windowIndex α T k) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    have him' : windowIndex α T i ≤ windowIndex α T m :=
      (windowIndex_strictMono α T).monotone him
    have hmm' : windowIndex α T m ≤ windowIndex α T (m + 1) :=
      (windowIndex_strictMono α T).monotone (Nat.le_succ m)
    rw [← timeScale_add him' hmm']
    have hstep := hwin m (hi.trans him)
    have hsub : m + 1 - i = (m - i) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith

/-- Upper clock increment bound along time-window indices: for `K ≤ i ≤ k` with `1 ≤ K` and
`timeScale α (windowIndex α T j) (windowIndex α T (j + 1)) ≤ T` for `j ≥ K`,
`timeClock α (windowIndex α T k) - timeClock α (windowIndex α T i) ≤
T * (k - i) + α (windowIndex α T k)`. -/
theorem timeClock_windowIndex_sub_le {α : ℕ → ℝ} (hα : ∀ k ≥ 1, 0 < α k) {T : ℝ}
    {K : ℕ} (hK : 1 ≤ K)
    (hwin : ∀ j ≥ K, timeScale α (windowIndex α T j) (windowIndex α T (j + 1)) ≤ T)
    {i k : ℕ} (hi : K ≤ i) (hik : i ≤ k) :
    timeClock α (windowIndex α T k) - timeClock α (windowIndex α T i) ≤
      T * (k - i : ℕ) + α (windowIndex α T k) := by
  have hi1 : 1 ≤ i := hK.trans hi
  have hγi : 1 ≤ windowIndex α T i := hi1.trans (le_windowIndex α T i)
  have hγik : windowIndex α T i ≤ windowIndex α T k :=
    (windowIndex_strictMono α T).monotone hik
  have hsub_clock : timeClock α (windowIndex α T k) - timeClock α (windowIndex α T i) =
      timeScale α (windowIndex α T i) (windowIndex α T k) -
        α (windowIndex α T i) + α (windowIndex α T k) := by
    have h1 := timeScale_succ_left (α := α) (Nat.lt_succ_of_le hγik)
    have h2 := timeScale_succ_right (α := α) hγik
    rw [timeClock_sub hγik]
    linarith
  have hupper : ∀ j, i ≤ j →
      timeScale α (windowIndex α T i) (windowIndex α T j) ≤ T * (j - i : ℕ) := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      have him' : windowIndex α T i ≤ windowIndex α T m :=
        (windowIndex_strictMono α T).monotone him
      have hmm' : windowIndex α T m ≤ windowIndex α T (m + 1) :=
        (windowIndex_strictMono α T).monotone (Nat.le_succ m)
      rw [← timeScale_add him' hmm']
      have hstep := hwin m (hi.trans him)
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
  have hαi : 0 ≤ α (windowIndex α T i) := (hα _ hγi).le
  linarith [hupper k hik]

end Papers.arxiv_2405_16954
