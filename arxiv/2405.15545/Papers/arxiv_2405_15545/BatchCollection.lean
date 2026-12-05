module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.EquilibriumExamples
public import Papers.arxiv_2405_15545.Assumptions
public import Papers.arxiv_2405_15545.Sampling

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Asynchronous Batch Collection Schedules and Coupon-Collector Building Blocks

Asynchronous heterogeneous worker schedules, deterministic completion-time bounds (`ComputeBatch`,
`ComputeBatchDifference`), unbiasedness and variance bridges, and coupon-collector phase hit
probabilities, geometric phase distributions, harmonic-sum bounds, and argmin cutoff sandwiches
under standard Lean axioms. (The randomized while-loop execution model and expected-time theorems
for `ComputeGradient`, `ComputeBatchAnySampling`, and `ComputeBatchDifferenceAnySampling` live in
`Papers.arxiv_2405_15545.AsyncCollectionExec`.)

## Main declarations

* **Schedules & batch collection**: `Papers.arxiv_2405_15545.AsyncSchedule`,
  `Papers.arxiv_2405_15545.workerCompletionTime`, `Papers.arxiv_2405_15545.HasCompletedTasks`,
  `Papers.arxiv_2405_15545.batchFinishTime`, `Papers.arxiv_2405_15545.constSchedule`,
  `Papers.arxiv_2405_15545.sum_floor_div_ge_of_equilTermReal`,
  `Papers.arxiv_2405_15545.batchFinishTime_le_mul_equilTime`,
  `Papers.arxiv_2405_15545.computeBatch_finishTime_le`,
  `Papers.arxiv_2405_15545.computeBatchOut`, `Papers.arxiv_2405_15545.computeBatchDiffOut`,
  `Papers.arxiv_2405_15545.computeBatchDiff_finishTime_le`.
* **Estimators & coupon-collector bounds**: `Papers.arxiv_2405_15545.computeGradOut`,
  `Papers.arxiv_2405_15545.computeBatchAnyOut`,
  `Papers.arxiv_2405_15545.computeBatchDiffAnyOut`,
  `Papers.arxiv_2405_15545.uniform_hit_prob_ge`, `Papers.arxiv_2405_15545.geomPhasePMF`,
  `Papers.arxiv_2405_15545.geomCouponMean`,
  `Papers.arxiv_2405_15545.harmonic_sum_le_one_add_log`,
  `Papers.arxiv_2405_15545.coupon_collector_workload_le`,
  `Papers.arxiv_2405_15545.exists_equilTerm_eq_and_tau_le_equilTime`,
  `Papers.arxiv_2405_15545.coupon_sum_two_le`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* `\label{algorithm:ga_asynch_main_diff}`, `\label{thm:batch}`: `computeBatchDiffOut`,
  `computeBatchDiff_finishTime_le`, `computeBatchOut`, `computeBatch_finishTime_le`.
* `\label{algorithm:ga_asynch_main_new}`,
  `\label{algorithm:ga_asynch_main_new_full_diff}`: `computeGradOut`, `computeBatchAnyOut`,
  `computeBatchDiffAnyOut`, `uniform_hit_prob_ge`, `geomPhasePMF`, `coupon_collector_workload_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

/-- Asynchronous parallel worker schedule: `d i q` is the duration of task `q` on worker `i`. -/
abbrev AsyncSchedule (n : ℕ) : Type := Fin n → ℕ → ℝ≥0∞

/-- Cumulative elapsed time for worker `i : Fin n` to complete its first `k` sequential tasks. -/
noncomputable def workerCompletionTime {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (i : Fin n) (k : ℕ) : ℝ≥0∞ :=
  ∑ q ∈ Finset.range k, d i q
theorem workerCompletionTime_def {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (i : Fin n) (k : ℕ) :
    workerCompletionTime d i k = ∑ q ∈ Finset.range k, d i q := by rfl
@[simp, grind =] theorem workerCompletionTime_zero {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (i : Fin n) :
    workerCompletionTime d i 0 = 0 := by simp [workerCompletionTime_def]
@[simp, grind =] theorem workerCompletionTime_succ {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (i : Fin n)
    (k : ℕ) : workerCompletionTime d i (k + 1) = workerCompletionTime d i k + d i k := by
  rw [workerCompletionTime_def, Finset.sum_range_succ, workerCompletionTime_def]

private lemma workerCompletionTime_mono {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (i : Fin n) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : workerCompletionTime d i k₁ ≤ workerCompletionTime d i k₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hk)
private lemma workerCompletionTime_le_mul {n : ℕ} {d : Fin n → ℕ → ℝ≥0∞} {i : Fin n} {B : ℝ≥0∞}
    (hd : ∀ q : ℕ, d i q ≤ B) (k : ℕ) : workerCompletionTime d i k ≤ (k : ℝ≥0∞) * B :=
  (Finset.sum_le_sum fun q _ ↦ hd q).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- Collective completion predicate: `n` workers finish `S` tasks in total by time `t`. -/
def HasCompletedTasks {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (S : ℕ) (t : ℝ≥0∞) : Prop :=
  ∃ k : Fin n → ℕ, (∑ i : Fin n, k i = S) ∧ ∀ i : Fin n, workerCompletionTime d i (k i) ≤ t
theorem hasCompletedTasks_def {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (S : ℕ) (t : ℝ≥0∞) :
    HasCompletedTasks d S t = (∃ k : Fin n → ℕ,
      (∑ i : Fin n, k i = S) ∧ ∀ i : Fin n, workerCompletionTime d i (k i) ≤ t) := by rfl
@[simp, grind =] theorem hasCompletedTasks_iff {n : ℕ} {d : Fin n → ℕ → ℝ≥0∞} {S : ℕ} {t : ℝ≥0∞} :
    HasCompletedTasks d S t ↔ ∃ k : Fin n → ℕ,
      (∑ i : Fin n, k i = S) ∧ ∀ i : Fin n, workerCompletionTime d i (k i) ≤ t := by exact Iff.rfl

private lemma exists_le_and_sum_eq {α : Type*} (s : Finset α) (k' : α → ℕ) :
    ∀ {S : ℕ}, S ≤ ∑ i ∈ s, k' i → ∃ k : α → ℕ, (∀ i ∈ s, k i ≤ k' i) ∧ ∑ i ∈ s, k i = S := by
  classical
  induction s using Finset.induction_on with
  | empty => intro S hS; exact ⟨fun _ ↦ 0, by simp, by simp at hS ⊢; omega⟩
  | @insert a s ha ih =>
    intro S hS; rw [Finset.sum_insert ha] at hS
    obtain ⟨k, hle, hsum⟩ := ih (S := S - min S (k' a)) (by omega)
    refine ⟨Function.update k a (min S (k' a)), fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simp
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem his ha)] using hle i his
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _, hsum]; omega

private lemma hasCompletedTasks_of_le_sum {n : ℕ} {d : Fin n → ℕ → ℝ≥0∞} {S : ℕ} {t : ℝ≥0∞}
    {k' : Fin n → ℕ} (hS : S ≤ ∑ i : Fin n, k' i)
    (ht : ∀ i : Fin n, workerCompletionTime d i (k' i) ≤ t) : HasCompletedTasks d S t :=
  let ⟨k, hle, hsum⟩ := exists_le_and_sum_eq Finset.univ k' hS
  ⟨k, hsum, fun i ↦ (workerCompletionTime_mono d i (hle i (Finset.mem_univ i))).trans (ht i)⟩

/-- Earliest time at which `n` asynchronous workers collectively complete `S` tasks. -/
noncomputable def batchFinishTime {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (S : ℕ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | HasCompletedTasks d S t}
theorem batchFinishTime_def {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) (S : ℕ) :
    batchFinishTime d S = sInf {t : ℝ≥0∞ | HasCompletedTasks d S t} := by rfl
@[simp, grind =] theorem batchFinishTime_zero {n : ℕ} (d : Fin n → ℕ → ℝ≥0∞) :
    batchFinishTime d 0 = 0 := by
  rw [batchFinishTime_def]; exact le_antisymm (sInf_le ⟨fun _ ↦ 0, by simp, by simp⟩) zero_le

/-- Constant per-worker schedule where every task on worker `i` takes `c * τ i`. -/
noncomputable def constSchedule {n : ℕ} (τ : Fin n → ℝ≥0∞) (c : ℝ≥0∞) : AsyncSchedule n :=
  fun i _ ↦ c * τ i
@[simp, grind =] theorem constSchedule_apply {n : ℕ} (τ : Fin n → ℝ≥0∞) (c : ℝ≥0∞) (i : Fin n)
    (q : ℕ) : constSchedule τ c i q = c * τ i := by rfl
@[simp, grind =] theorem workerCompletionTime_constSchedule {n : ℕ} (τ : Fin n → ℝ≥0∞) (c : ℝ≥0∞)
    (i : Fin n) (k : ℕ) : workerCompletionTime (constSchedule τ c) i k = (k : ℝ≥0∞) * (c * τ i) :=
  by simp [workerCompletionTime_def, nsmul_eq_mul]

/-- Exact evaluation of `batchFinishTime` on `constSchedule` for `n` homogeneous workers. -/
theorem batchFinishTime_constSchedule_const {n : ℕ} (hn : 0 < n) (τ₀ c : ℝ≥0∞) (q : ℕ) :
    batchFinishTime (constSchedule (fun _ : Fin n ↦ τ₀) c) (q * n) = (q : ℝ≥0∞) * (c * τ₀) := by
  rw [batchFinishTime_def]
  refine le_antisymm (sInf_le ⟨fun _ ↦ q, by simp [Nat.mul_comm], fun _ ↦ by simp⟩)
    (le_sInf fun t ⟨k, hsum, hle⟩ ↦ ?_)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, q ≤ k i₀ := by
    by_contra! hlt
    have hlt' :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun i _ ↦ hlt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_comm n q] at hlt'; omega
  exact (by gcongr : (q : ℝ≥0∞) * (c * τ₀) ≤ (k i₀ : ℝ≥0∞) * (c * τ₀)).trans (by simpa using hle i₀)

private lemma sum_floor_mul_gt {n : ℕ} (S : ℕ) (j : Fin n) {r : Fin n → ℝ}
    (hR : 0 < ∑ i ∈ Finset.Iic j, r i) :
    S < ∑ i ∈ Finset.Iic j, ⌊(∑ i ∈ Finset.Iic j, r i)⁻¹ * ((S : ℝ) + ((j.1 : ℝ) + 1)) * r i⌋₊ := by
  set t : ℝ := (∑ i ∈ Finset.Iic j, r i)⁻¹ * ((S : ℝ) + ((j.1 : ℝ) + 1))
  have hsum : ∑ i ∈ Finset.Iic j, t * r i = (S : ℝ) + ((j.1 : ℝ) + 1) := by
    rw [← Finset.mul_sum]; dsimp [t]; field_simp [hR.ne']
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨j, Finset.mem_Iic.2 le_rfl⟩
    fun i (_ : i ∈ Finset.Iic j) ↦ Nat.lt_floor_add_one (t * r i)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at hlt
  exact (Nat.cast_lt (α := ℝ)).1 (by rw [Nat.cast_sum]; linarith)

/-- Floor-sum lower bound at `t = equilTermReal (S : ℝ) τ j` without requiring sorted `τ`. -/
theorem sum_floor_div_ge_of_equilTermReal {n : ℕ} (S : ℕ) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (j : Fin n) :
    S < ∑ i ∈ Finset.Iic j, ⌊equilTermReal (S : ℝ) τ j / τ i⌋₊ ∧
      ∑ i ∈ Finset.Iic j, ⌊equilTermReal (S : ℝ) τ j / τ i⌋₊ ≤
        ∑ i : Fin n, ⌊equilTermReal (S : ℝ) τ j / τ i⌋₊ :=
  ⟨by simpa [equilTermReal_apply, div_eq_mul_inv] using sum_floor_mul_gt S j (sum_Iic_inv_pos hτ j),
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)⟩

/-- General asynchronous batch-completion bound in `ℝ≥0∞` (including `0` and `⊤`). -/
theorem batchFinishTime_le_mul_equilTime {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞}
    (S : ℕ) {c : ℝ≥0∞} {τ : Fin n → ℝ≥0∞} (hd : ∀ (i : Fin n) (q : ℕ), d i q ≤ c * τ i) :
    batchFinishTime d S ≤ c * equilTime hn (S : ℝ≥0∞) τ := by
  rcases eq_or_lt_of_le (Nat.zero_le S) with rfl | _
  · simp
  · by_cases hzero : ∃ i₀ : Fin n, c * τ i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have h0 : HasCompletedTasks d S 0 := ⟨fun i ↦ if i = i₀ then S else 0, by simp, fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simpa [hi₀] using workerCompletionTime_le_mul (hd i) S
        · simp [hi]⟩
      rw [batchFinishTime_def]; exact (sInf_le h0).trans zero_le
    · push Not at hzero
      have hc0 : c ≠ 0 := fun h ↦ hzero ⟨0, hn⟩ (by simp [h])
      have hτ0 : ∀ i : Fin n, τ i ≠ 0 := fun i h ↦ hzero i (by simp [h])
      rcases eq_or_ne (equilTime hn (S : ℝ≥0∞) τ) ⊤ with heq_top | heq_ne_top
      · rw [heq_top, ENNReal.mul_top hc0]; exact le_top
      · obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn (S : ℝ≥0∞) τ
        have hterm_top : equilTerm (S : ℝ≥0∞) τ j ≠ ⊤ := hj.trans_ne heq_ne_top
        have hR0 : ∑ i ∈ Finset.Iic j, (τ i)⁻¹ ≠ 0 := fun h ↦ hterm_top (by
          rw [equilTerm_apply, h, ENNReal.inv_zero, ENNReal.top_mul (by positivity)])
        have hR_top : ∑ i ∈ Finset.Iic j, (τ i)⁻¹ ≠ ⊤ :=
          (ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (hτ0 i))).ne
        let r : Fin n → ℝ := fun i ↦ ((τ i)⁻¹).toReal
        set t_r : ℝ := (equilTerm (S : ℝ≥0∞) τ j).toReal
        have hR_eq : (∑ i ∈ Finset.Iic j, (τ i)⁻¹).toReal = ∑ i ∈ Finset.Iic j, r i :=
          ENNReal.toReal_sum fun i _ ↦ ENNReal.inv_ne_top.2 (hτ0 i)
        have ht_eq : t_r = (∑ i ∈ Finset.Iic j, r i)⁻¹ * ((S : ℝ) + ((j.1 : ℝ) + 1)) := by
          dsimp [t_r]; rw [equilTerm_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hR_eq,
            ENNReal.toReal_add (ENNReal.natCast_ne_top S)
              (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j.1, ENNReal.one_ne_top⟩),
            ENNReal.toReal_add (ENNReal.natCast_ne_top j.1) ENNReal.one_ne_top,
            ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one]
        let k' : Fin n → ℕ := fun i ↦ if i ≤ j then ⌊t_r * r i⌋₊ else 0
        have hk'_sum : S ≤ ∑ i : Fin n, k' i := by
          have heq : ∑ i : Fin n, k' i = ∑ i ∈ Finset.Iic j, ⌊t_r * r i⌋₊ := by
            simp [k', ← Finset.mem_Iic, Finset.sum_ite_mem]
          exact (heq ▸ ht_eq ▸ sum_floor_mul_gt S j (hR_eq ▸ ENNReal.toReal_pos hR0 hR_top)).le
        rw [batchFinishTime_def]; refine sInf_le (hasCompletedTasks_of_le_sum hk'_sum fun i ↦ ?_)
        rcases eq_or_ne (k' i) 0 with hk0 | hk_ne
        · simp [hk0]
        · have hτi_top : τ i ≠ ⊤ := fun htop ↦ hk_ne (by simp [k', r, htop])
          have hij : i ≤ j := by by_contra h; exact hk_ne (by simp [k', h])
          have hle_fl : (k' i : ℝ) ≤ t_r * r i := by
            simp only [k', hij, ↓reduceIte]
            exact Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          have hfl : (k' i : ℝ) * (τ i).toReal ≤ t_r :=
            (mul_le_mul_of_nonneg_right hle_fl ENNReal.toReal_nonneg).trans_eq (by dsimp [r]; rw [
              ENNReal.toReal_inv, mul_assoc,
              inv_mul_cancel₀ (ENNReal.toReal_pos (hτ0 i) hτi_top).ne', mul_one])
          have henn_le : (k' i : ℝ≥0∞) * τ i ≤ equilTime hn (S : ℝ≥0∞) τ := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hτi_top,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hj, ← ENNReal.ofReal_toReal hterm_top]
            exact ENNReal.ofReal_le_ofReal hfl
          exact (workerCompletionTime_le_mul (hd i) (k' i)).trans
            ((by ring : (k' i : ℝ≥0∞) * (c * τ i) = c * ((k' i : ℝ≥0∞) * τ i)).le.trans (by gcongr))

private lemma finishTimeReal_le_mul {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {c K : ℝ} (hc : 0 ≤ c) (hcK : c ≤ K) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hd : ∀ i q, d i q ≤ ENNReal.ofReal (c * τ i)) :
    batchFinishTime d S ≤ ENNReal.ofReal (K * equilTimeReal hn (S : ℝ) τ) ∧
      (batchFinishTime d S).toReal ≤ K * equilTimeReal hn (S : ℝ) τ := by
  have hnn := equilTimeReal_nonneg hn (Nat.cast_nonneg S) hτ
  have hle : batchFinishTime d S ≤ ENNReal.ofReal (K * equilTimeReal hn (S : ℝ) τ) := by
    refine (batchFinishTime_le_mul_equilTime hn S fun i q ↦
      (hd i q).trans_eq (ENNReal.ofReal_mul hc)).trans ?_
    rw [← ENNReal.ofReal_natCast S, equilTime_ofReal hn (Nat.cast_nonneg S) hτ,
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcK hnn)
  exact ⟨hle, ((ENNReal.toReal_le_toReal (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).2 hle).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (hc.trans hcK) hnn))⟩

/-- Sharp completion-time bound for `ComputeBatch` in `ℝ≥0∞`. -/
theorem computeBatch_finishTime_le_sharp {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i q, d i q ≤ τ i) :
    batchFinishTime d S ≤ equilTime hn (S : ℝ≥0∞) τ := by
  simpa using batchFinishTime_le_mul_equilTime hn S (c := 1) (by simpa using hd)

/-- Completion-time guarantee for `ComputeBatch` in `ℝ≥0∞`: `≤ 2 * equilTime hn (S : ℝ≥0∞) τ`. -/
theorem computeBatch_finishTime_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i q, d i q ≤ τ i) :
    batchFinishTime d S ≤ 2 * equilTime hn (S : ℝ≥0∞) τ :=
  (computeBatch_finishTime_le_sharp hn S hd).trans ((one_mul _).symm.le.trans (by gcongr; norm_num))

/-- Real-valued completion-time guarantee for `ComputeBatch` under finite positive bounds `τ`. -/
theorem computeBatch_finishTimeReal_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hd : ∀ i q, d i q ≤ ENNReal.ofReal (τ i)) :
    batchFinishTime d S ≤ ENNReal.ofReal (2 * equilTimeReal hn (S : ℝ) τ) ∧
      (batchFinishTime d S).toReal ≤ 2 * equilTimeReal hn (S : ℝ) τ :=
  finishTimeReal_le_mul hn S zero_le_one (by norm_num) hτ (by simpa using hd)

/-- Completion-time guarantee for `ComputeBatchDifference` in `ℝ≥0∞`: `≤ 4 * equilTime`. -/
theorem computeBatchDiff_finishTime_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i q, d i q ≤ 2 * τ i) :
    batchFinishTime d S ≤ 4 * equilTime hn (S : ℝ≥0∞) τ :=
  (batchFinishTime_le_mul_equilTime hn S hd).trans (by gcongr; norm_num)

/-- Real-valued completion-time guarantee for `ComputeBatchDifference` under finite positive `τ`. -/
theorem computeBatchDiff_finishTimeReal_le {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ → ℝ≥0∞} (S : ℕ)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hd : ∀ i q, d i q ≤ ENNReal.ofReal (2 * τ i)) :
    batchFinishTime d S ≤ ENNReal.ofReal (4 * equilTimeReal hn (S : ℝ) τ) ∧
      (batchFinishTime d S).toReal ≤ 4 * equilTimeReal hn (S : ℝ) τ :=
  finishTimeReal_le_mul hn S (by norm_num) (by norm_num) hτ hd

section HilbertEstimators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Output estimator of `ComputeBatch`: average of `S` stochastic gradients. -/
noncomputable def computeBatchOut {m : ℕ} (f : Fin m → E → ℝ) (S : ℕ) (x : E)
    (σ : Fin S → Fin m) : E := (S : ℝ)⁻¹ • ∑ r : Fin S, gradient (f (σ r)) x
@[simp, grind =] theorem computeBatchOut_apply {m : ℕ} (f : Fin m → E → ℝ) (S : ℕ) (x : E)
    (σ : Fin S → Fin m) :
    computeBatchOut f S x σ = (S : ℝ)⁻¹ • ∑ r : Fin S, gradient (f (σ r)) x := by rfl

/-- Unbiasedness of `computeBatchOut` under uniform sampling with replacement. -/
theorem computeBatchOut_unbiased {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {f : Fin m → E → ℝ} {x : E}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (f i) x) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ • ∑ σ : Fin S → Fin m, computeBatchOut f S x σ) =
      gradient (TauCeti.finiteSumObj f) x := by
  simpa [computeBatchOut_apply, gradient_finiteSumObj hd] using
    uniformWithReplacement_unbiased hm hS fun i ↦ gradient (f i) x

/-- Exact second-moment identity for `computeBatchOut` under uniform sampling with replacement. -/
theorem computeBatchOut_sq_norm_eq {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {f : Fin m → E → ℝ} {x : E}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (f i) x) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ * ∑ σ : Fin S → Fin m, ‖computeBatchOut f S x σ‖ ^ 2) =
      (1 - (S : ℝ)⁻¹) * ‖gradient (TauCeti.finiteSumObj f) x‖ ^ 2 +
        (S : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x‖ ^ 2) := by
  simpa [computeBatchOut_apply, gradient_finiteSumObj hd] using
    uniformWithReplacement_sq_norm_eq hm hS fun i ↦ gradient (f i) x

/-- Output estimator of `ComputeBatchDifference`: average of `S` stochastic gradient differences. -/
noncomputable def computeBatchDiffOut {m : ℕ} (f : Fin m → E → ℝ) (S : ℕ) (x y : E)
    (σ : Fin S → Fin m) : E :=
  (S : ℝ)⁻¹ • ∑ r : Fin S, (gradient (f (σ r)) x - gradient (f (σ r)) y)
@[simp, grind =] theorem computeBatchDiffOut_apply {m : ℕ} (f : Fin m → E → ℝ) (S : ℕ) (x y : E)
    (σ : Fin S → Fin m) : computeBatchDiffOut f S x y σ =
      (S : ℝ)⁻¹ • ∑ r : Fin S, (gradient (f (σ r)) x - gradient (f (σ r)) y) := by rfl

/-- Unbiasedness of `computeBatchDiffOut` under uniform sampling with replacement. -/
theorem computeBatchDiffOut_unbiased {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {f : Fin m → E → ℝ}
    {x y : E} (hdx : ∀ i : Fin m, DifferentiableAt ℝ (f i) x)
    (hdy : ∀ i : Fin m, DifferentiableAt ℝ (f i) y) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ • ∑ σ : Fin S → Fin m, computeBatchDiffOut f S x y σ) =
      gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y := by
  simpa [computeBatchDiffOut_apply, gradient_finiteSumObj_sub hdx hdy] using
    uniformWithReplacement_unbiased hm hS fun i ↦ gradient (f i) x - gradient (f i) y

/-- Exact variance identity for `computeBatchDiffOut` under uniform sampling with replacement. -/
theorem computeBatchDiffOut_variance_eq {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {f : Fin m → E → ℝ}
    {x y : E} (hdx : ∀ i : Fin m, DifferentiableAt ℝ (f i) x)
    (hdy : ∀ i : Fin m, DifferentiableAt ℝ (f i) y) :
    let Δ := gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ * ∑ σ : Fin S → Fin m,
        ‖computeBatchDiffOut f S x y σ - Δ‖ ^ 2) =
      (S : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y - Δ‖ ^ 2) := by
  simpa [computeBatchDiffOut_apply, gradient_finiteSumObj_sub hdx hdy] using
    uniformWithReplacement_variance_eq hm hS fun i ↦ gradient (f i) x - gradient (f i) y

/-- Variance upper bound for `computeBatchDiffOut` under `IsHessianVarianceBounded f L_pm`. -/
theorem computeBatchDiffOut_variance_le {m S : ℕ} (hm : 0 < m) (hS : 0 < S) {f : Fin m → E → ℝ}
    {L_pm : ℝ} (hvar : IsHessianVarianceBounded f L_pm) (x y : E) :
    ((Fintype.card (Fin S → Fin m) : ℝ)⁻¹ * ∑ σ : Fin S → Fin m, ‖computeBatchDiffOut f S x y σ -
        (gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y)‖ ^ 2) ≤
      L_pm ^ 2 / (S : ℝ) * ‖x - y‖ ^ 2 := by
  rw [isHessianVarianceBounded_iff] at hvar
  rw [computeBatchDiffOut_variance_eq hm hS (fun i ↦ hvar.2.1 i x) (fun i ↦ hvar.2.1 i y)]
  exact (mul_le_mul_of_nonneg_left (hvar.2.2 x y)
    (inv_nonneg.2 (Nat.cast_nonneg S))).trans_eq (by ring)

/-- Output of `ComputeGradient`: full average gradient `(m : ℝ)⁻¹ • ∑ i, gradient (f i) x`. -/
noncomputable def computeGradOut {m : ℕ} (f : Fin m → E → ℝ) (x : E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f i) x
@[simp, grind =] theorem computeGradOut_apply {m : ℕ} (f : Fin m → E → ℝ) (x : E) :
    computeGradOut f x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f i) x := by rfl

/-- `computeGradOut f x` equals `gradient (TauCeti.finiteSumObj f) x`. -/
theorem computeGradOut_eq_gradient {m : ℕ} {f : Fin m → E → ℝ} {x : E}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (f i) x) :
    computeGradOut f x = gradient (TauCeti.finiteSumObj f) x := (gradient_finiteSumObj hd).symm

/-- Output of `ComputeBatchAnySampling` for any target batch tuple `σ : Fin S → Fin m`. -/
noncomputable def computeBatchAnyOut {m S : ℕ} (f : Fin m → E → ℝ) (σ : Fin S → Fin m) (x : E) :
    E := (S : ℝ)⁻¹ • ∑ r : Fin S, gradient (f (σ r)) x
@[simp, grind =] theorem computeBatchAnyOut_apply {m S : ℕ} (f : Fin m → E → ℝ)
    (σ : Fin S → Fin m) (x : E) :
    computeBatchAnyOut f σ x = (S : ℝ)⁻¹ • ∑ r : Fin S, gradient (f (σ r)) x := by rfl

/-- Output of `ComputeBatchDifferenceAnySampling` for any target batch tuple `σ : Fin S → Fin m`. -/
noncomputable def computeBatchDiffAnyOut {m S : ℕ} (f : Fin m → E → ℝ) (σ : Fin S → Fin m)
    (x y : E) : E := (S : ℝ)⁻¹ • ∑ r : Fin S, (gradient (f (σ r)) x - gradient (f (σ r)) y)
@[simp, grind =] theorem computeBatchDiffAnyOut_apply {m S : ℕ} (f : Fin m → E → ℝ)
    (σ : Fin S → Fin m) (x y : E) : computeBatchDiffAnyOut f σ x y =
      (S : ℝ)⁻¹ • ∑ r : Fin S, (gradient (f (σ r)) x - gradient (f (σ r)) y) := by rfl

end HilbertEstimators

/-- Hit-probability lower bound when sampling uniformly from remaining tasks `R`. -/
theorem uniform_hit_prob_ge {S k p : ℕ} {R U : Finset (Fin S)} (hUR : U ⊆ R) (hp : U.card = p)
    (hp1 : 1 ≤ p) (hsdiff : (R \ U).card ≤ min k S) :
    (p : ℝ) / (((min k S : ℕ) : ℝ) + (p : ℝ)) ≤ (U.card : ℝ) / (R.card : ℝ) := by
  have hcard : (R \ U).card + U.card = R.card := Finset.card_sdiff_add_card_eq_card hUR
  rw [hp]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg p)
    (by exact_mod_cast (show 0 < R.card by omega))
    (by exact_mod_cast (show R.card ≤ min k S + p by omega))

private lemma hasSum_geomPhaseWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    HasSum (fun r : ℕ ↦ (1 - q) ^ r * q) 1 := by
  simpa [sub_sub_cancel, inv_mul_cancel₀ hq0.ne'] using
    (hasSum_geometric_of_lt_one (sub_nonneg.2 hq1) (sub_lt_self 1 hq0)).mul_right q

/-- Normalization of the geometric phase probability weights `∑' r : ℕ, (1 - q) ^ r * q = 1`. -/
theorem tsum_geomPhaseWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' r : ℕ, (1 - q) ^ r * q) = 1 := (hasSum_geomPhaseWeight hq0 hq1).tsum_eq

/-- Geometric phase distribution on `ℕ` (`r` failures before the first hit of `U`). -/
noncomputable def geomPhasePMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) : PMF ℕ :=
  ⟨fun r : ℕ ↦ ENNReal.ofReal ((1 - q) ^ r * q), CompleteLattice.summable.hasSum_iff.2 (by
    have hs := hasSum_geomPhaseWeight hq0 hq1
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun r ↦ mul_nonneg (pow_nonneg (sub_nonneg.2 hq1) r) hq0.le) hs.summable,
      hs.tsum_eq, ENNReal.ofReal_one])⟩
@[simp, grind =] theorem geomPhasePMF_apply (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (r : ℕ) :
    geomPhasePMF q hq0 hq1 r = ENNReal.ofReal ((1 - q) ^ r * q) := by rfl

/-- Exact expected number of fast-worker samples `∑' r : ℕ, (r + 1) * ((1 - q) ^ r * q) = 1 / q`. -/
theorem tsum_add_one_mul_geomPhaseWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' r : ℕ, ((r : ℝ) + 1) * ((1 - q) ^ r * q)) = 1 / q := by
  have hnorm : ‖1 - q‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.2 hq1)]; linarith
  have h1 : HasSum (fun r : ℕ ↦ (r : ℝ) * ((1 - q) ^ r * q)) ((1 - q) / q) := by
    refine ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right q).congr_fun
      (fun r ↦ by ring) |>.trans_eq ?_
    rw [sub_sub_cancel]; field_simp [hq0.ne']
  rw [((h1.add (hasSum_geomPhaseWeight hq0 hq1)).congr_fun fun r ↦ by ring).tsum_eq]
  field_simp [hq0.ne']; ring

/-- Geometric expected sample count in phase `p` at hit rate `(p.1 + 1) / (min k S + p.1 + 1)`. -/
noncomputable def geomCouponMean (k S : ℕ) (p : Fin S) : ℝ :=
  let q : ℝ := ((p.1 : ℝ) + 1) / (((min k S : ℕ) : ℝ) + ((p.1 : ℝ) + 1))
  ∑' r : ℕ, ((r : ℝ) + 1) *
    (geomPhasePMF q (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (min k S)])) r).toReal

/-- Exact evaluation `geomCouponMean k S p = 1 + min k S / (p.1 + 1)`. -/
theorem geomCouponMean_eq (k S : ℕ) (p : Fin S) :
    geomCouponMean k S p = 1 + ((min k S : ℕ) : ℝ) / ((p.1 : ℝ) + 1) := by
  unfold geomCouponMean; dsimp only
  set q : ℝ := ((p.1 : ℝ) + 1) / (((min k S : ℕ) : ℝ) + ((p.1 : ℝ) + 1))
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (min k S)])
  rw [tsum_congr fun r ↦ by rw [geomPhasePMF_apply,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.2 hq1) r) hq0.le)],
    tsum_add_one_mul_geomPhaseWeight hq0 hq1]; dsimp [q]
  field_simp [(by positivity : (0 : ℝ) < (p.1 : ℝ) + 1).ne',
    (by positivity : (0 : ℝ) < ((min k S : ℕ) : ℝ) + ((p.1 : ℝ) + 1)).ne']; ring

/-- Harmonic-sum logarithmic upper bound: for `1 ≤ r`, `∑ p ∈ Icc 1 r, 1 / p ≤ 1 + log r`. -/
theorem harmonic_sum_le_one_add_log {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ Finset.Icc 1 r, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [mem_Icc, mem_insert]; omega, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
    rw [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne', show 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) =
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_one]; field_simp; ring] at hlog
    linarith

/-- Coupon-collector total phase-workload bound: `≤ 3 * S + r * log r` for `r = min S n`. -/
theorem coupon_collector_workload_le {n k S : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ∑ p ∈ Finset.Icc 1 S, (2 + ((min k S : ℕ) : ℝ) / (p : ℝ)) ≤
      3 * (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le S) with rfl | hS_pos
  · simp
  · set r : ℕ := min S n
    have hmin_le : ((min k S : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast le_min (Nat.min_le_right k S) ((Nat.min_le_left k S).trans hk)
    have hsplit_set : Finset.Icc 1 S = Finset.Icc 1 r ∪ Finset.Icc (r + 1) S := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) S) :=
      Finset.disjoint_left.2 fun x h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hhead : ∑ p ∈ Finset.Icc 1 r, (r : ℝ) / (p : ℝ) ≤ (r : ℝ) + (r : ℝ) * Real.log r := by
      have hfac : ∑ p ∈ Finset.Icc 1 r, (r : ℝ) / (p : ℝ) =
          (r : ℝ) * ∑ p ∈ Finset.Icc 1 r, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      exact hfac ▸ (mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log (le_min hS_pos hn))
        (Nat.cast_nonneg r)).trans_eq (by ring)
    have htail : ∑ p ∈ Finset.Icc (r + 1) S, (r : ℝ) / (p : ℝ) ≤ (S : ℝ) - (r : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun p hp ↦ by
        have hp_ge := (Finset.mem_Icc.1 hp).1
        rw [div_le_one (by exact_mod_cast (show 0 < p by omega))]
        exact_mod_cast (show r ≤ p by omega)).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
          show S + 1 - (r + 1) = S - r by omega, Nat.cast_sub (Nat.min_le_left S n)])
    calc ∑ p ∈ Finset.Icc 1 S, (2 + ((min k S : ℕ) : ℝ) / (p : ℝ))
        ≤ 2 * (S : ℝ) + ∑ p ∈ Finset.Icc 1 S, (r : ℝ) / (p : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, mul_comm (S : ℝ) 2]; gcongr
      _ = 2 * (S : ℝ) + (∑ p ∈ Finset.Icc 1 r, (r : ℝ) / (p : ℝ) +
            ∑ p ∈ Finset.Icc (r + 1) S, (r : ℝ) / (p : ℝ)) := by
          rw [hsplit_set, Finset.sum_union hdisj]
      _ ≤ 3 * (S : ℝ) + (r : ℝ) * Real.log (r : ℝ) := by linarith

private lemma sum_fin_eq_sum_Icc {S : ℕ} (g : ℕ → ℝ) :
    ∑ p : Fin S, g (p.1 + 1) = ∑ q ∈ Finset.Icc 1 S, g q :=
  Finset.sum_bij (fun (p : Fin S) _ ↦ p.1 + 1) (fun p _ ↦ Finset.mem_Icc.2 ⟨by omega, p.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun q hq ↦ ⟨⟨q - 1, by have := Finset.mem_Icc.1 hq; omega⟩, Finset.mem_univ _,
      by dsimp; have := (Finset.mem_Icc.1 hq).1; omega⟩) (fun _ _ ↦ rfl)

/-- Nonnegativity of `r * Real.log r` for all `r : ℕ`. -/
theorem nat_mul_log_nat_nonneg (r : ℕ) : 0 ≤ (r : ℝ) * Real.log (r : ℝ) := by
  rcases r with _ | r'
  · simp
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos r'))

/-- Universal argmin-cutoff sandwich in `ℝ≥0∞` (covering `0` and `⊤`). -/
theorem exists_equilTerm_eq_and_tau_le_equilTime {n : ℕ} (hn : 0 < n) {W : ℝ≥0∞} (hW : W ≠ ⊤)
    (τ : Fin n → ℝ≥0∞) :
    ∃ k : Fin n, equilTerm W τ k = equilTime hn W τ ∧ τ k ≤ equilTime hn W τ := by
  by_cases hzero : ∃ k₀ : Fin n, τ k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hterm0 : equilTerm W τ k₀ = 0 := by
      rw [equilTerm_apply, ENNReal.sum_eq_top.2 ⟨k₀, mem_Iic.2 le_rfl, by simp [hk₀]⟩]; simp
    have heq0 := le_antisymm ((equilTime_le_equilTerm hn W τ k₀).trans_eq hterm0) zero_le
    exact ⟨k₀, hterm0.trans heq0.symm, by simp [hk₀, heq0]⟩
  · push Not at hzero
    rcases eq_or_ne (equilTime hn W τ) ⊤ with htop | _
    · obtain ⟨k, hk⟩ := exists_equilTerm_eq_equilTime hn W τ; exact ⟨k, hk, htop ▸ le_top⟩
    · classical
      let M : Finset (Fin n) := univ.filter fun j ↦ equilTerm W τ j = equilTime hn W τ
      have hM_ne : M.Nonempty := let ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn W τ
        ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
      let k : Fin n := M.min' hM_ne
      have hk_eq := (mem_filter.1 (min'_mem M hM_ne)).2
      refine ⟨k, hk_eq, hk_eq ▸ ?_⟩
      rcases eq_or_ne k.1 0 with hk0 | hkpos
      · have hIic : Finset.Iic k = {k} := by
          ext i; simp only [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
        rw [equilTerm_apply, hIic, sum_singleton, inv_inv, hk0, Nat.cast_zero, zero_add]
        exact le_mul_of_one_le_right' le_add_self
      · let kprev : Fin n := ⟨k.1 - 1, by omega⟩
        have hlt_prev : equilTerm W τ k < equilTerm W τ kprev :=
          lt_of_le_of_ne (hk_eq.trans_le (equilTime_le_equilTerm hn W τ kprev)) fun heq ↦ by
            have hle := Fin.le_def.1
              (min'_le M kprev (mem_filter.2 ⟨mem_univ _, heq.symm.trans hk_eq⟩))
            simp only [kprev] at hle; omega
        have hins : Finset.Iic k = insert k (Finset.Iic kprev) := by
          ext i; simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, kprev]; omega
        set A : ℝ≥0∞ := ∑ i ∈ Finset.Iic kprev, (τ i)⁻¹
        have hsplit : ∑ i ∈ Finset.Iic k, (τ i)⁻¹ = A + (τ k)⁻¹ := by
          rw [hins, sum_insert (by simp [Fin.le_def, kprev]; omega), add_comm]
        rcases eq_or_ne A 0 with hA0 | hA0
        · rw [equilTerm_apply, hsplit, hA0, zero_add, inv_inv]
          exact le_mul_of_one_le_right' (le_add_self.trans le_add_self)
        · have hτk_top : τ k ≠ ⊤ := fun htop ↦ (not_le_of_gt hlt_prev) (by
            rw [equilTerm_apply, equilTerm_apply, hsplit, htop, ENNReal.inv_top, add_zero]
            gcongr; exact Nat.cast_le.2 (Nat.sub_le k.1 1))
          have hA_top : A ≠ ⊤ :=
            (ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (hzero i))).ne
          set B : ℝ≥0∞ := A + (τ k)⁻¹
          have hB0 : B ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hA0) le_self_add)
          have hB_top : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA_top, ENNReal.inv_ne_top.2 (hzero k)⟩
          set V : ℝ≥0∞ := W + ((kprev.1 : ℝ≥0∞) + 1)
          have hV_top : V ≠ ⊤ := ENNReal.add_ne_top.2
            ⟨hW, ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩⟩
          have hk_V : W + ((k.1 : ℝ≥0∞) + 1) = V + 1 := by
            rw [show (k.1 : ℝ≥0∞) = (kprev.1 : ℝ≥0∞) + 1 by
              exact_mod_cast (show k.1 = kprev.1 + 1 by dsimp [kprev]; omega)]; dsimp [V]; ring
          rw [equilTerm_apply, equilTerm_apply, hsplit, hk_V] at hlt_prev
          have hmul := ENNReal.mul_lt_mul_left (mul_ne_zero hA0 hB0)
            (ENNReal.mul_ne_top hA_top hB_top) hlt_prev
          rw [show B⁻¹ * (V + 1) * (A * B) = A * (B * B⁻¹) * (V + 1) by ring,
            ENNReal.mul_inv_cancel hB0 hB_top, show A * 1 * (V + 1) = A * V + A by ring,
            show A⁻¹ * V * (A * B) = B * (A * A⁻¹) * V by ring, ENNReal.mul_inv_cancel hA0 hA_top,
            show B * 1 * V = A * V + (τ k)⁻¹ * V by dsimp [B]; ring] at hmul
          have hA_lt := (ENNReal.add_lt_add_iff_left (ENNReal.mul_ne_top hA_top hV_top)).1 hmul
          have hB_le : B * τ k ≤ V + 1 :=
            (show (A + (τ k)⁻¹) * τ k ≤ ((τ k)⁻¹ * V + (τ k)⁻¹) * τ k by gcongr).trans_eq (by
              rw [show ((τ k)⁻¹ * V + (τ k)⁻¹) * τ k = (τ k * (τ k)⁻¹) * (V + 1) by ring,
                ENNReal.mul_inv_cancel (hzero k) hτk_top, one_mul])
          rw [equilTerm_apply, hsplit, hk_V]
          exact (by rw [← mul_assoc, ENNReal.inv_mul_cancel hB0 hB_top, one_mul] :
            τ k = B⁻¹ * (B * τ k)).le.trans (by gcongr)

/-- Index-shifted phase workload bound over `Fin S`. -/
theorem coupon_sum_two_le {n : ℕ} (S : ℕ) (k : Fin n) :
    ∑ p : Fin S, (2 + ((min (k.1 + 1) S : ℕ) : ℝ) / ((p.1 : ℝ) + 1)) ≤
      3 * (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ) := by
  have heq := sum_fin_eq_sum_Icc (S := S) (fun q ↦ 2 + ((min (k.1 + 1) S : ℕ) : ℝ) / (q : ℝ))
  simpa [Nat.cast_add, Nat.cast_one] using heq.trans_le
    (coupon_collector_workload_le (Nat.zero_lt_of_lt k.2) k.2)

end Papers.arxiv_2405_15545
