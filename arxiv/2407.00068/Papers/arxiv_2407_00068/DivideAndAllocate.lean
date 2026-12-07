module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Siong Yow, Chunbo Li, "D&A: Resource
   Optimisation in Personalised PageRank Computations Using Multi-Core Machines",
   arXiv:2407.00068 (v1), https://arxiv.org/abs/2407.00068. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2407_00068.ProblemAndSampleSize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide and Allocate (D&A) Parallel Query Allocation Model and Core Lower Bounds

This module formalizes the Divide and Allocate (`D&A`) and resource-constrained (`D&A_Real`)
multi-core query allocation models, Algorithm 1–2 feasibility links to Problem 1 (imported from
`Papers.arxiv_2407_00068.ProblemAndSampleSize`), the deterministic core lower bound of Lemma 1,
and scaling-factor monotonicity from `arXiv:2407.00068v1` (*D&A: Resource Optimisation in
Personalised PageRank Computations Using Multi-Core Machines* by Kai Siong Yow and Chunbo Li).

## Main declarations

* `Papers.arxiv_2407_00068.sampleMaxTime`, `Papers.arxiv_2407_00068.daSlotCount`,
  `Papers.arxiv_2407_00068.daSlotCores`, `Papers.arxiv_2407_00068.daTotalCores`,
  `Papers.arxiv_2407_00068.daCoreMaxTime`, `Papers.arxiv_2407_00068.daAlgorithm`,
  `Papers.arxiv_2407_00068.daAlgorithm_terminates_of_slot_times_le_sampleMaxTime`, and
  `Papers.arxiv_2407_00068.exists_isFeasibleCoreAllocation_of_daAlgorithm`: The `D&A` parallel
  preprocessing and slot-allocation quantities from Algorithm 1 and Figure 1, linked directly to
  Problem 1 feasibility.
* `Papers.arxiv_2407_00068.daSlotCores_ge_remaining_mul_ratio`: Equation (3) in the proof of
  Lemma 1, $k \ge (\mathcal{X} - s) \frac{t_{\max}}{\mathcal{T} - t_{\max}}$.
* `Papers.arxiv_2407_00068.lemma_bound_c_of_sample_le_slotCores`,
  `Papers.arxiv_2407_00068.lemma_bound_c_totalCores`,
  `Papers.arxiv_2407_00068.lemma_bound_c_worstCase_schedule`, and
  `Papers.arxiv_2407_00068.lemma_bound_c_worstCase_minCoreCount`: Lemma 1 and Equation (4)
  establishing the core lower bound $\frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$ under the
  standing regime $s \le k$ of Algorithm 1, for total Algorithm 1 cores $\max(s, k)$, and for
  general parallel schedules and minimum feasible core counts when each query takes at least
  $t_{\max}$.
* `Papers.arxiv_2407_00068.daRealSlotCount`, `Papers.arxiv_2407_00068.daRealSlotCores`,
  `Papers.arxiv_2407_00068.daRealAlgorithm`,
  `Papers.arxiv_2407_00068.daRealAlgorithm_eq_none_of_lt_ceil_lowerBound`,
  `Papers.arxiv_2407_00068.daRealAlgorithm_terminates_of_slot_times_le_sampleAvgTime`,
  `Papers.arxiv_2407_00068.exists_isFeasibleCoreAllocation_of_daRealAlgorithm`,
  `Papers.arxiv_2407_00068.exists_isFeasibleCoreAllocation_of_daRealAlgorithm_one`, and
  scaling-factor monotonicity theorems for Algorithm 2 (`D&A_Real`).

## Source correspondence

* `alg:minimum_cores` and `fig:D&A` (Section III.A, Algorithm 1 and Figure 1, lines 139–177 of
  `arXiv:2407.00068v1`): `sampleMaxTime`, `daSlotCount`, `daSlotCores`, `daTotalCores`,
  `daCoreMaxTime`, `daAlgorithm`, `daSlotCount_duration_le`, `daSlotCount_pos`,
  `daSlotCores_pos`, `daSlotCores_cover_remaining`,
  `daAlgorithm_terminates_of_slot_times_le_sampleMaxTime`,
  `exists_isFeasibleCoreAllocation_of_daAlgorithm`.
* `lem:bound_c`, `eqn:lower_bound_c`, and `eqn:lower_cound_c_final` (Section III.A, Lemma 1 and
  Equations (3)–(4), lines 180–197 of `arXiv:2407.00068v1`):
  `daSlotCores_ge_remaining_mul_ratio`, `core_lower_bound_rearrangement_iff`,
  `lemma_bound_c_of_sample_le_slotCores`, `lemma_bound_c_totalCores`,
  `lemma_bound_c_worstCase_schedule`, `lemma_bound_c_worstCase_minCoreCount`,
  `lemma_bound_c_worstCase_nonvacuous_witness`,
  `lemma_bound_c_slotCores_lt_counterexample`, `lemma_bound_c_general_schedule_lt_counterexample`.
* `alg:minimum_cores_practical` (Section III.A, Algorithm 2, lines 208–233, and Section IV.B,
  lines 339–354 of `arXiv:2407.00068v1`): `samplePreprocessTime`, `sampleAvgTime`,
  `sampleAvgTime_one`, `sampleAvgTime_le_mul_sampleMaxTime`, `daRealLowerBound`,
  `daRealSlotCount`, `daRealSlotCores`, `daRealAlgorithm`, `daRealSlotCount_duration_le`,
  `daRealSlotCount_pos`, `daRealSlotCores_pos`, `daRealAlgorithm_eq_none_of_lt_ceil_lowerBound`,
  `daRealAlgorithm_terminates_of_slot_times_le_sampleAvgTime`,
  `exists_isFeasibleCoreAllocation_of_daRealAlgorithm`,
  `exists_isFeasibleCoreAllocation_of_daRealAlgorithm_one`,
  `daRealSlotCount_mono_scaling`, `daRealSlotCores_anti_scaling`.

## Formalization notes

In `arXiv:2407.00068v1`, the proof of Lemma 1 (`lem:bound_c`, lines 188–196) derives Equation (3),
$k \ge (\mathcal{X} - s) \frac{t_{\max}}{\mathcal{T} - t_{\max}}$, for the per-slot core count
$k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ of Algorithm 1 (`alg:minimum_cores`), and then
substitutes $s \leftarrow k$ (line 191) to obtain Equation (4),
$k \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. This step relies on the standing
assumption $s \le k$ stated in Section III.A (line 174: if $s > k$, the preprocessing stage
itself uses $s$ cores in parallel, so total core usage is $\max(s, k) = s$). Without $s \le k$,
the slot width $k$ alone can be strictly smaller than $\frac{\mathcal{X} \cdot t_{\max}}
{\mathcal{T}}$ (`lemma_bound_c_slotCores_lt_counterexample`); similarly, for an unconstrained
schedule outside Algorithm 1 where non-sample queries take strictly less than $t_{\max}$, the
minimum feasible core count `IsMinFeasibleCoreCount` can be strictly smaller than
$\frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$ even when all Algorithm 1 standing assumptions
hold (`lemma_bound_c_general_schedule_lt_counterexample`). See `README.md`.
-/

public section

namespace Papers.arxiv_2407_00068

open scoped BigOperators

/-! ## Section III.A: Divide and Allocate (`D&A`) Framework (Algorithm 1 and Figure 1) -/

/-- Maximum processing time $t_{\max} = \max \{t_i \mid i = 1, \dots, s\}$ across $s > 0$ sample
queries in Line 3 of Algorithm 1 (`alg:minimum_cores`). -/
def sampleMaxTime {s : ℕ} (hs : 0 < s) (t : Fin s → ℝ) : ℝ :=
  let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  Finset.univ.sup' Finset.univ_nonempty t

theorem sampleMaxTime_def {s : ℕ} (hs : 0 < s) (t : Fin s → ℝ) :
    sampleMaxTime hs t =
      let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
      Finset.univ.sup' Finset.univ_nonempty t := by
  rfl

/-- Every sample query processing time $t_i$ is bounded above by `sampleMaxTime hs t`. -/
theorem le_sampleMaxTime {s : ℕ} (hs : 0 < s) (t : Fin s → ℝ) (i : Fin s) :
    t i ≤ sampleMaxTime hs t := by
  let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  exact Finset.le_sup' t (Finset.mem_univ i)

/-- There exists a sample query index achieving `sampleMaxTime hs t`. -/
theorem exists_eq_sampleMaxTime {s : ℕ} (hs : 0 < s) (t : Fin s → ℝ) :
    ∃ i : Fin s, t i = sampleMaxTime hs t := by
  let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t
  exact ⟨i, hi.symm⟩

/-- Number of time slots $\ell = \lfloor \frac{\mathcal{T} - t_{\max}}{t_{\max}} \rfloor$
allocated to the remaining duration $\mathcal{T} - t_{\max}$ in Line 4 of Algorithm 1
(`alg:minimum_cores`). -/
noncomputable def daSlotCount (T tMax : ℝ) : ℕ := ⌊(T - tMax) / tMax⌋₊

theorem daSlotCount_def (T tMax : ℝ) : daSlotCount T tMax = ⌊(T - tMax) / tMax⌋₊ := by
  rfl

/-- Number of queries (and cores) $k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ assigned to
each of the $\ell$ slots in Line 5 of Algorithm 1 (`alg:minimum_cores`). -/
noncomputable def daSlotCores (X s ell : ℕ) : ℕ := ⌈((X : ℝ) - (s : ℝ)) / (ell : ℝ)⌉₊

theorem daSlotCores_def (X s ell : ℕ) :
    daSlotCores X s ell = ⌈((X : ℝ) - (s : ℝ)) / (ell : ℝ)⌉₊ := by
  rfl

/-- Total number of cores $\max(s, k)$ required across the two parallel stages of Algorithm 1
(`alg:minimum_cores`): Step 2 preprocesses $s$ sample queries in parallel using $s$ cores, and
Step 5 processes up to $k$ queries in parallel per slot (Section III.A, line 174). -/
noncomputable def daTotalCores (X s ell : ℕ) : ℕ := max s (daSlotCores X s ell)

theorem daTotalCores_def (X s ell : ℕ) :
    daTotalCores X s ell = max s (daSlotCores X s ell) := by
  rfl

/-- When the standing assumption $s \le k$ of Section III.A (line 174) holds, the total number of
cores used by Algorithm 1 equals the per-slot core count $k$. -/
@[simp]
theorem daTotalCores_eq_daSlotCores {X s ell : ℕ} (hsk : s ≤ daSlotCores X s ell) :
    daTotalCores X s ell = daSlotCores X s ell := max_eq_right hsk

/-- Maximum cumulative slot processing time $T_{\max} = \max \{T_j \mid j = 1, \dots, k\}$ across
the $k > 0$ cores in Line 7 of Algorithm 1 (`alg:minimum_cores`) and Figure 1 (`fig:D&A`). -/
def daCoreMaxTime {k : ℕ} (hk : 0 < k) (coreTime : Fin k → ℝ) : ℝ :=
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  Finset.univ.sup' Finset.univ_nonempty coreTime

theorem daCoreMaxTime_def {k : ℕ} (hk : 0 < k) (coreTime : Fin k → ℝ) :
    daCoreMaxTime hk coreTime =
      let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
      Finset.univ.sup' Finset.univ_nonempty coreTime := by
  rfl

/-- Every core's cumulative slot processing time $T_j$ is at most `daCoreMaxTime hk coreTime`. -/
theorem le_daCoreMaxTime {k : ℕ} (hk : 0 < k) (coreTime : Fin k → ℝ) (j : Fin k) :
    coreTime j ≤ daCoreMaxTime hk coreTime := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  exact Finset.le_sup' coreTime (Finset.mem_univ j)

private theorem daCoreMaxTime_sum_le {ell k : ℕ} (hk : 0 < k)
    (slotTime : Fin ell → Fin k → ℝ) {b : ℝ} (hslot : ∀ r j, slotTime r j ≤ b) :
    daCoreMaxTime hk (fun j ↦ ∑ r : Fin ell, slotTime r j) ≤ (ell : ℝ) * b := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [daCoreMaxTime, Finset.sup'_le_iff]
  intro j _
  calc
    ∑ r : Fin ell, slotTime r j ≤ ∑ _r : Fin ell, b := Finset.sum_le_sum fun r _ ↦ hslot r j
    _ = (ell : ℝ) * b := by simp

/-- Outcome of a single pass of Algorithm 1 (`alg:minimum_cores`, Lines 2–11): returns `some k`
when $\ell \ge 1$ and $t_{\max} + T_{\max} \le \mathcal{T}$, and `none` when the duration
threshold is exceeded (triggering a retry from Step 2). -/
noncomputable def daAlgorithm (X s : ℕ) (T tMax TMax : ℝ) : Option ℕ :=
  let ell := daSlotCount T tMax
  if 0 < ell ∧ tMax + TMax ≤ T then some (daSlotCores X s ell) else none

theorem daAlgorithm_def (X s : ℕ) (T tMax TMax : ℝ) :
    daAlgorithm X s T tMax TMax =
      if 0 < daSlotCount T tMax ∧ tMax + TMax ≤ T then
        some (daSlotCores X s (daSlotCount T tMax))
      else none := by
  rfl

/-- Line 4 of Algorithm 1 (`alg:minimum_cores`): when $0 < t_{\max} \le \mathcal{T}$, the floor
definition $\ell = \lfloor \frac{\mathcal{T} - t_{\max}}{t_{\max}} \rfloor$ ensures that the
preprocessing time $t_{\max}$ plus $\ell$ slots of duration at most $t_{\max}$ never exceeds
$\mathcal{T}$. -/
theorem daSlotCount_duration_le {T tMax : ℝ} (ht : 0 < tMax) (hT : tMax ≤ T) :
    tMax + (daSlotCount T tMax : ℝ) * tMax ≤ T := by
  rw [daSlotCount]
  have hmul : (⌊(T - tMax) / tMax⌋₊ : ℝ) * tMax ≤ T - tMax :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hT) ht.le))
  linarith

/-- Whenever $2 t_{\max} \le \mathcal{T}$ and $0 < t_{\max}$, Algorithm 1 allocates at least one
slot ($\ell \ge 1$). -/
theorem daSlotCount_pos {T tMax : ℝ} (ht : 0 < tMax) (hT : 2 * tMax ≤ T) :
    0 < daSlotCount T tMax := by
  rw [daSlotCount, Nat.floor_pos, le_div_iff₀ ht]; linarith

/-- When $s < \mathcal{X}$ and $\ell \ge 1$, Algorithm 1 allocates at least one per-slot core
($k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil \ge 1$). -/
theorem daSlotCores_pos {X s ell : ℕ} (hs : s < X) (hell : 0 < ell) :
    0 < daSlotCores X s ell := by
  rw [daSlotCores, Nat.ceil_pos]
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr hs)) (Nat.cast_pos.mpr hell)

/-- Line 5 of Algorithm 1 (`alg:minimum_cores`) and Figure 1 (`fig:D&A`): when $\ell \ge 1$ and
$s \le \mathcal{X}$, assigning at most $k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ queries to
each of the $\ell$ slots covers all $\mathcal{X} - s$ remaining queries ($\ell \cdot k \ge
\mathcal{X} - s$ and $s + \ell \cdot k \ge \mathcal{X}$). -/
theorem daSlotCores_cover_remaining {X s ell : ℕ} (hs : s ≤ X) (hell : 0 < ell) :
    X - s ≤ ell * daSlotCores X s ell ∧ X ≤ s + ell * daSlotCores X s ell := by
  have hceil : ((X : ℝ) - (s : ℝ)) / (ell : ℝ) ≤ (daSlotCores X s ell : ℝ) := by
    rw [daSlotCores]; exact Nat.le_ceil _
  have hmulR : (X : ℝ) - (s : ℝ) ≤ (ell : ℝ) * (daSlotCores X s ell : ℝ) := by
    have := (div_le_iff₀ (Nat.cast_pos.mpr hell : (0 : ℝ) < ell)).mp hceil
    linarith
  have h1 : X - s ≤ ell * daSlotCores X s ell :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_sub hs, Nat.cast_mul]; exact hmulR)
  exact ⟨h1, by omega⟩

/-- If every core $j \in \{1, \dots, k\}$ (with $k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$)
takes at most $t_{\max}$ in each of the $\ell$ slots (so $T_j = \sum_{r < \ell} \tau_{r, j} \le
\ell \cdot t_{\max}$), then $t_{\max} + T_{\max} \le \mathcal{T}$ and Algorithm 1 succeeds in one
pass, returning `some k`. -/
theorem daAlgorithm_terminates_of_slot_times_le_sampleMaxTime {X s : ℕ} {T tMax : ℝ}
    (hs : s < X) (ht : 0 < tMax) (hT : 2 * tMax ≤ T)
    (slotTime : Fin (daSlotCount T tMax) → Fin (daSlotCores X s (daSlotCount T tMax)) → ℝ)
    (hslot : ∀ r j, slotTime r j ≤ tMax) :
    let hk := daSlotCores_pos hs (daSlotCount_pos ht hT)
    tMax + daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daSlotCount T tMax), slotTime r j) ≤ T ∧
      daAlgorithm X s T tMax
        (daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daSlotCount T tMax), slotTime r j)) =
        some (daSlotCores X s (daSlotCount T tMax)) := by
  dsimp only
  have hell : 0 < daSlotCount T tMax := daSlotCount_pos ht hT
  have hk : 0 < daSlotCores X s (daSlotCount T tMax) := daSlotCores_pos hs hell
  have hcore_le := daCoreMaxTime_sum_le hk slotTime hslot
  have htot :
      tMax + daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daSlotCount T tMax), slotTime r j) ≤ T := by
    linarith [daSlotCount_duration_le ht (by linarith : tMax ≤ T)]
  exact ⟨htot, by rw [daAlgorithm, ite_eq_left_iff.mpr fun h ↦ (h ⟨hell, htot⟩).elim]⟩

private theorem sum_filter_split_lt {X s : ℕ} (hsX : s ≤ X) (f : Fin X → ℝ)
    (p : Fin X → Prop) [DecidablePred p] :
    (∑ i ∈ Finset.univ.filter p, f i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hsX⟩),
        f ⟨i.val, lt_of_lt_of_le i.isLt hsX⟩) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ p ⟨s + r.val, by omega⟩),
        f ⟨s + r.val, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) (fun i : Fin X ↦ i.val < s)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hsX⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij
      (fun i hi ↦ ⟨i.val - s, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i hi ↦ by
        have hge : ¬ i.val < s := (Finset.mem_filter.mp hi).2
        have hp : p i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hp using 1; exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hge)))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val - s = i₂.val - s := Fin.mk.inj h
        exact Fin.ext (by omega))
      (fun r hr ↦ ⟨⟨s + r.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩,
          not_lt.mpr (Nat.le_add_right s r.val)⟩,
        Fin.ext (Nat.add_sub_cancel_left s r.val)⟩)
      (fun i hi ↦ congrArg f
        (Fin.ext (Nat.add_sub_of_le (not_lt.mp (Finset.mem_filter.mp hi).2)).symm))

/-- Problem 1 feasibility link for Algorithm 1 (`alg:minimum_cores` and `fig:D&A`): if Algorithm 1
terminates returning `some k` for an assignment `remAssign` of the $\mathcal{X} - s$ remaining
queries to $k$ cores, then combining the $s$-core parallel preprocessing stage with `remAssign`
produces a feasible `daTotalCores X s ell`-core schedule for all $\mathcal{X}$ queries within
time $\mathcal{T}$ (and hence a feasible $k$-core schedule under the standing regime $s \le k$). -/
theorem exists_isFeasibleCoreAllocation_of_daAlgorithm {X s : ℕ} (hs : 0 < s) (hsX : s < X)
    (queryTime : Fin X → ℝ) (hq_nonneg : ∀ i : Fin X, 0 ≤ queryTime i) (T : ℝ) :
    let sampleTime : Fin s → ℝ := fun i ↦ queryTime ⟨i.val, lt_trans i.isLt hsX⟩
    let tMax := sampleMaxTime hs sampleTime
    let ell := daSlotCount T tMax
    let k := daSlotCores X s ell
    ∀ (hell : 0 < ell) (remAssign : Fin (X - s) → Fin k),
      daAlgorithm X s T tMax
        (daCoreMaxTime (daSlotCores_pos hsX hell) fun j ↦
          ∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = j),
            queryTime ⟨s + r.val, by omega⟩) = some k →
      (∃ assign : Fin X → Fin (daTotalCores X s ell),
        IsFeasibleCoreAllocation assign queryTime T) ∧
      (s ≤ k → ∃ assign : Fin X → Fin k, IsFeasibleCoreAllocation assign queryTime T) := by
  intro sampleTime tMax ell k hell remAssign hda
  set hk : 0 < k := daSlotCores_pos hsX hell
  set coreTime : Fin k → ℝ := fun j ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = j),
      queryTime ⟨s + r.val, by omega⟩
  have htot : tMax + daCoreMaxTime hk coreTime ≤ T := by
    rw [daAlgorithm] at hda; by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim] at hda; cases hda
  let assign : Fin X → Fin (daTotalCores X s ell) := fun i ↦
    if hi : i.val < s then ⟨i.val, lt_of_lt_of_le hi (le_max_left _ _)⟩
    else ⟨(remAssign ⟨i.val - s, by omega⟩).val,
      lt_of_lt_of_le (remAssign ⟨i.val - s, by omega⟩).isLt (le_max_right _ _)⟩
  have hfeas : IsFeasibleCoreAllocation assign queryTime T := by
    refine (isFeasibleCoreAllocation_def _ _ _).mpr
      ⟨lt_of_lt_of_le hs (le_max_left _ _), fun c ↦ ?_⟩
    rw [sum_filter_split_lt hsX.le queryTime (fun i ↦ assign i = c)]
    have hsample_le :
        (∑ i ∈ Finset.univ.filter
            (fun i : Fin s ↦ assign ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩ = c),
          queryTime ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩) ≤ tMax := by
      by_cases hcs : c.val < s
      · have hfilt : Finset.univ.filter
            (fun i : Fin s ↦ assign ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩ = c) =
            {⟨c.val, hcs⟩} := by
          ext i; simp [assign, Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]; exact le_sampleMaxTime hs sampleTime ⟨c.val, hcs⟩
      · have hfilt : Finset.univ.filter
            (fun i : Fin s ↦ assign ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩ = c) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; have hv := congrArg Fin.val h; simp only [assign, i.isLt, ↓reduceDIte] at hv
          exact hcs (hv ▸ i.isLt)
        rw [hfilt, Finset.sum_empty]
        exact (hq_nonneg ⟨0, lt_trans hs hsX⟩).trans (le_sampleMaxTime hs sampleTime ⟨0, hs⟩)
    have hrem_le :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = c),
          queryTime ⟨s + r.val, by omega⟩) ≤ daCoreMaxTime hk coreTime := by
      by_cases hck : c.val < k
      · have hfilt : Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = c) =
            Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = ⟨c.val, hck⟩) := by
          ext r; simp [assign, Fin.ext_iff]
        rw [hfilt]; exact le_daCoreMaxTime hk coreTime ⟨c.val, hck⟩
      · have hfilt :
            Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = c) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; have hv := congrArg Fin.val h
          simp only [assign, not_lt.mpr (Nat.le_add_right s r.val), ↓reduceDIte] at hv
          exact hck (hv ▸ (remAssign _).isLt)
        rw [hfilt, Finset.sum_empty]
        exact (Finset.sum_nonneg fun r _ ↦ hq_nonneg _).trans (le_daCoreMaxTime hk coreTime ⟨0, hk⟩)
    linarith
  refine ⟨⟨assign, hfeas⟩, fun hsk ↦ ?_⟩
  have htot_eq : daTotalCores X s ell = k := daTotalCores_eq_daSlotCores hsk
  obtain ⟨_, hload⟩ := (isFeasibleCoreAllocation_def _ _ _).mp hfeas
  refine ⟨fun i ↦ ⟨(assign i).val, htot_eq ▸ (assign i).isLt⟩,
    (isFeasibleCoreAllocation_def _ _ _).mpr ⟨hk, fun j ↦ ?_⟩⟩
  convert hload ⟨j.val, htot_eq.symm ▸ j.isLt⟩ using 2
  ext i; simp [Fin.ext_iff]

/-! ## Section III.A: Lemma 1 and Equations (3)–(4) -/

/-- **Equation (3)** (`eqn:lower_bound_c`) in the proof of Lemma 1 (`lem:bound_c`): when
$0 < t_{\max}$, $2 t_{\max} \le \mathcal{T}$ (so $\ell = \lfloor \frac{\mathcal{T} - t_{\max}}
{t_{\max}} \rfloor \ge 1$), and $s \le \mathcal{X}$, the per-slot core count
$k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ satisfies
$k \ge (\mathcal{X} - s) \cdot \frac{t_{\max}}{\mathcal{T} - t_{\max}}$. -/
theorem daSlotCores_ge_remaining_mul_ratio {X s : ℕ} {T tMax : ℝ}
    (hs : s ≤ X) (ht : 0 < tMax) (hT : 2 * tMax ≤ T) :
    ((X : ℝ) - (s : ℝ)) * (tMax / (T - tMax)) ≤
      (daSlotCores X s (daSlotCount T tMax) : ℝ) := by
  have hellR : (0 : ℝ) < (daSlotCount T tMax : ℝ) := Nat.cast_pos.mpr (daSlotCount_pos ht hT)
  have hfloor : (daSlotCount T tMax : ℝ) ≤ (T - tMax) / tMax :=
    Nat.floor_le (div_nonneg (by linarith) ht.le)
  have hXs : 0 ≤ (X : ℝ) - (s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hs)
  calc
    ((X : ℝ) - (s : ℝ)) * (tMax / (T - tMax)) =
        ((X : ℝ) - (s : ℝ)) / ((T - tMax) / tMax) := by rw [div_div_eq_mul_div, mul_div_assoc]
    _ ≤ ((X : ℝ) - (s : ℝ)) / (daSlotCount T tMax : ℝ) := div_le_div_of_nonneg_left hXs hellR hfloor
    _ ≤ (daSlotCores X s (daSlotCount T tMax) : ℝ) := by rw [daSlotCores]; exact Nat.le_ceil _

/-- Algebraic rearrangement in lines 192–196 of the proof of Lemma 1 (`lem:bound_c`): for
$0 < t_{\max} < \mathcal{T}$, the balanced-stage inequality
$k \ge (\mathcal{X} - k) \cdot \frac{t_{\max}}{\mathcal{T} - t_{\max}}$ is equivalent to
$k \cdot (1 + \frac{t_{\max}}{\mathcal{T} - t_{\max}}) \ge \mathcal{X} \cdot
\frac{t_{\max}}{\mathcal{T} - t_{\max}}$ and to Equation (4) (`eqn:lower_cound_c_final`),
$k \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. -/
theorem core_lower_bound_rearrangement_iff {X k T tMax : ℝ} (ht : 0 < tMax) (hT : tMax < T) :
    ((X - k) * (tMax / (T - tMax)) ≤ k ↔
      X * (tMax / (T - tMax)) ≤ k * (1 + tMax / (T - tMax))) ∧
    (X * (tMax / (T - tMax)) ≤ k * (1 + tMax / (T - tMax)) ↔
      (X * tMax) / T ≤ k) := by
  have hTm : 0 < T - tMax := sub_pos.mpr hT
  have hTpos : 0 < T := ht.trans hT
  have h1 : 1 + tMax / (T - tMax) = T / (T - tMax) := by rw [one_add_div hTm.ne']; ring
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ?_⟩
  have hL : X * (tMax / (T - tMax)) = ((X * tMax) / T) * (T / (T - tMax)) := by
    field_simp [hTm.ne', hTpos.ne']
  rw [h1, hL]
  exact mul_le_mul_iff_left₀ (div_pos hTpos hTm)

/-- **Lemma 1 (`lem:bound_c`) and Equation (4) (`eqn:lower_cound_c_final`) for the total core count
$\mathcal{C} = \max(s, k)$ of Algorithm 1**: across both the $s$-core parallel preprocessing step
and the $k$-core parallel slot execution step of Algorithm 1, the required number of cores
`daTotalCores X s (daSlotCount T tMax)` satisfies
$\max(s, k) \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$ unconditionally for any sample
size $s \le \mathcal{X}$. -/
theorem lemma_bound_c_totalCores {X s : ℕ} {T : ℝ} (hs : 0 < s) (hsX : s ≤ X)
    (t : Fin s → ℝ) (ht : 0 < sampleMaxTime hs t) (hT : 2 * sampleMaxTime hs t ≤ T) :
    ((X : ℝ) * sampleMaxTime hs t) / T ≤
      (daTotalCores X s (daSlotCount T (sampleMaxTime hs t)) : ℝ) := by
  set tMax := sampleMaxTime hs t
  set C := daTotalCores X s (daSlotCount T tMax)
  have heq3 := daSlotCores_ge_remaining_mul_ratio hsX ht hT
  have hsC : (s : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hkC : (daSlotCores X s (daSlotCount T tMax) : ℝ) ≤ (C : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hbal : ((X : ℝ) - (C : ℝ)) * (tMax / (T - tMax)) ≤ (C : ℝ) :=
    ((mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ht.le (by linarith))).trans heq3).trans
      hkC
  have hrearr :=
    core_lower_bound_rearrangement_iff (X := (X : ℝ)) (k := (C : ℝ)) (T := T) ht (by linarith)
  exact hrearr.2.mp (hrearr.1.mp hbal)

/-- **Lemma 1 (`lem:bound_c`) and Equation (4) (`eqn:lower_cound_c_final`) under the standing
assumption $s \le k$ of Algorithm 1**: if $0 < t_{\max}$, $2 t_{\max} \le \mathcal{T}$,
$s \le \mathcal{X}$, and $s \le k$ (Section III.A, line 174), then the per-slot core count
$k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ satisfies
$k \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. -/
theorem lemma_bound_c_of_sample_le_slotCores {X s : ℕ} {T : ℝ} (hs : 0 < s) (hsX : s ≤ X)
    (t : Fin s → ℝ) (ht : 0 < sampleMaxTime hs t) (hT : 2 * sampleMaxTime hs t ≤ T)
    (hsk : s ≤ daSlotCores X s (daSlotCount T (sampleMaxTime hs t))) :
    ((X : ℝ) * sampleMaxTime hs t) / T ≤
      (daSlotCores X s (daSlotCount T (sampleMaxTime hs t)) : ℝ) := by
  simpa [daTotalCores_eq_daSlotCores hsk] using lemma_bound_c_totalCores hs hsX t ht hT

/-- **Lemma 1 (`lem:bound_c`) for any feasible multi-core schedule in the worst-case regime**:
if each of the $\mathcal{X}$ queries has processing time at least $t_{\max}$ (the worst-case
scenario described in Section III.A, line 232), then any feasible $\mathcal{C}$-core allocation
completing all $\mathcal{X}$ queries within time $\mathcal{T} > 0$ satisfies
$\mathcal{C} \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. -/
theorem lemma_bound_c_worstCase_schedule {X s C : ℕ} {T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (sampleTime : Fin s → ℝ) (queryTime : Fin X → ℝ)
    (hworst : ∀ i : Fin X, sampleMaxTime hs sampleTime ≤ queryTime i)
    (assign : Fin X → Fin C) (hfeas : IsFeasibleCoreAllocation assign queryTime T) :
    ((X : ℝ) * sampleMaxTime hs sampleTime) / T ≤ (C : ℝ) := by
  rw [div_le_iff₀ hT]
  calc
    (X : ℝ) * sampleMaxTime hs sampleTime =
        ∑ _i : Fin X, sampleMaxTime hs sampleTime := by simp
    _ ≤ ∑ i : Fin X, queryTime i := Finset.sum_le_sum fun i _ ↦ hworst i
    _ ≤ (C : ℝ) * T := sum_queryTime_le_mul_of_isFeasibleCoreAllocation assign queryTime T hfeas

/-- **Lemma 1 (`lem:bound_c`) for the Problem 1 minimum feasible core count in the worst-case
regime**: if each of the $\mathcal{X}$ queries has processing time at least $t_{\max}$ and
$\mathcal{C}$ is the minimum feasible core count for deadline $\mathcal{T} > 0$, then
$\mathcal{C} \ge \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. -/
theorem lemma_bound_c_worstCase_minCoreCount {X s C : ℕ} {T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (sampleTime : Fin s → ℝ) (queryTime : Fin X → ℝ)
    (hworst : ∀ i : Fin X, sampleMaxTime hs sampleTime ≤ queryTime i)
    (hmin : IsMinFeasibleCoreCount queryTime T C) :
    ((X : ℝ) * sampleMaxTime hs sampleTime) / T ≤ (C : ℝ) := by
  obtain ⟨⟨assign, hfeas⟩, _⟩ := (isMinFeasibleCoreCount_def queryTime T C).mp hmin
  exact lemma_bound_c_worstCase_schedule hs hT sampleTime queryTime hworst assign hfeas

/-- Non-vacuity witness for `lemma_bound_c_worstCase_schedule` and
`lemma_bound_c_worstCase_minCoreCount`: for $\mathcal{X} = 4$, $s = 2$, $\mathcal{T} = 2$,
non-constant sample times $(1/2, 1)$ ($t_{\max} = 1$), and non-constant worst-case query times
$(1, 1, 3/2, 3/2)$, every hypothesis holds jointly with minimum feasible core count
$\mathcal{C} = 3$ and $\frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}} = 2 \le 3$. -/
theorem lemma_bound_c_worstCase_nonvacuous_witness :
    let X : ℕ := 4
    let s : ℕ := 2
    let C : ℕ := 3
    let T : ℝ := 2
    let sampleTime : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 / 2 else 1
    let queryTime : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else 3 / 2
    let assign : Fin 4 → Fin 3 := fun i ↦
      if i.val < 2 then ⟨0, by decide⟩
      else if i.val = 2 then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    let hs : 0 < s := by decide
    0 < s ∧ 0 < T ∧
      sampleTime ⟨0, by decide⟩ ≠ sampleTime ⟨1, by decide⟩ ∧
      queryTime ⟨0, by decide⟩ ≠ queryTime ⟨2, by decide⟩ ∧
      (∀ i : Fin X, sampleMaxTime hs sampleTime ≤ queryTime i) ∧
      IsFeasibleCoreAllocation assign queryTime T ∧
      IsMinFeasibleCoreCount queryTime T C ∧
      ((X : ℝ) * sampleMaxTime hs sampleTime) / T ≤ (C : ℝ) := by
  dsimp only
  have hmax :
      sampleMaxTime (by decide : 0 < 2) (fun i : Fin 2 ↦ if i.val = 0 then (1 / 2 : ℝ) else 1) =
        1 := by
    refine le_antisymm ?_ ?_
    · rw [sampleMaxTime, Finset.sup'_le_iff]
      intro i _
      fin_cases i <;> norm_num
    · simpa using le_sampleMaxTime (by decide : 0 < 2)
        (fun i : Fin 2 ↦ if i.val = 0 then (1 / 2 : ℝ) else 1) ⟨1, by decide⟩
  have hfeas :
      IsFeasibleCoreAllocation
        (fun i : Fin 4 ↦
          if i.val < 2 then (⟨0, by decide⟩ : Fin 3)
          else if i.val = 2 then ⟨1, by decide⟩
          else ⟨2, by decide⟩)
        (fun i : Fin 4 ↦ if i.val < 2 then (1 : ℝ) else 3 / 2) 2 := by
    refine (isFeasibleCoreAllocation_def _ _ _).mpr ⟨by decide, fun j ↦ ?_⟩
    fin_cases j <;> rw [Finset.sum_filter, Fin.sum_univ_four] <;> norm_num
  have hmin :
      IsMinFeasibleCoreCount
        (fun i : Fin 4 ↦ if i.val < 2 then (1 : ℝ) else 3 / 2) 2 3 := by
    refine (isMinFeasibleCoreCount_def _ _ _).mpr ⟨⟨_, hfeas⟩, fun C' ⟨assign', hC'⟩ ↦ ?_⟩
    have hsum_le := sum_queryTime_le_mul_of_isFeasibleCoreAllocation assign' _ 2 hC'
    have hsum_eq :
        (∑ i : Fin 4, if i.val < 2 then (1 : ℝ) else 3 / 2) = 5 := by
      rw [Fin.sum_univ_four]
      norm_num
    rw [hsum_eq] at hsum_le
    by_contra hlt
    have hC'2 : (C' : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)
    linarith
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, ?_, hfeas, hmin, ?_⟩
  · intro i
    rw [hmax]
    fin_cases i <;> norm_num
  · rw [hmax]
    norm_num

/-- Counterexample on Lemma 1 (`lem:bound_c`): if the standing assumption
$s \le k$ of Section III.A (line 174) is omitted, then substituting $s \leftarrow k$ in
Equation (3) (`eqn:lower_bound_c`) is not valid when $s > k$, and the per-slot core count
$k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ alone can be strictly less than
$\frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$ (here $\mathcal{X} = 10$, $s = 8$,
$t_{\max} = 1$, $\mathcal{T} = 3$, giving $\ell = 2$ and $k = 1 < \frac{10}{3}$). -/
theorem lemma_bound_c_slotCores_lt_counterexample :
    let X : ℕ := 10
    let s : ℕ := 8
    let T : ℝ := 3
    let t : Fin 8 → ℝ := fun _ ↦ 1
    let hs : 0 < s := by decide
    let tMax : ℝ := sampleMaxTime hs t
    let ell : ℕ := daSlotCount T tMax
    let k : ℕ := daSlotCores X s ell
    0 < tMax ∧ 2 * tMax ≤ T ∧ s ≤ X ∧ ell = 2 ∧ k = 1 ∧
      (k : ℝ) < ((X : ℝ) * tMax) / T := by
  dsimp only
  have hmax : sampleMaxTime (by decide : 0 < 8) (fun _ : Fin 8 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (by rw [sampleMaxTime, Finset.sup'_le_iff]; intro _ _; exact le_rfl)
      (le_sampleMaxTime (by decide : 0 < 8) (fun _ : Fin 8 ↦ (1 : ℝ)) ⟨0, by decide⟩)
  have hell : daSlotCount (3 : ℝ) 1 = 2 := by
    rw [daSlotCount, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hk : daSlotCores 10 8 2 = 1 := by
    rw [daSlotCores, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hmax, hell, hk]; norm_num

/-- Counterexample on Lemma 1 (`lem:bound_c`): if Lemma 1 is read outside
Algorithm 1 for an arbitrary schedule where non-sample queries take strictly less than $t_{\max}$
(here $\mathcal{X} = 4$, $s = 1$, $t_1 = t_{\max} = 1$, post-sample query times $1/4$, and
$\mathcal{T} = 2$), then all Algorithm 1 standing assumptions (including $s \le k = 3$) hold and
the Problem 1 minimum feasible core count is $\mathcal{C} = 1$, yet
$\mathcal{C} = 1 < 2 = \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$. -/
theorem lemma_bound_c_general_schedule_lt_counterexample :
    let X : ℕ := 4
    let s : ℕ := 1
    let C : ℕ := 1
    let T : ℝ := 2
    let sampleTime : Fin 1 → ℝ := fun _ ↦ 1
    let queryTime : Fin 4 → ℝ := fun i ↦ if i.val = 0 then 1 else 1 / 4
    let assign : Fin 4 → Fin 1 := fun _ ↦ ⟨0, by decide⟩
    let hs : 0 < s := by decide
    IsFeasibleCoreAllocation assign queryTime T ∧
      IsMinFeasibleCoreCount queryTime T C ∧
      (∀ i : Fin X, 0 < queryTime i) ∧
      queryTime ⟨0, by decide⟩ = sampleMaxTime hs sampleTime ∧
      (0 < sampleMaxTime hs sampleTime ∧ 2 * sampleMaxTime hs sampleTime ≤ T ∧ s ≤ X) ∧
      s ≤ daSlotCores X s (daSlotCount T (sampleMaxTime hs sampleTime)) ∧
      (C : ℝ) < ((X : ℝ) * sampleMaxTime hs sampleTime) / T := by
  dsimp only
  have hmax : sampleMaxTime (by decide : 0 < 1) (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (by rw [sampleMaxTime, Finset.sup'_le_iff]; intro _ _; exact le_rfl)
      (le_sampleMaxTime (by decide : 0 < 1) (fun _ : Fin 1 ↦ (1 : ℝ)) ⟨0, by decide⟩)
  have hfeas : IsFeasibleCoreAllocation (fun _ : Fin 4 ↦ (⟨0, by decide⟩ : Fin 1))
      (fun i : Fin 4 ↦ if i.val = 0 then (1 : ℝ) else 1 / 4) 2 := by
    refine (isFeasibleCoreAllocation_def _ _ _).mpr ⟨by decide, fun j ↦ ?_⟩
    fin_cases j
    simp [Fin.sum_univ_four]
    norm_num
  have hmin : IsMinFeasibleCoreCount
      (fun i : Fin 4 ↦ if i.val = 0 then (1 : ℝ) else 1 / 4) 2 1 := by
    refine (isMinFeasibleCoreCount_def _ _ _).mpr ⟨⟨_, hfeas⟩, fun C' ⟨assign', hC'⟩ ↦ ?_⟩
    exact ((isFeasibleCoreAllocation_def _ _ _).mp hC').1
  have hell : daSlotCount (2 : ℝ) 1 = 1 := by
    rw [daSlotCount, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hk : daSlotCores 4 1 1 = 3 := by
    rw [daSlotCores, Nat.ceil_eq_iff (by norm_num)]; norm_num
  refine ⟨hfeas, hmin, fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hmax]; norm_num
  · rw [hmax]; norm_num
  · rw [hmax, hell, hk]; decide
  · rw [hmax]; norm_num

/-! ## Section III.A & Section IV.B: `D&A_Real` Framework (Algorithm 2) and Scaling Factor $d$ -/

/-- Total preprocessing time $t_{\mathrm{pre}} = \sum_{i=1}^s t_i$ across the $s$ sample queries
in Line 2 of Algorithm 2 (`alg:minimum_cores_practical`). -/
def samplePreprocessTime {s : ℕ} (t : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, t i

theorem samplePreprocessTime_def {s : ℕ} (t : Fin s → ℝ) :
    samplePreprocessTime t = ∑ i : Fin s, t i := by
  rfl

/-- Average preprocessing time per slot unit $t_{\mathrm{avg}} = \frac{c \cdot t_{\mathrm{pre}}}{s}$
using $c$ preprocessing cores in Line 2 of Algorithm 2 (`alg:minimum_cores_practical`). -/
noncomputable def sampleAvgTime {s : ℕ} (c : ℕ) (t : Fin s → ℝ) : ℝ :=
  ((c : ℝ) * samplePreprocessTime t) / (s : ℝ)

theorem sampleAvgTime_def {s : ℕ} (c : ℕ) (t : Fin s → ℝ) :
    sampleAvgTime c t = ((c : ℝ) * samplePreprocessTime t) / (s : ℝ) := by
  rfl

/-- When $c = 1$ (the conservative preprocessing setting used in Section III.A, line 232 and
Section IV.A, line 305), $t_{\mathrm{avg}} = \frac{1}{s} \sum_{i=1}^s t_i$ is the sample mean. -/
@[simp]
theorem sampleAvgTime_one {s : ℕ} (t : Fin s → ℝ) :
    sampleAvgTime 1 t = samplePreprocessTime t / (s : ℝ) := by
  simp [sampleAvgTime]

/-- The sample preprocessing sum $t_{\mathrm{pre}}$ is at most $s \cdot t_{\max}$, and thus
$t_{\mathrm{avg}} \le c \cdot t_{\max}$. -/
theorem sampleAvgTime_le_mul_sampleMaxTime {s : ℕ} (hs : 0 < s) (c : ℕ) (t : Fin s → ℝ) :
    samplePreprocessTime t ≤ (s : ℝ) * sampleMaxTime hs t ∧
      sampleAvgTime c t ≤ (c : ℝ) * sampleMaxTime hs t := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hpre : samplePreprocessTime t ≤ (s : ℝ) * sampleMaxTime hs t := by
    calc
      samplePreprocessTime t = ∑ i : Fin s, t i := rfl
      _ ≤ ∑ _i : Fin s, sampleMaxTime hs t :=
        Finset.sum_le_sum fun i _ ↦ le_sampleMaxTime hs t i
      _ = (s : ℝ) * sampleMaxTime hs t := by simp
  refine ⟨hpre, ?_⟩
  rw [sampleAvgTime, div_le_iff₀ hsR]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  calc
    (c : ℝ) * samplePreprocessTime t ≤ (c : ℝ) * ((s : ℝ) * sampleMaxTime hs t) :=
      mul_le_mul_of_nonneg_left hpre hc
    _ = (c : ℝ) * sampleMaxTime hs t * (s : ℝ) := by ring

/-- Lower bound $C = \frac{\mathcal{X} \cdot t_{\max}}{\mathcal{T}}$ computed from Equation (4)
in Line 3 of Algorithm 2 (`alg:minimum_cores_practical`). -/
noncomputable def daRealLowerBound (X : ℕ) (T tMax : ℝ) : ℝ :=
  ((X : ℝ) * tMax) / T

theorem daRealLowerBound_def (X : ℕ) (T tMax : ℝ) :
    daRealLowerBound X T tMax = ((X : ℝ) * tMax) / T := by
  rfl

/-- Number of scaled slots $\ell = \lfloor \frac{d \cdot \mathcal{T} - t_{\mathrm{pre}}}
{t_{\mathrm{avg}}} \rfloor$ allocated to the remaining duration with scaling factor $d \le 1$ in
Line 7 of Algorithm 2 (`alg:minimum_cores_practical`). -/
noncomputable def daRealSlotCount (T d tPre tAvg : ℝ) : ℕ :=
  ⌊(d * T - tPre) / tAvg⌋₊

theorem daRealSlotCount_def (T d tPre tAvg : ℝ) :
    daRealSlotCount T d tPre tAvg = ⌊(d * T - tPre) / tAvg⌋₊ := by
  rfl

/-- Number of queries (and cores) $k = \lceil \frac{\mathcal{X} - s}{\ell} \rceil$ per slot in
Line 8 of Algorithm 2 (`alg:minimum_cores_practical`). -/
noncomputable def daRealSlotCores (X s : ℕ) (T d tPre tAvg : ℝ) : ℕ :=
  daSlotCores X s (daRealSlotCount T d tPre tAvg)

theorem daRealSlotCores_def (X s : ℕ) (T d tPre tAvg : ℝ) :
    daRealSlotCores X s T d tPre tAvg = daSlotCores X s (daRealSlotCount T d tPre tAvg) := by
  rfl

/-- Execution of Algorithm 2 (`D&A_Real`, `alg:minimum_cores_practical`, Lines 3–14):
checks worst-case core capacity $C_{\max} < \lceil C \rceil$ (Lines 4–5), computes the scaled slot
count $\ell$ and per-slot core count $k$ (Lines 7–8), and returns `some k` when $\ell \ge 1$ and
$t_{\mathrm{pre}} + T_{\max} \le \mathcal{T}$ (Lines 11–12), or `none` (Error) otherwise. -/
noncomputable def daRealAlgorithm (X s CMax : ℕ) (T d tMax tPre tAvg TMax : ℝ) : Option ℕ :=
  let C := daRealLowerBound X T tMax
  if CMax < ⌈C⌉₊ then
    none
  else
    let ell := daRealSlotCount T d tPre tAvg
    let k := daSlotCores X s ell
    if 0 < ell ∧ tPre + TMax ≤ T then some k else none

theorem daRealAlgorithm_def (X s CMax : ℕ) (T d tMax tPre tAvg TMax : ℝ) :
    daRealAlgorithm X s CMax T d tMax tPre tAvg TMax =
      if CMax < ⌈daRealLowerBound X T tMax⌉₊ then
        none
      else if 0 < daRealSlotCount T d tPre tAvg ∧ tPre + TMax ≤ T then
        some (daSlotCores X s (daRealSlotCount T d tPre tAvg))
      else none := by
  rfl

/-- In Algorithm 2 (`alg:minimum_cores_practical`, Line 7), when $0 < t_{\mathrm{avg}}$,
$t_{\mathrm{pre}} \le d \cdot \mathcal{T}$, $d \le 1$, and $0 \le \mathcal{T}$, the scaled slot
count $\ell = \lfloor \frac{d \cdot \mathcal{T} - t_{\mathrm{pre}}}{t_{\mathrm{avg}}} \rfloor$
satisfies $t_{\mathrm{pre}} + \ell \cdot t_{\mathrm{avg}} \le d \cdot \mathcal{T} \le \mathcal{T}$,
providing a $(1 - d) \mathcal{T}$ time-fluctuation buffer before deadline $\mathcal{T}$. -/
theorem daRealSlotCount_duration_le {T d tPre tAvg : ℝ} (hT : 0 ≤ T) (hd : d ≤ 1)
    (htAvg : 0 < tAvg) (hPre : tPre ≤ d * T) :
    tPre + (daRealSlotCount T d tPre tAvg : ℝ) * tAvg ≤ d * T ∧ d * T ≤ T := by
  refine ⟨?_, ?_⟩
  · rw [daRealSlotCount]
    have hnonneg : 0 ≤ (d * T - tPre) / tAvg := div_nonneg (sub_nonneg.mpr hPre) htAvg.le
    have hfloor : (⌊(d * T - tPre) / tAvg⌋₊ : ℝ) ≤ (d * T - tPre) / tAvg :=
      Nat.floor_le hnonneg
    have hmul : (⌊(d * T - tPre) / tAvg⌋₊ : ℝ) * tAvg ≤ d * T - tPre :=
      (le_div_iff₀ htAvg).mp hfloor
    linarith
  · nlinarith

/-- Whenever $0 < t_{\mathrm{avg}}$ and $t_{\mathrm{pre}} + t_{\mathrm{avg}} \le d \cdot
\mathcal{T}$, Algorithm 2 allocates at least one scaled slot ($\ell \ge 1$). -/
theorem daRealSlotCount_pos {T d tPre tAvg : ℝ} (htAvg : 0 < tAvg) (hPre : tPre + tAvg ≤ d * T) :
    0 < daRealSlotCount T d tPre tAvg := by
  rw [daRealSlotCount, Nat.floor_pos, le_div_iff₀ htAvg]
  linarith

/-- When $s < \mathcal{X}$ and the scaled slot count $\ell \ge 1$, Algorithm 2 allocates at least
one per-slot core ($k \ge 1$). -/
theorem daRealSlotCores_pos {X s : ℕ} {T d tPre tAvg : ℝ} (hs : s < X)
    (hell : 0 < daRealSlotCount T d tPre tAvg) :
    0 < daRealSlotCores X s T d tPre tAvg :=
  daSlotCores_pos hs hell

/-- Lines 4–5 of Algorithm 2 (`alg:minimum_cores_practical`): if the available core capacity
$C_{\max}$ is strictly smaller than $\lceil C \rceil = \lceil \frac{\mathcal{X} \cdot t_{\max}}
{\mathcal{T}} \rceil$, then `D&A_Real` returns `none` (Error). -/
theorem daRealAlgorithm_eq_none_of_lt_ceil_lowerBound {X s CMax : ℕ}
    {T d tMax tPre tAvg TMax : ℝ} (hcap : CMax < ⌈daRealLowerBound X T tMax⌉₊) :
    daRealAlgorithm X s CMax T d tMax tPre tAvg TMax = none := by
  rw [daRealAlgorithm, ite_eq_left_iff.mpr fun h ↦ (h hcap).elim]

/-- If $C_{\max} \ge \lceil C \rceil$, $0 \le \mathcal{T}$, $d \le 1$, $0 < t_{\mathrm{avg}}$,
$t_{\mathrm{pre}} + t_{\mathrm{avg}} \le d \cdot \mathcal{T}$, and every core $j \in \{1, \dots,
k\}$ takes at most $t_{\mathrm{avg}}$ in each of the $\ell$ scaled slots, then
$t_{\mathrm{pre}} + T_{\max} \le d \cdot \mathcal{T} \le \mathcal{T}$ and Algorithm 2 succeeds in
one pass, returning `some k`. -/
theorem daRealAlgorithm_terminates_of_slot_times_le_sampleAvgTime {X s CMax : ℕ}
    {T d tMax tPre tAvg : ℝ} (hs : s < X) (hT : 0 ≤ T) (hd : d ≤ 1) (htAvg : 0 < tAvg)
    (hPre : tPre + tAvg ≤ d * T) (hcap : ⌈daRealLowerBound X T tMax⌉₊ ≤ CMax)
    (slotTime : Fin (daRealSlotCount T d tPre tAvg) →
      Fin (daRealSlotCores X s T d tPre tAvg) → ℝ)
    (hslot : ∀ r j, slotTime r j ≤ tAvg) :
    let hk := daRealSlotCores_pos hs (daRealSlotCount_pos htAvg hPre)
    let TMax := daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daRealSlotCount T d tPre tAvg), slotTime r j)
    tPre + TMax ≤ d * T ∧ d * T ≤ T ∧
      daRealAlgorithm X s CMax T d tMax tPre tAvg TMax =
        some (daRealSlotCores X s T d tPre tAvg) := by
  dsimp only
  have hell : 0 < daRealSlotCount T d tPre tAvg := daRealSlotCount_pos htAvg hPre
  have hk : 0 < daRealSlotCores X s T d tPre tAvg := daRealSlotCores_pos hs hell
  have hcore_le :
      daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daRealSlotCount T d tPre tAvg), slotTime r j) ≤
        (daRealSlotCount T d tPre tAvg : ℝ) * tAvg := by
    let _ : Nonempty (Fin (daRealSlotCores X s T d tPre tAvg)) := Fin.pos_iff_nonempty.mp hk
    rw [daCoreMaxTime, Finset.sup'_le_iff]
    intro j _
    calc
      ∑ r : Fin (daRealSlotCount T d tPre tAvg), slotTime r j ≤
          ∑ _r : Fin (daRealSlotCount T d tPre tAvg), tAvg :=
        Finset.sum_le_sum fun r _ ↦ hslot r j
      _ = (daRealSlotCount T d tPre tAvg : ℝ) * tAvg := by simp
  have ⟨hdur, hdT⟩ := daRealSlotCount_duration_le hT hd htAvg (by linarith : tPre ≤ d * T)
  have hpre_dT :
      tPre + daCoreMaxTime hk (fun j ↦ ∑ r : Fin (daRealSlotCount T d tPre tAvg), slotTime r j) ≤
        d * T := by
    linarith
  refine ⟨hpre_dT, hdT, ?_⟩
  rw [daRealAlgorithm, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hcap h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hell, hpre_dT.trans hdT⟩).elim, daRealSlotCores]

/-- Problem 1 feasibility link for Algorithm 2 (`alg:minimum_cores_practical`) with $c > 0$
preprocessing cores (Lines 1–12): if `D&A_Real` returns `some k` for an assignment
`remAssign : Fin (X - s) → Fin k` of the $\mathcal{X} - s$ remaining queries to $k$ cores (using
$t_{\mathrm{pre}} = \sum_{i=1}^s t_i$ and $t_{\mathrm{avg}} = \frac{c \cdot t_{\mathrm{pre}}}{s}$
from Line 2), then scheduling the $s$ sample queries across the $c$ preprocessing cores and the
remaining queries via `remAssign` yields a feasible `max c k`-core schedule within deadline
$\mathcal{T}$ (and hence a feasible $k$-core schedule whenever $c \le k$). -/
theorem exists_isFeasibleCoreAllocation_of_daRealAlgorithm {X s c CMax : ℕ} (hs : 0 < s)
    (hsX : s < X) (hc : 0 < c) (queryTime : Fin X → ℝ)
    (hq_nonneg : ∀ i : Fin X, 0 ≤ queryTime i) (T d : ℝ) :
    let sampleTime : Fin s → ℝ := fun i ↦ queryTime ⟨i.val, lt_trans i.isLt hsX⟩
    let tMax := sampleMaxTime hs sampleTime
    let tPre := samplePreprocessTime sampleTime
    let tAvg := sampleAvgTime c sampleTime
    let ell := daRealSlotCount T d tPre tAvg
    let k := daRealSlotCores X s T d tPre tAvg
    ∀ (hell : 0 < ell) (remAssign : Fin (X - s) → Fin k),
      daRealAlgorithm X s CMax T d tMax tPre tAvg
        (daCoreMaxTime (daRealSlotCores_pos hsX hell) fun j ↦
          ∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = j),
            queryTime ⟨s + r.val, by omega⟩) = some k →
      (∃ assign : Fin X → Fin (max c k), IsFeasibleCoreAllocation assign queryTime T) ∧
      (c ≤ k → ∃ assign : Fin X → Fin k, IsFeasibleCoreAllocation assign queryTime T) := by
  intro sampleTime tMax tPre tAvg ell k hell remAssign hda
  set hk : 0 < k := daRealSlotCores_pos hsX hell
  set coreTime : Fin k → ℝ := fun j ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = j),
      queryTime ⟨s + r.val, by omega⟩
  have htot : tPre + daCoreMaxTime hk coreTime ≤ T := by
    rw [daRealAlgorithm] at hda
    by_cases h1 : CMax < ⌈daRealLowerBound X T tMax⌉₊
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim] at hda; cases hda
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim] at hda
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim] at hda; cases hda
  let assign : Fin X → Fin (max c k) := fun i ↦
    if _hi : i.val < s then
      ⟨i.val % c, lt_of_lt_of_le (Nat.mod_lt _ hc) (le_max_left _ _)⟩
    else
      ⟨(remAssign ⟨i.val - s, by omega⟩).val,
        lt_of_lt_of_le (remAssign _).isLt (le_max_right _ _)⟩
  have hfeas : IsFeasibleCoreAllocation assign queryTime T := by
    refine (isFeasibleCoreAllocation_def _ _ _).mpr
      ⟨lt_of_lt_of_le hc (le_max_left _ _), fun j ↦ ?_⟩
    rw [sum_filter_split_lt hsX.le queryTime (fun i ↦ assign i = j)]
    have hsample_le :
        (∑ i ∈ Finset.univ.filter
            (fun i : Fin s ↦ assign ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩ = j),
          queryTime ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩) ≤ tPre :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ hq_nonneg ⟨i.val, lt_of_lt_of_le i.isLt hsX.le⟩
    have hrem_le :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = j),
          queryTime ⟨s + r.val, by omega⟩) ≤ daCoreMaxTime hk coreTime := by
      by_cases hjk : j.val < k
      · have hfilt :
            Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = j) =
              Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = ⟨j.val, hjk⟩) := by
          ext r; simp [assign, Fin.ext_iff]
        rw [hfilt]; exact le_daCoreMaxTime hk coreTime ⟨j.val, hjk⟩
      · have hfilt :
            Finset.univ.filter (fun r : Fin (X - s) ↦ assign ⟨s + r.val, by omega⟩ = j) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; have hv := congrArg Fin.val h
          simp only [assign, not_lt.mpr (Nat.le_add_right s r.val), ↓reduceDIte] at hv
          exact hjk (hv ▸ (remAssign _).isLt)
        rw [hfilt, Finset.sum_empty]
        exact (Finset.sum_nonneg fun r _ ↦ hq_nonneg _).trans (le_daCoreMaxTime hk coreTime ⟨0, hk⟩)
    linarith
  refine ⟨⟨assign, hfeas⟩, fun hck ↦ ?_⟩
  have hmax_eq : max c k = k := max_eq_right hck
  obtain ⟨_, hload⟩ := (isFeasibleCoreAllocation_def _ _ _).mp hfeas
  refine ⟨fun i ↦ ⟨(assign i).val, lt_of_lt_of_eq (assign i).isLt hmax_eq⟩,
    (isFeasibleCoreAllocation_def _ _ _).mpr ⟨hk, fun j ↦ ?_⟩⟩
  convert hload ⟨j.val, lt_of_lt_of_eq j.isLt hmax_eq.symm⟩ using 2
  ext i; simp [Fin.ext_iff]

/-- Specialization of `exists_isFeasibleCoreAllocation_of_daRealAlgorithm` to the $c = 1$
serial-preprocessing setting used in Section III.A (line 232) and Section IV.A (line 305): since
$1 \le k$, Algorithm 2 returning `some k` yields a feasible $k$-core schedule completing within
deadline $\mathcal{T}$. -/
theorem exists_isFeasibleCoreAllocation_of_daRealAlgorithm_one {X s CMax : ℕ} (hs : 0 < s)
    (hsX : s < X) (queryTime : Fin X → ℝ) (hq_nonneg : ∀ i : Fin X, 0 ≤ queryTime i)
    (T d : ℝ) :
    let sampleTime : Fin s → ℝ := fun i ↦ queryTime ⟨i.val, lt_trans i.isLt hsX⟩
    let tMax := sampleMaxTime hs sampleTime
    let tPre := samplePreprocessTime sampleTime
    let tAvg := sampleAvgTime 1 sampleTime
    let ell := daRealSlotCount T d tPre tAvg
    let k := daRealSlotCores X s T d tPre tAvg
    ∀ (hell : 0 < ell) (remAssign : Fin (X - s) → Fin k),
      daRealAlgorithm X s CMax T d tMax tPre tAvg
        (daCoreMaxTime (daRealSlotCores_pos hsX hell) fun j ↦
          ∑ r ∈ Finset.univ.filter (fun r : Fin (X - s) ↦ remAssign r = j),
            queryTime ⟨s + r.val, by omega⟩) = some k →
      ∃ assign : Fin X → Fin k, IsFeasibleCoreAllocation assign queryTime T := by
  intro sampleTime tMax tPre tAvg ell k hell remAssign hda
  exact (exists_isFeasibleCoreAllocation_of_daRealAlgorithm hs hsX (by decide : 0 < 1)
    queryTime hq_nonneg T d hell remAssign hda).2
    (Nat.succ_le_of_lt (daRealSlotCores_pos hsX hell))

/-- Section IV.B (line 353): a smaller scaling factor $d_1 \le d_2$ yields a smaller or equal
number of slots $\ell(d_1) \le \ell(d_2)$ in `D&A_Real`. -/
theorem daRealSlotCount_mono_scaling {T d₁ d₂ tPre tAvg : ℝ} (hT : 0 ≤ T) (hd : d₁ ≤ d₂)
    (htAvg : 0 < tAvg) :
    daRealSlotCount T d₁ tPre tAvg ≤ daRealSlotCount T d₂ tPre tAvg := by
  rw [daRealSlotCount, daRealSlotCount]
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (by nlinarith) htAvg.le

/-- Section IV.B (line 353): a lower scaling factor $d_1 \le d_2$ (with $\ell(d_1) \ge 1$) leads
to a smaller number of slots and hence a higher (or equal) number of required cores
$k(d_2) \le k(d_1)$ in `D&A_Real`. -/
theorem daRealSlotCores_anti_scaling {X s : ℕ} {T d₁ d₂ tPre tAvg : ℝ}
    (hs : s ≤ X) (hT : 0 ≤ T) (hd : d₁ ≤ d₂) (htAvg : 0 < tAvg)
    (hell₁ : 0 < daRealSlotCount T d₁ tPre tAvg) :
    daRealSlotCores X s T d₂ tPre tAvg ≤ daRealSlotCores X s T d₁ tPre tAvg := by
  rw [daRealSlotCores, daRealSlotCores, daSlotCores, daSlotCores]
  apply Nat.ceil_mono
  have hle : (daRealSlotCount T d₁ tPre tAvg : ℝ) ≤ (daRealSlotCount T d₂ tPre tAvg : ℝ) :=
    Nat.cast_le.mpr (daRealSlotCount_mono_scaling hT hd htAvg)
  have hXs : 0 ≤ (X : ℝ) - (s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hs)
  exact div_le_div_of_nonneg_left hXs (Nat.cast_pos.mpr hell₁) hle

end Papers.arxiv_2407_00068
