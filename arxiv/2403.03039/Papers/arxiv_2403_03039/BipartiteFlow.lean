module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid optimization framework for the General Continuous Energy-Constrained
   Scheduling Problem", arXiv:2403.03039 (v1), https://arxiv.org/abs/2403.03039v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2403_03039.SubproblemLP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Max-Flow Relaxation for GCECSP Event-Order Evaluation

This module formalizes the fixed-time interval grid, the bipartite maximum-flow relaxation with
mandatory lower-bound arc adjustments, weak max-flow/min-cut duality, saturating-flow
characterizations, pre-flow shortage lower-bound soundness, and zero-penalty necessity for feasible
continuous schedules for the General Continuous Energy-Constrained Scheduling Problem (GCECSP)
studied by Brouwer, van den Akker, and Hoogeveen (`arXiv:2403.03039v1`) under standard Lean axioms.

## Main declarations

- `fixedEventOrder`, `strictMono_posOf_fixedEventOrder`, `fixedEventOrder_unique`: canonical
  position-sorted enumeration of all `n * (k - 1)` fixed-time jump events in an `EventOrder`.
- `timedIntervalLeft`, `timedIntervalRight`, `timedInterval`: the `n * (k - 1) - 1` interior timed
  intervals between consecutive fixed-time jump events.
- `horizonDeadline`, `fixedGridPoint`, `fixedHorizonIntervalLeft`, `fixedHorizonIntervalRight`,
  `fixedHorizonIntervalDuration`, `fixedHorizonInterval`, `HasMonotoneFixedGrid`,
  `HasMonotoneFixedGrid.of_followsEventOrder`, `pairwise_disjoint_fixedHorizonInterval`,
  `iUnion_fixedHorizonInterval_eq_Ico`: full `n * (k - 1) + 1`-interval horizon partition from `0`
  to `horizonDeadline`.
- `JobOverlapsFixedInterval`, `JobSpansFixedInterval`,
  `JobSpansFixedInterval.jobOverlapsFixedInterval`, `mandatoryLowerEnergy`, `rawSourceJobCap`,
  `rawIntervalSinkCap`, `sourceJobCap`, `clampedJobShortage`, `intervalSinkCap`,
  `clampedIntervalShortage`, `jobIntervalCap`: bipartite arc capacities after mandatory lower-bound
  reductions and pre-flow clamping shortages.
- `IsValidBipartiteFlow`, `bipartiteFlowValue`, `maxBipartiteFlow`, `bipartiteCutCap`,
  `maxBipartiteFlow_le_cut`, `maxBipartiteFlow_eq_of_saturating`, `bipartiteFlowShortage`,
  `bipartiteFlowPenalty`: genuine bipartite flow optimization problem, weak max-flow/min-cut bound,
  saturating-flow characterization, and total flow-based penalty estimator.
- `clampedJobShortage_le_sum_sMinus`, `bipartiteFlowPenalty_eq_zero_of_feasibleSchedule`,
  `not_exists_feasibleSchedule_of_bipartiteFlowPenalty_pos`: lower-bound soundness of pre-flow job
  shortages and zero-penalty necessity for continuous schedule feasibility.

## Source correspondence

- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-model}`:
  `fixedEventOrder`, `timedIntervalLeft`, `timedIntervalRight`, and `timedInterval`.
- `gcecsp-paper.tex`, `\label{sec:gcecsp-sub-eval-order}`:
  `fixedGridPoint`, `fixedHorizonInterval`, `JobOverlapsFixedInterval`, `JobSpansFixedInterval`,
  `mandatoryLowerEnergy`, `sourceJobCap`, `clampedJobShortage`, `intervalSinkCap`,
  `clampedIntervalShortage`, `jobIntervalCap`, `IsValidBipartiteFlow`, `maxBipartiteFlow`,
  `bipartiteFlowShortage`, `bipartiteFlowPenalty`, `clampedJobShortage_le_sum_sMinus`, and
  `bipartiteFlowPenalty_eq_zero_of_feasibleSchedule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03039

open scoped Function

private lemma mul_sub_le_setIntegral_Ico_flow {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hlo : ∀ t ∈ Set.Ico a b, c ≤ f t) :
    (b - a) * c ≤ ∫ t in Set.Ico a b, f t := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hfin (by simp))
    hf measurableSet_Ico hlo
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab] at hm

private lemma setIntegral_Ico_le_mul_sub_flow {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ico a b)) (hhi : ∀ t ∈ Set.Ico a b, f t ≤ c) :
    (∫ t in Set.Ico a b, f t) ≤ (b - a) * c := by
  have hfin : MeasureTheory.volume (Set.Ico a b) ≠ ⊤ := by simp [Real.volume_Ico]
  have hm := MeasureTheory.setIntegral_mono_on hf (MeasureTheory.integrableOn_const hfin (by simp))
    measurableSet_Ico hhi
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab] at hm

private lemma biUnion_Ico_fin_flow {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : Monotone u) :
    ∀ d : ℕ, (hd : d ≤ m) →
      (⋃ (r : Fin m) (_ : r.1 < d), Set.Ico (u ⟨r.1, by omega⟩) (u ⟨r.1 + 1, by omega⟩)) =
        Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩)
  | 0, _ => by simp
  | d + 1, hd => by
    ext t; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨r, hr, ht⟩ ↦ ?_, fun ⟨ht₀, htd⟩ ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := by
          rw [← biUnion_Ico_fin_flow u hu d (by omega)]; exact Set.mem_iUnion₂.mpr ⟨r, hlt, ht⟩
        exact ⟨hmem.1, hmem.2.trans_le (hu (by change d ≤ d + 1; omega))⟩
      · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact ⟨(hu (by change 0 ≤ r.1; omega)).trans ht.1, hfin ▸ ht.2⟩
    · by_cases hmid : t < u ⟨d, by omega⟩
      · have hmem : t ∈ Set.Ico (u ⟨0, by omega⟩) (u ⟨d, by omega⟩) := ⟨ht₀, hmid⟩
        rw [← biUnion_Ico_fin_flow u hu d (by omega)] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, htr⟩; exact ⟨r, Nat.lt_succ_of_lt hr, htr⟩
      · exact ⟨⟨d, by omega⟩, Nat.lt_succ_self d, ⟨not_lt.mp hmid, htd⟩⟩

private lemma sum_range_sub_aux (u : ℕ → ℝ) (a : ℕ) :
    ∀ d : ℕ, (∑ k ∈ Finset.range d, (u (a + k + 1) - u (a + k))) = u (a + d) - u a
  | 0 => by simp
  | d + 1 => by
    have h : a + (d + 1) = a + d + 1 := by omega
    rw [Finset.sum_range_succ, sum_range_sub_aux u a d, h]
    ring

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (g : α → ℝ) :
    0 ≤ s.fold max 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => simp [le_max_of_le_right ih]

private lemma le_fold_max_zero {α : Type*} {s : Finset α} {g : α → ℝ} {a : α}
    (ha : a ∈ s) : g a ≤ s.fold max 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert x s _ ih =>
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · simp
    · simp [le_max_of_le_right (ih hmem)]

/-! ### Sorted Fixed-Time Events, Interior Timed Intervals, and Horizon Grid -/

/-- Unique order-preserving bijection `Fin (n * (k - 1)) ≃ Fin n × Fin (k - 1)` enumerating all
fixed-time jump events `.jump j m` in strictly increasing order of `posOf ord (.jump j m)`. -/
def fixedEventOrder {n k : ℕ} (ord : EventOrder n k) :
    Fin (n * (k - 1)) ≃ Fin n × Fin (k - 1) :=
  (Tuple.sort (fun i : Fin (n * (k - 1)) ↦
    posOf ord (.jump (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))).trans
    finProdFinEquiv.symm

/-- Positions of `fixedEventOrder ord` inside `ord` are strictly increasing. -/
theorem strictMono_posOf_fixedEventOrder {n k : ℕ} (ord : EventOrder n k) :
    StrictMono (fun a : Fin (n * (k - 1)) ↦
      posOf ord (.jump (fixedEventOrder ord a).1 (fixedEventOrder ord a).2)) := by
  let f : Fin (n * (k - 1)) → Fin (2 * n + n * (k - 1)) := fun i ↦
    posOf ord (.jump (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  have hjump_inj : Function.Injective
      (fun p : Fin n × Fin (k - 1) ↦ Event.jump (n := n) (k := k) p.1 p.2) := by
    rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ h; cases h; rfl
  exact (Tuple.monotone_sort f).strictMono_of_injective <|
    ((posOf_injective ord).comp (hjump_inj.comp finProdFinEquiv.symm.injective)).comp
      (Tuple.sort f).injective

@[simp] theorem posOf_fixedEventOrder_lt_iff {n k : ℕ} (ord : EventOrder n k)
    {a b : Fin (n * (k - 1))} :
    posOf ord (.jump (fixedEventOrder ord a).1 (fixedEventOrder ord a).2) <
      posOf ord (.jump (fixedEventOrder ord b).1 (fixedEventOrder ord b).2) ↔ a < b :=
  (strictMono_posOf_fixedEventOrder ord).lt_iff_lt

@[simp] theorem posOf_fixedEventOrder_le_iff {n k : ℕ} (ord : EventOrder n k)
    {a b : Fin (n * (k - 1))} :
    posOf ord (.jump (fixedEventOrder ord a).1 (fixedEventOrder ord a).2) ≤
      posOf ord (.jump (fixedEventOrder ord b).1 (fixedEventOrder ord b).2) ↔ a ≤ b :=
  (strictMono_posOf_fixedEventOrder ord).le_iff_le

/-- Uniqueness of `fixedEventOrder ord` among order-preserving bijections to
`Fin n × Fin (k - 1)`. -/
theorem fixedEventOrder_unique {n k : ℕ} (ord : EventOrder n k)
    (e : Fin (n * (k - 1)) ≃ Fin n × Fin (k - 1))
    (hmono : StrictMono (fun a : Fin (n * (k - 1)) ↦
      posOf ord (.jump (e a).1 (e a).2))) :
    e = fixedEventOrder ord := by
  let g : Fin (n * (k - 1)) ≃ Fin (n * (k - 1)) := e.trans (fixedEventOrder ord).symm
  have hg : StrictMono g := fun a b hab ↦ by
    rw [← posOf_fixedEventOrder_lt_iff ord]
    change posOf ord (.jump (fixedEventOrder ord ((fixedEventOrder ord).symm (e a))).1
        (fixedEventOrder ord ((fixedEventOrder ord).symm (e a))).2) <
      posOf ord (.jump (fixedEventOrder ord ((fixedEventOrder ord).symm (e b))).1
        (fixedEventOrder ord ((fixedEventOrder ord).symm (e b))).2)
    simpa using hmono hab
  have hiso : hg.orderIsoOfSurjective g g.surjective = OrderIso.refl (Fin (n * (k - 1))) :=
    Subsingleton.elim _ _
  ext a : 1
  have ha : (fixedEventOrder ord).symm (e a) = a := congr($hiso a)
  exact ((fixedEventOrder ord).apply_symm_apply (e a)).symm.trans
    (congrArg (fixedEventOrder ord) ha)

/-- Left endpoint of the `q`-th interior timed interval between consecutive fixed-time jump
events. -/
def timedIntervalLeft {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : ℝ :=
  cost.jumpPoint (fixedEventOrder ord ⟨q.1, by omega⟩).1 (fixedEventOrder ord ⟨q.1, by omega⟩).2

/-- Right endpoint of the `q`-th interior timed interval between consecutive fixed-time jump
events. -/
def timedIntervalRight {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : ℝ :=
  cost.jumpPoint (fixedEventOrder ord ⟨q.1 + 1, by omega⟩).1
    (fixedEventOrder ord ⟨q.1 + 1, by omega⟩).2

/-- Half-open `q`-th interior timed interval `[t_{F_q}, t_{F_{q+1}})` between consecutive
fixed-time jump events (`n * (k - 1) - 1` intervals in total). -/
def timedInterval {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : Set ℝ :=
  Set.Ico (timedIntervalLeft cost ord q) (timedIntervalRight cost ord q)

theorem timedIntervalLeft_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : timedIntervalLeft cost ord q =
      cost.jumpPoint (fixedEventOrder ord ⟨q.1, by omega⟩).1
        (fixedEventOrder ord ⟨q.1, by omega⟩).2 := by rfl

theorem timedIntervalRight_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : timedIntervalRight cost ord q =
      cost.jumpPoint (fixedEventOrder ord ⟨q.1 + 1, by omega⟩).1
        (fixedEventOrder ord ⟨q.1 + 1, by omega⟩).2 := by rfl

theorem timedInterval_def {n k : ℕ} (cost : StepwiseCostParams n k) (ord : EventOrder n k)
    (q : Fin (n * (k - 1) - 1)) : timedInterval cost ord q =
      Set.Ico (timedIntervalLeft cost ord q) (timedIntervalRight cost ord q) := by rfl

/-- Measurability of every interior `timedInterval`. -/
theorem measurableSet_timedInterval {n k : ℕ} (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) - 1)) :
    MeasurableSet (timedInterval cost ord q) := measurableSet_Ico

/-- Nonnegative scheduling horizon upper bound `\max(0, \max_j \bar{d}_j)`. -/
def horizonDeadline {n : ℕ} (inst : GCECSPInstance n) : ℝ :=
  Finset.univ.fold max 0 inst.deadline

theorem horizonDeadline_def {n : ℕ} (inst : GCECSPInstance n) :
    horizonDeadline inst = Finset.univ.fold max 0 inst.deadline := by rfl

/-- `horizonDeadline inst` is always nonnegative. -/
theorem horizonDeadline_nonneg {n : ℕ} (inst : GCECSPInstance n) : 0 ≤ horizonDeadline inst :=
  fold_max_zero_nonneg Finset.univ inst.deadline

/-- Every job's deadline is bounded above by `horizonDeadline inst`. -/
theorem deadline_le_horizonDeadline {n : ℕ} (inst : GCECSPInstance n) (j : Fin n) :
    inst.deadline j ≤ horizonDeadline inst :=
  le_fold_max_zero (Finset.mem_univ j)

/-- Grid points `0 = \mathcal{F}_0, \mathcal{F}_1, \dots, \mathcal{F}_{n(k-1)},
\mathcal{F}_{n(k-1)+1} = horizonDeadline` partitioning the scheduling horizon by fixed-time
events. -/
def fixedGridPoint {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (a : Fin (n * (k - 1) + 2)) : ℝ :=
  if _ : a.1 = 0 then 0
  else if ha : a.1 - 1 < n * (k - 1) then
    cost.jumpPoint (fixedEventOrder ord ⟨a.1 - 1, ha⟩).1 (fixedEventOrder ord ⟨a.1 - 1, ha⟩).2
  else horizonDeadline inst

@[simp] theorem fixedGridPoint_zero {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    fixedGridPoint inst cost ord 0 = 0 := by
  simp [fixedGridPoint]

theorem fixedGridPoint_mk_zero {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    fixedGridPoint inst cost ord ⟨0, by omega⟩ = 0 :=
  fixedGridPoint_zero inst cost ord

@[simp] theorem fixedGridPoint_succ_jump {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (i : Fin (n * (k - 1))) :
    fixedGridPoint inst cost ord ⟨i.1 + 1, by omega⟩ =
      cost.jumpPoint (fixedEventOrder ord i).1 (fixedEventOrder ord i).2 := by
  have hne : i.1 + 1 ≠ 0 := by omega
  have hlt : (i.1 + 1) - 1 < n * (k - 1) := by omega
  simp only [fixedGridPoint, hne, ↓reduceDIte, hlt]
  rfl

@[simp] theorem fixedGridPoint_last {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    fixedGridPoint inst cost ord ⟨n * (k - 1) + 1, by omega⟩ = horizonDeadline inst := by
  simp [fixedGridPoint]

/-- Left endpoint of the `q`-th fixed-horizon interval (`n * (k - 1) + 1` intervals in total). -/
def fixedHorizonIntervalLeft {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  fixedGridPoint inst cost ord ⟨q.1, by omega⟩

/-- Right endpoint of the `q`-th fixed-horizon interval. -/
def fixedHorizonIntervalRight {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  fixedGridPoint inst cost ord ⟨q.1 + 1, by omega⟩

/-- Duration `\mathcal{F}_{q+1} - \mathcal{F}_q` of the `q`-th fixed-horizon interval. -/
def fixedHorizonIntervalDuration {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  fixedHorizonIntervalRight inst cost ord q - fixedHorizonIntervalLeft inst cost ord q

/-- Half-open `q`-th fixed-horizon interval `[\mathcal{F}_q, \mathcal{F}_{q+1})`. -/
def fixedHorizonInterval {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : Set ℝ :=
  Set.Ico (fixedHorizonIntervalLeft inst cost ord q) (fixedHorizonIntervalRight inst cost ord q)

theorem fixedHorizonIntervalLeft_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    fixedHorizonIntervalLeft inst cost ord q =
      fixedGridPoint inst cost ord ⟨q.1, by omega⟩ := by rfl

theorem fixedHorizonIntervalRight_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    fixedHorizonIntervalRight inst cost ord q =
      fixedGridPoint inst cost ord ⟨q.1 + 1, by omega⟩ := by rfl

theorem fixedHorizonIntervalDuration_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    fixedHorizonIntervalDuration inst cost ord q =
      fixedHorizonIntervalRight inst cost ord q - fixedHorizonIntervalLeft inst cost ord q := by rfl

theorem fixedHorizonInterval_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    fixedHorizonInterval inst cost ord q =
      Set.Ico (fixedHorizonIntervalLeft inst cost ord q)
        (fixedHorizonIntervalRight inst cost ord q) := by rfl

/-- Measurability of every `fixedHorizonInterval`. -/
theorem measurableSet_fixedHorizonInterval {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    MeasurableSet (fixedHorizonInterval inst cost ord q) := measurableSet_Ico

/-- Interior horizon intervals `q + 1` coincide with `timedInterval cost ord q`. -/
theorem fixedHorizonInterval_succ_eq_timedInterval {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (q : Fin (n * (k - 1) - 1)) :
    fixedHorizonInterval inst cost ord ⟨q.1 + 1, by have := q.2; omega⟩ =
      timedInterval cost ord q := by
  have hq := q.2
  let i₀ : Fin (n * (k - 1)) := ⟨q.1, by omega⟩
  let i₁ : Fin (n * (k - 1)) := ⟨q.1 + 1, by omega⟩
  have hi₀ : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
      ⟨i₀.1 + 1, by dsimp [i₀]; omega⟩ := rfl
  have hi₁ : (⟨q.1 + 1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
      ⟨i₁.1 + 1, by dsimp [i₁]; omega⟩ := rfl
  rw [fixedHorizonInterval_def, fixedHorizonIntervalLeft_def, fixedHorizonIntervalRight_def,
    hi₀, hi₁, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump, timedInterval_def,
    timedIntervalLeft_def, timedIntervalRight_def]

/-- Monotonicity of the horizon fixed-time grid `0 ≤ \mathcal{F}_1 ≤ \dots ≤ horizonDeadline`. -/
def HasMonotoneFixedGrid {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) : Prop :=
  Monotone (fixedGridPoint inst cost ord)

theorem hasMonotoneFixedGrid_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) :
    HasMonotoneFixedGrid inst cost ord = Monotone (fixedGridPoint inst cost ord) := by rfl

@[simp, grind =] theorem hasMonotoneFixedGrid_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} :
    HasMonotoneFixedGrid inst cost ord ↔ Monotone (fixedGridPoint inst cost ord) := Iff.rfl

/-- Adjacent grid monotonicity characterization of `HasMonotoneFixedGrid`. -/
theorem hasMonotoneFixedGrid_iff_adjacent {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} :
    HasMonotoneFixedGrid inst cost ord ↔ ∀ q : Fin (n * (k - 1) + 1),
      fixedHorizonIntervalLeft inst cost ord q ≤ fixedHorizonIntervalRight inst cost ord q := by
  refine ⟨fun h q ↦ h (by change q.1 ≤ q.1 + 1; omega), fun hadj ↦ ?_⟩
  have hstep : ∀ (a d : ℕ) (hbd : a + d < n * (k - 1) + 2),
      fixedGridPoint inst cost ord ⟨a, by omega⟩ ≤ fixedGridPoint inst cost ord ⟨a + d, hbd⟩ := by
    intro a d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hbd; exact (ih (by omega)).trans (hadj ⟨a + d, by omega⟩)
  intro a b hab
  have hle := hstep a.1 (b.1 - a.1) (by omega)
  have hb : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (n * (k - 1) + 2)) = b :=
    Fin.ext (by dsimp only; omega)
  rwa [hb] at hle

/-- Under `HasMonotoneFixedGrid`, every `fixedHorizonIntervalLeft ≤ fixedHorizonIntervalRight`. -/
theorem HasMonotoneFixedGrid.left_le_right {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) (q : Fin (n * (k - 1) + 1)) :
    fixedHorizonIntervalLeft inst cost ord q ≤ fixedHorizonIntervalRight inst cost ord q :=
  hgrid (by change q.1 ≤ q.1 + 1; omega)

/-- Under `HasMonotoneFixedGrid`, every `fixedHorizonIntervalDuration` is nonnegative. -/
theorem HasMonotoneFixedGrid.duration_nonneg {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) (q : Fin (n * (k - 1) + 1)) :
    0 ≤ fixedHorizonIntervalDuration inst cost ord q :=
  sub_nonneg.mpr (hgrid.left_le_right q)

/-- Any schedule following `ord` on a well-formed instance with well-formed cost parameters
automatically induces a monotone fixed-time grid. -/
theorem HasMonotoneFixedGrid.of_followsEventOrder {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hwf : IsWellFormed inst) (hwfc : IsWellFormedCost inst cost)
    (_hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S) :
    HasMonotoneFixedGrid inst cost ord := by
  rw [hasMonotoneFixedGrid_iff_adjacent]
  rw [isWellFormedCost_iff] at hwfc
  rcases hwfc with ⟨_, _, _, hjump_win⟩
  intro q
  rw [fixedHorizonIntervalLeft_def, fixedHorizonIntervalRight_def]
  rcases Nat.eq_zero_or_pos (n * (k - 1)) with hzero | hpos
  · have hq0 : q.1 = 0 := by omega
    have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) = ⟨0, by omega⟩ := Fin.ext hq0
    have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) = ⟨n * (k - 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hl, hr, fixedGridPoint_mk_zero, fixedGridPoint_last]
    exact horizonDeadline_nonneg inst
  · by_cases hq0 : q.1 = 0
    · have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) = ⟨0, by omega⟩ := Fin.ext hq0
      have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
          ⟨(⟨0, hpos⟩ : Fin (n * (k - 1))).1 + 1, by dsimp only; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hl, hr, fixedGridPoint_mk_zero, fixedGridPoint_succ_jump]
      let p := fixedEventOrder ord ⟨0, hpos⟩
      have hdiv_pos := div_pos (hwf.energyReq_pos p.1) (hwf.upperRate_pos p.1)
      linarith [hwf.releaseTime_nonneg p.1, (hjump_win p.1 p.2).1]
    · by_cases hqlt : q.1 < n * (k - 1)
      · have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) =
            ⟨(⟨q.1 - 1, by omega⟩ : Fin (n * (k - 1))).1 + 1, by dsimp only; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
            ⟨(⟨q.1, hqlt⟩ : Fin (n * (k - 1))).1 + 1, by dsimp only; omega⟩ := rfl
        rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_succ_jump]
        have hpos_lt : posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
              (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) <
            posOf ord (.jump (fixedEventOrder ord ⟨q.1, hqlt⟩).1
              (fixedEventOrder ord ⟨q.1, hqlt⟩).2) :=
          (posOf_fixedEventOrder_lt_iff ord).mpr (Fin.mk_lt_mk.mpr (by omega))
        simpa using (followsEventOrder_iff.mp hord) _ _ hpos_lt
      · have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) =
            ⟨(⟨n * (k - 1) - 1, by omega⟩ : Fin (n * (k - 1))).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; have := q.2; omega)
        have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) = ⟨n * (k - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hl, hr, fixedGridPoint_succ_jump, fixedGridPoint_last]
        let p := fixedEventOrder ord ⟨n * (k - 1) - 1, by omega⟩
        exact (hjump_win p.1 p.2).2.le.trans (deadline_le_horizonDeadline inst p.1)

/-- Under `HasMonotoneFixedGrid`, distinct fixed-horizon intervals are pairwise disjoint. -/
theorem pairwise_disjoint_fixedHorizonInterval {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) :
    Pairwise (Disjoint on fixedHorizonInterval inst cost ord) := by
  intro q₁ q₂ hne
  change Disjoint (fixedHorizonInterval inst cost ord q₁) (fixedHorizonInterval inst cost ord q₂)
  rw [Set.disjoint_iff]; intro t ⟨ht₁, ht₂⟩
  rw [fixedHorizonInterval_def, fixedHorizonIntervalLeft_def, fixedHorizonIntervalRight_def,
    Set.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hm : fixedGridPoint inst cost ord ⟨q₁.1 + 1, by omega⟩ ≤
        fixedGridPoint inst cost ord ⟨q₂.1, by omega⟩ :=
      hgrid (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    linarith [ht₁.2, ht₂.1, hm]
  · have hm : fixedGridPoint inst cost ord ⟨q₂.1 + 1, by omega⟩ ≤
        fixedGridPoint inst cost ord ⟨q₁.1, by omega⟩ :=
      hgrid (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    linarith [ht₂.2, ht₁.1, hm]

/-- Under `HasMonotoneFixedGrid`, the union of all `n * (k - 1) + 1` fixed-horizon intervals equals
`Set.Ico 0 (horizonDeadline inst)`. -/
theorem iUnion_fixedHorizonInterval_eq_Ico {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) :
    (⋃ q : Fin (n * (k - 1) + 1), fixedHorizonInterval inst cost ord q) =
      Set.Ico 0 (horizonDeadline inst) := by
  let m := n * (k - 1) + 1
  have hiu := biUnion_Ico_fin_flow (fixedGridPoint inst cost ord) hgrid m le_rfl
  rw [fixedGridPoint_mk_zero, fixedGridPoint_last] at hiu
  ext t; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hmem : t ∈ ⋃ (q' : Fin m) (_ : q'.1 < m),
        Set.Ico (fixedGridPoint inst cost ord ⟨q'.1, by omega⟩)
          (fixedGridPoint inst cost ord ⟨q'.1 + 1, by omega⟩) :=
      Set.mem_iUnion₂.mpr ⟨q, q.2, hq⟩
    rwa [hiu] at hmem
  · rw [← hiu] at ht
    rcases Set.mem_iUnion₂.mp ht with ⟨q, _, hq⟩
    exact ⟨q, hq⟩

/-! ### Bipartite Network Capacities, Mandatory Lower-Bound Adjustment, and Max Flow -/

/-- Combinatorial overlap predicate indicating whether job `j` can be active in fixed-horizon
interval `q`: `.start j` precedes the right jump event of `q` (when `q.1 < n * (k - 1)`) and
`.completion j` follows the left jump event of `q` (when `0 < q.1`). -/
def JobOverlapsFixedInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : Prop :=
  (∀ hq : q.1 < n * (k - 1),
    posOf ord (.start j) <
      posOf ord (.jump (fixedEventOrder ord ⟨q.1, hq⟩).1 (fixedEventOrder ord ⟨q.1, hq⟩).2)) ∧
  (∀ _ : 0 < q.1,
    posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
        (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) <
      posOf ord (.completion j))

theorem jobOverlapsFixedInterval_def {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : JobOverlapsFixedInterval ord j q =
      ((∀ hq : q.1 < n * (k - 1),
        posOf ord (.start j) <
          posOf ord (.jump (fixedEventOrder ord ⟨q.1, hq⟩).1 (fixedEventOrder ord ⟨q.1, hq⟩).2)) ∧
      (∀ _ : 0 < q.1,
        posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
            (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) <
          posOf ord (.completion j))) := by rfl

/-- Decidability of `JobOverlapsFixedInterval`. -/
instance instDecidableJobOverlapsFixedInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : Decidable (JobOverlapsFixedInterval ord j q) := by
  rw [jobOverlapsFixedInterval_def]
  exact inferInstance

/-- Combinatorial spanning predicate indicating whether interior fixed-horizon interval `q`
(`0 < q.1` and `q.1 < n * (k - 1)`) lies strictly inside job `j`'s processing window in `ord`, so
neither `.start j` nor `.completion j` occurs in `q`. -/
def JobSpansFixedInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : Prop :=
  ∃ (_ : 0 < q.1) (hq1 : q.1 < n * (k - 1)),
    posOf ord (.start j) <
      posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
        (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) ∧
    posOf ord (.jump (fixedEventOrder ord ⟨q.1, hq1⟩).1 (fixedEventOrder ord ⟨q.1, hq1⟩).2) <
      posOf ord (.completion j)

theorem jobSpansFixedInterval_def {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : JobSpansFixedInterval ord j q =
      (∃ (_ : 0 < q.1) (hq1 : q.1 < n * (k - 1)),
        posOf ord (.start j) <
          posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
            (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) ∧
        posOf ord (.jump (fixedEventOrder ord ⟨q.1, hq1⟩).1 (fixedEventOrder ord ⟨q.1, hq1⟩).2) <
          posOf ord (.completion j)) := by rfl

/-- Decidability of `JobSpansFixedInterval`. -/
instance instDecidableJobSpansFixedInterval {n k : ℕ} (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : Decidable (JobSpansFixedInterval ord j q) := by
  rw [jobSpansFixedInterval_def]
  exact inferInstance

/-- Every fixed-horizon interval spanned by job `j` is overlapped by job `j`. -/
theorem JobSpansFixedInterval.jobOverlapsFixedInterval {n k : ℕ} {ord : EventOrder n k}
    {j : Fin n} {q : Fin (n * (k - 1) + 1)} (hspan : JobSpansFixedInterval ord j q) :
    JobOverlapsFixedInterval ord j q := by
  rcases hspan with ⟨hq0, hq1, hs, hc⟩
  have hmid : posOf ord (.jump (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).1
        (fixedEventOrder ord ⟨q.1 - 1, by omega⟩).2) <
      posOf ord (.jump (fixedEventOrder ord ⟨q.1, hq1⟩).1 (fixedEventOrder ord ⟨q.1, hq1⟩).2) :=
    (posOf_fixedEventOrder_lt_iff ord).mpr (by change q.1 - 1 < q.1; omega)
  exact ⟨fun _ ↦ hs.trans hmid, fun _ ↦ hmid.trans hc⟩

/-- Mandatory minimum resource `(\mathcal{F}_{q+1} - \mathcal{F}_q) P_j^-` guaranteed to be
consumed by job `j` on interior interval `q` whenever `JobSpansFixedInterval ord j q` holds. -/
def mandatoryLowerEnergy {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  if JobSpansFixedInterval ord j q then
    fixedHorizonIntervalDuration inst cost ord q * inst.lowerRate j
  else 0

theorem mandatoryLowerEnergy_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (j : Fin n)
    (q : Fin (n * (k - 1) + 1)) : mandatoryLowerEnergy inst cost ord j q =
      if JobSpansFixedInterval ord j q then
        fixedHorizonIntervalDuration inst cost ord q * inst.lowerRate j
      else 0 := by rfl

/-- Unclamped residual source-to-job capacity `E_j - \sum_q mandatoryLowerEnergy_{j, q}`. -/
def rawSourceJobCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) : ℝ :=
  inst.energyReq j - ∑ q : Fin (n * (k - 1) + 1), mandatoryLowerEnergy inst cost ord j q

theorem rawSourceJobCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) : rawSourceJobCap inst cost ord j =
      inst.energyReq j -
        ∑ q : Fin (n * (k - 1) + 1), mandatoryLowerEnergy inst cost ord j q := by rfl

/-- Unclamped residual interval-to-sink capacity
`(\mathcal{F}_{q+1} - \mathcal{F}_q) P - \sum_j mandatoryLowerEnergy_{j, q}`. -/
def rawIntervalSinkCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  fixedHorizonIntervalDuration inst cost ord q * inst.capacity -
    ∑ j : Fin n, mandatoryLowerEnergy inst cost ord j q

theorem rawIntervalSinkCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : rawIntervalSinkCap inst cost ord q =
      fixedHorizonIntervalDuration inst cost ord q * inst.capacity -
        ∑ j : Fin n, mandatoryLowerEnergy inst cost ord j q := by rfl

/-- Clamped nonnegative source-to-job arc capacity `\max(0, rawSourceJobCap_j)`. -/
def sourceJobCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) : ℝ :=
  max 0 (rawSourceJobCap inst cost ord j)

theorem sourceJobCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) :
    sourceJobCap inst cost ord j = max 0 (rawSourceJobCap inst cost ord j) := by rfl

/-- Pre-flow lower-bound violation `\sum_j \max(0, -rawSourceJobCap_j)` accumulated when mandatory
lower-bound assignments exceed job energy requirements. -/
def clampedJobShortage {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) : ℝ :=
  ∑ j : Fin n, max 0 (-rawSourceJobCap inst cost ord j)

theorem clampedJobShortage_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) :
    clampedJobShortage inst cost ord =
      ∑ j : Fin n, max 0 (-rawSourceJobCap inst cost ord j) := by rfl

/-- Clamped nonnegative interval-to-sink arc capacity `\max(0, rawIntervalSinkCap_q)`. -/
def intervalSinkCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  max 0 (rawIntervalSinkCap inst cost ord q)

theorem intervalSinkCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (q : Fin (n * (k - 1) + 1)) :
    intervalSinkCap inst cost ord q = max 0 (rawIntervalSinkCap inst cost ord q) := by rfl

/-- Pre-flow interval availability shortage `\sum_q \max(0, -rawIntervalSinkCap_q)` accumulated
when mandatory lower-bound assignments exceed interval resource capacity. -/
def clampedIntervalShortage {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) : ℝ :=
  ∑ q : Fin (n * (k - 1) + 1), max 0 (-rawIntervalSinkCap inst cost ord q)

theorem clampedIntervalShortage_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    clampedIntervalShortage inst cost ord =
      ∑ q : Fin (n * (k - 1) + 1), max 0 (-rawIntervalSinkCap inst cost ord q) := by rfl

/-- Residual job-to-interval arc capacity: `dur(q) * (P_j^+ - P_j^-)` when `j` spans `q`,
`dur(q) * P_j^+` when `j` overlaps `q` without spanning `q`, and `0` otherwise. -/
def jobIntervalCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) (q : Fin (n * (k - 1) + 1)) : ℝ :=
  if JobSpansFixedInterval ord j q then
    fixedHorizonIntervalDuration inst cost ord q * (inst.upperRate j - inst.lowerRate j)
  else if JobOverlapsFixedInterval ord j q then
    fixedHorizonIntervalDuration inst cost ord q * inst.upperRate j
  else 0

theorem jobIntervalCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (j : Fin n) (q : Fin (n * (k - 1) + 1)) :
    jobIntervalCap inst cost ord j q =
      if JobSpansFixedInterval ord j q then
        fixedHorizonIntervalDuration inst cost ord q * (inst.upperRate j - inst.lowerRate j)
      else if JobOverlapsFixedInterval ord j q then
        fixedHorizonIntervalDuration inst cost ord q * inst.upperRate j
      else 0 := by rfl

/-- Feasibility of a bipartite arc-flow assignment `f : Fin n → Fin (n * (k - 1) + 1) → ℝ` in the
source-job-interval-sink network. -/
def IsValidBipartiteFlow {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (f : Fin n → Fin (n * (k - 1) + 1) → ℝ) : Prop :=
  (∀ j q, 0 ≤ f j q) ∧
  (∀ j q, f j q ≤ jobIntervalCap inst cost ord j q) ∧
  (∀ j, (∑ q, f j q) ≤ sourceJobCap inst cost ord j) ∧
  (∀ q, (∑ j, f j q) ≤ intervalSinkCap inst cost ord q)

theorem isValidBipartiteFlow_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (f : Fin n → Fin (n * (k - 1) + 1) → ℝ) :
    IsValidBipartiteFlow inst cost ord f =
      ((∀ j q, 0 ≤ f j q) ∧
      (∀ j q, f j q ≤ jobIntervalCap inst cost ord j q) ∧
      (∀ j, (∑ q, f j q) ≤ sourceJobCap inst cost ord j) ∧
      (∀ q, (∑ j, f j q) ≤ intervalSinkCap inst cost ord q)) := by rfl

@[simp, grind =] theorem isValidBipartiteFlow_iff {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {f : Fin n → Fin (n * (k - 1) + 1) → ℝ} :
    IsValidBipartiteFlow inst cost ord f ↔
      (∀ j q, 0 ≤ f j q) ∧
      (∀ j q, f j q ≤ jobIntervalCap inst cost ord j q) ∧
      (∀ j, (∑ q, f j q) ≤ sourceJobCap inst cost ord j) ∧
      (∀ q, (∑ j, f j q) ≤ intervalSinkCap inst cost ord q) := Iff.rfl

/-- Total flow value `\sum_j \sum_q f_{j, q}` sent from source to sink. -/
def bipartiteFlowValue {n k : ℕ} (f : Fin n → Fin (n * (k - 1) + 1) → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ q : Fin (n * (k - 1) + 1), f j q

theorem bipartiteFlowValue_def {n k : ℕ} (f : Fin n → Fin (n * (k - 1) + 1) → ℝ) :
    bipartiteFlowValue f = ∑ j : Fin n, ∑ q : Fin (n * (k - 1) + 1), f j q := by rfl

/-- Capacity of the `(s ∪ A ∪ B, (J \ A) ∪ (Q \ B) ∪ t)` source-sink cut in the bipartite flow
network. -/
def bipartiteCutCap {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (A : Finset (Fin n)) (B : Finset (Fin (n * (k - 1) + 1))) : ℝ :=
  (∑ j ∈ Aᶜ, sourceJobCap inst cost ord j) +
  (∑ j ∈ A, ∑ q ∈ Bᶜ, jobIntervalCap inst cost ord j q) +
  (∑ q ∈ B, intervalSinkCap inst cost ord q)

theorem bipartiteCutCap_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) (A : Finset (Fin n)) (B : Finset (Fin (n * (k - 1) + 1))) :
    bipartiteCutCap inst cost ord A B =
      (∑ j ∈ Aᶜ, sourceJobCap inst cost ord j) +
      (∑ j ∈ A, ∑ q ∈ Bᶜ, jobIntervalCap inst cost ord j q) +
      (∑ q ∈ B, intervalSinkCap inst cost ord q) := by rfl

/-- Every valid bipartite flow has value bounded above by every source-sink cut capacity. -/
theorem bipartiteFlowValue_le_bipartiteCutCap {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {f : Fin n → Fin (n * (k - 1) + 1) → ℝ} (hf : IsValidBipartiteFlow inst cost ord f)
    (A : Finset (Fin n)) (B : Finset (Fin (n * (k - 1) + 1))) :
    bipartiteFlowValue f ≤ bipartiteCutCap inst cost ord A B := by
  rw [bipartiteFlowValue_def, bipartiteCutCap_def, ← Finset.sum_add_sum_compl A]
  have hAc : (∑ j ∈ Aᶜ, ∑ q, f j q) ≤ ∑ j ∈ Aᶜ, sourceJobCap inst cost ord j :=
    Finset.sum_le_sum fun j _ ↦ hf.2.2.1 j
  have hA_split : (∑ j ∈ A, ∑ q, f j q) =
      (∑ j ∈ A, ∑ q ∈ B, f j q) + ∑ j ∈ A, ∑ q ∈ Bᶜ, f j q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_sum_compl B (f j)).symm
  have hABc : (∑ j ∈ A, ∑ q ∈ Bᶜ, f j q) ≤ ∑ j ∈ A, ∑ q ∈ Bᶜ, jobIntervalCap inst cost ord j q :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun q _ ↦ hf.2.1 j q
  have hAB : (∑ j ∈ A, ∑ q ∈ B, f j q) ≤ ∑ q ∈ B, intervalSinkCap inst cost ord q := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hf.1 j q).trans (hf.2.2.2 q)
  linarith

/-- The zero flow `f = 0` is valid whenever `HasMonotoneFixedGrid` holds and `0 ≤ P_j^- ≤ P_j^+`. -/
theorem isValidBipartiteFlow_zero {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) (hlow : ∀ j, 0 ≤ inst.lowerRate j)
    (hle : ∀ j, inst.lowerRate j ≤ inst.upperRate j) :
    IsValidBipartiteFlow inst cost ord 0 := by
  rw [isValidBipartiteFlow_iff]
  refine ⟨fun _ _ ↦ le_rfl, fun j q ↦ ?_, fun j ↦ ?_, fun q ↦ ?_⟩
  · dsimp only [Pi.zero_apply, jobIntervalCap]
    split_ifs
    · exact mul_nonneg (hgrid.duration_nonneg q) (sub_nonneg.mpr (hle j))
    · exact mul_nonneg (hgrid.duration_nonneg q) ((hlow j).trans (hle j))
    · exact le_rfl
  · simp [sourceJobCap]
  · simp [intervalSinkCap]

/-- Nonemptiness of the set of attainable bipartite flow values under `HasMonotoneFixedGrid` and
`0 ≤ P_j^- ≤ P_j^+`. -/
theorem nonempty_bipartiteFlowValues {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hgrid : HasMonotoneFixedGrid inst cost ord) (hlow : ∀ j, 0 ≤ inst.lowerRate j)
    (hle : ∀ j, inst.lowerRate j ≤ inst.upperRate j) :
    {v : ℝ | ∃ f, IsValidBipartiteFlow inst cost ord f ∧ bipartiteFlowValue f = v}.Nonempty :=
  ⟨0, 0, isValidBipartiteFlow_zero hgrid hlow hle, by simp [bipartiteFlowValue_def]⟩

/-- The set of attainable bipartite flow values is always bounded above by
`\sum_j sourceJobCap_j`. -/
theorem bddAbove_bipartiteFlowValues {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    BddAbove {v : ℝ | ∃ f, IsValidBipartiteFlow inst cost ord f ∧ bipartiteFlowValue f = v} := by
  refine ⟨∑ j, sourceJobCap inst cost ord j, ?_⟩
  rintro v ⟨f, hf, rfl⟩
  exact Finset.sum_le_sum fun j _ ↦ hf.2.2.1 j

/-- Maximum flow value through the residual bipartite job-interval network. -/
noncomputable def maxBipartiteFlow {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  sSup {v : ℝ | ∃ f, IsValidBipartiteFlow inst cost ord f ∧ bipartiteFlowValue f = v}

theorem maxBipartiteFlow_def {n k : ℕ} (inst : GCECSPInstance n) (cost : StepwiseCostParams n k)
    (ord : EventOrder n k) : maxBipartiteFlow inst cost ord =
      sSup {v : ℝ | ∃ f, IsValidBipartiteFlow inst cost ord f ∧ bipartiteFlowValue f = v} := by rfl

/-- Every valid bipartite flow's value is at most `maxBipartiteFlow`. -/
theorem bipartiteFlowValue_le_maxBipartiteFlow {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {f : Fin n → Fin (n * (k - 1) + 1) → ℝ} (hf : IsValidBipartiteFlow inst cost ord f) :
    bipartiteFlowValue f ≤ maxBipartiteFlow inst cost ord :=
  le_csSup (bddAbove_bipartiteFlowValues inst cost ord) ⟨f, hf, rfl⟩

/-- Weak max-flow/min-cut upper bound: whenever at least one valid flow exists, `maxBipartiteFlow`
never exceeds the capacity of any source-sink cut `(A, B)`. -/
theorem maxBipartiteFlow_le_cut {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    (hne : ∃ f, IsValidBipartiteFlow inst cost ord f)
    (A : Finset (Fin n)) (B : Finset (Fin (n * (k - 1) + 1))) :
    maxBipartiteFlow inst cost ord ≤ bipartiteCutCap inst cost ord A B := by
  rcases hne with ⟨f₀, hf₀⟩
  refine csSup_le ⟨bipartiteFlowValue f₀, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact bipartiteFlowValue_le_bipartiteCutCap hf A B

/-- Saturating-flow characterization: if `f` is a valid bipartite flow saturating every
source-to-job arc (`\sum_q f_{j, q} = sourceJobCap_j`), then `maxBipartiteFlow` equals
`\sum_j sourceJobCap_j`. -/
theorem maxBipartiteFlow_eq_of_saturating {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {f : Fin n → Fin (n * (k - 1) + 1) → ℝ} (hf : IsValidBipartiteFlow inst cost ord f)
    (hsat : ∀ j, (∑ q, f j q) = sourceJobCap inst cost ord j) :
    maxBipartiteFlow inst cost ord = ∑ j, sourceJobCap inst cost ord j := by
  have hval : bipartiteFlowValue f = ∑ j, sourceJobCap inst cost ord j := by
    rw [bipartiteFlowValue_def]
    exact Finset.sum_congr rfl fun j _ ↦ hsat j
  refine le_antisymm ?_ (hval ▸ bipartiteFlowValue_le_maxBipartiteFlow hf)
  refine csSup_le ⟨bipartiteFlowValue f, f, hf, rfl⟩ ?_
  rintro _ ⟨f', hf', rfl⟩
  exact Finset.sum_le_sum fun j _ ↦ hf'.2.2.1 j

/-- Residual max-flow shortage `(\sum_j sourceJobCap_j) - maxBipartiteFlow`. -/
noncomputable def bipartiteFlowShortage {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) : ℝ :=
  (∑ j : Fin n, sourceJobCap inst cost ord j) - maxBipartiteFlow inst cost ord

theorem bipartiteFlowShortage_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) :
    bipartiteFlowShortage inst cost ord =
      (∑ j : Fin n, sourceJobCap inst cost ord j) - maxBipartiteFlow inst cost ord := by rfl

/-- Total weighted penalty estimate from the bipartite max-flow relaxation, combining the residual
flow shortage and pre-flow interval capacity shortage under `LR` with the pre-flow job lower-bound
shortage under `LB`. -/
noncomputable def bipartiteFlowPenalty {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR LB : ℝ) : ℝ :=
  LR * (bipartiteFlowShortage inst cost ord + clampedIntervalShortage inst cost ord) +
    LB * clampedJobShortage inst cost ord

theorem bipartiteFlowPenalty_def {n k : ℕ} (inst : GCECSPInstance n)
    (cost : StepwiseCostParams n k) (ord : EventOrder n k) (LR LB : ℝ) :
    bipartiteFlowPenalty inst cost ord LR LB =
      LR * (bipartiteFlowShortage inst cost ord + clampedIntervalShortage inst cost ord) +
        LB * clampedJobShortage inst cost ord := by rfl

/-! ### Pre-Flow Shortage Lower-Bound Soundness and Feasible-Schedule Zero-Penalty Necessity -/

/-- Pre-flow source-arc lower-bound soundness: for every feasible subproblem LP solution `sol`
under nonnegative job lower rates, the pre-flow job shortage `clampedJobShortage` is a valid lower
bound on the total lower-rate violation `\sum_j \sum_i s^-_{j, i}`. -/
theorem clampedJobShortage_le_sum_sMinus {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {sol : SubproblemLPSolution n k}
    (hsol : IsSubproblemLPFeasible inst cost ord sol) (hlow : ∀ j, 0 ≤ inst.lowerRate j) :
    clampedJobShortage inst cost ord ≤ ∑ j : Fin n, ∑ i : PlannableEvent n, sol.sMinus j i := by
  rw [clampedJobShortage_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsMinus_sum_nn : 0 ≤ ∑ i : PlannableEvent n, sol.sMinus j i :=
    Finset.sum_nonneg fun i _ ↦ hsol.sMinus_nonneg j i
  refine max_le hsMinus_sum_nn ?_
  rw [rawSourceJobCap_def, neg_sub, sub_le_iff_le_add']
  let S_set := Finset.univ.filter fun q : Fin (n * (k - 1) + 1) ↦ JobSpansFixedInterval ord j q
  have hsum_mand : (∑ q : Fin (n * (k - 1) + 1), mandatoryLowerEnergy inst cost ord j q) =
      (∑ q ∈ S_set, fixedHorizonIntervalDuration inst cost ord q) * inst.lowerRate j := by
    simp only [mandatoryLowerEnergy_def, S_set, Finset.sum_filter, Finset.sum_mul, ite_mul,
      zero_mul]
  rw [hsum_mand]
  by_cases hne : S_set.Nonempty
  · let q_min := S_set.min' hne
    let q_max := S_set.max' hne
    have hmin_mem : q_min ∈ S_set := Finset.min'_mem S_set hne
    have hmax_mem : q_max ∈ S_set := Finset.max'_mem S_set hne
    have hmin_span : JobSpansFixedInterval ord j q_min := (Finset.mem_filter.mp hmin_mem).2
    have hmax_span : JobSpansFixedInterval ord j q_max := (Finset.mem_filter.mp hmax_mem).2
    rcases hmin_span with ⟨hqmin0, hqmin1, hs_min, _⟩
    rcases hmax_span with ⟨_, hqmax1, _, hc_max⟩
    have hq_le : q_min ≤ q_max := Finset.min'_le S_set q_max hmax_mem
    have hmem_iff : ∀ q : Fin (n * (k - 1) + 1),
        q ∈ S_set ↔ q_min.1 ≤ q.1 ∧ q.1 ≤ q_max.1 := fun q ↦ by
      refine ⟨fun hq ↦ ⟨Finset.min'_le S_set q hq, Finset.le_max' S_set q hq⟩,
        fun ⟨hlo, hhi⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨by omega, by omega, ?_, ?_⟩⟩⟩
      · exact lt_of_lt_of_le hs_min ((posOf_fixedEventOrder_le_iff ord).mpr
          (Fin.mk_le_mk.mpr (by omega)))
      · exact lt_of_le_of_lt ((posOf_fixedEventOrder_le_iff ord).mpr
          (Fin.mk_le_mk.mpr hhi)) hc_max
    let d := q_max.1 + 1 - q_min.1
    let u : ℕ → ℝ := fun idx ↦
      if h : idx < n * (k - 1) + 2 then fixedGridPoint inst cost ord ⟨idx, h⟩ else 0
    have htel_grid : (∑ q ∈ S_set, fixedHorizonIntervalDuration inst cost ord q) =
        fixedHorizonIntervalRight inst cost ord q_max -
          fixedHorizonIntervalLeft inst cost ord q_min := by
      have hbij : (∑ q ∈ S_set, fixedHorizonIntervalDuration inst cost ord q) =
          ∑ m ∈ Finset.range d, (u (q_min.1 + m + 1) - u (q_min.1 + m)) := by
        symm
        refine Finset.sum_bij (fun m hm ↦ (⟨q_min.1 + m, by rw [Finset.mem_range] at hm; omega⟩ :
            Fin (n * (k - 1) + 1)))
          (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun m hm ↦ ?_)
        · rw [Finset.mem_range] at hm
          exact (hmem_iff _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        · have hv := congrArg Fin.val h; dsimp only at hv; omega
        · rcases (hmem_iff q).mp hq with ⟨hlo, hhi⟩
          exact ⟨q.1 - q_min.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
        · rw [Finset.mem_range] at hm
          have h1 : q_min.1 + m < n * (k - 1) + 2 := by omega
          have h2 : q_min.1 + m + 1 < n * (k - 1) + 2 := by omega
          simp only [u, h1, h2, ↓reduceDIte]
          rfl
      rw [hbij, sum_range_sub_aux u q_min.1 d]
      have hmin_lt : q_min.1 < n * (k - 1) + 2 := by omega
      have hmax_lt : q_min.1 + d < n * (k - 1) + 2 := by omega
      have hsum_eq : q_min.1 + d = q_max.1 + 1 := by omega
      simp only [u, hmin_lt, hmax_lt, ↓reduceDIte]
      have hfin : (⟨q_min.1 + d, hmax_lt⟩ : Fin (n * (k - 1) + 2)) = ⟨q_max.1 + 1, by omega⟩ :=
        Fin.ext hsum_eq
      rw [hfin]; rfl
    have ht_start_le : sol.t (.start j) ≤ fixedHorizonIntervalLeft inst cost ord q_min := by
      have hl : (⟨q_min.1, by omega⟩ : Fin (n * (k - 1) + 2)) =
          ⟨(⟨q_min.1 - 1, by omega⟩ : Fin (n * (k - 1))).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [fixedHorizonIntervalLeft_def, hl, fixedGridPoint_succ_jump, ← hsol.t_jump_eq]
      exact hsol.t_le_of_posOf_lt hs_min
    have ht_right_le : fixedHorizonIntervalRight inst cost ord q_max ≤ sol.t (.completion j) := by
      have hr : (⟨q_max.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
          ⟨(⟨q_max.1, hqmax1⟩ : Fin (n * (k - 1))).1 + 1, by omega⟩ := rfl
      rw [fixedHorizonIntervalRight_def, hr, fixedGridPoint_succ_jump, ← hsol.t_jump_eq]
      exact hsol.t_le_of_posOf_lt hc_max
    have hmid_le : posOf ord (.jump (fixedEventOrder ord ⟨q_min.1 - 1, by omega⟩).1
          (fixedEventOrder ord ⟨q_min.1 - 1, by omega⟩).2) ≤
        posOf ord (.jump (fixedEventOrder ord ⟨q_max.1, hqmax1⟩).1
          (fixedEventOrder ord ⟨q_max.1, hqmax1⟩).2) :=
      (posOf_fixedEventOrder_le_iff ord).mpr
        (Fin.mk_le_mk.mpr (by have := Fin.le_iff_val_le_val.mp hq_le; omega))
    have hpos_sc : posOf ord (.start j) < posOf ord (.completion j) :=
      (lt_of_lt_of_le hs_min hmid_le).trans hc_max
    let a_s := (plannableOrder ord).symm (.start j)
    let a_c := (plannableOrder ord).symm (.completion j)
    have has_lt_ac : a_s < a_c := by
      rw [← posOf_plannableOrder_lt_iff ord]
      simpa [a_s, a_c] using hpos_sc
    let d' := a_c.1 - a_s.1
    let v : ℕ → ℝ := fun idx ↦
      if h : idx < 2 * n then sol.t (.ofPlannable (plannableOrder ord ⟨idx, h⟩)) else 0
    have htel_lp : (sol.t (.completion j) - sol.t (.start j)) * inst.lowerRate j ≤
        inst.energyReq j + ∑ i : PlannableEvent n, sol.sMinus j i := by
      have hv_tel : sol.t (.completion j) - sol.t (.start j) =
          ∑ m ∈ Finset.range d', (v (a_s.1 + m + 1) - v (a_s.1 + m)) := by
        rw [sum_range_sub_aux v a_s.1 d']
        have hs_lt : a_s.1 < 2 * n := a_s.2
        have hc_lt : a_s.1 + d' < 2 * n := by have := a_c.2; omega
        simp only [v, hs_lt, hc_lt, ↓reduceDIte]
        have hcs : (⟨a_s.1 + d', hc_lt⟩ : Fin (2 * n)) = a_c := Fin.ext (by dsimp only [d']; omega)
        have hass : (⟨a_s.1, hs_lt⟩ : Fin (2 * n)) = a_s := Fin.ext rfl
        rw [hcs, hass]
        simp [a_s, a_c]
      rw [hv_tel, Finset.sum_mul]
      let emb : Fin d' ↪ PlannableEvent n :=
        { toFun := fun m ↦ plannableOrder ord ⟨a_s.1 + m.1, by have := a_c.2; omega⟩
          inj' := fun m₁ m₂ h ↦ by
            have hv := congrArg Fin.val ((plannableOrder ord).injective h)
            dsimp only at hv; exact Fin.ext (by omega) }
      have hemb_apply : ∀ m : Fin d',
          emb m = plannableOrder ord ⟨a_s.1 + m.1, by have := a_c.2; omega⟩ := fun _ ↦ rfl
      have hstep_le : (∑ m ∈ Finset.range d', (v (a_s.1 + m + 1) - v (a_s.1 + m)) *
          inst.lowerRate j) ≤
          ∑ m : Fin d', (sol.p j (emb m) + sol.sMinus j (emb m)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        let r : Fin (2 * n - 1) := ⟨a_s.1 + m.1, by have := a_c.2; have := m.2; omega⟩
        have hact : JobActiveInInterval ord j r := by
          rw [jobActiveInInterval_iff]
          exact ⟨by dsimp only [r]; omega, by dsimp only [r]; have := m.2; omega⟩
        have hlb := hsol.lowerRate_bound hact
        have h1 : a_s.1 + m.1 < 2 * n := by have := a_c.2; have := m.2; omega
        have h2 : a_s.1 + m.1 + 1 < 2 * n := by have := a_c.2; have := m.2; omega
        rw [hemb_apply]
        simp only [v, h1, h2, ↓reduceDIte]
        dsimp only [r] at hlb
        linarith
      have hsub_univ : (∑ m : Fin d', (sol.p j (emb m) + sol.sMinus j (emb m))) ≤
          inst.energyReq j + ∑ i : PlannableEvent n, sol.sMinus j i := by
        have hmap : (∑ m : Fin d', (sol.p j (emb m) + sol.sMinus j (emb m))) =
            ∑ i ∈ Finset.univ.map emb, (sol.p j i + sol.sMinus j i) :=
          (Finset.sum_map Finset.univ emb (fun i ↦ sol.p j i + sol.sMinus j i)).symm
        have hle_u : (∑ i ∈ Finset.univ.map emb, (sol.p j i + sol.sMinus j i)) ≤
            ∑ i : PlannableEvent n, (sol.p j i + sol.sMinus j i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦
            add_nonneg (hsol.p_nonneg j i) (hsol.sMinus_nonneg j i)
        have hrhs : (∑ i : PlannableEvent n, (sol.p j i + sol.sMinus j i)) =
            inst.energyReq j + ∑ i : PlannableEvent n, sol.sMinus j i := by
          rw [Finset.sum_add_distrib, hsol.sum_p_eq_energyReq j]
        exact hmap.trans_le (hle_u.trans_eq hrhs)
      exact hstep_le.trans hsub_univ
    rw [htel_grid]
    have hdur_le : (fixedHorizonIntervalRight inst cost ord q_max -
          fixedHorizonIntervalLeft inst cost ord q_min) * inst.lowerRate j ≤
        (sol.t (.completion j) - sol.t (.start j)) * inst.lowerRate j :=
      mul_le_mul_of_nonneg_right (by linarith) (hlow j)
    exact hdur_le.trans htel_lp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_mul,
      ← hsol.sum_p_eq_energyReq j]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hsol.p_nonneg j i) hsMinus_sum_nn

/-- Necessary condition for continuous-time schedule feasibility: if `S` is a feasible schedule
following `ord` on a well-formed instance with well-formed cost parameters, then subtracting
`mandatoryLowerEnergy` from per-interval profile integrals yields a saturating valid bipartite
flow, all pre-flow and flow shortages vanish, and `bipartiteFlowPenalty inst cost ord LR LB = 0`. -/
theorem bipartiteFlowPenalty_eq_zero_of_feasibleSchedule {n k : ℕ} {inst : GCECSPInstance n}
    {cost : StepwiseCostParams n k} {ord : EventOrder n k} {S : ContinuousSchedule n}
    (hwf : IsWellFormed inst) (hwfc : IsWellFormedCost inst cost)
    (hfeas : IsFeasibleSchedule inst S) (hord : FollowsEventOrder cost ord S) (LR LB : ℝ) :
    (∃ f : Fin n → Fin (n * (k - 1) + 1) → ℝ,
      IsValidBipartiteFlow inst cost ord f ∧
      ∀ j, (∑ q, f j q) = sourceJobCap inst cost ord j) ∧
    clampedJobShortage inst cost ord = 0 ∧
    clampedIntervalShortage inst cost ord = 0 ∧
    bipartiteFlowShortage inst cost ord = 0 ∧
    bipartiteFlowPenalty inst cost ord LR LB = 0 := by
  have hgrid : HasMonotoneFixedGrid inst cost ord :=
    HasMonotoneFixedGrid.of_followsEventOrder hwf hwfc hfeas hord
  let f : Fin n → Fin (n * (k - 1) + 1) → ℝ := fun j q ↦
    (∫ t in fixedHorizonInterval inst cost ord q, S.profile j t) -
      mandatoryLowerEnergy inst cost ord j q
  have hf_bounds : ∀ j q, 0 ≤ f j q ∧ f j q ≤ jobIntervalCap inst cost ord j q := fun j q ↦ by
    dsimp only [f, mandatoryLowerEnergy, jobIntervalCap]
    by_cases hspan : JobSpansFixedInterval ord j q
    · simp only [hspan, ↓reduceIte]
      rcases hspan with ⟨hq0, hq1, hs, hc⟩
      have hsub : fixedHorizonInterval inst cost ord q ⊆
          Set.Ico (S.startTime j) (S.completionTime j) := by
        intro t ⟨ht₁, ht₂⟩
        have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) =
            ⟨(⟨q.1 - 1, by omega⟩ : Fin (n * (k - 1))).1 + 1, by dsimp only; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
            ⟨(⟨q.1, hq1⟩ : Fin (n * (k - 1))).1 + 1, by dsimp only; omega⟩ := rfl
        have hs_le : S.startTime j ≤ fixedHorizonIntervalLeft inst cost ord q := by
          rw [fixedHorizonIntervalLeft_def, hl, fixedGridPoint_succ_jump]
          simpa using (followsEventOrder_iff.mp hord) _ _ hs
        have hc_ge : fixedHorizonIntervalRight inst cost ord q ≤ S.completionTime j := by
          rw [fixedHorizonIntervalRight_def, hr, fixedGridPoint_succ_jump]
          simpa using (followsEventOrder_iff.mp hord) _ _ hc
        exact ⟨hs_le.trans ht₁, ht₂.trans_le hc_ge⟩
      have hlo := mul_sub_le_setIntegral_Ico_flow (hgrid.left_le_right q)
        (hfeas.integrable_profile j).integrableOn
        fun t ht ↦ hfeas.lowerRate_le_profile j (hsub ht)
      have hhi := setIntegral_Ico_le_mul_sub_flow (hgrid.left_le_right q)
        (hfeas.integrable_profile j).integrableOn
        fun t ht ↦ hfeas.profile_le_upperRate j (hsub ht)
      rw [← fixedHorizonInterval_def, ← fixedHorizonIntervalDuration_def] at hlo hhi
      exact ⟨sub_nonneg.mpr hlo, by linarith⟩
    · simp only [hspan, ↓reduceIte, sub_zero]
      by_cases hov : JobOverlapsFixedInterval ord j q
      · simp only [hov, ↓reduceIte]
        have hlo : 0 ≤ ∫ t in fixedHorizonInterval inst cost ord q, S.profile j t :=
          MeasureTheory.setIntegral_nonneg (measurableSet_fixedHorizonInterval inst cost ord q)
            fun t _ ↦ hfeas.profile_nonneg (hwf.lowerRate_nonneg j) t
        have hhi := setIntegral_Ico_le_mul_sub_flow (hgrid.left_le_right q)
          (hfeas.integrable_profile j).integrableOn fun t _ ↦ by
            by_cases hmem : t ∈ Set.Ico (S.startTime j) (S.completionTime j)
            · exact hfeas.profile_le_upperRate j hmem
            · rw [hfeas.zero_of_notMem_Ico j hmem]; exact (hwf.upperRate_pos j).le
        rw [← fixedHorizonInterval_def, ← fixedHorizonIntervalDuration_def] at hhi
        exact ⟨hlo, hhi⟩
      · simp only [hov, ↓reduceIte]
        have hzero : (∫ t in fixedHorizonInterval inst cost ord q, S.profile j t) = 0 := by
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
          rw [jobOverlapsFixedInterval_def, not_and_or] at hov
          rw [fixedHorizonInterval_def, Set.mem_Ico] at ht
          rcases hov with h1 | h2
          · push Not at h1
            rcases h1 with ⟨hq1, hle⟩
            have hr : (⟨q.1 + 1, by omega⟩ : Fin (n * (k - 1) + 2)) =
                ⟨(⟨q.1, hq1⟩ : Fin (n * (k - 1))).1 + 1, by omega⟩ := rfl
            have htime : fixedHorizonIntervalRight inst cost ord q ≤ S.startTime j := by
              rw [fixedHorizonIntervalRight_def, hr, fixedGridPoint_succ_jump]
              simpa using hord.eventTime_le_of_posOf_le hle
            exact hfeas.zero_of_lt_start j (ht.2.trans_le htime)
          · push Not at h2
            rcases h2 with ⟨hq0, hle⟩
            have hl : (⟨q.1, by omega⟩ : Fin (n * (k - 1) + 2)) =
                ⟨(⟨q.1 - 1, by omega⟩ : Fin (n * (k - 1))).1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have htime : S.completionTime j ≤ fixedHorizonIntervalLeft inst cost ord q := by
              rw [fixedHorizonIntervalLeft_def, hl, fixedGridPoint_succ_jump]
              simpa using hord.eventTime_le_of_posOf_le hle
            exact hfeas.zero_of_completion_le j (htime.trans ht.1)
        rw [hzero]
        exact ⟨le_rfl, le_rfl⟩
  have hsum_int_eq : ∀ j : Fin n,
      (∑ q : Fin (n * (k - 1) + 1),
        ∫ t in fixedHorizonInterval inst cost ord q, S.profile j t) = inst.energyReq j := fun j ↦ by
    have hunion := (MeasureTheory.integral_iUnion_fintype
      (measurableSet_fixedHorizonInterval inst cost ord)
      (pairwise_disjoint_fixedHorizonInterval hgrid)
      fun _ ↦ (hfeas.integrable_profile j).integrableOn).symm
    rw [hunion, iUnion_fixedHorizonInterval_eq_Ico hgrid]
    let big := Set.Ico (0 : ℝ) (horizonDeadline inst)
    have hsub_big : Set.Ico (S.startTime j) (S.completionTime j) ⊆ big := fun t ⟨ht₁, ht₂⟩ ↦
      ⟨((hwf.releaseTime_nonneg j).trans (hfeas.release_le_start j)).trans ht₁,
        ht₂.trans_le ((hfeas.completion_le_deadline j).trans
          (deadline_le_horizonDeadline inst j))⟩
    have hcompl0 : (∫ t in bigᶜ, S.profile j t) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        hfeas.zero_of_notMem_Ico j fun hm ↦ ht (hsub_big hm)
    have hadd := MeasureTheory.integral_add_compl (s := big) measurableSet_Ico
      (hfeas.integrable_profile j)
    rwa [hcompl0, add_zero, hfeas.total_energy j] at hadd
  have hsum_f_j : ∀ j, (∑ q, f j q) = rawSourceJobCap inst cost ord j := fun j ↦ by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_int_eq j, rawSourceJobCap_def]
  have hraw_j_nn : ∀ j, 0 ≤ rawSourceJobCap inst cost ord j := fun j ↦ by
    rw [← hsum_f_j j]; exact Finset.sum_nonneg fun q _ ↦ (hf_bounds j q).1
  have hsat : ∀ j, (∑ q, f j q) = sourceJobCap inst cost ord j := fun j ↦ by
    rw [hsum_f_j j, sourceJobCap_def, max_eq_right (hraw_j_nn j)]
  have hsum_f_q : ∀ q, (∑ j, f j q) ≤ rawIntervalSinkCap inst cost ord q := fun q ↦ by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, rawIntervalSinkCap_def]
    refine sub_le_sub_right ?_ _
    rw [← MeasureTheory.integral_finsetSum Finset.univ
      fun j _ ↦ (hfeas.integrable_profile j).integrableOn,
      fixedHorizonInterval_def, fixedHorizonIntervalDuration_def]
    exact setIntegral_Ico_le_mul_sub_flow (hgrid.left_le_right q)
      (MeasureTheory.integrable_finsetSum Finset.univ
        fun j _ ↦ (hfeas.integrable_profile j).integrableOn)
      fun t _ ↦ hfeas.sum_profile_le_capacity t
  have hraw_q_nn : ∀ q, 0 ≤ rawIntervalSinkCap inst cost ord q := fun q ↦
    (Finset.sum_nonneg fun j _ ↦ (hf_bounds j q).1).trans (hsum_f_q q)
  have hf_valid : IsValidBipartiteFlow inst cost ord f :=
    ⟨fun j q ↦ (hf_bounds j q).1, fun j q ↦ (hf_bounds j q).2,
      fun j ↦ (hsat j).le, fun q ↦ (hsum_f_q q).trans (le_max_right 0 _)⟩
  have hjob_sh : clampedJobShortage inst cost ord = 0 := by
    rw [clampedJobShortage_def]
    exact Finset.sum_eq_zero fun j _ ↦ max_eq_left (neg_nonpos.mpr (hraw_j_nn j))
  have hint_sh : clampedIntervalShortage inst cost ord = 0 := by
    rw [clampedIntervalShortage_def]
    exact Finset.sum_eq_zero fun q _ ↦ max_eq_left (neg_nonpos.mpr (hraw_q_nn q))
  have hflow_sh : bipartiteFlowShortage inst cost ord = 0 := by
    rw [bipartiteFlowShortage_def, maxBipartiteFlow_eq_of_saturating hf_valid hsat, sub_self]
  refine ⟨⟨f, hf_valid, hsat⟩, hjob_sh, hint_sh, hflow_sh, ?_⟩
  rw [bipartiteFlowPenalty_def, hflow_sh, hint_sh, hjob_sh]; ring

/-- Contrapositive infeasibility certificate: if `bipartiteFlowPenalty` is strictly positive on a
well-formed instance and cost parameters, no feasible continuous-time schedule follows `ord`. -/
theorem not_exists_feasibleSchedule_of_bipartiteFlowPenalty_pos {n k : ℕ}
    {inst : GCECSPInstance n} {cost : StepwiseCostParams n k} {ord : EventOrder n k}
    {LR LB : ℝ} (hwf : IsWellFormed inst) (hwfc : IsWellFormedCost inst cost)
    (hpos : 0 < bipartiteFlowPenalty inst cost ord LR LB) :
    ¬ ∃ S : ContinuousSchedule n, IsFeasibleSchedule inst S ∧ FollowsEventOrder cost ord S := by
  rintro ⟨S, hfeas, hord⟩
  have hzero :=
    (bipartiteFlowPenalty_eq_zero_of_feasibleSchedule hwf hwfc hfeas hord LR LB).2.2.2.2
  linarith

end Papers.arxiv_2403_03039
