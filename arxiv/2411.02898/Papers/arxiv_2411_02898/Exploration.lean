module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2411_02898.Model

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Exploration Processes, Coupled Random Walks, and Conditional MGF Bounds

Formalizes the deterministic upper and lower graph exploration processes, the joint probability
space with auxiliary Bernoulli ghost variables, the coupled random walks `S_t` and `W_t`, the
compensated process `X_t`, one-step conditional MGF bounds, optional stopping, survival, drift,
and discrepancy bounds for `MultiGraph.tex` Sections 2.3 and 3.

## Source correspondence

Corresponds to `MultiGraph.tex` Section 2.3 and Section 3.

## Formalization Notes

* In `MultiGraph.tex` Section 2.3, `A_0 = \hat{A}_0` does not
  imply `\hat{v}_{t+1} = v_{t+1}` or `\hat{A}_{t+1} \le A_{t+1}` for all `t < T_W` (e.g.
  `sampleTwoTypeParams` with `n = 4`, `δ = 1/2`). Only `T_W ≤ τ`, `\hat{R}_t ∪ \hat{A}_t ⊆ R_τ`,
  and `\hat{A}_t = W_t` (`t ≤ T_W`) hold and are used.
* In `MultiGraph.tex` Sections 2.3 and 3.1, continuing `v_{t+1}` for
  `t ≥ τ` allows `T_S = \infty`; stopping the supermartingale at `\tau` (where
  `S_{t \wedge \tau} ≥ 0`) yields the subcritical tail bound cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Generic Exploration Trajectory & Upper Exploration Process -/

section ExplorationCore

/-- State `(R, A, U)` of an exploration process on `P.Vertex n`. -/
@[ext] structure UpperState (P : GraphModelParams) (n : ℕ) where
  /-- Removed vertices. -/ R : Finset (P.Vertex n)
  /-- Active frontier vertices. -/ A : Finset (P.Vertex n)
  /-- Unexplored vertices. -/ U : Finset (P.Vertex n)

/-- Initial state `(∅, A₀, univ \ A₀)` starting at `A₀`. -/
noncomputable def upperInit (P : GraphModelParams) (n : ℕ)
    (A₀ : Finset (P.Vertex n)) : UpperState P n := ⟨∅, A₀, Finset.univ \ A₀⟩
theorem upperInit_def (P : GraphModelParams) (n : ℕ) (A₀ : Finset (P.Vertex n)) :
    upperInit P n A₀ = ⟨∅, A₀, Finset.univ \ A₀⟩ := rfl

section
variable {P : GraphModelParams} {n : ℕ}

/-- Generic exploration transition step parameterized by `cond` and `mask`. -/
noncomputable def exploreStep (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n))
    (G : SimpleGraph (P.Vertex n)) (st : UpperState P n) : UpperState P n := by
  classical
  exact if h : cond st = true ∧ st.A.Nonempty then
    let v := st.A.min' h.2; let nbh := (mask st.U).filter (fun y ↦ G.Adj v y)
    ⟨insert v st.R, (st.A.erase v) ∪ nbh, st.U \ nbh⟩ else st

/-- Generic exploration trajectory iterating `exploreStep cond mask G` from `upperInit P n A₀`. -/
noncomputable def exploreTraj (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n))
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) : ℕ → UpperState P n
  | 0 => upperInit P n A₀
  | t + 1 => exploreStep cond mask G (exploreTraj cond mask G A₀ t)

/-- Generic stopping time `inf {t : ¬ (cond st_t = true ∧ st_t.A.Nonempty)}`. -/
noncomputable def exploreStopTime (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n))
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) : ℕ :=
  sInf {t : ℕ | ¬ (cond (exploreTraj cond mask G A₀ t) = true ∧
    (exploreTraj cond mask G A₀ t).A.Nonempty)}

/-- Unfolding of `exploreStep` when `cond st = true` and `st.A.Nonempty`. -/
theorem exploreStep_of_cond {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (G : SimpleGraph (P.Vertex n))
    {st : UpperState P n} (h : cond st = true ∧ st.A.Nonempty)
    [DecidablePred (fun y ↦ G.Adj (st.A.min' h.2) y)] :
    exploreStep cond mask G st = ⟨insert (st.A.min' h.2) st.R,
      (st.A.erase (st.A.min' h.2)) ∪ (mask st.U).filter (fun y ↦ G.Adj (st.A.min' h.2) y),
      st.U \ (mask st.U).filter (fun y ↦ G.Adj (st.A.min' h.2) y)⟩ := by
  classical unfold exploreStep; split_ifs; dsimp only; ext <;> simp

/-- Unfolding of `exploreStep` when the continuation predicate or nonemptiness fails. -/
theorem exploreStep_of_not_cond {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (G : SimpleGraph (P.Vertex n))
    {st : UpperState P n} (h : ¬ (cond st = true ∧ st.A.Nonempty)) :
    exploreStep cond mask G st = st := by classical unfold exploreStep; split_ifs; rfl

/-- Partition invariant for `(R, A, U)` states of `exploreTraj`. -/
structure PartitionInv (st : UpperState P n) : Prop where
  /-- Removed and active vertex sets are disjoint. -/
  disj_RA : Disjoint st.R st.A
  /-- Removed and unexplored vertex sets are disjoint. -/
  disj_RU : Disjoint st.R st.U
  /-- Active and unexplored vertex sets are disjoint. -/
  disj_AU : Disjoint st.A st.U
  /-- The three vertex sets partition `Finset.univ`. -/
  union_univ : st.R ∪ st.A ∪ st.U = Finset.univ

/-- `PartitionInv` holds at every step along `exploreTraj cond mask G A₀` when `mask U ⊆ U`. -/
theorem partitionInv_exploreTraj {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    PartitionInv (exploreTraj cond mask G A₀ t) := by
  induction t with
  | zero => exact ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      disjoint_sdiff_self_right, by simp [exploreTraj, upperInit]⟩
  | succ t ih =>
    classical
    change PartitionInv (exploreStep cond mask G (exploreTraj cond mask G A₀ t))
    by_cases h : cond (exploreTraj cond mask G A₀ t) = true ∧
        (exploreTraj cond mask G A₀ t).A.Nonempty
    · rw [exploreStep_of_cond G h]; set st := exploreTraj cond mask G A₀ t
      set v := st.A.min' h.2; set nbh := (mask st.U).filter (fun y ↦ G.Adj v y)
      have hvU : v ∉ st.U := Finset.disjoint_left.mp ih.disj_AU (Finset.min'_mem _ h.2)
      have hnbhU : nbh ⊆ st.U := (Finset.filter_subset _ _).trans (hmask st.U)
      refine ⟨Finset.disjoint_insert_left.mpr ⟨fun hv' ↦ (Finset.mem_union.mp hv').elim
          (Finset.notMem_erase _ _) (fun h' ↦ hvU (hnbhU h')),
          Finset.disjoint_union_right.mpr ⟨ih.disj_RA.mono_right (Finset.erase_subset _ _),
            ih.disj_RU.mono_right hnbhU⟩⟩,
        Finset.disjoint_insert_left.mpr ⟨fun hm ↦ hvU (Finset.sdiff_subset hm),
          ih.disj_RU.mono_right Finset.sdiff_subset⟩,
        Finset.disjoint_union_left.mpr ⟨ih.disj_AU.mono (Finset.erase_subset _ _)
          Finset.sdiff_subset, disjoint_sdiff_self_right⟩, ?_⟩
      ext x; have hx := Finset.mem_univ x; rw [← ih.union_univ] at hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, iff_true] at hx ⊢
      rcases hx with (hxR | hxA) | hxU
      · exact Or.inl (Or.inl (Or.inr hxR))
      · by_cases hxv : x = v <;> tauto
      · by_cases hxnbh : x ∈ nbh <;> tauto
    · rw [exploreStep_of_not_cond G h]; exact ih

/-- Monotonicity of the removed set along `exploreTraj`. -/
theorem exploreTraj_removed_mono (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) : Monotone (fun t ↦ (exploreTraj cond mask G A₀ t).R) :=
  monotone_nat_of_le_succ fun t ↦ by
    classical
    change (exploreTraj cond mask G A₀ t).R ⊆ (exploreStep cond mask G _).R
    by_cases h : cond (exploreTraj cond mask G A₀ t) = true ∧
        (exploreTraj cond mask G A₀ t).A.Nonempty
    · rw [exploreStep_of_cond G h]; exact Finset.subset_insert _ _
    · rw [exploreStep_of_not_cond G h]

/-- Antitonicity of the unexplored set along `exploreTraj`. -/
theorem exploreTraj_unexplored_antitone (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) : Antitone (fun t ↦ (exploreTraj cond mask G A₀ t).U) :=
  antitone_nat_of_succ_le fun t ↦ by
    classical
    change (exploreStep cond mask G (exploreTraj cond mask G A₀ t)).U ⊆ _
    by_cases h : cond (exploreTraj cond mask G A₀ t) = true ∧
        (exploreTraj cond mask G A₀ t).A.Nonempty
    · rw [exploreStep_of_cond G h]; exact Finset.sdiff_subset
    · rw [exploreStep_of_not_cond G h]

private lemma exploreTraj_card_removed_succ {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) {t : ℕ}
    (h : cond (exploreTraj cond mask G A₀ t) = true ∧
      (exploreTraj cond mask G A₀ t).A.Nonempty) :
    ((exploreTraj cond mask G A₀ (t + 1)).R).card =
      ((exploreTraj cond mask G A₀ t).R).card + 1 := by
  classical
  have hinv := partitionInv_exploreTraj (cond := cond) (mask := mask) hmask G A₀ t
  change (exploreStep cond mask G _).R.card = _; rw [exploreStep_of_cond G h]
  exact Finset.card_insert_of_notMem (Finset.disjoint_right.mp hinv.disj_RA (Finset.min'_mem _ h.2))

/-- Every finite-graph `exploreTraj` reaches a stopping state. -/
theorem exploreTraj_exists_stop {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) :
    {t : ℕ | ¬ (cond (exploreTraj cond mask G A₀ t) = true ∧
      (exploreTraj cond mask G A₀ t).A.Nonempty)}.Nonempty := by
  by_contra hne
  have hne' : ∀ t, cond (exploreTraj cond mask G A₀ t) = true ∧
      (exploreTraj cond mask G A₀ t).A.Nonempty := fun t ↦ by_contra fun ht ↦ hne ⟨t, ht⟩
  have hcard : ∀ t : ℕ, ((exploreTraj cond mask G A₀ t).R).card = t := fun t ↦ by
    induction t with
    | zero => simp [exploreTraj, upperInit]
    | succ t ih => rw [exploreTraj_card_removed_succ hmask G A₀ (hne' t), ih]
  have hle := Finset.card_le_univ (exploreTraj cond mask G A₀ (Fintype.card (P.Vertex n) + 1)).R
  rw [hcard] at hle; omega

/-- After `exploreStopTime`, `exploreTraj` remains constant. -/
theorem exploreTraj_eq_of_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) {t : ℕ}
    (ht : exploreStopTime cond mask G A₀ ≤ t) :
    exploreTraj cond mask G A₀ t = exploreTraj cond mask G A₀ (exploreStopTime cond mask G A₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, exploreTraj, ih (Nat.le_add_right _ k)]
    exact exploreStep_of_not_cond G (Nat.sInf_mem (exploreTraj_exists_stop hmask G A₀))

/-- Characterization of `t < exploreStopTime` by continuation and active nonemptiness. -/
theorem lt_exploreStopTime_iff {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    t < exploreStopTime cond mask G A₀ ↔
      cond (exploreTraj cond mask G A₀ t) = true ∧ (exploreTraj cond mask G A₀ t).A.Nonempty := by
  refine ⟨fun ht ↦ by_contra fun hnot ↦ (Nat.sInf_le hnot).not_gt ht,
    fun hcond ↦ by_contra fun hnot ↦ ?_⟩
  have hs := Nat.sInf_mem (exploreTraj_exists_stop (cond := cond) hmask G A₀)
  change ¬ (cond (exploreTraj cond mask G A₀ (exploreStopTime cond mask G A₀)) = true ∧
    (exploreTraj cond mask G A₀ (exploreStopTime cond mask G A₀)).A.Nonempty) at hs
  rw [← exploreTraj_eq_of_le hmask G A₀ (not_lt.mp hnot)] at hs; exact hs hcond

/-- Exact cardinality of the removed set along `exploreTraj`. -/
theorem exploreTraj_card_removed {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    ((exploreTraj cond mask G A₀ t).R).card = min t (exploreStopTime cond mask G A₀) := by
  induction t with
  | zero => simp [exploreTraj, upperInit]
  | succ t ih =>
    by_cases ht : t < exploreStopTime cond mask G A₀
    · rw [exploreTraj_card_removed_succ hmask G A₀ ((lt_exploreStopTime_iff hmask G A₀ t).mp ht),
        ih, min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]
    · have hle := not_lt.mp ht
      have hR : (exploreTraj cond mask G A₀ (t + 1)).R = (exploreTraj cond mask G A₀ t).R := by
        rw [exploreTraj_eq_of_le hmask G A₀ (hle.trans (Nat.le_succ t)),
          exploreTraj_eq_of_le hmask G A₀ hle]
      rw [hR, ih, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ t))]

/-- Every vertex in `R_t ∪ A_t` along `exploreTraj` is reachable in `G` from `A₀`. -/
theorem exploreTraj_reachable (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    ∀ x ∈ (exploreTraj cond mask G A₀ t).R ∪ (exploreTraj cond mask G A₀ t).A,
      ∃ y ∈ A₀, G.Reachable y x := by
  induction t with
  | zero => intro x hx; exact ⟨x, by simpa [exploreTraj, upperInit] using hx, .refl x⟩
  | succ t ih =>
    classical
    intro x hx; change x ∈ (exploreStep cond mask G _).R ∪ (exploreStep cond mask G _).A at hx
    by_cases h : cond (exploreTraj cond mask G A₀ t) = true ∧
        (exploreTraj cond mask G A₀ t).A.Nonempty
    · rw [exploreStep_of_cond G h] at hx; let v := (exploreTraj cond mask G A₀ t).A.min' h.2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter] at hx
      rcases hx with (rfl | hxR) | (⟨_, hxA⟩ | ⟨_, hvx⟩)
      · exact ih _ (Finset.mem_union_right _ (Finset.min'_mem _ h.2))
      · exact ih _ (Finset.mem_union_left _ hxR)
      · exact ih _ (Finset.mem_union_right _ hxA)
      · obtain ⟨y, hyA₀, hy⟩ := ih v (Finset.mem_union_right _ (Finset.min'_mem _ h.2))
        exact ⟨y, hyA₀, hy.trans (SimpleGraph.Adj.reachable hvx)⟩
    · rw [exploreStep_of_not_cond G h] at hx; exact ih x hx

/-- Boolean continuation predicate for the upper exploration process: `st.A.Nonempty`. -/
def upperCond (st : UpperState P n) : Bool := by classical exact decide st.A.Nonempty
/-- Single transition step of the upper exploration process for graph `G`. -/
noncomputable def upperStep (G : SimpleGraph (P.Vertex n))
    (st : UpperState P n) : UpperState P n := exploreStep upperCond id G st
theorem upperStep_of_empty (G : SimpleGraph (P.Vertex n)) {st : UpperState P n} (hA : st.A = ∅) :
    upperStep G st = st :=
  exploreStep_of_not_cond G fun h ↦ by rw [hA] at h; exact Finset.not_nonempty_empty h.2
theorem upperStep_of_nonempty (G : SimpleGraph (P.Vertex n)) {st : UpperState P n}
    (hA : st.A.Nonempty) [DecidablePred (fun y ↦ G.Adj (st.A.min' hA) y)] :
    upperStep G st = ⟨insert (st.A.min' hA) st.R,
      (st.A.erase (st.A.min' hA)) ∪ st.U.filter (fun y ↦ G.Adj (st.A.min' hA) y),
      st.U \ st.U.filter (fun y ↦ G.Adj (st.A.min' hA) y)⟩ := by
  classical
  simpa only [upperStep, id_eq] using exploreStep_of_cond (mask := id) G
    ⟨by simp [upperCond, hA], hA⟩

/-- Trajectory `t ↦ (R_t, A_t, U_t)` of the upper exploration process on `G` from `A₀`. -/
noncomputable def upperExplore (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) : ℕ → UpperState P n := exploreTraj upperCond id G A₀
/-- Removed vertex set `R_t`. -/
noncomputable abbrev upperRemoved (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : Finset (P.Vertex n) := (upperExplore G A₀ t).R
/-- Active vertex set `A_t`. -/
noncomputable abbrev upperActive (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : Finset (P.Vertex n) := (upperExplore G A₀ t).A
/-- Unexplored vertex set `U_t`. -/
noncomputable abbrev upperUnexplored (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : Finset (P.Vertex n) := (upperExplore G A₀ t).U
/-- Stopping time `τ = inf {t : A_t = ∅}` of the upper exploration process. -/
noncomputable def upperStopTime (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) : ℕ :=
  exploreStopTime upperCond id G A₀

section UpperAPI
variable (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
@[simp] theorem upperExplore_zero : upperExplore G A₀ 0 = upperInit P n A₀ := rfl
@[simp] theorem upperExplore_succ (t : ℕ) :
    upperExplore G A₀ (t + 1) = upperStep G (upperExplore G A₀ t) := rfl
theorem upperRemoved_def (t : ℕ) : upperRemoved G A₀ t = (upperExplore G A₀ t).R := rfl
theorem upperActive_def (t : ℕ) : upperActive G A₀ t = (upperExplore G A₀ t).A := rfl
theorem upperUnexplored_def (t : ℕ) : upperUnexplored G A₀ t = (upperExplore G A₀ t).U := rfl
@[simp] theorem upperRemoved_zero : upperRemoved G A₀ 0 = ∅ := rfl
@[simp] theorem upperActive_zero : upperActive G A₀ 0 = A₀ := rfl
@[simp] theorem upperUnexplored_zero : upperUnexplored G A₀ 0 = Finset.univ \ A₀ := rfl
theorem upperState_disjoint_RA (t : ℕ) : Disjoint (upperRemoved G A₀ t) (upperActive G A₀ t) :=
  (partitionInv_exploreTraj (fun _ _ h ↦ h) G A₀ t).disj_RA
theorem upperState_disjoint_RU (t : ℕ) :
    Disjoint (upperRemoved G A₀ t) (upperUnexplored G A₀ t) :=
  (partitionInv_exploreTraj (fun _ _ h ↦ h) G A₀ t).disj_RU
theorem upperState_disjoint_AU (t : ℕ) :
    Disjoint (upperActive G A₀ t) (upperUnexplored G A₀ t) :=
  (partitionInv_exploreTraj (fun _ _ h ↦ h) G A₀ t).disj_AU
theorem upperState_union_univ (t : ℕ) :
    upperRemoved G A₀ t ∪ upperActive G A₀ t ∪ upperUnexplored G A₀ t = Finset.univ :=
  (partitionInv_exploreTraj (fun _ _ h ↦ h) G A₀ t).union_univ
theorem upperRemoved_mono : Monotone (upperRemoved G A₀) :=
  exploreTraj_removed_mono upperCond id G A₀
theorem upperUnexplored_antitone : Antitone (upperUnexplored G A₀) :=
  exploreTraj_unexplored_antitone upperCond id G A₀
theorem subset_upperRemoved_union_upperActive (t : ℕ) :
    A₀ ⊆ upperRemoved G A₀ t ∪ upperActive G A₀ t := fun x hxA₀ ↦ by_contra fun hnot ↦ by
  have hx : x ∈ upperRemoved G A₀ t ∪ upperActive G A₀ t ∪ upperUnexplored G A₀ t := by
    rw [upperState_union_univ]; exact Finset.mem_univ x
  have hU0 := upperUnexplored_antitone G A₀ (Nat.zero_le t)
    ((Finset.mem_union.mp hx).resolve_left hnot)
  simp only [upperUnexplored_zero, Finset.mem_sdiff] at hU0; exact hU0.2 hxA₀
theorem upperActive_stopTime_eq_empty : upperActive G A₀ (upperStopTime G A₀) = ∅ := by
  have h := Nat.sInf_mem (exploreTraj_exists_stop (cond := upperCond) (mask := id)
    (fun _ _ h ↦ h) G A₀)
  change ¬ (upperCond (upperExplore G A₀ (upperStopTime G A₀)) = true ∧
    (upperActive G A₀ (upperStopTime G A₀)).Nonempty) at h
  exact Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
    h ⟨by classical simpa [upperCond, upperActive_def] using hne, hne⟩
theorem upperExplore_eq_of_le {t : ℕ} (ht : upperStopTime G A₀ ≤ t) :
    upperExplore G A₀ t = upperExplore G A₀ (upperStopTime G A₀) :=
  exploreTraj_eq_of_le (fun _ _ h ↦ h) G A₀ ht
theorem upperActive_eq_empty_iff (t : ℕ) : upperActive G A₀ t = ∅ ↔ upperStopTime G A₀ ≤ t := by
  refine ⟨fun ht ↦ Nat.sInf_le ?_, fun hle ↦ ?_⟩
  · intro h; rw [upperActive_def, upperExplore] at ht; rw [ht] at h
    exact Finset.not_nonempty_empty h.2
  · rw [upperActive_def, upperExplore_eq_of_le G A₀ hle]; exact upperActive_stopTime_eq_empty G A₀
theorem lt_upperStopTime_iff (t : ℕ) :
    t < upperStopTime G A₀ ↔ (upperActive G A₀ t).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, upperActive_eq_empty_iff, not_le]
theorem card_upperRemoved (t : ℕ) : (upperRemoved G A₀ t).card = min t (upperStopTime G A₀) :=
  exploreTraj_card_removed (fun _ _ h ↦ h) G A₀ t
theorem card_upperRemoved_stopTime :
    (upperRemoved G A₀ (upperStopTime G A₀)).card = upperStopTime G A₀ := by
  rw [card_upperRemoved, min_self]
theorem upperStopTime_le_card : upperStopTime G A₀ ≤ Fintype.card (P.Vertex n) := by
  rw [← card_upperRemoved_stopTime G A₀]; exact Finset.card_le_univ _
end UpperAPI

theorem upperStopTime_pos_of_nonempty (G : SimpleGraph (P.Vertex n)) {A₀ : Finset (P.Vertex n)}
    (hA₀ : A₀.Nonempty) : 0 < upperStopTime G A₀ := by rw [lt_upperStopTime_iff]; simpa using hA₀

/-- Vertex `v_{t+1}` chosen by the upper exploration process at step `t`. -/
noncomputable def upperChosenVertex (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : Option (P.Vertex n) :=
  if hA : (upperActive G A₀ t).Nonempty then some ((upperActive G A₀ t).min' hA)
  else if hAU : (upperActive G A₀ t ∪ upperUnexplored G A₀ t).Nonempty then
    some ((upperActive G A₀ t ∪ upperUnexplored G A₀ t).min' hAU) else none
/-- Vertex type `k(t) : Fin P.m` of `v_{t+1}`. -/
noncomputable def upperStepType (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : Fin P.m := (upperChosenVertex G A₀ t).elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type
theorem upperChosenVertex_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {t : ℕ} (ht : t < upperStopTime G A₀) : upperChosenVertex G A₀ t =
      some ((upperActive G A₀ t).min' ((lt_upperStopTime_iff G A₀ t).mp ht)) := by
  simp [upperChosenVertex, (lt_upperStopTime_iff G A₀ t).mp ht]
theorem upperChosenVertex_mem_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {t : ℕ} (ht : t < upperStopTime G A₀) {v : P.Vertex n}
    (hv : upperChosenVertex G A₀ t = some v) : v ∈ upperActive G A₀ t := by
  rw [upperChosenVertex_of_lt G A₀ ht, Option.some.injEq] at hv; exact hv ▸ Finset.min'_mem _ _
theorem upperStepType_eq_of_chosen (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {t : ℕ} {v : P.Vertex n} (hv : upperChosenVertex G A₀ t = some v) :
    upperStepType G A₀ t = v.type := by simp [upperStepType, hv]

theorem upperRemoved_no_edge_upperUnexplored (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) (t : ℕ) :
    ∀ u ∈ upperRemoved G A₀ t, ∀ w ∈ upperUnexplored G A₀ t, ¬ G.Adj u w := by
  induction t with
  | zero => intro u hu; simp at hu
  | succ t ih =>
    classical
    intro u hu w hw
    by_cases hA : (upperActive G A₀ t).Nonempty
    · rw [upperRemoved_def, upperExplore_succ] at hu
      rw [upperUnexplored_def, upperExplore_succ] at hw; rw [upperStep_of_nonempty G hA] at hu hw
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hw
      rcases Finset.mem_insert.mp hu with rfl | huR <;> [exact hw.2 hw.1; exact ih u huR w hw.1]
    · have hle := not_lt.mp fun hlt ↦ hA ((lt_upperStopTime_iff G A₀ t).mp hlt)
      rw [upperRemoved_def, upperExplore_eq_of_le G A₀ (hle.trans (Nat.le_succ t)),
        ← upperExplore_eq_of_le G A₀ hle] at hu
      rw [upperUnexplored_def, upperExplore_eq_of_le G A₀ (hle.trans (Nat.le_succ t)),
        ← upperExplore_eq_of_le G A₀ hle] at hw; exact ih u hu w hw

theorem mem_upperRemoved_stopTime_iff (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (x : P.Vertex n) :
    x ∈ upperRemoved G A₀ (upperStopTime G A₀) ↔ ∃ y ∈ A₀, G.Reachable y x := by
  set τ := upperStopTime G A₀; have hAτ := upperActive_stopTime_eq_empty G A₀
  refine ⟨fun hx ↦ exploreTraj_reachable upperCond id G A₀ τ x
      (Finset.mem_union_left (upperExplore G A₀ τ).A hx), ?_⟩
  rintro ⟨y, hyA₀, ⟨w⟩⟩
  have hyR : y ∈ upperRemoved G A₀ τ := by
    have hy := subset_upperRemoved_union_upperActive G A₀ τ hyA₀
    rwa [hAτ, Finset.union_empty] at hy
  have hwalk : ∀ {a b : P.Vertex n}, G.Walk a b →
      a ∈ upperRemoved G A₀ τ → b ∈ upperRemoved G A₀ τ := fun p ha ↦ by
    induction p with
    | nil => exact ha
    | @cons u v z huv _ ih =>
      apply ih; have hnotU : v ∉ upperUnexplored G A₀ τ := fun hvU ↦
        upperRemoved_no_edge_upperUnexplored G A₀ τ u ha v hvU huv
      have hv : v ∈ upperRemoved G A₀ τ ∪ upperActive G A₀ τ ∪ upperUnexplored G A₀ τ := by
        rw [upperState_union_univ]; exact Finset.mem_univ v
      rw [hAτ, Finset.union_empty] at hv; exact (Finset.mem_union.mp hv).resolve_right hnotU
  exact hwalk w hyR

theorem coe_upperRemoved_stopTime (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) :
    (upperRemoved G A₀ (upperStopTime G A₀) : Set (P.Vertex n)) =
      ⋃ x ∈ A₀, (G.connectedComponentMk x).supp := by
  ext y; simp only [Finset.mem_coe, mem_upperRemoved_stopTime_iff, Set.mem_iUnion,
    SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, exists_prop]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
theorem upperStopTime_singleton_eq_componentSize (G : SimpleGraph (P.Vertex n)) (x : P.Vertex n) :
    upperStopTime G {x} = componentSize G x := by
  rw [← card_upperRemoved_stopTime G {x}, componentSize_def, ← Set.ncard_coe_finset,
    coe_upperRemoved_stopTime]; congr 1; ext y; simp
theorem lt_componentSize_iff_nonempty_upperActive (G : SimpleGraph (P.Vertex n)) (x : P.Vertex n)
    (r : ℕ) : r < componentSize G x ↔ (upperActive G {x} r).Nonempty := by
  rw [← upperStopTime_singleton_eq_componentSize G x, lt_upperStopTime_iff]
theorem componentSize_le_iff_upperStopTime_le (G : SimpleGraph (P.Vertex n)) (x : P.Vertex n)
    (r : ℕ) : componentSize G x ≤ r ↔ upperStopTime G {x} ≤ r := by
  rw [upperStopTime_singleton_eq_componentSize G x]
theorem componentSize_le_iff_upperActive_eq_empty (G : SimpleGraph (P.Vertex n)) (x : P.Vertex n)
    (r : ℕ) : componentSize G x ≤ r ↔ upperActive G {x} r = ∅ := by
  rw [componentSize_le_iff_upperStopTime_le, upperActive_eq_empty_iff]
theorem le_componentSize_iff (G : SimpleGraph (P.Vertex n)) (x : P.Vertex n) (r : ℕ) :
    r ≤ componentSize G x ↔ (upperActive G {x} r).Nonempty ∨ r ≤ upperStopTime G {x} := by
  rw [← upperStopTime_singleton_eq_componentSize G x, ← lt_upperStopTime_iff]; omega

end

end ExplorationCore

/-! ### 2. Deterministic Lower Exploration Process & Comparison -/

section LowerExploration

/-- Target cardinality `⌊(1 - δ) * typeCard n k⌋₊` kept in each unexplored type block. -/
noncomputable def lowerCutoff (P : GraphModelParams) (n : ℕ) (δ : ℝ) (k : Fin P.m) : ℕ :=
  ⌊(1 - δ) * (P.typeCard n k : ℝ)⌋₊
theorem lowerCutoff_def (P : GraphModelParams) (n : ℕ) (δ : ℝ) (k : Fin P.m) :
    lowerCutoff P n δ k = ⌊(1 - δ) * (P.typeCard n k : ℝ)⌋₊ := rfl
theorem lowerCutoff_le_typeCard (P : GraphModelParams) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (k : Fin P.m) : lowerCutoff P n δ k ≤ P.typeCard n k := by
  rw [lowerCutoff_def]; exact Nat.floor_le_of_le (by
    nlinarith [show (0 : ℝ) ≤ (P.typeCard n k : ℝ) from Nat.cast_nonneg _])
theorem lowerCutoff_le_real (P : GraphModelParams) (n : ℕ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (k : Fin P.m) : (lowerCutoff P n δ k : ℝ) ≤ (1 - δ) * (P.a k * n) :=
  (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hδ1) (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (P.ha k).le (Nat.cast_nonneg n)))
      (sub_nonneg.mpr hδ1))

theorem eventually_lowerCutoff_ge (P : GraphModelParams) {δ r : ℝ} (hr : r < 1 - δ) :
    ∀ᶠ n in atTop, ∀ k : Fin P.m, r * (P.a k * n) ≤ (lowerCutoff P n δ k : ℝ) := by
  refine eventually_all.mpr fun k ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 - δ) * ((P.typeCard n k : ℝ) / n))
      atTop (𝓝 ((1 - δ) * P.a k)) := tendsto_const_nhds.mul (P.tendsto_typeCard_div_nat k)
  have hsub : 0 < ((1 - δ) - r) * P.a k := mul_pos (sub_pos.mpr hr) (P.ha k)
  filter_upwards [hlim.eventually (Ioi_mem_nhds (by linarith :
      (r * P.a k + (1 - δ) * P.a k) / 2 < (1 - δ) * P.a k)),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iic_mem_nhds (by linarith : 0 < ((1 - δ) - r) * P.a k / 2)),
    eventually_gt_atTop 0] with n hn1 hn2 hnpos
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hn1' : ((r * P.a k + (1 - δ) * P.a k) / 2) * n < (1 - δ) * (P.typeCard n k : ℝ) := by
    refine (mul_lt_mul_of_pos_right (Set.mem_Ioi.mp hn1) hnr).trans_eq ?_; field_simp [hnr.ne']
  have hgap : 1 ≤ (((1 - δ) - r) * P.a k / 2) * n := by
    have := mul_le_mul_of_nonneg_right (Set.mem_Iic.mp hn2) hnr.le
    refine le_trans ?_ this
    have : (1 / (n : ℝ)) * n = 1 := by field_simp [hnr.ne']
    exact this.ge
  rw [lowerCutoff_def]; linarith [Nat.lt_floor_add_one ((1 - δ) * (P.typeCard n k : ℝ))]

section
variable {P : GraphModelParams} {n : ℕ}

/-- The `k` smallest vertices of `S : Finset (P.Vertex n)`. -/
noncomputable def takeSmallest (S : Finset (P.Vertex n)) (k : ℕ) : Finset (P.Vertex n) :=
  ((S.sort (· ≤ ·)).take k).toFinset
theorem takeSmallest_subset (S : Finset (P.Vertex n)) (k : ℕ) : takeSmallest S k ⊆ S :=
  fun _ hx ↦ (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
theorem card_takeSmallest (S : Finset (P.Vertex n)) (k : ℕ) :
    (takeSmallest S k).card = min k S.card := by
  rw [takeSmallest, List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).take),
    List.length_take, Finset.length_sort]
/-- Type-`k` slice `Û_{t,δ}^{(k)}` of `lowerCutoff P n δ k` smallest vertices of `U ∩ typeSet`. -/
noncomputable def lowerSubsetDeltaType (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (U : Finset (P.Vertex n)) (k : Fin P.m) : Finset (P.Vertex n) :=
  takeSmallest (U ∩ P.typeSet n k) (lowerCutoff P n δ k)
/-- Combined retained unexplored set `Û_{t,δ} = ⋃_k Û_{t,δ}^{(k)}`. -/
noncomputable def lowerSubsetDelta (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (U : Finset (P.Vertex n)) : Finset (P.Vertex n) :=
  Finset.univ.biUnion (lowerSubsetDeltaType P n δ U)
theorem lowerSubsetDeltaType_subset (δ : ℝ) (U : Finset (P.Vertex n)) (k : Fin P.m) :
    lowerSubsetDeltaType P n δ U k ⊆ U ∩ P.typeSet n k := takeSmallest_subset _ _
theorem lowerSubsetDelta_subset (δ : ℝ) (U : Finset (P.Vertex n)) :
    lowerSubsetDelta P n δ U ⊆ U := fun _ hx ↦ by
  rw [lowerSubsetDelta, Finset.mem_biUnion] at hx; obtain ⟨k, -, hxk⟩ := hx
  exact (Finset.mem_inter.mp (lowerSubsetDeltaType_subset δ U k hxk)).1
theorem lowerSubsetDelta_inter_typeSet (δ : ℝ) (U : Finset (P.Vertex n)) (k : Fin P.m) :
    lowerSubsetDelta P n δ U ∩ P.typeSet n k = lowerSubsetDeltaType P n δ U k := by
  ext x; simp only [Finset.mem_inter, lowerSubsetDelta, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  refine ⟨?_, fun hxk ↦ ⟨⟨k, hxk⟩, (Finset.mem_inter.mp (lowerSubsetDeltaType_subset δ U k hxk)).2⟩⟩
  rintro ⟨⟨l, hxl⟩, hxk⟩
  have hl : x.type = l := (P.mem_typeSet_iff n l x).mp
    (Finset.mem_inter.mp (lowerSubsetDeltaType_subset δ U l hxl)).2
  exact (hl.symm.trans ((P.mem_typeSet_iff n k x).mp hxk)) ▸ hxl
theorem card_lowerSubsetDeltaType {δ : ℝ} {U : Finset (P.Vertex n)} {k : Fin P.m}
    (hle : lowerCutoff P n δ k ≤ (U ∩ P.typeSet n k).card) :
    (lowerSubsetDeltaType P n δ U k).card = lowerCutoff P n δ k := by
  rw [lowerSubsetDeltaType, card_takeSmallest, min_eq_left hle]

/-- Continuation predicate on a state `st` for the lower exploration process. -/
noncomputable def canContinueLowerState (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (st : UpperState P n) : Bool := by
  classical
  exact decide (st.A.Nonempty ∧ ∀ k : Fin P.m, lowerCutoff P n δ k ≤ (st.U ∩ P.typeSet n k).card)
theorem canContinueLowerState_eq_true_iff (P : GraphModelParams) (n : ℕ) (δ : ℝ)
    (st : UpperState P n) : canContinueLowerState P n δ st = true ↔
      st.A.Nonempty ∧ ∀ k : Fin P.m, lowerCutoff P n δ k ≤ (st.U ∩ P.typeSet n k).card := by
  classical simp [canContinueLowerState]
/-- Single transition step of the lower exploration process. -/
noncomputable def lowerStep (G : SimpleGraph (P.Vertex n)) (δ : ℝ)
    (st : UpperState P n) : UpperState P n :=
  exploreStep (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G st
theorem lowerStep_of_false (G : SimpleGraph (P.Vertex n)) (δ : ℝ) {st : UpperState P n}
    (h : canContinueLowerState P n δ st = false) : lowerStep G δ st = st :=
  exploreStep_of_not_cond G fun h1 ↦ by rw [h] at h1; cases h1.1
theorem lowerStep_of_true (G : SimpleGraph (P.Vertex n)) (δ : ℝ) {st : UpperState P n}
    (h : canContinueLowerState P n δ st = true)
    [DecidablePred (fun y ↦
      G.Adj (st.A.min' ((canContinueLowerState_eq_true_iff P n δ st).mp h).1) y)] :
    lowerStep G δ st =
      let hA := ((canContinueLowerState_eq_true_iff P n δ st).mp h).1; let v := st.A.min' hA
      let nbh := (lowerSubsetDelta P n δ st.U).filter (fun y ↦ G.Adj v y)
      ⟨insert v st.R, (st.A.erase v) ∪ nbh, st.U \ nbh⟩ :=
  exploreStep_of_cond G ⟨h, ((canContinueLowerState_eq_true_iff P n δ st).mp h).1⟩

/-- Trajectory `t ↦ (R̂_t, Â_t, Û_t)` of the lower exploration process on `G` from `A₀`. -/
noncomputable def lowerExplore (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) : ℕ → UpperState P n :=
  exploreTraj (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀
/-- Removed set `R̂_t`. -/
noncomputable abbrev lowerRemoved (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Finset (P.Vertex n) := (lowerExplore G A₀ δ t).R
/-- Active set `Â_t`. -/
noncomputable abbrev lowerActive (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Finset (P.Vertex n) := (lowerExplore G A₀ δ t).A
/-- Unexplored set `Û_t`. -/
noncomputable abbrev lowerUnexplored (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Finset (P.Vertex n) := (lowerExplore G A₀ δ t).U
/-- Boolean continuation flag at step `t` of the lower exploration process. -/
noncomputable def canContinueLower (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Bool := canContinueLowerState P n δ (lowerExplore G A₀ δ t)
/-- Stopping time `T_W` of the lower exploration process. -/
noncomputable def lowerStopTime (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) : ℕ := exploreStopTime (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀

section LowerAPI
variable (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (δ : ℝ)
@[simp] theorem lowerExplore_zero : lowerExplore G A₀ δ 0 = upperInit P n A₀ := rfl
@[simp] theorem lowerExplore_succ (t : ℕ) :
    lowerExplore G A₀ δ (t + 1) = lowerStep G δ (lowerExplore G A₀ δ t) := rfl
theorem lowerRemoved_def (t : ℕ) : lowerRemoved G A₀ δ t = (lowerExplore G A₀ δ t).R := rfl
theorem lowerActive_def (t : ℕ) : lowerActive G A₀ δ t = (lowerExplore G A₀ δ t).A := rfl
theorem lowerUnexplored_def (t : ℕ) : lowerUnexplored G A₀ δ t = (lowerExplore G A₀ δ t).U := rfl
@[simp] theorem lowerRemoved_zero : lowerRemoved G A₀ δ 0 = ∅ := rfl
@[simp] theorem lowerActive_zero : lowerActive G A₀ δ 0 = A₀ := rfl
@[simp] theorem lowerUnexplored_zero : lowerUnexplored G A₀ δ 0 = Finset.univ \ A₀ := rfl
theorem canContinueLower_eq_true_iff (t : ℕ) :
    canContinueLower G A₀ δ t = true ↔ (lowerActive G A₀ δ t).Nonempty ∧
      ∀ k : Fin P.m, lowerCutoff P n δ k ≤ (lowerUnexplored G A₀ δ t ∩ P.typeSet n k).card :=
  canContinueLowerState_eq_true_iff P n δ (lowerExplore G A₀ δ t)
theorem lowerState_disjoint_RA (t : ℕ) : Disjoint (lowerRemoved G A₀ δ t) (lowerActive G A₀ δ t) :=
  (partitionInv_exploreTraj (lowerSubsetDelta_subset δ) G A₀ t).disj_RA
theorem lowerState_disjoint_RU (t : ℕ) :
    Disjoint (lowerRemoved G A₀ δ t) (lowerUnexplored G A₀ δ t) :=
  (partitionInv_exploreTraj (lowerSubsetDelta_subset δ) G A₀ t).disj_RU
theorem lowerState_disjoint_AU (t : ℕ) :
    Disjoint (lowerActive G A₀ δ t) (lowerUnexplored G A₀ δ t) :=
  (partitionInv_exploreTraj (lowerSubsetDelta_subset δ) G A₀ t).disj_AU
theorem lowerState_union_univ (t : ℕ) :
    lowerRemoved G A₀ δ t ∪ lowerActive G A₀ δ t ∪ lowerUnexplored G A₀ δ t = Finset.univ :=
  (partitionInv_exploreTraj (lowerSubsetDelta_subset δ) G A₀ t).union_univ
theorem lowerRemoved_mono : Monotone (lowerRemoved G A₀ δ) :=
  exploreTraj_removed_mono (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀
theorem lowerUnexplored_antitone : Antitone (lowerUnexplored G A₀ δ) :=
  exploreTraj_unexplored_antitone (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀
theorem canContinueLower_stopTime_eq_false :
    canContinueLower G A₀ δ (lowerStopTime G A₀ δ) = false := by
  have h := Nat.sInf_mem (exploreTraj_exists_stop (cond := canContinueLowerState P n δ)
    (lowerSubsetDelta_subset δ) G A₀)
  exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨ht, ((canContinueLowerState_eq_true_iff P n δ _).mp ht).1⟩
theorem lowerExplore_eq_of_le {t : ℕ} (ht : lowerStopTime G A₀ δ ≤ t) :
    lowerExplore G A₀ δ t = lowerExplore G A₀ δ (lowerStopTime G A₀ δ) :=
  exploreTraj_eq_of_le (lowerSubsetDelta_subset δ) G A₀ ht
theorem canContinueLower_eq_false_iff (t : ℕ) :
    canContinueLower G A₀ δ t = false ↔ lowerStopTime G A₀ δ ≤ t := by
  refine ⟨fun ht ↦ Nat.sInf_le ?_, fun hle ↦ ?_⟩
  · intro h; rw [canContinueLower, lowerExplore] at ht; rw [ht] at h; cases h.1
  · rw [canContinueLower, lowerExplore_eq_of_le G A₀ δ hle]
    exact canContinueLower_stopTime_eq_false G A₀ δ
theorem lt_lowerStopTime_iff (t : ℕ) :
    t < lowerStopTime G A₀ δ ↔ canContinueLower G A₀ δ t = true := by
  rw [← not_iff_not, not_lt, ← canContinueLower_eq_false_iff, Bool.not_eq_true]
theorem card_lowerRemoved (t : ℕ) : (lowerRemoved G A₀ δ t).card = min t (lowerStopTime G A₀ δ) :=
  exploreTraj_card_removed (lowerSubsetDelta_subset δ) G A₀ t
theorem card_lowerRemoved_stopTime :
    (lowerRemoved G A₀ δ (lowerStopTime G A₀ δ)).card = lowerStopTime G A₀ δ := by
  rw [card_lowerRemoved, min_self]
theorem lowerStopTime_le_card : lowerStopTime G A₀ δ ≤ Fintype.card (P.Vertex n) := by
  rw [← card_lowerRemoved_stopTime G A₀ δ]; exact Finset.card_le_univ _
end LowerAPI

/-- Vertex `v̂_{t+1}` chosen by the lower exploration process at step `t`. -/
noncomputable def lowerChosenVertex (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Option (P.Vertex n) :=
  if hc : canContinueLower G A₀ δ t = true then
    some ((lowerActive G A₀ δ t).min' ((canContinueLower_eq_true_iff G A₀ δ t).mp hc).1)
  else if hAU : (lowerActive G A₀ δ t ∪ lowerUnexplored G A₀ δ t).Nonempty then
    some ((lowerActive G A₀ δ t ∪ lowerUnexplored G A₀ δ t).min' hAU) else none
/-- Vertex type `k̂(t) : Fin P.m` of `v̂_{t+1}`. -/
noncomputable def lowerStepType (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (t : ℕ) : Fin P.m :=
  (lowerChosenVertex G A₀ δ t).elim ⟨0, P.hm⟩ GraphModelParams.Vertex.type
theorem lowerChosenVertex_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) {t : ℕ} (ht : t < lowerStopTime G A₀ δ) :
    lowerChosenVertex G A₀ δ t = some ((lowerActive G A₀ δ t).min'
      ((canContinueLower_eq_true_iff G A₀ δ t).mp ((lt_lowerStopTime_iff G A₀ δ t).mp ht)).1) := by
  simp [lowerChosenVertex, (lt_lowerStopTime_iff G A₀ δ t).mp ht]
theorem lowerChosenVertex_mem_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) {t : ℕ} (ht : t < lowerStopTime G A₀ δ) {v : P.Vertex n}
    (hv : lowerChosenVertex G A₀ δ t = some v) : v ∈ lowerActive G A₀ δ t := by
  rw [lowerChosenVertex_of_lt G A₀ δ ht, Option.some.injEq] at hv; exact hv ▸ Finset.min'_mem _ _
theorem lowerStepType_eq_of_chosen (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) {t : ℕ} {v : P.Vertex n} (hv : lowerChosenVertex G A₀ δ t = some v) :
    lowerStepType G A₀ δ t = v.type := by simp [lowerStepType, hv]
theorem lowerRemoved_union_lowerActive_subset_reachable (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) (t : ℕ) :
    ∀ x ∈ lowerRemoved G A₀ δ t ∪ lowerActive G A₀ δ t, ∃ y ∈ A₀, G.Reachable y x :=
  exploreTraj_reachable (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) G A₀ t
theorem lowerRemoved_union_lowerActive_subset_upperRemoved_stopTime
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (δ : ℝ) (t : ℕ) :
    lowerRemoved G A₀ δ t ∪ lowerActive G A₀ δ t ⊆ upperRemoved G A₀ (upperStopTime G A₀) :=
  fun x hx ↦ (mem_upperRemoved_stopTime_iff G A₀ x).mpr
    (lowerRemoved_union_lowerActive_subset_reachable G A₀ δ t x hx)
theorem lowerStopTime_le_upperStopTime (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) : lowerStopTime G A₀ δ ≤ upperStopTime G A₀ := by
  rw [← card_lowerRemoved_stopTime G A₀ δ, ← card_upperRemoved_stopTime G A₀]
  exact Finset.card_le_card (Finset.Subset.trans Finset.subset_union_left
    (lowerRemoved_union_lowerActive_subset_upperRemoved_stopTime G A₀ δ _))
theorem card_lowerRemoved_union_lowerActive_le_componentSize (G : SimpleGraph (P.Vertex n))
    {A₀ : Finset (P.Vertex n)} {x : P.Vertex n} (δ : ℝ) (hsub : ∀ y ∈ A₀, G.Reachable x y)
    (t : ℕ) : (lowerRemoved G A₀ δ t ∪ lowerActive G A₀ δ t).card ≤ componentSize G x := by
  rw [componentSize_def, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite _)
  obtain ⟨y, hyA₀, hyz⟩ := lowerRemoved_union_lowerActive_subset_reachable G A₀ δ t z hz
  simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] using
    ((hsub y hyA₀).trans hyz).symm
theorem card_lowerActive_le_componentSize (G : SimpleGraph (P.Vertex n))
    {A₀ : Finset (P.Vertex n)} {x : P.Vertex n} (δ : ℝ) (hsub : ∀ y ∈ A₀, G.Reachable x y)
    (t : ℕ) : (lowerActive G A₀ δ t).card ≤ componentSize G x :=
  (Finset.card_le_card Finset.subset_union_right).trans
    (card_lowerRemoved_union_lowerActive_le_componentSize G δ hsub t)
theorem lowerChosenVertex_zero (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {δ : ℝ} (h0 : 0 < lowerStopTime G A₀ δ) :
    lowerChosenVertex G A₀ δ 0 = upperChosenVertex G A₀ 0 := by
  rw [lowerChosenVertex_of_lt G A₀ δ h0,
    upperChosenVertex_of_lt G A₀ (h0.trans_le (lowerStopTime_le_upperStopTime G A₀ δ))]; simp
theorem lowerRemoved_one (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {δ : ℝ} (h0 : 0 < lowerStopTime G A₀ δ) : lowerRemoved G A₀ δ 1 = upperRemoved G A₀ 1 := by
  classical
  have hc := (lt_lowerStopTime_iff G A₀ δ 0).mp h0
  have hA := (lt_upperStopTime_iff G A₀ 0).mp (h0.trans_le (lowerStopTime_le_upperStopTime G A₀ δ))
  rw [lowerRemoved_def, lowerExplore_succ, upperRemoved_def, upperExplore_succ,
    lowerStep_of_true G δ hc, upperStep_of_nonempty G hA]; simp
theorem lowerActive_one_subset (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {δ : ℝ} (h0 : 0 < lowerStopTime G A₀ δ) : lowerActive G A₀ δ 1 ⊆ upperActive G A₀ 1 := by
  classical
  have hc := (lt_lowerStopTime_iff G A₀ δ 0).mp h0
  have hA := (lt_upperStopTime_iff G A₀ 0).mp (h0.trans_le (lowerStopTime_le_upperStopTime G A₀ δ))
  rw [lowerActive_def, lowerExplore_succ, upperActive_def, upperExplore_succ,
    lowerStep_of_true G δ hc, upperStep_of_nonempty G hA]
  simp only [lowerExplore_zero, upperExplore_zero, upperInit]
  exact Finset.union_subset_union (by simp)
    (Finset.filter_subset_filter _ (lowerSubsetDelta_subset δ (Finset.univ \ A₀)))

end

end LowerExploration

/-! ### 3. Joint Probability Space, Coupled Random Walks, and Accounting -/

section ProbabilitySpaceAndWalks

/-- One time step of auxiliary Bernoulli ghost variables `ζ_t : (k, y) ↦ Bool`. -/
abbrev GhostStep (P : GraphModelParams) (n : ℕ) := Fin P.m → P.Vertex n → Bool
/-- Product probability measure on `GhostStep P n`. -/
noncomputable def ghostStepMeasure (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    Measure (GhostStep P n) := Measure.pi fun k ↦ Measure.pi fun y ↦
  ProbabilityTheory.bernoulliMeasure true false (clampedProb (P.c k y.type * p))
instance instIsProbabilityMeasureGhostStep (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (ghostStepMeasure P p n) := by
  dsimp only [ghostStepMeasure]; infer_instance

theorem ghostStepMeasure_real_singleton (P : GraphModelParams) (p : ℝ) (n : ℕ)
    (ζ : GhostStep P n) : (ghostStepMeasure P p n).real {ζ} = ∏ k : Fin P.m, ∏ y : P.Vertex n,
      if ζ k y then (clampedProb (P.c k y.type * p) : ℝ)
      else 1 - (clampedProb (P.c k y.type * p) : ℝ) := by
  classical
  have hpi : ∀ k : Fin P.m, (Measure.pi fun y : P.Vertex n ↦
      ProbabilityTheory.bernoulliMeasure true false (clampedProb (P.c k y.type * p))).real
        {ζ k} = ∏ y : P.Vertex n, if ζ k y then (clampedProb (P.c k y.type * p) : ℝ)
        else 1 - (clampedProb (P.c k y.type * p) : ℝ) := fun k ↦ by
    have hs : ({ζ k} : Set (P.Vertex n → Bool)) = Set.pi Set.univ fun y ↦ {ζ k y} := by
      ext f; simp [funext_iff]
    rw [measureReal_def, hs, Measure.pi_pi]; simp_rw [ENNReal.toReal_prod, ← measureReal_def]
    exact Finset.prod_congr rfl fun y _ ↦ by cases h : ζ k y <;> simp
  have hs0 : ({ζ} : Set (GhostStep P n)) = Set.pi Set.univ fun k ↦ {ζ k} := by
    ext f; simp [funext_iff]
  rw [ghostStepMeasure, measureReal_def, hs0, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← measureReal_def, hpi k]

/-- Joint sample space `(G, ζ)`. -/
abbrev ExploreSample (P : GraphModelParams) (n : ℕ) :=
  SimpleGraph (P.Vertex n) × (ℕ → GhostStep P n)
/-- Joint product probability measure `(P.measure (fun _ ↦ p) n).prod (infinitePi ghostStep)`. -/
noncomputable def exploreMeasure (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    Measure (ExploreSample P n) :=
  (P.measure (fun _ ↦ p) n).prod (Measure.infinitePi fun _ ↦ ghostStepMeasure P p n)
instance instIsProbabilityMeasureExploreMeasure (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (exploreMeasure P p n) := by
  dsimp only [exploreMeasure]; infer_instance
theorem exploreMeasure_map_fst (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    (exploreMeasure P p n).map Prod.fst = P.measure (fun _ ↦ p) n := by
  rw [exploreMeasure, Measure.map_fst_prod, measure_univ, one_smul]
theorem exploreMeasure_def (P : GraphModelParams) (p : ℝ) (n : ℕ) :
    exploreMeasure P p n =
      (P.measure (fun _ ↦ p) n).prod (Measure.infinitePi fun _ ↦ ghostStepMeasure P p n) := rfl

section
variable {P : GraphModelParams} {n : ℕ}

/-- Generic vector-valued random walk `t ↦ X_t ∈ ℤ^m`. -/
noncomputable def walkFromOffspring (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (off : ℕ → Fin P.m → ℤ) : ℕ → Fin P.m → ℤ
  | 0, l => ((A₀ ∩ P.typeSet n l).card : ℤ)
  | t + 1, l => walkFromOffspring A₀ st off t l + off t l - if l = st t then 1 else 0
@[simp] theorem walkFromOffspring_zero (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (off : ℕ → Fin P.m → ℤ) (l : Fin P.m) :
    walkFromOffspring A₀ st off 0 l = ((A₀ ∩ P.typeSet n l).card : ℤ) := rfl
@[simp] theorem walkFromOffspring_succ (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (off : ℕ → Fin P.m → ℤ) (t : ℕ) (l : Fin P.m) :
    walkFromOffspring A₀ st off (t + 1) l =
      walkFromOffspring A₀ st off t l + off t l - if l = st t then 1 else 0 := rfl

/-- Step-`t` indicator variable for the upper walk. -/
noncomputable def upperEdgeVar (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n) : Bool := by
  classical
  exact if h : t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t then
    decide (G.Adj ((upperActive G A₀ t).min' ((lt_upperStopTime_iff G A₀ t).mp h.1)) y)
  else ζ t (upperStepType G A₀ t) y
theorem upperEdgeVar_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n)
    (h : t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t) :
    upperEdgeVar G A₀ ζ t y =
      @decide (G.Adj ((upperActive G A₀ t).min' ((lt_upperStopTime_iff G A₀ t).mp h.1)) y)
        (Classical.propDecidable _) := by
  classical exact dite_eq_left h
theorem upperEdgeVar_of_not_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n)
    (h : ¬ (t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t)) :
    upperEdgeVar G A₀ ζ t y = ζ t (upperStepType G A₀ t) y := by
  classical exact dite_eq_right h
theorem upperEdgeVar_congr_ghost (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    {ζ₁ ζ₂ : ℕ → GhostStep P n} {t : ℕ} (hζ : ζ₁ t = ζ₂ t) :
    upperEdgeVar G A₀ ζ₁ t = upperEdgeVar G A₀ ζ₂ t := by
  ext y
  by_cases h : t < upperStopTime G A₀ ∧ y ∈ upperUnexplored G A₀ t
  · rw [upperEdgeVar_of_lt G A₀ ζ₁ t y h, upperEdgeVar_of_lt G A₀ ζ₂ t y h]
  · rw [upperEdgeVar_of_not_lt G A₀ ζ₁ t y h, upperEdgeVar_of_not_lt G A₀ ζ₂ t y h, hζ]

/-- Offspring vector of the upper random walk `S_t`. -/
noncomputable def upperOffspring (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) : ℤ :=
  ∑ y ∈ P.typeSet n l, if upperEdgeVar ω.1 A₀ ω.2 t y then 1 else 0
theorem upperOffspring_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    upperOffspring P A₀ ω t l =
      ∑ y ∈ P.typeSet n l, if upperEdgeVar ω.1 A₀ ω.2 t y then 1 else 0 := rfl

/-- Upper coupled random walk `S_t` starting from `A₀`. -/
noncomputable def upperWalk (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) : ℕ → Fin P.m → ℤ :=
  walkFromOffspring A₀ (fun t ↦ upperStepType ω.1 A₀ t) (upperOffspring P A₀ ω)
theorem upperWalk_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) :
    upperWalk P A₀ ω t =
      walkFromOffspring A₀ (fun s ↦ upperStepType ω.1 A₀ s) (upperOffspring P A₀ ω) t := rfl
@[simp] theorem upperWalk_zero (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (l : Fin P.m) :
    upperWalk P A₀ ω 0 l = ((A₀ ∩ P.typeSet n l).card : ℤ) := rfl
@[simp] theorem upperWalk_succ (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    upperWalk P A₀ ω (t + 1) l = upperWalk P A₀ ω t l + upperOffspring P A₀ ω t l -
      if l = upperStepType ω.1 A₀ t then 1 else 0 := rfl

/-- Candidate unexplored subset for the lower random walk at step `t`. -/
noncomputable def lowerTargetSet (P : GraphModelParams) {n : ℕ} (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) (t : ℕ) : Finset (P.Vertex n) :=
  if t < lowerStopTime G A₀ δ then lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t)
  else Finset.univ.biUnion fun l ↦ takeSmallest (P.typeSet n l) (lowerCutoff P n δ l)
theorem lowerTargetSet_def (P : GraphModelParams) {n : ℕ} (G : SimpleGraph (P.Vertex n))
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) (t : ℕ) :
    lowerTargetSet P G A₀ δ t =
      if t < lowerStopTime G A₀ δ then lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t)
      else Finset.univ.biUnion fun l ↦ takeSmallest (P.typeSet n l) (lowerCutoff P n δ l) := rfl
theorem lowerTargetSet_of_lt (P : GraphModelParams) {n : ℕ} {G : SimpleGraph (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ} (ht : t < lowerStopTime G A₀ δ) :
    lowerTargetSet P G A₀ δ t = lowerSubsetDelta P n δ (lowerUnexplored G A₀ δ t) :=
  ite_eq_left ht
theorem lowerTargetSet_of_ge (P : GraphModelParams) {n : ℕ} {G : SimpleGraph (P.Vertex n)}
    {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ} (ht : lowerStopTime G A₀ δ ≤ t) :
    lowerTargetSet P G A₀ δ t =
      Finset.univ.biUnion fun l ↦ takeSmallest (P.typeSet n l) (lowerCutoff P n δ l) :=
  ite_eq_right ht.not_gt

/-- Step-`t` indicator variable for the lower walk. -/
noncomputable def lowerEdgeVar (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n) : Bool := by
  classical
  exact if h : t < lowerStopTime G A₀ δ then
    decide (G.Adj ((lowerActive G A₀ δ t).min'
      ((canContinueLower_eq_true_iff G A₀ δ t).mp ((lt_lowerStopTime_iff G A₀ δ t).mp h)).1) y)
  else ζ t (lowerStepType G A₀ δ t) y
theorem lowerEdgeVar_of_lt (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n) (h : t < lowerStopTime G A₀ δ) :
    lowerEdgeVar G A₀ δ ζ t y =
      @decide (G.Adj ((lowerActive G A₀ δ t).min'
        ((canContinueLower_eq_true_iff G A₀ δ t).mp ((lt_lowerStopTime_iff G A₀ δ t).mp h)).1) y)
        (Classical.propDecidable _) := by
  classical exact dite_eq_left h
theorem lowerEdgeVar_of_le (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ζ : ℕ → GhostStep P n) (t : ℕ) (y : P.Vertex n) (h : lowerStopTime G A₀ δ ≤ t) :
    lowerEdgeVar G A₀ δ ζ t y = ζ t (lowerStepType G A₀ δ t) y := by
  classical exact dite_eq_right h.not_gt

/-- Offspring vector of the lower random walk `W_t`. -/
noncomputable def lowerOffspring (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) : ℤ :=
  ∑ y ∈ lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l,
    if lowerEdgeVar ω.1 A₀ δ ω.2 t y then 1 else 0
theorem lowerOffspring_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    lowerOffspring P A₀ δ ω t l =
      ∑ y ∈ lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l,
        if lowerEdgeVar ω.1 A₀ δ ω.2 t y then 1 else 0 := rfl

/-- Lower coupled random walk `W_t` starting from `A₀` at truncation `δ`. -/
noncomputable def lowerWalk (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) : ℕ → Fin P.m → ℤ :=
  walkFromOffspring A₀ (fun t ↦ lowerStepType ω.1 A₀ δ t) (lowerOffspring P A₀ δ ω)
theorem lowerWalk_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) (t : ℕ) :
    lowerWalk P A₀ δ ω t =
      walkFromOffspring A₀ (fun s ↦ lowerStepType ω.1 A₀ δ s) (lowerOffspring P A₀ δ ω) t := rfl
@[simp] theorem lowerWalk_zero (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (l : Fin P.m) :
    lowerWalk P A₀ δ ω 0 l = ((A₀ ∩ P.typeSet n l).card : ℤ) := rfl
@[simp] theorem lowerWalk_succ (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    lowerWalk P A₀ δ ω (t + 1) l = lowerWalk P A₀ δ ω t l + lowerOffspring P A₀ δ ω t l -
      if l = lowerStepType ω.1 A₀ δ t then 1 else 0 := rfl

/-- Inner product `u · v = ∑ l, P.perronVec l * v l`. -/
noncomputable def uDotVec (P : GraphModelParams) (v : Fin P.m → ℤ) : ℝ :=
  ∑ l : Fin P.m, P.perronVec l * (v l : ℝ)
theorem uDotVec_def (P : GraphModelParams) (v : Fin P.m → ℤ) :
    uDotVec P v = ∑ l : Fin P.m, P.perronVec l * (v l : ℝ) := rfl
/-- Scalar projection `u · S_t`. -/
noncomputable def uDotS (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) : ℝ := uDotVec P (upperWalk P A₀ ω t)
theorem uDotS_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) : uDotS P A₀ ω t = uDotVec P (upperWalk P A₀ ω t) := rfl
/-- Scalar projection `u · W_t`. -/
noncomputable def uDotW (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) (t : ℕ) : ℝ := uDotVec P (lowerWalk P A₀ δ ω t)
theorem uDotW_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) (t : ℕ) :
    uDotW P A₀ δ ω t = uDotVec P (lowerWalk P A₀ δ ω t) := rfl
/-- Cumulative explored-type weight `∑_{i < t} u_{st i}`. -/
noncomputable def stepITerm (P : GraphModelParams) (st : ℕ → Fin P.m) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, P.perronVec (st i)
theorem stepITerm_def (P : GraphModelParams) (st : ℕ → Fin P.m) (t : ℕ) :
    stepITerm P st t = ∑ i ∈ Finset.range t, P.perronVec (st i) := rfl
@[simp] theorem stepITerm_zero (P : GraphModelParams) (st : ℕ → Fin P.m) :
    stepITerm P st 0 = 0 := by simp [stepITerm]
@[simp] theorem stepITerm_succ (P : GraphModelParams) (st : ℕ → Fin P.m) (t : ℕ) :
    stepITerm P st (t + 1) = stepITerm P st t + P.perronVec (st t) := by
  simp [stepITerm, Finset.sum_range_succ]
/-- Cumulative explored-type weight `I_t` for the upper process. -/
noncomputable def upperITerm (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) : ℝ := stepITerm P (fun i ↦ upperStepType ω.1 A₀ i) t
theorem upperITerm_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) :
    upperITerm P A₀ ω t = stepITerm P (fun i ↦ upperStepType ω.1 A₀ i) t := rfl
@[simp] theorem upperITerm_zero (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) : upperITerm P A₀ ω 0 = 0 := by simp [upperITerm]
@[simp] theorem upperITerm_succ (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) :
    upperITerm P A₀ ω (t + 1) = upperITerm P A₀ ω t + P.perronVec (upperStepType ω.1 A₀ t) := by
  simp [upperITerm]
/-- Cumulative explored-type weight `Î_t` for the lower process. -/
noncomputable def lowerITerm (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) (t : ℕ) : ℝ := stepITerm P (fun i ↦ lowerStepType ω.1 A₀ δ i) t
theorem lowerITerm_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n)) (δ : ℝ)
    (ω : ExploreSample P n) (t : ℕ) :
    lowerITerm P A₀ δ ω t = stepITerm P (fun i ↦ lowerStepType ω.1 A₀ δ i) t := rfl
@[simp] theorem lowerITerm_zero (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) : lowerITerm P A₀ δ ω 0 = 0 := by simp [lowerITerm]
@[simp] theorem lowerITerm_succ (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) :
    lowerITerm P A₀ δ ω (t + 1) =
      lowerITerm P A₀ δ ω t + P.perronVec (lowerStepType ω.1 A₀ δ t) := by
  simp [lowerITerm]
/-- Compensated process `X_t = u · S_t - ∑_{i < t} (n p μ - 1) u_{k(i)}`. -/
noncomputable def upperMartingale (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (p : ℝ) (ω : ExploreSample P n) (t : ℕ) : ℝ :=
  uDotS P A₀ ω t - ∑ i ∈ Finset.range t, ((n : ℝ) * p * P.perronRoot - 1) *
    P.perronVec (upperStepType ω.1 A₀ i)
theorem upperMartingale_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (p : ℝ) (ω : ExploreSample P n) (t : ℕ) :
    upperMartingale P A₀ p ω t = uDotS P A₀ ω t - ∑ i ∈ Finset.range t,
      ((n : ℝ) * p * P.perronRoot - 1) * P.perronVec (upperStepType ω.1 A₀ i) := rfl
/-- Extended-natural hitting time `inf {t : S_t = 0}` for the upper random walk. -/
noncomputable def upperWalkStopTime (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) : ℕ∞ := sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ upperWalk P A₀ ω k = 0}
theorem upperWalkStopTime_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) :
    upperWalkStopTime P A₀ ω = sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ upperWalk P A₀ ω k = 0} := rfl
/-- Extended-natural hitting time `inf {t : W_t = 0}` for the lower random walk. -/
noncomputable def lowerWalkStopTime (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ lowerWalk P A₀ δ ω k = 0}
theorem lowerWalkStopTime_def (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (δ : ℝ) (ω : ExploreSample P n) :
    lowerWalkStopTime P A₀ δ ω = sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ lowerWalk P A₀ δ ω k = 0} := rfl
/-- Truncated hitting time `min {t ≤ N | X t = 0}` (defaulting to `N` if never zero). -/
noncomputable def truncatedHitZero (X : ℕ → Fin P.m → ℤ) (N : ℕ) : ℕ := by
  classical exact if h : ∃ t ≤ N, X t = 0 then Nat.find h else N
theorem truncatedHitZero_le (X : ℕ → Fin P.m → ℤ) (N : ℕ) : truncatedHitZero X N ≤ N := by
  classical unfold truncatedHitZero; split_ifs with h <;> [exact (Nat.find_spec h).1; exact le_rfl]
theorem truncatedHitZero_of_not_exists (X : ℕ → Fin P.m → ℤ) (N : ℕ)
    (h : ¬ ∃ t ≤ N, X t = 0) : truncatedHitZero X N = N := by
  classical exact dite_eq_right h
theorem truncatedHitZero_eq_zero_of_exists (X : ℕ → Fin P.m → ℤ) (N : ℕ)
    (h : ∃ t ≤ N, X t = 0) : X (truncatedHitZero X N) = 0 := by
  classical
  have hd : truncatedHitZero X N = Nat.find h := dite_eq_left h
  rw [hd]; exact (Nat.find_spec h).2
theorem truncatedHitZero_min_of_exists (X : ℕ → Fin P.m → ℤ) (N : ℕ) {s : ℕ}
    (hs : s ≤ N) (hs0 : X s = 0) : truncatedHitZero X N ≤ s := by
  classical
  have h : ∃ t ≤ N, X t = 0 := ⟨s, hs, hs0⟩
  have hd : truncatedHitZero X N = Nat.find h := dite_eq_left h
  rw [hd]; exact Nat.find_min' h ⟨hs, hs0⟩
theorem truncatedHitZero_le_iff_of_lt (X : ℕ → Fin P.m → ℤ) {N t : ℕ} (ht : t < N) :
    truncatedHitZero X N ≤ t ↔ ∃ s ≤ t, X s = 0 := by
  by_cases ex : ∃ s ≤ N, X s = 0
  · refine ⟨fun hle ↦ ⟨truncatedHitZero X N, hle, truncatedHitZero_eq_zero_of_exists X N ex⟩, ?_⟩
    rintro ⟨s, hs, hs0⟩
    exact (truncatedHitZero_min_of_exists X N (hs.trans ht.le) hs0).trans hs
  · rw [truncatedHitZero_of_not_exists X N ex]
    exact ⟨fun hN ↦ False.elim (ht.not_ge hN),
      fun ⟨s, hs, hs0⟩ ↦ False.elim (ex ⟨s, hs.trans ht.le, hs0⟩)⟩
theorem truncatedHitZero_congr {X₁ X₂ : ℕ → Fin P.m → ℤ} {N : ℕ}
    (hX : ∀ s ≤ N, X₁ s = X₂ s) : truncatedHitZero X₁ N = truncatedHitZero X₂ N := by
  by_cases h1 : ∃ s ≤ N, X₁ s = 0
  · obtain ⟨s, hs, hs0⟩ := h1
    have h2 : ∃ s ≤ N, X₂ s = 0 := ⟨s, hs, (hX s hs) ▸ hs0⟩
    refine le_antisymm ?_ ?_
    · exact truncatedHitZero_min_of_exists X₁ N (truncatedHitZero_le X₂ N)
        ((hX _ (truncatedHitZero_le X₂ N)).trans (truncatedHitZero_eq_zero_of_exists X₂ N h2))
    · exact truncatedHitZero_min_of_exists X₂ N (truncatedHitZero_le X₁ N)
        ((hX _ (truncatedHitZero_le X₁ N)).symm.trans
          (truncatedHitZero_eq_zero_of_exists X₁ N ⟨s, hs, hs0⟩))
  · have h2 : ¬ ∃ s ≤ N, X₂ s = 0 := fun ⟨s, hs, hs0⟩ ↦ h1 ⟨s, hs, (hX s hs).trans hs0⟩
    rw [truncatedHitZero_of_not_exists X₁ N h1, truncatedHitZero_of_not_exists X₂ N h2]

theorem uDotVec_walk_step (st : ℕ → Fin P.m) (off : ℕ → Fin P.m → ℤ) (A₀ : Finset (P.Vertex n))
    (t : ℕ) : uDotVec P (walkFromOffspring A₀ st off (t + 1)) -
      uDotVec P (walkFromOffspring A₀ st off t) =
      (∑ l : Fin P.m, P.perronVec l * (off t l : ℝ)) - P.perronVec (st t) := by
  simp only [uDotVec, ← Finset.sum_sub_distrib, walkFromOffspring_succ]
  have h1 : ∀ l : Fin P.m, P.perronVec l * ((walkFromOffspring A₀ st off t l + off t l -
      (if l = st t then (1 : ℤ) else 0) : ℤ) : ℝ) -
      P.perronVec l * (walkFromOffspring A₀ st off t l : ℝ) =
      P.perronVec l * (off t l : ℝ) - if l = st t then P.perronVec (st t) else 0 := fun l ↦ by
    split_ifs with h <;> [subst h; skip] <;> push_cast <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
theorem uDotVec_walk_add_stepITerm_mono (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (off : ℕ → Fin P.m → ℤ) (hoff : ∀ t l, 0 ≤ off t l) :
    Monotone (fun t ↦ uDotVec P (walkFromOffspring A₀ st off t) + stepITerm P st t) :=
  monotone_nat_of_le_succ fun t ↦ by
    have hdiff := uDotVec_walk_step st off A₀ t
    have hI : stepITerm P st (t + 1) = stepITerm P st t + P.perronVec (st t) :=
      Finset.sum_range_succ _ _
    have hnn : 0 ≤ ∑ l : Fin P.m, P.perronVec l * (off t l : ℝ) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (P.perronVec_nonneg l) (Int.cast_nonneg_iff.mpr (hoff t l))
    linarith
theorem uDotS_add_upperITerm_mono (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) :
    Monotone (fun t ↦ uDotS P A₀ ω t + upperITerm P A₀ ω t) :=
  uDotVec_walk_add_stepITerm_mono A₀ _ _ fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
theorem uDotW_add_lowerITerm_mono (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n) :
    Monotone (fun t ↦ uDotW P A₀ δ ω t + lowerITerm P A₀ δ ω t) :=
  uDotVec_walk_add_stepITerm_mono A₀ _ _ fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma erase_inter_card (A : Finset (P.Vertex n)) (v : P.Vertex n) (hv : v ∈ A)
    (l k : Fin P.m) (hk : k = v.type) :
    ((A.erase v ∩ P.typeSet n l).card : ℤ) =
      ((A ∩ P.typeSet n l).card : ℤ) - if l = k then 1 else 0 := by
  classical
  rw [show A.erase v ∩ P.typeSet n l = (A ∩ P.typeSet n l).erase v by ext y; simp]
  by_cases hl : l = k
  · have hv' : v ∈ A ∩ P.typeSet n l :=
      Finset.mem_inter.mpr ⟨hv, (P.mem_typeSet_iff n l v).mpr (hl.trans hk).symm⟩
    have hpos : 1 ≤ (A ∩ P.typeSet n l).card := Finset.card_pos.mpr ⟨v, hv'⟩
    rw [Finset.card_erase_of_mem hv']; zify [hpos]; simp [hl]
  · have hv' : v ∉ A ∩ P.typeSet n l := fun h ↦
      hl ((P.mem_typeSet_iff n l v).mp (Finset.mem_inter.mp h).2 ▸ hk).symm
    rw [Finset.erase_eq_of_notMem hv']; simp [hl]

private lemma filter_inter_eq_inter_filter (S T : Finset (P.Vertex n)) (p : P.Vertex n → Prop)
    [DecidablePred p] : S.filter p ∩ T = (S ∩ T).filter p := by
  ext y; simp only [Finset.mem_inter, Finset.mem_filter]; exact and_right_comm

/-- Active type-`l` counts along `exploreTraj` are bounded above by `walkFromOffspring`. -/
theorem exploreTraj_active_le_walk {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) [DecidableRel G.Adj] (A₀ : Finset (P.Vertex n))
    (st : ℕ → Fin P.m) (off : ℕ → Fin P.m → ℤ)
    (hst : ∀ t (ht : t < exploreStopTime cond mask G A₀),
      st t = ((exploreTraj cond mask G A₀ t).A.min'
        ((lt_exploreStopTime_iff hmask G A₀ t).mp ht).2).type)
    (hoff : ∀ t l (ht : t < exploreStopTime cond mask G A₀),
      (((mask (exploreTraj cond mask G A₀ t).U ∩ P.typeSet n l).filter (fun y ↦
        G.Adj ((exploreTraj cond mask G A₀ t).A.min'
          ((lt_exploreStopTime_iff hmask G A₀ t).mp ht).2) y)).card : ℤ) ≤ off t l) :
    ∀ {t : ℕ}, t ≤ exploreStopTime cond mask G A₀ → ∀ l : Fin P.m,
      (((exploreTraj cond mask G A₀ t).A ∩ P.typeSet n l).card : ℤ) ≤
        walkFromOffspring A₀ st off t l := by
  intro t ht l
  induction t generalizing l with
  | zero => simp [exploreTraj, upperInit, walkFromOffspring]
  | succ t ih =>
    classical
    have htlt : t < exploreStopTime cond mask G A₀ := Nat.lt_of_succ_le ht
    have hc := (lt_exploreStopTime_iff hmask G A₀ t).mp htlt
    set v := (exploreTraj cond mask G A₀ t).A.min' hc.2
    rw [exploreTraj, exploreStep_of_cond G hc, Finset.union_inter_distrib_right]
    have hu : (((((exploreTraj cond mask G A₀ t).A.erase v ∩ P.typeSet n l) ∪
        ((mask (exploreTraj cond mask G A₀ t).U).filter (fun y ↦ G.Adj v y) ∩
          P.typeSet n l)).card : ℤ)) ≤
        (((exploreTraj cond mask G A₀ t).A.erase v ∩ P.typeSet n l).card : ℤ) +
        (((mask (exploreTraj cond mask G A₀ t).U).filter (fun y ↦ G.Adj v y) ∩
          P.typeSet n l).card : ℤ) := by exact_mod_cast Finset.card_union_le _ _
    have hle := hoff t l htlt
    rw [← filter_inter_eq_inter_filter _ _ (fun y ↦ G.Adj v y)] at hle
    rw [walkFromOffspring_succ]; linarith [erase_inter_card (exploreTraj cond mask G A₀ t).A v
      (Finset.min'_mem _ hc.2) l (st t) (hst t htlt), ih htlt.le l]

/-- Exact equality between active type-`l` counts along `exploreTraj` and `walkFromOffspring`
whenever offspring match graph neighborhoods up to `M ≤ exploreStopTime`. -/
theorem exploreTraj_active_eq_walk {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) [DecidableRel G.Adj] (A₀ : Finset (P.Vertex n))
    (st : ℕ → Fin P.m) (off : ℕ → Fin P.m → ℤ) {M : ℕ}
    (hM : M ≤ exploreStopTime cond mask G A₀)
    (hst : ∀ t (ht : t < exploreStopTime cond mask G A₀),
      st t = ((exploreTraj cond mask G A₀ t).A.min'
        ((lt_exploreStopTime_iff hmask G A₀ t).mp ht).2).type)
    (hoff : ∀ t l (ht : t < M),
      (((mask (exploreTraj cond mask G A₀ t).U ∩ P.typeSet n l).filter (fun y ↦
        G.Adj ((exploreTraj cond mask G A₀ t).A.min'
          ((lt_exploreStopTime_iff hmask G A₀ t).mp (ht.trans_le hM)).2) y)).card : ℤ) = off t l) :
    ∀ {t : ℕ}, t ≤ M → ∀ l : Fin P.m,
      (((exploreTraj cond mask G A₀ t).A ∩ P.typeSet n l).card : ℤ) =
        walkFromOffspring A₀ st off t l := by
  intro t ht l
  induction t generalizing l with
  | zero => simp [exploreTraj, upperInit, walkFromOffspring]
  | succ t ih =>
    classical
    have htM : t < M := Nat.lt_of_succ_le ht
    have htlt : t < exploreStopTime cond mask G A₀ := htM.trans_le hM
    have hc := (lt_exploreStopTime_iff hmask G A₀ t).mp htlt
    set v := (exploreTraj cond mask G A₀ t).A.min' hc.2
    have hdisj : Disjoint ((exploreTraj cond mask G A₀ t).A.erase v ∩ P.typeSet n l)
        ((mask (exploreTraj cond mask G A₀ t).U).filter (fun y ↦ G.Adj v y) ∩ P.typeSet n l) :=
      (partitionInv_exploreTraj hmask G A₀ t).disj_AU.mono
        (Finset.inter_subset_left.trans (Finset.erase_subset _ _))
        (Finset.inter_subset_left.trans ((Finset.filter_subset _ _).trans (hmask _)))
    rw [exploreTraj, exploreStep_of_cond G hc, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint hdisj]
    push_cast; rw [walkFromOffspring_succ]
    have heq := hoff t l htM; rw [← filter_inter_eq_inter_filter _ _ (fun y ↦ G.Adj v y)] at heq
    linarith [erase_inter_card (exploreTraj cond mask G A₀ t).A v (Finset.min'_mem _ hc.2)
      l (st t) (hst t htlt), ih htM.le l]

/-- The Perron-weighted count of removed vertices equals `stepITerm` up to `exploreStopTime`. -/
theorem removed_inter_typeSet_sum {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} (hmask : ∀ U, mask U ⊆ U)
    (G : SimpleGraph (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (st : ℕ → Fin P.m)
    (hst : ∀ t (ht : t < exploreStopTime cond mask G A₀),
      st t = ((exploreTraj cond mask G A₀ t).A.min'
        ((lt_exploreStopTime_iff hmask G A₀ t).mp ht).2).type)
    {t : ℕ} (ht : t ≤ exploreStopTime cond mask G A₀) :
    ∑ l : Fin P.m, P.perronVec l *
      (((exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l).card : ℝ) = stepITerm P st t := by
  induction t with
  | zero => simp [exploreTraj, upperInit, stepITerm]
  | succ t ih =>
    classical
    have htlt : t < exploreStopTime cond mask G A₀ := Nat.lt_of_succ_le ht
    have hc := (lt_exploreStopTime_iff hmask G A₀ t).mp htlt
    set v := (exploreTraj cond mask G A₀ t).A.min' hc.2
    have hvR : v ∉ (exploreTraj cond mask G A₀ t).R := Finset.disjoint_right.mp
      (partitionInv_exploreTraj hmask G A₀ t).disj_RA (Finset.min'_mem _ hc.2)
    have hk := hst t htlt
    have hcardR : ∀ l : Fin P.m,
        (((exploreTraj cond mask G A₀ (t + 1)).R ∩ P.typeSet n l).card : ℝ) =
        (((exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l).card : ℝ) +
          if l = st t then 1 else 0 := fun l ↦ by
      rw [exploreTraj, exploreStep_of_cond G hc]
      change ((insert v (exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l).card : ℝ) = _
      by_cases hl : l = st t
      · have hvty : v ∈ P.typeSet n l := (P.mem_typeSet_iff n l v).mpr (hl.trans hk).symm
        rw [show insert v (exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l =
            insert v ((exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l) by ext y; simp [hvty],
          Finset.card_insert_of_notMem (fun h ↦ hvR (Finset.mem_inter.mp h).1)]; simp [hl]
      · have hvty : v ∉ P.typeSet n l := fun h ↦ hl ((P.mem_typeSet_iff n l v).mp h ▸ hk).symm
        rw [show insert v (exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l =
            (exploreTraj cond mask G A₀ t).R ∩ P.typeSet n l by
            ext y; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ hvty (h ▸ h2)), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩]; simp [hl]
    simp_rw [hcardR, mul_add, Finset.sum_add_distrib, ih htlt.le, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact (Finset.sum_range_succ _ _).symm

theorem upperActive_card_le_upperWalk (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) :
    ∀ {t : ℕ}, t ≤ upperStopTime ω.1 A₀ →
      ∀ l : Fin P.m, ((upperActive ω.1 A₀ t ∩ P.typeSet n l).card : ℤ) ≤ upperWalk P A₀ ω t l := by
  classical
  intro t ht l
  refine exploreTraj_active_le_walk (mask := id) (fun _ _ h ↦ h) ω.1 A₀
    (fun s ↦ upperStepType ω.1 A₀ s) (upperOffspring P A₀ ω) (fun s hs ↦ ?_) (fun s l hs ↦ ?_)
    ht l
  · rw [upperStepType_eq_of_chosen ω.1 A₀ (upperChosenVertex_of_lt ω.1 A₀ hs)]; rfl
  · rw [upperOffspring, Finset.card_filter, Nat.cast_sum]
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun _ _ _ ↦ by split_ifs <;> norm_num))
    have hyU : y ∈ upperUnexplored ω.1 A₀ s := (Finset.mem_inter.mp hy).1
    have hs' : s < upperStopTime ω.1 A₀ := hs
    simp only [upperEdgeVar, hs', hyU, and_self, dite_true]; dsimp only [upperActive, upperExplore]
    by_cases h1 : ω.1.Adj ((exploreTraj upperCond id ω.1 A₀ s).A.min'
      ((lt_exploreStopTime_iff (fun _ _ h ↦ h) ω.1 A₀ s).mp hs).2) y <;> simp [h1]

theorem upperStopTime_le_upperWalkStopTime (A₀ : Finset (P.Vertex n)) (ω : ExploreSample P n) :
    (upperStopTime ω.1 A₀ : ℕ∞) ≤ upperWalkStopTime P A₀ ω := by
  refine le_sInf ?_; rintro t ⟨k, rfl, hk⟩; norm_cast; by_contra hlt
  have hkt := not_le.mp hlt; obtain ⟨v, hv⟩ := (lt_upperStopTime_iff ω.1 A₀ k).mp hkt
  have hpos : (0 : ℤ) < upperWalk P A₀ ω k v.type := by
    have h1 := upperActive_card_le_upperWalk A₀ ω hkt.le v.type
    have hc := Finset.card_pos.mpr
      ⟨v, Finset.mem_inter.mpr ⟨hv, (P.mem_typeSet_iff n v.type v).mpr rfl⟩⟩
    omega
  rw [hk] at hpos; exact lt_irrefl _ hpos

theorem eq_A_eq_W (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n) :
    ∀ {t : ℕ}, t ≤ lowerStopTime ω.1 A₀ δ →
      ∀ l : Fin P.m, ((lowerActive ω.1 A₀ δ t ∩ P.typeSet n l).card : ℤ) =
        lowerWalk P A₀ δ ω t l := by
  classical
  intro t ht l
  refine exploreTraj_active_eq_walk (mask := lowerSubsetDelta P n δ) (lowerSubsetDelta_subset δ)
    ω.1 A₀ (fun s ↦ lowerStepType ω.1 A₀ δ s) (lowerOffspring P A₀ δ ω) le_rfl
    (fun s hs ↦ ?_) (fun s l hs ↦ ?_) ht l
  · rw [lowerStepType_eq_of_chosen ω.1 A₀ δ (lowerChosenVertex_of_lt ω.1 A₀ δ hs)]; rfl
  · have hs' : s < lowerStopTime ω.1 A₀ δ := hs
    rw [lowerOffspring, lowerTargetSet, Finset.card_filter, Nat.cast_sum]; simp only [hs', ite_true]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [lowerEdgeVar, hs', dite_true]; dsimp only [lowerActive, lowerExplore]
    by_cases h1 : ω.1.Adj ((exploreTraj (canContinueLowerState P n δ)
      (lowerSubsetDelta P n δ) ω.1 A₀ s).A.min'
      ((lt_exploreStopTime_iff (lowerSubsetDelta_subset δ) ω.1 A₀ s).mp hs).2) y <;> simp [h1]

theorem lowerUnexplored_card_add_eq (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n)
    {t : ℕ} (ht : t ≤ lowerStopTime ω.1 A₀ δ) (l : Fin P.m) :
    ((lowerUnexplored ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) + (lowerWalk P A₀ δ ω t l : ℝ) +
      ((lowerRemoved ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) = (P.typeCard n l : ℝ) := by
  have huniv := lowerState_union_univ ω.1 A₀ δ t
  have hU_RA : Disjoint (lowerRemoved ω.1 A₀ δ t ∪ lowerActive ω.1 A₀ δ t)
      (lowerUnexplored ω.1 A₀ δ t) := Finset.disjoint_union_left.mpr
    ⟨lowerState_disjoint_RU ω.1 A₀ δ t, lowerState_disjoint_AU ω.1 A₀ δ t⟩
  have hpart : (lowerRemoved ω.1 A₀ δ t ∩ P.typeSet n l).card +
      (lowerActive ω.1 A₀ δ t ∩ P.typeSet n l).card +
      (lowerUnexplored ω.1 A₀ δ t ∩ P.typeSet n l).card = P.typeCard n l := by
    rw [← P.card_typeSet n l, ← Finset.card_union_of_disjoint
      ((lowerState_disjoint_RA ω.1 A₀ δ t).mono Finset.inter_subset_left Finset.inter_subset_left),
      ← Finset.card_union_of_disjoint (hU_RA.mono
        (fun _ h ↦ by simp only [Finset.mem_inter, Finset.mem_union] at h ⊢; tauto)
        Finset.inter_subset_left)]
    congr 1; ext y; have hy : y ∈ lowerRemoved ω.1 A₀ δ t ∪ lowerActive ω.1 A₀ δ t ∪
        lowerUnexplored ω.1 A₀ δ t := by rw [huniv]; exact Finset.mem_univ y
    simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢; tauto
  have hAW : ((lowerActive ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) = (lowerWalk P A₀ δ ω t l : ℝ) :=
    by exact_mod_cast eq_A_eq_W A₀ δ ω ht l
  have hpartR : ((lowerRemoved ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) +
      ((lowerActive ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) +
      ((lowerUnexplored ω.1 A₀ δ t ∩ P.typeSet n l).card : ℝ) = (P.typeCard n l : ℝ) := by
    exact_mod_cast hpart
  linarith

theorem lt_lowerStopTime_of_nonzero_and_uDotW_le (hconn : P.IsConnectedCollapsed)
    (A₀ : Finset (P.Vertex n)) (δ : ℝ) (ω : ExploreSample P n) (N : ℕ)
    (hnonzero : ∀ s ≤ N, lowerWalk P A₀ δ ω s ≠ 0)
    (hcap : ∀ l : Fin P.m, uDotW P A₀ δ ω N + lowerITerm P A₀ δ ω N ≤
      P.uMin * ((P.typeCard n l : ℝ) - (lowerCutoff P n δ l : ℝ))) :
    N < lowerStopTime ω.1 A₀ δ := by
  by_contra hle; rw [not_lt] at hle; set τ := lowerStopTime ω.1 A₀ δ
  have hAne : (lowerActive ω.1 A₀ δ τ).Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hnonzero τ hle; ext l; have h := eq_A_eq_W A₀ δ ω le_rfl l
    rw [show lowerActive ω.1 A₀ δ τ = ∅ from hne, Finset.empty_inter, Finset.card_empty,
      Nat.cast_zero] at h; exact h.symm
  have hR_sum : ∑ l : Fin P.m, P.perronVec l *
      ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ) = lowerITerm P A₀ δ ω τ := by
    rw [lowerITerm, lowerRemoved_def]
    refine removed_inter_typeSet_sum (lowerSubsetDelta_subset δ) ω.1 A₀
      (fun t ↦ lowerStepType ω.1 A₀ δ t) (fun t ht ↦ ?_) le_rfl
    rw [lowerStepType_eq_of_chosen ω.1 A₀ δ (lowerChosenVertex_of_lt ω.1 A₀ δ ht)]; rfl
  have hU_ge : ∀ l : Fin P.m, lowerCutoff P n δ l ≤
      (lowerUnexplored ω.1 A₀ δ τ ∩ P.typeSet n l).card := fun l ↦ by
    have hmon := uDotW_add_lowerITerm_mono A₀ δ ω hle
    have hWnn : ∀ k, (0 : ℝ) ≤ lowerWalk P A₀ δ ω τ k := fun k ↦ by
      rw [← eq_A_eq_W A₀ δ ω le_rfl k]; exact Nat.cast_nonneg _
    have hterm : P.uMin * ((lowerWalk P A₀ δ ω τ l : ℝ) +
        ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ)) ≤
        uDotW P A₀ δ ω τ + lowerITerm P A₀ δ ω τ := by
      rw [uDotW, uDotVec, ← hR_sum, ← Finset.sum_add_distrib]
      have hsingle : P.uMin * ((lowerWalk P A₀ δ ω τ l : ℝ) +
          ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ)) ≤
          P.perronVec l * ((lowerWalk P A₀ δ ω τ l : ℝ) +
          ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ)) :=
        mul_le_mul_of_nonneg_right (P.uMin_le_perronVec l) (add_nonneg (hWnn l) (Nat.cast_nonneg _))
      exact (hsingle.trans (le_of_eq (mul_add _ _ _))).trans (Finset.single_le_sum
        (f := fun k ↦ P.perronVec k * (lowerWalk P A₀ δ ω τ k : ℝ) + P.perronVec k *
          ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n k).card : ℝ)) (fun k _ ↦ add_nonneg
          (mul_nonneg (P.perronVec_nonneg k) (hWnn k))
          (mul_nonneg (P.perronVec_nonneg k) (Nat.cast_nonneg _))) (Finset.mem_univ l))
    have huMin : 0 < P.uMin := P.uMin_pos hconn
    have hsumR : (lowerWalk P A₀ δ ω τ l : ℝ) +
        ((lowerRemoved ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ) ≤
        (P.typeCard n l : ℝ) - (lowerCutoff P n δ l : ℝ) := by nlinarith [hcap l]
    exact_mod_cast show (lowerCutoff P n δ l : ℝ) ≤
      ((lowerUnexplored ω.1 A₀ δ τ ∩ P.typeSet n l).card : ℝ) by
      linarith [lowerUnexplored_card_add_eq A₀ δ ω le_rfl l]
  have htrue : canContinueLower ω.1 A₀ δ τ = true :=
    (canContinueLower_eq_true_iff ω.1 A₀ δ τ).mpr ⟨hAne, hU_ge⟩
  rw [canContinueLower_stopTime_eq_false ω.1 A₀ δ] at htrue; cases htrue

/-- Ghost birth event before time `min t τ`. -/
def hasUpperGhostBirth (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) (t : ℕ) : Prop :=
  ∃ s < min t (upperStopTime ω.1 A₀),
    ∃ y ∈ Finset.univ \ upperUnexplored ω.1 A₀ s, ω.2 s (upperStepType ω.1 A₀ s) y = true

theorem upperWalk_eq_upperActive_of_not_hasUpperGhostBirth (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) {t : ℕ} (hno : ¬ hasUpperGhostBirth P A₀ ω t) :
    ∀ {s : ℕ}, s ≤ min t (upperStopTime ω.1 A₀) → ∀ l : Fin P.m,
      upperWalk P A₀ ω s l = ((upperActive ω.1 A₀ s ∩ P.typeSet n l).card : ℤ) := by
  classical
  intro s hs l
  refine (exploreTraj_active_eq_walk (mask := id) (fun _ _ h ↦ h) ω.1 A₀
    (fun i ↦ upperStepType ω.1 A₀ i) (upperOffspring P A₀ ω) (min_le_right _ _)
    (fun i hi ↦ ?_) (fun i l hi ↦ ?_) hs l).symm
  · rw [upperStepType_eq_of_chosen ω.1 A₀ (upperChosenVertex_of_lt ω.1 A₀ hi)]; rfl
  · have hiτ : i < upperStopTime ω.1 A₀ := hi.trans_le (min_le_right _ _)
    have hghost : ∀ y ∈ P.typeSet n l,
        upperEdgeVar ω.1 A₀ ω.2 i y = true ↔ y ∈ upperUnexplored ω.1 A₀ i ∧
          ω.1.Adj ((upperActive ω.1 A₀ i).min' ((lt_upperStopTime_iff ω.1 A₀ i).mp hiτ)) y := by
      intro y _; by_cases hyU : y ∈ upperUnexplored ω.1 A₀ i
      · simp [upperEdgeVar, hiτ, hyU]
      · refine ⟨fun ht ↦ False.elim (hno ⟨i, hi, y, by simp [hyU], ?_⟩),
          fun h ↦ False.elim (hyU h.1)⟩
        simpa [upperEdgeVar, hiτ, hyU] using ht
    have hset : (P.typeSet n l).filter (fun y ↦ upperEdgeVar ω.1 A₀ ω.2 i y = true) =
        (id (exploreTraj upperCond id ω.1 A₀ i).U ∩ P.typeSet n l).filter (fun y ↦
          ω.1.Adj ((exploreTraj upperCond id ω.1 A₀ i).A.min'
            ((lt_exploreStopTime_iff (fun _ _ h ↦ h) ω.1 A₀ i).mp hiτ).2) y) := by
      ext y; simp only [id_eq, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨hy1, hy2⟩ ↦ let h := (hghost y hy1).mp hy2; ⟨⟨h.1, hy1⟩, h.2⟩,
        fun ⟨⟨hyU, hy1⟩, hadj⟩ ↦ ⟨hy1, (hghost y hy1).mpr ⟨hyU, hadj⟩⟩⟩
    have hoff1 : upperOffspring P A₀ ω i l = ∑ y ∈ P.typeSet n l,
        ((if upperEdgeVar ω.1 A₀ ω.2 i y = true then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      rw [upperOffspring]
      exact Finset.sum_congr rfl fun y _ ↦ by cases upperEdgeVar ω.1 A₀ ω.2 i y <;> simp
    rw [hoff1, ← Nat.cast_sum, ← Finset.card_filter, hset]

theorem upperWalkStopTime_le_of_not_hasUpperGhostBirth (A₀ : Finset (P.Vertex n))
    (ω : ExploreSample P n) {t : ℕ} (hτ : upperStopTime ω.1 A₀ ≤ t)
    (hno : ¬ hasUpperGhostBirth P A₀ ω t) :
    upperWalkStopTime P A₀ ω ≤ (upperStopTime ω.1 A₀ : ℕ∞) := by
  refine sInf_le ⟨upperStopTime ω.1 A₀, rfl, funext fun l ↦ ?_⟩
  rw [upperWalk_eq_upperActive_of_not_hasUpperGhostBirth A₀ ω hno (le_min hτ le_rfl),
    upperActive_stopTime_eq_empty]; simp

end

end ProbabilitySpaceAndWalks

/-! ### 4. Filtrations, Conditional Factorization, Supermartingale, and MGF Bounds -/

section FiltrationsAndMGF

section
variable {P : GraphModelParams} {n : ℕ}

/-- Prefix history `(s ↦ exploreTraj ... s, s ↦ ζ s)` up to step `t`. -/
noncomputable def exploreHist (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ)
    (ω : ExploreSample P n) :
    (Fin (t + 1) → UpperState P n) × (Fin t → GhostStep P n) :=
  (fun s ↦ exploreTraj cond mask ω.1 A₀ s.1, fun s ↦ ω.2 s.1)

theorem exploreHist_def (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (A₀ : Finset (P.Vertex n)) (t : ℕ)
    (ω : ExploreSample P n) :
    exploreHist cond mask A₀ t ω =
      (fun s ↦ exploreTraj cond mask ω.1 A₀ s.1, fun s ↦ ω.2 s.1) := rfl

theorem exploreHist_eq_of_restrict {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)} {t M : ℕ}
    (ht : t ≤ M) {ω₁ ω₂ : ExploreSample P n} (hG : ω₁.1 = ω₂.1)
    (hζ : (Finset.range M).restrict ω₁.2 = (Finset.range M).restrict ω₂.2) :
    exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ := by
  rw [exploreHist_def, exploreHist_def]
  exact Prod.ext (funext fun _ ↦ by rw [hG]) (funext fun s ↦ funext fun k ↦ funext fun y ↦
    congrFun (congrFun (congrFun hζ ⟨s.1, Finset.mem_range.mpr (lt_of_lt_of_le s.2 ht)⟩) k) y)

/-- Discrete filtration generated by `exploreHist cond mask A₀`. -/
noncomputable def exploreFiltration (cond : UpperState P n → Bool)
    (mask : Finset (P.Vertex n) → Finset (P.Vertex n)) (A₀ : Finset (P.Vertex n)) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExploreSample P n)) where
  seq t := MeasurableSpace.comap (exploreHist cond mask A₀ t) ⊤
  mono' s t hst := by
    let proj : (Fin (t + 1) → UpperState P n) × (Fin t → GhostStep P n) →
        (Fin (s + 1) → UpperState P n) × (Fin s → GhostStep P n) :=
      fun p ↦ (fun i ↦ p.1 (Fin.castLE (Nat.succ_le_succ hst) i), fun i ↦ p.2 (Fin.castLE hst i))
    have hcomp : exploreHist cond mask A₀ s = proj ∘ exploreHist cond mask A₀ t := rfl
    change MeasurableSpace.comap (exploreHist cond mask A₀ s) ⊤ ≤
      MeasurableSpace.comap (exploreHist cond mask A₀ t) ⊤
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (fun _ _ ↦ trivial)
  le' t := by
    classical
    let proj : ExploreSample P n → SimpleGraph (P.Vertex n) × (Fin t → GhostStep P n) :=
      fun ω ↦ (ω.1, fun s ↦ ω.2 s.1)
    have hproj : Measurable proj := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s.1).comp measurable_snd)
    let lift : SimpleGraph (P.Vertex n) × (Fin t → GhostStep P n) →
        (Fin (t + 1) → UpperState P n) × (Fin t → GhostStep P n) :=
      fun p ↦ (fun s ↦ exploreTraj cond mask p.1 A₀ s.1, p.2)
    have hcomp : exploreHist cond mask A₀ t = lift ∘ proj := rfl
    intro S hS; rcases hS with ⟨T, -, rfl⟩
    rw [hcomp, Set.preimage_comp]
    exact ((Set.toFinite (lift ⁻¹' T)).measurableSet).preimage hproj

end

end FiltrationsAndMGF

end Papers.arxiv_2411_02898
