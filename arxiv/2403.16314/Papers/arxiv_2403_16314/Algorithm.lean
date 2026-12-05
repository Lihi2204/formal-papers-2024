module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_16314.Defs
public import Papers.arxiv_2403_16314.DynamicProgram
public import Papers.arxiv_2403_16314.Dominance
public import Papers.arxiv_2403_16314.VectorSorting
public import Papers.arxiv_2403_16314.MonotoneDeque
public import Papers.arxiv_2403_16314.MonotoneRebordering

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_16314.Swoveland

/-!
# Algorithm 1 and Theorem 4 for ELS-PL (`arXiv:2403.16314`, Section 5.2)

This module assembles the complete exact algorithm (**Algorithm 1**, `main.tex:559-592`) for the
Economic Lot-Sizing problem with Piecewise Linear production costs (`ELSPLInstance T m`) and
proves **Theorem 4 (`main.tex:546-548`)**:

1. **Step 1 (`computeFBarTable`, `computeFHatTable`, `main.tex:561, 587`)**: bottom-up dynamic
   programming tables computing `f̄_{u, i}(n)` and `f̂_{j, v}(N)` over all arrangement vectors in
   `O((m + 1) · T^{m + 2})` steps.
2. **Step 2 (`sortAllVectors`, Lemma 3, `main.tex:561-562`)**: shift-and-merge sorting of all
   `Π̂'_t` (by `Î_t`) and `Π̃'_t` (by `Ĩ_t`) in `O((m + 1) · T^{m + 2})` steps.
3. **Step 3 (`alg3Loop`, `computeMu`, `computeGTable`, `sweepFixedT`, `main.tex:563-591`)**:
   backward induction from `u = T - 1` down to `u = 0`, combining Appendix B boundary cases (`M_u`)
   with the Section 5.1 monotonic rebordering sweep (`sweepFixedT`) at each interior period
   `t = u + 1 < T - 1`, in `O((m + 1) · T^{m + 2})` total steps.
4. **Theorem 4 (`algorithm1_correct`, `algorithm1_solves_elspl`, `algorithm1_time_le`,
   `algorithm1_time_isBigO`)**: exact optimality and unconditional `O(T^{m + 2})` time complexity.
5. **Joint non-vacuity witness (`elspl_joint_nonvacuity_witness`)**: a concrete non-degenerate
   3-period, 3-piece instance satisfying all hypotheses simultaneously.

## Main definitions

* `Papers.arxiv_2403_16314.computeFBarTable`, `computeFHatTable`: Step 1 bottom-up DP tables.
* `Papers.arxiv_2403_16314.computeMu`, `computeGTable`, `alg3Loop`: Step 3 subroutines.
* `Papers.arxiv_2403_16314.algorithm1`: Complete Algorithm 1 in `TimeM ℕ`.

## Main results

* `Papers.arxiv_2403_16314.algorithm1_correct`: `⟪algorithm1 inst⟫ u = Ψ_u` for all `u ≤ T`.
* `Papers.arxiv_2403_16314.algorithm1_solves_elspl`: Theorem 4 optimality for ELS-PL.
* `Papers.arxiv_2403_16314.algorithm1_time_le`, `algorithm1_time_isBigO`: Theorem 4 complexity.
* `Papers.arxiv_2403_16314.elspl_joint_nonvacuity_witness`: non-degenerate non-vacuity witness.
-/

public section

namespace Papers.arxiv_2403_16314

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Timed List Infimum, Table-Filling, and Cardinality Helpers -/

/-- Compute the infimum of `f` over a list `xs`, ticking `c` per element. -/
noncomputable def timedListInf {α : Type*} (c : ℕ) (f : α → WithTop ℝ) :
    List α → TimeM ℕ (WithTop ℝ)
  | [] => pure ⊤
  | x :: xs => do
      TimeM.tick c
      let rest ← timedListInf c f xs
      return min (f x) rest

/-- Return value of `timedListInf`. -/
private theorem ret_timedListInf {α : Type*} (c : ℕ) (f : α → WithTop ℝ) (xs : List α) :
    ⟪timedListInf c f xs⟫ = listInf f xs := by
  induction xs with
  | nil => simp [timedListInf]
  | cons x xs ih => simp [timedListInf, ih]

/-- Time of `timedListInf`. -/
private theorem time_timedListInf {α : Type*} (c : ℕ) (f : α → WithTop ℝ) (xs : List α) :
    (timedListInf c f xs).time = c * xs.length := by
  induction xs with
  | nil => simp [timedListInf]
  | cons x xs ih =>
    simp only [timedListInf, time_bind, time_tick, time_pure, add_zero, ih, List.length_cons]
    ring

/-- Compute the infimum of a timed computation `f` over a list `xs`, ticking `1` per combine. -/
noncomputable def timedListInfM {α : Type*} (f : α → TimeM ℕ (WithTop ℝ)) :
    List α → TimeM ℕ (WithTop ℝ)
  | [] => pure ⊤
  | x :: xs => do
      let v ← f x
      let rest ← timedListInfM f xs
      TimeM.tick 1
      return min v rest

/-- Return value of `timedListInfM`. -/
private theorem ret_timedListInfM {α : Type*} (f : α → TimeM ℕ (WithTop ℝ)) (xs : List α) :
    ⟪timedListInfM f xs⟫ = listInf (fun x ↦ ⟪f x⟫) xs := by
  induction xs with
  | nil => simp [timedListInfM]
  | cons x xs ih => simp [timedListInfM, ih]

/-- Time of `timedListInfM`. -/
private theorem time_timedListInfM {α : Type*} (f : α → TimeM ℕ (WithTop ℝ)) (xs : List α) :
    (timedListInfM f xs).time = (xs.map fun x ↦ (f x).time + 1).sum := by
  induction xs with
  | nil => simp [timedListInfM]
  | cons x xs ih =>
    simp only [timedListInfM, time_bind, time_tick, time_pure, add_zero, ih, List.map_cons,
      List.sum_cons]
    ring

/-- Populate a function table over a list of keys by evaluating `eval` on each element. -/
noncomputable def fillLayer.{u} {α β : Type u} [DecidableEq α]
    (eval : α → TimeM ℕ β) : List α → (α → β) → TimeM ℕ (α → β)
  | [], tbl => pure tbl
  | x :: xs, tbl => do
      let v ← eval x
      fillLayer eval xs (Function.update tbl x v)

/-- Specification and exact time of `fillLayer`. -/
private theorem fillLayer_spec.{u} {α β : Type u} [DecidableEq α]
    (eval : α → TimeM ℕ β) (xs : List α) (tbl : α → β) :
    (∀ x ∈ xs, ⟪fillLayer eval xs tbl⟫ x = ⟪eval x⟫) ∧
    (∀ x ∉ xs, ⟪fillLayer eval xs tbl⟫ x = tbl x) ∧
    (fillLayer eval xs tbl).time = (xs.map fun x ↦ (eval x).time).sum := by
  induction xs generalizing tbl with
  | nil =>
    exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ rfl, by simp [fillLayer]⟩
  | cons y ys ih =>
    obtain ⟨ih_in, ih_out, ih_time⟩ := ih (Function.update tbl y ⟪eval y⟫)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · simp only [fillLayer, ret_bind]
      by_cases hys : x ∈ ys
      · exact ih_in x hys
      · have hxy : x = y := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · rfl
          · exact absurd hmem hys
        subst hxy
        rw [ih_out x hys]
        simp
    · simp only [fillLayer, ret_bind]
      have hne : x ≠ y := fun h ↦ hx (h ▸ List.mem_cons_self ..)
      have hys : x ∉ ys := fun h ↦ hx (List.mem_cons_of_mem y h)
      rw [ih_out x hys]
      simp [hne]
    · simp only [fillLayer, time_bind, List.map_cons, List.sum_cons]
      rw [ih_time]

/-- `listInf` of a guarded function equals the `Finset.inf` over the filtered set. -/
private lemma listInf_filter_eq_finset_inf {α : Type*}
    {xs : List α} {S : Finset α} (hmem : ∀ x, x ∈ xs ↔ x ∈ S)
    (P : α → Prop) [DecidablePred P] (f : α → WithTop ℝ) :
    listInf (fun x ↦ if P x then f x else ⊤) xs = (S.filter P).inf f := by
  apply le_antisymm
  · refine Finset.le_inf fun x hx ↦ ?_
    have hx' := Finset.mem_filter.mp hx
    have hle := listInf_le (f := fun x ↦ if P x then f x else ⊤) ((hmem x).mpr hx'.1)
    simpa [hx'.2] using hle
  · rw [le_listInf_iff]
    intro x hx
    by_cases hp : P x
    · simp only [hp, ↓reduceIte]
      exact Finset.inf_le (Finset.mem_filter.mpr ⟨(hmem x).mp hx, hp⟩)
    · simp [hp]

/-- `listInf` over a list with the same membership as `S` equals `S.inf`. -/
private lemma listInf_eq_finset_inf_of_mem {α : Type*} {xs : List α} {S : Finset α}
    (hmem : ∀ x, x ∈ xs ↔ x ∈ S) (f : α → WithTop ℝ) :
    listInf f xs = S.inf f := by
  apply le_antisymm
  · exact Finset.le_inf fun x hx ↦ listInf_le ((hmem x).mpr hx)
  · rw [le_listInf_iff]
    intro x hx
    exact Finset.inf_le ((hmem x).mp hx)

/-- Helper converting a `List.range` mapped sum into a `Finset.range` sum. -/
private lemma list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- `enumPiK m k` is always nonempty (`1 ≤ (enumPiK m k).length`). -/
private lemma one_le_length_enumPiK (m k : ℕ) : 1 ≤ (enumPiK m k).length := by
  have hmem : (k • basisVec 0 : ArrVec m) ∈ enumPiK m k := by
    rw [mem_enumPiK, mem_PiK, nu_eq_sum]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [basisVec_self]
    · intro τ _ hτ; simp [basisVec_of_ne hτ]
    · intro h; exact absurd (Finset.mem_univ 0) h
  exact List.length_pos_of_mem hmem

/-- Sum of `|Π_j|` for `j ≤ K` equals `|Π_{≤ K}| ≤ (K + 1)^{m+1}`. -/
private lemma sum_length_enumPiK_le (m K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (enumPiK m j).length ≤ (K + 1) ^ (m + 1) := by
  have hsplit : PiLe m K = (Finset.range (K + 1)).biUnion (PiK m) := by
    ext n
    simp only [mem_PiLe, Finset.mem_biUnion, Finset.mem_range, mem_PiK]
    exact ⟨fun h ↦ ⟨nu n, by omega, rfl⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) (PiK m) := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun n hni hnj ↦
      hne ((mem_PiK.mp hni).symm.trans (mem_PiK.mp hnj))
  have hsum : ∑ j ∈ Finset.range (K + 1), (enumPiK m j).length = (PiLe m K).card := by
    rw [hsplit, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun j _ ↦ length_enumPiK m j
  rw [hsum]
  exact card_PiLe_le m K

/-! ### Step 1: Bottom-Up DP Tables `computeFBarTable` & `computeFHatTable` (`main.tex:561, 587`) -/

/-- Single transition of Eq. (6) for `f̄_{u, i + 1}(n)`, taking `3 * (m + 1)` ticks. -/
noncomputable def fBarStepVal {T m : ℕ} (inst : ELSPCInstance T m) (u i : ℕ) (hi : i < T)
    (prev : ArrVec m → WithTop ℝ) (n : ArrVec m) : TimeM ℕ (WithTop ℝ) :=
  timedListInf 3
    (fun τ : Fin (m + 1) ↦
      if 1 ≤ n τ then
        prev (n - basisVec τ) +
        inst.prodCostExt ⟨i, hi⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨i, hi⟩
          (omega inst.breakpoints n - cumDemand inst.demand u (i + 1)) : WithTop ℝ)
      else ⊤)
    (List.finRange (m + 1))

/-- Compute `f̄_{u, i}(n)` bottom-up for `i = u, ..., u + len` (`u + len ≤ T`). -/
noncomputable def computeFBarRow {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    (len : ℕ) → u + len ≤ T → TimeM ℕ (ℕ → ArrVec m → WithTop ℝ)
  | 0, _ => do
      TimeM.tick 1
      return fun i n ↦ if i = u ∧ n = 0 then (0 : ℝ) else ⊤
  | k + 1, hlen => do
      let tbl ← computeFBarRow inst u k (by omega)
      let row ← fillLayer (fBarStepVal inst u (u + k) (by omega) (tbl (u + k)))
        (enumPiK m (k + 1)) (fun _ ↦ ⊤)
      return fun i ↦ if i = u + k + 1 then row else tbl i

/-- Correctness and time bound for `computeFBarRow`. -/
private theorem computeFBarRow_spec {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    ∀ (len : ℕ) (hlen : u + len ≤ T),
      (∀ i, u ≤ i → i ≤ u + len → ∀ n : ArrVec m,
        ⟪computeFBarRow inst u len hlen⟫ i n = fBar inst u i n) ∧
      (computeFBarRow inst u len hlen).time ≤
        3 * (m + 1) * ∑ j ∈ Finset.range (len + 1), (enumPiK m j).length := by
  intro len
  induction len with
  | zero =>
    intro hlen
    refine ⟨fun i hi1 hi2 n ↦ ?_, ?_⟩
    · have hi : i = u := by omega
      subst hi
      simp [computeFBarRow, fBar_self]
    · simp only [computeFBarRow, time_bind, time_tick, time_pure, add_zero, zero_add,
        Finset.range_one, Finset.sum_singleton]
      have h1 : 1 ≤ (enumPiK m 0).length := one_le_length_enumPiK m 0
      nlinarith
  | succ k ih =>
    intro hlen
    obtain ⟨ih_val, ih_time⟩ := ih (by omega)
    let tbl := ⟪computeFBarRow inst u k (by omega)⟫
    let stepEval := fBarStepVal inst u (u + k) (by omega) (tbl (u + k))
    have hfl := fillLayer_spec stepEval (enumPiK m (k + 1)) (fun _ ↦ ⊤)
    refine ⟨fun i hi1 hi2 n ↦ ?_, ?_⟩
    · simp only [computeFBarRow, ret_bind, ret_pure]
      by_cases hi_eq : i = u + k + 1
      · subst hi_eq
        simp only [↓reduceIte]
        by_cases hn : n ∈ enumPiK m (k + 1)
        · rw [hfl.1 n hn]
          rw [fBar_succ inst (by omega : u ≤ u + k) (by omega : u + k < T) n]
          unfold stepEval fBarStepVal
          rw [ret_timedListInf, listInf_filter_eq_finset_inf
            (S := Finset.univ) (fun τ ↦ by simp)]
          refine Finset.inf_congr rfl fun τ _ ↦ ?_
          dsimp only [tbl]
          rw [ih_val (u + k) (by omega) (by omega) (n - basisVec τ)]
        · rw [hfl.2.1 n hn]
          have hnu : nu n ≠ u + k + 1 - u := by
            intro h
            exact hn (mem_enumPiK.mpr (mem_PiK.mpr (by omega)))
          exact (fBar_eq_top_of_nu_ne inst (by omega) hnu).symm
      · simp only [hi_eq, ↓reduceIte]
        exact ih_val i hi1 (by omega) n
    · simp only [computeFBarRow, time_bind, time_pure, add_zero]
      have hstep_time : ∀ n : ArrVec m, (stepEval n).time = 3 * (m + 1) := fun n ↦ by
        simp [stepEval, fBarStepVal, time_timedListInf]
      have hfl_time : (fillLayer stepEval (enumPiK m (k + 1)) (fun _ ↦ ⊤)).time =
          3 * (m + 1) * (enumPiK m (k + 1)).length := by
        rw [hfl.2.2]
        have hmap : ((enumPiK m (k + 1)).map fun n ↦ (stepEval n).time) =
            List.replicate (enumPiK m (k + 1)).length (3 * (m + 1)) := by
          refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
          simp [hstep_time]
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
      rw [hfl_time, Finset.sum_range_succ]
      calc (computeFBarRow inst u k (by omega)).time +
            3 * (m + 1) * (enumPiK m (k + 1)).length
          ≤ 3 * (m + 1) * ∑ j ∈ Finset.range (k + 1), (enumPiK m j).length +
            3 * (m + 1) * (enumPiK m (k + 1)).length := Nat.add_le_add_right ih_time _
        _ = 3 * (m + 1) * (∑ j ∈ Finset.range (k + 1), (enumPiK m j).length +
            (enumPiK m (k + 1)).length) := by ring

/-- Auxiliary loop filling `computeFBarTable` for `u = 0, ..., r - 1`. -/
noncomputable def computeFBarTableAux {T m : ℕ} (inst : ELSPCInstance T m) :
    (r : ℕ) → r ≤ T + 1 → TimeM ℕ (ℕ → ℕ → ArrVec m → WithTop ℝ)
  | 0, _ => pure (fun _ _ _ ↦ ⊤)
  | r + 1, hr => do
      let tbl ← computeFBarTableAux inst r (by omega)
      let row ← computeFBarRow inst r (T - r) (by omega)
      return fun u ↦ if u = r then row else tbl u

/-- Step 1a (`main.tex:561, 587`): compute the entire forward DP table `f̄_{u, i}(n)` for all
`0 ≤ u ≤ i ≤ T`. -/
noncomputable def computeFBarTable {T m : ℕ} (inst : ELSPCInstance T m) :
    TimeM ℕ (ℕ → ℕ → ArrVec m → WithTop ℝ) :=
  computeFBarTableAux inst (T + 1) le_rfl

/-- Inductive specification of `computeFBarTableAux`. -/
private theorem computeFBarTableAux_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    ∀ (r : ℕ) (hr : r ≤ T + 1),
      (∀ u i, u < r → u ≤ i → i ≤ T → ∀ n : ArrVec m,
        ⟪computeFBarTableAux inst r hr⟫ u i n = fBar inst u i n) ∧
      (computeFBarTableAux inst r hr).time ≤ r * (3 * (m + 1) * (T + 1) ^ (m + 1)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    exact ⟨fun u _ hu ↦ by omega, by simp [computeFBarTableAux]⟩
  | succ r ih =>
    intro hr
    obtain ⟨ih_val, ih_time⟩ := ih (by omega)
    have hrow := computeFBarRow_spec inst r (T - r) (by omega)
    refine ⟨fun u i hu hui hiT n ↦ ?_, ?_⟩
    · simp only [computeFBarTableAux, ret_bind, ret_pure]
      by_cases hur : u = r
      · subst hur
        simp only [↓reduceIte]
        exact hrow.1 i hui (by omega) n
      · simp only [hur, ↓reduceIte]
        exact ih_val u i (by omega) hui hiT n
    · simp only [computeFBarTableAux, time_bind, time_pure, add_zero]
      have hrow_t : (computeFBarRow inst r (T - r) (by omega)).time ≤
          3 * (m + 1) * (T + 1) ^ (m + 1) := by
        calc (computeFBarRow inst r (T - r) (by omega)).time
            ≤ 3 * (m + 1) * ∑ j ∈ Finset.range (T - r + 1), (enumPiK m j).length := hrow.2
          _ ≤ 3 * (m + 1) * (T - r + 1) ^ (m + 1) :=
              Nat.mul_le_mul_left _ (sum_length_enumPiK_le m (T - r))
          _ ≤ 3 * (m + 1) * (T + 1) ^ (m + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (m + 1))
      calc (computeFBarTableAux inst r (by omega)).time +
            (computeFBarRow inst r (T - r) (by omega)).time
          ≤ r * (3 * (m + 1) * (T + 1) ^ (m + 1)) + 3 * (m + 1) * (T + 1) ^ (m + 1) :=
            Nat.add_le_add ih_time hrow_t
        _ = (r + 1) * (3 * (m + 1) * (T + 1) ^ (m + 1)) := by ring

/-- Exactness and `O((m + 1) · T^{m+2})` time bound for `computeFBarTable`. -/
theorem computeFBarTable_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    (∀ u i, u ≤ i → i ≤ T → ∀ n : ArrVec m, ⟪computeFBarTable inst⟫ u i n = fBar inst u i n) ∧
    (computeFBarTable inst).time ≤ 3 * (m + 1) * (T + 1) ^ (m + 2) := by
  obtain ⟨hval, htime⟩ := computeFBarTableAux_spec inst (T + 1) le_rfl
  refine ⟨fun u i hui hiT n ↦ hval u i (by omega) hui hiT n, ?_⟩
  calc (computeFBarTable inst).time
      ≤ (T + 1) * (3 * (m + 1) * (T + 1) ^ (m + 1)) := htime
    _ = 3 * (m + 1) * (T + 1) ^ (m + 2) := by rw [pow_succ]; ring

/-- Single transition of Eq. (8) for `f̂_{j, v}(N)`, taking `3 * (m + 1)` ticks. -/
noncomputable def fHatStepVal {T m : ℕ} (inst : ELSPCInstance T m) (j v : ℕ) (hj : j < T)
    (next : ArrVec m → WithTop ℝ) (N : ArrVec m) : TimeM ℕ (WithTop ℝ) :=
  timedListInf 3
    (fun τ : Fin (m + 1) ↦
      if 1 ≤ N τ then
        next (N - basisVec τ) +
        inst.prodCostExt ⟨j, hj⟩ (inst.breakpoints.val τ) +
        (inst.invCost ⟨j, hj⟩
          (cumDemand inst.demand (j + 1) v -
            omega inst.breakpoints (N - basisVec τ)) : WithTop ℝ)
      else ⊤)
    (List.finRange (m + 1))

/-- Compute `f̂_{j, v}(N)` bottom-up for `j = v, v - 1, ..., v - len` (`len ≤ v ≤ T`). -/
noncomputable def computeFHatRow {T m : ℕ} (inst : ELSPCInstance T m) (v : ℕ) (hv : v ≤ T) :
    (len : ℕ) → len ≤ v → TimeM ℕ (ℕ → ArrVec m → WithTop ℝ)
  | 0, _ => do
      TimeM.tick 1
      return fun j N ↦ if j = v ∧ N = 0 then (0 : ℝ) else ⊤
  | k + 1, hlen => do
      let tbl ← computeFHatRow inst v hv k (by omega)
      let j := v - (k + 1)
      let row ← fillLayer (fHatStepVal inst j v (by omega) (tbl (j + 1)))
        (enumPiK m (k + 1)) (fun _ ↦ ⊤)
      return fun j' ↦ if j' = j then row else tbl j'

/-- Correctness and time bound for `computeFHatRow`. -/
private theorem computeFHatRow_spec {T m : ℕ} (inst : ELSPCInstance T m) (v : ℕ) (hv : v ≤ T) :
    ∀ (len : ℕ) (hlen : len ≤ v),
      (∀ j, v - len ≤ j → j ≤ v → ∀ N : ArrVec m,
        ⟪computeFHatRow inst v hv len hlen⟫ j N = fHat inst j v N) ∧
      (computeFHatRow inst v hv len hlen).time ≤
        3 * (m + 1) * ∑ s ∈ Finset.range (len + 1), (enumPiK m s).length := by
  intro len
  induction len with
  | zero =>
    intro hlen
    refine ⟨fun j hj1 hj2 N ↦ ?_, ?_⟩
    · have hj : j = v := by omega
      subst hj
      simp [computeFHatRow, fHat_self]
    · simp only [computeFHatRow, time_bind, time_tick, time_pure, add_zero, zero_add,
        Finset.range_one, Finset.sum_singleton]
      have h1 : 1 ≤ (enumPiK m 0).length := one_le_length_enumPiK m 0
      nlinarith
  | succ k ih =>
    intro hlen
    obtain ⟨ih_val, ih_time⟩ := ih (by omega)
    let tbl := ⟪computeFHatRow inst v hv k (by omega)⟫
    let j0 := v - (k + 1)
    let stepEval := fHatStepVal inst j0 v (by omega) (tbl (j0 + 1))
    have hfl := fillLayer_spec stepEval (enumPiK m (k + 1)) (fun _ ↦ ⊤)
    refine ⟨fun j hj1 hj2 N ↦ ?_, ?_⟩
    · simp only [computeFHatRow, ret_bind, ret_pure]
      by_cases hj_eq : j = j0
      · subst hj_eq
        simp only [j0, ↓reduceIte]
        by_cases hN : N ∈ enumPiK m (k + 1)
        · rw [hfl.1 N hN]
          rw [fHat_step inst (by omega : j0 < v) hv N]
          unfold stepEval fHatStepVal
          rw [ret_timedListInf, listInf_filter_eq_finset_inf
            (S := Finset.univ) (fun τ ↦ by simp)]
          refine Finset.inf_congr rfl fun τ _ ↦ ?_
          dsimp only [tbl]
          rw [ih_val (j0 + 1) (by omega) (by omega) (N - basisVec τ)]
        · rw [hfl.2.1 N hN]
          have hnu : nu N ≠ v - j0 := by
            intro h
            exact hN (mem_enumPiK.mpr (mem_PiK.mpr (by omega)))
          exact (fHat_eq_top_of_nu_ne inst (by omega) hnu).symm
      · have hj_ne : j ≠ v - (k + 1) := hj_eq
        simp only [hj_ne, ↓reduceIte]
        exact ih_val j (by omega) hj2 N
    · simp only [computeFHatRow, time_bind, time_pure, add_zero]
      have hstep_time : ∀ N : ArrVec m, (stepEval N).time = 3 * (m + 1) := fun N ↦ by
        simp [stepEval, fHatStepVal, time_timedListInf]
      have hfl_time : (fillLayer stepEval (enumPiK m (k + 1)) (fun _ ↦ ⊤)).time =
          3 * (m + 1) * (enumPiK m (k + 1)).length := by
        rw [hfl.2.2]
        have hmap : ((enumPiK m (k + 1)).map fun N ↦ (stepEval N).time) =
            List.replicate (enumPiK m (k + 1)).length (3 * (m + 1)) := by
          refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
          simp [hstep_time]
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
      rw [hfl_time, Finset.sum_range_succ]
      calc (computeFHatRow inst v hv k (by omega)).time +
            3 * (m + 1) * (enumPiK m (k + 1)).length
          ≤ 3 * (m + 1) * ∑ s ∈ Finset.range (k + 1), (enumPiK m s).length +
            3 * (m + 1) * (enumPiK m (k + 1)).length := Nat.add_le_add_right ih_time _
        _ = 3 * (m + 1) * (∑ s ∈ Finset.range (k + 1), (enumPiK m s).length +
            (enumPiK m (k + 1)).length) := by ring

/-- Auxiliary loop filling `computeFHatTable` for `v = 0, ..., r - 1`. -/
noncomputable def computeFHatTableAux {T m : ℕ} (inst : ELSPCInstance T m) :
    (r : ℕ) → r ≤ T + 1 → TimeM ℕ (ℕ → ℕ → ArrVec m → WithTop ℝ)
  | 0, _ => pure (fun _ _ _ ↦ ⊤)
  | r + 1, hr => do
      let tbl ← computeFHatTableAux inst r (by omega)
      let row ← computeFHatRow inst r (by omega) r le_rfl
      return fun j v ↦ if v = r then row j else tbl j v

/-- Step 1b (`main.tex:561, 587`): compute the entire backward DP table `f̂_{j, v}(N)` for all
`0 ≤ j ≤ v ≤ T`. -/
noncomputable def computeFHatTable {T m : ℕ} (inst : ELSPCInstance T m) :
    TimeM ℕ (ℕ → ℕ → ArrVec m → WithTop ℝ) :=
  computeFHatTableAux inst (T + 1) le_rfl

/-- Inductive specification of `computeFHatTableAux`. -/
private theorem computeFHatTableAux_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    ∀ (r : ℕ) (hr : r ≤ T + 1),
      (∀ j v, v < r → j ≤ v → ∀ N : ArrVec m,
        ⟪computeFHatTableAux inst r hr⟫ j v N = fHat inst j v N) ∧
      (computeFHatTableAux inst r hr).time ≤ r * (3 * (m + 1) * (T + 1) ^ (m + 1)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    exact ⟨fun _ v hv ↦ by omega, by simp [computeFHatTableAux]⟩
  | succ r ih =>
    intro hr
    obtain ⟨ih_val, ih_time⟩ := ih (by omega)
    have hrow := computeFHatRow_spec inst r (by omega) r le_rfl
    refine ⟨fun j v hv hjv N ↦ ?_, ?_⟩
    · simp only [computeFHatTableAux, ret_bind, ret_pure]
      by_cases hvr : v = r
      · subst hvr
        simp only [↓reduceIte]
        exact hrow.1 j (by omega) hjv N
      · simp only [hvr, ↓reduceIte]
        exact ih_val j v (by omega) hjv N
    · simp only [computeFHatTableAux, time_bind, time_pure, add_zero]
      have hrow_t : (computeFHatRow inst r (by omega) r le_rfl).time ≤
          3 * (m + 1) * (T + 1) ^ (m + 1) := by
        calc (computeFHatRow inst r (by omega) r le_rfl).time
            ≤ 3 * (m + 1) * ∑ s ∈ Finset.range (r + 1), (enumPiK m s).length := hrow.2
          _ ≤ 3 * (m + 1) * (r + 1) ^ (m + 1) :=
              Nat.mul_le_mul_left _ (sum_length_enumPiK_le m r)
          _ ≤ 3 * (m + 1) * (T + 1) ^ (m + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (m + 1))
      calc (computeFHatTableAux inst r (by omega)).time +
            (computeFHatRow inst r (by omega) r le_rfl).time
          ≤ r * (3 * (m + 1) * (T + 1) ^ (m + 1)) + 3 * (m + 1) * (T + 1) ^ (m + 1) :=
            Nat.add_le_add ih_time hrow_t
        _ = (r + 1) * (3 * (m + 1) * (T + 1) ^ (m + 1)) := by ring

/-- Exactness and `O((m + 1) · T^{m+2})` time bound for `computeFHatTable`. -/
theorem computeFHatTable_spec {T m : ℕ} (inst : ELSPCInstance T m) :
    (∀ j v, j ≤ v → v ≤ T → ∀ N : ArrVec m, ⟪computeFHatTable inst⟫ j v N = fHat inst j v N) ∧
    (computeFHatTable inst).time ≤ 3 * (m + 1) * (T + 1) ^ (m + 2) := by
  obtain ⟨hval, htime⟩ := computeFHatTableAux_spec inst (T + 1) le_rfl
  refine ⟨fun j v hjv hvT N ↦ hval j v (by omega) hjv N, ?_⟩
  calc (computeFHatTable inst).time
      ≤ (T + 1) * (3 * (m + 1) * (T + 1) ^ (m + 1)) := htime
    _ = 3 * (m + 1) * (T + 1) ^ (m + 2) := by rw [pow_succ]; ring

/-! ### Step 3 Subroutines: Appendix B (`computeMu`) and `G_{t, ℓ}` Table (`computeGTable`) -/

/-- Timed evaluation of Appendix B Eq. 1 (`caseB1`) using the precomputed `fBarTbl`. -/
noncomputable def computeCaseB1 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) : TimeM ℕ (WithTop ℝ) :=
  timedListInf 2
    (fun n ↦ if omega inst.breakpoints n = cumDemand inst.demand u T then fBarTbl u T n else ⊤)
    (enumPiK m (T - u))

/-- Timed evaluation of Appendix B Eq. 2 (`caseB2`) using `fBarTbl` and `psiTbl`. -/
noncomputable def computeCaseB2 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ)
    (fBarTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ) :
    TimeM ℕ (WithTop ℝ) :=
  timedListInfM
    (fun k : ℕ ↦
      if hk : u + k < T then
        timedListInf 3
          (fun n ↦
            if omega inst.breakpoints n < cumDemand inst.demand u (u + k + 1) then
              fBarTbl u (u + k) n +
              inst.prodCostExt ⟨u + k, hk⟩
                (cumDemand inst.demand u (u + k + 1) - omega inst.breakpoints n) +
              psiTbl (u + k + 1)
            else ⊤)
          (enumPiK m k)
      else pure ⊤)
    (List.range (T - u))

/-- Timed evaluation of Appendix B Eq. 3 (`caseB3`, repaired index `Π_{v - (u + 1)}`) using
`fHatTbl` and `psiTbl`. -/
noncomputable def computeCaseB3 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) (hu : u < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ) :
    TimeM ℕ (WithTop ℝ) :=
  timedListInfM
    (fun k : ℕ ↦
      let v := u + 2 + k
      timedListInf 4
        (fun N ↦
          if omega inst.breakpoints N < cumDemand inst.demand u v then
            inst.prodCostExt ⟨u, hu⟩ (cumDemand inst.demand u v - omega inst.breakpoints N) +
            ((inst.invCost ⟨u, hu⟩ (hatI inst u N) : WithTop ℝ) +
              fHatTbl (u + 1) v N + psiTbl v)
          else ⊤)
        (enumPiK m (k + 1)))
    (List.range (T - (u + 1)))

/-- Timed evaluation of `M_u` (Appendix B, `main.tex:565, 614-629`). -/
noncomputable def computeMu {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) (hu : u < T)
    (fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ) :
    TimeM ℕ (WithTop ℝ) := do
  let b1 ← computeCaseB1 inst u fBarTbl
  let b2 ← computeCaseB2 inst u fBarTbl psiTbl
  let b3 ← computeCaseB3 inst u hu fHatTbl psiTbl
  TimeM.tick 2
  return min b1 (min b2 b3)

/-- Unconditional time bound for `computeMu`: at most `13 * (T + 1)^{m + 1}` ticks. -/
private theorem computeMu_time_le {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) (hu : u < T)
    (fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ) :
    (computeMu inst u hu fBarTbl fHatTbl psiTbl).time ≤ 13 * (T + 1) ^ (m + 1) := by
  have hb1 : (computeCaseB1 inst u fBarTbl).time ≤ 2 * (T + 1) ^ (m + 1) := by
    simp only [computeCaseB1, time_timedListInf]
    have hlen : (enumPiK m (T - u)).length ≤ (T + 1) ^ (m + 1) := by
      have h1 := length_enumPiK_le m (T - u)
      have h2 : (T - u + 1) ^ m ≤ (T + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      have h3 : (T + 1) ^ m ≤ (T + 1) ^ (m + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      omega
    exact Nat.mul_le_mul_left 2 hlen
  have hb2 : (computeCaseB2 inst u fBarTbl psiTbl).time ≤ 4 * (T + 1) ^ (m + 1) := by
    simp only [computeCaseB2, time_timedListInfM, list_sum_map_range]
    have hsum1 : ∑ k ∈ Finset.range (T - u),
        ((if hk : u + k < T then
            timedListInf 3
              (fun n ↦
                if omega inst.breakpoints n < cumDemand inst.demand u (u + k + 1) then
                  fBarTbl u (u + k) n +
                  inst.prodCostExt ⟨u + k, hk⟩
                    (cumDemand inst.demand u (u + k + 1) - omega inst.breakpoints n) +
                  psiTbl (u + k + 1)
                else ⊤)
              (enumPiK m k)
          else pure ⊤).time + 1) ≤
        ∑ k ∈ Finset.range (T - u), 4 * (enumPiK m k).length := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' : u + k < T := by have := Finset.mem_range.mp hk; omega
      simp only [hk', ↓reduceDIte, time_timedListInf]
      have h1 := one_le_length_enumPiK m k
      omega
    have hsub : Finset.range (T - u) ⊆ Finset.range (T + 1) :=
      Finset.range_mono (by omega)
    calc _ ≤ ∑ k ∈ Finset.range (T - u), 4 * (enumPiK m k).length := hsum1
      _ = 4 * ∑ k ∈ Finset.range (T - u), (enumPiK m k).length := (Finset.mul_sum ..).symm
      _ ≤ 4 * ∑ k ∈ Finset.range (T + 1), (enumPiK m k).length :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset hsub)
      _ ≤ 4 * (T + 1) ^ (m + 1) := Nat.mul_le_mul_left 4 (sum_length_enumPiK_le m T)
  have hb3 : (computeCaseB3 inst u hu fHatTbl psiTbl).time ≤ 5 * (T + 1) ^ (m + 1) := by
    simp only [computeCaseB3, time_timedListInfM, time_timedListInf, list_sum_map_range]
    have hsum1 : ∑ k ∈ Finset.range (T - (u + 1)), (4 * (enumPiK m (k + 1)).length + 1) ≤
        ∑ k ∈ Finset.range (T - (u + 1)), 5 * (enumPiK m (k + 1)).length := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := one_le_length_enumPiK m (k + 1)
      omega
    have hshift : ∑ k ∈ Finset.range (T - (u + 1)), (enumPiK m (k + 1)).length ≤
        ∑ j ∈ Finset.range (T + 1), (enumPiK m j).length := by
      have h1 : ∑ k ∈ Finset.range (T - (u + 1)), (enumPiK m (k + 1)).length ≤
          ∑ j ∈ Finset.range (T - (u + 1) + 1), (enumPiK m j).length := by
        rw [Finset.sum_range_succ']
        omega
      exact h1.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    calc _ ≤ ∑ k ∈ Finset.range (T - (u + 1)), 5 * (enumPiK m (k + 1)).length := hsum1
      _ = 5 * ∑ k ∈ Finset.range (T - (u + 1)), (enumPiK m (k + 1)).length :=
          (Finset.mul_sum ..).symm
      _ ≤ 5 * ∑ j ∈ Finset.range (T + 1), (enumPiK m j).length :=
          Nat.mul_le_mul_left 5 hshift
      _ ≤ 5 * (T + 1) ^ (m + 1) := Nat.mul_le_mul_left 5 (sum_length_enumPiK_le m T)
  have hpow : 1 ≤ (T + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  simp only [computeMu, time_bind, time_tick, time_pure, add_zero]
  omega

/-- Correctness of `computeMu` when `fBarTbl`, `fHatTbl`, and `psiTbl` agree on all queried
entries (`v > u`). -/
private theorem computeMu_correct {T m : ℕ} (inst : ELSPCInstance T m) {u : ℕ} (hu : u < T)
    {fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ} {psiTbl : ℕ → WithTop ℝ}
    (hfBar : ∀ i, u ≤ i → i ≤ T → ∀ n : ArrVec m, fBarTbl u i n = fBar inst u i n)
    (hfHat : ∀ v, u + 1 ≤ v → v ≤ T → ∀ N : ArrVec m,
      fHatTbl (u + 1) v N = fHat inst (u + 1) v N)
    (hpsi : ∀ v, u < v → v ≤ T → psiTbl v = Psi inst v) :
    ⟪computeMu inst u hu fBarTbl fHatTbl psiTbl⟫ = Mu inst u := by
  classical
  have hb1 : ⟪computeCaseB1 inst u fBarTbl⟫ = caseB1 inst u := by
    rw [computeCaseB1, ret_timedListInf, caseB1_eq,
      listInf_filter_eq_finset_inf (S := PiK m (T - u)) (fun _ ↦ mem_enumPiK)]
    exact Finset.inf_congr rfl fun n _ ↦ hfBar T (le_of_lt hu) le_rfl n
  have hb2 : ⟪computeCaseB2 inst u fBarTbl psiTbl⟫ = caseB2 inst u := by
    rw [computeCaseB2, ret_timedListInfM, caseB2_eq]
    rw [listInf_eq_finset_inf_of_mem (S := Finset.range (T - u)) (fun _ ↦ by simp)]
    apply le_antisymm
    · refine Finset.le_inf fun t ht ↦ ?_
      have ht' := Finset.mem_Ico.mp ht
      simp only [ht'.2, ↓reduceDIte]
      refine (Finset.inf_le (b := t - u) (Finset.mem_range.mpr (by omega))).trans ?_
      have hadd : u + (t - u) = t := by omega
      have hlt : u + (t - u) < T := by omega
      simp only [hlt, ↓reduceDIte, ret_timedListInf]
      rw [listInf_filter_eq_finset_inf (S := PiK m (t - u)) (fun _ ↦ mem_enumPiK)]
      simp only [hadd]
      refine le_of_eq (Finset.inf_congr rfl fun n _ ↦ ?_)
      rw [hfBar t ht'.1 (le_of_lt ht'.2) n, hpsi (t + 1) (by omega) (by omega)]
    · refine Finset.le_inf fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hlt : u + k < T := by omega
      refine (Finset.inf_le (b := u + k) (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)).trans ?_
      simp only [hlt, ↓reduceDIte, ret_timedListInf]
      rw [listInf_filter_eq_finset_inf (S := PiK m k) (fun _ ↦ mem_enumPiK)]
      have hsub : u + k - u = k := by omega
      rw [hsub]
      refine le_of_eq (Finset.inf_congr rfl fun n _ ↦ ?_)
      rw [hfBar (u + k) (by omega) (le_of_lt hlt) n, hpsi (u + k + 1) (by omega) (by omega)]
  have hb3 : ⟪computeCaseB3 inst u hu fHatTbl psiTbl⟫ = caseB3 inst u := by
    rw [computeCaseB3, ret_timedListInfM, caseB3_eq]
    simp only [hu, ↓reduceDIte]
    rw [listInf_eq_finset_inf_of_mem (S := Finset.range (T - (u + 1))) (fun _ ↦ by simp)]
    apply le_antisymm
    · refine Finset.le_inf fun v hv ↦ ?_
      have hv' := Finset.mem_Ioc.mp hv
      refine (Finset.inf_le (b := v - (u + 2)) (Finset.mem_range.mpr (by omega))).trans ?_
      have hv_eq : u + 2 + (v - (u + 2)) = v := by omega
      have hk_eq : v - (u + 2) + 1 = v - (u + 1) := by omega
      simp only [ret_timedListInf, hv_eq, hk_eq]
      rw [listInf_filter_eq_finset_inf (S := PiK m (v - (u + 1))) (fun _ ↦ mem_enumPiK)]
      refine le_of_eq (Finset.inf_congr rfl fun N hN ↦ ?_)
      have hnu : nu N = v - (u + 1) := mem_PiK.mp (Finset.mem_filter.mp hN).1
      have hveq' : u + 1 + nu N = v := by omega
      rw [F_func_of_lt inst hu N, hveq', hfHat v (by omega) hv'.2 N, hpsi v (by omega) hv'.2]
    · refine Finset.le_inf fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      let v := u + 2 + k
      refine (Finset.inf_le (b := v) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).trans ?_
      have hsub : v - (u + 1) = k + 1 := by omega
      simp only [ret_timedListInf, hsub]
      rw [listInf_filter_eq_finset_inf (S := PiK m (k + 1)) (fun _ ↦ mem_enumPiK)]
      refine le_of_eq (Finset.inf_congr rfl fun N hN ↦ ?_)
      have hnu : nu N = k + 1 := mem_PiK.mp (Finset.mem_filter.mp hN).1
      have hveq' : u + 1 + nu N = v := by omega
      rw [F_func_of_lt inst hu N, hveq', hfHat v (by omega) (by omega) N,
        hpsi v (by omega) (by omega)]
  simp only [computeMu, ret_bind, ret_pure, Mu_eq, hb1, hb2, hb3]

/-- Evaluate `G_{t, ℓ}(N)` for all `ℓ : Fin (m + 1)` at a single `x ∈ hatList` using `fHatTbl`
and `psiTbl` (Eqs. (16)–(17), `main.tex:374-379, 567`). -/
noncomputable def computeGRow {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ)
    (x : KeyedVec m) : TimeM ℕ (Fin (m + 1) → WithTop ℝ) := do
  TimeM.tick (2 * (m + 1) + 3)
  let N := x.vec
  let v := t + 1 + nu N
  let fVal : WithTop ℝ :=
    (inst.invCost ⟨t, ht⟩ x.key : WithTop ℝ) + fHatTbl (t + 1) v N + psiTbl v
  return fun ℓ ↦ ((inst.unitCost ⟨t, ht⟩ ℓ * x.key : ℝ) : WithTop ℝ) + fVal

/-- Loop storing `G_{t, ℓ}(N)` for all `x ∈ hatList` into an `ArrVec m`-keyed table. -/
noncomputable def computeGTableLoop {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ) :
    List (KeyedVec m) → (ArrVec m → Fin (m + 1) → WithTop ℝ) →
      TimeM ℕ (ArrVec m → Fin (m + 1) → WithTop ℝ)
  | [], tbl => pure tbl
  | x :: xs, tbl => do
      let row ← computeGRow inst ht fHatTbl psiTbl x
      computeGTableLoop inst ht fHatTbl psiTbl xs (Function.update tbl x.vec row)

/-- Precompute the `gVal : Fin (m + 1) → ArrVec m → WithTop ℝ` table for fixed `t < T`
(`main.tex:567`). -/
noncomputable def computeGTable {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ)
    (hatList : List (KeyedVec m)) : TimeM ℕ (Fin (m + 1) → ArrVec m → WithTop ℝ) := do
  let tbl ← computeGTableLoop inst ht fHatTbl psiTbl hatList (fun _ _ ↦ ⊤)
  return fun ℓ N ↦ tbl N ℓ

/-- Inductive specification of `computeGTableLoop`. -/
private theorem computeGTableLoop_spec {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ)
    (xs : List (KeyedVec m)) (tbl : ArrVec m → Fin (m + 1) → WithTop ℝ) :
    (computeGTableLoop inst ht fHatTbl psiTbl xs tbl).time = (2 * (m + 1) + 3) * xs.length ∧
    ((∀ x ∈ xs, x.key = hatI inst.toELSPCInstance t x.vec) →
      ∀ x ∈ xs, ∀ ℓ : Fin (m + 1),
        ⟪computeGTableLoop inst ht fHatTbl psiTbl xs tbl⟫ x.vec ℓ =
          ((inst.unitCost ⟨t, ht⟩ ℓ * hatI inst.toELSPCInstance t x.vec : ℝ) : WithTop ℝ) +
          ((inst.invCost ⟨t, ht⟩ (hatI inst.toELSPCInstance t x.vec) : WithTop ℝ) +
            fHatTbl (t + 1) (t + 1 + nu x.vec) x.vec + psiTbl (t + 1 + nu x.vec))) := by
  induction xs generalizing tbl with
  | nil =>
    exact ⟨by simp [computeGTableLoop], fun _ _ h ↦ by simp at h⟩
  | cons y ys ih =>
    let row := ⟪computeGRow inst ht fHatTbl psiTbl y⟫
    obtain ⟨ih_time, ih_val⟩ := ih (Function.update tbl y.vec row)
    refine ⟨?_, fun hkeys x hx ℓ ↦ ?_⟩
    · simp only [computeGTableLoop, time_bind, List.length_cons]
      rw [ih_time]
      simp only [computeGRow, time_bind, time_tick, time_pure, add_zero]
      ring
    · simp only [computeGTableLoop, ret_bind]
      by_cases hmem : ∃ z ∈ ys, z.vec = x.vec
      · obtain ⟨z, hzys, hzvec⟩ := hmem
        have h := ih_val (fun w hw ↦ hkeys w (List.mem_cons_of_mem y hw)) z hzys ℓ
        rw [← hzvec]
        exact h
      · have hx_not : x ∉ ys := fun h ↦ hmem ⟨x, h, rfl⟩
        have hxy : x = y := by
          rcases List.mem_cons.mp hx with rfl | h
          · rfl
          · exact absurd h hx_not
        subst hxy
        have hpres : ∀ (zs : List (KeyedVec m)) (t0 : ArrVec m → Fin (m + 1) → WithTop ℝ),
            (∀ z ∈ zs, z.vec ≠ x.vec) →
            ⟪computeGTableLoop inst ht fHatTbl psiTbl zs t0⟫ x.vec = t0 x.vec := by
          intro zs
          induction zs with
          | nil => intro t0 _; rfl
          | cons a as iha =>
            intro t0 hne
            simp only [computeGTableLoop, ret_bind]
            rw [iha _ (fun z hz ↦ hne z (List.mem_cons_of_mem a hz))]
            have hax : x.vec ≠ a.vec := (hne a (List.mem_cons_self ..)).symm
            simp [hax]
        rw [hpres ys (Function.update tbl x.vec row) (fun z hz hzeq ↦ hmem ⟨z, hz, hzeq⟩)]
        have hxkey : x.key = hatI inst.toELSPCInstance t x.vec :=
          hkeys x (List.mem_cons_self ..)
        simp [row, computeGRow, hxkey]

/-- Unconditional time bound for `computeGTable`. -/
private theorem computeGTable_time_le {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ) (psiTbl : ℕ → WithTop ℝ)
    (hatList : List (KeyedVec m)) :
    (computeGTable inst ht fHatTbl psiTbl hatList).time = (2 * m + 5) * hatList.length := by
  have h := (computeGTableLoop_spec inst ht fHatTbl psiTbl hatList (fun _ _ ↦ ⊤)).1
  simp only [computeGTable, time_bind, time_pure, add_zero, h]
  ring

/-- Exactness of `computeGTable` on `hatPiPrime T m t`. -/
private theorem computeGTable_correct {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    {fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ} {psiTbl : ℕ → WithTop ℝ}
    {hatList : List (KeyedVec m)}
    (hhat : IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) hatList)
    (hfHat : ∀ v, t + 1 ≤ v → v ≤ T → ∀ N : ArrVec m,
      fHatTbl (t + 1) v N = fHat inst.toELSPCInstance (t + 1) v N)
    (hpsi : ∀ v, t + 1 ≤ v → v ≤ T → psiTbl v = Psi inst.toELSPCInstance v) :
    ∀ (ℓ : Fin (m + 1)), ∀ N ∈ hatPiPrime T m t,
      ⟪computeGTable inst ht fHatTbl psiTbl hatList⟫ ℓ N = G_func inst t ℓ N := by
  intro ℓ N hN
  have hxin : (⟨hatI inst.toELSPCInstance t N, N⟩ : KeyedVec m) ∈ hatList :=
    hhat.mem_of_mem_set hN
  have hval := (computeGTableLoop_spec inst ht fHatTbl psiTbl hatList (fun _ _ ↦ ⊤)).2
    hhat.key_eq ⟨hatI inst.toELSPCInstance t N, N⟩ hxin ℓ
  have hnu : nu N ≤ T - 1 - t := mem_hatPiPrime.mp hN
  have hv1 : t + 1 ≤ t + 1 + nu N := by omega
  have hv2 : t + 1 + nu N ≤ T := by omega
  simp only [computeGTable, ret_bind, ret_pure]
  rw [hval, G_func_of_lt inst ht ℓ N, F_func_of_lt inst.toELSPCInstance ht N]
  rw [hfHat (t + 1 + nu N) hv1 hv2 N, hpsi (t + 1 + nu N) hv1 hv2]
  rfl

/-! ### Step 3 Main Loop and Complete Algorithm 1 (`main.tex:559-592`) -/

/-- Run the Section 5.1 monotonic rebordering sweep at period `t` if `t < T - 1` (interior),
otherwise return `best` unchanged. -/
noncomputable def sweepIfInterior {T m : ℕ} (inst : ELSPLInstance T m)
    (fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (hatTbl tildeTbl : ℕ → List (KeyedVec m))
    (psiTbl best : ℕ → WithTop ℝ) (t : ℕ) : TimeM ℕ (ℕ → WithTop ℝ) :=
  if ht : t < T - 1 then do
    let gVal ← computeGTable inst (by omega : t < T) fHatTbl psiTbl (hatTbl t)
    sweepFixedT inst (by omega : t < T) fBarTbl gVal (hatTbl t) (tildeTbl t) best
  else
    pure best

/-- Step 3 backward loop of Algorithm 1 (`main.tex:563-591`): after `k` steps (`k ≤ T`),
returns `(psiTbl, best)` where `psiTbl` holds `Ψ_v` for all `T - k ≤ v ≤ T` and `best u` holds
the accumulated interior minimum over `t ∈ [T - k + 1, T - 1)` for all `u < T - k`. -/
noncomputable def alg3Loop {T m : ℕ} (inst : ELSPLInstance T m)
    (fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    (hatTbl tildeTbl : ℕ → List (KeyedVec m)) :
    (k : ℕ) → k ≤ T → TimeM ℕ ((ℕ → WithTop ℝ) × (ℕ → WithTop ℝ))
  | 0, _ => pure (fun v ↦ if v = T then (0 : ℝ) else ⊤, fun _ ↦ ⊤)
  | 1, hk => do
      TimeM.tick 1
      let pLast := inst.toELSPCInstance.prodCostExt ⟨T - 1, by omega⟩
        (inst.demand ⟨T - 1, by omega⟩)
      return (fun v ↦ if v = T - 1 then pLast else if v = T then (0 : ℝ) else ⊤, fun _ ↦ ⊤)
  | k + 2, hk => do
      let (psiTbl, best) ← alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl (k + 1) (by omega)
      let u := T - (k + 2)
      let best1 ← sweepIfInterior inst fBarTbl fHatTbl hatTbl tildeTbl psiTbl best (u + 1)
      let muVal ← computeMu inst.toELSPCInstance u (by omega : u < T) fBarTbl fHatTbl psiTbl
      TimeM.tick 1
      let psiU := min muVal (best1 u)
      return (fun v ↦ if v = u then psiU else psiTbl v, best1)

/-- Inductive specification of `alg3Loop`: unconditional time bound plus conditional correctness
under nonnegative demands. -/
private theorem alg3Loop_spec {T m : ℕ} (inst : ELSPLInstance T m)
    (fBarTbl fHatTbl : ℕ → ℕ → ArrVec m → WithTop ℝ)
    {hatTbl tildeTbl : ℕ → List (KeyedVec m)}
    (hhat : ∀ t, t < T →
      IsSortedKeyedList (hatPiPrime T m t) (hatI inst.toELSPCInstance t) (hatTbl t))
    (htilde : ∀ t, t < T →
      IsSortedKeyedList (tildePiPrime m t) (tildeI inst.toELSPCInstance t) (tildeTbl t)) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl k hk).time ≤
        k * ((122 * m + 139) * (T + 1) ^ (m + 1)) ∧
      ((∀ j, 0 ≤ inst.demand j) →
        (∀ u i, u ≤ i → i ≤ T → ∀ n : ArrVec m,
          fBarTbl u i n = fBar inst.toELSPCInstance u i n) →
        (∀ j v, j ≤ v → v ≤ T → ∀ N : ArrVec m,
          fHatTbl j v N = fHat inst.toELSPCInstance j v N) →
        (∀ v, T - k ≤ v → v ≤ T →
          ⟪alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl k hk⟫.1 v =
            Psi inst.toELSPCInstance v) ∧
        (∀ u, u < T - k →
          ⟪alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl k hk⟫.2 u =
            (Finset.Ico (T - k + 1) (T - 1)).inf fun t ↦
              ((PiK m (t - u)).filter fun n ↦
                omega inst.breakpoints n < cumDemand inst.demand u T).inf fun n ↦
                  varphiPos inst u t n)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [alg3Loop], fun _ _ _ ↦ ⟨fun v hv1 hv2 ↦ ?_, fun u hu ↦ ?_⟩⟩
    · have hv : v = T := by omega
      subst hv
      simp [alg3Loop, Psi_top]
    · rw [Finset.Ico_eq_empty (by omega)]
      simp [alg3Loop]
  | succ k ih =>
    cases k with
    | zero =>
      intro hk
      refine ⟨?_, fun _ _ _ ↦ ⟨fun v hv1 hv2 ↦ ?_, fun u hu ↦ ?_⟩⟩
      · simp only [alg3Loop, time_bind, time_tick, time_pure, add_zero]
        have hpow : 1 ≤ (T + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · simp only [alg3Loop, ret_bind, ret_pure]
        by_cases hv : v = T - 1
        · subst hv
          simp only [↓reduceIte]
          exact (Psi_last inst.toELSPCInstance (by omega)).symm
        · have hvT : v = T := by omega
          subst hvT
          simp only [hv, ↓reduceIte]
          exact (Psi_top inst.toELSPCInstance).symm
      · rw [Finset.Ico_eq_empty (by omega)]
        simp [alg3Loop]
    | succ k =>
      intro hk
      obtain ⟨ih_time, ih_corr⟩ := ih (by omega)
      let prev := ⟪alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl (k + 1) (by omega)⟫
      let u0 := T - (k + 2)
      let t0 := u0 + 1
      have hu0T : u0 < T := by omega
      have hpow : 1 ≤ (T + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      have hmu_t := computeMu_time_le inst.toELSPCInstance u0 hu0T fBarTbl fHatTbl prev.1
      let best1M := sweepIfInterior inst fBarTbl fHatTbl hatTbl tildeTbl prev.1 prev.2 t0
      have hbest1_t : best1M.time ≤ (122 * m + 125) * (T + 1) ^ (m + 1) := by
        unfold best1M sweepIfInterior
        split_ifs with ht
        · simp only [time_bind]
          have htT : t0 < T := by omega
          have hg_t := computeGTable_time_le inst htT fHatTbl prev.1 (hatTbl t0)
          have hlen : (hatTbl t0).length ≤ (T + 1) ^ (m + 1) := by
            rw [(hhat t0 htT).length_eq_card]; exact card_hatPiPrime_le T m t0
          have hg_t' : (computeGTable inst htT fHatTbl prev.1 (hatTbl t0)).time ≤
              (2 * m + 5) * (T + 1) ^ (m + 1) := by
            rw [hg_t]; exact Nat.mul_le_mul_left _ hlen
          have hsw_t := sweepFixedT_time_le_pow inst htT fBarTbl
            ⟪computeGTable inst htT fHatTbl prev.1 (hatTbl t0)⟫
            (hhat t0 htT) (htilde t0 htT) prev.2
          calc _ ≤ (2 * m + 5) * (T + 1) ^ (m + 1) + 120 * (m + 1) * (T + 1) ^ (m + 1) :=
                Nat.add_le_add hg_t' hsw_t
            _ = (122 * m + 125) * (T + 1) ^ (m + 1) := by ring
        · simp
      refine ⟨?_, fun hd hfBar hfHat ↦ ?_⟩
      · simp only [alg3Loop, time_bind, time_tick, time_pure, add_zero]
        change (alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl (k + 1) (by omega)).time +
          (best1M.time +
            ((computeMu inst.toELSPCInstance u0 hu0T fBarTbl fHatTbl prev.1).time + 1)) ≤
          (k + 2) * ((122 * m + 139) * (T + 1) ^ (m + 1))
        calc _ ≤ (k + 1) * ((122 * m + 139) * (T + 1) ^ (m + 1)) +
              ((122 * m + 125) * (T + 1) ^ (m + 1) +
                (13 * (T + 1) ^ (m + 1) + (T + 1) ^ (m + 1))) := by
              omega
          _ = (k + 2) * ((122 * m + 139) * (T + 1) ^ (m + 1)) := by ring
      · obtain ⟨ih_psi, ih_best⟩ := ih_corr hd hfBar hfHat
        have hbest1_spec : ∀ u, u < t0 →
            ⟪best1M⟫ u =
              (Finset.Ico t0 (T - 1)).inf fun t ↦
                ((PiK m (t - u)).filter fun n ↦
                  omega inst.breakpoints n < cumDemand inst.demand u T).inf fun n ↦
                    varphiPos inst u t n := by
          intro u hu
          have hu_prev : u < T - (k + 1) := by omega
          by_cases ht : t0 < T - 1
          · have htT : t0 < T := by omega
            have hg_corr := computeGTable_correct inst htT (hhat t0 htT)
              (fun v hv1 hv2 N ↦ hfHat (t0 + 1) v hv1 hv2 N)
              (fun v hv1 hv2 ↦ ih_psi v (by omega) hv2)
            have hsw := (sweepFixedT_correct inst htT
              (fun u' hu' n ↦ hfBar u' t0 hu' (le_of_lt htT) n)
              hg_corr (hhat t0 htT) (htilde t0 htT) prev.2).1 u hu
            have hret_b1 : ⟪best1M⟫ u =
                ⟪sweepFixedT inst htT fBarTbl
                  ⟪computeGTable inst htT fHatTbl prev.1 (hatTbl t0)⟫
                  (hatTbl t0) (tildeTbl t0) prev.2⟫ u := by
              simp [best1M, sweepIfInterior, ht]
            rw [hret_b1, hsw, ih_best u hu_prev]
            have hico : Finset.Ico t0 (T - 1) = insert t0 (Finset.Ico (t0 + 1) (T - 1)) := by
              ext s
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have heq_idx : T - (k + 1) + 1 = t0 + 1 := by omega
            rw [heq_idx, hico, Finset.inf_insert, min_comm]
          · have hemp1 : Finset.Ico t0 (T - 1) = ∅ := Finset.Ico_eq_empty (by omega)
            have hemp2 : Finset.Ico (T - (k + 1) + 1) (T - 1) = ∅ :=
              Finset.Ico_eq_empty (by omega)
            have hret_b1 : ⟪best1M⟫ u = prev.2 u := by simp [best1M, sweepIfInterior, ht]
            rw [hret_b1, ih_best u hu_prev, hemp1, hemp2]
        have hmu_corr : ⟪computeMu inst.toELSPCInstance u0 hu0T fBarTbl fHatTbl prev.1⟫ =
            Mu inst.toELSPCInstance u0 :=
          computeMu_correct inst.toELSPCInstance hu0T
            (fun i hi1 hi2 n ↦ hfBar u0 i hi1 hi2 n)
            (fun v hv1 hv2 N ↦ hfHat (u0 + 1) v hv1 hv2 N)
            (fun v hv1 hv2 ↦ ih_psi v (by omega) hv2)
        have hret_pair :
            ⟪alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl (k + 2) hk⟫ =
              (fun v ↦ if v = u0 then
                  min ⟪computeMu inst.toELSPCInstance u0 hu0T fBarTbl fHatTbl prev.1⟫
                    (⟪best1M⟫ u0)
                else prev.1 v,
                ⟪best1M⟫) := by
          unfold alg3Loop
          simp only [ret_bind, ret_pure]
          rfl
        rw [hret_pair]
        refine ⟨fun v hv1 hv2 ↦ ?_, fun u hu ↦ ?_⟩
        · dsimp only
          by_cases hvu : v = u0
          · subst hvu
            simp only [↓reduceIte, hmu_corr]
            have hb_int : ⟪best1M⟫ u0 = interiorMin inst u0 := by
              rw [hbest1_spec u0 (by omega), interiorMin_eq]
              have hioo : Finset.Ico t0 (T - 1) = Finset.Ioo u0 (T - 1) := by
                ext s; simp only [Finset.mem_Ico, Finset.mem_Ioo, t0]; omega
              rw [hioo]
            rw [hb_int, Psi_eq_min_cases inst hd hu0T]
          · simp only [hvu, ↓reduceIte]
            exact ih_psi v (by omega) hv2
        · dsimp only
          have hidx : T - (k + 2) + 1 = t0 := rfl
          rw [hidx]
          exact hbest1_spec u (by omega)

/-- **Algorithm 1 (`main.tex:559-592`)**: Complete exact `O(T^{m + 2})` dynamic programming
algorithm for the Economic Lot-Sizing problem with Piecewise Linear production costs (ELS-PL).
Returns the DP value table `u ↦ Ψ_u` for all `0 ≤ u ≤ T`. -/
noncomputable def algorithm1 {T m : ℕ} (inst : ELSPLInstance T m) :
    TimeM ℕ (ℕ → WithTop ℝ) := do
  let fBarTbl ← computeFBarTable inst.toELSPCInstance
  let fHatTbl ← computeFHatTable inst.toELSPCInstance
  let (hatTbl, tildeTbl) ← sortAllVectors inst.toELSPCInstance
  let (psiTbl, _) ← alg3Loop inst fBarTbl fHatTbl hatTbl tildeTbl T le_rfl
  return psiTbl

/-! ### Theorem 4: Exactness and `O(T^{m+2})` Complexity of Algorithm 1 (`main.tex:546-548`) -/

/-- **Theorem 4 (DP Table Exactness, `main.tex:546-548`)**:
Under nonnegative demands (`∀ j, 0 ≤ d_j`), Algorithm 1 computes `Ψ_u` exactly for every
`0 ≤ u ≤ T`. -/
theorem algorithm1_correct {T m : ℕ} (inst : ELSPLInstance T m)
    (hd : ∀ j : Fin T, 0 ≤ inst.demand j) :
    ∀ u : ℕ, u ≤ T → ⟪algorithm1 inst⟫ u = Psi inst.toELSPCInstance u := by
  intro u hu
  have hfBar := (computeFBarTable_spec inst.toELSPCInstance).1
  have hfHat := (computeFHatTable_spec inst.toELSPCInstance).1
  have hsort := lemma3_sorting inst.toELSPCInstance
  have hloop := (alg3Loop_spec inst ⟪computeFBarTable inst.toELSPCInstance⟫
    ⟪computeFHatTable inst.toELSPCInstance⟫ hsort.1 hsort.2.1 T le_rfl).2 hd hfBar hfHat
  have h0 : T - T ≤ u := by omega
  simpa [algorithm1] using hloop.1 u h0 hu

/-- **Theorem 4 (Exact Optimality for ELS-PL, `main.tex:546-548`)**:
For any `ELSPLInstance T m` with nonnegative demands and lower semicontinuous production costs at
every breakpoint, an optimal schedule exists and `⟪algorithm1 inst⟫ 0` equals its exact optimal
cost. -/
theorem algorithm1_solves_elspl {T m : ℕ} (inst : ELSPLInstance T m)
    (hd : ∀ j : Fin T, 0 ≤ inst.demand j)
    (hlsc : inst.toELSPCInstance.IsLowerSemicontAtBreakpoints) :
    (∃ Xstar : Fin T → ℝ, IsOptimalSchedule inst.toELSPCInstance Xstar) ∧
    (∀ Xstar : Fin T → ℝ, IsOptimalSchedule inst.toELSPCInstance Xstar →
      ⟪algorithm1 inst⟫ 0 = (totalCost inst.toELSPCInstance Xstar : WithTop ℝ)) := by
  have hD : 0 ≤ ∑ j : Fin T, inst.demand j := Finset.sum_nonneg fun j _ ↦ hd j
  refine ⟨exists_isOptimalSchedule inst.toELSPCInstance hD hlsc, fun Xstar hXstar ↦ ?_⟩
  rw [algorithm1_correct inst hd 0 (Nat.zero_le T),
    Psi_zero_eq_optimal inst.toELSPCInstance hD hlsc Xstar hXstar]

/-- **Theorem 4 (Explicit Polynomial Complexity Bound, `main.tex:546-548`)**:
Unconditionally, for every `T, m : ℕ` and every `ELSPLInstance T m`, Algorithm 1 terminates in at
most `(134 * m + 157) * (T + 1) ^ (m + 2)` elementary steps. -/
theorem algorithm1_time_le {T m : ℕ} (inst : ELSPLInstance T m) :
    (algorithm1 inst).time ≤ (134 * m + 157) * (T + 1) ^ (m + 2) := by
  have h1 := (computeFBarTable_spec inst.toELSPCInstance).2
  have h2 := (computeFHatTable_spec inst.toELSPCInstance).2
  have hsort := lemma3_sorting inst.toELSPCInstance
  have h3 := hsort.2.2
  have h4 := (alg3Loop_spec inst ⟪computeFBarTable inst.toELSPCInstance⟫
    ⟪computeFHatTable inst.toELSPCInstance⟫ hsort.1 hsort.2.1 T le_rfl).1
  have h4' : (alg3Loop inst ⟪computeFBarTable inst.toELSPCInstance⟫
      ⟪computeFHatTable inst.toELSPCInstance⟫
      ⟪sortAllVectors inst.toELSPCInstance⟫.1
      ⟪sortAllVectors inst.toELSPCInstance⟫.2 T le_rfl).time ≤
      (122 * m + 139) * (T + 1) ^ (m + 2) := by
    calc _ ≤ T * ((122 * m + 139) * (T + 1) ^ (m + 1)) := h4
      _ ≤ (T + 1) * ((122 * m + 139) * (T + 1) ^ (m + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = (122 * m + 139) * (T + 1) ^ (m + 2) := by rw [pow_succ]; ring
  simp only [algorithm1, time_bind, time_pure, add_zero]
  linarith

/-- **Theorem 4 (Asymptotic `O(T^{m + 2})` Complexity, `main.tex:546-548`)**:
For any fixed number of positive breakpoints `m` and any family of ELS-PL instances indexed by
horizon `T`, the running time of Algorithm 1 is `O(T^{m + 2})`. -/
theorem algorithm1_time_isBigO (m : ℕ) (inst : (T : ℕ) → ELSPLInstance T m) :
    (fun T : ℕ ↦ ((algorithm1 (inst T)).time : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (m + 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((134 * m + 157) * 2 ^ (m + 2) : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun T hT ↦ ?_⟩
  have hle : ((algorithm1 (inst T)).time : ℝ) ≤
      ((134 * m + 157 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ^ (m + 2) := by
    exact_mod_cast algorithm1_time_le (inst T)
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpow : ((T + 1 : ℕ) : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2) := by
    calc ((T + 1 : ℕ) : ℝ) ^ (m + 2)
        ≤ (2 * (T : ℝ)) ^ (m + 2) := by gcongr
      _ = (2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2) := mul_pow 2 (T : ℝ) (m + 2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ((algorithm1 (inst T)).time : ℝ)
      ≤ ((134 * m + 157 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ^ (m + 2) := hle
    _ ≤ ((134 * m + 157 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 2) * (T : ℝ) ^ (m + 2)) := by gcongr
    _ = ((134 * m + 157) * 2 ^ (m + 2) : ℝ) * (T : ℝ) ^ (m + 2) := by push_cast; ring

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- **Non-degenerate joint non-vacuity witness**:
Exhibits an explicit 3-period, 3-piece (`T = 3, m = 2`) ELS-PL instance with strictly positive
demands `![3, 1, 4]`, breakpoints `![0, 2, 5]`, asymmetric holding/backlogging costs, and
piecewise linear concave production costs satisfying `IsLowerSemicontAtBreakpoints`, together with
an optimal Swoveland schedule `Xstar` of strictly positive cost matched by `algorithm1`. -/
theorem elspl_joint_nonvacuity_witness :
    ∃ inst : ELSPLInstance 3 2,
      (∀ j : Fin 3, 0 < inst.demand j) ∧
      inst.toELSPCInstance.IsLowerSemicontAtBreakpoints ∧
      ∃ Xstar : Fin 3 → ℝ,
        IsOptimalSchedule inst.toELSPCInstance Xstar ∧
        HasAtMostOneFractionalBetweenRegen inst.toELSPCInstance Xstar ∧
        ⟪algorithm1 inst⟫ 0 = (totalCost inst.toELSPCInstance Xstar : WithTop ℝ) ∧
        0 < totalCost inst.toELSPCInstance Xstar := by
  let B : Breakpoints 2 :=
    { val := ![0, 2, 5]
      val_zero := rfl
      strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all; norm_num }
  let H : Fin 3 → ℝ → ℝ := fun _ I ↦ if 0 ≤ I then 2 * I else -3 * I
  let inst : ELSPLInstance 3 2 :=
    { breakpoints := B
      demand := ![3, 1, 4]
      invCost := H
      invCost_zero := fun _ ↦ by simp [H]
      invCost_concave_nonpos := fun _ ↦ by
        refine ⟨convex_Iic 0, fun x hx y hy a b ha hb _ ↦ ?_⟩
        simp only [Set.mem_Iic] at hx hy
        have hcomb : a * x + b * y ≤ 0 := by nlinarith
        have hfx : H 0 x = -3 * x := by
          by_cases hx0 : 0 ≤ x
          · have : x = 0 := le_antisymm hx hx0; simp [H, this]
          · simp [H, hx0]
        have hfy : H 0 y = -3 * y := by
          by_cases hy0 : 0 ≤ y
          · have : y = 0 := le_antisymm hy hy0; simp [H, this]
          · simp [H, hy0]
        have hfc : H 0 (a * x + b * y) = -3 * (a * x + b * y) := by
          by_cases hc0 : 0 ≤ a * x + b * y
          · have : a * x + b * y = 0 := le_antisymm hcomb hc0; simp [H, this]
          · simp [H, hc0]
        simp only [smul_eq_mul]
        change a * H 0 x + b * H 0 y ≤ H 0 (a * x + b * y)
        rw [hfx, hfy, hfc]
        linarith
      invCost_concave_nonneg := fun _ ↦ by
        refine ⟨convex_Ici 0, fun x hx y hy a b ha hb _ ↦ ?_⟩
        simp only [Set.mem_Ici] at hx hy
        have hcomb : 0 ≤ a * x + b * y := by positivity
        simp only [H, hx, hy, hcomb, ↓reduceIte, smul_eq_mul]
        linarith
      setupCost := fun _ ↦ ![10, 14, 19]
      unitCost := fun _ ↦ ![5, 3, 2] }
  have hd_pos : ∀ j : Fin 3, 0 < inst.demand j := fun j ↦ by
    fin_cases j <;> norm_num [inst]
  have hd_nn : ∀ j : Fin 3, 0 ≤ inst.demand j := fun j ↦ (hd_pos j).le
  have hD : 0 ≤ ∑ j : Fin 3, inst.demand j := Finset.sum_nonneg fun j _ ↦ hd_nn j
  have hlsc : inst.toELSPCInstance.IsLowerSemicontAtBreakpoints :=
    { zero_le := fun _ ↦ by
        rw [ELSPLInstance.toELSPCInstance_prodPiece]
        norm_num [inst]
      step_le := fun _ ℓ ↦ by
        rw [ELSPLInstance.toELSPCInstance_prodPiece, ELSPLInstance.toELSPCInstance_prodPiece,
          ELSPLInstance.toELSPCInstance_breakpoints]
        fin_cases ℓ <;> norm_num [inst, B] }
  obtain ⟨Xstar, hXopt, hXfrac⟩ := swoveland_lemma inst.toELSPCInstance hD hlsc
  have halg := (algorithm1_solves_elspl inst hd_nn hlsc).2 Xstar hXopt
  have hcost_pos : 0 < totalCost inst.toELSPCInstance Xstar := by
    have hfeas := hXopt.feasible
    have hXnn : ∀ j : Fin 3, 0 ≤ Xstar j := hfeas.nonneg
    have hXsum : ∑ j : Fin 3, Xstar j = 8 := by
      rw [(feasibleSchedule_iff.mp hfeas).2]
      simp [inst, Fin.sum_univ_three]
      norm_num
    have hex_pos : ∃ j : Fin 3, 0 < Xstar j := by
      by_contra h
      push Not at h
      have h0 : ∑ j : Fin 3, Xstar j ≤ 0 := Finset.sum_nonpos fun j _ ↦ h j
      linarith
    obtain ⟨j0, hj0⟩ := hex_pos
    have hHnn : ∀ j : Fin 3, ∀ I : ℝ, 0 ≤ inst.toELSPCInstance.invCost j I := fun _ I ↦ by
      rw [ELSPLInstance.toELSPCInstance_invCost]
      dsimp only [inst, H]
      split_ifs with hI <;> linarith
    have hlin_ge : ∀ (ℓ : Fin 3) (x : ℝ), 0 < x →
        10 ≤ (![10, 14, 19] : Fin 3 → ℝ) ℓ + (![5, 3, 2] : Fin 3 → ℝ) ℓ * x := by
      intro ℓ x hx
      fin_cases ℓ <;> norm_num <;> linarith
    have hPnn : ∀ j : Fin 3, 0 ≤ inst.toELSPCInstance.prodCostReal j (Xstar j) := fun j ↦ by
      by_cases h0 : Xstar j = 0
      · rw [h0, inst.toELSPCInstance.prodCostReal_zero]
      · have hpos : 0 < Xstar j := lt_of_le_of_ne (hXnn j) (Ne.symm h0)
        have hpiece := inst.breakpoints.inPiece_pieceOf hpos
        rw [inst.toELSPCInstance.prodCostReal_eq_of_inPiece j hpiece,
          ELSPLInstance.toELSPCInstance_prodPiece]
        have h10 := hlin_ge (B.pieceOf (Xstar j)) (Xstar j) hpos
        linarith
    have hPj0 : 10 ≤ inst.toELSPCInstance.prodCostReal j0 (Xstar j0) := by
      have hpiece := inst.breakpoints.inPiece_pieceOf hj0
      rw [inst.toELSPCInstance.prodCostReal_eq_of_inPiece j0 hpiece,
        ELSPLInstance.toELSPCInstance_prodPiece]
      exact hlin_ge (B.pieceOf (Xstar j0)) (Xstar j0) hj0
    have hsingle : inst.toELSPCInstance.prodCostReal j0 (Xstar j0) +
        inst.toELSPCInstance.invCost j0
          (inventory inst.toELSPCInstance.demand Xstar (j0.val + 1)) ≤
        totalCost inst.toELSPCInstance Xstar := by
      rw [totalCost_eq_sum]
      exact Finset.single_le_sum
        (f := fun j : Fin 3 ↦ inst.toELSPCInstance.prodCostReal j (Xstar j) +
          inst.toELSPCInstance.invCost j
            (inventory inst.toELSPCInstance.demand Xstar (j.val + 1)))
        (fun j _ ↦ add_nonneg (hPnn j) (hHnn j _)) (Finset.mem_univ j0)
    have hHj0 := hHnn j0 (inventory inst.toELSPCInstance.demand Xstar (j0.val + 1))
    linarith
  exact ⟨inst, hd_pos, hlsc, Xstar, hXopt, hXfrac, halg, hcost_pos⟩

end Papers.arxiv_2403_16314
