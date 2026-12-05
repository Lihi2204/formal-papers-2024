module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, Lukas Lee George, Fanny
   Hauser, Jesse Palarus, "Arcee: An OCM-Solver", arXiv:2411.17596,
   https://arxiv.org/abs/2411.17596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2411_17596.ExactSolver
public import Papers.arxiv_2411_17596.ReductionRules

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Implementation Algorithms, Cutwidth, Concrete Paper Figures, and Non-Vacuity Witnesses

This module formalizes the remaining mathematical results, algorithmic correctness identities,
cutwidth definitions, concrete paper figures, and joint non-vacuity witnesses of Boehmer, George,
Hauser, and Palarus, *"Arcee: An OCM-Solver"* (`arXiv:2411.17596`, Sections 1, 2, 3, 4, 6, and 7).

## Main definitions

* `Papers.arxiv_2411_17596.OCMInstance.sweepCrossings`: sweep-line / cumulative range-sum
  crossing calculation (Barth–Mutzel–Jünger, `main.tex:599`).
* `Papers.arxiv_2411_17596.revTopoReach`: reverse topological-order reachability propagation for
  fast DAG transitive closure (`main.tex:600-603`).
* `Papers.arxiv_2411_17596.cutAt`, `Papers.arxiv_2411_17596.numberingCutwidth`,
  `Papers.arxiv_2411_17596.graphCutwidth`: linear numbering cutwidth and graph cutwidth
  (`main.tex:578-580`).
* `Papers.arxiv_2411_17596.fig1Instance`, `Papers.arxiv_2411_17596.fig2Instance`,
  `Papers.arxiv_2411_17596.fig5Instance`: exact formalizations of Figures 1, 2/3, and 5 of the
  paper (`main.tex:179-238, 254-342, 419-457`).

## Main results

* `Papers.arxiv_2411_17596.OCMInstance.crossingCount_swapOrder_adjacent_sub`: swapping adjacent
  free vertices `u, v` changes total crossings by $M'_{v,u} = c_{vu} - c_{uv}$ (`main.tex:597`).
* `Papers.arxiv_2411_17596.OCMInstance.sweepCrossings_eq_crossingCount`: exactness of the
  sweep-line range-sum crossing count (`main.tex:599`).
* `Papers.arxiv_2411_17596.mem_revTopoReach_iff_transGen`: reverse topological-order propagation
  computes the exact transitive closure of any finite DAG (`main.tex:600-603`).
* `Papers.arxiv_2411_17596.degree_div_two_le_graphCutwidth`: degree lower bound
  $\lceil \deg(v) / 2 \rceil \le \mathrm{cw}(G)$.
* `Papers.arxiv_2411_17596.fig1_verified`, `Papers.arxiv_2411_17596.fig2_verified`,
  `Papers.arxiv_2411_17596.fig2_cutwidth_verified`,
  `Papers.arxiv_2411_17596.fig5_verified`,
  `Papers.arxiv_2411_17596.nonvacuity_scc_and_reduction_rules`,
  `Papers.arxiv_2411_17596.witness_residualCycleLB_strictly_beats_disjointPacking`: complete
  verifications of the paper's figures, cutwidth witness, and joint non-vacuity / separation
  witnesses.
-/

public section

namespace Papers.arxiv_2411_17596

/-! ### Part 1: Adjacent-Swap Matrix $M' = M - M^\top$ & Sifting (`main.tex:488-490, 597`) -/

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B]

/-- **Adjacent-Swap Crossing Delta (`main.tex:597`)**: if `u` immediately precedes `v` in `π`
(`(π u).val + 1 = (π v).val`), then swapping `u` and `v` changes total crossings by the exact
skew-difference matrix entry $M'_{v, u} = c_{vu} - c_{uv}$. -/
theorem crossingCount_swapOrder_adjacent_sub [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] (π : Order B) {u v : B} (hadj : (π u).val + 1 = (π v).val) :
    (G.crossingCount (swapOrder π u v) : ℤ) - (G.crossingCount π : ℤ) =
      G.crossingDiffMatrix v u := by
  have huv : π u < π v := by
    change (π u).val < (π v).val
    omega
  have hswap_eq : ∀ x y : B,
      swapOrder π u v x < swapOrder π u v y ↔ moveBefore π v u x < moveBefore π v u y := by
    intro x y
    by_cases hx : x = v
    · subst x
      by_cases hy : y = v
      · subst y; simp
      · rw [swapOrder_apply_right, moveBefore_lt_left_iff π hy]
        by_cases hyu : y = u
        · subst y
          rw [swapOrder_apply_left]
          simp [huv]
        · rw [swapOrder_apply_of_ne π hyu hy]
          have hne_val : (π y).val ≠ (π u).val := fun h => hyu (π.injective (Fin.ext h))
          change (π u).val < (π y).val ↔ (π u).val ≤ (π y).val
          omega
    · by_cases hy : y = v
      · subst y
        rw [swapOrder_apply_right, moveBefore_lt_right_iff π hx]
        by_cases hxu : x = u
        · subst x
          rw [swapOrder_apply_left]
          simp [not_lt_of_gt huv]
        · rw [swapOrder_apply_of_ne π hxu hx]
      · rw [moveBefore_lt_iff_of_ne π hx hy]
        by_cases hxu : x = u
        · subst x
          by_cases hyu : y = u
          · subst y; simp
          · rw [swapOrder_apply_left, swapOrder_apply_of_ne π hyu hy]
            have hne_v : (π y).val ≠ (π v).val := fun h => hy (π.injective (Fin.ext h))
            have hne_u : (π y).val ≠ (π u).val := fun h => hyu (π.injective (Fin.ext h))
            change (π v).val < (π y).val ↔ (π u).val < (π y).val
            omega
        · by_cases hyu : y = u
          · subst y
            rw [swapOrder_apply_of_ne π hxu hx, swapOrder_apply_left]
            have hne_u : (π x).val ≠ (π u).val := fun h => hxu (π.injective (Fin.ext h))
            change (π x).val < (π v).val ↔ (π x).val < (π u).val
            omega
          · rw [swapOrder_apply_of_ne π hxu hx, swapOrder_apply_of_ne π hyu hy]
  have hcr_eq : G.crossingCount (swapOrder π u v) = G.crossingCount (moveBefore π v u) := by
    rw [crossingCount_eq_sum, crossingCount_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr (hswap_eq x y) rfl rfl
  rw [hcr_eq, G.crossingCount_moveBefore_sub π huv, crossingDiffMatrix_apply]
  have hempty : (Finset.univ.filter fun x : B => π u < π x ∧ π x < π v) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    change (π u).val < (π x).val at h1
    change (π x).val < (π v).val at h2
    omega
  rw [hempty, Finset.sum_empty, add_zero]

/-- **Sifting Monotonicity (`main.tex:488-490`)**: placing a vertex `v` at the position minimizing
total crossings over all insertions relative to the fixed order of `B \ {v}` never increases the
total crossing count. -/
theorem sifting_step_exists_le (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) (v : B) :
    ∃ π' : Order B,
      (∀ x y : B, x ≠ v → y ≠ v → (π' x < π' y ↔ π x < π y)) ∧
      G.crossingCount π' ≤ G.crossingCount π ∧
      ∀ σ : Order B,
        (∀ x y : B, x ≠ v → y ≠ v → (σ x < σ y ↔ π x < π y)) →
        G.crossingCount π' ≤ G.crossingCount σ := by
  let P (σ : Order B) : Prop := ∀ x y : B, x ≠ v → y ≠ v → (σ x < σ y ↔ π x < π y)
  let S : Set ℕ := {k | ∃ σ : Order B, P σ ∧ G.crossingCount σ = k}
  have hπP : P π := fun _ _ _ _ => Iff.rfl
  have hneS : S.Nonempty := ⟨G.crossingCount π, π, hπP, rfl⟩
  rcases WellFounded.min_mem Nat.lt_wfRel.wf S hneS with ⟨π', hπ'P, hπ'm⟩
  refine ⟨π', hπ'P, ?_, ?_⟩
  · rw [hπ'm]
    exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨π, hπP, rfl⟩)
  · intro σ hσP
    rw [hπ'm]
    exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨σ, hσP, rfl⟩)

/-! ### Part 2: Fast Sweep-Line / Segment-Tree Crossing Calculation (`main.tex:599`) -/

/-- Single fixed-vertex sweep step (`main.tex:599`): given an accumulated multiset of target
positions `acc` for previously processed fixed vertices, processes a sorted list of neighbor
positions `ps` of the current fixed vertex `a`, summing range-sum queries `#{p ∈ acc | q < p}`
and inserting each `q` into `acc`. -/
def sweepNeighborsStep (acc : Multiset ℕ) : List ℕ → ℕ × Multiset ℕ
  | [] => (0, acc)
  | q :: qs =>
    let hits := (acc.filter fun p => q < p).card
    let next := sweepNeighborsStep (q ::ₘ acc) qs
    (hits + next.1, next.2)

/-- Exact invariant of `sweepNeighborsStep` when `ps` is sorted in ascending (`≤`) order: newly
inserted elements from `ps` never exceed later elements of `ps`, so `sweepNeighborsStep` counts
exact inversions against the initial accumulator `acc` only (`main.tex:599`). -/
theorem sweepNeighborsStep_spec (acc : Multiset ℕ) (ps : List ℕ) (hsort : ps.Pairwise (· ≤ ·)) :
    (sweepNeighborsStep acc ps).1 =
        (ps.map fun q => (acc.filter fun p => q < p).card).sum ∧
      (sweepNeighborsStep acc ps).2 = (ps : Multiset ℕ) + acc := by
  induction ps generalizing acc with
  | nil =>
    simp [sweepNeighborsStep]
  | cons q qs ih =>
    rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨hq_le, hqs_sort⟩
    simp only [sweepNeighborsStep, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (q ::ₘ acc) hqs_sort
    have hmap :
        (qs.map fun r => ((q ::ₘ acc).filter fun p => r < p).card) =
          qs.map fun r => (acc.filter fun p => r < p).card := by
      refine List.map_congr_left fun r hr => ?_
      have hnot : ¬ r < q := not_lt_of_ge (hq_le r hr)
      simp [hnot]
    constructor
    · rw [h1, hmap]
    · rw [h2, Multiset.add_cons]
      exact (Multiset.cons_add q (qs : Multiset ℕ) acc).symm

/-- Full sweep-line crossing counter (`main.tex:599`): iterates over fixed vertices `a ∈ A` in
ascending order of `<`, processing the neighbors `b ∈ N(a)` sorted in ascending order of `π b`
and accumulating range-sum queries against previously processed edges. -/
def sweepFold (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) :
    List A → Multiset ℕ → ℕ × Multiset ℕ
  | [], acc => (0, acc)
  | a :: as, acc =>
    let ps := ((G.fixedNeighbors a).image fun b => (π b).val).sort (· ≤ ·)
    let step := sweepNeighborsStep acc ps
    let rest := sweepFold G π as step.2
    (step.1 + rest.1, rest.2)

/-- Total crossings computed by the sweep-line / segment-tree algorithm (`main.tex:599`). -/
def sweepCrossings (G : OCMInstance A B) [DecidableRel G.adj] (π : Order B) : ℕ :=
  (sweepFold G π (Finset.univ.sort (· ≤ ·)) 0).1

/-- **Correctness of Sweep-Line / Segment-Tree Crossing Calculation (`main.tex:599`)**:
`sweepCrossings G π` equals the exact OCM crossing count `G.crossingCount π`. -/
theorem sweepCrossings_eq_crossingCount (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) :
    G.sweepCrossings π = G.crossingCount π := by
  classical
  have haux : ∀ (as : List A) (acc : Multiset ℕ), as.Nodup → as.Pairwise (· ≤ ·) →
      (G.sweepFold π as acc).1 =
        (∑ a ∈ as.toFinset, ∑ b ∈ G.fixedNeighbors a, (acc.filter fun p => (π b).val < p).card) +
          (∑ a₁ ∈ as.toFinset, ∑ a₂ ∈ as.toFinset,
            if a₁ < a₂ then
              ∑ b₁ ∈ G.fixedNeighbors a₁, ∑ b₂ ∈ G.fixedNeighbors a₂,
                if π b₂ < π b₁ then 1 else 0
            else 0) ∧
      (G.sweepFold π as acc).2 =
        acc + (as.toFinset.val.bind fun a => (G.fixedNeighbors a).val.map fun b => (π b).val) := by
    intro as
    induction as with
    | nil =>
      intro acc _ _
      simp [sweepFold]
    | cons a rest ih =>
      intro acc hnd hsort
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hsort
      simp only [sweepFold]
      let ps : List ℕ := ((G.fixedNeighbors a).image fun b => (π b).val).sort (· ≤ ·)
      have hps_sort : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      obtain ⟨hs1, hs2⟩ := sweepNeighborsStep_spec acc ps hps_sort
      have hps_mset : (ps : Multiset ℕ) = (G.fixedNeighbors a).val.map fun b => (π b).val := by
        have h1 : (ps : Multiset ℕ) = ((G.fixedNeighbors a).image fun b => (π b).val).val :=
          Finset.sort_eq _ _
        rw [h1, Finset.image_val_of_injOn]
        intro b₁ _ b₂ _ h
        exact π.injective (Fin.ext h)
      have hstep_sum :
          (ps.map fun q => (acc.filter fun p => q < p).card).sum =
            ∑ b ∈ G.fixedNeighbors a, (acc.filter fun p => (π b).val < p).card := by
        have hlist : (ps.map fun q => (acc.filter fun p => q < p).card).sum =
            ((ps : Multiset ℕ).map fun q => (acc.filter fun p => q < p).card).sum := by
          simp
        rw [hlist, hps_mset, Multiset.map_map]
        rfl
      obtain ⟨hr1, hr2⟩ := ih (sweepNeighborsStep acc ps).2 hnd.2 hsort.2
      have ha_notMem : a ∉ rest.toFinset := by
        simp [hnd.1]
      have htoFinset : (a :: rest).toFinset = insert a rest.toFinset := by
        simp
      have ha_lt_rest : ∀ x ∈ rest.toFinset, a < x := by
        intro x hx
        have hmem : x ∈ rest := List.mem_toFinset.mp hx
        have hle : a ≤ x := hsort.1 x hmem
        have hne : a ≠ x := fun h => hnd.1 (h ▸ hmem)
        exact lt_of_le_of_ne hle hne
      constructor
      · rw [hs1, hstep_sum, hr1, hs2, hps_mset, htoFinset]
        rw [Finset.sum_insert ha_notMem]
        have hacc_add :
            (∑ x ∈ rest.toFinset, ∑ b ∈ G.fixedNeighbors x,
                ((((G.fixedNeighbors a).val.map fun b₁ => (π b₁).val) + acc).filter
                  fun p => (π b).val < p).card) =
              (∑ x ∈ rest.toFinset, ∑ b ∈ G.fixedNeighbors x,
                  (acc.filter fun p => (π b).val < p).card) +
                ∑ x ∈ rest.toFinset, ∑ b₁ ∈ G.fixedNeighbors a, ∑ b₂ ∈ G.fixedNeighbors x,
                  if π b₂ < π b₁ then 1 else 0 := by
          have hterm : ∀ x ∈ rest.toFinset,
              (∑ b ∈ G.fixedNeighbors x,
                  ((((G.fixedNeighbors a).val.map fun b₁ => (π b₁).val) + acc).filter
                    fun p => (π b).val < p).card) =
                (∑ b ∈ G.fixedNeighbors x, (acc.filter fun p => (π b).val < p).card) +
                  ∑ b₁ ∈ G.fixedNeighbors a, ∑ b₂ ∈ G.fixedNeighbors x,
                    if π b₂ < π b₁ then 1 else 0 := by
            intro x _
            have hadd : ∀ b : B,
                ((((G.fixedNeighbors a).val.map fun b₁ => (π b₁).val) + acc).filter
                    fun p => (π b).val < p).card =
                  (acc.filter fun p => (π b).val < p).card +
                    ∑ b₁ ∈ G.fixedNeighbors a, if π b < π b₁ then 1 else 0 := by
              intro b
              rw [Multiset.filter_add, Multiset.card_add, add_comm]
              congr 1
              rw [Multiset.filter_map, Multiset.card_map]
              have hcard :
                  ((G.fixedNeighbors a).val.filter
                      ((fun p => (π b).val < p) ∘ fun b₁ => (π b₁).val)).card =
                    ((G.fixedNeighbors a).filter fun b₁ => π b < π b₁).card := rfl
              rw [hcard, Finset.card_filter]
            simp_rw [hadd, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        rw [hacc_add]
        have hdouble :
            (∑ a₁ ∈ insert a rest.toFinset, ∑ a₂ ∈ insert a rest.toFinset,
                if a₁ < a₂ then
                  ∑ b₁ ∈ G.fixedNeighbors a₁, ∑ b₂ ∈ G.fixedNeighbors a₂,
                    if π b₂ < π b₁ then 1 else 0
                else 0) =
              (∑ a₂ ∈ rest.toFinset, ∑ b₁ ∈ G.fixedNeighbors a, ∑ b₂ ∈ G.fixedNeighbors a₂,
                  if π b₂ < π b₁ then 1 else 0) +
                ∑ a₁ ∈ rest.toFinset, ∑ a₂ ∈ rest.toFinset,
                  if a₁ < a₂ then
                    ∑ b₁ ∈ G.fixedNeighbors a₁, ∑ b₂ ∈ G.fixedNeighbors a₂,
                      if π b₂ < π b₁ then 1 else 0
                  else 0 := by
          rw [Finset.sum_insert ha_notMem]
          have hrow_a :
              (∑ a₂ ∈ insert a rest.toFinset,
                  if a < a₂ then
                    ∑ b₁ ∈ G.fixedNeighbors a, ∑ b₂ ∈ G.fixedNeighbors a₂,
                      if π b₂ < π b₁ then 1 else 0
                  else 0) =
                ∑ a₂ ∈ rest.toFinset, ∑ b₁ ∈ G.fixedNeighbors a, ∑ b₂ ∈ G.fixedNeighbors a₂,
                  if π b₂ < π b₁ then 1 else 0 := by
            rw [Finset.sum_insert ha_notMem]
            simp only [lt_irrefl, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
            simp only [ha_lt_rest a₂ ha₂, ↓reduceIte]
          have hcol_a :
              (∑ a₁ ∈ rest.toFinset, ∑ a₂ ∈ insert a rest.toFinset,
                  if a₁ < a₂ then
                    ∑ b₁ ∈ G.fixedNeighbors a₁, ∑ b₂ ∈ G.fixedNeighbors a₂,
                      if π b₂ < π b₁ then 1 else 0
                  else 0) =
                ∑ a₁ ∈ rest.toFinset, ∑ a₂ ∈ rest.toFinset,
                  if a₁ < a₂ then
                    ∑ b₁ ∈ G.fixedNeighbors a₁, ∑ b₂ ∈ G.fixedNeighbors a₂,
                      if π b₂ < π b₁ then 1 else 0
                  else 0 := by
            refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
            rw [Finset.sum_insert ha_notMem]
            have hnot : ¬ a₁ < a := not_lt_of_gt (ha_lt_rest a₁ ha₁)
            simp only [hnot, ↓reduceIte, zero_add]
          rw [hrow_a, hcol_a]
        rw [hdouble]
        omega
      · rw [hr2, hs2, hps_mset, htoFinset]
        have hval : (insert a rest.toFinset).val = a ::ₘ rest.toFinset.val :=
          Finset.insert_val_of_notMem ha_notMem
        rw [hval, Multiset.cons_bind]
        ac_rfl
  have hnd_all : (Finset.univ.sort (· ≤ ·) : List A).Nodup := Finset.sort_nodup _ _
  have hsort_all : (Finset.univ.sort (· ≤ ·) : List A).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have huniv : (Finset.univ.sort (· ≤ ·) : List A).toFinset = Finset.univ := by
    ext a; simp
  rw [sweepCrossings, (haux _ 0 hnd_all hsort_all).1, huniv]
  simp only [Multiset.filter_zero, Multiset.card_zero, Finset.sum_const_zero, zero_add]
  rw [← G.edgePairCrossings_eq_crossingCount π, G.edgePairCrossings_eq_card π, Finset.card_filter,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext a₁
    rw [Finset.sum_comm]
  have hfix : ∀ a : A, G.fixedNeighbors a = Finset.univ.filter fun b => G.adj a b := by
    intro a
    ext b
    simp [OCMInstance.mem_fixedNeighbors]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  by_cases hlt : a₁ < a₂
  · simp only [hlt, ↓reduceIte]
    rw [hfix a₁, hfix a₂]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    by_cases h1 : G.adj a₁ b₁
    · simp only [h1, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases h2 : G.adj a₂ b₂ <;> by_cases h3 : π b₂ < π b₁ <;> simp [h2, h3]
    · simp only [h1, ↓reduceIte, false_and]
      exact (Finset.sum_eq_zero fun b₂ _ => by simp).symm
  · simp only [hlt, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    simp

end OCMInstance

/-! ### Part 3: Fast Transitive Closure via Reverse Topological Order (`main.tex:600-603`) -/

section FastTransitiveClosure

variable {V : Type*}

/-- Reverse topological-order reachability propagation (`main.tex:600-603`): given a topological
ordering `l` of a DAG `D`, recurses to the tail first (traversing `l` in reverse) and sets
`R(u) = ⋃_{w ∈ tail, D.Adj u w} ({w} ∪ R(w))`. -/
def revTopoReach [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    List V → (V → Finset V)
  | [] => fun _ => ∅
  | u :: rest =>
    let R := revTopoReach D rest
    let ru := (rest.toFinset.filter fun w => D.Adj u w).biUnion fun w => insert w (R w)
    Function.update R u ru

@[simp]
theorem revTopoReach_nil [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    revTopoReach D [] u = ∅ := by
  rfl

theorem revTopoReach_cons [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (u : V) (rest : List V) :
    revTopoReach D (u :: rest) =
      Function.update (revTopoReach D rest) u
        ((rest.toFinset.filter fun w => D.Adj u w).biUnion fun w =>
          insert w (revTopoReach D rest w)) := by
  rfl

private theorem transGen_cases_head {r : V → V → Prop} {x y : V}
    (h : Relation.TransGen r x y) :
    r x y ∨ ∃ z, r x z ∧ Relation.TransGen r z y := by
  induction h with
  | single hxy => exact Or.inl hxy
  | tail _ hyz ih =>
    rcases ih with hxy | ⟨w, hxw, hwy⟩
    · exact Or.inr ⟨_, hxy, Relation.TransGen.single hyz⟩
    · exact Or.inr ⟨w, hxw, Relation.TransGen.tail hwy hyz⟩

/-- **Correctness of Reverse Topological-Order Transitive Closure (`main.tex:600-603`)**: for any
finite DAG `D` and any duplicate-free topological ordering `l` covering all vertices of `D`,
`w ∈ revTopoReach D l u` if and only if `Relation.TransGen D.Adj u w`. -/
theorem mem_revTopoReach_iff_transGen [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {l : List V} (hnd : l.Nodup) (hmem : ∀ v : V, v ∈ l)
    (htopo : ∀ u v : V, D.Adj u v → l.idxOf u < l.idxOf v) (u w : V) :
    w ∈ revTopoReach D l u ↔ Relation.TransGen D.Adj u w := by
  have haux : ∀ (xs : List V), xs.Nodup →
      (∀ x ∈ xs, ∀ y : V, D.Adj x y → y ∈ xs ∧ xs.idxOf x < xs.idxOf y) →
      ∀ x ∈ xs, ∀ y : V, y ∈ revTopoReach D xs x ↔ Relation.TransGen D.Adj x y := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ x hx
      simp at hx
    | cons a rest ih =>
      intro hnd_xs hclosed
      rw [List.nodup_cons] at hnd_xs
      have hrest_closed :
          ∀ x ∈ rest, ∀ y : V, D.Adj x y → y ∈ rest ∧ rest.idxOf x < rest.idxOf y := by
        intro x hx y hxy
        have hfull := hclosed x (List.mem_cons_of_mem a hx) y hxy
        have hxa : x ≠ a := fun h => hnd_xs.1 (h ▸ hx)
        have hya : y ≠ a := by
          intro h
          subst y
          have h1 : (a :: rest).idxOf a = 0 := List.idxOf_cons_self
          rw [h1] at hfull
          omega
        have hy_rest : y ∈ rest := (List.mem_cons.mp hfull.1).resolve_left hya
        have hidx : rest.idxOf x < rest.idxOf y := by
          have hlt := hfull.2
          rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hya)] at hlt
          exact Nat.lt_of_succ_lt_succ hlt
        exact ⟨hy_rest, hidx⟩
      have hih := ih hnd_xs.2 hrest_closed
      intro x hx y
      simp only [revTopoReach]
      rcases List.mem_cons.mp hx with hxa | hx_rest
      · subst x
        rw [Function.update_self, Finset.mem_biUnion]
        constructor
        · rintro ⟨z, hz, hyz⟩
          simp only [Finset.mem_filter, List.mem_toFinset] at hz
          rcases Finset.mem_insert.mp hyz with rfl | hyR
          · exact Relation.TransGen.single hz.2
          · exact Relation.TransGen.head hz.2 ((hih z hz.1 y).mp hyR)
        · intro htr
          rcases transGen_cases_head htr with hay | ⟨z, haz, hzy⟩
          · have hy_all := hclosed a List.mem_cons_self y hay
            have hya : y ≠ a := by
              intro h
              subst y
              exact lt_irrefl _ hy_all.2
            have hy_rest : y ∈ rest := (List.mem_cons.mp hy_all.1).resolve_left hya
            exact ⟨y, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy_rest, hay⟩,
              Finset.mem_insert_self y _⟩
          · have hz_all := hclosed a List.mem_cons_self z haz
            have hza : z ≠ a := by
              intro h
              subst z
              exact lt_irrefl _ hz_all.2
            have hz_rest : z ∈ rest := (List.mem_cons.mp hz_all.1).resolve_left hza
            exact ⟨z, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz_rest, haz⟩,
              Finset.mem_insert_of_mem ((hih z hz_rest y).mpr hzy)⟩
      · have hxa : x ≠ a := fun h => hnd_xs.1 (h ▸ hx_rest)
        rw [Function.update_of_ne hxa]
        exact hih x hx_rest y
  exact haux l hnd (fun x _ y hxy => ⟨hmem y, htopo x y hxy⟩) u (hmem u) w

end FastTransitiveClosure

/-! ### Part 4: Cutwidth (`main.tex:578-583`) -/

/-- Every finite vertex type admits an injective numbering into `ℕ`. -/
theorem nonempty_numbering (V : Type*) [Finite V] : Nonempty (V ↪ ℕ) :=
  ⟨(@Fintype.equivFin V (Fintype.ofFinite V)).toEmbedding.trans Fin.valEmbedding⟩

section Cutwidth

variable {V : Type*} [Fintype V]

/-- Number of edges of `G` crossing the cut immediately after position `i` under an injective
numbering $\pi : V \hookrightarrow \mathbb{N}$: $|\{\{u, v\} \in E \mid \pi(u) \le i < \pi(v)\}|$
(`main.tex:580`). Because `π u ≤ i < π v` uniquely orients each crossing undirected edge, this
equals the filtered ordered-pair cardinality. -/
def cutAt (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ π p.1 ≤ i ∧ i < π p.2).card

/-- Maximum position assigned by a numbering `π : V ↪ ℕ` (or `0` when `V` is empty). -/
def numberingMax (π : V ↪ ℕ) : ℕ :=
  Finset.univ.sup π

theorem cutAt_eq_zero_of_ge (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) {i : ℕ}
    (hi : numberingMax π ≤ i) : cutAt G π i = 0 := by
  rw [cutAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ _ ⟨_, _, hlt⟩
  dsimp only at hlt
  have hle : π v ≤ numberingMax π := Finset.le_sup (f := π) (Finset.mem_univ v)
  omega

/-- Cutwidth of a specific injective numbering `π : V ↪ ℕ`, namely
$\max_{i \in \mathbb{N}} |\{\{u, v\} \in E \mid \pi(u) \le i < \pi(v)\}|$ (`main.tex:580`). -/
def numberingCutwidth (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) : ℕ :=
  (Finset.range (numberingMax π + 1)).sup fun i => cutAt G π i

theorem cutAt_le_numberingCutwidth (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) (i : ℕ) :
    cutAt G π i ≤ numberingCutwidth G π := by
  by_cases hi : i < numberingMax π + 1
  · exact Finset.le_sup (f := fun j => cutAt G π j) (Finset.mem_range.mpr hi)
  · rw [cutAt_eq_zero_of_ge G π (by omega)]
    exact Nat.zero_le _

theorem numberingCutwidth_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) (k : ℕ) :
    numberingCutwidth G π ≤ k ↔ ∀ i : ℕ, cutAt G π i ≤ k := by
  constructor
  · intro h i
    exact le_trans (cutAt_le_numberingCutwidth G π i) h
  · intro h
    exact Finset.sup_le fun i _ => h i

/-- **Cutwidth of a finite graph (`main.tex:580`)**:
$\mathrm{cw}(G) = \min_{\pi : V \hookrightarrow \mathbb{N}} \max_{i \in \mathbb{N}}
|\{\{u, v\} \in E \mid \pi(u) \le i < \pi(v)\}|$. -/
noncomputable def graphCutwidth (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  WellFounded.min Nat.lt_wfRel.wf (Set.range (numberingCutwidth G))
    (let ⟨π₀⟩ := nonempty_numbering V; ⟨numberingCutwidth G π₀, π₀, rfl⟩)

theorem graphCutwidth_le (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ↪ ℕ) :
    graphCutwidth G ≤ numberingCutwidth G π :=
  Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf (Set.range (numberingCutwidth G))
    ⟨π, rfl⟩)

theorem exists_numberingCutwidth_eq_graphCutwidth (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : V ↪ ℕ, numberingCutwidth G π = graphCutwidth G :=
  WellFounded.min_mem Nat.lt_wfRel.wf (Set.range (numberingCutwidth G))
    (let ⟨π₀⟩ := nonempty_numbering V; ⟨numberingCutwidth G π₀, π₀, rfl⟩)

theorem le_graphCutwidth_of_forall (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ π : V ↪ ℕ, k ≤ numberingCutwidth G π) : k ≤ graphCutwidth G := by
  obtain ⟨π, hπ⟩ := exists_numberingCutwidth_eq_graphCutwidth G
  rw [← hπ]
  exact h π

/-- **Degree Lower Bound on Cutwidth**: every vertex `v` of degree $d$ forces
$\lceil d / 2 \rceil = (d + 1) / 2 \le \mathrm{cw}(G)$. -/
theorem degree_div_two_le_graphCutwidth (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.degree v + 1) / 2 ≤ graphCutwidth G := by
  classical
  apply le_graphCutwidth_of_forall
  intro π
  let L : Finset V := (G.neighborFinset v).filter fun u => π u < π v
  let R : Finset V := (G.neighborFinset v).filter fun u => π v < π u
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro u hL hR
    have h1 : π u < π v := (Finset.mem_filter.mp hL).2
    have h2 : π v < π u := (Finset.mem_filter.mp hR).2
    omega
  have hunion : L ∪ R = G.neighborFinset v := by
    ext u
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hu
      have hne : u ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm
      rcases lt_or_gt_of_ne (fun h => hne (π.injective h)) with hlt | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, hgt⟩
  have hdeg : G.degree v = L.card + R.card := by
    rw [← G.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hR_le : R.card ≤ cutAt G π (π v) := by
    rw [cutAt]
    refine Finset.card_le_card_of_injOn (fun u => (v, u)) (fun u hu => ?_)
      (fun u₁ _ u₂ _ h => congrArg Prod.snd h)
    rcases Finset.mem_filter.mp hu with ⟨hn, hgt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset v u).mp hn, le_rfl, hgt⟩
  have hL_le : L.card ≤ numberingCutwidth G π := by
    by_cases hL0 : L.card = 0
    · omega
    · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      have hv_pos : 0 < π v := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hu₀).2
      have hcut : L.card ≤ cutAt G π (π v - 1) := by
        rw [cutAt]
        refine Finset.card_le_card_of_injOn (fun u => (u, v)) (fun u hu => ?_)
          (fun u₁ _ u₂ _ h => congrArg Prod.fst h)
        rcases Finset.mem_filter.mp hu with ⟨hn, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.adj_comm _ _).mp ((G.mem_neighborFinset v u).mp hn),
          by dsimp only; omega, by dsimp only; omega⟩
      exact le_trans hcut (cutAt_le_numberingCutwidth G π (π v - 1))
  have hR_cw : R.card ≤ numberingCutwidth G π :=
    le_trans hR_le (cutAt_le_numberingCutwidth G π (π v))
  omega

/-- Bipartite cut characterization: `cutAt G.toSimpleGraph π i` equals the number of edges
`(a, b)` of `G` whose endpoints lie on opposite sides of cut `i`. -/
theorem cutAt_toSimpleGraph_eq {A B : Type*} [Fintype A] [Fintype B]
    (G : OCMInstance A B) [DecidableRel G.adj] (π : (A ⊕ B) ↪ ℕ) (i : ℕ) :
    cutAt G.toSimpleGraph π i =
      (Finset.univ.filter fun p : A × B =>
        G.adj p.1 p.2 ∧
          ((π (Sum.inl p.1) ≤ i ∧ i < π (Sum.inr p.2)) ∨
            (π (Sum.inr p.2) ≤ i ∧ i < π (Sum.inl p.1)))).card := by
  classical
  rw [cutAt]
  refine Finset.card_bij
    (fun p hp =>
      match p with
      | (Sum.inl a, Sum.inr b) => (a, b)
      | (Sum.inr b, Sum.inl a) => (a, b)
      | (Sum.inl _, Sum.inl _) =>
          False.elim ((G.not_toSimpleGraph_adj_inl_inl _ _) (Finset.mem_filter.mp hp).2.1)
      | (Sum.inr _, Sum.inr _) =>
          False.elim ((G.not_toSimpleGraph_adj_inr_inr _ _) (Finset.mem_filter.mp hp).2.1))
    ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, hadj, hle, hlt⟩
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact absurd hadj (G.not_toSimpleGraph_adj_inl_inl a a')
      | inr b =>
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (G.toSimpleGraph_adj_inl_inr a b).mp hadj, Or.inl ⟨hle, hlt⟩⟩
    | inr b =>
      cases y with
      | inl a =>
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (G.toSimpleGraph_adj_inr_inl b a).mp hadj, Or.inr ⟨hle, hlt⟩⟩
      | inr b' => exact absurd hadj (G.not_toSimpleGraph_adj_inr_inr b b')
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    rcases Finset.mem_filter.mp hp₁ with ⟨_, hadj₁, hle₁, hlt₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hadj₂, hle₂, hlt₂⟩
    cases x₁ with
    | inl a₁ =>
      cases y₁ with
      | inl a' => exact absurd hadj₁ (G.not_toSimpleGraph_adj_inl_inl a₁ a')
      | inr b₁ =>
        cases x₂ with
        | inl a₂ =>
          cases y₂ with
          | inl a' => exact absurd hadj₂ (G.not_toSimpleGraph_adj_inl_inl a₂ a')
          | inr b₂ =>
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
        | inr b₂ =>
          cases y₂ with
          | inl a₂ =>
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            dsimp only at hle₁ hlt₁ hle₂ hlt₂
            omega
          | inr b' => exact absurd hadj₂ (G.not_toSimpleGraph_adj_inr_inr b₂ b')
    | inr b₁ =>
      cases y₁ with
      | inl a₁ =>
        cases x₂ with
        | inl a₂ =>
          cases y₂ with
          | inl a' => exact absurd hadj₂ (G.not_toSimpleGraph_adj_inl_inl a₂ a')
          | inr b₂ =>
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            dsimp only at hle₁ hlt₁ hle₂ hlt₂
            omega
        | inr b₂ =>
          cases y₂ with
          | inl a₂ =>
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
          | inr b' => exact absurd hadj₂ (G.not_toSimpleGraph_adj_inr_inr b₂ b')
      | inr b' => exact absurd hadj₁ (G.not_toSimpleGraph_adj_inr_inr b₁ b')
  · rintro ⟨a, b⟩ hab
    rcases Finset.mem_filter.mp hab with ⟨_, hadj, ⟨hle, hlt⟩ | ⟨hle, hlt⟩⟩
    · refine ⟨(Sum.inl a, Sum.inr b), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (G.toSimpleGraph_adj_inl_inr a b).mpr hadj, hle, hlt⟩
    · refine ⟨(Sum.inr b, Sum.inl a), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (G.toSimpleGraph_adj_inr_inl b a).mpr hadj, hle, hlt⟩

/-- Degree of a free vertex `Sum.inr b` in `G.toSimpleGraph` equals `(G.freeNeighbors b).card`. -/
theorem degree_toSimpleGraph_inr {A B : Type*} [Fintype A] [Fintype B]
    (G : OCMInstance A B) [DecidableRel G.adj] (b : B) :
    G.toSimpleGraph.degree (Sum.inr b) = (G.freeNeighbors b).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun x hx =>
      match x with
      | Sum.inl a => a
      | Sum.inr b' =>
          False.elim ((G.not_toSimpleGraph_adj_inr_inr b b')
            ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx)))
    ?_ ?_ ?_
  · rintro (a | b') hx
    · exact (G.mem_freeNeighbors).mpr
        ((G.toSimpleGraph_adj_inr_inl b a).mp ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx))
    · exact absurd ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx)
        (G.not_toSimpleGraph_adj_inr_inr b b')
  · rintro (a₁ | b₁) hx₁ (a₂ | b₂) hx₂ hEq
    · exact congrArg Sum.inl hEq
    · exact absurd ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx₂)
        (G.not_toSimpleGraph_adj_inr_inr b b₂)
    · exact absurd ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx₁)
        (G.not_toSimpleGraph_adj_inr_inr b b₁)
    · exact absurd ((G.toSimpleGraph.mem_neighborFinset _ _).mp hx₁)
        (G.not_toSimpleGraph_adj_inr_inr b b₁)
  · intro a ha
    refine ⟨Sum.inl a, ?_, rfl⟩
    exact (G.toSimpleGraph.mem_neighborFinset _ _).mpr
      ((G.toSimpleGraph_adj_inr_inl b a).mpr ((G.mem_freeNeighbors).mp ha))

/-- Star OCM instance $K_{1, 5}$ (`A = Fin 5`, `B = Fin 1`, all 5 edges). -/
def starK15 : OCMInstance (Fin 5) (Fin 1) where
  adj _ _ := True

instance instDecidableRelStarK15 : DecidableRel starK15.adj :=
  fun _ _ => isTrue (by unfold starK15; trivial)

/-- **Formalization Note Counterexample (`main.tex:583`)**: the star $K_{1, 5}$ has OCM crossing
number `0` (in fact is planar) yet has cutwidth `3`, illustrating that cutwidth is not literally a
lower bound on crossing number without the degree-square correction term of Djidjev–Vrt'o (2003). -/
theorem counterexample_starK15_cutwidth_gt_ocmCrossings :
    starK15.optCrossings = 0 ∧ 3 ≤ graphCutwidth starK15.toSimpleGraph := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    let π₁ : Order (Fin 1) := Equiv.refl (Fin 1)
    have hle := starK15.optCrossings_le π₁
    have h0 : starK15.crossingCount π₁ = 0 := by
      rw [OCMInstance.crossingCount_eq_sum]
      simp
    omega
  · have hdeg : starK15.toSimpleGraph.degree (Sum.inr (0 : Fin 1)) = 5 := by
      rw [degree_toSimpleGraph_inr]
      have hset : starK15.freeNeighbors (0 : Fin 1) = Finset.univ := by
        ext a
        simp only [OCMInstance.mem_freeNeighbors, Finset.mem_univ, iff_true]
        unfold starK15
        trivial
      rw [hset]
      simp
    have hlb := degree_div_two_le_graphCutwidth starK15.toSimpleGraph (Sum.inr (0 : Fin 1))
    rw [hdeg] at hlb
    exact hlb

end Cutwidth

/-! ### Part 5: Concrete Paper Figures (`fig:combined_figure`, `fig:ocm_cycle`, `fig:OCM_instance`)
-/

/-- **Figure 1 (`fig:combined_figure`, `main.tex:179-238`)**: $A = \{1, 2, 3\}$ (`Fin 3`),
$B = \{4, 5, 6\}$ (`Fin 3`), edges `(2, 6), (1, 6), (2, 5), (2, 4), (3, 4)`. -/
def fig1Instance : OCMInstance (Fin 3) (Fin 3) where
  adj a b :=
    (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
    (b = 1 ∧ a = 1) ∨
    (b = 2 ∧ (a = 0 ∨ a = 1))

instance instDecidableRelFig1 : DecidableRel fig1Instance.adj :=
  fun a b => inferInstanceAs (Decidable
    ((b = 0 ∧ (a = 1 ∨ a = 2)) ∨ (b = 1 ∧ a = 1) ∨ (b = 2 ∧ (a = 0 ∨ a = 1))))

/-- Ordering `(4, 5, 6)` of `fig:combined_figure` subfigure (a). -/
def fig1Order456 : Order (Fin 3) :=
  Equiv.refl (Fin 3)

/-- Ordering `(6, 5, 4)` of `fig:combined_figure` subfigure (b). -/
def fig1Order654 : Order (Fin 3) where
  toFun := fun b => match b with | 0 => 2 | 1 => 1 | 2 => 0
  invFun := fun i => match i with | 0 => 2 | 1 => 1 | 2 => 0
  left_inv := by intro b; fin_cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- **Verification of Figure 1 (`fig:combined_figure`, `main.tex:179-238`)**: ordering `(4, 5, 6)`
has exactly `5` crossings, while `(6, 5, 4)` has `0` crossings and is optimal. -/
theorem fig1_verified :
    fig1Instance.crossingCount fig1Order456 = 5 ∧
      fig1Instance.crossingCount fig1Order654 = 0 ∧
      fig1Instance.IsOptimalOrder fig1Order654 := by
  have h5 : fig1Instance.crossingCount fig1Order456 = 5 := by
    rw [OCMInstance.crossingCount_eq_sum]
    simp only [OCMInstance.crossingNum_eq_card, fig1Order456]
    decide
  have h0 : fig1Instance.crossingCount fig1Order654 = 0 := by
    rw [OCMInstance.crossingCount_eq_sum]
    simp only [OCMInstance.crossingNum_eq_card, fig1Order654]
    decide
  refine ⟨h5, h0, ?_⟩
  rw [OCMInstance.isOptimalOrder_iff]
  intro σ
  rw [h0]
  exact Nat.zero_le _

/-- **Figures 2 & 3 (`fig:ocm_cycle` & `fig:penalty_graph`, `main.tex:254-342`)**:
$A = \{1,\dots,9\}$ (`Fin 9`, zero-indexed `0..8`), $B = \{10, 11, 12\}$ (`Fin 3`, indexed
`0 ↦ 10`, `1 ↦ 11`, `2 ↦ 12`), with $N(10) = \{3, 4, 9\}$, $N(11) = \{5\}$,
$N(12) = \{1, 2, 6, 7, 8\}$. -/
def fig2Instance : OCMInstance (Fin 9) (Fin 3) where
  adj a b :=
    (b = 0 ∧ (a = 2 ∨ a = 3 ∨ a = 8)) ∨
    (b = 1 ∧ a = 4) ∨
    (b = 2 ∧ (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7))

instance instDecidableRelFig2 : DecidableRel fig2Instance.adj :=
  fun a b => inferInstanceAs (Decidable
    ((b = 0 ∧ (a = 2 ∨ a = 3 ∨ a = 8)) ∨
      (b = 1 ∧ a = 4) ∨
      (b = 2 ∧ (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7))))

/-- Ordering `(11, 12, 10)` (`1 ↦ 0, 2 ↦ 1, 0 ↦ 2`) from `main.tex:342`. -/
def fig2OptimalOrder : Order (Fin 3) where
  toFun := fun b => match b with | 0 => 2 | 1 => 0 | 2 => 1
  invFun := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0
  left_inv := by intro b; fin_cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- **Verification of Figures 2 & 3 (`fig:ocm_cycle`, `fig:penalty_graph`, `main.tex:254-342`)**:
verifies all six entries of the crossing table, the weighted 3-cycle $10 \xrightarrow{1} 11
\xrightarrow{1} 12 \xrightarrow{3} 10$ in $G_p$, the trivial lower bound $L = 9$, optimality of
the FAS $\{(10, 11)\}$ of weight $1$, and optimality of the topological ordering $(11, 12, 10)$
with $10$ crossings. -/
theorem fig2_verified :
    fig2Instance.crossingNum 0 1 = 1 ∧
      fig2Instance.crossingNum 1 0 = 2 ∧
      fig2Instance.crossingNum 0 2 = 9 ∧
      fig2Instance.crossingNum 2 0 = 6 ∧
      fig2Instance.crossingNum 1 2 = 2 ∧
      fig2Instance.crossingNum 2 1 = 3 ∧
      fig2Instance.trivialLowerBound = 9 ∧
      IsSimpleCycle fig2Instance.penaltyGraph [0, 1, 2] ∧
      fig2Instance.penaltyWeightedDigraph.weight 0 1 = 1 ∧
      fig2Instance.penaltyWeightedDigraph.weight 1 2 = 1 ∧
      fig2Instance.penaltyWeightedDigraph.weight 2 0 = 3 ∧
      IsOptimalFAS fig2Instance.penaltyWeightedDigraph {(0, 1)} ∧
      IsTopologicalOrdering (deleteArcs fig2Instance.penaltyGraph {(0, 1)}) fig2OptimalOrder ∧
      fig2Instance.crossingCount fig2OptimalOrder = 10 ∧
      fig2Instance.IsOptimalOrder fig2OptimalOrder := by
  have hc01 : fig2Instance.crossingNum 0 1 = 1 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hc10 : fig2Instance.crossingNum 1 0 = 2 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hc02 : fig2Instance.crossingNum 0 2 = 9 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hc20 : fig2Instance.crossingNum 2 0 = 6 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hc12 : fig2Instance.crossingNum 1 2 = 2 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hc21 : fig2Instance.crossingNum 2 1 = 3 := by rw [OCMInstance.crossingNum_eq_card]; decide
  have hL : fig2Instance.trivialLowerBound = 9 := by
    rw [fig2Instance.trivialLowerBound_eq_sum_lt (Equiv.refl (Fin 3))]
    simp only [OCMInstance.crossingNum_eq_card]
    decide
  have hcyc : IsSimpleCycle fig2Instance.penaltyGraph [0, 1, 2] := by
    refine ⟨by decide, by decide, fun i => ?_⟩
    fin_cases i
    · rw [OCMInstance.penaltyGraph_adj]
      change fig2Instance.crossingNum 0 1 < fig2Instance.crossingNum 1 0; omega
    · rw [OCMInstance.penaltyGraph_adj]
      change fig2Instance.crossingNum 1 2 < fig2Instance.crossingNum 2 1; omega
    · rw [OCMInstance.penaltyGraph_adj]
      change fig2Instance.crossingNum 2 0 < fig2Instance.crossingNum 0 2; omega
  have htopo : IsTopologicalOrdering (deleteArcs fig2Instance.penaltyGraph {(0, 1)})
      fig2OptimalOrder := by
    rw [isTopologicalOrdering_iff]
    intro u v huv
    rcases (deleteArcs_adj _ _ _ _).mp huv with ⟨hadj, hnot⟩
    rw [OCMInstance.penaltyGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all [fig2OptimalOrder]
  have hXfas : IsFeedbackArcSet fig2Instance.penaltyWeightedDigraph.graph {(0, 1)} := by
    rw [OCMInstance.penaltyWeightedDigraph_graph, isFeedbackArcSet_iff]
    refine ⟨fun e he => ?_, htopo.acyclic⟩
    rcases Finset.mem_singleton.mp he with rfl
    rw [OCMInstance.penaltyGraph_adj]; dsimp only; omega
  have hXopt : IsOptimalFAS fig2Instance.penaltyWeightedDigraph {(0, 1)} := by
    rw [isOptimalFAS_iff]
    refine ⟨hXfas, fun Y hY => ?_⟩
    have hC : IsSimpleCycleEdgeSet fig2Instance.penaltyWeightedDigraph.graph
        (cycleEdges [0, 1, 2] hcyc.ne_nil) := by
      rw [OCMInstance.penaltyWeightedDigraph_graph, isSimpleCycleEdgeSet_iff]
      exact ⟨[0, 1, 2], hcyc, rfl⟩
    have hlb := disjointCyclePackingLB_le_fasWeight fig2Instance.penaltyWeightedDigraph
      (P := [cycleEdges [0, 1, 2] hcyc.ne_nil])
      (fun C hmem => by rcases List.mem_singleton.mp hmem with rfl; exact hC)
      (List.pairwise_singleton _ _) hY
    have hlb_eq : disjointCyclePackingLB fig2Instance.penaltyWeightedDigraph
        [cycleEdges [0, 1, 2] hcyc.ne_nil] = 1 := by
      have hset : cycleEdges ([0, 1, 2] : List (Fin 3)) hcyc.ne_nil = {(0, 1), (1, 2), (2, 0)} := by
        ext ⟨u, v⟩
        rw [mem_cycleEdges_iff]
        simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, List.length_cons, List.length_nil,
          Finset.mem_insert, Finset.mem_singleton]
        fin_cases u <;> fin_cases v <;> simp
      rw [disjointCyclePackingLB_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hset]
      apply le_antisymm
      · have hle := minArcWeight_le (fun e => fig2Instance.penaltyWeightedDigraph.weight e.1 e.2)
          (C := ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3))) (e := (0, 1)) (by simp)
        rw [OCMInstance.penaltyWeightedDigraph_weight] at hle
        dsimp only at hle
        exact le_trans hle (by omega)
      · rw [minArcWeight_eq_min' _ (by decide)]
        refine Finset.le_min' _ _ _ fun n hn => ?_
        rcases Finset.mem_image.mp hn with ⟨e, he, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [OCMInstance.penaltyWeightedDigraph_weight]
        rcases he with rfl | rfl | rfl <;> (dsimp only; omega)
    have hwX : fasWeight fig2Instance.penaltyWeightedDigraph {(0, 1)} = 1 := by
      rw [fasWeight_eq_sum, Finset.sum_singleton, OCMInstance.penaltyWeightedDigraph_weight]
      dsimp only
      omega
    omega
  have hcr : fig2Instance.crossingCount fig2OptimalOrder = 10 := by
    rw [OCMInstance.crossingCount_eq_sum]
    simp only [OCMInstance.crossingNum_eq_card, fig2OptimalOrder]
    decide
  have hopt : fig2Instance.IsOptimalOrder fig2OptimalOrder :=
    fig2Instance.isOptimalOrder_of_isOptimalFAS_topological hXopt htopo
  refine ⟨hc01, hc10, hc02, hc20, hc12, hc21, hL, hcyc, ?_, ?_, ?_, hXopt, htopo, hcr, hopt⟩
  · simp [hc01, hc10]
  · simp [hc12, hc21]
  · simp [hc02, hc20]

/-! ### Part 6: Cutwidth of Figure 2 (`main.tex:582`) -/

/-- Position-vector interpretation of the sequence `[11, 3, 7, 12, 6, 2, 1, 5, 10, 9, 8, 4]` from
`main.tex:582` ($\pi(1)=11, \pi(2)=3, \dots, \pi(12)=4$). -/
def fig2PositionVector : (Fin 9 ⊕ Fin 3) ↪ ℕ where
  toFun
    | Sum.inl 0 => 11
    | Sum.inl 1 => 3
    | Sum.inl 2 => 7
    | Sum.inl 3 => 12
    | Sum.inl 4 => 6
    | Sum.inl 5 => 2
    | Sum.inl 6 => 1
    | Sum.inl 7 => 5
    | Sum.inl 8 => 10
    | Sum.inr 0 => 9
    | Sum.inr 1 => 8
    | Sum.inr 2 => 4
  inj' := by
    rintro (a | b) (a' | b') h
    · fin_cases a <;> fin_cases a' <;> simp_all
    · fin_cases a <;> fin_cases b' <;> simp_all
    · fin_cases b <;> fin_cases a' <;> simp_all
    · fin_cases b <;> fin_cases b' <;> simp_all

/-- Literal vertex-order interpretation of `[11, 3, 7, 12, 6, 2, 1, 5, 10, 9, 8, 4]` from
`main.tex:582` (placing vertex 11 at position 1, vertex 3 at position 2, …, vertex 4 at 12). -/
def fig2LiteralSequence : (Fin 9 ⊕ Fin 3) ↪ ℕ where
  toFun
    | Sum.inl 0 => 7
    | Sum.inl 1 => 6
    | Sum.inl 2 => 2
    | Sum.inl 3 => 12
    | Sum.inl 4 => 8
    | Sum.inl 5 => 5
    | Sum.inl 6 => 3
    | Sum.inl 7 => 11
    | Sum.inl 8 => 10
    | Sum.inr 0 => 9
    | Sum.inr 1 => 1
    | Sum.inr 2 => 4
  inj' := by
    rintro (a | b) (a' | b') h
    · fin_cases a <;> fin_cases a' <;> simp_all
    · fin_cases a <;> fin_cases b' <;> simp_all
    · fin_cases b <;> fin_cases a' <;> simp_all
    · fin_cases b <;> fin_cases b' <;> simp_all

/-- **Figure 2 Cutwidth & Witness Sequence (`main.tex:582`)**:
1. The exact cutwidth of `fig:ocm_cycle` is `3`.
2. Interpreting `[11, 3, 7, 12, 6, 2, 1, 5, 10, 9, 8, 4]` as the numbering function
   `v ↦ π(v)` (`fig2PositionVector`) achieves cutwidth `3`.
3. Interpreting it literally as the vertex sequence along the line (`fig2LiteralSequence`) yields
   cutwidth `6` (attained at cut `i = 4` right after vertex 12). -/
theorem fig2_cutwidth_verified :
    graphCutwidth fig2Instance.toSimpleGraph = 3 ∧
      numberingCutwidth fig2Instance.toSimpleGraph fig2PositionVector = 3 ∧
      numberingCutwidth fig2Instance.toSimpleGraph fig2LiteralSequence = 6 ∧
      cutAt fig2Instance.toSimpleGraph fig2LiteralSequence 4 = 6 := by
  have hpos3 : numberingCutwidth fig2Instance.toSimpleGraph fig2PositionVector = 3 := by
    unfold numberingCutwidth numberingMax
    simp_rw [cutAt_toSimpleGraph_eq]
    decide
  have hlit6 : numberingCutwidth fig2Instance.toSimpleGraph fig2LiteralSequence = 6 := by
    unfold numberingCutwidth numberingMax
    simp_rw [cutAt_toSimpleGraph_eq]
    decide
  have hcut4 : cutAt fig2Instance.toSimpleGraph fig2LiteralSequence 4 = 6 := by
    rw [cutAt_toSimpleGraph_eq]
    decide
  have hdeg12 : fig2Instance.toSimpleGraph.degree (Sum.inr (2 : Fin 3)) = 5 := by
    rw [degree_toSimpleGraph_inr]
    have hset : fig2Instance.freeNeighbors (2 : Fin 3) = {0, 1, 5, 6, 7} := by
      ext a
      simp only [OCMInstance.mem_freeNeighbors, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> decide
    rw [hset]
    decide
  have hlb : 3 ≤ graphCutwidth fig2Instance.toSimpleGraph := by
    have h := degree_div_two_le_graphCutwidth fig2Instance.toSimpleGraph (Sum.inr (2 : Fin 3))
    rw [hdeg12] at h
    exact h
  have hub : graphCutwidth fig2Instance.toSimpleGraph ≤ 3 :=
    le_trans (graphCutwidth_le _ fig2PositionVector) (le_of_eq hpos3)
  exact ⟨le_antisymm hub hlb, hpos3, hlit6, hcut4⟩

/-! ### Part 7: Figure 5 (`fig:OCM_instance`) & Joint Non-Vacuity / Separation Witnesses -/

/-- **Figure 5 (`fig:OCM_instance`, `main.tex:419-457`)**: $A = \{1, 2, 3, 4\}$ (`Fin 4`),
$B = \{5, 7, 9, 6, 8, 10\}$ (`Fin 6`, indices `0..2` for `{5, 7, 9}`, indices `3..5` for
`{6, 8, 10}`), with $N(5)=N(7)=N(9)=\{1, 2\}$ and $N(6)=N(8)=N(10)=\{3, 4\}$. -/
def fig5Instance : OCMInstance (Fin 4) (Fin 6) where
  adj a b := (b.val < 3 ∧ a.val < 2) ∨ (3 ≤ b.val ∧ 2 ≤ a.val)

instance instDecidableRelFig5 : DecidableRel fig5Instance.adj :=
  fun a b => inferInstanceAs (Decidable ((b.val < 3 ∧ a.val < 2) ∨ (3 ≤ b.val ∧ 2 ≤ a.val)))

/-- Partition `{5, 7, 9}` (block `0`) before `{6, 8, 10}` (block `1`) for Figure 5. -/
def fig5Block : Fin 6 → Fin 2 :=
  fun b => if b.val < 3 then 0 else 1

/-- Identity ordering `(5, 7, 9, 6, 8, 10)` for Figure 5. -/
def fig5Order : Order (Fin 6) :=
  Equiv.refl (Fin 6)

/-- **Verification of Figure 5 (`fig:OCM_instance`, `main.tex:419-457`)**: the partition
`{5, 7, 9}` before `{6, 8, 10}` has strictly separated neighborhood intervals, and any
block-concatenated ordering incurs `0` cross-block crossings and is optimal (with `6` crossings). -/
theorem fig5_verified :
    fig5Instance.HasStrictlyOrderedIntervals fig5Block ∧
      (∀ u v : Fin 6, fig5Block u < fig5Block v → fig5Instance.crossingNum u v = 0) ∧
      fig5Instance.crossingCount fig5Order = 6 ∧
      fig5Instance.IsOptimalOrder fig5Order := by
  have hstrict : fig5Instance.HasStrictlyOrderedIntervals fig5Block := by
    rw [OCMInstance.hasStrictlyOrderedIntervals_iff]
    intro u v hlt a₁ a₂ h₁ h₂
    simp only [fig5Block] at hlt
    have hu : u.val < 3 := by
      by_contra h
      simp only [h, ↓reduceIte] at hlt
      split_ifs at hlt <;> omega
    have hv : ¬ v.val < 3 := by
      intro h
      simp only [hu, h, ↓reduceIte] at hlt
      exact lt_irrefl _ hlt
    rcases h₁ with ⟨_, ha₁⟩ | ⟨hge, _⟩
    · rcases h₂ with ⟨hvt, _⟩ | ⟨_, ha₂⟩
      · exact absurd hvt hv
      · change a₁.val < a₂.val; omega
    · omega
  have hzero : ∀ u v : Fin 6, fig5Block u < fig5Block v → fig5Instance.crossingNum u v = 0 :=
    fun u v hlt =>
      fig5Instance.crossingNum_eq_zero_of_hasNonOverlappingIntervals
        hstrict.hasNonOverlappingIntervals hlt
  have hcr : fig5Instance.crossingCount fig5Order = 6 := by
    rw [OCMInstance.crossingCount_eq_sum]
    simp only [OCMInstance.crossingNum_eq_card, fig5Order]
    decide
  have hL : fig5Instance.trivialLowerBound = 6 := by
    rw [fig5Instance.trivialLowerBound_eq_sum_lt fig5Order]
    simp only [OCMInstance.crossingNum_eq_card, fig5Order]
    decide
  refine ⟨hstrict, hzero, hcr, ?_⟩
  rw [OCMInstance.isOptimalOrder_iff]
  intro σ
  have hle := fig5Instance.trivialLowerBound_le_crossingCount σ
  omega

/-- **Joint Non-Vacuity Witness for Multi-SCC Splitting (`main.tex:352-356`)**: augments
`fig2Instance` (a cyclic 3-vertex SCC) with an additional free vertex `3` adjacent to `8`
(forming a second SCC strictly downstream of `{0, 1, 2}` in $G_p$), showing `sccs` produces a
nontrivial multi-SCC condensation (`≥ 2` components) with an actual cycle and cross-SCC arcs. -/
def multiSCCWitness : OCMInstance (Fin 9) (Fin 4) where
  adj a b :=
    (b = 0 ∧ (a = 2 ∨ a = 3 ∨ a = 8)) ∨
    (b = 1 ∧ a = 4) ∨
    (b = 2 ∧ (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7)) ∨
    (b = 3 ∧ a = 8)

instance instDecidableRelMultiSCC : DecidableRel multiSCCWitness.adj :=
  fun a b => inferInstanceAs (Decidable
    ((b = 0 ∧ (a = 2 ∨ a = 3 ∨ a = 8)) ∨
      (b = 1 ∧ a = 4) ∨
      (b = 2 ∧ (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7)) ∨
      (b = 3 ∧ a = 8)))

/-- **Joint Non-Vacuity for SCC Splitting, `RR1`, Modified `RRlarge`, and `RRLO1`**:
1. `multiSCCWitness.penaltyGraph` has a 3-cycle `[0, 1, 2]` and strict cross-SCC arcs from every
   vertex of `{0, 1, 2}` to `3`, so `sccs` yields a condensation with `2` SCCs (one cyclic of size
   3, one singleton `{3}`).
2. `RR1Strict` commits `0 ≺ 3`, `1 ≺ 3`, and `2 ≺ 3`, making vertex `3` fully determined for
   `RRLO1` (`IsDeterminedBy`).
3. On `fig2Instance` with `U = 10 = optCrossings`, modified `RRlarge` strictly dominates original
   `RRlarge`: for `(2, 0)` we have `c_{0, 2} = 9 ≤ 10` (original `RRlarge` does NOT fire), yet
   `c_{0, 2} + L - c_{2, 0} = 9 + 9 - 6 = 12 > 10` (modified `RRlarge` DOES fire!). -/
theorem nonvacuity_scc_and_reduction_rules :
    IsSimpleCycle multiSCCWitness.penaltyGraph [0, 1, 2] ∧
      multiSCCWitness.RR1Strict 0 3 ∧
      multiSCCWitness.RR1Strict 1 3 ∧
      multiSCCWitness.RR1Strict 2 3 ∧
      IsDeterminedBy (Relation.TransGen (multiSCCWitness.combinedReductionRel
        multiSCCWitness.optCrossings (Equiv.refl (Fin 4) : Order (Fin 4)))) 3 ∧
      (fig2Instance.crossingNum 0 2 ≤ fig2Instance.optCrossings ∧
        fig2Instance.optCrossings <
          fig2Instance.crossingNum 0 2 + fig2Instance.trivialLowerBound -
            fig2Instance.crossingNum 2 0) := by
  have hcyc : IsSimpleCycle multiSCCWitness.penaltyGraph [0, 1, 2] := by
    refine ⟨by decide, by decide, fun i => ?_⟩
    fin_cases i
    · rw [OCMInstance.penaltyGraph_adj]; dsimp only
      rw [OCMInstance.crossingNum_eq_card, OCMInstance.crossingNum_eq_card]; decide
    · rw [OCMInstance.penaltyGraph_adj]; dsimp only
      rw [OCMInstance.crossingNum_eq_card, OCMInstance.crossingNum_eq_card]; decide
    · rw [OCMInstance.penaltyGraph_adj]; dsimp only
      rw [OCMInstance.crossingNum_eq_card, OCMInstance.crossingNum_eq_card]; decide
  have hr0 : multiSCCWitness.RR1Strict 0 3 := by
    rw [OCMInstance.rr1Strict_iff]
    refine ⟨?_, ?_⟩
    · rw [OCMInstance.crossingNum_eq_card]; decide
    · rw [OCMInstance.crossingNum_eq_card]; decide
  have hr1 : multiSCCWitness.RR1Strict 1 3 := by
    rw [OCMInstance.rr1Strict_iff]
    refine ⟨?_, ?_⟩
    · rw [OCMInstance.crossingNum_eq_card]; decide
    · rw [OCMInstance.crossingNum_eq_card]; decide
  have hr2 : multiSCCWitness.RR1Strict 2 3 := by
    rw [OCMInstance.rr1Strict_iff]
    refine ⟨?_, ?_⟩
    · rw [OCMInstance.crossingNum_eq_card]; decide
    · rw [OCMInstance.crossingNum_eq_card]; decide
  have hdet : IsDeterminedBy (Relation.TransGen (multiSCCWitness.combinedReductionRel
      multiSCCWitness.optCrossings (Equiv.refl (Fin 4) : Order (Fin 4)))) 3 := by
    rw [isDeterminedBy_iff]
    intro w hw
    right
    fin_cases w
    · exact Relation.TransGen.single (multiSCCWitness.combinedReductionRel_of_rr1Strict _ _ hr0)
    · exact Relation.TransGen.single (multiSCCWitness.combinedReductionRel_of_rr1Strict _ _ hr1)
    · exact Relation.TransGen.single (multiSCCWitness.combinedReductionRel_of_rr1Strict _ _ hr2)
    · exact absurd rfl hw
  have hfig2 := fig2_verified
  have hopt2 : fig2Instance.optCrossings = 10 := by
    have h10 := (fig2Instance.isOptimalOrder_iff_eq_optCrossings fig2OptimalOrder).mp
      hfig2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    omega
  refine ⟨hcyc, hr0, hr1, hr2, hdet, ?_, ?_⟩
  · omega
  · omega

/-- Weighted digraph on 3 vertices with two overlapping cycles sharing the weight-2 arc `(0, 1)`:
`C₁ = {(0, 1), (1, 0)}` and `C₂ = {(0, 1), (1, 2), (2, 0)}`. -/
def overlappingCyclesDigraph : WeightedDigraph (Fin 3) where
  graph :=
    { Adj := fun u v =>
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) }
  weight u v := if u = 0 ∧ v = 1 then 2 else 1

/-- **Strict Separation Witness (`main.tex:573`)**: on `overlappingCyclesDigraph`, the two simple
cycles `C₁ = {(0, 1), (1, 0)}` and `C₂ = {(0, 1), (1, 2), (2, 0)}` share `(0, 1)`, so any
edge-disjoint packing of `{C₁, C₂}` has value at most `1`, whereas `residualCycleLB` on `[C₁, C₂]`
achieves `2 = optFASWeight`, strictly beating edge-disjoint cycle packing. -/
theorem witness_residualCycleLB_strictly_beats_disjointPacking :
    let C₁ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0)}
    let C₂ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
    IsSimpleCycleEdgeSet overlappingCyclesDigraph.graph C₁ ∧
      IsSimpleCycleEdgeSet overlappingCyclesDigraph.graph C₂ ∧
      ¬ Disjoint C₁ C₂ ∧
      disjointCyclePackingLB overlappingCyclesDigraph [C₁] = 1 ∧
      disjointCyclePackingLB overlappingCyclesDigraph [C₂] = 1 ∧
      residualCycleLB overlappingCyclesDigraph [C₁, C₂] = 2 ∧
      optFASWeight overlappingCyclesDigraph = 2 := by
  intro C₁ C₂
  have hc1 : IsSimpleCycle overlappingCyclesDigraph.graph [0, 1] := by
    refine ⟨by decide, by decide, fun i => ?_⟩
    fin_cases i <;> simp [overlappingCyclesDigraph]
  have hc2 : IsSimpleCycle overlappingCyclesDigraph.graph [0, 1, 2] := by
    refine ⟨by decide, by decide, fun i => ?_⟩
    fin_cases i <;> simp [overlappingCyclesDigraph]
  have hC1 : IsSimpleCycleEdgeSet overlappingCyclesDigraph.graph C₁ := by
    rw [isSimpleCycleEdgeSet_iff]
    refine ⟨[0, 1], hc1, ?_⟩
    ext ⟨u, v⟩
    rw [mem_cycleEdges_iff]
    simp only [C₁, Fin.exists_fin_succ, Fin.exists_fin_zero, List.length_cons, List.length_nil,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;> fin_cases v <;> simp
  have hC2 : IsSimpleCycleEdgeSet overlappingCyclesDigraph.graph C₂ := by
    rw [isSimpleCycleEdgeSet_iff]
    refine ⟨[0, 1, 2], hc2, ?_⟩
    ext ⟨u, v⟩
    rw [mem_cycleEdges_iff]
    simp only [C₂, Fin.exists_fin_succ, Fin.exists_fin_zero, List.length_cons, List.length_nil,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;> fin_cases v <;> simp
  have hndisj : ¬ Disjoint C₁ C₂ := by
    intro hd
    have h1 : (0, 1) ∈ C₁ := by simp [C₁]
    have h2 : (0, 1) ∈ C₂ := by simp [C₂]
    exact Finset.disjoint_left.mp hd h1 h2
  have hmin1 :
      minArcWeight (fun e => overlappingCyclesDigraph.weight e.1 e.2) C₁ = 1 := by
    dsimp only [C₁]
    rw [minArcWeight_eq_min' _ (by decide)]
    unfold overlappingCyclesDigraph
    decide
  have hmin2 :
      minArcWeight (fun e => overlappingCyclesDigraph.weight e.1 e.2) C₂ = 1 := by
    dsimp only [C₂]
    rw [minArcWeight_eq_min' _ (by decide)]
    unfold overlappingCyclesDigraph
    decide
  have hp1 : disjointCyclePackingLB overlappingCyclesDigraph [C₁] = 1 := by
    rw [disjointCyclePackingLB_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hmin1]
  have hp2 : disjointCyclePackingLB overlappingCyclesDigraph [C₂] = 1 := by
    rw [disjointCyclePackingLB_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hmin2]
  have hres : residualCycleLB overlappingCyclesDigraph [C₁, C₂] = 2 := by
    rw [residualCycleLB_eq, residualCycleLoop_cons, hmin1]
    dsimp only
    rw [residualCycleLoop_cons]
    dsimp only
    rw [residualCycleLoop_nil]
    dsimp only [C₁, C₂]
    rw [minArcWeight_eq_min' _ (by decide)]
    unfold overlappingCyclesDigraph
    decide
  have hopt : optFASWeight overlappingCyclesDigraph = 2 := by
    apply le_antisymm
    · have hfas : IsFeedbackArcSet overlappingCyclesDigraph.graph {(0, 1)} := by
        rw [isFeedbackArcSet_iff]
        refine ⟨fun e he => ?_, ?_⟩
        · rcases Finset.mem_singleton.mp he with rfl
          simp [overlappingCyclesDigraph]
        · have hπ : IsTopologicalOrdering
              (deleteArcs overlappingCyclesDigraph.graph {(0, 1)})
              { toFun := fun v => match v with | 0 => 2 | 1 => 0 | 2 => 1
                invFun := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0
                left_inv := by intro v; fin_cases v <;> rfl
                right_inv := by intro i; fin_cases i <;> rfl } := by
            rw [isTopologicalOrdering_iff]
            intro u v huv
            rcases (deleteArcs_adj _ _ _ _).mp huv with ⟨hadj, hnot⟩
            fin_cases u <;> fin_cases v <;> simp_all [overlappingCyclesDigraph]
          exact hπ.acyclic
      have hle := optFASWeight_le overlappingCyclesDigraph hfas
      have hw : fasWeight overlappingCyclesDigraph {(0, 1)} = 2 := by
        rw [fasWeight_eq_sum, Finset.sum_singleton]
        rfl
      omega
    · rw [← hres]
      exact residualCycleLB_le_optFASWeight overlappingCyclesDigraph
        (cs := [C₁, C₂]) (fun C hC => by
          rcases List.mem_cons.mp hC with rfl | hC
          · exact hC1
          · rcases List.mem_singleton.mp hC with rfl; exact hC2)
  exact ⟨hC1, hC2, hndisj, hp1, hp2, hres, hopt⟩

end Papers.arxiv_2411_17596

end
