module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dawes, "Selective algorithm processing
   of subset sum distributions", arXiv:2409.11076, https://arxiv.org/abs/2409.11076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11076.SelectiveRun
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Partitioning and Iterative Processing of Significant Common Divisors (IPSCD)

This module formalizes Section 4 and Section 4.1 of Nick Dawes, *"Selective Algorithm Processing
of Subset Sum Distributions"* (`arXiv:2409.11076`, `main.tex:141-168`):

- **Dynamic partitioning (§4, `main.tex:145`)**: low-efficiency trigger `(e < P1 ∧ avg e*_i < P2)`,
  Horowitz–Sahni-style meet-in-the-middle split into already-processed partition `A` and remaining
  partition `B`, exact decision and backtracking solution recovery, and `O(max(T, kn))` reinit cost.
- **IPSCD (§4.1, `main.tex:148-155`)**: divisibility invariance for single and merged
  common-divisor batches (`d_next = gcd(d, x)`), strided doubly linked list rebuild preserving
  `SelectiveState.Valid`, full multi-phase IPSCD soundness/completeness, strict divisor descent
  (`2 * x_{k+1} ≤ x_k`), and the geometric-series `O(T)` overhead bound `∑ T / d_k < T` (for
  nontrivial divisors `d_k ≥ 2`).
- **Significant GCD recognition (§4.1.1, `main.tex:157-168`)**: pairwise GCD extraction, count
  `c_d`, repaired threshold filter `c_d ≥ limit d`, score `d * c_d`, and **Formalization Note 2**
  (`literal_ipscd_reject_all_even_counterexample`) showing that the literal prose inequality
  `c_d > limit` at `main.tex:165` rejects `d = 2` on 40 even integers.

## Main definitions

- `shouldPartition`, `checkPartitionedMatch`, `runPartitionedSelective`,
  `solvePartitionedSelective`: dynamic partitioning trigger, decision, and recovery.
- `rebuildForDivisor`, `runIPSCDPhases`: strided IPSCD phase transition and multi-phase driver.
- `pairwiseGcds`, `divisibleCount`, `paperDivisorLimit`, `selectSignificantGcd`,
  `literalFilterStep3`: significant GCD recognizer and literal Step-3 filter.

## Main results

- `runPartitionedSelective_iff` and `solvePartitionedSelective_sound_and_complete`: exact decision
  and witness recovery for dynamic partitioning.
- `runIPSCDPhases_valid_and_decides`: soundness, completeness, and backtracking for multi-phase
  IPSCD.
- `ipscd_divisor_strict_descent` and `ipscd_geometric_cost_bound_rat` /
  `ipscd_geometric_cost_bound_nat`: strict halving of active divisors and `< T` / `< 2T` total
  strided list-rebuild work.
- `literal_ipscd_reject_all_even_counterexample`: Formalization Note 2 counterexample for
  `main.tex:165`.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-! ### Section 4: Dynamic partitioning (Horowitz–Sahni meet-in-the-middle) -/

/-- Default partition thresholds tested in Section 4 (`main.tex:145`):
`P1 = 0.2`, `P2 = 0.01`, `P3 = 50`. -/
@[expose] def paperP1 : ℚ := 1 / 5

/-- Default recent-average efficiency threshold `P2 = 0.01` (`main.tex:145`). -/
@[expose] def paperP2 : ℚ := 1 / 100

/-- Default trailing window length `P3 = 50` (`main.tex:145`). -/
@[expose] def paperP3 : ℕ := 50

theorem paperP1_eq : paperP1 = 1 / 5 := rfl

theorem paperP2_eq : paperP2 = 1 / 100 := rfl

theorem paperP3_eq : paperP3 = 50 := rfl

/-- Dynamic partitioning trigger (`main.tex:145`): partition when cumulative efficiency `e < P1`
and recent average per-value efficiency `recentAvg < P2`. -/
@[expose] def shouldPartition (e recentAvg P1 P2 : ℚ) : Bool :=
  decide (e < P1 ∧ recentAvg < P2)

theorem shouldPartition_eq_decide (e recentAvg P1 P2 : ℚ) :
    shouldPartition e recentAvg P1 P2 = decide (e < P1 ∧ recentAvg < P2) := rfl

/-- Exact meet-in-the-middle characterization of `HasSubsetSum` on a partitioned multiset
`vA ++ vB` (`main.tex:145`). -/
theorem hasSubsetSum_append_iff {vA vB : List ℕ} {T : ℕ} :
    HasSubsetSum ((vA ++ vB : List ℕ) : Multiset ℕ) T ↔
      HasSubsetSum (vA : Multiset ℕ) T ∨
      HasSubsetSum (vB : Multiset ℕ) T ∨
      ∃ x, 1 ≤ x ∧ x < T ∧
        HasSubsetSum (vB : Multiset ℕ) x ∧
        HasSubsetSum (vA : Multiset ℕ) (T - x) := by
  simp only [hasSubsetSum_coe_iff_sublist]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨sA, sB, rfl, hsA, hsB⟩ := List.sublist_append_iff.1 hs
    rw [List.sum_append] at hsum
    by_cases hB0 : sB.sum = 0
    · left; exact ⟨sA, hsA, by omega⟩
    · by_cases hA0 : sA.sum = 0
      · right; left; exact ⟨sB, hsB, by omega⟩
      · right; right
        exact ⟨sB.sum, by omega, by omega, ⟨sB, hsB, rfl⟩, ⟨sA, hsA, by omega⟩⟩
  · rintro (⟨sA, hsA, hsum⟩ | ⟨sB, hsB, hsum⟩ | ⟨x, _, hxT, ⟨sB, hsB, hsumB⟩, ⟨sA, hsA, hsumA⟩⟩)
    · exact ⟨sA, hsA.trans (List.sublist_append_left vA vB), hsum⟩
    · exact ⟨sB, hsB.trans (List.sublist_append_right vA vB), hsum⟩
    · exact ⟨sA ++ sB, hsA.append hsB, by rw [List.sum_append, hsumA, hsumB]; omega⟩

/-- Meet-in-the-middle success check (`main.tex:145`): succeeds if `T` is achieved in `A`, or `T`
is achieved in `B`, or some `x ∈ 1 .. T - 1` has `sB x > 0` and `sA (T - x) > 0`. -/
@[expose] def checkPartitionedMatch (T : ℕ) (sA sB : ℕ → ℕ) : Bool :=
  decide (0 < sA T) || decide (0 < sB T) ||
    (List.range T).any (fun x => decide (1 ≤ x ∧ 0 < sB x ∧ 0 < sA (T - x)))

theorem checkPartitionedMatch_eq_true_iff {T : ℕ} {sA sB : ℕ → ℕ} :
    checkPartitionedMatch T sA sB = true ↔
      0 < sA T ∨ 0 < sB T ∨ ∃ x < T, 1 ≤ x ∧ 0 < sB x ∧ 0 < sA (T - x) := by
  unfold checkPartitionedMatch
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  tauto

/-- Run the selective algorithm independently on partition `A` (`vA`) and partition `B` (`vB`),
checking the meet-in-the-middle join condition (`main.tex:145`). -/
@[expose] def runPartitionedSelective (cfg : BinConfig) (vA vB : List ℕ) : Bool :=
  let stA := runSelective cfg vA
  let stB := runSelective cfg vB
  checkPartitionedMatch cfg.target stA.firstIdx stB.firstIdx

/-- Witness-recovering dynamic-partition solver (`main.tex:145`): returns a valid sub-multiset of
`vA ++ vB` summing to `cfg.target` iff one exists. -/
@[expose] def solvePartitionedSelective (cfg : BinConfig) (vA vB : List ℕ) : Option (List ℕ) :=
  let vAS := vA.mergeSort (fun a b => decide (a ≤ b))
  let vBS := vB.mergeSort (fun a b => decide (a ≤ b))
  let stA := runSelectiveSorted (cfg := cfg) vAS
  let stB := runSelectiveSorted (cfg := cfg) vBS
  if 0 < stA.firstIdx cfg.target then
    some (backtrack vAS stA.firstIdx vAS.length cfg.target)
  else if 0 < stB.firstIdx cfg.target then
    some (backtrack vBS stB.firstIdx vBS.length cfg.target)
  else
    match (List.range cfg.target).find?
        (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧ 0 < stA.firstIdx (cfg.target - x))) with
    | some x =>
      some (backtrack vAS stA.firstIdx vAS.length (cfg.target - x) ++
            backtrack vBS stB.firstIdx vBS.length x)
    | none => none

/-- **Headline Theorem 3 (Dynamic partitioning decision correctness)** (`main.tex:145`):
splitting a positive input list into `vA ++ vB`, running selective DP on `vA`, reinitializing, and
running selective DP on `vB` with `sA (T - x) > 0` checks decides `HasSubsetSum (vA ++ vB) T`. -/
theorem runPartitionedSelective_iff {cfg : BinConfig} {vA vB : List ℕ}
    (hvA : ∀ a ∈ vA, 0 < a) (hvB : ∀ a ∈ vB, 0 < a) :
    runPartitionedSelective cfg vA vB = true ↔
      HasSubsetSum ((vA ++ vB : List ℕ) : Multiset ℕ) cfg.target := by
  rw [hasSubsetSum_append_iff]
  unfold runPartitionedSelective checkPartitionedMatch
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  have hA_iff : ∀ y, 1 ≤ y → y ≤ cfg.target →
      (0 < (runSelective cfg vA).firstIdx y ↔ HasSubsetSum (vA : Multiset ℕ) y) :=
    fun y hy1 hyT => runSelective_firstIdx_pos_iff hvA hy1 hyT
  have hB_iff : ∀ y, 1 ≤ y → y ≤ cfg.target →
      (0 < (runSelective cfg vB).firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y) :=
    fun y hy1 hyT => runSelective_firstIdx_pos_iff hvB hy1 hyT
  rw [hA_iff cfg.target cfg.target_pos le_rfl, hB_iff cfg.target cfg.target_pos le_rfl]
  constructor
  · rintro ((hA | hB) | ⟨x, hxT, hx1, hBx, hAx⟩)
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · right; right
      refine ⟨x, hx1, hxT, (hB_iff x hx1 (le_of_lt hxT)).1 hBx,
        (hA_iff (cfg.target - x) (by omega) (by omega)).1 hAx⟩
  · rintro (hA | hB | ⟨x, hx1, hxT, hBx, hAx⟩)
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr hB)
    · right
      exact ⟨x, hxT, hx1, (hB_iff x hx1 (le_of_lt hxT)).2 hBx,
        (hA_iff (cfg.target - x) (by omega) (by omega)).2 hAx⟩

/-- **Headline Theorem 4 (Dynamic partitioning witness-recovery correctness)** (`main.tex:145`):
`solvePartitionedSelective` returns `some sol` iff `HasSubsetSum (vA ++ vB) T`, and every returned
`sol` is a genuine sub-multiset of `vA ++ vB` summing to `T`. -/
theorem solvePartitionedSelective_sound_and_complete {cfg : BinConfig} {vA vB : List ℕ}
    (hvA : ∀ a ∈ vA, 0 < a) (hvB : ∀ a ∈ vB, 0 < a) :
    ((solvePartitionedSelective cfg vA vB).isSome ↔
      HasSubsetSum ((vA ++ vB : List ℕ) : Multiset ℕ) cfg.target) ∧
      ∀ sol, solvePartitionedSelective cfg vA vB = some sol →
        (sol : Multiset ℕ) ≤ ((vA ++ vB : List ℕ) : Multiset ℕ) ∧ sol.sum = cfg.target := by
  let vAS := vA.mergeSort (fun a b => decide (a ≤ b))
  let vBS := vB.mergeSort (fun a b => decide (a ≤ b))
  have hpermA : vAS.Perm vA := List.mergeSort_perm vA _
  have hpermB : vBS.Perm vB := List.mergeSort_perm vB _
  have hvAS : ∀ a ∈ vAS, 0 < a := fun a ha => hvA a (hpermA.subset ha)
  have hvBS : ∀ a ∈ vBS, 0 < a := fun a ha => hvB a (hpermB.subset ha)
  have hvalA := (runSelectiveSorted_valid (cfg := cfg) hvAS).1
  have hvalB := (runSelectiveSorted_valid (cfg := cfg) hvBS).1
  set stA := runSelectiveSorted (cfg := cfg) vAS
  set stB := runSelectiveSorted (cfg := cfg) vBS
  have hA_iff : ∀ y, 1 ≤ y → y ≤ cfg.target →
      (0 < stA.firstIdx y ↔ HasSubsetSum (vA : Multiset ℕ) y) := by
    intro y hy1 hyT
    rw [hvalA.firstIdx_pos_iff, List.take_length, mem_achievableSums_iff]
    constructor
    · intro h; exact (hasSubsetSum_perm_iff hpermA y).1 h.2.2
    · intro h; exact ⟨hy1, hyT, (hasSubsetSum_perm_iff hpermA y).2 h⟩
  have hB_iff : ∀ y, 1 ≤ y → y ≤ cfg.target →
      (0 < stB.firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y) := by
    intro y hy1 hyT
    rw [hvalB.firstIdx_pos_iff, List.take_length, mem_achievableSums_iff]
    constructor
    · intro h; exact (hasSubsetSum_perm_iff hpermB y).1 h.2.2
    · intro h; exact ⟨hy1, hyT, (hasSubsetSum_perm_iff hpermB y).2 h⟩
  constructor
  · rw [hasSubsetSum_append_iff, ← hA_iff cfg.target cfg.target_pos le_rfl,
      ← hB_iff cfg.target cfg.target_pos le_rfl]
    unfold solvePartitionedSelective
    dsimp only
    split_ifs with hA hB
    · simp only [Option.isSome_some, true_iff]
      exact Or.inl hA
    · simp only [Option.isSome_some, true_iff]
      exact Or.inr (Or.inl hB)
    · cases hfind : (List.range cfg.target).find?
        (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧ 0 < stA.firstIdx (cfg.target - x))) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
        refine ⟨hA, hB, fun x hx1 hxT hBx hAx => ?_⟩
        have hfalse := List.find?_eq_none.1 hfind x (List.mem_range.2 hxT)
        exact hfalse (decide_eq_true ⟨hx1, (hB_iff x hx1 (le_of_lt hxT)).2 hBx,
          (hA_iff (cfg.target - x) (by omega) (by omega)).2 hAx⟩)
      | some x =>
        have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨hx1, hBx, hAx⟩ := hpred
        simp only [Option.isSome_some, true_iff]
        right; right
        exact ⟨x, hx1, hxT, (hB_iff x hx1 (le_of_lt hxT)).1 hBx,
          (hA_iff (cfg.target - x) (by omega) (by omega)).1 hAx⟩
  · intro sol hsol
    unfold solvePartitionedSelective at hsol
    dsimp only at hsol
    split_ifs at hsol with hA hB
    · injection hsol with hEq; subst hEq
      obtain ⟨hsub, hsum⟩ := backtrack_sound hvalA.backtrack hA
      rw [List.take_length] at hsub
      have hsubAll : backtrack vAS stA.firstIdx vAS.length cfg.target <+~ vA ++ vB :=
        (hsub.subperm.trans hpermA.subperm).trans (List.sublist_append_left vA vB).subperm
      exact ⟨Multiset.coe_le.2 hsubAll, hsum⟩
    · injection hsol with hEq; subst hEq
      obtain ⟨hsub, hsum⟩ := backtrack_sound hvalB.backtrack hB
      rw [List.take_length] at hsub
      have hsubAll : backtrack vBS stB.firstIdx vBS.length cfg.target <+~ vA ++ vB :=
        (hsub.subperm.trans hpermB.subperm).trans (List.sublist_append_right vA vB).subperm
      exact ⟨Multiset.coe_le.2 hsubAll, hsum⟩
    · cases hfind : (List.range cfg.target).find?
        (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧ 0 < stA.firstIdx (cfg.target - x))) with
      | none => rw [hfind] at hsol; simp at hsol
      | some x =>
        rw [hfind] at hsol
        injection hsol with hEq; subst hEq
        have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨hx1, hBx, hAx⟩ := hpred
        obtain ⟨hsubA, hsumA⟩ := backtrack_sound hvalA.backtrack hAx
        obtain ⟨hsubB, hsumB⟩ := backtrack_sound hvalB.backtrack hBx
        rw [List.take_length] at hsubA hsubB
        have hleA : (backtrack vAS stA.firstIdx vAS.length (cfg.target - x) : Multiset ℕ) ≤
            (vA : Multiset ℕ) := Multiset.coe_le.2 (hsubA.subperm.trans hpermA.subperm)
        have hleB : (backtrack vBS stB.firstIdx vBS.length x : Multiset ℕ) ≤
            (vB : Multiset ℕ) := Multiset.coe_le.2 (hsubB.subperm.trans hpermB.subperm)
        refine ⟨?_, ?_⟩
        · have hcoe : ((backtrack vAS stA.firstIdx vAS.length (cfg.target - x) ++
              backtrack vBS stB.firstIdx vBS.length x : List ℕ) : Multiset ℕ) =
              (backtrack vAS stA.firstIdx vAS.length (cfg.target - x) : Multiset ℕ) +
              (backtrack vBS stB.firstIdx vBS.length x : Multiset ℕ) := rfl
          have hcoeAB : ((vA ++ vB : List ℕ) : Multiset ℕ) =
              (vA : Multiset ℕ) + (vB : Multiset ℕ) := rfl
          rw [hcoe, hcoeAB]
          exact add_le_add hleA hleB
        · rw [List.sum_append, hsumA, hsumB]
          omega

/-- **Partitioning reinitialization cost bound** (`main.tex:145`): copying `s` to `sA` (`T`),
clearing `s` (`T`), rebuilding the `1..T` uncomputed linked list (`T`), and reinitializing `g`
bins (`g`) takes `3 * T + g ≤ 4 * max T g` operations (`O(max(T, kn))`). -/
theorem partition_reinit_cost_le (T g : ℕ) :
    3 * T + g ≤ 4 * max T g := by
  have h1 : T ≤ max T g := le_max_left T g
  have h2 : g ≤ max T g := le_max_right T g
  omega

/-! ### Section 4.1: Divisibility invariance & IPSCD phase processing -/

/-- **Divisibility invariance** (`main.tex:150`): if every input value in `v` is divisible by `d`,
then every achievable subset sum of `v` is divisible by `d`. -/
theorem dvd_of_mem_achievableSums {v : List ℕ} {T d x : ℕ}
    (hdvd : ∀ a ∈ v, d ∣ a) (hx : x ∈ achievableSums v T) : d ∣ x := by
  rw [mem_achievableSums_iff, hasSubsetSum_coe_iff_sublist] at hx
  obtain ⟨_, _, s, hs, rfl⟩ := hx
  exact List.dvd_sum (fun a ha => hdvd a (hs.subset ha))

/-- Achievable sums of a `d`-divisible list lie strictly within the `d`-strided universe
`(Finset.Icc 1 T).filter (d ∣ ·)`. -/
theorem achievableSums_subset_filter_dvd {v : List ℕ} {T d : ℕ} (hdvd : ∀ a ∈ v, d ∣ a) :
    achievableSums v T ⊆ (Finset.Icc 1 T).filter (d ∣ ·) := by
  intro x hx
  exact Finset.mem_filter.2 ⟨achievableSums_subset_Icc v T hx, dvd_of_mem_achievableSums hdvd hx⟩

/-- **Merged-phase divisibility invariance** (`main.tex:152,161`): if batch `v₁` shares divisor
`d₁` and batch `v₂` shares divisor `d₂`, then every achievable subset sum of `v₁ ++ v₂` is
divisible by `gcd d₂ d₁`. -/
theorem achievableSums_merged_subset_filter_gcd {v₁ v₂ : List ℕ} {T d₁ d₂ : ℕ}
    (h₁ : ∀ a ∈ v₁, d₁ ∣ a) (h₂ : ∀ a ∈ v₂, d₂ ∣ a) :
    achievableSums (v₁ ++ v₂) T ⊆ (Finset.Icc 1 T).filter (Nat.gcd d₂ d₁ ∣ ·) := by
  refine achievableSums_subset_filter_dvd ?_
  intro a ha
  rcases List.mem_append.1 ha with ha1 | ha2
  · exact dvd_trans (Nat.gcd_dvd_right d₂ d₁) (h₁ a ha1)
  · exact dvd_trans (Nat.gcd_dvd_left d₂ d₁) (h₂ a ha2)

/-- List of uncomputed multiples of `d` within bin `j`'s range `[lo j, hi j]` with `firstIdx x = 0`,
in strictly increasing order (`main.tex:150-154`). -/
@[expose] def uncomputedMultiplesInBin (cfg : BinConfig) (d : ℕ) (firstIdx : ℕ → ℕ)
    (j : Fin cfg.numBins) : List ℕ :=
  let lo := cfg.lo j
  let hi := cfg.hi j
  ((List.range (hi + 1 - lo)).map (· + lo)).filter
    (fun x => decide (d ∣ x ∧ firstIdx x = 0))

/-- Rebuild the doubly linked list and bin uncomputed bounds for an IPSCD phase with active
divisor `d > 0`, preserving `firstIdx` and all computed sums already recorded (`main.tex:152`). -/
@[expose] def rebuildForDivisor (cfg : BinConfig) (d : ℕ) (st : SelectiveState cfg) :
    SelectiveState cfg :=
  let allComputed : List ℕ := (List.finRange cfg.numBins).flatMap (fun j => (st.bins j).computed)
  let uncomp' := allComputed.foldl UncomputedList.remove (UncomputedList.initStride cfg.target d)
  let bins' : Fin cfg.numBins → BinSummary := fun j =>
    let us := uncomputedMultiplesInBin cfg d st.firstIdx j
    { st.bins j with
      minUncomputed := us.head?
      maxUncomputed := us.getLast? }
  { st with
    bins := bins'
    uncomp := uncomp'
    recent := [] }

private theorem uncomputedMultiplesInBin_mem {cfg : BinConfig} {d : ℕ} {firstIdx : ℕ → ℕ}
    {j : Fin cfg.numBins} {x : ℕ} :
    x ∈ uncomputedMultiplesInBin cfg d firstIdx j ↔
      x ∈ cfg.binRange j ∧ d ∣ x ∧ firstIdx x = 0 := by
  unfold uncomputedMultiplesInBin
  rw [BinConfig.mem_binRange_iff]
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  have hlo := cfg.lo_le_hi j
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hd, h0⟩
    exact ⟨⟨by omega, by omega⟩, hd, h0⟩
  · rintro ⟨⟨h1, h2⟩, hd, h0⟩
    exact ⟨⟨x - cfg.lo j, by omega, by omega⟩, hd, h0⟩

private theorem uncomputedMultiplesInBin_sorted (cfg : BinConfig) (d : ℕ) (firstIdx : ℕ → ℕ)
    (j : Fin cfg.numBins) :
    (uncomputedMultiplesInBin cfg d firstIdx j).Pairwise (· < ·) := by
  unfold uncomputedMultiplesInBin
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {a b} hab => by omega)

private theorem foldl_remove_consistent {T : ℕ} (xs : List ℕ) :
    ∀ (U : Finset ℕ) (L : UncomputedList T),
      UncomputedList.Consistent U L →
      UncomputedList.Consistent (U \ xs.toFinset) (xs.foldl UncomputedList.remove L) := by
  induction xs with
  | nil =>
    intro U L hL
    simpa using hL
  | cons x rest ih =>
    intro U L hL
    simp only [List.foldl_cons, List.toFinset_cons]
    have h1 := UncomputedList.consistent_remove hL x
    have h2 := ih (U.erase x) (L.remove x) h1
    have hset : U.erase x \ rest.toFinset = U \ insert x rest.toFinset := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    rwa [hset] at h2

theorem rebuildForDivisor_valid_general {cfg : BinConfig} {v : List ℕ} {k d : ℕ}
    {activeOld : Finset ℕ} {st : SelectiveState cfg}
    (hst : st.Valid v k activeOld) (hd : 0 < d) :
    (rebuildForDivisor cfg d st).stepsProcessed = k ∧
    (∀ x, 0 < (rebuildForDivisor cfg d st).firstIdx x ↔
      x ∈ achievableSums (v.take k) cfg.target) ∧
    SelectiveState.BacktrackValid v cfg.target k (rebuildForDivisor cfg d st).firstIdx ∧
    (∀ j, BinSummary.Consistent cfg j (achievableSums (v.take k) cfg.target)
      ((Finset.Icc 1 cfg.target).filter (d ∣ ·) \ achievableSums (v.take k) cfg.target)
      ((rebuildForDivisor cfg d st).bins j)) ∧
    UncomputedList.Consistent
      ((Finset.Icc 1 cfg.target).filter (d ∣ ·) \ achievableSums (v.take k) cfg.target)
      (rebuildForDivisor cfg d st).uncomp := by
  have hallComp_eq : ((List.finRange cfg.numBins).flatMap
      (fun j => (st.bins j).computed)).toFinset = achievableSums (v.take k) cfg.target := by
    ext x
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (Finset.mem_inter.1 (((hst.bins_consistent j).computed_mem x).1 hj)).1
    · intro hxS
      have hxIcc := Finset.mem_Icc.1 (achievableSums_subset_Icc _ _ hxS)
      exact ⟨cfg.binOf x, ((hst.bins_consistent (cfg.binOf x)).computed_mem x).2
        (Finset.mem_inter.2 ⟨hxS, cfg.mem_binRange_binOf hxIcc.1 hxIcc.2⟩)⟩
  refine ⟨hst.steps_eq, hst.firstIdx_pos_iff, hst.backtrack, fun j => ?_, ?_⟩
  · have hbOld := hst.bins_consistent j
    set us := uncomputedMultiplesInBin cfg d st.firstIdx j
    have hus_mem : ∀ y, y ∈ us ↔
        y ∈ ((Finset.Icc 1 cfg.target).filter (d ∣ ·) \
          achievableSums (v.take k) cfg.target) ∩ cfg.binRange j := by
      intro y
      rw [uncomputedMultiplesInBin_mem, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hyB, hdvd, h0⟩
        refine ⟨⟨⟨cfg.binRange_subset_Icc j hyB, hdvd⟩, ?_⟩, hyB⟩
        intro hyS
        have := (hst.firstIdx_pos_iff y).2 hyS
        omega
      · rintro ⟨⟨⟨_, hdvd⟩, hyNotS⟩, hyB⟩
        refine ⟨hyB, hdvd, ?_⟩
        by_contra hne
        exact hyNotS ((hst.firstIdx_pos_iff y).1 (Nat.pos_of_ne_zero hne))
    have hsort : us.Pairwise (· < ·) := uncomputedMultiplesInBin_sorted cfg d st.firstIdx j
    refine
      { computed_nodup := hbOld.computed_nodup
        computed_mem := hbOld.computed_mem
        count_eq := hbOld.count_eq
        minComputed_spec := hbOld.minComputed_spec
        maxComputed_spec := hbOld.maxComputed_spec
        minUncomputed_spec := ?_
        maxUncomputed_spec := ?_ }
    · change IsOptionMin _ us.head?
      cases hus : us with
      | nil =>
        rw [List.head?_nil]
        apply isOptionMin_none_of_empty
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have := (hus_mem y).2 hy
        rw [hus] at this
        simp at this
      | cons a rest =>
        rw [List.head?_cons]
        refine isOptionMin_some ((hus_mem a).1 (by rw [hus]; simp)) ?_
        intro y hy
        have hym : y ∈ a :: rest := by rw [← hus]; exact (hus_mem y).2 hy
        rcases List.mem_cons.1 hym with rfl | hyr
        · exact le_rfl
        · rw [hus] at hsort
          exact le_of_lt ((List.pairwise_cons.1 hsort).1 y hyr)
    · change IsOptionMax _ us.getLast?
      cases hus : us using List.reverseRecOn with
      | nil =>
        rw [List.getLast?_nil]
        apply isOptionMax_none_of_empty
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have := (hus_mem y).2 hy
        rw [hus] at this
        simp at this
      | append_singleton init a =>
        rw [List.getLast?_concat]
        refine isOptionMax_some ((hus_mem a).1 (by rw [hus]; simp)) ?_
        intro y hy
        have hym : y ∈ init ++ [a] := by rw [← hus]; exact (hus_mem y).2 hy
        rcases List.mem_append.1 hym with hyi | hya
        · rw [hus, List.pairwise_append] at hsort
          exact le_of_lt (hsort.2.2 y hyi a (List.mem_singleton_self a))
        · simp only [List.mem_singleton] at hya
          exact le_of_eq hya
  · have hinit := UncomputedList.consistent_initStride cfg.target d hd
    have hfold := foldl_remove_consistent
      ((List.finRange cfg.numBins).flatMap (fun j => (st.bins j).computed)) _ _ hinit
    rwa [hallComp_eq] at hfold

/-- Rebuilding the uncomputed doubly linked list and bin bounds for divisor `d > 0` transitions
`SelectiveState.Valid` cleanly to the `d`-strided active universe (`main.tex:152`). -/
theorem rebuildForDivisor_valid {cfg : BinConfig} {v : List ℕ} {k d : ℕ}
    {activeOld : Finset ℕ} {st : SelectiveState cfg}
    (hst : st.Valid v k activeOld) (hd : 0 < d)
    (hsub : achievableSums (v.take k) cfg.target ⊆ (Finset.Icc 1 cfg.target).filter (d ∣ ·))
    (hrec : k = 0 ∨ (k ≠ 0 ∧ ∀ x, x ∉ achievableSums (v.take k) cfg.target \
      achievableSums (v.take (k - 1)) cfg.target)) :
    (rebuildForDivisor cfg d st).Valid v k ((Finset.Icc 1 cfg.target).filter (d ∣ ·)) := by
  have hgen := rebuildForDivisor_valid_general hst hd
  refine
    { univ_subset := Finset.filter_subset _ _
      achieved_subset_univ := hsub
      steps_eq := hgen.1
      firstIdx_pos_iff := hgen.2.1
      backtrack := hgen.2.2.1
      bins_consistent := hgen.2.2.2.1
      uncomp_consistent := hgen.2.2.2.2
      recent_nodup := List.nodup_nil
      recent_mem := fun x => ?_ }
  simp only [rebuildForDivisor, List.not_mem_nil, false_iff, not_and]
  intro hk0 hx
  rcases hrec with rfl | ⟨_, hno⟩
  · exact hk0 rfl
  · exact hno x hx

/-- A single IPSCD phase: a divisor `d > 0` and a batch of input values all divisible by `d`
(`main.tex:150-154`). -/
@[ext]
structure IPSCDPhase where
  /-- Common divisor `d > 0` for this phase (and dividing all prior phases' divisors). -/
  divisor : ℕ
  /-- Input values processed during this phase. -/
  batch : List ℕ

/-- Auxiliary loop for `runIPSCDPhases`, threading `SelectiveState` across remaining phases. -/
@[expose] def runIPSCDPhasesAux (cfg : BinConfig) (st : SelectiveState cfg) :
    List IPSCDPhase → SelectiveState cfg
  | [] => st
  | p :: rest =>
    let stRebuilt := rebuildForDivisor cfg p.divisor st
    let stNext := runSelectiveFrom none stRebuilt.stepsProcessed stRebuilt p.batch
    runIPSCDPhasesAux cfg stNext rest

/-- Run a sequence of IPSCD phases in order (`main.tex:152`): before each phase `p`, rebuilds the
uncomputed doubly linked list stepping by `p.divisor` and runs selective DP over `p.batch`
(starting each phase with `prevVal = none` so RVDP never reads stale cross-phase `recent`). -/
@[expose] def runIPSCDPhases (cfg : BinConfig) (phases : List IPSCDPhase) : SelectiveState cfg :=
  runIPSCDPhasesAux cfg (SelectiveState.init cfg) phases

/-- Flattened input list processed across a sequence of IPSCD phases. -/
@[expose] def phasesFlatten (phases : List IPSCDPhase) : List ℕ :=
  phases.flatMap IPSCDPhase.batch

/-- Well-formedness of an IPSCD phase schedule (`main.tex:152,161`): each phase has positive
divisor dividing all items in its batch, and each subsequent phase's divisor divides every
preceding phase's divisor (as enforced by `d ← gcd(d, x)`). -/
@[expose] def ValidIPSCDPlan (phases : List IPSCDPhase) : Prop :=
  (∀ p ∈ phases, 0 < p.divisor ∧ ∀ a ∈ p.batch, 0 < a ∧ p.divisor ∣ a) ∧
  (∀ i j (hi : i < phases.length) (hj : j < phases.length), i ≤ j →
    phases[j].divisor ∣ phases[i].divisor)

@[simp] theorem phasesFlatten_nil : phasesFlatten [] = [] := rfl

@[simp] theorem phasesFlatten_cons (p : IPSCDPhase) (rest : List IPSCDPhase) :
    phasesFlatten (p :: rest) = p.batch ++ phasesFlatten rest := rfl

theorem phasesFlatten_singleton (p : IPSCDPhase) :
    phasesFlatten [p] = p.batch :=
  List.append_nil p.batch

@[simp] theorem phasesFlatten_append (ps₁ ps₂ : List IPSCDPhase) :
    phasesFlatten (ps₁ ++ ps₂) = phasesFlatten ps₁ ++ phasesFlatten ps₂ := by
  simp [phasesFlatten, List.flatMap_append]

theorem mem_phasesFlatten_iff {phases : List IPSCDPhase} {a : ℕ} :
    a ∈ phasesFlatten phases ↔ ∃ p ∈ phases, a ∈ p.batch := by
  simp [phasesFlatten, List.mem_flatMap]

theorem validIPSCDPlan_nil : ValidIPSCDPlan [] := by simp [ValidIPSCDPlan]

theorem validIPSCDPlan_singleton_one {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    ValidIPSCDPlan [⟨1, l⟩] := by
  refine ⟨?_, ?_⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Nat.one_pos, fun a ha => ⟨hpos a ha, Nat.one_dvd a⟩⟩
  · intro i j hi hj _; simp only [List.length_singleton] at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0; exact dvd_refl _

theorem validIPSCDPlan_cons {p : IPSCDPhase} {rest : List IPSCDPhase}
    (hp : 0 < p.divisor ∧ ∀ a ∈ p.batch, 0 < a ∧ p.divisor ∣ a)
    (hdvd : ∀ q ∈ rest, q.divisor ∣ p.divisor)
    (hrest : ValidIPSCDPlan rest) :
    ValidIPSCDPlan (p :: rest) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hqTail
    · exact hp
    · exact hrest.1 q hqTail
  · intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact dvd_refl _
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hdvd _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact hrest.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Note: running a batch with `prevVal = none` never reads `st.recent` on the first element, and
repopulates `recent` accurately on every subsequent element! We capture this via a slight variant
of `Valid` without requiring `recent` before step 1 of a new phase, then restore full `Valid`
after step 1. -/
structure PhaseBoundaryValid {cfg : BinConfig} (v : List ℕ) (k : ℕ)
    (activeUniv : Finset ℕ) (st : SelectiveState cfg) : Prop where
  univ_subset : activeUniv ⊆ Finset.Icc 1 cfg.target
  achieved_subset_univ : achievableSums (v.take k) cfg.target ⊆ activeUniv
  steps_eq : st.stepsProcessed = k
  firstIdx_pos_iff : ∀ x, 0 < st.firstIdx x ↔ x ∈ achievableSums (v.take k) cfg.target
  backtrack : SelectiveState.BacktrackValid v cfg.target k st.firstIdx
  bins_consistent : ∀ j,
    BinSummary.Consistent cfg j (achievableSums (v.take k) cfg.target)
      (activeUniv \ achievableSums (v.take k) cfg.target) (st.bins j)
  uncomp_consistent :
    UncomputedList.Consistent (activeUniv \ achievableSums (v.take k) cfg.target) st.uncomp

theorem stepValue_none_of_phaseBoundary {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv : Finset ℕ} {st₀ : SelectiveState cfg}
    (hb : PhaseBoundaryValid v k activeUniv st₀)
    (hk : k < v.length) (hv_pos : 0 < v[k])
    (hpost : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv) :
    (stepValue none (k + 1) v[k] st₀).Valid v (k + 1) activeUniv := by
  -- Notice `stepValue none` takes the `else` (bin-wise DP/SDP) branch, which only depends on
  -- `st₀.firstIdx`, `st₀.bins`, `st₀.uncomp`, `st₀.stepsProcessed` — never `st₀.recent`!
  -- Construct a dummy valid state identical to `st₀` except on `recent`, and observe `stepValue`
  -- ignores `st₀.recent` when `prevVal = none`.
  classical
  let fakeRecent := (achievableSums (v.take k) cfg.target \
    achievableSums (v.take (k - 1)) cfg.target).toList
  let stFake : SelectiveState cfg :=
    { st₀ with recent := if k = 0 then [] else fakeRecent }
  have hFakeValid : stFake.Valid v k activeUniv :=
    { univ_subset := hb.univ_subset
      achieved_subset_univ := hb.achieved_subset_univ
      steps_eq := hb.steps_eq
      firstIdx_pos_iff := hb.firstIdx_pos_iff
      backtrack := hb.backtrack
      bins_consistent := hb.bins_consistent
      uncomp_consistent := hb.uncomp_consistent
      recent_nodup := by
        dsimp only [stFake]
        split_ifs
        · exact List.nodup_nil
        · exact Finset.nodup_toList _
      recent_mem := fun x => by
        dsimp only [stFake]
        split_ifs with hk0
        · simp [hk0]
        · simp [fakeRecent, hk0] }
  have hstepFake :=
    stepValue_valid (prevVal := none) hFakeValid hk hv_pos hpost (fun _ hp => nomatch hp)
  have hEq : stepValue none (k + 1) v[k] st₀ = stepValue none (k + 1) v[k] stFake := rfl
  rw [hEq]
  exact hstepFake

theorem runSelectiveFrom_none_phaseBoundary {cfg : BinConfig} {v : List ℕ}
    {activeUniv : Finset ℕ} {k : ℕ} {st : SelectiveState cfg}
    (hv_pos : ∀ a ∈ v, 0 < a) (hk : k ≤ v.length)
    (hAll : achievableSums v cfg.target ⊆ activeUniv)
    (hb : PhaseBoundaryValid v k activeUniv st) :
    PhaseBoundaryValid v v.length activeUniv (runSelectiveFrom none k st (v.drop k)) := by
  by_cases hlt : k < v.length
  · have hdrop : v.drop k = v[k] :: v.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, runSelectiveFrom_cons]
    have hpost : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv :=
      (achievableSums_take_mono (by omega : k + 1 ≤ v.length)).trans (by simpa using hAll)
    have hstep := stepValue_none_of_phaseBoundary hb hlt (hv_pos v[k] (List.getElem_mem hlt)) hpost
    have hprevNext : ∀ p, some v[k] = some p → 0 < k + 1 ∧ v[k + 1 - 1]! = p := by
      intro p hp
      injection hp with hEq
      refine ⟨Nat.succ_pos k, ?_⟩
      simp [getElem!_pos v k hlt, hEq]
    have hfin := (runSelectiveFrom_valid_and_binOps hv_pos hAll (k + 1) (some v[k])
      (stepValue none (k + 1) v[k] st) (by omega) hstep hprevNext).1
    exact
      { univ_subset := hfin.univ_subset
        achieved_subset_univ := hfin.achieved_subset_univ
        steps_eq := hfin.steps_eq
        firstIdx_pos_iff := hfin.firstIdx_pos_iff
        backtrack := hfin.backtrack
        bins_consistent := hfin.bins_consistent
        uncomp_consistent := hfin.uncomp_consistent }
  · have hkEq : k = v.length := by omega
    subst hkEq
    simpa using hb

/-- Helper: extending `BacktrackValid` to a longer list `v ++ w` preserves validity at horizon
`k ≤ v.length`. -/
theorem backtrackValid_append_right {v w : List ℕ} {T k : ℕ} {firstIdx : ℕ → ℕ}
    (hbt : SelectiveState.BacktrackValid v T k firstIdx) :
    SelectiveState.BacktrackValid (v ++ w) T k firstIdx := by
  intro x i hEq hpos
  have hb := hbt x i hEq hpos
  have hiLt : i - 1 < v.length := by omega
  have hget : (v ++ w).getD (i - 1) 0 = v.getD (i - 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hiLt]
  refine ⟨hb.1, by simp; omega, hb.2.2.1, hb.2.2.2.1, ?_⟩
  rw [hget]
  exact hb.2.2.2.2

/-- **Headline Theorem 5 (IPSCD multi-phase soundness, completeness, and backtracking)**
(`main.tex:148-154`): for any valid IPSCD phase schedule whose flattened batches permute the input
`v`, `runIPSCDPhases` computes the exact achievable subset-sum array `firstIdx` with a valid
backtracking invariant, deciding `HasSubsetSum (v : Multiset ℕ) cfg.target`. -/
theorem runIPSCDPhases_decides_and_backtracks {cfg : BinConfig} {phases : List IPSCDPhase}
    (hplan : ValidIPSCDPlan phases) :
    let vAll := phasesFlatten phases
    let st := runIPSCDPhases cfg phases
    (0 < st.firstIdx cfg.target ↔ HasSubsetSum (vAll : Multiset ℕ) cfg.target) ∧
      SelectiveState.BacktrackValid vAll cfg.target vAll.length st.firstIdx := by
  -- Prove by induction on the prefix of phases via `runIPSCDPhasesAux`
  suffices hgo : ∀ (done todo : List IPSCDPhase) (activeUniv : Finset ℕ) (st : SelectiveState cfg),
      ValidIPSCDPlan (done ++ todo) →
      PhaseBoundaryValid (phasesFlatten done) (phasesFlatten done).length activeUniv st →
      ∃ activeFinal,
        PhaseBoundaryValid (phasesFlatten (done ++ todo)) (phasesFlatten (done ++ todo)).length
          activeFinal (runIPSCDPhasesAux cfg st todo) by
    have hinitValid := SelectiveState.valid_init cfg ([] : List ℕ)
    have hinitPB : PhaseBoundaryValid (phasesFlatten []) (phasesFlatten []).length
        (Finset.Icc 1 cfg.target) (SelectiveState.init cfg) :=
      { univ_subset := hinitValid.univ_subset
        achieved_subset_univ := hinitValid.achieved_subset_univ
        steps_eq := hinitValid.steps_eq
        firstIdx_pos_iff := hinitValid.firstIdx_pos_iff
        backtrack := hinitValid.backtrack
        bins_consistent := hinitValid.bins_consistent
        uncomp_consistent := hinitValid.uncomp_consistent }
    obtain ⟨_, hfin⟩ := hgo [] phases (Finset.Icc 1 cfg.target) (SelectiveState.init cfg)
      (by simpa using hplan) hinitPB
    simp only [List.nil_append] at hfin
    refine ⟨?_, hfin.backtrack⟩
    rw [runIPSCDPhases, hfin.firstIdx_pos_iff, List.take_length,
      target_mem_achievableSums_iff cfg.target_pos]
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro activeUniv st _ hpb
    exact ⟨activeUniv, by simpa [runIPSCDPhasesAux] using hpb⟩
  | cons p rest ih =>
    intro activeUniv st hplanAll hpb
    simp only [runIPSCDPhasesAux]
    have hpMem : p ∈ done ++ (p :: rest) := by simp
    have hpSpec := hplanAll.1 p hpMem
    have hpPos : 0 < p.divisor := hpSpec.1
    have hdoneDvd : ∀ a ∈ phasesFlatten done, p.divisor ∣ a := by
      intro a ha
      rw [phasesFlatten, List.mem_flatMap] at ha
      obtain ⟨q, hqDone, haq⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqDone
      have hiAll : i < (done ++ p :: rest).length := by simp; omega
      have hjAll : done.length < (done ++ p :: rest).length := by simp
      have hdvd_pq : (done ++ p :: rest)[done.length].divisor ∣
          (done ++ p :: rest)[i].divisor := hplanAll.2 i done.length hiAll hjAll (by omega)
      simp only [List.getElem_append_right (le_rfl : done.length ≤ done.length),
        Nat.sub_self, List.getElem_cons_zero, List.getElem_append_left hi] at hdvd_pq
      exact dvd_trans hdvd_pq (hplanAll.1 done[i] (by simp [hqDone]) |>.2 a haq).2
    have hdonePos : ∀ a ∈ phasesFlatten done, 0 < a := by
      intro a ha
      rw [phasesFlatten, List.mem_flatMap] at ha
      obtain ⟨q, hqDone, haq⟩ := ha
      exact (hplanAll.1 q (by simp [hqDone]) |>.2 a haq).1
    let vCur := phasesFlatten done ++ p.batch
    have hvCur_pos : ∀ a ∈ vCur, 0 < a := by
      intro a ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hdonePos a h1
      · exact (hpSpec.2 a h2).1
    have hvCur_dvd : ∀ a ∈ vCur, p.divisor ∣ a := by
      intro a ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hdoneDvd a h1
      · exact (hpSpec.2 a h2).2
    have hdoneSub : achievableSums (phasesFlatten done) cfg.target ⊆
        (Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·) :=
      achievableSums_subset_filter_dvd hdoneDvd
    have hvCurSub : achievableSums vCur cfg.target ⊆
        (Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·) :=
      achievableSums_subset_filter_dvd hvCur_dvd
    -- Promote `st` to `PhaseBoundaryValid` on `vCur` at `k = (phasesFlatten done).length`
    let k := (phasesFlatten done).length
    have htake : vCur.take k = phasesFlatten done := by simp [vCur, k]
    have hdrop : vCur.drop k = p.batch := by simp [vCur, k]
    -- Build temporary `Valid`-like wrapper on `st` to invoke `rebuildForDivisor_valid_general`
    classical
    let stAsValid : SelectiveState cfg :=
      { st with recent := if k = 0 then [] else
          (achievableSums (vCur.take k) cfg.target \
            achievableSums (vCur.take (k - 1)) cfg.target).toList }
    have hstV : stAsValid.Valid vCur k activeUniv :=
      { univ_subset := hpb.univ_subset
        achieved_subset_univ := by
          rw [htake]; simpa only [List.take_length] using hpb.achieved_subset_univ
        steps_eq := hpb.steps_eq
        firstIdx_pos_iff := fun x => by
          rw [htake]; simpa only [List.take_length] using hpb.firstIdx_pos_iff x
        backtrack := backtrackValid_append_right hpb.backtrack
        bins_consistent := fun j => by
          rw [htake]; simpa only [List.take_length] using hpb.bins_consistent j
        uncomp_consistent := by
          rw [htake]; simpa only [List.take_length] using hpb.uncomp_consistent
        recent_nodup := by
          dsimp only [stAsValid]
          split_ifs
          · exact List.nodup_nil
          · exact Finset.nodup_toList _
        recent_mem := fun x => by
          dsimp only [stAsValid]
          split_ifs with hk0
          · simp [hk0]
          · simp [hk0] }
    have hrebEq : rebuildForDivisor cfg p.divisor st =
        rebuildForDivisor cfg p.divisor stAsValid := by
      unfold rebuildForDivisor
      rfl
    have hreb := rebuildForDivisor_valid_general hstV hpPos
    rw [← hrebEq] at hreb
    have hpbReb : PhaseBoundaryValid vCur k
        ((Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·))
        (rebuildForDivisor cfg p.divisor st) :=
      { univ_subset := Finset.filter_subset _ _
        achieved_subset_univ := by rw [htake]; exact hdoneSub
        steps_eq := hreb.1
        firstIdx_pos_iff := hreb.2.1
        backtrack := hreb.2.2.1
        bins_consistent := hreb.2.2.2.1
        uncomp_consistent := hreb.2.2.2.2 }
    have hnext := runSelectiveFrom_none_phaseBoundary hvCur_pos (by simp [vCur, k]) hvCurSub hpbReb
    rw [hdrop] at hnext
    rw [← hreb.1] at hnext
    have hflatEq : phasesFlatten (done ++ [p]) = vCur := by
      simp [phasesFlatten, vCur]
    have hplanNext : ValidIPSCDPlan ((done ++ [p]) ++ rest) := by
      simpa [List.append_assoc] using hplanAll
    rw [← hflatEq] at hnext
    have hres := ih (done ++ [p]) ((Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·))
      (runSelectiveFrom none (rebuildForDivisor cfg p.divisor st).stepsProcessed
        (rebuildForDivisor cfg p.divisor st) p.batch)
      hplanNext hnext
    simpa [List.append_assoc] using hres

/-! ### Section 4.1: Strict divisor descent & geometric-series `O(T)` cost bound -/

/-- **Strict divisor descent theorem** (`main.tex:152,161`): if `x_prev > 0` was already extracted
(so no residual value is divisible by `x_prev`), then for any residual value `v` with `¬ x_prev ∣ v`
and any divisor `d ∣ v`, the updated divisor `x_next = gcd d x_prev` strictly divides `x_prev`
and satisfies `2 * x_next ≤ x_prev`. -/
theorem ipscd_divisor_strict_descent {x_prev v d : ℕ} (hx : 0 < x_prev)
    (hndvd : ¬ x_prev ∣ v) (hdv : d ∣ v) :
    let x_next := Nat.gcd d x_prev
    0 < x_next ∧ x_next ∣ x_prev ∧ x_next < x_prev ∧ 2 * x_next ≤ x_prev := by
  intro x_next
  have hpos : 0 < x_next := Nat.gcd_pos_of_pos_right d hx
  have hdvd : x_next ∣ x_prev := Nat.gcd_dvd_right d x_prev
  have hne : x_next ≠ x_prev := by
    intro hEq
    have h1 : x_prev ∣ d := hEq ▸ Nat.gcd_dvd_left d x_prev
    exact hndvd (dvd_trans h1 hdv)
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    cases q with
    | zero => simp at hq; omega
    | succ m =>
      cases m with
      | zero => simp at hq; exact (hne hq.symm).elim
      | succ _ => omega
  refine ⟨hpos, ⟨q, hq⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Strict divisibility chain predicate for IPSCD divisors `d_0 > d_1 > ... > d_{m-1} > 0`. -/
@[expose] def IsStrictDivisorChain (ds : List ℕ) : Prop :=
  (∀ d ∈ ds, 0 < d) ∧
    ∀ i (hi : i + 1 < ds.length), ds[i + 1] ∣ ds[i] ∧ ds[i + 1] < ds[i]

theorem isStrictDivisorChain_nil : IsStrictDivisorChain [] := by simp [IsStrictDivisorChain]

theorem isStrictDivisorChain_cons {d : ℕ} {ds : List ℕ} (hd : 0 < d)
    (hhead : ∀ hi : 0 < ds.length, ds[0] ∣ d ∧ ds[0] < d)
    (hds : IsStrictDivisorChain ds) :
    IsStrictDivisorChain (d :: ds) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hyTail
    · exact hd
    · exact hds.1 y hyTail
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact hhead (by simp only [List.length_cons] at hi; omega)
    | succ i' =>
      simp only [List.getElem_cons_succ]
      exact hds.2 i' (by simpa using hi)

/-- Every element in a strict divisor chain satisfies the exponential lower bound
`2 ^ (ds.length - 1 - i) * ds[ds.length - 1] ≤ ds[i]`. -/
theorem strictDivisorChain_pow_le {ds : List ℕ} (hchain : IsStrictDivisorChain ds)
    (hne : 0 < ds.length) :
    ∀ i (hi : i < ds.length),
      2 ^ (ds.length - 1 - i) * ds[ds.length - 1] ≤ ds[i] := by
  intro i hi
  suffices h : ∀ m i (hi : i < ds.length), ds.length - 1 - i = m →
      2 ^ m * ds[ds.length - 1] ≤ ds[i] by
    exact h (ds.length - 1 - i) i hi rfl
  intro m
  induction m with
  | zero =>
    intro i hi hsub
    have hiEq : i = ds.length - 1 := by omega
    subst hiEq
    simp
  | succ m ih =>
    intro i hi hsub
    have hi1 : i + 1 < ds.length := by omega
    have hstep := hchain.2 i hi1
    have hpos1 : 0 < ds[i + 1] := hchain.1 ds[i + 1] (List.getElem_mem hi1)
    obtain ⟨q, hq⟩ := hstep.1
    have hq2 : 2 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ r =>
        cases r with
        | zero => simp at hq; omega
        | succ _ => omega
    have hdouble : 2 * ds[i + 1] ≤ ds[i] := by nlinarith
    have hih := ih (i + 1) hi1 (by omega)
    calc 2 ^ (m + 1) * ds[ds.length - 1]
        = 2 * (2 ^ m * ds[ds.length - 1]) := by ring
      _ ≤ 2 * ds[i + 1] := Nat.mul_le_mul_left 2 hih
      _ ≤ ds[i] := hdouble

private theorem sum_inv_pow_two_lt_two (m : ℕ) :
    ∑ j : Fin m, (1 : ℚ) / (2 ^ j.val : ℚ) < 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hrec : ∑ i : Fin m, (1 : ℚ) / (2 ^ (i.val + 1) : ℚ) =
        (1 / 2 : ℚ) * ∑ i : Fin m, (1 : ℚ) / (2 ^ i.val : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, div_one, Fin.val_succ]
    rw [hrec]
    linarith

/-- **Headline Theorem 6a (IPSCD geometric-series `O(T)` cost bound over `ℚ`)**
(`main.tex:154`): for any strict divisor chain `ds` of nontrivial divisors (`d ≥ 2`), the sum
`∑ T / d_i` is bounded by `T * (1/2 + 1/4 + 1/8 + ...) < T`! -/
theorem ipscd_geometric_cost_bound_rat {ds : List ℕ} {T : ℕ}
    (hchain : IsStrictDivisorChain ds) (hge2 : ∀ d ∈ ds, 2 ≤ d) (hT : 0 < T) :
    ∑ i : Fin ds.length, (T : ℚ) / (ds[i.val] : ℚ) < (T : ℚ) := by
  cases ds with
  | nil =>
    simp [hT]
  | cons d rest =>
    have hpos : 0 < (d :: rest).length := Nat.succ_pos _
    have hlast : 2 ≤ (d :: rest)[(d :: rest).length - 1] :=
      hge2 _ (List.getElem_mem (by omega))
    have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.2 hT
    have hterm : ∀ i : Fin (d :: rest).length,
        (T : ℚ) / ((d :: rest)[i.val] : ℚ) ≤
          (T : ℚ) / (2 : ℚ) *
            ((1 : ℚ) / (2 ^ ((d :: rest).length - 1 - i.val) : ℚ)) := by
      intro i
      have hpow := strictDivisorChain_pow_le hchain hpos i.val i.isLt
      have hleNat : 2 ^ ((d :: rest).length - 1 - i.val) * 2 ≤ (d :: rest)[i.val] :=
        le_trans (Nat.mul_le_mul_left _ hlast) hpow
      have hleQ : (2 : ℚ) * (2 ^ ((d :: rest).length - 1 - i.val) : ℚ) ≤
          ((d :: rest)[i.val] : ℚ) := by
        exact_mod_cast (by linarith : 2 * 2 ^ ((d :: rest).length - 1 - i.val) ≤ (d :: rest)[i.val])
      have hpowPos : (0 : ℚ) < (2 : ℚ) * (2 ^ ((d :: rest).length - 1 - i.val) : ℚ) := by
        positivity
      have hdiv : (T : ℚ) / ((d :: rest)[i.val] : ℚ) ≤
          (T : ℚ) / ((2 : ℚ) * (2 ^ ((d :: rest).length - 1 - i.val) : ℚ)) :=
        div_le_div_of_nonneg_left (le_of_lt hTpos) hpowPos hleQ
      calc (T : ℚ) / ((d :: rest)[i.val] : ℚ)
          ≤ (T : ℚ) / ((2 : ℚ) * (2 ^ ((d :: rest).length - 1 - i.val) : ℚ)) := hdiv
        _ = (T : ℚ) / (2 : ℚ) *
            ((1 : ℚ) / (2 ^ ((d :: rest).length - 1 - i.val) : ℚ)) := by ring
    have hsumLe : ∑ i : Fin (d :: rest).length, (T : ℚ) / ((d :: rest)[i.val] : ℚ) ≤
        (T : ℚ) / (2 : ℚ) * ∑ i : Fin (d :: rest).length,
          (1 : ℚ) / (2 ^ ((d :: rest).length - 1 - i.val) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    have hrev : ∑ i : Fin (d :: rest).length,
          (1 : ℚ) / (2 ^ ((d :: rest).length - 1 - i.val) : ℚ) =
        ∑ j : Fin (d :: rest).length, (1 : ℚ) / (2 ^ j.val : ℚ) := by
      refine Fintype.sum_equiv (Fin.revPerm) _ _ (fun i => ?_)
      simp [Fin.revPerm, Fin.val_rev]
    rw [hrev] at hsumLe
    have hlt2 := sum_inv_pow_two_lt_two (d :: rest).length
    have hmul : (T : ℚ) / (2 : ℚ) *
          ∑ j : Fin (d :: rest).length, (1 : ℚ) / (2 ^ j.val : ℚ) <
        (T : ℚ) / (2 : ℚ) * 2 := by
      exact mul_lt_mul_of_pos_left hlt2 (by linarith)
    linarith

/-- **Headline Theorem 6b (Exact integer IPSCD strided-rebuild cost bound)** (`main.tex:154`):
for any strict divisor chain `ds` of nontrivial divisors (`d ≥ 2`), the total number of integer
strided entries `∑ ⌊T / d_i⌋` generated across all divisor phases is strictly less than `T`
(for `0 < T`), and including the final unguarded pass of `T` entries is strictly less than `2T`. -/
theorem ipscd_geometric_cost_bound_nat {ds : List ℕ} {T : ℕ}
    (hchain : IsStrictDivisorChain ds) (hge2 : ∀ d ∈ ds, 2 ≤ d) (hT : 0 < T) :
    ∑ i : Fin ds.length, T / ds[i.val] < T := by
  have hrat := ipscd_geometric_cost_bound_rat hchain hge2 hT
  have hcast : ((∑ i : Fin ds.length, T / ds[i.val] : ℕ) : ℚ) ≤
      ∑ i : Fin ds.length, (T : ℚ) / (ds[i.val] : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hdPos : (0 : ℚ) < (ds[i.val] : ℚ) :=
      Nat.cast_pos.2 (hchain.1 _ (List.getElem_mem i.isLt))
    rw [le_div_iff₀ hdPos]
    exact_mod_cast Nat.div_mul_le_self T ds[i.val]
  have hltQ : ((∑ i : Fin ds.length, T / ds[i.val] : ℕ) : ℚ) < (T : ℚ) :=
    lt_of_le_of_lt hcast hrat
  exact_mod_cast hltQ

/-! ### Section 4.1.1: Significant GCD recognition & Formalization Note 2 -/

/-- Step 1 of §4.1.1 (`main.tex:161`): collect all pairwise GCDs of distinct chosen values,
taking `Nat.gcd d x` with a previous active divisor `x` when processing residual values. -/
@[expose] def pairwiseGcds (chosen : List ℕ) (prevDiv : Option ℕ) : List ℕ :=
  let raw := chosen.flatMap (fun a => chosen.filterMap (fun b =>
    if a < b then some (Nat.gcd a b) else none))
  let adjusted := match prevDiv with
    | none => raw
    | some x => raw.map (fun d => Nat.gcd d x)
  adjusted.eraseDups

/-- Step 2 of §4.1.1 (`main.tex:163`): number `c_d` of chosen values divisible by `d`. -/
@[expose] def divisibleCount (chosen : List ℕ) (d : ℕ) : ℕ :=
  (chosen.filter (fun v => decide (v % d = 0))).length

/-- Paper's tested significance thresholds (`main.tex:165`): `32` for `d = 2` and `20` for all
other divisors (out of `40` chosen values). -/
@[expose] def paperDivisorLimit (d : ℕ) : ℕ :=
  if d = 2 then 32 else 20

theorem twenty_le_paperDivisorLimit (d : ℕ) : 20 ≤ paperDivisorLimit d := by
  unfold paperDivisorLimit; split_ifs <;> omega

/-- Literal Step 3 filter from `main.tex:165`: "reject all divisors with `c_d > limit`". -/
@[expose] def literalFilterStep3 (chosen : List ℕ) (limit : ℕ → ℕ) (d : ℕ) : Bool :=
  decide (1 < d ∧ ¬ (divisibleCount chosen d > limit d))

/-- Repaired Step 3 filter (`main.tex:165`): keep significant divisors `d > 1` with
`c_d ≥ limit d` (rejecting those with `c_d < limit d`). -/
@[expose] def repairedFilterStep3 (chosen : List ℕ) (limit : ℕ → ℕ) (d : ℕ) : Bool :=
  decide (1 < d ∧ limit d ≤ divisibleCount chosen d)

/-- Steps 1–4 of §4.1.1 (`main.tex:157-168`) using the repaired threshold filter: returns the
significant divisor `d > 1` maximizing the probabilistically adjusted count `d * c_d`. -/
@[expose] def selectSignificantGcd (chosen : List ℕ) (prevDiv : Option ℕ)
    (limit : ℕ → ℕ := paperDivisorLimit) : Option ℕ :=
  let cands := (pairwiseGcds chosen prevDiv).filter (repairedFilterStep3 chosen limit)
  cands.foldl (fun best d =>
    match best with
    | none => some d
    | some b =>
      if b * divisibleCount chosen b < d * divisibleCount chosen d then some d else some b)
    none

theorem pairwiseGcds_dvd_prev {chosen : List ℕ} {x d : ℕ}
    (hd : d ∈ pairwiseGcds chosen (some x)) : d ∣ x := by
  unfold pairwiseGcds at hd
  rw [List.mem_eraseDups, List.mem_map] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Nat.gcd_dvd_right _ x

theorem selectSignificantGcd_spec {chosen : List ℕ} {prevDiv : Option ℕ}
    {limit : ℕ → ℕ} {d : ℕ} (hsel : selectSignificantGcd chosen prevDiv limit = some d) :
    d ∈ pairwiseGcds chosen prevDiv ∧ 1 < d ∧ limit d ≤ divisibleCount chosen d := by
  set cands := (pairwiseGcds chosen prevDiv).filter (repairedFilterStep3 chosen limit)
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ),
      (∀ b, acc = some b → b ∈ cands) →
      (∀ x ∈ l, x ∈ cands) →
      l.foldl (fun best d =>
        match best with
        | none => some d
        | some b =>
          if b * divisibleCount chosen b < d * divisibleCount chosen d then some d else some b)
        acc = some d →
      d ∈ cands := by
    intro l
    induction l with
    | nil => intro acc hacc _ hres; exact hacc d hres
    | cons a rest ih =>
      intro acc hacc hl hres
      apply ih _ _ (fun x hx => hl x (List.mem_cons_of_mem a hx)) hres
      intro b hb
      rcases acc with _ | c
      · injection hb with hEq; subst hEq; exact hl a (List.mem_cons_self ..)
      · dsimp only at hb
        split_ifs at hb
        · injection hb with hEq; subst hEq; exact hl a (List.mem_cons_self ..)
        · exact hacc b hb
  have hdMem : d ∈ cands :=
    hfold cands none (fun _ h => nomatch h) (fun _ h => h) hsel
  simp only [cands, List.mem_filter, repairedFilterStep3, decide_eq_true_eq] at hdMem
  exact ⟨hdMem.1, hdMem.2.1, hdMem.2.2⟩

theorem divisibleCount_eq_zero_of_forall_not_dvd {chosen : List ℕ} {x : ℕ}
    (hndvd : ∀ a ∈ chosen, ¬ x ∣ a) : divisibleCount chosen x = 0 := by
  unfold divisibleCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [decide_eq_true_eq]
  intro hmod
  exact hndvd a ha (Nat.dvd_of_mod_eq_zero hmod)

theorem divisibleCount_eq_zero_of_lt {chosen : List ℕ} {d : ℕ}
    (hpos : ∀ a ∈ chosen, 0 < a) (hlt : ∀ a ∈ chosen, a < d) :
    divisibleCount chosen d = 0 :=
  divisibleCount_eq_zero_of_forall_not_dvd fun a ha hdvd => by
    have := Nat.le_of_dvd (hpos a ha) hdvd
    have := hlt a ha
    omega

theorem repairedFilterStep3_eq_decide (chosen : List ℕ) (limit : ℕ → ℕ) (d : ℕ) :
    repairedFilterStep3 chosen limit d =
      decide (1 < d ∧ limit d ≤ divisibleCount chosen d) := rfl

theorem mem_pairwiseGcds_none {chosen : List ℕ} {a b : ℕ}
    (ha : a ∈ chosen) (hb : b ∈ chosen) (hlt : a < b) :
    Nat.gcd a b ∈ pairwiseGcds chosen none := by
  unfold pairwiseGcds
  rw [List.mem_eraseDups]
  exact List.mem_flatMap.2 ⟨a, ha, List.mem_filterMap.2 ⟨b, hb, by simp [hlt]⟩⟩

theorem mem_pairwiseGcds_some {chosen : List ℕ} {x a b : ℕ}
    (ha : a ∈ chosen) (hb : b ∈ chosen) (hlt : a < b) :
    Nat.gcd (Nat.gcd a b) x ∈ pairwiseGcds chosen (some x) := by
  unfold pairwiseGcds
  rw [List.mem_eraseDups, List.mem_map]
  exact ⟨Nat.gcd a b, List.mem_flatMap.2 ⟨a, ha, List.mem_filterMap.2 ⟨b, hb, by simp [hlt]⟩⟩,
    rfl⟩

theorem selectSignificantGcd_eq_some_of_unique_max {chosen : List ℕ} {prevDiv : Option ℕ}
    {limit : ℕ → ℕ} {d₀ : ℕ}
    (hmem : d₀ ∈ pairwiseGcds chosen prevDiv)
    (hfilt : repairedFilterStep3 chosen limit d₀ = true)
    (hmax : ∀ d ∈ pairwiseGcds chosen prevDiv,
      repairedFilterStep3 chosen limit d = true → d ≠ d₀ →
      d * divisibleCount chosen d < d₀ * divisibleCount chosen d₀) :
    selectSignificantGcd chosen prevDiv limit = some d₀ := by
  set cands := (pairwiseGcds chosen prevDiv).filter (repairedFilterStep3 chosen limit)
  have hd0Mem : d₀ ∈ cands := List.mem_filter.2 ⟨hmem, hfilt⟩
  have hscore : ∀ d ∈ cands, d = d₀ ∨
      d * divisibleCount chosen d < d₀ * divisibleCount chosen d₀ := by
    intro d hd
    rw [List.mem_filter] at hd
    by_cases heq : d = d₀
    · exact Or.inl heq
    · exact Or.inr (hmax d hd.1 hd.2 heq)
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ),
      (∀ b, acc = some b → b = d₀ ∨
        b * divisibleCount chosen b < d₀ * divisibleCount chosen d₀) →
      (acc = some d₀ ∨ d₀ ∈ l) →
      (∀ d ∈ l, d = d₀ ∨ d * divisibleCount chosen d < d₀ * divisibleCount chosen d₀) →
      l.foldl (fun best d =>
        match best with
        | none => some d
        | some b =>
          if b * divisibleCount chosen b < d * divisibleCount chosen d then some d else some b)
        acc = some d₀ := by
    intro l
    induction l with
    | nil =>
      intro acc _ hseen _
      rcases hseen with rfl | hmemNil
      · rfl
      · cases hmemNil
    | cons a rest ih =>
      intro acc hacc hseen hl
      have haSpec := hl a (List.mem_cons_self ..)
      have hrest : ∀ d ∈ rest, d = d₀ ∨
          d * divisibleCount chosen d < d₀ * divisibleCount chosen d₀ :=
        fun d hd => hl d (List.mem_cons_of_mem a hd)
      apply ih _ _ _ hrest
      · intro b hb
        rcases acc with _ | c
        · injection hb with hEq; subst hEq; exact haSpec
        · dsimp only at hb
          split_ifs at hb
          · injection hb with hEq; subst hEq; exact haSpec
          · exact hacc b hb
      · rcases hseen with rfl | hmemCons
        · left
          dsimp only
          rcases haSpec with rfl | hlt
          · simp
          · simp [Nat.not_lt.2 (le_of_lt hlt)]
        · rcases List.mem_cons.1 hmemCons with rfl | hd0Rest
          · left
            rcases acc with _ | c
            · rfl
            · dsimp only
              rcases hacc c rfl with rfl | hlt
              · simp
              · simp [hlt]
          · exact Or.inr hd0Rest
  exact hfold cands none (fun _ h => nomatch h) (Or.inr hd0Mem) hscore

private theorem evens40_divisibleCount_lt_twenty {d : ℕ} (hd2 : 2 < d) :
    divisibleCount ((List.range 40).map (fun i => 4 * i + 2)) d < 20 := by
  let evens40 := (List.range 40).map (fun i => 4 * i + 2)
  have hnot4 : ∀ a ∈ evens40, ¬ 4 ∣ a := by
    intro a ha h4
    simp only [evens40, List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    omega
  by_cases h4d : 4 ∣ d
  · have hzero : divisibleCount evens40 d = 0 := by
      unfold divisibleCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha
      simp only [decide_eq_true_eq]
      intro hmod
      exact hnot4 a ha (dvd_trans h4d (Nat.dvd_of_mod_eq_zero hmod))
    change divisibleCount evens40 d < 20
    omega
  · have hexOdd : ∃ p, 3 ≤ p ∧ p ∣ d ∧ p % 2 = 1 := by
      by_cases h2 : d % 2 = 0
      · refine ⟨d / 2, by omega, ⟨2, by omega⟩, by omega⟩
      · exact ⟨d, by omega, dvd_refl d, by omega⟩
    obtain ⟨p, hp3, hpd, hpOdd⟩ := hexOdd
    let S := (Finset.range 40).filter (fun i => (4 * i + 2) % d = 0)
    have hcount_eq : divisibleCount evens40 d = S.card := by
      unfold divisibleCount
      rw [show evens40 = (List.range 40).map (fun i => 4 * i + 2) from rfl, List.filter_map]
      rw [List.length_map]
      dsimp only [Function.comp_def]
      have hnodup : ((List.range 40).filter
          (fun i => decide ((4 * i + 2) % d = 0))).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext i
      simp [S]
    change divisibleCount evens40 d < 20
    rw [hcount_eq]
    have hinj : Set.InjOn (· / 3) (S : Set ℕ) := by
      intro i hi j hj hdivEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hi hj
      have hpi : p ∣ 4 * i + 2 := dvd_trans hpd (Nat.dvd_of_mod_eq_zero hi.2)
      have hpj : p ∣ 4 * j + 2 := dvd_trans hpd (Nat.dvd_of_mod_eq_zero hj.2)
      have hdiff : ∀ a b, a ≤ b → p ∣ 4 * a + 2 → p ∣ 4 * b + 2 →
          a / 3 = b / 3 → a = b := by
        intro a b hab ha hb hq
        have hsub : p ∣ 4 * (b - a) := by
          have h1 : (4 * b + 2) - (4 * a + 2) = 4 * (b - a) := by omega
          rw [← h1]
          exact Nat.dvd_sub hb ha
        have hcop : Nat.Coprime p 4 := by
          have h2 : Nat.Coprime p 2 := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
            simp [hpOdd]
          simpa [show (4 : ℕ) = 2 * 2 by rfl] using h2.mul_right h2
        have hpba : p ∣ b - a := hcop.dvd_of_dvd_mul_left hsub
        have hlt3 : b - a < 3 := by omega
        rcases eq_or_lt_of_le (Nat.zero_le (b - a)) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hpba
          omega
      rcases le_total i j with hij | hji
      · exact hdiff i j hij hpi hpj hdivEq
      · exact (hdiff j i hji hpj hpi hdivEq.symm).symm
    have himg : S.image (· / 3) ⊆ Finset.range 14 := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      have hi40 := (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      exact Finset.mem_range.2 (by omega)
    calc S.card
        = (S.image (· / 3)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 14).card := Finset.card_le_card himg
      _ = 14 := Finset.card_range 14
      _ < 20 := by omega

/-- **Formalization Note 2 Counterexample** (`main.tex:165`): on the 40 distinct positive even
integers `4*i + 2` (`2, 6, 10, ..., 158`), every value is divisible by `2` (`c_2 = 40`), yet the
literal prose condition "reject all divisors with `c_d > limit`" (with `limit 2 = 32`) rejects
`d = 2`, whereas the repaired threshold `c_d ≥ limit d` accepts `d = 2` and selects `some 2`. -/
theorem literal_ipscd_reject_all_even_counterexample :
    let evens40 : List ℕ := (List.range 40).map (fun i => 4 * i + 2)
    evens40.length = 40 ∧
      (∀ a ∈ evens40, 0 < a ∧ 2 ∣ a) ∧
      divisibleCount evens40 2 = 40 ∧
      literalFilterStep3 evens40 paperDivisorLimit 2 = false ∧
      repairedFilterStep3 evens40 paperDivisorLimit 2 = true ∧
      selectSignificantGcd evens40 none paperDivisorLimit = some 2 := by
  let evens40 : List ℕ := (List.range 40).map (fun i => 4 * i + 2)
  have hrep2 : repairedFilterStep3 evens40 paperDivisorLimit 2 = true := by decide
  refine ⟨by decide, ?_, by decide, by decide, hrep2, ?_⟩
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact ⟨by omega, ⟨2 * i + 1, by ring⟩⟩
  · have h2mem : 2 ∈ pairwiseGcds evens40 none := by
      unfold pairwiseGcds
      rw [List.mem_eraseDups]
      refine List.mem_flatMap.2 ⟨2, ?_, List.mem_filterMap.2 ⟨6, ?_, by decide⟩⟩
      · exact List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by omega⟩
      · exact List.mem_map.2 ⟨1, List.mem_range.2 (by omega), by omega⟩
    set cands := (pairwiseGcds evens40 none).filter (repairedFilterStep3 evens40 paperDivisorLimit)
    have hcands_mem : ∀ d, d ∈ cands ↔ d = 2 := by
      intro d
      simp only [cands, List.mem_filter]
      constructor
      · rintro ⟨_, hfilt⟩
        simp only [repairedFilterStep3, decide_eq_true_eq] at hfilt
        by_contra hne
        have hd2 : 2 < d := by omega
        have hlim : paperDivisorLimit d = 20 := by simp [paperDivisorLimit, hne]
        have hlt : divisibleCount evens40 d < 20 := evens40_divisibleCount_lt_twenty hd2
        omega
      · rintro rfl
        exact ⟨h2mem, hrep2⟩
    have hfold_all_two : ∀ (l : List ℕ) (acc : Option ℕ),
        (∀ d ∈ l, d = 2) → (acc = some 2 ∨ l ≠ []) → (acc = none ∨ acc = some 2) →
        l.foldl (fun best d =>
          match best with
          | none => some d
          | some b =>
            if b * divisibleCount evens40 b < d * divisibleCount evens40 d
            then some d else some b) acc = some 2 := by
      intro l
      induction l with
      | nil =>
        intro acc _ hne _
        rcases hne with rfl | hne
        · rfl
        · exact (hne rfl).elim
      | cons a rest ih =>
        intro acc hall _ hacc
        have ha : a = 2 := hall a (List.mem_cons_self ..)
        subst ha
        simp only [List.foldl_cons]
        rcases hacc with rfl | rfl
        · exact ih (some 2) (fun d hd => hall d (List.mem_cons_of_mem 2 hd))
            (Or.inl rfl) (Or.inr rfl)
        · simp only [lt_self_iff_false, ↓reduceIte]
          exact ih (some 2) (fun d hd => hall d (List.mem_cons_of_mem 2 hd))
            (Or.inl rfl) (Or.inr rfl)
    have hcands_ne : cands ≠ [] := by
      intro hnil
      have h2 := (hcands_mem 2).2 rfl
      rw [hnil] at h2
      simp at h2
    unfold selectSignificantGcd
    exact hfold_all_two cands none (fun d hd => (hcands_mem d).1 hd)
      (Or.inr hcands_ne) (Or.inl rfl)

end Papers.arxiv_2409_11076
