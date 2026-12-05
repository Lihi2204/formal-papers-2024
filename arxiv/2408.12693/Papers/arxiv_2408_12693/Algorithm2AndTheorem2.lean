module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12693.SwapSequence

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Algorithm 2 and the `(K₃ ∨ E₆)^{-4}` Subgraph Theorem

Formalization of Algorithm 2, its termination and symmetry reduction, and the `(K₃ ∨ E₆)^{-4}`
subgraph results from Sections 1 and 3 of Rachel Galindo and Jessica McDonald, *"On graphs with
chromatic number and maximum degree both equal to nine"* (`arXiv:2408.12693`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Algorithm 2 traces and termination**:
   - `Papers.arxiv_2408_12693.IsAlgo2Trace`, `Papers.arxiv_2408_12693.Algo2Stops`,
     `Papers.arxiv_2408_12693.exists_algo2_termination`.
2. **Clique-part symmetry on swap traces**:
   - `Papers.arxiv_2408_12693.SwapTrace.swapClique`,
     `Papers.arxiv_2408_12693.isAlgo2Trace_swapClique_iff`,
     `Papers.arxiv_2408_12693.algo2Stops_swapClique_iff`.
3. **Structure at termination and `(K₃ ∨ E₆)^{-4}` extraction**:
   - `Papers.arxiv_2408_12693.algo2_m_never_moves`,
     `Papers.arxiv_2408_12693.algo2_final_adjacencies`,
     `Papers.arxiv_2408_12693.algo2_to_minus4_of_dirAt_last_eq_two`,
     `Papers.arxiv_2408_12693.algo2_to_minus4`,
     `Papers.arxiv_2408_12693.theorem_minus4strong`,
     `Papers.arxiv_2408_12693.theorem_minus4cor`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem `\label{minus4strong}` (Section 1 / Section 3): `theorem_minus4strong`.
- Corollary `\label{minus4cor}` (Section 1): `theorem_minus4cor`.
- Algorithm 2 and termination (Section 3): `IsAlgo2Trace`, `Algo2Stops`,
  `exists_algo2_termination`.
- Claim `\label{thm 2 w doesn't move, and edge am}` (Section 3): `algo2_m_never_moves`.
- Claim `\label{minus4 final adjacencies}` (Section 3): `algo2_final_adjacencies`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

@[expose] public section

open scoped Finset

/-! ### 1. Algorithm 2 Traces and Termination -/

section Algorithm2Trace

/-- Predicate characterizing swap traces produced by Algorithm 2: if at least one swap occurs,
step `0` enters one of the two clique parts (`1` or `2`), and each subsequent step `s`
(`0 < s < T.len`) alternates to `swapIdx (T.dirAt (s - 1))` while requiring every low neighbor
of `(T.partAt s).special` in `(T.partAt s).part (T.dirAt s)` not to have moved before step `s`.
-/
def IsAlgo2Trace {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}
    (T : SwapTrace hG) : Prop :=
  (0 < T.len → T.dirAt 0 = 1 ∨ T.dirAt 0 = 2) ∧
    ∀ s, 0 < s → s < T.len →
      T.dirAt s = swapIdx (T.dirAt (s - 1)) ∧
        ∀ w ∈ (T.partAt s).part (T.dirAt s), G.Adj (T.partAt s).special w →
          G.IsLowVertex w → ¬ T.MovedAt s w

/-- Definitional expansion of `IsAlgo2Trace`. -/
theorem isAlgo2Trace_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) :
    IsAlgo2Trace T =
      ((0 < T.len → T.dirAt 0 = 1 ∨ T.dirAt 0 = 2) ∧
        ∀ s, 0 < s → s < T.len →
          T.dirAt s = swapIdx (T.dirAt (s - 1)) ∧
            ∀ w ∈ (T.partAt s).part (T.dirAt s), G.Adj (T.partAt s).special w →
              G.IsLowVertex w → ¬ T.MovedAt s w) := rfl

/-- Logical characterization of `IsAlgo2Trace`. -/
@[grind =]
theorem isAlgo2Trace_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} :
    IsAlgo2Trace T ↔
      (0 < T.len → T.dirAt 0 = 1 ∨ T.dirAt 0 = 2) ∧
        ∀ s, 0 < s → s < T.len →
          T.dirAt s = swapIdx (T.dirAt (s - 1)) ∧
            ∀ w ∈ (T.partAt s).part (T.dirAt s), G.Adj (T.partAt s).special w →
              G.IsLowVertex w → ¬ T.MovedAt s w := Iff.rfl

/-- Every step `s < T.len` in an Algorithm 2 trace swaps into one of the clique parts `1` or `2`.
-/
theorem IsAlgo2Trace.dirAt_eq_one_or_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} (hT : IsAlgo2Trace T)
    {s : ℕ} (hs : s < T.len) : T.dirAt s = 1 ∨ T.dirAt s = 2 := by
  induction s with
  | zero => exact hT.1 hs
  | succ r ih =>
    have hprev := ih (Nat.lt_of_succ_lt hs)
    have hstep := (hT.2 (r + 1) (Nat.succ_pos r) hs).1
    rw [Nat.add_sub_cancel] at hstep
    rcases hprev with h1 | h2
    · right; rw [hstep, h1, swapIdx_one]
    · left; rw [hstep, h2, swapIdx_two]

/-- At any step `s < T.len` of an Algorithm 2 trace, every low neighbor of `(T.partAt s).special`
in `(T.partAt s).part (T.dirAt s)` has not moved before step `s`. -/
theorem IsAlgo2Trace.not_movedAt_of_step {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} (hT : IsAlgo2Trace T)
    {s : ℕ} (hs : s < T.len) {w : V} (hw_part : w ∈ (T.partAt s).part (T.dirAt s))
    (hw_adj : G.Adj (T.partAt s).special w) (hw_low : G.IsLowVertex w) :
    ¬ T.MovedAt s w := by
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · exact T.movedAt_zero w
  · exact (hT.2 s hspos hs).2 w hw_part hw_adj hw_low

/-- Stopping condition for Algorithm 2: at least one swap has occurred (`0 < T.len`), and the
final special vertex `(T.partAt T.len).special` has a low neighbor in the opposite clique part
`swapIdx (T.dirAt (T.len - 1))` that has already moved. -/
def Algo2Stops {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}
    (T : SwapTrace hG) : Prop :=
  0 < T.len ∧
    ∃ a' ∈ (T.partAt T.len).part (swapIdx (T.dirAt (T.len - 1))),
      G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a'

/-- Definitional expansion of `Algo2Stops`. -/
theorem algo2Stops_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) :
    Algo2Stops T =
      (0 < T.len ∧
        ∃ a' ∈ (T.partAt T.len).part (swapIdx (T.dirAt (T.len - 1))),
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a') := rfl

/-- Logical characterization of `Algo2Stops`. -/
@[grind =]
theorem algo2Stops_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} :
    Algo2Stops T ↔
      0 < T.len ∧
        ∃ a' ∈ (T.partAt T.len).part (swapIdx (T.dirAt (T.len - 1))),
          G.Adj (T.partAt T.len).special a' ∧ G.IsLowVertex a' ∧ T.MovedAt T.len a' := Iff.rfl

/-- The empty initial trace trivially satisfies `IsAlgo2Trace`. -/
theorem isAlgo2Trace_init {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P₀ : Partition233 G) (hP₀ : P₀.IsProper) :
    IsAlgo2Trace (SwapTrace.init hG P₀ hP₀) :=
  ⟨fun h ↦ absurd h (Nat.lt_irrefl 0), fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩

private lemma snoc_len {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).len = T.len + 1 := rfl

private lemma snoc_partAt_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    {k : ℕ} (hk : k ≤ T.len) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).partAt k = T.partAt k := by
  change (if k ≤ T.len then T.partAt k else _) = T.partAt k
  split_ifs
  rfl

private lemma snoc_dirAt_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    {s : ℕ} (hs : s < T.len) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).dirAt s = T.dirAt s := by
  change (if s < T.len then T.dirAt s else j) = T.dirAt s
  split_ifs
  rfl

private lemma snoc_dirAt_self {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).dirAt T.len = j := by
  change (if T.len < T.len then T.dirAt T.len else j) = j
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

private lemma snoc_targetAt_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    {s : ℕ} (hs : s < T.len) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).targetAt s = T.targetAt s := by
  change (if s < T.len then T.targetAt s else w) = T.targetAt s
  split_ifs
  rfl

private lemma movedAt_snoc_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w)
    {k : ℕ} (hk : k ≤ T.len) (u : V) :
    (T.snoc j w hw_part hw_adj hw_low hne0 hner).MovedAt k u ↔ T.MovedAt k u := by
  let T' := T.snoc j w hw_part hw_adj hw_low hne0 hner
  have hpart0 : T'.partAt 0 = T.partAt 0 :=
    snoc_partAt_le T j w hw_part hw_adj hw_low hne0 hner (Nat.zero_le _)
  constructor
  · rintro ⟨hkpos, h | ⟨s, hs, rfl⟩⟩
    · rw [hpart0] at h
      exact h ▸ T.movedAt_init_special_of_pos hkpos
    · rw [snoc_targetAt_lt T j w hw_part hw_adj hw_low hne0 hner (lt_of_lt_of_le hs hk)]
      exact T.movedAt_target hs
  · rintro ⟨hkpos, rfl | ⟨s, hs, rfl⟩⟩
    · rw [← hpart0]
      exact T'.movedAt_init_special_of_pos hkpos
    · rw [← snoc_targetAt_lt T j w hw_part hw_adj hw_low hne0 hner (lt_of_lt_of_le hs hk)]
      exact T'.movedAt_target hs

/-- Under `¬ ContainsR2 G` and `¬ ContainsR5 G`, Algorithm 2 produces a terminating trace starting
from any proper `(2, 3, 3)`-partition `P₀`. -/
theorem exists_algo2_termination {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR2 : ¬ ContainsR2 G) (hnotR5 : ¬ ContainsR5 G)
    (P₀ : Partition233 G) (hP₀ : P₀.IsProper) :
    ∃ T : SwapTrace hG, T.partAt 0 = P₀ ∧ IsAlgo2Trace T ∧ Algo2Stops T := by
  let Valid : SwapTrace hG → Prop := fun T ↦ T.partAt 0 = P₀ ∧ IsAlgo2Trace T
  have hinit : Valid (SwapTrace.init hG P₀ hP₀) := ⟨rfl, isAlgo2Trace_init hG P₀ hP₀⟩
  have hext : ∀ T : SwapTrace hG, Valid T → ¬ Algo2Stops T →
      ∃ (j : Fin 3) (w : V) (hw_part : w ∈ (T.partAt T.len).part j)
        (hw_adj : G.Adj (T.partAt T.len).special w) (hw_low : G.IsLowVertex w)
        (hne0 : w ≠ (T.partAt 0).special) (hner : ∀ r, r < T.len → T.targetAt r ≠ w),
        Valid (T.snoc j w hw_part hw_adj hw_low hne0 hner) := by
    intro T ⟨hp0, hT⟩ hnotStop
    rcases Nat.eq_zero_or_pos T.len with hlen0 | hlenpos
    · have hP_len : (T.partAt T.len).IsProper := T.properAt T.len le_rfl
      obtain ⟨j, hj, w, hw_part, hw_adj, hw_low⟩ :=
        exists_low_clique_neighbor_of_not_containsR2 hG hΔ hnotR2 (T.partAt T.len) hP_len
      have hne0 : w ≠ (T.partAt 0).special := by
        rw [← hlen0]
        exact hw_adj.ne'
      have hner : ∀ r, r < T.len → T.targetAt r ≠ w := fun r hr ↦ by omega
      refine ⟨j, w, hw_part, hw_adj, hw_low, hne0, hner, ?_, ?_⟩
      · rw [snoc_partAt_le T j w hw_part hw_adj hw_low hne0 hner (Nat.zero_le _)]
        exact hp0
      · refine ⟨fun _ ↦ ?_, fun s hs0 hs1 ↦ ?_⟩
        · rw [← hlen0, snoc_dirAt_self]
          exact hj
        · rw [snoc_len] at hs1
          omega
    · have hprev_lt : T.len - 1 < T.len := Nat.sub_lt hlenpos Nat.one_pos
      have hj_prev : T.dirAt (T.len - 1) = 1 ∨ T.dirAt (T.len - 1) = 2 :=
        hT.dirAt_eq_one_or_two hprev_lt
      have hlen_eq : T.len - 1 + 1 = T.len := Nat.sub_add_cancel hlenpos
      have hsp_mem : (T.partAt (T.len - 1)).special ∈
          (T.partAt T.len).part (T.dirAt (T.len - 1)) :=
        hlen_eq ▸ T.special_enters_part_and_stays hprev_lt T.len hlen_eq.le le_rfl
      have hsp_adj : G.Adj (T.partAt T.len).special (T.partAt (T.len - 1)).special := by
        have h1 := T.targetAdj (T.len - 1) hprev_lt
        have h2 := T.special_succ hprev_lt
        rw [hlen_eq] at h2
        rw [h2]
        exact h1.symm
      have hsp_low : G.IsLowVertex (T.partAt (T.len - 1)).special :=
        (T.properAt (T.len - 1) hprev_lt.le).isLowVertex
      obtain ⟨w, hw_part, hw_adj, hw_low⟩ :=
        exists_low_other_clique_neighbor_of_clique_low_of_not_containsR5
          hG hΔ hnotR5 (T.partAt T.len) (T.properAt T.len le_rfl)
          (T.dirAt (T.len - 1)) hj_prev (T.partAt (T.len - 1)).special
          hsp_mem hsp_adj hsp_low
      have hno_moved : ∀ u ∈ (T.partAt T.len).part (swapIdx (T.dirAt (T.len - 1))),
          G.Adj (T.partAt T.len).special u → G.IsLowVertex u → ¬ T.MovedAt T.len u := by
        intro u hu_part hu_adj hu_low hu_mov
        exact hnotStop ⟨hlenpos, u, hu_part, hu_adj, hu_low, hu_mov⟩
      have hw_not_moved : ¬ T.MovedAt T.len w := hno_moved w hw_part hw_adj hw_low
      have hne0 : w ≠ (T.partAt 0).special := fun h ↦
        hw_not_moved (h ▸ T.movedAt_init_special_of_pos hlenpos)
      have hner : ∀ r, r < T.len → T.targetAt r ≠ w := fun r hr h ↦
        hw_not_moved (h ▸ T.movedAt_target hr)
      refine ⟨swapIdx (T.dirAt (T.len - 1)), w, hw_part, hw_adj, hw_low, hne0, hner, ?_, ?_⟩
      · rw [snoc_partAt_le T _ w hw_part hw_adj hw_low hne0 hner (Nat.zero_le _)]
        exact hp0
      · refine ⟨fun _ ↦ ?_, fun s hs0 hs1 ↦ ?_⟩
        · rw [snoc_dirAt_lt T _ w hw_part hw_adj hw_low hne0 hner hlenpos]
          exact hT.1 hlenpos
        · rw [snoc_len] at hs1
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs1) with hlt | rfl
          · have hs1_lt : s - 1 < T.len := Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt
            have hstep := hT.2 s hs0 hlt
            refine ⟨?_, ?_⟩
            · rw [snoc_dirAt_lt T _ w hw_part hw_adj hw_low hne0 hner hlt,
                snoc_dirAt_lt T _ w hw_part hw_adj hw_low hne0 hner hs1_lt]
              exact hstep.1
            · intro u hu_part hu_adj hu_low hu_mov
              rw [movedAt_snoc_iff T _ w hw_part hw_adj hw_low hne0 hner hlt.le u] at hu_mov
              rw [snoc_partAt_le T _ w hw_part hw_adj hw_low hne0 hner hlt.le,
                snoc_dirAt_lt T _ w hw_part hw_adj hw_low hne0 hner hlt] at hu_part
              rw [snoc_partAt_le T _ w hw_part hw_adj hw_low hne0 hner hlt.le] at hu_adj
              exact hstep.2 u hu_part hu_adj hu_low hu_mov
          · refine ⟨?_, ?_⟩
            · rw [snoc_dirAt_self,
                snoc_dirAt_lt T _ w hw_part hw_adj hw_low hne0 hner hprev_lt]
            · intro u hu_part hu_adj hu_low hu_mov
              rw [movedAt_snoc_iff T _ w hw_part hw_adj hw_low hne0 hner le_rfl u] at hu_mov
              rw [snoc_partAt_le T _ w hw_part hw_adj hw_low hne0 hner le_rfl,
                snoc_dirAt_self] at hu_part
              rw [snoc_partAt_le T _ w hw_part hw_adj hw_low hne0 hner le_rfl] at hu_adj
              exact hno_moved u hu_part hu_adj hu_low hu_mov
  obtain ⟨T, ⟨hp0, hAlgo⟩, hStop⟩ :=
    SwapTrace.exists_maximal_swapTrace P₀ hP₀ Valid Algo2Stops hinit hext
  exact ⟨T, hp0, hAlgo, hStop⟩

end Algorithm2Trace

/-! ### 2. Clique-Part Symmetry on Swap Traces -/

section CliqueTraceSymmetry

private lemma swapIdx_swapIdx (j : Fin 3) : swapIdx (swapIdx j) = j :=
  swapIdx_involutive j

private lemma swapIdx_eq_iff (a b : Fin 3) : swapIdx a = b ↔ a = swapIdx b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma swapIdx_eq_one_or_two_iff (j : Fin 3) :
    (swapIdx j = 1 ∨ swapIdx j = 2) ↔ (j = 1 ∨ j = 2) := by
  fin_cases j <;> decide

/-- Swapping the two clique parts commutes with `swap233`. -/
theorem swapCliqueParts_swap233 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hopt : P.IsOptimal)
    (j : Fin 3) (hdeg : G.partDegree P.special (P.part j) = t233 j)
    {y : V} (hy : y ∈ P.partCompSet j \ {P.special})
    (hopt' : (swapCliqueParts P).IsOptimal)
    (hdeg' : G.partDegree (swapCliqueParts P).special ((swapCliqueParts P).part (swapIdx j)) =
      t233 (swapIdx j))
    (hy' : y ∈ (swapCliqueParts P).partCompSet (swapIdx j) \ {(swapCliqueParts P).special}) :
    swapCliqueParts (swap233 hG P hopt j hdeg hy) =
      swap233 hG (swapCliqueParts P) hopt' (swapIdx j) hdeg' hy' := by
  ext1
  · rfl
  · funext i
    rw [swapCliqueParts_part]
    by_cases hij : i = swapIdx j
    · subst hij
      rw [swapIdx_swapIdx, swap233_part_self, swap233_part_self,
        swapCliqueParts_special, swapCliqueParts_part, swapIdx_swapIdx]
    · have his : swapIdx i ≠ j := fun h ↦ hij (by rw [← h, swapIdx_involutive])
      rw [swap233_part_ne _ _ _ _ _ _ his, swap233_part_ne _ _ _ _ _ _ hij,
        swapCliqueParts_part]

namespace SwapTrace

/-- Swap the two clique parts `1` (`Y`) and `2` (`Z`) throughout a `SwapTrace`. -/
def swapClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) : SwapTrace hG where
  len := T.len
  partAt := fun k ↦ swapCliqueParts (T.partAt k)
  properAt := fun k hk ↦ (swapCliqueParts_isProper (T.partAt k)).mpr (T.properAt k hk)
  dirAt := fun s ↦ swapIdx (T.dirAt s)
  targetAt := T.targetAt
  targetPart := fun s hs ↦ by
    change T.targetAt s ∈ (T.partAt s).part (swapIdx (swapIdx (T.dirAt s)))
    rw [swapIdx_involutive]
    exact T.targetPart s hs
  targetAdj := T.targetAdj
  targetLow := T.targetLow
  stepEq := fun s hs ↦ by
    rw [T.stepEq s hs]
    exact swapCliqueParts_swap233 hG (T.partAt s) (T.properAt s hs.le).isOptimal
      (T.dirAt s) _ _ _ _ _
  fresh_ne_init := T.fresh_ne_init
  fresh_lt := T.fresh_lt

@[simp]
theorem swapClique_len {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) : T.swapClique.len = T.len := rfl

@[simp]
theorem swapClique_partAt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (k : ℕ) :
    T.swapClique.partAt k = swapCliqueParts (T.partAt k) := rfl

@[simp]
theorem swapClique_dirAt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (s : ℕ) :
    T.swapClique.dirAt s = swapIdx (T.dirAt s) := rfl

@[simp]
theorem swapClique_targetAt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (s : ℕ) :
    T.swapClique.targetAt s = T.targetAt s := rfl

@[simp]
theorem swapClique_movedAt_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (k : ℕ) (u : V) :
    T.swapClique.MovedAt k u ↔ T.MovedAt k u := Iff.rfl

end SwapTrace

/-- Swapping the two clique parts preserves the Algorithm 2 trace predicate. -/
@[simp]
theorem isAlgo2Trace_swapClique_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} :
    IsAlgo2Trace T.swapClique ↔ IsAlgo2Trace T := by
  simp only [isAlgo2Trace_iff, SwapTrace.swapClique_len, SwapTrace.swapClique_dirAt,
    SwapTrace.swapClique_partAt, swapCliqueParts_part, swapIdx_swapIdx,
    swapCliqueParts_special, SwapTrace.swapClique_movedAt_iff, swapIdx_eq_one_or_two_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ forall_congr' fun _ ↦ ?_
  rw [swapIdx_eq_iff]

/-- Swapping the two clique parts preserves the Algorithm 2 stopping condition. -/
@[simp]
theorem algo2Stops_swapClique_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} {T : SwapTrace hG} :
    Algo2Stops T.swapClique ↔ Algo2Stops T := by
  simp only [algo2Stops_iff, SwapTrace.swapClique_len, SwapTrace.swapClique_partAt,
    SwapTrace.swapClique_dirAt, swapCliqueParts_part, swapIdx_swapIdx,
    swapCliqueParts_special, SwapTrace.swapClique_movedAt_iff]

end CliqueTraceSymmetry

/-! ### 3. Termination Structure, Claims 10–11, Theorem 5, and Corollary 7 -/

section Theorem5AndCorollary7

private lemma extract_clique_pair {V : Type*} {G : SimpleGraph V}
    {s x y₁ y₂ y₃ : V} {S : Set V}
    (hnodup : [s, y₁, y₂, y₃].Nodup)
    (hnbr : G.neighborSet s ∩ S = {y₁, y₂, y₃})
    (hcl : G.IsClique {s, y₁, y₂, y₃})
    (hx_part : x ∈ S) (hx_adj : G.Adj s x) :
    ∃ u w : V, [s, x, u, w].Nodup ∧ G.IsClique {s, x, u, w} ∧ u ∈ S ∧ w ∈ S := by
  have hx_mem : x ∈ ({y₁, y₂, y₃} : Set V) := hnbr ▸ ⟨hx_adj, hx_part⟩
  have h1 : y₁ ∈ S := (hnbr.symm.subset (by simp)).2
  have h2 : y₂ ∈ S := (hnbr.symm.subset (by simp)).2
  have h3 : y₃ ∈ S := (hnbr.symm.subset (by simp)).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hx_mem with rfl | rfl | rfl
  · refine ⟨y₂, y₃, ?_, hcl, h2, h3⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    tauto
  · refine ⟨y₁, y₃, ?_, hcl.subset (fun z hz ↦ by rcases hz with rfl | rfl | rfl | rfl <;> simp),
      h1, h3⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    tauto
  · refine ⟨y₁, y₂, ?_, hcl.subset (fun z hz ↦ by rcases hz with rfl | rfl | rfl | rfl <;> simp),
      h1, h2⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    tauto

private lemma movedAt_of_special_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) {r k : ℕ} (hrk : r < k) (hk : k ≤ T.len) :
    T.MovedAt k (T.partAt r).special := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact T.movedAt_init_special_of_pos hrk
  · exact T.movedAt_mono hrk.le (T.movedAt_special_of_pos hrpos (hrk.le.trans hk))

/-- In an Algorithm 2 trace `T`, if `a' = (T.partAt k).special` swaps with `a = T.targetAt k`
into part `1` at step `k < T.len` (`T.dirAt k = 1`), and `m ∈ (T.partAt T.len).part 1` is distinct
from `a'` and adjacent to `a'`, then `m` never moves during `T` and is adjacent to `a`. -/
theorem algo2_m_never_moves {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (hAlgo : IsAlgo2Trace T)
    {k : ℕ} (hk : k < T.len) (hdir : T.dirAt k = 1)
    {m : V} (hm_part : m ∈ (T.partAt T.len).part 1) (hm_ne : m ≠ (T.partAt k).special)
    (hm_adj : G.Adj (T.partAt k).special m) :
    (∀ r ≤ T.len, ¬ T.MovedAt r m) ∧ G.Adj (T.targetAt k) m := by
  have hm_not_mov : ¬ T.MovedAt T.len m := by
    intro hm_mov
    obtain ⟨km, hkm_lt, hkm_sp, hkm_dir, _, _, hkm_stays⟩ :=
      T.exists_special_when_entered_part le_rfl hm_part hm_mov
    have hkm_ne : km ≠ k := fun heq ↦ hm_ne (heq ▸ hkm_sp.symm)
    rcases lt_or_gt_of_ne hkm_ne with hlt | hgt
    · have hm_k_part : m ∈ (T.partAt k).part (T.dirAt k) := by
        rw [hdir]
        exact hkm_stays k hlt hk.le
      have hm_low : G.IsLowVertex m := hkm_sp ▸ (T.properAt km hkm_lt.le).isLowVertex
      have hm_k_mov : T.MovedAt k m := hkm_sp ▸ movedAt_of_special_lt T hlt hk.le
      exact hAlgo.not_movedAt_of_step hk hm_k_part hm_adj hm_low hm_k_mov
    · have ha'_stays := T.special_enters_part_and_stays hk km hgt hkm_lt.le
      have ha'_km_part : (T.partAt k).special ∈ (T.partAt km).part (T.dirAt km) := by
        rw [hkm_dir, ← hdir]
        exact ha'_stays
      have ha'_km_adj : G.Adj (T.partAt km).special (T.partAt k).special := by
        rw [hkm_sp]
        exact hm_adj.symm
      have ha'_low : G.IsLowVertex (T.partAt k).special := (T.properAt k hk.le).isLowVertex
      have ha'_km_mov : T.MovedAt km (T.partAt k).special := movedAt_of_special_lt T hgt hkm_lt.le
      exact hAlgo.not_movedAt_of_step hkm_lt ha'_km_part ha'_km_adj ha'_low ha'_km_mov
  have hm_all : ∀ r ≤ T.len, ¬ T.MovedAt r m := fun r hr hm_r ↦
    hm_not_mov (T.movedAt_mono hr hm_r)
  have hm_k_part : m ∈ (T.partAt k).part 1 := by
    rw [T.unmoved_mem_part_iff le_rfl hm_not_mov k hk.le 1,
      ← T.unmoved_mem_part_iff le_rfl hm_not_mov T.len le_rfl 1]
    exact hm_part
  have ha_ne_m : T.targetAt k ≠ m := fun heq ↦
    hm_not_mov (heq ▸ T.movedAt_target hk)
  have ham : G.Adj (T.targetAt k) m :=
    adj_of_mem_cliquePart hG (T.partAt k) (T.properAt k hk.le) rfl
      (hdir ▸ T.targetPart k hk) hm_k_part ha_ne_m (T.targetAdj k hk) hm_adj
  exact ⟨hm_all, ham⟩

/-- Given a proper `(2, 3, 3)`-partition `P'` with `v_i, m, u₃ ∈ P'.part 1` adjacent to
`P'.special` and `a, u₄, u₅ ∈ P'.part 2` adjacent to `P'.special`, where `v_i` and `a` are low
and `G.Adj a m`, shared neighborhoods yield `G.Adj a v_i`, `G.Adj a u₃`, `G.Adj v_i u₄`, and
`G.Adj v_i u₅`. -/
theorem algo2_final_adjacencies {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P' : Partition233 G) (hP' : P'.IsProper)
    {v_i m u₃ a u₄ u₅ : V}
    (hv_part : v_i ∈ P'.part 1) (hv_adj : G.Adj P'.special v_i) (hv_low : G.IsLowVertex v_i)
    (hm_part : m ∈ P'.part 1) (hm_adj : G.Adj P'.special m)
    (hu3_part : u₃ ∈ P'.part 1) (hu3_adj : G.Adj P'.special u₃)
    (ha_part : a ∈ P'.part 2) (ha_adj : G.Adj P'.special a) (ha_low : G.IsLowVertex a)
    (hu4_part : u₄ ∈ P'.part 2) (hu4_adj : G.Adj P'.special u₄)
    (hu5_part : u₅ ∈ P'.part 2) (hu5_adj : G.Adj P'.special u₅)
    (ham : G.Adj a m) :
    G.Adj a v_i ∧ G.Adj a u₃ ∧ G.Adj v_i u₄ ∧ G.Adj v_i u₅ := by
  have ha_comp : a ∈ P'.partCompSet 2 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' ha_part ha_adj
  have hm_comp : m ∈ P'.partCompSet 1 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' hm_part hm_adj
  have hv_comp : v_i ∈ P'.partCompSet 1 \ {P'.special} :=
    mem_partCompSet_of_mem_part_adj P' hv_part hv_adj
  have hav_i : G.Adj a v_i :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (2 : Fin 3) ≠ 1)
      ha_comp ha_low hm_comp ham hv_part hv_adj
  have hau3 : G.Adj a u₃ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (2 : Fin 3) ≠ 1)
      ha_comp ha_low hm_comp ham hu3_part hu3_adj
  have hviu4 : G.Adj v_i u₄ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (1 : Fin 3) ≠ 2)
      hv_comp hv_low ha_comp hav_i.symm hu4_part hu4_adj
  have hviu5 : G.Adj v_i u₅ :=
    adj_of_shared_neighborhoods hG P' hP' (by decide : (1 : Fin 3) ≠ 2)
      hv_comp hv_low ha_comp hav_i.symm hu5_part hu5_adj
  exact ⟨hav_i, hau3, hviu4, hviu5⟩

private def k3E6Map {V : Type*} (a' a v_i m u₁ u₂ u₃ u₄ u₅ : V) :
    Fin 3 ⊕ Fin 6 → V
  | .inl 0 => a'
  | .inl 1 => a
  | .inl 2 => v_i
  | .inr 0 => m
  | .inr 1 => u₁
  | .inr 2 => u₂
  | .inr 3 => u₃
  | .inr 4 => u₄
  | .inr 5 => u₅

private def k3E6Bucket : Fin 3 ⊕ Fin 6 → Fin 4
  | .inl 0 => 3
  | .inl 1 => 2
  | .inl 2 => 1
  | .inr 0 => 1
  | .inr 1 => 0
  | .inr 2 => 0
  | .inr 3 => 1
  | .inr 4 => 2
  | .inr 5 => 2

private lemma injective_k3E6Map {V : Type*} {G : SimpleGraph V} (P' : Partition233 G)
    {a a' v_i m u₁ u₂ u₃ u₄ u₅ : V} (hsp : P'.special = a')
    (hu1_part : u₁ ∈ P'.part 0) (hu2_part : u₂ ∈ P'.part 0) (hu12 : u₁ ≠ u₂)
    (hv_part : v_i ∈ P'.part 1) (hm_part : m ∈ P'.part 1) (hu3_part : u₃ ∈ P'.part 1)
    (hnodup1 : [v_i, m, u₃].Nodup)
    (ha_part : a ∈ P'.part 2) (hu4_part : u₄ ∈ P'.part 2) (hu5_part : u₅ ∈ P'.part 2)
    (hnodup2 : [a, u₄, u₅].Nodup) :
    Function.Injective (k3E6Map a' a v_i m u₁ u₂ u₃ u₄ u₅) := by
  let f := k3E6Map a' a v_i m u₁ u₂ u₃ u₄ u₅
  have hmem0 : ∀ x, k3E6Bucket x = 0 → f x ∈ P'.part 0 := by
    rintro (x | x) <;> fin_cases x <;> intro h <;> dsimp [f, k3E6Map, k3E6Bucket] at h ⊢
    all_goals first | exact absurd h (by decide) | exact hu1_part | exact hu2_part
  have hmem1 : ∀ x, k3E6Bucket x = 1 → f x ∈ P'.part 1 := by
    rintro (x | x) <;> fin_cases x <;> intro h <;> dsimp [f, k3E6Map, k3E6Bucket] at h ⊢
    all_goals first
      | exact absurd h (by decide) | exact hv_part | exact hm_part | exact hu3_part
  have hmem2 : ∀ x, k3E6Bucket x = 2 → f x ∈ P'.part 2 := by
    rintro (x | x) <;> fin_cases x <;> intro h <;> dsimp [f, k3E6Map, k3E6Bucket] at h ⊢
    all_goals first
      | exact absurd h (by decide) | exact ha_part | exact hu4_part | exact hu5_part
  have hmem3 : ∀ x, k3E6Bucket x = 3 → f x = P'.special := by
    rintro (x | x) <;> fin_cases x <;> intro h <;> dsimp [f, k3E6Map, k3E6Bucket] at h ⊢
    all_goals first | exact absurd h (by decide) | exact hsp.symm
  have hne_bucket : ∀ {x y}, k3E6Bucket x ≠ k3E6Bucket y → f x ≠ f y := by
    intro x y hne
    generalize hbx : k3E6Bucket x = bx
    generalize hby : k3E6Bucket y = by_
    fin_cases bx <;> fin_cases by_
    all_goals first
      | exact absurd (hbx.trans hby.symm) hne
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem0 x hbx) (hmem1 y hby)
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem0 x hbx) (hmem2 y hby)
      | exact (hmem3 y hby) ▸ P'.ne_special_of_mem_part (hmem0 x hbx)
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem1 x hbx) (hmem0 y hby)
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem1 x hbx) (hmem2 y hby)
      | exact (hmem3 y hby) ▸ P'.ne_special_of_mem_part (hmem1 x hbx)
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem2 x hbx) (hmem0 y hby)
      | exact P'.ne_of_mem_part_of_mem_part (by decide) (hmem2 x hbx) (hmem1 y hby)
      | exact (hmem3 y hby) ▸ P'.ne_special_of_mem_part (hmem2 x hbx)
      | exact (hmem3 x hbx) ▸ (P'.ne_special_of_mem_part (hmem0 y hby)).symm
      | exact (hmem3 x hbx) ▸ (P'.ne_special_of_mem_part (hmem1 y hby)).symm
      | exact (hmem3 x hbx) ▸ (P'.ne_special_of_mem_part (hmem2 y hby)).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup1 hnodup2
  intro x y heq
  have hb : k3E6Bucket x = k3E6Bucket y := by
    by_contra hne
    exact hne_bucket hne heq
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y
  all_goals first
    | rfl
    | exact absurd hb (by decide)
    | (dsimp [f, k3E6Map] at heq; tauto)

private def minus4MissingFinset : Finset (Sym2 (Fin 3 ⊕ Fin 6)) :=
  {s(.inl 1, .inr 1), s(.inl 1, .inr 2), s(.inl 2, .inr 1), s(.inl 2, .inr 2)}

private lemma card_minus4MissingFinset_le : #minus4MissingFinset ≤ 4 := by
  decide

/-- From a terminating Algorithm 2 trace whose last swap entered part `2` (`Z`), `G` contains
`(K₃ ∨ E₆)^{-4}` as a subgraph. -/
theorem algo2_to_minus4_of_dirAt_last_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (hAlgo : IsAlgo2Trace T)
    (hStop : Algo2Stops T) (hlast : T.dirAt (T.len - 1) = 2) :
    k3JoinE6Minus 4 G := by
  obtain ⟨_, a', ha'_part_raw, ha'_adj, ha'_low, ha'_mov⟩ := hStop
  rw [hlast, swapIdx_two] at ha'_part_raw
  let P_f := T.partAt T.len
  let v_i := P_f.special
  have hP_f : P_f.IsProper := T.properAt T.len le_rfl
  have hv_low : G.IsLowVertex v_i := hP_f.isLowVertex
  obtain ⟨y₁, y₂, y₃, hnodup_y, _, _, hnbr1, hcl1⟩ :=
    partCompSet_clique_of_isProper hG P_f hP_f 1 rfl
  obtain ⟨m, u₃, hnodup_y', hcl_y', hm_part, hu3_part⟩ :=
    extract_clique_pair hnodup_y hnbr1 hcl1 ha'_part_raw ha'_adj
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup_y'
  rcases hnodup_y' with ⟨⟨_, hv_ne_m, hv_ne_u3⟩, ⟨ha'_ne_m, ha'_ne_u3⟩, hm_ne_u3, _⟩
  have hm_ne_a' : m ≠ a' := Ne.symm ha'_ne_m
  have hu3_ne_a' : u₃ ≠ a' := Ne.symm ha'_ne_u3
  have ha'm : G.Adj a' m := hcl_y' (by simp) (by simp) ha'_ne_m
  have ha'u3 : G.Adj a' u₃ := hcl_y' (by simp) (by simp) ha'_ne_u3
  have hnodup_ymu : [v_i, m, u₃].Nodup := by
    simp [v_i, hv_ne_m, hv_ne_u3, hm_ne_u3]
  have hvim : G.Adj v_i m := hcl_y' (by simp [v_i]) (by simp) hv_ne_m
  have hviu3 : G.Adj v_i u₃ := hcl_y' (by simp [v_i]) (by simp) hv_ne_u3
  obtain ⟨k, hk_lt, hk_sp, hk_dir, hk_adj, _, _⟩ :=
    T.exists_special_when_entered_part le_rfl ha'_part_raw ha'_mov
  let a := T.targetAt k
  have hk1_lt : k + 1 < T.len := by
    by_contra hge
    have hkeq : k = T.len - 1 := by omega
    rw [hkeq, hlast] at hk_dir
    exact absurd hk_dir (by decide)
  have hk1_dir : T.dirAt (k + 1) = 2 := by
    have hstep := (hAlgo.2 (k + 1) (Nat.succ_pos k) hk1_lt).1
    rw [Nat.add_sub_cancel, hk_dir, swapIdx_one] at hstep
    exact hstep
  have hk1_sp : (T.partAt (k + 1)).special = a := T.special_succ hk_lt
  have ha_part_f : a ∈ P_f.part 2 := by
    have hst := T.special_enters_part_and_stays hk1_lt T.len hk1_lt le_rfl
    rwa [hk1_sp, hk1_dir] at hst
  have ha_low : G.IsLowVertex a := T.targetLow k hk_lt
  have ha'a : G.Adj a' a := hk_sp ▸ hk_adj
  obtain ⟨_, ham⟩ := algo2_m_never_moves T hAlgo hk_lt hk_dir hm_part
    (hk_sp ▸ hm_ne_a') (hk_sp ▸ ha'm)
  have ha'_comp : a' ∈ P_f.partCompSet 1 \ {v_i} :=
    mem_partCompSet_of_mem_part_adj P_f ha'_part_raw ha'_adj
  let P' := swap233 hG P_f hP_f.isOptimal 1 (partDegree_eq_of_isProper hG P_f hP_f 1) ha'_comp
  have hP' : P'.IsProper := swap233_isProper hG P_f hP_f 1 ha'_comp ha'_low
  have hP'_sp : P'.special = a' := swap233_special _ _ _ _ _ _
  have hv_part' : v_i ∈ P'.part 1 := by
    rw [swap233_part_self]
    exact Set.mem_insert _ _
  have hm_part' : m ∈ P'.part 1 := by
    rw [swap233_part_self]
    exact Set.mem_insert_of_mem _ ⟨hm_part, hm_ne_a'⟩
  have hu3_part' : u₃ ∈ P'.part 1 := by
    rw [swap233_part_self]
    exact Set.mem_insert_of_mem _ ⟨hu3_part, hu3_ne_a'⟩
  have ha_part' : a ∈ P'.part 2 := by
    rw [swap233_part_ne _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 1)]
    exact ha_part_f
  obtain ⟨u₁, u₂, _, _, hu12, _, _, _, _, _, _, hnbr0'⟩ :=
    partCompSet_oddCycle_of_isProper hG P' hP'
  rw [hP'_sp] at hnbr0'
  have hu1_mem0 : u₁ ∈ G.neighborSet a' ∩ P'.part 0 := hnbr0'.symm.subset (by simp)
  have hu2_mem0 : u₂ ∈ G.neighborSet a' ∩ P'.part 0 := hnbr0'.symm.subset (by simp)
  obtain ⟨z₁, z₂, z₃, hnodup_z, _, _, hnbr2', hcl2'⟩ :=
    partCompSet_clique_of_isProper hG P' hP' 2 rfl
  rw [hP'_sp] at hnodup_z hnbr2' hcl2'
  obtain ⟨u₄, u₅, hnodup_z', hcl_z', hu4_part', hu5_part'⟩ :=
    extract_clique_pair hnodup_z hnbr2' hcl2' ha_part' ha'a
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup_z'
  rcases hnodup_z' with ⟨⟨_, ha'_ne_u4, ha'_ne_u5⟩, ⟨ha_ne_u4, ha_ne_u5⟩, hu4_ne_u5, _⟩
  have hnodup_au : [a, u₄, u₅].Nodup := by
    simp [ha_ne_u4, ha_ne_u5, hu4_ne_u5]
  have ha'u4 : G.Adj a' u₄ := hcl_z' (by simp) (by simp) ha'_ne_u4
  have ha'u5 : G.Adj a' u₅ := hcl_z' (by simp) (by simp) ha'_ne_u5
  have hau4 : G.Adj a u₄ := hcl_z' (by simp) (by simp) ha_ne_u4
  have hau5 : G.Adj a u₅ := hcl_z' (by simp) (by simp) ha_ne_u5
  obtain ⟨hav_i, hau3, hviu4, hviu5⟩ :=
    algo2_final_adjacencies hG P' hP'
      hv_part' (hP'_sp ▸ ha'_adj.symm) hv_low
      hm_part' (hP'_sp ▸ ha'm)
      hu3_part' (hP'_sp ▸ ha'u3)
      ha_part' (hP'_sp ▸ ha'a) ha_low
      hu4_part' (hP'_sp ▸ ha'u4)
      hu5_part' (hP'_sp ▸ ha'u5)
      ham
  let f : Fin 3 ⊕ Fin 6 ↪ V :=
    ⟨k3E6Map a' a v_i m u₁ u₂ u₃ u₄ u₅,
      injective_k3E6Map P' hP'_sp hu1_mem0.2 hu2_mem0.2 hu12
        hv_part' hm_part' hu3_part' hnodup_ymu
        ha_part' hu4_part' hu5_part' hnodup_au⟩
  refine k3JoinE6Minus_of_missing_finset (by decide) f minus4MissingFinset
    card_minus4MissingFinset_le ?_
  intro x y hadj hnot
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    dsimp [f, k3E6Map] at hadj hnot ⊢
  all_goals first
    | exact absurd hadj (by decide)
    | exact absurd (by decide) hnot
    | exact ha'a | exact ha'a.symm
    | exact ha'_adj.symm | exact ha'_adj
    | exact hav_i | exact hav_i.symm
    | exact ha'm | exact ha'm.symm
    | exact hu1_mem0.1 | exact hu1_mem0.1.symm
    | exact hu2_mem0.1 | exact hu2_mem0.1.symm
    | exact ha'u3 | exact ha'u3.symm
    | exact ha'u4 | exact ha'u4.symm
    | exact ha'u5 | exact ha'u5.symm
    | exact ham | exact ham.symm
    | exact hau3 | exact hau3.symm
    | exact hau4 | exact hau4.symm
    | exact hau5 | exact hau5.symm
    | exact hvim | exact hvim.symm
    | exact hviu3 | exact hviu3.symm
    | exact hviu4 | exact hviu4.symm
    | exact hviu5 | exact hviu5.symm

/-- Any terminating Algorithm 2 trace yields `(K₃ ∨ E₆)^{-4}` as a subgraph of `G`, using
clique-part symmetry (`SwapTrace.swapClique`) when the last swap entered part `1`. -/
theorem algo2_to_minus4 {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsVertexCritical 9} (T : SwapTrace hG) (hAlgo : IsAlgo2Trace T)
    (hStop : Algo2Stops T) :
    k3JoinE6Minus 4 G := by
  have hprev : T.len - 1 < T.len := Nat.sub_lt hStop.1 Nat.one_pos
  rcases hAlgo.dirAt_eq_one_or_two hprev with h1 | h2
  · refine algo2_to_minus4_of_dirAt_last_eq_two T.swapClique
      (isAlgo2Trace_swapClique_iff.mpr hAlgo) (algo2Stops_swapClique_iff.mpr hStop) ?_
    simp [h1]
  · exact algo2_to_minus4_of_dirAt_last_eq_two T hAlgo hStop h2

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing none of
`F`, `R₂`, and `R₅` contains `(K₃ ∨ E₆)^{-4}` as a subgraph. -/
theorem theorem_minus4strong {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR2 : ¬ ContainsR2 G) (hnotR5 : ¬ ContainsR5 G) :
    k3JoinE6Minus 4 G := by
  obtain ⟨P₀, hP₀⟩ := exists_proper_partition233_of_not_containsF hG hΔ hnotF
  obtain ⟨T, _, hAlgo, hStop⟩ := exists_algo2_termination hG hΔ hnotR2 hnotR5 P₀ hP₀
  exact algo2_to_minus4 T hAlgo hStop

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` containing neither
`F` nor `R₆` contains `(K₃ ∨ E₆)^{-4}` as a subgraph. -/
theorem theorem_minus4cor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) (hnotR6 : ¬ ContainsR6 G) :
    k3JoinE6Minus 4 G :=
  theorem_minus4strong hG hΔ hnotF
    (fun h ↦ hnotR6 (containsR6_of_containsR2 h))
    (fun h ↦ hnotR6 (containsR6_of_containsR5 h))

end Theorem5AndCorollary7

end

end Papers.arxiv_2408_12693
