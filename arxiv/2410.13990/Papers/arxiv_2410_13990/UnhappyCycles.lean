module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva G. Goedhart, Yusuf Gurtas, Pamela E.
   Harris, "A tree approach to the happy function", arXiv:2410.13990v1,
   https://arxiv.org/abs/2410.13990v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2410_13990.HappyFunction

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Unhappy Limit Cycles, Component Graphs, and Parametric Cycle Families

This module formalizes Section 4 of Goedhart, Gurtas, and Harris (*A tree approach to the happy
function*, `arXiv:2410.13990v1`):

1. **Canonical unhappy root cycles (`IsUnhappyRootCycle`,
   `existsUnique_isUnhappyRootCycle_of_isUnhappyNumber`)**: faithful representation of the
   canonical cycle list `[r_0, r_1, ..., r_i]` starting at its base-`10` minimum `r_0` and
   advancing by `r_{j+1} = S_{e,b}(r_j)` back to `r_0 = S_{e,b}(r_i)`, together with existence and
   uniqueness of the canonical root cycle for any `e`-power `b`-unhappy number (`b > 1`).
2. **Infinite and finite unhappy component graphs (`IsUnhappyBasinVertex`, `UnhappyCompVertex`,
   `unhappyCompGraph`, `IsFiniteUnhappyCompVertex`, `FiniteUnhappyCompVertex`,
   `finiteUnhappyCompGraph`, `finiteUnhappyChildrenFinset`)**: the infinite component
   $\mathcal{C}_{e,b}[r_0,\dots,r_i]$ and its $k$-digit pruned finite subgraph
   $\mathcal{C}_{e,b}^k[r_0,\dots,r_i]$, computable `DecidablePred` and `Fintype` instances,
   forward-invariance simplification when $k(b - 1)^e < b^k$, and exact non-cycle child preimage
   counts.
3. **Graph-theoretic structure across cycle lengths (`connected_unhappyCompGraph`,
   `connected_finiteUnhappyCompGraph`, `isTree_unhappyCompGraph_of_length_one`,
   `isTree_finiteUnhappyCompGraph_of_length_one`, `isTree_unhappyCompGraph_of_length_two`,
   `isTree_finiteUnhappyCompGraph_of_length_two`, `isUnicyclic_finiteUnhappyCompGraph`,
   `unhappyCycleWalk`, `finiteUnhappyCycleWalk`)**: connectivity of every component, tree
   structure for cycle lengths `1` and `2` in the simple-graph model, unicyclicity for cycle
   length $\ge 3$, and explicit simple cycle walks traversing `[r_0, ..., r_i]`.
4. **Parametric families and concrete component graphs (`isUnhappyRootCycle_two_three_5`,
   `isUnhappyRootCycle_odd_base`, `isUnhappyRootCycle_one_param`,
   `isUnhappyRootCycle_two_eight_13_26`, `isUnhappyRootCycle_two_cycle_family`,
   `isUnhappyRootCycle_two_eleven_74_100_82`, `isUnhappyRootCycle_two_eleven_5_25_13`,
   `nonlinear_three_cycle_system_iff`, `isUnhappyRootCycle_two_seven_2_4_16_8`)**: odd-base and
   two-parameter fixed-point families, the `b = 5t + 3` two-cycle family, the base-`11` distinct
   `3`-cycles and nonlinear `2`-digit `3`-cycle system, and the base-`7` `4`-cycle.

## Main declarations

* `IsUnhappyRootCycle`, `isUnhappyRootCycle_def`, `IsUnhappyRootCycle.happyLimitCycleSet_eq_of_mem`,
  `existsUnique_isUnhappyRootCycle_of_isUnhappyNumber`.
* `IsUnhappyBasinVertex`, `UnhappyCompVertex`, `unhappyCompGraph`, `IsFiniteUnhappyCompVertex`,
  `FiniteUnhappyCompVertex`, `finiteUnhappyCompGraph`.
* `connected_unhappyCompGraph`, `connected_finiteUnhappyCompGraph`,
  `isTree_unhappyCompGraph_of_length_one`, `isTree_finiteUnhappyCompGraph_of_length_one`,
  `isTree_unhappyCompGraph_of_length_two`, `isTree_finiteUnhappyCompGraph_of_length_two`,
  `isUnicyclic_finiteUnhappyCompGraph`, `unhappyCycleWalk`, `finiteUnhappyCycleWalk`.
* `finiteUnhappyChildrenFinset`, `card_finiteUnhappyChildrenFinset_of_notMem`,
  `card_finiteUnhappyChildrenFinset_add_one_of_mem`.
* `isUnhappyRootCycle_two_three_5`, `isUnhappyRootCycle_odd_base`,
  `isUnhappyRootCycle_one_param`, `isUnhappyRootCycle_two_eight_13_26`,
  `isUnhappyRootCycle_two_cycle_family`, `isUnhappyRootCycle_two_eleven_74_100_82`,
  `isUnhappyRootCycle_two_eleven_5_25_13`, `nonlinear_three_cycle_system_iff`,
  `isUnhappyRootCycle_two_seven_2_4_16_8`.

## Source correspondence

* `arxiv_version.tex`, Section 4 (lines 426–434): `IsUnhappyRootCycle`,
  `existsUnique_isUnhappyRootCycle_of_isUnhappyNumber`, `IsUnhappyBasinVertex`,
  `unhappyCompGraph`, `IsFiniteUnhappyCompVertex`, `finiteUnhappyCompGraph`,
  `finiteUnhappyChildrenFinset`, `card_finiteUnhappyChildrenFinset_of_notMem`, and
  `card_finiteUnhappyChildrenFinset_add_one_of_mem`.
* `arxiv_version.tex`, Section 4.1 (Figure 5, lines 438–455): `isUnhappyRootCycle_two_three_5`,
  `isUnhappyRootCycle_odd_base`, `isTree_unhappyCompGraph_odd_base`,
  `isUnhappyRootCycle_one_param`, `isTree_unhappyCompGraph_one_param`,
  `isUnhappyRootCycle_two_seven_10`, `isTree_finiteUnhappyCompGraph_two_seven_10`,
  `isUnhappyRootCycle_two_seven_25`, and `isTree_finiteUnhappyCompGraph_two_seven_25`.
* `arxiv_version.tex`, Section 4.2 (Figure 6, lines 457–474):
  `isUnhappyRootCycle_two_eight_13_26`, `isTree_finiteUnhappyCompGraph_two_eight_13_26`, and
  `isUnhappyRootCycle_two_cycle_family`.
* `arxiv_version.tex`, Section 4.3 (Figures 7–8, lines 475–515):
  `isUnhappyRootCycle_two_eleven_74_100_82`, `isUnhappyRootCycle_two_eleven_5_25_13`,
  `isUnicyclic_finiteUnhappyCompGraph_two_eleven_74_100_82`,
  `isUnicyclic_finiteUnhappyCompGraph_two_eleven_5_25_13`, `nonlinear_three_cycle_system_iff`,
  `isUnhappyRootCycle_two_seven_2_4_16_8`, and
  `isUnicyclic_finiteUnhappyCompGraph_two_seven_2_4_16_8`.
-/

@[expose] public section

namespace Papers.arxiv_2410_13990

open SimpleGraph

/-! ### 1. Canonical unhappy root cycles `[r_0, r_1, ..., r_i]` -/

/-- A canonical unhappy root cycle `[r_0, r_1, ..., r_i]` for `(e, b)`: a nonempty duplicate-free
list of positive integers not containing `1`, ordered so that `r_0` is the minimum entry,
`r_{j+1} = S_{e,b}(r_j)` for `j + 1 < C.length`, and `r_0 = S_{e,b}(r_i)`. -/
def IsUnhappyRootCycle (e b : ℕ) (C : List ℕ) : Prop :=
  ∃ hne : C ≠ [],
    C.Nodup ∧
      1 ∉ C ∧
      (∀ r ∈ C, 0 < r) ∧
      (∀ j : ℕ, (hj : j + 1 < C.length) →
        C[j + 1] = happyFn e b (C[j]'(Nat.lt_of_succ_lt hj))) ∧
      C[0]'(List.length_pos_of_ne_nil hne) = happyFn e b (C.getLast hne) ∧
      (∀ r ∈ C, C[0]'(List.length_pos_of_ne_nil hne) ≤ r)

/-- Definitional expansion of `IsUnhappyRootCycle`. -/
theorem isUnhappyRootCycle_def (e b : ℕ) (C : List ℕ) :
    IsUnhappyRootCycle e b C ↔
      ∃ hne : C ≠ [],
        C.Nodup ∧
          1 ∉ C ∧
          (∀ r ∈ C, 0 < r) ∧
          (∀ j : ℕ, (hj : j + 1 < C.length) →
            C[j + 1] = happyFn e b (C[j]'(Nat.lt_of_succ_lt hj))) ∧
          C[0]'(List.length_pos_of_ne_nil hne) = happyFn e b (C.getLast hne) ∧
          (∀ r ∈ C, C[0]'(List.length_pos_of_ne_nil hne) ≤ r) :=
  Iff.rfl

private lemma succ_mod_eq_of_pos {L j : ℕ} (hL : 0 < L) :
    (j + 1) % L = if j % L + 1 < L then j % L + 1 else 0 := by
  have hdiv : L * (j / L) + j % L = j := Nat.div_add_mod j L
  have hlt : j % L < L := Nat.mod_lt j hL
  split_ifs with h
  · have hj1 : j + 1 = L * (j / L) + (j % L + 1) := by omega
    rw [hj1, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have hr_last : j % L + 1 = L := by omega
    have hj1 : j + 1 = L * (j / L + 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [hj1, Nat.mul_mod_right]

private lemma getElem_congr_idx' {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma mod_eq_of_nodup_getElem {l : List ℕ} (hnodup : l.Nodup) (hL : 0 < l.length)
    {a b : ℕ} (h : l[a % l.length]'(Nat.mod_lt _ hL) = l[b % l.length]'(Nat.mod_lt _ hL)) :
    a % l.length = b % l.length :=
  Fin.mk.inj (List.nodup_iff_injective_getElem.mp hnodup
    (a₁ := ⟨a % l.length, Nat.mod_lt _ hL⟩) (a₂ := ⟨b % l.length, Nat.mod_lt _ hL⟩) h)

namespace IsUnhappyRootCycle

theorem ne_nil {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) : C ≠ [] := hC.choose
theorem length_pos {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) : 0 < C.length :=
  List.length_pos_of_ne_nil hC.ne_nil
theorem nodup {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) : C.Nodup := hC.choose_spec.1
theorem one_notMem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) : 1 ∉ C :=
  hC.choose_spec.2.1
theorem pos_of_mem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ} (hr : r ∈ C) :
    0 < r := hC.choose_spec.2.2.1 r hr
theorem one_lt_of_mem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ} (hr : r ∈ C) :
    1 < r := by
  have hpos := hC.pos_of_mem hr; have hne1 : r ≠ 1 := fun h1 ↦ hC.one_notMem (h1 ▸ hr); omega
theorem getElem_succ {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {j : ℕ}
    (hj : j + 1 < C.length) : C[j + 1] = happyFn e b (C[j]'(Nat.lt_of_succ_lt hj)) :=
  hC.choose_spec.2.2.2.1 j hj
theorem getElem_zero_eq_happyFn_getLast {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) :
    C[0]'hC.length_pos = happyFn e b (C.getLast hC.ne_nil) := hC.choose_spec.2.2.2.2.1
theorem head_le {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ} (hr : r ∈ C) :
    C[0]'hC.length_pos ≤ r := hC.choose_spec.2.2.2.2.2 r hr
/-- Every step along a canonical root cycle stays in the cycle, wrapping around at the end. -/
theorem getElem_mod_succ {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) (j : ℕ) :
    C[(j + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) =
      happyFn e b (C[j % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
  have hL : 0 < C.length := hC.length_pos
  have hr : j % C.length < C.length := Nat.mod_lt j hL
  have hmod := succ_mod_eq_of_pos hL (j := j)
  split_ifs at hmod with hlt
  · rw [getElem_congr_idx' (Nat.mod_lt _ hL) hlt hmod]; exact hC.getElem_succ hlt
  · have hr_last : j % C.length = C.length - 1 := by omega
    have hgetLast : C.getLast hC.ne_nil = C[j % C.length]'hr := by
      rw [List.getLast_eq_getElem]; exact getElem_congr_idx' (by omega) hr hr_last.symm
    rw [getElem_congr_idx' (Nat.mod_lt _ hL) hL hmod, ← hgetLast]
    exact hC.getElem_zero_eq_happyFn_getLast
/-- Stepping along the cycle starting from index `0` equals iterating `happyFn e b` modulo
`C.length`. -/
theorem iterate_getElem_zero {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) (k : ℕ) :
    (happyFn e b)^[k] (C[0]'hC.length_pos) = C[k % C.length]'(Nat.mod_lt _ hC.length_pos) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hC.getElem_mod_succ k]
/-- For every `j < C.length`, `C[j]` equals `(happyFn e b)^[j] C[0]`. -/
theorem getElem_eq_iterate_zero {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {j : ℕ}
    (hj : j < C.length) : C[j] = (happyFn e b)^[j] (C[0]'hC.length_pos) := by
  rw [hC.iterate_getElem_zero j]
  exact getElem_congr_idx' hj (Nat.mod_lt _ hC.length_pos) (Nat.mod_eq_of_lt hj).symm
/-- A canonical root cycle is closed under `happyFn e b`. -/
theorem happyFn_mem_of_mem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ}
    (hr : r ∈ C) : happyFn e b r ∈ C := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hstep := hC.getElem_mod_succ j
  rw [getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) hj (Nat.mod_eq_of_lt hj)] at hstep
  rw [← hstep]; exact List.getElem_mem _
/-- Every member of a canonical root cycle has a predecessor in the cycle under `happyFn e b`. -/
theorem exists_mem_happyFn_eq {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ}
    (hr : r ∈ C) : ∃ s ∈ C, happyFn e b s = r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ⟨C.getLast hC.ne_nil, List.getLast_mem hC.ne_nil, hC.getElem_zero_eq_happyFn_getLast.symm⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    exact ⟨C[m]'(by omega), List.getElem_mem _, (hC.getElem_succ hj).symm⟩
/-- Every element of a canonical root cycle is a nontrivial periodic point of `S_{e,b}` of period
`C.length`. -/
theorem iterate_length_eq_self {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C) {r : ℕ}
    (hr : r ∈ C) : (happyFn e b)^[C.length] r = r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rw [hC.getElem_eq_iterate_zero hj, ← Function.iterate_add_apply,
    hC.iterate_getElem_zero (C.length + j), ← hC.getElem_eq_iterate_zero hj]
  exact getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) hj
    (by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj])
/-- Every member of a canonical root cycle is a nontrivial periodic point `IsPeriodicHappyPoint`. -/
theorem isPeriodicHappyPoint_of_mem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    {r : ℕ} (hr : r ∈ C) : IsPeriodicHappyPoint e b r :=
  ⟨hC.one_lt_of_mem hr, C.length, hC.length_pos, hC.iterate_length_eq_self hr⟩
/-- Every member of a canonical root cycle is an unhappy number when `b > 1`. -/
theorem isUnhappyNumber_of_mem {e b : ℕ} (hb : 1 < b) {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    {r : ℕ} (hr : r ∈ C) : IsUnhappyNumber e b r :=
  (hC.isPeriodicHappyPoint_of_mem hr).isUnhappyNumber hb

/-- For `b > 1`, every member of a canonical root cycle `C` has `happyLimitCycleSet e b r` equal to
`{x | x ∈ C}`. -/
theorem happyLimitCycleSet_eq_of_mem {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {r : ℕ} (hr : r ∈ C) :
    {x : ℕ | x ∈ C} = happyLimitCycleSet e b r := by
  have hr_mem : r ∈ happyLimitCycleSet e b r :=
    (self_mem_happyLimitCycleSet_iff e b r).mpr (hC.isPeriodicHappyPoint_of_mem hr)
  rw [happyLimitCycleSet_eq_range_of_mem hb hr_mem]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rcases le_or_gt j k with hjk | hkj
    · refine ⟨k - j, ?_⟩
      rw [hC.getElem_eq_iterate_zero hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk,
        ← hC.getElem_eq_iterate_zero hk]
    · refine ⟨C.length + k - j, ?_⟩
      rw [hC.getElem_eq_iterate_zero hj, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : j ≤ C.length + k), hC.iterate_getElem_zero (C.length + k)]
      exact getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) hk
        (by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk])
  · rintro ⟨l, rfl⟩
    rw [hC.getElem_eq_iterate_zero hj, ← Function.iterate_add_apply,
      hC.iterate_getElem_zero (l + j)]
    exact List.getElem_mem _

/-- Every periodic cycle `[r_0, ..., r_{L-1}]` has minimal period `C.length` at every member. -/
theorem iterate_ne_self_of_lt_length {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    {r : ℕ} (hr : r ∈ C) {p : ℕ} (hp0 : 0 < p) (hp : p < C.length) :
    (happyFn e b)^[p] r ≠ r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rw [hC.getElem_eq_iterate_zero hj, ← Function.iterate_add_apply,
    hC.iterate_getElem_zero (p + j), hC.iterate_getElem_zero j]
  intro heq
  have hmod_eq := mod_eq_of_nodup_getElem hC.nodup hC.length_pos heq
  rw [Nat.mod_eq_of_lt hj] at hmod_eq
  rcases Nat.lt_or_ge (p + j) C.length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod_eq; omega
  · have hlt2 : p + j - C.length < C.length := by omega
    have hmod2 : (p + j) % C.length = p + j - C.length := by
      conv_lhs => rw [show p + j = C.length + (p + j - C.length) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod2] at hmod_eq; omega

end IsUnhappyRootCycle

/-- **Existence and uniqueness of the canonical root cycle**: for any base `b > 1` and any
`e`-power `b`-unhappy number `n`, there exists a unique canonical root cycle `C` whose members are
precisely `happyLimitCycleSet e b n`. -/
theorem existsUnique_isUnhappyRootCycle_of_isUnhappyNumber {e b n : ℕ} (hb : 1 < b)
    (hn : IsUnhappyNumber e b n) :
    ∃! C : List ℕ, IsUnhappyRootCycle e b C ∧ {x : ℕ | x ∈ C} = happyLimitCycleSet e b n := by
  have hne : (happyLimitCycleSet e b n).Nonempty := happyLimitCycleSet_nonempty hb hn
  set S := happyLimitCycleSet e b n
  set r₀ := sInf S
  have hr₀_mem : r₀ ∈ S := Nat.sInf_mem hne
  have hr₀_le : ∀ x ∈ S, r₀ ≤ x := fun _ hx ↦ Nat.sInf_le hx
  let P : Set ℕ := {p : ℕ | 0 < p ∧ (happyFn e b)^[p] r₀ = r₀}
  have hP_ne : P.Nonempty := by obtain ⟨_, p, hp0, hp⟩ := hr₀_mem.1; exact ⟨p, hp0, hp⟩
  set L := sInf P
  have hL_mem : L ∈ P := Nat.sInf_mem hP_ne
  have hL_pos : 0 < L := hL_mem.1
  have hL_iter : (happyFn e b)^[L] r₀ = r₀ := hL_mem.2
  have hL_min : ∀ p, 0 < p → (happyFn e b)^[p] r₀ = r₀ → L ≤ p :=
    fun _ hp0 hp ↦ Nat.sInf_le ⟨hp0, hp⟩
  let C : List ℕ := List.ofFn fun j : Fin L ↦ (happyFn e b)^[j.1] r₀
  have hC_len : C.length = L := List.length_ofFn
  have hC_get : ∀ j : ℕ, (hj : j < L) →
      C[j]'(by rw [hC_len]; exact hj) = (happyFn e b)^[j] r₀ := fun j hj ↦ by simp [C]
  have hC_mem_iff : ∀ x : ℕ, x ∈ C ↔ x ∈ S := by
    intro x
    have hS_range : S = Set.range fun l ↦ (happyFn e b)^[l] r₀ :=
      happyLimitCycleSet_eq_range_of_mem hb hr₀_mem
    rw [hS_range]; simp only [C, List.mem_ofFn, Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, hj⟩, fun ⟨l, hl⟩ ↦ ⟨⟨l % L, Nat.mod_lt l hL_pos⟩, ?_⟩⟩
    have hmul : ∀ q : ℕ, (happyFn e b)^[L * q + l % L] r₀ = (happyFn e b)^[l % L] r₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, hL_iter, ih]
    rw [← hl, ← hmul (l / L), Nat.div_add_mod]
  have hC_nodup : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i₁ i₂ heq
    have hi₁ : i₁.1 < L := hC_len ▸ i₁.2; have hi₂ : i₂.1 < L := hC_len ▸ i₂.2
    dsimp only at heq; rw [hC_get i₁.1 hi₁, hC_get i₂.1 hi₂] at heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | hval | hgt
    · have hper : (happyFn e b)^[L - (i₂.1 - i₁.1)] r₀ = r₀ := by
        rw [show L - (i₂.1 - i₁.1) = L - i₂.1 + i₁.1 by omega, Function.iterate_add_apply, heq,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hi₂.le, hL_iter]
      have := hL_min _ (by omega) hper; omega
    · exact Fin.ext hval
    · have hper : (happyFn e b)^[L - (i₁.1 - i₂.1)] r₀ = r₀ := by
        rw [show L - (i₁.1 - i₂.1) = L - i₁.1 + i₂.1 by omega, Function.iterate_add_apply, ← heq,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hi₁.le, hL_iter]
      have := hL_min _ (by omega) hper; omega
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC_cycle : IsUnhappyRootCycle e b C := by
    refine ⟨hC_ne, hC_nodup, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC_mem_iff]; exact one_notMem_happyLimitCycleSet e b n
    · intro r hr; rw [hC_mem_iff] at hr; exact hr.1.pos
    · intro j hj
      rw [hC_get (j + 1) (hC_len ▸ hj), hC_get j (by omega), Function.iterate_succ_apply']
    · have hget0 : C[0]'(by omega) = r₀ := by simpa using hC_get 0 hL_pos
      have hlast : C.getLast hC_ne = (happyFn e b)^[L - 1] r₀ := by
        rw [List.getLast_eq_getElem]; convert hC_get (L - 1) (by omega) using 2; omega
      have hsucc : (L - 1).succ = L := by omega
      rw [hget0, hlast, ← Function.iterate_succ_apply' (happyFn e b) (L - 1) r₀, hsucc, hL_iter]
    · intro r hr; rw [hC_mem_iff] at hr
      have hget0 : C[0]'(by omega) = r₀ := by simpa using hC_get 0 hL_pos
      rw [hget0]; exact hr₀_le r hr
  refine ⟨C, ⟨hC_cycle, Set.ext hC_mem_iff⟩, ?_⟩
  rintro D ⟨hD_cycle, hD_set⟩
  have hD_min : D[0]'hD_cycle.length_pos = r₀ := by
    apply le_antisymm
    · exact hD_cycle.head_le (by change r₀ ∈ {x : ℕ | x ∈ D}; rw [hD_set]; exact hr₀_mem)
    · exact hr₀_le _ (by rw [← hD_set]; exact List.getElem_mem _)
  have hD_len : D.length = L := by
    apply le_antisymm
    · by_contra! hgt
      have hL_in_D : (happyFn e b)^[L] (D[0]'hD_cycle.length_pos) = D[L]'hgt := by
        rw [← hD_cycle.getElem_eq_iterate_zero hgt]
      rw [hD_min, hL_iter] at hL_in_D
      have hfin : (⟨0, hD_cycle.length_pos⟩ : Fin D.length) = ⟨L, hgt⟩ :=
        List.nodup_iff_injective_getElem.mp hD_cycle.nodup
          (by dsimp only; rw [hD_min, hL_in_D])
      have h0L : 0 = L := Fin.mk.inj hfin
      omega
    · apply hL_min D.length hD_cycle.length_pos; rw [← hD_min]
      exact hD_cycle.iterate_length_eq_self (List.getElem_mem _)
  refine List.ext_getElem (by omega) fun j hjD hjC ↦ ?_
  rw [hD_cycle.getElem_eq_iterate_zero hjD, hD_min, hC_get j (by omega)]

/-! ### 2. Infinite and finite unhappy component graphs `C_{e,b}[C]` and `C_{e,b}^k[C]` -/

/-- A positive integer `n` belongs to the component graph $\mathcal{C}_{e,b}[C]$ if some
forward iterate of `n` under `S_{e,b}` enters `C`. -/
def IsUnhappyBasinVertex (e b : ℕ) (C : List ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ l : ℕ, (happyFn e b)^[l] n ∈ C

/-- Definitional expansion of `IsUnhappyBasinVertex`. -/
theorem isUnhappyBasinVertex_def (e b : ℕ) (C : List ℕ) (n : ℕ) :
    IsUnhappyBasinVertex e b C n ↔ 0 < n ∧ ∃ l : ℕ, (happyFn e b)^[l] n ∈ C := Iff.rfl

theorem IsUnhappyBasinVertex.pos {e b : ℕ} {C : List ℕ} {n : ℕ} (h : IsUnhappyBasinVertex e b C n) :
    0 < n := h.1

theorem isUnhappyBasinVertex_of_mem {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    {r : ℕ} (hr : r ∈ C) : IsUnhappyBasinVertex e b C r :=
  ⟨hC.pos_of_mem hr, 0, by simpa using hr⟩

theorem IsUnhappyBasinVertex.happyFn {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) :
    IsUnhappyBasinVertex e b C (Papers.arxiv_2410_13990.happyFn e b n) := by
  refine ⟨happyFn_pos e hb hn.pos, ?_⟩
  obtain ⟨_, l, hl⟩ := hn
  rcases l with _ | l
  · exact ⟨0, hC.happyFn_mem_of_mem (by simpa using hl)⟩
  · exact ⟨l, by simpa [Function.iterate_succ_apply] using hl⟩

theorem isUnhappyBasinVertex_happyFn_iff {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : 0 < n) :
    IsUnhappyBasinVertex e b C (happyFn e b n) ↔ IsUnhappyBasinVertex e b C n :=
  ⟨fun ⟨_, l, hl⟩ ↦ ⟨hn, l + 1, by simpa [Function.iterate_succ_apply] using hl⟩,
   fun h ↦ h.happyFn hb hC⟩

theorem isUnhappyBasinVertex_iterate_iff {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : 0 < n) (l : ℕ) :
    IsUnhappyBasinVertex e b C ((happyFn e b)^[l] n) ↔ IsUnhappyBasinVertex e b C n := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',
      isUnhappyBasinVertex_happyFn_iff hb hC (happyFn_iterate_pos e hb hn l), ih]

/-- For `b > 1` and a canonical root cycle `C`, `IsUnhappyBasinVertex e b C n` holds if and only
if `n` is unhappy and its limit cycle set equals `{x | x ∈ C}`. -/
theorem isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet {e b : ℕ} (hb : 1 < b)
    {C : List ℕ} (hC : IsUnhappyRootCycle e b C) (n : ℕ) :
    IsUnhappyBasinVertex e b C n ↔
      IsUnhappyNumber e b n ∧ happyLimitCycleSet e b n = {x : ℕ | x ∈ C} := by
  constructor
  · rintro ⟨hn0, l, hl⟩
    refine ⟨(isUnhappyNumber_iterate_iff hb hn0 l).mp (hC.isUnhappyNumber_of_mem hb hl), ?_⟩
    rw [← happyLimitCycleSet_iterate e b n l]
    exact (hC.happyLimitCycleSet_eq_of_mem hb hl).symm
  · rintro ⟨hn_unh, hcyc⟩
    obtain ⟨r, hr_mem⟩ := happyLimitCycleSet_nonempty hb hn_unh
    have hr_in_C : r ∈ C := by change r ∈ {x : ℕ | x ∈ C}; rw [← hcyc]; exact hr_mem
    obtain ⟨_, l, hl⟩ := hr_mem
    exact ⟨hn_unh.pos, l, hl ▸ hr_in_C⟩

/-- For `b > 1` and a canonical root cycle `C`, every basin vertex `n` has `unhappyHeight e b n`
equal to the least iterate landing in `C`. -/
theorem unhappyHeight_eq_sInf_mem {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) :
    unhappyHeight e b n = sInf {l : ℕ | (happyFn e b)^[l] n ∈ C} := by
  obtain ⟨_, hcyc⟩ := (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  rw [unhappyHeight_def, hcyc]; rfl

/-- For `b > 1` and a canonical root cycle `C`, iterating `S_{e,b}` on a basin vertex `n`
precisely `unhappyHeight e b n` times lands in `C`. -/
theorem iterate_unhappyHeight_mem_cycle {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) :
    (happyFn e b)^[unhappyHeight e b n] n ∈ C := by
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  have hmem := iterate_unhappyHeight_mem_limitCycle hb hn_unh
  rwa [hcyc] at hmem

/-- For `b > 1` and a canonical root cycle `C`, any iterate before `unhappyHeight e b n` lies
outside `C`. -/
theorem iterate_notMem_cycle_of_lt_unhappyHeight {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n) {l : ℕ}
    (hl : l < unhappyHeight e b n) : (happyFn e b)^[l] n ∉ C := by
  obtain ⟨_, hcyc⟩ := (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  have hnot := iterate_notMem_of_lt_unhappyHeight hl
  rwa [hcyc] at hnot

/-- The vertex type of the infinite unhappy component graph $\mathcal{C}_{e,b}[C]$. -/
abbrev UnhappyCompVertex (e b : ℕ) (C : List ℕ) : Type :=
  {n : ℕ // IsUnhappyBasinVertex e b C n}

/-- The infinite unhappy component graph $\mathcal{C}_{e,b}[C]$, where two distinct vertices are
adjacent if and only if one maps to the other under $S_{e,b}$. -/
def unhappyCompGraph (e b : ℕ) (C : List ℕ) : SimpleGraph (UnhappyCompVertex e b C) where
  Adj u v := u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `unhappyCompGraph`. -/
theorem unhappyCompGraph_adj_def (e b : ℕ) (C : List ℕ) (u v : UnhappyCompVertex e b C) :
    (unhappyCompGraph e b C).Adj u v ↔
      u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) := Iff.rfl

@[simp, grind =]
theorem unhappyCompGraph_adj (e b : ℕ) (C : List ℕ) (u v : UnhappyCompVertex e b C) :
    (unhappyCompGraph e b C).Adj u v ↔
      u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) := Iff.rfl

instance instDecidableRelUnhappyCompGraphAdj (e b : ℕ) (C : List ℕ) :
    DecidableRel (unhappyCompGraph e b C).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)))

/-- A positive integer `n` belongs to the finite $k$-digit pruned unhappy component graph
$\mathcal{C}_{e,b}^k[C]$ if it lies in the basin of `C` and every iterate along its path up to
entering `C` has at most $k$ base-$b$ digits (i.e. is strictly less than $b^k$). -/
def IsFiniteUnhappyCompVertex (e b k : ℕ) (C : List ℕ) (n : ℕ) : Prop :=
  IsUnhappyBasinVertex e b C n ∧ ∀ j ≤ unhappyHeight e b n, (happyFn e b)^[j] n < b ^ k

/-- Definitional expansion of `IsFiniteUnhappyCompVertex`. -/
theorem isFiniteUnhappyCompVertex_def (e b k : ℕ) (C : List ℕ) (n : ℕ) :
    IsFiniteUnhappyCompVertex e b k C n ↔
      IsUnhappyBasinVertex e b C n ∧ ∀ j ≤ unhappyHeight e b n, (happyFn e b)^[j] n < b ^ k :=
  Iff.rfl

theorem IsFiniteUnhappyCompVertex.basin {e b k : ℕ} {C : List ℕ} {n : ℕ}
    (h : IsFiniteUnhappyCompVertex e b k C n) : IsUnhappyBasinVertex e b C n := h.1

theorem IsFiniteUnhappyCompVertex.pos {e b k : ℕ} {C : List ℕ} {n : ℕ}
    (h : IsFiniteUnhappyCompVertex e b k C n) : 0 < n := h.1.pos

theorem IsFiniteUnhappyCompVertex.lt_pow {e b k : ℕ} {C : List ℕ} {n : ℕ}
    (h : IsFiniteUnhappyCompVertex e b k C n) : n < b ^ k := by simpa using h.2 0 (Nat.zero_le _)

private lemma one_lt_base_and_pos_of_pos_of_lt_pow {b k n : ℕ} (hn0 : 0 < n) (hnk : n < b ^ k) :
    1 < b ∧ 0 < k := by
  have h1 : 1 < b ^ k := by omega
  have hk0 : 0 < k := by rcases eq_or_ne k 0 with rfl | hk <;> [simp at h1; omega]
  have hb1 : 1 < b := by
    rcases b with _ | _ | b
    · rw [zero_pow hk0.ne'] at h1; omega
    · simp at h1
    · omega
  exact ⟨hb1, hk0⟩

private lemma iterate_ne_of_lt_le_unhappyHeight {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} (hn : IsUnhappyBasinVertex e b C n)
    {i₁ i₂ : ℕ} (hlt : i₁ < i₂) (hi₂ : i₂ ≤ unhappyHeight e b n) :
    (happyFn e b)^[i₁] n ≠ (happyFn e b)^[i₂] n := by
  intro heq
  obtain ⟨hn_unh, _⟩ := (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  have hi₁_not := iterate_notMem_of_lt_unhappyHeight (lt_of_lt_of_le hlt hi₂)
  have hx_unh : IsUnhappyNumber e b ((happyFn e b)^[i₁] n) :=
    (isUnhappyNumber_iterate_iff hb hn_unh.pos i₁).mpr hn_unh
  have hx_per : IsPeriodicHappyPoint e b ((happyFn e b)^[i₁] n) :=
    ⟨hx_unh.one_lt hb, i₂ - i₁, by omega, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]⟩
  exact hi₁_not ⟨hx_per, i₁, rfl⟩

/-- Bounded-quantifier characterization of `IsFiniteUnhappyCompVertex` for a canonical root
cycle `C`: every iterate up to the minimal index `m ≤ b^k` landing in `C` is `< b^k` (and
`1 < b`). -/
theorem isFiniteUnhappyCompVertex_iff_exists_le_pow {e b k : ℕ} {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (n : ℕ) :
    IsFiniteUnhappyCompVertex e b k C n ↔
      1 < b ∧ 0 < n ∧ ∃ m ≤ b ^ k,
        (happyFn e b)^[m] n ∈ C ∧
        (∀ l < m, (happyFn e b)^[l] n ∉ C) ∧
        ∀ j ≤ m, (happyFn e b)^[j] n < b ^ k := by
  constructor
  · intro h
    obtain ⟨hb, _⟩ := one_lt_base_and_pos_of_pos_of_lt_pow h.pos h.lt_pow
    let m := unhappyHeight e b n
    have hm_le : m ≤ b ^ k := by
      let f : Fin (m + 1) → Fin (b ^ k) := fun i ↦
        ⟨(happyFn e b)^[i.1] n, h.2 i.1 (Nat.lt_succ_iff.mp i.2)⟩
      have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
        have hval : (happyFn e b)^[i₁.1] n = (happyFn e b)^[i₂.1] n := congrArg Fin.val heq
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq_val | hgt
        · exact absurd hval (iterate_ne_of_lt_le_unhappyHeight hb hC h.1 hlt
            (Nat.lt_succ_iff.mp i₂.2))
        · exact Fin.ext heq_val
        · exact absurd hval.symm (iterate_ne_of_lt_le_unhappyHeight hb hC h.1 hgt
            (Nat.lt_succ_iff.mp i₁.2))
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard; omega
    exact ⟨hb, h.pos, m, hm_le, iterate_unhappyHeight_mem_cycle hb hC h.1,
      fun l hl ↦ iterate_notMem_cycle_of_lt_unhappyHeight hb hC h.1 hl, h.2⟩
  · rintro ⟨hb, hn0, m, _, hmC, hm_min, hall⟩
    have hn_basin : IsUnhappyBasinVertex e b C n := ⟨hn0, m, hmC⟩
    have hht : unhappyHeight e b n = m := by
      obtain ⟨hn_unh, hcyc⟩ :=
        (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn_basin
      refine (unhappyHeight_eq_iff hb hn_unh).mpr ⟨?_, fun l hl ↦ ?_⟩
      · rw [hcyc]; exact hmC
      · rw [hcyc]; exact hm_min l hl
    exact ⟨hn_basin, fun j hj ↦ hall j (hht ▸ hj)⟩

/-- Whenever `k * (b - 1)^e < b^k` (`b > 1`), `{1, ..., b^k - 1}` is closed under `S_{e,b}`, so
`IsFiniteUnhappyCompVertex e b k C n` simplifies to `IsUnhappyBasinVertex e b C n ∧ n < b^k`. -/
theorem isFiniteUnhappyCompVertex_iff_lt_pow {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hk_closed : k * (b - 1) ^ e < b ^ k) (n : ℕ) :
    IsFiniteUnhappyCompVertex e b k C n ↔ IsUnhappyBasinVertex e b C n ∧ n < b ^ k := by
  refine ⟨fun h ↦ ⟨h.1, h.lt_pow⟩, fun ⟨hn, hnk⟩ ↦ ⟨hn, fun j _ ↦ ?_⟩⟩
  clear ‹j ≤ unhappyHeight e b n›
  induction j with
  | zero => simpa using hnk
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt (happyFn_le_mul_pred_pow_of_lt_pow hb ih) hk_closed

/-- For `b > 1` and a canonical root cycle `C`, every member of `C` below `b^k` belongs to
`IsFiniteUnhappyCompVertex e b k C`. -/
theorem isFiniteUnhappyCompVertex_of_mem {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) {r : ℕ} (hr : r ∈ C) :
    IsFiniteUnhappyCompVertex e b k C r := by
  have hr_basin := isUnhappyBasinVertex_of_mem hC hr
  obtain ⟨hr_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC r).mp hr_basin
  have hht : unhappyHeight e b r = 0 :=
    (unhappyHeight_eq_zero_iff hb hr_unh).mpr (by rw [hcyc]; exact hr)
  refine ⟨hr_basin, fun j hj ↦ ?_⟩
  rw [hht] at hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simpa using hCk r hr

/-- For `b > 1` and a canonical root cycle `C` with all cycle elements `< b^k`,
`IsFiniteUnhappyCompVertex e b k C` is closed under `S_{e,b}`. -/
theorem IsFiniteUnhappyCompVertex.happyFn {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) {n : ℕ}
    (h : IsFiniteUnhappyCompVertex e b k C n) :
    IsFiniteUnhappyCompVertex e b k C (Papers.arxiv_2410_13990.happyFn e b n) := by
  have hfn_basin := h.1.happyFn hb hC
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp h.1
  by_cases hnC : n ∈ C
  · exact isFiniteUnhappyCompVertex_of_mem hb hC hCk (hC.happyFn_mem_of_mem hnC)
  · have hht : unhappyHeight e b n =
        unhappyHeight e b (Papers.arxiv_2410_13990.happyFn e b n) + 1 :=
      unhappyHeight_eq_succ hb hn_unh (by rwa [hcyc])
    refine ⟨hfn_basin, fun j hj ↦ ?_⟩
    simpa [Function.iterate_succ_apply] using h.2 (j + 1) (by omega)

/-- If `0 < n < b^k` and `S_{e,b}(n)` lies in `IsFiniteUnhappyCompVertex e b k C`, then `n` also
lies in `IsFiniteUnhappyCompVertex e b k C` (`b > 1`, `C` a canonical root cycle). -/
theorem isFiniteUnhappyCompVertex_of_happyFn {e b k n : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hn0 : 0 < n) (hnk : n < b ^ k)
    (hp : IsFiniteUnhappyCompVertex e b k C (happyFn e b n)) :
    IsFiniteUnhappyCompVertex e b k C n := by
  have hn_basin := (isUnhappyBasinVertex_happyFn_iff hb hC hn0).mp hp.1
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn_basin
  by_cases hnC : n ∈ C
  · have hht : unhappyHeight e b n = 0 :=
      (unhappyHeight_eq_zero_iff hb hn_unh).mpr (by rw [hcyc]; exact hnC)
    refine ⟨hn_basin, fun j hj ↦ ?_⟩
    rw [hht] at hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simpa using hnk
  · have hht : unhappyHeight e b n = unhappyHeight e b (happyFn e b n) + 1 :=
      unhappyHeight_eq_succ hb hn_unh (by rwa [hcyc])
    refine ⟨hn_basin, fun j hj ↦ ?_⟩
    rcases j with _ | j
    · simpa using hnk
    · rw [Function.iterate_succ_apply]; exact hp.2 j (by omega)

/-- The vertex type of the finite $k$-digit pruned unhappy component graph
$\mathcal{C}_{e,b}^k[C]$. -/
abbrev FiniteUnhappyCompVertex (e b k : ℕ) (C : List ℕ) : Type :=
  {n : ℕ // IsFiniteUnhappyCompVertex e b k C n}

/-- Every vertex in `FiniteUnhappyCompVertex e b k C` is strictly less than `b^k`, so the type
is unconditionally finite (`Fintype`). -/
noncomputable instance instFintypeFiniteUnhappyCompVertex (e b k : ℕ) (C : List ℕ) :
    Fintype (FiniteUnhappyCompVertex e b k C) :=
  Fintype.ofInjective (fun v : FiniteUnhappyCompVertex e b k C ↦ (⟨v.1, v.2.lt_pow⟩ : Fin (b ^ k)))
    (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h))

/-- Membership in `IsFiniteUnhappyCompVertex e b k C` is computably decidable whenever `C` is a
canonical root cycle. -/
@[instance_reducible]
def decidablePredIsFiniteUnhappyCompVertex {e b k : ℕ} {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) :
    DecidablePred (IsFiniteUnhappyCompVertex e b k C) := fun n ↦
  decidable_of_iff'
    (1 < b ∧ 0 < n ∧ ∃ m ∈ Finset.Iic (b ^ k),
      (happyFn e b)^[m] n ∈ C ∧
      (∀ l ∈ Finset.range m, (happyFn e b)^[l] n ∉ C) ∧
      ∀ j ∈ Finset.Iic m, (happyFn e b)^[j] n < b ^ k)
    (by
      rw [isFiniteUnhappyCompVertex_iff_exists_le_pow hC]
      simp [Finset.mem_Iic, Finset.mem_range])

/-- The computable finite set of natural numbers belonging to $\mathcal{C}_{e,b}^k[C]$ when
`hC : IsUnhappyRootCycle e b C`. -/
def finiteUnhappyCompVertexFinset (e b k : ℕ) {C : List ℕ} (hC : IsUnhappyRootCycle e b C) :
    Finset ℕ :=
  let _ : DecidablePred (IsFiniteUnhappyCompVertex e b k C) :=
    decidablePredIsFiniteUnhappyCompVertex hC
  (Finset.Ico 1 (b ^ k)).filter (IsFiniteUnhappyCompVertex e b k C)

theorem mem_finiteUnhappyCompVertexFinset {e b k : ℕ} {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {n : ℕ} :
    n ∈ finiteUnhappyCompVertexFinset e b k hC ↔ IsFiniteUnhappyCompVertex e b k C n := by
  let _ : DecidablePred (IsFiniteUnhappyCompVertex e b k C) :=
    decidablePredIsFiniteUnhappyCompVertex hC
  change n ∈ (Finset.Ico 1 (b ^ k)).filter (IsFiniteUnhappyCompVertex e b k C) ↔ _
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.pos, h.lt_pow⟩, h⟩⟩

/-- The finite $k$-digit pruned unhappy component graph $\mathcal{C}_{e,b}^k[C]$, induced on
`FiniteUnhappyCompVertex e b k C`. -/
def finiteUnhappyCompGraph (e b k : ℕ) (C : List ℕ) :
    SimpleGraph (FiniteUnhappyCompVertex e b k C) where
  Adj u v := u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `finiteUnhappyCompGraph`. -/
theorem finiteUnhappyCompGraph_adj_def (e b k : ℕ) (C : List ℕ)
    (u v : FiniteUnhappyCompVertex e b k C) :
    (finiteUnhappyCompGraph e b k C).Adj u v ↔
      u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) := Iff.rfl

@[simp, grind =]
theorem finiteUnhappyCompGraph_adj (e b k : ℕ) (C : List ℕ)
    (u v : FiniteUnhappyCompVertex e b k C) :
    (finiteUnhappyCompGraph e b k C).Adj u v ↔
      u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1) := Iff.rfl

instance instDecidableRelFiniteUnhappyCompGraphAdj (e b k : ℕ) (C : List ℕ) :
    DecidableRel (finiteUnhappyCompGraph e b k C).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (happyFn e b u.1 = v.1 ∨ happyFn e b v.1 = u.1)))

/-- Canonical induced-subgraph embedding of $\mathcal{C}_{e,b}^k[C]$ into $\mathcal{C}_{e,b}[C]$. -/
def finiteUnhappyCompEmbedding (e b k : ℕ) (C : List ℕ) :
    finiteUnhappyCompGraph e b k C ↪g unhappyCompGraph e b C where
  toFun v := (⟨v.1, v.2.1⟩ : UnhappyCompVertex e b C)
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' {u v} := by
    simp only [unhappyCompGraph_adj, finiteUnhappyCompGraph_adj, ne_eq, Subtype.ext_iff]; rfl

@[simp, grind =]
theorem val_finiteUnhappyCompEmbedding (e b k : ℕ) (C : List ℕ)
    (v : FiniteUnhappyCompVertex e b k C) :
    (finiteUnhappyCompEmbedding e b k C v).1 = v.1 := rfl

/-! ### 3. Connectivity, trees for lengths 1–2, unicyclicity for length ≥ 3, and cycle walks -/

private lemma basinReachable_general {V : Type*} {e b : ℕ} (G : SimpleGraph V) (C : List ℕ)
    (val : V → ℕ) (step : V → V)
    (hstep_val : ∀ v, val (step v) = happyFn e b (val v))
    (hadj : ∀ v, v ≠ step v → G.Adj v (step v))
    (vert_of_mem : ∀ {r}, r ∈ C → V)
    (hvert_val : ∀ {r} (hr : r ∈ C), val (vert_of_mem hr) = r)
    (hinj : Function.Injective val) :
    ∀ (m : ℕ) (v : V) (hm : (happyFn e b)^[m] (val v) ∈ C),
      G.Reachable v (vert_of_mem hm)
  | 0, v, hm =>
    have heq : v = vert_of_mem hm := hinj (hvert_val hm).symm
    heq ▸ Reachable.refl v
  | m + 1, v, hm => by
    have hm' : (happyFn e b)^[m] (val (step v)) ∈ C := by
      rw [hstep_val, ← Function.iterate_succ_apply]; exact hm
    have h1 : G.Reachable v (step v) := by
      by_cases hvs : v = step v
      · exact hvs ▸ Reachable.refl v
      · exact Adj.reachable (hadj v hvs)
    have h2 := basinReachable_general G C val step hstep_val hadj vert_of_mem hvert_val hinj m
      (step v) hm'
    have hend : vert_of_mem hm' = vert_of_mem hm :=
      hinj (by rw [hvert_val hm', hvert_val hm, hstep_val, ← Function.iterate_succ_apply])
    exact h1.trans (hend ▸ h2)

private lemma cycleReachable_general {V : Type*} (G : SimpleGraph V) (C : List ℕ)
    (hL : 0 < C.length) (f : ∀ j, j < C.length → V)
    (hstep : ∀ i, G.Reachable (f (i % C.length) (Nat.mod_lt _ hL))
      (f ((i + 1) % C.length) (Nat.mod_lt _ hL))) :
    ∀ (i j : ℕ) (hi : i < C.length) (hj : j < C.length), G.Reachable (f i hi) (f j hj) := by
  have hfwd : ∀ d i, G.Reachable (f (i % C.length) (Nat.mod_lt _ hL))
      (f ((i + d) % C.length) (Nat.mod_lt _ hL)) := by
    intro d; induction d with
    | zero => intro i; exact Reachable.refl _
    | succ d ih =>
      intro i
      have h := (hstep i).trans (ih (i + 1))
      have heq : (i + 1 + d) % C.length = (i + (d + 1)) % C.length := by congr 1; omega
      simpa only [heq] using h
  intro i j hi hj
  rcases le_or_gt i j with hij | hji
  · simpa only [Nat.mod_eq_of_lt hi, Nat.add_sub_cancel' hij, Nat.mod_eq_of_lt hj] using
      hfwd (j - i) i
  · have hmod_end : (i + (C.length + j - i)) % C.length = j := by
      rw [Nat.add_sub_cancel' (by omega : i ≤ C.length + j), Nat.add_mod_left,
        Nat.mod_eq_of_lt hj]
    simpa only [Nat.mod_eq_of_lt hi, hmod_end] using hfwd (C.length + j - i) i

/-- For every base `b > 1` and canonical root cycle `C`, the infinite component graph
$\mathcal{C}_{e,b}[C]$ is connected. -/
theorem connected_unhappyCompGraph {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) : (unhappyCompGraph e b C).Connected where
  nonempty := ⟨⟨C[0]'hC.length_pos, isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩⟩
  preconnected u v := by
    obtain ⟨_, lu, hlu⟩ := u.2; obtain ⟨_, lv, hlv⟩ := v.2
    have hbas : ∀ l x (hl : (happyFn e b)^[l] x.1 ∈ C), (unhappyCompGraph e b C).Reachable x
        ⟨(happyFn e b)^[l] x.1, isUnhappyBasinVertex_of_mem hC hl⟩ :=
      basinReachable_general (e := e) (b := b) (unhappyCompGraph e b C) C Subtype.val
        (fun x ↦ ⟨happyFn e b x.1, x.2.happyFn hb hC⟩) (fun _ ↦ rfl)
        (fun x hne ↦ ⟨hne, Or.inl rfl⟩)
        (fun hr ↦ ⟨_, isUnhappyBasinVertex_of_mem hC hr⟩) (fun _ ↦ rfl) Subtype.val_injective
    obtain ⟨iu, hiu, hequ⟩ := List.getElem_of_mem hlu
    obtain ⟨iv, hiv, heqv⟩ := List.getElem_of_mem hlv
    have hcyc := cycleReachable_general (unhappyCompGraph e b C) C hC.length_pos
      (fun j hj ↦ ⟨C[j], isUnhappyBasinVertex_of_mem hC (List.getElem_mem hj)⟩)
      (fun i ↦ by
        by_cases hne : (⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
            isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ : UnhappyCompVertex e b C) =
            ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos),
              isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
        · exact hne ▸ Reachable.refl _
        · exact Adj.reachable ⟨hne, Or.inl (hC.getElem_mod_succ i).symm⟩)
      iu iv hiu hiv
    have hu' : (⟨C[iu], isUnhappyBasinVertex_of_mem hC (List.getElem_mem hiu)⟩ :
        UnhappyCompVertex e b C) = ⟨(happyFn e b)^[lu] u.1, isUnhappyBasinVertex_of_mem hC hlu⟩ :=
      Subtype.ext hequ
    have hv' : (⟨C[iv], isUnhappyBasinVertex_of_mem hC (List.getElem_mem hiv)⟩ :
        UnhappyCompVertex e b C) = ⟨(happyFn e b)^[lv] v.1, isUnhappyBasinVertex_of_mem hC hlv⟩ :=
      Subtype.ext heqv
    exact (hbas lu u hlu).trans ((hu' ▸ hv' ▸ hcyc).trans (hbas lv v hlv).symm)

/-- For every base `b > 1` and canonical root cycle `C` whose vertices are `< b^k`, the finite
$k$-digit pruned component graph $\mathcal{C}_{e,b}^k[C]$ is connected. -/
theorem connected_finiteUnhappyCompGraph {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) :
    (finiteUnhappyCompGraph e b k C).Connected where
  nonempty :=
    ⟨⟨C[0]'hC.length_pos, isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩⟩
  preconnected u v := by
    obtain ⟨_, lu, hlu⟩ := u.2.1; obtain ⟨_, lv, hlv⟩ := v.2.1
    have hbas : ∀ l x (hl : (happyFn e b)^[l] x.1 ∈ C),
        (finiteUnhappyCompGraph e b k C).Reachable x
          ⟨(happyFn e b)^[l] x.1, isFiniteUnhappyCompVertex_of_mem hb hC hCk hl⟩ :=
      basinReachable_general (e := e) (b := b) (finiteUnhappyCompGraph e b k C) C
        Subtype.val (fun x ↦ ⟨happyFn e b x.1, x.2.happyFn hb hC hCk⟩) (fun _ ↦ rfl)
        (fun x hne ↦ ⟨hne, Or.inl rfl⟩)
        (fun hr ↦ ⟨_, isFiniteUnhappyCompVertex_of_mem hb hC hCk hr⟩) (fun _ ↦ rfl)
        Subtype.val_injective
    obtain ⟨iu, hiu, hequ⟩ := List.getElem_of_mem hlu
    obtain ⟨iv, hiv, heqv⟩ := List.getElem_of_mem hlv
    have hcyc := cycleReachable_general (finiteUnhappyCompGraph e b k C) C hC.length_pos
      (fun j hj ↦ ⟨C[j], isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem hj)⟩)
      (fun i ↦ by
        by_cases hne : (⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
            isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩ :
            FiniteUnhappyCompVertex e b k C) =
            ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos),
              isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩
        · exact hne ▸ Reachable.refl _
        · exact Adj.reachable ⟨hne, Or.inl (hC.getElem_mod_succ i).symm⟩)
      iu iv hiu hiv
    have hu' : (⟨C[iu], isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem hiu)⟩ :
        FiniteUnhappyCompVertex e b k C) =
        ⟨(happyFn e b)^[lu] u.1, isFiniteUnhappyCompVertex_of_mem hb hC hCk hlu⟩ :=
      Subtype.ext hequ
    have hv' : (⟨C[iv], isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem hiv)⟩ :
        FiniteUnhappyCompVertex e b k C) =
        ⟨(happyFn e b)^[lv] v.1, isFiniteUnhappyCompVertex_of_mem hb hC hCk hlv⟩ :=
      Subtype.ext heqv
    exact (hbas lu u hlu).trans ((hu' ▸ hv' ▸ hcyc).trans (hbas lv v hlv).symm)

private lemma unhappyCompGraph_adj_eq_happyFn_of_height_le {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) {u w : UnhappyCompVertex e b C}
    (hadj : (unhappyCompGraph e b C).Adj u w)
    (hle : unhappyHeight e b w.1 ≤ unhappyHeight e b u.1)
    (hu_pos : 0 < unhappyHeight e b u.1) : w.1 = happyFn e b u.1 := by
  obtain ⟨_, hfn | hfn⟩ := hadj
  · exact hfn.symm
  · obtain ⟨hw_unh, hw_cyc⟩ :=
      (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC w.1).mp w.2
    by_cases hw_mem : w.1 ∈ C
    · have hu_mem : u.1 ∈ C := hfn ▸ hC.happyFn_mem_of_mem hw_mem
      obtain ⟨hu_unh, hu_cyc⟩ :=
        (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC u.1).mp u.2
      have hu0 : unhappyHeight e b u.1 = 0 :=
        (unhappyHeight_eq_zero_iff hb hu_unh).mpr (by rw [hu_cyc]; exact hu_mem)
      omega
    · have hw_succ := unhappyHeight_eq_succ hb hw_unh (by rwa [hw_cyc])
      rw [hfn] at hw_succ; omega

private lemma isAcyclic_unhappyCompGraph_of_length_le_two {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hC_len : C.length ≤ 2) :
    (unhappyCompGraph e b C).IsAcyclic := by
  classical
  intro w c hc
  obtain ⟨u, hu_mem, humax⟩ :=
    c.support.toFinset.exists_max_image (fun z : UnhappyCompVertex e b C ↦ unhappyHeight e b z.1)
      ⟨w, List.mem_toFinset.mpr c.start_mem_support⟩
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let p := c.rotate u hu
  have hp : p.IsCycle := hc.rotate hu
  by_cases hu_pos : 0 < unhappyHeight e b u.1
  · have hsnd_eq := unhappyCompGraph_adj_eq_happyFn_of_height_le hb hC (p.adj_snd hp.not_nil)
      (humax p.snd (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu).mp
        (p.getVert_mem_support 1)))) hu_pos
    have hpen_eq := unhappyCompGraph_adj_eq_happyFn_of_height_le hb hC
      (p.adj_penultimate hp.not_nil).symm
      (humax p.penultimate (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu).mp
        (p.getVert_mem_support (p.length - 1))))) hu_pos
    exact hp.snd_ne_penultimate (Subtype.ext (hsnd_eq.trans hpen_eq.symm))
  · have hu0 : unhappyHeight e b u.1 = 0 := Nat.eq_zero_of_not_pos hu_pos
    have h_all_mem : ∀ z ∈ c.support, z.1 ∈ C := fun z hz ↦ by
      have hz0 : unhappyHeight e b z.1 = 0 := by
        have := humax z (List.mem_toFinset.mpr hz); omega
      obtain ⟨hz_unh, hz_cyc⟩ :=
        (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC z.1).mp z.2
      have hself := (unhappyHeight_eq_zero_iff hb hz_unh).mp hz0
      rwa [hz_cyc] at hself
    have hsub : p.support.tail.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C.toFinset := by
      intro x hx; simp only [Finset.mem_map, List.mem_toFinset, Function.Embedding.coeFn_mk] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact List.mem_toFinset.mpr
        (h_all_mem z ((c.mem_support_rotate_iff u hu).mp (List.mem_of_mem_tail hz)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, List.toFinset_card_of_nodup hp.support_nodup] at hcard
    have hcard_C := List.toFinset_card_le C
    have hlen_tail : p.support.tail.length = p.length := by simp [Walk.length_support]
    have h3 := hp.three_le_length
    omega

private lemma isTree_of_connected_and_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hc : G.Connected) (e : G ↪g H) (ha : H.IsAcyclic) : G.IsTree :=
  ⟨hc, ha.embedding e⟩

/-- For any base `b > 1` and canonical root cycle `[X]` of length `1`, the infinite component
graph $\mathcal{C}_{e,b}[X]$ is a tree. -/
theorem isTree_unhappyCompGraph_of_length_one {e b X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) : (unhappyCompGraph e b [X]).IsTree :=
  ⟨connected_unhappyCompGraph hb hC, isAcyclic_unhappyCompGraph_of_length_le_two hb hC (by simp)⟩

/-- For any base `b > 1` and canonical root cycle `[X]` of length `1` with `X < b^k`, the finite
pruned component graph $\mathcal{C}_{e,b}^k[X]$ is a tree. -/
theorem isTree_finiteUnhappyCompGraph_of_length_one {e b k X : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X]) (hXk : X < b ^ k) :
    (finiteUnhappyCompGraph e b k [X]).IsTree :=
  isTree_of_connected_and_embedding
    (connected_finiteUnhappyCompGraph hb hC
      (fun r hr ↦ by simpa using (List.mem_singleton.mp hr) ▸ hXk))
    (finiteUnhappyCompEmbedding e b k [X])
    (isTree_unhappyCompGraph_of_length_one hb hC).isAcyclic

/-- For any base `b > 1` and canonical root cycle `[X, Y]` of length `2`, the infinite component
graph $\mathcal{C}_{e,b}[X, Y]$ (where the `2`-cycle collapses to a single undirected edge) is a
tree. -/
theorem isTree_unhappyCompGraph_of_length_two {e b X Y : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X, Y]) : (unhappyCompGraph e b [X, Y]).IsTree :=
  ⟨connected_unhappyCompGraph hb hC, isAcyclic_unhappyCompGraph_of_length_le_two hb hC (by simp)⟩

/-- For any base `b > 1` and canonical root cycle `[X, Y]` of length `2` with `X, Y < b^k`, the
finite pruned component graph $\mathcal{C}_{e,b}^k[X, Y]$ is a tree. -/
theorem isTree_finiteUnhappyCompGraph_of_length_two {e b k X Y : ℕ} (hb : 1 < b)
    (hC : IsUnhappyRootCycle e b [X, Y]) (hXk : X < b ^ k) (hYk : Y < b ^ k) :
    (finiteUnhappyCompGraph e b k [X, Y]).IsTree :=
  isTree_of_connected_and_embedding
    (connected_finiteUnhappyCompGraph hb hC fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr2 <;> [exact hXk;
        simpa using (List.mem_singleton.mp hr2) ▸ hYk])
    (finiteUnhappyCompEmbedding e b k [X, Y])
    (isTree_unhappyCompGraph_of_length_two hb hC).isAcyclic

private lemma happyFn_ne_self_of_three_le_length {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hC3 : 3 ≤ C.length) {n : ℕ}
    (hn : IsUnhappyBasinVertex e b C n) : happyFn e b n ≠ n := by
  intro hfix
  obtain ⟨hn_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC n).mp hn
  have hn_mem : n ∈ C := by
    change n ∈ {x : ℕ | x ∈ C}; rw [← hcyc]
    exact (self_mem_happyLimitCycleSet_iff e b n).mpr ⟨hn_unh.one_lt hb, 1, Nat.one_pos, hfix⟩
  exact hC.iterate_ne_self_of_lt_length hn_mem Nat.one_pos (by omega) (by simpa using hfix)

private lemma not_period_two_of_three_le_length {e b : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hC3 : 3 ≤ C.length) {u v : ℕ}
    (hu : IsUnhappyBasinVertex e b C u) (huv : happyFn e b u = v) (hvu : happyFn e b v = u) :
    False := by
  obtain ⟨hu_unh, hcyc⟩ :=
    (isUnhappyBasinVertex_iff_isUnhappyNumber_and_limitCycleSet hb hC u).mp hu
  have h2 : (happyFn e b)^[2] u = u := by
    rw [Function.iterate_succ_apply', Function.iterate_one, huv, hvu]
  have hu_mem : u ∈ C := by
    change u ∈ {x : ℕ | x ∈ C}; rw [← hcyc]
    exact (self_mem_happyLimitCycleSet_iff e b u).mpr ⟨hu_unh.one_lt hb, 2, by omega, h2⟩
  exact hC.iterate_ne_self_of_lt_length hu_mem (by omega) (by omega) h2

/-- For every base `b > 1` and canonical root cycle `C` of length `≥ 3` whose cycle vertices all
have at most `k` base-`b` digits (`r < b^k`), the finite component graph
$\mathcal{C}_{e,b}^k[C]$ is unicyclic. -/
theorem isUnicyclic_finiteUnhappyCompGraph {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    (finiteUnhappyCompGraph e b k C).IsUnicyclic := by
  rw [SimpleGraph.isUnicyclic_iff]
  refine ⟨connected_finiteUnhappyCompGraph hb hC hCk, ?_⟩
  let G := finiteUnhappyCompGraph e b k C
  let parentVert (v : FiniteUnhappyCompVertex e b k C) : FiniteUnhappyCompVertex e b k C :=
    ⟨happyFn e b v.1, v.2.happyFn hb hC hCk⟩
  have hparent_ne : ∀ v : FiniteUnhappyCompVertex e b k C, v ≠ parentVert v := fun v heq ↦
    happyFn_ne_self_of_three_le_length hb hC hC3 v.2.1 (congrArg Subtype.val heq).symm
  let parentEdge (v : FiniteUnhappyCompVertex e b k C) : Sym2 (FiniteUnhappyCompVertex e b k C) :=
    s(v, parentVert v)
  have hmem_edge : ∀ v ∈ (Finset.univ : Finset (FiniteUnhappyCompVertex e b k C)),
      parentEdge v ∈ G.edgeFinset := fun v _ ↦ by
    rw [SimpleGraph.mem_edgeFinset]; change G.Adj v (parentVert v); exact ⟨hparent_ne v, Or.inl rfl⟩
  symm
  refine Finset.card_bij (fun v _ ↦ parentEdge v) hmem_edge ?_ ?_
  · intro u _ v _ heq; by_contra huv
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · exact huv rfl
    · have hu_fn : happyFn e b u.1 = v.1 := by
        have h := congrArg Subtype.val h2; dsimp [parentVert] at h; exact h
      have hv_fn : happyFn e b v.1 = u.1 := by
        have h := congrArg Subtype.val h1; dsimp [parentVert] at h; exact h.symm
      exact not_period_two_of_three_le_length hb hC hC3 u.2.1 hu_fn hv_fn
  · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := he; rw [finiteUnhappyCompGraph_adj] at hadj
      obtain ⟨_, huv | hvu⟩ := hadj
      · exact ⟨u, Finset.mem_univ u, by
          dsimp [parentEdge, parentVert]; congr 1; exact Subtype.ext huv⟩
      · exact ⟨v, Finset.mem_univ v, by
          dsimp [parentEdge, parentVert]; rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hvu⟩

private lemma cycle_step_ne {L : ℕ} (hL : 2 ≤ L) (i : ℕ) : i % L ≠ (i + 1) % L := by
  have hL0 : 0 < L := by omega
  rw [succ_mod_eq_of_pos hL0]; split_ifs with h <;> [omega; (have := Nat.mod_lt i hL0; omega)]

/-- Auxiliary `d`-step walk segment along `C` in `unhappyCompGraph`. -/
def unhappyCycleSegAux {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) :
    ∀ (d i : ℕ),
      (unhappyCompGraph e b C).Walk
        ⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
          isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
        ⟨C[(i + d) % C.length]'(Nat.mod_lt _ hC.length_pos),
          isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
  | 0, _ => Walk.nil
  | d + 1, i =>
    have hadj : (unhappyCompGraph e b C).Adj
        ⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
          isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
        ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos),
          isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ := by
      refine ⟨fun heq ↦ ?_, Or.inl (hC.getElem_mod_succ i).symm⟩
      have hmod := mod_eq_of_nodup_getElem hC.nodup hC.length_pos (congrArg Subtype.val heq)
      exact cycle_step_ne (by omega : 2 ≤ C.length) i hmod
    (Walk.cons hadj (unhappyCycleSegAux hC hC3 d (i + 1))).copy rfl
      (Subtype.ext (congrArg (fun k ↦ C[k % C.length]'(Nat.mod_lt _ hC.length_pos)) (by omega)))

private lemma unhappyCycleSegAux_succ {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) (d i : ℕ) :
    unhappyCycleSegAux hC hC3 (d + 1) i =
      (Walk.cons (show (unhappyCompGraph e b C).Adj
          ⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
            isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
          ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos),
            isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ from
          ⟨fun heq ↦ cycle_step_ne (by omega : 2 ≤ C.length) i
            (mod_eq_of_nodup_getElem hC.nodup hC.length_pos (congrArg Subtype.val heq)),
           Or.inl (hC.getElem_mod_succ i).symm⟩)
        (unhappyCycleSegAux hC hC3 d (i + 1))).copy rfl
        (Subtype.ext
          (congrArg (fun k ↦ C[k % C.length]'(Nat.mod_lt _ hC.length_pos)) (by omega))) :=
  rfl

private lemma length_unhappyCycleSegAux {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) : ∀ (d i : ℕ), (unhappyCycleSegAux hC hC3 d i).length = d
  | 0, _ => rfl
  | d + 1, i => by
    rw [unhappyCycleSegAux_succ, Walk.length_copy, Walk.length_cons,
      length_unhappyCycleSegAux hC hC3 d (i + 1)]

private lemma getVert_unhappyCycleSegAux {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) :
    ∀ (d i k : ℕ) (_ : k ≤ d),
      ((unhappyCycleSegAux hC hC3 d i).getVert k).1 =
        C[(i + k) % C.length]'(Nat.mod_lt _ hC.length_pos)
  | 0, _, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | d + 1, i, 0, _ => by
    rw [unhappyCycleSegAux_succ, Walk.getVert_copy, Walk.getVert_zero]; rfl
  | d + 1, i, k + 1, hk => by
    rw [unhappyCycleSegAux_succ, Walk.getVert_copy, Walk.getVert_cons_succ,
      getVert_unhappyCycleSegAux hC hC3 d (i + 1) k (Nat.le_of_succ_le_succ hk)]
    exact getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) (Nat.mod_lt _ hC.length_pos)
      (congrArg (· % C.length) (by omega))

private lemma isCycle_unhappyCycleSeg_aux {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length)
    (h0 : (⟨C[0 % C.length]'(Nat.mod_lt _ hC.length_pos),
        isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ : UnhappyCompVertex e b C) =
      ⟨C[0]'hC.length_pos, isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩)
    (hL : (⟨C[(0 + C.length) % C.length]'(Nat.mod_lt _ hC.length_pos),
        isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ : UnhappyCompVertex e b C) =
      ⟨C[0]'hC.length_pos, isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩) :
    ((unhappyCycleSegAux hC hC3 C.length 0).copy h0 hL).IsCycle := by
  set p := unhappyCycleSegAux hC hC3 C.length 0
  have hlen : p.length = C.length := length_unhappyCycleSegAux hC hC3 C.length 0
  have hsupp_nodup : p.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i₁ i₂ heq
    have hlen_tail : p.support.tail.length = p.length := by
      rw [List.length_tail, Walk.length_support]; simp
    have hi₁ : i₁.1 < p.length := by omega
    have hi₂ : i₂.1 < p.length := by omega
    have hget₁ : p.support.tail[i₁.1]'i₁.2 = p.getVert (i₁.1 + 1) := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
    have hget₂ : p.support.tail[i₂.1]'i₂.2 = p.getVert (i₂.1 + 1) := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
    have hval : (p.getVert (i₁.1 + 1)).1 = (p.getVert (i₂.1 + 1)).1 := by
      have h' : p.support.tail[i₁.1]'i₁.2 = p.support.tail[i₂.1]'i₂.2 := heq
      rw [hget₁, hget₂] at h'; exact congrArg Subtype.val h'
    rw [getVert_unhappyCycleSegAux hC hC3 C.length 0 (i₁.1 + 1) (by omega),
      getVert_unhappyCycleSegAux hC hC3 C.length 0 (i₂.1 + 1) (by omega)] at hval
    have hmod := mod_eq_of_nodup_getElem hC.nodup hC.length_pos hval
    have hmod_cases : ∀ x, 1 ≤ x → x ≤ C.length →
        x % C.length = if x = C.length then 0 else x := fun x hx1 hxL ↦ by
      split_ifs with hxe <;> [simp [hxe]; exact Nat.mod_eq_of_lt (by omega)]
    have h1 := hmod_cases (i₁.1 + 1) (by omega) (by omega)
    have h2 := hmod_cases (i₂.1 + 1) (by omega) (by omega)
    have h01 : 0 + (i₁.1 + 1) = i₁.1 + 1 := Nat.zero_add _
    have h02 : 0 + (i₂.1 + 1) = i₂.1 + 1 := Nat.zero_add _
    rw [h01, h02, h1, h2] at hmod
    split_ifs at hmod <;> exact Fin.ext (by omega)
  have hnot_nil : ¬p.Nil := by
    intro hnil; have hlen_nil := Walk.Nil.length_eq_zero hnil; omega
  have hedges_nodup : p.edges.Nodup := by
    rw [← p.cons_tail_eq hnot_nil]
    have htail_path : p.tail.IsPath :=
      (Walk.isPath_def p.tail).mpr (by rw [p.support_tail_of_not_nil hnot_nil]; exact hsupp_nodup)
    rw [Walk.edges_cons]
    refine List.nodup_cons.mpr
      ⟨?_, Walk.edges_nodup_of_support_nodup ((Walk.isPath_def p.tail).mp htail_path)⟩
    intro hmem
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    have hlen_tail : p.tail.length = C.length - 1 := by rw [Walk.length_tail, hlen]
    have hk_lt : k < p.tail.length := by simpa [Walk.length_edges] using hk
    have hk_le : k + 2 ≤ C.length := by omega
    have hget_edge : p.tail.edges[k]'hk = s(p.getVert (k + 1), p.getVert (k + 2)) := by
      rw [Walk.getElem_edges, Walk.getVert_tail, Walk.getVert_tail]
    rw [hget_edge] at hkeq
    rcases Sym2.eq_iff.mp hkeq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv1 : (p.getVert (k + 1)).1 = C[0 % C.length]'(Nat.mod_lt _ hC.length_pos) :=
        congrArg Subtype.val h1
      rw [getVert_unhappyCycleSegAux hC hC3 C.length 0 (k + 1) (by omega)] at hv1
      have hmod := mod_eq_of_nodup_getElem hC.nodup hC.length_pos hv1
      simp [Nat.mod_eq_of_lt (by omega : k + 1 < C.length)] at hmod
    · have hv1 : (p.getVert (k + 2)).1 = C[0 % C.length]'(Nat.mod_lt _ hC.length_pos) :=
        congrArg Subtype.val h2
      have hv2 : (p.getVert (k + 1)).1 = p.snd.1 := congrArg Subtype.val h1
      have hsnd_val : p.snd.1 = C[1 % C.length]'(Nat.mod_lt _ hC.length_pos) := by
        simpa using getVert_unhappyCycleSegAux hC hC3 C.length 0 1 (by omega)
      rw [getVert_unhappyCycleSegAux hC hC3 C.length 0 (k + 1) (by omega), hsnd_val] at hv2
      have hmod1 := mod_eq_of_nodup_getElem hC.nodup hC.length_pos hv2
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.length),
        Nat.mod_eq_of_lt (by omega : k + 1 < C.length)] at hmod1
      have hk0 : k = 0 := by omega
      subst hk0
      rw [getVert_unhappyCycleSegAux hC hC3 C.length 0 2 (by omega)] at hv1
      have hmod0 := mod_eq_of_nodup_getElem hC.nodup hC.length_pos hv1
      rw [zero_add, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < C.length)] at hmod0
      omega
  refine ⟨⟨⟨by rw [Walk.edges_copy]; exact hedges_nodup⟩, ?_⟩,
    by rw [Walk.support_copy]; exact hsupp_nodup⟩
  intro hnil; have hlen0 := congrArg Walk.length hnil
  rw [Walk.length_copy, hlen, Walk.length_nil] at hlen0; omega

/-- Explicit simple cycle walk of length `C.length` traversing `C = [r_0, ..., r_{L-1}]` in the
infinite component graph $\mathcal{C}_{e,b}[C]$ when `3 ≤ C.length`. -/
def unhappyCycleWalk {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) :
    (unhappyCompGraph e b C).Walk
      ⟨C[0]'hC.length_pos, isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩
      ⟨C[0]'hC.length_pos, isUnhappyBasinVertex_of_mem hC (List.getElem_mem _)⟩ :=
  (unhappyCycleSegAux hC hC3 C.length 0).copy (Subtype.ext (by simp)) (Subtype.ext (by simp))

theorem length_unhappyCycleWalk {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) : (unhappyCycleWalk hC hC3).length = C.length := by
  rw [unhappyCycleWalk, Walk.length_copy, length_unhappyCycleSegAux]

theorem isCycle_unhappyCycleWalk {e b : ℕ} {C : List ℕ} (hC : IsUnhappyRootCycle e b C)
    (hC3 : 3 ≤ C.length) : (unhappyCycleWalk hC hC3).IsCycle :=
  isCycle_unhappyCycleSeg_aux hC hC3 (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- Auxiliary `d`-step walk segment along `C` in `finiteUnhappyCompGraph`. -/
def finiteUnhappyCycleSegAux {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    ∀ (d i : ℕ), (finiteUnhappyCompGraph e b k C).Walk
      ⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
        isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩
      ⟨C[(i + d) % C.length]'(Nat.mod_lt _ hC.length_pos),
        isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩
  | 0, _ => Walk.nil
  | d + 1, i =>
    have hadj : (finiteUnhappyCompGraph e b k C).Adj
        ⟨C[i % C.length]'(Nat.mod_lt _ hC.length_pos),
          isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩
        ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos),
          isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩ := by
      refine ⟨fun heq ↦ ?_, Or.inl (hC.getElem_mod_succ i).symm⟩
      have hmod := mod_eq_of_nodup_getElem hC.nodup hC.length_pos (congrArg Subtype.val heq)
      exact cycle_step_ne (by omega : 2 ≤ C.length) i hmod
    (Walk.cons hadj (finiteUnhappyCycleSegAux hb hC hCk hC3 d (i + 1))).copy rfl
      (Subtype.ext (congrArg (fun k ↦ C[k % C.length]'(Nat.mod_lt _ hC.length_pos)) (by omega)))

private lemma map_finiteUnhappyCycleSegAux_eq {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    ∀ (d i : ℕ),
      (finiteUnhappyCycleSegAux hb hC hCk hC3 d i).map
          (finiteUnhappyCompEmbedding e b k C).toHom = unhappyCycleSegAux hC hC3 d i
  | 0, _ => rfl
  | d + 1, i => by
    change ((Walk.cons _ (finiteUnhappyCycleSegAux hb hC hCk hC3 d (i + 1))).copy rfl _).map _ =
      (Walk.cons _ (unhappyCycleSegAux hC hC3 d (i + 1))).copy rfl _
    rw [Walk.map_copy, Walk.map_cons, map_finiteUnhappyCycleSegAux_eq hb hC hCk hC3 d (i + 1)]; rfl

private lemma length_finiteUnhappyCycleSegAux {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    ∀ (d i : ℕ), (finiteUnhappyCycleSegAux hb hC hCk hC3 d i).length = d
  | 0, _ => rfl
  | d + 1, i => by
    change ((Walk.cons _ (finiteUnhappyCycleSegAux hb hC hCk hC3 d (i + 1))).copy rfl _).length =
      d + 1
    rw [Walk.length_copy, Walk.length_cons,
      length_finiteUnhappyCycleSegAux hb hC hCk hC3 d (i + 1)]

/-- Explicit simple cycle walk of length `C.length` traversing `C = [r_0, ..., r_{L-1}]` in the
finite $k$-digit pruned component graph $\mathcal{C}_{e,b}^k[C]$ when `3 ≤ C.length`. -/
def finiteUnhappyCycleWalk {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    (finiteUnhappyCompGraph e b k C).Walk
      ⟨C[0]'hC.length_pos, isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩
      ⟨C[0]'hC.length_pos, isFiniteUnhappyCompVertex_of_mem hb hC hCk (List.getElem_mem _)⟩ :=
  (finiteUnhappyCycleSegAux hb hC hCk hC3 C.length 0).copy
    (Subtype.ext (by simp)) (Subtype.ext (by simp))

theorem length_finiteUnhappyCycleWalk {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    (finiteUnhappyCycleWalk hb hC hCk hC3).length = C.length := by
  rw [finiteUnhappyCycleWalk, Walk.length_copy, length_finiteUnhappyCycleSegAux]

theorem isCycle_finiteUnhappyCycleWalk {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k) (hC3 : 3 ≤ C.length) :
    (finiteUnhappyCycleWalk hb hC hCk hC3).IsCycle := by
  rw [finiteUnhappyCycleWalk,
    ← Walk.isCycle_map_iff_of_injective
      (f := (finiteUnhappyCompEmbedding e b k C).toHom)
      (finiteUnhappyCompEmbedding e b k C).injective,
    Walk.map_copy, map_finiteUnhappyCycleSegAux_eq]
  exact isCycle_unhappyCycleSeg_aux hC hC3 (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-! ### 4. Section 4 Remark — Unhappy non-cycle children finset and preimage counts -/

/-- The finite set of non-cycle children of `m` in the $k$-digit pruned component graph
$\mathcal{C}_{e,b}^k[C]$: vertices `x` outside `C` with `S_{e,b}(x) = m`. -/
noncomputable def finiteUnhappyChildrenFinset (e b k : ℕ) (C : List ℕ)
    (m : FiniteUnhappyCompVertex e b k C) : Finset (FiniteUnhappyCompVertex e b k C) :=
  Finset.univ.filter (fun x ↦ x.1 ∉ C ∧ happyFn e b x.1 = m.1)

/-- Definitional expansion of `finiteUnhappyChildrenFinset`. -/
theorem finiteUnhappyChildrenFinset_def (e b k : ℕ) (C : List ℕ)
    (m : FiniteUnhappyCompVertex e b k C) :
    finiteUnhappyChildrenFinset e b k C m =
      Finset.univ.filter (fun x ↦ x.1 ∉ C ∧ happyFn e b x.1 = m.1) := rfl

@[simp, grind =]
theorem mem_finiteUnhappyChildrenFinset (e b k : ℕ) (C : List ℕ)
    (m x : FiniteUnhappyCompVertex e b k C) :
    x ∈ finiteUnhappyChildrenFinset e b k C m ↔ x.1 ∉ C ∧ happyFn e b x.1 = m.1 := by
  simp [finiteUnhappyChildrenFinset_def]

/-- When `m ∉ C`, every $k$-digit preimage `x ∈ [1, b^k)` with `S_{e,b}(x) = m` automatically lies
outside `C` and in $\mathcal{C}_{e,b}^k[C]$, so the non-cycle children count equals the full
preimage count in `[1, b^k)`. -/
theorem card_finiteUnhappyChildrenFinset_of_notMem {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (m : FiniteUnhappyCompVertex e b k C) (hm : m.1 ∉ C) :
    (finiteUnhappyChildrenFinset e b k C m).card =
      ((Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1)).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx; rw [mem_finiteUnhappyChildrenFinset] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨x.2.pos, x.2.lt_pow⟩, hx.2⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    obtain ⟨⟨_, hxk⟩, hxfn⟩ := hx
    have hx_not : x ∉ C := fun hxC ↦ hm (hxfn ▸ hC.happyFn_mem_of_mem hxC)
    exact ⟨⟨x, isFiniteUnhappyCompVertex_of_happyFn hb hC (by omega) hxk (hxfn.symm ▸ m.2)⟩,
      (mem_finiteUnhappyChildrenFinset e b k C m _).mpr ⟨hx_not, hxfn⟩, rfl⟩

/-- When `m ∈ C`, `m` has a unique predecessor in `C` under `S_{e,b}`, so the number of non-cycle
children plus `1` equals the full preimage count `|{x ∈ [1, b^k) | S_{e,b}(x) = m}|`. -/
theorem card_finiteUnhappyChildrenFinset_add_one_of_mem {e b k : ℕ} (hb : 1 < b) {C : List ℕ}
    (hC : IsUnhappyRootCycle e b C) (hCk : ∀ r ∈ C, r < b ^ k)
    (m : FiniteUnhappyCompVertex e b k C) (hm : m.1 ∈ C) :
    (finiteUnhappyChildrenFinset e b k C m).card + 1 =
      ((Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1)).card := by
  obtain ⟨s, hsC, hsfn⟩ := hC.exists_mem_happyFn_eq hm
  let pre := (Finset.Ico 1 (b ^ k)).filter (fun x ↦ happyFn e b x = m.1)
  have hs_mem : s ∈ pre := by
    simp only [pre, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hC.pos_of_mem hsC, hCk s hsC⟩, hsfn⟩
  have huniq : ∀ x ∈ pre, x ∈ C → x = s := by
    intro x hx hxC; simp only [pre, Finset.mem_filter] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxC; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsC
    have hstep_j := hC.getElem_mod_succ j; have hstep_i := hC.getElem_mod_succ i
    rw [getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) hj (Nat.mod_eq_of_lt hj)] at hstep_j
    rw [getElem_congr_idx' (Nat.mod_lt _ hC.length_pos) hi (Nat.mod_eq_of_lt hi)] at hstep_i
    have hC_eq : C[(j + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) =
        C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) := by rw [hstep_j, hstep_i, hx.2, hsfn]
    have hmod_eq := mod_eq_of_nodup_getElem hC.nodup hC.length_pos hC_eq
    have hji : j = i := by
      rw [succ_mod_eq_of_pos hC.length_pos, succ_mod_eq_of_pos hC.length_pos,
        Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hmod_eq
      split_ifs at hmod_eq <;> omega
    subst hji; rfl
  rw [← Finset.card_erase_add_one hs_mem]; congr 1
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx; rw [mem_finiteUnhappyChildrenFinset] at hx
    refine Finset.mem_erase.mpr ⟨fun hxs ↦ hx.1 (hxs ▸ hsC), ?_⟩
    simp only [pre, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨x.2.pos, x.2.lt_pow⟩, hx.2⟩
  · intro x hx; rw [Finset.mem_erase] at hx
    simp only [pre, Finset.mem_filter, Finset.mem_Ico] at hx
    have hx_not : x ∉ C := fun hxC ↦
      hx.1 (huniq x (by simp only [pre, Finset.mem_filter, Finset.mem_Ico]; exact hx.2) hxC)
    have hx_vert := isFiniteUnhappyCompVertex_of_happyFn hb hC (by omega) hx.2.1.2
      (hx.2.2.symm ▸ m.2)
    exact ⟨⟨x, hx_vert⟩, (mem_finiteUnhappyChildrenFinset e b k C m _).mpr ⟨hx_not, hx.2.2⟩, rfl⟩

/-! ### 5. Subsections 4.1–4.3: Parametric families, nonlinear system, and concrete graphs -/
/-- Base `b = 3`, exponent `e = 2`: `[5]` is a canonical unhappy root cycle of length `1`. -/
theorem isUnhappyRootCycle_two_three_5 : IsUnhappyRootCycle 2 3 [5] := by
  refine ⟨by simp, by simp, by simp, by simp, fun j hj ↦ by simp at hj, ?_, by simp⟩; decide
private lemma isUnhappyRootCycle_singleton_of_eq {e b X : ℕ} (hX1 : 1 < X)
    (hfn : happyFn e b X = X) : IsUnhappyRootCycle e b [X] := by
  refine ⟨by simp, by simp, ?_, ?_, fun j hj ↦ by simp at hj, ?_, ?_⟩
  · simp; omega
  · intro r hr; simp only [List.mem_singleton] at hr; omega
  · simpa using hfn.symm
  · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact le_rfl
/-- Odd-base quadratic fixed-point family: for `t > 0`, `b = 2t + 1`, and `X = t * b + (t + 1)`,
`S_{2,b}(X) = X` (since `t^2 + (t + 1)^2 = t * b + (t + 1)`). -/
theorem happyFn_odd_base {t : ℕ} (ht : 0 < t) :
    happyFn 2 (2 * t + 1) (t * (2 * t + 1) + (t + 1)) = t * (2 * t + 1) + (t + 1) := by
  rw [show t * (2 * t + 1) + (t + 1) = (t + 1) + (2 * t + 1) * t by ring,
    happyFn_two_digits (by omega) (by omega) (by omega) (by omega)]; ring
/-- For every `t > 0` and odd base `b = 2t + 1`, `[X]` with `X = t * b + (t + 1)` is a canonical
unhappy root cycle of length `1`. -/
theorem isUnhappyRootCycle_odd_base {t : ℕ} (ht : 0 < t) :
    IsUnhappyRootCycle 2 (2 * t + 1) [t * (2 * t + 1) + (t + 1)] :=
  isUnhappyRootCycle_singleton_of_eq (by nlinarith) (happyFn_odd_base ht)
/-- For every `t > 0` and odd base `b = 2t + 1`, the infinite component graph
$\mathcal{C}_{2,b}[X]$ for `X = t * b + (t + 1)` is a tree. -/
theorem isTree_unhappyCompGraph_odd_base {t : ℕ} (ht : 0 < t) :
    (unhappyCompGraph 2 (2 * t + 1) [t * (2 * t + 1) + (t + 1)]).IsTree :=
  isTree_unhappyCompGraph_of_length_one (by omega) (isUnhappyRootCycle_odd_base ht)
/-- General two-parameter quadratic fixed-point family (`l > 0`, `t > 0`): with
`b = (l^2 + 1) * t + l`, `x₁ = t`, `x₀ = l * t + 1`, the digits satisfy `x₁ < b`, `x₀ < b`, and
`x₀^2 + x₁^2 = x₁ * b + x₀`. -/
theorem one_param_cycle_digits_and_identity {l t : ℕ} (hl : 0 < l) (ht : 0 < t) :
    let b := (l ^ 2 + 1) * t + l
    t < b ∧ l * t + 1 < b ∧ (l * t + 1) ^ 2 + t ^ 2 = t * b + (l * t + 1) := by
  have hl2 : 1 ≤ l ^ 2 := Nat.pow_pos hl
  have hl_le : l ≤ l ^ 2 := by simpa [sq] using Nat.mul_le_mul_left l hl
  have h1 : t ≤ l ^ 2 * t := Nat.le_mul_of_pos_left t hl2
  have h2 : l * t ≤ l ^ 2 * t := Nat.mul_le_mul_right t hl_le
  refine ⟨by nlinarith, by nlinarith, by ring⟩
theorem happyFn_one_param {l t : ℕ} (hl : 0 < l) (ht : 0 < t) :
    let b := (l ^ 2 + 1) * t + l
    happyFn 2 b (t * b + (l * t + 1)) = t * b + (l * t + 1) := by
  dsimp only; obtain ⟨hx₁, hx₀, hid⟩ := one_param_cycle_digits_and_identity hl ht
  have hb : 1 < (l ^ 2 + 1) * t + l := by nlinarith
  rw [show t * ((l ^ 2 + 1) * t + l) + (l * t + 1) =
    (l * t + 1) + ((l ^ 2 + 1) * t + l) * t by ring,
    happyFn_two_digits (by omega) hb hx₀ hx₁]
  exact hid.trans (by ring)
theorem isUnhappyRootCycle_one_param {l t : ℕ} (hl : 0 < l) (ht : 0 < t) :
    let b := (l ^ 2 + 1) * t + l
    IsUnhappyRootCycle 2 b [t * b + (l * t + 1)] := by
  have hb : 1 < (l ^ 2 + 1) * t + l := by nlinarith
  have hX1 : 1 < t * ((l ^ 2 + 1) * t + l) + (l * t + 1) := by nlinarith
  exact isUnhappyRootCycle_singleton_of_eq hX1 (happyFn_one_param hl ht)
theorem isTree_unhappyCompGraph_one_param {l t : ℕ} (hl : 0 < l) (ht : 0 < t) :
    let b := (l ^ 2 + 1) * t + l
    (unhappyCompGraph 2 b [t * b + (l * t + 1)]).IsTree :=
  isTree_unhappyCompGraph_of_length_one (by nlinarith) (isUnhappyRootCycle_one_param hl ht)
/-- Specialization `(t, l) = (1, 2)` giving `b = 7, X = 10`: `[10]` is a canonical root cycle
and $\mathcal{C}_{2,7}^3[10]$ is a tree. -/
theorem isUnhappyRootCycle_two_seven_10 : IsUnhappyRootCycle 2 7 [10] := by
  simpa using isUnhappyRootCycle_one_param (l := 2) (t := 1) (by omega) (by omega)
theorem isTree_finiteUnhappyCompGraph_two_seven_10 :
    (finiteUnhappyCompGraph 2 7 3 [10]).IsTree :=
  isTree_finiteUnhappyCompGraph_of_length_one (by omega) isUnhappyRootCycle_two_seven_10 (by omega)
/-- Specialization `(t, l) = (3, 1)` giving `b = 7, X = 25`: `[25]` is a canonical root cycle
and $\mathcal{C}_{2,7}^3[25]$ is a tree. -/
theorem isUnhappyRootCycle_two_seven_25 : IsUnhappyRootCycle 2 7 [25] := by
  simpa using isUnhappyRootCycle_one_param (l := 1) (t := 3) (by omega) (by omega)
theorem isTree_finiteUnhappyCompGraph_two_seven_25 :
    (finiteUnhappyCompGraph 2 7 3 [25]).IsTree :=
  isTree_finiteUnhappyCompGraph_of_length_one (by omega) isUnhappyRootCycle_two_seven_25 (by omega)

private lemma isUnhappyRootCycle_pair_of_eq {e b X Y : ℕ} (hX1 : 1 < X) (hXY : X < Y)
    (h1 : happyFn e b X = Y) (h2 : happyFn e b Y = X) : IsUnhappyRootCycle e b [X, Y] := by
  refine ⟨by simp, by simp; omega, by simp; omega,
    fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega, ?_,
    by simpa using h2.symm, ?_⟩
  · intro j hj; simp only [List.length_cons, List.length_nil, zero_add] at hj
    obtain rfl : j = 0 := by omega
    exact h1.symm
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> [exact le_rfl; simpa using hXY.le]

/-- Base `b = 8`, exponent `e = 2`: `[13, 26]` is a canonical unhappy root cycle of length `2`,
and $\mathcal{C}_{2,8}^3[13, 26]$ is a tree in the simple-graph model. -/
theorem isUnhappyRootCycle_two_eight_13_26 : IsUnhappyRootCycle 2 8 [13, 26] :=
  isUnhappyRootCycle_pair_of_eq (by omega) (by omega) (by decide) (by decide)

theorem isTree_finiteUnhappyCompGraph_two_eight_13_26 :
    (finiteUnhappyCompGraph 2 8 3 [13, 26]).IsTree :=
  isTree_finiteUnhappyCompGraph_of_length_two (by omega) isUnhappyRootCycle_two_eight_13_26
    (by omega) (by omega)

/-- Parametric `b = 5t + 3` (`t : ℕ`) two-cycle family: `x₁ = t`, `x₀ = 3t + 2`,
`y₁ = 2t + 1`, `y₀ = t + 1`, `X = x₁ * b + x₀`, `Y = y₁ * b + y₀`. -/
theorem two_cycle_family_identities (t : ℕ) :
    let b := 5 * t + 3
    let X := t * b + (3 * t + 2)
    let Y := (2 * t + 1) * b + (t + 1)
    t ^ 2 + (3 * t + 2) ^ 2 = Y ∧ (2 * t + 1) ^ 2 + (t + 1) ^ 2 = X ∧ Y = 2 * X := by
  dsimp only; refine ⟨by ring, by ring, by ring⟩

theorem happyFn_two_cycle_family (t : ℕ) :
    let b := 5 * t + 3
    let X := t * b + (3 * t + 2)
    let Y := (2 * t + 1) * b + (t + 1)
    happyFn 2 b X = Y ∧ happyFn 2 b Y = X := by
  obtain ⟨h1, h2, _⟩ := two_cycle_family_identities t; refine ⟨?_, ?_⟩
  · rw [show t * (5 * t + 3) + (3 * t + 2) = (3 * t + 2) + (5 * t + 3) * t by ring,
      happyFn_two_digits (by omega) (by omega) (by omega) (by omega)]; linarith
  · rw [show (2 * t + 1) * (5 * t + 3) + (t + 1) = (t + 1) + (5 * t + 3) * (2 * t + 1) by ring,
      happyFn_two_digits (by omega) (by omega) (by omega) (by omega)]; linarith

theorem isUnhappyRootCycle_two_cycle_family (t : ℕ) :
    let b := 5 * t + 3
    let X := t * b + (3 * t + 2)
    let Y := (2 * t + 1) * b + (t + 1)
    IsUnhappyRootCycle 2 b [X, Y] := by
  obtain ⟨h1, h2⟩ := happyFn_two_cycle_family t
  obtain ⟨_, _, hY2X⟩ := two_cycle_family_identities t
  have hXY : t * (5 * t + 3) + (3 * t + 2) < (2 * t + 1) * (5 * t + 3) + (t + 1) := by
    have : (2 * t + 1) * (5 * t + 3) + (t + 1) = 2 * (t * (5 * t + 3) + (3 * t + 2)) := hY2X
    omega
  exact isUnhappyRootCycle_pair_of_eq (by omega) hXY h1 h2

private lemma list_three_step_check {e b a₀ a₁ a₂ : ℕ} (h0 : a₁ = happyFn e b a₀)
    (h1 : a₂ = happyFn e b a₁) (j : ℕ) (hj : j + 1 < [a₀, a₁, a₂].length) :
    [a₀, a₁, a₂][j + 1] = happyFn e b ([a₀, a₁, a₂][j]'(Nat.lt_of_succ_lt hj)) := by
  simp only [List.length_cons, List.length_nil] at hj
  rcases j with _ | _ | _ <;> [exact h0; exact h1; omega]

/-- Base `b = 11`, exponent `e = 2`: `[74, 100, 82]` and `[5, 25, 13]` are canonical unhappy root
cycles of length `3`, and their finite `3`-digit component graphs are unicyclic. -/
theorem isUnhappyRootCycle_two_eleven_74_100_82 : IsUnhappyRootCycle 2 11 [74, 100, 82] :=
  ⟨by simp, by decide, by decide, by decide, list_three_step_check (by decide) (by decide),
    by decide, by decide⟩

theorem isUnhappyRootCycle_two_eleven_5_25_13 : IsUnhappyRootCycle 2 11 [5, 25, 13] :=
  ⟨by simp, by decide, by decide, by decide, list_three_step_check (by decide) (by decide),
    by decide, by decide⟩

theorem isUnicyclic_finiteUnhappyCompGraph_two_eleven_74_100_82 :
    (finiteUnhappyCompGraph 2 11 3 [74, 100, 82]).IsUnicyclic :=
  isUnicyclic_finiteUnhappyCompGraph (by omega) isUnhappyRootCycle_two_eleven_74_100_82
    (by decide) (by simp)

theorem isUnicyclic_finiteUnhappyCompGraph_two_eleven_5_25_13 :
    (finiteUnhappyCompGraph 2 11 3 [5, 25, 13]).IsUnicyclic :=
  isUnicyclic_finiteUnhappyCompGraph (by omega) isUnhappyRootCycle_two_eleven_5_25_13
    (by decide) (by simp)

/-- Nonlinear `2`-digit `3`-cycle system equivalence (Section 4.3): for `b > 1` and base-`b`
digits `x₀, x₁, y₀, y₁, z₀, z₁ < b`, the quadratic digit system
`(y₀^2 + y₁^2 = b * x₁ + x₀) ∧ (z₀^2 + z₁^2 = b * y₁ + y₀) ∧ (x₀^2 + x₁^2 = b * z₁ + z₀)`
holds if and only if `S_{2,b}(Y) = X ∧ S_{2,b}(Z) = Y ∧ S_{2,b}(X) = Z`. -/
theorem nonlinear_three_cycle_system_iff {b x₀ x₁ y₀ y₁ z₀ z₁ : ℕ} (hb : 1 < b)
    (hx₀ : x₀ < b) (hx₁ : x₁ < b) (hy₀ : y₀ < b) (hy₁ : y₁ < b) (hz₀ : z₀ < b) (hz₁ : z₁ < b) :
    let X := b * x₁ + x₀; let Y := b * y₁ + y₀; let Z := b * z₁ + z₀
    (y₀ ^ 2 + y₁ ^ 2 = X ∧ z₀ ^ 2 + z₁ ^ 2 = Y ∧ x₀ ^ 2 + x₁ ^ 2 = Z) ↔
      (happyFn 2 b Y = X ∧ happyFn 2 b Z = Y ∧ happyFn 2 b X = Z) := by
  intro X Y Z
  have hX : happyFn 2 b X = x₀ ^ 2 + x₁ ^ 2 := by
    rw [show X = x₀ + b * x₁ by dsimp [X]; ring]; exact happyFn_two_digits (by omega) hb hx₀ hx₁
  have hY : happyFn 2 b Y = y₀ ^ 2 + y₁ ^ 2 := by
    rw [show Y = y₀ + b * y₁ by dsimp [Y]; ring]; exact happyFn_two_digits (by omega) hb hy₀ hy₁
  have hZ : happyFn 2 b Z = z₀ ^ 2 + z₁ ^ 2 := by
    rw [show Z = z₀ + b * z₁ by dsimp [Z]; ring]; exact happyFn_two_digits (by omega) hb hz₀ hz₁
  rw [hX, hY, hZ]

/-- Verification that `(5, 13, 25)` at `b = 11` solves the `2`-digit `3`-cycle system. -/
theorem nonlinear_three_cycle_system_eleven_5_13_25 :
    let X := 11 * 0 + 5; let Y := 11 * 1 + 2; let Z := 11 * 2 + 3
    (2 ^ 2 + 1 ^ 2 = X ∧ 3 ^ 2 + 2 ^ 2 = Y ∧ 5 ^ 2 + 0 ^ 2 = Z) ∧
      (happyFn 2 11 Y = X ∧ happyFn 2 11 Z = Y ∧ happyFn 2 11 X = Z) := by
  have hsys : 2 ^ 2 + 1 ^ 2 = 11 * 0 + 5 ∧ 3 ^ 2 + 2 ^ 2 = 11 * 1 + 2 ∧
      5 ^ 2 + 0 ^ 2 = 11 * 2 + 3 := by decide
  exact ⟨hsys, (nonlinear_three_cycle_system_iff (b := 11) (x₀ := 5) (x₁ := 0) (y₀ := 2)
    (y₁ := 1) (z₀ := 3) (z₁ := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mp hsys⟩

/-- Verification that `(74, 82, 100)` at `b = 11` solves the `2`-digit `3`-cycle system. -/
theorem nonlinear_three_cycle_system_eleven_74_82_100 :
    let X := 11 * 6 + 8; let Y := 11 * 7 + 5; let Z := 11 * 9 + 1
    (5 ^ 2 + 7 ^ 2 = X ∧ 1 ^ 2 + 9 ^ 2 = Y ∧ 8 ^ 2 + 6 ^ 2 = Z) ∧
      (happyFn 2 11 Y = X ∧ happyFn 2 11 Z = Y ∧ happyFn 2 11 X = Z) := by
  have hsys : 5 ^ 2 + 7 ^ 2 = 11 * 6 + 8 ∧ 1 ^ 2 + 9 ^ 2 = 11 * 7 + 5 ∧
      8 ^ 2 + 6 ^ 2 = 11 * 9 + 1 := by decide
  exact ⟨hsys, (nonlinear_three_cycle_system_iff (b := 11) (x₀ := 8) (x₁ := 6) (y₀ := 5)
    (y₁ := 7) (z₀ := 1) (z₁ := 9) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mp hsys⟩

/-- Base `b = 7`, exponent `e = 2`: `[2, 4, 16, 8]` is a canonical unhappy root cycle of length
`4`, and $\mathcal{C}_{2,7}^3[2, 4, 16, 8]$ is unicyclic. -/
theorem isUnhappyRootCycle_two_seven_2_4_16_8 : IsUnhappyRootCycle 2 7 [2, 4, 16, 8] := by
  refine ⟨by simp, by decide, by decide, by decide, fun j hj ↦ ?_, by decide, by decide⟩
  simp only [List.length_cons, List.length_nil] at hj
  rcases j with _ | _ | _ | _
  · exact (by decide : happyFn 2 7 2 = 4).symm
  · exact (by decide : happyFn 2 7 4 = 16).symm
  · exact (by decide : happyFn 2 7 16 = 8).symm
  · omega

theorem isUnicyclic_finiteUnhappyCompGraph_two_seven_2_4_16_8 :
    (finiteUnhappyCompGraph 2 7 3 [2, 4, 16, 8]).IsUnicyclic :=
  isUnicyclic_finiteUnhappyCompGraph (by omega) isUnhappyRootCycle_two_seven_2_4_16_8
    (by decide) (by simp)

end Papers.arxiv_2410_13990
