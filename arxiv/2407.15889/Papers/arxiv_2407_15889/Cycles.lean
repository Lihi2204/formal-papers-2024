module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15889.Prelims
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Directed Cycles (`arXiv:2407.15889`)

This module formalizes Section 3.2 (directed simple cycles) of David Ji, Michael Li, and
Daniel Wang, *Periods and atomic firing sequences of parallel chip-firing games on directed
graphs* (`arXiv:2407.15889`).

We define the simple directed cycle `directedCycle n` on `Fin n` (with directed arcs
`v + 1 → v` modulo `n` whenever `2 ≤ n`), establish its basic structural properties (looplessness,
unit outdegree and indegree, strong connectivity, and orientation of `SimpleGraph.cycleGraph n` for
`3 ≤ n`), show that any vertex holding strictly more than `1` chip in the periodic regime forces
period `1`, and prove that the realizable parallel chip-firing periods on `directedCycle n` are
precisely the positive divisors of `n`.

All results are proved under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers (`Digraph`, `SimpleGraph.cycleGraph`, `Digraph.parallelStep`, `Digraph.parallelOrbit`,
`Digraph.parallelPeriod`, and `Digraph.parallelPeriodicOrbit`).

## Main declarations

- `Papers.arxiv_2407_15889.directedCycle`,
  `Papers.arxiv_2407_15889.directedCycle_def`,
  `Papers.arxiv_2407_15889.directedCycle_adj`,
  `Papers.arxiv_2407_15889.directedCycle_adj_iff_add_one`,
  `Papers.arxiv_2407_15889.directedCycle_isLoopless`,
  `Papers.arxiv_2407_15889.directedCycle_outDegree`,
  `Papers.arxiv_2407_15889.directedCycle_inDegree`,
  `Papers.arxiv_2407_15889.directedCycle_isStronglyConnected`,
  `Papers.arxiv_2407_15889.directedCycle_isOrientationOf`
- `Papers.arxiv_2407_15889.cycle_period_one_of_one_lt`
- `Papers.arxiv_2407_15889.directedCycle_parallelOrbit_of_le_one`,
  `Papers.arxiv_2407_15889.directedCycle_parallelOrbit_of_le_one_ofNat`,
  `Papers.arxiv_2407_15889.cycle_period_iff_dvd`

## Source correspondence

Corresponds to `sn-article.tex`:
- Section 3.2 (lines 368–370): `directedCycle`, `directedCycle_def`, `directedCycle_adj`,
  `directedCycle_adj_iff_add_one`, `directedCycle_isLoopless`, `directedCycle_outDegree`,
  `directedCycle_inDegree`, `directedCycle_isStronglyConnected`, `directedCycle_isOrientationOf`.
- Lemma 3.4 (`\label{c=1}`, lines 371–378): `cycle_period_one_of_one_lt`.
- Theorem 3.5 (`\label{cycles}`, lines 382–393): `directedCycle_parallelOrbit_of_le_one`,
  `directedCycle_parallelOrbit_of_le_one_ofNat`, `cycle_period_iff_dvd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15889

open Finset Function Relation

/-! ### 1. The Directed Cycle Digraph -/

section DirectedCycle

/-- The simple directed cycle on `n` vertices, with an arc from `v + 1` to `v` modulo `n`
whenever `2 ≤ n` (and empty when `n < 2`). -/
def directedCycle (n : ℕ) : Digraph (Fin n) where
  Adj u v := 2 ≤ n ∧ (v.val + 1) % n = u.val

/-- Definitional unfolding of `directedCycle`. -/
theorem directedCycle_def (n : ℕ) :
    directedCycle n = ⟨fun u v : Fin n ↦ 2 ≤ n ∧ (v.val + 1) % n = u.val⟩ := by
  rfl

/-- Adjacency characterization for `directedCycle`. -/
@[simp]
theorem directedCycle_adj (n : ℕ) (u v : Fin n) :
    (directedCycle n).Adj u v ↔ 2 ≤ n ∧ (v.val + 1) % n = u.val := by
  rfl

/-- When `NeZero n` is available, adjacency in `directedCycle n` is `2 ≤ n ∧ v + 1 = u`. -/
theorem directedCycle_adj_iff_add_one {n : ℕ} [NeZero n] (u v : Fin n) :
    (directedCycle n).Adj u v ↔ 2 ≤ n ∧ v + 1 = u := by
  rw [directedCycle_adj]
  refine and_congr_right fun hn ↦ ?_
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- `directedCycle n` is loopless for every `n : ℕ`. -/
theorem directedCycle_isLoopless (n : ℕ) : (directedCycle n).IsLoopless := by
  intro v hv
  rw [directedCycle_adj] at hv
  rcases hv with ⟨hn, hadd⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt v.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hadd
    omega
  · rw [Nat.succ_eq_add_one] at heq
    rw [heq, Nat.mod_self] at hadd
    omega

/-- Every vertex of `directedCycle n` (`2 ≤ n`) has outdegree `1`. -/
theorem directedCycle_outDegree {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (directedCycle n).outDegree v = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [Digraph.outDegree_def]
  have hset : (directedCycle n).outNeighborSet v = {v - 1} := by
    ext w
    simp only [Digraph.mem_outNeighborSet_iff, directedCycle_adj_iff_add_one,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ eq_sub_of_add_eq h, fun h ↦ ⟨hn, by rw [h, sub_add_cancel]⟩⟩
  rw [hset, Set.ncard_singleton]

/-- Every vertex of `directedCycle n` (`2 ≤ n`) has indegree `1`. -/
theorem directedCycle_inDegree {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (directedCycle n).inDegree v = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [Digraph.inDegree_def]
  have hset : (directedCycle n).inNeighborSet v = {v + 1} := by
    ext u
    simp only [Digraph.mem_inNeighborSet_iff, directedCycle_adj_iff_add_one,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hn, h.symm⟩⟩
  rw [hset, Set.ncard_singleton]

/-- `directedCycle n` is strongly connected whenever `2 ≤ n`. -/
theorem directedCycle_isStronglyConnected {n : ℕ} (hn : 2 ≤ n) :
    (directedCycle n).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  let shift (v : Fin n) (k : ℕ) : Fin n := ⟨(v.val + k) % n, Nat.mod_lt _ (by omega)⟩
  have hstep : ∀ k : ℕ, ∀ v : Fin n,
      ReflTransGen (directedCycle n).Adj (shift v k) v := by
    intro k v
    induction k with
    | zero =>
      have h0 : shift v 0 = v := Fin.ext (by simp [shift, Nat.mod_eq_of_lt v.isLt])
      rw [h0]
    | succ k ih =>
      have hadj : (directedCycle n).Adj (shift v (k + 1)) (shift v k) := by
        rw [directedCycle_adj]
        refine ⟨hn, ?_⟩
        dsimp only [shift]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact ReflTransGen.head hadj ih
  intro u v
  have heq : shift v ((n - v.val) + u.val) = u := by
    apply Fin.ext
    dsimp [shift]
    have hsum : v.val + ((n - v.val) + u.val) = n + u.val := by omega
    rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
  simpa [heq] using hstep ((n - v.val) + u.val) v

/-- For `3 ≤ n`, `directedCycle n` is an orientation of `SimpleGraph.cycleGraph n`. -/
theorem directedCycle_isOrientationOf {n : ℕ} (hn : 3 ≤ n) :
    (directedCycle n).IsOrientationOf (SimpleGraph.cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  rw [Digraph.isOrientationOf_iff]
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    rw [directedCycle_adj_iff_add_one] at huv hvu
    have hsum : v + (1 + 1) = v + 0 := by
      rw [← add_assoc, huv.2, hvu.2, add_zero]
    have h11 : (1 : Fin n) + 1 = 0 := add_left_cancel hsum
    have hval := congrArg Fin.val h11
    rw [Fin.val_add, Fin.val_one', Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
    omega
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    subst hm
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      directedCycle_adj_iff_add_one, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact Or.inl (sub_eq_iff_eq_add'.mpr h.symm)
      · exact Or.inr (sub_eq_iff_eq_add'.mpr h.symm)
    · intro h
      refine ⟨?_, ?_⟩
      · intro heq
        subst heq
        rcases h with h1 | h1 <;> rw [sub_self] at h1
        all_goals
          have hval := congrArg Fin.val h1
          simp only [Fin.val_zero, Fin.val_one] at hval
          omega
      · rcases h with h1 | h1
        · exact Or.inl ⟨by omega, (sub_eq_iff_eq_add'.mp h1).symm⟩
        · exact Or.inr ⟨by omega, (sub_eq_iff_eq_add'.mp h1).symm⟩

end DirectedCycle

/-! ### 2. High-Chip Stabilization to Period One -/

section PeriodOne

private lemma parallelStep_directedCycle {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (v : Fin n) :
    (directedCycle n).parallelStep d v =
      (if 1 ≤ d v then d v - 1 else d v) +
        if 1 ≤ d ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ then 1 else 0 := by
  classical
  let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  rw [Digraph.parallelStep_apply, directedCycle_outDegree hn v]
  congr 1
  have hfil :
      @Finset.filter (Fin n) (fun u ↦ (directedCycle n).Adj u v) (Classical.decPred _)
          Finset.univ =
        {w} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, directedCycle_adj,
      Finset.mem_singleton, Fin.ext_iff, w]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hn, h.symm⟩⟩
  rw [hfil, Finset.sum_singleton, directedCycle_outDegree hn w]

private lemma directedCycle_step_le_of_one_le {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} {v : Fin n}
    (hv : 1 ≤ d v) :
    (directedCycle n).parallelStep d v ≤ d v := by
  rw [parallelStep_directedCycle hn]
  split_ifs <;> omega

private lemma directedCycle_step_le_one {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} {v : Fin n}
    (hv : d v ≤ 1) :
    (directedCycle n).parallelStep d v ≤ 1 := by
  rw [parallelStep_directedCycle hn]
  split_ifs <;> omega

private lemma directedCycle_orbit_le_one_of_le_one {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {v : Fin n} (hv : d v ≤ 1) (k : ℕ) :
    (directedCycle n).parallelOrbit d k v ≤ 1 := by
  induction k with
  | zero =>
    rw [Digraph.parallelOrbit_zero]
    exact hv
  | succ k ih =>
    rw [Digraph.parallelOrbit_succ]
    exact directedCycle_step_le_one hn ih

/-- In a parallel chip-firing game on `directedCycle n` (`2 ≤ n`), if some vertex holds strictly
more than `1` chip at some round of the periodic regime, then the minimal period is `1`. -/
theorem cycle_period_one_of_one_lt {n : ℕ} (hn : 2 ≤ n) (c₀ : Fin n → ℕ)
    (h : ∃ t : ℕ, ∃ v : Fin n, 1 < (directedCycle n).parallelPeriodicOrbit c₀ t v) :
    (directedCycle n).parallelPeriod c₀ = 1 := by
  obtain ⟨t, v₀, hgt⟩ := h
  let c : ℕ → Fin n → ℕ := (directedCycle n).parallelPeriodicOrbit c₀
  let T : ℕ := (directedCycle n).parallelPeriod c₀
  have hT : 0 < T := (directedCycle n).parallelPeriod_pos c₀
  have hper_mul : ∀ s m : ℕ, c (s + m * T) = c s := by
    intro s m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      dsimp only [c, T]
      rw [(directedCycle n).parallelPeriodicOrbit_add_parallelPeriod c₀]
      exact ih
  have hstep_c : ∀ s : ℕ, c (s + 1) = (directedCycle n).parallelStep (c s) :=
    fun s ↦ (directedCycle n).parallelPeriodicOrbit_succ c₀ s
  have horb_c : ∀ s k : ℕ, c (s + k) = (directedCycle n).parallelOrbit (c s) k := by
    intro s k
    induction k with
    | zero => rw [Nat.add_zero, Digraph.parallelOrbit_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, hstep_c, ih, Digraph.parallelOrbit_succ]
  have hgt_ge : ∀ s : ℕ, t ≤ s → 1 < c s v₀ := by
    intro s hs
    by_contra hle
    have hle1 : c s v₀ ≤ 1 := Nat.le_of_not_lt hle
    let k : ℕ := t + (s + 1) * T - s
    have hsk : s + k = t + (s + 1) * T := by
      have hle_sum : s ≤ t + (s + 1) * T := by
        have hmul : s + 1 ≤ (s + 1) * T := Nat.le_mul_of_pos_right (s + 1) hT
        omega
      exact Nat.add_sub_cancel' hle_sum
    have horb_le : (directedCycle n).parallelOrbit (c s) k v₀ ≤ 1 :=
      directedCycle_orbit_le_one_of_le_one hn hle1 k
    rw [← horb_c s k, hsk, hper_mul t (s + 1)] at horb_le
    dsimp only [c] at horb_le
    omega
  have hconst_of_ge : ∀ w : Fin n, (∀ s : ℕ, t ≤ s → 1 ≤ c s w) →
      ∀ s : ℕ, t ≤ s → c (s + 1) w = c s w := by
    intro w hw s hs
    have hmono : ∀ j : ℕ, c (s + j) w ≤ c s w := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [← Nat.add_assoc, hstep_c]
        exact (directedCycle_step_le_of_one_le hn (hw (s + j) (by omega))).trans ih
    have hle1 : c (s + 1) w ≤ c s w := hmono 1
    have hle2 : c s w ≤ c (s + 1) w := by
      have hper1 : c (s + T) w = c s w := by
        simpa [one_mul] using congrFun (hper_mul s 1) w
      have heqT : s + T = (s + 1) + (T - 1) := by omega
      rw [← hper1, heqT]
      have hmono' : ∀ j : ℕ, c (s + 1 + j) w ≤ c (s + 1) w := by
        intro j
        induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rw [← Nat.add_assoc, hstep_c]
          exact (directedCycle_step_le_of_one_le hn (hw (s + 1 + j) (by omega))).trans ih
      exact hmono' (T - 1)
    exact le_antisymm hle1 hle2
  let shift (k : ℕ) : Fin n := ⟨(v₀.val + k) % n, Nat.mod_lt _ (by omega)⟩
  have hshift_succ : ∀ k : ℕ,
      (⟨((shift k).val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = shift (k + 1) := by
    intro k
    apply Fin.ext
    dsimp [shift]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hwalk : ∀ k : ℕ, ∀ s : ℕ, t ≤ s → 1 ≤ c s (shift k) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have h0 : shift 0 = v₀ := Fin.ext (by simp [shift, Nat.mod_eq_of_lt v₀.isLt])
      rw [h0]
      exact (hgt_ge s hs).le
    | succ k ih =>
      intro s hs
      have hfix : c (s + 1) (shift k) = c s (shift k) :=
        hconst_of_ge (shift k) ih s hs
      have h1 : 1 ≤ c s (shift k) := ih s hs
      rw [hstep_c, parallelStep_directedCycle hn, hshift_succ k] at hfix
      by_cases hnxt : 1 ≤ c s (shift (k + 1))
      · exact hnxt
      · exfalso
        split_ifs at hfix
        omega
  have hall_one : ∀ v : Fin n, ∀ s : ℕ, t ≤ s → 1 ≤ c s v := by
    intro v s hs
    have heq : shift ((n - v₀.val) + v.val) = v := by
      apply Fin.ext
      dsimp [shift]
      have hsum : v₀.val + ((n - v₀.val) + v.val) = n + v.val := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
    simpa [heq] using hwalk ((n - v₀.val) + v.val) s hs
  have hall_const : ∀ v : Fin n, ∀ s : ℕ, t ≤ s → c (s + 1) v = c s v :=
    fun v s hs ↦ hconst_of_ge v (hall_one v) s hs
  have hfix0 : (directedCycle n).parallelStep (c 0) = c 0 := by
    ext v
    have hmul_le : t ≤ t * T := Nat.le_mul_of_pos_right t hT
    have h1 : c (t * T + 1) v = c (t * T) v := hall_const v (t * T) hmul_le
    have hc0 : c (t * T) v = c 0 v := by
      simpa [zero_add] using congrFun (hper_mul 0 t) v
    have hc1 : c (t * T + 1) v = c 1 v := by
      simpa [Nat.add_comm 1 (t * T)] using congrFun (hper_mul 1 t) v
    rw [← hstep_c 0, ← hc1, h1, hc0]
  exact ((directedCycle n).parallelPeriod_eq_one_iff_step_eq c₀).mpr hfix0

end PeriodOne

/-! ### 3. Characterization of Realizable Periods on Directed Cycles -/

section CyclePeriods

/-- When every vertex initially holds at most `1` chip, the parallel orbit on `directedCycle n`
shifts the initial configuration along the cycle by `t` steps modulo `n`. -/
theorem directedCycle_parallelOrbit_of_le_one {n : ℕ} (hn : 2 ≤ n) {c₀ : Fin n → ℕ}
    (hc₀ : ∀ v, c₀ v ≤ 1) (t : ℕ) (v : Fin n) :
    (directedCycle n).parallelOrbit c₀ t v =
      c₀ ⟨(v.val + t) % n, Nat.mod_lt _ (by omega)⟩ := by
  induction t generalizing v with
  | zero =>
    rw [Digraph.parallelOrbit_zero, Nat.add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt v.isLt).symm
  | succ t ih =>
    let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    rw [Digraph.parallelOrbit_succ, parallelStep_directedCycle hn, ih v]
    change (if 1 ≤ c₀ ⟨(v.val + t) % n, _⟩ then c₀ ⟨(v.val + t) % n, _⟩ - 1
        else c₀ ⟨(v.val + t) % n, _⟩) +
      (if 1 ≤ (directedCycle n).parallelOrbit c₀ t w then 1 else 0) = _
    rw [ih w]
    have hwrap : (w.val + t) % n = (v.val + (t + 1)) % n := by
      dsimp [w]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]
    have hw_eq : (⟨(w.val + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(v.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hwrap
    rw [hw_eq]
    have hv : c₀ ⟨(v.val + t) % n, Nat.mod_lt _ (by omega)⟩ ≤ 1 := hc₀ _
    have hvn : c₀ ⟨(v.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩ ≤ 1 := hc₀ _
    split_ifs <;> omega

/-- Variant of `directedCycle_parallelOrbit_of_le_one` written using `Fin.ofNat` when
`NeZero n` is available. -/
theorem directedCycle_parallelOrbit_of_le_one_ofNat {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {c₀ : Fin n → ℕ} (hc₀ : ∀ v, c₀ v ≤ 1) (t : ℕ) (v : Fin n) :
    (directedCycle n).parallelOrbit c₀ t v = c₀ (v + Fin.ofNat n t) := by
  rw [directedCycle_parallelOrbit_of_le_one hn hc₀ t v]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

/-- A positive natural number `T` occurs as the minimal period of a parallel chip-firing game on
`directedCycle n` (`2 ≤ n`) if and only if `0 < T` and `T ∣ n`. -/
theorem cycle_period_iff_dvd {n : ℕ} (hn : 2 ≤ n) (T : ℕ) :
    (∃ c₀ : Fin n → ℕ, (directedCycle n).parallelPeriod c₀ = T) ↔ 0 < T ∧ T ∣ n := by
  constructor
  · rintro ⟨c₀, rfl⟩
    have hT : 0 < (directedCycle n).parallelPeriod c₀ := (directedCycle n).parallelPeriod_pos c₀
    refine ⟨hT, ?_⟩
    by_cases h1 : (directedCycle n).parallelPeriod c₀ = 1
    · exact h1 ▸ one_dvd n
    · have hle : ∀ t : ℕ, ∀ v : Fin n, (directedCycle n).parallelPeriodicOrbit c₀ t v ≤ 1 := by
        intro t v
        by_contra hgt
        exact h1 (cycle_period_one_of_one_lt hn c₀ ⟨t, v, Nat.lt_of_not_le hgt⟩)
      let c' : Fin n → ℕ := (directedCycle n).parallelPeriodicOrbit c₀ 0
      have hc' : ∀ v : Fin n, c' v ≤ 1 := hle 0
      have horb_c' : ∀ k : ℕ,
          (directedCycle n).parallelPeriodicOrbit c₀ k = (directedCycle n).parallelOrbit c' k := by
        intro k
        dsimp only [c']
        rw [Digraph.parallelPeriodicOrbit_def, Digraph.parallelPeriodicOrbit_zero,
          Digraph.parallelOrbit_add]
      have hper_n : ∀ t ≥ (directedCycle n).parallelPreperiod c₀,
          (directedCycle n).parallelOrbit c₀ (t + n) = (directedCycle n).parallelOrbit c₀ t := by
        intro t ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [Nat.add_assoc, ← (directedCycle n).parallelPeriodicOrbit_def,
          ← (directedCycle n).parallelPeriodicOrbit_def, horb_c' (k + n), horb_c' k]
        ext v
        rw [directedCycle_parallelOrbit_of_le_one hn hc' (k + n) v,
          directedCycle_parallelOrbit_of_le_one hn hc' k v]
        congr 1
        apply Fin.ext
        dsimp only
        rw [← Nat.add_assoc, Nat.add_mod_right]
      exact (directedCycle n).parallelPeriod_dvd_of_periodic (by omega : 0 < n) hper_n
  · rintro ⟨hT, hdvd⟩
    let c₀ : Fin n → ℕ := fun v ↦ if v.val % T = 0 then 1 else 0
    refine ⟨c₀, ?_⟩
    have hc₀ : ∀ v : Fin n, c₀ v ≤ 1 := fun v ↦ by dsimp [c₀]; split_ifs <;> omega
    have horb : ∀ t : ℕ, ∀ v : Fin n,
        (directedCycle n).parallelOrbit c₀ t v = if (v.val + t) % T = 0 then 1 else 0 := by
      intro t v
      rw [directedCycle_parallelOrbit_of_le_one hn hc₀ t v]
      dsimp [c₀]
      rw [Nat.mod_mod_of_dvd _ hdvd]
    have hper : ∀ t ≥ 0,
        (directedCycle n).parallelOrbit c₀ (t + T) = (directedCycle n).parallelOrbit c₀ t := by
      intro t _
      ext v
      rw [horb (t + T) v, horb t v, ← Nat.add_assoc, Nat.add_mod_right]
    refine (directedCycle n).parallelPeriod_eq_of_periodic hT hper ?_
    intro T' hT' hper'
    have h0 := congrFun (hper' 0 (Nat.le_refl 0)) ⟨0, by omega⟩
    rw [zero_add, horb T' ⟨0, by omega⟩, horb 0 ⟨0, by omega⟩] at h0
    simp only [Nat.zero_add, Nat.zero_mod, ↓reduceIte] at h0
    have hmod0 : T' % T = 0 := by
      by_contra hne
      simp [hne] at h0
    exact Nat.le_of_dvd hT' (Nat.dvd_of_mod_eq_zero hmod0)

end CyclePeriods

end Papers.arxiv_2407_15889
