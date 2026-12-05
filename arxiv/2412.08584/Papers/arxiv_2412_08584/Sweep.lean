module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08584.Defs
public import Papers.arxiv_2412_08584.ConeCover
public import Papers.arxiv_2412_08584.DomTree
public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane Sweep Sparse-Graph Construction and Correctness (`arXiv:2412.08584`)

This module implements **Steps 0 and 1** (`main.tex:216–249`) of the Kaymakov–Malyshev algorithm
inside `Cslib.Algorithms.Lean.TimeM ℕ` for every dimension $d = k + 2 \ge 2$, and proves the
correctness and $O(n \log^{d-1} n)$ time complexity of Step 1 (`main.tex:253–271`):

* For each sign vector $\alpha \in B_d$ and cone index $i \in \mathrm{ConeIdx}\, d$, **Step 1.1**
  transforms $P$ by $A_{d,-\alpha,i}$ and builds a deletions-only dominance tree `DomTree n k`.
* **Step 1.2** sorts $P$ in nondecreasing order of the linear sweep functional `alphaScore α`.
* **Step 1.3** sweeps over $s \in P$, querying
  $P(s) = \{x \in P' \setminus \{s\} \mid A_{d,-\alpha,i} s \le A_{d,-\alpha,i} x\}$, emitting the
  edge $\{s, s''\}$ to the $l_1$-nearest point $s'' \in P(s)$ when $P(s) \neq \emptyset$, and
  deleting all of $P(s)$ from the dominance tree.

Using strong induction on pairwise $l_1$-distances together with **Lemma 3.1** and
the strict $l_1$-proximity property of the Yao cones (`yaoCone_hasStrictProximity`), we prove the
**bottleneck-walk theorem** (`sweepAllCones_bottleneck_walk`): for any injective point set
$P : \mathrm{Fin}\, n \to \mathrm{Point}\, (k + 2)$ and any $u, v \in \mathrm{Fin}\, n$, the sparse
graph constructed by Step 1 contains a walk from $u$ to $v$ whose every edge has weight at most
$\|P(u), P(v)\|_1$.

## Main definitions

* `sweepConeTime`: Steps 1.1–1.3 for a single cone $(\alpha, i)$.
* `sweepAllConesTime`: Steps 0 and 1 across all $2^d \cdot k_d$ cones.
* `sweepAllConesConst`: explicit constant depending only on $d = k + 2$.

## Main results

* `sweepAllCones_length_le`: at most $2^d \cdot k_d \cdot n$ edges (`main.tex:271`).
* `sweepAllCones_edges_valid`: every emitted edge has distinct endpoints and exact $l_1$-weight.
* `sweepAllCones_time_le`: total Step 0 + Step 1 time is
  `≤ sweepAllConesConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepAllConesConst k`.
* `sweepAllCones_bottleneck_walk`: every pair `(u, v)` is connected in the sparse graph by a walk
  whose edges all have weight `≤ dist (P u) (P v)`.
-/

public section

namespace Papers.arxiv_2412_08584

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Algorithms.Lean.Kruskal (WeightedEdge toSimpleGraph)

/-! ### Helper `TimeM` primitives for Step 1.3 -/

/-- Filter out `s` from `xs`, charging `xs.length + 1` ticks. -/
def filterNotSelfTime {n : ℕ} (s : Fin n) (xs : List (Fin n)) : TimeM ℕ (List (Fin n)) :=
  ⟨xs.filter (fun x => decide (x ≠ s)), xs.length + 1⟩

@[simp]
private theorem filterNotSelfTime_ret {n : ℕ} (s : Fin n) (xs : List (Fin n)) :
    (filterNotSelfTime s xs).ret = xs.filter (fun x => decide (x ≠ s)) := by
  unfold filterNotSelfTime
  rfl

@[simp]
private theorem filterNotSelfTime_time {n : ℕ} (s : Fin n) (xs : List (Fin n)) :
    (filterNotSelfTime s xs).time = xs.length + 1 := by
  unfold filterNotSelfTime
  rfl

private theorem length_le_filter_ne_add_one {n : ℕ} (s : Fin n) {xs : List (Fin n)}
    (hnod : xs.Nodup) :
    xs.length ≤ (xs.filter (fun x => decide (x ≠ s))).length + 1 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hnod
    by_cases has : a = s
    · subst has
      have hfilt : rest.filter (fun x => decide (x ≠ a)) = rest := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [decide_eq_true_eq]
        exact fun h => ha_not (h ▸ hx)
      rw [List.filter_cons_of_neg (by simp), hfilt]
      simp
    · have hdec : decide (a ≠ s) = true := decide_eq_true has
      simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
      have := ih hrest
      omega

/-- Linear scan helper for finding an element of `xs` minimizing `dist (P s) (P ·)`, charging
`k + 4` ticks per element (computing $l_1$-distance in `k + 2` dimensions + comparison). -/
noncomputable def nearestScanTime {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n) :
    Fin n → ℝ → List (Fin n) → TimeM ℕ (Fin n)
  | best, _, [] => ⟨best, 1⟩
  | best, bestDist, x :: rest =>
      let d := dist (P s) (P x)
      do
        TimeM.tick (k + 4)
        if realLeBool d bestDist then
          nearestScanTime P s x d rest
        else
          nearestScanTime P s best bestDist rest

private theorem nearestScanTime_spec {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n)
    (best : Fin n) (xs : List (Fin n)) :
    let b := (nearestScanTime P s best (dist (P s) (P best)) xs).ret
    (b = best ∨ b ∈ xs) ∧
      dist (P s) (P b) ≤ dist (P s) (P best) ∧
      ∀ x ∈ xs, dist (P s) (P b) ≤ dist (P s) (P x) := by
  induction xs generalizing best with
  | nil =>
    simp [nearestScanTime]
  | cons x rest ih =>
    by_cases hle : dist (P s) (P x) ≤ dist (P s) (P best)
    · have hb : realLeBool (dist (P s) (P x)) (dist (P s) (P best)) = true :=
        (realLeBool_eq_true _ _).mpr hle
      have hih := ih x
      simp only [nearestScanTime, hb, ↓reduceIte, TimeM.ret_bind] at hih ⊢
      refine ⟨?_, hih.2.1.trans hle, fun y hy => ?_⟩
      · rcases hih.1 with heq | hmem
        · rw [heq]
          exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x hmem)
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hih.2.1
        · exact hih.2.2 y hmem
    · have hb : realLeBool (dist (P s) (P x)) (dist (P s) (P best)) = false :=
        (realLeBool_eq_false _ _).mpr (lt_of_not_ge hle)
      have hgt : dist (P s) (P best) < dist (P s) (P x) := lt_of_not_ge hle
      have hih := ih best
      simp only [nearestScanTime, hb, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind] at hih ⊢
      refine ⟨?_, hih.2.1, fun y hy => ?_⟩
      · rcases hih.1 with h | hmem
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x hmem)
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hih.2.1.trans hgt.le
        · exact hih.2.2 y hmem

private theorem nearestScanTime_time_le {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n)
    (best : Fin n) (bestDist : ℝ) (xs : List (Fin n)) :
    (nearestScanTime P s best bestDist xs).time ≤ (k + 4) * xs.length + 1 := by
  induction xs generalizing best bestDist with
  | nil => simp [nearestScanTime]
  | cons x rest ih =>
    simp only [nearestScanTime, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · have := ih x (dist (P s) (P x))
      have : (k + 4) * (rest.length + 1) = (k + 4) + (k + 4) * rest.length := by ring
      omega
    · have := ih best bestDist
      have : (k + 4) * (rest.length + 1) = (k + 4) + (k + 4) * rest.length := by ring
      omega

/-- Find a closest point to `s` in `xs` under $l_1$-distance (`none` iff `xs = []`). -/
noncomputable def nearestInListTime {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n) :
    List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => ⟨none, 1⟩
  | x :: rest => do
      TimeM.tick (k + 3)
      let b ← nearestScanTime P s x (dist (P s) (P x)) rest
      pure (some b)

private theorem nearestInListTime_spec_nonempty {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n)
    {xs : List (Fin n)} (hne : xs ≠ []) :
    ∃ b : Fin n,
      (nearestInListTime P s xs).ret = some b ∧
      b ∈ xs ∧
      ∀ x ∈ xs, dist (P s) (P b) ≤ dist (P s) (P x) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    have h := nearestScanTime_spec P s x rest
    refine ⟨(nearestScanTime P s x (dist (P s) (P x)) rest).ret,
      by simp [nearestInListTime, TimeM.ret_bind], ?_, ?_⟩
    · rcases h.1 with heq | hmem
      · rw [heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem x hmem
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h.2.1
      · exact h.2.2 y hmem

private theorem nearestInListTime_eq_some {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n)
    {xs : List (Fin n)} {b : Fin n} (hb : (nearestInListTime P s xs).ret = some b) :
    b ∈ xs ∧ ∀ x ∈ xs, dist (P s) (P b) ≤ dist (P s) (P x) := by
  have hne : xs ≠ [] := by
    intro h
    subst h
    simp [nearestInListTime] at hb
  obtain ⟨b', hb', hmem, hmin⟩ := nearestInListTime_spec_nonempty P s hne
  rw [hb] at hb'
  cases hb'
  exact ⟨hmem, hmin⟩

private theorem nearestInListTime_time_le {k n : ℕ} (P : Fin n → Point (k + 2)) (s : Fin n)
    (xs : List (Fin n)) :
    (nearestInListTime P s xs).time ≤ (k + 4) * xs.length + 1 := by
  cases xs with
  | nil => simp [nearestInListTime]
  | cons x rest =>
    simp only [nearestInListTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons]
    have h := nearestScanTime_time_le P s x (dist (P s) (P x)) rest
    have hexp : (k + 4) * (rest.length + 1) = (k + 4) + (k + 4) * rest.length := by ring
    omega

/-- Delete all points in `xs` sequentially from `DomTree n k` (Step 1.3.3). -/
noncomputable def deleteListDomTree {k n : ℕ} (coords : Fin n → Fin (k + 2) → ℝ) :
    List (Fin n) → DomTree n k → TimeM ℕ (DomTree n k)
  | [], t => ⟨t, 1⟩
  | x :: rest, t => do
      let t1 ← deleteDomTree k coords x t
      deleteListDomTree coords rest t1

private theorem deleteListDomTree_valid {k n : ℕ} {coords : Fin n → Fin (k + 2) → ℝ}
    {S : Finset (Fin n)} :
    ∀ (xs : List (Fin n)) {A : Finset (Fin n)} {t : DomTree n k},
      DomTree.Valid k coords S A t →
      DomTree.Valid k coords S (A \ xs.toFinset) (deleteListDomTree coords xs t).ret
  | [], A, t, hv => by simpa [deleteListDomTree] using hv
  | x :: rest, A, t, hv => by
      simp only [deleteListDomTree, TimeM.ret_bind]
      have h1 := deleteDomTree_valid k hv x
      have h2 := deleteListDomTree_valid rest h1
      have hset : A.erase x \ rest.toFinset = A \ (x :: rest).toFinset := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons, not_or]
        tauto
      rwa [hset] at h2

private theorem deleteListDomTree_height {k n : ℕ} (coords : Fin n → Fin (k + 2) → ℝ) {H : ℕ} :
    ∀ (xs : List (Fin n)) {t : DomTree n k},
      DomTree.HeightLe k H t →
      DomTree.HeightLe k H (deleteListDomTree coords xs t).ret
  | [], t, hh => hh
  | x :: rest, t, hh => by
      simp only [deleteListDomTree, TimeM.ret_bind]
      exact deleteListDomTree_height coords rest (deleteDomTree_height k coords x hh)

private theorem deleteListDomTree_time_le {k n : ℕ} (coords : Fin n → Fin (k + 2) → ℝ) {H : ℕ} :
    ∀ (xs : List (Fin n)) {t : DomTree n k},
      DomTree.HeightLe k H t →
      (deleteListDomTree coords xs t).time ≤ xs.length * ((k + 1) * (H + 1) ^ (k + 1)) + 1
  | [], t, _ => by simp [deleteListDomTree]
  | x :: rest, t, hh => by
      simp only [deleteListDomTree, TimeM.time_bind, List.length_cons]
      have h1 := deleteDomTree_time_le k coords x hh
      have h2 := deleteListDomTree_time_le coords rest (deleteDomTree_height k coords x hh)
      have hexp :
          (rest.length + 1) * ((k + 1) * (H + 1) ^ (k + 1)) =
            (k + 1) * (H + 1) ^ (k + 1) + rest.length * ((k + 1) * (H + 1) ^ (k + 1)) := by ring
      omega

/-! ### Step 1.3 sweep loop and invariants -/

/-- Step 1.3 sweep loop over the ordered vertex list `rem` (`main.tex:236–248`):
for each `s ∈ rem`, queries `P(s)`, emits edge `(s, s'')` to the nearest `s'' ∈ P(s)` if
nonempty, and deletes `P(s)` from the dominance tree `t`. -/
noncomputable def sweepLoopTime {k n : ℕ} (P : Fin n → Point (k + 2))
    (coords : Fin n → Fin (k + 2) → ℝ) :
    List (Fin n) → DomTree n k → List (WeightedEdge n ℝ) →
      TimeM ℕ (DomTree n k × List (WeightedEdge n ℝ))
  | [], t, accEdges => ⟨(t, accEdges), 1⟩
  | s :: rest, t, accEdges => do
      -- Step 1.3.1: transform `s`, query dominance tree, remove `s`, find nearest `s''`
      TimeM.tick ((k + 2) * (k + 2) + 1)
      let qs ← queryDomTree k (coords s) t []
      let ps ← filterNotSelfTime s qs
      let bestOpt ← nearestInListTime P s ps
      -- Step 1.3.2: add edge `(s, s'')` if `P(s)` is nonempty
      TimeM.tick 1
      let accEdges' :=
        match bestOpt with
        | none => accEdges
        | some s'' => ⟨s, s'', dist (P s) (P s'')⟩ :: accEdges
      -- Step 1.3.3: delete `P(s)` from `t`
      let t' ← deleteListDomTree coords ps t
      sweepLoopTime P coords rest t' accEdges'

/-- Per-iteration step constant in `sweepLoopTime` (excluding deleted-element charges). -/
def sweepStepConst (k : ℕ) : ℕ :=
  (k + 2) * (k + 2) + 2 * k + 14

/-- Per-deleted-element charge constant in `sweepLoopTime`. -/
def sweepDelConst (k : ℕ) : ℕ :=
  2 * k + 10

private theorem sweepLoopTime_invariants {k n : ℕ} (P : Fin n → Point (k + 2))
    (coords : Fin n → Fin (k + 2) → ℝ) {H : ℕ} :
    ∀ (rem : List (Fin n)) (A : Finset (Fin n)) (t : DomTree n k)
      (accEdges : List (WeightedEdge n ℝ)),
      DomTree.Valid k coords Finset.univ A t →
      DomTree.HeightLe k H t →
      ∃ AFinal : Finset (Fin n),
        AFinal ⊆ A ∧
        DomTree.Valid k coords Finset.univ AFinal (sweepLoopTime P coords rem t accEdges).ret.1 ∧
        DomTree.HeightLe k H (sweepLoopTime P coords rem t accEdges).ret.1 ∧
        (∀ e ∈ accEdges, e ∈ (sweepLoopTime P coords rem t accEdges).ret.2) ∧
        (sweepLoopTime P coords rem t accEdges).ret.2.length ≤ accEdges.length + rem.length ∧
        (∀ e ∈ (sweepLoopTime P coords rem t accEdges).ret.2,
          e ∈ accEdges ∨ (e.u ≠ e.v ∧ e.weight = dist (P e.u) (P e.v))) ∧
        (sweepLoopTime P coords rem t accEdges).time ≤
          sweepStepConst k * rem.length * (H + 1) ^ (k + 1) +
            sweepDelConst k * (A.card - AFinal.card) * (H + 1) ^ (k + 1) + 1
  | [], A, t, accEdges, hv, hh => by
      refine ⟨A, Finset.Subset.rfl, hv, hh, fun e he => he, by simp [sweepLoopTime],
        fun e he => Or.inl he, by simp [sweepLoopTime]⟩
  | s :: rest, A, t, accEdges, hv, hh => by
      set qs := (queryDomTree k (coords s) t []).ret
      set ps := qs.filter (fun x => decide (x ≠ s))
      set bestOpt := (nearestInListTime P s ps).ret
      set accEdges' := match bestOpt with
        | none => accEdges
        | some s'' => ⟨s, s'', dist (P s) (P s'')⟩ :: accEdges
      set t' := (deleteListDomTree coords ps t).ret
      obtain ⟨res, hretQ, hnodQ, hmemQ⟩ := queryDomTree_spec k hv (coords s) []
      have hqs_eq : qs = res := by simpa [qs] using hretQ
      have hnod_qs : qs.Nodup := hqs_eq ▸ hnodQ
      have hnod_ps : ps.Nodup := hnod_qs.filter _
      have hps_sub_A : ps.toFinset ⊆ A := by
        intro x hx
        have h1 : x ∈ qs := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
        exact ((hmemQ x).mp (hqs_eq ▸ h1)).2.1
      have hps_card : ps.toFinset.card = ps.length := List.toFinset_card_of_nodup hnod_ps
      set A' := A \ ps.toFinset
      have hA'_sub : A' ⊆ A := Finset.sdiff_subset
      have hA'_card : A'.card + ps.length = A.card := by
        rw [← hps_card]
        exact Finset.card_sdiff_add_card_eq_card hps_sub_A
      have hv' : DomTree.Valid k coords Finset.univ A' t' :=
        deleteListDomTree_valid ps hv
      have hh' : DomTree.HeightLe k H t' :=
        deleteListDomTree_height coords ps hh
      obtain ⟨AFinal, hAF_sub, hvF, hhF, hacc_sub, hlenF, hedgeF, htimeF⟩ :=
        sweepLoopTime_invariants P coords rest A' t' accEdges' hv' hh'
      have hret_eq :
          (sweepLoopTime P coords (s :: rest) t accEdges).ret =
            (sweepLoopTime P coords rest t' accEdges').ret := by
        simp [sweepLoopTime, TimeM.ret_bind, qs, ps, bestOpt, accEdges', t']
      have hacc_grow : ∀ e ∈ accEdges, e ∈ accEdges' := by
        intro e he
        cases hbo : bestOpt with
        | none => simp [accEdges', hbo, he]
        | some s'' => simp [accEdges', hbo, he]
      have hlen_grow : accEdges'.length ≤ accEdges.length + 1 := by
        cases hbo : bestOpt with
        | none => simp [accEdges', hbo]
        | some s'' => simp [accEdges', hbo]
      have hedge_step : ∀ e ∈ accEdges',
          e ∈ accEdges ∨ (e.u ≠ e.v ∧ e.weight = dist (P e.u) (P e.v)) := by
        intro e he
        cases hbo : bestOpt with
        | none =>
          simp only [accEdges', hbo] at he
          exact Or.inl he
        | some s'' =>
          simp only [accEdges', hbo, List.mem_cons] at he
          rcases he with rfl | he'
          · right
            have hs''_mem : s'' ∈ ps := (nearestInListTime_eq_some P s hbo).1
            have hs''_ne : s'' ≠ s := of_decide_eq_true (List.mem_filter.mp hs''_mem).2
            exact ⟨Ne.symm hs''_ne, rfl⟩
          · exact Or.inl he'
      refine ⟨AFinal, hAF_sub.trans hA'_sub, hret_eq ▸ hvF, hret_eq ▸ hhF,
        fun e he => hret_eq ▸ hacc_sub e (hacc_grow e he), ?_, ?_, ?_⟩
      · rw [hret_eq, List.length_cons]
        omega
      · intro e he
        rw [hret_eq] at he
        rcases hedgeF e he with h1 | h2
        · exact hedge_step e h1
        · exact Or.inr h2
      · -- Time accounting for this step
        have hqT := (queryDomTree_time_le k hv hh (coords s) []).1
        simp only [List.length_nil, Nat.sub_zero] at hqT
        change (queryDomTree k (coords s) t []).time ≤
          (3 + 2 * k) * (H + 1) ^ (k + 1) + 3 * qs.length * (H + 1) at hqT
        have hqs_le : qs.length ≤ ps.length + 1 := length_le_filter_ne_add_one s hnod_qs
        have hnT := nearestInListTime_time_le P s ps
        have hdT := deleteListDomTree_time_le coords ps hh
        have hpow_ge1 : 1 ≤ (H + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (H + 1) (by omega)
        have hH_le_pow : H + 1 ≤ (H + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (H + 1)
        have hAF_card_le : AFinal.card ≤ A'.card := Finset.card_le_card hAF_sub
        have hcard_split : A.card - AFinal.card = ps.length + (A'.card - AFinal.card) := by omega
        set Ppow := (H + 1) ^ (k + 1)
        have hstep_work :
            ((k + 2) * (k + 2) + 1) + (queryDomTree k (coords s) t []).time +
              (qs.length + 1) + (nearestInListTime P s ps).time + 1 +
              (deleteListDomTree coords ps t).time ≤
            sweepStepConst k * Ppow + sweepDelConst k * ps.length * Ppow := by
          have hdT' : (deleteListDomTree coords ps t).time ≤ ps.length * ((k + 1) * Ppow) + 1 :=
            hdT
          have hq_out : 3 * qs.length * (H + 1) ≤ 3 * (ps.length + 1) * Ppow := by
            have h1 : 3 * qs.length ≤ 3 * (ps.length + 1) := by omega
            exact Nat.mul_le_mul h1 hH_le_pow
          have hq_out2 : 3 * (ps.length + 1) * Ppow = 3 * ps.length * Ppow + 3 * Ppow := by ring
          have hps_sum : ps.length + (k + 4) * ps.length = (k + 5) * ps.length := by ring
          have hps_lin : (k + 5) * ps.length ≤ (k + 5) * ps.length * Ppow :=
            Nat.le_mul_of_pos_right _ hpow_ge1
          have hconst_lin : (k + 2) * (k + 2) + 6 ≤ ((k + 2) * (k + 2) + 6) * Ppow :=
            Nat.le_mul_of_pos_right _ hpow_ge1
          have hstep_sum :
              sweepStepConst k * Ppow =
                ((k + 2) * (k + 2) + 6) * Ppow + (3 + 2 * k) * Ppow + 3 * Ppow + 2 * Ppow := by
            unfold sweepStepConst
            ring
          have hdel_sum :
              sweepDelConst k * ps.length * Ppow =
                3 * ps.length * Ppow + (k + 5) * ps.length * Ppow +
                  ps.length * ((k + 1) * Ppow) + ps.length * Ppow := by
            unfold sweepDelConst
            ring
          omega
        have htime_eq :
            (sweepLoopTime P coords (s :: rest) t accEdges).time =
              ((k + 2) * (k + 2) + 1) + ((queryDomTree k (coords s) t []).time +
                ((qs.length + 1) + ((nearestInListTime P s ps).time +
                  (1 + ((deleteListDomTree coords ps t).time +
                    (sweepLoopTime P coords rest t' accEdges').time))))) := by
          simp [sweepLoopTime, TimeM.time_bind, TimeM.time_tick, qs, ps, bestOpt, accEdges', t']
        rw [htime_eq, List.length_cons, hcard_split]
        have hstep_exp :
            sweepStepConst k * (rest.length + 1) * Ppow =
              sweepStepConst k * Ppow + sweepStepConst k * rest.length * Ppow := by ring
        have hdel_exp :
            sweepDelConst k * (ps.length + (A'.card - AFinal.card)) * Ppow =
              sweepDelConst k * ps.length * Ppow +
                sweepDelConst k * (A'.card - AFinal.card) * Ppow := by ring
        omega

/-- Coverage invariant of `sweepLoopTime`: if `u ∈ A`, `v ∈ rem`, `u ≠ v`, `coords v ≤ coords u`,
and `rem` is sorted by `alphaLE α`, then either `v` emits a covering edge `{v, s''}` or some
earlier `s ∈ rem` (`s ⪯_α v`) deletes `u` and emits a covering edge `{s, s''}`. -/
private theorem sweepLoopTime_coverage {k n : ℕ} (P : Fin n → Point (k + 2))
    (α : Fin (k + 2) → Sign) (coords : Fin n → Fin (k + 2) → ℝ) :
    ∀ (rem : List (Fin n)) (A : Finset (Fin n)) (t : DomTree n k)
      (accEdges : List (WeightedEdge n ℝ)),
      DomTree.Valid k coords Finset.univ A t →
      rem.Pairwise (fun a b => alphaLE α (P a) (P b)) →
      ∀ {u v : Fin n},
        u ∈ A → v ∈ rem → u ≠ v → (∀ j, coords v j ≤ coords u j) →
        (∃ s'' : Fin n,
          s'' ≠ v ∧ (∀ j, coords v j ≤ coords s'' j) ∧
          dist (P v) (P s'') ≤ dist (P v) (P u) ∧
          ⟨v, s'', dist (P v) (P s'')⟩ ∈ (sweepLoopTime P coords rem t accEdges).ret.2) ∨
        (∃ s s'' : Fin n,
          s ≠ u ∧ s ≠ v ∧ alphaLE α (P s) (P v) ∧
          (∀ j, coords s j ≤ coords u j) ∧
          s'' ≠ s ∧ (∀ j, coords s j ≤ coords s'' j) ∧
          dist (P s) (P s'') ≤ dist (P s) (P u) ∧
          ⟨s, s'', dist (P s) (P s'')⟩ ∈ (sweepLoopTime P coords rem t accEdges).ret.2)
  | [], _, _, _, _, _, _, _, _, hv_mem, _, _ => by simp at hv_mem
  | s :: rest, A, t, accEdges, hv, hpw, u, v, huA, hv_mem, huv, hle_vu => by
      obtain ⟨hs_le_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
      set qs := (queryDomTree k (coords s) t []).ret
      set ps := qs.filter (fun x => decide (x ≠ s))
      set bestOpt := (nearestInListTime P s ps).ret
      set accEdges' := match bestOpt with
        | none => accEdges
        | some s'' => ⟨s, s'', dist (P s) (P s'')⟩ :: accEdges
      set t' := (deleteListDomTree coords ps t).ret
      obtain ⟨res, hretQ, _, hmemQ⟩ := queryDomTree_spec k hv (coords s) []
      have hqs_eq : qs = res := by simpa [qs] using hretQ
      have hmem_ps : ∀ x : Fin n, x ∈ ps ↔ x ∈ A ∧ (∀ j, coords s j ≤ coords x j) ∧ x ≠ s := by
        intro x
        simp only [ps, List.mem_filter, decide_eq_true_eq, hqs_eq, hmemQ, Finset.mem_univ,
          true_and, and_assoc]
      have hv' : DomTree.Valid k coords Finset.univ (A \ ps.toFinset) t' :=
        deleteListDomTree_valid ps hv
      have hsub_final : ∀ e ∈ accEdges',
          e ∈ (sweepLoopTime P coords (s :: rest) t accEdges).ret.2 := by
        intro e he
        have hmono : ∀ (r : List (Fin n)) (tr : DomTree n k) (es : List (WeightedEdge n ℝ)),
            ∀ e' ∈ es, e' ∈ (sweepLoopTime P coords r tr es).ret.2 := by
          intro r
          induction r with
          | nil => intro tr es e' he'; exact he'
          | cons a r' ihr =>
            intro tr es e' he'
            simp only [sweepLoopTime, TimeM.ret_bind, filterNotSelfTime_ret]
            apply ihr
            cases (nearestInListTime P a
              ((queryDomTree k (coords a) tr []).ret.filter (fun x => decide (x ≠ a)))).ret with
            | none => exact he'
            | some b => exact List.mem_cons_of_mem _ he'
        simpa [sweepLoopTime, TimeM.ret_bind, qs, ps, bestOpt, accEdges', t'] using
          hmono rest t' accEdges' e he
      by_cases hsv : s = v
      · subst hsv
        have hu_ps : u ∈ ps := (hmem_ps u).mpr ⟨huA, hle_vu, huv⟩
        have hps_ne : ps ≠ [] := List.ne_nil_of_mem hu_ps
        obtain ⟨s'', hs''_eq, hs''_mem, hs''_min⟩ := nearestInListTime_spec_nonempty P s hps_ne
        have hs''_prop := (hmem_ps s'').mp hs''_mem
        have hedge_mem : ⟨s, s'', dist (P s) (P s'')⟩ ∈ accEdges' := by
          simp [accEdges', bestOpt, hs''_eq]
        left
        exact ⟨s'', hs''_prop.2.2, hs''_prop.2.1, hs''_min u hu_ps, hsub_final _ hedge_mem⟩
      · have hv_rest : v ∈ rest := by
          rcases List.mem_cons.mp hv_mem with rfl | hmem
          · exact absurd rfl hsv
          · exact hmem
        have hs_le_v : alphaLE α (P s) (P v) := hs_le_rest v hv_rest
        by_cases hu_ps : u ∈ ps
        · have hps_ne : ps ≠ [] := List.ne_nil_of_mem hu_ps
          obtain ⟨s'', hs''_eq, hs''_mem, hs''_min⟩ := nearestInListTime_spec_nonempty P s hps_ne
          have hu_prop := (hmem_ps u).mp hu_ps
          have hs''_prop := (hmem_ps s'').mp hs''_mem
          have hedge_mem : ⟨s, s'', dist (P s) (P s'')⟩ ∈ accEdges' := by
            simp [accEdges', bestOpt, hs''_eq]
          right
          exact ⟨s, s'', Ne.symm hu_prop.2.2, hsv, hs_le_v, hu_prop.2.1,
            hs''_prop.2.2, hs''_prop.2.1, hs''_min u hu_ps, hsub_final _ hedge_mem⟩
        · have hu_A' : u ∈ A \ ps.toFinset := by
            rw [Finset.mem_sdiff, List.mem_toFinset]
            exact ⟨huA, hu_ps⟩
          have hih := sweepLoopTime_coverage P α coords rest (A \ ps.toFinset) t' accEdges'
            hv' hpw_rest hu_A' hv_rest huv hle_vu
          simpa [sweepLoopTime, TimeM.ret_bind, qs, ps, bestOpt, accEdges', t'] using hih

/-! ### Step 1 for a single cone and across all $2^d \cdot k_d$ cones -/

/-- Steps 1.1–1.3 for a single cone `(α, idx)` (`main.tex:224–248`), appending emitted edges onto
`accEdges`. -/
noncomputable def sweepConeTime {k n : ℕ} (P : Fin n → Point (k + 2))
    (α : Fin (k + 2) → Sign) (idx : ConeIdx (k + 2)) (accEdges : List (WeightedEdge n ℝ)) :
    TimeM ℕ (List (WeightedEdge n ℝ)) := do
  -- Step 1.1: compute transformed coordinates `x' = A_{d,-α,i} *ᵥ x` and build `DomTree`
  TimeM.tick (n * ((k + 2) * (k + 2) + 1))
  let coords : Fin n → Fin (k + 2) → ℝ :=
    fun p => (yaoMat (k + 2) (negSignVec α) idx).mulVec (coordVec (P p))
  let t ← buildDomTree k coords (List.finRange n)
  -- Step 1.2: compute `α`-scores and sort `Fin n` by `alphaLE α`
  TimeM.tick (n * (k + 3))
  let ord ← mergeSortTime (fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b)))
    (List.finRange n)
  -- Step 1.3: sweep over `ord`
  let res ← sweepLoopTime P coords ord t accEdges
  pure res.2

/-- Explicit time constant for a single cone sweep in dimension `d = k + 2`. -/
def sweepConeConst (k : ℕ) : ℕ :=
  (k + 2) * (k + 2) + k + 8 + buildDomTreeConst k + sweepStepConst k + sweepDelConst k

private theorem sweepConeTime_props {k n : ℕ} (P : Fin n → Point (k + 2))
    (α : Fin (k + 2) → Sign) (idx : ConeIdx (k + 2)) (accEdges : List (WeightedEdge n ℝ)) :
    let out := sweepConeTime P α idx accEdges
    (∀ e ∈ accEdges, e ∈ out.ret) ∧
    out.ret.length ≤ accEdges.length + n ∧
    (∀ e ∈ out.ret, e ∈ accEdges ∨ (e.u ≠ e.v ∧ e.weight = dist (P e.u) (P e.v))) ∧
    out.time ≤ sweepConeConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepConeConst k := by
  let coords : Fin n → Fin (k + 2) → ℝ :=
    fun p => (yaoMat (k + 2) (negSignVec α) idx).mulVec (coordVec (P p))
  have hnod_fin : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_toFinset : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  have hv0 : DomTree.Valid k coords Finset.univ Finset.univ
      (buildDomTree k coords (List.finRange n)).ret := by
    simpa [hfin_toFinset] using buildDomTree_valid k coords hnod_fin
  have hh0 : DomTree.HeightLe k (Nat.clog 2 n) (buildDomTree k coords (List.finRange n)).ret := by
    simpa [List.length_finRange] using buildDomTree_height k coords (List.finRange n)
  set ord := (mergeSortTime (fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b)))
    (List.finRange n)).ret
  have hord_len : ord.length = n := by
    rw [mergeSortTime_length, List.length_finRange]
  obtain ⟨AF, _, _, _, hacc, hlen, hedge, htime⟩ :=
    sweepLoopTime_invariants P coords ord Finset.univ
      (buildDomTree k coords (List.finRange n)).ret accEdges hv0 hh0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sweepConeTime, TimeM.ret_bind, coords, ord] using hacc
  · simp only [sweepConeTime, TimeM.ret_bind, TimeM.ret_pure]
    change (sweepLoopTime P coords ord
      (buildDomTree k coords (List.finRange n)).ret accEdges).ret.2.length ≤ _
    omega
  · simpa [sweepConeTime, TimeM.ret_bind, coords, ord] using hedge
  · simp only [sweepConeTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have hbT := buildDomTree_time_le k coords (List.finRange n)
    rw [List.length_finRange] at hbT
    have hsT := mergeSortTime_time_le
      (fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b))) (List.finRange n)
    rw [List.length_finRange] at hsT
    set H := Nat.clog 2 n
    set Ppow := (H + 1) ^ (k + 1)
    have hpow_ge1 : 1 ≤ Ppow := Nat.one_le_pow (k + 1) (H + 1) (by omega)
    have hH_le : H + 1 ≤ Ppow := Nat.le_self_pow (by omega) (H + 1)
    have hcard_le : (Finset.univ : Finset (Fin n)).card - AF.card ≤ n := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hsT' : 4 * n * (H + 1) ≤ 4 * n * Ppow := Nat.mul_le_mul_left (4 * n) hH_le
    have hdel' : sweepDelConst k * (Finset.univ.card - AF.card) * Ppow ≤
        sweepDelConst k * n * Ppow :=
      Nat.mul_le_mul_right Ppow (Nat.mul_le_mul_left _ hcard_le)
    have hlin1 : n * ((k + 2) * (k + 2) + 1) ≤ ((k + 2) * (k + 2) + 1) * n * Ppow := by
      calc
        n * ((k + 2) * (k + 2) + 1) = ((k + 2) * (k + 2) + 1) * n := by ring
        _ ≤ ((k + 2) * (k + 2) + 1) * n * Ppow := Nat.le_mul_of_pos_right _ hpow_ge1
    have hlin2 : n * (k + 3) ≤ (k + 3) * n * Ppow := by
      calc
        n * (k + 3) = (k + 3) * n := by ring
        _ ≤ (k + 3) * n * Ppow := Nat.le_mul_of_pos_right _ hpow_ge1
    have hconst_exp :
        sweepConeConst k * n * Ppow =
          ((k + 2) * (k + 2) + 1) * n * Ppow + (k + 3) * n * Ppow +
            4 * n * Ppow + buildDomTreeConst k * n * Ppow +
            sweepStepConst k * n * Ppow + sweepDelConst k * n * Ppow := by
      unfold sweepConeConst
      ring
    have hconst_tail : buildDomTreeConst k + 2 ≤ sweepConeConst k := by
      unfold sweepConeConst sweepStepConst sweepDelConst
      omega
    rw [hord_len] at htime
    change n * ((k + 2) * (k + 2) + 1) +
        ((buildDomTree k coords (List.finRange n)).time +
          (n * (k + 3) +
            ((mergeSortTime (fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b)))
                (List.finRange n)).time +
              ((sweepLoopTime P coords ord (buildDomTree k coords (List.finRange n)).ret
                accEdges).time + 0)))) ≤
      sweepConeConst k * n * Ppow + sweepConeConst k
    omega

private theorem sweepConeTime_coverage {k n : ℕ} (P : Fin n → Point (k + 2))
    (α : Fin (k + 2) → Sign) (idx : ConeIdx (k + 2)) (accEdges : List (WeightedEdge n ℝ))
    {u v : Fin n} (huv : u ≠ v) (hmem : P v ∈ yaoCone (k + 2) α idx (P u)) :
    (∃ s'' : Fin n,
      s'' ≠ v ∧ P s'' ∈ yaoCone (k + 2) (negSignVec α) idx (P v) ∧
      dist (P v) (P s'') ≤ dist (P v) (P u) ∧
      ⟨v, s'', dist (P v) (P s'')⟩ ∈ (sweepConeTime P α idx accEdges).ret) ∨
    (∃ s s'' : Fin n,
      s ≠ u ∧ s ≠ v ∧ alphaLE α (P s) (P v) ∧
      P u ∈ yaoCone (k + 2) (negSignVec α) idx (P s) ∧
      s'' ≠ s ∧ P s'' ∈ yaoCone (k + 2) (negSignVec α) idx (P s) ∧
      dist (P s) (P s'') ≤ dist (P s) (P u) ∧
      ⟨s, s'', dist (P s) (P s'')⟩ ∈ (sweepConeTime P α idx accEdges).ret) := by
  let coords : Fin n → Fin (k + 2) → ℝ :=
    fun p => (yaoMat (k + 2) (negSignVec α) idx).mulVec (coordVec (P p))
  have hnod_fin : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_toFinset : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  have hv0 : DomTree.Valid k coords Finset.univ Finset.univ
      (buildDomTree k coords (List.finRange n)).ret := by
    simpa [hfin_toFinset] using buildDomTree_valid k coords hnod_fin
  set ord := (mergeSortTime (fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b)))
    (List.finRange n)).ret
  have hord_perm : ord.Perm (List.finRange n) := mergeSortTime_perm _ _
  have hv_ord : v ∈ ord := hord_perm.mem_iff.mpr (List.mem_finRange v)
  have hord_pw : ord.Pairwise (fun a b => alphaLE α (P a) (P b)) := by
    have hsorted := mergeSortTime_sorted
      (le := fun a b => realLeBool (alphaScore α (P a)) (alphaScore α (P b)))
      (fun a b c hab hbc => by
        rw [realLeBool_eq_true] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        rw [realLeBool_eq_true, realLeBool_eq_true]
        exact le_total _ _)
      (List.finRange n)
    exact hsorted.imp fun h => (realLeBool_eq_true _ _).mp h
  have hmem_neg : P u ∈ yaoCone (k + 2) (negSignVec α) idx (P v) :=
    (mem_yaoCone_neg_iff (k + 2) α idx (P u) (P v)).mp hmem
  have hle_vu : ∀ j, coords v j ≤ coords u j :=
    (mem_coneOfMatrix_iff_mulVec_le (yaoMat (k + 2) (negSignVec α) idx) (P v) (P u)).mp hmem_neg
  have hcov := sweepLoopTime_coverage P α coords ord Finset.univ
    (buildDomTree k coords (List.finRange n)).ret accEdges hv0 hord_pw
    (Finset.mem_univ u) hv_ord huv hle_vu
  have hret : (sweepConeTime P α idx accEdges).ret =
      (sweepLoopTime P coords ord
        (buildDomTree k coords (List.finRange n)).ret accEdges).ret.2 := by
    simp [sweepConeTime, TimeM.ret_bind, coords, ord]
  rw [hret]
  rcases hcov with ⟨s'', hne, hcs, hdist, hed⟩ |
      ⟨s, s'', hsu, hsv, hle_sv, hcu, hs''ne, hcs'', hdist, hed⟩
  · left
    exact ⟨s'', hne, (mem_coneOfMatrix_iff_mulVec_le _ (P v) (P s'')).mpr hcs, hdist, hed⟩
  · right
    exact ⟨s, s'', hsu, hsv, hle_sv,
      (mem_coneOfMatrix_iff_mulVec_le _ (P s) (P u)).mpr hcu,
      hs''ne, (mem_coneOfMatrix_iff_mulVec_le _ (P s) (P s'')).mpr hcs'', hdist, hed⟩

/-- Complete list of all `2^d * k_d` pairs `(α, idx)` indexing Yao's cone covering in dimension
`d`. -/
noncomputable def allConePairs (d : ℕ) : List ((Fin d → Sign) × ConeIdx d) :=
  (Finset.univ : Finset ((Fin d → Sign) × ConeIdx d)).toList

/-- Total number of cones `2^d * k_d` across all `2^d` orthants. -/
@[expose] def totalConeCount (d : ℕ) : ℕ :=
  2 ^ d * coneCountPerOrthant d

/-- Exact length of `allConePairs d`. -/
theorem length_allConePairs (d : ℕ) : (allConePairs d).length = totalConeCount d := by
  unfold allConePairs totalConeCount
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, card_signVec, card_coneIdx]

/-- Every `(α, idx)` appears in `allConePairs d`. -/
theorem mem_allConePairs {d : ℕ} (α : Fin d → Sign) (idx : ConeIdx d) :
    (α, idx) ∈ allConePairs d := by
  unfold allConePairs
  rw [Finset.mem_toList]
  exact Finset.mem_univ _

/-- Double loop over a list of cone pairs, accumulating edges in `TimeM ℕ`. -/
noncomputable def sweepConeListTime {k n : ℕ} (P : Fin n → Point (k + 2)) :
    List ((Fin (k + 2) → Sign) × ConeIdx (k + 2)) → List (WeightedEdge n ℝ) →
      TimeM ℕ (List (WeightedEdge n ℝ))
  | [], acc => ⟨acc, 1⟩
  | (α, idx) :: rest, acc => do
      let acc' ← sweepConeTime P α idx acc
      sweepConeListTime P rest acc'

private theorem sweepConeListTime_props {k n : ℕ} (P : Fin n → Point (k + 2)) :
    ∀ (pairs : List ((Fin (k + 2) → Sign) × ConeIdx (k + 2))) (acc : List (WeightedEdge n ℝ)),
      let out := sweepConeListTime P pairs acc
      (∀ e ∈ acc, e ∈ out.ret) ∧
      out.ret.length ≤ acc.length + pairs.length * n ∧
      (∀ e ∈ out.ret, e ∈ acc ∨ (e.u ≠ e.v ∧ e.weight = dist (P e.u) (P e.v))) ∧
      out.time ≤
        pairs.length * (sweepConeConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepConeConst k) + 1
  | [], acc =>
      ⟨fun _ h => h, by simp [sweepConeListTime], fun _ h => Or.inl h,
        by simp [sweepConeListTime]⟩
  | (α, idx) :: rest, acc => by
      have h1 := sweepConeTime_props P α idx acc
      have h2 := sweepConeListTime_props P rest (sweepConeTime P α idx acc).ret
      refine ⟨fun e he => h2.1 e (h1.1 e he), ?_, ?_, ?_⟩
      · simp only [sweepConeListTime, TimeM.ret_bind, List.length_cons]
        have hexp : (rest.length + 1) * n = n + rest.length * n := by ring
        omega
      · intro e he
        simp only [sweepConeListTime, TimeM.ret_bind] at he
        rcases h2.2.2.1 e he with hmem | hvalid
        · exact h1.2.2.1 e hmem
        · exact Or.inr hvalid
      · simp only [sweepConeListTime, TimeM.time_bind, List.length_cons]
        have hexp :
            (rest.length + 1) * (sweepConeConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) +
                sweepConeConst k) =
              (sweepConeConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepConeConst k) +
              rest.length * (sweepConeConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) +
                sweepConeConst k) := by ring
        omega

private theorem sweepConeListTime_mem_of_pair {k n : ℕ} (P : Fin n → Point (k + 2)) :
    ∀ (pairs : List ((Fin (k + 2) → Sign) × ConeIdx (k + 2))) (acc : List (WeightedEdge n ℝ))
      {α : Fin (k + 2) → Sign} {idx : ConeIdx (k + 2)},
      (α, idx) ∈ pairs →
      ∃ acc₀ : List (WeightedEdge n ℝ),
        ∀ e ∈ (sweepConeTime P α idx acc₀).ret, e ∈ (sweepConeListTime P pairs acc).ret
  | [], _, _, _, hmem => by simp at hmem
  | (α', idx') :: rest, acc, α, idx, hmem => by
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨acc, fun e he => ?_⟩
        simp only [sweepConeListTime, TimeM.ret_bind]
        exact (sweepConeListTime_props P rest (sweepConeTime P α idx acc).ret).1 e he
      · obtain ⟨acc₀, hacc₀⟩ := sweepConeListTime_mem_of_pair P rest
          (sweepConeTime P α' idx' acc).ret hrest
        exact ⟨acc₀, fun e he => by simpa [sweepConeListTime, TimeM.ret_bind] using hacc₀ e he⟩

/-- Step 0 precomputation cost (constructing all `2^d * k_d` matrices `A_{d,α,i}`), depending
only on the fixed dimension `d` (`main.tex:221, 263`). -/
@[expose] def step0Cost (d : ℕ) : ℕ :=
  totalConeCount d * (d ^ 4 + 1)

/-- Full **Steps 0 and 1** of the Kaymakov–Malyshev algorithm (`main.tex:221–248`): precomputes all
Yao cone matrices and sweeps all `2^d * k_d` cones, emitting the sparse edge list. -/
noncomputable def sweepAllConesTime (k : ℕ) {n : ℕ} (P : Fin n → Point (k + 2)) :
    TimeM ℕ (List (WeightedEdge n ℝ)) := do
  TimeM.tick (step0Cost (k + 2))
  sweepConeListTime P (allConePairs (k + 2)) []

/-- Constant bounding total Step 0 + Step 1 runtime as
`≤ sweepAllConesConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepAllConesConst k`. -/
def sweepAllConesConst (k : ℕ) : ℕ :=
  totalConeCount (k + 2) * sweepConeConst k + step0Cost (k + 2) + 1

/-- Sparse edge-count bound (`main.tex:271`): Step 1 emits at most `2^d * k_d * n` edges. -/
theorem sweepAllCones_length_le (k : ℕ) {n : ℕ} (P : Fin n → Point (k + 2)) :
    (sweepAllConesTime k P).ret.length ≤ totalConeCount (k + 2) * n := by
  have h := (sweepConeListTime_props P (allConePairs (k + 2)) []).2.1
  simp only [sweepAllConesTime, TimeM.ret_bind, List.length_nil, zero_add,
    length_allConePairs] at h ⊢
  exact h

/-- Every edge emitted by Step 1 connects two distinct vertices with exact $l_1$-distance weight. -/
theorem sweepAllCones_edges_valid (k : ℕ) {n : ℕ} (P : Fin n → Point (k + 2)) :
    ∀ e ∈ (sweepAllConesTime k P).ret, e.u ≠ e.v ∧ e.weight = dist (P e.u) (P e.v) := by
  intro e he
  simp only [sweepAllConesTime, TimeM.ret_bind] at he
  rcases (sweepConeListTime_props P (allConePairs (k + 2)) []).2.2.1 e he with hnil | hvalid
  · simp at hnil
  · exact hvalid

/-- Step 0 + Step 1 time bound (`main.tex:263–270`):
`(sweepAllConesTime k P).time ≤ sweepAllConesConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) +
sweepAllConesConst k`. -/
theorem sweepAllCones_time_le (k : ℕ) {n : ℕ} (P : Fin n → Point (k + 2)) :
    (sweepAllConesTime k P).time ≤
      sweepAllConesConst k * n * (Nat.clog 2 n + 1) ^ (k + 1) + sweepAllConesConst k := by
  have h := (sweepConeListTime_props P (allConePairs (k + 2)) []).2.2.2
  rw [length_allConePairs] at h
  simp only [sweepAllConesTime, TimeM.time_bind, TimeM.time_tick]
  set T := totalConeCount (k + 2)
  set Ppow := (Nat.clog 2 n + 1) ^ (k + 1)
  have h1 : T * (sweepConeConst k * n * Ppow + sweepConeConst k) =
      T * sweepConeConst k * n * Ppow + T * sweepConeConst k := by ring
  have h2 : T * sweepConeConst k * n * Ppow ≤ sweepAllConesConst k * n * Ppow := by
    have hle : T * sweepConeConst k ≤ sweepAllConesConst k := by
      change totalConeCount (k + 2) * sweepConeConst k ≤ sweepAllConesConst k
      unfold sweepAllConesConst
      omega
    exact Nat.mul_le_mul_right Ppow (Nat.mul_le_mul_right n hle)
  have h3 : step0Cost (k + 2) + (T * sweepConeConst k + 1) ≤ sweepAllConesConst k := by
    change step0Cost (k + 2) + (totalConeCount (k + 2) * sweepConeConst k + 1) ≤
      sweepAllConesConst k
    unfold sweepAllConesConst
    omega
  omega

/-! ### Bottleneck-walk correctness theorem for Step 1 -/

private theorem adj_of_mem_edges {n : ℕ} {es : List (WeightedEdge n ℝ)} {u v : Fin n}
    {w : ℝ} (hne : u ≠ v) (hmem : ⟨u, v, w⟩ ∈ es) :
    (toSimpleGraph es).Adj u v := by
  rw [Cslib.Algorithms.Lean.Kruskal.toSimpleGraph_adj]
  refine ⟨List.mem_map.mpr ⟨⟨u, v, w⟩, hmem, rfl⟩, hne⟩

/-- **Bottleneck-walk theorem for Step 1**: for every injective point set
`P : Fin n → Point (k + 2)` and every pair `u, v : Fin n`, the sparse graph
`toSimpleGraph (sweepAllConesTime k P).ret` contains a walk from `u` to `v` whose every edge has
$l_1$-weight at most `dist (P u) (P v)`. -/
theorem sweepAllCones_bottleneck_walk (k : ℕ) {n : ℕ} {P : Fin n → Point (k + 2)}
    (hinj : Function.Injective P) :
    ∀ u v : Fin n,
      ∃ p : (toSimpleGraph (sweepAllConesTime k P).ret).Walk u v,
        ∀ e ∈ p.edges, l1Weight P e ≤ dist (P u) (P v) := by
  classical
  set es := (sweepAllConesTime k P).ret
  set G := toSimpleGraph es
  let rank : Fin n × Fin n → ℕ := fun q =>
    (Finset.univ.filter (fun r : Fin n × Fin n =>
      dist (P r.1) (P r.2) < dist (P q.1) (P q.2))).card
  have hrank_lt : ∀ {a b c d : Fin n},
      dist (P a) (P b) < dist (P c) (P d) → rank (a, b) < rank (c, d) := by
    intro a b c d hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact lt_trans hr hlt
    · intro heq
      have hmem : (a, b) ∈ Finset.univ.filter
          (fun r : Fin n × Fin n => dist (P r.1) (P r.2) < dist (P c) (P d)) := by
        simp [hlt]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact lt_irrefl _ hmem
  have hmain : ∀ m : ℕ, ∀ u v : Fin n, rank (u, v) = m →
      ∃ p : G.Walk u v, ∀ e ∈ p.edges, l1Weight P e ≤ dist (P u) (P v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u v hrm
      by_cases huv : u = v
      · subst huv
        exact ⟨SimpleGraph.Walk.nil, fun _ he => by simp at he⟩
      · obtain ⟨α, idx, hmem_cone⟩ := exists_mem_yaoCone (k + 2) (P u) (P v)
        obtain ⟨acc₀, hacc₀⟩ := sweepConeListTime_mem_of_pair P (allConePairs (k + 2)) []
          (mem_allConePairs α idx)
        have hcov := sweepConeTime_coverage P α idx acc₀ huv hmem_cone
        have hd_ge2 : 2 ≤ k + 2 := by omega
        have hprox_pos := yaoCone_hasStrictProximity hd_ge2 α idx (P u)
        rcases hcov with ⟨s'', hs''v, hs''_cone, hdist_vs'', hedge_vs''⟩ |
            ⟨s, s'', hsu, hsv, hle_sv, hu_cone_s, hs''s, hs''_cone_s, hdist_ss'', hedge_ss''⟩
        · have hedge_es : ⟨v, s'', dist (P v) (P s'')⟩ ∈ es := by
            simpa [es, sweepAllConesTime, TimeM.ret_bind] using hacc₀ _ hedge_vs''
          have hadj_vs'' : G.Adj s'' v := (adj_of_mem_edges (Ne.symm hs''v) hedge_es).symm
          by_cases hsu' : s'' = u
          · subst hsu'
            refine ⟨SimpleGraph.Walk.cons hadj_vs'' SimpleGraph.Walk.nil, fun e he => ?_⟩
            simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
              List.mem_singleton] at he
            subst he
            rw [l1Weight_mk]
          · have hprox_v := yaoCone_hasStrictProximity hd_ge2 (negSignVec α) idx (P v)
            have hu_cone_v : P u ∈ yaoCone (k + 2) (negSignVec α) idx (P v) :=
              (mem_yaoCone_neg_iff (k + 2) α idx (P u) (P v)).mp hmem_cone
            have hlt_us'' : dist (P u) (P s'') < dist (P u) (P v) := by
              have h1 := hprox_v.2 (P u) hu_cone_v (P s'') hs''_cone
                (fun h => huv (hinj h)) (fun h => hs''v (hinj h))
              rw [max_eq_left hdist_vs'', dist_comm (P v) (P u)] at h1
              exact h1
            have hr_lt : rank (u, s'') < m := hrm ▸ hrank_lt hlt_us''
            obtain ⟨p1, hp1⟩ := ih (rank (u, s'')) hr_lt u s'' rfl
            let p2 : G.Walk s'' v := SimpleGraph.Walk.cons hadj_vs'' SimpleGraph.Walk.nil
            refine ⟨p1.append p2, fun e he => ?_⟩
            rw [SimpleGraph.Walk.edges_append] at he
            rcases List.mem_append.mp he with he1 | he2
            · exact (hp1 e he1).trans hlt_us''.le
            · simp only [p2, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                List.mem_singleton] at he2
              subst he2
              rw [l1Weight_mk, dist_comm (P s'') (P v), dist_comm (P u) (P v)]
              exact hdist_vs''
        · -- Case 2: `u` was deleted at earlier step `s` (`s ⪯_α v`)
          have hedge_es : ⟨s, s'', dist (P s) (P s'')⟩ ∈ es := by
            simpa [es, sweepAllConesTime, TimeM.ret_bind] using hacc₀ _ hedge_ss''
          have hadj_s''s : G.Adj s'' s := (adj_of_mem_edges (Ne.symm hs''s) hedge_es).symm
          have hs_cone_u : P s ∈ yaoCone (k + 2) α idx (P u) :=
            (mem_yaoCone_neg_iff (k + 2) α idx (P u) (P s)).mpr hu_cone_s
          -- Apply Lemma 3.1!
          have hdist_su_le_vu : dist (P s) (P u) ≤ dist (P v) (P u) :=
            l1_dist_le_of_mem_orthant_of_alphaLE α
              (yaoCone_subset_orthant (k + 2) α idx (P u) hs_cone_u)
              (yaoCone_subset_orthant (k + 2) α idx (P u) hmem_cone)
              hle_sv
          have hlt_sv : dist (P s) (P v) < dist (P u) (P v) := by
            have h1 := hprox_pos.2 (P s) hs_cone_u (P v) hmem_cone
              (fun h => hsu (hinj h)) (fun h => huv (hinj h).symm)
            rw [dist_comm (P u) (P s), dist_comm (P u) (P v), max_eq_right hdist_su_le_vu,
              dist_comm (P v) (P u)] at h1
            exact h1
          have hr_sv : rank (s, v) < m := hrm ▸ hrank_lt hlt_sv
          obtain ⟨p_sv, hp_sv⟩ := ih (rank (s, v)) hr_sv s v rfl
          have hdist_ss''_le_uv : dist (P s) (P s'') ≤ dist (P u) (P v) :=
            hdist_ss''.trans (by rwa [dist_comm (P u) (P v)])
          by_cases hs''u : s'' = u
          · subst hs''u
            refine ⟨SimpleGraph.Walk.cons hadj_s''s p_sv, fun e he => ?_⟩
            rw [SimpleGraph.Walk.edges_cons] at he
            rcases List.mem_cons.mp he with rfl | he_sv
            · rw [l1Weight_mk, dist_comm (P s'') (P s)]
              exact hdist_ss''_le_uv
            · exact (hp_sv e he_sv).trans hlt_sv.le
          · have hprox_s := yaoCone_hasStrictProximity hd_ge2 (negSignVec α) idx (P s)
            have hlt_us'' : dist (P u) (P s'') < dist (P u) (P v) := by
              have h1 := hprox_s.2 (P u) hu_cone_s (P s'') hs''_cone_s
                (fun h => hsu (hinj h).symm) (fun h => hs''s (hinj h))
              rw [max_eq_left hdist_ss''] at h1
              exact lt_of_lt_of_le h1 (by rwa [dist_comm (P u) (P v)])
            have hr_us'' : rank (u, s'') < m := hrm ▸ hrank_lt hlt_us''
            obtain ⟨p_us'', hp_us''⟩ := ih (rank (u, s'')) hr_us'' u s'' rfl
            refine ⟨p_us''.append (SimpleGraph.Walk.cons hadj_s''s p_sv), fun e he => ?_⟩
            rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons] at he
            rcases List.mem_append.mp he with he1 | he2
            · exact (hp_us'' e he1).trans hlt_us''.le
            · rcases List.mem_cons.mp he2 with rfl | he_sv
              · rw [l1Weight_mk, dist_comm (P s'') (P s)]
                exact hdist_ss''_le_uv
              · exact (hp_sv e he_sv).trans hlt_sv.le
  intro u v
  exact hmain (rank (u, v)) u v rfl

end Papers.arxiv_2412_08584
