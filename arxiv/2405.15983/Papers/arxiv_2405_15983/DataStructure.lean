module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15983.Defs
public import Papers.arxiv_2405_15983.IndexedTree
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Array-Based Data Structure for Greedy Interchange Local Search

Formalization of Section 5 (Lemma, `main.tex:835-858`) of Hossein Jowhari, *Hierarchical
Clustering via Local Search* (`arXiv:2405.15983`).

## Main definitions

- `GreedyDS`: the array-based data structure storing an `IndexedTree n` and the `m × m`
  pairwise subtree-weight matrix `W[i][j] = w(leaves(T_i), leaves(T_j))` (`main.tex:845-847`).
- `ValidDS`: data-structure invariant tying `W` to the represented HC tree `T`.
- `moveGain`: exact `O(1)` revenue gain of an `InterchangeMove` read from `W`.
- `buildDS`, `queryBestInterchange`, `updateDS`: time-counted (`Cslib.Algorithms.Lean.TimeM ℕ`)
  preprocessing, greedy-query, and update algorithms (`main.tex:848-857`).

## Main results

- `buildDS_valid`, `buildDS_time_le`, `buildDS_time_isBigO`, `spaceUsage_isBigO`: $O(n^2)$
  dynamic-programming preprocessing time and space (`main.tex:837, 848-850`).
- `queryBestInterchange_none_iff`, `queryBestInterchange_some_spec`,
  `queryBestInterchange_time_le`, `queryBestInterchange_time_isBigO`: $O(n)$ greedy query finding
  the most profitable interchange (`main.tex:838, 852`).
- `updateDS_valid`, `updateDS_time_le`, `updateDS_time_isBigO`: $O(n)$ incremental update
  preserving the full weight-table invariant (`main.tex:839, 854-857`).
- `local_search_data_structure`: combined statement of the Section 5 Lemma (`main.tex:835-841`).
-/

public section

namespace Papers.arxiv_2405_15983

open Cslib.Algorithms.Lean

/-! ### Greedy local search data structure (`GreedyDS`) and validity -/

/-- Array-based data structure for local search with greedy interchange (`main.tex:843-857`),
storing the indexed HC tree on `m = 2n - 1` nodes together with the `m × m` pairwise
subtree-weight array `W[i][j] = w(leaves(T_i), leaves(T_j))`. -/
structure GreedyDS (n : ℕ) where
  /-- The indexed HC tree on `m = 2n - 1` nodes. -/
  tree : IndexedTree n
  /-- The `m × m` two-dimensional weight table `W`. -/
  weightTable : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ

/-- Space usage (in entries / machine words) of `GreedyDS n`: the `(2n - 1) × (2n - 1)` matrix
`W` plus the `O(n)` node-metadata arrays (`kind`, `parent`, `subSize`, `root`; `main.tex:837`). -/
def GreedyDS.spaceUsage {n : ℕ} (_ds : GreedyDS n) : ℕ :=
  let m := 2 * n - 1
  m * m + 3 * m + 1

theorem GreedyDS.spaceUsage_le {n : ℕ} (ds : GreedyDS n) :
    ds.spaceUsage ≤ 4 * n ^ 2 + 6 * n + 1 := by
  simp only [spaceUsage]
  have h1 : (2 * n - 1) * (2 * n - 1) ≤ (2 * n) * (2 * n) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h2 : 3 * (2 * n - 1) ≤ 6 * n := by omega
  have h3 : (2 * n) * (2 * n) = 4 * n ^ 2 := by ring
  omega

/-- Data-structure invariant (`main.tex:847`): `ds.tree` represents `T` and
`ds.weightTable i j = w(leaves(T_i), leaves(T_j))` for every pair of nodes `i, j`. -/
structure ValidDS {n : ℕ} (w : Fin n → Fin n → ℝ) (ds : GreedyDS n) (T : HCTree n) : Prop where
  /-- The indexed tree represents `T`. -/
  validTree : IndexedTree.ValidTree ds.tree T
  /-- Every entry `W[i][j]` equals the cut weight between `leaves(T_i)` and `leaves(T_j)`. -/
  weightTable_spec : ∀ i j : Fin (2 * n - 1),
    ds.weightTable i j =
      cutWeight w (ds.tree.subtree i).leaves (ds.tree.subtree j).leaves

/-! ### $O(n^2)$ preprocessing via bottom-up height-level DP (`main.tex:848-850`) -/

/-- Update entries `(i, j)` and `(j, i)` of the symmetric weight table `W`. -/
private def setSymm {m : ℕ} (W : Fin m → Fin m → ℝ) (i j : Fin m) (val : ℝ) :
    Fin m → Fin m → ℝ :=
  fun p q ↦ if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then val else W p q

/-- Compute a single entry `W[i][j]` (and symmetrically `W[j][i]`) in `O(1)` time using already
computed child entries (`main.tex:849-850`). -/
private def fillPair {n : ℕ} (it : IndexedTree n) (w : Fin n → Fin n → ℝ)
    (W : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) (i j : Fin (2 * n - 1)) :
    TimeM ℕ (Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) :=
  match it.kind i, it.kind j with
  | .inl a, .inl b =>
    do TimeM.tick 1; pure (setSymm W i j (w a b))
  | .inr (i₁, i₂), .inl _ =>
    do TimeM.tick 1; pure (setSymm W i j (W i₁ j + W i₂ j))
  | .inl _, .inr (j₁, j₂) =>
    do TimeM.tick 1; pure (setSymm W i j (W i j₁ + W i j₂))
  | .inr (i₁, i₂), .inr (j₁, j₂) =>
    do TimeM.tick 4; pure (setSymm W i j (W i₁ j₁ + W i₁ j₂ + W i₂ j₁ + W i₂ j₂))

private def foldTimeM {α β : Type*} (f : β → α → TimeM ℕ β) : List α → β → TimeM ℕ β
  | [], b => pure b
  | a :: as, b => do
    let b' ← f b a
    foldTimeM f as b'

private theorem foldTimeM_time_le {α β : Type*} {f : β → α → TimeM ℕ β} {c : ℕ}
    (hf : ∀ b a, (f b a).time ≤ c) (l : List α) (b : β) :
    (foldTimeM f l b).time ≤ l.length * c := by
  induction l generalizing b with
  | nil => simp [foldTimeM]
  | cons a as ih =>
    simp only [foldTimeM, TimeM.time_bind, List.length_cons]
    have h1 := hf b a
    have h2 := ih (f b a).ret
    have hmul : (as.length + 1) * c = c + as.length * c := by ring
    omega

/-- Dynamic programming preprocessing algorithm (`main.tex:848-850`): partitions nodes into
height levels `H_0, …, H_{m-1}` and fills `W[i][j]` for `(i, j) ∈ H_r × (H_0 ∪ … ∪ H_r)`
in order `r = 0, …, m - 1`, charging `2m` ticks for bottom-up height bucketing plus at most `4`
ticks per processed table entry. -/
def buildDS {n : ℕ} (it : IndexedTree n) (w : Fin n → Fin n → ℝ) : TimeM ℕ (GreedyDS n) :=
  let m := 2 * n - 1
  let allNodes := List.finRange m
  let processLevel : (Fin m → Fin m → ℝ) → ℕ → TimeM ℕ (Fin m → Fin m → ℝ) := fun W r ↦
    let Hr := allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))
    let Pr := allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ r))
    foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) Pr W₁) Hr W
  do
    TimeM.tick (2 * m)
    let W ← foldTimeM processLevel (List.range m) (fun _ _ ↦ 0)
    pure ⟨it, W⟩

private theorem fillPair_time_le {n : ℕ} (it : IndexedTree n) (w : Fin n → Fin n → ℝ)
    (W : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) (i j : Fin (2 * n - 1)) :
    (fillPair it w W i j).time ≤ 4 := by
  unfold fillPair
  cases it.kind i <;> cases it.kind j <;> simp

private theorem sum_filter_eq_length {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ)
    (hf : ∀ a ∈ l, f a < m) :
    ((List.range m).map (fun r ↦ (l.filter (fun a ↦ decide (f a = r))).length)).sum =
      l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : f a < m := hf a List.mem_cons_self
    have has : ∀ x ∈ as, f x < m := fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    have hstep :
        ((List.range m).map
            (fun r ↦ ((a :: as).filter (fun x ↦ decide (f x = r))).length)).sum =
          ((List.range m).map (fun r ↦ if f a = r then 1 else 0)).sum +
            ((List.range m).map (fun r ↦ (as.filter (fun x ↦ decide (f x = r))).length)).sum := by
      have hpoint :
          ∀ r : ℕ, ((a :: as).filter (fun x ↦ decide (f x = r))).length =
            (if f a = r then 1 else 0) + (as.filter (fun x ↦ decide (f x = r))).length := by
        intro r
        by_cases h : f a = r
        · simp [h, Nat.add_comm]
        · simp [h]
      simp_rw [hpoint]
      clear ih ha has
      induction List.range m with
      | nil => simp
      | cons r rs ihr => simp only [List.map_cons, List.sum_cons, ihr]; omega
    have hone : ((List.range m).map (fun r ↦ if f a = r then 1 else 0)).sum = 1 := by
      have hgen : ∀ k, f a < k →
          ((List.range k).map (fun r ↦ if f a = r then 1 else 0)).sum = 1 := by
        intro k
        induction k with
        | zero => intro h; exact absurd h (Nat.not_lt_zero _)
        | succ k ihk =>
          intro hk
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases h : f a = k
          · have hzero :
                ((List.range k).map (fun r ↦ if f a = r then 1 else 0)).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              have hlt : r < k := List.mem_range.mp hr
              have hne : f a ≠ r := by omega
              simp [hne]
            rw [hzero]
            simp [h]
          · have hlt : f a < k := by omega
            rw [ihk hlt]
            simp [h]
      exact hgen m ha
    rw [hstep, hone, ih has, List.length_cons]
    omega

/-- Preprocessing time bound (`main.tex:837, 848-850`):
`(buildDS it w).time ≤ 16 * n ^ 2 + 4 * n`. -/
theorem buildDS_time_le {n : ℕ} {T : HCTree n} {it : IndexedTree n}
    (hv : IndexedTree.ValidTree it T) (w : Fin n → Fin n → ℝ) :
    (buildDS it w).time ≤ 16 * n ^ 2 + 4 * n := by
  let m := 2 * n - 1
  let allNodes := List.finRange m
  have hfold_sum :
      ∀ (f : (Fin m → Fin m → ℝ) → ℕ → TimeM ℕ (Fin m → Fin m → ℝ)) (g : ℕ → ℕ),
        (∀ W r, (f W r).time ≤ g r) →
        ∀ l W, (foldTimeM f l W).time ≤ (l.map g).sum := by
    intro f g hfg l
    induction l with
    | nil => intro W; simp [foldTimeM]
    | cons r rs ih =>
      intro W
      simp only [foldTimeM, TimeM.time_bind, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hfg W r) (ih _)
  have hlevel :
      ∀ (W : Fin m → Fin m → ℝ) (r : ℕ),
        (foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j)
          (allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ r))) W₁)
          (allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))) W).time ≤
          (allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))).length * (m * 4) := by
    intro W r
    refine le_trans (foldTimeM_time_le (c := m * 4) (fun W₁ i ↦ ?_) _ W) le_rfl
    refine le_trans (foldTimeM_time_le (c := 4) (fun W₂ j ↦ fillPair_time_le it w W₂ i j) _ W₁) ?_
    refine Nat.mul_le_mul_right 4 ?_
    calc (allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ r))).length
        ≤ allNodes.length := List.length_filter_le _ _
      _ = m := List.length_finRange
  have hsum :
      ((List.range m).map (fun r ↦
        (allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))).length * (m * 4))).sum =
        m * (m * 4) := by
    have hmul :
        ∀ (l : List ℕ) (k : ℕ), (l.map (fun x ↦ x * k)).sum = l.sum * k := by
      intro l k
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hcomp :
        (List.range m).map (fun r ↦
          (allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))).length * (m * 4)) =
        ((List.range m).map (fun r ↦
          (allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))).length)).map
          (fun x ↦ x * (m * 4)) := by
      rw [List.map_map]; rfl
    rw [hcomp, hmul,
      sum_filter_eq_length allNodes it.nodeHeight m (fun u _ ↦ hv.nodeHeight_lt_nodes u),
      List.length_finRange]
  have hbuild : (buildDS it w).time ≤ 2 * m + m * (m * 4) := by
    simp only [buildDS, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    exact Nat.add_le_add_left (le_trans (hfold_sum _ _ hlevel (List.range m) _) (le_of_eq hsum)) _
  have hm_le : m ≤ 2 * n := Nat.sub_le _ _
  have hsq : m * m ≤ 4 * n ^ 2 := by
    calc m * m ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hm_le hm_le
      _ = 4 * n ^ 2 := by ring
  have h4 : m * (m * 4) = 4 * (m * m) := by ring
  omega

/-- Correctness of dynamic-programming preprocessing (`main.tex:848-850`):
for symmetric `w`, `(buildDS it w).ret` satisfies `ValidDS w ds T`. -/
theorem buildDS_valid {n : ℕ} {T : HCTree n} {it : IndexedTree n}
    (hv : IndexedTree.ValidTree it T) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i) :
    ValidDS w (buildDS it w).ret T := by
  let m := 2 * n - 1
  let allNodes := List.finRange m
  let exactAt (W : Fin m → Fin m → ℝ) (p q : Fin m) : Prop :=
    W p q = cutWeight w (it.subtree p).leaves (it.subtree q).leaves
  have hfill_exact :
      ∀ (r : ℕ) (W : Fin m → Fin m → ℝ) (i j : Fin m),
        it.nodeHeight i = r → it.nodeHeight j ≤ r →
        (∀ p q, it.nodeHeight p < r → it.nodeHeight q < r → exactAt W p q) →
        exactAt (fillPair it w W i j).ret i j ∧
          exactAt (fillPair it w W i j).ret j i ∧
          (∀ p q, exactAt W p q → exactAt (fillPair it w W i j).ret p q) := by
    intro r W i j hi hj hprev
    have hval :
        ∀ val : ℝ, val = cutWeight w (it.subtree i).leaves (it.subtree j).leaves →
          exactAt (setSymm W i j val) i j ∧
            exactAt (setSymm W i j val) j i ∧
            (∀ p q, exactAt W p q → exactAt (setSymm W i j val) p q) := by
      intro val hveq
      refine ⟨?_, ?_, ?_⟩
      · simp [exactAt, setSymm, hveq]
      · simp [exactAt, setSymm, hveq, cutWeight_symm hw]
      · intro p q hpq
        simp only [exactAt, setSymm]
        split_ifs with hcond
        · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hveq
          · rw [hveq, cutWeight_symm hw]
        · exact hpq
    unfold fillPair
    cases hki : it.kind i with
    | inl a =>
      cases hkj : it.kind j with
      | inl b =>
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine hval (w a b) ?_
        rw [hv.subtree_leaf hki, hv.subtree_leaf hkj, UnorderedBTree.leaves_leaf,
          UnorderedBTree.leaves_leaf, cutWeight_singleton]
      | inr jlr =>
        rcases jlr with ⟨j₁, j₂⟩
        have hhi : it.nodeHeight i = 0 := hv.nodeHeight_leaf hki
        have hhj : it.nodeHeight j = 1 + max (it.nodeHeight j₁) (it.nodeHeight j₂) :=
          hv.nodeHeight_node hkj
        omega
    | inr ilr =>
      rcases ilr with ⟨i₁, i₂⟩
      have hhi : it.nodeHeight i = 1 + max (it.nodeHeight i₁) (it.nodeHeight i₂) :=
        hv.nodeHeight_node hki
      have hi₁_lt : it.nodeHeight i₁ < r := by omega
      have hi₂_lt : it.nodeHeight i₂ < r := by omega
      have hiu : (it.subtree i).IsUniqueLeaf := hv.subtree_isUniqueLeaf i
      rw [hv.subtree_node hki] at hiu
      have hi_disj : Disjoint (it.subtree i₁).leaves (it.subtree i₂).leaves :=
        (UnorderedBTree.isUniqueLeaf_node_iff.mp hiu).2.2
      cases hkj : it.kind j with
      | inl b =>
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hhj : it.nodeHeight j = 0 := hv.nodeHeight_leaf hkj
        have hj_lt : it.nodeHeight j < r := by omega
        refine hval (W i₁ j + W i₂ j) ?_
        rw [hprev i₁ j hi₁_lt hj_lt, hprev i₂ j hi₂_lt hj_lt,
          hv.subtree_node hki, UnorderedBTree.leaves_node, cutWeight_union_left w hi_disj]
      | inr jlr =>
        rcases jlr with ⟨j₁, j₂⟩
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hhj : it.nodeHeight j = 1 + max (it.nodeHeight j₁) (it.nodeHeight j₂) :=
          hv.nodeHeight_node hkj
        have hj₁_lt : it.nodeHeight j₁ < r := by omega
        have hj₂_lt : it.nodeHeight j₂ < r := by omega
        have hju : (it.subtree j).IsUniqueLeaf := hv.subtree_isUniqueLeaf j
        rw [hv.subtree_node hkj] at hju
        have hj_disj : Disjoint (it.subtree j₁).leaves (it.subtree j₂).leaves :=
          (UnorderedBTree.isUniqueLeaf_node_iff.mp hju).2.2
        refine hval (W i₁ j₁ + W i₁ j₂ + W i₂ j₁ + W i₂ j₂) ?_
        rw [hprev i₁ j₁ hi₁_lt hj₁_lt, hprev i₁ j₂ hi₁_lt hj₂_lt,
          hprev i₂ j₁ hi₂_lt hj₁_lt, hprev i₂ j₂ hi₂_lt hj₂_lt,
          hv.subtree_node hki, hv.subtree_node hkj, UnorderedBTree.leaves_node,
          UnorderedBTree.leaves_node, cutWeight_union_left w hi_disj,
          cutWeight_union_right w _ hj_disj, cutWeight_union_right w _ hj_disj]
        ring
  have hinner :
      ∀ (r : ℕ) (i : Fin m) (js : List (Fin m)) (W : Fin m → Fin m → ℝ),
        it.nodeHeight i = r →
        (∀ j ∈ js, it.nodeHeight j ≤ r) →
        (∀ p q, it.nodeHeight p < r → it.nodeHeight q < r → exactAt W p q) →
        (∀ j ∈ js, exactAt (foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W).ret i j ∧
          exactAt (foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W).ret j i) ∧
        (∀ p q, exactAt W p q →
          exactAt (foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W).ret p q) := by
    intro r i js
    induction js with
    | nil =>
      intro W _ _ _
      exact ⟨fun _ hj ↦ absurd hj List.not_mem_nil, fun _ _ hpq ↦ hpq⟩
    | cons j js ih =>
      intro W hi hjs hprev
      have hj : it.nodeHeight j ≤ r := hjs j List.mem_cons_self
      obtain ⟨hij, hji, hpres⟩ := hfill_exact r W i j hi hj hprev
      have hprev' : ∀ p q, it.nodeHeight p < r → it.nodeHeight q < r →
          exactAt (fillPair it w W i j).ret p q :=
        fun p q hp hq ↦ hpres p q (hprev p q hp hq)
      obtain ⟨hrest, hpres_rest⟩ :=
        ih (fillPair it w W i j).ret hi (fun x hx ↦ hjs x (List.mem_cons_of_mem j hx)) hprev'
      simp only [foldTimeM, TimeM.ret_bind]
      refine ⟨?_, fun p q hpq ↦ hpres_rest p q (hpres p q hpq)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hpres_rest i x hij, hpres_rest x i hji⟩
      · exact hrest x hx'
  have houter :
      ∀ (r : ℕ) (is js : List (Fin m)) (W : Fin m → Fin m → ℝ),
        (∀ i ∈ is, it.nodeHeight i = r) →
        (∀ j ∈ js, it.nodeHeight j ≤ r) →
        (∀ p q, it.nodeHeight p < r → it.nodeHeight q < r → exactAt W p q) →
        (∀ i ∈ is, ∀ j ∈ js,
          exactAt (foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W₁)
            is W).ret i j ∧
          exactAt (foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W₁)
            is W).ret j i) ∧
        (∀ p q, exactAt W p q →
          exactAt (foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W₁)
            is W).ret p q) := by
    intro r is js
    induction is with
    | nil =>
      intro W _ _ _
      exact ⟨fun _ hi ↦ absurd hi List.not_mem_nil, fun _ _ hpq ↦ hpq⟩
    | cons i is ih =>
      intro W his hjs hprev
      have hi : it.nodeHeight i = r := his i List.mem_cons_self
      obtain ⟨hrow, hpres⟩ := hinner r i js W hi hjs hprev
      have hprev' : ∀ p q, it.nodeHeight p < r → it.nodeHeight q < r →
          exactAt (foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) js W).ret p q :=
        fun p q hp hq ↦ hpres p q (hprev p q hp hq)
      obtain ⟨hrest, hpres_rest⟩ :=
        ih _ (fun x hx ↦ his x (List.mem_cons_of_mem i hx)) hjs hprev'
      simp only [foldTimeM, TimeM.ret_bind]
      refine ⟨?_, fun p q hpq ↦ hpres_rest p q (hpres p q hpq)⟩
      intro x hx j hj
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hpres_rest x j (hrow j hj).1, hpres_rest j x (hrow j hj).2⟩
      · exact hrest x hx' j hj
  let processLevel : (Fin m → Fin m → ℝ) → ℕ → TimeM ℕ (Fin m → Fin m → ℝ) := fun W r ↦
    let Hr := allNodes.filter (fun u ↦ decide (it.nodeHeight u = r))
    let Pr := allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ r))
    foldTimeM (fun W₁ i ↦ foldTimeM (fun W₂ j ↦ fillPair it w W₂ i j) Pr W₁) Hr W
  have hlevels :
      ∀ k : ℕ, ∀ p q : Fin m, it.nodeHeight p < k → it.nodeHeight q < k →
        exactAt (foldTimeM processLevel (List.range k) (fun _ _ ↦ 0)).ret p q := by
    intro k
    induction k with
    | zero => intro p _ hp; exact absurd hp (Nat.not_lt_zero _)
    | succ k ih =>
      have hfold_append :
          ∀ (l₁ l₂ : List ℕ) (W : Fin m → Fin m → ℝ),
            (foldTimeM processLevel (l₁ ++ l₂) W).ret =
              (foldTimeM processLevel l₂ (foldTimeM processLevel l₁ W).ret).ret := by
        intro l₁ l₂
        induction l₁ with
        | nil => intro W; rfl
        | cons a as iha =>
          intro W
          simp only [List.cons_append, foldTimeM, TimeM.ret_bind]
          exact iha _
      intro p q hp hq
      rw [List.range_succ, hfold_append]
      simp only [foldTimeM, TimeM.ret_bind, TimeM.ret_pure]
      let Wk := (foldTimeM processLevel (List.range k) (fun _ _ ↦ 0)).ret
      have hHr : ∀ i ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u = k)),
          it.nodeHeight i = k := fun i hi ↦ by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2
      have hPr : ∀ j ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ k)),
          it.nodeHeight j ≤ k := fun j hj ↦ by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hj).2
      obtain ⟨hnew, hpres⟩ := houter k _ _ Wk hHr hPr ih
      by_cases hp_eq : it.nodeHeight p = k
      · have hp_mem : p ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u = k)) :=
          List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true hp_eq⟩
        have hq_mem : q ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ k)) :=
          List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true (by omega)⟩
        exact (hnew p hp_mem q hq_mem).1
      · by_cases hq_eq : it.nodeHeight q = k
        · have hq_mem : q ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u = k)) :=
            List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq_eq⟩
          have hp_mem : p ∈ allNodes.filter (fun u ↦ decide (it.nodeHeight u ≤ k)) :=
            List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true (by omega)⟩
          exact (hnew q hq_mem p hp_mem).2
        · exact hpres p q (ih p q (by omega) (by omega))
  refine ⟨hv, fun i j ↦ ?_⟩
  simp only [buildDS, TimeM.ret_bind, TimeM.ret_pure]
  exact hlevels m i j (hv.nodeHeight_lt_nodes i) (hv.nodeHeight_lt_nodes j)

/-! ### $O(n)$ greedy query and $O(n)$ incremental update (`main.tex:852-857`) -/

/-- Revenue gain `|z| * W[stay][z'] - |z'| * W[stay][z]` computed in `O(1)` time from `ds`
(`main.tex:852`). -/
def moveGain {n : ℕ} (ds : GreedyDS n) (mv : InterchangeMove n) : ℝ :=
  match moveEndpoints ds.tree mv with
  | some (_, stay, z, z') =>
    (ds.tree.subSize z : ℝ) * ds.weightTable stay z' -
      (ds.tree.subSize z' : ℝ) * ds.weightTable stay z
  | none => 0

/-- Single node step in the greedy interchange scan, charging `6` ticks (`O(1)` time). -/
private noncomputable def queryStep {n : ℕ} (ds : GreedyDS n)
    (acc : Option (InterchangeMove n) × ℝ) (x : Fin (2 * n - 1)) :
    TimeM ℕ (Option (InterchangeMove n) × ℝ) := by
  classical
  exact do
    TimeM.tick 6
    let mvR : InterchangeMove n := ⟨x, false⟩
    let mvL : InterchangeMove n := ⟨x, true⟩
    let gR := moveGain ds mvR
    let gL := moveGain ds mvL
    let acc1 := if acc.2 < gR then (some mvR, gR) else acc
    let acc2 := if acc1.2 < gL then (some mvL, gL) else acc1
    pure acc2

/-- Greedy query algorithm (`main.tex:852`): scans all `m = 2n - 1` nodes, evaluates both
interchanges at each internal edge `(x, y)` in `O(1)` time (`6` ticks per node), and returns the
most profitable interchange (or `none` if no interchange strictly increases revenue). -/
noncomputable def queryBestInterchange {n : ℕ} (ds : GreedyDS n) :
    TimeM ℕ (Option (InterchangeMove n)) := do
  let res ← foldTimeM (queryStep ds) (List.finRange (2 * n - 1)) (none, 0)
  pure res.1

/-- Incremental data-structure update algorithm (`main.tex:854-857`): updates tree pointers in
`O(1)` time (`4` ticks) and updates row/column `x` of `W` in `O(n)` time (`3` ticks per node
`u ∈ Fin (2n - 1)`). -/
def updateDS {n : ℕ} (ds : GreedyDS n) (mv : InterchangeMove n) : TimeM ℕ (GreedyDS n) :=
  match moveEndpoints ds.tree mv with
  | none => pure ds
  | some (_, stay, z, z') =>
    let x := mv.nodeX
    let it' := applyMoveTree ds.tree mv
    let step : (Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) → Fin (2 * n - 1) →
        TimeM ℕ (Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) := fun W u ↦ do
      TimeM.tick 3
      let val :=
        if u = x then
          ds.weightTable stay stay + 2 * ds.weightTable stay z' + ds.weightTable z' z'
        else
          ds.weightTable x u + ds.weightTable z' u - ds.weightTable z u
      pure (setSymm W x u val)
    do
      TimeM.tick 4
      let W' ← foldTimeM step (List.finRange (2 * n - 1)) ds.weightTable
      pure ⟨it', W'⟩

private theorem queryStep_time {n : ℕ} (ds : GreedyDS n)
    (acc : Option (InterchangeMove n) × ℝ) (x : Fin (2 * n - 1)) :
    (queryStep ds acc x).time = 6 := by
  classical
  simp [queryStep]

/-- Query time bound (`main.tex:838, 852`): `(queryBestInterchange ds).time ≤ 12 * n`. -/
theorem queryBestInterchange_time_le {n : ℕ} (ds : GreedyDS n) :
    (queryBestInterchange ds).time ≤ 12 * n := by
  simp only [queryBestInterchange, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
  have hle := foldTimeM_time_le (c := 6) (fun acc x ↦ le_of_eq (queryStep_time ds acc x))
    (List.finRange (2 * n - 1)) (none, 0)
  rw [List.length_finRange] at hle
  omega

/-- Update time bound (`main.tex:839, 854-857`): `(updateDS ds mv).time ≤ 6 * n + 4`. -/
theorem updateDS_time_le {n : ℕ} (ds : GreedyDS n) (mv : InterchangeMove n) :
    (updateDS ds mv).time ≤ 6 * n + 4 := by
  unfold updateDS
  cases moveEndpoints ds.tree mv with
  | none => simp
  | some ep =>
    rcases ep with ⟨y, stay, z, z'⟩
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    refine le_trans (Nat.add_le_add_left (foldTimeM_time_le (c := 3) (fun _ _ ↦ by simp) _ _) 4) ?_
    rw [List.length_finRange]
    omega

/-- Every `HCInterchange T T'` is realized by some valid `InterchangeMove` on `ds.tree` whose
`moveGain` equals `mwRevenue w T' - mwRevenue w T`. -/
theorem exists_move_of_interchange {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    {ds : GreedyDS n} {T T' : HCTree n} (hds : ValidDS w ds T) (hstep : HCInterchange T T') :
    ∃ mv : InterchangeMove n, IsValidMove ds.tree mv ∧
      mwRevenue w T' - mwRevenue w T = moveGain ds mv := by
  have hstep_extract :
      ∀ {t t' : UnorderedBTree (Fin n)}, InterchangeStep t t' → t.IsUniqueLeaf →
        ∃ A B C : UnorderedBTree (Fin n),
          t.HasSubtree (.node (.node A B) C) ∧
          treeMergeRev w n t' - treeMergeRev w n t =
            (B.leafCount : ℝ) * cutWeight w A.leaves C.leaves -
              (C.leafCount : ℝ) * cutWeight w A.leaves B.leaves := by
    intro t t' hs hu
    induction hs with
    | root A B C =>
      exact ⟨A, B, C, .refl _, InterchangeStep.treeMergeRev_root_sub hw n hu⟩
    | cong r hstep ih =>
      rename_i l l'
      obtain ⟨hlu, _, _⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
      obtain ⟨A, B, C, hsub, hdiff⟩ := ih hlu
      exact ⟨A, B, C, .left hsub,
        by rw [InterchangeStep.treeMergeRev_cong_sub hw n r hstep, hdiff]⟩
  obtain ⟨A, B, C, hsub, hdiff⟩ :=
    hstep_extract ((hcInterchange_iff T T').mp hstep) T.isUniqueLeaf
  have hv := hds.validTree
  obtain ⟨y, hy⟩ := hv.exists_node_of_hasSubtree hsub
  cases hky : ds.tree.kind y with
  | inl a =>
    rw [hv.subtree_leaf hky] at hy
    exact absurd hy (UnorderedBTree.leaf_ne_node a _ _)
  | inr ylr =>
    rcases ylr with ⟨y₁, y₂⟩
    rw [hv.subtree_node hky] at hy
    obtain ⟨_, hy_ne, hpy₁, hpy₂⟩ := hv.kind_node y y₁ y₂ hky
    have hxy :
        ∃ x c : Fin (2 * n - 1),
          ((x = y₁ ∧ c = y₂) ∨ (x = y₂ ∧ c = y₁)) ∧
          ds.tree.subtree x = .node A B ∧ ds.tree.subtree c = C ∧ ds.tree.parent x = some y := by
      rcases UnorderedBTree.node_eq_node_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨y₁, y₂, Or.inl ⟨rfl, rfl⟩, h1, h2, hpy₁⟩
      · exact ⟨y₂, y₁, Or.inr ⟨rfl, rfl⟩, h2, h1, hpy₂⟩
    obtain ⟨x, c, hxc, hxsub, hcsub, hpx⟩ := hxy
    cases hkx : ds.tree.kind x with
    | inl a =>
      rw [hv.subtree_leaf hkx] at hxsub
      exact absurd hxsub (UnorderedBTree.leaf_ne_node a A B)
    | inr ab =>
      rcases ab with ⟨a, b⟩
      rw [hv.subtree_node hkx] at hxsub
      have hab :
          ∃ sw : Bool,
            moveEndpoints ds.tree ⟨x, sw⟩ =
              some (y, if sw then b else a, if sw then a else b, c) ∧
            ds.tree.subtree (if sw then b else a) = A ∧
            ds.tree.subtree (if sw then a else b) = B := by
        have hif : (if y₁ = x then y₂ else y₁) = c := by
          rcases hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp [hy_ne]
        rcases UnorderedBTree.node_eq_node_iff.mp hxsub with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine ⟨false, ?_, ha, hb⟩
          have hme := moveEndpoints_eq_some (mv := ⟨x, false⟩) hkx hpx hky
          simpa [hif] using hme
        · refine ⟨true, ?_, hb, ha⟩
          have hme := moveEndpoints_eq_some (mv := ⟨x, true⟩) hkx hpx hky
          simpa [hif] using hme
      obtain ⟨sw, hep, hstayA, hzB⟩ := hab
      refine ⟨⟨x, sw⟩, (isValidMove_iff ds.tree ⟨x, sw⟩).mpr (by simp [hep]), ?_⟩
      rw [mwRevenue_eq_treeMergeRev hw T', mwRevenue_eq_treeMergeRev hw T, hdiff]
      simp only [moveGain, hep, hds.weightTable_spec, hv.subSize_eq_leafCount, hstayA, hzB, hcsub]

/-- Fold specification for `queryBestInterchange`. -/
private theorem queryBestInterchange_fold_spec {n : ℕ} (ds : GreedyDS n) :
    ∀ (l : List (Fin (2 * n - 1))) (acc : Option (InterchangeMove n) × ℝ),
      (acc.1 = none → acc.2 = 0) →
      (∀ mv, acc.1 = some mv → 0 < acc.2 ∧ moveGain ds mv = acc.2) →
      let res := (foldTimeM (queryStep ds) l acc).ret
      (res.1 = none → res.2 = 0) ∧
      (∀ mv, res.1 = some mv → 0 < res.2 ∧ moveGain ds mv = res.2) ∧
      acc.2 ≤ res.2 ∧
      (∀ x ∈ l, ∀ sw : Bool, moveGain ds ⟨x, sw⟩ ≤ res.2) := by
  classical
  intro l
  induction l with
  | nil =>
    intro acc hnone hsome
    exact ⟨hnone, hsome, le_rfl, fun _ hx ↦ absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    intro acc hnone hsome
    let mvR : InterchangeMove n := ⟨x, false⟩
    let mvL : InterchangeMove n := ⟨x, true⟩
    let gR := moveGain ds mvR
    let gL := moveGain ds mvL
    let a1 := if acc.2 < gR then (some mvR, gR) else acc
    let a2 := if a1.2 < gL then (some mvL, gL) else a1
    have hstep_ret : (queryStep ds acc x).ret = a2 := by
      simp [queryStep, a2, a1, gL, gR, mvL, mvR]
    have hacc_nonneg : 0 ≤ acc.2 := by
      cases h : acc.1 with
      | none => rw [hnone h]
      | some mv => exact le_of_lt (hsome mv h).1
    have ha1_none : a1.1 = none → a1.2 = 0 := by
      intro h
      dsimp only [a1] at h ⊢
      by_cases hlt : acc.2 < gR
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h ⊢
        exact hnone h
    have ha1_some : ∀ mv, a1.1 = some mv → 0 < a1.2 ∧ moveGain ds mv = a1.2 := by
      intro mv h
      dsimp only [a1] at h ⊢
      split_ifs at h ⊢ with hlt
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨lt_of_le_of_lt hacc_nonneg hlt, rfl⟩
      · exact hsome mv h
    have ha1_ge : acc.2 ≤ a1.2 ∧ gR ≤ a1.2 := by
      dsimp only [a1]
      split_ifs with hlt
      · exact ⟨le_of_lt hlt, le_rfl⟩
      · exact ⟨le_rfl, le_of_not_gt hlt⟩
    have ha2_none : a2.1 = none → a2.2 = 0 := by
      intro h
      dsimp only [a2] at h ⊢
      by_cases hlt : a1.2 < gL
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h ⊢
        exact ha1_none h
    have ha2_some : ∀ mv, a2.1 = some mv → 0 < a2.2 ∧ moveGain ds mv = a2.2 := by
      intro mv h
      dsimp only [a2] at h ⊢
      split_ifs at h ⊢ with hlt
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨lt_of_le_of_lt (le_trans hacc_nonneg ha1_ge.1) hlt, rfl⟩
      · exact ha1_some mv h
    have ha2_ge : a1.2 ≤ a2.2 ∧ gL ≤ a2.2 := by
      dsimp only [a2]
      split_ifs with hlt
      · exact ⟨le_of_lt hlt, le_rfl⟩
      · exact ⟨le_rfl, le_of_not_gt hlt⟩
    obtain ⟨h1, h2, h3, h4⟩ := ih a2 ha2_none ha2_some
    simp only [foldTimeM, TimeM.ret_bind, hstep_ret]
    refine ⟨h1, h2, le_trans ha1_ge.1 (le_trans ha2_ge.1 h3), ?_⟩
    intro y hy sw
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases sw
      · exact le_trans ha1_ge.2 (le_trans ha2_ge.1 h3)
      · exact le_trans ha2_ge.2 h3
    · exact h4 y hy' sw

private theorem moveGain_eq_of_validDS {n : ℕ} {w : Fin n → Fin n → ℝ} {ds : GreedyDS n}
    {T : HCTree n} (hds : ValidDS w ds T) {mv : InterchangeMove n}
    {y stay z z' : Fin (2 * n - 1)} (hep : moveEndpoints ds.tree mv = some (y, stay, z, z')) :
    moveGain ds mv =
      (ds.tree.subSize z : ℝ) *
          cutWeight w (ds.tree.subtree stay).leaves (ds.tree.subtree z').leaves -
        (ds.tree.subSize z' : ℝ) *
          cutWeight w (ds.tree.subtree stay).leaves (ds.tree.subtree z).leaves := by
  simp only [moveGain, hep, hds.weightTable_spec]

/-- Greedy query returns `none` if and only if `T` is locally optimal (`main.tex:838, 852`). -/
theorem queryBestInterchange_none_iff {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {ds : GreedyDS n} {T : HCTree n} (hds : ValidDS w ds T) :
    (queryBestInterchange ds).ret = none ↔ IsLocallyOptimal w T := by
  obtain ⟨hnone, hsome, _, hall⟩ :=
    queryBestInterchange_fold_spec ds (List.finRange (2 * n - 1)) (none, 0)
      (fun _ ↦ rfl) (fun _ h ↦ by cases h)
  have hret : (queryBestInterchange ds).ret =
      (foldTimeM (queryStep ds) (List.finRange (2 * n - 1)) (none, 0)).ret.1 := by
    simp only [queryBestInterchange, TimeM.ret_bind, TimeM.ret_pure]
  rw [hret]
  constructor
  · intro hq
    refine IsLocallyOptimal.intro fun T' hstep ↦ ?_
    obtain ⟨mv, _, hgain⟩ := exists_move_of_interchange hw hds hstep
    have hle := hall mv.nodeX (List.mem_finRange mv.nodeX) mv.swapLeft
    rw [hnone hq] at hle
    linarith
  · intro hopt
    cases hres : (foldTimeM (queryStep ds) (List.finRange (2 * n - 1)) (none, 0)).ret.1 with
    | none => rfl
    | some mv =>
      obtain ⟨hpos, heq⟩ := hsome mv hres
      cases hep : moveEndpoints ds.tree mv with
      | none =>
        have h0 : moveGain ds mv = 0 := by simp [moveGain, hep]
        linarith
      | some ep =>
        rcases ep with ⟨y, stay, z, z'⟩
        obtain ⟨T', hstep, _, hrev, _, _⟩ := applyMoveTree_valid hw hds.validTree hep
        have hgain_eq := moveGain_eq_of_validDS hds hep
        have hle := hopt.le_of_interchange hstep
        linarith

/-- Greedy query optimality (`main.tex:838, 852`): whenever
`(queryBestInterchange ds).ret = some mv`, `mv` is a valid move yielding an interchange `T'` that
strictly increases revenue and maximizes revenue over all interchanges available from `T`. -/
theorem queryBestInterchange_some_spec {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {ds : GreedyDS n} {T : HCTree n} (hds : ValidDS w ds T)
    {mv : InterchangeMove n} (hq : (queryBestInterchange ds).ret = some mv) :
    IsValidMove ds.tree mv ∧
      ∃ T' : HCTree n,
        IsProfitableInterchange w T T' ∧
        IndexedTree.ValidTree (applyMoveTree ds.tree mv) T' ∧
        ∀ T'' : HCTree n, HCInterchange T T'' → mwRevenue w T'' ≤ mwRevenue w T' := by
  obtain ⟨_, hsome, _, hall⟩ :=
    queryBestInterchange_fold_spec ds (List.finRange (2 * n - 1)) (none, 0)
      (fun _ ↦ rfl) (fun _ h ↦ by cases h)
  have hret : (queryBestInterchange ds).ret =
      (foldTimeM (queryStep ds) (List.finRange (2 * n - 1)) (none, 0)).ret.1 := by
    simp only [queryBestInterchange, TimeM.ret_bind, TimeM.ret_pure]
  rw [hret] at hq
  obtain ⟨hpos, heq⟩ := hsome mv hq
  cases hep : moveEndpoints ds.tree mv with
  | none =>
    have h0 : moveGain ds mv = 0 := by simp [moveGain, hep]
    linarith
  | some ep =>
    rcases ep with ⟨y, stay, z, z'⟩
    obtain ⟨T', hstep, hvt', hrev, _, _⟩ := applyMoveTree_valid hw hds.validTree hep
    have hgain_eq := moveGain_eq_of_validDS hds hep
    refine ⟨(isValidMove_iff ds.tree mv).mpr (by simp [hep]), T',
      IsProfitableInterchange.intro hstep (by linarith), hvt', ?_⟩
    intro T'' hstep''
    obtain ⟨mv'', _, hgain''⟩ := exists_move_of_interchange hw hds hstep''
    have hle := hall mv''.nodeX (List.mem_finRange mv''.nodeX) mv''.swapLeft
    linarith

theorem updateDS_ret_tree_eq {n : ℕ} {ds : GreedyDS n} {mv : InterchangeMove n}
    {ep : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1)}
    (hep : moveEndpoints ds.tree mv = some ep) :
    (updateDS ds mv).ret.tree = applyMoveTree ds.tree mv := by
  rcases ep with ⟨y, stay, z, z'⟩
  simp only [updateDS, hep, TimeM.ret_bind, TimeM.ret_pure]

/-- Correctness of the `O(n)` incremental update (`main.tex:839, 854-857`):
updating `ds` with a valid move `mv` maintains the full `ValidDS` invariant for the resulting
interchanged HC tree `T'`. -/
theorem updateDS_valid {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    {ds : GreedyDS n} {T : HCTree n} (hds : ValidDS w ds T) {mv : InterchangeMove n}
    (hmv : IsValidMove ds.tree mv) :
    ∃ T' : HCTree n,
      HCInterchange T T' ∧
      mwRevenue w T' = mwRevenue w T + moveGain ds mv ∧
      ValidDS w (updateDS ds mv).ret T' := by
  cases hep : moveEndpoints ds.tree mv with
  | none =>
    rw [isValidMove_iff, hep] at hmv
    simp at hmv
  | some ep =>
    rcases ep with ⟨y, stay, z, z'⟩
    obtain ⟨T', hstep, hvt', hrev, hleaves_ne, hleaves_x⟩ :=
      applyMoveTree_valid hw hds.validTree hep
    have hv := hds.validTree
    obtain ⟨_, hsub_x, hsub_y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      moveEndpoints_spec hv hep
    let x := mv.nodeX
    let it' := applyMoveTree ds.tree mv
    have hyu : (ds.tree.subtree y).IsUniqueLeaf := hv.subtree_isUniqueLeaf y
    rw [hsub_y, hsub_x] at hyu
    obtain ⟨hsz_u, _, hsz_z'⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hyu
    obtain ⟨_, _, hstay_z⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hsz_u
    have hstay_z' : Disjoint (ds.tree.subtree stay).leaves (ds.tree.subtree z').leaves :=
      hsz_z'.mono_left (by rw [UnorderedBTree.leaves_node]; exact Finset.subset_union_left)
    have hval_spec :
        ∀ u : Fin (2 * n - 1),
          (if u = x then
            ds.weightTable stay stay + 2 * ds.weightTable stay z' + ds.weightTable z' z'
          else
            ds.weightTable x u + ds.weightTable z' u - ds.weightTable z u) =
          cutWeight w (it'.subtree x).leaves (it'.subtree u).leaves := by
      intro u
      split_ifs with hux
      · subst hux
        rw [hleaves_x, cutWeight_union_left w hstay_z', cutWeight_union_right w _ hstay_z',
          cutWeight_union_right w _ hstay_z', cutWeight_symm hw (ds.tree.subtree z').leaves
            (ds.tree.subtree stay).leaves]
        simp only [hds.weightTable_spec]
        ring
      · rw [hleaves_x, hleaves_ne u hux, cutWeight_union_left w hstay_z',
          hds.weightTable_spec x u, hds.weightTable_spec z' u, hds.weightTable_spec z u,
          hsub_x, UnorderedBTree.leaves_node, cutWeight_union_left w hstay_z]
        ring
    let step : (Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) → Fin (2 * n - 1) →
        TimeM ℕ (Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ) := fun W u ↦ do
      TimeM.tick 3
      let val :=
        if u = x then
          ds.weightTable stay stay + 2 * ds.weightTable stay z' + ds.weightTable z' z'
        else
          ds.weightTable x u + ds.weightTable z' u - ds.weightTable z u
      pure (setSymm W x u val)
    have hfold :
        ∀ (us : List (Fin (2 * n - 1))) (W : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ),
          (∀ p q, p ≠ x → q ≠ x →
            W p q = cutWeight w (it'.subtree p).leaves (it'.subtree q).leaves) →
          (∀ u, W x u = cutWeight w (it'.subtree x).leaves (it'.subtree u).leaves →
            (foldTimeM step us W).ret x u =
              cutWeight w (it'.subtree x).leaves (it'.subtree u).leaves) ∧
          (∀ u, W u x = cutWeight w (it'.subtree u).leaves (it'.subtree x).leaves →
            (foldTimeM step us W).ret u x =
              cutWeight w (it'.subtree u).leaves (it'.subtree x).leaves) ∧
          (∀ u ∈ us,
            (foldTimeM step us W).ret x u =
              cutWeight w (it'.subtree x).leaves (it'.subtree u).leaves ∧
            (foldTimeM step us W).ret u x =
              cutWeight w (it'.subtree u).leaves (it'.subtree x).leaves) ∧
          (∀ p q, p ≠ x → q ≠ x →
            (foldTimeM step us W).ret p q =
              cutWeight w (it'.subtree p).leaves (it'.subtree q).leaves) := by
      intro us
      induction us with
      | nil =>
        intro W hne
        exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ hu ↦ absurd hu List.not_mem_nil, hne⟩
      | cons u us ih =>
        intro W hne
        let W₁ := (step W u).ret
        have hW₁_ne : ∀ p q, p ≠ x → q ≠ x →
            W₁ p q = cutWeight w (it'.subtree p).leaves (it'.subtree q).leaves := by
          intro p q hp hq
          simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, hp, hq, false_and,
            and_false, or_self, ↓reduceIte]
          exact hne p q hp hq
        have hW₁_xu : W₁ x u = cutWeight w (it'.subtree x).leaves (it'.subtree u).leaves := by
          simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, true_and, true_or,
            ↓reduceIte]
          exact hval_spec u
        have hW₁_ux : W₁ u x = cutWeight w (it'.subtree u).leaves (it'.subtree x).leaves := by
          simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, true_and, or_true,
            ↓reduceIte]
          rw [hval_spec u, cutWeight_symm hw]
        have hW₁_pres_x : ∀ v, W x v = cutWeight w (it'.subtree x).leaves (it'.subtree v).leaves →
            W₁ x v = cutWeight w (it'.subtree x).leaves (it'.subtree v).leaves := by
          intro v hv_eq
          by_cases hc : v = u ∨ (x = u ∧ v = x)
          · simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, true_and, hc, ↓reduceIte]
            rcases hc with rfl | ⟨rfl, rfl⟩
            · exact hval_spec v
            · exact hval_spec x
          · simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, true_and, hc, ↓reduceIte]
            exact hv_eq
        have hW₁_pres_ux : ∀ v, W v x = cutWeight w (it'.subtree v).leaves (it'.subtree x).leaves →
            W₁ v x = cutWeight w (it'.subtree v).leaves (it'.subtree x).leaves := by
          intro v hv_eq
          by_cases hc : (v = x ∧ x = u) ∨ v = u
          · simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, and_true, hc, ↓reduceIte]
            rcases hc with ⟨rfl, rfl⟩ | rfl
            · exact hval_spec x
            · rw [hval_spec v, cutWeight_symm hw]
          · simp only [W₁, step, TimeM.ret_bind, TimeM.ret_pure, setSymm, and_true, hc, ↓reduceIte]
            exact hv_eq
        obtain ⟨hih1, hih2, hih3, hih4⟩ := ih W₁ hW₁_ne
        simp only [foldTimeM, TimeM.ret_bind]
        refine ⟨fun v hv_eq ↦ hih1 v (hW₁_pres_x v hv_eq),
          fun v hv_eq ↦ hih2 v (hW₁_pres_ux v hv_eq), ?_, hih4⟩
        intro v hv_mem
        rcases List.mem_cons.mp hv_mem with rfl | hv'
        · exact ⟨hih1 v hW₁_xu, hih2 v hW₁_ux⟩
        · exact hih3 v hv'
    have hinit_ne : ∀ p q, p ≠ x → q ≠ x →
        ds.weightTable p q = cutWeight w (it'.subtree p).leaves (it'.subtree q).leaves := by
      intro p q hp hq
      rw [hds.weightTable_spec p q, hleaves_ne p hp, hleaves_ne q hq]
    obtain ⟨_, _, hrow, hother⟩ := hfold (List.finRange (2 * n - 1)) ds.weightTable hinit_ne
    have hgain_eq := moveGain_eq_of_validDS hds hep
    have htree_eq : (updateDS ds mv).ret.tree = applyMoveTree ds.tree mv := by
      simp only [updateDS, hep, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨T', hstep, by linarith, htree_eq.symm ▸ hvt', fun i j ↦ ?_⟩
    simp only [updateDS, hep, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hix : i = x
    · subst hix
      exact (hrow j (List.mem_finRange j)).1
    · by_cases hjx : j = x
      · subst hjx
        exact (hrow i (List.mem_finRange i)).2
      · exact hother i j hix hjx

/-! ### Asymptotic `CostIsBigO` bounds and combined Section 5 Lemma (`main.tex:835-841`) -/

/-- Asymptotic preprocessing time bound: `O(n²)` (`main.tex:837`). -/
theorem buildDS_time_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ 2)
      (fun p : Σ n : ℕ, { it : IndexedTree n // ∃ T, IndexedTree.ValidTree it T } ×
          (Fin n → Fin n → ℝ) ↦ p.1)
      (fun p ↦ (buildDS p.2.1.1 p.2.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ 16 * n ^ 2 + 4 * n) ?_ ?_ ?_
  · intro m n hmn
    exact Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hmn 2))
      (Nat.mul_le_mul_left 4 hmn)
  · refine Asymptotics.IsBigO.of_bound 20 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rintro ⟨n, ⟨it, T, hv⟩, w⟩
    exact buildDS_time_le hv w

/-- Asymptotic space usage bound: `O(n²)` (`main.tex:837`). -/
theorem spaceUsage_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ 2)
      (fun p : Σ n : ℕ, GreedyDS n ↦ p.1)
      (fun p ↦ p.2.spaceUsage) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ 4 * n ^ 2 + 6 * n + 1) ?_ ?_ ?_
  · intro m n hmn
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hmn 2))
        (Nat.mul_le_mul_left 6 hmn)) 1
  · refine Asymptotics.IsBigO.of_bound 11 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rintro ⟨n, ds⟩
    exact ds.spaceUsage_le

/-- Asymptotic greedy-query time bound: `O(n)` (`main.tex:838`). -/
theorem queryBestInterchange_time_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : Σ n : ℕ, GreedyDS n ↦ p.1)
      (fun p ↦ (queryBestInterchange p.2).time) :=
  Cslib.CostIsBigO.of_le_add_mul 0 12 fun ⟨_, ds⟩ ↦ by
    simpa only [Nat.zero_add] using queryBestInterchange_time_le ds

/-- Asymptotic data-structure update time bound: `O(n)` (`main.tex:839`). -/
theorem updateDS_time_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : Σ n : ℕ, GreedyDS n × InterchangeMove n ↦ p.1)
      (fun p ↦ (updateDS p.2.1 p.2.2).time) :=
  Cslib.CostIsBigO.of_le_add_mul 4 6 fun ⟨_, ds, mv⟩ ↦ by
    dsimp only
    have := updateDS_time_le ds mv
    omega

/-- Section 5 Lemma (`main.tex:835-841`):
Given an HC tree `T` of order `n` and a symmetric similarity function `w : Fin n → Fin n → ℝ`,
there exists an array-based data structure (`GreedyDS`) initialized by `buildDS` in `O(n²)` time
and `O(n²)` space such that:
1. `queryBestInterchange` queries the data structure in `O(n)` time (`≤ 12 n`) and finds the
   most profitable interchange (or certifies local optimality when returning `none`).
2. `updateDS` updates the data structure in `O(n)` time (`≤ 6 n + 4`) after applying any valid
   interchange move, maintaining the full invariant for the resulting HC tree. -/
theorem local_search_data_structure {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (T : HCTree n) :
    ∃ (it : IndexedTree n),
      IndexedTree.ValidTree it T ∧
      let init := buildDS it w
      ValidDS w init.ret T ∧
      init.time ≤ 16 * n ^ 2 + 4 * n ∧
      init.ret.spaceUsage ≤ 4 * n ^ 2 + 6 * n + 1 ∧
      (∀ (ds : GreedyDS n) (S : HCTree n), ValidDS w ds S →
        (queryBestInterchange ds).time ≤ 12 * n ∧
        ((queryBestInterchange ds).ret = none ↔ IsLocallyOptimal w S) ∧
        (∀ mv, (queryBestInterchange ds).ret = some mv →
          IsValidMove ds.tree mv ∧
          ∃ S' : HCTree n,
            IsProfitableInterchange w S S' ∧
            ∀ S'' : HCTree n, HCInterchange S S'' → mwRevenue w S'' ≤ mwRevenue w S')) ∧
      (∀ (ds : GreedyDS n) (S : HCTree n) (mv : InterchangeMove n),
        ValidDS w ds S → IsValidMove ds.tree mv →
        (updateDS ds mv).time ≤ 6 * n + 4 ∧
        ∃ S' : HCTree n,
          HCInterchange S S' ∧
          mwRevenue w S' = mwRevenue w S + moveGain ds mv ∧
          ValidDS w (updateDS ds mv).ret S') := by
  obtain ⟨it, hv⟩ := IndexedTree.exists_indexedTree T
  refine ⟨it, hv, buildDS_valid hv hw, buildDS_time_le hv w, (buildDS it w).ret.spaceUsage_le,
    ?_, ?_⟩
  · intro ds S hds
    refine ⟨queryBestInterchange_time_le ds, queryBestInterchange_none_iff hw hds, ?_⟩
    intro mv hq
    obtain ⟨hmv, S', hprof, _, hmax⟩ := queryBestInterchange_some_spec hw hds hq
    exact ⟨hmv, S', hprof, hmax⟩
  · intro ds S mv hds hmv
    exact ⟨updateDS_time_le ds mv, updateDS_valid hw hds hmv⟩

end Papers.arxiv_2405_15983
