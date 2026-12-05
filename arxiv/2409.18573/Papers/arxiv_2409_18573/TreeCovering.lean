module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.TreeStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Breadth-First Greedy Interval Coverings and Cumulative Count Decomposition

This module formalizes the breadth-first greedy covering $\mathcal{C}(v)$ of cumulative leaf
intervals $\overrightarrow{\mathcal{I}}(v)$ and Lemma IV.1 from Section IV.1
(`l2-opt.tex`) of Rameshwar, Tandon, and Sharma
(`arXiv:2409.18573`) under standard Lean axioms:

1. **Breadth-first greedy covering**: iterative level-by-level greedy algorithm `greedyStep` and
   `greedyCovering` starting at level $0$ and proceeding down to level $h = m - 1$.
2. **Explicit left-sibling characterization (Lemma IV.1)**: explicit description
   `greedyCovering_eq_explicit` of $\mathcal{C}(v)$ in terms of the rightmost non-maximal level
   index $\tau(v)$ (`lastNonMaxIndex`).
3. **Exact partition and cumulative count identity**: pairwise disjointness and exact union
   `greedyCovering_disjoint_and_biUnion` of leaf sets across $\mathcal{C}(v)$, yielding
   $\sum_{u \in \mathcal{C}(v)} \chi(u) = \overline{c}_{\mathrm{leafEquiv}(v)}$
   (`sum_greedyCovering_nodeCount`).

## Main declarations

- `Papers.arxiv_2409_18573.greedyStep`, `Papers.arxiv_2409_18573.targetLeafSet`,
  `Papers.arxiv_2409_18573.greedyCovering`:
  breadth-first greedy covering $\mathcal{C}(v)$ of $\overrightarrow{\mathcal{I}}(v)$.
- `Papers.arxiv_2409_18573.leafPrefix`, `Papers.arxiv_2409_18573.extendPrefixNode`,
  `Papers.arxiv_2409_18573.prefixPathNode`, `Papers.arxiv_2409_18573.lastNonMaxIndex`:
  prefix-path nodes and rightmost non-maximal index $\tau(v)$.
- `Papers.arxiv_2409_18573.greedyCovering_eq_explicit`:
  Lemma IV.1 characterizing $\mathcal{C}(v)$.
- `Papers.arxiv_2409_18573.greedyCovering_disjoint_and_biUnion`,
  `Papers.arxiv_2409_18573.sum_greedyCovering_nodeCount`:
  exact partition of `targetLeafSet v` and cumulative count sum identity.

## Source correspondence

From `l2-opt.tex` (Section IV.1):

- Breadth-first covering procedure (`l2-opt.tex:8-12`): `greedyStep`, `targetLeafSet`,
  `greedyCovering`, `lastNonMaxIndex`.
- Lemma IV.1 (`\label{lem:tau}`, `l2-opt.tex:14-21`): `greedyCovering_eq_explicit`.
- Exact cumulative count decomposition (`\eqref{eq:cdfcompute}`):
  `greedyCovering_disjoint_and_biUnion`, `sum_greedyCovering_nodeCount`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2409_18573

/-! ### Breadth-First Greedy Covering and Lemma IV.1 -/

section GreedyCovering

/-- One step of the breadth-first greedy covering algorithm at level `i : Fin (h + 1)`. -/
def greedyStep {h : ℕ} {n : Fin h → ℕ}
    (state : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s)))
    (i : Fin (h + 1)) :
    Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s)) := by
  classical
  let levelNodes : Finset (TreeNode h n) :=
    Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)
  let Ui := levelNodes.filter fun u ↦ nodeLeafSet u ⊆ state.2
  exact (state.1 ∪ Ui, state.2 \ Ui.biUnion nodeLeafSet)

/-- Target initial leaf set $J_0 = \{k \in \mathrm{Fin}\,K \mid k \le \mathrm{leafEquiv}(v)\}$
corresponding to $\overrightarrow{\mathcal{I}}(v)$. -/
def targetLeafSet {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    Finset (Fin (∏ s : Fin h, n s)) :=
  Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ k ≤ leafEquiv v

/-- Breadth-first greedy covering $\mathcal{C}(v)$ of $\overrightarrow{\mathcal{I}}(v)$
starting at level $0$ and proceeding down to level $h$ (`l2-opt.tex:8-10`). -/
def greedyCovering {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) : Finset (TreeNode h n) :=
  (Fin.foldl (h + 1) greedyStep (∅, targetLeafSet v)).1

/-- Unfolding formula for `greedyCovering`. -/
lemma greedyCovering_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    greedyCovering v = (Fin.foldl (h + 1) greedyStep (∅, targetLeafSet v)).1 := rfl

/-- Prefix path $(v_0, \dots, v_{r-1})$ of a leaf $v$ up to level $r \le h$. -/
def leafPrefix {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : ℕ) (hr : r ≤ h) :
    ∀ s : Fin r, Fin (n ⟨s.1, lt_of_lt_of_le s.2 hr⟩) :=
  fun s ↦ v ⟨s.1, lt_of_lt_of_le s.2 hr⟩

/-- Unfolding formula for `leafPrefix`. -/
lemma leafPrefix_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : ℕ) (hr : r ≤ h) :
    leafPrefix v r hr = fun (s : Fin r) ↦ v ⟨s.1, lt_of_lt_of_le s.2 hr⟩ := rfl

/-- Applied evaluation of `leafPrefix`. -/
@[simp] lemma leafPrefix_apply {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : ℕ) (hr : r ≤ h)
    (s : Fin r) :
    leafPrefix v r hr s = v ⟨s.1, lt_of_lt_of_le s.2 hr⟩ := rfl

/-- Node at level $r + 1$ with path $(v_0, \dots, v_{r-1}, c)$ for $r : \mathrm{Fin}\,h$ and
$c : \mathrm{Fin}(n_r)$. -/
def extendPrefixNode {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : Fin h)
    (c : Fin (n r)) : TreeNode h n :=
  childNode ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, leafPrefix v r.1 (Nat.le_of_lt r.2)⟩ r.2 c

/-- Unfolding formula for `extendPrefixNode`. -/
lemma extendPrefixNode_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : Fin h)
    (c : Fin (n r)) :
    extendPrefixNode v r c =
      childNode ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, leafPrefix v r.1 (Nat.le_of_lt r.2)⟩ r.2 c := rfl

/-- Node at level $r + 1$ along the leaf path $(v_0, \dots, v_r)$. -/
def prefixPathNode {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : Fin h) : TreeNode h n :=
  extendPrefixNode v r (v r)

/-- Unfolding formula for `prefixPathNode`. -/
lemma prefixPathNode_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : Fin h) :
    prefixPathNode v r = extendPrefixNode v r (v r) := rfl

/-- Rightmost index $\tau(v) \in \mathrm{Fin}\,h$ where $(v\,\tau).1 + 1 < n\,\tau$, defined
whenever $v$ is not the last leaf. -/
def lastNonMaxIndex {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (hNotLast : ¬ ∀ r : Fin h, (v r).1 + 1 = n r) : Fin h := by
  classical
  have hne : (Finset.univ.filter fun r : Fin h ↦ (v r).1 + 1 < n r).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hNotLast
    intro r
    have hnot : ¬ ((v r).1 + 1 < n r) := by
      have hm : r ∉ Finset.univ.filter fun r : Fin h ↦ (v r).1 + 1 < n r := by simp [hemp]
      simpa using hm
    have hlt := (v r).2
    omega
  exact (Finset.univ.filter fun r : Fin h ↦ (v r).1 + 1 < n r).max' hne

/-- At $\tau = \mathrm{lastNonMaxIndex}\,v$, we have $(v\,\tau).1 + 1 < n\,\tau$. -/
lemma lastNonMaxIndex_lt {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (hNotLast : ¬ ∀ r : Fin h, (v r).1 + 1 = n r) :
    (v (lastNonMaxIndex v hNotLast)).1 + 1 < n (lastNonMaxIndex v hNotLast) := by
  classical
  let S := Finset.univ.filter fun r : Fin h ↦ (v r).1 + 1 < n r
  have hmem : lastNonMaxIndex v hNotLast ∈ S := by
    dsimp [lastNonMaxIndex, S]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- For every index $r > \tau(v)$, the coordinate $v\,r$ is maximal: $(v\,r).1 + 1 = n\,r$. -/
lemma eq_of_gt_lastNonMaxIndex {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (hNotLast : ¬ ∀ r : Fin h, (v r).1 + 1 = n r) {r : Fin h}
    (hr : lastNonMaxIndex v hNotLast < r) :
    (v r).1 + 1 = n r := by
  classical
  let S := Finset.univ.filter fun s : Fin h ↦ (v s).1 + 1 < n s
  have hnotmem : r ∉ S := by
    intro hmem
    have hle : r ≤ lastNonMaxIndex v hNotLast := by
      dsimp [lastNonMaxIndex]
      exact Finset.le_max' S r hmem
    exact not_lt.mpr hle hr
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
  have hlt := (v r).2
  omega

/-- Step formula for `nodeLevelEquiv` on `leafPrefix`. -/
lemma nodeLevelEquiv_leafPrefix_succ {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) (r : Fin h) :
    (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (leafPrefix v (r.1 + 1)
      (Nat.succ_le_of_lt r.2))).1 =
      (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (leafPrefix v r.1 (Nat.le_of_lt r.2))).1 *
        n r + (v r).1 := by
  have hch :
      (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2)⟩ :
        TreeNode h n) =
        childNode ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, leafPrefix v r.1 (Nat.le_of_lt r.2)⟩
          r.2 (v r) := by
    ext
    · rfl
    · simp only [childNode_def, heq_eq_eq]
      funext s
      refine Fin.lastCases ?_ ?_ s
      · simp [leafPrefix]
      · intro j
        simp [leafPrefix]
  have hval := nodeLevelEquiv_childNode_val
    ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, leafPrefix v r.1 (Nat.le_of_lt r.2)⟩ r.2 (v r)
  rw [← hch] at hval
  exact hval

/-- Mixed-radix value of a leaf decomposed at prefix length `i ≤ h`. -/
lemma leafEquiv_eq_prefix_mul_add_suffix {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    ∀ (i : ℕ) (hi : i ≤ h),
      ∃ rem : ℕ, rem < subtreeLeafCount n i ∧
        (leafEquiv v).1 =
          (nodeLevelEquiv ⟨i, Nat.lt_succ_of_le hi⟩ (leafPrefix v i hi)).1 *
            subtreeLeafCount n i + rem := by
  intro i hi
  induction hd : h - i generalizing i with
  | zero =>
    have hieq : i = h := by omega
    subst hieq
    refine ⟨0, ?_, ?_⟩
    · rw [subtreeLeafCount_height]; exact zero_lt_one
    · rw [subtreeLeafCount_height, mul_one, add_zero]
      rfl
  | succ d ih =>
    have hilt : i < h := by omega
    have hi1 : i + 1 ≤ h := Nat.succ_le_of_lt hilt
    obtain ⟨rem', hrem'_lt, hrec⟩ := ih (i + 1) hi1 (by omega)
    refine ⟨(v ⟨i, hilt⟩).1 * subtreeLeafCount n (i + 1) + rem', ?_, ?_⟩
    · rw [subtreeLeafCount_step n i hilt]
      have h1 : ((v ⟨i, hilt⟩).1 + 1) * subtreeLeafCount n (i + 1) ≤
          n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (v ⟨i, hilt⟩).2)
      rw [Nat.succ_mul] at h1
      omega
    · rw [hrec, nodeLevelEquiv_leafPrefix_succ v ⟨i, hilt⟩, subtreeLeafCount_step n i hilt]
      ring

/-- When all suffix coordinates $s \ge i$ are maximal ($(v\,s).1 + 1 = n\,s$), the leaf index
satisfies `(leafEquiv v).1 + 1 = (prefix_idx + 1) * subtreeLeafCount n i`. -/
lemma leafEquiv_succ_eq_of_suffix_max {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    ∀ (i : ℕ) (hi : i ≤ h),
      (∀ s : Fin h, i ≤ s.1 → (v s).1 + 1 = n s) →
        (leafEquiv v).1 + 1 =
          ((nodeLevelEquiv ⟨i, Nat.lt_succ_of_le hi⟩ (leafPrefix v i hi)).1 + 1) *
            subtreeLeafCount n i := by
  intro i hi hmax
  induction hd : h - i generalizing i with
  | zero =>
    have hieq : i = h := by omega
    subst hieq
    rw [subtreeLeafCount_height, mul_one]
    rfl
  | succ d ih =>
    have hilt : i < h := by omega
    have hi1 : i + 1 ≤ h := Nat.succ_le_of_lt hilt
    have hrec := ih (i + 1) hi1 (fun s hs ↦ hmax s (by omega)) (by omega)
    have hvi : (v ⟨i, hilt⟩).1 + 1 = n ⟨i, hilt⟩ := hmax ⟨i, hilt⟩ le_rfl
    rw [hrec, nodeLevelEquiv_leafPrefix_succ v ⟨i, hilt⟩, subtreeLeafCount_step n i hilt]
    set p := (nodeLevelEquiv ⟨i, Nat.lt_succ_of_le hi⟩ (leafPrefix v i hi)).1
    set vi := (v ⟨i, hilt⟩).1
    calc
      (p * n ⟨i, hilt⟩ + vi + 1) * subtreeLeafCount n (i + 1)
          = (p * n ⟨i, hilt⟩ + (vi + 1)) * subtreeLeafCount n (i + 1) := by ring
      _ = (p * n ⟨i, hilt⟩ + n ⟨i, hilt⟩) * subtreeLeafCount n (i + 1) := by rw [hvi]
      _ = (p + 1) * (n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1)) := by ring

/-- When some suffix coordinate $s \ge i$ is non-maximal ($(v\,s).1 + 1 < n\,s$), the leaf index
satisfies `(leafEquiv v).1 + 1 < (prefix_idx + 1) * subtreeLeafCount n i`. -/
private lemma leafEquiv_succ_lt_of_exists_lt {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (v : TreeLeaf h n) :
    ∀ (i : ℕ) (hi : i ≤ h),
      (∃ s : Fin h, i ≤ s.1 ∧ (v s).1 + 1 < n s) →
        (leafEquiv v).1 + 1 <
          ((nodeLevelEquiv ⟨i, Nat.lt_succ_of_le hi⟩ (leafPrefix v i hi)).1 + 1) *
            subtreeLeafCount n i := by
  intro i hi hex
  induction hd : h - i generalizing i with
  | zero =>
    have hieq : i = h := by omega
    subst hieq
    rcases hex with ⟨s, hs, _⟩
    exact absurd hs (not_le.mpr s.2)
  | succ d ih =>
    have hilt : i < h := by omega
    have hi1 : i + 1 ≤ h := Nat.succ_le_of_lt hilt
    set p := (nodeLevelEquiv ⟨i, Nat.lt_succ_of_le hi⟩ (leafPrefix v i hi)).1
    set vi := (v ⟨i, hilt⟩).1
    rcases hex with ⟨s, hs_ge, hs_lt⟩
    rcases Nat.eq_or_lt_of_le hs_ge with hsi | hs_gt
    · have hs_eq : s = ⟨i, hilt⟩ := Fin.ext hsi.symm
      subst hs_eq
      obtain ⟨rem', hrem'_lt, hrec⟩ := leafEquiv_eq_prefix_mul_add_suffix v (i + 1) hi1
      have hstep := nodeLevelEquiv_leafPrefix_succ v ⟨i, hilt⟩
      have hSr := subtreeLeafCount_step n i hilt
      have hSr1_pos : 0 < subtreeLeafCount n (i + 1) := subtreeLeafCount_pos hn (i + 1)
      have hmul : (vi + 1 + 1) * subtreeLeafCount n (i + 1) ≤
          n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs_lt)
      calc
        (leafEquiv v).1 + 1
            = (p * n ⟨i, hilt⟩ + vi) * subtreeLeafCount n (i + 1) + rem' + 1 := by
              rw [hrec, hstep]
        _ < (p * n ⟨i, hilt⟩ + vi + 1) * subtreeLeafCount n (i + 1) +
              subtreeLeafCount n (i + 1) := by
              have : (p * n ⟨i, hilt⟩ + vi + 1) * subtreeLeafCount n (i + 1) =
                  (p * n ⟨i, hilt⟩ + vi) * subtreeLeafCount n (i + 1) +
                    subtreeLeafCount n (i + 1) := Nat.succ_mul _ _
              omega
        _ = p * (n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1)) +
              (vi + 1 + 1) * subtreeLeafCount n (i + 1) := by ring
        _ ≤ p * (n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1)) +
              n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1) := Nat.add_le_add_left hmul _
        _ = (p + 1) * subtreeLeafCount n i := by rw [← hSr]; ring
    · have hih := ih (i + 1) hi1 ⟨s, Nat.succ_le_of_lt hs_gt, hs_lt⟩ (by omega)
      have hstep := nodeLevelEquiv_leafPrefix_succ v ⟨i, hilt⟩
      have hSr := subtreeLeafCount_step n i hilt
      have hmul : (vi + 1) * subtreeLeafCount n (i + 1) ≤
          n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (v ⟨i, hilt⟩).2)
      calc
        (leafEquiv v).1 + 1
            < (p * n ⟨i, hilt⟩ + vi + 1) * subtreeLeafCount n (i + 1) := by
              simpa [hstep, p, vi] using hih
        _ = p * (n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1)) +
              (vi + 1) * subtreeLeafCount n (i + 1) := by ring
        _ ≤ p * (n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1)) +
              n ⟨i, hilt⟩ * subtreeLeafCount n (i + 1) := Nat.add_le_add_left hmul _
        _ = (p + 1) * subtreeLeafCount n i := by rw [← hSr]; ring

/-- Helper for `Fin.foldl`: unfolding `Fin.foldl` step by step. -/
lemma foldl_step_invariant {h : ℕ} {n : Fin h → ℕ}
    (P : ℕ → Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s)) → Prop)
    (init : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s)))
    (h0 : P 0 init)
    (hstep : ∀ (i : Fin (h + 1)) st, P i.1 st → P (i.1 + 1) (greedyStep st i)) :
    P (h + 1) (Fin.foldl (h + 1) greedyStep init) := by
  suffices ∀ (m : ℕ) (hm : m ≤ h + 1),
      P m (Fin.foldl m (fun st (j : Fin m) ↦ greedyStep st ⟨j.1, lt_of_lt_of_le j.2 hm⟩) init) by
    exact this (h + 1) le_rfl
  intro m hm
  induction m with
  | zero =>
    simpa using h0
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact hstep ⟨m, hm⟩ _ (ih (Nat.le_of_succ_le hm))

/-- Explicit characterization of the breadth-first greedy covering $\mathcal{C}(v)$ of
$\overrightarrow{\mathcal{I}}(v)$:
- If $v = (n_0 - 1, \dots, n_{h-1} - 1)$ (so $\overrightarrow{\mathcal{I}}(v) = [a, b)$), then
  $\mathcal{C}(v) = \{v_1\}$ (`{rootNode}`).
- Otherwise, letting $\tau = \tau(v)$ be the largest index with $v_\tau < n_\tau - 1$,
  $\mathcal{C}(v)$ consists of all left-sibling nodes $v_{1, j_1, \dots, j_{r-1}, c}$ ($c < v_r$)
  for $r \le \tau$ together with the prefix node $v_{1, j_1, \dots, j_{\tau+1}}$ at level
  $\tau + 1$. -/
theorem greedyCovering_eq_explicit {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (v : TreeLeaf h n) :
    (∀ r : Fin h, (v r).1 + 1 = n r) ∧ greedyCovering v = {rootNode} ∨
      ∃ (hNotLast : ¬ ∀ r : Fin h, (v r).1 + 1 = n r),
        let τ := lastNonMaxIndex v hNotLast
        greedyCovering v =
          (Finset.univ.biUnion fun r : Fin h ↦
            if r ≤ τ then
              (Finset.univ.filter fun c : Fin (n r) ↦ c.1 < (v r).1).image (extendPrefixNode v r)
            else ∅) ∪ {prefixPathNode v τ} := by
  classical
  by_cases hLast : ∀ r : Fin h, (v r).1 + 1 = n r
  · left
    refine ⟨hLast, ?_⟩
    have hTarget : targetLeafSet v = Finset.univ := by
      ext k
      simp only [targetLeafSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      have hmax := leafEquiv_max_val hLast
      have hk := k.2
      omega
    have hinv := foldl_step_invariant
      (fun (m : ℕ) (st : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s))) ↦
        (m = 0 → st = (∅, Finset.univ)) ∧ (1 ≤ m → st = ({rootNode}, ∅)))
      (∅, targetLeafSet v)
      ⟨fun _ ↦ by rw [hTarget], fun h1 ↦ by omega⟩
      (fun i st ⟨h0, h1⟩ ↦ by
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hi0
          subst hi_eq
          have hst0 := h0 rfl
          rw [hst0]
          refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
          have hUi :
              ((Finset.univ.image fun f ↦ (⟨⟨0, Nat.zero_lt_succ h⟩, f⟩ : TreeNode h n)).filter
                fun u ↦ nodeLeafSet u ⊆ Finset.univ) = {rootNode} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨f, rfl⟩, _⟩
              ext
              · rfl
              · simp only [rootNode_def]
                exact heq_of_eq (funext fun r ↦ Fin.elim0 r)
            · rintro rfl
              exact ⟨⟨fun r ↦ Fin.elim0 r, rfl⟩, Finset.subset_univ _⟩
          dsimp only [greedyStep]
          rw [hUi]
          ext <;> simp [nodeLeafSet_rootNode]
        · have hst1 := h1 hipos
          rw [hst1]
          refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
          have hUi :
              ((Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)).filter
                fun u ↦ nodeLeafSet u ⊆ ∅) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and, Finset.subset_empty]
            intro _ hemp
            exact (nodeLeafSet_nonempty hn u).ne_empty hemp
          dsimp only [greedyStep]
          rw [hUi]
          simp)
    exact congrArg Prod.fst (hinv.2 (Nat.succ_pos h))
  · right
    refine ⟨hLast, ?_⟩
    let τ := lastNonMaxIndex v hLast
    have hτ_lt : (v τ).1 + 1 < n τ := lastNonMaxIndex_lt v hLast
    have hτ_gt : ∀ r : Fin h, τ < r → (v r).1 + 1 = n r :=
      fun r hr ↦ eq_of_gt_lastNonMaxIndex v hLast hr
    let B : ℕ :=
      ((nodeLevelEquiv ⟨τ.1 + 1, Nat.succ_lt_succ τ.2⟩ (leafPrefix v (τ.1 + 1)
        (Nat.succ_le_of_lt τ.2))).1 + 1) * subtreeLeafCount n (τ.1 + 1)
    have hL_succ : (leafEquiv v).1 + 1 = B :=
      leafEquiv_succ_eq_of_suffix_max v (τ.1 + 1) (Nat.succ_le_of_lt τ.2)
        (fun s hs ↦ hτ_gt s (Fin.lt_def.mpr hs))
    have hB_lt_K : B < ∏ s : Fin h, n s := by
      have hK : levelProd n (τ.1 + 1) (Nat.succ_le_of_lt τ.2) * subtreeLeafCount n (τ.1 + 1) =
          ∏ s : Fin h, n s := levelProd_mul_subtreeLeafCount n (τ.1 + 1) _
      have hS_pos : 0 < subtreeLeafCount n (τ.1 + 1) := subtreeLeafCount_pos hn (τ.1 + 1)
      have hp0 := (nodeLevelEquiv ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩
        (leafPrefix v τ.1 (Nat.le_of_lt τ.2))).2
      have hp_lt :
          (nodeLevelEquiv ⟨τ.1 + 1, Nat.succ_lt_succ τ.2⟩
            (leafPrefix v (τ.1 + 1) (Nat.succ_le_of_lt τ.2))).1 + 1 <
              levelProd n (τ.1 + 1) (Nat.succ_le_of_lt τ.2) := by
        have hsucc : levelProd n (τ.1 + 1) (Nat.succ_le_of_lt τ.2) =
            levelProd n τ.1 (Nat.le_of_lt τ.2) * n τ :=
          levelProd_succ n τ.1 (Nat.succ_le_of_lt τ.2)
        have hstep_τ := nodeLevelEquiv_leafPrefix_succ v τ
        have h1 :
            ((nodeLevelEquiv ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩
              (leafPrefix v τ.1 (Nat.le_of_lt τ.2))).1 + 1) * n τ ≤
              levelProd n τ.1 (Nat.le_of_lt τ.2) * n τ :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hp0)
        rw [Nat.succ_mul] at h1
        have hp0' :
            (nodeLevelEquiv ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩
              (leafPrefix v τ.1 (Nat.le_of_lt τ.2))).1 * n τ + n τ ≤
              levelProd n τ.1 (Nat.le_of_lt τ.2) * n τ := h1
        omega
      rw [← hK]
      exact Nat.mul_lt_mul_of_pos_right hp_lt hS_pos
    have hTarget :
        targetLeafSet v = Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ k.1 < B := by
      ext k
      simp only [targetLeafSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    have hB_upper : ∀ (r : Fin h), r ≤ τ →
        B ≤ ((nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩
          (leafPrefix v r.1 (Nat.le_of_lt r.2))).1 + 1) * subtreeLeafCount n r.1 := by
      intro r _
      obtain ⟨rem, _, hrec⟩ := leafEquiv_eq_prefix_mul_add_suffix v r.1 (Nat.le_of_lt r.2)
      have h1 :
          ((nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩
            (leafPrefix v r.1 (Nat.le_of_lt r.2))).1 + 1) * subtreeLeafCount n r.1 =
          (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩
            (leafPrefix v r.1 (Nat.le_of_lt r.2))).1 * subtreeLeafCount n r.1 +
            subtreeLeafCount n r.1 := Nat.succ_mul _ _
      omega
    have hB_strict : ∀ (r : Fin h), r < τ →
        (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
          (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 * subtreeLeafCount n (r.1 + 1) < B ∧
        B < ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
          (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) *
            subtreeLeafCount n (r.1 + 1) := by
      intro r hr
      obtain ⟨rem, _, hrec⟩ :=
        leafEquiv_eq_prefix_mul_add_suffix v (r.1 + 1) (Nat.succ_le_of_lt r.2)
      have hlo :
          (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
            (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 *
              subtreeLeafCount n (r.1 + 1) < B := by
        omega
      have hhi :
          B < ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
            (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) *
              subtreeLeafCount n (r.1 + 1) := by
        rw [← hL_succ]
        exact leafEquiv_succ_lt_of_exists_lt hn v (r.1 + 1) (Nat.succ_le_of_lt r.2)
          ⟨τ, Nat.succ_le_of_lt hr, hτ_lt⟩
      exact ⟨hlo, hhi⟩
    let partialCov (m : ℕ) : Finset (TreeNode h n) :=
      (Finset.univ.biUnion fun r : Fin h ↦
        if r.1 + 2 ≤ m ∧ r ≤ τ then
          (Finset.univ.filter fun c : Fin (n r) ↦ c.1 < (v r).1).image (extendPrefixNode v r)
        else ∅) ∪ (if τ.1 + 2 ≤ m then {prefixPathNode v τ} else ∅)
    let partialRem (m : ℕ) : Finset (Fin (∏ s : Fin h, n s)) :=
      if hm : m ≤ τ.1 + 1 then
        Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
          (nodeLevelEquiv ⟨m - 1, by omega⟩ (leafPrefix v (m - 1) (by omega))).1 *
            subtreeLeafCount n (m - 1) ≤ k.1 ∧ k.1 < B
      else ∅
    have h0_val :
        (nodeLevelEquiv ⟨0, Nat.zero_lt_succ h⟩ (leafPrefix v 0 (Nat.zero_le h))).1 = 0 := by
      change (mixedRadixEquiv 0 _ _).1 = 0
      exact mixedRadixEquiv_zero_apply _ _
    have hJ0 :
        partialRem 0 = Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ k.1 < B := by
      ext k
      simp only [partialRem, Nat.zero_le, ↓reduceDIte, Nat.zero_sub, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [h0_val]
      omega
    have hJ1 :
        partialRem 1 = Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ k.1 < B := by
      ext k
      have h1_le : 1 ≤ τ.1 + 1 := by omega
      simp only [partialRem, h1_le, ↓reduceDIte, Nat.sub_self, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [h0_val]
      omega
    have hcov0 : partialCov 0 = ∅ := by
      ext u
      simp only [partialCov, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_or, not_exists]
      refine ⟨fun s hmem ↦ ?_, fun hmem ↦ ?_⟩
      · have hnot : ¬ (s.1 + 2 ≤ 0 ∧ s ≤ τ) := fun hc ↦ by omega
        rw [ite_eq_right hnot] at hmem
        exact Finset.notMem_empty _ hmem
      · have hnot : ¬ (τ.1 + 2 ≤ 0) := by omega
        rw [ite_eq_right hnot] at hmem
        exact Finset.notMem_empty _ hmem
    have hcov1 : partialCov 1 = ∅ := by
      ext u
      simp only [partialCov, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_or, not_exists]
      refine ⟨fun s hmem ↦ ?_, fun hmem ↦ ?_⟩
      · have hnot : ¬ (s.1 + 2 ≤ 1 ∧ s ≤ τ) := fun hc ↦ by omega
        rw [ite_eq_right hnot] at hmem
        exact Finset.notMem_empty _ hmem
      · have hnot : ¬ (τ.1 + 2 ≤ 1) := by omega
        rw [ite_eq_right hnot] at hmem
        exact Finset.notMem_empty _ hmem
    have hinv := foldl_step_invariant
      (fun (m : ℕ) (st : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s))) ↦
        st = (partialCov m, partialRem m))
      (∅, targetLeafSet v)
      (Prod.ext hcov0.symm (hTarget.trans hJ0.symm))
      (fun i st hst ↦ by
        rw [hst]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hi0
          subst hi_eq
          have hUi :
              ((Finset.univ.image fun f ↦ (⟨⟨0, Nat.zero_lt_succ h⟩, f⟩ : TreeNode h n)).filter
                fun u ↦ nodeLeafSet u ⊆ partialRem 0) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f, rfl⟩ hsub
            have hroot : (⟨⟨0, Nat.zero_lt_succ h⟩, f⟩ : TreeNode h n) = rootNode := by
              ext
              · rfl
              · simp only [rootNode_def]
                exact heq_of_eq (funext fun r ↦ Fin.elim0 r)
            rw [hroot, nodeLeafSet_rootNode, hJ0] at hsub
            have hlt := (Finset.mem_filter.mp (hsub (Finset.mem_univ ⟨B, hB_lt_K⟩))).2
            exact lt_irrefl B hlt
          dsimp only [greedyStep]
          rw [hUi]
          refine Prod.ext ?_ ?_
          · rw [Finset.union_empty, hcov0, hcov1]
          · simp only [Finset.biUnion_empty, Finset.sdiff_empty]
            rw [hJ0, hJ1]
        · let r : Fin h := ⟨i.1 - 1, by have := i.2; omega⟩
          have hi_eq : i = ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := Fin.ext (by dsimp [r]; omega)
          rw [hi_eq]
          by_cases hr_le : r ≤ τ
          · have hm_le : r.1 + 1 ≤ τ.1 + 1 := Nat.succ_le_succ (Fin.le_def.mp hr_le)
            let pr := (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩
              (leafPrefix v r.1 (Nat.le_of_lt r.2))).1
            let Sr := subtreeLeafCount n r.1
            let Sr1 := subtreeLeafCount n (r.1 + 1)
            have hSr1_pos : 0 < Sr1 := subtreeLeafCount_pos hn (r.1 + 1)
            have hSr_step : Sr = n r * Sr1 := subtreeLeafCount_step n r.1 r.2
            have hstep :
                (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                  (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 =
                  pr * n r + (v r).1 :=
              nodeLevelEquiv_leafPrefix_succ v r
            have hB_if_eq : r = τ → B = (pr * n r + (v r).1 + 1) * Sr1 := by
              intro hrt
              have hgen : ∀ τ' : Fin h, r = τ' →
                  ((nodeLevelEquiv ⟨τ'.1 + 1, Nat.succ_lt_succ τ'.2⟩
                    (leafPrefix v (τ'.1 + 1) (Nat.succ_le_of_lt τ'.2))).1 + 1) *
                    subtreeLeafCount n (τ'.1 + 1) =
                  ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                    (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) * Sr1 := by
                rintro _ rfl; rfl
              calc
                B = ((nodeLevelEquiv ⟨τ.1 + 1, Nat.succ_lt_succ τ.2⟩
                      (leafPrefix v (τ.1 + 1) (Nat.succ_le_of_lt τ.2))).1 + 1) *
                      subtreeLeafCount n (τ.1 + 1) := rfl
                _ = ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                      (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) * Sr1 :=
                      hgen τ hrt
                _ = (pr * n r + (v r).1 + 1) * Sr1 := by rw [hstep]
            have hJ_cur :
                partialRem (r.1 + 1) =
                  Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ pr * Sr ≤ k.1 ∧ k.1 < B := by
              ext k
              simp only [partialRem, hm_le, ↓reduceDIte, Nat.add_sub_cancel, Finset.mem_filter,
                Finset.mem_univ, true_and]
              rfl
            have hB_hi : B ≤ (pr + 1) * Sr := hB_upper r hr_le
            let Ui_exp : Finset (TreeNode h n) :=
              (Finset.univ.filter fun c : Fin (n r) ↦ c.1 < (v r).1).image (extendPrefixNode v r) ∪
                (if r = τ then {prefixPathNode v τ} else ∅)
            have hidx_ext : ∀ c : Fin (n r),
                (nodeLevelEquiv (extendPrefixNode v r c).1 (extendPrefixNode v r c).2).1 =
                  pr * n r + c.1 :=
              fun c ↦ nodeLevelEquiv_childNode_val
                ⟨⟨r.1, Nat.lt_succ_of_lt r.2⟩, leafPrefix v r.1 (Nat.le_of_lt r.2)⟩ r.2 c
            have hUi_eq :
                ((Finset.univ.image fun f ↦
                    (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, f⟩ : TreeNode h n)).filter
                  fun u ↦ nodeLeafSet u ⊆ partialRem (r.1 + 1)) = Ui_exp := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_union, Ui_exp]
              constructor
              · rintro ⟨⟨f, rfl⟩, hsub⟩
                let uNode : TreeNode h n := ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, f⟩
                let q : ℕ :=
                  (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (fun s : Fin r.1 ↦ f s.castSucc)).1
                let c : Fin (n r) := f (Fin.last r.1)
                have hidx_u : (nodeLevelEquiv uNode.1 uNode.2).1 = q * n r + c.1 := by
                  change (mixedRadixEquiv (r.1 + 1) _ f).1 = q * n r + c.1
                  rw [mixedRadixEquiv_succ_val]
                  rfl
                have hK : levelProd n (r.1 + 1) (Nat.succ_le_of_lt r.2) * Sr1 =
                    ∏ s : Fin h, n s := levelProd_mul_subtreeLeafCount n (r.1 + 1) _
                have hidx_lt : q * n r + c.1 < levelProd n (r.1 + 1) (Nat.succ_le_of_lt r.2) :=
                  hidx_u ▸ (nodeLevelEquiv uNode.1 uNode.2).2
                have h1 : ((q * n r + c.1) + 1) * Sr1 ≤
                    levelProd n (r.1 + 1) (Nat.succ_le_of_lt r.2) * Sr1 :=
                  Nat.mul_le_mul_right Sr1 (Nat.succ_le_of_lt hidx_lt)
                have h2 : q * Sr + c.1 * Sr1 = (q * n r + c.1) * Sr1 := by
                  rw [hSr_step]; ring
                have h3 : q * Sr + (c.1 + 1) * Sr1 = (q * n r + c.1) * Sr1 + Sr1 := by
                  rw [hSr_step]; ring
                have h1' : (q * n r + c.1) * Sr1 + Sr1 ≤ ∏ s : Fin h, n s := by
                  rw [← hK, ← Nat.succ_mul]; exact h1
                have hpos_c1 : 1 ≤ (c.1 + 1) * Sr1 := Nat.mul_pos (Nat.succ_pos _) hSr1_pos
                have hge1 : 1 ≤ q * Sr + (c.1 + 1) * Sr1 :=
                  le_trans hpos_c1 (Nat.le_add_left _ _)
                have hleaf_first : q * Sr + c.1 * Sr1 < ∏ s : Fin h, n s := by omega
                have hleaf_last : q * Sr + (c.1 + 1) * Sr1 - 1 < ∏ s : Fin h, n s := by omega
                have hmem_first :
                    (⟨q * Sr + c.1 * Sr1, hleaf_first⟩ : Fin (∏ s : Fin h, n s)) ∈
                      nodeLeafSet uNode := by
                  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and, hidx_u]
                  change (q * n r + c.1) * Sr1 ≤ q * Sr + c.1 * Sr1 ∧
                    q * Sr + c.1 * Sr1 < (q * n r + c.1 + 1) * Sr1
                  rw [Nat.succ_mul]
                  omega
                have hmem_last :
                    (⟨q * Sr + (c.1 + 1) * Sr1 - 1, hleaf_last⟩ : Fin (∏ s : Fin h, n s)) ∈
                      nodeLeafSet uNode := by
                  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and, hidx_u]
                  change (q * n r + c.1) * Sr1 ≤ q * Sr + (c.1 + 1) * Sr1 - 1 ∧
                    q * Sr + (c.1 + 1) * Sr1 - 1 < (q * n r + c.1 + 1) * Sr1
                  have hbound_hi : (q * n r + c.1 + 1) * Sr1 = (q * n r + c.1) * Sr1 + Sr1 :=
                    Nat.succ_mul (q * n r + c.1) Sr1
                  omega
                have hfirst_in :
                    pr * Sr ≤ q * Sr + c.1 * Sr1 ∧ q * Sr + c.1 * Sr1 < B := by
                  have hmem1 := hsub hmem_first
                  rw [hJ_cur, Finset.mem_filter] at hmem1
                  exact hmem1.2
                have hlast_in :
                    pr * Sr ≤ q * Sr + (c.1 + 1) * Sr1 - 1 ∧
                      q * Sr + (c.1 + 1) * Sr1 - 1 < B := by
                  have hmem2 := hsub hmem_last
                  rw [hJ_cur, Finset.mem_filter] at hmem2
                  exact hmem2.2
                have hq_eq : q = pr := by
                  by_contra hq_ne
                  rcases lt_or_gt_of_ne hq_ne with hq_lt | hq_gt
                  · have hle : (q + 1) * Sr ≤ pr * Sr :=
                      Nat.mul_le_mul_right Sr (Nat.succ_le_of_lt hq_lt)
                    have hle2 : q * Sr + (c.1 + 1) * Sr1 ≤ (q + 1) * Sr := by
                      have hc_sr1 : (c.1 + 1) * Sr1 ≤ n r * Sr1 :=
                        Nat.mul_le_mul_right Sr1 (Nat.succ_le_of_lt c.2)
                      calc
                        q * Sr + (c.1 + 1) * Sr1 ≤ q * Sr + n r * Sr1 :=
                          Nat.add_le_add_left hc_sr1 (q * Sr)
                        _ = q * Sr + Sr := by rw [← hSr_step]
                        _ = (q + 1) * Sr := (Nat.succ_mul q Sr).symm
                    omega
                  · have hge : (pr + 1) * Sr ≤ q * Sr :=
                      Nat.mul_le_mul_right Sr (Nat.succ_le_of_lt hq_gt)
                    have hpr_add : (pr + 1) * Sr = pr * Sr + Sr := Nat.succ_mul _ _
                    omega
                have hf_eq : uNode = extendPrefixNode v r c := by
                  have hinit :
                      (fun s : Fin r.1 ↦ f s.castSucc) = leafPrefix v r.1 (Nat.le_of_lt r.2) :=
                    (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩).injective (Fin.ext hq_eq)
                  ext
                  · rfl
                  · simp only [extendPrefixNode, childNode_def, heq_eq_eq]
                    funext s
                    refine Fin.lastCases ?_ ?_ s
                    · simp [uNode, c]
                    · intro j
                      simpa [uNode] using (congr_fun hinit j)
                by_cases hrt : r = τ
                · have hB_eq : B = pr * Sr + ((v r).1 + 1) * Sr1 := by
                    rw [hB_if_eq hrt, hSr_step]; ring
                  have hc_le : c.1 ≤ (v r).1 := by
                    by_contra hc_gt
                    have hmul : ((v r).1 + 1) * Sr1 ≤ c.1 * Sr1 :=
                      Nat.mul_le_mul_right Sr1 (Nat.lt_of_not_ge hc_gt)
                    have hfirst_hi : pr * Sr + c.1 * Sr1 < B := hq_eq ▸ hfirst_in.2
                    omega
                  rcases lt_or_eq_of_le hc_le with hc_lt | hc_eq
                  · exact Or.inl ⟨c, hc_lt, hf_eq.symm⟩
                  · right
                    simp only [hrt, ↓reduceIte, Finset.mem_singleton]
                    have hpref_eq : extendPrefixNode v r c = prefixPathNode v τ := by
                      rw [Fin.ext hc_eq, hrt]; rfl
                    exact hf_eq.trans hpref_eq
                · left
                  obtain ⟨_, hlt_B⟩ := hB_strict r (lt_of_le_of_ne hr_le hrt)
                  rw [hstep] at hlt_B
                  have hlt_B' : B < (pr * n r + (v r).1 + 1) * Sr1 := hlt_B
                  have hc_lt : c.1 < (v r).1 := by
                    by_contra hc_ge
                    have hmul : ((v r).1 + 1) * Sr1 ≤ (c.1 + 1) * Sr1 :=
                      Nat.mul_le_mul_right Sr1 (Nat.succ_le_succ (Nat.not_lt.mp hc_ge))
                    have hexp : (pr * n r + (v r).1 + 1) * Sr1 =
                        pr * Sr + ((v r).1 + 1) * Sr1 := by
                      rw [hSr_step]; ring
                    have hlast_hi : pr * Sr + (c.1 + 1) * Sr1 - 1 < B := hq_eq ▸ hlast_in.2
                    omega
                  exact ⟨c, hc_lt, hf_eq.symm⟩
              · intro hu
                have hex : ∃ c : Fin (n r), u = extendPrefixNode v r c ∧
                    ((r = τ ∧ c.1 ≤ (v r).1) ∨ (r ≠ τ ∧ c.1 < (v r).1)) := by
                  rcases hu with hu1 | hu2
                  · rcases hu1 with ⟨c, hc_lt, hEq_u⟩
                    by_cases hrt : r = τ
                    · exact ⟨c, hEq_u.symm, Or.inl ⟨hrt, Nat.le_of_lt hc_lt⟩⟩
                    · exact ⟨c, hEq_u.symm, Or.inr ⟨hrt, hc_lt⟩⟩
                  · by_cases hrt : r = τ
                    · rw [ite_eq_left hrt, Finset.mem_singleton] at hu2
                      have hgen_path : ∀ τ' : Fin h, r = τ' →
                          ∃ c : Fin (n r), prefixPathNode v τ' = extendPrefixNode v r c ∧
                            c.1 ≤ (v r).1 := by
                        rintro _ rfl
                        exact ⟨v r, rfl, le_rfl⟩
                      obtain ⟨c, hc_eq, hc_le⟩ := hgen_path τ hrt
                      exact ⟨c, hu2.trans hc_eq, Or.inl ⟨hrt, hc_le⟩⟩
                    · rw [ite_eq_right hrt] at hu2
                      exact absurd hu2 (Finset.notMem_empty _)
                rcases hex with ⟨c, rfl, hcond⟩
                refine ⟨⟨(extendPrefixNode v r c).2, rfl⟩, ?_⟩
                rw [hJ_cur]
                intro k hk
                simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                rw [hidx_ext c] at hk
                change (pr * n r + c.1) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + c.1 + 1) * Sr1 at hk
                have hk_lo : pr * Sr ≤ k.1 := by
                  have : pr * Sr + c.1 * Sr1 = (pr * n r + c.1) * Sr1 := by
                    rw [hSr_step]; ring
                  omega
                have hk_hi : k.1 < B := by
                  rcases hcond with ⟨hrt, hc_le⟩ | ⟨hrt, hc_lt⟩
                  · rw [hB_if_eq hrt]
                    exact lt_of_lt_of_le hk.2 (Nat.mul_le_mul_right Sr1 (by omega))
                  · obtain ⟨hgt, _⟩ := hB_strict r (lt_of_le_of_ne hr_le hrt)
                    rw [hstep] at hgt
                    exact lt_trans (lt_of_lt_of_le hk.2 (Nat.mul_le_mul_right Sr1 (by omega))) hgt
                exact ⟨hk_lo, hk_hi⟩
            dsimp only [greedyStep]
            rw [hUi_eq]
            refine Prod.ext ?_ ?_
            · ext u
              simp only [Finset.mem_union, partialCov, Finset.mem_biUnion, Finset.mem_univ,
                true_and, Ui_exp]
              constructor
              · rintro ((⟨s, hs⟩ | hτ_old) | (hc | hτ_new))
                · left; refine ⟨s, ?_⟩
                  by_cases hs_cond : s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ
                  · have hs_new : s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ := ⟨by omega, hs_cond.2⟩
                    rw [ite_eq_left hs_cond] at hs
                    rw [ite_eq_left hs_new]
                    exact hs
                  · rw [ite_eq_right hs_cond] at hs
                    exact absurd hs (Finset.notMem_empty _)
                · right
                  by_cases hτ_cond : τ.1 + 2 ≤ r.1 + 1
                  · have hτ_new : τ.1 + 2 ≤ r.1 + 1 + 1 := by omega
                    rw [ite_eq_left hτ_cond] at hτ_old
                    rw [ite_eq_left hτ_new]
                    exact hτ_old
                  · rw [ite_eq_right hτ_cond] at hτ_old
                    exact absurd hτ_old (Finset.notMem_empty _)
                · left; refine ⟨r, ?_⟩
                  have hr_new : r.1 + 2 ≤ r.1 + 1 + 1 ∧ r ≤ τ := ⟨by omega, hr_le⟩
                  rw [ite_eq_left hr_new]
                  exact hc
                · right
                  by_cases hrt : r = τ
                  · have hval : r.1 = τ.1 := congrArg Fin.val hrt
                    have hτ_le_next : τ.1 + 2 ≤ r.1 + 1 + 1 := by omega
                    rw [ite_eq_left hrt] at hτ_new
                    rw [ite_eq_left hτ_le_next]
                    exact hτ_new
                  · rw [ite_eq_right hrt] at hτ_new
                    exact absurd hτ_new (Finset.notMem_empty _)
              · rintro (⟨s, hs⟩ | hτ_all)
                · by_cases hs_cond : s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ
                  · rw [ite_eq_left hs_cond] at hs
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs_cond.1) with hs_lt | hs_eq
                    · left; left; refine ⟨s, ?_⟩
                      have hs_old : s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ := ⟨by omega, hs_cond.2⟩
                      rw [ite_eq_left hs_old]
                      exact hs
                    · have hsr : s = r := Fin.ext (by omega)
                      subst hsr; exact Or.inr (Or.inl hs)
                  · rw [ite_eq_right hs_cond] at hs
                    exact absurd hs (Finset.notMem_empty _)
                · by_cases hτ_cond : τ.1 + 2 ≤ r.1 + 1 + 1
                  · rw [ite_eq_left hτ_cond] at hτ_all
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hτ_cond) with hτ_lt' | hτ_eq
                    · left; right
                      have hτ_old : τ.1 + 2 ≤ r.1 + 1 := by omega
                      rw [ite_eq_left hτ_old]
                      exact hτ_all
                    · have hrτ : r = τ := Fin.ext (by
                        have : τ.1 = r.1 := by omega
                        exact this.symm)
                      right; right
                      rw [ite_eq_left hrτ]
                      exact hτ_all
                  · rw [ite_eq_right hτ_cond] at hτ_all
                    exact absurd hτ_all (Finset.notMem_empty _)
            · have hunion_eq :
                  Ui_exp.biUnion nodeLeafSet =
                    Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
                      pr * Sr ≤ k.1 ∧
                        k.1 < (pr * n r + (v r).1 + (if r = τ then 1 else 0)) * Sr1 := by
                ext k
                simp only [Finset.mem_biUnion, Ui_exp, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter, Finset.mem_univ, true_and, nodeLeafSet_def]
                constructor
                · rintro ⟨u, (⟨c, hc, rfl⟩ | hu2), hk⟩
                  · rw [hidx_ext c] at hk
                    change (pr * n r + c.1) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + c.1 + 1) * Sr1 at hk
                    refine ⟨?_, ?_⟩
                    · have : pr * Sr + c.1 * Sr1 = (pr * n r + c.1) * Sr1 := by
                        rw [hSr_step]; ring
                      omega
                    · have hle : pr * n r + c.1 + 1 ≤
                          pr * n r + (v r).1 + (if r = τ then 1 else 0) := by
                        split_ifs <;> omega
                      exact lt_of_lt_of_le hk.2 (Nat.mul_le_mul_right Sr1 hle)
                  · by_cases hrt : r = τ
                    · rw [ite_eq_left hrt, Finset.mem_singleton] at hu2
                      have hu_eq : u = prefixPathNode v r := by
                        rw [hu2, hrt]
                      rw [hu_eq, prefixPathNode, hidx_ext (v r)] at hk
                      change (pr * n r + (v r).1) * Sr1 ≤ k.1 ∧
                        k.1 < (pr * n r + (v r).1 + 1) * Sr1 at hk
                      refine ⟨?_, ?_⟩
                      · have : pr * Sr + (v r).1 * Sr1 = (pr * n r + (v r).1) * Sr1 := by
                          rw [hSr_step]; ring
                        omega
                      · rw [ite_eq_left hrt]
                        exact hk.2
                    · rw [ite_eq_right hrt] at hu2
                      exact absurd hu2 (Finset.notMem_empty _)
                · rintro ⟨hk_lo, hk_hi⟩
                  have hsub_lt : k.1 - pr * Sr < Sr1 * ((v r).1 + (if r = τ then 1 else 0)) := by
                    have h1 : (pr * n r + (v r).1 + (if r = τ then 1 else 0)) * Sr1 =
                        pr * Sr + Sr1 * ((v r).1 + (if r = τ then 1 else 0)) := by
                      rw [hSr_step]; ring
                    omega
                  let q0 := (k.1 - pr * Sr) / Sr1
                  have hq0_lt : q0 < (v r).1 + (if r = τ then 1 else 0) :=
                    Nat.div_lt_of_lt_mul hsub_lt
                  have hq0_lt_nr : q0 < n r := by
                    by_cases hrt : r = τ
                    · rw [ite_eq_left hrt] at hq0_lt
                      have hvτ : (v r).1 + 1 < n r := by rw [hrt]; exact hτ_lt
                      omega
                    · rw [ite_eq_right hrt, add_zero] at hq0_lt
                      exact lt_trans hq0_lt (v r).2
                  let c0 : Fin (n r) := ⟨q0, hq0_lt_nr⟩
                  have hk_in :
                      (pr * n r + q0) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + q0 + 1) * Sr1 := by
                    have hdivmod : Sr1 * q0 + (k.1 - pr * Sr) % Sr1 = k.1 - pr * Sr :=
                      Nat.div_add_mod (k.1 - pr * Sr) Sr1
                    have hmod : (k.1 - pr * Sr) % Sr1 < Sr1 := Nat.mod_lt (k.1 - pr * Sr) hSr1_pos
                    have h1 : (pr * n r + q0) * Sr1 = pr * Sr + Sr1 * q0 := by
                      rw [hSr_step]; ring
                    have h2 : (pr * n r + q0 + 1) * Sr1 = pr * Sr + Sr1 * q0 + Sr1 := by
                      rw [hSr_step]; ring
                    omega
                  by_cases hq0_v : q0 < (v r).1
                  · refine ⟨extendPrefixNode v r c0, Or.inl ⟨c0, hq0_v, rfl⟩, ?_⟩
                    rw [hidx_ext c0]; exact hk_in
                  · have hrt : r = τ := by
                      by_contra hrt; rw [ite_eq_right hrt, add_zero] at hq0_lt; omega
                    rw [ite_eq_left hrt] at hq0_lt
                    refine ⟨prefixPathNode v τ,
                      Or.inr (by rw [ite_eq_left hrt]; exact Finset.mem_singleton_self _), ?_⟩
                    have hq0_eq : q0 = (v r).1 := by omega
                    have hc0_eq : c0 = v r := Fin.ext hq0_eq
                    have hpref_eq : prefixPathNode v τ = extendPrefixNode v r c0 := by
                      rw [hc0_eq, hrt]; rfl
                    rw [hpref_eq, hidx_ext c0]; exact hk_in
              dsimp only
              rw [hJ_cur, hunion_eq]
              by_cases hrt : r = τ
              · have hB_eq := hB_if_eq hrt
                have hval : r.1 = τ.1 := congrArg Fin.val hrt
                have hm_not : ¬ (r.1 + 1 + 1 ≤ τ.1 + 1) := by omega
                have hrem_next : partialRem (r.1 + 1 + 1) = ∅ := dite_eq_right hm_not
                rw [hrem_next]
                ext k
                rw [ite_eq_left hrt, ← hB_eq]
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                rintro ⟨hk, hnot⟩
                exact hnot hk
              · have hm_next : r.1 + 1 + 1 ≤ τ.1 + 1 := by
                  have hlt := Fin.lt_def.mp (lt_of_le_of_ne hr_le hrt)
                  omega
                have hrem_next :
                    partialRem (r.1 + 1 + 1) =
                      Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
                        (pr * n r + (v r).1) * Sr1 ≤ k.1 ∧ k.1 < B := by
                  ext k
                  dsimp only [partialRem]
                  rw [dite_eq_left hm_next]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  change (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                    (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 * Sr1 ≤ k.1 ∧ k.1 < B ↔
                    (pr * n r + (v r).1) * Sr1 ≤ k.1 ∧ k.1 < B
                  rw [hstep]
                rw [hrem_next]
                ext k
                rw [ite_eq_right hrt, add_zero]
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨hk1, hk2⟩, hnot⟩
                  exact ⟨Nat.not_lt.mp fun hlt ↦ hnot ⟨hk1, hlt⟩, hk2⟩
                · rintro ⟨hk1, hk2⟩
                  refine ⟨⟨?_, hk2⟩, fun h ↦ Nat.not_lt.mpr hk1 h.2⟩
                  have hle : pr * Sr ≤ (pr * n r + (v r).1) * Sr1 := by
                    have : (pr * n r + (v r).1) * Sr1 = pr * Sr + (v r).1 * Sr1 := by
                      rw [hSr_step]; ring
                    omega
                  exact le_trans hle hk1
          · have hm_gt : ¬ (r.1 + 1 ≤ τ.1 + 1) := by
              have hgt := Fin.lt_def.mp (lt_of_not_ge hr_le)
              omega
            have hm_gt' : ¬ (r.1 + 1 + 1 ≤ τ.1 + 1) := by omega
            have hJ_emp : partialRem (r.1 + 1) = ∅ := dite_eq_right hm_gt
            have hJ_emp' : partialRem (r.1 + 1 + 1) = ∅ := dite_eq_right hm_gt'
            have hUi_emp :
                ((Finset.univ.image fun f ↦
                    (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, f⟩ : TreeNode h n)).filter
                  fun u ↦ nodeLeafSet u ⊆ partialRem (r.1 + 1)) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and, hJ_emp, Finset.subset_empty]
              intro _ hemp
              exact (nodeLeafSet_nonempty hn u).ne_empty hemp
            dsimp only [greedyStep]
            rw [hUi_emp]
            refine Prod.ext ?_ ?_
            · simp only [Finset.union_empty, partialCov]
              congr 1
              · refine Finset.biUnion_congr rfl fun s _ ↦ ?_
                have hiff :
                    (s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ) ↔ (s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ) := by
                  constructor
                  · rintro ⟨hs1, hsτ⟩
                    exact ⟨by omega, hsτ⟩
                  · rintro ⟨_, hsτ⟩
                    have hlt := Fin.lt_def.mp (lt_of_le_of_lt hsτ (lt_of_not_ge hr_le))
                    exact ⟨by omega, hsτ⟩
                by_cases hc1 : s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ
                · have hc2 : s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ := hiff.mp hc1
                  rw [ite_eq_left hc1, ite_eq_left hc2]
                · have hc2 : ¬ (s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ) := fun h ↦ hc1 (hiff.mpr h)
                  rw [ite_eq_right hc1, ite_eq_right hc2]
              · have hlt := Fin.lt_def.mp (lt_of_not_ge hr_le)
                have hc1 : τ.1 + 2 ≤ r.1 + 1 := by omega
                have hc2 : τ.1 + 2 ≤ r.1 + 1 + 1 := by omega
                rw [ite_eq_left hc1, ite_eq_left hc2]
            · dsimp only
              rw [hJ_emp, hJ_emp', Finset.biUnion_empty, Finset.sdiff_empty])
    have hcov_end : partialCov (h + 1) =
        (Finset.univ.biUnion fun r : Fin h ↦
          if r ≤ τ then
            (Finset.univ.filter fun c : Fin (n r) ↦ c.1 < (v r).1).image (extendPrefixNode v r)
          else ∅) ∪ {prefixPathNode v τ} := by
      dsimp only [partialCov]
      congr 1
      · refine Finset.biUnion_congr rfl fun r _ ↦ ?_
        have hr_le_h : r.1 + 2 ≤ h + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt r.2)
        by_cases hrτ : r ≤ τ
        · rw [ite_eq_left ⟨hr_le_h, hrτ⟩, ite_eq_left hrτ]
        · rw [ite_eq_right (fun hc ↦ hrτ hc.2), ite_eq_right hrτ]
      · have hτ_le_h : τ.1 + 2 ≤ h + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt τ.2)
        rw [ite_eq_left hτ_le_h]
    rw [greedyCovering_def, congrArg Prod.fst hinv, hcov_end]

/-- The leaf sets `nodeLeafSet u` for `u ∈ greedyCovering v` are pairwise disjoint and their
union equals `targetLeafSet v`. -/
lemma greedyCovering_disjoint_and_biUnion {h : ℕ} {n : Fin h → ℕ}
    (v : TreeLeaf h n) :
    (∀ u₁ ∈ greedyCovering v, ∀ u₂ ∈ greedyCovering v, u₁ ≠ u₂ →
      Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)) ∧
    (greedyCovering v).biUnion nodeLeafSet = targetLeafSet v := by
  classical
  have hinv := foldl_step_invariant
    (fun (_ : ℕ) (st : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s))) ↦
      (∀ u₁ ∈ st.1, ∀ u₂ ∈ st.1, u₁ ≠ u₂ → Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)) ∧
      st.1.biUnion nodeLeafSet ∪ st.2 = targetLeafSet v ∧
      Disjoint (st.1.biUnion nodeLeafSet) st.2)
    (∅, targetLeafSet v)
    ⟨fun _ h ↦ by simp at h, by simp, by simp⟩
    (fun i st ⟨hdisj, hunion, hdisj_rem⟩ ↦ by
      dsimp only [greedyStep]
      set levelNodes : Finset (TreeNode h n) :=
        Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)
      set Ui := levelNodes.filter fun u ↦ nodeLeafSet u ⊆ st.2
      have hUi_disj : ∀ u₁ ∈ Ui, ∀ u₂ ∈ Ui, u₁ ≠ u₂ →
          Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂) := by
        intro u₁ hu₁ u₂ hu₂ hne
        obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu₁).1
        obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu₂).1
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hf_ne : f₁ ≠ f₂ := fun hEq ↦ hne (congrArg (Sigma.mk i) hEq)
        have hidx_ne : (nodeLevelEquiv i f₁).1 ≠ (nodeLevelEquiv i f₂).1 :=
          Fin.val_ne_of_ne ((nodeLevelEquiv i).injective.ne hf_ne)
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have h1 : ((nodeLevelEquiv i f₁).1 + 1) * subtreeLeafCount n i.1 ≤
              (nodeLevelEquiv i f₂).1 * subtreeLeafCount n i.1 :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
          omega
        · have h1 : ((nodeLevelEquiv i f₂).1 + 1) * subtreeLeafCount n i.1 ≤
              (nodeLevelEquiv i f₁).1 * subtreeLeafCount n i.1 :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
          omega
      have hUi_sub : Ui.biUnion nodeLeafSet ⊆ st.2 := by
        intro k hk
        obtain ⟨u, hu, hk_mem⟩ := Finset.mem_biUnion.mp hk
        exact (Finset.mem_filter.mp hu).2 hk_mem
      refine ⟨?_, ?_, ?_⟩
      · intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_union.mp hu₁ with hu₁ | hu₁ <;>
        rcases Finset.mem_union.mp hu₂ with hu₂ | hu₂
        · exact hdisj u₁ hu₁ u₂ hu₂ hne
        · exact Disjoint.mono_left (Finset.subset_biUnion_of_mem nodeLeafSet hu₁)
            (Disjoint.mono_right (Finset.subset_biUnion_of_mem nodeLeafSet hu₂ |>.trans hUi_sub)
              hdisj_rem)
        · exact (Disjoint.mono_left (Finset.subset_biUnion_of_mem nodeLeafSet hu₂)
            (Disjoint.mono_right (Finset.subset_biUnion_of_mem nodeLeafSet hu₁ |>.trans hUi_sub)
              hdisj_rem)).symm
        · exact hUi_disj u₁ hu₁ u₂ hu₂ hne
      · rw [Finset.union_biUnion, Finset.union_assoc, Finset.union_sdiff_of_subset hUi_sub,
          hunion]
      · rw [Finset.union_biUnion]
        refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_sdiff⟩
        exact Disjoint.mono_right Finset.sdiff_subset hdisj_rem)
  have hrem_emp : (Fin.foldl (h + 1) greedyStep (∅, targetLeafSet v)).2 = ∅ := by
    have hfull := foldl_step_invariant
      (fun (m : ℕ) (st : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s))) ↦
        m = h + 1 → st.2 = ∅)
      (∅, targetLeafSet v)
      (fun hm ↦ by omega)
      (fun i st _ hm ↦ by
        have hi_eq : i = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (Nat.succ.inj hm)
        subst hi_eq
        dsimp only [greedyStep]
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hk hnot
        apply hnot ⟨leafToNode (leafEquiv.symm k), ?_, ?_⟩
        · refine ⟨⟨(leafToNode (leafEquiv.symm k)).2, rfl⟩, ?_⟩
          rw [nodeLeafSet_leafToNode, Equiv.apply_symm_apply]
          exact Finset.singleton_subset_iff.mpr hk
        · rw [nodeLeafSet_leafToNode, Equiv.apply_symm_apply]
          exact Finset.mem_singleton_self k)
    exact hfull rfl
  refine ⟨hinv.1, ?_⟩
  rw [← hinv.2.1, greedyCovering_def, hrem_emp, Finset.union_empty]

/-- Exact covering sum identity: for every leaf $v$, the sum of node counts over the greedy
covering $\mathcal{C}(v)$ equals the cumulative count $\overline{c}_{\mathrm{leafEquiv}(v)}$. -/
theorem sum_greedyCovering_nodeCount {N h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) (x : Fin N → ℝ) :
    ∑ u ∈ greedyCovering v, nodeCount a b u x =
      cumCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
  classical
  obtain ⟨hdisj_leaf, hunion_leaf⟩ := greedyCovering_disjoint_and_biUnion v
  have hnode : ∀ u ∈ greedyCovering v,
      nodeCount a b u x = ∑ k ∈ nodeLeafSet u, binCount a b (∏ r : Fin h, n r) x k := by
    intro u _
    simp only [nodeCount_def, binCount_def, ← Nat.cast_sum]
    congr 1
    have hfilt :
        (Finset.univ.filter fun i : Fin N ↦ x i ∈ nodeInterval a b u) =
          (nodeLeafSet u).biUnion fun k ↦
            Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b (∏ r : Fin h, n r) k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        nodeInterval_eq_biUnion_nodeLeafSet hn hab u, Set.mem_iUnion, exists_prop]
    rw [hfilt, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ hi₁ hi₂
    exact Set.disjoint_left.mp (pairwise_disjoint_binInterval hab _ hne) hi₁ hi₂
  calc
    ∑ u ∈ greedyCovering v, nodeCount a b u x
        = ∑ u ∈ greedyCovering v, ∑ k ∈ nodeLeafSet u, binCount a b (∏ r : Fin h, n r) x k :=
      Finset.sum_congr rfl hnode
    _ = ∑ k ∈ (greedyCovering v).biUnion nodeLeafSet, binCount a b (∏ r : Fin h, n r) x k := by
      symm
      exact Finset.sum_biUnion hdisj_leaf
    _ = ∑ k ∈ targetLeafSet v, binCount a b (∏ r : Fin h, n r) x k := by
      rw [hunion_leaf]
    _ = cumCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
      rw [cumCount_def, targetLeafSet]

end GreedyCovering

end Papers.arxiv_2409_18573
