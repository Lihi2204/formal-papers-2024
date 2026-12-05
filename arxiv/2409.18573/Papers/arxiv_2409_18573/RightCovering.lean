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

public import Papers.arxiv_2409_18573.TreeCovering

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right Cumulative Intervals, Breadth-First Right Coverings, and Subtree Disjointness

This module formalizes the right cumulative interval $\overleftarrow{\mathcal{I}}(v)$, the
breadth-first right greedy covering $\overline{\mathcal{C}}(v)$, the explicit right-covering
characterization, disjointness from the left greedy covering $\mathcal{C}(v)$, the right
cumulative count identity, the right-covering leaf multiplicity formula, and subtree disjointness
from Appendix B (`honaker.tex`, lines 35–48) of Rameshwar, Tandon,
and Sharma (`arXiv:2409.18573`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_18573.rightCumInterval`, `Papers.arxiv_2409_18573.rightTargetLeafSet`,
  `Papers.arxiv_2409_18573.rightCumInterval_eq_biUnion`,
  `Papers.arxiv_2409_18573.rightCumInterval_eq_Ico`,
  `Papers.arxiv_2409_18573.rightCumInterval_last_eq_empty`:
  right cumulative interval $\overleftarrow{\mathcal{I}}(v)$ and its bin-union, half-open
  interval, and last-leaf characterizations.
- `Papers.arxiv_2409_18573.rightGreedyCovering`,
  `Papers.arxiv_2409_18573.rightGreedyCovering_eq_explicit`:
  breadth-first right greedy covering $\overline{\mathcal{C}}(v)$ and its explicit right-sibling
  characterization (`honaker.tex:36-42`).
- `Papers.arxiv_2409_18573.rootNode_notMem_rightGreedyCovering`,
  `Papers.arxiv_2409_18573.rightGreedyCovering_disjoint_and_biUnion`,
  `Papers.arxiv_2409_18573.iUnion_rightGreedyCovering_nodeInterval`,
  `Papers.arxiv_2409_18573.disjoint_greedyCovering_rightGreedyCovering`,
  `Papers.arxiv_2409_18573.sum_rightGreedyCovering_nodeCount`,
  `Papers.arxiv_2409_18573.card_leaf_mem_rightGreedyCovering`:
  partition, root-exclusion, disjointness, count, and multiplicity properties of
  $\overline{\mathcal{C}}(v)$.
- `Papers.arxiv_2409_18573.isAncestorOrEq`,
  `Papers.arxiv_2409_18573.nodeLeafSet_subset_of_isAncestorOrEq`,
  `Papers.arxiv_2409_18573.disjoint_subtree_of_disjoint_nodeLeafSet`:
  subtree relation and disjointness of subtrees with disjoint leaf sets.

## Source correspondence

- `honaker.tex:35-48` (`arXiv:2409.18573`): `rightCumInterval`, `rightGreedyCovering`,
  `rightGreedyCovering_eq_explicit`, `sum_rightGreedyCovering_nodeCount`.

## Formalization Notes

- In `honaker.tex:37` (`arXiv:2409.18573`), the unnumbered characterization writes "If
  $\overleftarrow{\mathcal{I}} = [a, b)$, then
  $\overline{\mathcal{C}}(\overleftarrow{\mathcal{I}}) = \emptyset$." Since
  $\overleftarrow{\mathcal{I}}(v) = [a, b) \setminus \overrightarrow{\mathcal{I}}(v)$, at the last
  leaf $v = (n_0 - 1, \dots, n_{h-1} - 1)$ one has $\overrightarrow{\mathcal{I}}(v) = [a, b)$ and
  $\overleftarrow{\mathcal{I}}(v) = \emptyset$, yielding $\overline{\mathcal{C}}(v) = \emptyset$
  (`rightCumInterval_last_eq_empty`, `rightGreedyCovering_eq_explicit`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2409_18573

/-! ### Right Cumulative Interval and Right Target Leaf Set -/

section RightCumulativeInterval

/-- Right cumulative interval $\overleftarrow{\mathcal{I}}(v) = [a, b) \setminus
\overrightarrow{\mathcal{I}}(v)$ associated with leaf $v$ (`honaker.tex:35`). -/
noncomputable def rightCumInterval {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n) :
    Set ℝ :=
  Set.Ico a b \ cumInterval a b v

/-- Unfolding formula for `rightCumInterval`. -/
lemma rightCumInterval_def {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n) :
    rightCumInterval a b v = Set.Ico a b \ cumInterval a b v := rfl

/-- Target right leaf set $\{r \in \mathrm{Fin}\,K \mid \mathrm{leafEquiv}(v) < r\}$
corresponding to $\overleftarrow{\mathcal{I}}(v)$. -/
def rightTargetLeafSet {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    Finset (Fin (∏ s : Fin h, n s)) :=
  Finset.univ.filter fun r : Fin (∏ s : Fin h, n s) ↦ leafEquiv v < r

/-- Unfolding formula for `rightTargetLeafSet`. -/
lemma rightTargetLeafSet_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    rightTargetLeafSet v =
      Finset.univ.filter fun r : Fin (∏ s : Fin h, n s) ↦ leafEquiv v < r := rfl

/-- Membership characterization for `rightTargetLeafSet`. -/
@[simp] lemma mem_rightTargetLeafSet_iff {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (r : Fin (∏ s : Fin h, n s)) :
    r ∈ rightTargetLeafSet v ↔ leafEquiv v < r := by
  simp only [rightTargetLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At the last leaf $(n_0 - 1, \dots, n_{h-1} - 1)$, `rightTargetLeafSet v` is empty. -/
lemma rightTargetLeafSet_last_eq_empty {h : ℕ} {n : Fin h → ℕ} {v : TreeLeaf h n}
    (hv : ∀ r : Fin h, (v r).1 + 1 = n r) :
    rightTargetLeafSet v = ∅ := by
  ext r
  simp only [mem_rightTargetLeafSet_iff, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
  have hmax := leafEquiv_max_val hv
  have hr := r.2
  omega

/-- The right cumulative interval $\overleftarrow{\mathcal{I}}(v)$ equals the union of leaf bins
indexed by `rightTargetLeafSet v` whenever $a < b$ and all branching factors are positive. -/
lemma rightCumInterval_eq_biUnion {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) :
    rightCumInterval a b v =
      ⋃ r ∈ rightTargetLeafSet v, binInterval a b (∏ s : Fin h, n s) r := by
  have hK_pos : 0 < ∏ s : Fin h, n s := Finset.prod_pos fun s _ ↦ hn s
  ext y
  simp only [rightCumInterval_def, cumInterval_def, Set.mem_sdiff, Set.mem_iUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_rightTargetLeafSet_iff]
  constructor
  · rintro ⟨hy, hnot⟩
    obtain ⟨r, hr, _⟩ := existsUnique_binInterval_mem hab hK_pos hy
    exact ⟨r, by_contra fun hle ↦ hnot ⟨r, not_lt.mp hle, hr⟩, hr⟩
  · rintro ⟨r, hgt, hr⟩
    refine ⟨binInterval_subset_Ico hab.le _ r hr, fun ⟨r', hle, hr'⟩ ↦ ?_⟩
    exact Set.disjoint_left.mp
      (pairwise_disjoint_binInterval hab _ (ne_of_gt (lt_of_le_of_lt hle hgt))) hr hr'

/-- Explicit half-open interval characterization of `rightCumInterval`:
$\overleftarrow{\mathcal{I}}(v) =
\bigl[a + \frac{(\mathrm{leafEquiv}(v) + 1)(b - a)}{K}, b\bigr)$
when $a < b$ and all branching factors are positive. -/
lemma rightCumInterval_eq_Ico {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) :
    rightCumInterval a b v =
      Set.Ico (a + (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) /
        ((∏ s : Fin h, n s : ℕ) : ℝ)) b := by
  have hKr : (0 : ℝ) < ((∏ s : Fin h, n s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun s _ ↦ hn s)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnonneg :
      0 ≤ (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) / ((∏ s : Fin h, n s : ℕ) : ℝ) := by
    positivity
  rw [rightCumInterval_def, cumInterval_eq_Ico hn hab v]
  ext y
  simp only [Set.mem_sdiff, Set.mem_Ico]
  exact ⟨fun ⟨⟨hya, hyb⟩, hnot⟩ ↦ ⟨not_lt.mp fun hlt ↦ hnot ⟨hya, hlt⟩, hyb⟩,
    fun ⟨hylo, hyb⟩ ↦ ⟨⟨by linarith, hyb⟩, fun h ↦ not_lt_of_ge hylo h.2⟩⟩

/-- At the last leaf $v = (n_0 - 1, \dots, n_{h-1} - 1)$, one has
$\overrightarrow{\mathcal{I}}(v) = [a, b)$ (`cumInterval_last_eq_Ico`) and hence
$\overleftarrow{\mathcal{I}}(v) = \emptyset$.

Note: `honaker.tex:37` (`arXiv:2409.18573`) contains a directional-arrow typo writing
"If $\overleftarrow{\mathcal{I}} = [a, b)$" instead of
"If $\overrightarrow{\mathcal{I}} = [a, b)$" (i.e., $\overleftarrow{\mathcal{I}} = \emptyset$). -/
lemma rightCumInterval_last_eq_empty {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) {v : TreeLeaf h n}
    (hv : ∀ r : Fin h, (v r).1 + 1 = n r) :
    rightCumInterval a b v = ∅ := by
  rw [rightCumInterval_def, cumInterval_last_eq_Ico hn hab hv, Set.sdiff_self]

end RightCumulativeInterval

/-! ### Breadth-First Right Greedy Covering and Explicit Right-Sibling Characterization -/

section RightGreedyCovering

/-- Breadth-first right greedy covering $\overline{\mathcal{C}}(v)$ of
$\overleftarrow{\mathcal{I}}(v)$, executing the level-by-level `greedyStep` procedure from level
$0$ down to level $h$ starting from `(∅, rightTargetLeafSet v)` (`honaker.tex:35`). -/
def rightGreedyCovering {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) : Finset (TreeNode h n) :=
  (Fin.foldl (h + 1) greedyStep (∅, rightTargetLeafSet v)).1

/-- Unfolding formula for `rightGreedyCovering`. -/
lemma rightGreedyCovering_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    rightGreedyCovering v = (Fin.foldl (h + 1) greedyStep (∅, rightTargetLeafSet v)).1 := rfl

private lemma greedyStep_eq {h : ℕ} {n : Fin h → ℕ}
    (state : Finset (TreeNode h n) × Finset (Fin (∏ s : Fin h, n s)))
    (i : Fin (h + 1)) :
    greedyStep state i =
      by
        classical
        let levelNodes : Finset (TreeNode h n) :=
          Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)
        let Ui := levelNodes.filter fun u ↦ nodeLeafSet u ⊆ state.2
        exact (state.1 ∪ Ui, state.2 \ Ui.biUnion nodeLeafSet) := rfl

private lemma mem_targetLeafSet_iff {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (k : Fin (∏ s : Fin h, n s)) :
    k ∈ targetLeafSet v ↔ k ≤ leafEquiv v := by
  change k ∈ Finset.univ.filter (fun r : Fin (∏ s : Fin h, n s) ↦ r ≤ leafEquiv v) ↔
    k ≤ leafEquiv v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Explicit characterization of the breadth-first right greedy covering $\overline{\mathcal{C}}(v)$
of $\overleftarrow{\mathcal{I}}(v)$ (`honaker.tex:36-42`):
- If $v = (n_0 - 1, \dots, n_{h-1} - 1)$ (so $\overrightarrow{\mathcal{I}}(v) = [a, b)$ and
  $\overleftarrow{\mathcal{I}}(v) = \emptyset$), then $\overline{\mathcal{C}}(v) = \emptyset$.
- Otherwise, letting $\tau = \tau(v)$ (`lastNonMaxIndex`) be the largest index with
  $v_\tau < n_\tau - 1$, $\overline{\mathcal{C}}(v)$ consists of all right-sibling nodes
  $v_{1, j_1, \dots, j_{r-1}, c}$ ($v_r < c$) across levels $r \le \tau$. -/
theorem rightGreedyCovering_eq_explicit {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (v : TreeLeaf h n) :
    (∀ r : Fin h, (v r).1 + 1 = n r) ∧ rightGreedyCovering v = ∅ ∨
      ∃ (hNotLast : ¬ ∀ r : Fin h, (v r).1 + 1 = n r),
        let τ := lastNonMaxIndex v hNotLast
        rightGreedyCovering v =
          Finset.univ.biUnion fun r : Fin h ↦
            if r ≤ τ then
              (Finset.univ.filter fun c : Fin (n r) ↦ (v r).1 < c.1).image (extendPrefixNode v r)
            else ∅ := by
  classical
  by_cases hLast : ∀ r : Fin h, (v r).1 + 1 = n r
  · refine Or.inl ⟨hLast, congrArg Prod.fst <| foldl_step_invariant
      (fun _ st ↦ st = (∅, ∅)) (∅, rightTargetLeafSet v)
      (by rw [rightTargetLeafSet_last_eq_empty hLast]) (fun i st hst ↦ ?_)⟩
    rw [hst, greedyStep_eq]
    have hUi : ((Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)).filter
        fun u ↦ nodeLeafSet u ⊆ ∅) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and, Finset.subset_empty]
      exact fun _ hemp ↦ (nodeLeafSet_nonempty hn u).ne_empty hemp
    dsimp only; rw [hUi]; simp
  · right
    refine ⟨hLast, ?_⟩
    let τ := lastNonMaxIndex v hLast
    let B : ℕ :=
      ((nodeLevelEquiv ⟨τ.1 + 1, Nat.succ_lt_succ τ.2⟩ (leafPrefix v (τ.1 + 1)
        (Nat.succ_le_of_lt τ.2))).1 + 1) * subtreeLeafCount n (τ.1 + 1)
    have hL_succ : (leafEquiv v).1 + 1 = B :=
      leafEquiv_succ_eq_of_suffix_max v (τ.1 + 1) (Nat.succ_le_of_lt τ.2)
        (fun s hs ↦ eq_of_gt_lastNonMaxIndex v hLast (Fin.lt_def.mpr hs))
    have hK_pos : 0 < ∏ s : Fin h, n s := Finset.prod_pos fun s _ ↦ hn s
    have hTarget :
        rightTargetLeafSet v = Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ B ≤ k.1 := by
      ext k; simp only [rightTargetLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def]; omega
    have hB_bounds : ∀ r : Fin h,
        (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
          (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 * subtreeLeafCount n (r.1 + 1) < B ∧
        B ≤ ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
          (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) *
            subtreeLeafCount n (r.1 + 1) := by
      intro r
      obtain ⟨rem, hrem_lt, hrec⟩ :=
        leafEquiv_eq_prefix_mul_add_suffix v (r.1 + 1) (Nat.succ_le_of_lt r.2)
      rw [Nat.succ_mul]; omega
    let partialCov (m : ℕ) : Finset (TreeNode h n) :=
      Finset.univ.biUnion fun r : Fin h ↦
        if r.1 + 2 ≤ m ∧ r ≤ τ then
          (Finset.univ.filter fun c : Fin (n r) ↦ (v r).1 < c.1).image (extendPrefixNode v r)
        else ∅
    let partialRem (m : ℕ) : Finset (Fin (∏ s : Fin h, n s)) :=
      if hm : m ≤ τ.1 + 1 then
        Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
          B ≤ k.1 ∧
            k.1 < ((nodeLevelEquiv ⟨m - 1, by omega⟩ (leafPrefix v (m - 1) (by omega))).1 + 1) *
              subtreeLeafCount n (m - 1)
      else ∅
    have h0_val :
        (nodeLevelEquiv ⟨0, Nat.zero_lt_succ h⟩ (leafPrefix v 0 (Nat.zero_le h))).1 = 0 :=
      mixedRadixEquiv_zero_apply _ _
    have hJ01 : ∀ m, m ≤ 1 →
        partialRem m = Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ B ≤ k.1 := by
      rintro (_ | _ | m) hm
      · ext k; simp only [partialRem, Nat.zero_le, ↓reduceDIte, Nat.zero_sub, Finset.mem_filter,
          Finset.mem_univ, true_and, h0_val, subtreeLeafCount_zero, zero_add, one_mul]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, k.2⟩⟩
      · have h1 : 1 ≤ τ.1 + 1 := by omega
        ext k; simp only [partialRem, h1, ↓reduceDIte, Nat.sub_self, Finset.mem_filter,
          Finset.mem_univ, true_and, h0_val, subtreeLeafCount_zero, zero_add, one_mul]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, k.2⟩⟩
      · omega
    have hcov01 : ∀ m, m ≤ 1 → partialCov m = ∅ := by
      intro m hm; ext u
      simp only [partialCov, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro s hs; rw [ite_eq_right (fun hc ↦ by omega)] at hs; exact Finset.notMem_empty _ hs
    have hinv := foldl_step_invariant
      (fun m st ↦ st = (partialCov m, partialRem m))
      (∅, rightTargetLeafSet v)
      (Prod.ext (hcov01 0 (Nat.zero_le 1)).symm (hTarget.trans (hJ01 0 (Nat.zero_le 1)).symm))
      (fun i st hst ↦ by
        rw [hst, greedyStep_eq]
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hi0
          subst hi_eq
          have hUi :
              ((Finset.univ.image fun f ↦
                  (⟨⟨0, Nat.zero_lt_succ h⟩, f⟩ : TreeNode h n)).filter
                fun u ↦ nodeLeafSet u ⊆ partialRem 0) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f, rfl⟩ hsub
            have hroot : (⟨⟨0, Nat.zero_lt_succ h⟩, f⟩ : TreeNode h n) = rootNode := by
              ext; · rfl
              · simp only [rootNode_def]; exact heq_of_eq (funext fun r ↦ Fin.elim0 r)
            rw [hroot, nodeLeafSet_rootNode, hJ01 0 (Nat.zero_le 1)] at hsub
            have hge := (Finset.mem_filter.mp (hsub (Finset.mem_univ ⟨0, hK_pos⟩))).2
            omega
          dsimp only; rw [hUi]
          exact Prod.ext
            (by rw [Finset.union_empty, hcov01 0 (Nat.zero_le 1), hcov01 1 le_rfl])
            (by
              simp only [Finset.biUnion_empty, Finset.sdiff_empty,
                hJ01 0 (Nat.zero_le 1), hJ01 1 le_rfl])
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
            have hstep : (nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 = pr * n r + (v r).1 :=
              nodeLevelEquiv_leafPrefix_succ v r
            obtain ⟨hB_lo, hB_hi⟩ := hB_bounds r
            rw [hstep] at hB_lo hB_hi
            have hB_lo' : (pr * n r + (v r).1) * Sr1 < B := hB_lo
            have hB_hi' : B ≤ (pr * n r + (v r).1 + 1) * Sr1 := hB_hi
            have hB_if_eq : r = τ → B = (pr * n r + (v r).1 + 1) * Sr1 := by
              have hgen : ∀ t : Fin h, r = t →
                  ((nodeLevelEquiv ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
                    (leafPrefix v (t.1 + 1) (Nat.succ_le_of_lt t.2))).1 + 1) *
                    subtreeLeafCount n (t.1 + 1) = (pr * n r + (v r).1 + 1) * Sr1 := by
                rintro _ rfl; rw [hstep]
              exact hgen τ
            have hJ_cur : partialRem (r.1 + 1) =
                Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
                  B ≤ k.1 ∧ k.1 < (pr + 1) * Sr := by
              ext k; simp only [partialRem, hm_le, ↓reduceDIte, Nat.add_sub_cancel]; rfl
            let Ui_exp : Finset (TreeNode h n) :=
              (Finset.univ.filter fun c : Fin (n r) ↦ (v r).1 < c.1).image (extendPrefixNode v r)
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
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Ui_exp]
              constructor
              · rintro ⟨⟨f, rfl⟩, hsub⟩
                let uNode : TreeNode h n := ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, f⟩
                let q : ℕ :=
                  (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (fun s : Fin r.1 ↦ f s.castSucc)).1
                let c : Fin (n r) := f (Fin.last r.1)
                have hidx_u : (nodeLevelEquiv uNode.1 uNode.2).1 = q * n r + c.1 := by
                  change (mixedRadixEquiv (r.1 + 1) _ f).1 = q * n r + c.1
                  rw [mixedRadixEquiv_succ_val]; rfl
                have h2 : q * Sr + c.1 * Sr1 = (q * n r + c.1) * Sr1 := by rw [hSr_step]; ring
                have hleaf_first : q * Sr + c.1 * Sr1 < ∏ s : Fin h, n s := by
                  rw [h2, ← levelProd_mul_subtreeLeafCount n (r.1 + 1) (Nat.succ_le_of_lt r.2)]
                  exact Nat.mul_lt_mul_of_pos_right (hidx_u ▸ (nodeLevelEquiv uNode.1 uNode.2).2)
                    hSr1_pos
                have hmem_first :
                    (⟨q * Sr + c.1 * Sr1, hleaf_first⟩ : Fin (∏ s : Fin h, n s)) ∈
                      nodeLeafSet uNode := by
                  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
                    hidx_u]
                  change (q * n r + c.1) * Sr1 ≤ q * Sr + c.1 * Sr1 ∧
                    q * Sr + c.1 * Sr1 < (q * n r + c.1 + 1) * Sr1
                  rw [Nat.succ_mul]
                  omega
                have hfirst_in : B ≤ q * Sr + c.1 * Sr1 ∧ q * Sr + c.1 * Sr1 < (pr + 1) * Sr := by
                  have hmem1 := hsub hmem_first
                  rw [hJ_cur, Finset.mem_filter] at hmem1; exact hmem1.2
                have hq_eq : q = pr := by
                  by_contra hq_ne
                  rcases lt_or_gt_of_ne hq_ne with hq_lt | hq_gt
                  · have hle : (q + 1) * Sr ≤ pr * Sr :=
                      Nat.mul_le_mul_right Sr (Nat.succ_le_of_lt hq_lt)
                    have hc_sr1 : (c.1 + 1) * Sr1 ≤ Sr := by
                      rw [hSr_step]; exact Nat.mul_le_mul_right Sr1 (Nat.succ_le_of_lt c.2)
                    have hpr_le : pr * Sr ≤ (pr * n r + (v r).1) * Sr1 := by
                      have : (pr * n r + (v r).1) * Sr1 = pr * Sr + (v r).1 * Sr1 := by
                        rw [hSr_step]; ring
                      omega
                    rw [Nat.succ_mul] at hle hc_sr1; omega
                  · have hge : (pr + 1) * Sr ≤ q * Sr :=
                      Nat.mul_le_mul_right Sr (Nat.succ_le_of_lt hq_gt)
                    omega
                have hf_eq : uNode = extendPrefixNode v r c := by
                  have hinit :
                      (fun s : Fin r.1 ↦ f s.castSucc) = leafPrefix v r.1 (Nat.le_of_lt r.2) :=
                    (nodeLevelEquiv ⟨r.1, Nat.lt_succ_of_lt r.2⟩).injective (Fin.ext hq_eq)
                  ext; · rfl
                  · simp only [extendPrefixNode_def, childNode_def, heq_eq_eq]
                    funext s; refine Fin.lastCases (by simp [uNode, c]) (fun j ↦ ?_) s
                    simpa [uNode] using congr_fun hinit j
                have hc_gt : (v r).1 < c.1 := by
                  by_contra hc_le
                  have hmul : (pr * n r + c.1) * Sr1 ≤ (pr * n r + (v r).1) * Sr1 :=
                    Nat.mul_le_mul_right Sr1 (by omega)
                  have hge_B : B ≤ (pr * n r + c.1) * Sr1 := by
                    rw [← hq_eq, ← h2]; exact hfirst_in.1
                  omega
                exact ⟨c, hc_gt, hf_eq.symm⟩
              · rintro ⟨c, hc_gt, rfl⟩
                refine ⟨⟨(extendPrefixNode v r c).2, rfl⟩, ?_⟩
                rw [hJ_cur]; intro k hk
                simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                rw [hidx_ext c] at hk
                change (pr * n r + c.1) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + c.1 + 1) * Sr1 at hk
                have hmul1 : (pr * n r + (v r).1 + 1) * Sr1 ≤ (pr * n r + c.1) * Sr1 :=
                  Nat.mul_le_mul_right Sr1 (by omega)
                have hmul2 : (pr * n r + c.1 + 1) * Sr1 ≤ (pr + 1) * Sr := by
                  have : (pr + 1) * Sr = (pr * n r + n r) * Sr1 := by rw [hSr_step]; ring
                  rw [this]; exact Nat.mul_le_mul_right Sr1 (by have := c.2; omega)
                exact ⟨by omega, by omega⟩
            dsimp only; rw [hUi_eq]
            refine Prod.ext ?_ ?_
            · ext u
              simp only [Finset.mem_union, partialCov, Finset.mem_biUnion, Finset.mem_univ,
                true_and, Ui_exp]
              constructor
              · rintro (⟨s, hs⟩ | hc)
                · refine ⟨s, ?_⟩
                  by_cases hs_cond : s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ
                  · rw [ite_eq_left hs_cond] at hs
                    rw [ite_eq_left ⟨by omega, hs_cond.2⟩]
                    exact hs
                  · rw [ite_eq_right hs_cond] at hs
                    exact absurd hs (Finset.notMem_empty _)
                · refine ⟨r, ?_⟩; rw [ite_eq_left ⟨by omega, hr_le⟩]; exact hc
              · rintro ⟨s, hs⟩
                by_cases hs_cond : s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ
                · rw [ite_eq_left hs_cond] at hs
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs_cond.1) with hs_lt | hs_eq
                  · exact Or.inl ⟨s, by rw [ite_eq_left ⟨by omega, hs_cond.2⟩]; exact hs⟩
                  · have hsr : s = r := Fin.ext (by omega)
                    subst hsr; exact Or.inr hs
                · rw [ite_eq_right hs_cond] at hs
                  exact absurd hs (Finset.notMem_empty _)
            · have hunion_eq :
                  Ui_exp.biUnion nodeLeafSet =
                    Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
                      (pr * n r + (v r).1 + 1) * Sr1 ≤ k.1 ∧ k.1 < (pr + 1) * Sr := by
                ext k
                simp only [Finset.mem_biUnion, Ui_exp, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, nodeLeafSet_def]
                constructor
                · rintro ⟨u, ⟨c, hc_gt, rfl⟩, hk⟩
                  rw [hidx_ext c] at hk
                  change (pr * n r + c.1) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + c.1 + 1) * Sr1 at hk
                  have hmul2 : (pr * n r + c.1 + 1) * Sr1 ≤ (pr + 1) * Sr := by
                    have : (pr + 1) * Sr = (pr * n r + n r) * Sr1 := by rw [hSr_step]; ring
                    rw [this]; exact Nat.mul_le_mul_right Sr1 (by have := c.2; omega)
                  exact ⟨le_trans (Nat.mul_le_mul_right Sr1 (by omega)) hk.1, by omega⟩
                · rintro ⟨hk_lo, hk_hi⟩
                  have hpr_le : pr * Sr ≤ k.1 := by
                    have : (pr * n r + (v r).1 + 1) * Sr1 = pr * Sr + ((v r).1 + 1) * Sr1 := by
                      rw [hSr_step]; ring
                    omega
                  have hsub_lt : k.1 - pr * Sr < Sr1 * n r := by
                    have : (pr + 1) * Sr = pr * Sr + Sr1 * n r := by rw [hSr_step]; ring
                    omega
                  let q0 := (k.1 - pr * Sr) / Sr1
                  let c0 : Fin (n r) := ⟨q0, Nat.div_lt_of_lt_mul hsub_lt⟩
                  have hk_in :
                      (pr * n r + q0) * Sr1 ≤ k.1 ∧ k.1 < (pr * n r + q0 + 1) * Sr1 := by
                    have hdivmod : Sr1 * q0 + (k.1 - pr * Sr) % Sr1 = k.1 - pr * Sr :=
                      Nat.div_add_mod (k.1 - pr * Sr) Sr1
                    have hmod : (k.1 - pr * Sr) % Sr1 < Sr1 := Nat.mod_lt _ hSr1_pos
                    have h1 : (pr * n r + q0) * Sr1 = pr * Sr + Sr1 * q0 := by rw [hSr_step]; ring
                    have h2 : (pr * n r + q0 + 1) * Sr1 = pr * Sr + Sr1 * q0 + Sr1 := by
                      rw [hSr_step]; ring
                    omega
                  have hq0_gt : (v r).1 < q0 := by
                    by_contra hle
                    have hmul : (pr * n r + q0 + 1) * Sr1 ≤ (pr * n r + (v r).1 + 1) * Sr1 :=
                      Nat.mul_le_mul_right Sr1 (by omega)
                    omega
                  refine ⟨extendPrefixNode v r c0, ⟨c0, hq0_gt, rfl⟩, ?_⟩
                  rw [hidx_ext c0]; exact hk_in
              rw [hJ_cur, hunion_eq]
              by_cases hrt : r = τ
              · have hm_not : ¬ (r.1 + 1 + 1 ≤ τ.1 + 1) := by
                  have := congrArg Fin.val hrt; omega
                rw [show partialRem (r.1 + 1 + 1) = ∅ from dite_eq_right hm_not, ← hB_if_eq hrt]
                ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                exact fun ⟨hk, hnot⟩ ↦ hnot hk
              · have hm_next : r.1 + 1 + 1 ≤ τ.1 + 1 := by
                  have := Fin.lt_def.mp (lt_of_le_of_ne hr_le hrt); omega
                have hrem_next : partialRem (r.1 + 1 + 1) =
                    Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
                      B ≤ k.1 ∧ k.1 < (pr * n r + (v r).1 + 1) * Sr1 := by
                  ext k; dsimp only [partialRem]; rw [dite_eq_left hm_next]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  change B ≤ k.1 ∧
                    k.1 < ((nodeLevelEquiv ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
                      (leafPrefix v (r.1 + 1) (Nat.succ_le_of_lt r.2))).1 + 1) * Sr1 ↔ _
                  rw [hstep]
                rw [hrem_next]; ext k
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                have hle : (pr * n r + (v r).1 + 1) * Sr1 ≤ (pr + 1) * Sr := by
                  have : (pr + 1) * Sr = (pr * n r + n r) * Sr1 := by rw [hSr_step]; ring
                  rw [this]; exact Nat.mul_le_mul_right Sr1 (by have := (v r).2; omega)
                exact ⟨fun ⟨⟨hk1, hk2⟩, hnot⟩ ↦ ⟨hk1, Nat.not_le.mp fun hge ↦ hnot ⟨hge, hk2⟩⟩,
                  fun ⟨hk1, hk2⟩ ↦ ⟨⟨hk1, lt_of_lt_of_le hk2 hle⟩,
                    fun h ↦ Nat.not_le.mpr hk2 h.1⟩⟩
          · have hm_gt : ¬ (r.1 + 1 ≤ τ.1 + 1) := by
              have := Fin.lt_def.mp (lt_of_not_ge hr_le); omega
            have hJ_emp : partialRem (r.1 + 1) = ∅ := dite_eq_right hm_gt
            have hJ_emp' : partialRem (r.1 + 1 + 1) = ∅ := dite_eq_right (by omega)
            have hUi_emp :
                ((Finset.univ.image fun f ↦
                    (⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, f⟩ : TreeNode h n)).filter
                  fun u ↦ nodeLeafSet u ⊆ partialRem (r.1 + 1)) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and, hJ_emp, Finset.subset_empty]
              exact fun _ hemp ↦ (nodeLeafSet_nonempty hn u).ne_empty hemp
            dsimp only; rw [hUi_emp]
            refine Prod.ext ?_ (by rw [hJ_emp, hJ_emp', Finset.biUnion_empty, Finset.sdiff_empty])
            simp only [Finset.union_empty, partialCov]
            refine Finset.biUnion_congr rfl fun s _ ↦ ?_
            have hiff : (s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ) ↔ (s.1 + 2 ≤ r.1 + 1 + 1 ∧ s ≤ τ) := by
              refine ⟨fun ⟨_, hsτ⟩ ↦ ⟨by omega, hsτ⟩, fun ⟨_, hsτ⟩ ↦ ?_⟩
              have := Fin.lt_def.mp (lt_of_le_of_lt hsτ (lt_of_not_ge hr_le))
              exact ⟨by omega, hsτ⟩
            by_cases hc1 : s.1 + 2 ≤ r.1 + 1 ∧ s ≤ τ
            · rw [ite_eq_left hc1, ite_eq_left (hiff.mp hc1)]
            · rw [ite_eq_right hc1, ite_eq_right (fun h ↦ hc1 (hiff.mpr h))])
    have hcov_end : partialCov (h + 1) =
        Finset.univ.biUnion fun r : Fin h ↦
          if r ≤ τ then
            (Finset.univ.filter fun c : Fin (n r) ↦ (v r).1 < c.1).image (extendPrefixNode v r)
          else ∅ := by
      dsimp only [partialCov]
      refine Finset.biUnion_congr rfl fun r _ ↦ ?_
      have hr_le_h : r.1 + 2 ≤ h + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt r.2)
      by_cases hrτ : r ≤ τ
      · rw [ite_eq_left ⟨hr_le_h, hrτ⟩, ite_eq_left hrτ]
      · rw [ite_eq_right (fun hc ↦ hrτ hc.2), ite_eq_right hrτ]
    rw [rightGreedyCovering_def, congrArg Prod.fst hinv, hcov_end]

/-! ### Partition, Disjointness, Root Exclusion, Count Identity, and Multiplicity -/

/-- The leaf sets `nodeLeafSet u` for `u ∈ rightGreedyCovering v` are pairwise disjoint and their
union equals `rightTargetLeafSet v`. -/
lemma rightGreedyCovering_disjoint_and_biUnion {h : ℕ} {n : Fin h → ℕ}
    (v : TreeLeaf h n) :
    (∀ u₁ ∈ rightGreedyCovering v, ∀ u₂ ∈ rightGreedyCovering v, u₁ ≠ u₂ →
      Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)) ∧
    (rightGreedyCovering v).biUnion nodeLeafSet = rightTargetLeafSet v := by
  classical
  have hinv := foldl_step_invariant
    (fun _ st ↦
      (∀ u₁ ∈ st.1, ∀ u₂ ∈ st.1, u₁ ≠ u₂ → Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)) ∧
      st.1.biUnion nodeLeafSet ∪ st.2 = rightTargetLeafSet v ∧
      Disjoint (st.1.biUnion nodeLeafSet) st.2)
    (∅, rightTargetLeafSet v)
    ⟨fun _ h ↦ by simp at h, by simp, by simp⟩
    (fun i st ⟨hdisj, hunion, hdisj_rem⟩ ↦ by
      rw [greedyStep_eq]; dsimp only
      set Ui := (Finset.univ.image fun f ↦ (⟨i, f⟩ : TreeNode h n)).filter
        fun u ↦ nodeLeafSet u ⊆ st.2
      have hUi_disj : ∀ u₁ ∈ Ui, ∀ u₂ ∈ Ui, u₁ ≠ u₂ →
          Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂) := by
        intro u₁ hu₁ u₂ hu₂ hne
        obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu₁).1
        obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu₂).1
        rw [Finset.disjoint_left]; intro k hk₁ hk₂
        simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hidx_ne : (nodeLevelEquiv i f₁).1 ≠ (nodeLevelEquiv i f₂).1 :=
          Fin.val_ne_of_ne
            ((nodeLevelEquiv i).injective.ne fun hEq ↦ hne (congrArg (Sigma.mk i) hEq))
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have h1 : ((nodeLevelEquiv i f₁).1 + 1) * subtreeLeafCount n i.1 ≤
              (nodeLevelEquiv i f₂).1 * subtreeLeafCount n i.1 :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · have h1 : ((nodeLevelEquiv i f₂).1 + 1) * subtreeLeafCount n i.1 ≤
              (nodeLevelEquiv i f₁).1 * subtreeLeafCount n i.1 :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      have hUi_sub : Ui.biUnion nodeLeafSet ⊆ st.2 := fun _ hk ↦
        let ⟨_, hu, hk_mem⟩ := Finset.mem_biUnion.mp hk; (Finset.mem_filter.mp hu).2 hk_mem
      refine ⟨?_, ?_, ?_⟩
      · intro u₁ hu₁ u₂ hu₂ hne
        rcases Finset.mem_union.mp hu₁ with hu₁ | hu₁ <;>
        rcases Finset.mem_union.mp hu₂ with hu₂ | hu₂
        · exact hdisj u₁ hu₁ u₂ hu₂ hne
        · exact Disjoint.mono_left (Finset.subset_biUnion_of_mem nodeLeafSet hu₁)
            (Disjoint.mono_right ((Finset.subset_biUnion_of_mem nodeLeafSet hu₂).trans hUi_sub)
              hdisj_rem)
        · exact (Disjoint.mono_left (Finset.subset_biUnion_of_mem nodeLeafSet hu₂)
            (Disjoint.mono_right ((Finset.subset_biUnion_of_mem nodeLeafSet hu₁).trans hUi_sub)
              hdisj_rem)).symm
        · exact hUi_disj u₁ hu₁ u₂ hu₂ hne
      · rw [Finset.union_biUnion, Finset.union_assoc, Finset.union_sdiff_of_subset hUi_sub,
          hunion]
      · rw [Finset.union_biUnion]
        exact Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_right Finset.sdiff_subset hdisj_rem, Finset.disjoint_sdiff⟩)
  have hrem_emp : (Fin.foldl (h + 1) greedyStep (∅, rightTargetLeafSet v)).2 = ∅ := by
    refine foldl_step_invariant (fun m st ↦ m = h + 1 → st.2 = ∅)
      (∅, rightTargetLeafSet v) (fun hm ↦ by omega) (fun i st _ hm ↦ ?_) rfl
    have hi_eq : i = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (Nat.succ.inj hm)
    subst hi_eq; rw [greedyStep_eq]; dsimp only; ext k
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hk hnot
    refine hnot ⟨leafToNode (leafEquiv.symm k), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩ <;>
      rw [nodeLeafSet_leafToNode, Equiv.apply_symm_apply]
    · exact Finset.singleton_subset_iff.mpr hk
    · exact Finset.mem_singleton_self k
  exact ⟨hinv.1, by rw [← hinv.2.1, rightGreedyCovering_def, hrem_emp, Finset.union_empty]⟩

/-- The union of `nodeInterval a b u` across `u ∈ rightGreedyCovering v` equals
`rightCumInterval a b v` whenever $a < b$ and all branching factors are positive. -/
lemma iUnion_rightGreedyCovering_nodeInterval {h : ℕ} {n : Fin h → ℕ}
    (hn : ∀ r : Fin h, 0 < n r) {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) :
    (⋃ u ∈ rightGreedyCovering v, nodeInterval a b u) = rightCumInterval a b v := by
  rw [rightCumInterval_eq_biUnion hn hab v, ← (rightGreedyCovering_disjoint_and_biUnion v).2]
  ext y; simp only [Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hy⟩
    rw [nodeInterval_eq_biUnion_nodeLeafSet hn hab u] at hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨k, hk_mem, hy_bin⟩
    exact ⟨k, ⟨u, hu, hk_mem⟩, hy_bin⟩
  · rintro ⟨k, ⟨u, hu, hk_mem⟩, hy_bin⟩
    refine ⟨u, hu, ?_⟩
    rw [nodeInterval_eq_biUnion_nodeLeafSet hn hab u]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨k, hk_mem, hy_bin⟩

/-- The root node $v_1$ never belongs to the right greedy covering $\overline{\mathcal{C}}(v)$. -/
lemma rootNode_notMem_rightGreedyCovering {h : ℕ} {n : Fin h → ℕ}
    (v : TreeLeaf h n) :
    (rootNode : TreeNode h n) ∉ rightGreedyCovering v := by
  intro hmem
  have hsub : nodeLeafSet (rootNode : TreeNode h n) ⊆ rightTargetLeafSet v := by
    rw [← (rightGreedyCovering_disjoint_and_biUnion v).2]
    exact Finset.subset_biUnion_of_mem nodeLeafSet hmem
  rw [nodeLeafSet_rootNode] at hsub
  exact lt_irrefl (leafEquiv v)
    ((mem_rightTargetLeafSet_iff v (leafEquiv v)).mp (hsub (Finset.mem_univ _)))

/-- `targetLeafSet v` and `rightTargetLeafSet v` are disjoint for every leaf $v$. -/
lemma disjoint_targetLeafSet_rightTargetLeafSet {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    Disjoint (targetLeafSet v) (rightTargetLeafSet v) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  exact not_lt_of_ge ((mem_targetLeafSet_iff v k).mp hk₁)
    ((mem_rightTargetLeafSet_iff v k).mp hk₂)

/-- Every node in `greedyCovering v` has a leaf set disjoint from every node in
`rightGreedyCovering v`. -/
lemma disjoint_nodeLeafSet_greedyCovering_rightGreedyCovering {h : ℕ} {n : Fin h → ℕ}
    (v : TreeLeaf h n)
    {u₁ u₂ : TreeNode h n} (hu₁ : u₁ ∈ greedyCovering v) (hu₂ : u₂ ∈ rightGreedyCovering v) :
    Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂) := by
  have hsub₁ : nodeLeafSet u₁ ⊆ targetLeafSet v := by
    rw [← (greedyCovering_disjoint_and_biUnion v).2]
    exact Finset.subset_biUnion_of_mem nodeLeafSet hu₁
  have hsub₂ : nodeLeafSet u₂ ⊆ rightTargetLeafSet v := by
    rw [← (rightGreedyCovering_disjoint_and_biUnion v).2]
    exact Finset.subset_biUnion_of_mem nodeLeafSet hu₂
  exact Disjoint.mono hsub₁ hsub₂ (disjoint_targetLeafSet_rightTargetLeafSet v)

/-- For every leaf $v$, the left greedy covering $\mathcal{C}(v)$ and the right greedy covering
$\overline{\mathcal{C}}(v)$ are disjoint. -/
theorem disjoint_greedyCovering_rightGreedyCovering {h : ℕ} {n : Fin h → ℕ}
    (hn : ∀ r : Fin h, 0 < n r) (v : TreeLeaf h n) :
    Disjoint (greedyCovering v) (rightGreedyCovering v) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨k, hk⟩ := nodeLeafSet_nonempty hn u
  exact Finset.disjoint_left.mp
    (disjoint_nodeLeafSet_greedyCovering_rightGreedyCovering v hu₁ hu₂) hk hk

/-- Right covering sum identity (`honaker.tex:48`): when all branching factors are positive,
$a < b$, and $x \in [a, b)^N$, the sum of node counts over $\overline{\mathcal{C}}(v)$ equals
$N - \overline{c}_{\mathrm{leafEquiv}(v)}$. -/
theorem sum_rightGreedyCovering_nodeCount {N h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) {x : Fin N → ℝ} (hx : InInterval a b x) :
    ∑ u ∈ rightGreedyCovering v, nodeCount a b u x =
      (N : ℝ) - cumCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
  classical
  have hK_pos : 0 < ∏ r : Fin h, n r := Finset.prod_pos fun r _ ↦ hn r
  obtain ⟨hdisj_leaf, hunion_leaf⟩ := rightGreedyCovering_disjoint_and_biUnion v
  have hnode : ∀ u ∈ rightGreedyCovering v,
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
    exact fun _ _ hi₁ hi₂ ↦ Set.disjoint_left.mp (pairwise_disjoint_binInterval hab _ hne) hi₁ hi₂
  have hsum_right :
      ∑ u ∈ rightGreedyCovering v, nodeCount a b u x =
        ∑ k ∈ rightTargetLeafSet v, binCount a b (∏ r : Fin h, n r) x k := by
    rw [Finset.sum_congr rfl hnode, ← Finset.sum_biUnion hdisj_leaf, hunion_leaf]
  have hunion_univ : targetLeafSet v ∪ rightTargetLeafSet v = Finset.univ := by
    ext k; simp only [Finset.mem_union, mem_targetLeafSet_iff, mem_rightTargetLeafSet_iff,
      Finset.mem_univ, iff_true]; exact le_or_gt k (leafEquiv v)
  have hpart_sum :
      ∑ k ∈ targetLeafSet v, binCount a b (∏ r : Fin h, n r) x k +
        ∑ k ∈ rightTargetLeafSet v, binCount a b (∏ r : Fin h, n r) x k = (N : ℝ) := by
    rw [← Finset.sum_union (disjoint_targetLeafSet_rightTargetLeafSet v), hunion_univ]
    exact sum_binCount_eq hab hK_pos hx
  have hleft_eq :
      ∑ k ∈ targetLeafSet v, binCount a b (∏ r : Fin h, n r) x k =
        cumCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
    rw [cumCount_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [mem_targetLeafSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsum_right]; linarith

/-- Exact number of leaves $v$ whose right greedy covering $\overline{\mathcal{C}}(v)$ contains a
given non-root node $u = \langle i + 1, f \rangle$:
`#{v | u ∈ rightGreedyCovering v} = (f (Fin.last i)).1 * subtreeLeafCount n (i + 1)`. -/
lemma card_leaf_mem_rightGreedyCovering {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (i : Fin h)
    (f : ∀ s : Fin (i.1 + 1), Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt i.2)⟩))
    [DecidablePred fun v : TreeLeaf h n ↦
      (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ rightGreedyCovering v] :
    (Finset.univ.filter fun v : TreeLeaf h n ↦
      (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ rightGreedyCovering v).card =
      (f (Fin.last i.1)).1 * subtreeLeafCount n (i.1 + 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  let ji : Fin (n i) := f (Fin.last i.1)
  let preTarget : ∀ s : Fin i.1,
      Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_lt i.2)⟩) := fun s ↦ f s.castSucc
  let p : ℕ := (nodeLevelEquiv ⟨i.1, Nat.lt_succ_of_lt i.2⟩ preTarget).1
  let Si : ℕ := subtreeLeafCount n i.1
  let Si1 : ℕ := subtreeLeafCount n (i.1 + 1)
  have hSi_step : Si = n i * Si1 := subtreeLeafCount_step n i.1 i.2
  have hmem_iff : ∀ v : TreeLeaf h n,
      (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ rightGreedyCovering v ↔
        p * Si ≤ (leafEquiv v).1 ∧ (leafEquiv v).1 < p * Si + ji.1 * Si1 := by
    intro v
    have hcoord :
        (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ rightGreedyCovering v ↔
          leafPrefix v i.1 (Nat.le_of_lt i.2) = preTarget ∧ (v i).1 < ji.1 := by
      rcases rightGreedyCovering_eq_explicit hn v with ⟨hLast, hCov⟩ | ⟨hNotLast, hCov⟩
      · rw [hCov]; simp only [Finset.notMem_empty, false_iff, not_and]
        intro _ hlt; have := hLast i; have := ji.2; omega
      · rw [hCov]; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr⟩
          split_ifs at hr with hrτ
          · rcases Finset.mem_image.mp hr with ⟨c, hc_mem, hEq⟩
            have hc_gt : (v r).1 < c.1 := (Finset.mem_filter.mp hc_mem).2
            have hr_eq : r = i := by
              have := congrArg (fun u : TreeNode h n ↦ u.1.1) hEq
              simp [extendPrefixNode_def] at this; exact Fin.ext (by omega)
            subst hr_eq
            have hf_fun : Fin.snoc
                (α := fun s : Fin (r.1 + 1) ↦
                  Fin (n ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))
                (leafPrefix v r.1 (Nat.le_of_lt r.2)) c = f := by
              rw [extendPrefixNode_def, childNode_def] at hEq
              exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            have hc_ji : c = ji := by
              simpa [ji, Fin.snoc_last] using congr_fun hf_fun (Fin.last r.1)
            refine ⟨funext fun s ↦ ?_, hc_ji ▸ hc_gt⟩
            simpa [preTarget, Fin.snoc_castSucc] using congr_fun hf_fun s.castSucc
          · exact False.elim (Finset.notMem_empty _ hr)
        · rintro ⟨hpre, hlt⟩
          have hi_le_τ : i ≤ lastNonMaxIndex v hNotLast := by
            by_contra hgt
            have := eq_of_gt_lastNonMaxIndex v hNotLast (lt_of_not_ge hgt)
            have := ji.2; omega
          refine ⟨i, ?_⟩
          rw [ite_eq_left hi_le_τ, Finset.mem_image]
          refine ⟨ji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
          ext; · rfl
          · simp only [extendPrefixNode_def, childNode_def, heq_eq_eq]
            funext s; refine Fin.lastCases (by simp [ji]) (fun j ↦ ?_) s
            simpa [preTarget] using congr_fun hpre j
    rw [hcoord]
    let q := (nodeLevelEquiv ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (leafPrefix v i.1 (Nat.le_of_lt i.2))).1
    obtain ⟨rem, hrem_lt, hrec⟩ :=
      leafEquiv_eq_prefix_mul_add_suffix v (i.1 + 1) (Nat.succ_le_of_lt i.2)
    have hval : (leafEquiv v).1 = q * Si + (v i).1 * Si1 + rem := by
      rw [hrec, nodeLevelEquiv_leafPrefix_succ v i]
      change (q * n i + (v i).1) * Si1 + rem = q * Si + (v i).1 * Si1 + rem
      rw [hSi_step]; ring
    have hrem_si : (v i).1 * Si1 + rem < Si := by
      have h1 : ((v i).1 + 1) * Si1 ≤ Si := by
        rw [hSi_step]; exact Nat.mul_le_mul_right Si1 (Nat.succ_le_of_lt (v i).2)
      rw [Nat.succ_mul] at h1; omega
    constructor
    · rintro ⟨hpre, hlt⟩
      have hqp : q = p := congrArg (fun x ↦ (nodeLevelEquiv _ x).1) hpre
      have hmul : ((v i).1 + 1) * Si1 ≤ ji.1 * Si1 := Nat.mul_le_mul_right Si1 hlt
      rw [Nat.succ_mul] at hmul; rw [hval, hqp]; omega
    · rintro ⟨hlo, hhi⟩
      have hji_si : ji.1 * Si1 ≤ Si := by
        rw [hSi_step]; exact Nat.mul_le_mul_right Si1 (le_of_lt ji.2)
      have hqp : q = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_q | hgt_q
        · have hle := Nat.mul_le_mul_right Si (Nat.succ_le_of_lt hlt_q)
          rw [Nat.succ_mul] at hle; omega
        · have hge := Nat.mul_le_mul_right Si (Nat.succ_le_of_lt hgt_q)
          rw [Nat.succ_mul] at hge; omega
      refine ⟨(nodeLevelEquiv ⟨i.1, Nat.lt_succ_of_lt i.2⟩).injective (Fin.ext hqp), ?_⟩
      rw [hqp] at hval
      by_contra hge
      have hmul : ji.1 * Si1 ≤ (v i).1 * Si1 := Nat.mul_le_mul_right Si1 (Nat.not_lt.mp hge)
      omega
  have hp_bound : p * Si + ji.1 * Si1 ≤ ∏ s : Fin h, n s := by
    have hp_lt : p < levelProd n i.1 (Nat.le_of_lt i.2) :=
      (nodeLevelEquiv ⟨i.1, Nat.lt_succ_of_lt i.2⟩ preTarget).2
    have h1 : (p + 1) * Si ≤ ∏ s : Fin h, n s := by
      rw [← levelProd_mul_subtreeLeafCount n i.1 (Nat.le_of_lt i.2)]
      exact Nat.mul_le_mul_right Si (Nat.succ_le_of_lt hp_lt)
    have h2 : ji.1 * Si1 ≤ Si := by
      rw [hSi_step]; exact Nat.mul_le_mul_right Si1 (le_of_lt ji.2)
    rw [Nat.succ_mul] at h1; omega
  have hbij :
      (Finset.univ.filter fun v : TreeLeaf h n ↦
        (⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, f⟩ : TreeNode h n) ∈ rightGreedyCovering v).card =
        (Finset.range (ji.1 * Si1)).card := by
    refine Finset.card_bij
      (fun v _ ↦ (leafEquiv v).1 - p * Si)
      (fun v hv ↦ by
        obtain ⟨hlo, hhi⟩ := (hmem_iff v).mp (Finset.mem_filter.mp hv).2
        rw [Finset.mem_range]; omega)
      (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
        have hlo₁ := ((hmem_iff v₁).mp (Finset.mem_filter.mp hv₁).2).1
        have hlo₂ := ((hmem_iff v₂).mp (Finset.mem_filter.mp hv₂).2).1
        exact leafEquiv.injective (Fin.ext (by omega)))
      (fun m hm ↦ by
        have hm_lt : m < ji.1 * Si1 := Finset.mem_range.mp hm
        let k : Fin (∏ s : Fin h, n s) := ⟨p * Si + m, by omega⟩
        refine ⟨leafEquiv.symm k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff,
            Equiv.apply_symm_apply]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hm_lt _⟩
        · simp only [Equiv.apply_symm_apply]; exact Nat.add_sub_cancel_left (p * Si) m)
  rw [hbij, Finset.card_range]

end RightGreedyCovering

/-! ### Ancestor-Subtree Relation and Subtree Disjointness -/

section SubtreeDisjointness

/-- Subtree relation on `TreeNode h n`: `isAncestorOrEq u w` holds iff `w` lies in the subtree
rooted at `u` (i.e., `u` has level `≤ w` and `w`'s path extends `u`'s path). -/
def isAncestorOrEq {h : ℕ} {n : Fin h → ℕ} (u w : TreeNode h n) : Prop :=
  ∃ hle : u.1.1 ≤ w.1.1, ∀ r : Fin u.1.1, u.2 r = w.2 ⟨r.1, lt_of_lt_of_le r.2 hle⟩

/-- Unfolding formula for `isAncestorOrEq`. -/
lemma isAncestorOrEq_def {h : ℕ} {n : Fin h → ℕ} (u w : TreeNode h n) :
    isAncestorOrEq u w ↔
      ∃ hle : u.1.1 ≤ w.1.1, ∀ r : Fin u.1.1, u.2 r = w.2 ⟨r.1, lt_of_lt_of_le r.2 hle⟩ :=
  Iff.rfl

/-- Reflexivity of `isAncestorOrEq`. -/
@[simp] lemma isAncestorOrEq_refl {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) :
    isAncestorOrEq u u :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- Transitivity of `isAncestorOrEq`. -/
lemma isAncestorOrEq_trans {h : ℕ} {n : Fin h → ℕ} {u v w : TreeNode h n}
    (huv : isAncestorOrEq u v) (hvw : isAncestorOrEq v w) :
    isAncestorOrEq u w := by
  rcases huv with ⟨hle₁, hpath₁⟩
  rcases hvw with ⟨hle₂, hpath₂⟩
  exact ⟨le_trans hle₁ hle₂, fun r ↦ (hpath₁ r).trans (hpath₂ ⟨r.1, lt_of_lt_of_le r.2 hle₁⟩)⟩

/-- Every child node `childNode u hi c` lies in the subtree rooted at `u`. -/
lemma isAncestorOrEq_childNode {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) (hi : u.1.1 < h)
    (c : Fin (n ⟨u.1.1, hi⟩)) :
    isAncestorOrEq u (childNode u hi c) := by
  refine ⟨Nat.le_succ u.1.1, fun r ↦ ?_⟩
  simp only [childNode_def]
  exact (Fin.snoc_castSucc (α := fun s : Fin (u.1.1 + 1) ↦
    Fin (n ⟨s.1, lt_of_lt_of_le s.2 hi⟩)) c u.2 r).symm

private lemma nodeLeafSet_childNode_subset {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n)
    (hi : u.1.1 < h) (c : Fin (n ⟨u.1.1, hi⟩)) :
    nodeLeafSet (childNode u hi c) ⊆ nodeLeafSet u := by
  intro k hk
  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rw [nodeLevelEquiv_childNode_val u hi c] at hk
  set idx := (nodeLevelEquiv u.1 u.2).1
  set S := subtreeLeafCount n u.1.1
  set S1 := subtreeLeafCount n (u.1.1 + 1)
  have hS_step : S = n ⟨u.1.1, hi⟩ * S1 := subtreeLeafCount_step n u.1.1 hi
  change (idx * n ⟨u.1.1, hi⟩ + c.1) * S1 ≤ k.1 ∧
    k.1 < (idx * n ⟨u.1.1, hi⟩ + c.1 + 1) * S1 at hk
  have hlo : idx * S ≤ (idx * n ⟨u.1.1, hi⟩ + c.1) * S1 := by
    have : (idx * n ⟨u.1.1, hi⟩ + c.1) * S1 = idx * S + c.1 * S1 := by rw [hS_step]; ring
    omega
  have hhi : (idx * n ⟨u.1.1, hi⟩ + c.1 + 1) * S1 ≤ (idx + 1) * S := by
    have : (idx + 1) * S = (idx * n ⟨u.1.1, hi⟩ + n ⟨u.1.1, hi⟩) * S1 := by rw [hS_step]; ring
    rw [this]; exact Nat.mul_le_mul_right S1 (by have := c.2; omega)
  exact ⟨le_trans hlo hk.1, lt_of_lt_of_le hk.2 hhi⟩

/-- Monotonicity of `nodeLeafSet` along subtrees: if `w` lies in the subtree rooted at `u`, then
`nodeLeafSet w ⊆ nodeLeafSet u`. -/
lemma nodeLeafSet_subset_of_isAncestorOrEq {h : ℕ} {n : Fin h → ℕ}
    {u w : TreeNode h n} (huw : isAncestorOrEq u w) :
    nodeLeafSet w ⊆ nodeLeafSet u := by
  rcases w with ⟨⟨j, hj⟩, fw⟩
  rcases huw with ⟨hle, hpath⟩
  induction j with
  | zero =>
    have hu0 : u.1.1 = 0 := Nat.eq_zero_of_le_zero hle
    have hu_eq : u = ⟨⟨0, hj⟩, fw⟩ := by
      rcases u with ⟨⟨ui, hui⟩, fu⟩
      dsimp at hu0; subst hu0; ext
      · rfl
      · exact heq_of_eq (funext fun r ↦ Fin.elim0 r)
    rw [hu_eq]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have hu_eq : u = ⟨⟨j + 1, hj⟩, fw⟩ := by
        rcases u with ⟨⟨ui, hui⟩, fu⟩
        dsimp at heq hpath; subst heq; ext
        · rfl
        · exact heq_of_eq (funext fun r ↦ hpath r)
      rw [hu_eq]
    · have hle' : u.1.1 ≤ j := Nat.le_of_lt_succ hlt
      have hj_lt : j < h := Nat.lt_of_succ_lt_succ hj
      let w' : TreeNode h n :=
        ⟨⟨j, Nat.lt_succ_of_lt hj_lt⟩, fun r : Fin j ↦ fw r.castSucc⟩
      let c : Fin (n ⟨j, hj_lt⟩) := fw (Fin.last j)
      have hw_eq : (⟨⟨j + 1, hj⟩, fw⟩ : TreeNode h n) = childNode w' hj_lt c := by
        ext; · rfl
        · simp only [childNode_def, heq_eq_eq]
          funext (s : Fin (j + 1))
          refine Fin.lastCases ?_ ?_ s
          · exact (Fin.snoc_last (α := fun s : Fin (j + 1) ↦
              Fin (n ⟨s.1, lt_of_lt_of_le s.2 hj_lt⟩)) c w'.2).symm
          · intro r
            exact (Fin.snoc_castSucc (α := fun s : Fin (j + 1) ↦
              Fin (n ⟨s.1, lt_of_lt_of_le s.2 hj_lt⟩)) c w'.2 r).symm
      rw [hw_eq]
      exact (nodeLeafSet_childNode_subset w' hj_lt c).trans
        (ih (Nat.lt_succ_of_lt hj_lt) w'.2 hle' fun r ↦ hpath r)

/-- Disjointness of subtrees from disjoint leaf sets: if all branching factors are positive and
`Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)`, then the subtrees rooted at `u₁` and `u₂` are
disjoint. -/
lemma disjoint_subtree_of_disjoint_nodeLeafSet {h : ℕ} {n : Fin h → ℕ}
    (hn : ∀ r : Fin h, 0 < n r) {u₁ u₂ : TreeNode h n}
    (hdisj : Disjoint (nodeLeafSet u₁) (nodeLeafSet u₂)) :
    Disjoint {w : TreeNode h n | isAncestorOrEq u₁ w}
      {w : TreeNode h n | isAncestorOrEq u₂ w} := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨k, hk⟩ := nodeLeafSet_nonempty hn w
  exact Finset.disjoint_left.mp hdisj
    (nodeLeafSet_subset_of_isAncestorOrEq hw₁ hk)
    (nodeLeafSet_subset_of_isAncestorOrEq hw₂ hk)

end SubtreeDisjointness

end Papers.arxiv_2409_18573
