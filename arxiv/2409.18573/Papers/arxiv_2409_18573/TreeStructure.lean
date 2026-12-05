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

public import Papers.arxiv_2409_18573.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Uniform Tree Structure, Mixed-Radix Indexing, and Node Intervals

This module formalizes the combinatorial and interval-partition structure of the level-uniform
rooted tree $\mathcal{T}_m$ of height $h = m - 1$ from Section IV.1
(`l2-opt.tex`) of Rameshwar, Tandon, and Sharma
(`arXiv:2409.18573`) under standard Lean axioms:

1. **Level-uniform trees and mixed-radix bijections**: rooted tree $\mathcal{T}_m$ of height
   $h = m - 1$ with level branching factors $n : \mathrm{Fin}\,h \to \mathbb{N}$, canonical
   big-endian mixed-radix bijections `mixedRadixEquiv`, `nodeLevelEquiv`, and `leafEquiv`, and
   child-extension map `childNode`.
2. **Node intervals, node counts, and cumulative intervals**: multi-ary interval partitions
   `nodeInterval`, node sample counts `nodeCount`, cumulative leaf intervals `cumInterval`,
   subtree leaf counts `subtreeLeafCount`, and the decomposition of `nodeInterval` into leaf bins
   indexed by `nodeLeafSet`.

## Main declarations

- `Papers.arxiv_2409_18573.TreeNode`, `Papers.arxiv_2409_18573.TreeLeaf`,
  `Papers.arxiv_2409_18573.rootNode`, `Papers.arxiv_2409_18573.leafToNode`,
  `Papers.arxiv_2409_18573.levelProd`, `Papers.arxiv_2409_18573.childNode`:
  nodes, leaves, level sizes, and child constructors of $\mathcal{T}_m$.
- `Papers.arxiv_2409_18573.mixedRadixEquiv`, `Papers.arxiv_2409_18573.nodeLevelEquiv`,
  `Papers.arxiv_2409_18573.leafEquiv`:
  order-preserving mixed-radix bijections for level nodes and leaves.
- `Papers.arxiv_2409_18573.nodeInterval`, `Papers.arxiv_2409_18573.nodeCount`,
  `Papers.arxiv_2409_18573.cumInterval`:
  node subintervals $\mathcal{I}(u) \subseteq [a, b)$, node counts $\chi(u)$, and cumulative leaf
  intervals $\overrightarrow{\mathcal{I}}(v)$.
- `Papers.arxiv_2409_18573.subtreeLeafCount`, `Papers.arxiv_2409_18573.nodeLeafSet`,
  `Papers.arxiv_2409_18573.nodeInterval_eq_biUnion_nodeLeafSet`:
  subtree leaf counts $\eta(u)$ and contiguous leaf-bin sets covered by node $u$.

## Source correspondence

From `l2-opt.tex` (Section IV.1):

- Level-uniform tree $\mathcal{T}_m$, intervals $\mathcal{I}(u)$, counts $\chi(u)$, and
  cumulative intervals $\overrightarrow{\mathcal{I}}(v)$ (`l2-opt.tex:4-8`):
  `TreeNode`, `TreeLeaf`, `rootNode`, `leafToNode`, `levelProd`, `nodeLevelEquiv`, `leafEquiv`,
  `childNode`, `nodeInterval`, `nodeInterval_childNode`, `nodeCount`, `cumInterval`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_18573

/-! ### Level-Uniform Tree Structure and Mixed-Radix Equivalences -/

section TreeStructure

/-- A node in the level-uniform rooted tree $\mathcal{T}_m$ of height $h = m - 1$ with branching
factors $n : \mathrm{Fin}\,h \to \mathbb{N}$, represented as a pair consisting of a level
$i \in \{0, \dots, h\}$ and a path $(j_0, \dots, j_{i-1})$ with $j_r \in \mathrm{Fin}(n_r)$. -/
abbrev TreeNode (h : ℕ) (n : Fin h → ℕ) :=
  (i : Fin (h + 1)) ×
    (∀ r : Fin i.1, Fin (n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩))

/-- A leaf node at level $h$ in the level-uniform tree $\mathcal{T}_m$ with branching factors
$n : \mathrm{Fin}\,h \to \mathbb{N}$. -/
abbrev TreeLeaf (h : ℕ) (n : Fin h → ℕ) :=
  ∀ r : Fin h, Fin (n r)

/-- The root node $v_1$ at level $0$ of $\mathcal{T}_m$. -/
def rootNode {h : ℕ} {n : Fin h → ℕ} : TreeNode h n :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, fun r ↦ Fin.elim0 r⟩

/-- Unfolding formula for `rootNode`. -/
lemma rootNode_def {h : ℕ} {n : Fin h → ℕ} :
    (rootNode : TreeNode h n) = ⟨⟨0, Nat.zero_lt_succ h⟩, fun r ↦ Fin.elim0 r⟩ := rfl

/-- Embed a leaf $v \in \mathrm{TreeLeaf}\,h\,n$ as a node at level $h$ of $\mathcal{T}_m$. -/
def leafToNode {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) : TreeNode h n :=
  ⟨⟨h, Nat.lt_succ_self h⟩, fun r ↦ v ⟨r.1, r.2⟩⟩

/-- Unfolding formula for `leafToNode`. -/
lemma leafToNode_def {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    leafToNode v = ⟨⟨h, Nat.lt_succ_self h⟩, fun r ↦ v ⟨r.1, r.2⟩⟩ := rfl

/-- Applied characterization of `leafToNode`. -/
lemma leafToNode_apply {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    leafToNode v = ⟨⟨h, Nat.lt_succ_self h⟩, fun r ↦ v ⟨r.1, r.2⟩⟩ := rfl

/-- Number of nodes at level $i \le h$, given by $P_i = \prod_{r < i} n_r$. -/
def levelProd {h : ℕ} (n : Fin h → ℕ) (i : ℕ) (hi : i ≤ h) : ℕ :=
  ∏ r : Fin i, n ⟨r.1, lt_of_lt_of_le r.2 hi⟩

/-- Unfolding formula for `levelProd`. -/
lemma levelProd_def {h : ℕ} (n : Fin h → ℕ) (i : ℕ) (hi : i ≤ h) :
    levelProd n i hi = ∏ r : Fin i, n ⟨r.1, lt_of_lt_of_le r.2 hi⟩ := rfl

/-- At level $0$, `levelProd` equals $1$. -/
lemma levelProd_zero {h : ℕ} (n : Fin h → ℕ) :
    levelProd n 0 (Nat.zero_le h) = 1 := by
  simp [levelProd_def]

/-- Recurrence for `levelProd` from level $i$ to level $i + 1$. -/
lemma levelProd_succ {h : ℕ} (n : Fin h → ℕ) (i : ℕ) (hi : i + 1 ≤ h) :
    levelProd n (i + 1) hi = levelProd n i (Nat.le_of_succ_le hi) * n ⟨i, hi⟩ := by
  simp only [levelProd_def]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Positivity of `levelProd` when every branching factor is positive. -/
lemma levelProd_pos {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (i : ℕ) (hi : i ≤ h) : 0 < levelProd n i hi := by
  rw [levelProd_def]
  exact Finset.prod_pos fun r _ ↦ hn _

/-- Recursive mixed-radix bijection from finite dependent tuples `∀ r : Fin k, Fin (d r)` to
`Fin (∏ r : Fin k, d r)` in big-endian (most-significant-first) lexicographic order. -/
def mixedRadixEquiv :
    (k : ℕ) → (d : Fin k → ℕ) → (∀ r : Fin k, Fin (d r)) ≃ Fin (∏ r : Fin k, d r)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ r ↦ Fin.elim0 r
      left_inv := fun _ ↦ funext fun r ↦ Fin.elim0 r
      right_inv := fun y ↦ by
        have hy : y.1 < 1 := by simpa using y.2
        exact Fin.ext (Nat.lt_one_iff.mp hy).symm }
  | k + 1, d =>
    let dInit : Fin k → ℕ := fun r ↦ d r.castSucc
    let ih := mixedRadixEquiv k dInit
    have hprod : d (Fin.last k) * ∏ r : Fin k, dInit r = ∏ r : Fin (k + 1), d r := by
      rw [mul_comm, ← Fin.prod_univ_castSucc]
    { toFun := fun x ↦
        let q := ih (fun r ↦ x r.castSucc)
        let rem := x (Fin.last k)
        ⟨q.1 * d (Fin.last k) + rem.1, by
          rw [← hprod, mul_comm (d (Fin.last k))]
          have h1 : (q.1 + 1) * d (Fin.last k) ≤ (∏ r : Fin k, dInit r) * d (Fin.last k) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.2)
          have h2 : q.1 * d (Fin.last k) + rem.1 < (q.1 + 1) * d (Fin.last k) := by
            rw [Nat.succ_mul]
            exact Nat.add_lt_add_left rem.2 _
          exact lt_of_lt_of_le h2 h1⟩
      invFun := fun y ↦
        have hy : y.1 < d (Fin.last k) * ∏ r : Fin k, dInit r := by
          rw [hprod]; exact y.2
        have hd_pos : 0 < d (Fin.last k) := by
          by_contra h0
          have hd0 : d (Fin.last k) = 0 := Nat.eq_zero_of_not_pos h0
          rw [hd0, zero_mul] at hy
          exact Nat.not_lt_zero _ hy
        let q : Fin (∏ r : Fin k, dInit r) := ⟨y.1 / d (Fin.last k), Nat.div_lt_of_lt_mul hy⟩
        let rem : Fin (d (Fin.last k)) := ⟨y.1 % d (Fin.last k), Nat.mod_lt y.1 hd_pos⟩
        Fin.snoc (α := fun r ↦ Fin (d r)) (ih.symm q) rem
      left_inv := fun x ↦ by
        dsimp only
        ext r
        refine Fin.lastCases ?_ ?_ r
        · rw [Fin.snoc_last]
          dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (x (Fin.last k)).2]
        · intro j
          apply congrArg Fin.val
          rw [Fin.snoc_castSucc]
          have hd_pos : 0 < d (Fin.last k) := lt_of_le_of_lt (Nat.zero_le _) (x (Fin.last k)).2
          have hdiv :
              ((ih (fun r ↦ x r.castSucc)).1 * d (Fin.last k) + (x (Fin.last k)).1) /
                d (Fin.last k) = (ih (fun r ↦ x r.castSucc)).1 := by
            rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (x (Fin.last k)).2, add_zero]
          have hq :
              (⟨((ih (fun r ↦ x r.castSucc)).1 * d (Fin.last k) + (x (Fin.last k)).1) /
                d (Fin.last k), by rw [hdiv]; exact (ih (fun r ↦ x r.castSucc)).2⟩ :
                  Fin (∏ r : Fin k, dInit r)) = ih (fun r ↦ x r.castSucc) :=
            Fin.ext hdiv
          rw [hq, ih.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only
        have hy : y.1 < d (Fin.last k) * ∏ r : Fin k, dInit r := by
          rw [hprod]; exact y.2
        have hd_pos : 0 < d (Fin.last k) := by
          by_contra h0
          have hd0 : d (Fin.last k) = 0 := Nat.eq_zero_of_not_pos h0
          rw [hd0, zero_mul] at hy
          exact Nat.not_lt_zero _ hy
        let q : Fin (∏ r : Fin k, dInit r) := ⟨y.1 / d (Fin.last k), Nat.div_lt_of_lt_mul hy⟩
        let rem : Fin (d (Fin.last k)) := ⟨y.1 % d (Fin.last k), Nat.mod_lt y.1 hd_pos⟩
        have hinit :
            (fun r : Fin k ↦ (Fin.snoc (α := fun r ↦ Fin (d r)) (ih.symm q) rem) r.castSucc) =
              ih.symm q := by
          funext r
          exact Fin.snoc_castSucc _ _ _
        have hlast :
            ((Fin.snoc (α := fun r ↦ Fin (d r)) (ih.symm q) rem) (Fin.last k)).1 =
              y.1 % d (Fin.last k) := by
          rw [Fin.snoc_last]
        apply Fin.ext
        change (ih (fun r ↦ (Fin.snoc (α := fun r ↦ Fin (d r)) (ih.symm q) rem) r.castSucc)).1 *
            d (Fin.last k) +
          ((Fin.snoc (α := fun r ↦ Fin (d r)) (ih.symm q) rem) (Fin.last k)).1 = y.1
        rw [hinit, ih.apply_symm_apply, hlast]
        change (y.1 / d (Fin.last k)) * d (Fin.last k) + y.1 % d (Fin.last k) = y.1
        rw [mul_comm, Nat.div_add_mod] }

/-- Base-case evaluation of `mixedRadixEquiv` at `0`. -/
@[simp] lemma mixedRadixEquiv_zero_apply (d : Fin 0 → ℕ) (x : ∀ r : Fin 0, Fin (d r)) :
    (mixedRadixEquiv 0 d x).1 = 0 := by
  simp [mixedRadixEquiv]

/-- Step formula for `mixedRadixEquiv` at `k + 1`. -/
lemma mixedRadixEquiv_succ_val {k : ℕ} (d : Fin (k + 1) → ℕ)
    (x : ∀ r : Fin (k + 1), Fin (d r)) :
    (mixedRadixEquiv (k + 1) d x).1 =
      (mixedRadixEquiv k (fun r ↦ d r.castSucc) (fun r ↦ x r.castSucc)).1 * d (Fin.last k) +
        (x (Fin.last k)).1 := by
  simp [mixedRadixEquiv]

/-- Evaluation of `mixedRadixEquiv` at length `1`. -/
lemma mixedRadixEquiv_one_val (d : Fin 1 → ℕ) (x : ∀ r : Fin 1, Fin (d r)) :
    (mixedRadixEquiv 1 d x).1 = (x ⟨0, zero_lt_one⟩).1 := by
  rw [mixedRadixEquiv_succ_val, mixedRadixEquiv_zero_apply]
  simp

/-- `mixedRadixEquiv` maps the all-zero tuple to $0$. -/
lemma mixedRadixEquiv_zero_val :
    ∀ {k : ℕ} {d : Fin k → ℕ} {x : ∀ r : Fin k, Fin (d r)},
      (∀ r : Fin k, (x r).1 = 0) → (mixedRadixEquiv k d x).1 = 0
  | 0, _, _, _ => by simp
  | k + 1, d, x, hx => by
    rw [mixedRadixEquiv_succ_val,
      mixedRadixEquiv_zero_val (fun r ↦ hx r.castSucc), hx (Fin.last k)]
    simp

/-- `mixedRadixEquiv` maps the all-maximal tuple $(d_0 - 1, \dots, d_{k-1} - 1)$ to
$\prod_{r} d_r - 1$. -/
lemma mixedRadixEquiv_max_val :
    ∀ {k : ℕ} {d : Fin k → ℕ} {x : ∀ r : Fin k, Fin (d r)},
      (∀ r : Fin k, (x r).1 + 1 = d r) →
        (mixedRadixEquiv k d x).1 + 1 = ∏ r : Fin k, d r
  | 0, _, _, _ => by simp
  | k + 1, d, x, hx => by
    rw [mixedRadixEquiv_succ_val, Fin.prod_univ_castSucc]
    have hih := mixedRadixEquiv_max_val (fun r ↦ hx r.castSucc)
    have hlast := hx (Fin.last k)
    set q := (mixedRadixEquiv k (fun r ↦ d r.castSucc) (fun r ↦ x r.castSucc)).1
    set rem := (x (Fin.last k)).1
    calc
      q * d (Fin.last k) + rem + 1
          = q * d (Fin.last k) + (rem + 1) := by omega
      _ = q * d (Fin.last k) + d (Fin.last k) := by rw [hlast]
      _ = (q + 1) * d (Fin.last k) := by ring
      _ = (∏ r : Fin k, d r.castSucc) * d (Fin.last k) := by rw [hih]

/-- Strict lexicographic order characterization of `mixedRadixEquiv`. -/
lemma mixedRadixEquiv_lt_iff :
    ∀ {k : ℕ} {d : Fin k → ℕ} (x y : ∀ r : Fin k, Fin (d r)),
      (mixedRadixEquiv k d x).1 < (mixedRadixEquiv k d y).1 ↔
        ∃ r₀ : Fin k, (∀ r : Fin k, r < r₀ → x r = y r) ∧ (x r₀).1 < (y r₀).1
  | 0, _, _, _ => by
    simp
  | k + 1, d, x, y => by
    rw [mixedRadixEquiv_succ_val, mixedRadixEquiv_succ_val]
    set qx := mixedRadixEquiv k (fun r ↦ d r.castSucc) (fun r ↦ x r.castSucc)
    set qy := mixedRadixEquiv k (fun r ↦ d r.castSucc) (fun r ↦ y r.castSucc)
    set D := d (Fin.last k)
    have hrx : (x (Fin.last k)).1 < D := (x (Fin.last k)).2
    have hry : (y (Fin.last k)).1 < D := (y (Fin.last k)).2
    constructor
    · intro hlt
      rcases lt_trichotomy qx.1 qy.1 with hq_lt | hq_eq | hq_gt
      · obtain ⟨r₀, hpre, hr₀⟩ := (mixedRadixEquiv_lt_iff
          (fun r : Fin k ↦ x r.castSucc) (fun r : Fin k ↦ y r.castSucc)).mp hq_lt
        refine ⟨r₀.castSucc, ?_, hr₀⟩
        refine Fin.lastCases ?_ ?_
        · intro hr
          exact absurd hr (not_lt.mpr (Fin.le_last r₀.castSucc))
        · intro j hj
          exact hpre j (Fin.castSucc_lt_castSucc_iff.mp hj)
      · have hq_fin : qx = qy := Fin.ext hq_eq
        have hx_init : (fun r : Fin k ↦ x r.castSucc) = (fun r : Fin k ↦ y r.castSucc) :=
          (mixedRadixEquiv k (fun r ↦ d r.castSucc)).injective hq_fin
        have hrem : (x (Fin.last k)).1 < (y (Fin.last k)).1 := by
          rw [hq_eq] at hlt
          omega
        refine ⟨Fin.last k, ?_, hrem⟩
        refine Fin.lastCases ?_ ?_
        · intro hr
          exact absurd hr (lt_irrefl (Fin.last k))
        · intro j _
          exact congr_fun hx_init j
      · have h1 : (qy.1 + 1) * D ≤ qx.1 * D := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hq_gt)
        rw [Nat.succ_mul] at h1
        change qx.1 * D + (x (Fin.last k)).1 < qy.1 * D + (y (Fin.last k)).1 at hlt
        omega
    · rintro ⟨r₀, hpre, hr₀⟩
      revert hpre hr₀
      refine Fin.lastCases ?_ ?_ r₀
      · intro hpre_last hr₀_last
        have hq_eq : qx = qy :=
          congrArg (mixedRadixEquiv k (fun r ↦ d r.castSucc))
            (funext fun j ↦ hpre_last j.castSucc (Fin.castSucc_lt_last j))
        rw [hq_eq]
        omega
      · intro j₀ hpre_j₀ hr₀_j₀
        have hq_lt : qx.1 < qy.1 :=
          (mixedRadixEquiv_lt_iff (fun r : Fin k ↦ x r.castSucc)
            (fun r : Fin k ↦ y r.castSucc)).mpr
            ⟨j₀, fun j hj ↦ hpre_j₀ j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj), hr₀_j₀⟩
        have h1 : (qx.1 + 1) * D ≤ qy.1 * D := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hq_lt)
        rw [Nat.succ_mul] at h1
        change qx.1 * D + (x (Fin.last k)).1 < qy.1 * D + (y (Fin.last k)).1
        omega

/-- Mixed-radix bijection for nodes at level $i \in \{0, \dots, h\}$. -/
def nodeLevelEquiv {h : ℕ} {n : Fin h → ℕ} (i : Fin (h + 1)) :
    (∀ r : Fin i.1, Fin (n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩)) ≃
      Fin (levelProd n i.1 (Nat.le_of_lt_succ i.2)) :=
  mixedRadixEquiv i.1 (fun r ↦ n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩)

/-- Unfolding formula for `nodeLevelEquiv`. -/
lemma nodeLevelEquiv_def {h : ℕ} {n : Fin h → ℕ} (i : Fin (h + 1)) :
    nodeLevelEquiv i =
      mixedRadixEquiv i.1 (fun r ↦ n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩) := rfl

/-- Applied characterization of `nodeLevelEquiv`. -/
@[simp] lemma nodeLevelEquiv_apply {h : ℕ} {n : Fin h → ℕ} (i : Fin (h + 1))
    (f : ∀ r : Fin i.1, Fin (n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩)) :
    nodeLevelEquiv i f =
      mixedRadixEquiv i.1 (fun r ↦ n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩) f := rfl

/-- Mixed-radix bijection from leaves `TreeLeaf h n` to `Fin (∏ r : Fin h, n r)`. -/
def leafEquiv {h : ℕ} {n : Fin h → ℕ} :
    TreeLeaf h n ≃ Fin (∏ r : Fin h, n r) :=
  mixedRadixEquiv h n

/-- Unfolding formula for `leafEquiv`. -/
lemma leafEquiv_def {h : ℕ} {n : Fin h → ℕ} :
    (leafEquiv : TreeLeaf h n ≃ Fin (∏ r : Fin h, n r)) = mixedRadixEquiv h n := rfl

/-- Applied characterization of `leafEquiv`. -/
@[simp] lemma leafEquiv_apply {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    leafEquiv v = mixedRadixEquiv h n v := rfl

/-- `leafEquiv` maps the zero leaf $(0, \dots, 0)$ to $0$. -/
lemma leafEquiv_zero_val {h : ℕ} {n : Fin h → ℕ} {v : TreeLeaf h n}
    (hv : ∀ r : Fin h, (v r).1 = 0) : (leafEquiv v).1 = 0 :=
  mixedRadixEquiv_zero_val hv

/-- `leafEquiv` maps the last leaf $(n_0 - 1, \dots, n_{h-1} - 1)$ to $\prod_r n_r - 1$. -/
lemma leafEquiv_max_val {h : ℕ} {n : Fin h → ℕ} {v : TreeLeaf h n}
    (hv : ∀ r : Fin h, (v r).1 + 1 = n r) :
    (leafEquiv v).1 + 1 = ∏ r : Fin h, n r :=
  mixedRadixEquiv_max_val hv

/-- `leafEquiv` is strictly order-preserving for lexicographic order on leaves. -/
lemma leafEquiv_lt_iff {h : ℕ} {n : Fin h → ℕ} (v w : TreeLeaf h n) :
    leafEquiv v < leafEquiv w ↔
      ∃ r₀ : Fin h, (∀ r : Fin h, r < r₀ → v r = w r) ∧ (v r₀).1 < (w r₀).1 :=
  mixedRadixEquiv_lt_iff v w

/-- Child node $v_{1, j_1, \dots, j_i, c}$ at level $i + 1$ of a node $u$ at level $i < h$. -/
def childNode {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) (hi : u.1.1 < h)
    (c : Fin (n ⟨u.1.1, hi⟩)) : TreeNode h n :=
  ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hi⟩, Fin.snoc u.2 c⟩

/-- Unfolding formula for `childNode`. -/
lemma childNode_def {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) (hi : u.1.1 < h)
    (c : Fin (n ⟨u.1.1, hi⟩)) :
    childNode u hi c = ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hi⟩, Fin.snoc u.2 c⟩ := rfl

/-- Applied characterization of `childNode`. -/
@[simp] lemma childNode_apply {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) (hi : u.1.1 < h)
    (c : Fin (n ⟨u.1.1, hi⟩)) :
    childNode u hi c = ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hi⟩, Fin.snoc u.2 c⟩ := rfl

/-- Level index of `childNode u hi c` in terms of `u` and `c`. -/
lemma nodeLevelEquiv_childNode_val {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) (hi : u.1.1 < h)
    (c : Fin (n ⟨u.1.1, hi⟩)) :
    (nodeLevelEquiv (childNode u hi c).1 (childNode u hi c).2).1 =
      (nodeLevelEquiv u.1 u.2).1 * n ⟨u.1.1, hi⟩ + c.1 := by
  change (mixedRadixEquiv (u.1.1 + 1) (fun r ↦ n ⟨r.1, lt_of_lt_of_le r.2 hi⟩)
      (Fin.snoc (α := fun r : Fin (u.1.1 + 1) ↦ Fin (n ⟨r.1, lt_of_lt_of_le r.2 hi⟩)) u.2 c)).1 =
    (mixedRadixEquiv u.1.1 (fun r ↦ n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ u.1.2)⟩) u.2).1 *
      n ⟨u.1.1, hi⟩ + c.1
  rw [mixedRadixEquiv_succ_val]
  have hinit :
      (fun r : Fin u.1.1 ↦
        (Fin.snoc (α := fun r : Fin (u.1.1 + 1) ↦ Fin (n ⟨r.1, lt_of_lt_of_le r.2 hi⟩))
          u.2 c) r.castSucc) = u.2 := by
    funext r
    exact Fin.snoc_castSucc _ _ _
  have hlast :
      ((Fin.snoc (α := fun r : Fin (u.1.1 + 1) ↦ Fin (n ⟨r.1, lt_of_lt_of_le r.2 hi⟩))
          u.2 c) (Fin.last u.1.1)).1 = c.1 := by
    rw [Fin.snoc_last]
  rw [hinit, hlast]
  rfl

end TreeStructure

/-! ### Node Intervals, Node Counts, and Cumulative Intervals -/

section NodeIntervals

/-- Subinterval $\mathcal{I}(u) \subseteq [a, b)$ associated with node $u$ of $\mathcal{T}_m$
(`l2-opt.tex:6`). -/
noncomputable def nodeInterval {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (u : TreeNode h n) : Set ℝ :=
  let idx := nodeLevelEquiv u.1 u.2
  let P := levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)
  Set.Ico (a + (idx.1 : ℝ) * (b - a) / (P : ℝ))
    (a + ((idx.1 + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ))

/-- Unfolding formula for `nodeInterval`. -/
lemma nodeInterval_def {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (u : TreeNode h n) :
    nodeInterval a b u =
      Set.Ico (a + ((nodeLevelEquiv u.1 u.2).1 : ℝ) * (b - a) /
          (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) : ℝ))
        (a + (((nodeLevelEquiv u.1 u.2).1 + 1 : ℕ) : ℝ) * (b - a) /
          (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) : ℝ)) := rfl

/-- `nodeInterval a b u` coincides with `binInterval` at resolution `levelProd n u.1.1 _`. -/
lemma nodeInterval_eq_binInterval {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (u : TreeNode h n) :
    nodeInterval a b u =
      binInterval a b (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)) (nodeLevelEquiv u.1 u.2) := by
  rw [nodeInterval_def, binInterval_def]

/-- The root interval $\mathcal{I}(v_1)$ equals $[a, b)$. -/
@[simp] lemma nodeInterval_rootNode {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) :
    nodeInterval a b (rootNode : TreeNode h n) = Set.Ico a b := by
  rw [nodeInterval_def]
  have h0 : (nodeLevelEquiv (rootNode : TreeNode h n).1 rootNode.2).1 = 0 := by
    change (mixedRadixEquiv 0 _ _).1 = 0
    exact mixedRadixEquiv_zero_apply _ _
  have hP : levelProd n (rootNode : TreeNode h n).1.1 (Nat.le_of_lt_succ rootNode.1.2) = 1 := by
    simp [rootNode_def, levelProd_zero]
  rw [h0, hP]
  simp

/-- A leaf interval $\mathcal{I}(\mathrm{leafToNode}\,v)$ equals
`binInterval a b (∏ r, n r) (leafEquiv v)`. -/
@[simp] lemma nodeInterval_leafToNode {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n) :
    nodeInterval a b (leafToNode v) = binInterval a b (∏ r : Fin h, n r) (leafEquiv v) := by
  rw [nodeInterval_def, binInterval_def]
  rfl

/-- Every node interval is a subset of $[a, b)$ when $a \le b$. -/
lemma nodeInterval_subset_Ico {h : ℕ} {n : Fin h → ℕ} {a b : ℝ} (hab : a ≤ b)
    (u : TreeNode h n) : nodeInterval a b u ⊆ Set.Ico a b := by
  rw [nodeInterval_eq_binInterval]
  exact binInterval_subset_Ico hab _ _

/-- Distinct nodes at the same level $i$ have pairwise disjoint intervals when $a < b$. -/
lemma disjoint_nodeInterval_of_level_eq {h : ℕ} {n : Fin h → ℕ} {a b : ℝ} (hab : a < b)
    {u₁ u₂ : TreeNode h n} (hlvl : u₁.1 = u₂.1) (hne : u₁ ≠ u₂) :
    Disjoint (nodeInterval a b u₁) (nodeInterval a b u₂) := by
  rcases u₁ with ⟨i₁, f₁⟩
  rcases u₂ with ⟨i₂, f₂⟩
  dsimp at hlvl
  subst hlvl
  have hf_ne : f₁ ≠ f₂ := fun hEq ↦ hne (congrArg (Sigma.mk i₁) hEq)
  have hidx_ne : nodeLevelEquiv i₁ f₁ ≠ nodeLevelEquiv i₁ f₂ :=
    (nodeLevelEquiv i₁).injective.ne hf_ne
  rw [nodeInterval_eq_binInterval, nodeInterval_eq_binInterval]
  exact pairwise_disjoint_binInterval hab _ hidx_ne

/-- The union of node intervals over level $i$ equals $[a, b)$ when $a < b$ and all branching
factors are positive. -/
lemma iUnion_level_nodeInterval {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (i : Fin (h + 1)) :
    (⋃ f : ∀ r : Fin i.1, Fin (n ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ i.2)⟩),
      nodeInterval a b ⟨i, f⟩) = Set.Ico a b := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨f, hf⟩
    exact nodeInterval_subset_Ico hab.le ⟨i, f⟩ hf
  · intro hy
    have hP : 0 < levelProd n i.1 (Nat.le_of_lt_succ i.2) := levelProd_pos hn i.1 _
    obtain ⟨j, hj, _⟩ := existsUnique_binInterval_mem hab hP hy
    refine ⟨(nodeLevelEquiv i).symm j, ?_⟩
    rw [nodeInterval_eq_binInterval]
    simpa using hj

/-- Recursive child-splitting formula (`l2-opt.tex:6`): if $\mathcal{I}(u) = [\ell, L)$, then the
$c$-th child of $u$ has interval
$[\ell + \frac{(L - \ell) c}{n_i}, \ell + \frac{(L - \ell)(c + 1)}{n_i})$. -/
lemma nodeInterval_childNode {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (a b : ℝ) (u : TreeNode h n) (hi : u.1.1 < h) (c : Fin (n ⟨u.1.1, hi⟩)) :
    let idx := (nodeLevelEquiv u.1 u.2).1
    let P := levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)
    let ell := a + (idx : ℝ) * (b - a) / (P : ℝ)
    let L := a + ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ)
    nodeInterval a b (childNode u hi c) =
      Set.Ico (ell + (L - ell) * (c.1 : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ))
        (ell + (L - ell) * ((c.1 + 1 : ℕ) : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ)) := by
  dsimp only
  rw [nodeInterval_def, nodeLevelEquiv_childNode_val]
  have hP_pos : (0 : ℝ) < (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) : ℝ) :=
    Nat.cast_pos.mpr (levelProd_pos hn u.1.1 _)
  have hn_pos : (0 : ℝ) < (n ⟨u.1.1, hi⟩ : ℝ) := Nat.cast_pos.mpr (hn _)
  have hP_succ :
      (levelProd n (childNode u hi c).1.1 (Nat.le_of_lt_succ (childNode u hi c).1.2) : ℝ) =
        (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) : ℝ) * (n ⟨u.1.1, hi⟩ : ℝ) := by
    have hnat :
        levelProd n (childNode u hi c).1.1 (Nat.le_of_lt_succ (childNode u hi c).1.2) =
          levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) * n ⟨u.1.1, hi⟩ :=
      levelProd_succ n u.1.1 (Nat.succ_le_of_lt hi)
    exact_mod_cast hnat
  rw [hP_succ]
  congr 1 <;>
  · push_cast
    field_simp [hP_pos.ne', hn_pos.ne']
    ring

/-- The interval of any internal node $u$ is partitioned by the intervals of its children. -/
lemma nodeInterval_eq_iUnion_childNode {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (u : TreeNode h n) (hi : u.1.1 < h) :
    (⋃ c : Fin (n ⟨u.1.1, hi⟩), nodeInterval a b (childNode u hi c)) = nodeInterval a b u := by
  have hP_pos : (0 : ℝ) < (levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2) : ℝ) :=
    Nat.cast_pos.mpr (levelProd_pos hn u.1.1 _)
  have hn_pos : (0 : ℝ) < (n ⟨u.1.1, hi⟩ : ℝ) := Nat.cast_pos.mpr (hn _)
  have hba : 0 < b - a := sub_pos.mpr hab
  set idx := (nodeLevelEquiv u.1 u.2).1
  set P := levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)
  set ell := a + (idx : ℝ) * (b - a) / (P : ℝ)
  set L := a + ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ)
  have hellL : ell < L := by
    dsimp [ell, L]
    have hlt : (idx : ℝ) * (b - a) / (P : ℝ) < ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hP_pos]
      push_cast
      nlinarith
    linarith
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    have hc' :
        y ∈ Set.Ico (ell + (L - ell) * (c.1 : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ))
          (ell + (L - ell) * ((c.1 + 1 : ℕ) : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ)) := by
      have heq := nodeInterval_childNode hn a b u hi c
      dsimp only at heq
      rwa [heq] at hc
    rw [Set.mem_Ico] at hc'
    rw [nodeInterval_def]
    change y ∈ Set.Ico ell L
    rw [Set.mem_Ico]
    have hc0 : 0 ≤ (L - ell) * (c.1 : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ) := by
      have : 0 < L - ell := sub_pos.mpr hellL
      positivity
    have hc1 : (L - ell) * ((c.1 + 1 : ℕ) : ℝ) / (n ⟨u.1.1, hi⟩ : ℝ) ≤ L - ell := by
      rw [div_le_iff₀ hn_pos]
      have hcle : ((c.1 + 1 : ℕ) : ℝ) ≤ (n ⟨u.1.1, hi⟩ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt c.2
      have : 0 < L - ell := sub_pos.mpr hellL
      nlinarith
    exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
  · intro hy
    have hy' : y ∈ Set.Ico ell L := by
      rw [nodeInterval_def] at hy
      exact hy
    obtain ⟨c, hc, _⟩ := existsUnique_binInterval_mem hellL (hn _) hy'
    refine ⟨c, ?_⟩
    rw [binInterval_def, Set.mem_Ico] at hc
    have heq := nodeInterval_childNode hn a b u hi c
    dsimp only at heq
    rw [heq, Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rw [mul_comm (L - ell)]
      exact hc.1
    · rw [mul_comm (L - ell)]
      exact hc.2

/-- Number of samples $\chi(u)$ falling in $\mathcal{I}(u)$. -/
noncomputable def nodeCount {N h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (u : TreeNode h n)
    (x : Fin N → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin N ↦ x i ∈ nodeInterval a b u).card : ℝ)

/-- Unfolding formula for `nodeCount`. -/
lemma nodeCount_def {N h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (u : TreeNode h n) (x : Fin N → ℝ) :
    nodeCount a b u x =
      by
        classical
        exact ((Finset.univ.filter fun i : Fin N ↦ x i ∈ nodeInterval a b u).card : ℝ) := rfl

/-- At the root node, $\chi(v_1) = N$ whenever all samples lie in $[a, b)$. -/
lemma nodeCount_rootNode_eq {N h : ℕ} {n : Fin h → ℕ} {a b : ℝ} {x : Fin N → ℝ}
    (hx : InInterval a b x) :
    nodeCount a b (rootNode : TreeNode h n) x = (N : ℝ) := by
  classical
  simp only [nodeCount_def, nodeInterval_rootNode]
  congr 1
  rw [Finset.filter_eq_self.mpr fun i _ ↦ (inInterval_iff a b x).mp hx i, Finset.card_fin]

/-- At a leaf node `leafToNode v`, `nodeCount` equals `binCount` at bin `leafEquiv v`. -/
lemma nodeCount_leafToNode_eq {N h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n)
    (x : Fin N → ℝ) :
    nodeCount a b (leafToNode v) x = binCount a b (∏ r : Fin h, n r) x (leafEquiv v) := by
  classical
  simp only [nodeCount_def, binCount_def, nodeInterval_leafToNode]

/-- Cumulative interval $\overrightarrow{\mathcal{I}}(v) = \bigcup_{r \le \mathrm{leafEquiv}(v)}
B_r$ associated with leaf $v$. -/
noncomputable def cumInterval {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n) : Set ℝ :=
  ⋃ r ∈ Finset.univ.filter (fun r : Fin (∏ s : Fin h, n s) ↦ r ≤ leafEquiv v),
    binInterval a b (∏ s : Fin h, n s) r

/-- Unfolding formula for `cumInterval`. -/
lemma cumInterval_def {h : ℕ} {n : Fin h → ℕ} (a b : ℝ) (v : TreeLeaf h n) :
    cumInterval a b v =
      ⋃ r ∈ Finset.univ.filter (fun r : Fin (∏ s : Fin h, n s) ↦ r ≤ leafEquiv v),
        binInterval a b (∏ s : Fin h, n s) r := rfl

/-- Explicit half-open interval characterization of `cumInterval`:
$\overrightarrow{\mathcal{I}}(v) = \bigl[a, a + \frac{(\mathrm{leafEquiv}(v) + 1)(b - a)}{K}\bigr)$
when $a < b$ and all branching factors are positive. -/
lemma cumInterval_eq_Ico {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) :
    cumInterval a b v =
      Set.Ico a (a + (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) /
        ((∏ s : Fin h, n s : ℕ) : ℝ)) := by
  set K := ∏ s : Fin h, n s
  have hK_pos : 0 < K := Finset.prod_pos fun s _ ↦ hn s
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hba : 0 < b - a := sub_pos.mpr hab
  ext y
  simp only [cumInterval_def, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    binInterval_def, Set.mem_Ico]
  constructor
  · rintro ⟨r, hr, hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (r.1 : ℝ) * (b - a) / (K : ℝ) := by positivity
      linarith
    · have hle : ((r.1 + 1 : ℕ) : ℝ) ≤ (((leafEquiv v).1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hr
      have hdiv : ((r.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤
          (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) := by gcongr
      linarith
  · rintro ⟨hya, hyhi⟩
    have hyb : y < b := by
      have hle : (((leafEquiv v).1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (leafEquiv v).2
      have hdiv : (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hKr]
        nlinarith
      linarith
    obtain ⟨r, hr, _⟩ := existsUnique_binInterval_mem hab hK_pos ⟨hya, hyb⟩
    rw [binInterval_def, Set.mem_Ico] at hr
    refine ⟨r, ?_, hr.1, hr.2⟩
    rw [Fin.le_def]
    by_contra hgt
    have hge : ((leafEquiv v).1 + 1 : ℕ) ≤ r.1 := Nat.lt_of_not_ge hgt
    have hge_r : (((leafEquiv v).1 + 1 : ℕ) : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hge
    have hdiv : (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤
        (r.1 : ℝ) * (b - a) / (K : ℝ) := by gcongr
    linarith [hr.1]

/-- For the last leaf $(n_0 - 1, \dots, n_{h-1} - 1)$, we have
$\overrightarrow{\mathcal{I}}(v) = [a, b)$. -/
lemma cumInterval_last_eq_Ico {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) {v : TreeLeaf h n}
    (hv : ∀ r : Fin h, (v r).1 + 1 = n r) :
    cumInterval a b v = Set.Ico a b := by
  rw [cumInterval_eq_Ico hn hab v, leafEquiv_max_val hv]
  have hK : ((∏ s : Fin h, n s : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun s _ ↦ hn s).ne'
  congr 1
  field_simp [hK]
  ring

/-! ### Subtree Leaf Counts and Contiguous Leaf Sets -/

/-- Subtree leaf count $S_i = \prod_{s = i}^{h-1} n_s$ for nodes at level $i \le h$. -/
def subtreeLeafCount {h : ℕ} (n : Fin h → ℕ) (i : ℕ) : ℕ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin h ↦ i ≤ s.1), n s

/-- Unfolding formula for `subtreeLeafCount`. -/
lemma subtreeLeafCount_def {h : ℕ} (n : Fin h → ℕ) (i : ℕ) :
    subtreeLeafCount n i = ∏ s ∈ Finset.univ.filter (fun s : Fin h ↦ i ≤ s.1), n s := rfl

/-- At level $0$, `subtreeLeafCount` equals the total number of leaves $\prod_s n_s$. -/
lemma subtreeLeafCount_zero {h : ℕ} (n : Fin h → ℕ) :
    subtreeLeafCount n 0 = ∏ s : Fin h, n s := by
  simp [subtreeLeafCount_def]

/-- At level $h$, `subtreeLeafCount` equals $1$. -/
lemma subtreeLeafCount_height {h : ℕ} (n : Fin h → ℕ) :
    subtreeLeafCount n h = 1 := by
  have hemp : (Finset.univ.filter (fun s : Fin h ↦ h ≤ s.1)) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact s.2
  simp [subtreeLeafCount_def, hemp]

/-- Step relation `subtreeLeafCount n i = n ⟨i, hi⟩ * subtreeLeafCount n (i + 1)` for $i < h$. -/
lemma subtreeLeafCount_step {h : ℕ} (n : Fin h → ℕ) (i : ℕ) (hi : i < h) :
    subtreeLeafCount n i = n ⟨i, hi⟩ * subtreeLeafCount n (i + 1) := by
  rw [subtreeLeafCount_def, subtreeLeafCount_def]
  have hsplit :
      (Finset.univ.filter (fun s : Fin h ↦ i ≤ s.1)) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun s : Fin h ↦ i + 1 ≤ s.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem :
      (⟨i, hi⟩ : Fin h) ∉ Finset.univ.filter (fun s : Fin h ↦ i + 1 ≤ s.1) := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem]

/-- Positivity of `subtreeLeafCount` when all branching factors are positive. -/
lemma subtreeLeafCount_pos {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r) (i : ℕ) :
    0 < subtreeLeafCount n i := by
  rw [subtreeLeafCount_def]
  exact Finset.prod_pos fun s _ ↦ hn s

/-- Factorization `levelProd n i hi * subtreeLeafCount n i = ∏ s : Fin h, n s`. -/
lemma levelProd_mul_subtreeLeafCount :
    ∀ {h : ℕ} (n : Fin h → ℕ) (i : ℕ) (hi : i ≤ h),
      levelProd n i hi * subtreeLeafCount n i = ∏ s : Fin h, n s
  | _, n, 0, _ => by
    rw [levelProd_zero, subtreeLeafCount_zero, one_mul]
  | _, n, i + 1, hi => by
    rw [levelProd_succ n i hi, mul_assoc, ← subtreeLeafCount_step n i hi]
    exact levelProd_mul_subtreeLeafCount n i (Nat.le_of_succ_le hi)

/-- Contiguous set of leaf indices covered by node $u$ of $\mathcal{T}_m$. -/
def nodeLeafSet {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) :
    Finset (Fin (∏ s : Fin h, n s)) :=
  let idx := (nodeLevelEquiv u.1 u.2).1
  let S := subtreeLeafCount n u.1.1
  Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦ idx * S ≤ k.1 ∧ k.1 < (idx + 1) * S

/-- Unfolding formula for `nodeLeafSet`. -/
lemma nodeLeafSet_def {h : ℕ} {n : Fin h → ℕ} (u : TreeNode h n) :
    nodeLeafSet u =
      Finset.univ.filter fun k : Fin (∏ s : Fin h, n s) ↦
        (nodeLevelEquiv u.1 u.2).1 * subtreeLeafCount n u.1.1 ≤ k.1 ∧
          k.1 < ((nodeLevelEquiv u.1 u.2).1 + 1) * subtreeLeafCount n u.1.1 := rfl

/-- `nodeLeafSet rootNode` is the entire set of leaf indices `Finset.univ`. -/
lemma nodeLeafSet_rootNode {h : ℕ} {n : Fin h → ℕ} :
    nodeLeafSet (rootNode : TreeNode h n) = Finset.univ := by
  ext k
  have h0 : (nodeLevelEquiv (rootNode : TreeNode h n).1 rootNode.2).1 = 0 := by
    change (mixedRadixEquiv 0 _ _).1 = 0
    exact mixedRadixEquiv_zero_apply _ _
  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [h0]
  simp only [rootNode_def, subtreeLeafCount_zero, zero_mul, zero_add, one_mul]
  exact ⟨Nat.zero_le _, k.2⟩

/-- `nodeLeafSet (leafToNode v)` is the singleton `{leafEquiv v}`. -/
lemma nodeLeafSet_leafToNode {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    nodeLeafSet (leafToNode v) = {leafEquiv v} := by
  ext k
  simp only [nodeLeafSet_def, leafToNode_def, subtreeLeafCount_height, mul_one,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  change (leafEquiv v).1 ≤ k.1 ∧ k.1 < (leafEquiv v).1 + 1 ↔ k.1 = (leafEquiv v).1
  omega

/-- Every `nodeLeafSet u` is nonempty when all branching factors are positive. -/
lemma nodeLeafSet_nonempty {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    (u : TreeNode h n) : (nodeLeafSet u).Nonempty := by
  set idx := (nodeLevelEquiv u.1 u.2).1
  set P := levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)
  set S := subtreeLeafCount n u.1.1
  have hS_pos : 0 < S := subtreeLeafCount_pos hn u.1.1
  have hPS : P * S = ∏ s : Fin h, n s := levelProd_mul_subtreeLeafCount n u.1.1 _
  have hidx_lt : idx < P := (nodeLevelEquiv u.1 u.2).2
  have hlt : idx * S < ∏ s : Fin h, n s := by
    rw [← hPS]
    exact Nat.mul_lt_mul_of_pos_right hidx_lt hS_pos
  refine ⟨⟨idx * S, hlt⟩, ?_⟩
  simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨le_rfl, by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hS_pos⟩

/-- Node interval $\mathcal{I}(u)$ equals the union of leaf bins indexed by `nodeLeafSet u`. -/
lemma nodeInterval_eq_biUnion_nodeLeafSet {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (u : TreeNode h n) :
    nodeInterval a b u = ⋃ k ∈ nodeLeafSet u, binInterval a b (∏ s : Fin h, n s) k := by
  let K := ∏ s : Fin h, n s
  let P := levelProd n u.1.1 (Nat.le_of_lt_succ u.1.2)
  let S := subtreeLeafCount n u.1.1
  let idx := (nodeLevelEquiv u.1 u.2).1
  have hK_pos : 0 < K := Finset.prod_pos fun s _ ↦ hn s
  have hP_pos : 0 < P := levelProd_pos hn u.1.1 _
  have hPS : P * S = K := levelProd_mul_subtreeLeafCount n u.1.1 _
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hPr : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hPSr : (P : ℝ) * (S : ℝ) = (K : ℝ) := by exact_mod_cast hPS
  have hba : 0 < b - a := sub_pos.mpr hab
  ext y
  simp only [nodeInterval_def, nodeLeafSet_def, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, binInterval_def, Set.mem_Ico]
  change (a + (idx : ℝ) * (b - a) / (P : ℝ) ≤ y ∧
      y < a + ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ)) ↔
    ∃ k : Fin K, ∃ _ : idx * S ≤ k.1 ∧ k.1 < (idx + 1) * S,
      a + (k.1 : ℝ) * (b - a) / (K : ℝ) ≤ y ∧
        y < a + ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ)
  constructor
  · rintro ⟨hlo, hhi⟩
    have hyb : y < b := by
      have hle : ((idx + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (nodeLevelEquiv u.1 u.2).2
      have hdiv : ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hPr]
        nlinarith
      linarith
    have hya : a ≤ y := by
      have : 0 ≤ (idx : ℝ) * (b - a) / (P : ℝ) := by positivity
      linarith
    obtain ⟨k, hk, _⟩ := existsUnique_binInterval_mem hab hK_pos ⟨hya, hyb⟩
    rw [binInterval_def, Set.mem_Ico] at hk
    refine ⟨k, ⟨?_, ?_⟩, hk.1, hk.2⟩
    · by_contra hlt
      have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (idx : ℝ) * (S : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      have hbound : ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤
          (idx : ℝ) * (b - a) / (P : ℝ) := by
        rw [div_le_div_iff₀ hKr hPr, ← hPSr]
        calc
          ((k.1 + 1 : ℕ) : ℝ) * (b - a) * (P : ℝ)
              = ((k.1 + 1 : ℕ) : ℝ) * ((b - a) * (P : ℝ)) := by ring
          _ ≤ ((idx : ℝ) * (S : ℝ)) * ((b - a) * (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hk1_le (by positivity)
          _ = (idx : ℝ) * (b - a) * ((P : ℝ) * (S : ℝ)) := by ring
      linarith [hk.2, hlo]
    · by_contra hge
      have hge_r : (((idx + 1 : ℕ) : ℝ)) * (S : ℝ) ≤ (k.1 : ℝ) := by
        exact_mod_cast Nat.le_of_not_gt hge
      have hbound : ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ) ≤
          (k.1 : ℝ) * (b - a) / (K : ℝ) := by
        rw [div_le_div_iff₀ hPr hKr, ← hPSr]
        calc
          ((idx + 1 : ℕ) : ℝ) * (b - a) * ((P : ℝ) * (S : ℝ))
              = (((idx + 1 : ℕ) : ℝ) * (S : ℝ)) * ((b - a) * (P : ℝ)) := by ring
          _ ≤ (k.1 : ℝ) * ((b - a) * (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hge_r (by positivity)
          _ = (k.1 : ℝ) * (b - a) * (P : ℝ) := by ring
      linarith [hk.1, hhi]
  · rintro ⟨k, ⟨hk_lo, hk_hi⟩, hy_lo, hy_hi⟩
    refine ⟨?_, ?_⟩
    · have hk_lo_r : (idx : ℝ) * (S : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk_lo
      have hbound : (idx : ℝ) * (b - a) / (P : ℝ) ≤ (k.1 : ℝ) * (b - a) / (K : ℝ) := by
        rw [div_le_div_iff₀ hPr hKr, ← hPSr]
        calc
          (idx : ℝ) * (b - a) * ((P : ℝ) * (S : ℝ))
              = ((idx : ℝ) * (S : ℝ)) * ((b - a) * (P : ℝ)) := by ring
          _ ≤ (k.1 : ℝ) * ((b - a) * (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_lo_r (by positivity)
          _ = (k.1 : ℝ) * (b - a) * (P : ℝ) := by ring
      linarith
    · have hk_hi_r : ((k.1 + 1 : ℕ) : ℝ) ≤ (((idx + 1 : ℕ) : ℝ)) * (S : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hk_hi
      have hbound : ((k.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤
          ((idx + 1 : ℕ) : ℝ) * (b - a) / (P : ℝ) := by
        rw [div_le_div_iff₀ hKr hPr, ← hPSr]
        calc
          ((k.1 + 1 : ℕ) : ℝ) * (b - a) * (P : ℝ)
              = ((k.1 + 1 : ℕ) : ℝ) * ((b - a) * (P : ℝ)) := by ring
          _ ≤ (((idx + 1 : ℕ) : ℝ) * (S : ℝ)) * ((b - a) * (P : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_hi_r (by positivity)
          _ = ((idx + 1 : ℕ) : ℝ) * (b - a) * ((P : ℝ) * (S : ℝ)) := by ring
      linarith

end NodeIntervals

end Papers.arxiv_2409_18573
