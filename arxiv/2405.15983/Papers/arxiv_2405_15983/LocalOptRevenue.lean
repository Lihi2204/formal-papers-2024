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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Revenue Lower Bound for Locally Optimal Hierarchical Clustering Trees

Formalization of Section 2 of Hossein Jowhari, *Hierarchical Clustering via Local Search*
(`arXiv:2405.15983`), culminating in the main theorem (`main.tex:415-417`).

## Main definitions

- `revIncrease`: the increase `r(F)` in revenue inside a subtree `F` when merged with an external
  subtree of `b` leaves (`lem:revup`, `main.tex:450-453`).

## Main results

- `revIncrease_lower_bound`: Lemma 5 (`lem:revup`, `main.tex:450-453`), showing
  `2 * r(F) ≥ |B| * ((|F| - 1) / |C| + (|F| - 1) / |D|) * w(C, D)` for any merge `F = C ∪ D`
  in a locally optimal subtree.
- `two_mul_treeMergeRev_add_two_mul_pairWeight_ge_cost`: the inductive invariant
  `2 * rev(T) + 2 * s(T) ≥ cost(T)` (`eqn:thm`, `main.tex:424`).
- `locallyOptimal_mwRevenue_ge`: Main Theorem (`main.tex:415-417`), showing that every locally
  optimal HC tree `T` satisfies `rev(T) ≥ ((n - 2) / 3) * ∑_{i < j} w(i, j)`.
-/

public section

namespace Papers.arxiv_2405_15983

/-- Increase in Moseley–Wang revenue inside a subtree `t` due to merging its ambient tree with
an external subtree of `b` leaves (`lem:revup`, `main.tex:450-453`). -/
noncomputable def revIncrease {n : ℕ} (w : Fin n → Fin n → ℝ) (b : ℕ)
    (t : UnorderedBTree (Fin n)) : ℝ :=
  treeMergeRev w (t.leafCount + b) t - treeMergeRev w t.leafCount t

/-- On a unique-leaf subtree `t`, adding `b` external leaves raises the subtree's merge revenue
by `b * s(t)`. -/
theorem revIncrease_eq_mul_pairWeight {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) (b : ℕ) {t : UnorderedBTree (Fin n)} (hu : t.IsUniqueLeaf) :
    revIncrease w b t = (b : ℝ) * pairWeight w t.leaves := by
  rw [revIncrease, treeMergeRev_add_ambient hw t.leafCount b hu]
  ring

theorem revIncrease_leaf {n : ℕ} (w : Fin n → Fin n → ℝ) (b : ℕ) (a : Fin n) :
    revIncrease w b (.leaf a) = 0 := by
  simp [revIncrease]

theorem revIncrease_node {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i) (b : ℕ)
    {C D : UnorderedBTree (Fin n)} (hu : (UnorderedBTree.node C D).IsUniqueLeaf) :
    revIncrease w b (.node C D) =
      revIncrease w b C + revIncrease w b D + (b : ℝ) * cutWeight w C.leaves D.leaves := by
  obtain ⟨hCu, hDu, hdisj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
  rw [revIncrease_eq_mul_pairWeight hw b hu, revIncrease_eq_mul_pairWeight hw b hCu,
    revIncrease_eq_mul_pairWeight hw b hDu, UnorderedBTree.leaves_node, pairWeight_union hw hdisj]
  ring

/-- Core induction for Lemma 5 (`lem:revup`) factored out of the ambient multiplier `b`:
for any locally optimal unique-leaf internal node `F = node C D`,
`2 * s(F) ≥ ((|F| - 1) / |C| + (|F| - 1) / |D|) * w(C, D)`. -/
private theorem two_mul_pairWeight_ge_of_localEdgeCondition {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    ∀ k : ℕ, ∀ C D : UnorderedBTree (Fin n),
      (UnorderedBTree.node C D).leafCount = k →
      (UnorderedBTree.node C D).IsUniqueLeaf →
      LocalEdgeCondition w (.node C D) →
      2 * pairWeight w (UnorderedBTree.node C D).leaves ≥
        ((((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (C.leafCount : ℝ) +
          (((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (D.leafCount : ℝ)) *
          cutWeight w C.leaves D.leaves := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C D hk hu hloc
    obtain ⟨hCu, hDu, hCD_disj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    have hchild :
        ∀ X Y : UnorderedBTree (Fin n),
          X.leafCount < k →
          (UnorderedBTree.node X Y).IsUniqueLeaf →
          LocalEdgeCondition w (.node X Y) →
          2 * pairWeight w X.leaves ≥
            (((X.leafCount : ℝ) - 1) / (Y.leafCount : ℝ)) * cutWeight w X.leaves Y.leaves := by
      intro X Y hXlt hXYu hXYloc
      induction X using UnorderedBTree.inductionOn with
      | leaf a =>
        simp only [UnorderedBTree.leaves_leaf, pairWeight_singleton, UnorderedBTree.leafCount_leaf,
          Nat.cast_one, sub_self, zero_div, zero_mul, mul_zero, ge_iff_le, le_refl]
      | node X₁ X₂ _ _ =>
        obtain ⟨hXu, _, hXY_disj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hXYu
        obtain ⟨_, _, hX₁X₂⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hXu
        have hXloc : LocalEdgeCondition w (.node X₁ X₂) :=
          hXYloc.of_subtree (.left (.refl _))
        have hih := ih (UnorderedBTree.node X₁ X₂).leafCount hXlt X₁ X₂ rfl hXu hXloc
        have hedge := hXYloc.edge X₁ X₂ Y (.refl _)
        have h1 : (X₁.leafCount : ℝ) * cutWeight w X₂.leaves Y.leaves ≤
            (Y.leafCount : ℝ) * cutWeight w X₁.leaves X₂.leaves := hedge.1
        have h2 : (X₂.leafCount : ℝ) * cutWeight w X₁.leaves Y.leaves ≤
            (Y.leafCount : ℝ) * cutWeight w X₁.leaves X₂.leaves := hedge.2
        have hX₁_pos : (0 : ℝ) < (X₁.leafCount : ℝ) := by exact_mod_cast X₁.leafCount_pos
        have hX₂_pos : (0 : ℝ) < (X₂.leafCount : ℝ) := by exact_mod_cast X₂.leafCount_pos
        have hY_pos : (0 : ℝ) < (Y.leafCount : ℝ) := by exact_mod_cast Y.leafCount_pos
        have hX_ge_one : (0 : ℝ) ≤ ((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1 := by
          have := X₁.leafCount_pos
          have := X₂.leafCount_pos
          have : (1 : ℝ) ≤ ((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) := by exact_mod_cast by omega
          linarith
        have hmul1 :
            ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (X₁.leafCount : ℝ)) *
              cutWeight w X₁.leaves X₂.leaves ≥
            ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (Y.leafCount : ℝ)) *
              cutWeight w X₂.leaves Y.leaves := by
          have hcoef :
              0 ≤ (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                ((X₁.leafCount : ℝ) * (Y.leafCount : ℝ)) := by positivity
          have hstep := mul_le_mul_of_nonneg_left h1 hcoef
          have hlhs :
              (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                  ((X₁.leafCount : ℝ) * (Y.leafCount : ℝ)) *
                ((X₁.leafCount : ℝ) * cutWeight w X₂.leaves Y.leaves) =
              ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (Y.leafCount : ℝ)) *
                cutWeight w X₂.leaves Y.leaves := by
            field_simp [hX₁_pos.ne', hY_pos.ne']
          have hrhs :
              (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                  ((X₁.leafCount : ℝ) * (Y.leafCount : ℝ)) *
                ((Y.leafCount : ℝ) * cutWeight w X₁.leaves X₂.leaves) =
              ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (X₁.leafCount : ℝ)) *
                cutWeight w X₁.leaves X₂.leaves := by
            field_simp [hX₁_pos.ne', hY_pos.ne']
          linarith
        have hmul2 :
            ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (X₂.leafCount : ℝ)) *
              cutWeight w X₁.leaves X₂.leaves ≥
            ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (Y.leafCount : ℝ)) *
              cutWeight w X₁.leaves Y.leaves := by
          have hcoef :
              0 ≤ (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                ((X₂.leafCount : ℝ) * (Y.leafCount : ℝ)) := by positivity
          have hstep := mul_le_mul_of_nonneg_left h2 hcoef
          have hlhs :
              (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                  ((X₂.leafCount : ℝ) * (Y.leafCount : ℝ)) *
                ((X₂.leafCount : ℝ) * cutWeight w X₁.leaves Y.leaves) =
              ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (Y.leafCount : ℝ)) *
                cutWeight w X₁.leaves Y.leaves := by
            field_simp [hX₂_pos.ne', hY_pos.ne']
          have hrhs :
              (((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) /
                  ((X₂.leafCount : ℝ) * (Y.leafCount : ℝ)) *
                ((Y.leafCount : ℝ) * cutWeight w X₁.leaves X₂.leaves) =
              ((((X₁.leafCount + X₂.leafCount : ℕ) : ℝ) - 1) / (X₂.leafCount : ℝ)) *
                cutWeight w X₁.leaves X₂.leaves := by
            field_simp [hX₂_pos.ne', hY_pos.ne']
          linarith
        rw [UnorderedBTree.leaves_node, cutWeight_union_left w hX₁X₂ Y.leaves,
          UnorderedBTree.leafCount_node]
        rw [UnorderedBTree.leaves_node] at hih
        linarith
    have hClt : C.leafCount < k := by
      rw [← hk, UnorderedBTree.leafCount_node]
      exact Nat.lt_add_of_pos_right D.leafCount_pos
    have hDlt : D.leafCount < k := by
      rw [← hk, UnorderedBTree.leafCount_node]
      exact Nat.lt_add_of_pos_left C.leafCount_pos
    have hC := hchild C D hClt hu hloc
    have hDCu : (UnorderedBTree.node D C).IsUniqueLeaf := by
      rwa [UnorderedBTree.node_comm]
    have hDCloc : LocalEdgeCondition w (.node D C) := by
      rwa [UnorderedBTree.node_comm]
    have hD := hchild D C hDlt hDCu hDCloc
    rw [cutWeight_symm hw D.leaves C.leaves] at hD
    have hC_pos : (0 : ℝ) < (C.leafCount : ℝ) := by exact_mod_cast C.leafCount_pos
    have hD_pos : (0 : ℝ) < (D.leafCount : ℝ) := by exact_mod_cast D.leafCount_pos
    have hcoef_eq :
        ((C.leafCount : ℝ) - 1) / (D.leafCount : ℝ) +
          ((D.leafCount : ℝ) - 1) / (C.leafCount : ℝ) + 2 =
        (((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (C.leafCount : ℝ) +
          (((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (D.leafCount : ℝ) := by
      push_cast
      field_simp [hC_pos.ne', hD_pos.ne']
      ring
    rw [UnorderedBTree.leaves_node, pairWeight_union hw hCD_disj]
    have hsum :
        2 * pairWeight w C.leaves + 2 * pairWeight w D.leaves + 2 * cutWeight w C.leaves D.leaves ≥
          (((C.leafCount : ℝ) - 1) / (D.leafCount : ℝ) +
            ((D.leafCount : ℝ) - 1) / (C.leafCount : ℝ) + 2) *
            cutWeight w C.leaves D.leaves := by
      linarith
    rw [hcoef_eq] at hsum
    linarith

/-- Lemma 5 (`lem:revup`, `main.tex:450-453`):
For any merge `F = C ∪ D` in a locally optimal subtree and external sibling size `b = |B|`,
`2 * r(F) ≥ b * ((|F| - 1) / |C| + (|F| - 1) / |D|) * w(C, D)`. -/
theorem revIncrease_lower_bound {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    (b : ℕ) {C D : UnorderedBTree (Fin n)} (hu : (UnorderedBTree.node C D).IsUniqueLeaf)
    (hloc : LocalEdgeCondition w (.node C D)) :
    2 * revIncrease w b (.node C D) ≥
      (b : ℝ) * ((((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (C.leafCount : ℝ) +
        (((C.leafCount + D.leafCount : ℕ) : ℝ) - 1) / (D.leafCount : ℝ)) *
        cutWeight w C.leaves D.leaves := by
  rw [revIncrease_eq_mul_pairWeight hw b hu]
  have hbase := two_mul_pairWeight_ge_of_localEdgeCondition hw
    (UnorderedBTree.node C D).leafCount C D rfl hu hloc
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hmul := mul_le_mul_of_nonneg_left hbase hb
  linarith

/-- Root-child revenue-increase bound (`main.tex:570-571`):
when `A` and `B` are joined under a locally optimal root `node A B`,
`2 * r(A) ≥ (|A| - 1) * w(A, B)`. -/
theorem revIncrease_child_ge {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    {A B : UnorderedBTree (Fin n)} (hu : (UnorderedBTree.node A B).IsUniqueLeaf)
    (hloc : LocalEdgeCondition w (.node A B)) :
    2 * revIncrease w B.leafCount A ≥ ((A.leafCount : ℝ) - 1) * cutWeight w A.leaves B.leaves := by
  induction A using UnorderedBTree.inductionOn with
  | leaf a =>
    simp [revIncrease_leaf]
  | node A₁ A₂ _ _ =>
    obtain ⟨hAu, _, _⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    obtain ⟨_, _, hA₁A₂⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hAu
    have hAloc : LocalEdgeCondition w (.node A₁ A₂) := hloc.of_subtree (.left (.refl _))
    have hlem := revIncrease_lower_bound hw B.leafCount hAu hAloc
    have hedge := hloc.edge A₁ A₂ B (.refl _)
    have h1 : (A₁.leafCount : ℝ) * cutWeight w A₂.leaves B.leaves ≤
        (B.leafCount : ℝ) * cutWeight w A₁.leaves A₂.leaves := hedge.1
    have h2 : (A₂.leafCount : ℝ) * cutWeight w A₁.leaves B.leaves ≤
        (B.leafCount : ℝ) * cutWeight w A₁.leaves A₂.leaves := hedge.2
    have hA₁_pos : (0 : ℝ) < (A₁.leafCount : ℝ) := by exact_mod_cast A₁.leafCount_pos
    have hA₂_pos : (0 : ℝ) < (A₂.leafCount : ℝ) := by exact_mod_cast A₂.leafCount_pos
    have hA_ge_one : (0 : ℝ) ≤ ((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1 := by
      have := A₁.leafCount_pos
      have := A₂.leafCount_pos
      have : (1 : ℝ) ≤ ((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) := by exact_mod_cast by omega
      linarith
    have hm1 :
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₁.leafCount : ℝ)) *
          ((A₁.leafCount : ℝ) * cutWeight w A₂.leaves B.leaves) ≤
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₁.leafCount : ℝ)) *
          ((B.leafCount : ℝ) * cutWeight w A₁.leaves A₂.leaves) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hm2 :
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₂.leafCount : ℝ)) *
          ((A₂.leafCount : ℝ) * cutWeight w A₁.leaves B.leaves) ≤
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₂.leafCount : ℝ)) *
          ((B.leafCount : ℝ) * cutWeight w A₁.leaves A₂.leaves) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hl1 :
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₁.leafCount : ℝ)) *
          ((A₁.leafCount : ℝ) * cutWeight w A₂.leaves B.leaves) =
        (((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) * cutWeight w A₂.leaves B.leaves := by
      field_simp [hA₁_pos.ne']
    have hl2 :
        ((((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) / (A₂.leafCount : ℝ)) *
          ((A₂.leafCount : ℝ) * cutWeight w A₁.leaves B.leaves) =
        (((A₁.leafCount + A₂.leafCount : ℕ) : ℝ) - 1) * cutWeight w A₁.leaves B.leaves := by
      field_simp [hA₂_pos.ne']
    rw [UnorderedBTree.leaves_node, cutWeight_union_left w hA₁A₂ B.leaves,
      UnorderedBTree.leafCount_node]
    linarith

/-- Equation (4) (`eqn:thm`, `main.tex:424`): for any unique-leaf tree `t` satisfying
`LocalEdgeCondition`, `2 * rev(t) + 2 * s(t) ≥ cost(t)`. -/
theorem two_mul_treeMergeRev_add_two_mul_pairWeight_ge_cost {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {t : UnorderedBTree (Fin n)} (hu : t.IsUniqueLeaf)
    (hloc : LocalEdgeCondition w t) :
    2 * treeMergeRev w t.leafCount t + 2 * pairWeight w t.leaves ≥ treeMergeCost w t := by
  induction t using UnorderedBTree.inductionOn with
  | leaf a => simp
  | node A B ihA ihB =>
    obtain ⟨hAu, hBu, hAB_disj⟩ := UnorderedBTree.isUniqueLeaf_node_iff.mp hu
    have hAloc : LocalEdgeCondition w A := hloc.of_subtree (.left (.refl _))
    have hBloc : LocalEdgeCondition w B := hloc.of_subtree (.right (.refl _))
    have hA_ih := ihA hAu hAloc
    have hB_ih := ihB hBu hBloc
    have hBAu : (UnorderedBTree.node B A).IsUniqueLeaf := by rwa [UnorderedBTree.node_comm]
    have hBAloc : LocalEdgeCondition w (.node B A) := by rwa [UnorderedBTree.node_comm]
    have hrA := revIncrease_child_ge hw hu hloc
    have hrB := revIncrease_child_ge hw hBAu hBAloc
    rw [cutWeight_symm hw B.leaves A.leaves] at hrB
    have hrevA :
        treeMergeRev w (A.leafCount + B.leafCount) A =
          treeMergeRev w A.leafCount A + revIncrease w B.leafCount A := by
      simp only [revIncrease]; ring
    have hrevB :
        treeMergeRev w (A.leafCount + B.leafCount) B =
          treeMergeRev w B.leafCount B + revIncrease w A.leafCount B := by
      rw [Nat.add_comm A.leafCount B.leafCount]
      simp only [revIncrease]; ring
    rw [UnorderedBTree.leafCount_node, UnorderedBTree.leaves_node, pairWeight_union hw hAB_disj,
      treeMergeCost_node hw, treeMergeRev_node hw, hrevA, hrevB]
    have hmerge0 :
        (((A.leafCount + B.leafCount : ℕ) : ℝ) - (A.leafCount : ℝ) - (B.leafCount : ℝ)) *
          cutWeight w A.leaves B.leaves = 0 := by
      push_cast; ring
    have hcast : ((A.leafCount + B.leafCount : ℕ) : ℝ) = (A.leafCount : ℝ) + (B.leafCount : ℝ) := by
      push_cast; rfl
    rw [hmerge0, hcast]
    linarith

/-- Main Theorem (`main.tex:415-417`):
Let `T` be a locally optimal HC tree of order `n` for a symmetric similarity function
`w : Fin n → Fin n → ℝ` (in particular, any symmetric `w : [n] × [n] → ℝ≥0`). Then
`rev(T) ≥ ((n - 2) / 3) * ∑_{i < j} w(i, j)`. -/
theorem locallyOptimal_mwRevenue_ge {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i j = w j i) {T : HCTree n} (hopt : IsLocallyOptimal w T) :
    mwRevenue w T ≥ ((n : ℝ) - 2) / 3 * totalWeight w := by
  have hloc : LocalEdgeCondition w T.toUnorderedBTree := (isLocallyOptimal_iff hw T).mp hopt
  have hineq := two_mul_treeMergeRev_add_two_mul_pairWeight_ge_cost hw T.isUniqueLeaf hloc
  rw [T.leafCount_eq, T.leaves_eq_univ, ← mwRevenue_eq_treeMergeRev hw T,
    ← dasguptaCost_eq_treeMergeCost hw T, ← totalWeight_eq_pairWeight_univ] at hineq
  have hfact := dasguptaCost_add_mwRevenue w T
  linarith

end Papers.arxiv_2405_15983
