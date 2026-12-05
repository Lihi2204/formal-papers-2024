module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.SortedTree

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level Segment Trees for `appears` and `inClass` Queries

This module formalizes the orthogonal range searching data structures of Section 3.1 and
Section 3.2 of Bringmann, Larsen, Nusser, Rotenberg, and Wang (*"Approximating Klee's Measure
Problem and a Lower Bound for Union Volume Estimation"*, `arXiv:2410.00996`,
`main-arxiv.tex:412-423, 492-502`).

## Main definitions

* `Papers.arxiv_2410_00996.MultiLevelSegTree`: `k`-dimensional multi-level segment tree over
  closed boxes in `EReal^k` with explicit build and query step counts.
* `Papers.arxiv_2410_00996.AppearsDS`: data structure answering `appears(x, i)` queries
  (`x ∈ O_i ∪ ⋯ ∪ O_n`, Lemma 1, `main-arxiv.tex:414-423`).
* `Papers.arxiv_2410_00996.InClassDS`: data structure answering `inClass(x, t)` queries
  (`x ∈ U_t`, Lemma 4, `main-arxiv.tex:493-502`).

## Main results

* `Papers.arxiv_2410_00996.lem_appears`: Lemma 1 (`main-arxiv.tex:414-417`),
  `O_d(n log^{d+1} n)` build time and `O_d(log^{d+1} n)` query time.
* `Papers.arxiv_2410_00996.lem_in_class`: Lemma 4 (`main-arxiv.tex:493-496`),
  `O_d(n log^{d+1} n)` build time and `O_d(log^{d+1} n)` query time.
-/

public section

namespace Papers.arxiv_2410_00996

open Finset
open scoped BigOperators

/-! ### Multi-level segment tree (`MultiLevelSegTree k`) -/

/-- A 1D segment tree whose canonical node sets each store a nested `Sub` structure. -/
inductive SegNode (Sub : Type) : Type
  | empty : SegNode Sub
  | branch (lo hi : ℕ) (sub : Option Sub) (left right : SegNode Sub) : SegNode Sub

/-- A `k`-dimensional multi-level segment tree over boxes in `EReal^k`
(Berg–Cheong–van Kreveld–Overmars §10.4, cited in `main-arxiv.tex:422`). -/
@[expose]
def MultiLevelSegTree : ℕ → Type
  | 0 => Bool
  | k + 1 => SortedTree × SegNode (MultiLevelSegTree k)

private structure IndexedItem (k : ℕ) where
  lo : ℕ
  hi : ℕ
  tailBox : ERealBox k

private def visitPot (fuel lo hi a b : ℕ) : ℕ :=
  if a ≤ lo ∧ hi ≤ b then 3
  else if a ≤ lo ∨ hi ≤ b then 6 * fuel + 3
  else 12 * fuel + 6

private def canonPot (fuel lo hi a b : ℕ) : ℕ :=
  if a ≤ lo ∧ hi ≤ b then 1
  else if a ≤ lo ∨ hi ≤ b then fuel + 1
  else 2 * fuel + 2

private theorem visitPot_le (fuel lo hi a b : ℕ) :
    visitPot fuel lo hi a b ≤ 12 * fuel + 6 := by
  unfold visitPot; split_ifs <;> omega

private theorem canonPot_le (fuel lo hi a b : ℕ) :
    canonPot fuel lo hi a b ≤ 2 * fuel + 2 := by
  unfold canonPot; split_ifs <;> omega

/-- Build a 1D segment tree over elementary index range `[lo, hi]` with recursive budget `fuel`.
Returns `(tree, structuralSteps, subSteps)`. -/
private def buildSegNode {Sub : Type} {k : ℕ}
    (buildSub : List (ERealBox k) → Sub × ℕ) :
    ℕ → ℕ → ℕ → List (IndexedItem k) → SegNode Sub × ℕ × ℕ
  | _, _, _, [] => (.empty, 1, 0)
  | 0, lo, hi, items =>
      let subRes := buildSub (items.map IndexedItem.tailBox)
      (.branch lo hi (some subRes.1) .empty .empty, items.length + 1, subRes.2)
  | fuel + 1, lo, hi, items =>
      if hi ≤ lo then
        let subRes := buildSub (items.map IndexedItem.tailBox)
        (.branch lo hi (some subRes.1) .empty .empty, items.length + 1, subRes.2)
      else
        let mid := (lo + hi) / 2
        let canon := items.filter fun it ↦ it.lo ≤ lo ∧ hi ≤ it.hi
        let rest := items.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)
        let leftItems := rest.filter fun it ↦ it.lo ≤ mid
        let rightItems := rest.filter fun it ↦ mid + 1 ≤ it.hi
        let subPair : Option Sub × ℕ :=
          if canon.isEmpty then (none, 0)
          else
            let r := buildSub (canon.map IndexedItem.tailBox)
            (some r.1, r.2)
        let resL := buildSegNode buildSub fuel lo mid leftItems
        let resR := buildSegNode buildSub fuel (mid + 1) hi rightItems
        (.branch lo hi subPair.1 resL.1 resR.1,
          items.length + 1 + resL.2.1 + resR.2.1,
          subPair.2 + resL.2.2 + resR.2.2)

/-- Query a 1D segment tree at index `idx`, calling `querySub` along the root-to-leaf path. -/
private def querySegNode {Sub : Type}
    (querySub : Sub → Bool × ℕ) : SegNode Sub → ℕ → Bool × ℕ
  | .empty, _ => (false, 1)
  | .branch lo hi sub left right, idx =>
      if idx < lo ∨ hi < idx then (false, 1)
      else
        let subRes : Bool × ℕ := match sub with
          | none => (false, 0)
          | some s => querySub s
        if subRes.1 then (true, subRes.2 + 1)
        else if hi ≤ lo then (false, subRes.2 + 1)
        else
          let mid := (lo + hi) / 2
          if idx ≤ mid then
            let r := querySegNode querySub left idx
            (r.1, subRes.2 + r.2 + 1)
          else
            let r := querySegNode querySub right idx
            (r.1, subRes.2 + r.2 + 1)

private abbrev segCanon {k : ℕ} (lo hi : ℕ) (items : List (IndexedItem k)) : List (IndexedItem k) :=
  items.filter fun it ↦ it.lo ≤ lo ∧ hi ≤ it.hi

private abbrev segRest {k : ℕ} (lo hi : ℕ) (items : List (IndexedItem k)) : List (IndexedItem k) :=
  items.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)

private abbrev segLeft {k : ℕ} (lo hi : ℕ) (items : List (IndexedItem k)) : List (IndexedItem k) :=
  (segRest lo hi items).filter fun it ↦ it.lo ≤ (lo + hi) / 2

private abbrev segRight {k : ℕ} (lo hi : ℕ) (items : List (IndexedItem k)) : List (IndexedItem k) :=
  (segRest lo hi items).filter fun it ↦ (lo + hi) / 2 + 1 ≤ it.hi

private lemma leftItems_cover {k : ℕ} {lo hi mid : ℕ} {items : List (IndexedItem k)}
    (hcover : ∀ it ∈ items, it.lo ≤ hi ∧ lo ≤ it.hi) :
    ∀ it ∈ (items.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter fun it ↦ it.lo ≤ mid,
      it.lo ≤ mid ∧ lo ≤ it.hi := fun it hit ↦ by
  have h1 := List.mem_filter.mp hit
  exact ⟨of_decide_eq_true h1.2, (hcover it (List.mem_filter.mp h1.1).1).2⟩

private lemma rightItems_cover {k : ℕ} {lo hi mid : ℕ} {items : List (IndexedItem k)}
    (hcover : ∀ it ∈ items, it.lo ≤ hi ∧ lo ≤ it.hi) :
    ∀ it ∈ (items.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter fun it ↦ mid + 1 ≤ it.hi,
      it.lo ≤ hi ∧ mid + 1 ≤ it.hi := fun it hit ↦ by
  have h1 := List.mem_filter.mp hit
  exact ⟨(hcover it (List.mem_filter.mp h1.1).1).1, of_decide_eq_true h1.2⟩

private theorem buildSegNode_structSteps {Sub : Type} {k : ℕ}
    (buildSub : List (ERealBox k) → Sub × ℕ)
    (fuel lo hi : ℕ) (items : List (IndexedItem k))
    (hcover : ∀ it ∈ items, it.lo ≤ hi ∧ lo ≤ it.hi) :
    (buildSegNode buildSub fuel lo hi items).2.1 ≤
      1 + (items.map fun it ↦ visitPot fuel lo hi it.lo it.hi).sum := by
  have hge_any : ∀ (f lo' hi' : ℕ) (l : List (IndexedItem k)),
      l.length ≤ (l.map fun it ↦ visitPot f lo' hi' it.lo it.hi).sum := by
    intro f lo' hi' l
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h3 : 3 ≤ visitPot f lo' hi' x.lo x.hi := by unfold visitPot; split_ifs <;> omega
        omega
  induction fuel generalizing lo hi items with
  | zero =>
      cases items with
      | nil => simp [buildSegNode]
      | cons a t =>
          have h := hge_any 0 lo hi (a :: t)
          simp only [buildSegNode]; omega
  | succ f ih =>
      cases items with
      | nil => simp [buildSegNode]
      | cons a t =>
          simp only [buildSegNode]
          by_cases hle : hi ≤ lo
          · simp only [hle, ↓reduceIte]
            have h := hge_any (f + 1) lo hi (a :: t); omega
          · simp only [hle, ↓reduceIte]
            let items' := a :: t
            let mid := (lo + hi) / 2
            let rest := items'.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)
            let leftItems := rest.filter fun it ↦ it.lo ≤ mid
            let rightItems := rest.filter fun it ↦ mid + 1 ≤ it.hi
            have hLcov := leftItems_cover (mid := mid) hcover
            have hRcov := rightItems_cover (mid := mid) hcover
            have ihL := ih lo mid leftItems hLcov
            have ihR := ih (mid + 1) hi rightItems hRcov
            have hstep : ∀ l : List (IndexedItem k),
                (∀ it ∈ l, it.lo ≤ hi ∧ lo ≤ it.hi) →
                3 * l.length +
                  (((l.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter
                      fun it ↦ it.lo ≤ mid).map fun it ↦ visitPot f lo mid it.lo it.hi).sum +
                  (((l.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter
                      fun it ↦ mid + 1 ≤ it.hi).map
                      fun it ↦ visitPot f (mid + 1) hi it.lo it.hi).sum ≤
                  (l.map fun it ↦ visitPot (f + 1) lo hi it.lo it.hi).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ihx =>
                  have hx := hl x List.mem_cons_self
                  have ihxs := ihx fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
                  have h1 : 3 +
                      (if ¬ (x.lo ≤ lo ∧ hi ≤ x.hi) ∧ x.lo ≤ mid then
                        visitPot f lo mid x.lo x.hi else 0) +
                      (if ¬ (x.lo ≤ lo ∧ hi ≤ x.hi) ∧ mid + 1 ≤ x.hi then
                        visitPot f (mid + 1) hi x.lo x.hi else 0) ≤
                      visitPot (f + 1) lo hi x.lo x.hi := by
                    unfold visitPot; split_ifs <;> omega
                  simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons]
                  by_cases hcov : x.lo ≤ lo ∧ hi ≤ x.hi
                  · have hdec : decide (¬ (x.lo ≤ lo ∧ hi ≤ x.hi)) = false := by
                      simp [hcov]
                    have h1' : 3 ≤ visitPot (f + 1) lo hi x.lo x.hi := by
                      simpa [hcov] using h1
                    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
                    omega
                  · have hdec : decide (¬ (x.lo ≤ lo ∧ hi ≤ x.hi)) = true := by
                      simp [hcov]
                    simp only [hdec, ↓reduceIte, List.filter_cons]
                    by_cases hL : x.lo ≤ mid <;> by_cases hR : mid + 1 ≤ x.hi
                    · have h1' : 3 + visitPot f lo mid x.lo x.hi +
                          visitPot f (mid + 1) hi x.lo x.hi ≤
                          visitPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_true hL, decide_eq_true hR, ↓reduceIte, List.map_cons,
                        List.sum_cons]
                      omega
                    · have h1' : 3 + visitPot f lo mid x.lo x.hi ≤
                          visitPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_true hL, decide_eq_false hR, Bool.false_eq_true,
                        ↓reduceIte, List.map_cons, List.sum_cons]
                      omega
                    · have h1' : 3 + visitPot f (mid + 1) hi x.lo x.hi ≤
                          visitPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_false hL, decide_eq_true hR, Bool.false_eq_true,
                        ↓reduceIte, List.map_cons, List.sum_cons]
                      omega
                    · have h1' : 3 ≤ visitPot (f + 1) lo hi x.lo x.hi := by
                        simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_false hL, decide_eq_false hR, Bool.false_eq_true,
                        ↓reduceIte]
                      omega
            have hmain := hstep items' hcover
            have hpos : 1 ≤ items'.length := by simp [items']
            dsimp only [items', mid, rest, leftItems, rightItems] at ihL ihR hmain hpos ⊢
            omega

private theorem buildSegNode_subSteps_le {Sub : Type} {k : ℕ}
    (buildSub : List (ERealBox k) → Sub × ℕ) (m M : ℕ)
    (hsub : ∀ l : List (ERealBox k), l ≠ [] → l.length ≤ m → (buildSub l).2 ≤ M * l.length)
    (fuel lo hi : ℕ) (items : List (IndexedItem k))
    (hlen : items.length ≤ m)
    (hcover : ∀ it ∈ items, it.lo ≤ hi ∧ lo ≤ it.hi) :
    (buildSegNode buildSub fuel lo hi items).2.2 ≤
      M * (items.map fun it ↦ canonPot fuel lo hi it.lo it.hi).sum := by
  have hge_any : ∀ (f lo' hi' : ℕ) (l : List (IndexedItem k)),
      l.length ≤ (l.map fun it ↦ canonPot f lo' hi' it.lo it.hi).sum := by
    intro f lo' hi' l
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 : 1 ≤ canonPot f lo' hi' x.lo x.hi := by unfold canonPot; split_ifs <;> omega
        omega
  induction fuel generalizing lo hi items with
  | zero =>
      cases items with
      | nil => simp [buildSegNode]
      | cons a t =>
          simp only [buildSegNode]
          have hs := hsub ((a :: t).map IndexedItem.tailBox) (by simp)
            (by simpa [List.length_map] using hlen)
          rw [List.length_map] at hs
          exact hs.trans (Nat.mul_le_mul_left M (hge_any 0 lo hi (a :: t)))
  | succ f ih =>
      cases items with
      | nil => simp [buildSegNode]
      | cons a t =>
          simp only [buildSegNode]
          by_cases hle : hi ≤ lo
          · simp only [hle, ↓reduceIte]
            have hs := hsub ((a :: t).map IndexedItem.tailBox) (by simp)
              (by simpa [List.length_map] using hlen)
            rw [List.length_map] at hs
            exact hs.trans (Nat.mul_le_mul_left M (hge_any (f + 1) lo hi (a :: t)))
          · simp only [hle, ↓reduceIte]
            let mid := (lo + hi) / 2
            let canon := segCanon lo hi (a :: t)
            let leftItems := segLeft lo hi (a :: t)
            let rightItems := segRight lo hi (a :: t)
            have hLlen : leftItems.length ≤ m :=
              ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans hlen
            have hRlen : rightItems.length ≤ m :=
              ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans hlen
            have hClen : canon.length ≤ m := (List.length_filter_le _ _).trans hlen
            have hLcov := leftItems_cover (mid := mid) hcover
            have hRcov := rightItems_cover (mid := mid) hcover
            have ihL := ih lo mid leftItems hLlen hLcov
            have ihR := ih (mid + 1) hi rightItems hRlen hRcov
            have hsubPair : (if canon.isEmpty = true then ((none : Option Sub), 0)
                else let r := buildSub (canon.map IndexedItem.tailBox); (some r.1, r.2)).2 ≤
                M * canon.length := by
              by_cases he : canon.isEmpty = true
              · simp [he]
              · simp only [he]
                have hne : canon.map IndexedItem.tailBox ≠ [] := fun hnil ↦ by
                  have : canon = [] := List.map_eq_nil_iff.mp hnil
                  simp [this] at he
                simpa [List.length_map] using
                  hsub _ hne (by simpa [List.length_map] using hClen)
            have hpot : ∀ l : List (IndexedItem k),
                (∀ it ∈ l, it.lo ≤ hi ∧ lo ≤ it.hi) →
                (l.filter fun it ↦ it.lo ≤ lo ∧ hi ≤ it.hi).length +
                  (((l.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter
                      fun it ↦ it.lo ≤ mid).map fun it ↦ canonPot f lo mid it.lo it.hi).sum +
                  (((l.filter fun it ↦ ¬ (it.lo ≤ lo ∧ hi ≤ it.hi)).filter
                      fun it ↦ mid + 1 ≤ it.hi).map
                      fun it ↦ canonPot f (mid + 1) hi it.lo it.hi).sum ≤
                  (l.map fun it ↦ canonPot (f + 1) lo hi it.lo it.hi).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ihx =>
                  have hx := hl x List.mem_cons_self
                  have ihxs := ihx fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
                  have h1 : (if x.lo ≤ lo ∧ hi ≤ x.hi then 1 else 0) +
                      (if ¬ (x.lo ≤ lo ∧ hi ≤ x.hi) ∧ x.lo ≤ mid then
                        canonPot f lo mid x.lo x.hi else 0) +
                      (if ¬ (x.lo ≤ lo ∧ hi ≤ x.hi) ∧ mid + 1 ≤ x.hi then
                        canonPot f (mid + 1) hi x.lo x.hi else 0) ≤
                      canonPot (f + 1) lo hi x.lo x.hi := by
                    unfold canonPot; split_ifs <;> omega
                  simp only [List.filter_cons, List.map_cons, List.sum_cons]
                  by_cases hcov : x.lo ≤ lo ∧ hi ≤ x.hi
                  · have hd1 : decide (x.lo ≤ lo ∧ hi ≤ x.hi) = true := by simp [hcov]
                    have hd2 : decide (¬ (x.lo ≤ lo ∧ hi ≤ x.hi)) = false := by simp [hcov]
                    have h1' : 1 ≤ canonPot (f + 1) lo hi x.lo x.hi := by simpa [hcov] using h1
                    simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                  · have hd1 : decide (x.lo ≤ lo ∧ hi ≤ x.hi) = false := by simp [hcov]
                    have hd2 : decide (¬ (x.lo ≤ lo ∧ hi ≤ x.hi)) = true := by simp [hcov]
                    simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                    by_cases hL : x.lo ≤ mid <;> by_cases hR : mid + 1 ≤ x.hi
                    · have h1' : canonPot f lo mid x.lo x.hi +
                          canonPot f (mid + 1) hi x.lo x.hi ≤
                          canonPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_true hL, decide_eq_true hR, ↓reduceIte, List.map_cons,
                        List.sum_cons]
                      omega
                    · have h1' : canonPot f lo mid x.lo x.hi ≤
                          canonPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_true hL, decide_eq_false hR, Bool.false_eq_true,
                        ↓reduceIte, List.map_cons, List.sum_cons]
                      omega
                    · have h1' : canonPot f (mid + 1) hi x.lo x.hi ≤
                          canonPot (f + 1) lo hi x.lo x.hi := by simpa [hcov, hL, hR] using h1
                      simp only [decide_eq_false hL, decide_eq_true hR, Bool.false_eq_true,
                        ↓reduceIte, List.map_cons, List.sum_cons]
                      omega
                    · simp only [decide_eq_false hL, decide_eq_false hR, Bool.false_eq_true,
                        ↓reduceIte]
                      omega
            have hcomb : M * canon.length +
                M * (leftItems.map fun it ↦ canonPot f lo mid it.lo it.hi).sum +
                M * (rightItems.map fun it ↦ canonPot f (mid + 1) hi it.lo it.hi).sum =
                M * (canon.length +
                  (leftItems.map fun it ↦ canonPot f lo mid it.lo it.hi).sum +
                  (rightItems.map fun it ↦ canonPot f (mid + 1) hi it.lo it.hi).sum) := by ring
            have hle_mul := Nat.mul_le_mul_left M (hpot (a :: t) hcover)
            dsimp only [mid, canon, leftItems, rightItems, segCanon, segRest, segLeft,
              segRight] at ihL ihR hsubPair hcomb hle_mul ⊢
            omega

private theorem querySegNode_steps_le {Sub : Type} {k : ℕ}
    (buildSub : List (ERealBox k) → Sub × ℕ)
    (querySub : Sub → Bool × ℕ) (m Q : ℕ)
    (hQ : ∀ l : List (ERealBox k), l.length ≤ m → (querySub (buildSub l).1).2 ≤ Q)
    (fuel lo hi : ℕ) (items : List (IndexedItem k)) (hlen : items.length ≤ m) (idx : ℕ) :
    (querySegNode querySub (buildSegNode buildSub fuel lo hi items).1 idx).2 ≤
      (fuel + 1) * (Q + 1) + 1 := by
  induction fuel generalizing lo hi items with
  | zero =>
      cases items with
      | nil =>
          simp only [buildSegNode, querySegNode]; omega
      | cons a t =>
          have hq := hQ ((a :: t).map IndexedItem.tailBox) (by simpa [List.length_map] using hlen)
          simp only [buildSegNode, querySegNode]
          have hmul : (0 + 1) * (Q + 1) + 1 = Q + 2 := by ring
          rw [hmul]
          by_cases h1 : idx < lo ∨ hi < idx
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (querySub (buildSub ((a :: t).map IndexedItem.tailBox)).1).1 = true
            · simp only [h2, ↓reduceIte]; omega
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : hi ≤ lo
              · simp only [h3, ↓reduceIte]; omega
              · simp only [h3, ↓reduceIte]
                by_cases h4 : idx ≤ (lo + hi) / 2
                · simp only [h4, ↓reduceIte]; omega
                · simp only [h4, ↓reduceIte]; omega
  | succ f ih =>
      have hQ1 : Q + 1 ≤ (f + 1 + 1) * (Q + 1) + 1 := by
        have := Nat.le_mul_of_pos_left (Q + 1) (show 0 < f + 1 + 1 by omega)
        omega
      cases items with
      | nil =>
          simp only [buildSegNode, querySegNode]; omega
      | cons a t =>
          simp only [buildSegNode]
          by_cases hle : hi ≤ lo
          · simp only [hle, ↓reduceIte]
            have hq := hQ ((a :: t).map IndexedItem.tailBox) (by simpa [List.length_map] using hlen)
            simp only [querySegNode]
            by_cases h1 : idx < lo ∨ hi < idx
            · simp only [h1, ↓reduceIte]; omega
            · simp only [h1, ↓reduceIte]
              by_cases h2 : (querySub (buildSub ((a :: t).map IndexedItem.tailBox)).1).1 = true
              · simp only [h2, ↓reduceIte]; omega
              · simp only [h2, Bool.false_eq_true, hle, ↓reduceIte]; omega
          · simp only [hle, ↓reduceIte]
            let mid := (lo + hi) / 2
            let canon := segCanon lo hi (a :: t)
            let leftItems := segLeft lo hi (a :: t)
            let rightItems := segRight lo hi (a :: t)
            have hLlen : leftItems.length ≤ m :=
              ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans hlen
            have hRlen : rightItems.length ≤ m :=
              ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans hlen
            have hClen : canon.length ≤ m := (List.length_filter_le _ _).trans hlen
            let subPair : Option Sub × ℕ :=
              if canon.isEmpty then (none, 0)
              else let r := buildSub (canon.map IndexedItem.tailBox); (some r.1, r.2)
            have hsubB :
                (match subPair.1 with | none => (false, 0) | some s => querySub s).2 ≤ Q := by
              dsimp only [subPair]
              by_cases he : canon.isEmpty = true
              · simp [he]
              · simp only [he, Bool.false_eq_true, ↓reduceIte]
                exact hQ _ (by simpa [List.length_map] using hClen)
            have hstep_eq : (f + 1 + 1) * (Q + 1) + 1 = Q + ((f + 1) * (Q + 1) + 1) + 1 := by ring
            have ihL := ih lo mid leftItems hLlen
            have ihR := ih (mid + 1) hi rightItems hRlen
            change (querySegNode querySub
                (.branch lo hi subPair.1
                  (buildSegNode buildSub f lo mid leftItems).1
                  (buildSegNode buildSub f (mid + 1) hi rightItems).1) idx).2 ≤
              (f + 1 + 1) * (Q + 1) + 1
            simp only [querySegNode]
            by_cases h1 : idx < lo ∨ hi < idx
            · simp only [h1, ↓reduceIte]; omega
            · simp only [h1, ↓reduceIte]
              by_cases h2 : (match subPair.1 with | none => (false, 0) | some s => querySub s).1 =
                true
              · simp only [h2, ↓reduceIte]; omega
              · simp only [h2, Bool.false_eq_true, hle, ↓reduceIte]
                by_cases h4 : idx ≤ (lo + hi) / 2
                · simp only [h4, ↓reduceIte]; omega
                · simp only [h4, ↓reduceIte]; omega

private theorem querySegNode_correct {Sub : Type} {k : ℕ}
    (buildSub : List (ERealBox k) → Sub × ℕ)
    (querySub : Sub → Bool × ℕ) (P : ERealBox k → Prop)
    (hsub : ∀ l : List (ERealBox k),
      (querySub (buildSub l).1).1 = true ↔ ∃ B ∈ l, P B)
    (fuel lo hi : ℕ) (hfuel : hi - lo < 2 ^ fuel)
    (items : List (IndexedItem k))
    (hcover : ∀ it ∈ items, it.lo ≤ hi ∧ lo ≤ it.hi)
    (idx : ℕ) (hidx : lo ≤ idx ∧ idx ≤ hi) :
    (querySegNode querySub (buildSegNode buildSub fuel lo hi items).1 idx).1 = true ↔
      ∃ it ∈ items, it.lo ≤ idx ∧ idx ≤ it.hi ∧ P it.tailBox := by
  induction fuel generalizing lo hi items with
  | zero =>
      have hlohi : lo = hi := by simp at hfuel; omega
      cases items with
      | nil => simp [buildSegNode, querySegNode]
      | cons a t =>
          simp only [buildSegNode, querySegNode]
          have hnotout : ¬ (idx < lo ∨ hi < idx) := by omega
          simp only [hnotout, ↓reduceIte]
          have hst := hsub ((a :: t).map IndexedItem.tailBox)
          by_cases hfound : (querySub (buildSub ((a :: t).map IndexedItem.tailBox)).1).1 = true
          · simp only [hfound, ↓reduceIte, true_iff]
            rcases hst.mp hfound with ⟨B, hB, hPB⟩
            rcases List.mem_map.mp hB with ⟨it, hit, rfl⟩
            have hc := hcover it hit
            exact ⟨it, hit, by omega, by omega, hPB⟩
          · have hle : hi ≤ lo := by omega
            simp only [hfound, hle, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
            intro it hit _ _ hPit
            exact hfound (hst.mpr ⟨it.tailBox, List.mem_map_of_mem hit, hPit⟩)
  | succ f ih =>
      cases items with
      | nil => simp [buildSegNode, querySegNode]
      | cons a t =>
          simp only [buildSegNode]
          by_cases hle : hi ≤ lo
          · simp only [hle, ↓reduceIte, querySegNode]
            have hnotout : ¬ (idx < lo ∨ hi < idx) := by omega
            simp only [hnotout, ↓reduceIte]
            have hst := hsub ((a :: t).map IndexedItem.tailBox)
            by_cases hfound : (querySub (buildSub ((a :: t).map IndexedItem.tailBox)).1).1 = true
            · simp only [hfound, ↓reduceIte, true_iff]
              rcases hst.mp hfound with ⟨B, hB, hPB⟩
              rcases List.mem_map.mp hB with ⟨it, hit, rfl⟩
              have hc := hcover it hit
              exact ⟨it, hit, by omega, by omega, hPB⟩
            · simp only [hfound, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists,
                not_and]
              intro it hit _ _ hPit
              exact hfound (hst.mpr ⟨it.tailBox, List.mem_map_of_mem hit, hPit⟩)
          · simp only [hle, ↓reduceIte]
            let mid := (lo + hi) / 2
            let canon := segCanon lo hi (a :: t)
            let leftItems := segLeft lo hi (a :: t)
            let rightItems := segRight lo hi (a :: t)
            have hnotout : ¬ (idx < lo ∨ hi < idx) := by omega
            have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
            have hLcov := leftItems_cover (mid := mid) hcover
            have hRcov := rightItems_cover (mid := mid) hcover
            let subPair : Option Sub × ℕ :=
              if canon.isEmpty then (none, 0)
              else let r := buildSub (canon.map IndexedItem.tailBox); (some r.1, r.2)
            have hcanon_iff :
                (match subPair.1 with | none => (false, 0) | some s => querySub s).1 = true ↔
                ∃ it ∈ canon, P it.tailBox := by
              dsimp only [subPair]
              by_cases he : canon.isEmpty = true
              · have hnil : canon = [] := List.isEmpty_iff.mp he
                simp [hnil]
              · simp only [he, Bool.false_eq_true, ↓reduceIte, hsub]
                constructor
                · rintro ⟨B, hB, hPB⟩
                  rcases List.mem_map.mp hB with ⟨it, hit, rfl⟩
                  exact ⟨it, hit, hPB⟩
                · rintro ⟨it, hit, hPit⟩
                  exact ⟨it.tailBox, List.mem_map_of_mem hit, hPit⟩
            change (querySegNode querySub
                (.branch lo hi subPair.1
                  (buildSegNode buildSub f lo mid leftItems).1
                  (buildSegNode buildSub f (mid + 1) hi rightItems).1) idx).1 = true ↔ _
            simp only [querySegNode, hnotout, hle, ↓reduceIte]
            by_cases hC :
                (match subPair.1 with | none => (false, 0) | some s => querySub s).1 = true
            · simp only [hC, ↓reduceIte, true_iff]
              rcases hcanon_iff.mp hC with ⟨it, hit, hPit⟩
              have hf := List.mem_filter.mp hit
              have hcov := of_decide_eq_true hf.2
              exact ⟨it, hf.1, hcov.1.trans hidx.1, hidx.2.trans hcov.2, hPit⟩
            · simp only [hC, Bool.false_eq_true, ↓reduceIte]
              have hnoC : ¬ ∃ it ∈ canon, P it.tailBox := fun h ↦ hC (hcanon_iff.mpr h)
              by_cases hside : idx ≤ (lo + hi) / 2
              · simp only [hside, ↓reduceIte]
                rw [ih lo mid (by omega) leftItems hLcov ⟨hidx.1, hside⟩]
                constructor
                · rintro ⟨it, hit, h1, h2, hP⟩
                  exact ⟨it, (List.mem_filter.mp (List.mem_filter.mp hit).1).1, h1, h2, hP⟩
                · rintro ⟨it, hit, h1, h2, hP⟩
                  by_cases hcov : it.lo ≤ lo ∧ hi ≤ it.hi
                  · exact (hnoC ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true hcov⟩, hP⟩).elim
                  · refine ⟨it, List.mem_filter.mpr
                      ⟨List.mem_filter.mpr ⟨hit, decide_eq_true hcov⟩,
                        decide_eq_true (h1.trans hside)⟩, h1, h2, hP⟩
              · simp only [hside, ↓reduceIte]
                have hgt : mid + 1 ≤ idx := by dsimp only [mid]; omega
                rw [ih (mid + 1) hi (by omega) rightItems hRcov ⟨hgt, hidx.2⟩]
                constructor
                · rintro ⟨it, hit, h1, h2, hP⟩
                  exact ⟨it, (List.mem_filter.mp (List.mem_filter.mp hit).1).1, h1, h2, hP⟩
                · rintro ⟨it, hit, h1, h2, hP⟩
                  by_cases hcov : it.lo ≤ lo ∧ hi ≤ it.hi
                  · exact (hnoC ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true hcov⟩, hP⟩).elim
                  · refine ⟨it, List.mem_filter.mpr
                      ⟨List.mem_filter.mpr ⟨hit, decide_eq_true hcov⟩,
                        decide_eq_true (hgt.trans h2)⟩, h1, h2, hP⟩

/-- Build a `k`-dimensional multi-level segment tree over `boxes`, returning
`(tree, buildSteps)`. -/
noncomputable def buildMLST : (k : ℕ) → List (ERealBox k) → MultiLevelSegTree k × ℕ
  | 0, boxes => (!boxes.isEmpty, 1)
  | _ + 1, [] => ((.empty, .empty), 1)
  | k + 1, B0 :: Bs =>
      let boxes := B0 :: Bs
      let rawPts := boxes.flatMap fun B ↦ [B.lower 0, B.upper 0]
      let sorted := mergeSortEReal rawPts
      let coordTree := SortedTree.build sorted.1
      let mapped := boxes.map fun B ↦
        let loR := SortedTree.elemIdx coordTree.1 (B.lower 0)
        let hiR := SortedTree.elemIdx coordTree.1 (B.upper 0)
        (IndexedItem.mk loR.1 hiR.1 B.tail, loR.2 + hiR.2)
      let validItems := (mapped.map Prod.fst).filter fun it ↦ it.lo ≤ it.hi
      let mapSteps := (mapped.map Prod.snd).sum
      let maxIdx := 2 * sorted.1.length
      let fuel := Nat.clog 2 (maxIdx + 1)
      let segRes := buildSegNode (buildMLST k) fuel 0 maxIdx validItems
      ((coordTree.1, segRes.1),
        sorted.2 + coordTree.2 + mapSteps + boxes.length + segRes.2.1 + segRes.2.2)

/-- Query a `k`-dimensional multi-level segment tree at point `x ∈ EReal^k`, returning
`(isContained, querySteps)`. -/
noncomputable def queryMLST : (k : ℕ) → MultiLevelSegTree k → (Fin k → EReal) → Bool × ℕ
  | 0, nonempty, _ => (nonempty, 1)
  | k + 1, (coordTree, seg), x =>
      let idxRes := SortedTree.elemIdx coordTree (x 0)
      let qRes := querySegNode (fun sub ↦ queryMLST k sub (fun j ↦ x j.succ)) seg idxRes.1
      (qRes.1, idxRes.2 + qRes.2)

private theorem measurable_querySegNode {Sub α : Type} [MeasurableSpace α]
    (querySub : Sub → α → Bool × ℕ) (hsub : ∀ s : Sub, Measurable (querySub s))
    (node : SegNode Sub) (idx : ℕ) :
    Measurable fun a : α ↦ querySegNode (fun s ↦ querySub s a) node idx := by
  induction node with
  | empty => exact measurable_const
  | branch lo hi sub left right ihL ihR =>
      simp only [querySegNode]
      by_cases h1 : idx < lo ∨ hi < idx
      · simp only [h1, ↓reduceIte]; exact measurable_const
      · simp only [h1, ↓reduceIte]
        cases sub with
        | none =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hle : hi ≤ lo
            · simp only [hle, ↓reduceIte]; exact measurable_const
            · simp only [hle, ↓reduceIte]
              by_cases hside : idx ≤ (lo + hi) / 2
              · simp only [hside, ↓reduceIte]
                exact (Measurable.of_discrete (f := fun p : Bool × ℕ ↦ (p.1, 0 + p.2 + 1))).comp ihL
              · simp only [hside, ↓reduceIte]
                exact (Measurable.of_discrete (f := fun p : Bool × ℕ ↦ (p.1, 0 + p.2 + 1))).comp ihR
        | some s =>
            have hs : Measurable (querySub s) := hsub s
            have hcond : MeasurableSet {a : α | (querySub s a).1 = true} :=
              ((Measurable.of_discrete (f := (Prod.fst : Bool × ℕ → Bool))).comp hs)
                (MeasurableSet.singleton true)
            refine Measurable.ite hcond
              ((Measurable.of_discrete (f := fun p : Bool × ℕ ↦ (true, p.2 + 1))).comp hs) ?_
            by_cases hle : hi ≤ lo
            · simp only [hle, ↓reduceIte]
              exact (Measurable.of_discrete (f := fun p : Bool × ℕ ↦ (false, p.2 + 1))).comp hs
            · simp only [hle, ↓reduceIte]
              by_cases hside : idx ≤ (lo + hi) / 2
              · simp only [hside, ↓reduceIte]
                exact (Measurable.of_discrete (f := fun p : (Bool × ℕ) × (Bool × ℕ) ↦
                  (p.2.1, p.1.2 + p.2.2 + 1))).comp (hs.prodMk ihL)
              · simp only [hside, ↓reduceIte]
                exact (Measurable.of_discrete (f := fun p : (Bool × ℕ) × (Bool × ℕ) ↦
                  (p.2.1, p.1.2 + p.2.2 + 1))).comp (hs.prodMk ihR)

/-- `queryMLST k tree` is Borel measurable as a map `(Fin k → EReal) → Bool × ℕ`. -/
theorem measurable_queryMLST : ∀ (k : ℕ) (tree : MultiLevelSegTree k),
    Measurable (queryMLST k tree)
  | 0, _ => measurable_const
  | k + 1, (coordTree, seg) => by
      have hidx : Measurable fun x : Fin (k + 1) → EReal ↦
          SortedTree.elemIdx coordTree (x 0) :=
        (SortedTree.measurable_elemIdx coordTree).comp (measurable_pi_apply 0)
      have htail : Measurable fun (x : Fin (k + 1) → EReal) (j : Fin k) ↦ x j.succ :=
        Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
      have hseg : Measurable fun p : ℕ × (Fin (k + 1) → EReal) ↦
          querySegNode (fun sub ↦ queryMLST k sub (fun j ↦ p.2 j.succ)) seg p.1 :=
        measurable_from_prod_countable_right fun idx ↦
          measurable_querySegNode (fun sub (x : Fin (k + 1) → EReal) ↦
              queryMLST k sub (fun j ↦ x j.succ))
            (fun sub ↦ (measurable_queryMLST k sub).comp htail) seg idx
      exact (Measurable.of_discrete (f := fun p : (ℕ × ℕ) × (Bool × ℕ) ↦
        (p.2.1, p.1.2 + p.2.2))).comp
          (hidx.prodMk (hseg.comp
            (((Measurable.of_discrete (f := (Prod.fst : ℕ × ℕ → ℕ))).comp hidx).prodMk
              measurable_id)))

/-- Exactness of `queryMLST`: it returns `true` iff `x` lies in at least one input box. -/
theorem queryMLST_correct (k : ℕ) (boxes : List (ERealBox k)) (x : Fin k → EReal) :
    (queryMLST k (buildMLST k boxes).1 x).1 = true ↔ ∃ B ∈ boxes, B.mem x := by
  induction k with
  | zero =>
      simp only [buildMLST, queryMLST, Bool.not_eq_true']
      cases boxes with
      | nil => simp
      | cons B Bs =>
          simp only [List.isEmpty_cons, true_iff]
          exact ⟨B, List.mem_cons_self, ERealBox.mem_iff.mpr fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
      cases boxes with
      | nil => simp [buildMLST, queryMLST, querySegNode]
      | cons B0 Bs =>
        let boxes := B0 :: Bs
        simp only [buildMLST, queryMLST]
        let rawPts := boxes.flatMap fun B ↦ [B.lower 0, B.upper 0]
        let sorted := mergeSortEReal rawPts
        let coordTree := SortedTree.build sorted.1
        have hctList : coordTree.1.toList = sorted.1 := SortedTree.build_toList sorted.1
        have hctValid : coordTree.1.ValidSize := SortedTree.build_validSize sorted.1
        have hctPair : coordTree.1.toList.Pairwise (· ≤ ·) := by
          rw [hctList]; exact mergeSortEReal_pairwise rawPts
        have hmem_pt : ∀ B ∈ boxes,
            B.lower 0 ∈ coordTree.1.toList ∧ B.upper 0 ∈ coordTree.1.toList := by
          intro B hB
          rw [hctList]
          have hperm := mergeSortEReal_perm rawPts
          exact ⟨hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, by simp⟩),
            hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, by simp⟩)⟩
        let maxIdx := 2 * sorted.1.length
        let fuel := Nat.clog 2 (maxIdx + 1)
        have hfuel : maxIdx - 0 < 2 ^ fuel := by
          have := Nat.le_pow_clog one_lt_two (maxIdx + 1)
          dsimp only [fuel]; omega
        let mapped := boxes.map fun B ↦
          let loR := SortedTree.elemIdx coordTree.1 (B.lower 0)
          let hiR := SortedTree.elemIdx coordTree.1 (B.upper 0)
          (IndexedItem.mk loR.1 hiR.1 B.tail, loR.2 + hiR.2)
        let validItems := (mapped.map Prod.fst).filter fun it ↦ it.lo ≤ it.hi
        have hcov : ∀ it ∈ validItems, it.lo ≤ maxIdx ∧ 0 ≤ it.hi := by
          intro it hit
          rcases List.mem_map.mp (List.mem_filter.mp hit).1 with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hp with ⟨B, _, rfl⟩
          exact ⟨by simpa only [maxIdx, ← hctList] using
              SortedTree.elemIdx_le_two_mul_length hctValid hctPair (B.lower 0), Nat.zero_le _⟩
        have hidx_le : (SortedTree.elemIdx coordTree.1 (x 0)).1 ≤ maxIdx := by
          simpa only [maxIdx, ← hctList] using
            SortedTree.elemIdx_le_two_mul_length hctValid hctPair (x 0)
        rw [querySegNode_correct (buildMLST k)
          (fun sub ↦ queryMLST k sub (fun j ↦ x j.succ))
          (fun B ↦ B.mem (fun j ↦ x j.succ)) (fun l ↦ ih l (fun j ↦ x j.succ))
          fuel 0 maxIdx hfuel validItems hcov
          (SortedTree.elemIdx coordTree.1 (x 0)).1 ⟨Nat.zero_le _, hidx_le⟩]
        constructor
        · rintro ⟨it, hit, hlo, hhi, htail⟩
          rcases List.mem_map.mp (List.mem_filter.mp hit).1 with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hp with ⟨B, hB, rfl⟩
          have hpts := hmem_pt B hB
          refine ⟨B, hB, ERealBox.mem_succ_iff.mpr ⟨?_, htail⟩⟩
          exact (SortedTree.mem_Icc_iff_elemIdx hctValid hctPair hpts.1 hpts.2).mpr ⟨hlo, hhi⟩
        · rintro ⟨B, hB, hBx⟩
          have hpts := hmem_pt B hB
          rcases ERealBox.mem_succ_iff.mp hBx with ⟨h0, htail⟩
          have hidxIcc := (SortedTree.mem_Icc_iff_elemIdx hctValid hctPair hpts.1 hpts.2).mp h0
          let it : IndexedItem k :=
            ⟨(SortedTree.elemIdx coordTree.1 (B.lower 0)).1,
              (SortedTree.elemIdx coordTree.1 (B.upper 0)).1, B.tail⟩
          have hit_mem : it ∈ validItems := by
            refine List.mem_filter.mpr ⟨?_, decide_eq_true (hidxIcc.1.trans hidxIcc.2)⟩
            exact List.mem_map.mpr
              ⟨(it, (SortedTree.elemIdx coordTree.1 (B.lower 0)).2 +
                (SortedTree.elemIdx coordTree.1 (B.upper 0)).2),
               List.mem_map.mpr ⟨B, hB, rfl⟩, rfl⟩
          exact ⟨it, hit_mem, hidxIcc.1, hidxIcc.2, htail⟩

/-- Dimension-dependent constant factor for multi-level segment tree construction time. -/
def mlstBuildConst : ℕ → ℕ
  | 0 => 1
  | k + 1 => 34 + 2 * mlstBuildConst k

/-- Dimension-dependent constant factor for multi-level segment tree query time. -/
def mlstQueryConst : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 + mlstQueryConst k

private theorem mlstBuildConst_pos (k : ℕ) : 1 ≤ mlstBuildConst k := by
  cases k with
  | zero => simp [mlstBuildConst]
  | succ _ => simp [mlstBuildConst]; omega

private theorem mlstQueryConst_pos (k : ℕ) : 1 ≤ mlstQueryConst k := by
  cases k with
  | zero => simp [mlstQueryConst]
  | succ _ => simp [mlstQueryConst]; omega

private theorem list_sum_le_of_forall_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ B * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := h a List.mem_cons_self
      have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      have : B * (t.length + 1) = B * t.length + B := by ring
      omega

private theorem flatMap_pair_length {k : ℕ} (l : List (ERealBox (k + 1))) :
    (l.flatMap fun B ↦ [B.lower 0, B.upper 0]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

/-- Construction step bound for a `k`-dimensional multi-level segment tree:
`buildSteps ≤ C_k · m · (⌈log₂(4m + 1)⌉ + 1)^k + 1`. -/
theorem buildMLST_steps_le (k : ℕ) (boxes : List (ERealBox k)) :
    (buildMLST k boxes).2 ≤
      mlstBuildConst k * boxes.length * (Nat.clog 2 (4 * boxes.length + 1) + 1) ^ k + 1 := by
  induction k with
  | zero => simp [buildMLST, mlstBuildConst]
  | succ k ih =>
      cases boxes with
      | nil => simp [buildMLST]
      | cons B0 Bs =>
        let boxes := B0 :: Bs
        simp only [buildMLST]
        let m := boxes.length
        have hm_pos : 1 ≤ m := by simp [m, boxes]
        let H := Nat.clog 2 (4 * m + 1) + 1
        let rawPts := boxes.flatMap fun B ↦ [B.lower 0, B.upper 0]
        have hrawLen : rawPts.length = 2 * m := flatMap_pair_length boxes
        let sorted := mergeSortEReal rawPts
        have hsortLen : sorted.1.length = 2 * m := by
          rw [(mergeSortEReal_perm rawPts).length_eq, hrawLen]
        let coordTree := SortedTree.build sorted.1
        have hctList : coordTree.1.toList = sorted.1 := SortedTree.build_toList sorted.1
        have hctValid : coordTree.1.ValidSize := SortedTree.build_validSize sorted.1
        have hctPair : coordTree.1.toList.Pairwise (· ≤ ·) := by
          rw [hctList]; exact mergeSortEReal_pairwise rawPts
        have hclog_2m : Nat.clog 2 (2 * m + 1) + 1 ≤ H :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        have hsortSteps : sorted.2 ≤ 8 * m * H + 1 := by
          have hs := mergeSortEReal_steps_le rawPts
          rw [hrawLen] at hs
          have hmul : 4 * (2 * m) * (Nat.clog 2 (2 * m + 1) + 1) ≤ 8 * m * H := by
            rw [show 4 * (2 * m) = 8 * m by ring]
            exact Nat.mul_le_mul_left _ hclog_2m
          exact hs.trans (Nat.add_le_add_right hmul 1)
        have hctSteps : coordTree.2 ≤ 4 * m * H + 1 := by
          have hc := SortedTree.build_steps sorted.1
          rw [hsortLen] at hc
          have hmul : 2 * (2 * m) * (Nat.clog 2 (2 * m + 1) + 1) ≤ 4 * m * H := by
            rw [show 2 * (2 * m) = 4 * m by ring]
            exact Nat.mul_le_mul_left _ hclog_2m
          exact hc.trans (Nat.add_le_add_right hmul 1)
        have hctHeight : coordTree.1.height + 1 ≤ H := by
          have hh := SortedTree.build_height sorted.1
          rw [hsortLen] at hh
          exact (Nat.add_le_add_right hh 1).trans hclog_2m
        let mapped := boxes.map fun B ↦
          let loR := SortedTree.elemIdx coordTree.1 (B.lower 0)
          let hiR := SortedTree.elemIdx coordTree.1 (B.upper 0)
          (IndexedItem.mk loR.1 hiR.1 B.tail, loR.2 + hiR.2)
        have hmapSteps : (mapped.map Prod.snd).sum ≤ 4 * m * H := by
          have hmapEq : mapped.map Prod.snd = boxes.map fun B ↦
              (SortedTree.elemIdx coordTree.1 (B.lower 0)).2 +
                (SortedTree.elemIdx coordTree.1 (B.upper 0)).2 := by simp [mapped]
          rw [hmapEq]
          have hle := list_sum_le_of_forall_le boxes
            (fun B ↦ (SortedTree.elemIdx coordTree.1 (B.lower 0)).2 +
              (SortedTree.elemIdx coordTree.1 (B.upper 0)).2)
            (4 * H) fun B _ ↦ by
              have h1 := SortedTree.elemIdx_steps coordTree.1 (B.lower 0)
              have h2 := SortedTree.elemIdx_steps coordTree.1 (B.upper 0)
              omega
          calc _ ≤ 4 * H * m := hle
            _ = 4 * m * H := by ring
        let maxIdx := 2 * sorted.1.length
        let fuel := Nat.clog 2 (maxIdx + 1)
        have hfuel_eq : fuel + 1 = H := by
          simp only [fuel, maxIdx, hsortLen, H, show 2 * (2 * m) = 4 * m by ring]
        let validItems := (mapped.map Prod.fst).filter fun it ↦ it.lo ≤ it.hi
        have hvalLen : validItems.length ≤ m := by
          have h1 := List.length_filter_le (fun it : IndexedItem k ↦ decide (it.lo ≤ it.hi))
            (mapped.map Prod.fst)
          have h2 : (mapped.map Prod.fst).length = m := by simp [mapped, m]
          exact h1.trans_eq h2
        have hcov : ∀ it ∈ validItems, it.lo ≤ maxIdx ∧ 0 ≤ it.hi := by
          intro it hit
          rcases List.mem_map.mp (List.mem_filter.mp hit).1 with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hp with ⟨B, _, rfl⟩
          exact ⟨by simpa only [maxIdx, ← hctList] using
              SortedTree.elemIdx_le_two_mul_length hctValid hctPair (B.lower 0), Nat.zero_le _⟩
        have hstruct : (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.1 ≤
            1 + 12 * m * H := by
          have hs := buildSegNode_structSteps (buildMLST k) fuel 0 maxIdx validItems hcov
          have hsum := list_sum_le_of_forall_le validItems
            (fun it ↦ visitPot fuel 0 maxIdx it.lo it.hi) (12 * H) fun it _ ↦ by
              have := visitPot_le fuel 0 maxIdx it.lo it.hi; omega
          have hmul : 12 * H * validItems.length ≤ 12 * m * H := by
            calc 12 * H * validItems.length ≤ 12 * H * m := Nat.mul_le_mul_left _ hvalLen
              _ = 12 * m * H := by ring
          omega
        let M := mlstBuildConst k * H ^ k + 1
        have hM : ∀ l : List (ERealBox k), l ≠ [] → l.length ≤ m →
            (buildMLST k l).2 ≤ M * l.length := by
          intro l hne hl
          have hcl : Nat.clog 2 (4 * l.length + 1) + 1 ≤ H :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
          have hpos : 1 ≤ l.length := by
            cases l with | nil => exact (hne rfl).elim | cons _ _ => simp
          calc (buildMLST k l).2
              ≤ mlstBuildConst k * l.length * (Nat.clog 2 (4 * l.length + 1) + 1) ^ k + 1 := ih l
            _ ≤ mlstBuildConst k * l.length * H ^ k + l.length := by
                have := Nat.mul_le_mul_left (mlstBuildConst k * l.length)
                  (Nat.pow_le_pow_left hcl k)
                omega
            _ = M * l.length := by simp only [M]; ring
        have hsub_all : (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.2 ≤
            2 * M * m * H := by
          have hs := buildSegNode_subSteps_le (buildMLST k) m M hM fuel 0 maxIdx validItems
            hvalLen hcov
          have hcsum := list_sum_le_of_forall_le validItems
            (fun it ↦ canonPot fuel 0 maxIdx it.lo it.hi) (2 * H) fun it _ ↦ by
              have := canonPot_le fuel 0 maxIdx it.lo it.hi; omega
          calc _ ≤ M * (2 * H * validItems.length) := hs.trans (Nat.mul_le_mul_left M hcsum)
            _ ≤ M * (2 * H * m) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hvalLen)
            _ = 2 * M * m * H := by ring
        have hH_pos : 1 ≤ H := by dsimp only [H]; omega
        have hHpow_pos : 1 ≤ H ^ k := Nat.one_le_pow k H hH_pos
        have hmH_ge : 1 ≤ m * H := Nat.mul_pos hm_pos hH_pos
        have hm_le_mH : m ≤ m * H := Nat.le_mul_of_pos_right m hH_pos
        have hcomb_lhs :
            sorted.2 + coordTree.2 + (mapped.map Prod.snd).sum + m +
              (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.1 +
              (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.2 ≤
            34 * (m * H) + 2 * mlstBuildConst k * m * (H ^ k * H) + 1 := by
          have h2M : 2 * M * m * H =
              2 * mlstBuildConst k * m * (H ^ k * H) + 2 * (m * H) := by simp only [M]; ring
          have h8 : 8 * m * H = 8 * (m * H) := by ring
          have h4 : 4 * m * H = 4 * (m * H) := by ring
          have h12 : 12 * m * H = 12 * (m * H) := by ring
          omega
        have h34 : 34 * (m * H) ≤ 34 * m * (H ^ k * H) := by
          calc 34 * (m * H) = 34 * m * (1 * H) := by ring
            _ ≤ 34 * m * (H ^ k * H) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H hHpow_pos)
        have hpow_succ : H ^ (k + 1) = H ^ k * H := pow_succ H k
        have hrhs : (34 + 2 * mlstBuildConst k) * m * (H ^ k * H) =
            34 * m * (H ^ k * H) + 2 * mlstBuildConst k * m * (H ^ k * H) := by ring
        change sorted.2 + coordTree.2 + (mapped.map Prod.snd).sum + m +
            (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.1 +
            (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).2.2 ≤
          mlstBuildConst (k + 1) * m * H ^ (k + 1) + 1
        rw [hpow_succ]
        simp only [mlstBuildConst]
        omega

/-- Query step bound for a `k`-dimensional multi-level segment tree:
`querySteps ≤ C_k · (⌈log₂(4m + 1)⌉ + 1)^k`. -/
theorem queryMLST_steps_le (k : ℕ) (boxes : List (ERealBox k)) (x : Fin k → EReal) :
    (queryMLST k (buildMLST k boxes).1 x).2 ≤
      mlstQueryConst k * (Nat.clog 2 (4 * boxes.length + 1) + 1) ^ k := by
  induction k with
  | zero => simp [queryMLST, mlstQueryConst]
  | succ k ih =>
      cases boxes with
      | nil =>
          simp only [buildMLST, queryMLST, SortedTree.elemIdx_empty_steps,
            querySegNode, mlstQueryConst, List.length_nil]
          have h1 : 1 ≤ (Nat.clog 2 (4 * 0 + 1) + 1) ^ (k + 1) :=
            Nat.one_le_pow (k + 1) _ (by omega)
          have hq := mlstQueryConst_pos k
          change 3 ≤ (4 + mlstQueryConst k) * (Nat.clog 2 (4 * 0 + 1) + 1) ^ (k + 1)
          nlinarith
      | cons B0 Bs =>
        let boxes := B0 :: Bs
        let m := boxes.length
        let H := Nat.clog 2 (4 * m + 1) + 1
        have hH_pos : 1 ≤ H := by dsimp only [H]; omega
        have hHpow_pos : 1 ≤ H ^ k := Nat.one_le_pow k H hH_pos
        simp only [buildMLST, queryMLST]
        let rawPts := boxes.flatMap fun B ↦ [B.lower 0, B.upper 0]
        have hrawLen : rawPts.length = 2 * m := flatMap_pair_length boxes
        let sorted := mergeSortEReal rawPts
        have hsortLen : sorted.1.length = 2 * m := by
          rw [(mergeSortEReal_perm rawPts).length_eq, hrawLen]
        let coordTree := SortedTree.build sorted.1
        have hctHeight : coordTree.1.height + 1 ≤ H := by
          have hh := SortedTree.build_height sorted.1
          rw [hsortLen] at hh
          have hcl : Nat.clog 2 (2 * m + 1) ≤ Nat.clog 2 (4 * m + 1) :=
            Nat.clog_mono_right 2 (by omega)
          exact (Nat.add_le_add_right hh 1).trans (Nat.add_le_add_right hcl 1)
        have hidxSteps : (SortedTree.elemIdx coordTree.1 (x 0)).2 ≤ 2 * H := by
          have := SortedTree.elemIdx_steps coordTree.1 (x 0); omega
        let maxIdx := 2 * sorted.1.length
        let fuel := Nat.clog 2 (maxIdx + 1)
        have hfuel_eq : fuel + 1 = H := by
          simp only [fuel, maxIdx, hsortLen, H, show 2 * (2 * m) = 4 * m by ring]
        let mapped := boxes.map fun B ↦
          let loR := SortedTree.elemIdx coordTree.1 (B.lower 0)
          let hiR := SortedTree.elemIdx coordTree.1 (B.upper 0)
          (IndexedItem.mk loR.1 hiR.1 B.tail, loR.2 + hiR.2)
        let validItems := (mapped.map Prod.fst).filter fun it ↦ it.lo ≤ it.hi
        have hvalLen : validItems.length ≤ m := by
          have h1 := List.length_filter_le (fun it : IndexedItem k ↦ decide (it.lo ≤ it.hi))
            (mapped.map Prod.fst)
          have h2 : (mapped.map Prod.fst).length = m := by simp [mapped, m]
          exact h1.trans_eq h2
        let Q := mlstQueryConst k * H ^ k
        have hQ : ∀ l : List (ERealBox k), l.length ≤ m →
            (queryMLST k (buildMLST k l).1 (fun j ↦ x j.succ)).2 ≤ Q := by
          intro l hl
          have hcl : Nat.clog 2 (4 * l.length + 1) + 1 ≤ H :=
            Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
          exact (ih l (fun j ↦ x j.succ)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcl k))
        have hseg_q := querySegNode_steps_le (buildMLST k)
          (fun sub ↦ queryMLST k sub (fun j ↦ x j.succ)) m Q hQ
          fuel 0 maxIdx validItems hvalLen (SortedTree.elemIdx coordTree.1 (x 0)).1
        rw [hfuel_eq] at hseg_q
        change (SortedTree.elemIdx coordTree.1 (x 0)).2 +
            (querySegNode (fun sub ↦ queryMLST k sub (fun j ↦ x j.succ))
              (buildSegNode (buildMLST k) fuel 0 maxIdx validItems).1
              (SortedTree.elemIdx coordTree.1 (x 0)).1).2 ≤
          mlstQueryConst (k + 1) * H ^ (k + 1)
        rw [pow_succ H k]
        simp only [mlstQueryConst]
        have h1 : 3 * H + 1 ≤ 4 * (H ^ k * H) := by
          have hH_le : H ≤ H ^ k * H := by
            calc H = 1 * H := (one_mul H).symm
              _ ≤ H ^ k * H := Nat.mul_le_mul_right H hHpow_pos
          omega
        have h2 : H * (Q + 1) = mlstQueryConst k * (H ^ k * H) + H := by simp only [Q]; ring
        have h3 : (4 + mlstQueryConst k) * (H ^ k * H) =
            4 * (H ^ k * H) + mlstQueryConst k * (H ^ k * H) := by ring
        omega

/-- Helper converting `Nat.clog 2 (4 * n + 1) + 1` to `6 * Real.logb 2 n` for `n ≥ 2`. -/
theorem clog_four_mul_add_one_le_six_logb {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.clog 2 (4 * n + 1) + 1 : ℕ) : ℝ) ≤ 6 * Real.logb 2 n := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num; exact_mod_cast hn
  have hpow : 4 * n + 1 ≤ 2 ^ (Nat.clog 2 n + 3) := by
    have h1 := Nat.le_pow_clog one_lt_two n
    have h2 : 2 ^ (Nat.clog 2 n + 3) = 8 * 2 ^ Nat.clog 2 n := by ring
    omega
  have hcl : Nat.clog 2 (4 * n + 1) ≤ Nat.clog 2 n + 3 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hpow
  have hcl_lt : (Nat.clog 2 n : ℝ) < Real.logb 2 n + 1 := by
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hnot : ¬ (Nat.clog 2 n ≤ Nat.clog 2 n - 1) := by omega
      exact not_le.mp (mt (Nat.clog_le_iff_le_pow one_lt_two).mpr hnot)
    have hltR : ((2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ)) < (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt
    have hlog := (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hltR
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith
  have hclR : (Nat.clog 2 (4 * n + 1) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 3 := by exact_mod_cast hcl
  push_cast; linarith

/-! ## Lemma 1: `appears(x, i)` data structure (`main-arxiv.tex:414-423`) -/

/-- Lift box `O_j ⊆ ℝ^d` to `O_j^+ = O_j × (-∞, j] ⊆ EReal^{d+1}` (`main-arxiv.tex:421`). -/
noncomputable def liftAppearsBox {d : ℕ} (B : Box d) (j : ℕ) : ERealBox (d + 1) where
  lower := Fin.snoc (fun k ↦ (B.lower k : EReal)) ⊥
  upper := Fin.snoc (fun k ↦ (B.upper k : EReal)) ((j : ℝ) : EReal)

/-- Lift query `(x, i)` to `(x, i) ∈ EReal^{d+1}`. -/
def liftAppearsPoint {d : ℕ} (x : Fin d → ℝ) (i : ℕ) : Fin (d + 1) → EReal :=
  Fin.snoc (fun k ↦ (x k : EReal)) ((i : ℝ) : EReal)

private theorem liftAppearsBox_mem_iff {d : ℕ} (B : Box d) (j : ℕ) (x : Fin d → ℝ) (i : ℕ) :
    (liftAppearsBox B j).mem (liftAppearsPoint x i) ↔ x ∈ B.toSet ∧ i ≤ j := by
  rw [ERealBox.mem_iff, Box.mem_toSet_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := h k.castSucc
      simpa only [liftAppearsBox, liftAppearsPoint, Fin.snoc_castSucc, EReal.coe_le_coe_iff]
        using hk
    · have hlast := h (Fin.last d)
      simp only [liftAppearsBox, liftAppearsPoint, Fin.snoc_last, EReal.coe_le_coe_iff,
        Nat.cast_le] at hlast
      exact hlast.2
  · rintro ⟨hx, hij⟩ idx
    refine Fin.lastCases ?_ (fun k ↦ ?_) idx
    · simp only [liftAppearsBox, liftAppearsPoint, Fin.snoc_last, bot_le, true_and,
        EReal.coe_le_coe_iff, Nat.cast_le]
      exact hij
    · simp only [liftAppearsBox, liftAppearsPoint, Fin.snoc_castSucc, EReal.coe_le_coe_iff]
      exact hx k

/-- Data structure for `appears(x, i)` queries (`main-arxiv.tex:414-423`). -/
structure AppearsDS (d : ℕ) where
  /-- Underlying `(d + 1)`-dimensional multi-level segment tree. -/
  tree : MultiLevelSegTree (d + 1)
  /-- Exact number of elementary steps spent constructing `tree`. -/
  buildSteps : ℕ

/-- Construct the `appears(x, i)` multi-level segment tree over `O : Fin n → Box d`. -/
noncomputable def buildAppearsDS {d n : ℕ} (O : Fin n → Box d) : AppearsDS d :=
  let boxes := (List.finRange n).map fun j ↦ liftAppearsBox (O j) j.1
  let res := buildMLST (d + 1) boxes
  ⟨res.1, res.2⟩

/-- Answer `appears(x, i)` returning `(result, querySteps)`. -/
noncomputable def AppearsDS.query {d : ℕ} (ds : AppearsDS d) (x : Fin d → ℝ) (i : ℕ) : Bool × ℕ :=
  queryMLST (d + 1) ds.tree (liftAppearsPoint x i)

/-- Exactness of `AppearsDS.query`: returns `true` iff `x ∈ O_j` for some `j ≥ i`. -/
theorem AppearsDS.query_correct {d n : ℕ} (O : Fin n → Box d) (x : Fin d → ℝ) (i : ℕ) :
    ((buildAppearsDS O).query x i).1 = true ↔ ∃ j : Fin n, i ≤ j.1 ∧ x ∈ (O j).toSet := by
  simp only [buildAppearsDS, AppearsDS.query]
  rw [queryMLST_correct]
  constructor
  · rintro ⟨B, hB, hmem⟩
    rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
    have hm := (liftAppearsBox_mem_iff (O j) j.1 x i).mp hmem
    exact ⟨j, hm.2, hm.1⟩
  · rintro ⟨j, hij, hxj⟩
    exact ⟨liftAppearsBox (O j) j.1, List.mem_map_of_mem (List.mem_finRange j),
      (liftAppearsBox_mem_iff (O j) j.1 x i).mpr ⟨hxj, hij⟩⟩

/-- **Lemma 1 (`lem:appears`, `main-arxiv.tex:414-417`)**: For constant dimension `d`, there exist
constants `C_b(d), C_q(d) > 0` such that for all `n ≥ 2` and boxes `O₁, …, O_n ⊆ ℝ^d`,
`buildAppearsDS O` builds in `≤ C_b(d) · n · log₂^{d+1}(n)` steps and answers every
`appears(x, i)` query exactly in `≤ C_q(d) · log₂^{d+1}(n)` steps. -/
theorem lem_appears (d : ℕ) :
    ∃ C_b C_q : ℝ, 0 < C_b ∧ 0 < C_q ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d),
        let ds := buildAppearsDS O
        (ds.buildSteps : ℝ) ≤ C_b * n * (Real.logb 2 n) ^ (d + 1) ∧
        ∀ (x : Fin d → ℝ) (i : ℕ),
          ((ds.query x i).1 = true ↔ ∃ j : Fin n, i ≤ j.1 ∧ x ∈ (O j).toSet) ∧
          ((ds.query x i).2 : ℝ) ≤ C_q * (Real.logb 2 n) ^ (d + 1) := by
  refine ⟨((mlstBuildConst (d + 1) + 1 : ℕ) : ℝ) * 6 ^ (d + 1),
    (mlstQueryConst (d + 1) : ℝ) * 6 ^ (d + 1), ?_, ?_, ?_⟩
  · have := mlstBuildConst_pos (d + 1); positivity
  · have := mlstQueryConst_pos (d + 1); positivity
  · intro n hn O
    dsimp only
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
    have hpow : ((Nat.clog 2 (4 * n + 1) + 1 : ℕ) : ℝ) ^ (d + 1) ≤
        6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (clog_four_mul_add_one_le_six_logb hn) (d + 1)
    have hlen : ((List.finRange n).map fun j ↦ liftAppearsBox (O j) j.1).length = n := by simp
    constructor
    · have hb := buildMLST_steps_le (d + 1)
        ((List.finRange n).map fun j ↦ liftAppearsBox (O j) j.1)
      rw [hlen] at hb
      have hbR : ((buildAppearsDS O).buildSteps : ℝ) ≤
          (mlstBuildConst (d + 1) : ℝ) * n *
            ((Nat.clog 2 (4 * n + 1) + 1 : ℕ) : ℝ) ^ (d + 1) + 1 := by
        simpa [buildAppearsDS] using (Nat.cast_le (α := ℝ)).mpr hb
      have h1le : (1 : ℝ) ≤ (n : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hp1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ (d + 1) := one_le_pow₀ hlog1
        have h61 : (1 : ℝ) ≤ (6 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le hn1 (one_le_mul_of_one_le_of_one_le h61 hp1)
      calc ((buildAppearsDS O).buildSteps : ℝ)
          ≤ (mlstBuildConst (d + 1) : ℝ) * n *
              ((Nat.clog 2 (4 * n + 1) + 1 : ℕ) : ℝ) ^ (d + 1) + 1 := hbR
        _ ≤ (mlstBuildConst (d + 1) : ℝ) * n * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) +
              (n : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) := by
              have := mul_le_mul_of_nonneg_left hpow
                (show (0 : ℝ) ≤ (mlstBuildConst (d + 1) : ℝ) * n by positivity)
              linarith
        _ = ((mlstBuildConst (d + 1) + 1 : ℕ) : ℝ) * 6 ^ (d + 1) * n *
              (Real.logb 2 n) ^ (d + 1) := by push_cast; ring
    · intro x i
      refine ⟨AppearsDS.query_correct O x i, ?_⟩
      have hq := queryMLST_steps_le (d + 1)
        ((List.finRange n).map fun j ↦ liftAppearsBox (O j) j.1) (liftAppearsPoint x i)
      rw [hlen] at hq
      have hqR : (((buildAppearsDS O).query x i).2 : ℝ) ≤
          (mlstQueryConst (d + 1) : ℝ) *
            ((Nat.clog 2 (4 * n + 1) + 1 : ℕ) : ℝ) ^ (d + 1) := by
        simpa [buildAppearsDS, AppearsDS.query] using (Nat.cast_le (α := ℝ)).mpr hq
      calc (((buildAppearsDS O).query x i).2 : ℝ)
          ≤ (mlstQueryConst (d + 1) : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) :=
            hqR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = (mlstQueryConst (d + 1) : ℝ) * 6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1) := by ring

/-! ## Lemma 4: `inClass(x, t)` data structure (`main-arxiv.tex:493-502`) -/

/-- Lift box `O_i ∈ C_t` to `O_i × {t} = O_i × [t, t] ⊆ EReal^{d+1}` (`main-arxiv.tex:500`). -/
def liftInClassBox {d : ℕ} (B : Box d) (t : ℕ) : ERealBox (d + 1) where
  lower := Fin.snoc (fun k ↦ (B.lower k : EReal)) ((t : ℝ) : EReal)
  upper := Fin.snoc (fun k ↦ (B.upper k : EReal)) ((t : ℝ) : EReal)

private theorem liftInClassBox_mem_iff {d : ℕ} (B : Box d) (t : ℕ) (x : Fin d → ℝ) (q : ℕ) :
    (liftInClassBox B t).mem (liftAppearsPoint x q) ↔ x ∈ B.toSet ∧ q = t := by
  rw [ERealBox.mem_iff, Box.mem_toSet_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := h k.castSucc
      simpa only [liftInClassBox, liftAppearsPoint, Fin.snoc_castSucc, EReal.coe_le_coe_iff]
        using hk
    · have hlast := h (Fin.last d)
      simp only [liftInClassBox, liftAppearsPoint, Fin.snoc_last, EReal.coe_le_coe_iff,
        Nat.cast_le] at hlast
      omega
  · rintro ⟨hx, rfl⟩ idx
    refine Fin.lastCases ?_ (fun k ↦ ?_) idx
    · simp only [liftInClassBox, liftAppearsPoint, Fin.snoc_last, le_refl, and_self]
    · simp only [liftInClassBox, liftAppearsPoint, Fin.snoc_castSucc, EReal.coe_le_coe_iff]
      exact hx k

/-- Data structure for `inClass(x, t)` queries (`main-arxiv.tex:493-502`). -/
structure InClassDS (d : ℕ) where
  /-- Underlying `(d + 1)`-dimensional multi-level segment tree. -/
  tree : MultiLevelSegTree (d + 1)
  /-- Exact number of elementary steps spent constructing `tree`. -/
  buildSteps : ℕ

/-- Build the `inClass(x, t)` data structure for a box-class partition `P` of `O`. -/
noncomputable def buildInClassDS {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) : InClassDS d :=
  let boxes : List (ERealBox (d + 1)) :=
    (List.finRange P.numClasses).flatMap fun t ↦
      ((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).map fun i ↦
        liftInClassBox (O i) t.1
  let res := buildMLST (d + 1) boxes
  ⟨res.1, res.2⟩

/-- Answer `inClass(x, t)` returning `(result, querySteps)`. -/
noncomputable def InClassDS.query {d : ℕ} (ds : InClassDS d) (x : Fin d → ℝ) (t : ℕ) : Bool × ℕ :=
  queryMLST (d + 1) ds.tree (liftAppearsPoint x t)

private theorem measurable_liftAppearsPoint {d : ℕ} (i : ℕ) :
    Measurable fun x : Fin d → ℝ ↦ liftAppearsPoint x i := by
  refine Measurable.of_eval fun idx ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) idx
  · simp only [liftAppearsPoint, Fin.snoc_last]; exact measurable_const
  · simp only [liftAppearsPoint, Fin.snoc_castSucc]
    exact continuous_coe_real_ereal.measurable.comp (measurable_pi_apply k)

/-- `AppearsDS.query` is Borel measurable in the query point `x`. -/
theorem AppearsDS.measurable_query {d : ℕ} (ds : AppearsDS d) (i : ℕ) :
    Measurable fun x : Fin d → ℝ ↦ ds.query x i :=
  (measurable_queryMLST (d + 1) ds.tree).comp (measurable_liftAppearsPoint i)

/-- `InClassDS.query` is Borel measurable in the query point `x`. -/
theorem InClassDS.measurable_query {d : ℕ} (ds : InClassDS d) (t : ℕ) :
    Measurable fun x : Fin d → ℝ ↦ ds.query x t :=
  (measurable_queryMLST (d + 1) ds.tree).comp (measurable_liftAppearsPoint t)

private theorem buildInClassDS_boxes_length_le {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) :
    ((List.finRange P.numClasses).flatMap fun t ↦
      ((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).map fun i ↦
        liftInClassBox (O i) t.1).length ≤ n := by
  have hlen_each : ∀ t : Fin P.numClasses,
      (((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).map fun i ↦
        liftInClassBox (O i) t.1).length = (P.classes t).card := by
    intro t
    rw [List.length_map]
    have hnodup : ((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).Nodup :=
      (List.nodup_finRange n).filter _
    have htoFinset :
        ((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).toFinset = P.classes t := by
      ext i; simp
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset]
  rw [List.length_flatMap]
  simp_rw [hlen_each]
  have hlist_sum : ∀ l : List (Fin P.numClasses), l.Nodup →
      (l.map fun t ↦ (P.classes t).card).sum = ∑ t ∈ l.toFinset, (P.classes t).card := by
    intro l
    induction l with
    | nil => simp
    | cons a s ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hs⟩
        have hnot : a ∉ s.toFinset := by simpa using ha
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hs]
  have hto_univ : (List.finRange P.numClasses).toFinset = Finset.univ := by
    ext t; simp
  rw [hlist_sum _ (List.nodup_finRange _), hto_univ]
  exact P.sum_card_classes_le

/-- Exactness of `InClassDS.query`: returns `true` iff `x ∈ P.classUnion t`. -/
theorem InClassDS.query_correct {d n : ℕ} {O : Fin n → Box d}
    (P : BoxClassPartition O) (x : Fin d → ℝ) (t : Fin P.numClasses) :
    ((buildInClassDS P).query x t.1).1 = true ↔ x ∈ P.classUnion t := by
  simp only [buildInClassDS, InClassDS.query]
  rw [queryMLST_correct, BoxClassPartition.mem_classUnion_iff]
  constructor
  · rintro ⟨B, hB, hmem⟩
    rcases List.mem_flatMap.mp hB with ⟨s, _, hBs⟩
    rcases List.mem_map.mp hBs with ⟨i, hi, rfl⟩
    have hiP : i ∈ P.classes s := of_decide_eq_true (List.mem_filter.mp hi).2
    rcases (liftInClassBox_mem_iff (O i) s.1 x t.1).mp hmem with ⟨hxi, hts⟩
    have hst : s = t := Fin.ext hts.symm
    subst hst; exact ⟨i, hiP, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    refine ⟨liftInClassBox (O i) t.1, ?_, (liftInClassBox_mem_iff (O i) t.1 x t.1).mpr ⟨hxi, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩⟩

/-- **Lemma 4 (`lem:in_class`, `main-arxiv.tex:493-496`)**: For constant dimension `d`, there exist
constants `C_b(d), C_q(d) > 0` such that for all `n ≥ 2`, boxes `O : Fin n → Box d`, and class
partition `P`, `buildInClassDS P` builds in `≤ C_b(d) · n · log₂^{d+1}(n)` steps and answers every
`inClass(x, t)` query exactly in `≤ C_q(d) · log₂^{d+1}(n)` steps. -/
theorem lem_in_class (d : ℕ) :
    ∃ C_b C_q : ℝ, 0 < C_b ∧ 0 < C_q ∧
      ∀ (n : ℕ) (_hn : 2 ≤ n) (O : Fin n → Box d) (P : BoxClassPartition O),
        let ds := buildInClassDS P
        (ds.buildSteps : ℝ) ≤ C_b * n * (Real.logb 2 n) ^ (d + 1) ∧
        ∀ (x : Fin d → ℝ) (t : Fin P.numClasses),
          ((ds.query x t.1).1 = true ↔ x ∈ P.classUnion t) ∧
          ((ds.query x t.1).2 : ℝ) ≤ C_q * (Real.logb 2 n) ^ (d + 1) := by
  refine ⟨((mlstBuildConst (d + 1) + 1 : ℕ) : ℝ) * 6 ^ (d + 1),
    (mlstQueryConst (d + 1) : ℝ) * 6 ^ (d + 1), ?_, ?_, ?_⟩
  · have := mlstBuildConst_pos (d + 1); positivity
  · have := mlstQueryConst_pos (d + 1); positivity
  · intro n hn O P
    dsimp only
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; norm_num; exact_mod_cast hn
    set boxes := (List.finRange P.numClasses).flatMap fun t ↦
      ((List.finRange n).filter fun i ↦ decide (i ∈ P.classes t)).map fun i ↦
        liftInClassBox (O i) t.1
    have hlen_le : boxes.length ≤ n := buildInClassDS_boxes_length_le P
    have hclog_b : ((Nat.clog 2 (4 * boxes.length + 1) + 1 : ℕ) : ℝ) ≤ 6 * Real.logb 2 n := by
      have hmono : Nat.clog 2 (4 * boxes.length + 1) + 1 ≤ Nat.clog 2 (4 * n + 1) + 1 :=
        Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      exact le_trans (by exact_mod_cast hmono) (clog_four_mul_add_one_le_six_logb hn)
    have hpow : ((Nat.clog 2 (4 * boxes.length + 1) + 1 : ℕ) : ℝ) ^ (d + 1) ≤
        6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hclog_b (d + 1)
    constructor
    · have hb := buildMLST_steps_le (d + 1) boxes
      have hbR : ((buildInClassDS P).buildSteps : ℝ) ≤
          (mlstBuildConst (d + 1) : ℝ) * boxes.length *
            ((Nat.clog 2 (4 * boxes.length + 1) + 1 : ℕ) : ℝ) ^ (d + 1) + 1 := by
        simpa [buildInClassDS, boxes] using (Nat.cast_le (α := ℝ)).mpr hb
      have hlenR : (boxes.length : ℝ) ≤ n := by exact_mod_cast hlen_le
      have h1le : (1 : ℝ) ≤ (n : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hp1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ (d + 1) := one_le_pow₀ hlog1
        have h61 : (1 : ℝ) ≤ (6 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le hn1 (one_le_mul_of_one_le_of_one_le h61 hp1)
      calc ((buildInClassDS P).buildSteps : ℝ)
          ≤ (mlstBuildConst (d + 1) : ℝ) * boxes.length *
              ((Nat.clog 2 (4 * boxes.length + 1) + 1 : ℕ) : ℝ) ^ (d + 1) + 1 := hbR
        _ ≤ (mlstBuildConst (d + 1) : ℝ) * n * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) +
              (n : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) := by
              have hmul1 : (mlstBuildConst (d + 1) : ℝ) * boxes.length ≤
                  (mlstBuildConst (d + 1) : ℝ) * n :=
                mul_le_mul_of_nonneg_left hlenR (by positivity)
              have hmul2 := mul_le_mul hmul1 hpow (by positivity) (by positivity)
              linarith
        _ = ((mlstBuildConst (d + 1) + 1 : ℕ) : ℝ) * 6 ^ (d + 1) * n *
              (Real.logb 2 n) ^ (d + 1) := by push_cast; ring
    · intro x t
      refine ⟨InClassDS.query_correct P x t, ?_⟩
      have hq := queryMLST_steps_le (d + 1) boxes (liftAppearsPoint x t.1)
      have hqR : (((buildInClassDS P).query x t.1).2 : ℝ) ≤
          (mlstQueryConst (d + 1) : ℝ) *
            ((Nat.clog 2 (4 * boxes.length + 1) + 1 : ℕ) : ℝ) ^ (d + 1) := by
        simpa [buildInClassDS, InClassDS.query, boxes] using (Nat.cast_le (α := ℝ)).mpr hq
      calc (((buildInClassDS P).query x t.1).2 : ℝ)
          ≤ (mlstQueryConst (d + 1) : ℝ) * (6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1)) :=
            hqR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = (mlstQueryConst (d + 1) : ℝ) * 6 ^ (d + 1) * (Real.logb 2 n) ^ (d + 1) := by ring

end Papers.arxiv_2410_00996
