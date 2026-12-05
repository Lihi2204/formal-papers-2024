module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monoid Segment Tree for Strip Outlier Optimization

This module implements an inductive binary segment tree `SweepTree` over `N` vertical-order slots
supporting `O(log N)` single-slot updates and `O(1)` global minimum weighted strip-cost queries
for Sections 5.2 and 5.3 of `arXiv:2401.02897`.

## Main definitions

- `SweepLeaf`, `SweepSummary`, `SweepTree`: weighted slot entries, associative strip-cost monoid,
  and static complete-binary tree over `[0, N)`.
- `buildSweepTreeM`, `sweepTreeSetM`: `O(N)` construction and `O(log N)` point update in
  `TimeM ℕ`.

## Main results

- `buildSweepTreeM_spec`, `sweepTreeSetM_spec`: structural validity, leaf semantics, height, and
  `O(N)` / `O(log N)` tick bounds.
- `SweepTree.valid_bestPair_spec`: exact correspondence between the root's `bestPair` and the
  minimum weighted strip cost over all pairs `i ≤ j` of active slots.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Slot Representation and Associative Strip-Cost Monoid -/

/-- A single vertical-order slot in `SweepTree`. Inactive slots (`active = false`) hold zero
weight and cannot be selected as strip boundary endpoints. -/
@[ext]
structure SweepLeaf where
  /-- Whether this slot may serve as a strip boundary endpoint. -/
  active : Bool
  /-- Number of blue dual lines assigned to this slot (`0`, `1`, or `2`). -/
  nB : ℕ
  /-- Number of red dual lines assigned to this slot (`0`, `1`, or `2`). -/
  nR : ℕ

/-- Inactive empty slot. -/
@[expose]
def SweepLeaf.inactive : SweepLeaf := ⟨false, 0, 0⟩

/-- `SweepLeaf.inactive` is not active. -/
@[simp]
theorem SweepLeaf.inactive_active : SweepLeaf.inactive.active = false := rfl

/-- `SweepLeaf.inactive` has zero blue weight. -/
@[simp]
theorem SweepLeaf.inactive_nB : SweepLeaf.inactive.nB = 0 := rfl

/-- `SweepLeaf.inactive` has zero red weight. -/
@[simp]
theorem SweepLeaf.inactive_nR : SweepLeaf.inactive.nR = 0 := rfl

/-- Associative monoid summary over a contiguous range `[lo, hi)` of `SweepLeaf`s with red
outlier penalty `wR`. -/
structure SweepSummary where
  /-- Total blue weight `∑ nB` in `[lo, hi)`. -/
  totB : ℕ
  /-- Total red weight `∑ nR` in `[lo, hi)`. -/
  totR : ℕ
  /-- Best `(cost, i)` over active `i ∈ [lo, hi)` of `B_{< i} + wR * R_{> i}`. -/
  bestLeft : Option (ℕ × ℕ)
  /-- Best `(cost, j)` over active `j ∈ [lo, hi)` of `wR * R_{< j} + B_{> j}`. -/
  bestRight : Option (ℕ × ℕ)
  /-- Best `(cost, i, j)` over active `i ≤ j ∈ [lo, hi)` of
  `B_{< i} + wR * R_{(i, j)} + B_{> j}`. -/
  bestPair : Option (ℕ × ℕ × ℕ)

/-- Picks the `Option (ℕ × α)` with smaller `ℕ` cost (preferring the first on ties). -/
def optMin {α : Type*} : Option (ℕ × α) → Option (ℕ × α) → Option (ℕ × α)
  | none, y => y
  | x, none => x
  | some a, some b => if a.1 ≤ b.1 then some a else some b

private lemma optMin_mem {α : Type*} {x y : Option (ℕ × α)} {v : ℕ × α}
    (h : optMin x y = some v) : x = some v ∨ y = some v := by
  cases x with
  | none => exact Or.inr h
  | some a =>
    cases y with
    | none => exact Or.inl h
    | some b =>
      simp only [optMin] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

private lemma optMin_le_left {α : Type*} {x y : Option (ℕ × α)} {a : ℕ × α} (hx : x = some a) :
    ∃ v, optMin x y = some v ∧ v.1 ≤ a.1 := by
  subst hx
  cases y with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b =>
    simp only [optMin]
    split_ifs with h
    · exact ⟨a, rfl, le_rfl⟩
    · exact ⟨b, rfl, by omega⟩

private lemma optMin_le_right {α : Type*} {x y : Option (ℕ × α)} {b : ℕ × α} (hy : y = some b) :
    ∃ v, optMin x y = some v ∧ v.1 ≤ b.1 := by
  subst hy
  cases x with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a =>
    simp only [optMin]
    split_ifs with h
    · exact ⟨a, rfl, h⟩
    · exact ⟨b, rfl, le_rfl⟩

/-- Leaf summary for slot `idx` holding `v`. -/
def SweepSummary.ofLeaf (idx : ℕ) (v : SweepLeaf) : SweepSummary :=
  if v.active then
    ⟨v.nB, v.nR, some (0, idx), some (0, idx), some (0, idx, idx)⟩
  else
    ⟨v.nB, v.nR, none, none, none⟩

/-- Monoid combination of left summary `L` and right summary `R` under red weight `wR`. -/
def SweepSummary.combine (wR : ℕ) (L R : SweepSummary) : SweepSummary :=
  let bL := optMin
    (L.bestLeft.map (fun p ↦ (p.1 + wR * R.totR, p.2)))
    (R.bestLeft.map (fun p ↦ (L.totB + p.1, p.2)))
  let bR := optMin
    (L.bestRight.map (fun p ↦ (p.1 + R.totB, p.2)))
    (R.bestRight.map (fun p ↦ (wR * L.totR + p.1, p.2)))
  let cross : Option (ℕ × ℕ × ℕ) :=
    match L.bestLeft, R.bestRight with
    | some pL, some pR => some (pL.1 + pR.1, pL.2, pR.2)
    | _, _ => none
  let bP := optMin
    (optMin
      (L.bestPair.map (fun p ↦ (p.1 + R.totB, p.2)))
      (R.bestPair.map (fun p ↦ (L.totB + p.1, p.2))))
    cross
  ⟨L.totB + R.totB, L.totR + R.totR, bL, bR, bP⟩

/-! ### Static Binary Tree and Semantic Invariants -/

/-- Inductive binary segment tree over `[lo, hi)` storing `SweepSummary` at internal nodes. -/
inductive SweepTree where
  /-- Leaf at slot index `idx`. -/
  | leaf (idx : ℕ) (val : SweepLeaf)
  /-- Internal node over `[lo, hi)` caching its combined `SweepSummary`. -/
  | node (lo hi : ℕ) (sum : SweepSummary) (left right : SweepTree)

/-- Root summary of a `SweepTree` in `O(1)` time. -/
def SweepTree.summary : SweepTree → SweepSummary
  | .leaf idx v => SweepSummary.ofLeaf idx v
  | .node _ _ s _ _ => s

/-- Height of a `SweepTree`. -/
def SweepTree.height : SweepTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ L R => max L.height R.height + 1

/-- Semantic lookup of the leaf at slot `i`. -/
def SweepTree.getLeaf : SweepTree → ℕ → SweepLeaf
  | .leaf _ v, _ => v
  | .node lo hi _ L R, i => if i < (lo + hi) / 2 then L.getLeaf i else R.getLeaf i

/-- Structural validity invariant for `SweepTree` over `[lo, hi)` with red weight `wR`. -/
def SweepTree.Valid (wR lo hi : ℕ) : SweepTree → Prop
  | .leaf idx _ => lo + 1 = hi ∧ idx = lo
  | .node lo' hi' s L R =>
    lo' = lo ∧ hi' = hi ∧ lo + 1 < hi ∧
    L.Valid wR lo ((lo + hi) / 2) ∧ R.Valid wR ((lo + hi) / 2) hi ∧
    s = SweepSummary.combine wR L.summary R.summary

/-- Blue weight sum over `[a, b)`. -/
@[expose]
def treeSumB (t : SweepTree) (a b : ℕ) : ℕ :=
  (Finset.Ico a b).sum (fun k ↦ (t.getLeaf k).nB)

/-- Sum formula for `treeSumB`. -/
theorem treeSumB_eq_sum (t : SweepTree) (a b : ℕ) :
    treeSumB t a b = (Finset.Ico a b).sum (fun k ↦ (t.getLeaf k).nB) := rfl

/-- Red weight sum over `[a, b)`. -/
@[expose]
def treeSumR (t : SweepTree) (a b : ℕ) : ℕ :=
  (Finset.Ico a b).sum (fun k ↦ (t.getLeaf k).nR)

/-- Sum formula for `treeSumR`. -/
theorem treeSumR_eq_sum (t : SweepTree) (a b : ℕ) :
    treeSumR t a b = (Finset.Ico a b).sum (fun k ↦ (t.getLeaf k).nR) := rfl

/-- Exact weighted strip cost of active boundary slots `i ≤ j` within `[lo, hi)`. -/
@[expose]
def treePairCost (wR : ℕ) (t : SweepTree) (lo hi i j : ℕ) : ℕ :=
  treeSumB t lo i + wR * treeSumR t (i + 1) j + treeSumB t (j + 1) hi

/-- Additive decomposition of `treePairCost`. -/
theorem treePairCost_eq_add (wR : ℕ) (t : SweepTree) (lo hi i j : ℕ) :
    treePairCost wR t lo hi i j =
      treeSumB t lo i + wR * treeSumR t (i + 1) j + treeSumB t (j + 1) hi := rfl

private lemma treeSumB_congr {t₁ t₂ : SweepTree} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → t₁.getLeaf k = t₂.getLeaf k) :
    treeSumB t₁ a b = treeSumB t₂ a b := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  rw [h k hk.1 hk.2]

private lemma treeSumR_congr {t₁ t₂ : SweepTree} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → t₁.getLeaf k = t₂.getLeaf k) :
    treeSumR t₁ a b = treeSumR t₂ a b := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  rw [h k hk.1 hk.2]

private lemma treeSumB_split (t : SweepTree) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    treeSumB t a b + treeSumB t b c = treeSumB t a c :=
  Finset.sum_Ico_consecutive (fun k ↦ (t.getLeaf k).nB) hab hbc

private lemma treeSumR_split (t : SweepTree) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    treeSumR t a b + treeSumR t b c = treeSumR t a c :=
  Finset.sum_Ico_consecutive (fun k ↦ (t.getLeaf k).nR) hab hbc

/-- Master structural invariant connecting every field of `t.summary` to exact `Finset.Ico` sums
over `t.getLeaf`. -/
private lemma SweepTree.valid_summary_spec {wR lo hi : ℕ} {t : SweepTree}
    (hv : t.Valid wR lo hi) :
    let s := t.summary
    s.totB = treeSumB t lo hi ∧
    s.totR = treeSumR t lo hi ∧
    (∀ c i, s.bestLeft = some (c, i) →
      lo ≤ i ∧ i < hi ∧ (t.getLeaf i).active = true ∧
      c = treeSumB t lo i + wR * treeSumR t (i + 1) hi) ∧
    (∀ i, lo ≤ i → i < hi → (t.getLeaf i).active = true →
      ∃ c i', s.bestLeft = some (c, i') ∧
        c ≤ treeSumB t lo i + wR * treeSumR t (i + 1) hi) ∧
    (∀ c j, s.bestRight = some (c, j) →
      lo ≤ j ∧ j < hi ∧ (t.getLeaf j).active = true ∧
      c = wR * treeSumR t lo j + treeSumB t (j + 1) hi) ∧
    (∀ j, lo ≤ j → j < hi → (t.getLeaf j).active = true →
      ∃ c j', s.bestRight = some (c, j') ∧
        c ≤ wR * treeSumR t lo j + treeSumB t (j + 1) hi) ∧
    (∀ c i j, s.bestPair = some (c, i, j) →
      lo ≤ i ∧ i ≤ j ∧ j < hi ∧
      (t.getLeaf i).active = true ∧ (t.getLeaf j).active = true ∧
      c = treePairCost wR t lo hi i j) ∧
    (∀ i j, lo ≤ i → i ≤ j → j < hi →
      (t.getLeaf i).active = true → (t.getLeaf j).active = true →
      ∃ c i' j', s.bestPair = some (c, i', j') ∧
        c ≤ treePairCost wR t lo hi i j) := by
  induction t generalizing lo hi with
  | leaf idx v =>
    rcases hv with ⟨h1, rfl⟩
    dsimp only [SweepTree.summary, SweepSummary.ofLeaf]
    have hsumB : treeSumB (.leaf idx v) idx hi = v.nB := by
      have : Finset.Ico idx hi = {idx} := by rw [← h1]; exact Nat.Ico_succ_singleton idx
      simp [treeSumB, this, SweepTree.getLeaf]
    have hsumR : treeSumR (.leaf idx v) idx hi = v.nR := by
      have : Finset.Ico idx hi = {idx} := by rw [← h1]; exact Nat.Ico_succ_singleton idx
      simp [treeSumR, this, SweepTree.getLeaf]
    cases ha : v.active
    · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_implies, implies_true,
        true_and]
      refine ⟨hsumB.symm, hsumR.symm, ?_, ?_, ?_⟩
      · intro i _ _ hact; simp [SweepTree.getLeaf, ha] at hact
      · intro j _ _ hact; simp [SweepTree.getLeaf, ha] at hact
      · intro i j _ _ _ hact _; simp [SweepTree.getLeaf, ha] at hact
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      refine ⟨hsumB.symm, hsumR.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro c i ⟨rfl, rfl⟩
        refine ⟨le_rfl, by omega, by simp [SweepTree.getLeaf, ha], ?_⟩
        simp [treeSumB, treeSumR, ← h1]
      · intro i hlo hhi _
        have : i = idx := by omega
        subst this
        exact ⟨0, i, ⟨rfl, rfl⟩, Nat.zero_le _⟩
      · rintro c j ⟨rfl, rfl⟩
        refine ⟨le_rfl, by omega, by simp [SweepTree.getLeaf, ha], ?_⟩
        simp [treeSumB, treeSumR, ← h1]
      · intro j hlo hhi _
        have : j = idx := by omega
        subst this
        exact ⟨0, j, ⟨rfl, rfl⟩, Nat.zero_le _⟩
      · rintro c i j ⟨rfl, rfl, rfl⟩
        refine ⟨le_rfl, le_rfl, by omega, by simp [SweepTree.getLeaf, ha],
          by simp [SweepTree.getLeaf, ha], ?_⟩
        simp [treePairCost, treeSumB, treeSumR, ← h1]
      · intro i j hlo hij hhi _ _
        have hi_eq : i = idx := by omega
        have hj_eq : j = idx := by omega
        rw [hi_eq, hj_eq]
        exact ⟨0, idx, idx, ⟨rfl, rfl, rfl⟩, Nat.zero_le _⟩
  | node lo' hi' s L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, rfl⟩
    subst hlo_eq; subst hhi_eq
    set mid := (lo' + hi') / 2
    have hmid1 : lo' < mid := by omega
    have hmid2 : mid < hi' := by omega
    obtain ⟨hLB, hLR, hLL1, hLL2, hLR1, hLR2, hLP1, hLP2⟩ := ihL hvL
    obtain ⟨hRB, hRR, hRL1, hRL2, hRR1, hRR2, hRP1, hRP2⟩ := ihR hvR
    set N := SweepTree.node lo' hi' (SweepSummary.combine wR L.summary R.summary) L R
    have hgetL : ∀ k, k < mid → N.getLeaf k = L.getLeaf k := fun k hk ↦ by
      have hk' : k < (lo' + hi') / 2 := hk
      simp [N, SweepTree.getLeaf, hk']
    have hgetR : ∀ k, mid ≤ k → N.getLeaf k = R.getLeaf k := fun k hk ↦ by
      have hk' : ¬ k < (lo' + hi') / 2 := by omega
      simp [N, SweepTree.getLeaf, hk']
    have hsumBL : ∀ a b, b ≤ mid → treeSumB N a b = treeSumB L a b := fun a b hb ↦
      treeSumB_congr (fun k _ hk ↦ hgetL k (by omega))
    have hsumBR : ∀ a b, mid ≤ a → treeSumB N a b = treeSumB R a b := fun a b ha ↦
      treeSumB_congr (fun k hk _ ↦ hgetR k (by omega))
    have hsumRL : ∀ a b, b ≤ mid → treeSumR N a b = treeSumR L a b := fun a b hb ↦
      treeSumR_congr (fun k _ hk ↦ hgetL k (by omega))
    have hsumRR : ∀ a b, mid ≤ a → treeSumR N a b = treeSumR R a b := fun a b ha ↦
      treeSumR_congr (fun k hk _ ↦ hgetR k (by omega))
    have htotB : L.summary.totB + R.summary.totB = treeSumB N lo' hi' := by
      rw [hLB, hRB, ← hsumBL lo' mid le_rfl, ← hsumBR mid hi' le_rfl]
      exact treeSumB_split N (le_of_lt hmid1) (le_of_lt hmid2)
    have htotR : L.summary.totR + R.summary.totR = treeSumR N lo' hi' := by
      rw [hLR, hRR, ← hsumRL lo' mid le_rfl, ← hsumRR mid hi' le_rfl]
      exact treeSumR_split N (le_of_lt hmid1) (le_of_lt hmid2)
    have hNsum : N.summary = SweepSummary.combine wR L.summary R.summary := rfl
    dsimp only
    rw [hNsum]
    dsimp only [SweepSummary.combine]
    refine ⟨htotB, htotR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- bestLeft soundness
      intro c i hopt
      rcases optMin_mem hopt with hL | hR
      · rw [Option.map_eq_some_iff] at hL
        rcases hL with ⟨⟨cL, iL⟩, hL', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨h1, h2, hact, hcL⟩ := hLL1 cL iL hL'
        refine ⟨h1, by omega, by rwa [hgetL iL h2], ?_⟩
        rw [hcL, hRR, ← hsumBL lo' iL (le_of_lt h2), ← hsumRL (iL + 1) mid le_rfl,
          ← hsumRR mid hi' le_rfl, add_assoc, ← mul_add, treeSumR_split N h2 (le_of_lt hmid2)]
      · rw [Option.map_eq_some_iff] at hR
        rcases hR with ⟨⟨cR, iR⟩, hR', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨h1, h2, hact, hcR⟩ := hRL1 cR iR hR'
        refine ⟨by omega, h2, by rwa [hgetR iR h1], ?_⟩
        rw [hcR, hLB, ← hsumBL lo' mid le_rfl, ← hsumBR mid iR le_rfl,
          ← hsumRR (iR + 1) hi' (by omega), ← add_assoc, treeSumB_split N (le_of_lt hmid1) h1]
    · -- bestLeft optimality
      intro i hlo hhi hact
      by_cases hlti : i < mid
      · have hactL : (L.getLeaf i).active = true := by rwa [← hgetL i hlti]
        obtain ⟨cL, i', hL', hcL⟩ := hLL2 i hlo hlti hactL
        have hmap : L.summary.bestLeft.map (fun p ↦ (p.1 + wR * R.summary.totR, p.2)) =
            some (cL + wR * R.summary.totR, i') := by simp [hL']
        obtain ⟨⟨c, idx⟩, hopt, hle⟩ := optMin_le_left hmap
        refine ⟨c, idx, hopt, ?_⟩
        have heq_rhs : treeSumB L lo' i + wR * treeSumR L (i + 1) mid + wR * R.summary.totR =
            treeSumB N lo' i + wR * treeSumR N (i + 1) hi' := by
          rw [hRR, ← hsumBL lo' i (le_of_lt hlti), ← hsumRL (i + 1) mid le_rfl,
            ← hsumRR mid hi' le_rfl, add_assoc, ← mul_add,
            treeSumR_split N hlti (le_of_lt hmid2)]
        omega
      · have hgei : mid ≤ i := by omega
        have hactR : (R.getLeaf i).active = true := by rwa [← hgetR i hgei]
        obtain ⟨cR, i', hR', hcR⟩ := hRL2 i hgei hhi hactR
        have hmap : R.summary.bestLeft.map (fun p ↦ (L.summary.totB + p.1, p.2)) =
            some (L.summary.totB + cR, i') := by simp [hR']
        obtain ⟨⟨c, idx⟩, hopt, hle⟩ := optMin_le_right hmap
        refine ⟨c, idx, hopt, ?_⟩
        have heq_rhs : L.summary.totB + (treeSumB R mid i + wR * treeSumR R (i + 1) hi') =
            treeSumB N lo' i + wR * treeSumR N (i + 1) hi' := by
          rw [hLB, ← hsumBL lo' mid le_rfl, ← hsumBR mid i le_rfl,
            ← hsumRR (i + 1) hi' (by omega), ← add_assoc,
            treeSumB_split N (le_of_lt hmid1) hgei]
        omega
    · -- bestRight soundness
      intro c j hopt
      rcases optMin_mem hopt with hL | hR
      · rw [Option.map_eq_some_iff] at hL
        rcases hL with ⟨⟨cL, jL⟩, hL', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨h1, h2, hact, hcL⟩ := hLR1 cL jL hL'
        refine ⟨h1, by omega, by rwa [hgetL jL h2], ?_⟩
        rw [hcL, hRB, ← hsumRL lo' jL (le_of_lt h2), ← hsumBL (jL + 1) mid le_rfl,
          ← hsumBR mid hi' le_rfl, add_assoc, treeSumB_split N h2 (le_of_lt hmid2)]
      · rw [Option.map_eq_some_iff] at hR
        rcases hR with ⟨⟨cR, jR⟩, hR', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨h1, h2, hact, hcR⟩ := hRR1 cR jR hR'
        refine ⟨by omega, h2, by rwa [hgetR jR h1], ?_⟩
        rw [hcR, hLR, ← hsumRL lo' mid le_rfl, ← hsumRR mid jR le_rfl,
          ← hsumBR (jR + 1) hi' (by omega), ← add_assoc, ← mul_add,
          treeSumR_split N (le_of_lt hmid1) h1]
    · -- bestRight optimality
      intro j hlo hhi hact
      by_cases hltj : j < mid
      · have hactL : (L.getLeaf j).active = true := by rwa [← hgetL j hltj]
        obtain ⟨cL, j', hL', hcL⟩ := hLR2 j hlo hltj hactL
        have hmap : L.summary.bestRight.map (fun p ↦ (p.1 + R.summary.totB, p.2)) =
            some (cL + R.summary.totB, j') := by simp [hL']
        obtain ⟨⟨c, idx⟩, hopt, hle⟩ := optMin_le_left hmap
        refine ⟨c, idx, hopt, ?_⟩
        have heq_rhs : wR * treeSumR L lo' j + treeSumB L (j + 1) mid + R.summary.totB =
            wR * treeSumR N lo' j + treeSumB N (j + 1) hi' := by
          rw [hRB, ← hsumRL lo' j (le_of_lt hltj), ← hsumBL (j + 1) mid le_rfl,
            ← hsumBR mid hi' le_rfl, add_assoc, treeSumB_split N hltj (le_of_lt hmid2)]
        omega
      · have hgej : mid ≤ j := by omega
        have hactR : (R.getLeaf j).active = true := by rwa [← hgetR j hgej]
        obtain ⟨cR, j', hR', hcR⟩ := hRR2 j hgej hhi hactR
        have hmap : R.summary.bestRight.map (fun p ↦ (wR * L.summary.totR + p.1, p.2)) =
            some (wR * L.summary.totR + cR, j') := by simp [hR']
        obtain ⟨⟨c, idx⟩, hopt, hle⟩ := optMin_le_right hmap
        refine ⟨c, idx, hopt, ?_⟩
        have heq_rhs : wR * L.summary.totR + (wR * treeSumR R mid j + treeSumB R (j + 1) hi') =
            wR * treeSumR N lo' j + treeSumB N (j + 1) hi' := by
          rw [hLR, ← hsumRL lo' mid le_rfl, ← hsumRR mid j le_rfl,
            ← hsumBR (j + 1) hi' (by omega), ← add_assoc, ← mul_add,
            treeSumR_split N (le_of_lt hmid1) hgej]
        omega
    · -- bestPair soundness
      intro c i j hopt
      rcases optMin_mem hopt with hLR_opt | hCross
      · rcases optMin_mem hLR_opt with hL | hR
        · rw [Option.map_eq_some_iff] at hL
          rcases hL with ⟨⟨cL, iL, jL⟩, hL', heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          obtain ⟨h1, h2, h3, hactI, hactJ, hcL⟩ := hLP1 cL iL jL hL'
          refine ⟨h1, h2, by omega, by rwa [hgetL iL (by omega)], by rwa [hgetL jL h3], ?_⟩
          simp only [treePairCost] at hcL ⊢
          rw [hcL, hRB, ← hsumBL lo' iL (by omega), ← hsumRL (iL + 1) jL (le_of_lt h3),
            ← hsumBL (jL + 1) mid le_rfl, ← hsumBR mid hi' le_rfl, add_assoc,
            treeSumB_split N h3 (le_of_lt hmid2)]
        · rw [Option.map_eq_some_iff] at hR
          rcases hR with ⟨⟨cR, iR, jR⟩, hR', heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          obtain ⟨h1, h2, h3, hactI, hactJ, hcR⟩ := hRP1 cR iR jR hR'
          refine ⟨by omega, h2, h3, by rwa [hgetR iR h1], by rwa [hgetR jR (by omega)], ?_⟩
          simp only [treePairCost] at hcR ⊢
          rw [hcR, hLB, ← hsumBL lo' mid le_rfl, ← hsumBR mid iR le_rfl,
            ← hsumRR (iR + 1) jR (by omega), ← hsumBR (jR + 1) hi' (by omega)]
          have hs := treeSumB_split N (le_of_lt hmid1) h1
          omega
      · cases hBL : L.summary.bestLeft with
        | none => simp [hBL] at hCross
        | some pL =>
          cases hBR : R.summary.bestRight with
          | none => simp [hBL, hBR] at hCross
          | some pR =>
            simp only [hBL, hBR, Option.some.injEq, Prod.mk.injEq] at hCross
            rcases hCross with ⟨rfl, rfl, rfl⟩
            obtain ⟨hL1, hL2, hactI, hcL⟩ := hLL1 pL.1 pL.2 hBL
            obtain ⟨hR1, hR2, hactJ, hcR⟩ := hRR1 pR.1 pR.2 hBR
            refine ⟨hL1, by omega, hR2, by rwa [hgetL pL.2 hL2], by rwa [hgetR pR.2 hR1], ?_⟩
            simp only [treePairCost]
            rw [hcL, hcR, ← hsumBL lo' pL.2 (le_of_lt hL2), ← hsumRL (pL.2 + 1) mid le_rfl,
              ← hsumRR mid pR.2 le_rfl, ← hsumBR (pR.2 + 1) hi' (by omega)]
            have hs := treeSumR_split N hL2 hR1
            have hmul : wR * treeSumR N (pL.2 + 1) mid + wR * treeSumR N mid pR.2 =
                wR * treeSumR N (pL.2 + 1) pR.2 := by rw [← mul_add, hs]
            omega
    · -- bestPair optimality
      intro i j hlo hij hhi hactI hactJ
      by_cases hjL : j < mid
      · have hactIL : (L.getLeaf i).active = true := by rwa [← hgetL i (by omega)]
        have hactJL : (L.getLeaf j).active = true := by rwa [← hgetL j hjL]
        obtain ⟨cL, i', j', hL', hcL⟩ := hLP2 i j hlo hij hjL hactIL hactJL
        have hmap : L.summary.bestPair.map (fun p ↦ (p.1 + R.summary.totB, p.2)) =
            some (cL + R.summary.totB, i', j') := by simp [hL']
        obtain ⟨v1, hv1, hle1⟩ := optMin_le_left hmap
        obtain ⟨⟨c, i'', j''⟩, hopt, hle2⟩ := optMin_le_left hv1
        refine ⟨c, i'', j'', hopt, ?_⟩
        simp only [treePairCost] at hcL ⊢
        have heq_rhs : treeSumB L lo' i + wR * treeSumR L (i + 1) j + treeSumB L (j + 1) mid +
            R.summary.totB =
            treeSumB N lo' i + wR * treeSumR N (i + 1) j + treeSumB N (j + 1) hi' := by
          rw [hRB, ← hsumBL lo' i (by omega), ← hsumRL (i + 1) j (le_of_lt hjL),
            ← hsumBL (j + 1) mid le_rfl, ← hsumBR mid hi' le_rfl, add_assoc,
            treeSumB_split N hjL (le_of_lt hmid2)]
        omega
      · by_cases hiR : mid ≤ i
        · have hactIR : (R.getLeaf i).active = true := by rwa [← hgetR i hiR]
          have hactJR : (R.getLeaf j).active = true := by rwa [← hgetR j (by omega)]
          obtain ⟨cR, i', j', hR', hcR⟩ := hRP2 i j hiR hij hhi hactIR hactJR
          have hmap : R.summary.bestPair.map (fun p ↦ (L.summary.totB + p.1, p.2)) =
              some (L.summary.totB + cR, i', j') := by simp [hR']
          obtain ⟨v1, hv1, hle1⟩ := optMin_le_right hmap
          obtain ⟨⟨c, i'', j''⟩, hopt, hle2⟩ := optMin_le_left hv1
          refine ⟨c, i'', j'', hopt, ?_⟩
          simp only [treePairCost] at hcR ⊢
          have heq_rhs : L.summary.totB +
              (treeSumB R mid i + wR * treeSumR R (i + 1) j + treeSumB R (j + 1) hi') =
              treeSumB N lo' i + wR * treeSumR N (i + 1) j + treeSumB N (j + 1) hi' := by
            rw [hLB, ← hsumBL lo' mid le_rfl, ← hsumBR mid i le_rfl,
              ← hsumRR (i + 1) j (by omega), ← hsumBR (j + 1) hi' (by omega)]
            have hs := treeSumB_split N (le_of_lt hmid1) hiR
            omega
          omega
        · -- Cross case: `i < mid ≤ j`
          have hiL : i < mid := by omega
          have hjR : mid ≤ j := by omega
          have hactIL : (L.getLeaf i).active = true := by rwa [← hgetL i hiL]
          have hactJR : (R.getLeaf j).active = true := by rwa [← hgetR j hjR]
          obtain ⟨cL, i', hL', hcL⟩ := hLL2 i hlo hiL hactIL
          obtain ⟨cR, j', hR', hcR⟩ := hRR2 j hjR hhi hactJR
          have hcross : (match L.summary.bestLeft, R.summary.bestRight with
              | some pL, some pR => some (pL.1 + pR.1, pL.2, pR.2)
              | _, _ => none) = some (cL + cR, i', j') := by
            simp [hL', hR']
          obtain ⟨⟨c, i'', j''⟩, hopt, hle⟩ := optMin_le_right hcross
          refine ⟨c, i'', j'', hopt, ?_⟩
          simp only [treePairCost]
          have heq_rhs : (treeSumB L lo' i + wR * treeSumR L (i + 1) mid) +
              (wR * treeSumR R mid j + treeSumB R (j + 1) hi') =
              treeSumB N lo' i + wR * treeSumR N (i + 1) j + treeSumB N (j + 1) hi' := by
            rw [← hsumBL lo' i (le_of_lt hiL), ← hsumRL (i + 1) mid le_rfl,
              ← hsumRR mid j le_rfl, ← hsumBR (j + 1) hi' (by omega)]
            have hs := treeSumR_split N hiL hjR
            have hmul : wR * treeSumR N (i + 1) mid + wR * treeSumR N mid j =
                wR * treeSumR N (i + 1) j := by rw [← mul_add, hs]
            omega
          omega

/-- Exact specification of the root's `bestPair` for any valid `SweepTree`. -/
theorem SweepTree.valid_bestPair_spec {wR lo hi : ℕ} {t : SweepTree} (hv : t.Valid wR lo hi) :
    (∀ c i j, t.summary.bestPair = some (c, i, j) →
      lo ≤ i ∧ i ≤ j ∧ j < hi ∧
      (t.getLeaf i).active = true ∧ (t.getLeaf j).active = true ∧
      c = treePairCost wR t lo hi i j) ∧
    (∀ i j, lo ≤ i → i ≤ j → j < hi →
      (t.getLeaf i).active = true → (t.getLeaf j).active = true →
      ∃ c i' j', t.summary.bestPair = some (c, i', j') ∧
        c ≤ treePairCost wR t lo hi i j) :=
  let h := t.valid_summary_spec hv
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### `O(N)` Construction and `O(log N)` Single-Slot Update -/

/-- Builds a valid `SweepTree` over `[lo, hi)` from an initial array of `SweepLeaf`s in `O(hi - lo)`
ticks. -/
def buildSweepTreeM (wR : ℕ) (init : Array SweepLeaf) (lo hi : ℕ) : TimeM ℕ SweepTree :=
  if h : lo + 1 < hi then
    do
      let mid := (lo + hi) / 2
      let L ← buildSweepTreeM wR init lo mid
      let R ← buildSweepTreeM wR init mid hi
      tick1
      pure (.node lo hi (SweepSummary.combine wR L.summary R.summary) L R)
  else
    do
      tick1
      pure (.leaf lo (init.getD lo SweepLeaf.inactive))
termination_by hi - lo
decreasing_by all_goals omega

/-- Specification and `O(hi - lo)` time bound of `buildSweepTreeM`. -/
theorem buildSweepTreeM_spec (wR : ℕ) (init : Array SweepLeaf) (lo hi : ℕ) (hlt : lo < hi) :
    let t := (buildSweepTreeM wR init lo hi).ret
    t.Valid wR lo hi ∧
    (∀ i, lo ≤ i → i < hi → t.getLeaf i = init.getD i SweepLeaf.inactive) ∧
    t.height ≤ Nat.clog 2 (hi - lo) ∧
    (buildSweepTreeM wR init lo hi).time ≤ 2 * (hi - lo) - 1 := by
  fun_induction buildSweepTreeM wR init lo hi with
  | case1 lo hi h mid ihL ihR =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      time_tick1, add_zero]
    have hmid1 : lo < mid := by omega
    have hmid2 : mid < hi := by omega
    obtain ⟨hvL, hgL, hhL, htL⟩ := ihL hmid1
    obtain ⟨hvR, hgR, hhR, htR⟩ := ihR hmid2
    refine ⟨⟨rfl, rfl, h, hvL, hvR, rfl⟩, ?_, ?_, ?_⟩
    · intro i hlo hhi
      dsimp only [SweepTree.getLeaf]
      split_ifs with hlti
      · exact hgL i hlo hlti
      · exact hgR i (by omega) hhi
    · simp only [SweepTree.height]
      have hd : 1 < hi - lo := by omega
      rw [Nat.clog_of_one_lt (by omega : 1 < 2) hd]
      have hdiv : (hi - lo + 2 - 1) / 2 = (hi - lo + 1) / 2 := by omega
      rw [hdiv]
      have hc1 : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hc2 : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega
    · omega
  | case2 lo hi h =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      time_tick1, add_zero]
    refine ⟨⟨by omega, rfl⟩, fun i hlo hhi ↦ ?_, by simp [SweepTree.height], by omega⟩
    have : i = lo := by omega
    subst this
    rfl

/-- Updates a single slot `pos` in `SweepTree` to `v` in `O(t.height)` ticks. -/
def sweepTreeSetM (wR pos : ℕ) (v : SweepLeaf) : SweepTree → TimeM ℕ SweepTree
  | .leaf idx _ => do
    tick1
    pure (.leaf idx v)
  | .node lo hi _ L R => do
    tick1
    if pos < (lo + hi) / 2 then
      let L' ← sweepTreeSetM wR pos v L
      pure (.node lo hi (SweepSummary.combine wR L'.summary R.summary) L' R)
    else
      let R' ← sweepTreeSetM wR pos v R
      pure (.node lo hi (SweepSummary.combine wR L.summary R'.summary) L R')

/-- Specification and `O(t.height)` time bound of `sweepTreeSetM`. -/
theorem sweepTreeSetM_spec (wR pos : ℕ) (v : SweepLeaf) {lo hi : ℕ} {t : SweepTree}
    (hv : t.Valid wR lo hi) (hlo : lo ≤ pos) (hhi : pos < hi) :
    let t' := (sweepTreeSetM wR pos v t).ret
    t'.Valid wR lo hi ∧
    t'.height = t.height ∧
    (∀ i, lo ≤ i → i < hi → t'.getLeaf i = if i = pos then v else t.getLeaf i) ∧
    (sweepTreeSetM wR pos v t).time ≤ t.height + 1 := by
  induction t generalizing lo hi with
  | leaf idx val =>
    rcases hv with ⟨h1, rfl⟩
    have hpeq : pos = idx := by omega
    subst hpeq
    dsimp only
    simp only [sweepTreeSetM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero, SweepTree.height]
    refine ⟨⟨h1, rfl⟩, trivial, fun i hlo' hhi' ↦ ?_, by omega⟩
    have : i = pos := by omega
    subst this
    simp [SweepTree.getLeaf]
  | node lo' hi' s L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, rfl⟩
    subst hlo_eq; subst hhi_eq
    dsimp only
    simp only [sweepTreeSetM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
    by_cases hltp : pos < (lo' + hi') / 2
    · simp only [hltp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, add_zero]
      obtain ⟨hvL', hhL', hgL', htL'⟩ := ihL hvL hlo hltp
      refine ⟨⟨rfl, rfl, hlt, hvL', hvR, rfl⟩, ?_, ?_, ?_⟩
      · simp [SweepTree.height, hhL']
      · intro i hlo' hhi'
        dsimp only [SweepTree.getLeaf]
        by_cases hlti : i < (lo' + hi') / 2
        · simp only [hlti, ↓reduceIte]; exact hgL' i hlo' hlti
        · have hne : i ≠ pos := by omega
          simp only [hlti, hne, ↓reduceIte]
      · simp only [SweepTree.height]; omega
    · simp only [hltp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, add_zero]
      obtain ⟨hvR', hhR', hgR', htR'⟩ := ihR hvR (by omega) hhi
      refine ⟨⟨rfl, rfl, hlt, hvL, hvR', rfl⟩, ?_, ?_, ?_⟩
      · simp [SweepTree.height, hhR']
      · intro i hlo' hhi'
        dsimp only [SweepTree.getLeaf]
        by_cases hlti : i < (lo' + hi') / 2
        · have hne : i ≠ pos := by omega
          simp only [hlti, hne, ↓reduceIte]
        · simp only [hlti, ↓reduceIte]; exact hgR' i (by omega) hhi'
      · simp only [SweepTree.height]; omega

end Papers.arxiv_2401_02897
