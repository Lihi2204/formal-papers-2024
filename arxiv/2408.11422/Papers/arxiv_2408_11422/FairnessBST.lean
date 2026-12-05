module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyros Angelopoulos, Christoph Dürr, Alex
   Elenter, Georgii Melidi, "Scenario-Based Robust Optimization of Tree Structures",
   arXiv:2408.11422, https://arxiv.org/abs/2408.11422. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11422.FairnessBSTBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fairness and Pareto-Optimal Regret DP (Section 4.1) and Remark 13

This module formalizes the node loss function (`main.tex:673-676`), the executable Pareto-frontier
dynamic program (`main.tex:690-706`), Lemma 12 for `smallestAlpha`, the `O(n^5 log^2 n)` and
`O(n^{1+2k} log^{2k-2} n)` complexity bounds, and Remark 13 of
Angelopoulos, Dürr, Elenter, and Melidi (`arXiv:2408.11422`).

## Main definitions

* `regretLoss`: node loss `\mathrm{loss}(m_1, m_0, m_2)` (`main.tex:673-676`).
* `dpMinOneRegret`, `smallestAlpha`: executable DP and smallest `0`-regret achieving `0` `1`-regret.
* `FairnessConjecture`: open experimental conjecture of Remark 13 (`Prop` definition, not an axiom).

## Main results

* `subRegret_node`: telescoping regret decomposition (`main.tex:672-686`).
* `dpMinOneRegret_spec`, `dpMinOneRegret_antitone`, `mem_paretoFront_iff_dp`: DP correctness and
  Pareto-frontier characterization (`main.tex:690-702`).
* `smallestAlpha_le`: Lemma 12 upper bound on `smallestAlpha s`.
* `dpStepCount_le`, `dpMultiStepCount_le`: 2-scenario and `k`-scenario DP complexity bounds.
* `fairnessConjecture_of_countOnes_le_one`, `fairnessConjecture_of_countZeros_le_one`: base cases.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.DataStructure.SearchTree
open Cslib.Algorithms.Lean.OptimalBST

/-! ## Section 4.1: Loss Function and Pareto-Frontier DP -/

/-- Node loss `\mathrm{loss}(m_1, m_0, m_2)` (`main.tex:673-676`): increase in scenario cost caused
by splitting `m_1 + m_0 + m_2` keys into a root indicator `m_0 ∈ {0, 1}` and left/right subtrees
of sizes `m_1, m_2`. -/
@[expose] def regretLoss (m₁ m₀ m₂ : ℕ) : ℕ :=
  m₁ + m₀ + m₂ + uniformOptBSTCost m₁ + uniformOptBSTCost m₂ -
    uniformOptBSTCost (m₁ + m₀ + m₂)

/-- Nonnegativity of `regretLoss` for `m₀ ≤ 1` (`main.tex:674`): no `ℕ` subtraction underflow. -/
theorem regretLoss_add_cancel {m₁ m₀ m₂ : ℕ} (hm₀ : m₀ ≤ 1) :
    uniformOptBSTCost (m₁ + m₀ + m₂) ≤
      m₁ + m₀ + m₂ + uniformOptBSTCost m₁ + uniformOptBSTCost m₂ := by
  let t₁ := buildCompleteBST 0 m₁
  let t₂ := buildCompleteBST (m₁ + m₀) (m₁ + m₀ + m₂)
  have ht₁ : IsBST 0 m₁ t₁ := buildCompleteBST_isBST (Nat.zero_le m₁)
  have ht₂ : IsBST (m₁ + m₀) (m₁ + m₀ + m₂) t₂ := buildCompleteBST_isBST (by omega)
  let S := Ioc 0 (m₁ + m₀ + m₂)
  let L : ℕ → ℕ := fun x =>
    if x ≤ m₁ then 1 + searchVisits x t₁
    else if x ≤ m₁ + m₀ then 1
    else 1 + searchVisits x t₂
  have hcap : ∀ k, (S.filter fun x => L x ≤ k).card ≤ 2 ^ k - 1 := by
    intro k
    cases k with
    | zero =>
      have hempty : (S.filter fun x => L x ≤ 0) = ∅ := by
        rw [filter_eq_empty_iff]; intro x _; simp only [L]; split_ifs <;> omega
      rw [hempty, card_empty]; omega
    | succ k =>
      have hsub : (S.filter fun x => L x ≤ k + 1) ⊆
          ((Ioc 0 m₁).filter fun x => searchVisits x t₁ ≤ k) ∪
          (Ioc m₁ (m₁ + m₀)) ∪
          ((Ioc (m₁ + m₀) (m₁ + m₀ + m₂)).filter fun x => searchVisits x t₂ ≤ k) := by
        intro x hx
        simp only [S, mem_filter, mem_Ioc, mem_union, L] at hx ⊢
        by_cases h1 : x ≤ m₁
        · rw [ite_eq_left h1] at hx
          left; left; exact ⟨⟨hx.1.1, h1⟩, by omega⟩
        · by_cases h2 : x ≤ m₁ + m₀
          · left; right; exact ⟨by omega, h2⟩
          · rw [ite_eq_right h1, ite_eq_right h2] at hx
            right; exact ⟨⟨by omega, hx.1.2⟩, by omega⟩
      have hu := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      have h1 := card_searchVisits_le_two_pow_sub_one ht₁ k
      have h2 := card_searchVisits_le_two_pow_sub_one ht₂ k
      have hmid : (Ioc m₁ (m₁ + m₀)).card ≤ 1 := by rw [Nat.card_Ioc]; omega
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
  have hopt := uniformOptBSTCost_le_of_cumcap S L hcap
  rw [show S.card = m₁ + m₀ + m₂ by simp [S]] at hopt
  have hpart : S = Ioc 0 m₁ ∪ (Ioc m₁ (m₁ + m₀) ∪ Ioc (m₁ + m₀) (m₁ + m₀ + m₂)) := by
    ext x; simp only [S, mem_Ioc, mem_union]; omega
  have hd1 : Disjoint (Ioc 0 m₁) (Ioc m₁ (m₁ + m₀) ∪ Ioc (m₁ + m₀) (m₁ + m₀ + m₂)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc, mem_union] at hx1 hx2; omega
  have hd2 : Disjoint (Ioc m₁ (m₁ + m₀)) (Ioc (m₁ + m₀) (m₁ + m₀ + m₂)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2] at hopt
  have hs1 : ∑ x ∈ Ioc 0 m₁, L x = m₁ + uniformOptBSTCost m₁ := by
    have h1 : ∀ x ∈ Ioc 0 m₁, L x = 1 + searchVisits x t₁ := fun x hx => by
      simp only [L, ite_eq_left (mem_Ioc.1 hx).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
      smul_eq_mul, mul_one, Nat.sub_zero, buildCompleteBST_cost (Nat.zero_le m₁), Nat.sub_zero]
  have hs2 : ∑ x ∈ Ioc m₁ (m₁ + m₀), L x = m₀ := by
    have h1 : ∀ x ∈ Ioc m₁ (m₁ + m₀), L x = 1 := fun x hx => by
      rw [mem_Ioc] at hx
      simp only [L, ite_eq_right (by omega : ¬ x ≤ m₁), ite_eq_left hx.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]; omega
  have hs3 : ∑ x ∈ Ioc (m₁ + m₀) (m₁ + m₀ + m₂), L x = m₂ + uniformOptBSTCost m₂ := by
    have h1 : ∀ x ∈ Ioc (m₁ + m₀) (m₁ + m₀ + m₂), L x = 1 + searchVisits x t₂ := fun x hx => by
      rw [mem_Ioc] at hx
      simp only [L, ite_eq_right (by omega : ¬ x ≤ m₁), ite_eq_right (by omega : ¬ x ≤ m₁ + m₀)]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
      smul_eq_mul, mul_one, buildCompleteBST_cost (by omega)]
    have : m₁ + m₀ + m₂ - (m₁ + m₀) = m₂ := by omega
    rw [this]
  rw [hs1, hs2, hs3] at hopt
  omega

/-- Telescoping regret identity (`main.tex:672-686`): at any internal node `r` of a valid BST, the
regret of scenario `b` decomposes into the root loss plus the left and right subtree regrets. -/
theorem subRegret_node (b : Bool) (s : List Bool) {lo hi r : ℕ} {l rTree : BinaryTree ℕ}
    (hlo : lo < r) (hhi : r ≤ hi) (hl : IsBST lo (r - 1) l) (hr : IsBST r hi rTree) :
    subRegret b s lo hi (.node r l rTree) =
      regretLoss (subCount b s lo (r - 1)) (if s.getD (r - 1) (!b) = b then 1 else 0)
        (subCount b s r hi) +
      subRegret b s lo (r - 1) l + subRegret b s r hi rTree := by
  set m₁ := subCount b s lo (r - 1) with hm1_def
  set m₀ := if s.getD (r - 1) (!b) = b then 1 else 0
  set m₂ := subCount b s r hi with hm2_def
  have hpart : Ioc lo hi = Ioc lo (r - 1) ∪ ({r} ∪ Ioc r hi) := by
    ext x; simp only [mem_Ioc, mem_union, mem_singleton]; omega
  have hd1 : Disjoint (Ioc lo (r - 1)) ({r} ∪ Ioc r hi) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_Ioc, mem_union, mem_singleton] at hx1 hx2
    omega
  have hd2 : Disjoint ({r} : Finset ℕ) (Ioc r hi) := by
    rw [Finset.disjoint_singleton_left, mem_Ioc]; omega
  have hcnt : subCount b s lo hi = m₁ + m₀ + m₂ := by
    rw [subCount_eq_card, hpart, Finset.filter_union,
      Finset.card_union_of_disjoint (hd1.mono (filter_subset _ _) (filter_subset _ _)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (hd2.mono (filter_subset _ _) (filter_subset _ _))]
    have hsing : (({r} : Finset ℕ).filter fun x => s.getD (x - 1) (!b) = b).card = m₀ := by
      rw [Finset.filter_singleton]; dsimp only [m₀]; split_ifs <;> simp
    rw [hsing, ← subCount_eq_card, ← subCount_eq_card]
    change m₁ + (m₀ + m₂) = m₁ + m₀ + m₂; omega
  have hcost : subCost b s lo hi (.node r l rTree) =
      (m₁ + m₀ + m₂) + subCost b s lo (r - 1) l + subCost b s r hi rTree := by
    conv_lhs => rw [subCost_eq_sum]
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have hroot :
        (if s.getD (r - 1) (!b) = b then searchVisits r (.node r l rTree) else 0) = m₀ := by
      simp [searchVisits, m₀]
    have hsum_l :
        ∑ x ∈ Ioc lo (r - 1),
            (if s.getD (x - 1) (!b) = b then searchVisits x (.node r l rTree) else 0) =
          m₁ + subCost b s lo (r - 1) l := by
      have hm1_sum :
          m₁ = ∑ x ∈ Ioc lo (r - 1), if s.getD (x - 1) (!b) = b then 1 else 0 := by
        rw [hm1_def, subCount_eq_card, Finset.sum_boole, Nat.cast_id]
      rw [hm1_sum, subCost_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mem_Ioc] at hx
      simp only [searchVisits, ite_eq_left (by omega : x < r)]
      split_ifs <;> omega
    have hsum_r :
        ∑ x ∈ Ioc r hi,
            (if s.getD (x - 1) (!b) = b then searchVisits x (.node r l rTree) else 0) =
          m₂ + subCost b s r hi rTree := by
      have hm2_sum :
          m₂ = ∑ x ∈ Ioc r hi, if s.getD (x - 1) (!b) = b then 1 else 0 := by
        rw [hm2_def, subCount_eq_card, Finset.sum_boole, Nat.cast_id]
      rw [hm2_sum, subCost_eq_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mem_Ioc] at hx
      simp only [searchVisits, ite_eq_right (by omega : ¬ x < r), ite_eq_left (by omega : r < x)]
      split_ifs <;> omega
    rw [hroot, hsum_l, hsum_r]; omega
  have hlb1 := uniformOptBSTCost_le_subCost hl b s
  have hlb2 := uniformOptBSTCost_le_subCost hr b s
  have hloss := regretLoss_add_cancel (m₁ := m₁) (m₀ := m₀) (m₂ := m₂)
    (by simp only [m₀]; split_ifs <;> omega)
  rw [subRegret_eq_sub, subRegret_eq_sub, subRegret_eq_sub]
  unfold regretLoss
  rw [hcnt, hcost]
  rw [← hm1_def] at hlb1 ⊢
  rw [← hm2_def] at hlb2 ⊢
  omega

/-- Option minimum helper for the Pareto-frontier dynamic program. -/
private def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private theorem optMin_le_left {x y : Option ℕ} {a : ℕ} (hx : x = some a) :
    ∃ c, optMin x y = some c ∧ c ≤ a := by
  subst hx
  cases y with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b => exact ⟨min a b, rfl, min_le_left _ _⟩

private theorem optMin_le_right {x y : Option ℕ} {b : ℕ} (hy : y = some b) :
    ∃ c, optMin x y = some c ∧ c ≤ b := by
  subst hy
  cases x with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a => exact ⟨min a b, rfl, min_le_right _ _⟩

private theorem optMin_eq_some_iff {x y : Option ℕ} {c : ℕ} :
    optMin x y = some c → (x = some c ∨ y = some c) := by
  cases x with
  | none => intro h; right; exact h
  | some a =>
    cases y with
    | none => intro h; left; exact h
    | some b =>
      intro h
      simp only [optMin, Option.some.injEq] at h
      rcases min_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; rw [hm] at h; exact congrArg some h
      · right; rw [hm] at h; exact congrArg some h

private theorem foldl_optMin_le {ι : Type*} (f : ι → Option ℕ) (l : List ι) :
    ∀ acc, (∀ a, acc = some a → ∃ c, l.foldl (fun m x => optMin m (f x)) acc = some c ∧ c ≤ a) ∧
      (∀ x ∈ l, ∀ b, f x = some b →
        ∃ c, l.foldl (fun m x => optMin m (f x)) acc = some c ∧ c ≤ b) := by
  induction l with
  | nil =>
    intro acc
    exact ⟨fun a h => ⟨a, h, le_rfl⟩, fun _ hx => by simp at hx⟩
  | cons y ys ih =>
    intro acc
    refine ⟨fun a h => ?_, fun x hx b hfx => ?_⟩
    · obtain ⟨c1, hc1, hle1⟩ := optMin_le_left (y := f y) h
      obtain ⟨c2, hc2, hle2⟩ := (ih (optMin acc (f y))).1 c1 hc1
      exact ⟨c2, hc2, hle2.trans hle1⟩
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · obtain ⟨c1, hc1, hle1⟩ := optMin_le_right (x := acc) hfx
        obtain ⟨c2, hc2, hle2⟩ := (ih (optMin acc (f x))).1 c1 hc1
        exact ⟨c2, hc2, hle2.trans hle1⟩
      · exact (ih (optMin acc (f y))).2 x hmem b hfx

private theorem foldl_optMin_eq_some {ι : Type*} (f : ι → Option ℕ) (l : List ι) :
    ∀ acc c, l.foldl (fun m x => optMin m (f x)) acc = some c →
      acc = some c ∨ ∃ x ∈ l, f x = some c := by
  induction l with
  | nil => intro acc c h; left; exact h
  | cons y ys ih =>
    intro acc c h
    rcases ih (optMin acc (f y)) c h with hacc | ⟨x, hx, hfx⟩
    · rcases optMin_eq_some_iff hacc with h1 | h2
      · left; exact h1
      · right; exact ⟨y, List.mem_cons_self, h2⟩
    · right; exact ⟨x, List.mem_cons_of_mem y hx, hfx⟩

private theorem foldl_optMin_assoc {ι : Type*} (f : ι → Option ℕ) (l : List ι) (acc : Option ℕ) :
    l.foldl (fun m x => optMin m (f x)) acc =
      optMin acc (l.foldl (fun m x => optMin m (f x)) none) := by
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih, ih (optMin none (f x))]
    cases acc <;> cases f x <;> cases xs.foldl (fun m y => optMin m (f y)) none <;>
      simp [optMin, min_assoc]

/-- Executable recursive DP (`main.tex:690-702`) returning `some β` where `β` is the minimum
`1`-regret on subinterval `(lo, hi]` achievable with `0`-regret at most `α`. -/
def dpMinOneRegretOpt (s : List Bool) (lo hi α : ℕ) : Option ℕ :=
  if _h : lo < hi then
    (List.range (hi - lo)).foldl (fun best offset =>
      let r := lo + offset + 1
      if _hr : r ≤ hi then
        let a₁ := subCount false s lo (r - 1)
        let a₀ := if s.getD (r - 1) true = false then 1 else 0
        let a₂ := subCount false s r hi
        let loss0 := regretLoss a₁ a₀ a₂
        let b₁ := subCount true s lo (r - 1)
        let b₀ := if s.getD (r - 1) false = true then 1 else 0
        let b₂ := subCount true s r hi
        let loss1 := regretLoss b₁ b₀ b₂
        if loss0 ≤ α then
          let rem := α - loss0
          (List.range (rem + 1)).foldl (fun best' α₁ =>
            let val := match dpMinOneRegretOpt s lo (r - 1) α₁,
                             dpMinOneRegretOpt s r hi (rem - α₁) with
              | some v₁, some v₂ => some (v₁ + loss1 + v₂)
              | _, _ => none
            optMin best' val) best
        else best
      else best) none
  else some 0
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Executable DP function `f(s, α)` (`main.tex:690-702`): minimum `1`-regret of any BST for `s`
with `0`-regret at most `α`. -/
def dpMinOneRegret (s : List Bool) (α : ℕ) : ℕ :=
  (dpMinOneRegretOpt s 0 s.length α).getD 0

private theorem dpMinOneRegretOpt_sound :
    ∀ k (s : List Bool) lo hi α β, hi - lo = k → lo ≤ hi →
      dpMinOneRegretOpt s lo hi α = some β →
      ∃ t : BinaryTree ℕ, IsBST lo hi t ∧
        subRegret false s lo hi t ≤ α ∧ subRegret true s lo hi t = β := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s lo hi α β hk hle hdp
    rw [dpMinOneRegretOpt] at hdp
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt] at hdp
      -- Express outer foldl as a `foldl optMin` over `offset ∈ range (hi - lo)`.
      let stepInner (offset : ℕ) : Option ℕ :=
        let r := lo + offset + 1
        if r ≤ hi then
          let a₁ := subCount false s lo (r - 1)
          let a₀ := if s.getD (r - 1) true = false then 1 else 0
          let a₂ := subCount false s r hi
          let loss0 := regretLoss a₁ a₀ a₂
          let b₁ := subCount true s lo (r - 1)
          let b₀ := if s.getD (r - 1) false = true then 1 else 0
          let b₂ := subCount true s r hi
          let loss1 := regretLoss b₁ b₀ b₂
          if loss0 ≤ α then
            let rem := α - loss0
            (List.range (rem + 1)).foldl (fun best' α₁ =>
              let val := match dpMinOneRegretOpt s lo (r - 1) α₁,
                               dpMinOneRegretOpt s r hi (rem - α₁) with
                | some v₁, some v₂ => some (v₁ + loss1 + v₂)
                | _, _ => none
              optMin best' val) none
          else none
        else none
      have houter : ∀ (l : List ℕ) (acc : Option ℕ),
          l.foldl (fun best offset =>
            let r := lo + offset + 1
            if _hr : r ≤ hi then
              let a₁ := subCount false s lo (r - 1)
              let a₀ := if s.getD (r - 1) true = false then 1 else 0
              let a₂ := subCount false s r hi
              let loss0 := regretLoss a₁ a₀ a₂
              let b₁ := subCount true s lo (r - 1)
              let b₀ := if s.getD (r - 1) false = true then 1 else 0
              let b₂ := subCount true s r hi
              let loss1 := regretLoss b₁ b₀ b₂
              if loss0 ≤ α then
                let rem := α - loss0
                (List.range (rem + 1)).foldl (fun best' α₁ =>
                  let val := match dpMinOneRegretOpt s lo (r - 1) α₁,
                                   dpMinOneRegretOpt s r hi (rem - α₁) with
                    | some v₁, some v₂ => some (v₁ + loss1 + v₂)
                    | _, _ => none
                  optMin best' val) best
              else best
            else best) acc =
          l.foldl (fun best offset => optMin best (stepInner offset)) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons offset os ih' =>
          intro acc
          dsimp only [List.foldl]
          have hstep :
              (let r := lo + offset + 1
               if _hr : r ≤ hi then
                 let a₁ := subCount false s lo (r - 1)
                 let a₀ := if s.getD (r - 1) true = false then 1 else 0
                 let a₂ := subCount false s r hi
                 let loss0 := regretLoss a₁ a₀ a₂
                 let b₁ := subCount true s lo (r - 1)
                 let b₀ := if s.getD (r - 1) false = true then 1 else 0
                 let b₂ := subCount true s r hi
                 let loss1 := regretLoss b₁ b₀ b₂
                 if loss0 ≤ α then
                   let rem := α - loss0
                   (List.range (rem + 1)).foldl (fun best' α₁ =>
                     let val := match dpMinOneRegretOpt s lo (r - 1) α₁,
                                      dpMinOneRegretOpt s r hi (rem - α₁) with
                       | some v₁, some v₂ => some (v₁ + loss1 + v₂)
                       | _, _ => none
                     optMin best' val) acc
                 else acc
               else acc) = optMin acc (stepInner offset) := by
            dsimp only [stepInner]
            by_cases h1 : lo + offset + 1 ≤ hi
            · rw [dite_eq_left h1, ite_eq_left h1]
              by_cases h2 : regretLoss (subCount false s lo (lo + offset + 1 - 1))
                  (if s.getD (lo + offset + 1 - 1) true = false then 1 else 0)
                  (subCount false s (lo + offset + 1) hi) ≤ α
              · rw [ite_eq_left h2, ite_eq_left h2]
                exact foldl_optMin_assoc _ _ acc
              · rw [ite_eq_right h2, ite_eq_right h2]; cases acc <;> rfl
            · rw [dite_eq_right h1, ite_eq_right h1]; cases acc <;> rfl
          rw [hstep, ih']
      rw [houter] at hdp
      rcases foldl_optMin_eq_some stepInner (List.range (hi - lo)) none β hdp with
        hnone | ⟨off, hoff, hval⟩
      · cases hnone
      · dsimp only [stepInner] at hval
        set r := lo + off + 1
        by_cases hr : r ≤ hi
        · rw [ite_eq_left hr] at hval
          set loss0 := regretLoss (subCount false s lo (r - 1))
            (if s.getD (r - 1) true = false then 1 else 0) (subCount false s r hi)
          set loss1 := regretLoss (subCount true s lo (r - 1))
            (if s.getD (r - 1) false = true then 1 else 0) (subCount true s r hi)
          by_cases hloss : loss0 ≤ α
          · rw [ite_eq_left hloss] at hval
            set rem := α - loss0
            rcases foldl_optMin_eq_some _ (List.range (rem + 1)) none β hval with
              hnone | ⟨α₁, hα₁, hpair⟩
            · cases hnone
            · rw [List.mem_range] at hα₁
              cases hv1 : dpMinOneRegretOpt s lo (r - 1) α₁ with
              | none => simp [hv1] at hpair
              | some v₁ =>
                cases hv2 : dpMinOneRegretOpt s r hi (rem - α₁) with
                | none => simp [hv1, hv2] at hpair
                | some v₂ =>
                  simp only [hv1, hv2, Option.some.injEq] at hpair
                  obtain ⟨tl, hbl, h0l, h1l⟩ :=
                    ih (r - 1 - lo) (by omega) s lo (r - 1) α₁ v₁ rfl (by omega) hv1
                  obtain ⟨tr, hbr, h0r, h1r⟩ :=
                    ih (hi - r) (by omega) s r hi (rem - α₁) v₂ rfl hr hv2
                  refine ⟨.node r tl tr, .node (by omega) hr hbl hbr, ?_, ?_⟩
                  · rw [subRegret_node false s (by omega) hr hbl hbr]
                    simp only [Bool.not_false]; omega
                  · rw [subRegret_node true s (by omega) hr hbl hbr]
                    simp only [Bool.not_true]; omega
          · rw [ite_eq_right hloss] at hval; cases hval
        · rw [ite_eq_right hr] at hval; cases hval
    · rw [dite_eq_right hlt] at hdp
      have hβ : β = 0 := Option.some.inj hdp.symm
      have heq : hi = lo := by omega
      subst hβ
      rw [heq]
      exact ⟨.nil, .nil lo, by rw [subRegret_self]; exact Nat.zero_le _, subRegret_self _ _ _ _⟩

private theorem dpMinOneRegretOpt_le_of_tree :
    ∀ k (s : List Bool) lo hi α (t : BinaryTree ℕ), hi - lo = k →
      IsBST lo hi t → subRegret false s lo hi t ≤ α →
      ∃ β, dpMinOneRegretOpt s lo hi α = some β ∧ β ≤ subRegret true s lo hi t := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s lo hi α t hk ht h0
    rw [dpMinOneRegretOpt]
    cases ht with
    | nil =>
      rw [dite_eq_right (lt_irrefl lo)]
      exact ⟨0, rfl, Nat.zero_le _⟩
    | @node lo hi r l rTree hlo hhi hl hr =>
      rw [dite_eq_left (lt_of_lt_of_le hlo hhi)]
      have h0_node := subRegret_node false s hlo hhi hl hr
      have h1_node := subRegret_node true s hlo hhi hl hr
      simp only [Bool.not_false] at h0_node
      simp only [Bool.not_true] at h1_node
      set loss0 := regretLoss (subCount false s lo (r - 1))
        (if s.getD (r - 1) true = false then 1 else 0) (subCount false s r hi)
      set loss1 := regretLoss (subCount true s lo (r - 1))
        (if s.getD (r - 1) false = true then 1 else 0) (subCount true s r hi)
      have hloss0_le : loss0 ≤ α := by omega
      set rem := α - loss0
      set α₁ := subRegret false s lo (r - 1) l
      have hα₁_le : α₁ ≤ rem := by omega
      have hα₂_le : subRegret false s r hi rTree ≤ rem - α₁ := by omega
      obtain ⟨v₁, hv1, hv1_le⟩ := ih (r - 1 - lo) (by omega) s lo (r - 1) α₁ l rfl hl le_rfl
      obtain ⟨v₂, hv2, hv2_le⟩ := ih (hi - r) (by omega) s r hi (rem - α₁) rTree rfl hr hα₂_le
      -- Same outer-fold decomposition as in `dpMinOneRegretOpt_sound`.
      let stepInner (offset : ℕ) : Option ℕ :=
        let r' := lo + offset + 1
        if r' ≤ hi then
          let l0 := regretLoss (subCount false s lo (r' - 1))
            (if s.getD (r' - 1) true = false then 1 else 0) (subCount false s r' hi)
          let l1 := regretLoss (subCount true s lo (r' - 1))
            (if s.getD (r' - 1) false = true then 1 else 0) (subCount true s r' hi)
          if l0 ≤ α then
            let rm := α - l0
            (List.range (rm + 1)).foldl (fun best' a1 =>
              let val := match dpMinOneRegretOpt s lo (r' - 1) a1,
                               dpMinOneRegretOpt s r' hi (rm - a1) with
                | some x₁, some x₂ => some (x₁ + l1 + x₂)
                | _, _ => none
              optMin best' val) none
          else none
        else none
      have houter : ∀ (l : List ℕ) (acc : Option ℕ),
          l.foldl (fun best offset =>
            let r' := lo + offset + 1
            if _hr : r' ≤ hi then
              let l0 := regretLoss (subCount false s lo (r' - 1))
                (if s.getD (r' - 1) true = false then 1 else 0) (subCount false s r' hi)
              let l1 := regretLoss (subCount true s lo (r' - 1))
                (if s.getD (r' - 1) false = true then 1 else 0) (subCount true s r' hi)
              if l0 ≤ α then
                let rm := α - l0
                (List.range (rm + 1)).foldl (fun best' a1 =>
                  let val := match dpMinOneRegretOpt s lo (r' - 1) a1,
                                   dpMinOneRegretOpt s r' hi (rm - a1) with
                    | some x₁, some x₂ => some (x₁ + l1 + x₂)
                    | _, _ => none
                  optMin best' val) best
              else best
            else best) acc =
          l.foldl (fun best offset => optMin best (stepInner offset)) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons offset os ih' =>
          intro acc; dsimp only [List.foldl]
          have hstep :
              (let r' := lo + offset + 1
               if _hr : r' ≤ hi then
                 let l0 := regretLoss (subCount false s lo (r' - 1))
                   (if s.getD (r' - 1) true = false then 1 else 0) (subCount false s r' hi)
                 let l1 := regretLoss (subCount true s lo (r' - 1))
                   (if s.getD (r' - 1) false = true then 1 else 0) (subCount true s r' hi)
                 if l0 ≤ α then
                   let rm := α - l0
                   (List.range (rm + 1)).foldl (fun best' a1 =>
                     let val := match dpMinOneRegretOpt s lo (r' - 1) a1,
                                      dpMinOneRegretOpt s r' hi (rm - a1) with
                       | some x₁, some x₂ => some (x₁ + l1 + x₂)
                       | _, _ => none
                     optMin best' val) acc
                 else acc
               else acc) = optMin acc (stepInner offset) := by
            dsimp only [stepInner]
            by_cases h1 : lo + offset + 1 ≤ hi
            · rw [dite_eq_left h1, ite_eq_left h1]
              by_cases h2 : regretLoss (subCount false s lo (lo + offset + 1 - 1))
                  (if s.getD (lo + offset + 1 - 1) true = false then 1 else 0)
                  (subCount false s (lo + offset + 1) hi) ≤ α
              · rw [ite_eq_left h2, ite_eq_left h2]
                exact foldl_optMin_assoc _ _ acc
              · rw [ite_eq_right h2, ite_eq_right h2]; cases acc <;> rfl
            · rw [dite_eq_right h1, ite_eq_right h1]; cases acc <;> rfl
          rw [hstep, ih']
      rw [houter]
      have hoff_mem : r - lo - 1 ∈ List.range (hi - lo) := List.mem_range.2 (by omega)
      have hr_eq : lo + (r - lo - 1) + 1 = r := by omega
      have hinner : ∃ c, stepInner (r - lo - 1) = some c ∧ c ≤ v₁ + loss1 + v₂ := by
        dsimp only [stepInner]
        rw [hr_eq, ite_eq_left hhi, ite_eq_left hloss0_le]
        exact (foldl_optMin_le _ (List.range (rem + 1)) none).2 α₁
          (List.mem_range.2 (by omega)) (v₁ + loss1 + v₂) (by
            change (match dpMinOneRegretOpt s lo (r - 1) α₁,
                          dpMinOneRegretOpt s r hi (rem - α₁) with
              | some x₁, some x₂ => some (x₁ + loss1 + x₂)
              | _, _ => none) = some (v₁ + loss1 + v₂)
            rw [hv1, hv2])
      obtain ⟨c, hc, hcle⟩ := hinner
      obtain ⟨β, hβ, hβle⟩ :=
        (foldl_optMin_le stepInner (List.range (hi - lo)) none).2 (r - lo - 1) hoff_mem c hc
      exact ⟨β, hβ, by omega⟩

/-- **Correctness of the Pareto-frontier DP** (`main.tex:690-702`): for every binary string `s` and
every `0`-regret budget `α`, `dpMinOneRegret s α` is attained by a BST with `0`-regret `≤ α` and
is a lower bound on the `1`-regret of every BST with `0`-regret `≤ α`. -/
theorem dpMinOneRegret_spec (s : List Bool) (α : ℕ) :
    (∃ t : BinaryTree ℕ, IsBST 0 s.length t ∧
      zeroRegret s t ≤ α ∧ oneRegret s t = dpMinOneRegret s α) ∧
    (∀ t : BinaryTree ℕ, IsBST 0 s.length t → zeroRegret s t ≤ α →
      dpMinOneRegret s α ≤ oneRegret s t) := by
  obtain ⟨t0, ht0, h0_zero⟩ := exists_zero_subRegret_tree false s (Nat.zero_le _) le_rfl
  obtain ⟨β0, hβ0, _⟩ :=
    dpMinOneRegretOpt_le_of_tree s.length s 0 s.length α t0 (Nat.sub_zero _) ht0 (by omega)
  have hdp_eq : dpMinOneRegret s α = β0 := by simp [dpMinOneRegret, hβ0]
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hz, ho⟩ :=
      dpMinOneRegretOpt_sound s.length s 0 s.length α β0 (Nat.sub_zero _) (Nat.zero_le _) hβ0
    rw [subRegret_false_full] at hz
    rw [subRegret_true_full] at ho
    exact ⟨t, ht, hz, ho.trans hdp_eq.symm⟩
  · intro t ht hz
    rw [← subRegret_false_full] at hz
    obtain ⟨β, hβ, hle⟩ :=
      dpMinOneRegretOpt_le_of_tree s.length s 0 s.length α t (Nat.sub_zero _) ht hz
    rw [hβ0] at hβ
    have hEq := Option.some.inj hβ
    rw [hdp_eq, hEq, ← subRegret_true_full]
    exact hle

/-- Monotonicity (`main.tex:610`): `dpMinOneRegret s α` is non-increasing in `α`. -/
theorem dpMinOneRegret_antitone (s : List Bool) {α₁ α₂ : ℕ} (h : α₁ ≤ α₂) :
    dpMinOneRegret s α₂ ≤ dpMinOneRegret s α₁ := by
  obtain ⟨t, ht, hz, ho⟩ := (dpMinOneRegret_spec s α₁).1
  rw [← ho]
  exact (dpMinOneRegret_spec s α₂).2 t ht (hz.trans h)

/-- **Lemma 12 in terms of `f(s, α)`** (`\label{lemma:smallest.alpha}`, `main.tex:612-616`):
`dpMinOneRegret s (a * ⌊log₂(b + 2)⌋) = 0`, so the smallest `α*` with `f(s, α*) = 0` satisfies
`α* ≤ a * ⌊log₂(b + 2)⌋`. -/
theorem dpMinOneRegret_eq_zero_at_lemma12_bound (s : List Bool) :
    dpMinOneRegret s (countZeros s * Nat.log 2 (countOnes s + 2)) = 0 := by
  obtain ⟨t, ht, h1, h0⟩ := exists_zero_oneRegret_tree_le s
  have hle := (dpMinOneRegret_spec s (countZeros s * Nat.log 2 (countOnes s + 2))).2 t ht h0
  omega

/-- Smallest integer `α*` such that `dpMinOneRegret s α* = 0` (`main.tex:614`). -/
noncomputable def smallestAlpha (s : List Bool) : ℕ :=
  Nat.find (⟨countZeros s * Nat.log 2 (countOnes s + 2),
    dpMinOneRegret_eq_zero_at_lemma12_bound s⟩ : ∃ α, dpMinOneRegret s α = 0)

/-- **Lemma 12 (`smallestAlpha`)** (`\label{lemma:smallest.alpha}`, `main.tex:614-615`):
`smallestAlpha s ≤ countZeros s * Nat.log 2 (countOnes s + 2)`. -/
theorem smallestAlpha_le (s : List Bool) :
    smallestAlpha s ≤ countZeros s * Nat.log 2 (countOnes s + 2) :=
  Nat.find_min' _ (dpMinOneRegret_eq_zero_at_lemma12_bound s)

/-- `dpMinOneRegret s (smallestAlpha s) = 0`. -/
theorem dpMinOneRegret_smallestAlpha (s : List Bool) :
    dpMinOneRegret s (smallestAlpha s) = 0 :=
  Nat.find_spec (⟨countZeros s * Nat.log 2 (countOnes s + 2),
    dpMinOneRegret_eq_zero_at_lemma12_bound s⟩ : ∃ α, dpMinOneRegret s α = 0)

/-- **Pareto frontier characterization** (`main.tex:610`): `(α, β)` lies on the Pareto frontier of
`s` if and only if `β = dpMinOneRegret s α` and either `α = 0` or `dpMinOneRegret s α` strictly
improves over `dpMinOneRegret s (α - 1)`. -/
theorem mem_paretoFront_iff_dp (s : List Bool) (α β : ℕ) :
    ParetoFront s (α, β) ↔
      β = dpMinOneRegret s α ∧ (α = 0 ∨ dpMinOneRegret s α < dpMinOneRegret s (α - 1)) := by
  constructor
  · rintro ⟨⟨t, ht, hzt, hot⟩, hundom⟩
    dsimp only at hzt hot
    have hle : dpMinOneRegret s α ≤ β := by
      rw [← hot]; exact (dpMinOneRegret_spec s α).2 t ht (by omega)
    obtain ⟨t', ht', hz', ho'⟩ := (dpMinOneRegret_spec s α).1
    have hβ_eq : β = dpMinOneRegret s α := by
      by_contra hne
      exact hundom (zeroRegret s t', dpMinOneRegret s α) ⟨t', ht', rfl, ho'⟩
        ⟨hz', hle, fun h => hne (congrArg Prod.snd h).symm⟩
    refine ⟨hβ_eq, ?_⟩
    by_cases hα0 : α = 0
    · left; exact hα0
    · right
      by_contra hnot
      have hge : dpMinOneRegret s (α - 1) ≤ dpMinOneRegret s α := by omega
      obtain ⟨t'', ht'', hz'', ho''⟩ := (dpMinOneRegret_spec s (α - 1)).1
      exact hundom (zeroRegret s t'', dpMinOneRegret s (α - 1)) ⟨t'', ht'', rfl, ho''⟩
        ⟨by omega, by omega, fun h => by
          have := congrArg Prod.fst h; dsimp at this; omega⟩
  · rintro ⟨rfl, hjump⟩
    obtain ⟨t, ht, hz, ho⟩ := (dpMinOneRegret_spec s α).1
    have hz_eq : zeroRegret s t = α := by
      by_contra hne
      have hlt : zeroRegret s t < α := lt_of_le_of_ne hz hne
      rcases hjump with rfl | hstrict
      · omega
      · have hle := (dpMinOneRegret_spec s (α - 1)).2 t ht (by omega)
        omega
    refine ⟨⟨t, ht, hz_eq, ho⟩, ?_⟩
    rintro ⟨α', β'⟩ ⟨t', ht', hz', ho'⟩ ⟨h1, h2, hne⟩
    dsimp only at hz' ho' h1 h2
    have hle_α : dpMinOneRegret s α ≤ β' := by
      rw [← ho']; exact (dpMinOneRegret_spec s α).2 t' ht' (by omega)
    have hβ'_eq : β' = dpMinOneRegret s α := by omega
    have hα'_lt : α' < α := by
      by_contra hge
      exact hne (Prod.ext (by omega) hβ'_eq)
    rcases hjump with rfl | hstrict
    · omega
    · have hle_prev : dpMinOneRegret s (α - 1) ≤ β' := by
        rw [← ho']; exact (dpMinOneRegret_spec s (α - 1)).2 t' ht' (by omega)
      omega

/-! ## DP Complexity Bounds (`main.tex:704-706`) -/

/-- Number of DP states `(lo, hi, α)` with `0 ≤ lo ≤ hi ≤ n` and `0 ≤ α ≤ αMax`. -/
@[expose] def dpStateCount (n αMax : ℕ) : ℕ :=
  ((n + 1) * (n + 2) / 2) * (αMax + 1)

/-- Upper bound on total transition evaluations across all states in the 2-scenario DP
(`main.tex:704`): each of `dpStateCount n αMax` states iterates over at most `n` roots and
`αMax + 1` regret partitions. -/
@[expose] def dpStepCount (n αMax : ℕ) : ℕ :=
  dpStateCount n αMax * (n * (αMax + 1))

/-- **2-scenario DP complexity bound** (`main.tex:704`): with `αMax = a * ⌊log₂(b + 2)⌋` from
Lemma 12, the DP executes `O(n^3 (α*)^2) = O(n^5 log^2 n)` transition evaluations (explicitly
`≤ 8 * n^5 * (⌊log₂(n + 2)⌋)^2` for all `n ≥ 2`). -/
theorem dpStepCount_le (s : List Bool) (hn : 2 ≤ s.length) :
    dpStepCount s.length (countZeros s * Nat.log 2 (countOnes s + 2)) ≤
      8 * s.length ^ 5 * (Nat.log 2 (s.length + 2)) ^ 2 := by
  set n := s.length
  set αMax := countZeros s * Nat.log 2 (countOnes s + 2)
  set L := Nat.log 2 (n + 2)
  have hL : 2 ≤ L := by
    have : 2 ^ 2 ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).2 this
  have hα_le : αMax ≤ n * L := by
    have ha : countZeros s ≤ n := by have := countZeros_add_countOnes s; omega
    have hb : countOnes s ≤ n := by have := countZeros_add_countOnes s; omega
    exact Nat.mul_le_mul ha (Nat.log_mono_right (by omega))
  have hsub_le : (n + 1) * (n + 2) / 2 ≤ 2 * n ^ 2 := by
    have : (n + 1) * (n + 2) ≤ 4 * n ^ 2 := by nlinarith
    omega
  have hα1_le : αMax + 1 ≤ 2 * (n * L) := by
    have : 1 ≤ n * L := by nlinarith
    omega
  unfold dpStepCount dpStateCount
  calc
    (n + 1) * (n + 2) / 2 * (αMax + 1) * (n * (αMax + 1))
        ≤ 2 * n ^ 2 * (2 * (n * L)) * (n * (2 * (n * L))) := by
          gcongr
    _ = 8 * n ^ 5 * L ^ 2 := by ring

/-- Total transition count for the `k`-scenario generalization of the DP (`main.tex:706`):
`O(n^2 (αMax + 1)^{k-1})` states, each minimizing over `n * (αMax + 1)^{k-1}` choices. -/
@[expose] def dpMultiStepCount (k n αMax : ℕ) : ℕ :=
  (((n + 1) * (n + 2) / 2) * (αMax + 1) ^ (k - 1)) * (n * (αMax + 1) ^ (k - 1))

/-- **`k`-scenario DP complexity bound** (`main.tex:706`): for `k ≥ 2`, `n ≥ 2`, and
`αMax ≤ n * ⌊log₂(n + 2)⌋`, the generalized DP performs at most
`2^(2k - 1) * n^(1 + 2k) * (⌊log₂(n + 2)⌋)^(2k - 2)` = `O(n^{1+2k} log^{2k-2} n)` transition
evaluations. -/
theorem dpMultiStepCount_le {k n αMax : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hα : αMax ≤ n * Nat.log 2 (n + 2)) :
    dpMultiStepCount k n αMax ≤
      2 ^ (2 * k - 1) * n ^ (1 + 2 * k) * (Nat.log 2 (n + 2)) ^ (2 * k - 2) := by
  set L := Nat.log 2 (n + 2)
  have hL : 2 ≤ L := by
    have : 2 ^ 2 ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).2 this
  have hsub_le : (n + 1) * (n + 2) / 2 ≤ 2 * n ^ 2 := by
    have : (n + 1) * (n + 2) ≤ 4 * n ^ 2 := by nlinarith
    omega
  have hα1_le : αMax + 1 ≤ 2 * (n * L) := by
    have : 1 ≤ n * L := by nlinarith
    omega
  have hpow_le : (αMax + 1) ^ (k - 1) ≤ (2 * (n * L)) ^ (k - 1) :=
    Nat.pow_le_pow_left hα1_le _
  have h2k : (k - 1) + (k - 1) = 2 * k - 2 := by omega
  have h2k1 : 1 + (2 * k - 2) = 2 * k - 1 := by omega
  have hnexp : 3 + (2 * k - 2) = 1 + 2 * k := by omega
  unfold dpMultiStepCount
  calc
    (n + 1) * (n + 2) / 2 * (αMax + 1) ^ (k - 1) * (n * (αMax + 1) ^ (k - 1))
        ≤ 2 * n ^ 2 * (2 * (n * L)) ^ (k - 1) * (n * (2 * (n * L)) ^ (k - 1)) := by
          gcongr
    _ = 2 * n ^ 3 * ((2 * (n * L)) ^ (k - 1) * (2 * (n * L)) ^ (k - 1)) := by ring
    _ = 2 * n ^ 3 * (2 * (n * L)) ^ (2 * k - 2) := by rw [← pow_add, h2k]
    _ = (2 * 2 ^ (2 * k - 2)) * (n ^ 3 * n ^ (2 * k - 2)) * L ^ (2 * k - 2) := by
          rw [mul_pow, mul_pow]; ring
    _ = 2 ^ (2 * k - 1) * n ^ (1 + 2 * k) * L ^ (2 * k - 2) := by
          rw [← pow_succ', ← pow_add, hnexp, show 2 * k - 2 + 1 = 2 * k - 1 by omega]

/-! ## Remark 13: Open Experimental Conjecture and Base Cases -/

/-- **Remark 13** (`\label{rem:conjecture}`, `main.tex:803-806`): open experimental conjecture
asserting that for every binary string `s` with `a` `0`-keys and `b` `1`-keys, there exists a BST
with `0`-regret at most `a` and `1`-regret at most `b`. Stated strictly as a `Prop` definition
(never assumed as an axiom). -/
def FairnessConjecture : Prop :=
  ∀ s : List Bool, ∃ t : BinaryTree ℕ,
    IsBST 0 s.length t ∧ zeroRegret s t ≤ countZeros s ∧ oneRegret s t ≤ countOnes s

/-- Unconditional base case of Remark 13 whenever `countOnes s ≤ 1`: Lemma 12 directly yields a
BST with `0`-regret `≤ countZeros s` and `1`-regret `0 ≤ countOnes s`. -/
theorem fairnessConjecture_of_countOnes_le_one (s : List Bool) (hb : countOnes s ≤ 1) :
    ∃ t : BinaryTree ℕ,
      IsBST 0 s.length t ∧ zeroRegret s t ≤ countZeros s ∧ oneRegret s t ≤ countOnes s := by
  obtain ⟨t, ht, h1, h0⟩ := exists_zero_oneRegret_tree_le s
  have hlog : Nat.log 2 (countOnes s + 2) ≤ 1 := by
    have hcases : countOnes s = 0 ∨ countOnes s = 1 := by omega
    rcases hcases with h | h <;> rw [h] <;> decide
  refine ⟨t, ht, ?_, by omega⟩
  calc
    zeroRegret s t ≤ countZeros s * Nat.log 2 (countOnes s + 2) := h0
    _ ≤ countZeros s * 1 := Nat.mul_le_mul_left _ hlog
    _ = countZeros s := Nat.mul_one _

/-- Symmetric unconditional base case of Remark 13 whenever `countZeros s ≤ 1`. -/
theorem fairnessConjecture_of_countZeros_le_one (s : List Bool) (ha : countZeros s ≤ 1) :
    ∃ t : BinaryTree ℕ,
      IsBST 0 s.length t ∧ zeroRegret s t ≤ countZeros s ∧ oneRegret s t ≤ countOnes s := by
  let s' := s.map (!·)
  have hlen' : s'.length = s.length := List.length_map _
  have hcnt_map : ∀ (b : Bool) (l : List Bool), (l.map (!·)).count b = l.count (!b) := by
    intro b l
    induction l with
    | nil => simp
    | cons a xs ih => cases a <;> cases b <;> simp [ih]
  have hcz : countZeros s' = countOnes s := hcnt_map false s
  have hco : countOnes s' = countZeros s := hcnt_map true s
  obtain ⟨t, ht', hz', ho'⟩ := fairnessConjecture_of_countOnes_le_one s' (by omega)
  have ht : IsBST 0 s.length t := by rwa [hlen'] at ht'
  have hzc_eq : zeroCost s t = oneCost s' t := by
    rw [← subCost_false_full, ← subCost_true_full, subCost_eq_sum, subCost_eq_sum, hlen']
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_Ioc] at hx
    rw [list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length),
      list_getD_eq_getElem _ _ _ (by rw [hlen']; omega)]
    simp only [s', List.getElem_map]
    cases s[x - 1] <;> rfl
  have hoc_eq : oneCost s t = zeroCost s' t := by
    rw [← subCost_true_full, ← subCost_false_full, subCost_eq_sum, subCost_eq_sum, hlen']
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_Ioc] at hx
    rw [list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length),
      list_getD_eq_getElem _ _ _ (by rw [hlen']; omega)]
    simp only [s', List.getElem_map]
    cases s[x - 1] <;> rfl
  refine ⟨t, ht, ?_, ?_⟩
  · rw [zeroRegret_eq_sub, hzc_eq, ← hco]; exact ho'
  · rw [oneRegret_eq_sub, hoc_eq, ← hcz]; exact hz'

end Papers.arxiv_2408_11422
