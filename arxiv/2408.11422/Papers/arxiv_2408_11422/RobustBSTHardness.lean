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

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import Papers.arxiv_2408_11422.BSTDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Robust Binary Search Trees (Theorem 2)

This module formalizes Theorem 2 (`\label{thm:bst.nphard}`, `main.tex:202-237`) of
Angelopoulos, Dürr, Elenter, and Melidi, *"Scenario-Based Robust Optimization of Tree
Structures"* (`arXiv:2408.11422`): deciding the 2-scenario robust binary search tree problem
is `NP`-hard (in the formal Turing-machine sense `Cslib.Complexity.NPHard` with binary
`encNat` encodings) under all three performance metrics:

1. **Worst-case cost** (`RobustBSTCost`, `robustBSTCost_npHard`),
2. **Competitive ratio** (`RobustBSTCompRatio`, `robustBSTCompRatio_npHard`), and
3. **Regret** (`RobustBSTRegret`, `robustBSTRegret_npHard`).

Following the proof of Theorem 2 (`main.tex:207-237`), we reduce from `Cslib.Complexity.Partition`
(whose `NP`-hardness is proven in `CslibFrontier.Computability.Complexity.Problems.Partition`)
by padding the list of `Partition` integers with zeros to length `m = 2^ℓ` (`ℓ ≥ 1`), placing
`m - 1 = 2^ℓ - 1` heavy separator keys of weight `w = (ℓ + 2) * ∑ a_i + 1` between adjacent
pairs `(a_i, 0)` and `(0, a_i)` on `n = 3m - 1` keys, and proving that both single-scenario
optimal costs equal `W = w * ((ℓ - 1) * 2^ℓ + 1) + (ℓ + 1) * ∑ a_i > 0`.

## Main definitions

* `RobustBSTCostInstance`, `encRobustBSTCost`, `RobustBSTCost`: decision problem for
  2-scenario robust BST worst-case cost.
* `RobustBSTCompRatioInstance`, `encRobustBSTCompRatio`, `RobustBSTCompRatio`: decision
  problem for 2-scenario robust BST competitive ratio (rational threshold `num / den`).
* `RobustBSTRegretInstance`, `encRobustBSTRegret`, `RobustBSTRegret`: decision problem for
  2-scenario robust BST regret.
* `partitionToRobustBSTCost`, `partitionToRobustBSTCompRatio`, `partitionToRobustBSTRegret`:
  polynomial-time Karp reductions from `Cslib.Complexity.Partition`.

## Main results

* `robustBSTCost_npHard`, `robustBSTCompRatio_npHard`, `robustBSTRegret_npHard` (Theorem 2):
  `NP`-hardness of 2-scenario robust BST across all three metrics.
* `robustBST_hardness_nonvacuous`: concrete YES-instance (`[1, 2, 3]`) and NO-instance
  (`[1, 1, 3]`) witnesses verifying joint inhabitation and separation of the decision sets.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.DataStructure.SearchTree
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ## Decision problems and binary encodings for 2-scenario Robust BST -/

/-- Instance of the 2-scenario robust BST worst-case cost decision problem (`main.tex:198-200`):
two frequency vectors `f1, f2` and an integer threshold `threshold`. -/
@[ext] structure RobustBSTCostInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Upper bound `V` on worst-case search cost. -/
  threshold : ℕ
  deriving DecidableEq, Repr

/-- Instance of the 2-scenario robust BST competitive-ratio decision problem (`main.tex:236`):
two frequency vectors `f1, f2` and a rational ratio bound `num / den` (`den > 0`). -/
@[ext] structure RobustBSTCompRatioInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Numerator of the competitive-ratio threshold. -/
  num : ℕ
  /-- Denominator of the competitive-ratio threshold (`0 < den`). -/
  den : ℕ
  deriving DecidableEq, Repr

/-- Instance of the 2-scenario robust BST regret decision problem (`main.tex:236`):
two frequency vectors `f1, f2` and an integer regret threshold `threshold`. -/
@[ext] structure RobustBSTRegretInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Upper bound on worst-case regret. -/
  threshold : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `RobustBSTCostInstance` via framed lists of binary `ℕ`. -/
@[expose] def encRobustBSTCost : RobustBSTCostInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), x.threshold), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩ :
      RobustBSTCostInstance ↪ (List ℕ × List ℕ) × ℕ).trans
    (encPair (encPair (encList encNat) (encList encNat)) encNat)

/-- Binary encoding of `RobustBSTCompRatioInstance` via framed lists of binary `ℕ`. -/
@[expose] def encRobustBSTCompRatio : RobustBSTCompRatioInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), (x.num, x.den)), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl⟩ :
      RobustBSTCompRatioInstance ↪ (List ℕ × List ℕ) × (ℕ × ℕ)).trans
    (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))

/-- Binary encoding of `RobustBSTRegretInstance` via framed lists of binary `ℕ`. -/
@[expose] def encRobustBSTRegret : RobustBSTRegretInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), x.threshold), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩ :
      RobustBSTRegretInstance ↪ (List ℕ × List ℕ) × ℕ).trans
    (encPair (encPair (encList encNat) (encList encNat)) encNat)

/-- Convert a list `l : List ℕ` into an indexed frequency vector `Fin l.length → ℕ`. -/
@[expose] def listToVec (l : List ℕ) (i : Fin l.length) : ℕ := l[i.1]'i.2

/-- Decision language for 2-scenario robust BST worst-case cost (`main.tex:198-200`). -/
def RobustBSTCost : Set RobustBSTCostInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length,
    ∃ L : Fin x.f1.length → ℕ, IsBSTLevelVector L ∧
      bstCostNat L (listToVec x.f1) ≤ x.threshold ∧
      bstCostNat L (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤ x.threshold}

/-- Decision language for 2-scenario robust BST competitive ratio (`main.tex:203,236`):
cross-multiplied exact rational inequality `cost(L, F^s) * den ≤ num * OPT(F^s)` with `den > 0`. -/
def RobustBSTCompRatio : Set RobustBSTCompRatioInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length, 0 < x.den ∧
    ∃ L : Fin x.f1.length → ℕ, IsBSTLevelVector L ∧
      bstCostNat L (listToVec x.f1) * x.den ≤ x.num * optBSTCostNat (listToVec x.f1) ∧
      bstCostNat L (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) * x.den ≤
        x.num * optBSTCostNat (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩)}

/-- Decision language for 2-scenario robust BST regret (`main.tex:203,236`):
`cost(L, F^s) ≤ OPT(F^s) + threshold` for `s ∈ {1, 2}`. -/
def RobustBSTRegret : Set RobustBSTRegretInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length,
    ∃ L : Fin x.f1.length → ℕ, IsBSTLevelVector L ∧
      bstCostNat L (listToVec x.f1) ≤ optBSTCostNat (listToVec x.f1) + x.threshold ∧
      bstCostNat L (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤
        optBSTCostNat (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) + x.threshold}

/-- `RobustBSTCost` is equivalently witnessed by genuine binary search trees (`IsBST 0 n t`). -/
theorem mem_robustBSTCost_iff_isBST {x : RobustBSTCostInstance} :
    x ∈ RobustBSTCost ↔
      ∃ hlen : x.f1.length = x.f2.length,
        ∃ t : BinaryTree ℕ, IsBST 0 x.f1.length t ∧
          bstCostNat (bstLevelVec x.f1.length t) (listToVec x.f1) ≤ x.threshold ∧
          bstCostNat (bstLevelVec x.f1.length t)
            (fun i => listToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤ x.threshold := by
  dsimp only [RobustBSTCost, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlen, L, hL, hc1, hc2⟩
    obtain ⟨t, ht, hle⟩ := exists_isBST_le_of_isBSTLevelVector hL
    refine ⟨hlen, t, ht, ?_, ?_⟩
    · exact (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hle i)).trans hc1
    · exact (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hle i)).trans hc2
  · rintro ⟨hlen, t, ht, hc1, hc2⟩
    exact ⟨hlen, bstLevelVec x.f1.length t, bstLevelVec_isBSTLevelVector ht, hc1, hc2⟩

/-! ## Polynomial-time reduction from `Partition` (`main.tex:208-236`) -/

/-- Padded power-of-two exponent `ℓ(xs) = max 1 ⌈log₂ |xs|⌉` (ensuring `ℓ ≥ 1`, `2^ℓ ≥ |xs|`). -/
@[expose] def bstRedExp (xs : List ℕ) : ℕ := max 1 (Nat.clog 2 xs.length)

/-- Padded length `m(xs) = max 2 (2 ^ ⌈log₂ |xs|⌉) = 2 ^ bstRedExp xs`. -/
@[expose] def bstRedM (xs : List ℕ) : ℕ := max 2 (2 ^ Nat.clog 2 xs.length)

/-- Zero-padded `Partition` list of length `bstRedM xs`. -/
@[expose] def bstRedPad (xs : List ℕ) : List ℕ :=
  xs ++ List.replicate (bstRedM xs - xs.length) 0

/-- Heavy separator weight `w = (ℓ + 2) * ∑ a_i + 1 > (ℓ + 3/2) * ∑ a_i` (`main.tex:218`). -/
@[expose] def bstRedWeight (xs : List ℕ) : ℕ :=
  (bstRedExp xs + 2) * xs.sum + 1

/-- Sum of levels of a complete binary tree on `2^ℓ - 1` nodes:
`∑_{j=1}^ℓ j * 2^(j - 1) = (ℓ - 1) * 2^ℓ + 1`. -/
@[expose] def completeTreeLevelSum (ℓ m : ℕ) : ℕ :=
  (ℓ - 1) * m + 1

/-- Base optimal cost `W = w * ∑_{j=1}^ℓ j * 2^(j-1) + (ℓ + 1) * ∑ a_i` (`main.tex:220`). -/
@[expose] def bstRedW (xs : List ℕ) : ℕ :=
  bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) +
    (bstRedExp xs + 1) * xs.sum

/-- Scenario 1 frequency list `F¹ = (a_1, 0, w, a_2, 0, w, …, w, a_m, 0)` (`main.tex:215`). -/
@[expose] def bstRedF1 (xs : List ℕ) : List ℕ :=
  ((bstRedPad xs).flatMap fun a => [a, 0, bstRedWeight xs]).take (3 * bstRedM xs - 1)

/-- Scenario 2 frequency list `F² = (0, a_1, w, 0, a_2, w, …, w, 0, a_m)` (`main.tex:216`). -/
@[expose] def bstRedF2 (xs : List ℕ) : List ℕ :=
  ((bstRedPad xs).flatMap fun a => [0, a, bstRedWeight xs]).take (3 * bstRedM xs - 1)

/-- Reduction `Partition → RobustBSTCost` (`main.tex:211-221`). For odd total sum, outputs the
fixed NO-instance `([1, 0], [0, 1], 1)`. -/
@[expose] def partitionToRobustBSTCost (xs : List ℕ) : RobustBSTCostInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0], [0, 1], 1⟩
  else
    ⟨bstRedF1 xs, bstRedF2 xs, bstRedW xs + (xs.sum >>> 1)⟩

/-- Reduction `Partition → RobustBSTCompRatio` (`main.tex:236`). -/
@[expose] def partitionToRobustBSTCompRatio (xs : List ℕ) : RobustBSTCompRatioInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0], [0, 1], 1, 1⟩
  else
    ⟨bstRedF1 xs, bstRedF2 xs, bstRedW xs + (xs.sum >>> 1), bstRedW xs⟩

/-- Reduction `Partition → RobustBSTRegret` (`main.tex:236`). -/
@[expose] def partitionToRobustBSTRegret (xs : List ℕ) : RobustBSTRegretInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0], [0, 1], 0⟩
  else
    ⟨bstRedF1 xs, bstRedF2 xs, xs.sum >>> 1⟩

/-! ## Basic structural lemmas on the padded reduction arrays -/

private theorem bstRedM_eq_two_pow (xs : List ℕ) :
    bstRedM xs = 2 ^ bstRedExp xs := by
  unfold bstRedM bstRedExp
  by_cases h : Nat.clog 2 xs.length = 0
  · simp [h]
  · have h1 : 1 ≤ Nat.clog 2 xs.length := by omega
    have h2 : 2 ≤ 2 ^ Nat.clog 2 xs.length := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.clog 2 xs.length := Nat.pow_le_pow_right (by omega) h1
    rw [max_eq_right h1, max_eq_right h2]

private theorem bstRedExp_pos (xs : List ℕ) : 1 ≤ bstRedExp xs := le_max_left 1 _

private theorem length_le_bstRedM (xs : List ℕ) : xs.length ≤ bstRedM xs :=
  (Nat.le_pow_clog (by omega) xs.length).trans (le_max_right 2 _)

private theorem length_bstRedPad (xs : List ℕ) : (bstRedPad xs).length = bstRedM xs := by
  have hle := length_le_bstRedM xs
  simp only [bstRedPad, List.length_append, List.length_replicate]; omega

private theorem sum_bstRedPad (xs : List ℕ) : (bstRedPad xs).sum = xs.sum := by
  simp [bstRedPad]

private theorem length_flatMap_triple {α β : Type*} (l : List α) (f : α → List β)
    (hf : ∀ x, (f x).length = 3) : (l.flatMap f).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, hf, ih]; omega

private theorem length_bstRedF1 (xs : List ℕ) : (bstRedF1 xs).length = 3 * bstRedM xs - 1 := by
  unfold bstRedF1
  rw [List.length_take, length_flatMap_triple _ _ (fun _ => rfl), length_bstRedPad]
  omega

private theorem length_bstRedF2 (xs : List ℕ) : (bstRedF2 xs).length = 3 * bstRedM xs - 1 := by
  unfold bstRedF2
  rw [List.length_take, length_flatMap_triple _ _ (fun _ => rfl), length_bstRedPad]
  omega

private theorem flatMap_triple_getElem {α β : Type*} (l : List α) (g0 g1 g2 : α → β) :
    ∀ k (hk : k < (l.flatMap fun a => [g0 a, g1 a, g2 a]).length),
      (l.flatMap fun a => [g0 a, g1 a, g2 a])[k]'hk =
        let a := l[k / 3]'(by
          have hlen := length_flatMap_triple l (fun a => [g0 a, g1 a, g2 a]) (fun _ => rfl)
          omega)
        if k % 3 = 0 then g0 a else if k % 3 = 1 then g1 a else g2 a := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons x t ih =>
    intro k hk
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k1 =>
      cases k1 with
      | zero => simp [List.flatMap_cons]
      | succ k2 =>
        cases k2 with
        | zero => simp [List.flatMap_cons]
        | succ k3 =>
          have hk3 : k3 < (t.flatMap fun a => [g0 a, g1 a, g2 a]).length := by
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hk
            omega
          have hstep : ((x :: t).flatMap fun a => [g0 a, g1 a, g2 a])[k3 + 3]'hk =
              (t.flatMap fun a => [g0 a, g1 a, g2 a])[k3]'hk3 := rfl
          rw [hstep, ih k3 hk3]
          have hdiv : (k3 + 3) / 3 = k3 / 3 + 1 := by omega
          have hmod : (k3 + 3) % 3 = k3 % 3 := by omega
          simp only [hdiv, hmod, List.getElem_cons_succ]

private theorem bstRedF1_getElem (xs : List ℕ) (k : ℕ) (hk : k < 3 * bstRedM xs - 1) :
    (bstRedF1 xs)[k]'(by rw [length_bstRedF1]; exact hk) =
      if k % 3 = 0 then (bstRedPad xs)[k / 3]'(by rw [length_bstRedPad]; omega)
      else if k % 3 = 1 then 0
      else bstRedWeight xs := by
  unfold bstRedF1
  rw [List.getElem_take]
  exact flatMap_triple_getElem (bstRedPad xs) id (fun _ => 0) (fun _ => bstRedWeight xs) k _

private theorem bstRedF2_getElem (xs : List ℕ) (k : ℕ) (hk : k < 3 * bstRedM xs - 1) :
    (bstRedF2 xs)[k]'(by rw [length_bstRedF2]; exact hk) =
      if k % 3 = 0 then 0
      else if k % 3 = 1 then (bstRedPad xs)[k / 3]'(by rw [length_bstRedPad]; omega)
      else bstRedWeight xs := by
  unfold bstRedF2
  rw [List.getElem_take]
  exact flatMap_triple_getElem (bstRedPad xs) (fun _ => 0) id (fun _ => bstRedWeight xs) k _

/-! ## Forward BST construction `bstOfBits` (`L^b` in `main.tex:223-232`) -/

/-- Recursive BST `L^b` on interval `(lo, lo + 3 * 2^ℓ - 1]` with all `2^ℓ - 1` separator
keys forming a complete binary tree on levels `1..ℓ` and each pair `(3i + 1, 3i + 2)` oriented
by bit `b i` at levels `ℓ + 1, ℓ + 2` (`main.tex:223-232`). -/
private def bstOfBits : ∀ ℓ : ℕ, ℕ → (Fin (2 ^ ℓ) → Bool) → BinaryTree ℕ
  | 0, lo, b =>
    if b ⟨0, by norm_num⟩ then
      .node (lo + 2) (.node (lo + 1) .nil .nil) .nil
    else
      .node (lo + 1) .nil (.node (lo + 2) .nil .nil)
  | ℓ + 1, lo, b =>
    let mid := lo + 3 * 2 ^ ℓ
    let bL : Fin (2 ^ ℓ) → Bool := fun i => b ⟨i.1, by rw [Nat.pow_succ]; omega⟩
    let bR : Fin (2 ^ ℓ) → Bool := fun i => b ⟨2 ^ ℓ + i.1, by rw [Nat.pow_succ]; omega⟩
    .node mid (bstOfBits ℓ lo bL) (bstOfBits ℓ mid bR)

private theorem bstOfBits_isBST :
    ∀ ℓ lo (b : Fin (2 ^ ℓ) → Bool),
      IsBST lo (lo + 3 * 2 ^ ℓ - 1) (bstOfBits ℓ lo b) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro lo b
    simp only [bstOfBits, pow_zero, mul_one]
    split_ifs
    · exact .node (by omega) (by omega)
        (.node (by omega) (by omega) (.nil lo) (.nil (lo + 1))) (.nil (lo + 2))
    · exact .node (by omega) (by omega)
        (.nil lo) (.node (by omega) (by omega) (.nil (lo + 1)) (.nil (lo + 2)))
  | succ ℓ ih =>
    intro lo b
    simp only [bstOfBits]
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have hR : lo + 3 * 2 ^ ℓ + 3 * 2 ^ ℓ - 1 = lo + 3 * 2 ^ (ℓ + 1) - 1 := by omega
    refine .node (by omega) (by omega) (ih lo _) ?_
    rw [← hR]
    exact ih (lo + 3 * 2 ^ ℓ) _

private theorem bstOfBits_pair_visits :
    ∀ ℓ lo (b : Fin (2 ^ ℓ) → Bool) (i : Fin (2 ^ ℓ)),
      searchVisits (lo + 3 * i.1 + 1) (bstOfBits ℓ lo b) = ℓ + 1 + (if b i then 1 else 0) ∧
      searchVisits (lo + 3 * i.1 + 2) (bstOfBits ℓ lo b) = ℓ + 1 + (if b i then 0 else 1) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro lo b i
    have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by have := i.2; simp at this; omega)
    subst hi
    simp only [bstOfBits, mul_zero, add_zero, zero_add]
    cases hb : b ⟨0, by norm_num⟩ <;> simp [searchVisits]
  | succ ℓ ih =>
    intro lo b i
    simp only [bstOfBits]
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    by_cases hlt : i.1 < 2 ^ ℓ
    · have hx1 : lo + 3 * i.1 + 1 < lo + 3 * 2 ^ ℓ := by omega
      have hx2 : lo + 3 * i.1 + 2 < lo + 3 * 2 ^ ℓ := by omega
      simp only [searchVisits, ite_eq_left hx1, ite_eq_left hx2]
      have hrec := ih lo (fun j => b ⟨j.1, by omega⟩) ⟨i.1, hlt⟩
      dsimp only at hrec
      have heq : (⟨i.1, by omega⟩ : Fin (2 ^ (ℓ + 1))) = i := Fin.ext rfl
      rw [heq] at hrec
      omega
    · have hgt1 : lo + 3 * 2 ^ ℓ < lo + 3 * i.1 + 1 := by omega
      have hgt2 : lo + 3 * 2 ^ ℓ < lo + 3 * i.1 + 2 := by omega
      simp only [searchVisits, ite_eq_right (by omega : ¬ lo + 3 * i.1 + 1 < lo + 3 * 2 ^ ℓ),
        ite_eq_left hgt1, ite_eq_right (by omega : ¬ lo + 3 * i.1 + 2 < lo + 3 * 2 ^ ℓ),
        ite_eq_left hgt2]
      have hrec := ih (lo + 3 * 2 ^ ℓ) (fun j => b ⟨2 ^ ℓ + j.1, by omega⟩)
        ⟨i.1 - 2 ^ ℓ, by omega⟩
      dsimp only at hrec
      have hval : 2 ^ ℓ + (i.1 - 2 ^ ℓ) = i.1 := by omega
      have heq : (⟨2 ^ ℓ + (i.1 - 2 ^ ℓ), by omega⟩ : Fin (2 ^ (ℓ + 1))) = i := Fin.ext hval
      have hpos1 : lo + 3 * 2 ^ ℓ + 3 * (i.1 - 2 ^ ℓ) + 1 = lo + 3 * i.1 + 1 := by omega
      have hpos2 : lo + 3 * 2 ^ ℓ + 3 * (i.1 - 2 ^ ℓ) + 2 = lo + 3 * i.1 + 2 := by omega
      rw [heq, hpos1, hpos2] at hrec
      omega

private theorem bstOfBits_succ (ℓ lo : ℕ) (b : Fin (2 ^ (ℓ + 1)) → Bool) :
    bstOfBits (ℓ + 1) lo b =
      .node (lo + 3 * 2 ^ ℓ)
        (bstOfBits ℓ lo fun i => b ⟨i.1, by rw [Nat.pow_succ]; omega⟩)
        (bstOfBits ℓ (lo + 3 * 2 ^ ℓ) fun i => b ⟨2 ^ ℓ + i.1, by rw [Nat.pow_succ]; omega⟩) :=
  rfl

private theorem bstOfBits_sep_sum :
    ∀ ℓ lo (b : Fin (2 ^ ℓ) → Bool),
      1 ≤ ℓ →
      (∑ i ∈ range (2 ^ ℓ - 1), searchVisits (lo + 3 * (i + 1)) (bstOfBits ℓ lo b)) =
        completeTreeLevelSum ℓ (2 ^ ℓ) := by
  intro ℓ
  induction ℓ with
  | zero => intro _ _ h; omega
  | succ ℓ ih =>
    intro lo b _
    cases ℓ with
    | zero =>
      simp only [bstOfBits, completeTreeLevelSum, pow_one, pow_zero, mul_one,
        show 2 - 1 = 1 by rfl, Finset.sum_range_one, zero_add, searchVisits, lt_irrefl,
        ↓reduceIte, Nat.sub_self, zero_mul]
    | succ ℓ' =>
      have hL : 1 ≤ ℓ' + 1 := by omega
      have hpow : 2 ^ (ℓ' + 1 + 1) = 2 ^ (ℓ' + 1) + 2 ^ (ℓ' + 1) := by ring
      have hpos : 1 ≤ 2 ^ (ℓ' + 1) := Nat.one_le_two_pow
      have hsplit : 2 ^ (ℓ' + 1 + 1) - 1 = (2 ^ (ℓ' + 1) - 1) + 1 + (2 ^ (ℓ' + 1) - 1) := by omega
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one,
        bstOfBits_succ (ℓ' + 1) lo b]
      set tL := bstOfBits (ℓ' + 1) lo fun i => b ⟨i.1, by have := i.2; omega⟩
      set tR := bstOfBits (ℓ' + 1) (lo + 3 * 2 ^ (ℓ' + 1))
        fun i => b ⟨2 ^ (ℓ' + 1) + i.1, by have := i.2; omega⟩
      have hmid_val : lo + 3 * (2 ^ (ℓ' + 1) - 1 + 0 + 1) = lo + 3 * 2 ^ (ℓ' + 1) := by omega
      have hmid_vis : searchVisits (lo + 3 * (2 ^ (ℓ' + 1) - 1 + 0 + 1))
          (.node (lo + 3 * 2 ^ (ℓ' + 1)) tL tR) = 1 := by
        rw [hmid_val]; simp [searchVisits]
      have hleft_sum : ∑ i ∈ range (2 ^ (ℓ' + 1) - 1),
          searchVisits (lo + 3 * (i + 1)) (.node (lo + 3 * 2 ^ (ℓ' + 1)) tL tR) =
          (2 ^ (ℓ' + 1) - 1) + completeTreeLevelSum (ℓ' + 1) (2 ^ (ℓ' + 1)) := by
        have hcongr : ∀ i ∈ range (2 ^ (ℓ' + 1) - 1),
            searchVisits (lo + 3 * (i + 1)) (.node (lo + 3 * 2 ^ (ℓ' + 1)) tL tR) =
            1 + searchVisits (lo + 3 * (i + 1)) tL := by
          intro i hi
          rw [mem_range] at hi
          simp only [searchVisits,
            ite_eq_left (by omega : lo + 3 * (i + 1) < lo + 3 * 2 ^ (ℓ' + 1))]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one, ih lo _ hL]
      have hright_sum : ∑ i ∈ range (2 ^ (ℓ' + 1) - 1),
          searchVisits (lo + 3 * (2 ^ (ℓ' + 1) - 1 + 1 + i + 1))
            (.node (lo + 3 * 2 ^ (ℓ' + 1)) tL tR) =
          (2 ^ (ℓ' + 1) - 1) + completeTreeLevelSum (ℓ' + 1) (2 ^ (ℓ' + 1)) := by
        have hcongr : ∀ i ∈ range (2 ^ (ℓ' + 1) - 1),
            searchVisits (lo + 3 * (2 ^ (ℓ' + 1) - 1 + 1 + i + 1))
              (.node (lo + 3 * 2 ^ (ℓ' + 1)) tL tR) =
            1 + searchVisits ((lo + 3 * 2 ^ (ℓ' + 1)) + 3 * (i + 1)) tR := by
          intro i hi
          rw [mem_range] at hi
          have hkey : lo + 3 * (2 ^ (ℓ' + 1) - 1 + 1 + i + 1) =
              (lo + 3 * 2 ^ (ℓ' + 1)) + 3 * (i + 1) := by omega
          rw [hkey]
          simp only [searchVisits,
            ite_eq_right (by omega : ¬ (lo + 3 * 2 ^ (ℓ' + 1)) + 3 * (i + 1) <
              lo + 3 * 2 ^ (ℓ' + 1)),
            ite_eq_left (by omega : lo + 3 * 2 ^ (ℓ' + 1) <
              (lo + 3 * 2 ^ (ℓ' + 1)) + 3 * (i + 1))]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one, ih (lo + 3 * 2 ^ (ℓ' + 1)) _ hL]
      rw [hleft_sum, hmid_vis, hright_sum]
      simp only [completeTreeLevelSum]
      have hsub1 : ℓ' + 1 + 1 - 1 = ℓ' + 1 := by omega
      have hsub2 : ℓ' + 1 - 1 = ℓ' := by omega
      rw [hsub1, hsub2]
      zify [hpos]
      rw [show (2 : ℤ) ^ (ℓ' + 1 + 1) = 2 * (2 : ℤ) ^ (ℓ' + 1) by ring]
      ring

/-- Decompose a sum over `Fin (3 * m - 1)` into indices `3i`, `3i + 1` (`i < m`), and
`3i + 2` (`i < m - 1`). -/
private theorem sum_fin_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℕ) :
    (∑ k : Fin (3 * m - 1), g k.1) =
      (∑ i ∈ range m, g (3 * i)) +
      (∑ i ∈ range m, g (3 * i + 1)) +
      (∑ i ∈ range (m - 1), g (3 * i + 2)) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceMul, Nat.reduceSub, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, mul_zero]
      omega
    | succ m' =>
      have h1 : 3 * (m' + 2) - 1 = (3 * (m' + 1) - 1) + 3 := by omega
      rw [h1, Finset.sum_range_add, ih (by omega)]
      have h2 : ∑ x ∈ range 3, g (3 * (m' + 1) - 1 + x) =
          g (3 * m' + 2) + g (3 * (m' + 1)) + g (3 * (m' + 1) + 1) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have ha : 3 * (m' + 1) - 1 + 0 = 3 * m' + 2 := by omega
        have hb : 3 * (m' + 1) - 1 + 1 = 3 * (m' + 1) := by omega
        have hc : 3 * (m' + 1) - 1 + 2 = 3 * (m' + 1) + 1 := by omega
        rw [ha, hb, hc]
      have hs0 : ∑ i ∈ range (m' + 2), g (3 * i) =
          (∑ i ∈ range (m' + 1), g (3 * i)) + g (3 * (m' + 1)) :=
        Finset.sum_range_succ (fun i => g (3 * i)) (m' + 1)
      have hs1 : ∑ i ∈ range (m' + 2), g (3 * i + 1) =
          (∑ i ∈ range (m' + 1), g (3 * i + 1)) + g (3 * (m' + 1) + 1) :=
        Finset.sum_range_succ (fun i => g (3 * i + 1)) (m' + 1)
      have hs2 : ∑ i ∈ range (m' + 2 - 1), g (3 * i + 2) =
          (∑ i ∈ range (m' + 1 - 1), g (3 * i + 2)) + g (3 * m' + 2) := by
        have hsub1 : m' + 2 - 1 = m' + 1 := by omega
        have hsub2 : m' + 1 - 1 = m' := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ]
      rw [h2, hs0, hs1, hs2]
      omega

private theorem sum_bstRedPad_fin (xs : List ℕ) :
    (∑ i : Fin (bstRedM xs), (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2)) =
      xs.sum := by
  rw [← sum_bstRedPad xs]
  have hlenp : (bstRedPad xs).length = bstRedM xs := length_bstRedPad xs
  rw [← List.sum_ofFn (f := fun i : Fin (bstRedM xs) =>
    (bstRedPad xs)[i.1]'(by rw [hlenp]; exact i.2))]
  congr 1
  apply List.ext_getElem <;> simp [hlenp]

/-- Exact costs of `bstOfBits (bstRedExp xs) 0 b` in scenarios 1 and 2 (`main.tex:232`). -/
private theorem bstOfBits_costs (xs : List ℕ) (b : Fin (2 ^ bstRedExp xs) → Bool) :
    let n := (bstRedF1 xs).length
    let t := bstOfBits (bstRedExp xs) 0 b
    IsBST 0 n t ∧
      bstCostNat (bstLevelVec n t) (listToVec (bstRedF1 xs)) =
        bstRedW xs + (∑ i : Fin (2 ^ bstRedExp xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, bstRedM_eq_two_pow]; exact i.2)
          else 0) ∧
      bstCostNat (bstLevelVec n t)
        (fun i => listToVec (bstRedF2 xs)
          ⟨i.1, by rw [length_bstRedF2, ← length_bstRedF1]; exact i.2⟩) =
        bstRedW xs + (∑ i : Fin (2 ^ bstRedExp xs),
          if b i then 0
          else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, bstRedM_eq_two_pow]; exact i.2)) := by
  dsimp only
  have hm_eq : bstRedM xs = 2 ^ bstRedExp xs := bstRedM_eq_two_pow xs
  have hℓ_pos : 1 ≤ bstRedExp xs := bstRedExp_pos xs
  have hm_pos : 1 ≤ bstRedM xs := by rw [hm_eq]; exact Nat.one_le_two_pow
  have hlen1 : (bstRedF1 xs).length = 3 * bstRedM xs - 1 := length_bstRedF1 xs
  have hlen2 : (bstRedF2 xs).length = 3 * bstRedM xs - 1 := length_bstRedF2 xs
  have ht_bst : IsBST 0 (bstRedF1 xs).length (bstOfBits (bstRedExp xs) 0 b) := by
    rw [hlen1, hm_eq]
    simpa using bstOfBits_isBST (bstRedExp xs) 0 b
  have hpad_sum : (∑ i : Fin (2 ^ bstRedExp xs),
      (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)) = xs.sum := by
    rw [← sum_bstRedPad_fin xs]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [hm_eq]; exact i.2⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.1, by rw [← hm_eq]; exact i.2⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  refine ⟨ht_bst, ?_, ?_⟩
  · -- Scenario 1 cost
    have hcast : bstCostNat (bstLevelVec (bstRedF1 xs).length (bstOfBits (bstRedExp xs) 0 b))
        (listToVec (bstRedF1 xs)) =
        ∑ k : Fin (3 * bstRedM xs - 1),
          searchVisits (k.1 + 1) (bstOfBits (bstRedExp xs) 0 b) *
            (bstRedF1 xs)[k.1]'(by rw [hlen1]; exact k.2) := by
      rw [bstCostNat_bstLevelVec_eq_sum]
      unfold listToVec
      refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.1, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun k _ => rfl)
    rw [hcast]
    let g1 : ℕ → ℕ := fun k =>
      if hk : k < 3 * bstRedM xs - 1 then
        searchVisits (k + 1) (bstOfBits (bstRedExp xs) 0 b) *
          (bstRedF1 xs)[k]'(by rw [hlen1]; exact hk)
      else 0
    have hEqg : (∑ k : Fin (3 * bstRedM xs - 1),
        searchVisits (k.1 + 1) (bstOfBits (bstRedExp xs) 0 b) *
          (bstRedF1 xs)[k.1]'(by rw [hlen1]; exact k.2)) =
        ∑ k : Fin (3 * bstRedM xs - 1), g1 k.1 :=
      Finset.sum_congr rfl fun k _ => by simp [g1, k.2]
    rw [hEqg, sum_fin_three_mul_sub_one hm_pos g1]
    have h0 : ∑ i ∈ range (bstRedM xs), g1 (3 * i) =
        (bstRedExp xs + 1) * xs.sum + ∑ i : Fin (2 ^ bstRedExp xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2) else 0 := by
      conv_lhs => rw [hm_eq, ← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ i : Fin (2 ^ bstRedExp xs), g1 (3 * i.1) =
          (bstRedExp xs + 1) * (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2) +
            (if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)
              else 0) := by
        intro i
        have hk : 3 * i.1 < 3 * bstRedM xs - 1 := by omega
        simp only [g1, dite_eq_left hk, bstRedF1_getElem xs (3 * i.1) hk, Nat.mul_mod_right,
          ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 3)]
        have hv := (bstOfBits_pair_visits (bstRedExp xs) 0 b i).1
        simp only [zero_add] at hv
        rw [hv]
        cases b i <;> simp; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpad_sum]
    have h1 : ∑ i ∈ range (bstRedM xs), g1 (3 * i + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      have hk : 3 * i + 1 < 3 * bstRedM xs - 1 := by omega
      simp [g1, dite_eq_left hk, bstRedF1_getElem xs (3 * i + 1) hk]
    have h2 : ∑ i ∈ range (bstRedM xs - 1), g1 (3 * i + 2) =
        bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) := by
      have hterm : ∀ i ∈ range (bstRedM xs - 1), g1 (3 * i + 2) =
          searchVisits (0 + 3 * (i + 1)) (bstOfBits (bstRedExp xs) 0 b) * bstRedWeight xs := by
        intro i hi
        rw [mem_range] at hi
        have hk : 3 * i + 2 < 3 * bstRedM xs - 1 := by omega
        have hmod : (3 * i + 2) % 3 = 2 := by omega
        simp only [g1, dite_eq_left hk, bstRedF1_getElem xs (3 * i + 2) hk, hmod,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        congr 2; omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hm_eq,
        bstOfBits_sep_sum (bstRedExp xs) 0 b hℓ_pos, mul_comm]
    rw [h0, h1, h2]
    unfold bstRedW
    omega
  · -- Scenario 2 cost
    have hcast : bstCostNat (bstLevelVec (bstRedF1 xs).length (bstOfBits (bstRedExp xs) 0 b))
        (fun i => listToVec (bstRedF2 xs) ⟨i.1, by rw [hlen2, ← hlen1]; exact i.2⟩) =
        ∑ k : Fin (3 * bstRedM xs - 1),
          searchVisits (k.1 + 1) (bstOfBits (bstRedExp xs) 0 b) *
            (bstRedF2 xs)[k.1]'(by rw [hlen2]; exact k.2) := by
      rw [bstCostNat_bstLevelVec_eq_sum]
      unfold listToVec
      refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.1, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun k _ => rfl)
    rw [hcast]
    let g2 : ℕ → ℕ := fun k =>
      if hk : k < 3 * bstRedM xs - 1 then
        searchVisits (k + 1) (bstOfBits (bstRedExp xs) 0 b) *
          (bstRedF2 xs)[k]'(by rw [hlen2]; exact hk)
      else 0
    have hEqg : (∑ k : Fin (3 * bstRedM xs - 1),
        searchVisits (k.1 + 1) (bstOfBits (bstRedExp xs) 0 b) *
          (bstRedF2 xs)[k.1]'(by rw [hlen2]; exact k.2)) =
        ∑ k : Fin (3 * bstRedM xs - 1), g2 k.1 :=
      Finset.sum_congr rfl fun k _ => by simp [g2, k.2]
    rw [hEqg, sum_fin_three_mul_sub_one hm_pos g2]
    have h0 : ∑ i ∈ range (bstRedM xs), g2 (3 * i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      have hk : 3 * i < 3 * bstRedM xs - 1 := by omega
      simp [g2, dite_eq_left hk, bstRedF2_getElem xs (3 * i) hk]
    have h1 : ∑ i ∈ range (bstRedM xs), g2 (3 * i + 1) =
        (bstRedExp xs + 1) * xs.sum + ∑ i : Fin (2 ^ bstRedExp xs),
          if b i then 0 else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2) := by
      conv_lhs => rw [hm_eq, ← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ i : Fin (2 ^ bstRedExp xs), g2 (3 * i.1 + 1) =
          (bstRedExp xs + 1) * (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2) +
            (if b i then 0
              else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)) := by
        intro i
        have hk : 3 * i.1 + 1 < 3 * bstRedM xs - 1 := by omega
        have hmod : (3 * i.1 + 1) % 3 = 1 := by omega
        have hdiv : (3 * i.1 + 1) / 3 = i.1 := by omega
        simp only [g2, dite_eq_left hk, bstRedF2_getElem xs (3 * i.1 + 1) hk, hmod,
          show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hdiv]
        have hv := (bstOfBits_pair_visits (bstRedExp xs) 0 b i).2
        simp only [zero_add] at hv
        rw [hv]
        cases b i <;> simp; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpad_sum]
    have h2 : ∑ i ∈ range (bstRedM xs - 1), g2 (3 * i + 2) =
        bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) := by
      have hterm : ∀ i ∈ range (bstRedM xs - 1), g2 (3 * i + 2) =
          searchVisits (0 + 3 * (i + 1)) (bstOfBits (bstRedExp xs) 0 b) * bstRedWeight xs := by
        intro i hi
        rw [mem_range] at hi
        have hk : 3 * i + 2 < 3 * bstRedM xs - 1 := by omega
        have hmod : (3 * i + 2) % 3 = 2 := by omega
        simp only [g2, dite_eq_left hk, bstRedF2_getElem xs (3 * i + 2) hk, hmod,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        congr 2; omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hm_eq,
        bstOfBits_sep_sum (bstRedExp xs) 0 b hℓ_pos, mul_comm]
    rw [h0, h1, h2]
    unfold bstRedW
    omega

/-! ## Reverse lower-bound analysis on arbitrary BST level vectors (`main.tex:223-236`) -/

/-- Sum identity `∑_{d=0}^{ℓ-1} (2^ℓ - 2^d) = (ℓ - 1) * 2^ℓ + 1` (`1 ≤ ℓ`). -/
private theorem sum_two_pow_sub_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ d ∈ range ℓ, (2 ^ ℓ - 2 ^ d) = completeTreeLevelSum ℓ (2 ^ ℓ) := by
  have hsum_pow : ∀ k : ℕ, ∑ d ∈ range k, 2 ^ d = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
  have hle : ∀ d ∈ range ℓ, 2 ^ d ≤ 2 ^ ℓ := fun d hd =>
    Nat.pow_le_pow_right (by omega) (mem_range.1 hd).le
  have hadd : (∑ d ∈ range ℓ, (2 ^ ℓ - 2 ^ d)) + ∑ d ∈ range ℓ, 2 ^ d =
      ∑ _d ∈ range ℓ, 2 ^ ℓ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd => Nat.sub_add_cancel (hle d hd)
  rw [hsum_pow ℓ, Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd
  unfold completeTreeLevelSum
  have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  zify [hℓ, h1] at hadd ⊢
  linarith

/-- Level-sum lower bound on any `(2^ℓ - 1)`-element subset `S` of keys in an
`IsBSTLevelVector L`: `∑_{x ∈ S} L x ≥ K(ℓ) + ∑_{x ∈ S} (L x - ℓ)`. -/
private theorem sep_level_sum_ge {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {L : Fin n → ℕ}
    (hL : IsBSTLevelVector L) {S : Finset (Fin n)} (hS : S.card = 2 ^ ℓ - 1) :
    completeTreeLevelSum ℓ (2 ^ ℓ) + ∑ x ∈ S, (L x - ℓ) ≤ ∑ x ∈ S, L x := by
  have hpt : ∀ x : Fin n, L x = (∑ d ∈ range ℓ, if d < L x then 1 else 0) + (L x - ℓ) := by
    intro x
    have hcnt : (∑ d ∈ range ℓ, if d < L x then 1 else 0) = min (L x) ℓ := by
      have hflt : (∑ d ∈ range ℓ, if d < L x then 1 else 0) =
          ((range ℓ).filter fun d => d < L x).card := by
        simp [Finset.sum_boole]
      rw [hflt]
      have heq : (range ℓ).filter (fun d => d < L x) = range (min (L x) ℓ) := by
        ext d; simp only [mem_filter, mem_range]; omega
      rw [heq, card_range]
    rw [hcnt]; omega
  have hdecomp : ∑ x ∈ S, L x =
      (∑ d ∈ range ℓ, (S.filter fun x => d < L x).card) + ∑ x ∈ S, (L x - ℓ) := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => hpt x]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Finset.sum_boole]
  rw [hdecomp, ← sum_two_pow_sub_eq ℓ hℓ]
  refine Nat.add_le_add_right ?_ _
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_lt : d < ℓ := mem_range.1 hd
  have hpow_le : 2 ^ d ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hd_lt.le
  have hcap : (S.filter fun x => L x ≤ d).card ≤ 2 ^ d - 1 := by
    have hsub : (S.filter fun x => L x ≤ d) ⊆ univ.filter fun x => L x ≤ d :=
      fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    exact (card_le_card hsub).trans (card_level_le_two_pow_sub_one hL d)
  have hpart : (S.filter fun x => L x ≤ d).card + (S.filter fun x => d < L x).card = S.card := by
    have hdisj : Disjoint (S.filter fun x => L x ≤ d) (S.filter fun x => d < L x) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [mem_union, mem_filter]
    by_cases h : L x ≤ d
    · simp [h, show ¬ d < L x by omega]
    · simp [h, show d < L x by omega]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  omega

/-- Lower bound decomposing `bstCostNat L F¹` into heavy separators and `3i` keys. -/
private theorem bstRed_cost1_ge (xs : List ℕ) (L : Fin (bstRedF1 xs).length → ℕ) :
    bstRedWeight xs * (∑ k ∈ univ.filter (fun k : Fin (bstRedF1 xs).length => k.1 % 3 = 2), L k) +
      (∑ i : Fin (bstRedM xs), L ⟨3 * i.1, by rw [length_bstRedF1]; omega⟩ *
        (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2)) ≤
      bstCostNat L (listToVec (bstRedF1 xs)) := by
  have hlen1 := length_bstRedF1 xs
  let Sw : Finset (Fin (bstRedF1 xs).length) := univ.filter fun k => k.1 % 3 = 2
  let S0 : Finset (Fin (bstRedF1 xs).length) := univ.filter fun k => k.1 % 3 = 0
  have hdisj : Disjoint Sw S0 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hsplit : (∑ k ∈ Sw, L k * listToVec (bstRedF1 xs) k) +
      (∑ k ∈ S0, L k * listToVec (bstRedF1 xs) k) ≤ bstCostNat L (listToVec (bstRedF1 xs)) := by
    rw [← Finset.sum_union hdisj, bstCostNat_eq_sum]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  have hSw : ∑ k ∈ Sw, L k * listToVec (bstRedF1 xs) k = bstRedWeight xs * ∑ k ∈ Sw, L k := by
    conv_rhs => rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Sw, mem_filter, mem_univ, true_and] at hk
    simp only [listToVec, bstRedF1_getElem xs k.1 (by omega), hk,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hS0 : ∑ k ∈ S0, L k * listToVec (bstRedF1 xs) k =
      ∑ i : Fin (bstRedM xs), L ⟨3 * i.1, by rw [hlen1]; omega⟩ *
        (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
    refine Finset.sum_bij (fun k hk => ⟨k.1 / 3, by
        simp only [S0, mem_filter, mem_univ, true_and] at hk; omega⟩)
      (fun _ _ => mem_univ _)
      (fun a ha b hb heq => by
        simp only [S0, mem_filter, mem_univ, true_and] at ha hb
        have hval : a.1 / 3 = b.1 / 3 := by simpa using congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun i _ => ⟨⟨3 * i.1, by omega⟩, by simp [S0], Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        simp only [S0, mem_filter, mem_univ, true_and] at hk
        have hkeq : (⟨3 * (k.1 / 3), by omega⟩ : Fin (bstRedF1 xs).length) = k :=
          Fin.ext (by dsimp; omega)
        rw [hkeq]
        simp only [listToVec, bstRedF1_getElem xs k.1 (by omega), hk, ↓reduceIte])
  rw [hSw, hS0] at hsplit
  exact hsplit

/-- Lower bound decomposing `bstCostNat L F²` into heavy separators and `3i + 1` keys. -/
private theorem bstRed_cost2_ge (xs : List ℕ) (L : Fin (bstRedF1 xs).length → ℕ) :
    bstRedWeight xs * (∑ k ∈ univ.filter (fun k : Fin (bstRedF1 xs).length => k.1 % 3 = 2), L k) +
      (∑ i : Fin (bstRedM xs), L ⟨3 * i.1 + 1, by rw [length_bstRedF1]; omega⟩ *
        (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2)) ≤
      bstCostNat L (fun i => listToVec (bstRedF2 xs)
        ⟨i.1, by rw [length_bstRedF2, ← length_bstRedF1]; exact i.2⟩) := by
  have hlen1 := length_bstRedF1 xs
  have hlen2 := length_bstRedF2 xs
  let Sw : Finset (Fin (bstRedF1 xs).length) := univ.filter fun k => k.1 % 3 = 2
  let S1 : Finset (Fin (bstRedF1 xs).length) := univ.filter fun k => k.1 % 3 = 1
  have hdisj : Disjoint Sw S1 := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hsplit : (∑ k ∈ Sw, L k * listToVec (bstRedF2 xs) ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) +
      (∑ k ∈ S1, L k * listToVec (bstRedF2 xs) ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) ≤
      bstCostNat L (fun i => listToVec (bstRedF2 xs) ⟨i.1, by rw [hlen2, ← hlen1]; exact i.2⟩) := by
    rw [← Finset.sum_union hdisj, bstCostNat_eq_sum]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  have hSw : ∑ k ∈ Sw, L k * listToVec (bstRedF2 xs) ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩ =
      bstRedWeight xs * ∑ k ∈ Sw, L k := by
    conv_rhs => rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Sw, mem_filter, mem_univ, true_and] at hk
    simp only [listToVec, bstRedF2_getElem xs k.1 (by omega), hk,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hS1 : ∑ k ∈ S1, L k * listToVec (bstRedF2 xs) ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩ =
      ∑ i : Fin (bstRedM xs), L ⟨3 * i.1 + 1, by rw [hlen1]; omega⟩ *
        (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
    refine Finset.sum_bij (fun k hk => ⟨k.1 / 3, by
        simp only [S1, mem_filter, mem_univ, true_and] at hk; omega⟩)
      (fun _ _ => mem_univ _)
      (fun a ha b hb heq => by
        simp only [S1, mem_filter, mem_univ, true_and] at ha hb
        have hval : a.1 / 3 = b.1 / 3 := by simpa using congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun i _ => ⟨⟨3 * i.1 + 1, by omega⟩, by simp [S1], Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        simp only [S1, mem_filter, mem_univ, true_and] at hk
        have hkeq : (⟨3 * (k.1 / 3) + 1, by omega⟩ : Fin (bstRedF1 xs).length) = k :=
          Fin.ext (by dsimp; omega)
        rw [hkeq]
        simp only [listToVec, bstRedF2_getElem xs k.1 (by omega), hk,
          show (1 : ℕ) ≠ 0 by omega, ↓reduceIte])
  rw [hSw, hS1] at hsplit
  exact hsplit

/-- Either all `2^ℓ - 1` separator keys occupy levels `1..ℓ` (forcing every non-separator key to
level `≥ ℓ + 1` and total separator cost `≥ w * K(ℓ)`), or the separator cost alone strictly
exceeds `bstRedW xs + xs.sum`. -/
private theorem bstRed_sep_cases (xs : List ℕ) {L : Fin (bstRedF1 xs).length → ℕ}
    (hL : IsBSTLevelVector L) :
    (bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) ≤
        bstRedWeight xs *
          (∑ k ∈ univ.filter (fun k : Fin (bstRedF1 xs).length => k.1 % 3 = 2), L k) ∧
      ∀ x : Fin (bstRedF1 xs).length, x.1 % 3 ≠ 2 → bstRedExp xs + 1 ≤ L x) ∨
    bstRedW xs + xs.sum <
      bstRedWeight xs *
        (∑ k ∈ univ.filter (fun k : Fin (bstRedF1 xs).length => k.1 % 3 = 2), L k) := by
  have hm_eq : bstRedM xs = 2 ^ bstRedExp xs := bstRedM_eq_two_pow xs
  have hℓ_pos : 1 ≤ bstRedExp xs := bstRedExp_pos xs
  have hlen1 : (bstRedF1 xs).length = 3 * bstRedM xs - 1 := length_bstRedF1 xs
  let Sw : Finset (Fin (bstRedF1 xs).length) := univ.filter fun k => k.1 % 3 = 2
  have hSw_card : Sw.card = 2 ^ bstRedExp xs - 1 := by
    have hbij : Sw.card = (range (bstRedM xs - 1)).card := by
      refine Finset.card_bij (fun k _ => k.1 / 3) ?_ ?_ ?_
      · intro k hk; simp only [Sw, mem_filter, mem_univ, true_and, mem_range] at hk ⊢; omega
      · intro a ha b hb heq
        simp only [Sw, mem_filter, mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro i hi; rw [mem_range] at hi
        refine ⟨⟨3 * i + 2, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Sw, mem_filter, mem_univ, true_and]; omega
    rw [hbij, card_range, hm_eq]
  have hsep_ge := sep_level_sum_ge hℓ_pos hL hSw_card
  by_cases hall : ∀ x ∈ Sw, L x ≤ bstRedExp xs
  · left
    have hSw_eq : Sw = univ.filter fun x => L x ≤ bstRedExp xs :=
      Finset.eq_of_subset_of_card_le (fun x hx => mem_filter.2 ⟨mem_univ _, hall x hx⟩)
        (by have := card_level_le_two_pow_sub_one hL (bstRedExp xs); omega)
    have hsum_ge : completeTreeLevelSum (bstRedExp xs) (bstRedM xs) ≤ ∑ x ∈ Sw, L x := by
      rw [hm_eq]; omega
    refine ⟨Nat.mul_le_mul_left _ hsum_ge, fun x hx => ?_⟩
    by_contra hlt
    have hmem : x ∈ univ.filter fun y => L y ≤ bstRedExp xs := mem_filter.2 ⟨mem_univ _, by omega⟩
    rw [← hSw_eq] at hmem
    simp only [Sw, mem_filter, mem_univ, true_and] at hmem
    exact hx hmem
  · right
    push Not at hall
    obtain ⟨x0, hx0, hgt⟩ := hall
    have hpos_ex : 1 ≤ ∑ x ∈ Sw, (L x - bstRedExp xs) :=
      (show 1 ≤ L x0 - bstRedExp xs by omega).trans
        (Finset.single_le_sum (f := fun x => L x - bstRedExp xs) (fun _ _ => Nat.zero_le _) hx0)
    have hsum_ge : completeTreeLevelSum (bstRedExp xs) (bstRedM xs) + 1 ≤ ∑ x ∈ Sw, L x := by
      rw [hm_eq]; omega
    have hmul : bstRedWeight xs * (completeTreeLevelSum (bstRedExp xs) (bstRedM xs) + 1) ≤
        bstRedWeight xs * ∑ x ∈ Sw, L x :=
      Nat.mul_le_mul_left (bstRedWeight xs) hsum_ge
    change bstRedW xs + xs.sum < bstRedWeight xs * ∑ x ∈ Sw, L x
    have hW_eq : bstRedW xs =
        bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) +
          (bstRedExp xs + 1) * xs.sum := rfl
    have hw_eq : bstRedWeight xs = (bstRedExp xs + 2) * xs.sum + 1 := rfl
    nlinarith

/-- Single-scenario optimality (`main.tex:236`): both `F¹` and `F²` have exact optimal BST cost
`bstRedW xs` (`> 0`). -/
private theorem optBSTCostNat_bstRed (xs : List ℕ) :
    optBSTCostNat (listToVec (bstRedF1 xs)) = bstRedW xs ∧
    optBSTCostNat (fun i => listToVec (bstRedF2 xs)
      ⟨i.1, by rw [length_bstRedF2, ← length_bstRedF1]; exact i.2⟩) = bstRedW xs ∧
    0 < bstRedW xs := by
  have hW_pos : 0 < bstRedW xs := by
    have hK : 1 ≤ completeTreeLevelSum (bstRedExp xs) (bstRedM xs) := by
      unfold completeTreeLevelSum; omega
    have hw : 1 ≤ bstRedWeight xs := by unfold bstRedWeight; omega
    have hprod : 0 < bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) :=
      Nat.mul_pos (by omega) (by omega)
    have hW : bstRedW xs =
        bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) +
          (bstRedExp xs + 1) * xs.sum := rfl
    omega
  have hlb_both : ∀ L : Fin (bstRedF1 xs).length → ℕ, IsBSTLevelVector L →
      bstRedW xs ≤ bstCostNat L (listToVec (bstRedF1 xs)) ∧
      bstRedW xs ≤ bstCostNat L
        (fun i => listToVec (bstRedF2 xs)
          ⟨i.1, by rw [length_bstRedF2, ← length_bstRedF1]; exact i.2⟩) := by
    intro L hL
    have hc1 := bstRed_cost1_ge xs L
    have hc2 := bstRed_cost2_ge xs L
    rcases bstRed_sep_cases xs hL with ⟨hsep, hout⟩ | hbig
    · have hp1 : (bstRedExp xs + 1) * xs.sum ≤
          ∑ i : Fin (bstRedM xs), L ⟨3 * i.1, by rw [length_bstRedF1]; omega⟩ *
            (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
        rw [← sum_bstRedPad_fin xs, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_right _
            (hout ⟨3 * i.1, by rw [length_bstRedF1]; omega⟩ (by dsimp; omega))
      have hp2 : (bstRedExp xs + 1) * xs.sum ≤
          ∑ i : Fin (bstRedM xs), L ⟨3 * i.1 + 1, by rw [length_bstRedF1]; omega⟩ *
            (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
        rw [← sum_bstRedPad_fin xs, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_right _
            (hout ⟨3 * i.1 + 1, by rw [length_bstRedF1]; omega⟩ (by dsimp; omega))
      have hW : bstRedW xs =
          bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) +
            (bstRedExp xs + 1) * xs.sum := rfl
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_, hW_pos⟩
  · apply le_antisymm
    · obtain ⟨ht, hc1, _⟩ := bstOfBits_costs xs (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero] at hc1
      rw [← hc1]
      exact optBSTCostNat_le_bstCostNat _ ht
    · rw [← bstCostNat_optBSTTreeNat]
      exact (hlb_both _ (bstLevelVec_isBSTLevelVector (isBST_optBSTTreeNat _))).1
  · apply le_antisymm
    · obtain ⟨ht, _, hc2⟩ := bstOfBits_costs xs (fun _ => true)
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero] at hc2
      rw [← hc2]
      exact optBSTCostNat_le_bstCostNat _ ht
    · rw [← bstCostNat_optBSTTreeNat]
      exact (hlb_both _ (bstLevelVec_isBSTLevelVector (isBST_optBSTTreeNat _))).2

/-- Core equivalence of the reduction (`main.tex:223-236`): when `xs.sum` is even, `xs ∈ Partition`
iff there exists a BST level vector achieving cost at most `bstRedW xs + xs.sum / 2` in both
`bstRedF1 xs` and `bstRedF2 xs`. -/
private theorem reduction_even_iff {xs : List ℕ} (heven : xs.sum % 2 = 0) :
    xs ∈ Partition ↔
      ∃ L : Fin (bstRedF1 xs).length → ℕ, IsBSTLevelVector L ∧
        bstCostNat L (listToVec (bstRedF1 xs)) ≤ bstRedW xs + xs.sum / 2 ∧
        bstCostNat L (fun i => listToVec (bstRedF2 xs)
          ⟨i.1, by rw [length_bstRedF2, ← length_bstRedF1]; exact i.2⟩) ≤
          bstRedW xs + xs.sum / 2 := by
  have hm_eq : bstRedM xs = 2 ^ bstRedExp xs := bstRedM_eq_two_pow xs
  have hlen1 : (bstRedF1 xs).length = 3 * bstRedM xs - 1 := length_bstRedF1 xs
  have hlen_le : xs.length ≤ bstRedM xs := length_le_bstRedM xs
  have hlen_le2 : xs.length ≤ 2 ^ bstRedExp xs := hm_eq ▸ hlen_le
  have hD : 2 * (xs.sum / 2) = xs.sum := by omega
  constructor
  · intro hpart
    rw [mem_Partition_iff_sublist] at hpart
    obtain ⟨sub, hsub, hsum⟩ := hpart
    have hex_mask : ∀ {l s : List ℕ}, List.Sublist s l →
        ∃ mask : Fin l.length → Bool,
          (∑ i : Fin l.length, if mask i then l[i.1]'i.2 else 0) = s.sum := by
      intro l s hs
      induction hs with
      | slnil => exact ⟨fun i => i.elim0, by simp⟩
      | @cons l1 l2 a _ ih =>
        obtain ⟨mask, hmask⟩ := ih
        refine ⟨Fin.cases false mask, ?_⟩
        rw [← hmask]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          Bool.false_eq_true, ↓reduceIte, zero_add]
        rfl
      | @cons_cons l1 l2 a _ ih =>
        obtain ⟨mask, hmask⟩ := ih
        refine ⟨Fin.cases true mask, ?_⟩
        rw [List.sum_cons, ← hmask]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          ↓reduceIte, Fin.val_zero, List.getElem_cons_zero]
        rfl
    obtain ⟨mask, hmask⟩ := hex_mask hsub
    let b : Fin (2 ^ bstRedExp xs) → Bool :=
      fun i => if h : i.1 < xs.length then mask ⟨i.1, h⟩ else false
    obtain ⟨ht, hc1, hc2⟩ := bstOfBits_costs xs b
    have hsum1 : (∑ i : Fin (2 ^ bstRedExp xs),
        if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)
        else 0) = xs.sum / 2 := by
      have hsplit : (∑ i : Fin (2 ^ bstRedExp xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)
          else 0) = ∑ i : Fin xs.length, if mask i then xs[i.1]'i.2 else 0 := by
        rw [← Finset.sum_subset (subset_univ (univ.filter fun i : Fin (2 ^ bstRedExp xs) =>
            i.1 < xs.length)) (fun i _ hi => by
              simp only [mem_filter, mem_univ, true_and, not_lt] at hi
              simp [b, show ¬ i.1 < xs.length by omega])]
        refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.1 < xs.length := (mem_filter.1 hi).2
            simp only [b, dite_eq_left hlt]
            split_ifs
            · simp [bstRedPad, List.getElem_append_left hlt]
            · rfl)
      rw [hsplit, hmask]; omega
    have hsum_all : (∑ i : Fin (2 ^ bstRedExp xs),
        (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)) = xs.sum := by
      rw [← sum_bstRedPad_fin xs]
      refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [hm_eq]; exact i.2⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by rw [← hm_eq]; exact i.2⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    have hsum2 : (∑ i : Fin (2 ^ bstRedExp xs),
        if b i then 0
        else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)) =
        xs.sum / 2 := by
      have hadd : (∑ i : Fin (2 ^ bstRedExp xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)
          else 0) +
          (∑ i : Fin (2 ^ bstRedExp xs),
          if b i then 0
          else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2)) =
          ∑ i : Fin (2 ^ bstRedExp xs),
            (bstRedPad xs)[i.1]'(by rw [length_bstRedPad, hm_eq]; exact i.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by cases b i <;> simp
      omega
    exact ⟨bstLevelVec _ (bstOfBits (bstRedExp xs) 0 b), bstLevelVec_isBSTLevelVector ht,
      by omega, by omega⟩
  · rintro ⟨L, hL, hc1, hc2⟩
    have hge1 := bstRed_cost1_ge xs L
    have hge2 := bstRed_cost2_ge xs L
    rcases bstRed_sep_cases xs hL with ⟨hsep, hout⟩ | hbig
    · -- Adjacent keys `3*i` and `3*i + 1` cannot share the same level (Definition 1).
      have hne_adj : ∀ i : Fin (bstRedM xs),
          L ⟨3 * i.1, by omega⟩ ≠ L ⟨3 * i.1 + 1, by omega⟩ := by
        intro i heq
        obtain ⟨r, hr1, hr2, _⟩ := hL.sep (i := ⟨3 * i.1, by omega⟩)
          (j := ⟨3 * i.1 + 1, by omega⟩) (by simp [Fin.lt_def]) heq
        simp only [Fin.lt_def] at hr1 hr2
        omega
      let b : Fin (bstRedM xs) → Bool :=
        fun i => decide (bstRedExp xs + 2 ≤ L ⟨3 * i.1, by omega⟩)
      have hpair_ge : ∀ i : Fin (bstRedM xs),
          bstRedExp xs + 1 + (if b i then 1 else 0) ≤ L ⟨3 * i.1, by omega⟩ ∧
          bstRedExp xs + 1 + (if b i then 0 else 1) ≤ L ⟨3 * i.1 + 1, by omega⟩ := by
        intro i
        have h0 := hout ⟨3 * i.1, by omega⟩ (by dsimp; omega)
        have h1 := hout ⟨3 * i.1 + 1, by omega⟩ (by dsimp; omega)
        have hne := hne_adj i
        dsimp only [b]
        by_cases hbi : bstRedExp xs + 2 ≤ L ⟨3 * i.1, by omega⟩ <;> simp [hbi] <;> omega
      have hW_eq : bstRedW xs =
          bstRedWeight xs * completeTreeLevelSum (bstRedExp xs) (bstRedM xs) +
            (bstRedExp xs + 1) * xs.sum := rfl
      have hS0_ge : (bstRedExp xs + 1) * xs.sum +
          (∑ i : Fin (bstRedM xs),
            if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) else 0) ≤
          ∑ i : Fin (bstRedM xs), L ⟨3 * i.1, by omega⟩ *
            (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
        rw [← sum_bstRedPad_fin xs, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp := (hpair_ge i).1
        cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte, add_zero] at hp ⊢ <;>
          nlinarith
      have hS1_ge : (bstRedExp xs + 1) * xs.sum +
          (∑ i : Fin (bstRedM xs),
            if b i then 0 else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2)) ≤
          ∑ i : Fin (bstRedM xs), L ⟨3 * i.1 + 1, by omega⟩ *
            (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) := by
        rw [← sum_bstRedPad_fin xs, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp := (hpair_ge i).2
        cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte, add_zero] at hp ⊢ <;>
          nlinarith
      have hsum_add : (∑ i : Fin (bstRedM xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) else 0) +
          (∑ i : Fin (bstRedM xs),
          if b i then 0 else (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2)) =
          xs.sum := by
        rw [← Finset.sum_add_distrib, ← sum_bstRedPad_fin xs]
        refine Finset.sum_congr rfl fun i _ => by cases b i <;> simp
      have hsum1_eq : (∑ i : Fin (bstRedM xs),
          if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) else 0) =
          xs.sum / 2 := by omega
      rw [mem_Partition_iff_sublist]
      have hsub_of_mask : ∀ (l : List ℕ) (f : Fin l.length → Bool),
          ∃ s, List.Sublist s l ∧ s.sum = ∑ i : Fin l.length, if f i then l[i.1]'i.2 else 0 := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], .slnil, by simp⟩
        | cons a t ih =>
          intro f
          obtain ⟨s, hs, hsum⟩ := ih (fun i => f i.succ)
          cases hf0 : f 0
          · refine ⟨s, hs.cons a, ?_⟩
            simpa [Fin.sum_univ_succ, hf0] using hsum
          · refine ⟨a :: s, hs.cons_cons a, ?_⟩
            simpa [Fin.sum_univ_succ, hf0] using hsum
      obtain ⟨s, hs, hssum⟩ := hsub_of_mask xs (fun i => b ⟨i.1, by omega⟩)
      refine ⟨s, hs, ?_⟩
      have heq_sub : (∑ i : Fin xs.length, if b ⟨i.1, by omega⟩ then xs[i.1]'i.2 else 0) =
          ∑ i : Fin (bstRedM xs),
            if b i then (bstRedPad xs)[i.1]'(by rw [length_bstRedPad]; exact i.2) else 0 := by
        symm
        rw [← Finset.sum_subset (subset_univ (univ.filter fun i : Fin (bstRedM xs) =>
            i.1 < xs.length)) (fun i _ hi => by
              simp only [mem_filter, mem_univ, true_and, not_lt] at hi
              split_ifs
              · simp [bstRedPad, List.getElem_append_right hi]
              · rfl)]
        refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.1 < xs.length := (mem_filter.1 hi).2
            split_ifs
            · simp [bstRedPad, List.getElem_append_left hlt]
            · rfl)
      omega
    · omega

/-- The fallback instance `([1, 0], [0, 1])` has optimal cost `1` in each scenario and no BST
achieving cost `≤ 1` in both scenarios. -/
private theorem fallback_not_mem :
    (⟨[1, 0], [0, 1], 1⟩ : RobustBSTCostInstance) ∉ RobustBSTCost ∧
    (⟨[1, 0], [0, 1], 1, 1⟩ : RobustBSTCompRatioInstance) ∉ RobustBSTCompRatio ∧
    (⟨[1, 0], [0, 1], 0⟩ : RobustBSTRegretInstance) ∉ RobustBSTRegret := by
  have hno : ∀ L : Fin 2 → ℕ, IsBSTLevelVector L →
      ¬ (bstCostNat L (listToVec [1, 0]) ≤ 1 ∧ bstCostNat L (listToVec [0, 1]) ≤ 1) := by
    rintro L hL ⟨h1, h2⟩
    have hb0 := (hL.bounds 0).1
    have hb1 := (hL.bounds 1).1
    simp only [bstCostNat_eq_sum, Fin.sum_univ_two, listToVec, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, mul_one, mul_zero, add_zero] at h1
    simp only [bstCostNat_eq_sum, Fin.sum_univ_two, listToVec, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, mul_one, mul_zero, zero_add] at h2
    have hL0 : L 0 = 1 := by omega
    have hL1 : L 1 = 1 := by omega
    obtain ⟨r, hr1, hr2, _⟩ := hL.sep (i := 0) (j := 1) (by decide) (by omega)
    simp only [Fin.lt_def] at hr1 hr2
    omega
  have hopt1 : optBSTCostNat (listToVec [1, 0]) = 1 := by
    apply le_antisymm
    · have ht : IsBST 0 2 (.node 1 .nil (.node 2 .nil .nil)) :=
        .node (by omega) (by omega) (.nil 0) (.node (by omega) (by omega) (.nil 1) (.nil 2))
      have hc : bstCostNat (bstLevelVec 2 (.node 1 .nil (.node 2 .nil .nil)))
          (listToVec [1, 0]) = 1 := by
        simp [bstCostNat_bstLevelVec_eq_sum, Fin.sum_univ_two, listToVec, searchVisits]
      exact hc ▸ optBSTCostNat_le_bstCostNat _ ht
    · rw [← bstCostNat_optBSTTreeNat]
      have hb :=
        ((bstLevelVec_isBSTLevelVector (isBST_optBSTTreeNat (listToVec [1, 0]))).bounds 0).1
      have hge := Finset.single_le_sum
        (f := fun i : Fin ([1, 0] : List ℕ).length =>
          bstLevelVec ([1, 0] : List ℕ).length (optBSTTreeNat (listToVec [1, 0])) i *
            listToVec [1, 0] i)
        (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin ([1, 0] : List ℕ).length))
      have hv : listToVec [1, 0] 0 = 1 := rfl
      rw [bstCostNat_eq_sum]; rw [hv, mul_one] at hge; omega
  have hopt2 : optBSTCostNat (listToVec [0, 1]) = 1 := by
    apply le_antisymm
    · have ht : IsBST 0 2 (.node 2 (.node 1 .nil .nil) .nil) :=
        .node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1)) (.nil 2)
      have hc : bstCostNat (bstLevelVec 2 (.node 2 (.node 1 .nil .nil) .nil))
          (listToVec [0, 1]) = 1 := by
        simp [bstCostNat_bstLevelVec_eq_sum, Fin.sum_univ_two, listToVec, searchVisits]
      exact hc ▸ optBSTCostNat_le_bstCostNat _ ht
    · rw [← bstCostNat_optBSTTreeNat]
      have hb :=
        ((bstLevelVec_isBSTLevelVector (isBST_optBSTTreeNat (listToVec [0, 1]))).bounds 1).1
      have hge := Finset.single_le_sum
        (f := fun i : Fin ([0, 1] : List ℕ).length =>
          bstLevelVec ([0, 1] : List ℕ).length (optBSTTreeNat (listToVec [0, 1])) i *
            listToVec [0, 1] i)
        (fun _ _ => Nat.zero_le _) (mem_univ (1 : Fin ([0, 1] : List ℕ).length))
      have hv : listToVec [0, 1] 1 = 1 := rfl
      rw [bstCostNat_eq_sum]; rw [hv, mul_one] at hge; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RobustBSTCost, Set.mem_ofPred_eq]
    rintro ⟨_, L, hL, h1, h2⟩; exact hno L hL ⟨h1, h2⟩
  · dsimp only [RobustBSTCompRatio, Set.mem_ofPred_eq]
    rintro ⟨_, _, L, hL, h1, h2⟩
    change bstCostNat L (listToVec [0, 1]) * 1 ≤ 1 * optBSTCostNat (listToVec [0, 1]) at h2
    simp only [mul_one, hopt1] at h1
    simp only [mul_one, hopt2] at h2
    exact hno L hL ⟨h1, h2⟩
  · dsimp only [RobustBSTRegret, Set.mem_ofPred_eq]
    rintro ⟨_, L, hL, h1, h2⟩
    change bstCostNat L (listToVec [0, 1]) ≤ optBSTCostNat (listToVec [0, 1]) + 0 at h2
    simp only [add_zero, hopt1] at h1
    simp only [add_zero, hopt2] at h2
    exact hno L hL ⟨h1, h2⟩

/-- Correctness of `partitionToRobustBSTCost`. -/
theorem partitionToRobustBSTCost_mem_iff (xs : List ℕ) :
    partitionToRobustBSTCost xs ∈ RobustBSTCost ↔ xs ∈ Partition := by
  unfold partitionToRobustBSTCost
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h fallback_not_mem.1, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    rw [reduction_even_iff heven]
    dsimp only [RobustBSTCost, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, L, hL, h1, h2⟩; exact ⟨L, hL, h1, h2⟩
    · rintro ⟨L, hL, h1, h2⟩
      exact ⟨(length_bstRedF1 xs).trans (length_bstRedF2 xs).symm, L, hL, h1, h2⟩

/-- Correctness of `partitionToRobustBSTCompRatio`. -/
theorem partitionToRobustBSTCompRatio_mem_iff (xs : List ℕ) :
    partitionToRobustBSTCompRatio xs ∈ RobustBSTCompRatio ↔ xs ∈ Partition := by
  unfold partitionToRobustBSTCompRatio
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h fallback_not_mem.2.1, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    obtain ⟨hopt1, hopt2, hWpos⟩ := optBSTCostNat_bstRed xs
    rw [reduction_even_iff heven]
    dsimp only [RobustBSTCompRatio, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, L, hL, h1, h2⟩
      rw [hopt1] at h1; rw [hopt2] at h2
      exact ⟨L, hL, Nat.le_of_mul_le_mul_right h1 hWpos, Nat.le_of_mul_le_mul_right h2 hWpos⟩
    · rintro ⟨L, hL, h1, h2⟩
      refine ⟨(length_bstRedF1 xs).trans (length_bstRedF2 xs).symm, hWpos, L, hL, ?_, ?_⟩
      · rw [hopt1]; exact Nat.mul_le_mul_right _ h1
      · rw [hopt2]; exact Nat.mul_le_mul_right _ h2

/-- Correctness of `partitionToRobustBSTRegret`. -/
theorem partitionToRobustBSTRegret_mem_iff (xs : List ℕ) :
    partitionToRobustBSTRegret xs ∈ RobustBSTRegret ↔ xs ∈ Partition := by
  unfold partitionToRobustBSTRegret
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h fallback_not_mem.2.2, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    obtain ⟨hopt1, hopt2, _⟩ := optBSTCostNat_bstRed xs
    rw [reduction_even_iff heven]
    dsimp only [RobustBSTRegret, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, L, hL, h1, h2⟩
      rw [hopt1] at h1; rw [hopt2] at h2
      exact ⟨L, hL, h1, h2⟩
    · rintro ⟨L, hL, h1, h2⟩
      refine ⟨(length_bstRedF1 xs).trans (length_bstRedF2 xs).symm, L, hL, ?_, ?_⟩
      · rw [hopt1]; exact h1
      · rw [hopt2]; exact h2

/-! ## Polynomial-time computability of the reductions -/

private theorem polyTime_bstRedExp :
    ComputableInPolyTime bstRedExp (encList encNat) encUnary := by
  unfold bstRedExp
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  have hclog : ComputableInPolyTime (fun xs : List ℕ => Nat.clog 2 xs.length)
      (encList encNat) encUnary :=
    (unary_clog_const 2).comp hlen
  exact unary_max.comp ((const 1).prod hclog)

private theorem polyTime_bstRedM :
    ComputableInPolyTime bstRedM (encList encNat) encUnary := by
  unfold bstRedM
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  have hpow : ComputableInPolyTime (fun xs : List ℕ => 2 ^ Nat.clog 2 xs.length)
      (encList encNat) encUnary :=
    unary_pow_clog_const hlen 2 2
  exact unary_max.comp ((const 2).prod hpow)

private theorem polyTime_bstRedPad :
    ComputableInPolyTime bstRedPad (encList encNat) (encList encNat) := by
  unfold bstRedPad
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  have hdiff : ComputableInPolyTime (fun xs : List ℕ => bstRedM xs - xs.length)
      (encList encNat) encUnary :=
    unary_sub' polyTime_bstRedM hlen
  have hrep : ComputableInPolyTime (fun xs : List ℕ => List.replicate (bstRedM xs - xs.length) 0)
      (encList encNat) (encList encNat) :=
    replicate hdiff (const 0)
  exact (listAppend encNat).comp (id'.prod hrep)

private theorem polyTime_bstRedWeight :
    ComputableInPolyTime bstRedWeight (encList encNat) encNat := by
  unfold bstRedWeight
  have hℓ : ComputableInPolyTime bstRedExp (encList encNat) encNat :=
    unary_to_binary.comp polyTime_bstRedExp
  have hℓ2 : ComputableInPolyTime (fun xs => bstRedExp xs + 2) (encList encNat) encNat :=
    binary_add' hℓ (const 2)
  have hmul : ComputableInPolyTime (fun xs => (bstRedExp xs + 2) * xs.sum)
      (encList encNat) encNat :=
    binary_mul.comp (hℓ2.prod binary_sum)
  exact binary_add' hmul (const 1)

private theorem polyTime_bstRedW :
    ComputableInPolyTime bstRedW (encList encNat) encNat := by
  unfold bstRedW completeTreeLevelSum
  have hℓ : ComputableInPolyTime bstRedExp (encList encNat) encNat :=
    unary_to_binary.comp polyTime_bstRedExp
  have hm : ComputableInPolyTime bstRedM (encList encNat) encNat :=
    unary_to_binary.comp polyTime_bstRedM
  have hK : ComputableInPolyTime (fun xs => (bstRedExp xs - 1) * bstRedM xs + 1)
      (encList encNat) encNat :=
    binary_add' (binary_mul.comp ((binary_sub' hℓ (const 1)).prod hm)) (const 1)
  have h1 : ComputableInPolyTime
      (fun xs => bstRedWeight xs * ((bstRedExp xs - 1) * bstRedM xs + 1))
      (encList encNat) encNat :=
    binary_mul.comp (polyTime_bstRedWeight.prod hK)
  have h2 : ComputableInPolyTime (fun xs => (bstRedExp xs + 1) * xs.sum)
      (encList encNat) encNat :=
    binary_mul.comp ((binary_add' hℓ (const 1)).prod binary_sum)
  exact binary_add' h1 h2

private theorem polyTime_bstRedF1 :
    ComputableInPolyTime bstRedF1 (encList encNat) (encList encNat) := by
  unfold bstRedF1
  have htriple : ComputableInPolyTime (fun p : ℕ × ℕ => [p.2, 0, p.1])
      (encPair encNat encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.snd encNat encNat).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((const 0).prod ((ComputableInPolyTime.cons encNat).comp
            ((ComputableInPolyTime.fst encNat encNat).prod (const []))))))
  exact listTakeWithInput (flatMapWith htriple polyTime_bstRedWeight polyTime_bstRedPad)
    (unary_sub' (unary_mul' (const 3) polyTime_bstRedM) (const 1))

private theorem polyTime_bstRedF2 :
    ComputableInPolyTime bstRedF2 (encList encNat) (encList encNat) := by
  unfold bstRedF2
  have htriple : ComputableInPolyTime (fun p : ℕ × ℕ => [0, p.2, p.1])
      (encPair encNat encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((const 0).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((ComputableInPolyTime.snd encNat encNat).prod ((ComputableInPolyTime.cons encNat).comp
            ((ComputableInPolyTime.fst encNat encNat).prod (const []))))))
  exact listTakeWithInput (flatMapWith htriple polyTime_bstRedWeight polyTime_bstRedPad)
    (unary_sub' (unary_mul' (const 3) polyTime_bstRedM) (const 1))

private theorem polyTime_isOddSum :
    ComputableInPolyTime (fun xs : List ℕ => xs.sum &&& 1 == 1) (encList encNat) encBool :=
  (binary_and' binary_sum (const 1)).beq (const 1)

private theorem polyTime_halfSum :
    ComputableInPolyTime (fun xs : List ℕ => xs.sum >>> 1) (encList encNat) encNat :=
  binary_shiftRight' binary_sum (const 1)

/-- `partitionToRobustBSTCost` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustBSTCost :
    ComputableInPolyTime partitionToRobustBSTCost (encList encNat) encRobustBSTCost := by
  have hmain : ComputableInPolyTime
      (fun xs => ((bstRedF1 xs, bstRedF2 xs), bstRedW xs + (xs.sum >>> 1)))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    (polyTime_bstRedF1.prod polyTime_bstRedF2).prod
      (binary_add' polyTime_bstRedW polyTime_halfSum)
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0], [0, 1]), 1)
        else ((bstRedF1 xs, bstRedF2 xs), bstRedW xs + (xs.sum >>> 1)))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    ComputableInPolyTime.ite polyTime_isOddSum (const (([1, 0], [0, 1]), 1)) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustBSTCost
  split_ifs <;> rw [encRobustBSTCost, Function.Embedding.trans_apply] <;> rfl

/-- `partitionToRobustBSTCompRatio` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustBSTCompRatio :
    ComputableInPolyTime partitionToRobustBSTCompRatio (encList encNat) encRobustBSTCompRatio := by
  have hmain : ComputableInPolyTime
      (fun xs => ((bstRedF1 xs, bstRedF2 xs), (bstRedW xs + (xs.sum >>> 1), bstRedW xs)))
      (encList encNat)
      (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) :=
    (polyTime_bstRedF1.prod polyTime_bstRedF2).prod
      ((binary_add' polyTime_bstRedW polyTime_halfSum).prod polyTime_bstRedW)
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0], [0, 1]), (1, 1))
        else ((bstRedF1 xs, bstRedF2 xs), (bstRedW xs + (xs.sum >>> 1), bstRedW xs)))
      (encList encNat)
      (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) :=
    ComputableInPolyTime.ite polyTime_isOddSum (const (([1, 0], [0, 1]), (1, 1))) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustBSTCompRatio
  split_ifs <;> rw [encRobustBSTCompRatio, Function.Embedding.trans_apply] <;> rfl

/-- `partitionToRobustBSTRegret` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustBSTRegret :
    ComputableInPolyTime partitionToRobustBSTRegret (encList encNat) encRobustBSTRegret := by
  have hmain : ComputableInPolyTime
      (fun xs => ((bstRedF1 xs, bstRedF2 xs), xs.sum >>> 1))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    (polyTime_bstRedF1.prod polyTime_bstRedF2).prod polyTime_halfSum
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0], [0, 1]), 0)
        else ((bstRedF1 xs, bstRedF2 xs), xs.sum >>> 1))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    ComputableInPolyTime.ite polyTime_isOddSum (const (([1, 0], [0, 1]), 0)) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustBSTRegret
  split_ifs <;> rw [encRobustBSTRegret, Function.Embedding.trans_apply] <;> rfl

/-! ## Theorem 2: NP-Hardness Across All Three Metrics -/

/-- **Theorem 2 (worst-case cost)** (`\label{thm:bst.nphard}`, `main.tex:202-235`):
the 2-scenario robust BST worst-case cost decision problem is `NP`-hard. -/
theorem robustBSTCost_npHard : NPHard encRobustBSTCost RobustBSTCost :=
  Partition_npHard.trans ⟨partitionToRobustBSTCost,
    computableInPolyTime_partitionToRobustBSTCost,
    fun xs => (partitionToRobustBSTCost_mem_iff xs).symm⟩

/-- **Theorem 2 (competitive ratio)** (`\label{thm:bst.nphard}`, `main.tex:202-205,236`):
the 2-scenario robust BST competitive-ratio decision problem is `NP`-hard. -/
theorem robustBSTCompRatio_npHard : NPHard encRobustBSTCompRatio RobustBSTCompRatio :=
  Partition_npHard.trans ⟨partitionToRobustBSTCompRatio,
    computableInPolyTime_partitionToRobustBSTCompRatio,
    fun xs => (partitionToRobustBSTCompRatio_mem_iff xs).symm⟩

/-- **Theorem 2 (regret)** (`\label{thm:bst.nphard}`, `main.tex:202-205,236`):
the 2-scenario robust BST regret decision problem is `NP`-hard. -/
theorem robustBSTRegret_npHard : NPHard encRobustBSTRegret RobustBSTRegret :=
  Partition_npHard.trans ⟨partitionToRobustBSTRegret,
    computableInPolyTime_partitionToRobustBSTRegret,
    fun xs => (partitionToRobustBSTRegret_mem_iff xs).symm⟩

/-- Non-vacuity and nontrivial separation witness for Theorem 2: the reduced `[1, 2, 3]`
instance belongs to all three robust BST decision languages, while `[1, 1, 3]` belongs to
none of them. -/
theorem robustBST_hardness_nonvacuous :
    partitionToRobustBSTCost [1, 2, 3] ∈ RobustBSTCost ∧
    partitionToRobustBSTCost [1, 1, 3] ∉ RobustBSTCost ∧
    partitionToRobustBSTCompRatio [1, 2, 3] ∈ RobustBSTCompRatio ∧
    partitionToRobustBSTRegret [1, 2, 3] ∈ RobustBSTRegret := by
  have hyes : ([1, 2, 3] : List ℕ) ∈ Partition := by
    rw [mem_Partition_iff_sublist]
    exact ⟨[3], by simp, by norm_num⟩
  have hno : ([1, 1, 3] : List ℕ) ∉ Partition := by
    rw [mem_Partition_iff]; rintro ⟨s, _, hs⟩; simp at hs; omega
  exact ⟨(partitionToRobustBSTCost_mem_iff _).2 hyes,
    fun h => hno ((partitionToRobustBSTCost_mem_iff _).1 h),
    (partitionToRobustBSTCompRatio_mem_iff _).2 hyes,
    (partitionToRobustBSTRegret_mem_iff _).2 hyes⟩

end Papers.arxiv_2408_11422
