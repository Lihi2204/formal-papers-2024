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
public import Papers.arxiv_2408_11422.HuffmanECP
public import Papers.arxiv_2408_11422.RobustHuffman

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Robust Huffman Trees (Theorem 6)

This module formalizes Theorem 6 (`\label{thm:ht.nphard}`, `main.tex:342-462`) of
Angelopoulos, Dürr, Elenter, and Melidi, *"Scenario-Based Robust Optimization of Tree
Structures"* (`arXiv:2408.11422`): the 2-scenario robust Huffman tree problem is `NP`-hard
(in the formal Turing-machine sense `Cslib.Complexity.NPHard` with binary `encNat` encodings)
under all three performance metrics:

1. **Worst-case cost** (`RobustHTCost`, `robustHTCost_npHard`),
2. **Competitive ratio** (`RobustHTCompRatio`, `robustHTCompRatio_npHard`), and
3. **Regret** (`RobustHTRegret`, `robustHTRegret_npHard`).

The companion module `Papers.arxiv_2408_11422.HuffmanECP` formalizes
`EqualCardinalityPartition`, proves `equalCardinalityPartition_npHard`, and records the compiling
counterexample `ecp_paper_exchange_counterexample` to the `u_j` exchange step in `main.tex:451`.
Here we give the airtight `(3n + 1)`-key `(v_i, u_j, u')` reduction from `Partition` padded with
at least `n = 2^m` zeros (`X = 0`), establishing `OPT₁ = OPT₂` and exact correctness across all
three metrics via a tangent-line Kraft bound.

## Main definitions

* `RobustHTCostInstance`, `encRobustHTCost`, `RobustHTCost`: 2-scenario robust HT worst-case cost.
* `RobustHTCompRatioInstance`, `encRobustHTCompRatio`, `RobustHTCompRatio`: 2-scenario robust HT
  competitive ratio.
* `RobustHTRegretInstance`, `encRobustHTRegret`, `RobustHTRegret`: 2-scenario robust HT regret.
* `partitionToRobustHTCost`, `partitionToRobustHTCompRatio`, `partitionToRobustHTRegret`:
  polynomial-time Karp reductions from `Cslib.Complexity.Partition`.

## Main results

* `robustHTCost_npHard`, `robustHTCompRatio_npHard`, `robustHTRegret_npHard` (Theorem 6):
  `NP`-hardness of 2-scenario robust HT across all three metrics.
* `robustHT_hardness_nonvacuous`: concrete YES-instance (`[1, 2, 3]`) and NO-instance
  (`[1, 1, 3]`) witnesses verifying joint inhabitation and separation.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.Huffman
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ## Decision problems and binary encodings for 2-scenario Robust HT -/

/-- Instance of the 2-scenario robust HT worst-case cost decision problem (`main.tex:338,348`). -/
@[ext] structure RobustHTCostInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Upper bound `V` on worst-case Huffman cost. -/
  threshold : ℕ
  deriving DecidableEq, Repr

/-- Instance of the 2-scenario robust HT competitive-ratio decision problem (`main.tex:345,461`). -/
@[ext] structure RobustHTCompRatioInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Numerator of the competitive-ratio threshold. -/
  num : ℕ
  /-- Denominator of the competitive-ratio threshold (`0 < den`). -/
  den : ℕ
  deriving DecidableEq, Repr

/-- Instance of the 2-scenario robust HT regret decision problem (`main.tex:345,461`). -/
@[ext] structure RobustHTRegretInstance where
  /-- Key frequencies in scenario 1. -/
  f1 : List ℕ
  /-- Key frequencies in scenario 2. -/
  f2 : List ℕ
  /-- Upper bound on worst-case regret. -/
  threshold : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `RobustHTCostInstance`. -/
@[expose] def encRobustHTCost : RobustHTCostInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), x.threshold), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩ :
      RobustHTCostInstance ↪ (List ℕ × List ℕ) × ℕ).trans
    (encPair (encPair (encList encNat) (encList encNat)) encNat)

/-- Binary encoding of `RobustHTCompRatioInstance`. -/
@[expose] def encRobustHTCompRatio : RobustHTCompRatioInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), (x.num, x.den)), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl⟩ :
      RobustHTCompRatioInstance ↪ (List ℕ × List ℕ) × (ℕ × ℕ)).trans
    (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))

/-- Binary encoding of `RobustHTRegretInstance`. -/
@[expose] def encRobustHTRegret : RobustHTRegretInstance ↪ List Bool :=
  (⟨fun x => ((x.f1, x.f2), x.threshold), fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩ :
      RobustHTRegretInstance ↪ (List ℕ × List ℕ) × ℕ).trans
    (encPair (encPair (encList encNat) (encList encNat)) encNat)

/-- Convert a list `l : List ℕ` into an indexed frequency vector `Fin l.length → ℕ`. -/
@[expose] def htListToVec (l : List ℕ) (i : Fin l.length) : ℕ := l[i.1]'i.2

/-- Decision language for 2-scenario robust HT worst-case cost (`main.tex:338,348`). -/
def RobustHTCost : Set RobustHTCostInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length,
    ∃ L : Fin x.f1.length → ℕ, IsValidHTLevelVector L ∧
      htCostNat L (htListToVec x.f1) ≤ x.threshold ∧
      htCostNat L (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤ x.threshold}

/-- Decision language for 2-scenario robust HT competitive ratio (`main.tex:345,461`):
cross-multiplied exact rational inequality `cost(L, F^s) * den ≤ num * OPT(F^s)` with `den > 0`. -/
def RobustHTCompRatio : Set RobustHTCompRatioInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length, 0 < x.den ∧
    ∃ L : Fin x.f1.length → ℕ, IsValidHTLevelVector L ∧
      htCostNat L (htListToVec x.f1) * x.den ≤ x.num * optHTCostNat (htListToVec x.f1) ∧
      htCostNat L (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) * x.den ≤
        x.num * optHTCostNat (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩)}

/-- Decision language for 2-scenario robust HT regret (`main.tex:345,461`):
`cost(L, F^s) ≤ OPT(F^s) + threshold` for `s ∈ {1, 2}`. -/
def RobustHTRegret : Set RobustHTRegretInstance :=
  {x | ∃ hlen : x.f1.length = x.f2.length,
    ∃ L : Fin x.f1.length → ℕ, IsValidHTLevelVector L ∧
      htCostNat L (htListToVec x.f1) ≤ optHTCostNat (htListToVec x.f1) + x.threshold ∧
      htCostNat L (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤
        optHTCostNat (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) + x.threshold}

/-- `RobustHTCost` on nonempty key sets is equivalently witnessed by genuine binary `CodeTree`s. -/
theorem mem_robustHTCost_iff_codeTree {x : RobustHTCostInstance} (hne : x.f1 ≠ []) :
    x ∈ RobustHTCost ↔
      ∃ hlen : x.f1.length = x.f2.length,
        ∃ T : CodeTree (Fin x.f1.length), T.leaves.Perm (List.finRange x.f1.length) ∧
          T.weightedPathLength (htListToVec x.f1) ≤ x.threshold ∧
          T.weightedPathLength (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) ≤
            x.threshold := by
  dsimp only [RobustHTCost, Set.mem_ofPred_eq]
  have hpos : 0 < x.f1.length := List.length_pos_of_ne_nil hne
  constructor
  · rintro ⟨hlen, L, hL, hc1, hc2⟩
    have hkr := isValidHTLevelVector_iff_kraft.mp hL
    have hex := (exists_isPrefixFree_iff_kraft_le_one (univ : Finset (Fin x.f1.length)) L).mpr hkr
    simp only [coe_univ, Set.injOn_univ, Set.image_univ, mem_univ, forall_true_left] at hex
    obtain ⟨code, hinj, hpf, hlenC⟩ := hex
    have hfin_ne : List.finRange x.f1.length ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_finRange, List.length_nil] at this
      omega
    let pairs := (List.finRange x.f1.length).map fun i => (i, code i)
    have hpairs_ne : pairs ≠ [] := fun h => hfin_ne (List.map_eq_nil_iff.mp h)
    have hinc : (pairs.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
      simp only [pairs, List.map_map, Function.comp_def, List.pairwise_map]
      refine (List.nodup_finRange _).imp_of_mem fun {a b} _ _ hab => ?_
      have hcne : code a ≠ code b := fun hEq => hab (hinj hEq)
      exact ⟨fun hp => hcne (hpf _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hp),
        fun hp => hcne.symm (hpf _ ⟨b, rfl⟩ _ ⟨a, rfl⟩ hp)⟩
    obtain ⟨T, hT, hperm, hw1⟩ := treeOfCodebook_spec (w := htListToVec x.f1)
      hpairs_ne hinc (fun _ _ => Nat.zero_le _)
    obtain ⟨T2, hT2, _, hw2⟩ := treeOfCodebook_spec
      (w := fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩)
      hpairs_ne hinc (fun _ _ => Nat.zero_le _)
    have hTeq : T2 = T := Option.some.inj (hT2.symm.trans hT)
    rw [hTeq] at hw2
    have hperm' : T.leaves.Perm (List.finRange x.f1.length) := by
      simpa [pairs, List.map_map, Function.comp_def] using hperm
    have hsum1 : (pairs.map fun p => p.2.length • htListToVec x.f1 p.1).sum =
        htCostNat L (htListToVec x.f1) := by
      rw [htCostNat_eq_sum, ← List.sum_ofFn (f := fun i => L i * htListToVec x.f1 i),
        List.ofFn_eq_map]
      simp [pairs, List.map_map, Function.comp_def, hlenC]
    have hsum2 : (pairs.map fun p =>
        p.2.length • htListToVec x.f2 ⟨p.1.1, by rw [← hlen]; exact p.1.2⟩).sum =
        htCostNat L (fun i => htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩) := by
      rw [htCostNat_eq_sum, ← List.sum_ofFn (f := fun i =>
          L i * htListToVec x.f2 ⟨i.1, by rw [← hlen]; exact i.2⟩), List.ofFn_eq_map]
      simp [pairs, List.map_map, Function.comp_def, hlenC]
    exact ⟨hlen, T, hperm', hw1.trans (hsum1 ▸ hc1), hw2.trans (hsum2 ▸ hc2)⟩
  · rintro ⟨hlen, T, hperm, hc1, hc2⟩
    refine ⟨hlen, htLevelVec T, htLevelVec_isValid hperm, ?_, ?_⟩
    · rwa [htCostNat_htLevelVec_eq hperm]
    · rwa [htCostNat_htLevelVec_eq hperm]

/-! ## Polynomial-time reduction from `Partition` to 2-scenario Robust HT -/

/-- Padded exponent `m(xs) = max 1 ⌈log₂ |xs|⌉` (`m ≥ 1`). -/
@[expose] def htRedExp (xs : List ℕ) : ℕ := max 1 (Nat.clog 2 xs.length)

/-- Power-of-two half-block size `n(xs) = max 2 (2 ^ ⌈log₂ |xs|⌉) = 2 ^ htRedExp xs ≥ |xs|`. -/
@[expose] def htRedN (xs : List ℕ) : ℕ := max 2 (2 ^ Nat.clog 2 xs.length)

/-- Zero-padded list `a` of length `2 * htRedN xs` (with at least `htRedN xs` trailing zeros,
guaranteeing `X = 0` so both single-scenario optimal costs coincide with `htRedOpt xs`). -/
@[expose] def htRedPad (xs : List ℕ) : List ℕ :=
  xs ++ List.replicate (2 * htRedN xs - xs.length) 0

/-- Level-sum constant `z = 2n(m+3) + n(m+2) = n(3m + 8)` (`main.tex:371`). -/
@[expose] def htRedZ (xs : List ℕ) : ℕ :=
  htRedN xs * (3 * htRedExp xs + 8)

/-- Large base weight `M = (2m + 5) * (xs.sum / 2) + 2 * xs.sum + 1`, satisfying `M > D(2m + 5)`,
`M ≥ 4D`, and `M - a_i ≥ 1` (`main.tex:361,397`). -/
@[expose] def htRedM (xs : List ℕ) : ℕ :=
  (2 * htRedExp xs + 5) * (xs.sum >>> 1) + 2 * xs.sum + 1

/-- Heavy anchor weight `C₁ = z * M + (2m + 5) * (xs.sum / 2) + 1` in scenario 1
(`main.tex:361,397`). -/
@[expose] def htRedC1 (xs : List ℕ) : ℕ :=
  htRedZ xs * htRedM xs + (2 * htRedExp xs + 5) * (xs.sum >>> 1) + 1

/-- Heavy anchor weight `C₂ = C₁ + (2m + 5) * xs.sum` in scenario 2 (`main.tex:371`). -/
@[expose] def htRedC2 (xs : List ℕ) : ℕ :=
  htRedC1 xs + (2 * htRedExp xs + 5) * xs.sum

/-- Common single-scenario optimal Huffman cost `OPT₁ = OPT₂ = C₁ + z * M + (m + 2) * xs.sum`. -/
@[expose] def htRedOpt (xs : List ℕ) : ℕ :=
  htRedC1 xs + htRedZ xs * htRedM xs + (htRedExp xs + 2) * xs.sum

/-- Scenario 1 frequency list of length `3n + 1`: `(M + a_0, …, M + a_{2n-1}, M, …, M, C₁)`. -/
@[expose] def htRedF1 (xs : List ℕ) : List ℕ :=
  ((htRedPad xs).map fun a => htRedM xs + a) ++
    (List.replicate (htRedN xs) (htRedM xs) ++ [htRedC1 xs])

/-- Scenario 2 frequency list of length `3n + 1`: `(M - a_0, …, M - a_{2n-1}, M, …, M, C₂)`. -/
@[expose] def htRedF2 (xs : List ℕ) : List ℕ :=
  ((htRedPad xs).map fun a => htRedM xs - a) ++
    (List.replicate (htRedN xs) (htRedM xs) ++ [htRedC2 xs])

/-- Reduction `Partition → RobustHTCost` (`main.tex:356-377`). Odd-sum inputs map to the fixed
NO-instance `([1, 0, 0], [0, 1, 0], 1)`. -/
@[expose] def partitionToRobustHTCost (xs : List ℕ) : RobustHTCostInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0, 0], [0, 1, 0], 1⟩
  else
    ⟨htRedF1 xs, htRedF2 xs, htRedOpt xs + (xs.sum >>> 1)⟩

/-- Reduction `Partition → RobustHTCompRatio` (`main.tex:345,461`). -/
@[expose] def partitionToRobustHTCompRatio (xs : List ℕ) : RobustHTCompRatioInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0, 0], [0, 1, 0], 1, 1⟩
  else
    ⟨htRedF1 xs, htRedF2 xs, htRedOpt xs + (xs.sum >>> 1), htRedOpt xs⟩

/-- Reduction `Partition → RobustHTRegret` (`main.tex:345,461`). -/
@[expose] def partitionToRobustHTRegret (xs : List ℕ) : RobustHTRegretInstance :=
  if xs.sum &&& 1 == 1 then
    ⟨[1, 0, 0], [0, 1, 0], 0⟩
  else
    ⟨htRedF1 xs, htRedF2 xs, xs.sum >>> 1⟩

/-! ## Structural and indexing lemmas on the padded HT reduction -/

private theorem htRedN_eq_two_pow (xs : List ℕ) : htRedN xs = 2 ^ htRedExp xs := by
  unfold htRedN htRedExp
  by_cases h : Nat.clog 2 xs.length = 0
  · simp [h]
  · have h1 : 1 ≤ Nat.clog 2 xs.length := by omega
    have h2 : 2 ≤ 2 ^ Nat.clog 2 xs.length := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.clog 2 xs.length := Nat.pow_le_pow_right (by omega) h1
    rw [max_eq_right h1, max_eq_right h2]

private theorem htRedExp_pos (xs : List ℕ) : 1 ≤ htRedExp xs := le_max_left 1 _

private theorem length_le_htRedN (xs : List ℕ) : xs.length ≤ htRedN xs :=
  (Nat.le_pow_clog (by omega) xs.length).trans (le_max_right 2 _)

private theorem length_htRedPad (xs : List ℕ) : (htRedPad xs).length = 2 * htRedN xs := by
  have := length_le_htRedN xs
  simp only [htRedPad, List.length_append, List.length_replicate]; omega

private theorem sum_htRedPad (xs : List ℕ) : (htRedPad xs).sum = xs.sum := by
  simp [htRedPad]

private theorem sum_htRedPad_fin (xs : List ℕ) :
    (∑ i : Fin (2 * htRedN xs), (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
      xs.sum := by
  rw [← sum_htRedPad xs]
  have hlenp := length_htRedPad xs
  rw [← List.sum_ofFn (f := fun i : Fin (2 * htRedN xs) =>
    (htRedPad xs)[i.1]'(by rw [hlenp]; exact i.2))]
  congr 1; apply List.ext_getElem <;> simp [hlenp]

private theorem htRedPad_getElem_le_sum (xs : List ℕ) (k : ℕ) (hk : k < 2 * htRedN xs) :
    (htRedPad xs)[k]'(by rw [length_htRedPad]; exact hk) ≤ xs.sum := by
  rw [← sum_htRedPad xs]
  exact List.le_sum_of_mem (List.getElem_mem _)

private theorem htRedPad_getElem_ge_n (xs : List ℕ) (k : ℕ) (hk1 : htRedN xs ≤ k)
    (hk2 : k < 2 * htRedN xs) :
    (htRedPad xs)[k]'(by rw [length_htRedPad]; exact hk2) = 0 := by
  have hle := length_le_htRedN xs
  simp [htRedPad, List.getElem_append_right (by omega : xs.length ≤ k)]

private theorem length_htRedF1 (xs : List ℕ) : (htRedF1 xs).length = 3 * htRedN xs + 1 := by
  simp [htRedF1, length_htRedPad]; omega

private theorem length_htRedF2 (xs : List ℕ) : (htRedF2 xs).length = 3 * htRedN xs + 1 := by
  simp [htRedF2, length_htRedPad]; omega

private theorem htRedF1_getElem (xs : List ℕ) (k : ℕ) (hk : k < 3 * htRedN xs + 1) :
    (htRedF1 xs)[k]'(by rw [length_htRedF1]; exact hk) =
      if h1 : k < 2 * htRedN xs then
        htRedM xs + (htRedPad xs)[k]'(by rw [length_htRedPad]; exact h1)
      else if k < 3 * htRedN xs then htRedM xs
      else htRedC1 xs := by
  unfold htRedF1
  have hlenp := length_htRedPad xs
  by_cases h1 : k < 2 * htRedN xs
  · rw [dite_eq_left h1, List.getElem_append_left (by simp only [List.length_map, hlenp]; exact h1),
      List.getElem_map]
  · rw [dite_eq_right h1, List.getElem_append_right (by simp only [List.length_map, hlenp]; omega)]
    by_cases h2 : k < 3 * htRedN xs
    · rw [ite_eq_left h2,
        List.getElem_append_left
          (by simp only [List.length_map, List.length_replicate, hlenp]; omega)]
      simp
    · rw [ite_eq_right h2,
        List.getElem_append_right
          (by simp only [List.length_map, List.length_replicate, hlenp]; omega)]
      have hidx : k - (htRedPad xs).length - htRedN xs = 0 := by omega
      simp [hidx]

private theorem htRedF2_getElem (xs : List ℕ) (k : ℕ) (hk : k < 3 * htRedN xs + 1) :
    (htRedF2 xs)[k]'(by rw [length_htRedF2]; exact hk) =
      if h1 : k < 2 * htRedN xs then
        htRedM xs - (htRedPad xs)[k]'(by rw [length_htRedPad]; exact h1)
      else if k < 3 * htRedN xs then htRedM xs
      else htRedC2 xs := by
  unfold htRedF2
  have hlenp := length_htRedPad xs
  by_cases h1 : k < 2 * htRedN xs
  · rw [dite_eq_left h1, List.getElem_append_left (by simp only [List.length_map, hlenp]; exact h1),
      List.getElem_map]
  · rw [dite_eq_right h1, List.getElem_append_right (by simp only [List.length_map, hlenp]; omega)]
    by_cases h2 : k < 3 * htRedN xs
    · rw [ite_eq_left h2,
        List.getElem_append_left
          (by simp only [List.length_map, List.length_replicate, hlenp]; omega)]
      simp
    · rw [ite_eq_right h2,
        List.getElem_append_right
          (by simp only [List.length_map, List.length_replicate, hlenp]; omega)]
      have hidx : k - (htRedPad xs).length - htRedN xs = 0 := by omega
      simp [hidx]

/-! ## Tangent-line Kraft inequality and exact cost analysis -/

/-- Elementary tangent-line inequality for Kraft sums: for every `m, d : ℕ`,
`φ(d) := d + 2^(m+3) * (1/2)^d ≥ m + 4`, with equality iff `d ∈ {m + 2, m + 3}`, and
`d - (m + 3) ≤ 2 * (φ(d) - (m + 4))`. -/
private theorem kraft_tangent_ineq (m d : ℕ) :
    let excess : ℝ := (d : ℝ) + (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ d - (m + 4 : ℝ)
    0 ≤ excess ∧
    (excess = 0 ↔ d = m + 2 ∨ d = m + 3) ∧
    (d : ℝ) - (m + 3 : ℝ) ≤ 2 * excess := by
  dsimp only
  have hpow_ge : ∀ t : ℕ, (t + 1 : ℝ) ≤ (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      push_cast; linarith
  by_cases hle : d ≤ m + 2
  · set t := m + 2 - d
    have hd_eq : m + 3 = d + (t + 1) := by omega
    have hterm : (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ d = (2 : ℝ) ^ (t + 1) := by
      rw [hd_eq, pow_add, one_div, inv_pow, mul_assoc, mul_comm ((2 : ℝ) ^ (t + 1)),
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hterm]
    have htm : (d : ℝ) - (m + 4 : ℝ) = -((t : ℝ) + 2) := by
      have : (m + 2 : ℝ) = (d : ℝ) + (t : ℝ) := by exact_mod_cast (show m + 2 = d + t by omega)
      linarith
    have hpow2 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by ring
    have hex_ge : (t : ℝ) ≤ (2 : ℝ) ^ (t + 1) - ((t : ℝ) + 2) := by
      have := hpow_ge t; linarith
    have hex0 : 0 ≤ (d : ℝ) + (2 : ℝ) ^ (t + 1) - (m + 4 : ℝ) := by linarith
    refine ⟨hex0, ?_, by
      have hdm : (d : ℝ) ≤ (m + 3 : ℝ) := by exact_mod_cast (show d ≤ m + 3 by omega)
      linarith⟩
    constructor
    · intro h0
      have ht0 : t = 0 := by
        by_contra htne
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
        linarith
      left; omega
    · rintro (rfl | h)
      · have ht0 : t = 0 := by omega
        rw [ht0]; norm_num; ring
      · omega
  · by_cases h3 : d = m + 3
    · subst h3
      have hterm : (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (m + 3) = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [hterm]
      push_cast
      refine ⟨by linarith, ⟨fun _ => Or.inr rfl, fun _ => by linarith⟩, by linarith⟩
    · set t := d - (m + 3)
      have ht1 : 1 ≤ t := by omega
      have hd_eq : d = (m + 3) + t := by omega
      have hterm : (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ t := by
        rw [hd_eq, pow_add (1 / 2 : ℝ), ← mul_assoc, one_div, inv_pow,
          mul_inv_cancel₀ (by positivity), one_mul]
      rw [hterm]
      have hdm : (d : ℝ) - (m + 4 : ℝ) = (t : ℝ) - 1 := by
        have : (d : ℝ) = (m + 3 : ℝ) + (t : ℝ) := by exact_mod_cast hd_eq
        linarith
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
      have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      refine ⟨by linarith, ⟨fun h0 => by linarith, fun h => by omega⟩, ?_⟩
      have hdm3 : (d : ℝ) - (m + 3 : ℝ) = (t : ℝ) := by linarith
      rw [hdm3]
      by_cases ht1eq : t = 1
      · rw [ht1eq]; norm_num; linarith
      · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
        linarith

/-- Decomposing `htCostNat L (htRedF1 xs)` and `htCostNat L (htRedF2 xs)` into anchor `u'`,
uniform `M`-terms over the `3n` non-anchor keys, and `± a_i` perturbation terms. -/
private theorem htRed_cost_identities (xs : List ℕ) (L : Fin (htRedF1 xs).length → ℕ) :
    let n := htRedN xs
    let S := univ.filter fun k : Fin (htRedF1 xs).length => k.1 < 3 * n
    let u : Fin (htRedF1 xs).length := ⟨3 * n, by rw [length_htRedF1]; omega⟩
    htCostNat L (htListToVec (htRedF1 xs)) =
      L u * htRedC1 xs + (∑ k ∈ S, L k) * htRedM xs +
        ∑ i : Fin (2 * n), L ⟨i.1, by rw [length_htRedF1]; omega⟩ *
          (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) ∧
    htCostNat L (fun k => htListToVec (htRedF2 xs)
        ⟨k.1, by rw [length_htRedF2, ← length_htRedF1]; exact k.2⟩) +
      (∑ i : Fin (2 * n), L ⟨i.1, by rw [length_htRedF1]; omega⟩ *
        (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
      L u * htRedC2 xs + (∑ k ∈ S, L k) * htRedM xs := by
  dsimp only
  have hlen1 := length_htRedF1 xs
  have hlen2 := length_htRedF2 xs
  let S : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 3 * htRedN xs
  let Sv : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 2 * htRedN xs
  let Su : Finset (Fin (htRedF1 xs).length) :=
    univ.filter fun k => 2 * htRedN xs ≤ k.1 ∧ k.1 < 3 * htRedN xs
  let u : Fin (htRedF1 xs).length := ⟨3 * htRedN xs, by rw [hlen1]; omega⟩
  have hS_eq : S = Sv ∪ Su := by
    ext k; simp only [S, Sv, Su, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj_vu : Disjoint Sv Su := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hnotu : u ∉ S := by simp [S, u]
  have huniv : univ = insert u S := by
    ext k; simp only [mem_univ, mem_insert, S, mem_filter, true_and, true_iff]
    by_cases h : k.1 < 3 * htRedN xs
    · exact Or.inr h
    · left; exact Fin.ext (by dsimp [u]; omega)
  have hS_mul : (∑ k ∈ S, L k) * htRedM xs =
      (∑ k ∈ Sv, L k * htRedM xs) + ∑ k ∈ Su, L k * htRedM xs := by
    rw [hS_eq, Finset.sum_union hdisj_vu, add_mul, Finset.sum_mul, Finset.sum_mul]
  constructor
  · conv_lhs =>
      rw [htCostNat_eq_sum, huniv, Finset.sum_insert hnotu, hS_eq, Finset.sum_union hdisj_vu]
    have hu_val : htListToVec (htRedF1 xs) u = htRedC1 xs := by
      simp only [htListToVec, u, htRedF1_getElem xs (3 * htRedN xs) (by omega),
        dite_eq_right (by omega : ¬ 3 * htRedN xs < 2 * htRedN xs),
        ite_eq_right (by omega : ¬ 3 * htRedN xs < 3 * htRedN xs)]
    have hSv_val : ∑ k ∈ Sv, L k * htListToVec (htRedF1 xs) k =
        (∑ k ∈ Sv, L k * htRedM xs) +
          ∑ i : Fin (2 * htRedN xs), L ⟨i.1, by rw [hlen1]; omega⟩ *
            (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) := by
      have hterm : ∀ k ∈ Sv, L k * htListToVec (htRedF1 xs) k =
          L k * htRedM xs +
            (if h : k.1 < 2 * htRedN xs then
              L k * (htRedPad xs)[k.1]'(by rw [length_htRedPad]; exact h) else 0) := by
        intro k hk
        have hlt : k.1 < 2 * htRedN xs := (mem_filter.1 hk).2
        simp only [htListToVec, htRedF1_getElem xs k.1 (by omega), dite_eq_left hlt, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun k hk => by simp [dite_eq_left (mem_filter.1 hk).2])
    have hSu_val : ∑ k ∈ Su, L k * htListToVec (htRedF1 xs) k = ∑ k ∈ Su, L k * htRedM xs := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have ⟨hge, hlt⟩ := (mem_filter.1 hk).2
      simp only [htListToVec, htRedF1_getElem xs k.1 (by omega),
        dite_eq_right (by omega : ¬ k.1 < 2 * htRedN xs), ite_eq_left hlt]
    rw [hu_val, hSv_val, hSu_val]
    change L u * htRedC1 xs + _ = L u * htRedC1 xs + (∑ k ∈ S, L k) * htRedM xs + _
    rw [hS_mul]; omega
  · conv_lhs =>
      lhs
      rw [htCostNat_eq_sum, huniv, Finset.sum_insert hnotu, hS_eq, Finset.sum_union hdisj_vu]
    have hu_val : htListToVec (htRedF2 xs) ⟨u.1, by rw [hlen2, ← hlen1]; exact u.2⟩ =
        htRedC2 xs := by
      simp only [htListToVec, u, htRedF2_getElem xs (3 * htRedN xs) (by omega),
        dite_eq_right (by omega : ¬ 3 * htRedN xs < 2 * htRedN xs),
        ite_eq_right (by omega : ¬ 3 * htRedN xs < 3 * htRedN xs)]
    have hSv_val : (∑ k ∈ Sv, L k * htListToVec (htRedF2 xs)
          ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) +
        (∑ i : Fin (2 * htRedN xs), L ⟨i.1, by rw [hlen1]; omega⟩ *
          (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
        ∑ k ∈ Sv, L k * htRedM xs := by
      have hback : (∑ i : Fin (2 * htRedN xs), L ⟨i.1, by rw [hlen1]; omega⟩ *
          (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
          ∑ k ∈ Sv, L k * (if h : k.1 < 2 * htRedN xs then
            (htRedPad xs)[k.1]'(by rw [length_htRedPad]; exact h) else 0) := by
        symm
        refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun k hk => by simp [dite_eq_left (mem_filter.1 hk).2])
      rw [hback, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k.1 < 2 * htRedN xs := (mem_filter.1 hk).2
      have hleM : (htRedPad xs)[k.1]'(by rw [length_htRedPad]; exact hlt) ≤ htRedM xs := by
        have h1 := htRedPad_getElem_le_sum xs k.1 hlt
        unfold htRedM; omega
      simp only [htListToVec, htRedF2_getElem xs k.1 (by omega), dite_eq_left hlt]
      rw [← mul_add, Nat.sub_add_cancel hleM]
    have hSu_val : ∑ k ∈ Su, L k * htListToVec (htRedF2 xs)
          ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩ = ∑ k ∈ Su, L k * htRedM xs := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have ⟨hge, hlt⟩ := (mem_filter.1 hk).2
      simp only [htListToVec, htRedF2_getElem xs k.1 (by omega),
        dite_eq_right (by omega : ¬ k.1 < 2 * htRedN xs), ite_eq_left hlt]
    rw [hu_val, hSu_val]
    change (L u * htRedC2 xs + _) + _ = L u * htRedC2 xs + (∑ k ∈ S, L k) * htRedM xs
    rw [hS_mul]; omega

/-- Forward construction: given any boolean vector `b : Fin (2n) → Bool` with exactly `n` `false`
entries, placing `u'` at level `1`, `{v_i | b i = false}` at level `m + 2`, and `{v_i | b i = true}
∪ {u_j}` at level `m + 3` yields a valid HT level vector with exact costs in both scenarios. -/
private theorem htRed_of_balanced_bits (xs : List ℕ) {b : Fin (2 * htRedN xs) → Bool}
    (hbal : (∑ i : Fin (2 * htRedN xs), if b i then (0 : ℕ) else 1) = htRedN xs) :
    ∃ L : Fin (htRedF1 xs).length → ℕ, IsValidHTLevelVector L ∧
      htCostNat L (htListToVec (htRedF1 xs)) =
        htRedC1 xs + htRedZ xs * htRedM xs + (htRedExp xs + 2) * xs.sum +
          (∑ i : Fin (2 * htRedN xs),
            if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) ∧
      htCostNat L (fun k => htListToVec (htRedF2 xs)
          ⟨k.1, by rw [length_htRedF2, ← length_htRedF1]; exact k.2⟩) +
        ((htRedExp xs + 2) * xs.sum +
          (∑ i : Fin (2 * htRedN xs),
            if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0)) =
        htRedC2 xs + htRedZ xs * htRedM xs := by
  have hm_eq : htRedN xs = 2 ^ htRedExp xs := htRedN_eq_two_pow xs
  have hlen1 := length_htRedF1 xs
  let n := htRedN xs
  let m := htRedExp xs
  let L : Fin (htRedF1 xs).length → ℕ := fun k =>
    if h1 : k.1 < 2 * n then
      if b ⟨k.1, h1⟩ then m + 3 else m + 2
    else if k.1 < 3 * n then m + 3
    else 1
  have hvalid : IsValidHTLevelVector L := by
    rw [isValidHTLevelVector_iff_kraft_nat (D := m + 3) (fun k => by
      dsimp only [L]; split_ifs <;> omega)]
    let u : Fin (htRedF1 xs).length := ⟨3 * n, by rw [hlen1]; omega⟩
    let S : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 3 * n
    let Sv : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 2 * n
    let Su : Finset (Fin (htRedF1 xs).length) :=
      univ.filter fun k => 2 * n ≤ k.1 ∧ k.1 < 3 * n
    have huniv : univ = insert u S := by
      ext k; simp only [mem_univ, mem_insert, S, mem_filter, true_and, true_iff]
      by_cases h : k.1 < 3 * n
      · exact Or.inr h
      · left; exact Fin.ext (by dsimp [u]; omega)
    have hnotu : u ∉ S := by simp [S, u]
    have hS_eq : S = Sv ∪ Su := by
      ext k; simp only [S, Sv, Su, mem_union, mem_filter, mem_univ, true_and]; omega
    have hdisj_vu : Disjoint Sv Su := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    rw [huniv, Finset.sum_insert hnotu, hS_eq, Finset.sum_union hdisj_vu]
    have hn_pos : 2 ≤ n := le_max_left 2 _
    have hu_t : 2 ^ (m + 3 - L u) = 2 ^ (m + 2) := by
      have hLu : L u = 1 := by
        simp only [L, u, dite_eq_right (by omega : ¬ 3 * n < 2 * n),
          ite_eq_right (by omega : ¬ 3 * n < 3 * n)]
      rw [hLu]; rfl
    have hSu_t : ∑ k ∈ Su, 2 ^ (m + 3 - L k) = n := by
      have hterm : ∀ k ∈ Su, 2 ^ (m + 3 - L k) = 1 := by
        intro k hk
        have ⟨hge, hlt⟩ := (mem_filter.1 hk).2
        simp [L, show ¬ k.1 < 2 * n by omega, hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : Su.card = (range n).card := by
        refine Finset.card_bij (fun k _ => k.1 - 2 * n)
          (fun k hk => by have := (mem_filter.1 hk).2; rw [mem_range]; omega)
          (fun a ha b' hb heq => by
            have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; exact Fin.ext (by omega))
          (fun j hj => by
            rw [mem_range] at hj
            exact ⟨⟨2 * n + j, by rw [hlen1]; omega⟩,
              mem_filter.2 ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      rw [hcard, card_range]
    have hSv_t : ∑ k ∈ Sv, 2 ^ (m + 3 - L k) = 3 * n := by
      have hbij : ∑ k ∈ Sv, 2 ^ (m + 3 - L k) =
          ∑ i : Fin (2 * n), (1 + if b i then (0 : ℕ) else 1) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun k hk => by
            have hlt := (mem_filter.1 hk).2
            simp only [L, dite_eq_left hlt]
            cases b ⟨k.1, hlt⟩ <;> simp)
      rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
        hbal]
      omega
    rw [hu_t, hSv_t, hSu_t]
    have hnm : n = 2 ^ m := hm_eq
    have hpow2 : 2 ^ (m + 2) = 4 * n := by rw [hnm]; ring
    have hpow3 : 2 ^ (m + 3) = 8 * n := by rw [hnm]; ring
    omega
  obtain ⟨hc1, hc2⟩ := htRed_cost_identities xs L
  have hn_pos : 2 ≤ n := le_max_left 2 _
  have hLu : L ⟨3 * n, by rw [hlen1]; omega⟩ = 1 := by
    simp only [L, dite_eq_right (by omega : ¬ 3 * n < 2 * n),
      ite_eq_right (by omega : ¬ 3 * n < 3 * n)]
  have hsumS : ∑ k ∈ univ.filter (fun k : Fin (htRedF1 xs).length => k.1 < 3 * n), L k =
      htRedZ xs := by
    let Sv : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 2 * n
    let Su : Finset (Fin (htRedF1 xs).length) :=
      univ.filter fun k => 2 * n ≤ k.1 ∧ k.1 < 3 * n
    have hS_eq : (univ.filter fun k : Fin (htRedF1 xs).length => k.1 < 3 * n) = Sv ∪ Su := by
      ext k; simp only [Sv, Su, mem_union, mem_filter, mem_univ, true_and]; omega
    have hdisj : Disjoint Sv Su := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    rw [hS_eq, Finset.sum_union hdisj]
    have hSu_s : ∑ k ∈ Su, L k = n * (m + 3) := by
      have hterm : ∀ k ∈ Su, L k = m + 3 := by
        intro k hk; have ⟨hge, hlt⟩ := (mem_filter.1 hk).2
        simp [L, show ¬ k.1 < 2 * n by omega, hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hcard : Su.card = (range n).card := by
        refine Finset.card_bij (fun k _ => k.1 - 2 * n)
          (fun k hk => by have := (mem_filter.1 hk).2; rw [mem_range]; omega)
          (fun a ha b' hb heq => by
            have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; exact Fin.ext (by omega))
          (fun j hj => by
            rw [mem_range] at hj
            exact ⟨⟨2 * n + j, by rw [hlen1]; omega⟩,
              mem_filter.2 ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      rw [hcard, card_range]
    have hSv_s : ∑ k ∈ Sv, L k = n * (2 * m + 5) := by
      have hbij : ∑ k ∈ Sv, L k = ∑ i : Fin (2 * n), ((m + 3) - if b i then 0 else 1) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun k hk => by
            have hlt := (mem_filter.1 hk).2
            simp only [L, dite_eq_left hlt]
            cases b ⟨k.1, hlt⟩ <;> simp)
      rw [hbij]
      have hadd : (∑ i : Fin (2 * n), ((m + 3) - if b i then 0 else 1)) +
          (∑ i : Fin (2 * n), if b i then (0 : ℕ) else 1) =
          ∑ _i : Fin (2 * n), (m + 3) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by cases b i <;> simp
      rw [hbal, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hadd
      have : 2 * n * (m + 3) = n * (2 * m + 5) + n := by ring
      omega
    rw [hSv_s, hSu_s]; unfold htRedZ; ring
  have hsum_a : (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
        (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
      (m + 2) * xs.sum + ∑ i : Fin (2 * n),
        if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0 := by
    rw [← sum_htRedPad_fin xs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLi : L ⟨i.1, by rw [hlen1]; omega⟩ = if b i then m + 3 else m + 2 := by
      simp [L, dite_eq_left i.2]
    rw [hLi]
    cases b i
    · simp
    · simp; ring
  rw [hLu, one_mul, hsumS, hsum_a] at hc1 hc2
  rw [← add_assoc] at hc1
  exact ⟨L, hvalid, hc1, hc2⟩

/-- Core lower-bound dichotomy on any valid Huffman level vector `L` for `(htRedF1 xs, htRedF2 xs)`:
both scenario costs are at least `htRedOpt xs`, and if `L` achieves cost at most
`htRedOpt xs + xs.sum / 2` in scenario 1 (when `xs.sum` is even), then `L(u') = 1`, `∑_{S} L = z`,
and every `k ∈ S` has `L k ∈ {m + 2, m + 3}`. -/
private theorem htRed_lower_bounds (xs : List ℕ) (heven : xs.sum % 2 = 0)
    {L : Fin (htRedF1 xs).length → ℕ} (hL : IsValidHTLevelVector L) :
    htRedOpt xs ≤ htCostNat L (htListToVec (htRedF1 xs)) ∧
    htRedOpt xs ≤ htCostNat L (fun k => htListToVec (htRedF2 xs)
      ⟨k.1, by rw [length_htRedF2, ← length_htRedF1]; exact k.2⟩) ∧
    (htCostNat L (htListToVec (htRedF1 xs)) ≤ htRedOpt xs + xs.sum / 2 →
      L ⟨3 * htRedN xs, by rw [length_htRedF1]; omega⟩ = 1 ∧
      (∑ k ∈ univ.filter (fun k : Fin (htRedF1 xs).length => k.1 < 3 * htRedN xs), L k) =
        htRedZ xs ∧
      ∀ k : Fin (htRedF1 xs).length, k.1 < 3 * htRedN xs →
        L k = htRedExp xs + 2 ∨ L k = htRedExp xs + 3) := by
  have hm_eq : htRedN xs = 2 ^ htRedExp xs := htRedN_eq_two_pow xs
  have hlen1 := length_htRedF1 xs
  have hlen2 := length_htRedF2 xs
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  have hD : 2 * (xs.sum / 2) = xs.sum := by omega
  set n := htRedN xs
  set m := htRedExp xs
  let S : Finset (Fin (htRedF1 xs).length) := univ.filter fun k => k.1 < 3 * n
  let u : Fin (htRedF1 xs).length := ⟨3 * n, by rw [hlen1]; omega⟩
  have hn_pos : 2 ≤ n := le_max_left 2 _
  have hLu_pos : 1 ≤ L u := one_le_of_isValidHTLevelVector (by omega) hL u
  obtain ⟨hc1, hc2⟩ := htRed_cost_identities xs L
  change htCostNat L (htListToVec (htRedF1 xs)) =
    L u * htRedC1 xs + (∑ k ∈ S, L k) * htRedM xs +
      ∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
        (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) at hc1
  change htCostNat L (fun k => htListToVec (htRedF2 xs)
      ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) +
    (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
      (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
    L u * htRedC2 xs + (∑ k ∈ S, L k) * htRedM xs at hc2
  have hC1_def : htRedC1 xs = htRedZ xs * htRedM xs + (2 * m + 5) * (xs.sum / 2) + 1 := by
    unfold htRedC1; rw [hshr]
  have hC2_def : htRedC2 xs = htRedC1 xs + (2 * m + 5) * xs.sum := rfl
  have hOpt_def : htRedOpt xs = htRedC1 xs + htRedZ xs * htRedM xs + (m + 2) * xs.sum := rfl
  have hM_def : htRedM xs = (2 * m + 5) * (xs.sum / 2) + 2 * xs.sum + 1 := by
    unfold htRedM; rw [hshr]
  have h2m5_half : (2 * m + 5) * (xs.sum / 2) = (m + 2) * xs.sum + xs.sum / 2 := by
    calc (2 * m + 5) * (xs.sum / 2)
        = (m + 2) * (2 * (xs.sum / 2)) + xs.sum / 2 := by ring
      _ = (m + 2) * xs.sum + xs.sum / 2 := by rw [hD]
  by_cases hLu1 : L u = 1
  · -- Anchor `u'` sits at level 1, so `∑_{k ∈ S} (1/2)^(L k) ≤ 1/2`.
    have hkr := isValidHTLevelVector_iff_kraft.mp hL
    have huniv : univ = insert u S := by
      ext k; simp only [mem_univ, mem_insert, S, mem_filter, true_and, true_iff]
      by_cases h : k.1 < 3 * n
      · exact Or.inr h
      · left; exact Fin.ext (by dsimp [u]; omega)
    have hnotu : u ∉ S := by simp [S, u]
    rw [huniv, Finset.sum_insert hnotu, hLu1, pow_one] at hkr
    have hkrS : (∑ k ∈ S, (1 / 2 : ℝ) ^ L k) ≤ 1 / 2 := by linarith
    have hScard : S.card = 3 * n := by
      have hbij : S.card = (range (3 * n)).card := by
        refine Finset.card_bij (fun k _ => k.1)
          (fun k hk => mem_range.2 (mem_filter.1 hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, by rw [mem_range] at hj; omega⟩,
            mem_filter.2 ⟨mem_univ _, mem_range.1 hj⟩, rfl⟩)
      rw [hbij, card_range]
    let ex : Fin (htRedF1 xs).length → ℝ := fun k =>
      (L k : ℝ) + (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ L k - (m + 4 : ℝ)
    have hex_nonneg : ∀ k, 0 ≤ ex k := fun k => (kraft_tangent_ineq m (L k)).1
    have hsum_ex_le : (∑ k ∈ S, ex k) ≤ ((∑ k ∈ S, L k : ℕ) : ℝ) - (htRedZ xs : ℝ) := by
      have hpow2 : (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) = 4 * (n : ℝ) := by
        have hnR : (n : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hm_eq
        rw [hnR]; ring
      have hzR : (htRedZ xs : ℝ) = 3 * (n : ℝ) * (m + 4 : ℝ) - 4 * (n : ℝ) := by
        unfold htRedZ; push_cast; ring
      calc (∑ k ∈ S, ex k)
          = (∑ k ∈ S, (L k : ℝ)) + (2 : ℝ) ^ (m + 3) * (∑ k ∈ S, (1 / 2 : ℝ) ^ L k) -
              (S.card : ℝ) * (m + 4 : ℝ) := by
            simp only [ex, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (∑ k ∈ S, (L k : ℝ)) + (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) -
              (3 * (n : ℝ)) * (m + 4 : ℝ) := by
            rw [hScard, Nat.cast_mul, Nat.cast_ofNat]
            have := mul_le_mul_of_nonneg_left hkrS (show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 3) by positivity)
            linarith
        _ = ((∑ k ∈ S, L k : ℕ) : ℝ) - (htRedZ xs : ℝ) := by
            rw [Nat.cast_sum, hpow2, hzR]; ring
    have hsum_ex_nonneg : 0 ≤ ∑ k ∈ S, ex k := Finset.sum_nonneg fun k _ => hex_nonneg k
    have hS_ge_z : htRedZ xs ≤ ∑ k ∈ S, L k := by
      have : (htRedZ xs : ℝ) ≤ ((∑ k ∈ S, L k : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    -- Scenario 2 lower bound via `L(v_i) - (m + 3) ≤ 2 * ex(v_i)`.
    have hpert_ub : ((∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
          (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℕ) : ℝ) ≤
        ((m : ℝ) + 3) * (xs.sum : ℝ) +
          2 * (xs.sum : ℝ) * (((∑ k ∈ S, L k : ℕ) : ℝ) - (htRedZ xs : ℝ)) := by
      have hSv_sub : (univ.filter fun k : Fin (htRedF1 xs).length => k.1 < 2 * n) ⊆ S :=
        fun k hk => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hk).2; omega⟩
      have h1 : ((∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
            (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℕ) : ℝ) -
          ((m : ℝ) + 3) * (xs.sum : ℝ) =
          ∑ i : Fin (2 * n), (((L ⟨i.1, by rw [hlen1]; omega⟩ : ℝ) - ((m : ℝ) + 3)) *
            ((htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℝ)) := by
        rw [← sum_htRedPad_fin xs, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      have h2 : ∑ i : Fin (2 * n), (((L ⟨i.1, by rw [hlen1]; omega⟩ : ℝ) - ((m : ℝ) + 3)) *
            ((htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℝ)) ≤
          2 * (xs.sum : ℝ) * ∑ i : Fin (2 * n), ex ⟨i.1, by rw [hlen1]; omega⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have htan := (kraft_tangent_ineq m (L ⟨i.1, by rw [hlen1]; omega⟩)).2.2
        have hnon : 0 ≤ ex ⟨i.1, by rw [hlen1]; omega⟩ := hex_nonneg _
        have ha_le : ((htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℝ) ≤
            (xs.sum : ℝ) := by exact_mod_cast htRedPad_getElem_le_sum xs i.1 i.2
        have ha_nonneg : (0 : ℝ) ≤ ((htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℝ) :=
          Nat.cast_nonneg _
        nlinarith
      have h3 : ∑ i : Fin (2 * n), ex ⟨i.1, by rw [hlen1]; omega⟩ ≤ ∑ k ∈ S, ex k := by
        have hbij : ∑ i : Fin (2 * n), ex ⟨i.1, by rw [hlen1]; omega⟩ =
            ∑ k ∈ univ.filter (fun k : Fin (htRedF1 xs).length => k.1 < 2 * n), ex k := by
          symm
          refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg hSv_sub fun k _ _ => hex_nonneg k
      have hxs_nonneg : (0 : ℝ) ≤ (xs.sum : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlb2 : htRedOpt xs ≤ htCostNat L (fun k => htListToVec (htRedF2 xs)
        ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) := by
      have hc2R : (htCostNat L (fun k => htListToVec (htRedF2 xs)
            ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) : ℝ) +
          ((∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
            (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) : ℕ) : ℝ) =
          (htRedC2 xs : ℝ) + ((∑ k ∈ S, L k : ℕ) : ℝ) * (htRedM xs : ℝ) := by
        rw [hLu1, one_mul] at hc2
        exact_mod_cast hc2
      have hC2R : (htRedC2 xs : ℝ) = (htRedC1 xs : ℝ) + (2 * (m : ℝ) + 5) * (xs.sum : ℝ) := by
        rw [hC2_def]; push_cast; ring
      have hOptR : (htRedOpt xs : ℝ) =
          (htRedC1 xs : ℝ) + (htRedZ xs : ℝ) * (htRedM xs : ℝ) + ((m : ℝ) + 2) * (xs.sum : ℝ) := by
        rw [hOpt_def]; push_cast; ring
      have hMR : 2 * (xs.sum : ℝ) ≤ (htRedM xs : ℝ) := by
        have : 2 * xs.sum ≤ htRedM xs := by omega
        exact_mod_cast this
      have hΔ : (0 : ℝ) ≤ ((∑ k ∈ S, L k : ℕ) : ℝ) - (htRedZ xs : ℝ) := by linarith
      have hr : (htRedOpt xs : ℝ) ≤
          (htCostNat L (fun k => htListToVec (htRedF2 xs)
            ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) : ℝ) := by
        nlinarith
      exact_mod_cast hr
    -- Now split on `∑_{k ∈ S} L k = z` vs `≥ z + 1` for scenario 1 and the characterization.
    by_cases hSeq : ∑ k ∈ S, L k = htRedZ xs
    · have hsum_ex0 : ∑ k ∈ S, ex k = 0 := by
        rw [hSeq, sub_self] at hsum_ex_le; linarith
      have hall_23 : ∀ k ∈ S, L k = m + 2 ∨ L k = m + 3 := by
        intro k hk
        have hex0 : ex k = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hex_nonneg j)).mp hsum_ex0 k hk
        exact (kraft_tangent_ineq m (L k)).2.1.mp hex0
      have hlb1 : htRedOpt xs ≤ htCostNat L (htListToVec (htRedF1 xs)) := by
        have hsum_a_ge : (m + 2) * xs.sum ≤
            ∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
              (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) := by
          rw [← sum_htRedPad_fin xs, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
          have hmem : (⟨i.1, by rw [hlen1]; omega⟩ : Fin (htRedF1 xs).length) ∈ S :=
            mem_filter.2 ⟨mem_univ _, by dsimp; omega⟩
          rcases hall_23 _ hmem with h | h <;> omega
        rw [hLu1, one_mul, hSeq] at hc1
        omega
      exact ⟨hlb1, hlb2, fun _ =>
        ⟨hLu1, hSeq, fun k hk => hall_23 k (mem_filter.2 ⟨mem_univ _, hk⟩)⟩⟩
    · have hS_gt : htRedZ xs + 1 ≤ ∑ k ∈ S, L k := by omega
      have hbig1 : htRedOpt xs + xs.sum / 2 < htCostNat L (htListToVec (htRedF1 xs)) := by
        rw [hLu1, one_mul] at hc1
        have hmul : htRedZ xs * htRedM xs + htRedM xs ≤ (∑ k ∈ S, L k) * htRedM xs := by
          have := Nat.mul_le_mul_right (htRedM xs) hS_gt
          rw [add_mul, one_mul] at this; exact this
        have hM_gt : (m + 2) * xs.sum + xs.sum / 2 < htRedM xs := by omega
        omega
      exact ⟨by omega, hlb2, fun h => absurd h (by omega)⟩
  · -- Anchor `u'` has `L u ≥ 2`, so both costs strictly exceed `htRedOpt + xs.sum / 2`.
    have hLu2 : 2 ≤ L u := by omega
    have hbig1 : htRedOpt xs + xs.sum / 2 < htCostNat L (htListToVec (htRedF1 xs)) := by
      have hmul : 2 * htRedC1 xs ≤ L u * htRedC1 xs := Nat.mul_le_mul_right (htRedC1 xs) hLu2
      have hbound : htRedOpt xs + xs.sum / 2 < 2 * htRedC1 xs := by omega
      omega
    have hbig2 : htRedOpt xs < htCostNat L (fun k => htListToVec (htRedF2 xs)
        ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) := by
      have hpert_le : (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
            (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) ≤
          (∑ k ∈ S, L k) * htRedM xs := by
        have hSv_sub : (univ.filter fun k : Fin (htRedF1 xs).length => k.1 < 2 * n) ⊆ S :=
          fun k hk => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hk).2; omega⟩
        have h1 : (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
              (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) ≤
            ∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ * htRedM xs := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
          have := htRedPad_getElem_le_sum xs i.1 i.2
          omega
        have h2 : (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ * htRedM xs) =
            (∑ k ∈ univ.filter (fun k : Fin (htRedF1 xs).length => k.1 < 2 * n), L k) *
              htRedM xs := by
          rw [Finset.sum_mul]
          symm
          refine Finset.sum_bij (fun k hk => ⟨k.1, (mem_filter.1 hk).2⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, by rw [hlen1]; omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        have h3 := Nat.mul_le_mul_right (htRedM xs)
          (Finset.sum_le_sum_of_subset (f := L) hSv_sub)
        omega
      have hmul : 2 * htRedC2 xs ≤ L u * htRedC2 xs := Nat.mul_le_mul_right (htRedC2 xs) hLu2
      have hbound : htRedOpt xs < 2 * htRedC2 xs := by omega
      omega
    exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩

/-- Single-scenario optimality: `OPT(F¹) = OPT(F²) = htRedOpt xs > 0` when `xs.sum` is even. -/
private theorem optHTCostNat_htRed (xs : List ℕ) (heven : xs.sum % 2 = 0) :
    optHTCostNat (htListToVec (htRedF1 xs)) = htRedOpt xs ∧
    optHTCostNat (fun k => htListToVec (htRedF2 xs)
      ⟨k.1, by rw [length_htRedF2, ← length_htRedF1]; exact k.2⟩) = htRedOpt xs ∧
    0 < htRedOpt xs := by
  have hOpt_pos : 0 < htRedOpt xs := by unfold htRedOpt htRedC1; omega
  have hlen1 := length_htRedF1 xs
  have hlen2 := length_htRedF2 xs
  let n := htRedN xs
  -- Scenario 1 optimum: `v_0..v_{n-1}` at level `m+2` (`b = false`), `v_n..v_{2n-1}` at `m+3`.
  have hopt1 : optHTCostNat (htListToVec (htRedF1 xs)) = htRedOpt xs := by
    apply le_antisymm
    · let b1 : Fin (2 * n) → Bool := fun i => decide (n ≤ i.1)
      have hbal1 : (∑ i : Fin (2 * n), if b1 i then (0 : ℕ) else 1) = n := by
        have h1 : ∀ i : Fin (2 * n), (if b1 i then (0 : ℕ) else 1) =
            if i.1 < n then 1 else 0 := by
          intro i; dsimp only [b1]
          by_cases h : n ≤ i.1 <;> simp [h, show ¬ i.1 < n ↔ n ≤ i.1 by omega]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole, Nat.cast_id]
        have hb : (univ.filter fun i : Fin (2 * n) => i.1 < n).card = (range n).card := by
          refine Finset.card_bij (fun i _ => i.1)
            (fun i hi => mem_range.2 (mem_filter.1 hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun j hj => ⟨⟨j, by rw [mem_range] at hj; omega⟩,
              mem_filter.2 ⟨mem_univ _, mem_range.1 hj⟩, rfl⟩)
        rw [hb, card_range]
      obtain ⟨L, hL, hc1, _⟩ := htRed_of_balanced_bits xs hbal1
      have hzero : (∑ i : Fin (2 * n),
          if b1 i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; dsimp only [b1]
        by_cases h : n ≤ i.1
        · simp [h, htRedPad_getElem_ge_n xs i.1 h i.2]
        · simp [h]
      rw [hzero, add_zero] at hc1
      exact (optHTCostNat_le_of_isValidHTLevelVector _ hL).trans_eq hc1
    · obtain ⟨T, _, hperm, hcost⟩ := optHTTreeNat_spec (by omega : 0 < (htRedF1 xs).length)
        (htListToVec (htRedF1 xs))
      rw [← hcost]
      exact (htRed_lower_bounds xs heven (htLevelVec_isValid hperm)).1
  -- Scenario 2 optimum: `v_0..v_{n-1}` at level `m+3` (`b = true`), `v_n..v_{2n-1}` at `m+2`.
  have hopt2 : optHTCostNat (fun k => htListToVec (htRedF2 xs)
      ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) = htRedOpt xs := by
    apply le_antisymm
    · let b2 : Fin (2 * n) → Bool := fun i => decide (i.1 < n)
      have hbal2 : (∑ i : Fin (2 * n), if b2 i then (0 : ℕ) else 1) = n := by
        have h1 : ∀ i : Fin (2 * n), (if b2 i then (0 : ℕ) else 1) =
            if n ≤ i.1 then 1 else 0 := by
          intro i; dsimp only [b2]
          by_cases h : i.1 < n <;> simp [h, show ¬ n ≤ i.1 ↔ i.1 < n by omega]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole, Nat.cast_id]
        have hb : (univ.filter fun i : Fin (2 * n) => n ≤ i.1).card = (range n).card := by
          refine Finset.card_bij (fun i _ => i.1 - n)
            (fun i hi => by have := (mem_filter.1 hi).2; rw [mem_range]; omega)
            (fun a ha b' hb heq => by
              have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; exact Fin.ext (by omega))
            (fun j hj => by
              rw [mem_range] at hj
              exact ⟨⟨n + j, by omega⟩,
                mem_filter.2 ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
        rw [hb, card_range]
      obtain ⟨L, hL, _, hc2⟩ := htRed_of_balanced_bits xs hbal2
      have hall_sum : (∑ i : Fin (2 * n),
          if b2 i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) =
          xs.sum := by
        rw [← sum_htRedPad_fin xs]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b2]
        by_cases h : i.1 < n
        · simp [h]
        · simp [h, htRedPad_getElem_ge_n xs i.1 (by omega) i.2]
      rw [hall_sum] at hc2
      have hc2_eq : htCostNat L (fun k => htListToVec (htRedF2 xs)
          ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩) = htRedOpt xs := by
        have hC2 : htRedC2 xs = htRedC1 xs + (2 * htRedExp xs + 5) * xs.sum := rfl
        have hOpt : htRedOpt xs =
            htRedC1 xs + htRedZ xs * htRedM xs + (htRedExp xs + 2) * xs.sum := rfl
        have hmul : (htRedExp xs + 2) * xs.sum + xs.sum + (htRedExp xs + 2) * xs.sum =
            (2 * htRedExp xs + 5) * xs.sum := by ring
        omega
      exact (optHTCostNat_le_of_isValidHTLevelVector _ hL).trans_eq hc2_eq
    · obtain ⟨T, _, hperm, hcost⟩ := optHTTreeNat_spec (by omega : 0 < (htRedF1 xs).length)
        (fun k => htListToVec (htRedF2 xs) ⟨k.1, by rw [hlen2, ← hlen1]; exact k.2⟩)
      rw [← hcost]
      exact (htRed_lower_bounds xs heven (htLevelVec_isValid hperm)).2.1
  exact ⟨hopt1, hopt2, hOpt_pos⟩

/-- Core equivalence of the reduction (`main.tex:373-460`): when `xs.sum` is even, `xs ∈ Partition`
iff there exists a valid HT level vector achieving cost at most `htRedOpt xs + xs.sum / 2` in both
`htRedF1 xs` and `htRedF2 xs`. -/
private theorem htReduction_even_iff {xs : List ℕ} (heven : xs.sum % 2 = 0) :
    xs ∈ Partition ↔
      ∃ L : Fin (htRedF1 xs).length → ℕ, IsValidHTLevelVector L ∧
        htCostNat L (htListToVec (htRedF1 xs)) ≤ htRedOpt xs + xs.sum / 2 ∧
        htCostNat L (fun k => htListToVec (htRedF2 xs)
          ⟨k.1, by rw [length_htRedF2, ← length_htRedF1]; exact k.2⟩) ≤
          htRedOpt xs + xs.sum / 2 := by
  have hlen1 := length_htRedF1 xs
  have hlen2 := length_htRedF2 xs
  have hlen_le := length_le_htRedN xs
  let n := htRedN xs
  let m := htRedExp xs
  have hD : 2 * (xs.sum / 2) = xs.sum := by omega
  constructor
  · intro hp
    rw [mem_Partition_iff_sublist] at hp
    obtain ⟨sub, hsub, hsum⟩ := hp
    obtain ⟨mask, hmask⟩ := exists_mask_of_sublist hsub
    let c := ∑ i : Fin xs.length, if mask i then (0 : ℕ) else 1
    have hc_le : c ≤ xs.length := by
      calc c ≤ ∑ _i : Fin xs.length, (1 : ℕ) :=
            Finset.sum_le_sum fun i _ => by cases mask i <;> simp
        _ = xs.length := by simp
    -- Extend `mask` to `b : Fin (2n) → Bool` with exactly `n` `false` entries by putting `n - c`
    -- `false` entries in the trailing zero region `[xs.length, xs.length + (n - c))`.
    let b : Fin (2 * n) → Bool := fun i =>
      if h : i.1 < xs.length then mask ⟨i.1, h⟩ else decide (xs.length + (n - c) ≤ i.1)
    have hbal : (∑ i : Fin (2 * n), if b i then (0 : ℕ) else 1) = n := by
      have hsplit : (∑ i : Fin (2 * n), if b i then (0 : ℕ) else 1) =
          (∑ i ∈ univ.filter (fun i : Fin (2 * n) => i.1 < xs.length),
            if b i then (0 : ℕ) else 1) +
          (∑ i ∈ univ.filter (fun i : Fin (2 * n) => ¬ i.1 < xs.length),
            if b i then (0 : ℕ) else 1) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have h1 : (∑ i ∈ univ.filter (fun i : Fin (2 * n) => i.1 < xs.length),
          if b i then (0 : ℕ) else 1) = c := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun i hi => by simp [b, dite_eq_left (mem_filter.1 hi).2])
      have h2 : (∑ i ∈ univ.filter (fun i : Fin (2 * n) => ¬ i.1 < xs.length),
          if b i then (0 : ℕ) else 1) = n - c := by
        have hterm : ∀ i ∈ univ.filter (fun i : Fin (2 * n) => ¬ i.1 < xs.length),
            (if b i then (0 : ℕ) else 1) =
            if i.1 < xs.length + (n - c) then 1 else 0 := by
          intro i hi
          have hge := (mem_filter.1 hi).2
          simp only [b, dite_eq_right hge]
          by_cases hlt : i.1 < xs.length + (n - c)
          · simp [hlt, show ¬ xs.length + (n - c) ≤ i.1 by omega]
          · simp [hlt, show xs.length + (n - c) ≤ i.1 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
        have hbij : ((univ.filter fun i : Fin (2 * n) => ¬ i.1 < xs.length).filter
            fun i => i.1 < xs.length + (n - c)).card = (range (n - c)).card := by
          refine Finset.card_bij (fun i _ => i.1 - xs.length)
            (fun i hi => by
              simp only [mem_filter, mem_univ, true_and] at hi; rw [mem_range]; omega)
            (fun a ha b' hb heq => by
              simp only [mem_filter, mem_univ, true_and] at ha hb; exact Fin.ext (by omega))
            (fun j hj => by
              rw [mem_range] at hj
              exact ⟨⟨xs.length + j, by omega⟩,
                by simp only [mem_filter, mem_univ, true_and]; omega, by dsimp; omega⟩)
        rw [hbij, card_range]
      rw [h1, h2]; omega
    obtain ⟨L, hL, hc1, hc2⟩ := htRed_of_balanced_bits xs hbal
    have hsum_b : (∑ i : Fin (2 * n),
        if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) =
        xs.sum / 2 := by
      have hsplit : (∑ i : Fin (2 * n),
          if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) =
          ∑ i : Fin xs.length, if mask i then xs[i.1]'i.2 else 0 := by
        rw [← Finset.sum_subset (subset_univ (univ.filter fun i : Fin (2 * n) => i.1 < xs.length))
          (fun i _ hi => by
            simp only [mem_filter, mem_univ, true_and, not_lt] at hi
            split_ifs
            · simp [htRedPad, List.getElem_append_right hi]
            · rfl)]
        refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt := (mem_filter.1 hi).2
            simp only [b, dite_eq_left hlt]
            split_ifs
            · simp [htRedPad, List.getElem_append_left hlt]
            · rfl)
      rw [hsplit, hmask]; omega
    rw [hsum_b] at hc1 hc2
    have hOpt : htRedOpt xs = htRedC1 xs + htRedZ xs * htRedM xs + (htRedExp xs + 2) * xs.sum := rfl
    have hC2 : htRedC2 xs = htRedC1 xs + (2 * htRedExp xs + 5) * xs.sum := rfl
    have hmul : (htRedExp xs + 2) * xs.sum + xs.sum / 2 +
        ((htRedExp xs + 2) * xs.sum + xs.sum / 2) = (2 * htRedExp xs + 5) * xs.sum := by
      have : (2 * htRedExp xs + 5) * xs.sum =
          (htRedExp xs + 2) * xs.sum + (htRedExp xs + 2) * xs.sum + xs.sum := by ring
      omega
    exact ⟨L, hL, by omega, by omega⟩
  · rintro ⟨L, hL, hc1, hc2⟩
    obtain ⟨hLu1, hS_eq, hall_23⟩ := (htRed_lower_bounds xs heven hL).2.2 hc1
    obtain ⟨hid1, hid2⟩ := htRed_cost_identities xs L
    rw [hLu1, one_mul, hS_eq] at hid1 hid2
    let b : Fin (2 * n) → Bool := fun i => decide (L ⟨i.1, by rw [hlen1]; omega⟩ = m + 3)
    have hsum_a : (∑ i : Fin (2 * n), L ⟨i.1, by rw [hlen1]; omega⟩ *
          (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2)) =
        (m + 2) * xs.sum + ∑ i : Fin (2 * n),
          if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0 := by
      rw [← sum_htRedPad_fin xs, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h23 := hall_23 ⟨i.1, by rw [hlen1]; omega⟩ (by dsimp; omega)
      dsimp only [b]
      rcases h23 with h2 | h3
      · simp only [h2, show htRedExp xs + 2 ≠ m + 3 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero]
        rfl
      · simp only [h3, show htRedExp xs + 3 = m + 3 from rfl, decide_true, ↓reduceIte]; ring
    rw [hsum_a] at hid1 hid2
    have hOpt : htRedOpt xs = htRedC1 xs + htRedZ xs * htRedM xs + (m + 2) * xs.sum := rfl
    have hC2 : htRedC2 xs = htRedC1 xs + (2 * m + 5) * xs.sum := rfl
    have hmul : (2 * m + 5) * xs.sum = (m + 2) * xs.sum + (m + 2) * xs.sum + xs.sum := by ring
    have hsum_b : (∑ i : Fin (2 * n),
        if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0) =
        xs.sum / 2 := by omega
    rw [mem_Partition_iff_sublist]
    obtain ⟨s, hs, hssum⟩ := exists_sublist_of_mask xs (fun i => b ⟨i.1, by omega⟩)
    refine ⟨s, hs, ?_⟩
    have heq_sub : (∑ i : Fin xs.length, if b ⟨i.1, by omega⟩ then xs[i.1]'i.2 else 0) =
        ∑ i : Fin (2 * n),
          if b i then (htRedPad xs)[i.1]'(by rw [length_htRedPad]; exact i.2) else 0 := by
      symm
      rw [← Finset.sum_subset (subset_univ (univ.filter fun i : Fin (2 * n) => i.1 < xs.length))
        (fun i _ hi => by
          simp only [mem_filter, mem_univ, true_and, not_lt] at hi
          split_ifs
          · simp [htRedPad, List.getElem_append_right hi]
          · rfl)]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by omega⟩, mem_filter.2 ⟨mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt := (mem_filter.1 hi).2
          split_ifs
          · simp [htRedPad, List.getElem_append_left hlt]
          · rfl)
    omega

/-- The fallback 3-key instance `([1, 0, 0], [0, 1, 0])` has `OPT₁ = OPT₂ = 1` and admits no valid
Huffman level vector achieving cost `≤ 1` in both scenarios (by Kraft's inequality, two keys at
level `1` leave zero Kraft budget for the third key). -/
private theorem htFallback_not_mem :
    (⟨[1, 0, 0], [0, 1, 0], 1⟩ : RobustHTCostInstance) ∉ RobustHTCost ∧
    (⟨[1, 0, 0], [0, 1, 0], 1, 1⟩ : RobustHTCompRatioInstance) ∉ RobustHTCompRatio ∧
    (⟨[1, 0, 0], [0, 1, 0], 0⟩ : RobustHTRegretInstance) ∉ RobustHTRegret := by
  have hno : ∀ L : Fin 3 → ℕ, IsValidHTLevelVector L →
      ¬ (htCostNat L (htListToVec [1, 0, 0]) ≤ 1 ∧ htCostNat L (htListToVec [0, 1, 0]) ≤ 1) := by
    rintro L hL ⟨h1, h2⟩
    have hb0 := one_le_of_isValidHTLevelVector (by omega) hL 0
    have hb1 := one_le_of_isValidHTLevelVector (by omega) hL 1
    simp only [htCostNat_eq_sum, Fin.sum_univ_three, htListToVec, Fin.val_zero, Fin.val_one,
      Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2
    have hL0 : L 0 = 1 := by omega
    have hL1 : L 1 = 1 := by omega
    have hkr := isValidHTLevelVector_iff_kraft.mp hL
    rw [Fin.sum_univ_three, hL0, hL1] at hkr
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ L 2 := by positivity
    norm_num at hkr; linarith
  have hopt1 : optHTCostNat (htListToVec [1, 0, 0]) = 1 := by
    apply le_antisymm
    · let L : Fin 3 → ℕ := ![1, 2, 2]
      have hL : IsValidHTLevelVector L := by
        rw [isValidHTLevelVector_iff_kraft_nat (D := 2) (fun i => by fin_cases i <;> decide)]
        decide
      have hc : htCostNat L (htListToVec [1, 0, 0]) = 1 := by decide
      exact hc ▸ optHTCostNat_le_of_isValidHTLevelVector _ hL
    · obtain ⟨T, _, hperm, hcost⟩ := optHTTreeNat_spec (by decide) (htListToVec [1, 0, 0])
      rw [← hcost]
      have hb := one_le_of_isValidHTLevelVector (by decide) (htLevelVec_isValid hperm) 0
      have hge := Finset.single_le_sum
        (f := fun i : Fin ([1, 0, 0] : List ℕ).length => htLevelVec T i * htListToVec [1, 0, 0] i)
        (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin ([1, 0, 0] : List ℕ).length))
      have hv : htListToVec [1, 0, 0] 0 = 1 := rfl
      rw [htCostNat_eq_sum]; rw [hv, mul_one] at hge; omega
  have hopt2 : optHTCostNat (htListToVec [0, 1, 0]) = 1 := by
    apply le_antisymm
    · let L : Fin 3 → ℕ := ![2, 1, 2]
      have hL : IsValidHTLevelVector L := by
        rw [isValidHTLevelVector_iff_kraft_nat (D := 2) (fun i => by fin_cases i <;> decide)]
        decide
      have hc : htCostNat L (htListToVec [0, 1, 0]) = 1 := by decide
      exact hc ▸ optHTCostNat_le_of_isValidHTLevelVector _ hL
    · obtain ⟨T, _, hperm, hcost⟩ := optHTTreeNat_spec (by decide) (htListToVec [0, 1, 0])
      rw [← hcost]
      have hb := one_le_of_isValidHTLevelVector (by decide) (htLevelVec_isValid hperm) 1
      have hge := Finset.single_le_sum
        (f := fun i : Fin ([0, 1, 0] : List ℕ).length => htLevelVec T i * htListToVec [0, 1, 0] i)
        (fun _ _ => Nat.zero_le _) (mem_univ (1 : Fin ([0, 1, 0] : List ℕ).length))
      have hv : htListToVec [0, 1, 0] 1 = 1 := rfl
      rw [htCostNat_eq_sum]; rw [hv, mul_one] at hge; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RobustHTCost, Set.mem_ofPred_eq]
    rintro ⟨_, L, hL, h1, h2⟩; exact hno L hL ⟨h1, h2⟩
  · dsimp only [RobustHTCompRatio, Set.mem_ofPred_eq]
    rintro ⟨_, _, L, hL, h1, h2⟩
    change htCostNat L (htListToVec [0, 1, 0]) * 1 ≤ 1 * optHTCostNat (htListToVec [0, 1, 0]) at h2
    simp only [mul_one, hopt1] at h1
    simp only [mul_one, hopt2] at h2
    exact hno L hL ⟨h1, h2⟩
  · dsimp only [RobustHTRegret, Set.mem_ofPred_eq]
    rintro ⟨_, L, hL, h1, h2⟩
    change htCostNat L (htListToVec [0, 1, 0]) ≤ optHTCostNat (htListToVec [0, 1, 0]) + 0 at h2
    simp only [add_zero, hopt1] at h1
    simp only [add_zero, hopt2] at h2
    exact hno L hL ⟨h1, h2⟩

/-- Correctness of `partitionToRobustHTCost`. -/
theorem partitionToRobustHTCost_mem_iff (xs : List ℕ) :
    partitionToRobustHTCost xs ∈ RobustHTCost ↔ xs ∈ Partition := by
  unfold partitionToRobustHTCost
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h htFallback_not_mem.1, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    rw [htReduction_even_iff heven]
    dsimp only [RobustHTCost, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, L, hL, h1, h2⟩; exact ⟨L, hL, h1, h2⟩
    · rintro ⟨L, hL, h1, h2⟩
      exact ⟨(length_htRedF1 xs).trans (length_htRedF2 xs).symm, L, hL, h1, h2⟩

/-- Correctness of `partitionToRobustHTCompRatio`. -/
theorem partitionToRobustHTCompRatio_mem_iff (xs : List ℕ) :
    partitionToRobustHTCompRatio xs ∈ RobustHTCompRatio ↔ xs ∈ Partition := by
  unfold partitionToRobustHTCompRatio
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h htFallback_not_mem.2.1, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    obtain ⟨hopt1, hopt2, hpos⟩ := optHTCostNat_htRed xs heven
    rw [htReduction_even_iff heven]
    dsimp only [RobustHTCompRatio, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, L, hL, h1, h2⟩
      rw [hopt1] at h1; rw [hopt2] at h2
      exact ⟨L, hL, Nat.le_of_mul_le_mul_right h1 hpos, Nat.le_of_mul_le_mul_right h2 hpos⟩
    · rintro ⟨L, hL, h1, h2⟩
      refine ⟨(length_htRedF1 xs).trans (length_htRedF2 xs).symm, hpos, L, hL, ?_, ?_⟩
      · rw [hopt1]; exact Nat.mul_le_mul_right _ h1
      · rw [hopt2]; exact Nat.mul_le_mul_right _ h2

/-- Correctness of `partitionToRobustHTRegret`. -/
theorem partitionToRobustHTRegret_mem_iff (xs : List ℕ) :
    partitionToRobustHTRegret xs ∈ RobustHTRegret ↔ xs ∈ Partition := by
  unfold partitionToRobustHTRegret
  have hand : (xs.sum &&& 1) = xs.sum % 2 := Nat.and_one_is_mod xs.sum
  have hshr : xs.sum >>> 1 = xs.sum / 2 := Nat.shiftRight_eq_div_pow xs.sum 1
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left (by simp [hand, hodd])]
    refine ⟨fun h => absurd h htFallback_not_mem.2.2, fun hp => ?_⟩
    rw [mem_Partition_iff] at hp; obtain ⟨s, _, hs⟩ := hp; omega
  · rw [ite_eq_right (by simp [hand]; omega), hshr]
    have heven : xs.sum % 2 = 0 := by omega
    obtain ⟨hopt1, hopt2, _⟩ := optHTCostNat_htRed xs heven
    rw [htReduction_even_iff heven]
    dsimp only [RobustHTRegret, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, L, hL, h1, h2⟩
      rw [hopt1] at h1; rw [hopt2] at h2
      exact ⟨L, hL, h1, h2⟩
    · rintro ⟨L, hL, h1, h2⟩
      refine ⟨(length_htRedF1 xs).trans (length_htRedF2 xs).symm, L, hL, ?_, ?_⟩
      · rw [hopt1]; exact h1
      · rw [hopt2]; exact h2

/-! ## Polynomial-time computability of the reductions -/

private theorem polyTime_htRedExp :
    ComputableInPolyTime htRedExp (encList encNat) encUnary := by
  unfold htRedExp
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  exact unary_max.comp ((const 1).prod ((unary_clog_const 2).comp hlen))

private theorem polyTime_htRedN :
    ComputableInPolyTime htRedN (encList encNat) encUnary := by
  unfold htRedN
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  exact unary_max.comp ((const 2).prod (unary_pow_clog_const hlen 2 2))

private theorem polyTime_htRedPad :
    ComputableInPolyTime htRedPad (encList encNat) (encList encNat) := by
  unfold htRedPad
  have hlen : ComputableInPolyTime (List.length (α := ℕ)) (encList encNat) encUnary := by
    fun_prop
  have hdiff : ComputableInPolyTime (fun xs : List ℕ => 2 * htRedN xs - xs.length)
      (encList encNat) encUnary :=
    unary_sub' (unary_mul' (const 2) polyTime_htRedN) hlen
  exact (listAppend encNat).comp (id'.prod (replicate hdiff (const 0)))

private theorem polyTime_htRedZ :
    ComputableInPolyTime htRedZ (encList encNat) encNat := by
  unfold htRedZ
  have hm := unary_to_binary.comp polyTime_htRedExp
  have hn := unary_to_binary.comp polyTime_htRedN
  exact binary_mul.comp (hn.prod (binary_add' (binary_mul.comp ((const 3).prod hm)) (const 8)))

private theorem polyTime_htHalfSum :
    ComputableInPolyTime (fun xs : List ℕ => xs.sum >>> 1) (encList encNat) encNat :=
  binary_shiftRight' binary_sum (const 1)

private theorem polyTime_htRedM :
    ComputableInPolyTime htRedM (encList encNat) encNat := by
  unfold htRedM
  have hm := unary_to_binary.comp polyTime_htRedExp
  have h2m5 := binary_add' (binary_mul.comp ((const 2).prod hm)) (const 5)
  have h1 := binary_mul.comp (h2m5.prod polyTime_htHalfSum)
  have h2 := binary_mul.comp ((const 2).prod binary_sum)
  exact binary_add' (binary_add' h1 h2) (const 1)

private theorem polyTime_htRedC1 :
    ComputableInPolyTime htRedC1 (encList encNat) encNat := by
  unfold htRedC1
  have hm := unary_to_binary.comp polyTime_htRedExp
  have h2m5 := binary_add' (binary_mul.comp ((const 2).prod hm)) (const 5)
  exact binary_add'
    (binary_add' (binary_mul.comp (polyTime_htRedZ.prod polyTime_htRedM))
      (binary_mul.comp (h2m5.prod polyTime_htHalfSum))) (const 1)

private theorem polyTime_htRedC2 :
    ComputableInPolyTime htRedC2 (encList encNat) encNat := by
  unfold htRedC2
  have hm := unary_to_binary.comp polyTime_htRedExp
  have h2m5 := binary_add' (binary_mul.comp ((const 2).prod hm)) (const 5)
  exact binary_add' polyTime_htRedC1 (binary_mul.comp (h2m5.prod binary_sum))

private theorem polyTime_htRedOpt :
    ComputableInPolyTime htRedOpt (encList encNat) encNat := by
  unfold htRedOpt
  have hm := unary_to_binary.comp polyTime_htRedExp
  exact binary_add'
    (binary_add' polyTime_htRedC1 (binary_mul.comp (polyTime_htRedZ.prod polyTime_htRedM)))
    (binary_mul.comp ((binary_add' hm (const 2)).prod binary_sum))

private theorem polyTime_htRedF1 :
    ComputableInPolyTime htRedF1 (encList encNat) (encList encNat) := by
  have hmap := mapWith
    (binary_add' (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat))
    polyTime_htRedM polyTime_htRedPad
  have htail := (listAppend encNat).comp
    ((replicate polyTime_htRedN polyTime_htRedM).prod
      ((ComputableInPolyTime.cons encNat).comp (polyTime_htRedC1.prod (const []))))
  exact ComputableInPolyTime.of_enc_eq ((listAppend encNat).comp (hmap.prod htail)) fun _ => rfl

private theorem polyTime_htRedF2 :
    ComputableInPolyTime htRedF2 (encList encNat) (encList encNat) := by
  have hmap := mapWith
    (binary_sub' (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat))
    polyTime_htRedM polyTime_htRedPad
  have htail := (listAppend encNat).comp
    ((replicate polyTime_htRedN polyTime_htRedM).prod
      ((ComputableInPolyTime.cons encNat).comp (polyTime_htRedC2.prod (const []))))
  exact ComputableInPolyTime.of_enc_eq ((listAppend encNat).comp (hmap.prod htail)) fun _ => rfl

private theorem polyTime_htIsOddSum :
    ComputableInPolyTime (fun xs : List ℕ => xs.sum &&& 1 == 1) (encList encNat) encBool :=
  (binary_and' binary_sum (const 1)).beq (const 1)

/-- `partitionToRobustHTCost` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustHTCost :
    ComputableInPolyTime partitionToRobustHTCost (encList encNat) encRobustHTCost := by
  have hmain : ComputableInPolyTime
      (fun xs => ((htRedF1 xs, htRedF2 xs), htRedOpt xs + (xs.sum >>> 1)))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    (polyTime_htRedF1.prod polyTime_htRedF2).prod
      (binary_add' polyTime_htRedOpt polyTime_htHalfSum)
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0, 0], [0, 1, 0]), 1)
        else ((htRedF1 xs, htRedF2 xs), htRedOpt xs + (xs.sum >>> 1)))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    ComputableInPolyTime.ite polyTime_htIsOddSum (const (([1, 0, 0], [0, 1, 0]), 1)) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustHTCost
  split_ifs <;> rw [encRobustHTCost, Function.Embedding.trans_apply] <;> rfl

/-- `partitionToRobustHTCompRatio` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustHTCompRatio :
    ComputableInPolyTime partitionToRobustHTCompRatio (encList encNat) encRobustHTCompRatio := by
  have hmain : ComputableInPolyTime
      (fun xs => ((htRedF1 xs, htRedF2 xs), (htRedOpt xs + (xs.sum >>> 1), htRedOpt xs)))
      (encList encNat)
      (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) :=
    (polyTime_htRedF1.prod polyTime_htRedF2).prod
      ((binary_add' polyTime_htRedOpt polyTime_htHalfSum).prod polyTime_htRedOpt)
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0, 0], [0, 1, 0]), (1, 1))
        else ((htRedF1 xs, htRedF2 xs), (htRedOpt xs + (xs.sum >>> 1), htRedOpt xs)))
      (encList encNat)
      (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) :=
    ComputableInPolyTime.ite polyTime_htIsOddSum (const (([1, 0, 0], [0, 1, 0]), (1, 1))) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustHTCompRatio
  split_ifs <;> rw [encRobustHTCompRatio, Function.Embedding.trans_apply] <;> rfl

/-- `partitionToRobustHTRegret` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToRobustHTRegret :
    ComputableInPolyTime partitionToRobustHTRegret (encList encNat) encRobustHTRegret := by
  have hmain : ComputableInPolyTime
      (fun xs => ((htRedF1 xs, htRedF2 xs), xs.sum >>> 1))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    (polyTime_htRedF1.prod polyTime_htRedF2).prod polyTime_htHalfSum
  have hite : ComputableInPolyTime
      (fun xs => if xs.sum &&& 1 == 1 then (([1, 0, 0], [0, 1, 0]), 0)
        else ((htRedF1 xs, htRedF2 xs), xs.sum >>> 1))
      (encList encNat) (encPair (encPair (encList encNat) (encList encNat)) encNat) :=
    ComputableInPolyTime.ite polyTime_htIsOddSum (const (([1, 0, 0], [0, 1, 0]), 0)) hmain
  refine ComputableInPolyTime.of_enc_eq hite fun xs => ?_
  unfold partitionToRobustHTRegret
  split_ifs <;> rw [encRobustHTRegret, Function.Embedding.trans_apply] <;> rfl

/-! ## Theorem 6: NP-Hardness Across All Three Metrics -/

/-- **Theorem 6 (worst-case cost)** (`\label{thm:ht.nphard}`, `main.tex:342-460`):
the 2-scenario robust Huffman tree worst-case cost decision problem is `NP`-hard. -/
theorem robustHTCost_npHard : NPHard encRobustHTCost RobustHTCost :=
  Partition_npHard.trans ⟨partitionToRobustHTCost,
    computableInPolyTime_partitionToRobustHTCost,
    fun xs => (partitionToRobustHTCost_mem_iff xs).symm⟩

/-- **Theorem 6 (competitive ratio)** (`\label{thm:ht.nphard}`, `main.tex:342-345,461`):
the 2-scenario robust Huffman tree competitive-ratio decision problem is `NP`-hard. -/
theorem robustHTCompRatio_npHard : NPHard encRobustHTCompRatio RobustHTCompRatio :=
  Partition_npHard.trans ⟨partitionToRobustHTCompRatio,
    computableInPolyTime_partitionToRobustHTCompRatio,
    fun xs => (partitionToRobustHTCompRatio_mem_iff xs).symm⟩

/-- **Theorem 6 (regret)** (`\label{thm:ht.nphard}`, `main.tex:342-345,461`):
the 2-scenario robust Huffman tree regret decision problem is `NP`-hard. -/
theorem robustHTRegret_npHard : NPHard encRobustHTRegret RobustHTRegret :=
  Partition_npHard.trans ⟨partitionToRobustHTRegret,
    computableInPolyTime_partitionToRobustHTRegret,
    fun xs => (partitionToRobustHTRegret_mem_iff xs).symm⟩

/-- Non-vacuity and nontrivial separation witness for Theorem 6: the reduced `[1, 2, 3]`
instance belongs to all three robust HT decision languages, while `[1, 1, 3]` belongs to
none of them. -/
theorem robustHT_hardness_nonvacuous :
    partitionToRobustHTCost [1, 2, 3] ∈ RobustHTCost ∧
    partitionToRobustHTCost [1, 1, 3] ∉ RobustHTCost ∧
    partitionToRobustHTCompRatio [1, 2, 3] ∈ RobustHTCompRatio ∧
    partitionToRobustHTRegret [1, 2, 3] ∈ RobustHTRegret := by
  have hyes : ([1, 2, 3] : List ℕ) ∈ Partition := by
    rw [mem_Partition_iff_sublist]
    exact ⟨[3], by simp, by norm_num⟩
  have hno : ([1, 1, 3] : List ℕ) ∉ Partition := by
    rw [mem_Partition_iff]; rintro ⟨s, _, hs⟩; simp at hs; omega
  exact ⟨(partitionToRobustHTCost_mem_iff _).2 hyes,
    fun h => hno ((partitionToRobustHTCost_mem_iff _).1 h),
    (partitionToRobustHTCompRatio_mem_iff _).2 hyes,
    (partitionToRobustHTRegret_mem_iff _).2 hyes⟩

end Papers.arxiv_2408_11422
