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

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Algorithms.WordRAM.Huffman
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Huffman Trees: Algorithm `R-ht`, Bounds, and MILP (Section 3 & Appendix)

This module formalizes Section 3 (`main.tex:321-535`) and the Huffman-tree MILP formulation
(`main.tex:759-766`) of Angelopoulos, Dürr, Elenter, and Melidi, *"Scenario-Based Robust
Optimization of Tree Structures"* (`arXiv:2408.11422`), building directly on the upstream
Huffman-tree and Kraft-inequality library in `CslibFrontier.Algorithms.Lean.Huffman` and the
`O(n log n)` Word-RAM Huffman implementation in `CslibFrontier.Algorithms.WordRAM.Huffman`.

## Main definitions

* `IsValidHTLevelVector`: validity of a 0-indexed Huffman-tree level vector `L : Fin n → ℕ` via
  existence of an injective prefix-free binary code of lengths `L` (`main.tex:329`).
* `htLevelVec`, `htCost`, `htCostNat`, `optHTTree`, `optHTCost`, `optHTCostNat`: level vector of
  a `Cslib.Algorithms.Lean.Huffman.CodeTree`, weighted search/coding costs, and optimal Huffman
  costs.
* `htWorstCost`, `htRegret`, `htCompetitiveRatio`: scenario-based performance metrics.
* `HT_MILP_Feasible`: integer linear program for robust Huffman trees (`main.tex:759-766`).
* `rhtBestScenario`, `rhtCodebook`, `rhtTree`: Algorithm 3 (`\label{alg:rht}`, `main.tex:467-487`),
  prepending `⌈log₂ k⌉`-bit scenario tags to shortest per-scenario optimal codewords and
  compactifying via `Cslib.Algorithms.Lean.Huffman.treeOfCodebook`.
* `rhtMinLength`: length-vector implementation of Proposition 7 (`\label{prop:ht.implementation}`,
  `main.tex:500-506`).
* `htLowerBoundScenarios`: adversarial `k`-scenario instance on `k + 1` keys (`main.tex:515`).

## Main results

* `isValidHTLevelVector_iff_kraft`, `isValidHTLevelVector_iff_kraft_nat`: exact Kraft-inequality
  characterizations of valid Huffman-tree level vectors.
* `ht_milp_feasible_iff`: exactness of the HT MILP (`main.tex:759-766`).
* `rht_level_le`, `rht_regret_le` (Theorem 7):
  Algorithm `R-ht` achieves regret at most `⌈log₂ k⌉` on probability distributions.
* `rhtMinLength_isValid`, `rht_wordRAM_time` (Proposition 7):
  validity of the length-vector implementation and `O(k n log n)` Word-RAM time bound invoking
  `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram_spec`.
* `ht_regret_lower_bound` (Theorem 8): no robust HT achieves regret smaller
  than `⌊log₂ k⌋` on all `k`-scenario instances.
* `ht_comp_upper_bound`, `ht_comp_lower_bound` (Corollary 9): competitive
  ratio upper bound `⌈log₂ k⌉ + 1` and lower bound `⌊log₂ k⌋ + 1`.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.Algorithms.Lean.Huffman
open Cslib.Algorithms.WordRAM.Huffman
open Cslib.WordRAM

/-! ## Valid Huffman-tree level vectors, Kraft characterization, and optimal cost -/

/-- A level vector `L : Fin n → ℕ` is *valid* for a Huffman tree (`main.tex:329`) if there exists
an injective prefix-free binary code on `Fin n` whose `i`-th codeword has length `L i`. -/
def IsValidHTLevelVector {n : ℕ} (L : Fin n → ℕ) : Prop :=
  ∃ code : Fin n → List Bool,
    Function.Injective code ∧
    InformationTheory.IsPrefixFree (Set.range code) ∧
    ∀ i : Fin n, (code i).length = L i

/-- Kraft's inequality characterization of valid Huffman-tree level vectors:
`IsValidHTLevelVector L ↔ ∑ i, (1/2) ^ (L i) ≤ 1`. -/
theorem isValidHTLevelVector_iff_kraft {n : ℕ} {L : Fin n → ℕ} :
    IsValidHTLevelVector L ↔ (∑ i : Fin n, (1 / 2 : ℝ) ^ L i) ≤ 1 := by
  have h := exists_isPrefixFree_iff_kraft_le_one (univ : Finset (Fin n)) L
  simp only [coe_univ, Set.injOn_univ, Set.image_univ, mem_univ, forall_true_left] at h
  exact h

/-- Scaled integer Kraft characterization: for any upper bound `D ≥ max_i L i`,
`IsValidHTLevelVector L ↔ ∑ i, 2 ^ (D - L i) ≤ 2 ^ D`. -/
theorem isValidHTLevelVector_iff_kraft_nat {n : ℕ} {L : Fin n → ℕ} {D : ℕ}
    (hD : ∀ i : Fin n, L i ≤ D) :
    IsValidHTLevelVector L ↔ (∑ i : Fin n, 2 ^ (D - L i)) ≤ 2 ^ D := by
  rw [isValidHTLevelVector_iff_kraft]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hscale : ((∑ i : Fin n, 2 ^ (D - L i) : ℕ) : ℝ) =
      (2 : ℝ) ^ D * ∑ i : Fin n, (1 / 2 : ℝ) ^ L i := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle := hD i
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_sub₀ (2 : ℝ) (by norm_num) hle]
  constructor
  · intro hle
    have hr : ((∑ i : Fin n, 2 ^ (D - L i) : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by
      rw [hscale, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith
    exact_mod_cast hr
  · intro hle
    have hr : (2 : ℝ) ^ D * ∑ i : Fin n, (1 / 2 : ℝ) ^ L i ≤ (2 : ℝ) ^ D * 1 := by
      rw [← hscale, mul_one]
      exact_mod_cast hle
    exact le_of_mul_le_mul_left hr hpos

/-- Codeword length (level, 0-indexed from the root) of key `i` in a `CodeTree (Fin n)`. -/
@[expose] def htLevelVec {n : ℕ} (T : CodeTree (Fin n)) (i : Fin n) : ℕ :=
  match T.encodeSym i with
  | some c => c.length
  | none => 0

/-- Real-valued expected cost `F · L = ∑ i, L_i * F_i` of a Huffman level vector `L`. -/
@[expose] def htCost {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (L i : ℝ) * F i

/-- Natural-number weighted cost `∑ i, L_i * F_i` of a Huffman level vector `L`. -/
@[expose] def htCostNat {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, L i * F i

/-- Sum representation of natural-number Huffman cost `htCostNat L F`. -/
theorem htCostNat_eq_sum {n : ℕ} (L : Fin n → ℕ) (F : Fin n → ℕ) :
    htCostNat L F = ∑ i : Fin n, L i * F i :=
  rfl

/-- Helper: if `L.map Prod.snd` is duplicate-free, two pairs in `L` with equal second component
must have equal first component. -/
private theorem fst_eq_of_snd_eq_of_nodup_map_snd {α β : Type*} {L : List (α × β)}
    (hnd : (L.map Prod.snd).Nodup) {a₁ a₂ : α} {b : β}
    (h₁ : (a₁, b) ∈ L) (h₂ : (a₂, b) ∈ L) : a₁ = a₂ := by
  induction L with
  | nil => cases h₁
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with hEq | h₂'
    · exact (congrArg Prod.fst hEq).symm
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a₂, b), h₂', rfl⟩)
    · exfalso
      have hb : b = p.2 := congrArg Prod.snd hEq
      exact hnd.1 (hb ▸ List.mem_map.mpr ⟨(a₁, b), h₁', rfl⟩)
    · exact ih hnd.2 h₁' h₂'

/-- Helper: if every pair `p ∈ L` has `p.2 = g p.1`, then `L` is determined by `L.map Prod.fst`. -/
private theorem list_eq_map_fst_pair {α β : Type*} {L : List (α × β)} {g : α → β}
    (hg : ∀ p ∈ L, p.2 = g p.1) :
    L = (L.map Prod.fst).map fun a => (a, g a) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons]
    congr 1
    · exact Prod.ext rfl (hg p List.mem_cons_self)
    · exact ih fun q hq => hg q (List.mem_cons_of_mem p hq)

/-- Every `CodeTree (Fin n)` whose leaves permute `List.finRange n` yields a valid Huffman-tree
level vector. -/
theorem htLevelVec_isValid {n : ℕ} {T : CodeTree (Fin n)}
    (hperm : T.leaves.Perm (List.finRange n)) :
    IsValidHTLevelVector (htLevelVec T) := by
  let code : Fin n → List Bool := fun i => (T.encodeSym i).getD []
  have hmem : ∀ i : Fin n, (i, code i) ∈ T.codewords := by
    intro i
    have hi : i ∈ T.leaves := hperm.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨c, hc⟩ := T.exists_encodeSym_of_mem_leaves hi
    have hci : code i = c := by simp [code, hc]
    rw [hci]
    exact T.mem_codewords_of_encodeSym hc
  refine ⟨code, ?_, ?_, ?_⟩
  · intro i j hij
    exact fst_eq_of_snd_eq_of_nodup_map_snd T.nodup_map_snd_codewords (hmem i) (hij ▸ hmem j)
  · intro c₁ hc₁ c₂ hc₂ hpref
    rcases hc₁ with ⟨i, rfl⟩
    rcases hc₂ with ⟨j, rfl⟩
    by_contra hne
    exact (CodeTree.pairwise_rel_of_ne (fun h => ⟨h.2, h.1⟩) T.pairwise_incomparable_codewords
      (List.mem_map.mpr ⟨_, hmem i, rfl⟩) (List.mem_map.mpr ⟨_, hmem j, rfl⟩) hne).1 hpref
  · intro i
    have hi : i ∈ T.leaves := hperm.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨c, hc⟩ := T.exists_encodeSym_of_mem_leaves hi
    simp [htLevelVec, code, hc]

/-- `CodeTree.weightedPathLength` agrees with `∑ i, htLevelVec T i • w i` on any ordered additive
commutative monoid `β` whenever `T.leaves.Perm (List.finRange n)`. -/
theorem sum_htLevelVec_nsmul_eq_weightedPathLength {n : ℕ} {β : Type*} [AddCommMonoid β]
    {T : CodeTree (Fin n)} (hperm : T.leaves.Perm (List.finRange n)) (w : Fin n → β) :
    (∑ i : Fin n, htLevelVec T i • w i) = T.weightedPathLength w := by
  have hnodup : T.leaves.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let code : Fin n → List Bool := fun i => (T.encodeSym i).getD []
  have hcw_eq : T.codewords = T.leaves.map fun i => (i, code i) := by
    rw [← T.map_fst_codewords]
    refine list_eq_map_fst_pair fun p hp => ?_
    have henc : T.encodeSym p.1 = some p.2 := (T.encodeSym_eq_some_iff_mem_codewords hnodup).2 hp
    simp [code, henc]
  rw [T.weightedPathLength_eq_sum_codewords w, hcw_eq, List.map_map]
  have hperm_map :
      (T.leaves.map ((fun p : Fin n × List Bool => p.2.length • w p.1) ∘
        fun i => (i, code i))).sum =
      ((List.finRange n).map fun i => (code i).length • w i).sum :=
    (hperm.map _).sum_eq
  rw [hperm_map, ← List.sum_ofFn (f := fun i : Fin n => htLevelVec T i • w i)]
  congr 1
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  have hi : i ∈ T.leaves := hperm.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨c, hc⟩ := T.exists_encodeSym_of_mem_leaves hi
  simp [htLevelVec, code, hc]

/-- Real-valued cost of `htLevelVec T` equals `T.weightedPathLength F`. -/
theorem htCost_htLevelVec_eq {n : ℕ} {T : CodeTree (Fin n)}
    (hperm : T.leaves.Perm (List.finRange n)) (F : Fin n → ℝ) :
    htCost (htLevelVec T) F = T.weightedPathLength F := by
  rw [← sum_htLevelVec_nsmul_eq_weightedPathLength hperm F, htCost]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]

/-- Natural-number cost of `htLevelVec T` equals `T.weightedPathLength F`. -/
theorem htCostNat_htLevelVec_eq {n : ℕ} {T : CodeTree (Fin n)}
    (hperm : T.leaves.Perm (List.finRange n)) (F : Fin n → ℕ) :
    htCostNat (htLevelVec T) F = T.weightedPathLength F := by
  rw [← sum_htLevelVec_nsmul_eq_weightedPathLength hperm F, htCostNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]

/-- Optimal Huffman tree for a real-valued frequency vector `F : Fin n → ℝ` via
`Cslib.Algorithms.Lean.Huffman.huffman`. -/
noncomputable def optHTTree {n : ℕ} (F : Fin n → ℝ) : Option (CodeTree (Fin n)) :=
  let _inst := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  huffman F (List.finRange n)

/-- Optimal Huffman cost `OPT(F)` for a real-valued frequency vector `F : Fin n → ℝ`. -/
noncomputable def optHTCost {n : ℕ} (F : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else
  match optHTTree F with
  | some T => T.weightedPathLength F
  | none => 0

/-- Optimal Huffman tree for a natural-number frequency vector `F : Fin n → ℕ`. -/
@[expose] def optHTTreeNat {n : ℕ} (F : Fin n → ℕ) : Option (CodeTree (Fin n)) :=
  huffman F (List.finRange n)

/-- Optimal Huffman cost `OPT(F)` for a natural-number frequency vector `F : Fin n → ℕ`. -/
@[expose] def optHTCostNat {n : ℕ} (F : Fin n → ℕ) : ℕ :=
  if n = 0 then 0 else
  match optHTTreeNat F with
  | some T => T.weightedPathLength F
  | none => 0

/-- Specification of `optHTTree` for nonempty alphabets (`0 < n`) and nonnegative frequencies. -/
theorem optHTTree_spec {n : ℕ} (hn : 0 < n) {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i) :
    ∃ T, optHTTree F = some T ∧
      T.leaves.Perm (List.finRange n) ∧
      htCost (htLevelVec T) F = optHTCost F := by
  classical
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  let _inst : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  obtain ⟨T, hT, _, hperm⟩ := huffman_spec (w := F) hne (fun i _ => hF i)
  refine ⟨T, hT, hperm, ?_⟩
  rw [htCost_htLevelVec_eq hperm F, optHTCost, ite_eq_right (by omega : ¬ n = 0), optHTTree, hT]

/-- `optHTCost F` lower-bounds `htCost L F` for every valid Huffman level vector `L`. -/
theorem optHTCost_le_of_isValidHTLevelVector {n : ℕ} {F : Fin n → ℝ} (hF : ∀ i, 0 ≤ F i)
    {L : Fin n → ℕ} (hL : IsValidHTLevelVector L) :
    optHTCost F ≤ htCost L F := by
  by_cases hn : n = 0
  · subst hn; simp [optHTCost, htCost]
  · classical
    have hne : List.finRange n ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    let _inst : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
    obtain ⟨T, hT, _, _⟩ := huffman_spec (w := F) hne (fun i _ => hF i)
    obtain ⟨code, hinj, hpf, hlen⟩ := hL
    have hopt := huffman_optimal_isPrefixFree hne (List.nodup_finRange n)
      (fun i _ => hF i) hT (code := code) (hinj.injOn)
      (by simpa [Set.image_univ] using hpf)
    rw [optHTCost, ite_eq_right hn, optHTTree, hT]
    refine hopt.trans (le_of_eq ?_)
    rw [htCost, ← List.sum_ofFn (f := fun i : Fin n => (L i : ℝ) * F i), List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [hlen i, nsmul_eq_mul]

/-- Specification of `optHTTreeNat` for nonempty alphabets (`0 < n`). -/
theorem optHTTreeNat_spec {n : ℕ} (hn : 0 < n) (F : Fin n → ℕ) :
    ∃ T, optHTTreeNat F = some T ∧
      T.leaves.Perm (List.finRange n) ∧
      htCostNat (htLevelVec T) F = optHTCostNat F := by
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨T, hT, _, hperm⟩ := huffman_spec (w := F) hne (fun _ _ => Nat.zero_le _)
  refine ⟨T, hT, hperm, ?_⟩
  rw [htCostNat_htLevelVec_eq hperm F, optHTCostNat, ite_eq_right (by omega : ¬ n = 0),
    optHTTreeNat, hT]

/-- `optHTCostNat F` lower-bounds `htCostNat L F` for every valid Huffman level vector `L`. -/
theorem optHTCostNat_le_of_isValidHTLevelVector {n : ℕ} (F : Fin n → ℕ)
    {L : Fin n → ℕ} (hL : IsValidHTLevelVector L) :
    optHTCostNat F ≤ htCostNat L F := by
  by_cases hn : n = 0
  · subst hn; simp [optHTCostNat, htCostNat]
  · have hne : List.finRange n ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨T, hT, _, _⟩ := huffman_spec (w := F) hne (fun _ _ => Nat.zero_le _)
    obtain ⟨code, hinj, hpf, hlen⟩ := hL
    have hopt := huffman_optimal_isPrefixFree hne (List.nodup_finRange n)
      (fun _ _ => Nat.zero_le _) hT (code := code) (hinj.injOn)
      (by simpa [Set.image_univ] using hpf)
    rw [optHTCostNat, ite_eq_right hn, optHTTreeNat, hT]
    refine hopt.trans (le_of_eq ?_)
    rw [htCostNat, ← List.sum_ofFn (f := fun i : Fin n => L i * F i), List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [hlen i, smul_eq_mul]

/-- Every key in a valid Huffman-tree level vector on `n ≥ 2` keys has level at least `1`. -/
theorem one_le_of_isValidHTLevelVector {n : ℕ} (hn : 2 ≤ n) {L : Fin n → ℕ}
    (hL : IsValidHTLevelVector L) (i : Fin n) : 1 ≤ L i := by
  obtain ⟨code, hinj, hpf, hlen⟩ := hL
  by_contra h0
  have hli : (code i).length = L i := hlen i
  have hnil : code i = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hex : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨j, hne⟩ := hex
  have heq : code i = code j := hpf (code i) ⟨i, rfl⟩ (code j) ⟨j, rfl⟩ (hnil ▸ List.nil_prefix)
  exact hne (hinj heq).symm

/-- For `n ≥ 2` and any probability distribution `F`, `optHTCost F ≥ 1` (`main.tex:534`). -/
theorem one_le_optHTCost {n : ℕ} (hn : 2 ≤ n) {F : Fin n → ℝ}
    (hF : ∀ i, 0 ≤ F i) (hsum : ∑ i : Fin n, F i = 1) :
    1 ≤ optHTCost F := by
  obtain ⟨T, _, hperm, hcost⟩ := optHTTree_spec (by omega) hF
  rw [← hcost, htCost, ← hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (1 : ℝ) ≤ (htLevelVec T i : ℝ) := by
    exact_mod_cast one_le_of_isValidHTLevelVector hn (htLevelVec_isValid hperm) i
  nlinarith [hF i]

/-! ## Performance metrics for robust Huffman trees -/

/-- Worst-case cost `max_s (F^s · L)` over `k` scenarios. -/
noncomputable def htWorstCost {k n : ℕ} (L : Fin n → ℕ) (F : Fin k → Fin n → ℝ) : ℝ :=
  ⨆ s : Fin k, htCost L (F s)

/-- Worst-case regret `max_s (F^s · L - OPT(F^s))` over `k` scenarios (`main.tex:331,492`). -/
noncomputable def htRegret {k n : ℕ} (L : Fin n → ℕ) (F : Fin k → Fin n → ℝ) : ℝ :=
  ⨆ s : Fin k, (htCost L (F s) - optHTCost (F s))

/-- Worst-case competitive ratio `max_s (F^s · L / OPT(F^s))` over `k` scenarios
(`main.tex:529`). -/
noncomputable def htCompetitiveRatio {k n : ℕ} (L : Fin n → ℕ) (F : Fin k → Fin n → ℝ) : ℝ :=
  ⨆ s : Fin k, (htCost L (F s) / optHTCost (F s))

/-- Upper-bound characterization of `htRegret` for nonempty scenario sets (`0 < k`). -/
theorem htRegret_le_iff {k n : ℕ} (hk : 0 < k) {L : Fin n → ℕ} {F : Fin k → Fin n → ℝ} {r : ℝ} :
    htRegret L F ≤ r ↔ ∀ s : Fin k, htCost L (F s) - optHTCost (F s) ≤ r := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold htRegret
    exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- Lower bound on `htRegret` from any single scenario `s`. -/
theorem le_htRegret {k n : ℕ} {L : Fin n → ℕ} {F : Fin k → Fin n → ℝ} (s : Fin k) :
    htCost L (F s) - optHTCost (F s) ≤ htRegret L F := by
  unfold htRegret
  exact le_ciSup (f := fun s' : Fin k => htCost L (F s') - optHTCost (F s'))
    (Set.finite_range _).bddAbove s

/-- Upper-bound characterization of `htCompetitiveRatio` for nonempty scenario sets (`0 < k`). -/
theorem htCompetitiveRatio_le_iff {k n : ℕ} (hk : 0 < k) {L : Fin n → ℕ}
    {F : Fin k → Fin n → ℝ} {r : ℝ} :
    htCompetitiveRatio L F ≤ r ↔ ∀ s : Fin k, htCost L (F s) / optHTCost (F s) ≤ r := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold htCompetitiveRatio
    exact ciSup_le_iff (Set.finite_range _).bddAbove

/-- Lower bound on `htCompetitiveRatio` from any single scenario `s`. -/
theorem le_htCompetitiveRatio {k n : ℕ} {L : Fin n → ℕ} {F : Fin k → Fin n → ℝ} (s : Fin k) :
    htCost L (F s) / optHTCost (F s) ≤ htCompetitiveRatio L F := by
  unfold htCompetitiveRatio
  exact le_ciSup (f := fun s' : Fin k => htCost L (F s') / optHTCost (F s'))
    (Set.finite_range _).bddAbove s

/-! ## MILP formulation for robust Huffman trees (`main.tex:759-766`) -/

/-- Feasibility predicate for the robust Huffman-tree MILP (`main.tex:759-766`), with 0-indexed
levels `ℓ ∈ {0, …, n - 1}` and Kraft prefix-freeness constraints
`∑_{b ≤ ℓ} 2^(ℓ - b) ∑_i x_{b,i} ≤ 2^ℓ` (fixing the typo `L_i = ℓ` in `main.tex:761` to
`L_i = b` as in the expanded linear constraint `main.tex:765`). -/
def HT_MILP_Feasible {k n : ℕ} (F : Fin k → Fin n → ℝ) (C : ℝ)
    (x : Fin n → Fin n → ℕ) : Prop :=
  (∀ i ℓ : Fin n, x ℓ i = 0 ∨ x ℓ i = 1) ∧
  (∀ i : Fin n, (∑ ℓ : Fin n, x ℓ i) = 1) ∧
  (∀ ℓ : Fin n,
    (∑ b : Fin n, if b.1 ≤ ℓ.1 then 2 ^ (ℓ.1 - b.1) * ∑ i : Fin n, x b i else 0) ≤ 2 ^ ℓ.1) ∧
  (∀ s : Fin k,
    (∑ ℓ : Fin n, ∑ i : Fin n, F s i * (ℓ.1 : ℝ) * (x ℓ i : ℝ)) ≤ C)

/-- Exactness of the robust HT MILP (`main.tex:759-766`): for `n ≥ 1`, a feasible 0-1 solution
`x` with bound `C` exists iff there is a valid Huffman level vector `L` with `L i < n` and
cost `≤ C` in every scenario. -/
theorem ht_milp_feasible_iff {k n : ℕ} (hn : 0 < n) (F : Fin k → Fin n → ℝ) (C : ℝ) :
    (∃ x, HT_MILP_Feasible F C x) ↔
      ∃ L : Fin n → ℕ, IsValidHTLevelVector L ∧ (∀ i, L i < n) ∧
        ∀ s : Fin k, htCost L (F s) ≤ C := by
  classical
  constructor
  · rintro ⟨x, hbin, hsel, hkraft, hub⟩
    have hex : ∀ i : Fin n, ∃ ℓ : Fin n, x ℓ i = 1 ∧ ∀ ℓ' : Fin n, ℓ' ≠ ℓ → x ℓ' i = 0 := by
      intro i
      have hne : ∃ ℓ : Fin n, x ℓ i ≠ 0 := by
        by_contra hall
        push Not at hall
        have := hsel i
        rw [Finset.sum_eq_zero fun ℓ _ => hall ℓ] at this
        omega
      obtain ⟨ℓ, hℓ0⟩ := hne
      have hℓ1 : x ℓ i = 1 := (hbin i ℓ).resolve_left hℓ0
      refine ⟨ℓ, hℓ1, fun ℓ' hne' => ?_⟩
      by_contra h0'
      have h1' : x ℓ' i = 1 := (hbin i ℓ').resolve_left h0'
      have hge : x ℓ i + x ℓ' i ≤ ∑ u : Fin n, x u i := by
        have hsub : ({ℓ, ℓ'} : Finset (Fin n)) ⊆ univ := subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun u => x u i) hsub
        rw [Finset.sum_pair hne'.symm] at hsum
        exact hsum
      have := hsel i
      omega
    choose Lfin hL1 hL0 using hex
    let L : Fin n → ℕ := fun i => (Lfin i).1
    have hLlt : ∀ i, L i < n := fun i => (Lfin i).2
    have hvalid : IsValidHTLevelVector L := by
      rw [isValidHTLevelVector_iff_kraft_nat (D := n - 1) (fun i => by have := hLlt i; omega)]
      have htop := hkraft ⟨n - 1, by omega⟩
      have heq : (∑ b : Fin n, if b.1 ≤ n - 1 then 2 ^ (n - 1 - b.1) * ∑ i : Fin n, x b i else 0) =
          ∑ i : Fin n, 2 ^ (n - 1 - L i) := by
        have hdrop : ∀ b : Fin n,
            (if b.1 ≤ n - 1 then 2 ^ (n - 1 - b.1) * ∑ i : Fin n, x b i else 0) =
            ∑ i : Fin n, 2 ^ (n - 1 - b.1) * x b i := by
          intro b
          rw [ite_eq_left (by omega), Finset.mul_sum]
        rw [Finset.sum_congr rfl fun b _ => hdrop b, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (Lfin i)]
        · rw [hL1 i, mul_one]
        · intro b _ hne; rw [hL0 i b hne, mul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [← heq]; exact htop
    refine ⟨L, hvalid, hLlt, fun s => ?_⟩
    have hs := hub s
    have heq : htCost L (F s) = ∑ ℓ : Fin n, ∑ i : Fin n, F s i * (ℓ.1 : ℝ) * (x ℓ i : ℝ) := by
      rw [Finset.sum_comm, htCost]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (Lfin i)]
      · rw [hL1 i, Nat.cast_one, mul_one, mul_comm]
      · intro b _ hne; rw [hL0 i b hne, Nat.cast_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    rw [heq]; exact hs
  · rintro ⟨L, hvalid, hLlt, hcost⟩
    let x : Fin n → Fin n → ℕ := fun ℓ i => if L i = ℓ.1 then 1 else 0
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro i ℓ; dsimp only [x]; split_ifs <;> simp
    · intro i
      rw [Finset.sum_eq_single ⟨L i, hLlt i⟩]
      · simp [x]
      · intro b _ hne
        have hne' : L i ≠ b.1 := fun h => hne (Fin.ext h.symm)
        simp [x, hne']
      · intro h; exact absurd (mem_univ _) h
    · intro ℓ
      have hsum_eq : (∑ b : Fin n, if b.1 ≤ ℓ.1 then 2 ^ (ℓ.1 - b.1) * ∑ i : Fin n, x b i else 0) =
          ∑ i : Fin n, if L i ≤ ℓ.1 then 2 ^ (ℓ.1 - L i) else 0 := by
        have hmul : ∀ b : Fin n,
            (if b.1 ≤ ℓ.1 then 2 ^ (ℓ.1 - b.1) * ∑ i : Fin n, x b i else 0) =
            ∑ i : Fin n, if b.1 ≤ ℓ.1 then 2 ^ (ℓ.1 - b.1) * x b i else 0 := by
          intro b; by_cases hb : b.1 ≤ ℓ.1 <;> simp [hb, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun b _ => hmul b, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨L i, hLlt i⟩]
        · simp [x]
        · intro b _ hne
          have hne' : L i ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [x, hne']
        · intro h; exact absurd (mem_univ _) h
      rw [hsum_eq]
      have hkr := isValidHTLevelVector_iff_kraft.mp hvalid
      have hr : ((∑ i : Fin n, if L i ≤ ℓ.1 then 2 ^ (ℓ.1 - L i) else 0 : ℕ) : ℝ) ≤
          ((2 ^ ℓ.1 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
        calc (∑ i : Fin n, ((if L i ≤ ℓ.1 then 2 ^ (ℓ.1 - L i) else 0 : ℕ) : ℝ))
            = (2 : ℝ) ^ ℓ.1 * ∑ i : Fin n, if L i ≤ ℓ.1 then (1 / 2 : ℝ) ^ L i else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : L i ≤ ℓ.1
              · simp only [hi, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
                  ← pow_sub₀ (2 : ℝ) (by norm_num) hi]
              · simp [hi]
          _ ≤ (2 : ℝ) ^ ℓ.1 * ∑ i : Fin n, (1 / 2 : ℝ) ^ L i := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
              split_ifs
              · exact le_rfl
              · positivity
          _ ≤ (2 : ℝ) ^ ℓ.1 * 1 := mul_le_mul_of_nonneg_left hkr (by positivity)
          _ = (2 : ℝ) ^ ℓ.1 := mul_one _
      exact_mod_cast hr
    · intro s
      have heq : ∑ ℓ : Fin n, ∑ i : Fin n, F s i * (ℓ.1 : ℝ) * (x ℓ i : ℝ) = htCost L (F s) := by
        rw [Finset.sum_comm, htCost]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨L i, hLlt i⟩]
        · simp [x, mul_comm]
        · intro b _ hne
          have hne' : L i ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [x, hne']
        · intro h; exact absurd (mem_univ _) h
      rw [heq]; exact hcost s

/-! ## Algorithm 3 (`R-ht`) and Theorem 7 -/

/-- Optimal codeword of key `i` in scenario `s` under `optHTTree (F s)` (`c_i^s` in
Algorithm 3, `main.tex:472,476`). -/
noncomputable def optHTCodeword {n : ℕ} (F : Fin n → ℝ) (i : Fin n) : List Bool :=
  match optHTTree F with
  | some T => (T.encodeSym i).getD []
  | none => []

/-- Scenario minimizing `(optHTCodeword (F s) i).length` for key `i` (line 6 of Algorithm 3,
`main.tex:476`). -/
noncomputable def rhtBestScenario {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) (i : Fin n) :
    Fin k :=
  let _inst : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  Classical.choose <|
    Finset.exists_min_image univ (fun s : Fin k => (optHTCodeword (F s) i).length) univ_nonempty

/-- `rhtBestScenario` attains the minimum optimal codeword length across all scenarios. -/
private theorem rhtBestScenario_le {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ)
    (i : Fin n) (s : Fin k) :
    (optHTCodeword (F (rhtBestScenario hk F i)) i).length ≤ (optHTCodeword (F s) i).length := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hspec := Classical.choose_spec <|
    Finset.exists_min_image univ (fun s : Fin k => (optHTCodeword (F s) i).length) univ_nonempty
  exact hspec.2 s (mem_univ s)

/-- Prefix-free codeword assigned to key `i` before compactification by Algorithm 3 (`R-ht`,
`main.tex:477-478`): `bitsOfNat ⌈log₂ k⌉ (s_i) ++ c_i^{s_i}`. -/
noncomputable def rhtCodeword {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) (i : Fin n) :
    List Bool :=
  bitsOfNat (Nat.clog 2 k) (rhtBestScenario hk F i).1 ++
    optHTCodeword (F (rhtBestScenario hk F i)) i

/-- Codebook `𝒞` constructed in lines 4–9 of Algorithm 3 (`main.tex:474-479`). -/
noncomputable def rhtCodebook {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) :
    List (Fin n × List Bool) :=
  (List.finRange n).map fun i => (i, rhtCodeword hk F i)

/-- Output Huffman tree of Algorithm 3 (`R-ht`, `main.tex:480-482`): builds the prefix tree for
`rhtCodebook` and compactifies degree-1 internal nodes via `treeOfCodebook`. -/
noncomputable def rhtTree {k n : ℕ} (hk : 0 < k) (F : Fin k → Fin n → ℝ) :
    Option (CodeTree (Fin n)) :=
  treeOfCodebook (rhtCodebook hk F)

/-- Auxiliary lemma: if `pairs` is a nonempty prefix-incomparable codebook whose keys permute
`List.finRange n`, then `treeOfCodebook pairs` produces a single `CodeTree (Fin n)` whose level
for EVERY key `i` is bounded by the corresponding codeword length in `pairs`. -/
private theorem treeOfCodebook_level_le {n : ℕ} {code : Fin n → List Bool} (hn : 0 < n)
    (hinc : ((List.finRange n).map code).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁)) :
    ∃ T : CodeTree (Fin n),
      treeOfCodebook ((List.finRange n).map fun i => (i, code i)) = some T ∧
      T.leaves.Perm (List.finRange n) ∧
      ∀ i : Fin n, htLevelVec T i ≤ (code i).length := by
  let pairs := (List.finRange n).map fun i => (i, code i)
  have hne : pairs ≠ [] := by
    intro h; have := congrArg List.length h; simp [pairs] at this; omega
  have hinc' : (pairs.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
    simpa [pairs, List.map_map, Function.comp_def] using hinc
  obtain ⟨T, hT, hperm, _⟩ := treeOfCodebook_spec (w := fun _ : Fin n => (0 : ℕ))
    hne hinc' (fun _ _ => Nat.zero_le _)
  have hperm' : T.leaves.Perm (List.finRange n) := by
    simpa [pairs, List.map_map, Function.comp_def] using hperm
  refine ⟨T, hT, hperm', fun i => ?_⟩
  let ind : Fin n → ℕ := fun j => if j = i then 1 else 0
  obtain ⟨T', hT', _, hwpl⟩ := treeOfCodebook_spec (w := ind) hne hinc' (fun _ _ => Nat.zero_le _)
  have hTeq : T' = T := Option.some.inj (hT'.symm.trans hT)
  rw [hTeq] at hwpl
  rw [← htCostNat_htLevelVec_eq hperm' ind, htCostNat] at hwpl
  have hlhs : (∑ j : Fin n, htLevelVec T j * ind j) = htLevelVec T i := by
    rw [Finset.sum_eq_single i]
    · simp [ind]
    · intro j _ hne; simp [ind, hne]
    · intro h; exact absurd (mem_univ _) h
  have hrhs : (pairs.map fun p => p.2.length • ind p.1).sum = (code i).length := by
    have hmap : (pairs.map fun p => p.2.length • ind p.1) =
        (List.finRange n).map fun j => (code j).length * ind j := by
      simp [pairs, List.map_map, Function.comp_def]
    rw [hmap, ← List.ofFn_eq_map (f := fun j : Fin n => (code j).length * ind j), List.sum_ofFn]
    rw [Finset.sum_eq_single i]
    · simp [ind]
    · intro j _ hne; simp [ind, hne]
    · intro h; exact absurd (mem_univ _) h
  omega

/-- The codewords `rhtCodeword hk F` are pairwise prefix-incomparable (`main.tex:495`). -/
private theorem rhtCodeword_pairwise_incomparable {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {F : Fin k → Fin n → ℝ} (hF : ∀ s i, 0 ≤ F s i) :
    ((List.finRange n).map (rhtCodeword hk F)).Pairwise
      (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  have hprefix_ne : ∀ i j : Fin n, i ≠ j → ¬ rhtCodeword hk F i <+: rhtCodeword hk F j := by
    intro i j hij hpref
    unfold rhtCodeword at hpref
    set s₁ := rhtBestScenario hk F i
    set s₂ := rhtBestScenario hk F j
    have hlen1 : (bitsOfNat (Nat.clog 2 k) s₁.1).length = Nat.clog 2 k := length_bitsOfNat _ _
    have hlen2 : (bitsOfNat (Nat.clog 2 k) s₂.1).length = Nat.clog 2 k := length_bitsOfNat _ _
    have hpref_eq : bitsOfNat (Nat.clog 2 k) s₁.1 = bitsOfNat (Nat.clog 2 k) s₂.1 := by
      obtain ⟨t, ht⟩ := hpref
      have ht' := congrArg (List.take (Nat.clog 2 k)) ht
      rw [List.append_assoc, List.take_left' hlen1, List.take_left' hlen2] at ht'
      exact ht'
    have hs_eq : s₁ = s₂ := by
      have hpow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by omega) k
      have h1 := natOfBits_bitsOfNat (k := Nat.clog 2 k) (q := s₁.1) (by omega)
      have h2 := natOfBits_bitsOfNat (k := Nat.clog 2 k) (q := s₂.1) (by omega)
      exact Fin.ext (by rw [← h1, ← h2, hpref_eq])
    rw [hs_eq] at hpref
    have hsuf : optHTCodeword (F s₂) i <+: optHTCodeword (F s₂) j :=
      (List.prefix_append_right_inj (bitsOfNat (Nat.clog 2 k) s₂.1)).mp hpref
    obtain ⟨T, hT, hperm, _⟩ := optHTTree_spec hn (hF s₂)
    have hnodup : T.leaves.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
    obtain ⟨ci, hci⟩ := T.exists_encodeSym_of_mem_leaves (hperm.mem_iff.mpr (List.mem_finRange i))
    obtain ⟨cj, hcj⟩ := T.exists_encodeSym_of_mem_leaves (hperm.mem_iff.mpr (List.mem_finRange j))
    have hwi : optHTCodeword (F s₂) i = ci := by simp [optHTCodeword, hT, hci]
    have hwj : optHTCodeword (F s₂) j = cj := by simp [optHTCodeword, hT, hcj]
    rw [hwi, hwj] at hsuf
    have hmem_i := T.mem_codewords_of_encodeSym hci
    have hmem_j := T.mem_codewords_of_encodeSym hcj
    have hceq : ci = cj := by
      by_contra hne
      exact (CodeTree.pairwise_rel_of_ne (fun h => ⟨h.2, h.1⟩) T.pairwise_incomparable_codewords
        (List.mem_map.mpr ⟨_, hmem_i, rfl⟩) (List.mem_map.mpr ⟨_, hmem_j, rfl⟩) hne).1 hsuf
    exact hij (fst_eq_of_snd_eq_of_nodup_map_snd T.nodup_map_snd_codewords hmem_i (hceq ▸ hmem_j))
  rw [List.pairwise_map]
  exact (List.nodup_finRange n).imp fun hij => ⟨hprefix_ne _ _ hij, hprefix_ne _ _ hij.symm⟩

/-- Pointwise level guarantee of Algorithm 3 (`R-ht`, `main.tex:497`): `rhtTree hk F` produces a
single compactified `CodeTree (Fin n)` with `htLevelVec T i ≤ ⌈log₂ k⌉ + L_i^s` for every key `i`
and every scenario `s`. -/
theorem rht_level_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) :
    ∃ T : CodeTree (Fin n),
      rhtTree hk F = some T ∧
      T.leaves.Perm (List.finRange n) ∧
      IsValidHTLevelVector (htLevelVec T) ∧
      ∀ s : Fin k, ∀ i : Fin n,
        htLevelVec T i ≤ Nat.clog 2 k + (optHTCodeword (F s) i).length := by
  obtain ⟨T, hT, hperm, hle⟩ :=
    treeOfCodebook_level_le hn (rhtCodeword_pairwise_incomparable hk hn hF)
  refine ⟨T, hT, hperm, htLevelVec_isValid hperm, fun s i => ?_⟩
  have hi := hle i
  rw [rhtCodeword, List.length_append, length_bitsOfNat] at hi
  exact hi.trans (Nat.add_le_add_left (rhtBestScenario_le hk F i s) _)

/-- **Theorem 7 (general weight form)** (`\label{thm:huffman-approx}`, `main.tex:489-498`):
for any nonnegative frequency vectors `F^1, …, F^k`, the tree `T` returned by Algorithm `R-ht`
satisfies `F^s · L ≤ OPT(F^s) + ⌈log₂ k⌉ · ∑_i F^s_i` for every scenario `s`. -/
theorem rht_regret_general_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) :
    ∃ T : CodeTree (Fin n),
      rhtTree hk F = some T ∧
      IsValidHTLevelVector (htLevelVec T) ∧
      ∀ s : Fin k,
        htCost (htLevelVec T) (F s) ≤
          optHTCost (F s) + (Nat.clog 2 k : ℝ) * ∑ i : Fin n, F s i := by
  obtain ⟨T, hT, _, hval, hle⟩ := rht_level_le hk hn hF
  refine ⟨T, hT, hval, fun s => ?_⟩
  obtain ⟨Ts, hTs, hperms, hcosts⟩ := optHTTree_spec hn (hF s)
  have hcode_eq : ∀ i : Fin n, (optHTCodeword (F s) i).length = htLevelVec Ts i := by
    intro i
    obtain ⟨c, hc⟩ := Ts.exists_encodeSym_of_mem_leaves (hperms.mem_iff.mpr (List.mem_finRange i))
    simp [optHTCodeword, htLevelVec, hTs, hc]
  rw [← hcosts, htCost, htCost, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hli : (htLevelVec T i : ℝ) ≤ (Nat.clog 2 k : ℝ) + (htLevelVec Ts i : ℝ) := by
    have := hle s i
    rw [hcode_eq i] at this
    exact_mod_cast this
  nlinarith [hF s i]

/-- **Theorem 7** (`\label{thm:huffman-approx}`, `main.tex:489-498`):
Algorithm `R-ht` outputs a Huffman tree `T` with valid level vector `L` of regret at most
`⌈log₂ k⌉` on any `k` probability distributions `F^1, …, F^k`. -/
theorem rht_regret_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) (hprob : ∀ s, ∑ i : Fin n, F s i = 1) :
    ∃ T : CodeTree (Fin n),
      rhtTree hk F = some T ∧
      IsValidHTLevelVector (htLevelVec T) ∧
      (∀ s : Fin k, htCost (htLevelVec T) (F s) ≤ optHTCost (F s) + (Nat.clog 2 k : ℝ)) ∧
      htRegret (htLevelVec T) F ≤ (Nat.clog 2 k : ℝ) := by
  obtain ⟨T, hT, hval, hgen⟩ := rht_regret_general_le hk hn hF
  have hper : ∀ s : Fin k, htCost (htLevelVec T) (F s) ≤ optHTCost (F s) + (Nat.clog 2 k : ℝ) := by
    intro s
    have h := hgen s
    rw [hprob s, mul_one] at h
    exact h
  refine ⟨T, hT, hval, hper, (htRegret_le_iff hk).2 fun s => by linarith [hper s]⟩

/-! ## Proposition 7: Length-vector & `O(k n log n)` Word-RAM -/

/-- Minimum-length vector `L_i = ⌈log₂ k⌉ + min_s L^s_i` from the proof of Proposition 7
(`main.tex:505`). -/
@[expose] def rhtMinLength {k n : ℕ} (hk : 0 < k) (Lopt : Fin k → Fin n → ℕ) (i : Fin n) : ℕ :=
  Nat.clog 2 k + ((List.finRange k).map fun s => Lopt s i).foldl min (Lopt ⟨0, hk⟩ i)

/-- Helper: `foldl min` over a list is at most every element of the list. -/
private theorem foldl_min_le_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) :
    l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · have hle : ∀ (m : List ℕ) (b : ℕ), m.foldl min b ≤ b := by
        intro m
        induction m with
        | nil => intro b; exact le_rfl
        | cons z zs ihz => intro b; exact (ihz _).trans (min_le_left _ _)
      exact (hle ys (min a x)).trans (min_le_right _ _)
    · exact ih hys

/-- `rhtMinLength` is bounded by `⌈log₂ k⌉ + Lopt s i` for every scenario `s`. -/
theorem rhtMinLength_le {k n : ℕ} (hk : 0 < k) (Lopt : Fin k → Fin n → ℕ)
    (s : Fin k) (i : Fin n) :
    rhtMinLength hk Lopt i ≤ Nat.clog 2 k + Lopt s i :=
  Nat.add_le_add_left
    (foldl_min_le_of_mem (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)) _

/-- Helper: `foldl min` over a list equals either the initial accumulator or some list element. -/
private theorem foldl_min_eq_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min a y) with h | h
    · rw [h]
      by_cases hay : a ≤ y
      · left; exact min_eq_left hay
      · right; rw [min_eq_right (by omega)]; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem y h

/-- **Proposition 7 (length-vector Kraft validity)** (`\label{prop:ht.implementation}`,
`main.tex:505`): if every per-scenario length vector `Lopt s` is valid, then
`L_i = ⌈log₂ k⌉ + min_s L^s_i` is itself a valid Huffman-tree level vector. -/
theorem rhtMinLength_isValid {k n : ℕ} (hk : 0 < k) {Lopt : Fin k → Fin n → ℕ}
    (hvalid : ∀ s : Fin k, IsValidHTLevelVector (Lopt s)) :
    IsValidHTLevelVector (rhtMinLength hk Lopt) := by
  rw [isValidHTLevelVector_iff_kraft]
  have hmin_ex : ∀ i : Fin n, ∃ s : Fin k, rhtMinLength hk Lopt i = Nat.clog 2 k + Lopt s i := by
    intro i
    rcases foldl_min_eq_or_mem ((List.finRange k).map fun s => Lopt s i) (Lopt ⟨0, hk⟩ i) with h | h
    · exact ⟨⟨0, hk⟩, by simp [rhtMinLength, h]⟩
    · rcases List.mem_map.mp h with ⟨s, _, hs⟩
      exact ⟨s, by simp [rhtMinLength, hs]⟩
  have hterm : ∀ i : Fin n,
      (1 / 2 : ℝ) ^ rhtMinLength hk Lopt i ≤
        (1 / 2 : ℝ) ^ Nat.clog 2 k * ∑ s : Fin k, (1 / 2 : ℝ) ^ Lopt s i := by
    intro i
    obtain ⟨s0, hs0⟩ := hmin_ex i
    rw [hs0, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (f := fun s : Fin k => (1 / 2 : ℝ) ^ Lopt s i)
      (fun _ _ => by positivity) (mem_univ s0)
  calc (∑ i : Fin n, (1 / 2 : ℝ) ^ rhtMinLength hk Lopt i)
      ≤ ∑ i : Fin n, ((1 / 2 : ℝ) ^ Nat.clog 2 k * ∑ s : Fin k, (1 / 2 : ℝ) ^ Lopt s i) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (1 / 2 : ℝ) ^ Nat.clog 2 k * ∑ s : Fin k, ∑ i : Fin n, (1 / 2 : ℝ) ^ Lopt s i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 2 : ℝ) ^ Nat.clog 2 k * ∑ _s : Fin k, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
        exact isValidHTLevelVector_iff_kraft.mp (hvalid s)
    _ = (1 / 2 : ℝ) ^ Nat.clog 2 k * (k : ℝ) := by simp
    _ ≤ 1 := by
        have hkpow : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k := by
          exact_mod_cast Nat.le_pow_clog (by omega) k
        have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 k := by positivity
        rw [one_div, inv_pow, inv_mul_le_iff₀ hpos, mul_one]
        exact hkpow

/-- **Proposition 7 (`O(k n log n)` Word-RAM runtime)** (`\label{prop:ht.implementation}`,
`main.tex:500-506`): running `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram` on each of the `k`
scenarios computes optimal codeword-length lists `lens s` in total Word-RAM time
`≤ k * (52 * n * ⌈log₂ n⌉ + 82 * n + 47)` (`O(k n log n)`), and combining them via
`rhtMinLength` yields a valid robust Huffman level vector achieving regret `≤ ⌈log₂ k⌉` on any
normalized probability scaling (and `≤ ⌈log₂ k⌉ * ∑ F^s_i` on raw integer weights), with
`O(k * n)` additional operations for taking minima and building the tree level-by-level. -/
theorem rht_wordRAM_time {k n w : ℕ} (hk : 0 < k) (hn : 0 < n)
    (ws : Fin k → List ℕ) (hlen : ∀ s, (ws s).length = n)
    (hfit_mem : Fits w (10 * n + 3)) (hfit_sum : ∀ s, Fits w (ws s).sum) :
    ∃ (lens : Fin k → List ℕ) (steps : Fin k → ℕ) (L : Fin n → ℕ),
      (∀ s, ExecutesList w huffmanProgram (.init (ws s)) (lens s) (steps s)) ∧
      (∑ s : Fin k, steps s) + k * n ≤ 52 * k * n * Nat.clog 2 n + 83 * k * n + 47 * k ∧
      IsValidHTLevelVector L ∧
      (∀ s : Fin k,
        htCostNat L (fun i : Fin n => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) ≤
          optHTCostNat (fun i : Fin n => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) +
            Nat.clog 2 k * (ws s).sum) := by
  have hex : ∀ s : Fin k, ∃ (len : List ℕ) (st : ℕ),
      ExecutesList w huffmanProgram (.init (ws s)) len st ∧
      st ≤ 52 * n * Nat.clog 2 n + 82 * n + 47 ∧
      len.length = n ∧
      ∃ T : CodeTree (Fin n),
        T.leaves.Perm (List.finRange n) ∧
        (∀ i : Fin n, htLevelVec T i = len.getD i.1 0) ∧
        htCostNat (htLevelVec T) (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) =
          optHTCostNat (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) := by
    intro s
    have hfit_s : Fits w (10 * (ws s).length + 3) := by rw [hlen s]; exact hfit_mem
    obtain ⟨len, st, hexec, hst, hlen_eq, _, hpos⟩ :=
      huffmanProgram_spec (ws s) hfit_s (hfit_sum s)
    have hne : ws s ≠ [] := by intro h; have := hlen s; rw [h] at this; simp at this; omega
    obtain ⟨T0, hbuild0, hperm0, henc0, hopt0⟩ := hpos hne
    let e : Fin (ws s).length ≃ Fin n := finCongr (hlen s)
    let T : CodeTree (Fin n) := T0.map e
    have hperm : T.leaves.Perm (List.finRange n) := by
      rw [CodeTree.leaves_map]
      have hfin : ((List.finRange (ws s).length).map e) = List.finRange n := by
        apply List.ext_getElem
        · simp [hlen s]
        · intro j hj1 hj2; simp [e]
      exact hfin ▸ hperm0.map e
    have hlev : ∀ i : Fin n, htLevelVec T i = len.getD i.1 0 := by
      intro i
      obtain ⟨c, hc, hclen⟩ := henc0 (e.symm i)
      have hencT : T.encodeSym i = some c := by
        have hmap := CodeTree.encodeSym_map_of_injective e.injective T0 (e.symm i)
        simpa [T, hc] using hmap
      simp only [htLevelVec, hencT, hclen]
      rfl
    have hopt_eq :
        htCostNat (htLevelVec T) (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) =
        optHTCostNat (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) := by
      apply le_antisymm
      · obtain ⟨Topt, _, hpermOpt, hcostOpt⟩ :=
          optHTTreeNat_spec hn (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2))
        have hmap_wpl : ∀ {α γ : Type} (f : α → γ) (U : CodeTree α) (w1 : α → ℕ) (w2 : γ → ℕ),
            (∀ a, w2 (f a) = w1 a) → (U.map f).weightedPathLength w2 = U.weightedPathLength w1 := by
          intro α γ f U w1 w2 hw
          induction U with
          | leaf a => simp [CodeTree.map]
          | branch l r ihl ihr =>
            simp only [CodeTree.map, CodeTree.weightedPathLength_branch, ihl, ihr]
            congr 1
            rw [CodeTree.weight_map l hw, CodeTree.weight_map r hw]
        have hcostT :
            htCostNat (htLevelVec T) (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) =
            T0.weightedPathLength (symWeight (ws s)) := by
          rw [htCostNat_htLevelVec_eq hperm]
          exact hmap_wpl e T0 (symWeight (ws s)) _ (fun a => by simp [e, symWeight])
        have hpermOpt' : (Topt.map e.symm).leaves.Perm (List.finRange (ws s).length) := by
          rw [CodeTree.leaves_map]
          have hfin : (List.finRange n).map e.symm = List.finRange (ws s).length := by
            apply List.ext_getElem
            · simp [hlen s]
            · intro j hj1 hj2; simp [e]
          exact hfin ▸ hpermOpt.map e.symm
        have hcostOpt' :
            (Topt.map e.symm).weightedPathLength (symWeight (ws s)) =
            optHTCostNat (fun i => (ws s)[i.1]'(by rw [hlen s]; exact i.2)) := by
          rw [← hcostOpt, htCostNat_htLevelVec_eq hpermOpt]
          exact hmap_wpl e.symm Topt _ (symWeight (ws s)) (fun a => by simp [e, symWeight])
        rw [hcostT, ← hcostOpt']
        exact hbuild0.weightedPathLength_le (Topt.map e.symm) hpermOpt'
      · exact optHTCostNat_le_of_isValidHTLevelVector _ (htLevelVec_isValid hperm)
    exact ⟨len, st, hexec, by rw [hlen s] at hst; exact hst,
      by rw [hlen s] at hlen_eq; exact hlen_eq, T, hperm, hlev, hopt_eq⟩
  choose lens steps hexec hsteps _ hTrees using hex
  let Lopt : Fin k → Fin n → ℕ := fun s i => (lens s).getD i.1 0
  let L : Fin n → ℕ := rhtMinLength hk Lopt
  have hLopt_valid : ∀ s : Fin k, IsValidHTLevelVector (Lopt s) := by
    intro s
    obtain ⟨T, hperm, hlev, _⟩ := hTrees s
    have heq : Lopt s = htLevelVec T := funext fun i => (hlev i).symm
    rw [heq]
    exact htLevelVec_isValid hperm
  refine ⟨lens, steps, L, hexec, ?_, rhtMinLength_isValid hk hLopt_valid, fun s => ?_⟩
  · have hsum_steps : ∑ s : Fin k, steps s ≤ k * (52 * n * Nat.clog 2 n + 82 * n + 47) := by
      calc ∑ s : Fin k, steps s
          ≤ ∑ _s : Fin k, (52 * n * Nat.clog 2 n + 82 * n + 47) :=
            Finset.sum_le_sum fun s _ => hsteps s
        _ = k * (52 * n * Nat.clog 2 n + 82 * n + 47) := by simp
    nlinarith
  · obtain ⟨T, _, hlev, hopt_eq⟩ := hTrees s
    have hLopt_eq : Lopt s = htLevelVec T := funext fun i => (hlev i).symm
    have hsum_w : (∑ i : Fin n, (ws s)[i.1]'(by rw [hlen s]; exact i.2)) = (ws s).sum := by
      rw [← List.sum_ofFn (f := fun i : Fin n => (ws s)[i.1]'(by rw [hlen s]; exact i.2))]
      congr 1
      apply List.ext_getElem <;> simp [hlen s]
    rw [← hopt_eq, ← hLopt_eq, htCostNat, htCostNat, ← hsum_w, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := rhtMinLength_le hk Lopt s i
    calc L i * (ws s)[i.1]'(by rw [hlen s]; exact i.2)
        ≤ (Nat.clog 2 k + Lopt s i) * (ws s)[i.1]'(by rw [hlen s]; exact i.2) :=
          Nat.mul_le_mul_right _ hle
      _ = Lopt s i * (ws s)[i.1]'(by rw [hlen s]; exact i.2) +
            Nat.clog 2 k * (ws s)[i.1]'(by rw [hlen s]; exact i.2) := by ring

/-! ## Theorem 8 and Corollary 9 -/

/-- Adversarial `k`-scenario instance on `n = k + 1` keys (`main.tex:515`): scenario `s ∈ Fin k`
places unit probability `1` on key `s` and `0` elsewhere (key `k` is the dummy key). -/
@[expose] def htLowerBoundScenarios (k : ℕ) (s : Fin k) (i : Fin (k + 1)) : ℝ :=
  if i.1 = s.1 then 1 else 0

/-- Every scenario of `htLowerBoundScenarios k` is a valid probability distribution. -/
theorem htLowerBoundScenarios_prob (k : ℕ) (s : Fin k) :
    (∀ i, 0 ≤ htLowerBoundScenarios k s i) ∧
    (∑ i : Fin (k + 1), htLowerBoundScenarios k s i) = 1 := by
  constructor
  · intro i; unfold htLowerBoundScenarios; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single ⟨s.1, by omega⟩]
    · simp [htLowerBoundScenarios]
    · intro i _ hne
      have hne' : i.1 ≠ s.1 := fun h => hne (Fin.ext h)
      simp [htLowerBoundScenarios, hne']
    · intro h; exact absurd (mem_univ _) h

/-- Every scenario of `htLowerBoundScenarios k` has optimal Huffman cost exactly `1`
(`main.tex:515`). -/
theorem optHTCost_htLowerBoundScenarios {k : ℕ} (hk : 0 < k) (s : Fin k) :
    optHTCost (htLowerBoundScenarios k s) = 1 := by
  apply le_antisymm
  · -- Construct a valid code placing key `s` at level 1 (`[false]`) and all other `k` keys at
    -- level `Nat.clog 2 k + 1` (`true :: bitsOfNat (Nat.clog 2 k) rank`).
    let d := Nat.clog 2 k
    let L : Fin (k + 1) → ℕ := fun i => if i.1 = s.1 then 1 else d + 1
    have hL : IsValidHTLevelVector L := by
      rw [isValidHTLevelVector_iff_kraft]
      have hsplit : ∑ i : Fin (k + 1), (1 / 2 : ℝ) ^ L i =
          (1 / 2 : ℝ) ^ 1 + (k : ℝ) * (1 / 2 : ℝ) ^ (d + 1) := by
        have hadd := Finset.add_sum_erase univ (fun i : Fin (k + 1) => (1 / 2 : ℝ) ^ L i)
          (mem_univ ⟨s.1, by omega⟩)
        rw [← hadd]
        congr 1
        · simp [L]
        · have hconst : ∀ i ∈ univ.erase ⟨s.1, by omega⟩,
              (1 / 2 : ℝ) ^ L i = (1 / 2 : ℝ) ^ (d + 1) := by
            intro i hi
            have hne : i.1 ≠ s.1 := fun h => (mem_erase.1 hi).1 (Fin.ext h)
            simp [L, hne]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
            Finset.card_fin, nsmul_eq_mul]
          simp
      rw [hsplit]
      have hkpow : (k : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.le_pow_clog (by omega) k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hhalf : (k : ℝ) * (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := by
        rw [pow_succ, one_div, inv_pow, ← mul_assoc]
        have hle : (k : ℝ) * ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hpos, one_mul]; exact hkpow
        linarith
      linarith
    have hcost : htCost L (htLowerBoundScenarios k s) = 1 := by
      rw [htCost, Finset.sum_eq_single ⟨s.1, by omega⟩]
      · simp [L, htLowerBoundScenarios]
      · intro i _ hne
        have hne' : i.1 ≠ s.1 := fun h => hne (Fin.ext h)
        simp [htLowerBoundScenarios, hne']
      · intro h; exact absurd (mem_univ _) h
    exact hcost ▸ optHTCost_le_of_isValidHTLevelVector (htLowerBoundScenarios_prob k s).1 hL
  · exact one_le_optHTCost (by omega) (htLowerBoundScenarios_prob k s).1
      (htLowerBoundScenarios_prob k s).2

/-- Arithmetic identity `⌈log₂(k + 1)⌉ = ⌊log₂ k⌋ + 1` for all `k ≥ 1` (`main.tex:516-522`). -/
theorem clog_succ_eq_log_succ {k : ℕ} (hk : 0 < k) :
    Nat.clog 2 (k + 1) = Nat.log 2 k + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by omega) k
    omega
  · by_contra hlt
    have hle : Nat.clog 2 (k + 1) ≤ Nat.log 2 k := by omega
    have h1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by omega) (k + 1)
    have h2 : 2 ^ Nat.clog 2 (k + 1) ≤ 2 ^ Nat.log 2 k := Nat.pow_le_pow_right (by omega) hle
    have h3 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Kraft counting lemma (`main.tex:515`): every valid Huffman-tree level vector on `n ≥ 2` keys
places at least two keys at level `≥ ⌈log₂ n⌉`. -/
theorem two_le_card_ge_clog_of_isValidHTLevelVector {n : ℕ} (hn : 2 ≤ n) {L : Fin n → ℕ}
    (hL : IsValidHTLevelVector L) :
    2 ≤ (univ.filter fun i : Fin n => Nat.clog 2 n ≤ L i).card := by
  set d := Nat.clog 2 n
  have hd_pos : 1 ≤ d := Nat.clog_pos (by omega) (by omega)
  have hpow_lt : 2 ^ (d - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (x := n) (by omega)
  have hkr := isValidHTLevelVector_iff_kraft.mp hL
  by_contra hlt
  set S_hi := univ.filter fun i : Fin n => d ≤ L i
  set S_lo := univ.filter fun i : Fin n => L i < d
  have hdisj : Disjoint S_hi S_lo := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hunion : S_hi ∪ S_lo = univ := by
    ext i; simp only [S_hi, S_lo, mem_union, mem_filter, mem_univ, true_and]
    by_cases h : d ≤ L i
    · simp [h, show ¬ L i < d by omega]
    · simp [h, show L i < d by omega]
  have hcard_sum : S_hi.card + S_lo.card = n := by
    rw [← card_union_of_disjoint hdisj, hunion, card_fin]
  have hlo_ge : ∀ i ∈ S_lo, (1 / 2 : ℝ) ^ (d - 1) ≤ (1 / 2 : ℝ) ^ L i := by
    intro i hi
    have hli : L i ≤ d - 1 := by have := (mem_filter.1 hi).2; omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hli
  have hsum_split :
      (∑ i ∈ S_hi, (1 / 2 : ℝ) ^ L i) + (∑ i ∈ S_lo, (1 / 2 : ℝ) ^ L i) =
      ∑ i : Fin n, (1 / 2 : ℝ) ^ L i := by
    rw [← Finset.sum_union hdisj, hunion]
  have hlo_sum : (S_lo.card : ℝ) * (1 / 2 : ℝ) ^ (d - 1) ≤ ∑ i ∈ S_lo, (1 / 2 : ℝ) ^ L i := by
    calc (S_lo.card : ℝ) * (1 / 2 : ℝ) ^ (d - 1)
        = ∑ _i ∈ S_lo, (1 / 2 : ℝ) ^ (d - 1) := by simp
      _ ≤ ∑ i ∈ S_lo, (1 / 2 : ℝ) ^ L i := Finset.sum_le_sum hlo_ge
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  by_cases hhi0 : S_hi.card = 0
  · have hlo_n : S_lo.card = n := by omega
    have hgt1 : (1 : ℝ) < (S_lo.card : ℝ) * (1 / 2 : ℝ) ^ (d - 1) := by
      rw [hlo_n, one_div, inv_pow, lt_mul_inv_iff₀ hpow_pos, one_mul]
      exact_mod_cast hpow_lt
    have hhi_nonneg : 0 ≤ ∑ i ∈ S_hi, (1 / 2 : ℝ) ^ L i :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · have hhi1 : S_hi.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S_hi.card)
    have hhi_pos : 0 < ∑ i ∈ S_hi, (1 / 2 : ℝ) ^ L i :=
      lt_of_lt_of_le (by positivity)
        (Finset.single_le_sum (f := fun i : Fin n => (1 / 2 : ℝ) ^ L i)
          (fun _ _ => by positivity) hj)
    have hlo_ge1 : (1 : ℝ) ≤ (S_lo.card : ℝ) * (1 / 2 : ℝ) ^ (d - 1) := by
      rw [one_div, inv_pow, le_mul_inv_iff₀ hpow_pos, one_mul]
      exact_mod_cast (show 2 ^ (d - 1) ≤ S_lo.card by omega)
    linarith

/-- **Theorem 8** (`\label{thm.ht.lb}`, `main.tex:510-524`): for every `k ≥ 1`, there exists a
`k`-scenario instance (`htLowerBoundScenarios k` on `k + 1` keys) such that every valid Huffman
level vector `L` incurs regret at least `⌊log₂ k⌋` in some scenario. -/
theorem ht_regret_lower_bound {k : ℕ} (hk : 0 < k) (L : Fin (k + 1) → ℕ)
    (hL : IsValidHTLevelVector L) :
    (∃ s : Fin k,
      (Nat.log 2 k : ℝ) ≤ htCost L (htLowerBoundScenarios k s) -
        optHTCost (htLowerBoundScenarios k s)) ∧
    (Nat.log 2 k : ℝ) ≤ htRegret L (htLowerBoundScenarios k) := by
  have hcard := two_le_card_ge_clog_of_isValidHTLevelVector (by omega : 2 ≤ k + 1) hL
  set S := univ.filter fun i : Fin (k + 1) => Nat.clog 2 (k + 1) ≤ L i
  have hex : ∃ i ∈ S, i.1 < k := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ ({⟨k, by omega⟩} : Finset (Fin (k + 1))) := by
      intro i hi
      rw [mem_singleton]
      exact Fin.ext (by have := hall i hi; dsimp; omega)
    have := card_le_card hsub
    simp at this; omega
  obtain ⟨i, hiS, hilt⟩ := hex
  have hLi : Nat.clog 2 (k + 1) ≤ L i := (mem_filter.1 hiS).2
  let s : Fin k := ⟨i.1, hilt⟩
  have hcost : htCost L (htLowerBoundScenarios k s) = (L i : ℝ) := by
    rw [htCost, Finset.sum_eq_single i]
    · simp [htLowerBoundScenarios, s]
    · intro j _ hne
      have hne' : j.1 ≠ s.1 := fun h => hne (Fin.ext h)
      simp [htLowerBoundScenarios, hne']
    · intro h; exact absurd (mem_univ _) h
  have hopt := optHTCost_htLowerBoundScenarios hk s
  have hlog : Nat.clog 2 (k + 1) = Nat.log 2 k + 1 := clog_succ_eq_log_succ hk
  have hdiff : (Nat.log 2 k : ℝ) ≤
      htCost L (htLowerBoundScenarios k s) - optHTCost (htLowerBoundScenarios k s) := by
    rw [hcost, hopt]
    have hnat : Nat.log 2 k + 1 ≤ L i := hlog ▸ hLi
    have hreal : (Nat.log 2 k : ℝ) + 1 ≤ (L i : ℝ) := by exact_mod_cast hnat
    linarith
  exact ⟨⟨s, hdiff⟩, hdiff.trans (le_htRegret s)⟩

/-- **Corollary 9 (upper bound)** (`\label{cor:ht.comp}`, `main.tex:528-535`): on any `k ≥ 1`
probability distributions over `n ≥ 2` keys, Algorithm `R-ht` achieves competitive ratio at most
`⌈log₂ k⌉ + 1`. -/
theorem ht_comp_upper_bound {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) {F : Fin k → Fin n → ℝ}
    (hF : ∀ s i, 0 ≤ F s i) (hprob : ∀ s, ∑ i : Fin n, F s i = 1) :
    ∃ T : CodeTree (Fin n),
      rhtTree hk F = some T ∧
      IsValidHTLevelVector (htLevelVec T) ∧
      (∀ s : Fin k,
        htCost (htLevelVec T) (F s) ≤ ((Nat.clog 2 k : ℝ) + 1) * optHTCost (F s)) ∧
      htCompetitiveRatio (htLevelVec T) F ≤ (Nat.clog 2 k : ℝ) + 1 := by
  obtain ⟨T, hT, hval, hreg, _⟩ := rht_regret_le hk (by omega) hF hprob
  have hmul : ∀ s : Fin k,
      htCost (htLevelVec T) (F s) ≤ ((Nat.clog 2 k : ℝ) + 1) * optHTCost (F s) := by
    intro s
    have h1 := one_le_optHTCost hn (hF s) (hprob s)
    have h2 := hreg s
    have hlog : (0 : ℝ) ≤ (Nat.clog 2 k : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨T, hT, hval, hmul, (htCompetitiveRatio_le_iff hk).2 fun s => ?_⟩
  have hpos : 0 < optHTCost (F s) :=
    lt_of_lt_of_le zero_lt_one (one_le_optHTCost hn (hF s) (hprob s))
  exact (div_le_iff₀ hpos).2 (hmul s)

/-- **Corollary 9 (lower bound)** (`\label{cor:ht.comp}`, `main.tex:528-535`): for every `k ≥ 1`,
no valid Huffman level vector achieves competitive ratio better than `⌊log₂ k⌋ + 1` on
`htLowerBoundScenarios k`. -/
theorem ht_comp_lower_bound {k : ℕ} (hk : 0 < k) (L : Fin (k + 1) → ℕ)
    (hL : IsValidHTLevelVector L) :
    (∃ s : Fin k,
      ((Nat.log 2 k : ℝ) + 1) * optHTCost (htLowerBoundScenarios k s) ≤
        htCost L (htLowerBoundScenarios k s)) ∧
    (Nat.log 2 k : ℝ) + 1 ≤ htCompetitiveRatio L (htLowerBoundScenarios k) := by
  obtain ⟨⟨s, hdiff⟩, _⟩ := ht_regret_lower_bound hk L hL
  have hopt := optHTCost_htLowerBoundScenarios hk s
  have hmul : ((Nat.log 2 k : ℝ) + 1) * optHTCost (htLowerBoundScenarios k s) ≤
      htCost L (htLowerBoundScenarios k s) := by
    rw [hopt] at hdiff ⊢; linarith
  have hdiv : (Nat.log 2 k : ℝ) + 1 ≤
      htCost L (htLowerBoundScenarios k s) / optHTCost (htLowerBoundScenarios k s) := by
    rw [hopt, div_one]; rw [hopt, mul_one] at hmul; exact hmul
  exact ⟨⟨s, hmul⟩, hdiv.trans (le_htCompetitiveRatio s)⟩

end Papers.arxiv_2408_11422
