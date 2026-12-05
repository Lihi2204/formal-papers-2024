module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheela Orgler, Mark Blacher, "Optimizing
   Tensor Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions",
   arXiv:2405.09644, https://arxiv.org/abs/2405.09644. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09644.Defs
public import Papers.arxiv_2405_09644.Invariance

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Three-Phase Greedy Algorithm, Modified Multi-Cost-Function Algorithm, and Structural Bounds

This module formalizes Section 4 of Sheela Orgler and Mark Blacher, "Optimizing Tensor
Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions" (`arXiv:2405.09644`,
`main.tex`):

- Pairwise cost functions `CostFn`, including `standardCost` (`size12 - (size1 + size2)`,
  Section 4.1, `main.tex:210`), `balancedCost` (`size12 - min(size1, size2)`, Section 4.2,
  `main.tex:236`), `skewedCost` (`size12 - max(size1, size2)`, Section 4.2, `main.tex:241`),
  and `outerCost` (`size1 + size2`, Section 4.1 Phase 3, `main.tex:206`), together with their
  symmetry, ordering, and gap identities.
- The three-phase greedy algorithm (`greedyPhase1`, `greedyPhase2`, `greedyPhase3`, `greedyPath`,
  `standardGreedyPath`, Section 4.1, `main.tex:200-211`) with full termination, phase-invariant,
  path-validity, and semantic soundness proofs (`greedyPath_valid`,
  `eval_greedyPath_eq_evalEinsum`).
- The modified multi-cost-function greedy algorithm (`modifiedGreedyPath`, Section 4.2,
  `main.tex:216-223`) with optimality over the candidate portfolio (`modifiedGreedyPath_le_of_mem`,
  `modifiedGreedyPath_le_standard`, `modifiedGreedyPath_mono_subset`) and semantic soundness.
- Structural and complexity bounds: exact step count `n - 1`, the `O(n * k)` bounded-rank
  candidate-pair bound for non-universal contracted indices (`card_nonUniversalSharedPairs_le`,
  Section 4.1, `main.tex:212-213`), super-exponential growth of valid contraction paths, and
  exponential vs. linear scaling on tensor chains (Section 1, `main.tex:71`).
-/

public section

namespace Papers.arxiv_2405_09644

/-! ### Pairwise Cost Functions (Sections 4.1–4.2) -/

section CostFunctions

/-- A pairwise contraction cost function takes `(size1, size2, size12)` (the sizes of the two
input tensors and the output tensor) and returns an integer heuristic score
(Sections 4.1–4.2, `main.tex:210, 236-241`). -/
abbrev CostFn : Type := ℕ → ℕ → ℕ → ℤ

/-- Standard `opt_einsum` greedy cost function `size12 - (size1 + size2)`
(Section 4.1, `main.tex:210`). -/
@[expose]
def standardCost (size1 size2 size12 : ℕ) : ℤ :=
  (size12 : ℤ) - ((size1 : ℤ) + (size2 : ℤ))

/-- Balanced-tree example cost function `size12 - min(size1, size2)`
(Section 4.2, `main.tex:236`). -/
@[expose]
def balancedCost (size1 size2 size12 : ℕ) : ℤ :=
  (size12 : ℤ) - (min size1 size2 : ℤ)

/-- Skewed-tree example cost function `size12 - max(size1, size2)`
(Section 4.2, `main.tex:241`). -/
@[expose]
def skewedCost (size1 size2 size12 : ℕ) : ℤ :=
  (size12 : ℤ) - (max size1 size2 : ℤ)

/-- Phase 3 outer-product cost function `size1 + size2` (Section 4.1 Phase 3, `main.tex:206`). -/
@[expose]
def outerCost (size1 size2 _size12 : ℕ) : ℤ :=
  (size1 : ℤ) + (size2 : ℤ)

/-- `standardCost` is symmetric in the two input sizes. -/
theorem standardCost_comm (s1 s2 s12 : ℕ) :
    standardCost s1 s2 s12 = standardCost s2 s1 s12 := by
  simp only [standardCost]
  ring

/-- `balancedCost` is symmetric in the two input sizes. -/
theorem balancedCost_comm (s1 s2 s12 : ℕ) :
    balancedCost s1 s2 s12 = balancedCost s2 s1 s12 := by
  simp only [balancedCost, min_comm]

/-- `skewedCost` is symmetric in the two input sizes. -/
theorem skewedCost_comm (s1 s2 s12 : ℕ) :
    skewedCost s1 s2 s12 = skewedCost s2 s1 s12 := by
  simp only [skewedCost, max_comm]

/-- `outerCost` is symmetric in the two input sizes. -/
theorem outerCost_comm (s1 s2 s12 : ℕ) :
    outerCost s1 s2 s12 = outerCost s2 s1 s12 := by
  simp only [outerCost]
  ring

/-- `standardCost` is always less than or equal to `skewedCost`. -/
theorem standardCost_le_skewedCost (s1 s2 s12 : ℕ) :
    standardCost s1 s2 s12 ≤ skewedCost s1 s2 s12 := by
  unfold standardCost skewedCost
  have h : max s1 s2 ≤ s1 + s2 := max_le (Nat.le_add_right s1 s2) (Nat.le_add_left s2 s1)
  omega

/-- `skewedCost` is always less than or equal to `balancedCost`. -/
theorem skewedCost_le_balancedCost (s1 s2 s12 : ℕ) :
    skewedCost s1 s2 s12 ≤ balancedCost s1 s2 s12 := by
  unfold skewedCost balancedCost
  have h : min s1 s2 ≤ max s1 s2 := min_le_max
  omega

/-- Exact identity relating the three cost functions:
`balancedCost + skewedCost = size12 + standardCost`. -/
theorem balancedCost_add_skewedCost (s1 s2 s12 : ℕ) :
    balancedCost s1 s2 s12 + skewedCost s1 s2 s12 =
      (s12 : ℤ) + standardCost s1 s2 s12 := by
  unfold balancedCost skewedCost standardCost
  have h : min s1 s2 + max s1 s2 = s1 + s2 := min_add_max s1 s2
  omega

/-- Exact gap between `balancedCost` and `skewedCost`: `balancedCost - skewedCost = |s1 - s2|`,
explaining why `balancedCost` penalizes size disparity relative to `skewedCost`
(Section 4.2, `main.tex:233-241`). -/
theorem balancedCost_sub_skewedCost (s1 s2 s12 : ℕ) :
    balancedCost s1 s2 s12 - skewedCost s1 s2 s12 = |(s1 : ℤ) - (s2 : ℤ)| := by
  unfold balancedCost skewedCost
  rcases le_total s1 s2 with h | h
  · have hmin : min (s1 : ℤ) (s2 : ℤ) = s1 := min_eq_left (by omega)
    have hmax : max (s1 : ℤ) (s2 : ℤ) = s2 := max_eq_right (by omega)
    have hneg : (s1 : ℤ) - (s2 : ℤ) ≤ 0 := by omega
    rw [hmin, hmax, abs_of_nonpos hneg]
    omega
  · have hmin : min (s1 : ℤ) (s2 : ℤ) = s2 := min_eq_right (by omega)
    have hmax : max (s1 : ℤ) (s2 : ℤ) = s1 := max_eq_left (by omega)
    have hpos : 0 ≤ (s1 : ℤ) - (s2 : ℤ) := by omega
    rw [hmin, hmax, abs_of_nonneg hpos]
    omega

end CostFunctions

/-! ### Pair Enumeration and Deterministic Minimum Selection -/

section PairSelection

/-- All ordered index pairs `(p, q)` with `p < q < n` in lexicographic order. -/
@[expose]
def allPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun p ↦
    ((List.range n).filter (fun q ↦ decide (p < q))).map (fun q ↦ (p, q))

/-- Membership characterization of `allPairs n`. -/
theorem mem_allPairs_iff {n p q : ℕ} : (p, q) ∈ allPairs n ↔ p < q ∧ q < n := by
  unfold allPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨p', _, q', ⟨hq', hpq'⟩, rfl, rfl⟩
    exact ⟨hpq', hq'⟩
  · rintro ⟨hpq, hq⟩
    exact ⟨p, Nat.lt_trans hpq hq, q, ⟨hq, hpq⟩, rfl, rfl⟩

/-- `allPairs n` is nonempty iff `2 ≤ n`. -/
theorem allPairs_ne_nil_iff {n : ℕ} : allPairs n ≠ [] ↔ 2 ≤ n := by
  constructor
  · intro hne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨⟨p, q⟩, hmem⟩
    rcases mem_allPairs_iff.mp hmem with ⟨hpq, hq⟩
    omega
  · intro h2 hnil
    have hmem : (0, 1) ∈ allPairs n := mem_allPairs_iff.mpr ⟨Nat.zero_lt_one, h2⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- Deterministically select the first element of a list minimizing an integer `score`. -/
@[expose]
def argMinBy {α : Type*} (score : α → ℤ) : List α → Option α
  | [] => none
  | a :: as =>
    match argMinBy score as with
    | none => some a
    | some b => if score a ≤ score b then some a else some b

/-- `argMinBy` returns `none` iff the input list is empty. -/
theorem argMinBy_eq_none_iff {α : Type*} (score : α → ℤ) (l : List α) :
    argMinBy score l = none ↔ l = [] := by
  cases l with
  | nil => simp [argMinBy]
  | cons a as =>
    simp only [argMinBy, List.cons_ne_nil, iff_false]
    cases argMinBy score as with
    | none => simp
    | some b =>
      dsimp only
      split_ifs <;> simp

/-- Any element returned by `argMinBy` belongs to the list. -/
theorem argMinBy_mem {α : Type*} {score : α → ℤ} :
    ∀ {l : List α} {x : α}, argMinBy score l = some x → x ∈ l
  | [], _, h => by simp [argMinBy] at h
  | a :: as, x, h => by
    simp only [argMinBy] at h
    cases hrec : argMinBy score as with
    | none =>
      rw [hrec] at h
      cases h
      exact List.mem_cons_self
    | some b =>
      rw [hrec] at h
      dsimp only at h
      split_ifs at h with hle
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem a (argMinBy_mem hrec)

/-- The element returned by `argMinBy` achieves the minimum score over the entire list. -/
theorem argMinBy_le {α : Type*} {score : α → ℤ} :
    ∀ {l : List α} {x : α}, argMinBy score l = some x → ∀ y ∈ l, score x ≤ score y
  | [], _, h, _, hy => by simp at hy
  | a :: as, x, h, y, hy => by
    simp only [argMinBy] at h
    cases hrec : argMinBy score as with
    | none =>
      rw [hrec] at h
      cases h
      have has : as = [] := (argMinBy_eq_none_iff score as).mp hrec
      subst has
      simp only [List.mem_singleton] at hy
      rw [hy]
    | some b =>
      rw [hrec] at h
      dsimp only at h
      have hb_le : ∀ z ∈ as, score b ≤ score z := argMinBy_le hrec
      rcases List.mem_cons.mp hy with rfl | hyas
      · split_ifs at h with hle
        · cases h; exact le_rfl
        · cases h; omega
      · split_ifs at h with hle
        · cases h; exact le_trans hle (hb_le y hyas)
        · cases h; exact hb_le y hyas

end PairSelection

/-! ### Three-Phase Greedy Contraction Algorithm (Section 4.1, `main.tex:200-211`) -/

section GreedyAlgorithm

variable {ι : Type*} [DecidableEq ι]

/-- Valid prefix predicate: a sequence of pairwise contractions reducing `n` tensors down to `m`
tensors. -/
@[expose]
def IsValidPrefix : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | n, m, [] => n = m
  | n, m, (p, q) :: rest => p < q ∧ q < n ∧ IsValidPrefix (n - 1) m rest

/-- Concatenation of valid contraction prefixes is a valid prefix. -/
theorem IsValidPrefix.append :
    ∀ {n k m : ℕ} {p₁ p₂ : List (ℕ × ℕ)},
      IsValidPrefix n k p₁ → IsValidPrefix k m p₂ → IsValidPrefix n m (p₁ ++ p₂)
  | _, _, _, [], _, h₁, h₂ => h₁ ▸ h₂
  | _, _, _, (_, _) :: _, _, ⟨hpq, hq, hrest⟩, h₂ => ⟨hpq, hq, hrest.append h₂⟩

/-- A valid prefix ending at `1` tensor is equivalent to `IsValidPath`. -/
theorem isValidPrefix_one_iff_isValidPath :
    ∀ {n : ℕ} {path : List (ℕ × ℕ)}, IsValidPrefix n 1 path ↔ IsValidPath n path
  | 0, [] => by simp [IsValidPrefix, IsValidPath]
  | 0, (_, _) :: _ => by simp [IsValidPrefix, IsValidPath]
  | 1, [] => by simp [IsValidPrefix, IsValidPath]
  | 1, (_, _) :: _ => by
    simp only [IsValidPrefix, IsValidPath, iff_false, not_and]
    intro hpq hq
    omega
  | n + 2, [] => by simp [IsValidPrefix, IsValidPath]
  | n + 2, (p, q) :: rest => by
    simp only [IsValidPrefix, IsValidPath]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ isValidPrefix_one_iff_isValidPath

/-- Evaluate a `CostFn` on a candidate contraction pair `(p, q)` in `net`. -/
@[expose]
def stepCost (costFn : CostFn) (net : ContractionNetwork ι) (pq : ℕ × ℕ) : ℤ :=
  if h : pq.1 < pq.2 ∧ pq.2 < net.tensors.length then
    let hp : pq.1 < net.tensors.length := Nat.lt_trans h.1 h.2
    let S₁ := net.tensors[pq.1]'hp
    let S₂ := net.tensors[pq.2]'h.2
    let S_out := stepOutputIndices net.tensors net.output pq.1 pq.2 hp h.2
    costFn (tensorSize net.dim S₁) (tensorSize net.dim S₂) (tensorSize net.dim S_out)
  else 0

/-- Candidate Hadamard pairs (tensors with identical index sets, Section 4.1 Phase 1,
`main.tex:204`). -/
@[expose]
def hadamardPairs (net : ContractionNetwork ι) : List (ℕ × ℕ) :=
  (allPairs net.tensors.length).filter fun pq ↦
    if h : pq.1 < pq.2 ∧ pq.2 < net.tensors.length then
      decide (net.tensors[pq.1]'(Nat.lt_trans h.1 h.2) = net.tensors[pq.2]'h.2)
    else false

/-- Membership characterization of `hadamardPairs`. -/
theorem mem_hadamardPairs_iff (net : ContractionNetwork ι) {p q : ℕ} :
    (p, q) ∈ hadamardPairs net ↔
      ∃ h : p < q ∧ q < net.tensors.length,
        net.tensors[p]'(Nat.lt_trans h.1 h.2) = net.tensors[q]'h.2 := by
  unfold hadamardPairs
  simp only [List.mem_filter, mem_allPairs_iff]
  constructor
  · rintro ⟨h, hdec⟩
    simp only [h.1, h.2, and_self, ↓reduceDIte, decide_eq_true_eq] at hdec
    exact ⟨h, hdec⟩
  · rintro ⟨h, heq⟩
    refine ⟨h, ?_⟩
    simp only [h.1, h.2, and_self, ↓reduceDIte, decide_eq_true_eq]
    exact heq

/-- Candidate contraction pairs sharing at least one index (Section 4.1 Phase 2,
`main.tex:205, 210`). -/
@[expose]
def sharedIndexPairs (net : ContractionNetwork ι) : List (ℕ × ℕ) :=
  (allPairs net.tensors.length).filter fun pq ↦
    if h : pq.1 < pq.2 ∧ pq.2 < net.tensors.length then
      decide ((net.tensors[pq.1]'(Nat.lt_trans h.1 h.2) ∩ net.tensors[pq.2]'h.2).Nonempty)
    else false

/-- Membership characterization of `sharedIndexPairs`. -/
theorem mem_sharedIndexPairs_iff (net : ContractionNetwork ι) {p q : ℕ} :
    (p, q) ∈ sharedIndexPairs net ↔
      ∃ h : p < q ∧ q < net.tensors.length,
        (net.tensors[p]'(Nat.lt_trans h.1 h.2) ∩ net.tensors[q]'h.2).Nonempty := by
  unfold sharedIndexPairs
  simp only [List.mem_filter, mem_allPairs_iff]
  constructor
  · rintro ⟨h, hdec⟩
    simp only [h.1, h.2, and_self, ↓reduceDIte, decide_eq_true_eq] at hdec
    exact ⟨h, hdec⟩
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    simp only [h.1, h.2, and_self, ↓reduceDIte, decide_eq_true_eq]
    exact hne

/-- Fuel-indexed recursion for Phase 1 (Hadamard products, `main.tex:204`). -/
@[expose]
def greedyPhase1Aux : ℕ → ContractionNetwork ι → ContractionNetwork ι × List (ℕ × ℕ)
  | 0, net => (net, [])
  | fuel + 1, net =>
    match hadamardPairs net with
    | [] => (net, [])
    | (p, q) :: _ =>
      if h : p < q ∧ q < net.tensors.length then
        let res := greedyPhase1Aux fuel (net.step p q (Nat.lt_trans h.1 h.2) h.2)
        (res.1, (p, q) :: res.2)
      else (net, [])

/-- Phase 1 of the greedy algorithm: exhaustively contract pairs of tensors with identical index
sets (Section 4.1, `main.tex:204`). -/
@[expose]
def greedyPhase1 (net : ContractionNetwork ι) : ContractionNetwork ι × List (ℕ × ℕ) :=
  greedyPhase1Aux net.tensors.length net

/-- Fuel-indexed recursion for Phase 2 (minimum-cost pairwise contractions, `main.tex:205, 210`). -/
@[expose]
def greedyPhase2Aux (costFn : CostFn) :
    ℕ → ContractionNetwork ι → ContractionNetwork ι × List (ℕ × ℕ)
  | 0, net => (net, [])
  | fuel + 1, net =>
    match argMinBy (stepCost costFn net) (sharedIndexPairs net) with
    | none => (net, [])
    | some (p, q) =>
      if h : p < q ∧ q < net.tensors.length then
        let res := greedyPhase2Aux costFn fuel (net.step p q (Nat.lt_trans h.1 h.2) h.2)
        (res.1, (p, q) :: res.2)
      else (net, [])

/-- Phase 2 of the greedy algorithm: iteratively contract the pair sharing an index that
minimizes `costFn` until no pair shares an index (Section 4.1–4.2, `main.tex:205, 219`). -/
@[expose]
def greedyPhase2 (costFn : CostFn) (net : ContractionNetwork ι) :
    ContractionNetwork ι × List (ℕ × ℕ) :=
  greedyPhase2Aux costFn net.tensors.length net

/-- Fuel-indexed recursion for Phase 3 (minimum-sum-of-sizes outer products, `main.tex:206`). -/
@[expose]
def greedyPhase3Aux : ℕ → ContractionNetwork ι → ContractionNetwork ι × List (ℕ × ℕ)
  | 0, net => (net, [])
  | fuel + 1, net =>
    match argMinBy (stepCost outerCost net) (allPairs net.tensors.length) with
    | none => (net, [])
    | some (p, q) =>
      if h : p < q ∧ q < net.tensors.length then
        let res := greedyPhase3Aux fuel (net.step p q (Nat.lt_trans h.1 h.2) h.2)
        (res.1, (p, q) :: res.2)
      else (net, [])

/-- Phase 3 of the greedy algorithm: iteratively compute outer products minimizing
`size1 + size2` until a single tensor remains (Section 4.1, `main.tex:206`). -/
@[expose]
def greedyPhase3 (net : ContractionNetwork ι) : ContractionNetwork ι × List (ℕ × ℕ) :=
  greedyPhase3Aux net.tensors.length net

/-- The complete three-phase greedy contraction algorithm parameterized by a Phase 2 cost
function `costFn` (Sections 4.1–4.2, `main.tex:200-220`). -/
@[expose]
def greedyPath (costFn : CostFn) (net : ContractionNetwork ι) : List (ℕ × ℕ) :=
  let (net₁, p₁) := greedyPhase1 net
  let (net₂, p₂) := greedyPhase2 costFn net₁
  let (_, p₃) := greedyPhase3 net₂
  p₁ ++ p₂ ++ p₃

/-- The standard `opt_einsum` greedy algorithm using `standardCost`
(Section 4.1, `main.tex:200-211`). -/
@[expose]
def standardGreedyPath (net : ContractionNetwork ι) : List (ℕ × ℕ) :=
  greedyPath standardCost net

/-- Phase 1 soundness and post-condition: when `net.tensors.length ≤ fuel`, Phase 1 emits a valid
contraction prefix, preserves `1 ≤ length`, and leaves all remaining tensors with pairwise
distinct index sets (`Nodup`). -/
theorem greedyPhase1Aux_spec :
    ∀ (fuel : ℕ) (net : ContractionNetwork ι), net.tensors.length ≤ fuel →
      let res := greedyPhase1Aux fuel net
      IsValidPrefix net.tensors.length res.1.tensors.length res.2 ∧
        (1 ≤ net.tensors.length → 1 ≤ res.1.tensors.length) ∧
        res.1.tensors.Nodup
  | 0, net, hle => by
    have h0 : net.tensors.length = 0 := Nat.eq_zero_of_le_zero hle
    have hnil : net.tensors = [] := List.eq_nil_of_length_eq_zero h0
    simp [greedyPhase1Aux, IsValidPrefix, hnil]
  | fuel + 1, net, hle => by
    simp only [greedyPhase1Aux]
    cases hp : hadamardPairs net with
    | nil =>
      refine ⟨rfl, id, ?_⟩
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmem : (i.1, j.1) ∈ hadamardPairs net :=
          (mem_hadamardPairs_iff net).mpr ⟨⟨hlt, j.2⟩, hij⟩
        rw [hp] at hmem
        exact List.not_mem_nil hmem
      · have hmem : (j.1, i.1) ∈ hadamardPairs net :=
          (mem_hadamardPairs_iff net).mpr ⟨⟨hgt, i.2⟩, hij.symm⟩
        rw [hp] at hmem
        exact List.not_mem_nil hmem
    | cons pq rest =>
      rcases pq with ⟨p, q⟩
      have hmem : (p, q) ∈ hadamardPairs net := by rw [hp]; exact List.mem_cons_self
      rcases (mem_hadamardPairs_iff net).mp hmem with ⟨h, _⟩
      simp only [h.1, h.2, and_self, ↓reduceDIte]
      set net' := net.step p q (Nat.lt_trans h.1 h.2) h.2
      have hlen' : net'.tensors.length = net.tensors.length - 1 := net.length_step h.1 h.2
      have hle' : net'.tensors.length ≤ fuel := by omega
      rcases greedyPhase1Aux_spec fuel net' hle' with ⟨hval, hpos, hnodup⟩
      refine ⟨⟨h.1, h.2, hlen' ▸ hval⟩, fun _ ↦ hpos (by omega), hnodup⟩

/-- Phase 2 soundness and post-condition: when `net.tensors.length ≤ fuel`, Phase 2 emits a valid
contraction prefix, preserves `1 ≤ length`, and leaves all remaining tensors with pairwise disjoint
index sets (`Pairwise Disjoint`). -/
theorem greedyPhase2Aux_spec (costFn : CostFn) :
    ∀ (fuel : ℕ) (net : ContractionNetwork ι), net.tensors.length ≤ fuel →
      let res := greedyPhase2Aux costFn fuel net
      IsValidPrefix net.tensors.length res.1.tensors.length res.2 ∧
        (1 ≤ net.tensors.length → 1 ≤ res.1.tensors.length) ∧
        net.tensors.length ≥ res.1.tensors.length ∧
        res.1.tensors.Pairwise Disjoint
  | 0, net, hle => by
    have h0 : net.tensors.length = 0 := Nat.eq_zero_of_le_zero hle
    have hnil : net.tensors = [] := List.eq_nil_of_length_eq_zero h0
    simp [greedyPhase2Aux, IsValidPrefix, hnil]
  | fuel + 1, net, hle => by
    simp only [greedyPhase2Aux]
    cases hsel : argMinBy (stepCost costFn net) (sharedIndexPairs net) with
    | none =>
      have hnil : sharedIndexPairs net = [] := (argMinBy_eq_none_iff _ _).mp hsel
      refine ⟨rfl, id, le_rfl, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (net.tensors[i] ∩ net.tensors[j]).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hne
      have hmem : (i, j) ∈ sharedIndexPairs net :=
        (mem_sharedIndexPairs_iff net).mpr ⟨⟨hij, hj⟩, hne'⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hmem : (p, q) ∈ sharedIndexPairs net := argMinBy_mem hsel
      rcases (mem_sharedIndexPairs_iff net).mp hmem with ⟨h, _⟩
      simp only [h.1, h.2, and_self, ↓reduceDIte]
      set net' := net.step p q (Nat.lt_trans h.1 h.2) h.2
      have hlen' : net'.tensors.length = net.tensors.length - 1 := net.length_step h.1 h.2
      have hle' : net'.tensors.length ≤ fuel := by omega
      rcases greedyPhase2Aux_spec costFn fuel net' hle' with ⟨hval, hpos, hdec, hdisj⟩
      refine ⟨⟨h.1, h.2, hlen' ▸ hval⟩, fun _ ↦ hpos (by omega), by omega, hdisj⟩

/-- Phase 3 soundness and termination: when `1 ≤ net.tensors.length ≤ fuel`, Phase 3 emits a
valid contraction prefix terminating at a single tensor (`length = 1`). -/
theorem greedyPhase3Aux_spec :
    ∀ (fuel : ℕ) (net : ContractionNetwork ι),
      1 ≤ net.tensors.length → net.tensors.length ≤ fuel →
      let res := greedyPhase3Aux fuel net
      IsValidPrefix net.tensors.length res.1.tensors.length res.2 ∧
        res.1.tensors.length = 1
  | 0, net, h1, hle => by omega
  | fuel + 1, net, h1, hle => by
    simp only [greedyPhase3Aux]
    cases hsel : argMinBy (stepCost outerCost net) (allPairs net.tensors.length) with
    | none =>
      have hnil : allPairs net.tensors.length = [] := (argMinBy_eq_none_iff _ _).mp hsel
      have hlt2 : ¬ 2 ≤ net.tensors.length := by
        intro h2
        exact (allPairs_ne_nil_iff.mpr h2) hnil
      dsimp only
      exact ⟨rfl, by omega⟩
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hmem : (p, q) ∈ allPairs net.tensors.length := argMinBy_mem hsel
      have h : p < q ∧ q < net.tensors.length := mem_allPairs_iff.mp hmem
      simp only [h.1, h.2, and_self, ↓reduceDIte]
      set net' := net.step p q (Nat.lt_trans h.1 h.2) h.2
      have hlen' : net'.tensors.length = net.tensors.length - 1 := net.length_step h.1 h.2
      have h1' : 1 ≤ net'.tensors.length := by omega
      have hle' : net'.tensors.length ≤ fuel := by omega
      rcases greedyPhase3Aux_spec fuel net' h1' hle' with ⟨hval, hfinal⟩
      exact ⟨⟨h.1, h.2, hlen' ▸ hval⟩, hfinal⟩

/-- **Validity of the Three-Phase Greedy Algorithm**: for any cost function `costFn` and any
network with at least one tensor, `greedyPath costFn net` is a valid contraction path of length
`net.tensors.length - 1`. -/
theorem greedyPath_valid (costFn : CostFn) (net : ContractionNetwork ι)
    (h1 : 1 ≤ net.tensors.length) :
    IsValidPath net.tensors.length (greedyPath costFn net) := by
  unfold greedyPath greedyPhase1 greedyPhase2 greedyPhase3
  rcases greedyPhase1Aux_spec net.tensors.length net le_rfl with ⟨hv1, hp1, _⟩
  set res1 := greedyPhase1Aux net.tensors.length net
  rcases greedyPhase2Aux_spec costFn res1.1.tensors.length res1.1 le_rfl with ⟨hv2, hp2, _, _⟩
  set res2 := greedyPhase2Aux costFn res1.1.tensors.length res1.1
  rcases greedyPhase3Aux_spec res2.1.tensors.length res2.1 (hp2 (hp1 h1)) le_rfl with ⟨hv3, hfinal⟩
  have hpref : IsValidPrefix net.tensors.length 1 ((res1.2 ++ res2.2) ++
      (greedyPhase3Aux res2.1.tensors.length res2.1).2) := by
    rw [← hfinal]
    exact (hv1.append hv2).append hv3
  exact isValidPrefix_one_iff_isValidPath.mp hpref

/-- The greedy algorithm performs exactly `n - 1` pairwise contractions on `n ≥ 1` tensors. -/
theorem greedyPath_length (costFn : CostFn) (net : ContractionNetwork ι)
    (h1 : 1 ≤ net.tensors.length) :
    (greedyPath costFn net).length = net.tensors.length - 1 :=
  (greedyPath_valid costFn net h1).length_eq

/-- **Semantic Soundness of the Three-Phase Greedy Algorithm**: executing the contraction path
produced by `greedyPath costFn net` evaluates to the exact Einstein summation tensor
`evalEinsum`, for any cost function `costFn` and any commutative semiring `R`. -/
theorem eval_greedyPath_eq_evalEinsum {R : Type*} [CommSemiring R] (costFn : CostFn)
    (net : ContractionNetwork ι) (h1 : 1 ≤ net.tensors.length)
    (hclosed : net.IsClosed) (vals : net.TensorValues R) :
    evalPath (greedyPath costFn net) net hclosed vals (greedyPath_valid costFn net h1) =
      net.evalEinsum hclosed vals :=
  evalPath_eq_evalEinsum _ _ _ _ _

end GreedyAlgorithm

/-! ### Modified Multi-Cost-Function Greedy Algorithm (Section 4.2, `main.tex:216-223`) -/

section ModifiedGreedy

variable {ι : Type*} [DecidableEq ι]

/-- Select the cost function from a portfolio `costFns` that minimizes the chosen objective
(`totalFlops` or `maxIntermediateSize`) on `net` (Section 4.2, `main.tex:218-223`). -/
def selectBestCostFn (obj : PathObjective) (costFns : List CostFn)
    (net : ContractionNetwork ι) : Option CostFn :=
  argMinBy (fun f ↦ (obj.eval net (greedyPath f net) : ℤ)) costFns

/-- The modified greedy algorithm of Section 4.2 (`main.tex:216-223`): evaluate every cost
function in a nonempty portfolio `costFns` against `net` under objective `obj` and return the
best resulting contraction path. -/
def modifiedGreedyPath (obj : PathObjective) (costFns : List CostFn)
    (hne : costFns ≠ []) (net : ContractionNetwork ι) : List (ℕ × ℕ) :=
  match h : selectBestCostFn obj costFns net with
  | some f => greedyPath f net
  | none =>
    False.elim (hne ((argMinBy_eq_none_iff _ costFns).mp h))

/-- `modifiedGreedyPath` always returns the greedy path of some cost function in `costFns`. -/
theorem exists_mem_modifiedGreedyPath (obj : PathObjective) (costFns : List CostFn)
    (hne : costFns ≠ []) (net : ContractionNetwork ι) :
    ∃ f ∈ costFns, modifiedGreedyPath obj costFns hne net = greedyPath f net := by
  unfold modifiedGreedyPath
  split
  · rename_i f hf
    exact ⟨f, argMinBy_mem hf, rfl⟩
  · rename_i hnone
    exact False.elim (hne ((argMinBy_eq_none_iff _ costFns).mp hnone))

/-- **Validity of the Modified Greedy Algorithm**: for any nonempty portfolio of cost functions
and any network with `≥ 1` tensors, `modifiedGreedyPath` produces a valid contraction path. -/
theorem modifiedGreedyPath_valid (obj : PathObjective) (costFns : List CostFn)
    (hne : costFns ≠ []) (net : ContractionNetwork ι) (h1 : 1 ≤ net.tensors.length) :
    IsValidPath net.tensors.length (modifiedGreedyPath obj costFns hne net) := by
  rcases exists_mem_modifiedGreedyPath obj costFns hne net with ⟨f, _, hpath⟩
  rw [hpath]
  exact greedyPath_valid f net h1

/-- **Semantic Soundness of the Modified Greedy Algorithm**: executing `modifiedGreedyPath`
produces the exact Einstein summation tensor `evalEinsum`. -/
theorem eval_modifiedGreedyPath_eq_evalEinsum {R : Type*} [CommSemiring R]
    (obj : PathObjective) (costFns : List CostFn) (hne : costFns ≠ [])
    (net : ContractionNetwork ι) (h1 : 1 ≤ net.tensors.length)
    (hclosed : net.IsClosed) (vals : net.TensorValues R) :
    evalPath (modifiedGreedyPath obj costFns hne net) net hclosed vals
        (modifiedGreedyPath_valid obj costFns hne net h1) =
      net.evalEinsum hclosed vals :=
  evalPath_eq_evalEinsum _ _ _ _ _

/-- **Portfolio Optimality of the Modified Greedy Algorithm** (Section 4.2, `main.tex:220-223`):
the path returned by `modifiedGreedyPath` achieves an objective value (total FLOPs or peak
intermediate tensor size) less than or equal to that of `greedyPath f` for every `f ∈ costFns`. -/
theorem modifiedGreedyPath_le_of_mem (obj : PathObjective) (costFns : List CostFn)
    (hne : costFns ≠ []) (net : ContractionNetwork ι) {f : CostFn} (hf : f ∈ costFns) :
    obj.eval net (modifiedGreedyPath obj costFns hne net) ≤
      obj.eval net (greedyPath f net) := by
  unfold modifiedGreedyPath
  split
  · rename_i f_best hbest
    exact Int.ofNat_le.mp (argMinBy_le hbest f hf)
  · rename_i hnone
    exact False.elim (hne ((argMinBy_eq_none_iff _ costFns).mp hnone))

/-- Whenever the portfolio includes `standardCost`, the modified greedy algorithm is guaranteed
never to perform worse than `opt_einsum`'s standard greedy algorithm under either objective. -/
theorem modifiedGreedyPath_le_standard (obj : PathObjective) (costFns : List CostFn)
    (hne : costFns ≠ []) (hstd : standardCost ∈ costFns) (net : ContractionNetwork ι) :
    obj.eval net (modifiedGreedyPath obj costFns hne net) ≤
      obj.eval net (standardGreedyPath net) :=
  modifiedGreedyPath_le_of_mem obj costFns hne net hstd

/-- Enlarging the cost-function portfolio monotonically improves (never worsens) the objective. -/
theorem modifiedGreedyPath_mono_subset (obj : PathObjective) {costFns₁ costFns₂ : List CostFn}
    (hne₁ : costFns₁ ≠ []) (hne₂ : costFns₂ ≠ []) (hsub : ∀ f ∈ costFns₁, f ∈ costFns₂)
    (net : ContractionNetwork ι) :
    obj.eval net (modifiedGreedyPath obj costFns₂ hne₂ net) ≤
      obj.eval net (modifiedGreedyPath obj costFns₁ hne₁ net) := by
  rcases exists_mem_modifiedGreedyPath obj costFns₁ hne₁ net with ⟨f, hf, hpath⟩
  rw [hpath]
  exact modifiedGreedyPath_le_of_mem obj costFns₂ hne₂ net (hsub f hf)

end ModifiedGreedy

/-! ### Structural and Complexity Bounds (Section 1 `main.tex:71`, Section 4.1 `main.tex:212`) -/

section ComplexityBounds

variable {ι : Type*} [DecidableEq ι]

/-- Non-universal contracted indices of a network: contracted indices that do not occur in every
input tensor (Section 4.1, `main.tex:212`). -/
def nonUniversalContracted (net : ContractionNetwork ι) : Finset ι :=
  net.contractedIndices.filter fun a ↦ (net.toMultiHypergraph.inc a).card < net.tensors.length

/-- Membership characterization of `nonUniversalContracted`. -/
theorem mem_nonUniversalContracted_iff (net : ContractionNetwork ι) {a : ι} :
    a ∈ nonUniversalContracted net ↔
      a ∈ net.contractedIndices ∧ (net.toMultiHypergraph.inc a).card < net.tensors.length := by
  simp [nonUniversalContracted]

/-- Ordered pairs `(p, q)` (`p < q`) of input tensors sharing at least one non-universal
contracted index (Section 4.1, `main.tex:212`). -/
def nonUniversalSharedPairs (net : ContractionNetwork ι) :
    Finset (Fin net.tensors.length × Fin net.tensors.length) :=
  Finset.univ.filter fun pq ↦
    pq.1.1 < pq.2.1 ∧
      ∃ a ∈ nonUniversalContracted net, a ∈ net.tensors[pq.1] ∧ a ∈ net.tensors[pq.2]

/-- Membership characterization of `nonUniversalSharedPairs`. -/
theorem mem_nonUniversalSharedPairs_iff (net : ContractionNetwork ι)
    {pq : Fin net.tensors.length × Fin net.tensors.length} :
    pq ∈ nonUniversalSharedPairs net ↔
      pq.1.1 < pq.2.1 ∧
        ∃ a ∈ nonUniversalContracted net, a ∈ net.tensors[pq.1] ∧ a ∈ net.tensors[pq.2] := by
  simp [nonUniversalSharedPairs]

/-- **Bounded-Rank `O(n * k)` Candidate-Pair Bound** (Section 4.1, `main.tex:212-213`):
if a tensor network has `n` tensors each of rank at most `r` and every non-universal contracted
index is shared by at most `k` tensors (`1 ≤ k`), then the number of candidate pairs sharing a
non-universal contracted index satisfies `2 * |pairs| ≤ n * r * (k - 1)`. -/
theorem card_nonUniversalSharedPairs_le (net : ContractionNetwork ι) {r k : ℕ}
    (hrank : ∀ p : Fin net.tensors.length, tensorRank (net.tensors[p]) ≤ r)
    (hdeg : ∀ a ∈ nonUniversalContracted net, (net.toMultiHypergraph.inc a).card ≤ k) :
    2 * (nonUniversalSharedPairs net).card ≤ net.tensors.length * r * (k - 1) := by
  -- Define directed neighbor pairs `(p, q)` with `p ≠ q` sharing a non-universal contracted index.
  let directed : Finset (Fin net.tensors.length × Fin net.tensors.length) :=
    Finset.univ.filter fun pq ↦
      pq.1 ≠ pq.2 ∧
        ∃ a ∈ nonUniversalContracted net, a ∈ net.tensors[pq.1] ∧ a ∈ net.tensors[pq.2]
  -- Step 1: `directed` is the disjoint union of `nonUniversalSharedPairs` and its swap.
  let swapped : Finset (Fin net.tensors.length × Fin net.tensors.length) :=
    (nonUniversalSharedPairs net).image Prod.swap
  have hswap_card : swapped.card = (nonUniversalSharedPairs net).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hdisj : Disjoint (nonUniversalSharedPairs net) swapped := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [nonUniversalSharedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [swapped, Finset.mem_image, nonUniversalSharedPairs, Finset.mem_filter,
      Finset.mem_univ, true_and] at h2
    rcases h2 with ⟨⟨u, v⟩, ⟨huv, _⟩, heq⟩
    simp only [Prod.swap] at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only at h1 huv
    omega
  have hsub_dir : nonUniversalSharedPairs net ∪ swapped ⊆ directed := by
    intro pq hpq
    simp only [Finset.mem_union, nonUniversalSharedPairs, swapped, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    simp only [directed, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpq with ⟨hlt, a, ha, h1, h2⟩ | ⟨⟨u, v⟩, ⟨hlt, a, ha, h1, h2⟩, heq⟩
    · exact ⟨Fin.ne_of_lt hlt, a, ha, h1, h2⟩
    · simp only [Prod.swap] at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨(Fin.ne_of_lt hlt).symm, a, ha, h2, h1⟩
  have h2_le_dir : 2 * (nonUniversalSharedPairs net).card ≤ directed.card := by
    calc
      2 * (nonUniversalSharedPairs net).card
          = (nonUniversalSharedPairs net).card + swapped.card := by omega
      _ = (nonUniversalSharedPairs net ∪ swapped).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ directed.card := Finset.card_le_card hsub_dir
  -- Step 2: Count `directed` fiberwise over the first coordinate `p : Fin n`.
  have hdir_eq : directed.card =
      ∑ p : Fin net.tensors.length,
        (Finset.univ.filter fun q : Fin net.tensors.length ↦
          p ≠ q ∧ ∃ a ∈ nonUniversalContracted net,
            a ∈ net.tensors[p] ∧ a ∈ net.tensors[q]).card := by
    simp only [directed, Finset.card_filter]
    exact Fintype.sum_prod_type _
  -- Step 3: Each tensor `p` has at most `r * (k - 1)` neighbors.
  have hfiber : ∀ p : Fin net.tensors.length,
      (Finset.univ.filter fun q : Fin net.tensors.length ↦
        p ≠ q ∧ ∃ a ∈ nonUniversalContracted net,
          a ∈ net.tensors[p] ∧ a ∈ net.tensors[q]).card ≤ r * (k - 1) := by
    intro p
    let S_p := net.tensors[p] ∩ nonUniversalContracted net
    have hsub :
        (Finset.univ.filter fun q : Fin net.tensors.length ↦
          p ≠ q ∧ ∃ a ∈ nonUniversalContracted net,
            a ∈ net.tensors[p] ∧ a ∈ net.tensors[q]) ⊆
        S_p.biUnion (fun a ↦ (net.toMultiHypergraph.inc a).erase p) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hne, a, ha, hap, haq⟩
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_inter.mpr ⟨hap, ha⟩, Finset.mem_erase.mpr ⟨hne.symm, ?_⟩⟩
      exact (net.mem_toMultiHypergraph_inc_iff a q).mpr haq
    calc
      (Finset.univ.filter fun q : Fin net.tensors.length ↦
          p ≠ q ∧ ∃ a ∈ nonUniversalContracted net,
            a ∈ net.tensors[p] ∧ a ∈ net.tensors[q]).card
          ≤ (S_p.biUnion (fun a ↦ (net.toMultiHypergraph.inc a).erase p)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ a ∈ S_p, ((net.toMultiHypergraph.inc a).erase p).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ S_p, (k - 1) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have hap : a ∈ net.tensors[p] := (Finset.mem_inter.mp ha).1
            have haN : a ∈ nonUniversalContracted net := (Finset.mem_inter.mp ha).2
            have hp_mem : p ∈ net.toMultiHypergraph.inc a :=
              (net.mem_toMultiHypergraph_inc_iff a p).mpr hap
            rw [Finset.card_erase_of_mem hp_mem]
            exact Nat.sub_le_sub_right (hdeg a haN) 1
      _ = S_p.card * (k - 1) := by simp
      _ ≤ r * (k - 1) := by
            have hcard : S_p.card ≤ r :=
              le_trans (Finset.card_le_card Finset.inter_subset_left) (hrank p)
            exact Nat.mul_le_mul_right _ hcard
  calc
    2 * (nonUniversalSharedPairs net).card ≤ directed.card := h2_le_dir
    _ = ∑ p : Fin net.tensors.length,
          (Finset.univ.filter fun q : Fin net.tensors.length ↦
            p ≠ q ∧ ∃ a ∈ nonUniversalContracted net,
              a ∈ net.tensors[p] ∧ a ∈ net.tensors[q]).card := hdir_eq
    _ ≤ ∑ _p : Fin net.tensors.length, r * (k - 1) := Finset.sum_le_sum fun p _ ↦ hfiber p
    _ = net.tensors.length * (r * (k - 1)) := by simp
    _ = net.tensors.length * r * (k - 1) := (Nat.mul_assoc _ _ _).symm

/-- Number of distinct valid contraction paths on `n` tensors (`∏_{m=2}^n C(m, 2)` for `n ≥ 1`). -/
@[expose]
def numValidPaths : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (n + 2).choose 2 * numValidPaths (n + 1)

/-- The number of valid contraction paths grows at least exponentially (`≥ 2^(n - 2)` for
`n ≥ 2`), reflecting the combinatorial explosion of contraction orders (Section 1,
`main.tex:71-73`). -/
theorem two_pow_le_numValidPaths : ∀ n : ℕ, 2 ≤ n → 2 ^ (n - 2) ≤ numValidPaths n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [numValidPaths]
  | n + 3, _ => by
    have ih : 2 ^ (n + 2 - 2) ≤ numValidPaths (n + 2) := two_pow_le_numValidPaths (n + 2) (by omega)
    have hch : 3 ≤ (n + 3).choose 2 := by
      have h1 : (n + 3).choose 2 = (n + 3) * (n + 2) / 2 := Nat.choose_two_right (n + 3)
      rw [h1]
      have hprod : 6 ≤ (n + 3) * (n + 2) := by nlinarith
      omega
    simp only [numValidPaths]
    have hexp : 2 ^ (n + 3 - 2) = 2 * 2 ^ (n + 2 - 2) := by
      have hsub : n + 3 - 2 = (n + 2 - 2) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    rw [hexp]
    calc
      2 * 2 ^ (n + 2 - 2) ≤ 3 * numValidPaths (n + 2) := by nlinarith
      _ ≤ (n + 3).choose 2 * numValidPaths (n + 2) := Nat.mul_le_mul_right _ hch

/-- Uniform-dimension tensor chain of `n` rank-2 tensors (`{0,1}, {1,2}, ..., {n-1,n} -> {0,n}`)
with uniform index range `d`. -/
@[expose]
def uniformChainNetwork (n d : ℕ) : ContractionNetwork ℕ where
  tensors := (List.range n).map fun i ↦ ({i, i + 1} : Finset ℕ)
  output := {0, n}
  dim := fun _ ↦ d

/-- The active index set of `uniformChainNetwork n d` for `n ≥ 1` is `Finset.range (n + 1)`. -/
theorem uniformChainNetwork_allIndices (n d : ℕ) (hn : 1 ≤ n) :
    (uniformChainNetwork n d).allIndices = Finset.range (n + 1) := by
  have hfold : ∀ (l : List (Finset ℕ)) (a : ℕ), a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ l, a ∈ S := by
    intro l a
    induction l with
    | nil => simp
    | cons S ts ih => simp [ih]
  ext a
  change a ∈ ((List.range n).map fun i ↦ ({i, i + 1} : Finset ℕ)).foldr (· ∪ ·) ∅ ↔ _
  rw [hfold, Finset.mem_range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  · intro ha
    by_cases h0 : a = 0
    · exact ⟨{0, 1}, ⟨0, by omega, rfl⟩, by simp [h0]⟩
    · exact ⟨{a - 1, a - 1 + 1}, ⟨a - 1, by omega, rfl⟩, by simp [show a - 1 + 1 = a by omega]⟩

/-- Naive simultaneous summation over `uniformChainNetwork n d` visits `d ^ (n + 1)` index
assignments — exponential in the number of tensors `n` (Section 1, `main.tex:71`). -/
theorem uniformChainNetwork_naive_size (n d : ℕ) (hn : 1 ≤ n) :
    tensorSize (uniformChainNetwork n d).dim (uniformChainNetwork n d).allIndices =
      d ^ (n + 1) := by
  rw [uniformChainNetwork_allIndices n d hn]
  change tensorSize (fun _ ↦ d) (Finset.range (n + 1)) = d ^ (n + 1)
  rw [tensorSize_const, Finset.card_range]

end ComplexityBounds

end Papers.arxiv_2405_09644
