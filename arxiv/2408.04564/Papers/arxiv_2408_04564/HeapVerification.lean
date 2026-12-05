module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2408_04564.JohnsonHeap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# Two-Level Heap Ideal-Membership Verification Without Product Construction

This module formalizes Section 4.3 of James Harold Davenport, *First steps towards Computational
Polynomials in Lean* (`arXiv:2408.04564`, `main.tex`).

## Main definitions

- `ProductHeap` and `MasterHeap`: two-level heap hierarchy storing unevaluated products
  `f_i * λ_i` inside inner heaps `H_i` and active inner heaps inside a master heap `H`
  (§4.3, `main.tex:218-220`).
- `twoLevelSumWithCost`: computes `∑ i, f_i * λ_i` without materializing any intermediate product
  `f_i * λ_i` (§4.3, `main.tex:217-220`).
- `verifyZeroFormWithCost` and `verifyZeroFormMinHeapWithCost`: zero-output verifiers checking
  `0 = (-1) * f + ∑ i, f_i * λ_i` via leading-term max-heaps (`main.tex:222`) and trailing-term
  min-heaps (`main.tex:223`), terminating on the first nonzero coefficient with `0` output terms.

## Main results

- `twoLevelSumWithCost_spec`: semantic correctness (`∑ i, f_i * λ_i`), space bounds
  (`≤ N` master entries and `≤ ∑ #f_i` inner entries), and exact two-level comparison bound
  `∑ i, #λ_i * #f_i * (log N + log #f_i)` with no `log #λ_i` term (§4.3, `main.tex:218-220`).
- `verifyZeroFormWithCost_spec`, `verifyZeroFormMinHeapWithCost_spec`,
  `ideal_mem_of_verifyZeroForm`, and `ideal_mem_of_verifyZeroFormMinHeap`: sound and complete
  ideal-membership verification into `Ideal.span` without constructing any product or output
  polynomial (§4.3, `main.tex:222-223`).
-/

public section

namespace Papers.arxiv_2408_04564

section TwoLevelVerification

variable {σ R κ : Type*} [LinearOrder κ]

/-- A non-empty inner Johnson heap `H_i` representing an unevaluated product `f_i * λ_i`
(§4.3, `main.tex:218`). -/
structure ProductHeap (key : (σ →₀ ℕ) → κ) where
  /-- Backing binary max-heap of `JohnsonEntry` streams. -/
  heap : BinaryMaxHeap (entryKey (R := R) key)
  /-- Non-emptiness proof guaranteeing an active root monomial. -/
  nonempty : 0 < heap.size

/-- Root sort key of a non-empty inner product heap `H_i`. -/
noncomputable def ProductHeap.rootKey {key : (σ →₀ ℕ) → κ} (ph : ProductHeap (R := R) key) : κ :=
  key (ph.heap.data[0]'ph.nonempty).curDeg

/-- Master binary max-heap `H` whose elements are active inner product heaps `H_i`, ordered by
each inner heap's leading monomial (§4.3, `main.tex:218`). -/
abbrev MasterHeap (key : (σ →₀ ℕ) → κ) (R : Type*) :=
  BinaryMaxHeap (ProductHeap.rootKey (σ := σ) (R := R) (key := key))

/-- Total remaining product pairs across all inner heaps in a master heap. -/
noncomputable def masterRemaining {key : (σ →₀ ℕ) → κ} (mh : MasterHeap key R) : ℕ :=
  (mh.data.toList.map fun ph ↦ heapRemaining ph.heap).sum

/-- Total inner-heap entries stored across all `H_i` in `mh` (space `O(∑ #f_i)`, `main.tex:220`). -/
noncomputable def masterInnerEntries {key : (σ →₀ ℕ) → κ} (mh : MasterHeap key R) : ℕ :=
  (mh.data.toList.map fun ph ↦ ph.heap.size).sum

/-- Semantic multivariate polynomial represented by a two-level master heap. -/
noncomputable def masterToMvPoly [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (mh : MasterHeap key R) : MvPolynomial σ R :=
  (mh.data.toList.map fun ph ↦ heapToMvPoly ph.heap).sum

/-- Sortedness invariant for a two-level master heap: every inner heap has `key`-sorted streams. -/
def MasterSorted (key : (σ →₀ ℕ) → κ) (mh : MasterHeap key R) : Prop :=
  ∀ ph ∈ mh.data.toList, HeapEntriesSorted key ph.heap

/-- Exact per-product comparison budget `∑_i (#f_i #λ_i) (2 log₂ N + 2 log₂ #f_i)` for draining
a two-level master heap of size `≤ N` (§4.3, `main.tex:218`). -/
noncomputable def masterBudget {key : (σ →₀ ℕ) → κ} (N : ℕ) (mh : MasterHeap key R) : ℕ :=
  (mh.data.toList.map fun ph ↦
    heapRemaining ph.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 ph.heap.size)).sum

/-- Extract the maximum-key product pair from a non-empty two-level master heap `H` by stepping
its root inner heap `H_i` and rebalancing `H` in-place (§4.3, `main.tex:218`). -/
noncomputable def popMasterPairWithCost [Mul R] (key : (σ →₀ ℕ) → κ)
    (mh : MasterHeap key R) (hne : 0 < mh.size) :
    ((σ →₀ ℕ) × R) × MasterHeap key R × ℕ :=
  let topPh := mh.data[0]'hne
  let inner := popJohnsonPairWithCost key topPh.heap topPh.nonempty
  if hpos : 0 < inner.2.1.size then
    let rep := mh.replaceMaxWithCost hne ⟨inner.2.1, hpos⟩
    (inner.1, rep.2.1, inner.2.2 + rep.2.2)
  else
    let pop := mh.popMaxWithCost hne
    (inner.1, pop.2.1, inner.2.2 + pop.2.2)

private theorem popMasterPairWithCost_rem_lt [Mul R] {key : (σ →₀ ℕ) → κ}
    (mh : MasterHeap key R) (hne : 0 < mh.size) :
    masterRemaining (popMasterPairWithCost key mh hne).2.1 < masterRemaining mh := by
  dsimp only [popMasterPairWithCost]
  set topPh := mh.data[0]'hne
  set inner := popJohnsonPairWithCost key topPh.heap topPh.nonempty
  have hlt : heapRemaining inner.2.1 < heapRemaining topPh.heap :=
    popJohnsonPairWithCost_rem_lt topPh.heap topPh.nonempty
  by_cases hpos : 0 < inner.2.1.size
  · simp only [hpos, ↓reduceDIte]
    set nextPh : ProductHeap (R := R) key := ⟨inner.2.1, hpos⟩
    have hrem_n : heapRemaining nextPh.heap = heapRemaining inner.2.1 := rfl
    have hrep := mh.replaceMaxWithCost_spec hne nextPh
    have hfst : (mh.replaceMaxWithCost hne nextPh).1 = topPh := mh.replaceMaxWithCost_fst hne nextPh
    have hperm : (nextPh :: mh.data.toList).Perm
        (topPh :: (mh.replaceMaxWithCost hne nextPh).2.1.data.toList) := by
      simpa [hfst] using hrep.2.2.1
    have hsum := list_sum_map_perm
      (fun ph : ProductHeap (R := R) key ↦ heapRemaining ph.heap) hperm
    simp only [List.map_cons, List.sum_cons, hrem_n] at hsum
    change ((mh.replaceMaxWithCost hne nextPh).2.1.data.toList.map
      fun ph ↦ heapRemaining ph.heap).sum <
      (mh.data.toList.map fun ph ↦ heapRemaining ph.heap).sum
    omega
  · simp only [hpos, ↓reduceDIte]
    have h0 : inner.2.1.size = 0 := by omega
    have hrem0 : heapRemaining inner.2.1 = 0 := heapRemaining_eq_zero_of_size_zero inner.2.1 h0
    have hpop := mh.popMaxWithCost_spec hne
    have hfst : (mh.popMaxWithCost hne).1 = topPh := mh.popMaxWithCost_fst hne
    have hperm : mh.data.toList.Perm (topPh :: (mh.popMaxWithCost hne).2.1.data.toList) := by
      simpa [hfst] using hpop.2.2.1
    have hsum := list_sum_map_perm
      (fun ph : ProductHeap (R := R) key ↦ heapRemaining ph.heap) hperm
    simp only [masterRemaining, hsum, List.map_cons, List.sum_cons]
    omega

/-- Specification of one two-level master-heap extraction step: preserves semantics, decreases
remaining pairs by 1, maintains monotonicity and sortedness, and pays at most the drop in
`masterBudget N` (§4.3, `main.tex:218`). -/
theorem popMasterPairWithCost_spec [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    (mh : MasterHeap key R) (hne : 0 < mh.size) (hsort : MasterSorted key mh) :
    let res := popMasterPairWithCost key mh hne
    res.2.1.size ≤ mh.size ∧
    masterRemaining res.2.1 + 1 = masterRemaining mh ∧
    masterToMvPoly mh = MvPolynomial.monomial res.1.1 res.1.2 + masterToMvPoly res.2.1 ∧
    MasterSorted key res.2.1 ∧
    (∀ ph ∈ res.2.1.data.toList, ph.rootKey ≤ key res.1.1) ∧
    (∀ N, mh.size ≤ N → res.2.2 + masterBudget N res.2.1 ≤ masterBudget N mh) := by
  dsimp only [popMasterPairWithCost]
  set topPh := mh.data[0]'hne
  have htop_mem : topPh ∈ mh.data.toList := by
    dsimp only [topPh]; rw [← Array.getElem_toList hne]; exact List.getElem_mem _
  have htop_sort : HeapEntriesSorted key topPh.heap := hsort topPh htop_mem
  have hinner := popJohnsonPairWithCost_spec hadd topPh.heap topPh.nonempty htop_sort
  set inner := popJohnsonPairWithCost key topPh.heap topPh.nonempty
  have hkey_eq : key inner.1.1 = topPh.rootKey := by
    rw [hinner.1]; rfl
  by_cases hpos : 0 < inner.2.1.size
  · simp only [hpos, ↓reduceDIte]
    set nextPh : ProductHeap (R := R) key := ⟨inner.2.1, hpos⟩
    have hrem_n : heapRemaining nextPh.heap = heapRemaining inner.2.1 := rfl
    have hrep := mh.replaceMaxWithCost_spec hne nextPh
    have hfst : (mh.replaceMaxWithCost hne nextPh).1 = topPh := mh.replaceMaxWithCost_fst hne nextPh
    have hperm : (nextPh :: mh.data.toList).Perm
        (topPh :: (mh.replaceMaxWithCost hne nextPh).2.1.data.toList) := by
      simpa [hfst] using hrep.2.2.1
    have hperm_pop := mh.popMaxWithCost_spec hne
    have hfst_pop : (mh.popMaxWithCost hne).1 = topPh := mh.popMaxWithCost_fst hne
    have hperm_mh : mh.data.toList.Perm (topPh :: (mh.popMaxWithCost hne).2.1.data.toList) := by
      simpa [hfst_pop] using hperm_pop.2.2.1
    have hperm_tail : (nextPh :: (mh.popMaxWithCost hne).2.1.data.toList).Perm
        (mh.replaceMaxWithCost hne nextPh).2.1.data.toList := by
      have h1 : (topPh :: nextPh :: (mh.popMaxWithCost hne).2.1.data.toList).Perm
          (nextPh :: mh.data.toList) :=
        (List.Perm.swap nextPh topPh _).trans (List.Perm.cons nextPh hperm_mh.symm)
      exact (List.perm_cons topPh).mp (h1.trans hperm)
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have hsum := list_sum_map_perm
        (fun ph : ProductHeap (R := R) key ↦ heapRemaining ph.heap) hperm
      simp only [List.map_cons, List.sum_cons, hrem_n] at hsum
      have hrem1 : heapRemaining inner.2.1 + 1 = heapRemaining topPh.heap := hinner.2.2.1
      change ((mh.replaceMaxWithCost hne nextPh).2.1.data.toList.map
        fun ph ↦ heapRemaining ph.heap).sum + 1 =
        (mh.data.toList.map fun ph ↦ heapRemaining ph.heap).sum
      omega
    · have hsum_mh := list_sum_map_perm
        (fun ph : ProductHeap (R := R) key ↦ heapToMvPoly ph.heap) hperm_mh
      have hsum_tail := list_sum_map_perm
        (fun ph : ProductHeap (R := R) key ↦ heapToMvPoly ph.heap) hperm_tail
      simp only [masterToMvPoly, hsum_mh, ← hsum_tail, List.map_cons, List.sum_cons]
      have hmv_top : heapToMvPoly topPh.heap =
          MvPolynomial.monomial inner.1.1 inner.1.2 + heapToMvPoly nextPh.heap := hinner.2.2.2.1
      rw [hmv_top]
      ring
    · intro ph hph
      have hmem : ph ∈ nextPh :: mh.data.toList :=
        hperm.symm.subset (List.mem_cons_of_mem topPh hph)
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hph_old
      · exact hinner.2.2.2.2.1
      · exact hsort ph hph_old
    · intro ph hph
      have hmem : ph ∈ nextPh :: mh.data.toList :=
        hperm.symm.subset (List.mem_cons_of_mem topPh hph)
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hph_old
      · have hroot_mem : inner.2.1.data[0]'hpos ∈ inner.2.1.data.toList := by
          rw [← Array.getElem_toList hpos]; exact List.getElem_mem _
        exact hinner.2.2.2.2.2.1 _ hroot_mem
      · rw [hkey_eq]
        simpa [hfst] using hrep.1 ph hph_old
    · intro N hN
      have hsum_mh := list_sum_map_perm (fun ph : ProductHeap (R := R) key ↦
        heapRemaining ph.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 ph.heap.size)) hperm_mh
      have hsum_tail := list_sum_map_perm (fun ph : ProductHeap (R := R) key ↦
        heapRemaining ph.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 ph.heap.size)) hperm_tail
      simp only [masterBudget, hsum_mh, ← hsum_tail, List.map_cons, List.sum_cons]
      have hlog_N : Nat.log 2 mh.size ≤ Nat.log 2 N := Nat.log_mono_right hN
      have hlog_sz : Nat.log 2 nextPh.heap.size ≤ Nat.log 2 topPh.heap.size :=
        Nat.log_mono_right hinner.2.1
      have hcost_in : inner.2.2 ≤ 2 * Nat.log 2 topPh.heap.size := hinner.2.2.2.2.2.2
      have hcost_out : (mh.replaceMaxWithCost hne nextPh).2.2 ≤ 2 * Nat.log 2 N :=
        le_trans hrep.2.2.2 (Nat.mul_le_mul_left 2 hlog_N)
      have hrem1 : heapRemaining topPh.heap = heapRemaining nextPh.heap + 1 :=
        hinner.2.2.1.symm
      have hbud_next :
          heapRemaining nextPh.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 nextPh.heap.size) ≤
          heapRemaining nextPh.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 topPh.heap.size) :=
        Nat.mul_le_mul_left _ (by omega)
      have hbud_top :
          heapRemaining topPh.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 topPh.heap.size) =
          (2 * Nat.log 2 N + 2 * Nat.log 2 topPh.heap.size) +
            heapRemaining nextPh.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 topPh.heap.size) := by
        rw [hrem1]; ring
      omega
  · simp only [hpos, ↓reduceDIte]
    have h0 : inner.2.1.size = 0 := by omega
    have hrem0 : heapRemaining inner.2.1 = 0 := heapRemaining_eq_zero_of_size_zero inner.2.1 h0
    have hmv0 : heapToMvPoly inner.2.1 = 0 := heapToMvPoly_eq_zero_of_size_zero inner.2.1 h0
    have hrem_top : heapRemaining topPh.heap = 1 := by omega
    have hpop := mh.popMaxWithCost_spec hne
    have hfst : (mh.popMaxWithCost hne).1 = topPh := mh.popMaxWithCost_fst hne
    have hperm : mh.data.toList.Perm (topPh :: (mh.popMaxWithCost hne).2.1.data.toList) := by
      simpa [hfst] using hpop.2.2.1
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have hsum := list_sum_map_perm
        (fun ph : ProductHeap (R := R) key ↦ heapRemaining ph.heap) hperm
      simp only [masterRemaining, hsum, List.map_cons, List.sum_cons, hrem_top]
      omega
    · have hsum := list_sum_map_perm
        (fun ph : ProductHeap (R := R) key ↦ heapToMvPoly ph.heap) hperm
      simp only [masterToMvPoly, hsum, List.map_cons, List.sum_cons]
      have hmv_top : heapToMvPoly topPh.heap = MvPolynomial.monomial inner.1.1 inner.1.2 := by
        have h1 := hinner.2.2.2.1; rw [hmv0, add_zero] at h1; exact h1
      rw [hmv_top]
    · intro ph hph
      exact hsort ph (hperm.symm.subset (List.mem_cons_of_mem topPh hph))
    · intro ph hph
      have hph_old : ph ∈ mh.data.toList := hperm.symm.subset (List.mem_cons_of_mem topPh hph)
      rw [hkey_eq]
      simpa [hfst] using hpop.1 ph hph_old
    · intro N hN
      have hsum := list_sum_map_perm (fun ph : ProductHeap (R := R) key ↦
        heapRemaining ph.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 ph.heap.size)) hperm
      simp only [masterBudget, hsum, List.map_cons, List.sum_cons, hrem_top, one_mul]
      have hlog_N : Nat.log 2 mh.size ≤ Nat.log 2 N := Nat.log_mono_right hN
      have hcost_in : inner.2.2 ≤ 2 * Nat.log 2 topPh.heap.size := hinner.2.2.2.2.2.2
      have hcost_out : (mh.popMaxWithCost hne).2.2 ≤ 2 * Nat.log 2 N :=
        le_trans hpop.2.2.2 (Nat.mul_le_mul_left 2 hlog_N)
      omega

/-- Drain all product pairs from a two-level master heap in non-increasing `key` order, returning
`(rawPairs, totalDrainComparisons)`. -/
noncomputable def drainMasterPairsWithCost [Mul R] (key : (σ →₀ ℕ) → κ)
    (mh : MasterHeap key R) : List ((σ →₀ ℕ) × R) × ℕ :=
  if hne : 0 < mh.size then
    let step := popMasterPairWithCost key mh hne
    let tail := drainMasterPairsWithCost key step.2.1
    (step.1 :: tail.1, step.2.2 + tail.2)
  else
    ([], 0)
termination_by masterRemaining mh
decreasing_by exact popMasterPairWithCost_rem_lt mh hne

private theorem masterRemaining_eq_zero_of_size_zero {key : (σ →₀ ℕ) → κ}
    (mh : MasterHeap key R) (h0 : mh.size = 0) :
    masterRemaining mh = 0 := by
  have hnil : mh.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
  simp [masterRemaining, hnil]

private theorem masterToMvPoly_eq_zero_of_size_zero [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (mh : MasterHeap key R) (h0 : mh.size = 0) :
    masterToMvPoly mh = 0 := by
  have hnil : mh.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
  simp [masterToMvPoly, hnil]

private theorem drainMasterPairsWithCost_mem_le [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b)) :
    ∀ (n : ℕ) (mh : MasterHeap key R),
      masterRemaining mh = n → MasterSorted key mh →
      ∀ (k : κ), (∀ ph ∈ mh.data.toList, ph.rootKey ≤ k) →
        ∀ p ∈ (drainMasterPairsWithCost key mh).1, key p.1 ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro mh hn hsort k hk p hp
      rw [drainMasterPairsWithCost] at hp
      by_cases hne : 0 < mh.size
      · simp only [hne, ↓reduceDIte, List.mem_cons] at hp
        have hspec := popMasterPairWithCost_spec hadd mh hne hsort
        have htop_mem : mh.data[0]'hne ∈ mh.data.toList := by
          rw [← Array.getElem_toList hne]; exact List.getElem_mem _
        have htop_le : (mh.data[0]'hne).rootKey ≤ k := hk _ htop_mem
        have hstep_key : key (popMasterPairWithCost key mh hne).1.1 =
            (mh.data[0]'hne).rootKey := by
          dsimp only [popMasterPairWithCost]
          split_ifs <;>
            simp [popJohnsonPairWithCost_spec hadd _ _ (hsort _ htop_mem) |>.1,
              ProductHeap.rootKey]
        rcases hp with rfl | hptail
        · rw [hstep_key]; exact htop_le
        · have hle' : ∀ ph ∈ (popMasterPairWithCost key mh hne).2.1.data.toList,
              ph.rootKey ≤ k := fun ph hph ↦
            le_trans (hspec.2.2.2.2.1 ph hph) (by rw [hstep_key]; exact htop_le)
          exact ih (masterRemaining (popMasterPairWithCost key mh hne).2.1)
            (by omega) _ rfl hspec.2.2.2.1 k hle' p hptail
      · simp only [hne, ↓reduceDIte, List.not_mem_nil] at hp

/-- Specification of `drainMasterPairsWithCost`: exact extraction count, semantic equality with
`masterToMvPoly`, non-increasing `key` order, and exact two-level comparison bound
`masterBudget N mh` (§4.3, `main.tex:218`). -/
theorem drainMasterPairsWithCost_spec [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    (mh : MasterHeap key R) (hsort : MasterSorted key mh) :
    let res := drainMasterPairsWithCost key mh
    res.1.length = masterRemaining mh ∧
    listToMvPoly res.1 = masterToMvPoly mh ∧
    List.Pairwise (fun a b ↦ key b.1 ≤ key a.1) res.1 ∧
    (∀ N, mh.size ≤ N → res.2 ≤ masterBudget N mh) := by
  induction hn : masterRemaining mh using Nat.strong_induction_on generalizing mh with
  | ind n ih =>
      rw [drainMasterPairsWithCost]
      by_cases hne : 0 < mh.size
      · simp only [hne, ↓reduceDIte]
        have hspec := popMasterPairWithCost_spec hadd mh hne hsort
        set step := popMasterPairWithCost key mh hne
        obtain ⟨hlen, hmv, hpw, hcost⟩ := ih (masterRemaining step.2.1) (by omega) step.2.1
          hspec.2.2.2.1 rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [listToMvPoly_cons, hmv, hspec.2.2.1]
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro p hp
          exact drainMasterPairsWithCost_mem_le hadd _ step.2.1 rfl hspec.2.2.2.1
            (key step.1.1) hspec.2.2.2.2.1 p hp
        · intro N hN
          have htail := hcost N (le_trans hspec.1 hN)
          have hstep := hspec.2.2.2.2.2 N hN
          omega
      · simp only [hne, ↓reduceDIte]
        have h0 : mh.size = 0 := by omega
        have hn0 : n = 0 := by rw [← hn]; exact masterRemaining_eq_zero_of_size_zero mh h0
        refine ⟨by simp [hn0], by simp [masterToMvPoly_eq_zero_of_size_zero mh h0],
          List.Pairwise.nil, fun _ _ ↦ Nat.zero_le _⟩

/-- Build a two-level master heap `H` of inner product heaps `H_i` from a list of `(f_i, λ_i)`
term-list pairs, returning `(masterHeap, buildComparisons)` (§4.3, `main.tex:218-220`). -/
noncomputable def buildMasterHeapWithCost (key : (σ →₀ ℕ) → κ) :
    List (List ((σ →₀ ℕ) × R) × List ((σ →₀ ℕ) × R)) →
      MasterHeap key R → MasterHeap key R × ℕ
  | [], mh => (mh, 0)
  | (fs, gs) :: rest, mh =>
      let entries := johnsonEntriesFromLists fs gs
      let inner := pushEntriesWithCost key entries (BinaryMaxHeap.empty _)
      if hpos : 0 < inner.1.size then
        let step := mh.pushWithCost ⟨inner.1, hpos⟩
        let tail := buildMasterHeapWithCost key rest step.1
        (tail.1, inner.2 + step.2 + tail.2)
      else
        let tail := buildMasterHeapWithCost key rest mh
        (tail.1, inner.2 + tail.2)

/-- Specification of `buildMasterHeapWithCost`: size (`≤ pairs.length`), inner-heap space
(`≤ ∑ #f_i`), exact remaining pairs (`∑ #f_i #λ_i`), semantic sum (`∑ f_i λ_i`), sortedness,
two-level drain budget `≤ ∑ #λ_i #f_i (2 log₂ N + 2 log₂ #f_i)`, and build comparison bound
(§4.3, `main.tex:218-220`). -/
theorem buildMasterHeapWithCost_spec [CommSemiring R] (key : (σ →₀ ℕ) → κ)
    (pairs : List (List ((σ →₀ ℕ) × R) × List ((σ →₀ ℕ) × R)))
    (mh : MasterHeap key R)
    (hsort_mh : MasterSorted key mh)
    (hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ key b.1 < key a.1) p.2) :
    let out := buildMasterHeapWithCost key pairs mh
    out.1.size ≤ mh.size + pairs.length ∧
    masterInnerEntries out.1 ≤ masterInnerEntries mh +
      (pairs.map fun p ↦ p.1.length).sum ∧
    masterRemaining out.1 = masterRemaining mh +
      (pairs.map fun p ↦ p.1.length * p.2.length).sum ∧
    masterToMvPoly out.1 = masterToMvPoly mh +
      (pairs.map fun p ↦ listToMvPoly p.1 * listToMvPoly p.2).sum ∧
    MasterSorted key out.1 ∧
    (∀ N, masterBudget N out.1 ≤ masterBudget N mh +
      (pairs.map fun p ↦ p.2.length * p.1.length *
        (2 * Nat.log 2 N + 2 * Nat.log 2 p.1.length)).sum) ∧
    out.2 ≤ (pairs.map fun p ↦ p.1.length * Nat.log 2 p.1.length).sum +
      pairs.length * Nat.log 2 (mh.size + pairs.length) := by
  induction pairs generalizing mh with
  | nil =>
      refine ⟨by simp [buildMasterHeapWithCost],
        by simp [buildMasterHeapWithCost],
        by simp [buildMasterHeapWithCost],
        by simp [buildMasterHeapWithCost],
        by simpa [buildMasterHeapWithCost] using hsort_mh,
        fun _ ↦ by simp [buildMasterHeapWithCost],
        by simp [buildMasterHeapWithCost]⟩
  | cons p rest ih =>
      rcases p with ⟨fs, gs⟩
      have hgs_sort : List.Pairwise (fun a b ↦ key b.1 < key a.1) gs :=
        hsort_pairs (fs, gs) (by simp)
      have hrest_sort : ∀ q ∈ rest, List.Pairwise (fun a b ↦ key b.1 < key a.1) q.2 :=
        fun q hq ↦ hsort_pairs q (List.mem_cons_of_mem _ hq)
      dsimp only [buildMasterHeapWithCost]
      set entries := johnsonEntriesFromLists fs gs
      set inner := pushEntriesWithCost key entries (BinaryMaxHeap.empty _)
      have hinner := pushEntriesWithCost_spec key entries (BinaryMaxHeap.empty _)
      have hperm_in : inner.1.data.toList.Perm entries := by
        simpa [inner, BinaryMaxHeap.empty_data] using hinner.2.1
      have hlen_le : entries.length ≤ fs.length := johnsonEntriesFromLists_length_le fs gs
      have hsz_in : inner.1.size = entries.length := by
        simpa [inner, BinaryMaxHeap.empty_size] using hinner.1
      have hrem_in : heapRemaining inner.1 = fs.length * gs.length := by
        rw [heapRemaining_eq, list_sum_map_perm JohnsonEntry.remaining hperm_in,
          johnsonEntriesFromLists_remaining]
      have hmv_in : heapToMvPoly inner.1 = listToMvPoly fs * listToMvPoly gs := by
        rw [heapToMvPoly_eq, list_sum_map_perm JohnsonEntry.toMvPoly hperm_in,
          johnsonEntriesFromLists_toMvPoly]
      have hsort_in : HeapEntriesSorted key inner.1 := by
        rw [heapEntriesSorted_iff]
        intro e he
        exact johnsonEntriesFromLists_sorted key fs gs hgs_sort e (hperm_in.subset he)
      have hcost_in : inner.2 ≤ fs.length * Nat.log 2 fs.length := by
        have h1 : inner.2 ≤ entries.length * Nat.log 2 entries.length := by
          simpa [inner, BinaryMaxHeap.empty_size] using hinner.2.2
        exact le_trans h1 (Nat.mul_le_mul hlen_le (Nat.log_mono_right hlen_le))
      by_cases hpos : 0 < inner.1.size
      · simp only [hpos, ↓reduceDIte]
        set ph : ProductHeap (R := R) key := ⟨inner.1, hpos⟩
        have hpush := mh.pushWithCost_spec ph
        have hperm_mh : (mh.pushWithCost ph).1.data.toList.Perm (ph :: mh.data.toList) := hpush.2.1
        have hsort_step : MasterSorted key (mh.pushWithCost ph).1 := by
          intro q hq
          have hmem : q ∈ ph :: mh.data.toList := hperm_mh.subset hq
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hq_old
          · exact hsort_in
          · exact hsort_mh q hq_old
        have hrec := ih (mh.pushWithCost ph).1 hsort_step hrest_sort
        have hsz_step : (mh.pushWithCost ph).1.size = mh.size + 1 := hpush.1
        have hinner_step : masterInnerEntries (mh.pushWithCost ph).1 =
            inner.1.size + masterInnerEntries mh := by
          rw [masterInnerEntries, list_sum_map_perm (fun q : ProductHeap (R := R) key ↦ q.heap.size)
            hperm_mh]
          rfl
        have hrem_step : masterRemaining (mh.pushWithCost ph).1 =
            fs.length * gs.length + masterRemaining mh := by
          rw [masterRemaining, list_sum_map_perm (fun q : ProductHeap (R := R) key ↦
            heapRemaining q.heap) hperm_mh]
          simp [masterRemaining, ph, hrem_in]
        have hmv_step : masterToMvPoly (mh.pushWithCost ph).1 =
            listToMvPoly fs * listToMvPoly gs + masterToMvPoly mh := by
          rw [masterToMvPoly, list_sum_map_perm (fun q : ProductHeap (R := R) key ↦
            heapToMvPoly q.heap) hperm_mh]
          simp [masterToMvPoly, ph, hmv_in]
        refine ⟨?_, ?_, ?_, ?_, hrec.2.2.2.2.1, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.map_cons, List.sum_cons]
          have h2 := hrec.2.1
          omega
        · simp only [List.map_cons, List.sum_cons]
          rw [hrec.2.2.1, hrem_step]; ring
        · simp only [List.map_cons, List.sum_cons]
          rw [hrec.2.2.2.1, hmv_step]; ring
        · intro N
          have hbud_step : masterBudget N (mh.pushWithCost ph).1 =
              heapRemaining inner.1 * (2 * Nat.log 2 N + 2 * Nat.log 2 inner.1.size) +
                masterBudget N mh := by
            rw [masterBudget, list_sum_map_perm (fun q : ProductHeap (R := R) key ↦
              heapRemaining q.heap * (2 * Nat.log 2 N + 2 * Nat.log 2 q.heap.size)) hperm_mh]
            rfl
          have hbud_ph : heapRemaining inner.1 * (2 * Nat.log 2 N + 2 * Nat.log 2 inner.1.size) ≤
              gs.length * fs.length * (2 * Nat.log 2 N + 2 * Nat.log 2 fs.length) := by
            rw [hrem_in, mul_comm fs.length gs.length]
            have hlog : Nat.log 2 inner.1.size ≤ Nat.log 2 fs.length :=
              Nat.log_mono_right (by omega)
            exact Nat.mul_le_mul_left _ (by omega)
          have hrec_bud := hrec.2.2.2.2.2.1 N
          simp only [List.map_cons, List.sum_cons]
          omega
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hsz_eq :
              (mh.pushWithCost ph).1.size + rest.length = mh.size + (rest.length + 1) := by
            omega
          have hlog_push : Nat.log 2 (mh.size + 1) ≤ Nat.log 2 (mh.size + (rest.length + 1)) :=
            Nat.log_mono_right (by omega)
          have hcost_push : (mh.pushWithCost ph).2 ≤ Nat.log 2 (mh.size + (rest.length + 1)) :=
            le_trans hpush.2.2 hlog_push
          have hrec_cost := hrec.2.2.2.2.2.2
          rw [hsz_eq] at hrec_cost
          have hmul : (rest.length + 1) * Nat.log 2 (mh.size + (rest.length + 1)) =
              rest.length * Nat.log 2 (mh.size + (rest.length + 1)) +
                Nat.log 2 (mh.size + (rest.length + 1)) := by ring
          omega
      · simp only [hpos, ↓reduceDIte]
        have h0 : inner.1.size = 0 := by omega
        have hrem0 : fs.length * gs.length = 0 := by
          rw [← hrem_in, heapRemaining_eq_zero_of_size_zero inner.1 h0]
        have hmv0 : listToMvPoly fs * listToMvPoly gs = 0 := by
          rw [← hmv_in, heapToMvPoly_eq_zero_of_size_zero inner.1 h0]
        have hrec := ih mh hsort_mh hrest_sort
        refine ⟨?_, ?_, ?_, ?_, hrec.2.2.2.2.1, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.map_cons, List.sum_cons]
          have h2 := hrec.2.1; omega
        · simp only [List.map_cons, List.sum_cons, hrem0, zero_add]
          exact hrec.2.2.1
        · simp only [List.map_cons, List.sum_cons, hmv0, zero_add]
          exact hrec.2.2.2.1
        · intro N
          simp only [List.map_cons, List.sum_cons]
          have hrec_bud := hrec.2.2.2.2.2.1 N
          omega
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hlog_mono : Nat.log 2 (mh.size + rest.length) ≤
              Nat.log 2 (mh.size + (rest.length + 1)) := Nat.log_mono_right (by omega)
          have hrec_cost : (buildMasterHeapWithCost key rest mh).2 ≤
              (rest.map fun p ↦ p.1.length * Nat.log 2 p.1.length).sum +
                rest.length * Nat.log 2 (mh.size + (rest.length + 1)) :=
            le_trans hrec.2.2.2.2.2.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog_mono) _)
          have hmul : (rest.length + 1) * Nat.log 2 (mh.size + (rest.length + 1)) =
              rest.length * Nat.log 2 (mh.size + (rest.length + 1)) +
                Nat.log 2 (mh.size + (rest.length + 1)) := by ring
          omega

private theorem list_ofFn_sum_eq_fin_sum {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ((List.ofFn f).sum) = ∑ i : Fin N, f i := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

/-- **Section 4.3 Two-Level Heap Sum (`main.tex:216-220`)**: computes `∑ i : Fin N, fs i * ls i`
without ever materializing any intermediate product `fs i * ls i`, returning
`(sumPoly, totalExtractions, totalComparisons)`. -/
noncomputable def twoLevelSumWithCost (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {N : ℕ} (fs ls : Fin N → MvSparsePoly m R) : MvSparsePoly m R × ℕ × ℕ :=
  let pairs := List.ofFn fun i : Fin N ↦ ((fs i).terms, (ls i).terms)
  let built := buildMasterHeapWithCost m.toSyn pairs (BinaryMaxHeap.empty _)
  let drained := drainMasterPairsWithCost m.toSyn built.1
  let combined := combineRuns m.toSyn drained.1
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ m.toSyn b.1 < m.toSyn a.1) p.2 := by
    intro p hp
    simp only [pairs, List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    exact (strictDesc_iff m (ls i).terms).mp (ls i).sorted
  have hsort0 : MasterSorted m.toSyn
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := m.toSyn))) := by
    intro ph hph; simp [BinaryMaxHeap.empty_data] at hph
  have hbuilt := buildMasterHeapWithCost_spec m.toSyn pairs (BinaryMaxHeap.empty _) hsort0
    hsort_pairs
  have hdrain := drainMasterPairsWithCost_spec hadd built.1 hbuilt.2.2.2.2.1
  have hpw := combineRuns_pairwise m.toSyn drained.1 hdrain.2.2.1
  let sumPoly : MvSparsePoly m R :=
    ⟨combined, (strictDesc_iff m combined).mpr hpw, combineRuns_allNonzero m.toSyn drained.1⟩
  (sumPoly, drained.1.length, built.2 + drained.2)

/-- **Section 4.3 Correctness and Exact Two-Level Complexity (`main.tex:218-220`)**:
1. `sumPoly.toMvPoly = ∑ i, (fs i).toMvPoly * (ls i).toMvPoly`;
2. exact extraction count equals `∑ i, (fs i).numTerms * (ls i).numTerms`;
3. the underlying two-level heap stores at most `N` master entries and at most `∑ #f_i` inner
   entries (`main.tex:220`);
4. total comparisons are bounded by
   `∑ #f_i log₂ #f_i + N log₂ N + ∑ #λ_i #f_i (2 log₂ N + 2 log₂ #f_i)`,
   with **no `log #(ls i)` term** (`main.tex:218`). -/
theorem twoLevelSumWithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {N : ℕ} (fs ls : Fin N → MvSparsePoly m R) :
    let res := twoLevelSumWithCost m fs ls
    let pairs := List.ofFn fun i : Fin N ↦ ((fs i).terms, (ls i).terms)
    let mh := (buildMasterHeapWithCost m.toSyn pairs (BinaryMaxHeap.empty _)).1
    res.1.toMvPoly = ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly ∧
    res.2.1 = ∑ i : Fin N, (fs i).numTerms * (ls i).numTerms ∧
    mh.size ≤ N ∧
    masterInnerEntries mh ≤ ∑ i : Fin N, (fs i).numTerms ∧
    res.2.2 ≤
      (∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms) +
      N * Nat.log 2 N +
      ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
        (2 * Nat.log 2 N + 2 * Nat.log 2 (fs i).numTerms) := by
  dsimp only [twoLevelSumWithCost]
  let pairs := List.ofFn fun i : Fin N ↦ ((fs i).terms, (ls i).terms)
  let built := buildMasterHeapWithCost m.toSyn pairs (BinaryMaxHeap.empty _)
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ m.toSyn b.1 < m.toSyn a.1) p.2 := by
    intro p hp
    simp only [pairs, List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    exact (strictDesc_iff m (ls i).terms).mp (ls i).sorted
  have hsort0 : MasterSorted m.toSyn
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := m.toSyn))) := by
    intro ph hph; simp [BinaryMaxHeap.empty_data] at hph
  have hbuilt := buildMasterHeapWithCost_spec m.toSyn pairs (BinaryMaxHeap.empty _) hsort0
    hsort_pairs
  have hdrain := drainMasterPairsWithCost_spec hadd built.1 hbuilt.2.2.2.2.1
  have hplen : pairs.length = N := List.length_ofFn
  have hsz_le : built.1.size ≤ N := by
    simpa [BinaryMaxHeap.empty_size, hplen] using hbuilt.1
  have hsum_mv : (pairs.map fun p ↦ listToMvPoly p.1 * listToMvPoly p.2).sum =
      ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly := by
    simp only [pairs, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.toMvPoly_eq_listToMvPoly]
  have hsum_rem : (pairs.map fun p ↦ p.1.length * p.2.length).sum =
      ∑ i : Fin N, (fs i).numTerms * (ls i).numTerms := by
    simp only [pairs, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.numTerms_eq_length]
  have hsum_in : (pairs.map fun p ↦ p.1.length).sum = ∑ i : Fin N, (fs i).numTerms := by
    simp only [pairs, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.numTerms_eq_length]
  have hsum_init : (pairs.map fun p ↦ p.1.length * Nat.log 2 p.1.length).sum =
      ∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms := by
    simp only [pairs, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.numTerms_eq_length]
  have hsum_bud : (pairs.map fun p ↦ p.2.length * p.1.length *
        (2 * Nat.log 2 N + 2 * Nat.log 2 p.1.length)).sum =
      ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
        (2 * Nat.log 2 N + 2 * Nat.log 2 (fs i).numTerms) := by
    simp only [pairs, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.numTerms_eq_length]
  have hmv0 : masterToMvPoly
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := m.toSyn))) = 0 := by
    simp [masterToMvPoly, BinaryMaxHeap.empty_data]
  have hrem0 : masterRemaining
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := m.toSyn))) = 0 := by
    simp [masterRemaining, BinaryMaxHeap.empty_data]
  have hbud0 : masterBudget N
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := m.toSyn))) = 0 := by
    simp [masterBudget, BinaryMaxHeap.empty_data]
  refine ⟨?_, ?_, hsz_le, ?_, ?_⟩
  · rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
    change listToMvPoly (combineRuns m.toSyn (drainMasterPairsWithCost m.toSyn built.1).1) = _
    rw [combineRuns_toMvPoly m.toSyn.injective, hdrain.2.1, hbuilt.2.2.2.1,
      hmv0, zero_add, hsum_mv]
  · change (drainMasterPairsWithCost m.toSyn built.1).1.length = _
    rw [hdrain.1, hbuilt.2.2.1, hrem0, zero_add, hsum_rem]
  · have h := hbuilt.2.1
    simp only [masterInnerEntries, BinaryMaxHeap.empty_data, List.toList_toArray, List.map_nil,
      List.sum_nil, zero_add, hsum_in] at h
    exact h
  · have hcost_b : built.2 ≤
        (∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms) + N * Nat.log 2 N := by
      have h := hbuilt.2.2.2.2.2.2
      simpa [built, BinaryMaxHeap.empty_size, hplen, hsum_init] using h
    have hcost_d : (drainMasterPairsWithCost m.toSyn built.1).2 ≤
        ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
          (2 * Nat.log 2 N + 2 * Nat.log 2 (fs i).numTerms) := by
      have h1 := hdrain.2.2.2 N hsz_le
      have h2 := hbuilt.2.2.2.2.2.1 N
      rw [hbud0, zero_add, hsum_bud] at h2
      exact le_trans h1 h2
    change built.2 + (drainMasterPairsWithCost m.toSyn built.1).2 ≤ _
    omega

/-- Zero-output streaming loop checking whether a two-level master heap sums to `0`: maintains only
an `O(1)` single-term accumulator `cur : Option ((σ →₀ ℕ) × R)` (constructing **0** output terms)
and terminates immediately upon encountering any nonzero completed coefficient
(§4.3, `main.tex:222-223`). -/
noncomputable def verifyZeroMasterLoopWithCost [AddZeroClass R] [Mul R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (mh : MasterHeap key R) (cur : Option ((σ →₀ ℕ) × R)) :
    Bool × ℕ :=
  if hne : 0 < mh.size then
    let step := popMasterPairWithCost key mh hne
    match cur with
    | none =>
        let tail := verifyZeroMasterLoopWithCost key step.2.1 (some step.1)
        (tail.1, step.2.2 + tail.2)
    | some (d, c) =>
        if key step.1.1 = key d then
          let tail := verifyZeroMasterLoopWithCost key step.2.1 (some (d, c + step.1.2))
          (tail.1, step.2.2 + tail.2)
        else if c = 0 then
          let tail := verifyZeroMasterLoopWithCost key step.2.1 (some step.1)
          (tail.1, step.2.2 + tail.2)
        else
          (false, step.2.2)
  else
    match cur with
    | none => (true, 0)
    | some (_, c) => (decide (c = 0), 0)
termination_by masterRemaining mh
decreasing_by all_goals exact popMasterPairWithCost_rem_lt mh hne

private def combineRunsOpt [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (cur : Option ((σ →₀ ℕ) × R)) (l : List ((σ →₀ ℕ) × R)) : List ((σ →₀ ℕ) × R) :=
  match cur with
  | none => combineRuns key l
  | some (d, c) => combineRunsAux key d c l

private theorem verifyZeroMasterLoopWithCost_iff_nil [AddZeroClass R] [Mul R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) :
    ∀ (n : ℕ) (mh : MasterHeap key R) (cur : Option ((σ →₀ ℕ) × R)),
      masterRemaining mh = n →
      ((verifyZeroMasterLoopWithCost key mh cur).1 = true ↔
        combineRunsOpt key cur (drainMasterPairsWithCost key mh).1 = []) ∧
      (verifyZeroMasterLoopWithCost key mh cur).2 ≤
        (drainMasterPairsWithCost key mh).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro mh cur hn
      rw [verifyZeroMasterLoopWithCost.eq_def, drainMasterPairsWithCost]
      by_cases hne : 0 < mh.size
      · simp only [hne, ↓reduceDIte]
        set step := popMasterPairWithCost key mh hne
        have hlt : masterRemaining step.2.1 < n := by
          rw [← hn]; exact popMasterPairWithCost_rem_lt mh hne
        cases cur with
        | none =>
            dsimp only
            obtain ⟨hiff, hcost⟩ := ih (masterRemaining step.2.1) hlt step.2.1 (some step.1) rfl
            refine ⟨?_, by omega⟩
            dsimp only [combineRunsOpt]
            rw [show step.1 = (step.1.1, step.1.2) from rfl, combineRuns_cons]
            exact hiff
        | some dc =>
            rcases dc with ⟨d, c⟩
            dsimp only
            simp only [combineRunsOpt]
            by_cases hd : key step.1.1 = key d
            · simp only [hd, ↓reduceIte]
              obtain ⟨hiff, hcost⟩ := ih (masterRemaining step.2.1) hlt step.2.1
                (some (d, c + step.1.2)) rfl
              rw [combineRunsAux_cons_eq key d step.1.1 c step.1.2 _ hd]
              exact ⟨hiff, by omega⟩
            · simp only [hd, ↓reduceIte]
              by_cases hc : c = 0
              · subst hc
                simp only [↓reduceIte]
                obtain ⟨hiff, hcost⟩ := ih (masterRemaining step.2.1) hlt step.2.1
                  (some step.1) rfl
                rw [combineRunsAux_cons_ne_zero key d step.1.1 step.1.2 _ hd]
                exact ⟨hiff, by omega⟩
              · simp only [hc, ↓reduceIte]
                rw [combineRunsAux_cons_ne_ne key d step.1.1 c step.1.2 _ hd hc]
                exact ⟨by simp, Nat.le_add_right _ _⟩
      · simp only [hne, ↓reduceDIte]
        cases cur with
        | none => simp [combineRunsOpt]
        | some dc =>
            rcases dc with ⟨d, c⟩
            simp only [combineRunsOpt, combineRunsAux_nil, decide_eq_true_eq]
            by_cases hc : c = 0 <;> simp [hc]

private theorem listToMvPoly_eq_zero_iff_nil [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (l : List ((σ →₀ ℕ) × R))
    (hpw : List.Pairwise (fun a b ↦ key b.1 < key a.1) l) (hnz : AllNonzero l) :
    listToMvPoly l = 0 ↔ l = [] := by
  classical
  constructor
  · intro h0
    cases l with
    | nil => rfl
    | cons x xs =>
        exfalso
        rcases x with ⟨d, c⟩
        have hc : c ≠ 0 := (allNonzero_cons_iff (d, c) xs).mp hnz |>.1
        have hlt := (List.pairwise_cons.mp hpw).1
        have hcoeff_xs : (listToMvPoly xs).coeff d = 0 := by
          clear h0 hpw hnz hc
          induction xs with
          | nil => simp [AddMonoidAlgebra.coeff_zero]
          | cons y ys ih =>
              rw [listToMvPoly_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                MvPolynomial.coeff_monomial]
              have hne : y.1 ≠ d := fun h ↦ lt_irrefl _ (h ▸ hlt y (by simp))
              simp only [hne, ↓reduceIte, zero_add]
              exact ih (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))
        have hcoeff0 : (listToMvPoly ((d, c) :: xs)).coeff d = 0 := by
          rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [listToMvPoly_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_monomial] at hcoeff0
        simp only [↓reduceIte, hcoeff_xs, add_zero] at hcoeff0
        exact hc hcoeff0
  · rintro rfl; simp

/-- Generic zero-output verifier parameterized by an injective, additively strictly monotone
key `key : (σ →₀ ℕ) → κ` (§4.3, `main.tex:222-223`). -/
noncomputable def verifyZeroCoreWithCost [CommRing R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ)
    (pairs : List (List ((σ →₀ ℕ) × R) × List ((σ →₀ ℕ) × R))) : Bool × ℕ :=
  let built := buildMasterHeapWithCost key pairs (BinaryMaxHeap.empty _)
  let res := verifyZeroMasterLoopWithCost key built.1 none
  (res.1, built.2 + res.2)

private theorem verifyZeroCoreWithCost_spec [CommRing R] [DecidableEq R]
    {key : (σ →₀ ℕ) → κ}
    (hinj : Function.Injective key)
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    (pairs : List (List ((σ →₀ ℕ) × R) × List ((σ →₀ ℕ) × R)))
    (hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ key b.1 < key a.1) p.2) :
    let out := verifyZeroCoreWithCost key pairs
    (out.1 = true ↔ (pairs.map fun p ↦ listToMvPoly p.1 * listToMvPoly p.2).sum = 0) ∧
    out.2 ≤ (pairs.map fun p ↦ p.1.length * Nat.log 2 p.1.length).sum +
      pairs.length * Nat.log 2 pairs.length +
      (pairs.map fun p ↦ p.2.length * p.1.length *
        (2 * Nat.log 2 pairs.length + 2 * Nat.log 2 p.1.length)).sum := by
  dsimp only [verifyZeroCoreWithCost]
  have hsort0 : MasterSorted key
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := key))) := by
    intro ph hph; simp [BinaryMaxHeap.empty_data] at hph
  let built := buildMasterHeapWithCost key pairs (BinaryMaxHeap.empty _)
  have hbuilt := buildMasterHeapWithCost_spec key pairs (BinaryMaxHeap.empty _) hsort0 hsort_pairs
  have hdrain := drainMasterPairsWithCost_spec hadd built.1 hbuilt.2.2.2.2.1
  have hloop := verifyZeroMasterLoopWithCost_iff_nil key _ built.1 none rfl
  have hpw := combineRuns_pairwise key _ hdrain.2.2.1
  have hnz := combineRuns_allNonzero key (drainMasterPairsWithCost key built.1).1
  have hmv0 : masterToMvPoly
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := key))) = 0 := by
    simp [masterToMvPoly, BinaryMaxHeap.empty_data]
  have hbud0 : masterBudget pairs.length
      (BinaryMaxHeap.empty (ProductHeap.rootKey (R := R) (key := key))) = 0 := by
    simp [masterBudget, BinaryMaxHeap.empty_data]
  have hsz_le : built.1.size ≤ pairs.length := by
    simpa [BinaryMaxHeap.empty_size] using hbuilt.1
  refine ⟨?_, ?_⟩
  · rw [hloop.1]
    change combineRuns key (drainMasterPairsWithCost key built.1).1 = [] ↔ _
    rw [← listToMvPoly_eq_zero_iff_nil _ hpw hnz, combineRuns_toMvPoly hinj, hdrain.2.1,
      hbuilt.2.2.2.1, hmv0, zero_add]
  · have hcost_b : built.2 ≤
        (pairs.map fun p ↦ p.1.length * Nat.log 2 p.1.length).sum +
          pairs.length * Nat.log 2 pairs.length := by
      simpa [built, BinaryMaxHeap.empty_size] using hbuilt.2.2.2.2.2.2
    have hcost_l : (verifyZeroMasterLoopWithCost key built.1 none).2 ≤
        (pairs.map fun p ↦ p.2.length * p.1.length *
          (2 * Nat.log 2 pairs.length + 2 * Nat.log 2 p.1.length)).sum := by
      have h1 := le_trans hloop.2 (hdrain.2.2.2 pairs.length hsz_le)
      have h2 := hbuilt.2.2.2.2.2.1 pairs.length
      rw [hbud0, zero_add] at h2
      exact le_trans h1 h2
    change built.2 + (verifyZeroMasterLoopWithCost key built.1 none).2 ≤ _
    omega

/-- **Section 4.3 Zero-Output Max-Heap Verifier (`main.tex:222`)**: verifies
`0 = (-1) * f + ∑ i : Fin N, fs i * ls i` using a two-level max-heap (leading monomial first)
without constructing any product or output polynomial. -/
noncomputable def verifyZeroFormWithCost (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R) : Bool × ℕ :=
  let negOne := MvSparsePoly.single m 0 (-1 : R)
  let pairs := (negOne.terms, f.terms) :: List.ofFn fun i : Fin N ↦ ((fs i).terms, (ls i).terms)
  verifyZeroCoreWithCost m.toSyn pairs

/-- Soundness, completeness, and exact comparison bound for `verifyZeroFormWithCost`
(§4.3, `main.tex:222`). -/
theorem verifyZeroFormWithCost_spec (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R) :
    let out := verifyZeroFormWithCost m f fs ls
    (out.1 = true ↔ f.toMvPoly = ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly) ∧
    out.2 ≤ (∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms) +
      (N + 1) * Nat.log 2 (N + 1) +
      f.numTerms * (2 * Nat.log 2 (N + 1)) +
      ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
        (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs i).numTerms) := by
  dsimp only [verifyZeroFormWithCost]
  let negOne := MvSparsePoly.single m 0 (-1 : R)
  let pairs := (negOne.terms, f.terms) :: List.ofFn fun i : Fin N ↦ ((fs i).terms, (ls i).terms)
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ m.toSyn b.1 < m.toSyn a.1) p.2 := by
    intro p hp
    simp only [pairs, List.mem_cons, List.mem_ofFn] at hp
    rcases hp with rfl | ⟨i, rfl⟩
    · exact (strictDesc_iff m f.terms).mp f.sorted
    · exact (strictDesc_iff m (ls i).terms).mp (ls i).sorted
  have hcore := verifyZeroCoreWithCost_spec m.toSyn.injective hadd pairs hsort_pairs
  have hplen : pairs.length = N + 1 := by simp [pairs]
  have hneg1_mv : listToMvPoly negOne.terms = (-1 : MvPolynomial σ R) := by
    rw [← MvSparsePoly.toMvPoly_eq_listToMvPoly, MvSparsePoly.toMvPoly_single]
    simp [MvPolynomial.monomial_zero']
  have hneg1_le : negOne.terms.length ≤ 1 := by
    rw [← MvSparsePoly.numTerms_eq_length]
    exact MvSparsePoly.numTerms_single_le m 0 (-1 : R)
  have hlog_neg1 : Nat.log 2 negOne.terms.length = 0 := by
    have h0 : Nat.log 2 1 = 0 := by decide
    have hle : Nat.log 2 negOne.terms.length ≤ Nat.log 2 1 := Nat.log_mono_right hneg1_le
    omega
  have hsum_mv : (pairs.map fun p ↦ listToMvPoly p.1 * listToMvPoly p.2).sum =
      -f.toMvPoly + ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly := by
    simp only [pairs, List.map_cons, List.sum_cons, hneg1_mv, neg_one_mul,
      ← MvSparsePoly.toMvPoly_eq_listToMvPoly, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvSparsePoly.toMvPoly_eq_listToMvPoly]
  refine ⟨?_, ?_⟩
  · rw [hcore.1, hsum_mv, neg_add_eq_zero]
  · have hcost := hcore.2
    rw [hplen] at hcost
    simp only [pairs, List.map_cons, List.sum_cons, hlog_neg1, mul_zero, zero_add, add_zero,
      List.map_ofFn] at hcost
    rw [list_ofFn_sum_eq_fin_sum, list_ofFn_sum_eq_fin_sum] at hcost
    simp only [Function.comp_apply] at hcost
    have h1 : (∑ x : Fin N, (fs x).terms.length * Nat.log 2 (fs x).terms.length) =
        ∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms :=
      Finset.sum_congr rfl fun i _ ↦ by simp [MvSparsePoly.numTerms_eq_length]
    have h2 : (∑ x : Fin N, (ls x).terms.length * (fs x).terms.length *
          (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs x).terms.length)) =
        ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
          (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs i).numTerms) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [MvSparsePoly.numTerms_eq_length]
    have h3 : f.terms.length * negOne.terms.length * (2 * Nat.log 2 (N + 1)) ≤
        f.numTerms * (2 * Nat.log 2 (N + 1)) := by
      rw [MvSparsePoly.numTerms_eq_length]
      have hfn : f.terms.length * negOne.terms.length ≤ f.terms.length := by
        simpa [mul_one] using Nat.mul_le_mul_left f.terms.length hneg1_le
      exact Nat.mul_le_mul_right _ hfn
    rw [h1, h2] at hcost
    change (verifyZeroCoreWithCost m.toSyn pairs).2 ≤ _
    dsimp only [pairs] at hcost ⊢
    omega

/-- Ideal-membership certificate from `verifyZeroFormWithCost`: if the zero-output max-heap
verifier returns `true`, then `f.toMvPoly` belongs to the ideal generated by
`{ (fs i).toMvPoly | i : Fin N }` in `MvPolynomial σ R` (§4.3, `main.tex:220-222`). -/
theorem ideal_mem_of_verifyZeroForm (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R)
    (hok : (verifyZeroFormWithCost m f fs ls).1 = true) :
    f.toMvPoly ∈ Ideal.span (Set.range fun i : Fin N ↦ (fs i).toMvPoly) := by
  have heq := (verifyZeroFormWithCost_spec m f fs ls).1.mp hok
  rw [Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ (ls i).toMvPoly, ?_⟩
  rw [heq]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem listToMvPoly_reverse [CommSemiring R] (l : List ((σ →₀ ℕ) × R)) :
    listToMvPoly l.reverse = listToMvPoly l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.reverse_cons, listToMvPoly_append, ih, listToMvPoly_cons, listToMvPoly_cons,
        listToMvPoly_nil, add_zero, add_comm]

/-- **Section 4.3 Zero-Output Min-Heap (Trailing-Coefficient) Verifier (`main.tex:223`)**:
runs the two-level heap with minimal degree at the root (using `OrderDual m.syn` and reversed
sorted term lists), verifying trailing coefficients first so mismatches can fail early. -/
noncomputable def verifyZeroFormMinHeapWithCost (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R) : Bool × ℕ :=
  let dualKey : (σ →₀ ℕ) → OrderDual m.syn := fun d ↦ OrderDual.toDual (m.toSyn d)
  let negOne := MvSparsePoly.single m 0 (-1 : R)
  let pairs := (negOne.terms.reverse, f.terms.reverse) ::
    List.ofFn fun i : Fin N ↦ ((fs i).terms.reverse, (ls i).terms.reverse)
  verifyZeroCoreWithCost dualKey pairs

/-- Soundness, completeness, and exact comparison bound for the trailing-coefficient min-heap
verifier `verifyZeroFormMinHeapWithCost` (§4.3, `main.tex:223`). -/
theorem verifyZeroFormMinHeapWithCost_spec (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R) :
    let out := verifyZeroFormMinHeapWithCost m f fs ls
    (out.1 = true ↔ f.toMvPoly = ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly) ∧
    out.2 ≤ (∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms) +
      (N + 1) * Nat.log 2 (N + 1) +
      f.numTerms * (2 * Nat.log 2 (N + 1)) +
      ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
        (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs i).numTerms) := by
  dsimp only [verifyZeroFormMinHeapWithCost]
  let dualKey : (σ →₀ ℕ) → OrderDual m.syn := fun d ↦ OrderDual.toDual (m.toSyn d)
  let negOne := MvSparsePoly.single m 0 (-1 : R)
  let pairs := (negOne.terms.reverse, f.terms.reverse) ::
    List.ofFn fun i : Fin N ↦ ((fs i).terms.reverse, (ls i).terms.reverse)
  have hinj : Function.Injective dualKey :=
    OrderDual.toDual.injective.comp m.toSyn.injective
  have hadd : ∀ d a b : σ →₀ ℕ, dualKey a < dualKey b → dualKey (d + a) < dualKey (d + b) := by
    intro d a b hab
    change m.toSyn (d + b) < m.toSyn (d + a)
    have hab' : m.toSyn b < m.toSyn a := hab
    rw [map_add, map_add]
    exact add_lt_add_right hab' (m.toSyn d)
  have hsort_rev : ∀ p : MvSparsePoly m R,
      List.Pairwise (fun a b ↦ dualKey b.1 < dualKey a.1) p.terms.reverse := by
    intro p
    rw [List.pairwise_reverse]
    exact (strictDesc_iff m p.terms).mp p.sorted
  have hsort_pairs : ∀ p ∈ pairs, List.Pairwise (fun a b ↦ dualKey b.1 < dualKey a.1) p.2 := by
    intro p hp
    simp only [pairs, List.mem_cons, List.mem_ofFn] at hp
    rcases hp with rfl | ⟨i, rfl⟩
    · exact hsort_rev f
    · exact hsort_rev (ls i)
  have hcore := verifyZeroCoreWithCost_spec hinj hadd pairs hsort_pairs
  have hplen : pairs.length = N + 1 := by simp [pairs]
  have hneg1_mv : listToMvPoly negOne.terms.reverse = (-1 : MvPolynomial σ R) := by
    rw [listToMvPoly_reverse, ← MvSparsePoly.toMvPoly_eq_listToMvPoly, MvSparsePoly.toMvPoly_single]
    simp [MvPolynomial.monomial_zero']
  have hneg1_le : negOne.terms.length ≤ 1 := by
    rw [← MvSparsePoly.numTerms_eq_length]
    exact MvSparsePoly.numTerms_single_le m 0 (-1 : R)
  have hlog_neg1 : Nat.log 2 negOne.terms.length = 0 := by
    have h0 : Nat.log 2 1 = 0 := by decide
    have hle : Nat.log 2 negOne.terms.length ≤ Nat.log 2 1 := Nat.log_mono_right hneg1_le
    omega
  have hsum_mv : (pairs.map fun p ↦ listToMvPoly p.1 * listToMvPoly p.2).sum =
      -f.toMvPoly + ∑ i : Fin N, (fs i).toMvPoly * (ls i).toMvPoly := by
    simp only [pairs, List.map_cons, List.sum_cons, hneg1_mv, neg_one_mul, listToMvPoly_reverse,
      ← MvSparsePoly.toMvPoly_eq_listToMvPoly, List.map_ofFn]
    rw [list_ofFn_sum_eq_fin_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [listToMvPoly_reverse, MvSparsePoly.toMvPoly_eq_listToMvPoly]
  refine ⟨?_, ?_⟩
  · rw [hcore.1, hsum_mv, neg_add_eq_zero]
  · have hcost := hcore.2
    rw [hplen] at hcost
    simp only [pairs, List.map_cons, List.sum_cons, List.length_reverse, hlog_neg1, mul_zero,
      zero_add, add_zero, List.map_ofFn] at hcost
    rw [list_ofFn_sum_eq_fin_sum, list_ofFn_sum_eq_fin_sum] at hcost
    simp only [Function.comp_apply, List.length_reverse] at hcost
    have h1 : (∑ x : Fin N, (fs x).terms.length * Nat.log 2 (fs x).terms.length) =
        ∑ i : Fin N, (fs i).numTerms * Nat.log 2 (fs i).numTerms :=
      Finset.sum_congr rfl fun i _ ↦ by simp [MvSparsePoly.numTerms_eq_length]
    have h2 : (∑ x : Fin N, (ls x).terms.length * (fs x).terms.length *
          (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs x).terms.length)) =
        ∑ i : Fin N, (ls i).numTerms * (fs i).numTerms *
          (2 * Nat.log 2 (N + 1) + 2 * Nat.log 2 (fs i).numTerms) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [MvSparsePoly.numTerms_eq_length]
    have h3 : f.terms.length * negOne.terms.length * (2 * Nat.log 2 (N + 1)) ≤
        f.numTerms * (2 * Nat.log 2 (N + 1)) := by
      rw [MvSparsePoly.numTerms_eq_length]
      have hfn : f.terms.length * negOne.terms.length ≤ f.terms.length := by
        simpa [mul_one] using Nat.mul_le_mul_left f.terms.length hneg1_le
      exact Nat.mul_le_mul_right _ hfn
    rw [h1, h2] at hcost
    change (verifyZeroCoreWithCost dualKey pairs).2 ≤ _
    dsimp only [pairs] at hcost ⊢
    omega

/-- Ideal-membership certificate from the trailing-coefficient min-heap verifier
`verifyZeroFormMinHeapWithCost` (§4.3, `main.tex:223`). -/
theorem ideal_mem_of_verifyZeroFormMinHeap (m : MonomialOrder σ) [CommRing R] [DecidableEq R]
    {N : ℕ} (f : MvSparsePoly m R) (fs ls : Fin N → MvSparsePoly m R)
    (hok : (verifyZeroFormMinHeapWithCost m f fs ls).1 = true) :
    f.toMvPoly ∈ Ideal.span (Set.range fun i : Fin N ↦ (fs i).toMvPoly) := by
  have heq := (verifyZeroFormMinHeapWithCost_spec m f fs ls).1.mp hok
  rw [Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ (ls i).toMvPoly, ?_⟩
  rw [heq]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end TwoLevelVerification

end Papers.arxiv_2408_04564
