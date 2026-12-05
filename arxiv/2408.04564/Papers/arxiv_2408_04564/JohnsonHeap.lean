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
public import Papers.arxiv_2408_04564.BinaryHeap
public import Papers.arxiv_2408_04564.SparsePoly

import Mathlib.Tactic.Ring

/-!
# Johnson's Heap-Based Sparse Polynomial Multiplication

This module formalizes Section 4.2 of James Harold Davenport, *First steps towards Computational
Polynomials in Lean* (`arXiv:2408.04564`, `main.tex`), providing
the reusable binary-heap stream-merging engine shared by Johnson's multiplication (§4.2),
two-level ideal-membership verification (§4.3), and geobucket-heap multiplication (§4.4).

## Main definitions

- `JohnsonEntry`: unevaluated stream entry `f_i × (g_j + g_{j+1} + ⋯)` with `O(1)` tail advance
  (`List.tail` / `CDR`, §4.2, `main.tex:210-213`).
- `pushEntriesWithCost`, `popJohnsonPairWithCost`, `drainJohnsonPairsWithCost`: heap build,
  single-pair extraction/advance, and full ordered stream draining with exact comparison counts.
- `combineRuns`: linear pass combining equal-monomial runs and dropping zero sums (`main.tex:213`).
- `johnsonMulWithCost`: Johnson's balanced binary-heap sparse polynomial multiplication algorithm
  returning `(product, extractions, comparisons)` (§4.2, `main.tex:206-215`).

## Main results

- `popJohnsonPairWithCost_spec` and `drainJohnsonPairsWithCost_spec`: semantic invariance,
  monotonicity, exact extraction count, and `2 * remaining * Nat.log 2 h.size` comparison bound.
- `johnsonMulWithCost_spec`: exact semantic equality (`product = f * g`), exact extraction count
  `#f * #g`, heap size `≤ #f`, and comparison bound
  `#f * log₂ #f + 2 * #f * #g * log₂ #f` (`O(#f * #g * log #f)`, §4.2, `main.tex:213`).
-/

public section

namespace Papers.arxiv_2408_04564

section JohnsonHeapCore

variable {σ R κ : Type*} [LinearOrder κ]

/-- A stream entry in Johnson's heap representing the unevaluated product of a single term
`(fDeg, fCoeff)` of `f` with a nonempty remaining suffix `(gHeadDeg, gHeadCoeff) :: gTail` of `g`
(§4.2, `main.tex:210-213`). Advancing to `gTail` takes `O(1)` time and `0` space (`List.tail`). -/
@[ext]
structure JohnsonEntry (σ R : Type*) where
  /-- Fixed exponent of the multiplier term `f_i`. -/
  fDeg : σ →₀ ℕ
  /-- Fixed coefficient of the multiplier term `f_i`. -/
  fCoeff : R
  /-- Exponent of the current head term `g_j` in the suffix of `g`. -/
  gHeadDeg : σ →₀ ℕ
  /-- Coefficient of the current head term `g_j` in the suffix of `g`. -/
  gHeadCoeff : R
  /-- Remaining tail `(g_{j+1}, ...)` of `g`. -/
  gTail : List ((σ →₀ ℕ) × R)

/-- Current product monomial `deg(f_i) + deg(g_j)` at the head of a `JohnsonEntry`. -/
noncomputable def JohnsonEntry.curDeg (e : JohnsonEntry σ R) : σ →₀ ℕ :=
  e.fDeg + e.gHeadDeg

/-- Current product coefficient `c(f_i) * c(g_j)` at the head of a `JohnsonEntry`. -/
def JohnsonEntry.curCoeff [Mul R] (e : JohnsonEntry σ R) : R :=
  e.fCoeff * e.gHeadCoeff

/-- Number of unextracted product pairs remaining in `e`. -/
def JohnsonEntry.remaining (e : JohnsonEntry σ R) : ℕ :=
  e.gTail.length + 1

/-- Semantic polynomial denoted by a `JohnsonEntry`. -/
noncomputable def JohnsonEntry.toMvPoly [CommSemiring R] (e : JohnsonEntry σ R) :
    MvPolynomial σ R :=
  MvPolynomial.monomial e.fDeg e.fCoeff * listToMvPoly ((e.gHeadDeg, e.gHeadCoeff) :: e.gTail)

/-- Order invariant on a `JohnsonEntry`: its remaining suffix of `g` is strictly decreasing
under `key`. -/
def JohnsonEntry.IsSorted (key : (σ →₀ ℕ) → κ) (e : JohnsonEntry σ R) : Prop :=
  List.Pairwise (fun a b ↦ key b.1 < key a.1) ((e.gHeadDeg, e.gHeadCoeff) :: e.gTail)

/-- Advance a `JohnsonEntry` to the tail of `g` in `O(1)` time (`CDR`, `main.tex:210`). -/
def JohnsonEntry.next (e : JohnsonEntry σ R) : Option (JohnsonEntry σ R) :=
  match e.gTail with
  | [] => none
  | (d, c) :: rest => some ⟨e.fDeg, e.fCoeff, d, c, rest⟩

/-- Heap sort key `key (deg(f_i) + deg(g_j))` for a `JohnsonEntry`. -/
noncomputable def entryKey (key : (σ →₀ ℕ) → κ) (e : JohnsonEntry σ R) : κ :=
  key e.curDeg

/-- Total number of unextracted product pairs remaining across all entries in a Johnson heap. -/
def heapRemaining {key : (σ →₀ ℕ) → κ} (h : BinaryMaxHeap (entryKey (R := R) key)) : ℕ :=
  (h.data.toList.map JohnsonEntry.remaining).sum

/-- Characterization of `heapRemaining` as the sum of entry remaining counts. -/
theorem heapRemaining_eq {key : (σ →₀ ℕ) → κ} (h : BinaryMaxHeap (entryKey (R := R) key)) :
    heapRemaining h = (h.data.toList.map JohnsonEntry.remaining).sum := by
  simp [heapRemaining]

/-- Semantic multivariate polynomial represented by a Johnson heap of unevaluated streams. -/
noncomputable def heapToMvPoly [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (h : BinaryMaxHeap (entryKey (R := R) key)) : MvPolynomial σ R :=
  (h.data.toList.map JohnsonEntry.toMvPoly).sum

/-- Characterization of `heapToMvPoly` as the sum of entry polynomials. -/
theorem heapToMvPoly_eq [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (h : BinaryMaxHeap (entryKey (R := R) key)) :
    heapToMvPoly h = (h.data.toList.map JohnsonEntry.toMvPoly).sum := by
  simp [heapToMvPoly]

/-- Every entry in the heap has its `g`-suffix strictly decreasing under `key`. -/
def HeapEntriesSorted (key : (σ →₀ ℕ) → κ)
    (h : BinaryMaxHeap (entryKey (R := R) key)) : Prop :=
  ∀ e ∈ h.data.toList, e.IsSorted key

/-- Characterization of `HeapEntriesSorted`. -/
theorem heapEntriesSorted_iff (key : (σ →₀ ℕ) → κ)
    (h : BinaryMaxHeap (entryKey (R := R) key)) :
    HeapEntriesSorted key h ↔ ∀ e ∈ h.data.toList, e.IsSorted key := by
  simp [HeapEntriesSorted]

private theorem entry_next_none_spec [CommSemiring R] {e : JohnsonEntry σ R}
    (hnone : e.next = none) :
    e.remaining = 1 ∧ e.toMvPoly = MvPolynomial.monomial e.curDeg e.curCoeff := by
  cases ht : e.gTail with
  | nil =>
      refine ⟨by simp [JohnsonEntry.remaining, ht], ?_⟩
      simp [JohnsonEntry.toMvPoly, JohnsonEntry.curDeg, JohnsonEntry.curCoeff, ht,
        MvPolynomial.monomial_mul_monomial]
  | cons p ps =>
      simp [JohnsonEntry.next, ht] at hnone

private theorem entry_next_some_spec [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    {e e' : JohnsonEntry σ R} (hsome : e.next = some e') :
    e'.remaining + 1 = e.remaining ∧
    e.toMvPoly = MvPolynomial.monomial e.curDeg e.curCoeff + e'.toMvPoly ∧
    (e.IsSorted key → e'.IsSorted key ∧ key e'.curDeg < key e.curDeg) := by
  cases ht : e.gTail with
  | nil => simp [JohnsonEntry.next, ht] at hsome
  | cons p ps =>
      rcases p with ⟨d, c⟩
      simp only [JohnsonEntry.next, ht, Option.some.injEq] at hsome
      subst hsome
      refine ⟨by simp [JohnsonEntry.remaining, ht], ?_, ?_⟩
      · simp only [JohnsonEntry.toMvPoly, JohnsonEntry.curDeg, JohnsonEntry.curCoeff, ht,
          listToMvPoly_cons, mul_add, MvPolynomial.monomial_mul_monomial]
      · intro hsort
        simp only [JohnsonEntry.IsSorted, ht, List.pairwise_cons] at hsort ⊢
        refine ⟨hsort.2, ?_⟩
        exact hadd e.fDeg d e.gHeadDeg (hsort.1 (d, c) (by simp))

/-- Permutation invariance of mapped sums over lists. -/
theorem list_sum_map_perm {α M : Type*} [AddCommMonoid M] {l₁ l₂ : List α}
    (f : α → M) (h : l₁.Perm l₂) : (l₁.map f).sum = (l₂.map f).sum :=
  (h.map f).sum_eq

/-- Insert a list of `JohnsonEntry`s into a binary max-heap, returning `(heap, comparisons)`. -/
noncomputable def pushEntriesWithCost (key : (σ →₀ ℕ) → κ) :
    List (JohnsonEntry σ R) → BinaryMaxHeap (entryKey (R := R) key) →
      BinaryMaxHeap (entryKey (R := R) key) × ℕ
  | [], h => (h, 0)
  | e :: es, h =>
      let step := h.pushWithCost e
      let tail := pushEntriesWithCost key es step.1
      (tail.1, step.2 + tail.2)

/-- Specification of `pushEntriesWithCost`: size, permutation preservation, and `n log n` build
comparison bound. -/
theorem pushEntriesWithCost_spec (key : (σ →₀ ℕ) → κ)
    (es : List (JohnsonEntry σ R)) (h : BinaryMaxHeap (entryKey (R := R) key)) :
    let out := pushEntriesWithCost key es h
    out.1.size = h.size + es.length ∧
    out.1.data.toList.Perm (es ++ h.data.toList) ∧
    out.2 ≤ es.length * Nat.log 2 (h.size + es.length) := by
  induction es generalizing h with
  | nil => simp [pushEntriesWithCost]
  | cons e es ih =>
      dsimp only [pushEntriesWithCost]
      have h1 := h.pushWithCost_spec e
      have h2 := ih (h.pushWithCost e).1
      have hsz : (h.pushWithCost e).1.size + es.length = h.size + (e :: es).length := by
        simp only [List.length_cons]; omega
      refine ⟨by omega, ?_, ?_⟩
      · have hp1 : ((h.pushWithCost e).1.data.toList).Perm (e :: h.data.toList) := h1.2.1
        have hp2 : (es ++ (h.pushWithCost e).1.data.toList).Perm (es ++ (e :: h.data.toList)) :=
          List.Perm.append_left es hp1
        have hp3 : (es ++ (e :: h.data.toList)).Perm (e :: (es ++ h.data.toList)) :=
          List.perm_middle
        exact h2.2.1.trans (hp2.trans hp3)
      · have hlog1 : Nat.log 2 (h.size + 1) ≤ Nat.log 2 (h.size + (es.length + 1)) :=
          Nat.log_mono_right (by omega)
        have hcost1 : (h.pushWithCost e).2 ≤ Nat.log 2 (h.size + (es.length + 1)) :=
          le_trans h1.2.2 hlog1
        have hsz' : (h.pushWithCost e).1.size + es.length = h.size + (es.length + 1) := by
          simp only [List.length_cons] at hsz; exact hsz
        have hcost2 : (pushEntriesWithCost key es (h.pushWithCost e).1).2 ≤
            es.length * Nat.log 2 (h.size + (es.length + 1)) := by
          rw [hsz'] at h2; exact h2.2.2
        simp only [List.length_cons]
        have hmul : (es.length + 1) * Nat.log 2 (h.size + (es.length + 1)) =
            es.length * Nat.log 2 (h.size + (es.length + 1)) +
              Nat.log 2 (h.size + (es.length + 1)) := by ring
        omega

/-- Extract the maximum-key product pair `(curDeg, curCoeff)` from a non-empty Johnson heap and
advance its stream in-place (`replaceMaxWithCost` if its `g`-tail is non-empty, else
`popMaxWithCost`), returning `(pair, nextHeap, comparisons)`. -/
noncomputable def popJohnsonPairWithCost [Mul R] (key : (σ →₀ ℕ) → κ)
    (h : BinaryMaxHeap (entryKey (R := R) key)) (hne : 0 < h.size) :
    ((σ →₀ ℕ) × R) × BinaryMaxHeap (entryKey (R := R) key) × ℕ :=
  let top := h.data[0]'hne
  match top.next with
  | some e' =>
      let res := h.replaceMaxWithCost hne e'
      ((top.curDeg, top.curCoeff), res.2.1, res.2.2)
  | none =>
      let res := h.popMaxWithCost hne
      ((top.curDeg, top.curCoeff), res.2.1, res.2.2)

/-- Specification of one Johnson heap extraction step. -/
theorem popJohnsonPairWithCost_spec [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    (h : BinaryMaxHeap (entryKey (R := R) key)) (hne : 0 < h.size)
    (hsort : HeapEntriesSorted key h) :
    let res := popJohnsonPairWithCost key h hne
    res.1 = ((h.data[0]'hne).curDeg, (h.data[0]'hne).curCoeff) ∧
    res.2.1.size ≤ h.size ∧
    heapRemaining res.2.1 + 1 = heapRemaining h ∧
    heapToMvPoly h = MvPolynomial.monomial res.1.1 res.1.2 + heapToMvPoly res.2.1 ∧
    HeapEntriesSorted key res.2.1 ∧
    (∀ e ∈ res.2.1.data.toList, key e.curDeg ≤ key res.1.1) ∧
    res.2.2 ≤ 2 * Nat.log 2 h.size := by
  dsimp only [popJohnsonPairWithCost]
  set top := h.data[0]'hne
  have htop_mem : top ∈ h.data.toList := by
    dsimp only [top]
    rw [← Array.getElem_toList hne]
    exact List.getElem_mem _
  have htop_sort : top.IsSorted key := hsort top htop_mem
  cases hnext : top.next with
  | none =>
      dsimp only
      obtain ⟨hrem1, hmv1⟩ := entry_next_none_spec hnext
      have hpop := h.popMaxWithCost_spec hne
      have hfst : (h.popMaxWithCost hne).1 = top := h.popMaxWithCost_fst hne
      have hperm : h.data.toList.Perm (top :: (h.popMaxWithCost hne).2.1.data.toList) := by
        simpa [hfst] using hpop.2.2.1
      refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, hpop.2.2.2⟩
      · have hsum := list_sum_map_perm JohnsonEntry.remaining hperm
        simp only [heapRemaining, hsum, List.map_cons, List.sum_cons, hrem1]
        omega
      · have hsum := list_sum_map_perm JohnsonEntry.toMvPoly hperm
        simp only [heapToMvPoly, hsum, List.map_cons, List.sum_cons, hmv1]
      · intro e he
        exact hsort e (hperm.symm.subset (List.mem_cons_of_mem top he))
      · intro e he
        have he_old : e ∈ h.data.toList := hperm.symm.subset (List.mem_cons_of_mem top he)
        simpa [entryKey, hfst] using hpop.1 e he_old
  | some e' =>
      dsimp only
      obtain ⟨hrem', hmv', hsort_lt⟩ := entry_next_some_spec hadd hnext
      obtain ⟨he'_sort, he'_lt⟩ := hsort_lt htop_sort
      have hrep := h.replaceMaxWithCost_spec hne e'
      have hfst : (h.replaceMaxWithCost hne e').1 = top := h.replaceMaxWithCost_fst hne e'
      have hperm : (e' :: h.data.toList).Perm
          (top :: (h.replaceMaxWithCost hne e').2.1.data.toList) := by
        simpa [hfst] using hrep.2.2.1
      refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, hrep.2.2.2⟩
      · have hsum := list_sum_map_perm JohnsonEntry.remaining hperm
        simp only [List.map_cons, List.sum_cons] at hsum
        change ((h.replaceMaxWithCost hne e').2.1.data.toList.map
          JohnsonEntry.remaining).sum + 1 =
          (h.data.toList.map JohnsonEntry.remaining).sum
        omega
      · have hperm_pop := h.popMaxWithCost_spec hne
        have hfst_pop : (h.popMaxWithCost hne).1 = top := h.popMaxWithCost_fst hne
        have hperm_h : h.data.toList.Perm (top :: (h.popMaxWithCost hne).2.1.data.toList) := by
          simpa [hfst_pop] using hperm_pop.2.2.1
        have hperm_tail : (e' :: (h.popMaxWithCost hne).2.1.data.toList).Perm
            (h.replaceMaxWithCost hne e').2.1.data.toList := by
          have h1 : (top :: e' :: (h.popMaxWithCost hne).2.1.data.toList).Perm
              (e' :: h.data.toList) :=
            (List.Perm.swap e' top _).trans (List.Perm.cons e' hperm_h.symm)
          exact (List.perm_cons top).mp (h1.trans hperm)
        have hsum_h := list_sum_map_perm JohnsonEntry.toMvPoly hperm_h
        have hsum_tail := list_sum_map_perm JohnsonEntry.toMvPoly hperm_tail
        simp only [heapToMvPoly, hsum_h, ← hsum_tail, List.map_cons, List.sum_cons, hmv']
        ring
      · intro e he
        have hmem : e ∈ e' :: h.data.toList := hperm.symm.subset (List.mem_cons_of_mem top he)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | he_old
        · exact he'_sort
        · exact hsort e he_old
      · intro e he
        have hmem : e ∈ e' :: h.data.toList := hperm.symm.subset (List.mem_cons_of_mem top he)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | he_old
        · exact le_of_lt he'_lt
        · simpa [entryKey, hfst] using hrep.1 e he_old

/-- Strict termination measure drop for `popJohnsonPairWithCost`. -/
theorem popJohnsonPairWithCost_rem_lt [Mul R] {key : (σ →₀ ℕ) → κ}
    (h : BinaryMaxHeap (entryKey (R := R) key)) (hne : 0 < h.size) :
    heapRemaining (popJohnsonPairWithCost key h hne).2.1 < heapRemaining h := by
  dsimp only [popJohnsonPairWithCost]
  set top := h.data[0]'hne
  cases hnext : top.next with
  | none =>
      dsimp only
      have hrem1 : top.remaining = 1 := by
        cases ht : top.gTail with
        | nil => simp [JohnsonEntry.remaining, ht]
        | cons _ _ => simp [JohnsonEntry.next, ht] at hnext
      have hpop := h.popMaxWithCost_spec hne
      have hfst : (h.popMaxWithCost hne).1 = top := h.popMaxWithCost_fst hne
      have hperm : h.data.toList.Perm (top :: (h.popMaxWithCost hne).2.1.data.toList) := by
        simpa [hfst] using hpop.2.2.1
      have hsum := list_sum_map_perm JohnsonEntry.remaining hperm
      simp only [heapRemaining, hsum, List.map_cons, List.sum_cons, hrem1]
      omega
  | some e' =>
      dsimp only
      have hrem' : e'.remaining + 1 = top.remaining := by
        cases ht : top.gTail with
        | nil => simp [JohnsonEntry.next, ht] at hnext
        | cons p ps =>
            rcases p with ⟨d, c⟩
            simp only [JohnsonEntry.next, ht, Option.some.injEq] at hnext
            subst hnext
            simp [JohnsonEntry.remaining, ht]
      have hrep := h.replaceMaxWithCost_spec hne e'
      have hfst : (h.replaceMaxWithCost hne e').1 = top := h.replaceMaxWithCost_fst hne e'
      have hperm : (e' :: h.data.toList).Perm
          (top :: (h.replaceMaxWithCost hne e').2.1.data.toList) := by
        simpa [hfst] using hrep.2.2.1
      have hsum := list_sum_map_perm JohnsonEntry.remaining hperm
      simp only [List.map_cons, List.sum_cons] at hsum
      change ((h.replaceMaxWithCost hne e').2.1.data.toList.map
        JohnsonEntry.remaining).sum <
        (h.data.toList.map JohnsonEntry.remaining).sum
      omega

/-- Drain all product pairs from a Johnson heap in non-increasing `key` order, returning
`(rawPairs, totalDrainComparisons)`. -/
noncomputable def drainJohnsonPairsWithCost [Mul R] (key : (σ →₀ ℕ) → κ)
    (h : BinaryMaxHeap (entryKey (R := R) key)) : List ((σ →₀ ℕ) × R) × ℕ :=
  if hne : 0 < h.size then
    let step := popJohnsonPairWithCost key h hne
    let tail := drainJohnsonPairsWithCost key step.2.1
    (step.1 :: tail.1, step.2.2 + tail.2)
  else
    ([], 0)
termination_by heapRemaining h
decreasing_by exact popJohnsonPairWithCost_rem_lt h hne

/-- An empty Johnson heap has `0` remaining pairs. -/
theorem heapRemaining_eq_zero_of_size_zero {key : (σ →₀ ℕ) → κ}
    (h : BinaryMaxHeap (entryKey (R := R) key)) (h0 : h.size = 0) :
    heapRemaining h = 0 := by
  have hnil : h.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
  simp [heapRemaining, hnil]

/-- An empty Johnson heap denotes the zero polynomial. -/
theorem heapToMvPoly_eq_zero_of_size_zero [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (h : BinaryMaxHeap (entryKey (R := R) key)) (h0 : h.size = 0) :
    heapToMvPoly h = 0 := by
  have hnil : h.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
  simp [heapToMvPoly, hnil]

private theorem drainJohnsonPairsWithCost_mem_le [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b)) :
    ∀ (n : ℕ) (h : BinaryMaxHeap (entryKey (R := R) key)),
      heapRemaining h = n → HeapEntriesSorted key h →
      ∀ (k : κ), (∀ e ∈ h.data.toList, key e.curDeg ≤ k) →
        ∀ p ∈ (drainJohnsonPairsWithCost key h).1, key p.1 ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro h hn hsort k hk p hp
      rw [drainJohnsonPairsWithCost] at hp
      by_cases hne : 0 < h.size
      · simp only [hne, ↓reduceDIte, List.mem_cons] at hp
        have hspec := popJohnsonPairWithCost_spec hadd h hne hsort
        rcases hp with rfl | hptail
        · rw [hspec.1]
          have htop_mem : h.data[0]'hne ∈ h.data.toList := by
            rw [← Array.getElem_toList hne]; exact List.getElem_mem _
          exact hk _ htop_mem
        · have hle_k : ∀ e ∈ (popJohnsonPairWithCost key h hne).2.1.data.toList,
              key e.curDeg ≤ k := by
            intro e he
            have h1 := hspec.2.2.2.2.2.1 e he
            have htop_mem : h.data[0]'hne ∈ h.data.toList := by
              rw [← Array.getElem_toList hne]; exact List.getElem_mem _
            rw [hspec.1] at h1
            exact le_trans h1 (hk _ htop_mem)
          exact ih (heapRemaining (popJohnsonPairWithCost key h hne).2.1)
            (by omega) _ rfl hspec.2.2.2.2.1 k hle_k p hptail
      · simp only [hne, ↓reduceDIte, List.not_mem_nil] at hp

/-- Specification of `drainJohnsonPairsWithCost`: exact extraction count `heapRemaining h`,
semantic equality with `heapToMvPoly h`, non-increasing `key` order, and comparison bound
`2 * heapRemaining h * Nat.log 2 h.size`. -/
theorem drainJohnsonPairsWithCost_spec [CommSemiring R] {key : (σ →₀ ℕ) → κ}
    (hadd : ∀ d a b, key a < key b → key (d + a) < key (d + b))
    (h : BinaryMaxHeap (entryKey (R := R) key)) (hsort : HeapEntriesSorted key h) :
    let res := drainJohnsonPairsWithCost key h
    res.1.length = heapRemaining h ∧
    listToMvPoly res.1 = heapToMvPoly h ∧
    List.Pairwise (fun a b ↦ key b.1 ≤ key a.1) res.1 ∧
    res.2 ≤ 2 * heapRemaining h * Nat.log 2 h.size := by
  induction hn : heapRemaining h using Nat.strong_induction_on generalizing h with
  | ind n ih =>
      rw [drainJohnsonPairsWithCost]
      by_cases hne : 0 < h.size
      · simp only [hne, ↓reduceDIte]
        have hspec := popJohnsonPairWithCost_spec hadd h hne hsort
        set step := popJohnsonPairWithCost key h hne
        obtain ⟨hlen, hmv, hpw, hcost⟩ := ih (heapRemaining step.2.1) (by omega) step.2.1
          hspec.2.2.2.2.1 rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [listToMvPoly_cons, hmv, hspec.2.2.2.1]
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro p hp
          exact drainJohnsonPairsWithCost_mem_le hadd _ step.2.1 rfl hspec.2.2.2.2.1
            (key step.1.1) hspec.2.2.2.2.2.1 p hp
        · have hlog : Nat.log 2 step.2.1.size ≤ Nat.log 2 h.size :=
            Nat.log_mono_right hspec.2.1
          have htail_le : (drainJohnsonPairsWithCost key step.2.1).2 ≤
              2 * heapRemaining step.2.1 * Nat.log 2 h.size :=
            le_trans hcost (Nat.mul_le_mul_left _ hlog)
          have hrem_eq : n = heapRemaining step.2.1 + 1 := by omega
          have hmul : 2 * n * Nat.log 2 h.size =
              2 * Nat.log 2 h.size + 2 * heapRemaining step.2.1 * Nat.log 2 h.size := by
            rw [hrem_eq]; ring
          have hstep_le : step.2.2 ≤ 2 * Nat.log 2 h.size := hspec.2.2.2.2.2.2
          omega
      · simp only [hne, ↓reduceDIte]
        have h0 : h.size = 0 := by omega
        have hn0 : n = 0 := by rw [← hn]; exact heapRemaining_eq_zero_of_size_zero h h0
        refine ⟨by simp [hn0], by simp [heapToMvPoly_eq_zero_of_size_zero h h0],
          List.Pairwise.nil, Nat.zero_le _⟩

/-- Combine consecutive equal-key monomial pairs in a non-increasing `key`-sorted stream,
dropping entries whose combined coefficient cancels to `0` (§4.2, `main.tex:213`). -/
def combineRunsAux [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ) (d : σ →₀ ℕ) (c : R) :
    List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R)
  | [] => if c = 0 then [] else [(d, c)]
  | (d', c') :: rest =>
      if key d' = key d then
        combineRunsAux key d (c + c') rest
      else if c = 0 then
        combineRunsAux key d' c' rest
      else
        (d, c) :: combineRunsAux key d' c' rest

/-- Combine consecutive equal-key monomial runs in a non-increasing `key`-sorted stream. -/
def combineRuns [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ) :
    List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R)
  | [] => []
  | (d, c) :: rest => combineRunsAux key d c rest

/-- `combineRuns` on the empty list returns `[]`. -/
@[simp]
theorem combineRuns_nil [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ) :
    combineRuns (R := R) key [] = [] := by
  simp [combineRuns]

/-- `combineRuns` on a nonempty list delegates to `combineRunsAux`. -/
@[simp]
theorem combineRuns_cons [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (d : σ →₀ ℕ) (c : R) (rest : List ((σ →₀ ℕ) × R)) :
    combineRuns key ((d, c) :: rest) = combineRunsAux key d c rest := by
  simp [combineRuns]

/-- Base case of `combineRunsAux` on the empty tail. -/
@[simp]
theorem combineRunsAux_nil [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (d : σ →₀ ℕ) (c : R) :
    combineRunsAux key d c [] = if c = 0 then [] else [(d, c)] := by
  simp [combineRunsAux]

/-- Cons step of `combineRunsAux` when the next monomial has the same key. -/
theorem combineRunsAux_cons_eq [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (d d' : σ →₀ ℕ) (c c' : R) (rest : List ((σ →₀ ℕ) × R)) (h : key d' = key d) :
    combineRunsAux key d c ((d', c') :: rest) = combineRunsAux key d (c + c') rest := by
  simp [combineRunsAux, h]

/-- Cons step of `combineRunsAux` when keys differ and the accumulated coefficient is zero. -/
theorem combineRunsAux_cons_ne_zero [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (d d' : σ →₀ ℕ) (c' : R) (rest : List ((σ →₀ ℕ) × R)) (h : key d' ≠ key d) :
    combineRunsAux key d 0 ((d', c') :: rest) = combineRunsAux key d' c' rest := by
  simp [combineRunsAux, h]

/-- Cons step of `combineRunsAux` when keys differ and the accumulated coefficient is nonzero. -/
theorem combineRunsAux_cons_ne_ne [AddZeroClass R] [DecidableEq R] (key : (σ →₀ ℕ) → κ)
    (d d' : σ →₀ ℕ) (c c' : R) (rest : List ((σ →₀ ℕ) × R))
    (h : key d' ≠ key d) (hc : c ≠ 0) :
    combineRunsAux key d c ((d', c') :: rest) = (d, c) :: combineRunsAux key d' c' rest := by
  simp [combineRunsAux, h, hc]

private theorem combineRunsAux_toMvPoly [CommSemiring R] [DecidableEq R]
    {key : (σ →₀ ℕ) → κ} (hinj : Function.Injective key)
    (d : σ →₀ ℕ) (c : R) (rest : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (combineRunsAux key d c rest) =
      MvPolynomial.monomial d c + listToMvPoly rest := by
  induction rest generalizing d c with
  | nil =>
      dsimp only [combineRunsAux]
      by_cases hc : c = 0 <;> simp [hc]
  | cons p ps ih =>
      rcases p with ⟨d', c'⟩
      dsimp only [combineRunsAux]
      by_cases hd : key d' = key d
      · have hdeq : d' = d := hinj hd
        subst hdeq
        simp only [↓reduceIte, ih, listToMvPoly_cons, map_add]
        ring
      · simp only [hd, ↓reduceIte]
        by_cases hc : c = 0
        · simp only [hc, ↓reduceIte, ih, listToMvPoly_cons, map_zero, zero_add]
        · simp only [hc, ↓reduceIte, listToMvPoly_cons, ih]

/-- `combineRuns` preserves the denoted multivariate polynomial whenever `key` is injective. -/
theorem combineRuns_toMvPoly [CommSemiring R] [DecidableEq R]
    {key : (σ →₀ ℕ) → κ} (hinj : Function.Injective key)
    (l : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (combineRuns key l) = listToMvPoly l := by
  cases l with
  | nil => simp [combineRuns]
  | cons p ps =>
      rcases p with ⟨d, c⟩
      simp [combineRuns, combineRunsAux_toMvPoly hinj]

private theorem combineRunsAux_allNonzero [AddZeroClass R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (d : σ →₀ ℕ) (c : R) (rest : List ((σ →₀ ℕ) × R)) :
    AllNonzero (combineRunsAux key d c rest) := by
  induction rest generalizing d c with
  | nil =>
      dsimp only [combineRunsAux]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]; exact allNonzero_nil
      · simp only [hc, ↓reduceIte]; exact (allNonzero_cons_iff (d, c) []).mpr ⟨hc, allNonzero_nil⟩
  | cons p ps ih =>
      rcases p with ⟨d', c'⟩
      dsimp only [combineRunsAux]
      by_cases hd : key d' = key d
      · simp only [hd, ↓reduceIte]; exact ih d (c + c')
      · simp only [hd, ↓reduceIte]
        by_cases hc : c = 0
        · simp only [hc, ↓reduceIte]; exact ih d' c'
        · simp only [hc, ↓reduceIte]
          exact (allNonzero_cons_iff (d, c) _).mpr ⟨hc, ih d' c'⟩

/-- Every term emitted by `combineRuns` has a nonzero coefficient. -/
theorem combineRuns_allNonzero [AddZeroClass R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (l : List ((σ →₀ ℕ) × R)) : AllNonzero (combineRuns key l) := by
  cases l with
  | nil => exact allNonzero_nil
  | cons p ps => exact combineRunsAux_allNonzero key p.1 p.2 ps

private theorem mem_combineRunsAux_fst [AddZeroClass R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (d : σ →₀ ℕ) (c : R) (rest : List ((σ →₀ ℕ) × R)) :
    ∀ u ∈ combineRunsAux key d c rest, u.1 = d ∨ u.1 ∈ rest.map Prod.fst := by
  induction rest generalizing d c with
  | nil =>
      intro u hu
      dsimp only [combineRunsAux] at hu
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte, List.not_mem_nil] at hu
      · simp only [hc, ↓reduceIte, List.mem_singleton] at hu
        exact Or.inl (by rw [hu])
  | cons p ps ih =>
      rcases p with ⟨d', c'⟩
      intro u hu
      dsimp only [combineRunsAux] at hu
      by_cases hd : key d' = key d
      · simp only [hd, ↓reduceIte] at hu
        rcases ih d (c + c') u hu with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · simp only [hd, ↓reduceIte] at hu
        by_cases hc : c = 0
        · simp only [hc, ↓reduceIte] at hu
          rcases ih d' c' u hu with heq | hmem
          · exact Or.inr (by simp [heq])
          · exact Or.inr (List.mem_cons_of_mem _ hmem)
        · simp only [hc, ↓reduceIte, List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact Or.inl rfl
          · rcases ih d' c' u hu with heq | hmem
            · exact Or.inr (by simp [heq])
            · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem combineRunsAux_pairwise [AddZeroClass R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (d : σ →₀ ℕ) (c : R) (rest : List ((σ →₀ ℕ) × R))
    (hpw : List.Pairwise (fun a b ↦ key b.1 ≤ key a.1) ((d, c) :: rest)) :
    List.Pairwise (fun a b ↦ key b.1 < key a.1) (combineRunsAux key d c rest) := by
  induction rest generalizing d c with
  | nil =>
      dsimp only [combineRunsAux]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]; exact List.Pairwise.nil
      · simp only [hc, ↓reduceIte]; exact List.pairwise_singleton _ _
  | cons p ps ih =>
      rcases p with ⟨d', c'⟩
      rw [List.pairwise_cons] at hpw
      have hpw_tail := hpw.2
      dsimp only [combineRunsAux]
      by_cases hd : key d' = key d
      · simp only [hd, ↓reduceIte]
        apply ih d (c + c')
        rw [List.pairwise_cons]
        exact ⟨fun t ht ↦ hpw.1 t (List.mem_cons_of_mem _ ht),
          (List.pairwise_cons.mp hpw_tail).2⟩
      · simp only [hd, ↓reduceIte]
        have hd'_le : key d' ≤ key d := hpw.1 (d', c') (by simp)
        have hd'_lt : key d' < key d := lt_of_le_of_ne hd'_le hd
        by_cases hc : c = 0
        · simp only [hc, ↓reduceIte]
          exact ih d' c' hpw_tail
        · simp only [hc, ↓reduceIte, List.pairwise_cons]
          refine ⟨?_, ih d' c' hpw_tail⟩
          intro u hu
          rcases mem_combineRunsAux_fst key d' c' ps u hu with heq | hmem
          · rw [heq]; exact hd'_lt
          · rcases List.mem_map.mp hmem with ⟨t, ht, ht_eq⟩
            rw [← ht_eq]
            exact lt_of_le_of_lt ((List.pairwise_cons.mp hpw_tail).1 t ht) hd'_lt

/-- `combineRuns` transforms any non-increasing `key`-sorted list into a strictly `key`-decreasing
list. -/
theorem combineRuns_pairwise [AddZeroClass R] [DecidableEq R]
    (key : (σ →₀ ℕ) → κ) (l : List ((σ →₀ ℕ) × R))
    (hpw : List.Pairwise (fun a b ↦ key b.1 ≤ key a.1) l) :
    List.Pairwise (fun a b ↦ key b.1 < key a.1) (combineRuns key l) := by
  cases l with
  | nil => simp [combineRuns]
  | cons p ps => exact combineRunsAux_pairwise key p.1 p.2 ps hpw

/-- Build initial `JohnsonEntry` streams from two term lists `fs` and `gs` (§4.2,
`main.tex:210-213`). -/
def johnsonEntriesFromLists (fs gs : List ((σ →₀ ℕ) × R)) : List (JohnsonEntry σ R) :=
  match gs with
  | [] => []
  | (g₀, b₀) :: gTail => fs.map fun t ↦ ⟨t.1, t.2, g₀, b₀, gTail⟩

/-- Length of `johnsonEntriesFromLists fs gs` is at most `fs.length`. -/
theorem johnsonEntriesFromLists_length_le (fs gs : List ((σ →₀ ℕ) × R)) :
    (johnsonEntriesFromLists fs gs).length ≤ fs.length := by
  cases gs with
  | nil => simp [johnsonEntriesFromLists]
  | cons _ _ => simp [johnsonEntriesFromLists]

/-- Total remaining product pairs across `johnsonEntriesFromLists fs gs` equals
`fs.length * gs.length`. -/
theorem johnsonEntriesFromLists_remaining (fs gs : List ((σ →₀ ℕ) × R)) :
    ((johnsonEntriesFromLists fs gs).map JohnsonEntry.remaining).sum =
      fs.length * gs.length := by
  cases gs with
  | nil => simp [johnsonEntriesFromLists]
  | cons p ps =>
      rcases p with ⟨g₀, b₀⟩
      simp only [johnsonEntriesFromLists, List.map_map, List.length_cons]
      have hconst : (fun t : (σ →₀ ℕ) × R ↦
          JohnsonEntry.remaining ⟨t.1, t.2, g₀, b₀, ps⟩) = fun _ ↦ ps.length + 1 := rfl
      change (fs.map (fun t ↦ JohnsonEntry.remaining ⟨t.1, t.2, g₀, b₀, ps⟩)).sum = _
      rw [hconst, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Semantic polynomial sum of `johnsonEntriesFromLists fs gs` equals
`listToMvPoly fs * listToMvPoly gs`. -/
theorem johnsonEntriesFromLists_toMvPoly [CommSemiring R] (fs gs : List ((σ →₀ ℕ) × R)) :
    ((johnsonEntriesFromLists fs gs).map JohnsonEntry.toMvPoly).sum =
      listToMvPoly fs * listToMvPoly gs := by
  cases gs with
  | nil => simp [johnsonEntriesFromLists]
  | cons p ps =>
      rcases p with ⟨g₀, b₀⟩
      induction fs with
      | nil => simp [johnsonEntriesFromLists]
      | cons t ts ih =>
          simp only [johnsonEntriesFromLists, List.map_cons, List.sum_cons, listToMvPoly_cons,
            add_mul] at ih ⊢
          rw [ih]
          simp [JohnsonEntry.toMvPoly, listToMvPoly_cons]

/-- Every entry in `johnsonEntriesFromLists fs gs` is `key`-sorted when `gs` is strictly
`key`-decreasing. -/
theorem johnsonEntriesFromLists_sorted (key : (σ →₀ ℕ) → κ)
    (fs gs : List ((σ →₀ ℕ) × R))
    (hgs : List.Pairwise (fun a b ↦ key b.1 < key a.1) gs) :
    ∀ e ∈ johnsonEntriesFromLists fs gs, e.IsSorted key := by
  cases gs with
  | nil => intro e he; simp [johnsonEntriesFromLists] at he
  | cons p ps =>
      rcases p with ⟨g₀, b₀⟩
      intro e he
      simp only [johnsonEntriesFromLists, List.mem_map] at he
      rcases he with ⟨t, _, rfl⟩
      exact hgs

end JohnsonHeapCore

section JohnsonMultiplication

variable {σ R : Type*}

/-- **Section 4.2 Johnson's Heap-Based Sparse Polynomial Multiplication (`main.tex:206-215`)**:
builds a balanced binary max-heap of at most `#f` streams `f_i × g`, extracts all `#f * #g`
product pairs in descending monomial order, combines equal-monomial coefficients, and returns
`(product, extractions, comparisons)`. -/
noncomputable def johnsonMulWithCost (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (f g : MvSparsePoly m R) : MvSparsePoly m R × ℕ × ℕ :=
  let entries := johnsonEntriesFromLists f.terms g.terms
  let built := pushEntriesWithCost m.toSyn entries (BinaryMaxHeap.empty _)
  let drained := drainJohnsonPairsWithCost m.toSyn built.1
  let combined := combineRuns m.toSyn drained.1
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hsort_entries := johnsonEntriesFromLists_sorted m.toSyn f.terms g.terms
    ((strictDesc_iff m g.terms).mp g.sorted)
  have hbuilt := pushEntriesWithCost_spec m.toSyn entries (BinaryMaxHeap.empty _)
  have hheap_sort : HeapEntriesSorted m.toSyn built.1 := by
    intro e he
    have hmem : e ∈ entries ++ (BinaryMaxHeap.empty _).data.toList := hbuilt.2.1.subset he
    simp only [BinaryMaxHeap.empty_data, List.toList_toArray, List.append_nil] at hmem
    exact hsort_entries e hmem
  have hdrain := drainJohnsonPairsWithCost_spec hadd built.1 hheap_sort
  have hpw := combineRuns_pairwise m.toSyn drained.1 hdrain.2.2.1
  let prodPoly : MvSparsePoly m R :=
    ⟨combined, (strictDesc_iff m combined).mpr hpw, combineRuns_allNonzero m.toSyn drained.1⟩
  (prodPoly, drained.1.length, built.2 + drained.2)

/-- **Section 4.2 Correctness and `#f #g log #f` Complexity of Johnson Multiplication
(`main.tex:213`)**:
1. `product.toMvPoly = f.toMvPoly * g.toMvPoly` and `product = f * g`;
2. exact extraction count equals `f.numTerms * g.numTerms`;
3. total heap comparisons are at most
   `f.numTerms * Nat.log 2 f.numTerms + 2 * f.numTerms * g.numTerms * Nat.log 2 f.numTerms`
   (in particular `≤ 3 * f.numTerms * g.numTerms * Nat.log 2 f.numTerms` when `1 ≤ g.numTerms`). -/
theorem johnsonMulWithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (f g : MvSparsePoly m R) :
    let res := johnsonMulWithCost m f g
    res.1.toMvPoly = f.toMvPoly * g.toMvPoly ∧
    res.1 = f * g ∧
    res.2.1 = f.numTerms * g.numTerms ∧
    res.2.2 ≤ f.numTerms * Nat.log 2 f.numTerms +
      2 * f.numTerms * g.numTerms * Nat.log 2 f.numTerms := by
  dsimp only [johnsonMulWithCost]
  let entries := johnsonEntriesFromLists f.terms g.terms
  let built := pushEntriesWithCost m.toSyn entries (BinaryMaxHeap.empty _)
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hsort_entries := johnsonEntriesFromLists_sorted m.toSyn f.terms g.terms
    ((strictDesc_iff m g.terms).mp g.sorted)
  have hbuilt := pushEntriesWithCost_spec m.toSyn entries (BinaryMaxHeap.empty _)
  have hperm_entries : built.1.data.toList.Perm entries := by
    simpa [BinaryMaxHeap.empty_data] using hbuilt.2.1
  have hheap_sort : HeapEntriesSorted m.toSyn built.1 := by
    intro e he
    exact hsort_entries e (hperm_entries.subset he)
  have hdrain := drainJohnsonPairsWithCost_spec hadd built.1 hheap_sort
  have hrem : heapRemaining built.1 = f.numTerms * g.numTerms := by
    rw [heapRemaining, list_sum_map_perm JohnsonEntry.remaining hperm_entries,
      johnsonEntriesFromLists_remaining, MvSparsePoly.numTerms_eq_length,
      MvSparsePoly.numTerms_eq_length]
  have hmv_heap : heapToMvPoly built.1 = f.toMvPoly * g.toMvPoly := by
    rw [heapToMvPoly, list_sum_map_perm JohnsonEntry.toMvPoly hperm_entries,
      johnsonEntriesFromLists_toMvPoly, MvSparsePoly.toMvPoly_eq_listToMvPoly,
      MvSparsePoly.toMvPoly_eq_listToMvPoly]
  have hto : (johnsonMulWithCost m f g).1.toMvPoly = f.toMvPoly * g.toMvPoly := by
    rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
    change listToMvPoly (combineRuns m.toSyn (drainJohnsonPairsWithCost m.toSyn built.1).1) = _
    rw [combineRuns_toMvPoly m.toSyn.injective, hdrain.2.1, hmv_heap]
  have hsz_eq : built.1.size = entries.length := by
    simpa [built, BinaryMaxHeap.empty_size] using hbuilt.1
  have hlen_le : entries.length ≤ f.numTerms := by
    rw [MvSparsePoly.numTerms_eq_length]
    exact johnsonEntriesFromLists_length_le f.terms g.terms
  have hsz_le : built.1.size ≤ f.numTerms := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hto
  · apply MvSparsePoly.toMvPoly_injective
    exact hto.trans (MvSparsePoly.toMvPoly_mulNaive f g).symm
  · change (drainJohnsonPairsWithCost m.toSyn built.1).1.length = f.numTerms * g.numTerms
    rw [hdrain.1, hrem]
  · have hlog_e : Nat.log 2 entries.length ≤ Nat.log 2 f.numTerms :=
      Nat.log_mono_right hlen_le
    have hlog_sz : Nat.log 2 built.1.size ≤ Nat.log 2 f.numTerms :=
      Nat.log_mono_right hsz_le
    have hcost_init : built.2 ≤ f.numTerms * Nat.log 2 f.numTerms := by
      have h1 : built.2 ≤ entries.length * Nat.log 2 entries.length := by
        simpa [built, BinaryMaxHeap.empty_size] using hbuilt.2.2
      exact le_trans h1 (Nat.mul_le_mul hlen_le hlog_e)
    have hcost_drain : (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤
        2 * f.numTerms * g.numTerms * Nat.log 2 f.numTerms := by
      have h1 : (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤
          2 * (f.numTerms * g.numTerms) * Nat.log 2 built.1.size := by
        simpa [hrem] using hdrain.2.2.2
      have h2 := Nat.mul_le_mul_left (2 * (f.numTerms * g.numTerms)) hlog_sz
      have h3 : 2 * (f.numTerms * g.numTerms) * Nat.log 2 f.numTerms =
          2 * f.numTerms * g.numTerms * Nat.log 2 f.numTerms := by ring
      omega
    change built.2 + (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤ _
    omega

end JohnsonMultiplication

end Papers.arxiv_2408_04564
