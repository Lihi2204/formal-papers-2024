module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Wang, "A remark on conditional entropy", arXiv:2404.02167v1,
https://arxiv.org/abs/2404.02167v1. Original paper copyright (c) 2024 Adam Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.MarkovChain.TimeReversal

/-!
# Conditional Sequence Entropy and Time-Reversal Context Distributions: Definitions

Foundational definitions and algebraic identities for fixed-context sequential models over finite
alphabets, following Adam Wang, *A remark on conditional entropy* (`arXiv:2404.02167v1`,
`diren.tex`).

## Main declarations

- **Sequence reversal**: `revSeq`, `revSeq_def`, `revSeq_apply`, `revSeq_revSeq`, `revSeq_inj`,
  `revSeq_eq_iff`, `revSeqEquiv`, `revSeqEquiv_def`, `revSeqEquiv_apply`,
  `revSeqEquiv_symm_apply`, `revSeq_eq_revPrefix`, `revSeq_snoc`, `revSeq_cons`, `init_revSeq`,
  `tail_revSeq`, `revSeq_last`, `revSeq_zero`.
- **Sliding windows and boundary tuples**: `seqWindow`, `seqWindow_def`, `seqWindow_apply`,
  `firstTuple`, `firstTuple_def`, `firstTuple_apply`, `lastTuple`, `lastTuple_def`,
  `lastTuple_apply`, `seqWindow_zero`, `seqWindow_last`, `init_seqWindow_succ`,
  `tail_seqWindow_succ`, `seqWindow_revSeq`, `firstTuple_revSeq`, `lastTuple_revSeq`,
  `lastTuple_eq_firstTuple_of_eq`.
- **Empirical occurrence counts**: `tupleCount`, `tupleCount_def`, `tupleCount_eq_sum_ite`,
  `tupleCount_pos_iff`, `tupleCount_revSeq`, `sum_tupleCount_mul`, `prefixTupleCount`,
  `prefixTupleCount_def`, `prefixTupleCount_eq_sum_ite`, `sum_tupleCount_snoc`,
  `prefixTupleCount_add_ite_eq_tupleCount`, `sum_prefixTupleCount_sub_revSeq`.
- **Joint, stationary, and reverse context distributions**: `jointDist`, `jointDist_def`,
  `jointDist_apply`, `jointDist_snoc`, `jointDist_nonneg`, `isProbDist_jointDist`,
  `sum_jointDist_snoc`, `IsStationaryContext`, `isStationaryContext_def`,
  `isStationaryContext_iff`, `isStationaryContext_zero`, `revMarginal`, `revMarginal_def`,
  `revMarginal_apply`, `revMarginal_revMarginal`, `isProbDist_revMarginal`, `revCondDist`,
  `revCondDist_def`, `revCondDist_of_pos`, `revCondDist_nonneg`, `isProbDist_revCondDist`,
  `jointDist_revCondDist_revMarginal`, `isStationaryContext_rev`, `revCondDist_revCondDist_of_pos`.
- **Sequence conditional entropy and process boundary bound**: `seqCondEntropy`,
  `seqCondEntropy_def`, `seqCondEntropy_of_le`, `seqCondEntropy_eq_sum_tupleCount`,
  `avgSeqCondEntropy`, `avgSeqCondEntropy_def`, `processEntropyBound`,
  `processEntropyBound_def`, `processEntropyBound_nonneg`, `neg_log_le_processEntropyBound`,
  `processEntropyBound_revMarginal`, `markovEntropyRate_finOne_eq`.

## Source correspondence

Corresponds to the setup and initial entropy decomposition in Section 1 of
`diren.tex` (`arXiv:2404.02167v1`, lines 40–88):
- Reverse conditional and marginal context distributions $\hat{p}$: `jointDist`,
  `IsStationaryContext`, `revMarginal`, `revCondDist`, `jointDist_revCondDist_revMarginal`,
  `isStationaryContext_rev`, `revCondDist_revCondDist_of_pos`.
- Reversed sequence $\hat{S}$ and boundary $n$-tuples $\vec{x}_f, \vec{x}_l$: `revSeq`,
  `revSeqEquiv`, `seqWindow`, `firstTuple`, `lastTuple`.
- Empirical tuple counts $\#_{S,n+1}(s_0 \cdots s_n)$ and $\#_{S,n+1}(s_0 \cdots s_{n-1})$:
  `tupleCount`, `prefixTupleCount`, `sum_tupleCount_snoc`,
  `prefixTupleCount_add_ite_eq_tupleCount`, `sum_prefixTupleCount_sub_revSeq`.
- Sequence conditional entropy $H_M(S)$, average conditional entropy $\frac{1}{N} H_M(S)$, and
  the process boundary constant $C$: `seqCondEntropy`, `avgSeqCondEntropy`,
  `processEntropyBound`, `markovEntropyRate_finOne_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace InformationTheory.SequenceEntropy

/-! ### 1. Sequence reversal -/

/-- Time-reversal $\hat{S}$ of a finite sequence $S : \mathrm{Fin}\,N \to X$, defined by
$\hat{S}(i) = S(N - 1 - i)$. -/
def revSeq {N : ℕ} {X : Type*} (S : Fin N → X) : Fin N → X :=
  fun i ↦ S i.rev

/-- Definitional unfolding of `revSeq`. -/
lemma revSeq_def {N : ℕ} {X : Type*} (S : Fin N → X) :
    revSeq S = fun i ↦ S i.rev := rfl

/-- Coordinate evaluation of `revSeq`. -/
@[simp, grind =]
lemma revSeq_apply {N : ℕ} {X : Type*} (S : Fin N → X) (i : Fin N) :
    revSeq S i = S i.rev := rfl

/-- Reversing a sequence twice recovers the original sequence. -/
@[simp]
lemma revSeq_revSeq {N : ℕ} {X : Type*} (S : Fin N → X) :
    revSeq (revSeq S) = S := by
  ext i
  simp

/-- Sequence reversal `revSeq` is injective. -/
lemma revSeq_inj {N : ℕ} {X : Type*} :
    Function.Injective (revSeq (N := N) (X := X)) := by
  intro S T h
  have h' := congrArg revSeq h
  simpa using h'

/-- Two reversed sequences coincide if and only if the original sequences coincide. -/
@[simp]
lemma revSeq_eq_iff {N : ℕ} {X : Type*} {S T : Fin N → X} :
    revSeq S = revSeq T ↔ S = T :=
  revSeq_inj.eq_iff

/-- Sequence reversal as an involutive equivalence on `Fin N → X`. -/
def revSeqEquiv (N : ℕ) (X : Type*) : (Fin N → X) ≃ (Fin N → X) where
  toFun := revSeq
  invFun := revSeq
  left_inv := revSeq_revSeq
  right_inv := revSeq_revSeq

/-- Definitional unfolding of `revSeqEquiv`. -/
lemma revSeqEquiv_def (N : ℕ) (X : Type*) :
    revSeqEquiv N X =
      { toFun := revSeq
        invFun := revSeq
        left_inv := revSeq_revSeq
        right_inv := revSeq_revSeq } := rfl

/-- Forward application of `revSeqEquiv`. -/
@[simp, grind =]
lemma revSeqEquiv_apply (N : ℕ) (X : Type*) (S : Fin N → X) :
    revSeqEquiv N X S = revSeq S := rfl

/-- Inverse application of `revSeqEquiv`. -/
@[simp, grind =]
lemma revSeqEquiv_symm_apply (N : ℕ) (X : Type*) (S : Fin N → X) :
    (revSeqEquiv N X).symm S = revSeq S := rfl

/-- Compatibility of `revSeq` on `Fin (M + 1) → X` with `ProbabilityTheory.Kernel.revPrefix`. -/
lemma revSeq_eq_revPrefix {M : ℕ} {X : Type*} (S : Fin (M + 1) → X) :
    revSeq S = ProbabilityTheory.Kernel.revPrefix M S := by
  ext i
  rw [revSeq_apply, ProbabilityTheory.Kernel.revPrefix_apply]

/-- Reversing an appended sequence `Fin.snoc S x` prepends `x` via `Fin.cons`. -/
lemma revSeq_snoc {N : ℕ} {X : Type*} (S : Fin N → X) (x : X) :
    revSeq (Fin.snoc S x) = Fin.cons x (revSeq S) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [revSeq_apply, Fin.rev_zero, Fin.snoc_last, Fin.cons_zero]
  · intro j
    rw [revSeq_apply, Fin.rev_succ, Fin.snoc_castSucc, Fin.cons_succ, revSeq_apply]

/-- Reversing a prepended sequence `Fin.cons x S` appends `x` via `Fin.snoc`. -/
lemma revSeq_cons {N : ℕ} {X : Type*} (x : X) (S : Fin N → X) :
    revSeq (Fin.cons x S) = Fin.snoc (revSeq S) x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [revSeq_apply, Fin.rev_last, Fin.cons_zero, Fin.snoc_last]
  · intro j
    rw [revSeq_apply, Fin.rev_castSucc, Fin.cons_succ, Fin.snoc_castSucc, revSeq_apply]

/-- Initial prefix of a reversed sequence equals the reversal of its tail. -/
lemma init_revSeq {N : ℕ} {X : Type*} (S : Fin (N + 1) → X) :
    Fin.init (revSeq S) = revSeq (Fin.tail S) := by
  ext i
  exact congrArg S (Fin.rev_castSucc i)

/-- Tail of a reversed sequence equals the reversal of its initial prefix. -/
lemma tail_revSeq {N : ℕ} {X : Type*} (S : Fin (N + 1) → X) :
    Fin.tail (revSeq S) = revSeq (Fin.init S) := by
  ext i
  exact congrArg S (Fin.rev_succ i)

/-- Final entry of a reversed sequence equals the initial entry of the original sequence. -/
lemma revSeq_last {N : ℕ} {X : Type*} (S : Fin (N + 1) → X) :
    revSeq S (Fin.last N) = S 0 := by
  simp

/-- Initial entry of a reversed sequence equals the final entry of the original sequence. -/
lemma revSeq_zero {N : ℕ} {X : Type*} (S : Fin (N + 1) → X) :
    revSeq S 0 = S (Fin.last N) := by
  simp

/-! ### 2. Sliding windows and boundary $n$-tuples -/

/-- Contiguous length-$m$ sliding window of $S : \mathrm{Fin}\,N \to X$ starting at index
$t : \mathrm{Fin}\,(N + 1 - m)$. -/
def seqWindow {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (t : Fin (N + 1 - m)) :
    Fin m → X :=
  fun j ↦ S ⟨t.val + j.val, by omega⟩

/-- Definitional unfolding of `seqWindow`. -/
lemma seqWindow_def {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (t : Fin (N + 1 - m)) :
    seqWindow S m t = fun j ↦ S ⟨t.val + j.val, by omega⟩ := rfl

/-- Coordinate evaluation of `seqWindow`. -/
@[simp, grind =]
lemma seqWindow_apply {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ)
    (t : Fin (N + 1 - m)) (j : Fin m) :
    seqWindow S m t j = S ⟨t.val + j.val, by omega⟩ := rfl

/-- Leading $n$-tuple $\vec{x}_f$ of a sequence $S : \mathrm{Fin}\,N \to X$ when $n \le N$. -/
def firstTuple {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) : Fin n → X :=
  fun j ↦ S ⟨j.val, by omega⟩

/-- Definitional unfolding of `firstTuple`. -/
lemma firstTuple_def {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) :
    firstTuple hn S = fun j ↦ S ⟨j.val, by omega⟩ := rfl

/-- Coordinate evaluation of `firstTuple`. -/
@[simp, grind =]
lemma firstTuple_apply {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) (j : Fin n) :
    firstTuple hn S j = S ⟨j.val, by omega⟩ := rfl

/-- Trailing $n$-tuple $\vec{x}_l$ of a sequence $S : \mathrm{Fin}\,N \to X$ when $n \le N$. -/
def lastTuple {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) : Fin n → X :=
  fun j ↦ S ⟨N - n + j.val, by omega⟩

/-- Definitional unfolding of `lastTuple`. -/
lemma lastTuple_def {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) :
    lastTuple hn S = fun j ↦ S ⟨N - n + j.val, by omega⟩ := rfl

/-- Coordinate evaluation of `lastTuple`. -/
@[simp, grind =]
lemma lastTuple_apply {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) (j : Fin n) :
    lastTuple hn S j = S ⟨N - n + j.val, by omega⟩ := rfl

/-- The initial length-$m$ sliding window of $S$ equals `firstTuple hm S`. -/
lemma seqWindow_zero {N m : ℕ} {X : Type*} (hm : m ≤ N) (S : Fin N → X) :
    seqWindow S m ⟨0, by omega⟩ = firstTuple hm S := by
  ext j
  simp

/-- The final length-$m$ sliding window of $S$ equals `lastTuple hm S`. -/
lemma seqWindow_last {N m : ℕ} {X : Type*} (hm : m ≤ N) (S : Fin N → X) :
    seqWindow S m ⟨N - m, by omega⟩ = lastTuple hm S := by
  ext j
  simp

/-- The initial $n$-prefix of a length-$(n + 1)$ sliding window at $t$ is the length-$n$ window
at $t$. -/
lemma init_seqWindow_succ {N n : ℕ} {X : Type*} (S : Fin N → X)
    (t : Fin (N + 1 - (n + 1))) :
    Fin.init (seqWindow S (n + 1) t) = seqWindow S n ⟨t.val, by omega⟩ := by
  ext j
  rfl

/-- The $n$-tail of a length-$(n + 1)$ sliding window at $t$ is the length-$n$ window at $t + 1$. -/
lemma tail_seqWindow_succ {N n : ℕ} {X : Type*} (S : Fin N → X)
    (t : Fin (N + 1 - (n + 1))) :
    Fin.tail (seqWindow S (n + 1) t) = seqWindow S n ⟨t.val + 1, by omega⟩ := by
  ext j
  exact congrArg S (Fin.ext (by simp; omega))

/-- Sliding windows of `revSeq S` are reversals of sliding windows of `S` at reflected
positions. -/
lemma seqWindow_revSeq {N m : ℕ} {X : Type*} (S : Fin N → X) (t : Fin (N + 1 - m)) :
    seqWindow (revSeq S) m t = revSeq (seqWindow S m t.rev) := by
  ext j
  simp only [seqWindow_apply, revSeq_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- The leading $n$-tuple of `revSeq S` is the reversal of the trailing $n$-tuple of `S`. -/
@[simp]
lemma firstTuple_revSeq {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) :
    firstTuple hn (revSeq S) = revSeq (lastTuple hn S) := by
  ext j
  simp only [firstTuple_apply, revSeq_apply, lastTuple_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- The trailing $n$-tuple of `revSeq S` is the reversal of the leading $n$-tuple of `S`. -/
@[simp]
lemma lastTuple_revSeq {N n : ℕ} {X : Type*} (hn : n ≤ N) (S : Fin N → X) :
    lastTuple hn (revSeq S) = revSeq (firstTuple hn S) := by
  ext j
  simp only [lastTuple_apply, revSeq_apply, firstTuple_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- When the sequence length equals the tuple length $n$, `lastTuple` and `firstTuple` coincide. -/
lemma lastTuple_eq_firstTuple_of_eq {n : ℕ} {X : Type*} (S : Fin n → X) :
    lastTuple le_rfl S = firstTuple le_rfl S := by
  ext j
  simp

/-! ### 3. Empirical occurrence counts -/

/-- Number of occurrences `#_{S, m}(w)` of a contiguous $m$-tuple $w : \mathrm{Fin}\,m \to X$ inside
$S : \mathrm{Fin}\,N \to X$. -/
noncomputable def tupleCount {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (w : Fin m → X) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (N + 1 - m) ↦ seqWindow S m t = w).card

/-- Definitional unfolding of `tupleCount`. -/
lemma tupleCount_def {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (w : Fin m → X) :
    tupleCount S m w = by
      classical
      exact (Finset.univ.filter fun t : Fin (N + 1 - m) ↦ seqWindow S m t = w).card := rfl

/-- Expression of `tupleCount` as a sum of indicator terms over window positions. -/
lemma tupleCount_eq_sum_ite {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (w : Fin m → X) :
    tupleCount S m w = by
      classical
      exact ∑ t : Fin (N + 1 - m), if seqWindow S m t = w then 1 else 0 := by
  classical
  rw [tupleCount_def, Finset.card_filter]

/-- A tuple $w$ has positive occurrence count in $S$ if and only if some window of $S$ equals
$w$. -/
lemma tupleCount_pos_iff {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (w : Fin m → X) :
    0 < tupleCount S m w ↔ ∃ t : Fin (N + 1 - m), seqWindow S m t = w := by
  classical
  rw [tupleCount_def, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Occurrence counts in the reversed sequence `revSeq S` equal occurrence counts of the reversed
tuple in `S`. -/
@[simp]
lemma tupleCount_revSeq {N : ℕ} {X : Type*} (S : Fin N → X) (m : ℕ) (w : Fin m → X) :
    tupleCount (revSeq S) m w = tupleCount S m (revSeq w) := by
  classical
  rw [tupleCount_eq_sum_ite, tupleCount_eq_sum_ite]
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm
    fun t : Fin (N + 1 - m) ↦ if seqWindow S m t = revSeq w then 1 else 0)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fin.revPerm_apply, seqWindow_revSeq]
  have hiff : revSeq (seqWindow S m t.rev) = w ↔ seqWindow S m t.rev = revSeq w :=
    ⟨fun h ↦ by rw [← h, revSeq_revSeq], fun h ↦ by rw [h, revSeq_revSeq]⟩
  simp only [hiff]

/-- Summing `tupleCount S m w • f w` (written as `(tupleCount S m w : R) * f w`) over all
$m$-tuples $w$ equals summing `f` over all sliding windows of $S$. -/
lemma sum_tupleCount_mul {N m : ℕ} {X R : Type*} [Fintype X] [Semiring R]
    (S : Fin N → X) (f : (Fin m → X) → R) :
    ∑ w : Fin m → X, (tupleCount S m w : R) * f w =
      ∑ t : Fin (N + 1 - m), f (seqWindow S m t) := by
  classical
  simp_rw [tupleCount_eq_sum_ite, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp

/-- Number of occurrences `#_{S, n+1}(u)` of length-$(n + 1)$ windows in $S$ whose initial $n$-tuple
equals $u : \mathrm{Fin}\,n \to X$. -/
noncomputable def prefixTupleCount {N : ℕ} {X : Type*} (S : Fin N → X) (n : ℕ)
    (u : Fin n → X) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (N + 1 - (n + 1)) ↦
    Fin.init (seqWindow S (n + 1) t) = u).card

/-- Definitional unfolding of `prefixTupleCount`. -/
lemma prefixTupleCount_def {N : ℕ} {X : Type*} (S : Fin N → X) (n : ℕ) (u : Fin n → X) :
    prefixTupleCount S n u = by
      classical
      exact (Finset.univ.filter fun t : Fin (N + 1 - (n + 1)) ↦
        Fin.init (seqWindow S (n + 1) t) = u).card := rfl

/-- Expression of `prefixTupleCount` as a sum of indicator terms over $(n + 1)$-window
positions. -/
lemma prefixTupleCount_eq_sum_ite {N : ℕ} {X : Type*} (S : Fin N → X) (n : ℕ) (u : Fin n → X) :
    prefixTupleCount S n u = by
      classical
      exact ∑ t : Fin (N + 1 - (n + 1)),
        if Fin.init (seqWindow S (n + 1) t) = u then 1 else 0 := by
  classical
  rw [prefixTupleCount_def, Finset.card_filter]

/-- Summing `tupleCount S (n + 1) (Fin.snoc u s)` over all final symbols $s \in X$ yields
`prefixTupleCount S n u`. -/
lemma sum_tupleCount_snoc {N n : ℕ} {X : Type*} [Fintype X] (S : Fin N → X) (u : Fin n → X) :
    ∑ s : X, tupleCount S (n + 1) (Fin.snoc u s) = prefixTupleCount S n u := by
  classical
  simp_rw [tupleCount_eq_sum_ite]
  rw [Finset.sum_comm, prefixTupleCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hu : Fin.init (seqWindow S (n + 1) t) = u
  · rw [ite_eq_left hu]
    have huniq : ∀ s : X, (seqWindow S (n + 1) t = Fin.snoc u s) ↔
        (seqWindow S (n + 1) t (Fin.last n) = s) := fun s ↦ by
      refine ⟨fun h ↦ by rw [h, Fin.snoc_last], fun h ↦ ?_⟩
      rw [← hu, ← h, Fin.snoc_init_self]
    simp [huniq]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ hu ?_
    rw [h, Fin.init_snoc]

/-- For $n \le N$, the prefix count `prefixTupleCount S n u` plus the trailing indicator for
`lastTuple hn S = u` equals `tupleCount S n u`. -/
lemma prefixTupleCount_add_ite_eq_tupleCount {N n : ℕ} {X : Type*} (hn : n ≤ N)
    (S : Fin N → X) (u : Fin n → X) :
    prefixTupleCount S n u + (by classical exact if lastTuple hn S = u then 1 else 0) =
      tupleCount S n u := by
  classical
  have h_eq : N + 1 - n = (N - n) + 1 := by omega
  have h_sub : N + 1 - (n + 1) = N - n := by omega
  rw [tupleCount_eq_sum_ite,
    ← Equiv.sum_comp (finCongr h_eq).symm
      (fun t : Fin (N + 1 - n) ↦ if seqWindow S n t = u then (1 : ℕ) else 0),
    Fin.sum_univ_castSucc]
  congr 1
  · rw [prefixTupleCount_eq_sum_ite,
      ← Equiv.sum_comp (finCongr h_sub)
        (fun t : Fin (N - n) ↦
          if seqWindow S n ((finCongr h_eq).symm t.castSucc) = u then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : (finCongr h_eq).symm ((finCongr h_sub) t).castSucc =
        (⟨t.val, by omega⟩ : Fin (N + 1 - n)) := Fin.ext rfl
    rw [init_seqWindow_succ, ht]

private lemma prefixTupleCount_add_one_of_last {N n : ℕ} {X : Type*} (hn : n ≤ N)
    (S : Fin N → X) :
    prefixTupleCount S n (lastTuple hn S) + 1 = tupleCount S n (lastTuple hn S) := by
  classical
  have h := prefixTupleCount_add_ite_eq_tupleCount hn S (lastTuple hn S)
  simpa using h

private lemma prefixTupleCount_of_ne_last {N n : ℕ} {X : Type*} (hn : n ≤ N)
    (S : Fin N → X) {u : Fin n → X} (hu : lastTuple hn S ≠ u) :
    prefixTupleCount S n u = tupleCount S n u := by
  classical
  have h := prefixTupleCount_add_ite_eq_tupleCount hn S u
  simpa [hu] using h

private lemma prefixTupleCount_revSeq_add_one_of_first {N n : ℕ} {X : Type*} (hn : n ≤ N)
    (S : Fin N → X) :
    prefixTupleCount (revSeq S) n (revSeq (firstTuple hn S)) + 1 =
      tupleCount S n (firstTuple hn S) := by
  have h := prefixTupleCount_add_one_of_last hn (revSeq S)
  rwa [lastTuple_revSeq, tupleCount_revSeq, revSeq_revSeq] at h

private lemma prefixTupleCount_revSeq_of_ne_first {N n : ℕ} {X : Type*} (hn : n ≤ N)
    (S : Fin N → X) {u : Fin n → X} (hu : firstTuple hn S ≠ u) :
    prefixTupleCount (revSeq S) n (revSeq u) = tupleCount S n u := by
  have hne : lastTuple hn (revSeq S) ≠ revSeq u := by
    rw [lastTuple_revSeq, ne_eq, revSeq_eq_iff]
    exact hu
  have h := prefixTupleCount_of_ne_last hn (revSeq S) hne
  rwa [tupleCount_revSeq, revSeq_revSeq] at h

/-- Weighted difference between forward prefix counts `#_{S, n+1}(u)` and reversed prefix counts
`#_{\hat{S}, n+1}(\hat{u})` evaluates to the boundary difference
$f(\vec{x}_f) - f(\vec{x}_l)$. -/
lemma sum_prefixTupleCount_sub_revSeq {N n : ℕ} {X R : Type*} [Fintype X] [Ring R]
    (hn : n ≤ N) (S : Fin N → X) (f : (Fin n → X) → R) :
    ∑ u : Fin n → X,
        ((prefixTupleCount S n u : R) - prefixTupleCount (revSeq S) n (revSeq u)) * f u =
      f (firstTuple hn S) - f (lastTuple hn S) := by
  classical
  have hterm : ∀ u : Fin n → X,
      ((prefixTupleCount S n u : R) - prefixTupleCount (revSeq S) n (revSeq u)) * f u =
        (if firstTuple hn S = u then f u else 0) -
          (if lastTuple hn S = u then f u else 0) := by
    intro u
    by_cases hf : firstTuple hn S = u <;> by_cases hl : lastTuple hn S = u
    · have h1 := prefixTupleCount_add_one_of_last hn S
      have h2 := prefixTupleCount_revSeq_add_one_of_first hn S
      rw [hl] at h1
      rw [hf] at h2
      have heq : prefixTupleCount S n u = prefixTupleCount (revSeq S) n (revSeq u) := by omega
      simp [hf, hl, heq]
    · have h1 := prefixTupleCount_of_ne_last hn S hl
      have h2 := prefixTupleCount_revSeq_add_one_of_first hn S
      rw [hf] at h2
      have heq : prefixTupleCount S n u = prefixTupleCount (revSeq S) n (revSeq u) + 1 := by omega
      simp [hf, hl, heq]
    · have h1 := prefixTupleCount_add_one_of_last hn S
      have h2 := prefixTupleCount_revSeq_of_ne_first hn S hf
      rw [hl] at h1
      have heq : prefixTupleCount (revSeq S) n (revSeq u) = prefixTupleCount S n u + 1 := by omega
      simp [hf, hl, heq]
    · have h1 := prefixTupleCount_of_ne_last hn S hl
      have h2 := prefixTupleCount_revSeq_of_ne_first hn S hf
      have heq : prefixTupleCount S n u = prefixTupleCount (revSeq S) n (revSeq u) := by omega
      simp [hf, hl, heq]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp

/-! ### 4. Joint, stationary, and reverse context distributions -/

/-- Joint $(n + 1)$-tuple distribution $p(s_0, \dots, s_n) = p(s_0, \dots, s_{n-1}) \cdot
p(s_n \mid s_0, \dots, s_{n-1})$ induced by a context marginal `pMarg` and conditional kernel
`pCond`. -/
def jointDist {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (w : Fin (n + 1) → X) : ℝ :=
  pMarg (Fin.init w) * pCond (Fin.init w) (w (Fin.last n))

/-- Definitional unfolding of `jointDist`. -/
lemma jointDist_def {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (w : Fin (n + 1) → X) :
    jointDist pCond pMarg w =
      pMarg (Fin.init w) * pCond (Fin.init w) (w (Fin.last n)) := rfl

/-- Pointwise evaluation of `jointDist`. -/
@[grind =]
lemma jointDist_apply {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (w : Fin (n + 1) → X) :
    jointDist pCond pMarg w =
      pMarg (Fin.init w) * pCond (Fin.init w) (w (Fin.last n)) := rfl

/-- Evaluation of `jointDist` on an appended tuple `Fin.snoc u s`. -/
@[simp, grind =]
lemma jointDist_snoc {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (u : Fin n → X) (s : X) :
    jointDist pCond pMarg (Fin.snoc u s) = pMarg u * pCond u s := by
  rw [jointDist_apply, Fin.init_snoc, Fin.snoc_last]

/-- Nonnegativity of `jointDist` when `pCond` and `pMarg` are pointwise nonnegative. -/
lemma jointDist_nonneg {n : ℕ} {X : Type*} {pCond : (Fin n → X) → (X → ℝ)}
    {pMarg : (Fin n → X) → ℝ} (hpCond : ∀ u s, 0 ≤ pCond u s)
    (hpMarg : ∀ u, 0 ≤ pMarg u) (w : Fin (n + 1) → X) :
    0 ≤ jointDist pCond pMarg w :=
  mul_nonneg (hpMarg (Fin.init w)) (hpCond (Fin.init w) (w (Fin.last n)))

/-- If `pMarg` is a probability distribution on `Fin n → X` and `pCond u` is a probability
distribution on `X` for every context `u`, then `jointDist pCond pMarg` is a probability
distribution on `Fin (n + 1) → X`. -/
lemma isProbDist_jointDist {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ}
    (hpCond : ∀ u, IsProbDist (pCond u)) (hpMarg : IsProbDist pMarg) :
    IsProbDist (jointDist pCond pMarg) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun w ↦ jointDist_nonneg (fun u s ↦ (hpCond u).nonneg s) hpMarg.nonneg w, ?_⟩
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ X)) (jointDist pCond pMarg),
    Fintype.sum_prod_type]
  have hsnoc : ∀ p : X × (Fin n → X),
      jointDist pCond pMarg (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ X) p) =
        pMarg p.2 * pCond p.2 p.1 :=
    fun ⟨s, u⟩ ↦ jointDist_snoc pCond pMarg u s
  simp_rw [hsnoc]
  rw [Finset.sum_comm]
  have hcond : ∀ u : Fin n → X, ∑ s : X, pCond u s = 1 := fun u ↦ (hpCond u).sum_eq_one
  simp_rw [← Finset.mul_sum, hcond, mul_one, hpMarg.sum_eq_one]

/-- Marginalizing `jointDist pCond pMarg (Fin.snoc u s)` over the final symbol `s` recovers
`pMarg u`. -/
lemma sum_jointDist_snoc {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (hpCond : ∀ u, IsProbDist (pCond u)) (u : Fin n → X) :
    ∑ s : X, jointDist pCond pMarg (Fin.snoc u s) = pMarg u := by
  simp_rw [jointDist_snoc, ← Finset.mul_sum, (hpCond u).sum_eq_one, mul_one]

/-- Stationarity of a context marginal `pMarg` with respect to conditional transition probabilities
`pCond`: summing `jointDist pCond pMarg (Fin.cons s₀ v)` over the initial symbol `s₀` yields
`pMarg v`. -/
def IsStationaryContext {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ) : Prop :=
  ∀ v : Fin n → X, ∑ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ v) = pMarg v

/-- Definitional unfolding of `IsStationaryContext`. -/
lemma isStationaryContext_def {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ) :
    IsStationaryContext pCond pMarg =
      (∀ v : Fin n → X, ∑ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ v) = pMarg v) := rfl

/-- Characterization of `IsStationaryContext` by marginalization over the initial symbol. -/
lemma isStationaryContext_iff {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ} :
    IsStationaryContext pCond pMarg ↔
      ∀ v : Fin n → X, ∑ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ v) = pMarg v :=
  Iff.rfl

/-- For empty context length $n = 0$, every normalized conditional distribution `pCond` is
automatically stationary for any `pMarg : (Fin 0 → X) → ℝ`. -/
lemma isStationaryContext_zero {X : Type*} [Fintype X]
    {pCond : (Fin 0 → X) → (X → ℝ)} {pMarg : (Fin 0 → X) → ℝ}
    (hpCond : ∀ u, IsProbDist (pCond u)) :
    IsStationaryContext pCond pMarg := by
  rw [isStationaryContext_iff]
  intro v
  have hterm : ∀ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ v) = pMarg v * pCond v s₀ := by
    intro s₀
    let w : Fin 1 → X := Fin.cons s₀ v
    have hinit : Fin.init w = v := funext fun i ↦ Fin.elim0 i
    change jointDist pCond pMarg w = pMarg v * pCond v s₀
    rw [jointDist_apply, hinit]
    rfl
  simp_rw [hterm, ← Finset.mul_sum, (hpCond v).sum_eq_one, mul_one]

/-- Time-reversed marginal context distribution $\hat{p}(u) = p(\hat{u})$ on
$\mathrm{Fin}\,n \to X$. -/
def revMarginal {n : ℕ} {X : Type*} (pMarg : (Fin n → X) → ℝ) : (Fin n → X) → ℝ :=
  fun u ↦ pMarg (revSeq u)

/-- Definitional unfolding of `revMarginal`. -/
lemma revMarginal_def {n : ℕ} {X : Type*} (pMarg : (Fin n → X) → ℝ) :
    revMarginal pMarg = fun u ↦ pMarg (revSeq u) := rfl

/-- Pointwise evaluation of `revMarginal`. -/
@[simp, grind =]
lemma revMarginal_apply {n : ℕ} {X : Type*} (pMarg : (Fin n → X) → ℝ) (u : Fin n → X) :
    revMarginal pMarg u = pMarg (revSeq u) := rfl

/-- Reversing a marginal distribution twice recovers the original marginal distribution. -/
@[simp]
lemma revMarginal_revMarginal {n : ℕ} {X : Type*} (pMarg : (Fin n → X) → ℝ) :
    revMarginal (revMarginal pMarg) = pMarg := by
  ext u
  simp

/-- Time reversal preserves `ProbabilityTheory.IsProbDist` on context marginals. -/
lemma isProbDist_revMarginal {n : ℕ} {X : Type*} [Fintype X]
    {pMarg : (Fin n → X) → ℝ} (hpMarg : IsProbDist pMarg) :
    IsProbDist (revMarginal pMarg) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun u ↦ hpMarg.nonneg (revSeq u), ?_⟩
  exact (Equiv.sum_comp (revSeqEquiv n X) pMarg).trans hpMarg.sum_eq_one

/-- Time-reversed conditional distribution $\hat{p}(s \mid u) = p(\hat{u} \cdot s) / p(\hat{u})$
when $p(\hat{u}) \ne 0$, falling back to a Dirac mass when $p(\hat{u}) = 0$. -/
noncomputable def revCondDist {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (u : Fin n → X) (s : X) : ℝ := by
  classical
  exact if pMarg (revSeq u) = 0 then
      (if h : Nonempty X then if s = Classical.arbitrary X then 1 else 0 else 0)
    else
      jointDist pCond pMarg (revSeq (Fin.snoc u s)) / pMarg (revSeq u)

/-- Definitional unfolding of `revCondDist`. -/
lemma revCondDist_def {n : ℕ} {X : Type*} (pCond : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (u : Fin n → X) (s : X) :
    revCondDist pCond pMarg u s = by
      classical
      exact if pMarg (revSeq u) = 0 then
          (if h : Nonempty X then if s = Classical.arbitrary X then 1 else 0 else 0)
        else
          jointDist pCond pMarg (revSeq (Fin.snoc u s)) / pMarg (revSeq u) := rfl

/-- Evaluation of `revCondDist` at contexts with strictly positive reversed marginal
probability. -/
lemma revCondDist_of_pos {n : ℕ} {X : Type*} {pCond : (Fin n → X) → (X → ℝ)}
    {pMarg : (Fin n → X) → ℝ} {u : Fin n → X} (hpos : 0 < pMarg (revSeq u)) (s : X) :
    revCondDist pCond pMarg u s =
      jointDist pCond pMarg (revSeq (Fin.snoc u s)) / pMarg (revSeq u) := by
  classical
  rw [revCondDist_def, ite_eq_right hpos.ne']

/-- Nonnegativity of `revCondDist` whenever `pCond` and `pMarg` are pointwise nonnegative. -/
lemma revCondDist_nonneg {n : ℕ} {X : Type*} {pCond : (Fin n → X) → (X → ℝ)}
    {pMarg : (Fin n → X) → ℝ} (hpCond : ∀ u s, 0 ≤ pCond u s)
    (hpMarg : ∀ u, 0 ≤ pMarg u) (u : Fin n → X) (s : X) :
    0 ≤ revCondDist pCond pMarg u s := by
  classical
  rw [revCondDist_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl
  · exact div_nonneg (jointDist_nonneg hpCond hpMarg _) (hpMarg _)

/-- For a stationary context process `(pCond, pMarg)`, `revCondDist pCond pMarg u` is a probability
distribution on `X` for every context `u`. -/
lemma isProbDist_revCondDist {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ}
    (hpCond : ∀ u, IsProbDist (pCond u)) (hpMarg : IsProbDist pMarg)
    (hstat : IsStationaryContext pCond pMarg) (u : Fin n → X) :
    IsProbDist (revCondDist pCond pMarg u) := by
  classical
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ revCondDist_nonneg (fun v x ↦ (hpCond v).nonneg x) hpMarg.nonneg u s, ?_⟩
  simp_rw [revCondDist_def]
  by_cases hu : pMarg (revSeq u) = 0
  · have hne : Nonempty X := (hpCond u).nonempty
    simp [hu, hne]
  · simp_rw [ite_eq_right hu, ← Finset.sum_div, revSeq_snoc,
      isStationaryContext_iff.mp hstat (revSeq u)]
    exact div_self hu

/-- Joint flux duality: the joint distribution of `(revCondDist pCond pMarg, revMarginal pMarg)` at
`w` equals `jointDist pCond pMarg (revSeq w)`. -/
lemma jointDist_revCondDist_revMarginal {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ}
    (hpCond : ∀ u s, 0 ≤ pCond u s) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) (w : Fin (n + 1) → X) :
    jointDist (revCondDist pCond pMarg) (revMarginal pMarg) w =
      jointDist pCond pMarg (revSeq w) := by
  classical
  set u : Fin n → X := Fin.init w
  set s : X := w (Fin.last n)
  have hw : w = Fin.snoc u s := (Fin.snoc_init_self w).symm
  rw [hw, jointDist_snoc, revMarginal_apply, revCondDist_def]
  by_cases hu : pMarg (revSeq u) = 0
  · rw [ite_eq_left hu, hu, zero_mul]
    have hsum : ∑ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ (revSeq u)) = 0 := by
      rw [isStationaryContext_iff.mp hstat (revSeq u), hu]
    have hnonneg : ∀ s₀ ∈ (Finset.univ : Finset X),
        0 ≤ jointDist pCond pMarg (Fin.cons s₀ (revSeq u)) :=
      fun s₀ _ ↦ jointDist_nonneg hpCond hpMarg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum s (Finset.mem_univ s)
    rw [revSeq_snoc]
    exact hzero.symm
  · rw [ite_eq_right hu, mul_div_cancel₀ _ hu]

/-- Stationarity is preserved under time reversal of `(pCond, pMarg)`. -/
lemma isStationaryContext_rev {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ}
    (hpCond : ∀ u, IsProbDist (pCond u)) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) :
    IsStationaryContext (revCondDist pCond pMarg) (revMarginal pMarg) := by
  rw [isStationaryContext_iff]
  intro v
  simp_rw [jointDist_revCondDist_revMarginal (fun u s ↦ (hpCond u).nonneg s) hpMarg hstat,
    revSeq_cons, sum_jointDist_snoc pCond pMarg hpCond (revSeq v), revMarginal_apply]

/-- Time reversal of conditional context distributions is an involution at contexts `u` with
`0 < pMarg u`. -/
lemma revCondDist_revCondDist_of_pos {n : ℕ} {X : Type*} [Fintype X]
    {pCond : (Fin n → X) → (X → ℝ)} {pMarg : (Fin n → X) → ℝ}
    (hpCond : ∀ u s, 0 ≤ pCond u s) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) {u : Fin n → X} (hpos : 0 < pMarg u) (s : X) :
    revCondDist (revCondDist pCond pMarg) (revMarginal pMarg) u s = pCond u s := by
  have hpos' : 0 < revMarginal pMarg (revSeq u) := by
    rw [revMarginal_apply, revSeq_revSeq]
    exact hpos
  rw [revCondDist_of_pos hpos' s,
    jointDist_revCondDist_revMarginal hpCond hpMarg hstat (revSeq (Fin.snoc u s)),
    revSeq_revSeq, jointDist_snoc, revMarginal_apply, revSeq_revSeq,
    mul_div_cancel_left₀ _ hpos.ne']

/-! ### 5. Sequence conditional entropy, average entropy, and process boundary constant -/

/-- Total conditional entropy $H_M(S) = -\sum_{(x_0 \cdots x_n) \in S}
\log M(x_n \mid x_0, \dots, x_{n-1})$ of a sequence $S : \mathrm{Fin}\,N \to X$ under an
$n$-context conditional model $M$. -/
noncomputable def seqCondEntropy {N n : ℕ} {X : Type*} (M : (Fin n → X) → (X → ℝ))
    (S : Fin N → X) : ℝ :=
  -∑ t : Fin (N + 1 - (n + 1)),
    Real.log (M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)))

/-- Definitional unfolding of `seqCondEntropy`. -/
lemma seqCondEntropy_def {N n : ℕ} {X : Type*} (M : (Fin n → X) → (X → ℝ))
    (S : Fin N → X) :
    seqCondEntropy M S =
      -∑ t : Fin (N + 1 - (n + 1)),
        Real.log (M (Fin.init (seqWindow S (n + 1) t))
          (seqWindow S (n + 1) t (Fin.last n))) := rfl

/-- When $N \le n$, $S$ contains no $(n + 1)$-windows, so `seqCondEntropy M S = 0`. -/
lemma seqCondEntropy_of_le {N n : ℕ} {X : Type*} (M : (Fin n → X) → (X → ℝ))
    (S : Fin N → X) (h : N ≤ n) :
    seqCondEntropy M S = 0 := by
  rw [seqCondEntropy_def]
  have hempty : IsEmpty (Fin (N + 1 - (n + 1))) := ⟨fun t ↦ by have ht := t.isLt; omega⟩
  exact neg_eq_zero.mpr (Finset.sum_eq_zero fun t _ ↦ (hempty.false t).elim)

/-- Empirical-count expansion of `seqCondEntropy`:
$H_M(S) = -\sum_{w \in X^{n+1}} \#_{S, n+1}(w) \log M(w_n \mid w_0, \dots, w_{n-1})$. -/
lemma seqCondEntropy_eq_sum_tupleCount {N n : ℕ} {X : Type*} [Fintype X]
    (M : (Fin n → X) → (X → ℝ)) (S : Fin N → X) :
    seqCondEntropy M S =
      -∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (M (Fin.init w) (w (Fin.last n))) := by
  rw [seqCondEntropy_def,
    ← sum_tupleCount_mul S (fun w ↦ Real.log (M (Fin.init w) (w (Fin.last n))))]

/-- Length-normalized average conditional entropy $\frac{1}{N} H_M(S)$ of a sequence $S$ under an
$n$-context conditional model $M$. -/
noncomputable def avgSeqCondEntropy {N n : ℕ} {X : Type*} (M : (Fin n → X) → (X → ℝ))
    (S : Fin N → X) : ℝ :=
  (1 / (N : ℝ)) * seqCondEntropy M S

/-- Definitional unfolding of `avgSeqCondEntropy`. -/
lemma avgSeqCondEntropy_def {N n : ℕ} {X : Type*} (M : (Fin n → X) → (X → ℝ))
    (S : Fin N → X) :
    avgSeqCondEntropy M S = (1 / (N : ℝ)) * seqCondEntropy M S := rfl

/-- Process boundary constant $C = \max_{u : p(u) > 0} (-\log p(u))$ bounding the boundary
discrepancy $\log p(\vec{x}_f) - \log p(\vec{x}_l)$ (defaulting to $0$ when the positive support
is empty). -/
noncomputable def processEntropyBound {n : ℕ} {X : Type*} [Fintype X]
    (pMarg : (Fin n → X) → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun u : Fin n → X ↦ 0 < pMarg u).Nonempty then
    (Finset.univ.filter fun u : Fin n → X ↦ 0 < pMarg u).sup' h fun u ↦ -Real.log (pMarg u)
  else 0

/-- Definitional unfolding of `processEntropyBound`. -/
lemma processEntropyBound_def {n : ℕ} {X : Type*} [Fintype X]
    (pMarg : (Fin n → X) → ℝ) :
    processEntropyBound pMarg = by
      classical
      exact if h : (Finset.univ.filter fun u : Fin n → X ↦ 0 < pMarg u).Nonempty then
        (Finset.univ.filter fun u : Fin n → X ↦ 0 < pMarg u).sup' h
          fun u ↦ -Real.log (pMarg u)
      else 0 := rfl

/-- For any context $u$ with $0 < p(u)$, $-\log p(u) \le \mathrm{processEntropyBound}\,p$. -/
lemma neg_log_le_processEntropyBound {n : ℕ} {X : Type*} [Fintype X]
    {pMarg : (Fin n → X) → ℝ} {u : Fin n → X} (hu : 0 < pMarg u) :
    -Real.log (pMarg u) ≤ processEntropyBound pMarg := by
  classical
  have hmem : u ∈ Finset.univ.filter fun v : Fin n → X ↦ 0 < pMarg v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hne : (Finset.univ.filter fun v : Fin n → X ↦ 0 < pMarg v).Nonempty := ⟨u, hmem⟩
  rw [processEntropyBound_def, dite_eq_left hne]
  exact Finset.le_sup' (fun v ↦ -Real.log (pMarg v)) hmem

/-- For any probability distribution `pMarg` on `Fin n → X`, `processEntropyBound pMarg` is
nonnegative. -/
lemma processEntropyBound_nonneg {n : ℕ} {X : Type*} [Fintype X]
    {pMarg : (Fin n → X) → ℝ} (hpMarg : IsProbDist pMarg) :
    0 ≤ processEntropyBound pMarg := by
  obtain ⟨u, hu⟩ := hpMarg.exists_pos
  exact le_trans (neg_nonneg.mpr (Real.log_nonpos hu.le (hpMarg.le_one u)))
    (neg_log_le_processEntropyBound hu)

/-- `processEntropyBound` is invariant under reversing the marginal context distribution. -/
@[simp]
lemma processEntropyBound_revMarginal {n : ℕ} {X : Type*} [Fintype X]
    (pMarg : (Fin n → X) → ℝ) :
    processEntropyBound (revMarginal pMarg) = processEntropyBound pMarg := by
  classical
  rw [processEntropyBound_def, processEntropyBound_def]
  let S₁ : Finset (Fin n → X) := Finset.univ.filter fun u ↦ 0 < revMarginal pMarg u
  let S₂ : Finset (Fin n → X) := Finset.univ.filter fun u ↦ 0 < pMarg u
  have hmem1 : ∀ u : Fin n → X, u ∈ S₁ ↔ 0 < pMarg (revSeq u) :=
    fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))
  have hmem2 : ∀ u : Fin n → X, u ∈ S₂ ↔ 0 < pMarg u :=
    fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))
  have hiff : S₁.Nonempty ↔ S₂.Nonempty :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨revSeq u, (hmem2 _).mpr ((hmem1 u).mp hu)⟩,
     fun ⟨u, hu⟩ ↦ ⟨revSeq u, (hmem1 _).mpr (by rw [revSeq_revSeq]; exact (hmem2 u).mp hu)⟩⟩
  split_ifs with h₁ h₂ h₂
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h₁ _ fun u hu ↦ ?_
      rw [revMarginal_apply]
      exact Finset.le_sup' (fun v ↦ -Real.log (pMarg v)) ((hmem2 _).mpr ((hmem1 u).mp hu))
    · refine Finset.sup'_le h₂ _ fun u hu ↦ ?_
      have hmem : revSeq u ∈ S₁ := (hmem1 _).mpr (by rw [revSeq_revSeq]; exact (hmem2 u).mp hu)
      have hle := Finset.le_sup' (fun v ↦ -Real.log (revMarginal pMarg v)) hmem
      rwa [revMarginal_apply, revSeq_revSeq] at hle
  · exact (h₂ (hiff.mp h₁)).elim
  · exact (h₁ (hiff.mpr h₂)).elim
  · rfl

/-- Bridge for context length $n = 1$: expected one-step conditional Shannon entropy equals
`InformationTheory.markovEntropyRate` for the induced transition matrix on $X$. -/
lemma markovEntropyRate_finOne_eq {X : Type*} [Fintype X]
    (pCond : (Fin 1 → X) → (X → ℝ)) (pMarg : (Fin 1 → X) → ℝ) :
    ∑ u : Fin 1 → X, pMarg u * finiteShannonEntropy (pCond u) =
      markovEntropyRate (fun x ↦ pMarg (fun _ ↦ x))
        (Matrix.of fun x y ↦ pCond (fun _ ↦ x) y) := by
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) X).symm
    fun u ↦ pMarg u * finiteShannonEntropy (pCond u)).symm

end InformationTheory.SequenceEntropy
