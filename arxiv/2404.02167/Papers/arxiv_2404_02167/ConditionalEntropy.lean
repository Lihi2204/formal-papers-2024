module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Wang, "A remark on conditional entropy", arXiv:2404.02167v1,
https://arxiv.org/abs/2404.02167v1. Original paper copyright (c) 2024 Adam Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2404_02167.Defs

/-!
# Conditional Sequence Entropy Under Time Reversal

Formalization of the main entropy invariance, boundary-term, asymptotic $O(1/N)$, and two-model
cross-entropy results in Adam Wang, *A remark on conditional entropy* (`arXiv:2404.02167v1`,
`diren.tex`).

For a stationary $n$-context discrete process with conditional distribution $p(\cdot \mid u)$ and
context marginal $p(u)$ on a finite alphabet $X$, the forward conditional entropy $H_p(S)$ of a
length-$N$ sequence $S$ and the backward conditional entropy $H_{\hat p}(\hat S)$ of its time
reversal $\hat S$ satisfy
$$H_p(S) - H_{\hat p}(\hat S) = \log p(\vec x_f) - \log p(\vec x_l) \le C,$$
where $\vec x_f, \vec x_l$ are the initial and terminal $n$-tuples of $S$ and
$C = \max_{u : p(u) > 0} (-\log p(u))$. Consequently, the length-normalized difference
$\frac{1}{N}(H_p(S) - H_{\hat p}(\hat S))$ is $O(1/N)$ as $N \to \infty$. More generally, for any
two conditional models $M$ and $\hat M$, $H_M(S) - H_{\hat M}(\hat S)$ equals the boundary
log-marginal difference minus the empirical log-likelihood ratio sum, reducing to the same boundary
formula whenever $M$ and $\hat M$ satisfy the context-weighted symmetry relation.

## Main declarations

- **Reverse conditional Bayes formula**: `revCondDist_eq_bayes`.
- **Entropy decomposition lemmas**: `seqCondEntropy_eq_joint_add_prefix`, `rev_joint_log_sum_eq`,
  `prefix_log_sum_sub_revSeq`.
- **Time-reversal conditional entropy theorem and $O(1/N)$ bounds**:
  `seqCondEntropy_sub_revSeq_of_le`, `seqCondEntropy_sub_revSeq`, `seqCondEntropy_sub_revSeq_le`,
  `abs_seqCondEntropy_sub_revSeq_le`, `exists_seqCondEntropy_sub_revSeq_bound`,
  `abs_avgSeqCondEntropy_sub_revSeq_le`, `isBigO_avgSeqCondEntropy_sub_revSeq`.
- **Two-model cross-entropy identity and symmetry bounds**:
  `seqCondEntropy_twoModel_sub_revSeq_eq`, `seqCondEntropy_twoModel_sub_revSeq_of_symm`,
  `abs_seqCondEntropy_twoModel_sub_revSeq_le_of_symm`,
  `seqCondEntropy_twoModel_sub_revSeq_le_of_symm`,
  `abs_avgSeqCondEntropy_twoModel_sub_revSeq_le`, `isBigO_avgSeqCondEntropy_twoModel_sub_revSeq`,
  `revCondDist_symm_flux`, `seqCondEntropy_sub_revSeq_from_twoModel`.

## Source correspondence

Corresponds to Section 1 of `diren.tex` (`arXiv:2404.02167v1`,
lines 48–136):
- Reverse conditional Bayes rule (lines 48–60): `revCondDist_eq_bayes`.
- Main theorem and proof decomposition (lines 73–115): `seqCondEntropy_eq_joint_add_prefix`,
  `rev_joint_log_sum_eq`, `prefix_log_sum_sub_revSeq`, `seqCondEntropy_sub_revSeq_of_le`,
  `seqCondEntropy_sub_revSeq`, `seqCondEntropy_sub_revSeq_le`, `abs_seqCondEntropy_sub_revSeq_le`,
  `exists_seqCondEntropy_sub_revSeq_bound`, `abs_avgSeqCondEntropy_sub_revSeq_le`,
  `isBigO_avgSeqCondEntropy_sub_revSeq`.
- Two-model cross-entropy generalization and symmetry identity (lines 120–136):
  `seqCondEntropy_twoModel_sub_revSeq_eq`, `seqCondEntropy_twoModel_sub_revSeq_of_symm`,
  `abs_seqCondEntropy_twoModel_sub_revSeq_le_of_symm`,
  `seqCondEntropy_twoModel_sub_revSeq_le_of_symm`,
  `abs_avgSeqCondEntropy_twoModel_sub_revSeq_le`, `isBigO_avgSeqCondEntropy_twoModel_sub_revSeq`,
  `revCondDist_symm_flux`, `seqCondEntropy_sub_revSeq_from_twoModel`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Filter Finset ProbabilityTheory

namespace InformationTheory.SequenceEntropy

/-! ### 1. Bayes' rule for the time-reversed conditional distribution -/

/-- Bayes' rule for the time-reversed conditional context distribution: for any $(n + 1)$-tuple
$w = (s_0, \dots, s_n)$ with $p(s_1, \dots, s_n) > 0$,
$\hat p(s_0 \mid s_n, \dots, s_1) = p(s_n \mid s_0, \dots, s_{n-1}) p(s_0, \dots, s_{n-1}) /
p(s_1, \dots, s_n)$. -/
theorem revCondDist_eq_bayes {n : ℕ} {X : Type*}
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (w : Fin (n + 1) → X) (hpos : 0 < pMarg (Fin.tail w)) :
    revCondDist pCond pMarg (revSeq (Fin.tail w)) (w 0) =
      pCond (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) / pMarg (Fin.tail w) := by
  have hpos' : 0 < pMarg (revSeq (revSeq (Fin.tail w))) := by
    rw [revSeq_revSeq]
    exact hpos
  rw [revCondDist_of_pos hpos' (w 0), revSeq_snoc, revSeq_revSeq, Fin.cons_self_tail,
    jointDist_apply, mul_comm (pMarg (Fin.init w))]

/-! ### 2. Decomposition of sequence conditional entropy -/

private lemma seqCondEntropy_eq_joint_add_prefix_of_window_pos {N n : ℕ} {X : Type*} [Fintype X]
    (M : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ) (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    seqCondEntropy M S =
      (-∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist M pMarg w)) +
      ∑ u : Fin n → X, (prefixTupleCount S n u : ℝ) * Real.log (pMarg u) := by
  rw [seqCondEntropy_eq_sum_tupleCount]
  have hterm : ∀ w : Fin (n + 1) → X,
      (tupleCount S (n + 1) w : ℝ) * Real.log (M (Fin.init w) (w (Fin.last n))) =
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist M pMarg w) -
          (tupleCount S (n + 1) w : ℝ) * Real.log (pMarg (Fin.init w)) := by
    intro w
    by_cases hc : tupleCount S (n + 1) w = 0
    · simp [hc]
    · obtain ⟨t, rfl⟩ := (tupleCount_pos_iff S (n + 1) w).mp (Nat.pos_of_ne_zero hc)
      obtain ⟨hM, hm⟩ := hpos t
      rw [jointDist_apply, Real.log_mul hm.ne' hM.ne']
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    add_comm _ (-∑ w : Fin (n + 1) → X,
      (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist M pMarg w))]
  congr 1
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ X))
    (fun w ↦ (tupleCount S (n + 1) w : ℝ) * Real.log (pMarg (Fin.init w))),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [Fin.snocEquiv_apply, Fin.init_snoc]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_tupleCount_snoc]

/-- Decomposition $H_p(S) = H_1 + H_2$ of forward sequence conditional entropy into the negative
joint $(n + 1)$-tuple log-likelihood sum $H_1$ and the prefix $n$-tuple log-marginal sum $H_2$. -/
theorem seqCondEntropy_eq_joint_add_prefix {N n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u s, 0 ≤ pCond u s)
    (pMarg : (Fin n → X) → ℝ) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    seqCondEntropy pCond S =
      (-∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist pCond pMarg w)) +
      ∑ u : Fin n → X, (prefixTupleCount S n u : ℝ) * Real.log (pMarg u) := by
  refine seqCondEntropy_eq_joint_add_prefix_of_window_pos pCond pMarg S fun t ↦ ?_
  have ht := hgen t
  rw [jointDist_apply] at ht
  exact ⟨pos_of_mul_pos_right ht (hpMarg _), pos_of_mul_pos_left ht (hpCond _ _)⟩

/-- Invariance $H'_1 = H_1$ of the joint $(n + 1)$-tuple log-likelihood sum under time reversal
for a stationary context process `(pCond, pMarg)`. -/
theorem rev_joint_log_sum_eq {N n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u s, 0 ≤ pCond u s)
    (pMarg : (Fin n → X) → ℝ) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) (S : Fin N → X) :
    -∑ w : Fin (n + 1) → X,
        (tupleCount (revSeq S) (n + 1) w : ℝ) *
          Real.log (jointDist (revCondDist pCond pMarg) (revMarginal pMarg) w) =
      -∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist pCond pMarg w) := by
  congr 1
  simp_rw [tupleCount_revSeq, jointDist_revCondDist_revMarginal hpCond hpMarg hstat]
  exact Equiv.sum_comp (revSeqEquiv (n + 1) X)
    fun w ↦ (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist pCond pMarg w)

/-- Telescoping boundary evaluation $H_2 - H'_2 = \log p(\vec x_f) - \log p(\vec x_l)$ for the
difference of forward and reversed prefix $n$-tuple log-marginal sums when $n \le N$. -/
theorem prefix_log_sum_sub_revSeq {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n ≤ N) (pMarg : (Fin n → X) → ℝ) (S : Fin N → X) :
    (∑ u : Fin n → X, (prefixTupleCount S n u : ℝ) * Real.log (pMarg u)) -
      (∑ u : Fin n → X,
        (prefixTupleCount (revSeq S) n u : ℝ) * Real.log (revMarginal pMarg u)) =
      Real.log (pMarg (firstTuple hn S)) - Real.log (pMarg (lastTuple hn S)) := by
  have hrev :
      ∑ u : Fin n → X,
        (prefixTupleCount (revSeq S) n u : ℝ) * Real.log (revMarginal pMarg u) =
      ∑ u : Fin n → X,
        (prefixTupleCount (revSeq S) n (revSeq u) : ℝ) * Real.log (pMarg u) := by
    refine (Equiv.sum_comp (revSeqEquiv n X)
      fun u ↦ (prefixTupleCount (revSeq S) n u : ℝ) * Real.log (revMarginal pMarg u)).symm.trans ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [revSeqEquiv_apply, revMarginal_apply, revSeq_revSeq]
  rw [hrev, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact sum_prefixTupleCount_sub_revSeq hn S (fun u ↦ Real.log (pMarg u))

/-! ### 3. Main time-reversal conditional entropy theorem and $O(1/N)$ bounds -/

private lemma firstTuple_pos_of_pos_window {N n : ℕ} {X : Type*}
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u s, 0 ≤ pCond u s)
    (pMarg : (Fin n → X) → ℝ) (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    0 < pMarg (firstTuple (by omega : n ≤ N) S) := by
  have ht := hgen ⟨0, by omega⟩
  rw [jointDist_apply, init_seqWindow_succ, seqWindow_zero (by omega : n ≤ N) S] at ht
  exact pos_of_mul_pos_left ht (hpCond _ _)

private lemma tail_seqWindow_last {N n : ℕ} {X : Type*}
    (hn : n + 1 ≤ N) (S : Fin N → X) :
    Fin.tail (seqWindow S (n + 1) ⟨N - (n + 1), by omega⟩) =
      lastTuple (by omega : n ≤ N) S := by
  rw [tail_seqWindow_succ, ← seqWindow_last (by omega : n ≤ N) S]
  congr 1
  ext
  simp only
  omega

private lemma lastTuple_pos_of_pos_window {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u s, 0 ≤ pCond u s)
    (pMarg : (Fin n → X) → ℝ) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    0 < pMarg (lastTuple (by omega : n ≤ N) S) := by
  let w : Fin (n + 1) → X := seqWindow S (n + 1) ⟨N - (n + 1), by omega⟩
  have hpos_w : 0 < jointDist pCond pMarg (Fin.cons (w 0) (lastTuple (by omega : n ≤ N) S)) := by
    have hw : Fin.cons (w 0) (lastTuple (by omega : n ≤ N) S) = w := by
      rw [← tail_seqWindow_last hn S, Fin.cons_self_tail]
    rw [hw]
    exact hgen ⟨N - (n + 1), by omega⟩
  have hsingle :
      jointDist pCond pMarg (Fin.cons (w 0) (lastTuple (by omega : n ≤ N) S)) ≤
        ∑ s₀ : X, jointDist pCond pMarg (Fin.cons s₀ (lastTuple (by omega : n ≤ N) S)) :=
    Finset.single_le_sum
      (f := fun s₀ : X ↦ jointDist pCond pMarg (Fin.cons s₀ (lastTuple (by omega : n ≤ N) S)))
      (fun s₀ _ ↦ jointDist_nonneg hpCond hpMarg _) (Finset.mem_univ (w 0))
  rw [isStationaryContext_iff.mp hstat (lastTuple (by omega : n ≤ N) S)] at hsingle
  exact lt_of_lt_of_le hpos_w hsingle

private lemma log_sub_log_le_processEntropyBound {n : ℕ} {X : Type*} [Fintype X]
    {pMarg : (Fin n → X) → ℝ} (hpMarg : IsProbDist pMarg)
    {u v : Fin n → X} (hu : 0 < pMarg u) (hv : 0 < pMarg v) :
    Real.log (pMarg u) - Real.log (pMarg v) ≤ processEntropyBound pMarg := by
  have hle : Real.log (pMarg u) ≤ 0 := Real.log_nonpos hu.le (hpMarg.le_one u)
  have hbound : -Real.log (pMarg v) ≤ processEntropyBound pMarg := neg_log_le_processEntropyBound hv
  linarith

/-- Generalization of the time-reversal conditional entropy theorem to all $n \le N$ (including
the zero-window boundary case $N = n$ when $p(\vec x_f) > 0$). -/
theorem seqCondEntropy_sub_revSeq_of_le {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t))
    (hfirst : 0 < pMarg (firstTuple hn S)) :
    seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
      Real.log (pMarg (firstTuple hn S)) - Real.log (pMarg (lastTuple hn S)) ∧
    seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) ≤
      processEntropyBound pMarg := by
  have hpCond_nonneg : ∀ u s, 0 ≤ pCond u s := fun u s ↦ (hpCond u).nonneg s
  have hrev_gen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist (revCondDist pCond pMarg) (revMarginal pMarg)
        (seqWindow (revSeq S) (n + 1) t) := by
    intro t
    rw [jointDist_revCondDist_revMarginal hpCond_nonneg hpMarg.nonneg hstat,
      seqWindow_revSeq, revSeq_revSeq]
    exact hgen t.rev
  have hf : seqCondEntropy pCond S =
      (-∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist pCond pMarg w)) +
      ∑ u : Fin n → X, (prefixTupleCount S n u : ℝ) * Real.log (pMarg u) :=
    seqCondEntropy_eq_joint_add_prefix pCond hpCond_nonneg pMarg hpMarg.nonneg S hgen
  have hb : seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
      (-∑ w : Fin (n + 1) → X,
        (tupleCount (revSeq S) (n + 1) w : ℝ) *
          Real.log (jointDist (revCondDist pCond pMarg) (revMarginal pMarg) w)) +
      ∑ u : Fin n → X,
        (prefixTupleCount (revSeq S) n u : ℝ) * Real.log (revMarginal pMarg u) :=
    seqCondEntropy_eq_joint_add_prefix (revCondDist pCond pMarg)
      (fun u s ↦ revCondDist_nonneg hpCond_nonneg hpMarg.nonneg u s)
      (revMarginal pMarg) (fun u ↦ hpMarg.nonneg (revSeq u)) (revSeq S) hrev_gen
  have heq : seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
      Real.log (pMarg (firstTuple hn S)) - Real.log (pMarg (lastTuple hn S)) := by
    rw [hf, hb, rev_joint_log_sum_eq pCond hpCond_nonneg pMarg hpMarg.nonneg hstat S,
      add_sub_add_left_eq_sub]
    exact prefix_log_sum_sub_revSeq hn pMarg S
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlast : 0 < pMarg (lastTuple hn S) := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rwa [lastTuple_eq_firstTuple_of_eq]
    · exact lastTuple_pos_of_pos_window hlt pCond hpCond_nonneg pMarg hpMarg.nonneg hstat S hgen
  exact log_sub_log_le_processEntropyBound hpMarg hfirst hlast

/-- **Time-reversal conditional entropy identity**: for a sequence $S$ of length $N \ge n + 1$
generated by a stationary $n$-context process $(p(\cdot \mid u), p(u))$ with strictly positive joint
probability on every $(n + 1)$-window of $S$,
$$H_p(S) - H_{\hat p}(\hat S) = \log p(\vec x_f) - \log p(\vec x_l).$$ -/
theorem seqCondEntropy_sub_revSeq {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
      Real.log (pMarg (firstTuple (by omega : n ≤ N) S)) -
        Real.log (pMarg (lastTuple (by omega : n ≤ N) S)) := by
  have hfirst := firstTuple_pos_of_pos_window hn pCond (fun u s ↦ (hpCond u).nonneg s) pMarg S hgen
  exact (seqCondEntropy_sub_revSeq_of_le (by omega : n ≤ N) pCond hpCond pMarg hpMarg hstat S
    hgen hfirst).1

/-- Upper bound $H_p(S) - H_{\hat p}(\hat S) \le C$ on the forward-backward conditional entropy
difference by `processEntropyBound pMarg`. -/
theorem seqCondEntropy_sub_revSeq_le {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) ≤
      processEntropyBound pMarg := by
  have hfirst := firstTuple_pos_of_pos_window hn pCond (fun u s ↦ (hpCond u).nonneg s) pMarg S hgen
  exact (seqCondEntropy_sub_revSeq_of_le (by omega : n ≤ N) pCond hpCond pMarg hpMarg hstat S
    hgen hfirst).2

/-- Two-sided bound $|H_p(S) - H_{\hat p}(\hat S)| \le C$ on the forward-backward conditional
entropy difference by `processEntropyBound pMarg`. -/
theorem abs_seqCondEntropy_sub_revSeq_le {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    |seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S)| ≤
      processEntropyBound pMarg := by
  have hpCond_nonneg : ∀ u s, 0 ≤ pCond u s := fun u s ↦ (hpCond u).nonneg s
  have hfirst := firstTuple_pos_of_pos_window hn pCond hpCond_nonneg pMarg S hgen
  have hlast := lastTuple_pos_of_pos_window hn pCond hpCond_nonneg pMarg hpMarg.nonneg hstat S hgen
  rw [seqCondEntropy_sub_revSeq hn pCond hpCond pMarg hpMarg hstat S hgen, abs_le]
  refine ⟨?_, log_sub_log_le_processEntropyBound hpMarg hfirst hlast⟩
  have hrev := log_sub_log_le_processEntropyBound hpMarg hlast hfirst
  linarith

/-- Existential form of the main theorem: for every stationary $n$-context process
$(p(\cdot \mid u), p(u))$, there exists a process-dependent constant $C \ge 0$ uniformly bounding
$H_p(S) - H_{\hat p}(\hat S) = \log p(\vec x_f) - \log p(\vec x_l) \le C$ across all sequence
lengths $N \ge n + 1$. -/
theorem exists_seqCondEntropy_sub_revSeq_bound {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u, IsProbDist (pCond u))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hstat : IsStationaryContext pCond pMarg) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (hn : n + 1 ≤ N) (S : Fin N → X),
        (∀ t : Fin (N + 1 - (n + 1)),
          0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) →
        seqCondEntropy pCond S -
            seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
          Real.log (pMarg (firstTuple (by omega : n ≤ N) S)) -
            Real.log (pMarg (lastTuple (by omega : n ≤ N) S)) ∧
        seqCondEntropy pCond S -
            seqCondEntropy (revCondDist pCond pMarg) (revSeq S) ≤ C :=
  ⟨processEntropyBound pMarg, processEntropyBound_nonneg hpMarg, fun _ hn S hgen ↦
    ⟨seqCondEntropy_sub_revSeq hn pCond hpCond pMarg hpMarg hstat S hgen,
      seqCondEntropy_sub_revSeq_le hn pCond hpCond pMarg hpMarg hstat S hgen⟩⟩

/-- Explicit $C / N$ bound on the difference of length-normalized average conditional entropies
$\frac{1}{N} H_p(S)$ and $\frac{1}{N} H_{\hat p}(\hat S)$. -/
theorem abs_avgSeqCondEntropy_sub_revSeq_le {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    |avgSeqCondEntropy pCond S -
        avgSeqCondEntropy (revCondDist pCond pMarg) (revSeq S)| ≤
      processEntropyBound pMarg / (N : ℝ) := by
  rw [avgSeqCondEntropy_def, avgSeqCondEntropy_def, ← mul_sub, abs_mul]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [abs_of_pos (one_div_pos.mpr hN), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (abs_seqCondEntropy_sub_revSeq_le hn pCond hpCond pMarg hpMarg hstat S hgen) hN.le

/-- **Asymptotic $O(1/N)$ time-reversal invariance of average conditional entropy**: as
$N \to \infty$, the difference between forward and backward length-normalized conditional entropies
is $O(1/N)$. -/
theorem isBigO_avgSeqCondEntropy_sub_revSeq {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u, IsProbDist (pCond u))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hstat : IsStationaryContext pCond pMarg)
    (S : (N : ℕ) → Fin N → X)
    (hgen : ∀ᶠ N in Filter.atTop,
      ∀ t : Fin (N + 1 - (n + 1)),
        0 < jointDist pCond pMarg (seqWindow (S N) (n + 1) t)) :
    (fun N : ℕ ↦ avgSeqCondEntropy pCond (S N) -
        avgSeqCondEntropy (revCondDist pCond pMarg) (revSeq (S N))) =O[Filter.atTop]
      (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (processEntropyBound pMarg) ?_
  filter_upwards [Filter.eventually_ge_atTop (n + 1), hgen] with N hn hgenN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos), mul_one_div]
  exact abs_avgSeqCondEntropy_sub_revSeq_le hn pCond hpCond pMarg hpMarg hstat (S N) hgenN

/-! ### 4. Two-model cross-entropy generalization and symmetry theorem -/

/-- Exact two-model cross-entropy difference identity: for two conditional models $M$ and $\hat M$
and context marginal $p$ strictly positive on all $(n + 1)$-windows of $S$ and $\hat S$,
$H_M(S) - H_{\hat M}(\hat S)$ equals the boundary log-marginal difference $\log p(\vec x_f) -
\log p(\vec x_l)$ minus the empirical $(n + 1)$-tuple log-ratio sum comparing
$M(w_n \mid w_0 \cdots w_{n-1}) p(w_0 \cdots w_{n-1})$ against
$\hat M(w_0 \mid w_n \cdots w_1) \hat p(w_n \cdots w_1)$. -/
theorem seqCondEntropy_twoModel_sub_revSeq_eq {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (S : Fin N → X)
    (hposM : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t)))
    (hposMRev : ∀ t : Fin (N + 1 - (n + 1)),
      0 < MRev (Fin.init (seqWindow (revSeq S) (n + 1) t))
          (seqWindow (revSeq S) (n + 1) t (Fin.last n)) ∧
        0 < revMarginal pMarg (Fin.init (seqWindow (revSeq S) (n + 1) t))) :
    seqCondEntropy M S - seqCondEntropy MRev (revSeq S) =
      (Real.log (pMarg (firstTuple hn S)) - Real.log (pMarg (lastTuple hn S))) -
        ∑ w : Fin (n + 1) → X,
          (tupleCount S (n + 1) w : ℝ) *
            Real.log ((M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w)) /
              (MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
                revMarginal pMarg (Fin.init (revSeq w)))) := by
  have hf := seqCondEntropy_eq_joint_add_prefix_of_window_pos M pMarg S hposM
  have hb := seqCondEntropy_eq_joint_add_prefix_of_window_pos MRev (revMarginal pMarg)
    (revSeq S) hposMRev
  have hrev_joint :
      (∑ w : Fin (n + 1) → X,
        (tupleCount (revSeq S) (n + 1) w : ℝ) *
          Real.log (jointDist MRev (revMarginal pMarg) w)) =
      ∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) *
          Real.log (jointDist MRev (revMarginal pMarg) (revSeq w)) := by
    refine (Equiv.sum_comp (revSeqEquiv (n + 1) X)
      fun w ↦ (tupleCount (revSeq S) (n + 1) w : ℝ) *
        Real.log (jointDist MRev (revMarginal pMarg) w)).symm.trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [revSeqEquiv_apply, tupleCount_revSeq, revSeq_revSeq]
  have hjoint_diff :
      (∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) * Real.log (jointDist M pMarg w)) -
      (∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) *
          Real.log (jointDist MRev (revMarginal pMarg) (revSeq w))) =
      ∑ w : Fin (n + 1) → X,
        (tupleCount S (n + 1) w : ℝ) *
          Real.log ((M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w)) /
            (MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
              revMarginal pMarg (Fin.init (revSeq w)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hc : tupleCount S (n + 1) w = 0
    · simp [hc]
    · obtain ⟨t, rfl⟩ := (tupleCount_pos_iff S (n + 1) w).mp (Nat.pos_of_ne_zero hc)
      obtain ⟨hM, hm⟩ := hposM t
      have hrev_win : revSeq (seqWindow S (n + 1) t) = seqWindow (revSeq S) (n + 1) t.rev := by
        rw [seqWindow_revSeq, Fin.rev_rev]
      obtain ⟨hMRev, hmRev⟩ := hposMRev t.rev
      rw [← hrev_win] at hMRev hmRev
      have hnum : 0 < M (Fin.init (seqWindow S (n + 1) t))
          (seqWindow S (n + 1) t (Fin.last n)) * pMarg (Fin.init (seqWindow S (n + 1) t)) :=
        mul_pos hM hm
      have hden : 0 < MRev (Fin.init (revSeq (seqWindow S (n + 1) t)))
          (revSeq (seqWindow S (n + 1) t) (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq (seqWindow S (n + 1) t))) :=
        mul_pos hMRev hmRev
      rw [jointDist_apply, jointDist_apply,
        mul_comm (pMarg (Fin.init (seqWindow S (n + 1) t))),
        mul_comm (revMarginal pMarg (Fin.init (revSeq (seqWindow S (n + 1) t)))),
        ← mul_sub, Real.log_div hnum.ne' hden.ne']
  rw [hf, hb, hrev_joint]
  have hpref := prefix_log_sum_sub_revSeq hn pMarg S
  linarith

private lemma twoModel_rev_window_pos_of_symm {N n : ℕ} {X : Type*}
    (M MRev : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (hpMarg_nonneg : ∀ u, 0 ≤ pMarg u)
    (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    ∀ t : Fin (N + 1 - (n + 1)),
      0 < MRev (Fin.init (seqWindow (revSeq S) (n + 1) t))
          (seqWindow (revSeq S) (n + 1) t (Fin.last n)) ∧
        0 < revMarginal pMarg (Fin.init (seqWindow (revSeq S) (n + 1) t)) := by
  intro t
  rw [seqWindow_revSeq]
  let w : Fin (n + 1) → X := seqWindow S (n + 1) t.rev
  obtain ⟨hM, hm⟩ := hpos t.rev
  have hprod : 0 < MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
      revMarginal pMarg (Fin.init (revSeq w)) := by
    rw [← hsym w]
    exact mul_pos hM hm
  have hmarg_nonneg : 0 ≤ revMarginal pMarg (Fin.init (revSeq w)) := by
    rw [revMarginal_apply]
    exact hpMarg_nonneg _
  exact ⟨pos_of_mul_pos_left hprod hmarg_nonneg,
    pos_of_mul_pos_right hprod (hMRev _ _)⟩

/-- **Two-model symmetric cross-entropy identity**: when forward and backward models $M, \hat M$
satisfy $M(w_n \mid w_0 \cdots w_{n-1}) p(w_0 \cdots w_{n-1}) =
\hat M(w_0 \mid w_n \cdots w_1) \hat p(w_n \cdots w_1)$ for all $(n + 1)$-tuples $w$, their
cross-entropy difference on $S$ and $\hat S$ equals $\log p(\vec x_f) - \log p(\vec x_l)$. -/
theorem seqCondEntropy_twoModel_sub_revSeq_of_symm {N n : ℕ} {X : Type*}
    (hn : n + 1 ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (hpMarg_nonneg : ∀ u, 0 ≤ pMarg u)
    (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    seqCondEntropy M S - seqCondEntropy MRev (revSeq S) =
      Real.log (pMarg (firstTuple (by omega : n ≤ N) S)) -
        Real.log (pMarg (lastTuple (by omega : n ≤ N) S)) := by
  have hposMRev := twoModel_rev_window_pos_of_symm M MRev pMarg hsym hMRev hpMarg_nonneg S hpos
  rw [seqCondEntropy_def, seqCondEntropy_def]
  have hrev_sum :
      (∑ t : Fin (N + 1 - (n + 1)),
        Real.log (MRev (Fin.init (seqWindow (revSeq S) (n + 1) t))
          (seqWindow (revSeq S) (n + 1) t (Fin.last n)))) =
      ∑ t : Fin (N + 1 - (n + 1)),
        Real.log (MRev (Fin.init (revSeq (seqWindow S (n + 1) t)))
          (revSeq (seqWindow S (n + 1) t) (Fin.last n))) := by
    refine (Equiv.sum_comp Fin.revPerm
      (fun t : Fin (N + 1 - (n + 1)) ↦
        Real.log (MRev (Fin.init (seqWindow (revSeq S) (n + 1) t))
          (seqWindow (revSeq S) (n + 1) t (Fin.last n))))).symm.trans ?_
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.revPerm_apply, seqWindow_revSeq, Fin.rev_rev]
  rw [hrev_sum, neg_sub_neg, ← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin (N + 1 - (n + 1)),
      Real.log (MRev (Fin.init (revSeq (seqWindow S (n + 1) t)))
        (revSeq (seqWindow S (n + 1) t) (Fin.last n))) -
      Real.log (M (Fin.init (seqWindow S (n + 1) t))
        (seqWindow S (n + 1) t (Fin.last n))) =
      Real.log (pMarg (seqWindow S n ⟨t.val, by omega⟩)) -
        Real.log (pMarg (seqWindow S n ⟨t.val + 1, by omega⟩)) := by
    intro t
    let w : Fin (n + 1) → X := seqWindow S (n + 1) t
    obtain ⟨hM, hm⟩ := hpos t
    have hrev_win : revSeq w = seqWindow (revSeq S) (n + 1) t.rev := by
      rw [seqWindow_revSeq, Fin.rev_rev]
    obtain ⟨hMRev_t, hmRev_t⟩ := hposMRev t.rev
    rw [← hrev_win] at hMRev_t hmRev_t
    have h1 : Real.log (M (Fin.init w) (w (Fin.last n))) =
        Real.log (M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w)) -
          Real.log (pMarg (Fin.init w)) := by
      rw [Real.log_mul hM.ne' hm.ne']
      ring
    have h2 : Real.log (MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n))) =
        Real.log (MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w))) -
          Real.log (revMarginal pMarg (Fin.init (revSeq w))) := by
      rw [Real.log_mul hMRev_t.ne' hmRev_t.ne']
      ring
    rw [h1, h2, ← hsym w, revMarginal_apply, init_revSeq, revSeq_revSeq,
      init_seqWindow_succ, tail_seqWindow_succ]
    ring
  simp_rw [hterm]
  have hsub : N - n = N + 1 - (n + 1) := by omega
  let g : Fin (N - n + 1) → ℝ := fun k ↦ Real.log (pMarg (seqWindow S n ⟨k.val, by omega⟩))
  have htele :
      (∑ t : Fin (N + 1 - (n + 1)),
        (Real.log (pMarg (seqWindow S n ⟨t.val, by omega⟩)) -
          Real.log (pMarg (seqWindow S n ⟨t.val + 1, by omega⟩)))) =
      ∑ t : Fin (N - n), (g t.castSucc - g t.succ) :=
    Equiv.sum_comp (finCongr hsub.symm) (fun t : Fin (N - n) ↦ g t.castSucc - g t.succ)
  have hcast : (∑ t : Fin (N - n), g t.castSucc) + g (Fin.last (N - n)) =
      ∑ k : Fin (N - n + 1), g k := (Fin.sum_univ_castSucc g).symm
  have hsucc : g 0 + ∑ t : Fin (N - n), g t.succ =
      ∑ k : Fin (N - n + 1), g k := (Fin.sum_univ_succ g).symm
  rw [htele, Finset.sum_sub_distrib]
  have hdiff : (∑ t : Fin (N - n), g t.castSucc) - ∑ t : Fin (N - n), g t.succ =
      g 0 - g (Fin.last (N - n)) := by linarith
  rw [hdiff]
  dsimp only [g]
  simp only [Fin.val_zero, Fin.val_last]
  rw [seqWindow_zero (by omega : n ≤ N) S, seqWindow_last (by omega : n ≤ N) S]

private lemma twoModel_boundary_pos_of_symm {N n : ℕ} {X : Type*}
    (hn : n + 1 ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    0 < pMarg (firstTuple (by omega : n ≤ N) S) ∧
      0 < pMarg (lastTuple (by omega : n ≤ N) S) := by
  have hfirst : 0 < pMarg (firstTuple (by omega : n ≤ N) S) := by
    have h0 := (hpos ⟨0, by omega⟩).2
    rwa [init_seqWindow_succ, seqWindow_zero (by omega : n ≤ N) S] at h0
  have hlast : 0 < pMarg (lastTuple (by omega : n ≤ N) S) := by
    let w : Fin (n + 1) → X := seqWindow S (n + 1) ⟨N - (n + 1), by omega⟩
    obtain ⟨hM, hm⟩ := hpos ⟨N - (n + 1), by omega⟩
    have hprod : 0 < MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
        revMarginal pMarg (Fin.init (revSeq w)) := by
      rw [← hsym w]
      exact mul_pos hM hm
    have hrev_marg : revMarginal pMarg (Fin.init (revSeq w)) =
        pMarg (lastTuple (by omega : n ≤ N) S) := by
      rw [revMarginal_apply, init_revSeq, revSeq_revSeq, tail_seqWindow_last hn S]
    rw [hrev_marg] at hprod
    exact pos_of_mul_pos_right hprod (hMRev _ _)
  exact ⟨hfirst, hlast⟩

/-- Two-sided bound $|H_M(S) - H_{\hat M}(\hat S)| \le C$ for symmetric models $M, \hat M$
by `processEntropyBound pMarg`. -/
theorem abs_seqCondEntropy_twoModel_sub_revSeq_le_of_symm {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    |seqCondEntropy M S - seqCondEntropy MRev (revSeq S)| ≤
      processEntropyBound pMarg := by
  obtain ⟨hfirst, hlast⟩ := twoModel_boundary_pos_of_symm hn M MRev pMarg hsym hMRev S hpos
  rw [seqCondEntropy_twoModel_sub_revSeq_of_symm hn M MRev pMarg hsym hMRev hpMarg.nonneg S hpos,
    abs_le]
  refine ⟨?_, log_sub_log_le_processEntropyBound hpMarg hfirst hlast⟩
  have hrev := log_sub_log_le_processEntropyBound hpMarg hlast hfirst
  linarith

/-- Upper bound $H_M(S) - H_{\hat M}(\hat S) \le C$ for symmetric models $M, \hat M$ by
`processEntropyBound pMarg`. -/
theorem seqCondEntropy_twoModel_sub_revSeq_le_of_symm {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    seqCondEntropy M S - seqCondEntropy MRev (revSeq S) ≤
      processEntropyBound pMarg :=
  (le_abs_self _).trans
    (abs_seqCondEntropy_twoModel_sub_revSeq_le_of_symm hn M MRev pMarg hpMarg hsym hMRev S hpos)

/-- Explicit $C / N$ bound on $|\Delta H| = \frac{1}{N} |H_M(S) - H_{\hat M}(\hat S)|$ for
symmetric models $M, \hat M$. -/
theorem abs_avgSeqCondEntropy_twoModel_sub_revSeq_le {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s) (S : Fin N → X)
    (hpos : ∀ t : Fin (N + 1 - (n + 1)),
      0 < M (Fin.init (seqWindow S (n + 1) t)) (seqWindow S (n + 1) t (Fin.last n)) ∧
        0 < pMarg (Fin.init (seqWindow S (n + 1) t))) :
    |avgSeqCondEntropy M S - avgSeqCondEntropy MRev (revSeq S)| ≤
      processEntropyBound pMarg / (N : ℝ) := by
  rw [avgSeqCondEntropy_def, avgSeqCondEntropy_def, ← mul_sub, abs_mul]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [abs_of_pos (one_div_pos.mpr hN), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (abs_seqCondEntropy_twoModel_sub_revSeq_le_of_symm hn M MRev pMarg hpMarg hsym hMRev S hpos)
    hN.le

/-- Asymptotic $O(1/N)$ bound on the average cross-entropy discrepancy
$\Delta H = \frac{1}{N}(H_M(S_N) - H_{\hat M}(\hat S_N))$ for symmetric models $M, \hat M$. -/
theorem isBigO_avgSeqCondEntropy_twoModel_sub_revSeq {n : ℕ} {X : Type*} [Fintype X]
    (M MRev : (Fin n → X) → (X → ℝ))
    (pMarg : (Fin n → X) → ℝ) (hpMarg : IsProbDist pMarg)
    (hsym : ∀ w : Fin (n + 1) → X,
      M (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
        MRev (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
          revMarginal pMarg (Fin.init (revSeq w)))
    (hMRev : ∀ u s, 0 ≤ MRev u s)
    (S : (N : ℕ) → Fin N → X)
    (hpos : ∀ᶠ N in Filter.atTop,
      ∀ t : Fin (N + 1 - (n + 1)),
        0 < M (Fin.init (seqWindow (S N) (n + 1) t))
            (seqWindow (S N) (n + 1) t (Fin.last n)) ∧
          0 < pMarg (Fin.init (seqWindow (S N) (n + 1) t))) :
    (fun N : ℕ ↦ avgSeqCondEntropy M (S N) -
        avgSeqCondEntropy MRev (revSeq (S N))) =O[Filter.atTop]
      (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (processEntropyBound pMarg) ?_
  filter_upwards [Filter.eventually_ge_atTop (n + 1), hpos] with N hn hposN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos), mul_one_div]
  exact abs_avgSeqCondEntropy_twoModel_sub_revSeq_le hn M MRev pMarg hpMarg hsym hMRev (S N) hposN

/-- Context-weighted symmetry relation linking a stationary forward conditional model `pCond` and
its canonical time reversal `revCondDist pCond pMarg`. -/
lemma revCondDist_symm_flux {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (hpCond : ∀ u s, 0 ≤ pCond u s)
    (pMarg : (Fin n → X) → ℝ) (hpMarg : ∀ u, 0 ≤ pMarg u)
    (hstat : IsStationaryContext pCond pMarg) (w : Fin (n + 1) → X) :
    pCond (Fin.init w) (w (Fin.last n)) * pMarg (Fin.init w) =
      revCondDist pCond pMarg (Fin.init (revSeq w)) (revSeq w (Fin.last n)) *
        revMarginal pMarg (Fin.init (revSeq w)) := by
  rw [mul_comm (pCond (Fin.init w) (w (Fin.last n))), ← jointDist_apply,
    mul_comm (revCondDist pCond pMarg (Fin.init (revSeq w)) (revSeq w (Fin.last n))),
    ← jointDist_apply, jointDist_revCondDist_revMarginal hpCond hpMarg hstat, revSeq_revSeq]

/-- Direct derivation of `seqCondEntropy_sub_revSeq` as a specialization of the two-model symmetry
theorem `seqCondEntropy_twoModel_sub_revSeq_of_symm` with `MRev = revCondDist pCond pMarg`. -/
theorem seqCondEntropy_sub_revSeq_from_twoModel {N n : ℕ} {X : Type*} [Fintype X]
    (hn : n + 1 ≤ N) (pCond : (Fin n → X) → (X → ℝ))
    (hpCond : ∀ u, IsProbDist (pCond u)) (pMarg : (Fin n → X) → ℝ)
    (hpMarg : IsProbDist pMarg) (hstat : IsStationaryContext pCond pMarg)
    (S : Fin N → X)
    (hgen : ∀ t : Fin (N + 1 - (n + 1)),
      0 < jointDist pCond pMarg (seqWindow S (n + 1) t)) :
    seqCondEntropy pCond S - seqCondEntropy (revCondDist pCond pMarg) (revSeq S) =
      Real.log (pMarg (firstTuple (by omega : n ≤ N) S)) -
        Real.log (pMarg (lastTuple (by omega : n ≤ N) S)) := by
  have hpCond_nonneg : ∀ u s, 0 ≤ pCond u s := fun u s ↦ (hpCond u).nonneg s
  refine seqCondEntropy_twoModel_sub_revSeq_of_symm hn pCond (revCondDist pCond pMarg) pMarg
    (revCondDist_symm_flux pCond hpCond_nonneg pMarg hpMarg.nonneg hstat)
    (fun u s ↦ revCondDist_nonneg hpCond_nonneg hpMarg.nonneg u s) hpMarg.nonneg S fun t ↦ ?_
  have ht := hgen t
  rw [jointDist_apply] at ht
  exact ⟨pos_of_mul_pos_right ht (hpMarg.nonneg _), pos_of_mul_pos_left ht (hpCond_nonneg _ _)⟩

end InformationTheory.SequenceEntropy
