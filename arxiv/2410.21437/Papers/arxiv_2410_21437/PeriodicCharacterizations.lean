module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characterizations of Positive-Index Periodic Sequences

This module formalizes Section 5 ("On Characterizations of Periodic Sequences") of Angshuman R.
Goswami, *Revisiting Fekete's Lemma, Subadditive and Periodic Sequences* (`arXiv:2410.21437`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Positive-index periodicity**: `IsPeriodicPos u L` requiring $0 < L$ and $u(n + L) = u(n)$ for
   all $n \ge 1$, together with forward natural-multiple shifts (`IsPeriodicPos.add_nat_mul`),
   signed integer shifts (`IsPeriodicPos.zshift`, `isPeriodicPos_iff_int_shift`), and the bridge
   from `Function.Periodic` (`isPeriodicPos_of_periodic`).
2. **Partial-sum block characterization**: `partialSumSeq u n` ($S_n = \sum_{j=1}^n u_j$) and
   `blockSumSeq u L i n` ($v_n^i = S_{i + (n - 1)L} - S_{(n - 1)L}$), together with the
   bidirectional equivalence `isPeriodicPos_iff_blockSumSeq_const` proving that $u$ is
   $L$-periodic on positive indices if and only if each block-sum sequence
   $n \mapsto v_n^i$ ($1 \le i \le L$, $n \ge 1$) is constant.
3. **Sequence distinctness, inclusion, and merger characterizations**: `SeqDisjointValues`,
   `SeqValueSubset`, round-robin Euclidean interleaved mergers (`IsInterleavedMerger`), and
   order-preserving index-partition mergers (`IsPartitionMerger`). We establish:
   - the sharp round-robin characterization `interleavedMerger_isPeriodicPos_iff`,
   - the faithful forward partition-merger theorem
     `exists_partitionMerger_constant_disjoint_of_isPeriodicPos` decomposing any positive-index
     $L$-periodic sequence into $1 \le \ell \le L$ pairwise value-disjoint constant infinite
     subsequences whose index ranges are $L$-periodic and partition $[1, \infty) \cap \mathbb{N}$,
   - the sharp repaired partition-merger converse `isPeriodicPos_of_periodic_partitionMerger` when
     each index part is $L$-periodic.
4. **Witnesses and sharpness counterexamples**: `threePeriodic_repeated_witness` shows that
   $u = (1, 2, 1, 1, 2, 1, \dots)$ admits a disjoint partition merger of $\ell = 2 < 3$ constant
   subsequences while admitting no pairwise value-disjoint interleaved merger for any
   $1 \le \ell \le 3$; `not_isPeriodicPos_of_nonperiodic_partitionMerger` shows that an arbitrary
   partition merger of $2$ disjoint constant infinite subsequences need not be periodic when part
   periodicity is omitted.

## Main declarations

* `Papers.arxiv_2410_21437.IsPeriodicPos`, `isPeriodicPos_def`, `isPeriodicPos_iff`,
  `IsPeriodicPos.add_nat_mul`, `IsPeriodicPos.zshift`, `isPeriodicPos_iff_int_shift`,
  `isPeriodicPos_of_periodic`.
* `Papers.arxiv_2410_21437.partialSumSeq`, `partialSumSeq_def`, `partialSumSeq_zero`,
  `partialSumSeq_succ`, `blockSumSeq`, `blockSumSeq_def`, `blockSumSeq_eq_sum`,
  `blockSumSeq_const_of_isPeriodicPos`, `isPeriodicPos_of_blockSumSeq_const`,
  `isPeriodicPos_iff_blockSumSeq_const`.
* `Papers.arxiv_2410_21437.SeqDisjointValues`, `SeqValueSubset`, `IsInterleavedMerger`,
  `IsPartitionMerger`, `IsPartitionMerger.seqValueSubset`.
* `Papers.arxiv_2410_21437.interleavedMerger_isPeriodicPos_iff`,
  `Papers.arxiv_2410_21437.exists_partitionMerger_constant_disjoint_of_isPeriodicPos`,
  `Papers.arxiv_2410_21437.isPeriodicPos_of_periodic_partitionMerger`,
  `Papers.arxiv_2410_21437.isPeriodicPos_iff_periodic_partitionMerger`.

## Source correspondence

Reference: `main.tex` (`\section{On Characterizations of Periodic
Sequences}`, lines 451--541).

* Lines 129--132, 392--396 --- `IsPeriodicPos`, `isPeriodicPos_iff_int_shift`.
* Lines 452--491 --- `partialSumSeq`, `blockSumSeq`,
  `blockSumSeq_const_of_isPeriodicPos`, `isPeriodicPos_of_blockSumSeq_const`,
  `isPeriodicPos_iff_blockSumSeq_const`.
* Lines 494--498 --- `SeqDisjointValues`, `IsInterleavedMerger`, `IsPartitionMerger`,
  `SeqValueSubset`.
* Lines 499--541 --- `interleavedMerger_isPeriodicPos_iff`,
  `exists_partitionMerger_constant_disjoint_of_isPeriodicPos`,
  `isPeriodicPos_of_periodic_partitionMerger`.

## Formalization Notes

In Section 5 of `arXiv:2410.21437`, the merger symbol $\bigvee_{i=1}^L$ is introduced via Euclid's
division $n = i + k L$ (`IsInterleavedMerger`), whereas the proof of the second characterization
handles repeated values within a period by merging distinct residue classes into a
non-uniformly-spaced subsequence (`IsPartitionMerger`). Under the strict round-robin definition
`IsInterleavedMerger`, a periodic sequence with repeated values in a minimal period (such as
$u = (1, 2, 1, 1, 2, 1, \dots)$ of period $L = 3$, formalized in `threePeriodic_repeated_witness`)
admits no pairwise value-disjoint interleaved merger for any $1 \le \ell \le L$, while dropping
value-disjointness gives the sharp equivalence `interleavedMerger_isPeriodicPos_iff`. Conversely,
under the general order-preserving partition-merger interpretation `IsPartitionMerger`, the forward
decomposition `exists_partitionMerger_constant_disjoint_of_isPeriodicPos` holds faithfully with
$1 \le \ell \le L$ and value-disjointness, whereas the converse fails without requiring each index
part $\mathrm{range}(\varphi_i)$ to be $L$-periodic (as shown by
`not_isPeriodicPos_of_nonperiodic_partitionMerger`); adding part periodicity yields the sharp
converse `isPeriodicPos_of_periodic_partitionMerger`. Minor typographical slips in the proofs
include writing "is a constant sequence" for "is a periodic sequence" at the end of the proof of
the partial-sum characterization, and writing "$k \in \mathbb{N}$" and "$< L$" instead of
"$k \in \mathbb{N} \cup \{0\}$" and "$\le L$" in the merger proof.
-/

@[expose] public section

namespace Papers.arxiv_2410_21437

/-! ### 1. Positive-index periodic sequences -/

section Periodicity

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ is positive-index periodic with period $L$ if
$0 < L$ and $u(n + L) = u(n)$ for all $n \ge 1$. -/
def IsPeriodicPos (u : ℕ → ℝ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n

/-- Definitional equality expanding `IsPeriodicPos u L`. -/
theorem isPeriodicPos_def (u : ℕ → ℝ) (L : ℕ) :
    IsPeriodicPos u L = (0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n) := rfl

/-- Unfolding equivalence for `IsPeriodicPos u L`. -/
@[simp, grind =] theorem isPeriodicPos_iff {u : ℕ → ℝ} {L : ℕ} :
    IsPeriodicPos u L ↔ 0 < L ∧ ∀ n : ℕ, 1 ≤ n → u (n + L) = u n := Iff.rfl

/-- Positive period extracted from `IsPeriodicPos u L`. -/
theorem IsPeriodicPos.pos {u : ℕ → ℝ} {L : ℕ} (hu : IsPeriodicPos u L) : 0 < L := hu.1

/-- Iterated forward shift invariance: $u(n + k L) = u(n)$ for all $n \ge 1$ and $k \in \mathbb{N}$
when `IsPeriodicPos u L`. -/
theorem IsPeriodicPos.add_nat_mul {u : ℕ → ℝ} {L : ℕ} (hu : IsPeriodicPos u L) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) : u (n + k * L) = u n := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, ← add_assoc, hu.2 (n + m * L) (le_trans hn (Nat.le_add_right n _)), ih]

/-- Signed integer shift invariance: for $i \ge 1$ and $k \in \mathbb{Z}$ with $i + k L \ge 1$,
$u((i + k L).\mathrm{toNat}) = u(i)$ whenever `IsPeriodicPos u L`. -/
theorem IsPeriodicPos.zshift {u : ℕ → ℝ} {L : ℕ} (hu : IsPeriodicPos u L) {i : ℕ}
    (hi : 1 ≤ i) {k : ℤ} (hik : 1 ≤ (i : ℤ) + k * L) :
    u ((i : ℤ) + k * L).toNat = u i := by
  by_cases hk : 0 ≤ k
  · set m : ℕ := k.toNat
    have hm : (m : ℤ) = k := Int.toNat_of_nonneg hk
    have hnat : ((i : ℤ) + k * L).toNat = i + m * L := by
      rw [← hm]
      exact Int.toNat_natCast (i + m * L)
    rw [hnat]
    exact hu.add_nat_mul hi m
  · have hk_neg : k < 0 := lt_of_not_ge hk
    set m : ℕ := (-k).toNat
    have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk_neg.le)
    set j : ℕ := ((i : ℤ) + k * L).toNat
    have hj_pos : 1 ≤ j := by omega
    have hadd : j + m * L = i := by
      have hj_cast : (j : ℤ) = (i : ℤ) + k * L := Int.toNat_of_nonneg (by omega)
      have hcast : ((j + m * L : ℕ) : ℤ) = (i : ℤ) := by
        push_cast
        rw [hj_cast, hm]
        ring
      exact Int.ofNat.inj hcast
    calc
      u j = u (j + m * L) := (hu.add_nat_mul hj_pos m).symm
      _ = u i := by rw [hadd]

/-- Positive-index periodicity is equivalent to invariance under all signed integer shifts
$i + k L \ge 1$ ($i \ge 1$, $k \in \mathbb{Z}$) with $0 < L$. -/
theorem isPeriodicPos_iff_int_shift (u : ℕ → ℝ) (L : ℕ) :
    IsPeriodicPos u L ↔
      0 < L ∧ ∀ i : ℕ, 1 ≤ i → ∀ k : ℤ, 1 ≤ (i : ℤ) + k * L →
        u ((i : ℤ) + k * L).toNat = u i := by
  refine ⟨fun hu ↦ ⟨hu.1, fun i hi k hik ↦ hu.zshift hi hik⟩, fun ⟨hL, h⟩ ↦ ⟨hL, fun n hn ↦ ?_⟩⟩
  have h1 := h n hn 1 (by omega)
  have hnat : ((n : ℤ) + (1 : ℤ) * L).toNat = n + L := by
    rw [one_mul, ← Nat.cast_add, Int.toNat_natCast]
  rwa [hnat] at h1

/-- Any globally `Function.Periodic` sequence of positive period $L > 0$ is positive-index
periodic with period $L$. -/
theorem isPeriodicPos_of_periodic {u : ℕ → ℝ} {L : ℕ} (hL : 0 < L)
    (hu : Function.Periodic u L) : IsPeriodicPos u L :=
  ⟨hL, fun n _ ↦ hu n⟩

/-- Unit positive-index periodicity $L = 1$ characterizes sequences that are constant on all
positive indices $n \ge 1$. -/
theorem isPeriodicPos_one_iff (u : ℕ → ℝ) :
    IsPeriodicPos u 1 ↔ ∀ n : ℕ, 1 ≤ n → u n = u 1 := by
  refine ⟨fun hu n hn ↦ ?_, fun h ↦ ⟨Nat.one_pos, fun n hn ↦ ?_⟩⟩
  · have hmul := hu.add_nat_mul (le_rfl : 1 ≤ 1) (n - 1)
    have hidx : 1 + (n - 1) * 1 = n := by omega
    rwa [hidx] at hmul
  · rw [h (n + 1) (by omega), h n hn]

end Periodicity

/-! ### 2. Partial-sum characterization of periodic sequences -/

section PartialSums

/-- Partial sum $S_n = \sum_{j=1}^n u_j$ of a real sequence $u$, with $S_0 = 0$. -/
def partialSumSeq (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, u j

/-- Definitional equality expanding `partialSumSeq u n`. -/
theorem partialSumSeq_def (u : ℕ → ℝ) (n : ℕ) :
    partialSumSeq u n = ∑ j ∈ Finset.Icc 1 n, u j := rfl

/-- The empty partial sum at $n = 0$ is $0$. -/
@[simp] theorem partialSumSeq_zero (u : ℕ → ℝ) : partialSumSeq u 0 = 0 := by
  simp [partialSumSeq_def]

/-- Recurrence relating successive partial sums: $S_{n+1} = S_n + u_{n+1}$ for all
$n \in \mathbb{N}$. -/
theorem partialSumSeq_succ (u : ℕ → ℝ) (n : ℕ) :
    partialSumSeq u (n + 1) = partialSumSeq u n + u (n + 1) := by
  rw [partialSumSeq_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← partialSumSeq_def]

/-- The partial sum at $n = 1$ equals $u(1)$. -/
@[simp] theorem partialSumSeq_one (u : ℕ → ℝ) : partialSumSeq u 1 = u 1 := by
  simp [partialSumSeq_def]

/-- Difference of shifted partial sums: $S_{i+m} - S_m = \sum_{j=1}^i u_{j+m}$. -/
theorem partialSumSeq_add_sub_eq_sum (u : ℕ → ℝ) (i m : ℕ) :
    partialSumSeq u (i + m) - partialSumSeq u m = ∑ j ∈ Finset.Icc 1 i, u (j + m) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_right_comm k 1 m, partialSumSeq_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k),
      ← ih]
    simp only [Nat.add_right_comm k 1 m]
    ring

/-- The $i$-th block partial-sum difference sequence $v_n^i = S_{i + (n - 1)L} - S_{(n - 1)L}$
for step $L$, offset $i$, and block index $n$. -/
def blockSumSeq (u : ℕ → ℝ) (L i n : ℕ) : ℝ :=
  partialSumSeq u (i + (n - 1) * L) - partialSumSeq u ((n - 1) * L)

/-- Definitional equality expanding `blockSumSeq u L i n`. -/
theorem blockSumSeq_def (u : ℕ → ℝ) (L i n : ℕ) :
    blockSumSeq u L i n = partialSumSeq u (i + (n - 1) * L) - partialSumSeq u ((n - 1) * L) :=
  rfl

/-- Summation formula for `blockSumSeq u L i n`: for every $n \in \mathbb{N}$ (and in particular
for $1 \le n$), `blockSumSeq u L i n = ∑ j ∈ Finset.Icc 1 i, u (j + (n - 1) * L)`. -/
theorem blockSumSeq_eq_sum (u : ℕ → ℝ) (L i n : ℕ) :
    blockSumSeq u L i n = ∑ j ∈ Finset.Icc 1 i, u (j + (n - 1) * L) :=
  partialSumSeq_add_sub_eq_sum u i ((n - 1) * L)

/-- Forward partial-sum characterization: if $u$ is positive-index periodic with period $L$, then
for every $i \in \{1, \dots, L\}$ and every $n \ge 1$, the block sum `blockSumSeq u L i n` equals
the constant `partialSumSeq u i`. -/
theorem blockSumSeq_const_of_isPeriodicPos {u : ℕ → ℝ} {L : ℕ} (hu : IsPeriodicPos u L) :
    ∀ i ∈ Finset.Icc 1 L, ∀ n : ℕ, 1 ≤ n → blockSumSeq u L i n = partialSumSeq u i := by
  intro i _ n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | _
  · simp [blockSumSeq_def]
  · rw [blockSumSeq_eq_sum, partialSumSeq_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact hu.add_nat_mul hj.1 (n - 1)

/-- Converse partial-sum characterization: if $0 < L$ and for each $i \in \{1, \dots, L\}$ the
sequence $n \mapsto \mathrm{blockSumSeq}\ u\ L\ i\ n$ is constant on $n \ge 1$, then $u$ is
positive-index periodic with period $L$. -/
theorem isPeriodicPos_of_blockSumSeq_const {u : ℕ → ℝ} {L : ℕ} (hL : 0 < L)
    (hconst : ∀ i ∈ Finset.Icc 1 L, ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → blockSumSeq u L i n = c) :
    IsPeriodicPos u L := by
  have hblock_eq : ∀ i ∈ Finset.Icc 1 L, ∀ n : ℕ, 1 ≤ n →
      blockSumSeq u L i n = partialSumSeq u i := by
    intro i hi n hn
    obtain ⟨c, hc⟩ := hconst i hi
    have hc1 : blockSumSeq u L i 1 = c := hc 1 le_rfl
    have hb1 : blockSumSeq u L i 1 = partialSumSeq u i := by simp [blockSumSeq_def]
    rw [hc n hn, ← hc1, hb1]
  have hu_res : ∀ i ∈ Finset.Icc 1 L, ∀ n : ℕ, 1 ≤ n →
      u (i + (n - 1) * L) = u i := by
    intro i hi n hn
    rw [Finset.mem_Icc] at hi
    rcases Nat.eq_or_lt_of_le hi.1 with rfl | hi2
    · have h1 := hblock_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) n hn
      rw [blockSumSeq_eq_sum, partialSumSeq_def] at h1
      simpa using h1
    · have hi_prev : i - 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcurr := hblock_eq i (Finset.mem_Icc.mpr hi) n hn
      have hprev := hblock_eq (i - 1) hi_prev n hn
      have hi_eq : i = (i - 1) + 1 := by omega
      have hlhs : blockSumSeq u L i n =
          blockSumSeq u L (i - 1) n + u (i + (n - 1) * L) := by
        rw [blockSumSeq_eq_sum, blockSumSeq_eq_sum]
        conv_lhs => rw [hi_eq, Finset.sum_Icc_succ_top (Nat.succ_pos (i - 1))]
        rw [← hi_eq]
      have hrhs : partialSumSeq u i = partialSumSeq u (i - 1) + u i := by
        conv_lhs => rw [hi_eq, partialSumSeq_succ]
        rw [← hi_eq]
      linarith
  refine ⟨hL, fun m hm ↦ ?_⟩
  let q : ℕ := (m - 1) / L
  let r : ℕ := (m - 1) % L
  let i : ℕ := r + 1
  have hi_mem : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Nat.mod_lt _ hL⟩
  have hdiv : q * L + r = m - 1 := by
    dsimp [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod (m - 1) L
  have hm_eq : i + ((q + 1) - 1) * L = m := by
    rw [Nat.add_sub_cancel]
    dsimp [i]
    omega
  have hmL_eq : i + ((q + 2) - 1) * L = m + L := by
    rw [show q + 2 - 1 = q + 1 from Nat.add_sub_cancel (q + 1) 1, Nat.add_one_mul]
    dsimp [i]
    omega
  calc
    u (m + L) = u (i + ((q + 2) - 1) * L) := by rw [hmL_eq]
    _ = u i := hu_res i hi_mem (q + 2) (Nat.succ_pos _)
    _ = u (i + ((q + 1) - 1) * L) := (hu_res i hi_mem (q + 1) (Nat.succ_pos _)).symm
    _ = u m := by rw [hm_eq]

/-- Characterization of positive-index periodicity via constancy of block partial sums:
`IsPeriodicPos u L` holds if and only if $0 < L$ and every sequence
$n \mapsto \mathrm{blockSumSeq}\ u\ L\ i\ n$ ($1 \le i \le L$) is constant on $n \ge 1$. -/
theorem isPeriodicPos_iff_blockSumSeq_const (u : ℕ → ℝ) (L : ℕ) :
    IsPeriodicPos u L ↔
      0 < L ∧ ∀ i ∈ Finset.Icc 1 L, ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → blockSumSeq u L i n = c :=
  ⟨fun hu ↦ ⟨hu.1, fun i hi ↦ ⟨partialSumSeq u i, blockSumSeq_const_of_isPeriodicPos hu i hi⟩⟩,
    fun ⟨hL, hconst⟩ ↦ isPeriodicPos_of_blockSumSeq_const hL hconst⟩

end PartialSums

/-! ### 3. Distinctness, inclusion, and merger operations on sequences -/

section Mergers

/-- Two sequences $a, b : \mathbb{N} \to \mathbb{R}$ are value-disjoint (distinct) if their value
ranges are disjoint sets. -/
def SeqDisjointValues (a b : ℕ → ℝ) : Prop :=
  Disjoint (Set.range a) (Set.range b)

/-- Definitional equality expanding `SeqDisjointValues a b`. -/
theorem seqDisjointValues_def (a b : ℕ → ℝ) :
    SeqDisjointValues a b = Disjoint (Set.range a) (Set.range b) := rfl

/-- Unfolding equivalence for `SeqDisjointValues a b`. -/
@[simp] theorem seqDisjointValues_iff {a b : ℕ → ℝ} :
    SeqDisjointValues a b ↔ Disjoint (Set.range a) (Set.range b) := Iff.rfl

/-- Elementwise characterization of `SeqDisjointValues a b`. -/
theorem seqDisjointValues_iff_forall {a b : ℕ → ℝ} :
    SeqDisjointValues a b ↔ ∀ m n : ℕ, a m ≠ b n := by
  rw [seqDisjointValues_iff, Set.disjoint_iff_forall_ne]
  constructor
  · intro h m n
    exact h ⟨m, rfl⟩ ⟨n, rfl⟩
  · rintro h _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact h m n

/-- Value inclusion of a $0$-indexed sequence $v : \mathbb{N} \to \mathbb{R}$ in a $1$-indexed
sequence $u : \mathbb{N} \to \mathbb{R}$: every value $v_k$ occurs among $\{u_n \mid n \ge 1\}$. -/
def SeqValueSubset (v u : ℕ → ℝ) : Prop :=
  Set.range v ⊆ u '' Set.Ici 1

/-- Definitional equality expanding `SeqValueSubset v u`. -/
theorem seqValueSubset_def (v u : ℕ → ℝ) :
    SeqValueSubset v u = (Set.range v ⊆ u '' Set.Ici 1) := rfl

/-- Unfolding equivalence for `SeqValueSubset v u`. -/
@[simp] theorem seqValueSubset_iff {v u : ℕ → ℝ} :
    SeqValueSubset v u ↔ Set.range v ⊆ u '' Set.Ici 1 := Iff.rfl

/-- Elementwise characterization of `SeqValueSubset v u`. -/
theorem seqValueSubset_iff_forall {v u : ℕ → ℝ} :
    SeqValueSubset v u ↔ ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ u n = v k := by
  rw [seqValueSubset_iff, Set.range_subset_iff]
  rfl

/-- Round-robin Euclidean interleaved merger $\bigvee_{i=1}^\ell v^i = u$ of $\ell > 0$
sequences $v_i : \mathbb{N} \to \mathbb{R}$ ($i \in \mathrm{Fin}\ \ell$), recovering
$u((i + 1) + k \ell) = v_i(k)$ for all $k \in \mathbb{N}$. -/
def IsInterleavedMerger (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  0 < ℓ ∧ ∀ (i : Fin ℓ) (k : ℕ), u (i.1 + 1 + k * ℓ) = v i k

/-- Definitional equality expanding `IsInterleavedMerger ℓ v u`. -/
theorem isInterleavedMerger_def (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ) (u : ℕ → ℝ) :
    IsInterleavedMerger ℓ v u =
      (0 < ℓ ∧ ∀ (i : Fin ℓ) (k : ℕ), u (i.1 + 1 + k * ℓ) = v i k) := rfl

/-- Unfolding equivalence for `IsInterleavedMerger ℓ v u`. -/
@[simp] theorem isInterleavedMerger_iff {ℓ : ℕ} {v : Fin ℓ → ℕ → ℝ} {u : ℕ → ℝ} :
    IsInterleavedMerger ℓ v u ↔
      0 < ℓ ∧ ∀ (i : Fin ℓ) (k : ℕ), u (i.1 + 1 + k * ℓ) = v i k := Iff.rfl

/-- Each component sequence $v_i$ of an interleaved merger `IsInterleavedMerger ℓ v u` has its
values contained in $u$ on positive indices. -/
theorem IsInterleavedMerger.seqValueSubset {ℓ : ℕ} {v : Fin ℓ → ℕ → ℝ} {u : ℕ → ℝ}
    (hm : IsInterleavedMerger ℓ v u) (i : Fin ℓ) : SeqValueSubset (v i) u := by
  rintro _ ⟨k, rfl⟩
  exact ⟨i.1 + 1 + k * ℓ, Set.mem_Ici.mpr (by omega), hm.2 i k⟩

/-- Unique Euclidean representation of every positive index $n \ge 1$ under an interleaved
merger of width $\ell > 0$. -/
theorem IsInterleavedMerger.exists_unique {ℓ : ℕ} {v : Fin ℓ → ℕ → ℝ} {u : ℕ → ℝ}
    (hm : IsInterleavedMerger ℓ v u) {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : Fin ℓ × ℕ, p.1.1 + 1 + p.2 * ℓ = n := by
  have hℓ : 0 < ℓ := hm.1
  let i : Fin ℓ := ⟨(n - 1) % ℓ, Nat.mod_lt _ hℓ⟩
  let k : ℕ := (n - 1) / ℓ
  have hdiv : k * ℓ + (n - 1) % ℓ = n - 1 := by
    dsimp [k]
    rw [mul_comm]
    exact Nat.div_add_mod (n - 1) ℓ
  refine ⟨(i, k), ?_, ?_⟩
  · dsimp [i]
    omega
  · rintro ⟨j, m⟩ hjm
    dsimp only at hjm
    have hmod_eq : j.1 + m * ℓ = i.1 + k * ℓ := by
      dsimp [i]
      omega
    have hm_eq : m = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (m + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right ℓ hlt
        have hstep : j.1 + m * ℓ < (m + 1) * ℓ := by
          rw [Nat.add_one_mul, add_comm (m * ℓ) ℓ]
          exact Nat.add_lt_add_right j.isLt (m * ℓ)
        omega
      · have hmul : (k + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hgt
        have hstep : i.1 + k * ℓ < (k + 1) * ℓ := by
          rw [Nat.add_one_mul, add_comm (k * ℓ) ℓ]
          exact Nat.add_lt_add_right i.isLt (k * ℓ)
        omega
    subst hm_eq
    have hj_eq : j = i := Fin.ext (by omega)
    rw [hj_eq]

/-- Value-range equality for an interleaved merger: the union of ranges of the component sequences
equals the positive-index image of $u$. -/
theorem IsInterleavedMerger.iUnion_range_eq_image {ℓ : ℕ} {v : Fin ℓ → ℕ → ℝ} {u : ℕ → ℝ}
    (hm : IsInterleavedMerger ℓ v u) :
    (⋃ i : Fin ℓ, Set.range (v i)) = u '' Set.Ici 1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨i, k, rfl⟩
    exact ⟨i.1 + 1 + k * ℓ, by omega, hm.2 i k⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨⟨i, k⟩, hik, -⟩ := hm.exists_unique hn
    exact ⟨i, k, by rw [← hik, hm.2 i k]⟩

/-- Order-preserving index-partition merger of $\ell > 0$ infinite subsequences: strictly
increasing index embeddings $\varphi_i : \mathbb{N} \to \mathbb{N}$ into $[1, \infty) \cap
\mathbb{N}$ with pairwise disjoint ranges whose union is all of $[1, \infty) \cap \mathbb{N}$. -/
def IsPartitionMerger (ℓ : ℕ) (φ : Fin ℓ → ℕ → ℕ) : Prop :=
  0 < ℓ ∧
    (∀ i, StrictMono (φ i) ∧ ∀ k, 1 ≤ φ i k) ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) ∧
    (⋃ i : Fin ℓ, Set.range (φ i)) = Set.Ici 1

/-- Definitional equality expanding `IsPartitionMerger ℓ φ`. -/
theorem isPartitionMerger_def (ℓ : ℕ) (φ : Fin ℓ → ℕ → ℕ) :
    IsPartitionMerger ℓ φ =
      (0 < ℓ ∧
        (∀ i, StrictMono (φ i) ∧ ∀ k, 1 ≤ φ i k) ∧
        (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) ∧
        (⋃ i : Fin ℓ, Set.range (φ i)) = Set.Ici 1) := rfl

/-- Unfolding equivalence for `IsPartitionMerger ℓ φ`. -/
theorem isPartitionMerger_iff {ℓ : ℕ} {φ : Fin ℓ → ℕ → ℕ} :
    IsPartitionMerger ℓ φ ↔
      0 < ℓ ∧
        (∀ i, StrictMono (φ i) ∧ ∀ k, 1 ≤ φ i k) ∧
        (∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j))) ∧
        (⋃ i : Fin ℓ, Set.range (φ i)) = Set.Ici 1 := Iff.rfl

/-- Every subsequence $k \mapsto u(\varphi_i(k))$ induced by a partition merger
`IsPartitionMerger ℓ φ` satisfies `SeqValueSubset _ u`. -/
theorem IsPartitionMerger.seqValueSubset {ℓ : ℕ} {φ : Fin ℓ → ℕ → ℕ}
    (hφ : IsPartitionMerger ℓ φ) (u : ℕ → ℝ) (i : Fin ℓ) :
    SeqValueSubset (fun k ↦ u (φ i k)) u := by
  rintro _ ⟨k, rfl⟩
  exact ⟨φ i k, (hφ.2.1 i).2 k, rfl⟩

/-- Every positive index $n \ge 1$ appears uniquely as $\varphi_i(k)$ in a partition merger. -/
theorem IsPartitionMerger.exists_unique {ℓ : ℕ} {φ : Fin ℓ → ℕ → ℕ}
    (hφ : IsPartitionMerger ℓ φ) {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : Fin ℓ × ℕ, φ p.1 p.2 = n := by
  have hn_mem : n ∈ ⋃ i : Fin ℓ, Set.range (φ i) := by
    rw [hφ.2.2.2]
    exact hn
  rw [Set.mem_iUnion] at hn_mem
  obtain ⟨i, k, hik⟩ := hn_mem
  refine ⟨(i, k), hik, ?_⟩
  rintro ⟨j, m⟩ hjm
  have hij : j = i := by
    by_contra hne
    have hdisj := hφ.2.2.1 j i hne
    exact Set.disjoint_left.mp hdisj ⟨m, hjm⟩ ⟨k, hik⟩
  subst hij
  have hm : m = k := (hφ.2.1 j).1.injective (hjm.trans hik.symm)
  rw [hm]

/-- The union of the value ranges of the subsequences $k \mapsto u(\varphi_i(k))$ equals the
positive-index image of $u$. -/
theorem IsPartitionMerger.iUnion_range_eq_image {ℓ : ℕ} {φ : Fin ℓ → ℕ → ℕ}
    (hφ : IsPartitionMerger ℓ φ) (u : ℕ → ℝ) :
    (⋃ i : Fin ℓ, Set.range (fun k ↦ u (φ i k))) = u '' Set.Ici 1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨i, k, rfl⟩
    exact ⟨φ i k, (hφ.2.1 i).2 k, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨⟨i, k⟩, hik, -⟩ := hφ.exists_unique hn
    exact ⟨i, k, by rw [hik]⟩

end Mergers

/-! ### 4. Merger characterizations of periodic sequences -/

section MergerCharacterizations

/-- Sharp round-robin characterization of positive-index periodicity: for $L > 0$,
`IsPeriodicPos u L` holds if and only if $u$ is an interleaved merger `IsInterleavedMerger L v u`
of $L$ constant sequences $v_i$ ($i \in \mathrm{Fin}\ L$). -/
theorem interleavedMerger_isPeriodicPos_iff (u : ℕ → ℝ) {L : ℕ} (hL : 0 < L) :
    IsPeriodicPos u L ↔
      ∃ v : Fin L → ℕ → ℝ, (∀ i, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧ IsInterleavedMerger L v u := by
  constructor
  · intro hu
    refine ⟨fun i _ ↦ u (i.1 + 1), fun i ↦ ⟨u (i.1 + 1), fun _ ↦ rfl⟩, hL, fun i k ↦ ?_⟩
    exact hu.add_nat_mul (Nat.succ_pos i.1) k
  · rintro ⟨v, hconst, _, hv⟩
    refine ⟨hL, fun n hn ↦ ?_⟩
    let i : Fin L := ⟨(n - 1) % L, Nat.mod_lt _ hL⟩
    let q : ℕ := (n - 1) / L
    have hdiv : q * L + (n - 1) % L = n - 1 := by
      dsimp [q]
      rw [mul_comm]
      exact Nat.div_add_mod (n - 1) L
    have hn_eq : i.1 + 1 + q * L = n := by
      dsimp [i]
      omega
    have hnL_eq : i.1 + 1 + (q + 1) * L = n + L := by
      have : (q + 1) * L = q * L + L := Nat.add_one_mul q L
      omega
    obtain ⟨c, hc⟩ := hconst i
    calc
      u (n + L) = u (i.1 + 1 + (q + 1) * L) := by rw [hnL_eq]
      _ = v i (q + 1) := hv i (q + 1)
      _ = c := hc (q + 1)
      _ = v i q := (hc q).symm
      _ = u (i.1 + 1 + q * L) := (hv i q).symm
      _ = u n := by rw [hn_eq]

/-- If $u$ is an interleaved merger of $L$ pairwise value-disjoint sequences, then its first $L$
values $u_1, \dots, u_L$ are pairwise distinct. -/
theorem card_image_eq_of_interleavedMerger_disjoint {u : ℕ → ℝ} {L : ℕ} {v : Fin L → ℕ → ℝ}
    (hdisj : Pairwise (fun i j ↦ SeqDisjointValues (v i) (v j)))
    (hm : IsInterleavedMerger L v u) :
    ((Finset.Icc 1 L).image u).card = L := by
  have hinj : Set.InjOn u (Finset.Icc 1 L) := by
    intro a ha b hb hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    by_contra hne
    let ia : Fin L := ⟨a - 1, by omega⟩
    let ib : Fin L := ⟨b - 1, by omega⟩
    have hia_ib : ia ≠ ib := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [ia, ib] at hval
      omega
    have hua : u a = v ia 0 := by
      have ha_eq : ia.1 + 1 + 0 * L = a := by dsimp [ia]; omega
      rw [← ha_eq, hm.2 ia 0]
    have hub : u b = v ib 0 := by
      have hb_eq : ib.1 + 1 + 0 * L = b := by dsimp [ib]; omega
      rw [← hb_eq, hm.2 ib 0]
    have hneq := (seqDisjointValues_iff_forall.mp (hdisj hia_ib)) 0 0
    exact hneq (hua.symm.trans (hab.trans hub))
  rw [Finset.card_image_of_injOn hinj]
  simp [Nat.card_Icc]

private theorem pairwise_seqDisjointValues_of_const {ℓ : ℕ} {φ : Fin ℓ → ℕ → ℕ} {u : ℕ → ℝ}
    {c : Fin ℓ → ℝ} (hc : ∀ i k, u (φ i k) = c i) (hc_inj : Function.Injective c) :
    Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) := by
  intro i j hij
  rw [seqDisjointValues_iff_forall]
  intro m n
  rw [hc i m, hc j n]
  exact fun h ↦ hij (hc_inj h)

/-- Faithful forward partition-merger decomposition: every positive-index $L$-periodic sequence $u$
admits $1 \le \ell \le L$ pairwise value-disjoint constant infinite subsequences indexed by a
partition merger `IsPartitionMerger ℓ φ`, with each index part $\mathrm{range}(\varphi_i)$
closed under shifting by $+L$. -/
theorem exists_partitionMerger_constant_disjoint_of_isPeriodicPos {u : ℕ → ℝ} {L : ℕ}
    (hu : IsPeriodicPos u L) :
    ∃ (ℓ : ℕ) (φ : Fin ℓ → ℕ → ℕ) (c : Fin ℓ → ℝ),
      (1 ≤ ℓ ∧ ℓ ≤ L) ∧
      IsPartitionMerger ℓ φ ∧
      (∀ i k, u (φ i k) = c i) ∧
      Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) ∧
      (∀ i : Fin ℓ, ∀ n ∈ Set.range (φ i), n + L ∈ Set.range (φ i)) := by
  classical
  have hL : 0 < L := hu.1
  let S : Finset ℝ := (Finset.Icc 1 L).image u
  have hS_ne : S.Nonempty :=
    ⟨u 1, Finset.mem_image_of_mem u (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)⟩
  let ℓ : ℕ := S.card
  have hℓ_pos : 1 ≤ ℓ := hS_ne.card_pos
  have hℓ_le : ℓ ≤ L := by
    calc
      ℓ ≤ (Finset.Icc 1 L).card := Finset.card_image_le
      _ = L := by simp [Nat.card_Icc]
  let e : Fin ℓ ≃ S := S.equivFin.symm
  let c : Fin ℓ → ℝ := fun i ↦ (e i).1
  let P : Fin ℓ → ℕ → Prop := fun i n ↦ 1 ≤ n ∧ u n = c i
  have hP_inf : ∀ i : Fin ℓ, (Set.ofPred (P i)).Infinite := by
    intro i
    have hci_mem : c i ∈ S := (e i).2
    rw [Finset.mem_image] at hci_mem
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := hci_mem
    rw [Finset.mem_Icc] at ha₀_mem
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ a₀ + k * L) ?_ ?_
    · intro k₁ k₂ hk
      have hmul : k₁ * L = k₂ * L := Nat.add_left_cancel hk
      exact Nat.eq_of_mul_eq_mul_right hL hmul
    · intro k
      exact ⟨le_trans ha₀_mem.1 (Nat.le_add_right a₀ _),
        (hu.add_nat_mul ha₀_mem.1 k).trans ha₀_eq⟩
  let φ : Fin ℓ → ℕ → ℕ := fun i k ↦ Nat.nth (P i) k
  have hrange : ∀ i : Fin ℓ, Set.range (φ i) = Set.ofPred (P i) := fun i ↦
    Nat.range_nth_of_infinite (hP_inf i)
  have hpart : IsPartitionMerger ℓ φ := by
    refine ⟨hℓ_pos, ?_, ?_, ?_⟩
    · intro i
      refine ⟨Nat.nth_strictMono (hP_inf i), fun k ↦ ?_⟩
      have hmem : P i (φ i k) := Nat.nth_mem_of_infinite (hP_inf i) k
      exact hmem.1
    · intro i j hij
      rw [hrange i, hrange j, Set.disjoint_left]
      intro n hni hnj
      have hni' : 1 ≤ n ∧ u n = c i := hni
      have hnj' : 1 ≤ n ∧ u n = c j := hnj
      have hcij : c i = c j := hni'.2.symm.trans hnj'.2
      exact hij (e.injective (Subtype.ext hcij))
    · ext n
      simp only [Set.mem_iUnion, Set.mem_Ici]
      constructor
      · rintro ⟨i, hi⟩
        rw [hrange i] at hi
        exact hi.1
      · intro hn
        let q : ℕ := (n - 1) / L
        let r : ℕ := (n - 1) % L
        have hdiv : q * L + r = n - 1 := by
          dsimp [q, r]
          rw [mul_comm]
          exact Nat.div_add_mod (n - 1) L
        have hr1_mem : r + 1 ∈ Finset.Icc 1 L :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Nat.mod_lt _ hL⟩
        have hn_eq : (r + 1) + q * L = n := by omega
        have hun_mem : u n ∈ S := by
          rw [← hn_eq, hu.add_nat_mul (Nat.succ_pos r) q]
          exact Finset.mem_image_of_mem u hr1_mem
        let i : Fin ℓ := e.symm ⟨u n, hun_mem⟩
        refine ⟨i, ?_⟩
        rw [hrange i]
        refine ⟨hn, ?_⟩
        dsimp [c, i]
        rw [e.apply_symm_apply]
  have hconst : ∀ i k, u (φ i k) = c i := fun i k ↦
    (Nat.nth_mem_of_infinite (hP_inf i) k).2
  have hdisj :
      Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) :=
    pairwise_seqDisjointValues_of_const hconst (fun _ _ h ↦ e.injective (Subtype.ext h))
  have hper : ∀ i : Fin ℓ, ∀ n ∈ Set.range (φ i), n + L ∈ Set.range (φ i) := by
    intro i n hn
    rw [hrange i] at hn ⊢
    exact ⟨le_trans hn.1 (Nat.le_add_right n L), (hu.2 n hn.1).trans hn.2⟩
  exact ⟨ℓ, φ, c, ⟨hℓ_pos, hℓ_le⟩, hpart, hconst, hdisj, hper⟩

/-- Sharp repaired converse for partition mergers: if $0 < L$, `IsPartitionMerger ℓ φ`, each
subsequence $k \mapsto u(\varphi_i(k))$ is constant, and each part $\mathrm{range}(\varphi_i)$ is
closed under $+L$, then $u$ is positive-index periodic with period $L$. -/
theorem isPeriodicPos_of_periodic_partitionMerger {u : ℕ → ℝ} {L ℓ : ℕ} (hL : 0 < L)
    {φ : Fin ℓ → ℕ → ℕ}
    (hpart : IsPartitionMerger ℓ φ)
    (hconst : ∀ i : Fin ℓ, ∃ c : ℝ, ∀ k : ℕ, u (φ i k) = c)
    (hper : ∀ i : Fin ℓ, ∀ n ∈ Set.range (φ i), n + L ∈ Set.range (φ i)) :
    IsPeriodicPos u L := by
  refine ⟨hL, fun n hn ↦ ?_⟩
  obtain ⟨⟨i, k⟩, hik, -⟩ := hpart.exists_unique hn
  have hshift : φ i k + L ∈ Set.range (φ i) := hper i (φ i k) ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := hshift
  obtain ⟨c, hc⟩ := hconst i
  rw [← hik, ← hk', hc k', hc k]

/-- Complete partition-merger characterization of positive-index periodicity for $L > 0$. -/
theorem isPeriodicPos_iff_periodic_partitionMerger (u : ℕ → ℝ) {L : ℕ} (hL : 0 < L) :
    IsPeriodicPos u L ↔
      ∃ (ℓ : ℕ) (φ : Fin ℓ → ℕ → ℕ),
        (1 ≤ ℓ ∧ ℓ ≤ L) ∧
        IsPartitionMerger ℓ φ ∧
        (∀ i : Fin ℓ, ∃ c : ℝ, ∀ k : ℕ, u (φ i k) = c) ∧
        Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) ∧
        (∀ i : Fin ℓ, ∀ n ∈ Set.range (φ i), n + L ∈ Set.range (φ i)) := by
  constructor
  · intro hu
    obtain ⟨ℓ, φ, c, hbound, hpart, hconst, hdisj, hper⟩ :=
      exists_partitionMerger_constant_disjoint_of_isPeriodicPos hu
    exact ⟨ℓ, φ, hbound, hpart, fun i ↦ ⟨c i, hconst i⟩, hdisj, hper⟩
  · rintro ⟨ℓ, φ, _, hpart, hconst, _, hper⟩
    exact isPeriodicPos_of_periodic_partitionMerger hL hpart hconst hper

end MergerCharacterizations

/-! ### 5. Active witnesses and sharpness counterexamples -/

section Witnesses

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

private theorem fin2_ite_inj {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  intro i j hij
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rfl
  · exact absurd (by simpa using hij) hab
  · exact absurd (by simpa using hij.symm) hab
  · rfl

/-- Active witness and interleaved-merger counterexample: the $3$-periodic sequence
$u_n = 2$ for $n \equiv 2 \pmod 3$ and $u_n = 1$ otherwise satisfies `IsPeriodicPos u 3` (and not
period $2$), has constant block sums `blockSumSeq u 3 i n = partialSumSeq u i`, admits a
$2$-part disjoint constant partition merger, yet admits no pairwise value-disjoint interleaved
merger for any $1 \le \ell \le 3$. -/
theorem threePeriodic_repeated_witness :
    let u : ℕ → ℝ := fun n ↦ if n % 3 = 2 then 2 else 1
    IsPeriodicPos u 3 ∧
    ¬ IsPeriodicPos u 2 ∧
    (∀ i ∈ Finset.Icc 1 3, ∀ n : ℕ, 1 ≤ n → blockSumSeq u 3 i n = partialSumSeq u i) ∧
    (∃ (φ : Fin 2 → ℕ → ℕ) (c : Fin 2 → ℝ),
      IsPartitionMerger 2 φ ∧
      (∀ i k, u (φ i k) = c i) ∧
      Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) ∧
      (∀ i : Fin 2, ∀ n ∈ Set.range (φ i), n + 3 ∈ Set.range (φ i))) ∧
    ¬ ∃ (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ),
      (1 ≤ ℓ ∧ ℓ ≤ 3) ∧
      (∀ i, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧
      Pairwise (fun i j ↦ SeqDisjointValues (v i) (v j)) ∧
      IsInterleavedMerger ℓ v u := by
  classical
  intro u
  have hu3 : IsPeriodicPos u 3 := ⟨by norm_num, fun n _ ↦ by simp [u]⟩
  have hnot2 : ¬ IsPeriodicPos u 2 := by
    intro h
    have h24 := h.2 2 (by norm_num)
    norm_num [u] at h24
  have hblocks : ∀ i ∈ Finset.Icc 1 3, ∀ n : ℕ, 1 ≤ n →
      blockSumSeq u 3 i n = partialSumSeq u i :=
    blockSumSeq_const_of_isPeriodicPos hu3
  have hpart_witness :
      ∃ (φ : Fin 2 → ℕ → ℕ) (c : Fin 2 → ℝ),
        IsPartitionMerger 2 φ ∧
        (∀ i k, u (φ i k) = c i) ∧
        Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) ∧
        (∀ i : Fin 2, ∀ n ∈ Set.range (φ i), n + 3 ∈ Set.range (φ i)) := by
    let P0 : ℕ → Prop := fun n ↦ 1 ≤ n ∧ n % 3 ≠ 2
    let P1 : ℕ → Prop := fun n ↦ 1 ≤ n ∧ n % 3 = 2
    have hP0_inf : (Set.ofPred P0).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 3 * k + 1) ?_ ?_
      · intro k₁ k₂ hk
        dsimp only at hk
        omega
      · intro k
        refine ⟨by omega, ?_⟩
        omega
    have hP1_inf : (Set.ofPred P1).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 3 * k + 2) ?_ ?_
      · intro k₁ k₂ hk
        dsimp only at hk
        omega
      · intro k
        refine ⟨by omega, ?_⟩
        omega
    let φ : Fin 2 → ℕ → ℕ := fun i k ↦
      if i = 0 then Nat.nth P0 k else Nat.nth P1 k
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    have hrange0 : Set.range (φ 0) = Set.ofPred P0 := by
      simpa [φ] using Nat.range_nth_of_infinite hP0_inf
    have hrange1 : Set.range (φ 1) = Set.ofPred P1 := by
      simpa [φ] using Nat.range_nth_of_infinite hP1_inf
    have hpart : IsPartitionMerger 2 φ := by
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · intro i
        rcases fin2_cases i with rfl | rfl
        · refine ⟨?_, fun k ↦ (Nat.nth_mem_of_infinite hP0_inf k).1⟩
          simpa [φ] using Nat.nth_strictMono hP0_inf
        · refine ⟨?_, fun k ↦ (Nat.nth_mem_of_infinite hP1_inf k).1⟩
          simpa [φ] using Nat.nth_strictMono hP1_inf
      · intro i j hij
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
        · exact absurd rfl hij
        · rw [hrange0, hrange1, Set.disjoint_left]
          intro n hn0 hn1
          exact hn0.2 hn1.2
        · rw [hrange1, hrange0, Set.disjoint_left]
          intro n hn1 hn0
          exact hn0.2 hn1.2
        · exact absurd rfl hij
      · ext n
        simp only [Set.mem_iUnion, Set.mem_Ici]
        constructor
        · rintro ⟨i, hi⟩
          rcases fin2_cases i with rfl | rfl
          · rw [hrange0] at hi; exact hi.1
          · rw [hrange1] at hi; exact hi.1
        · intro hn
          by_cases hmod : n % 3 = 2
          · refine ⟨1, ?_⟩
            rw [hrange1]
            exact ⟨hn, hmod⟩
          · refine ⟨0, ?_⟩
            rw [hrange0]
            exact ⟨hn, hmod⟩
    have hconst : ∀ i k, u (φ i k) = c i := by
      intro i k
      rcases fin2_cases i with rfl | rfl
      · have hmem : P0 (φ 0 k) := Nat.nth_mem_of_infinite hP0_inf k
        simp [u, c, hmem.2]
      · have hmem : P1 (φ 1 k) := Nat.nth_mem_of_infinite hP1_inf k
        simp [u, c, hmem.2]
    have hdisj :
        Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) :=
      pairwise_seqDisjointValues_of_const hconst (fin2_ite_inj (by norm_num))
    have hper : ∀ i : Fin 2, ∀ n ∈ Set.range (φ i), n + 3 ∈ Set.range (φ i) := by
      intro i n hn
      rcases fin2_cases i with rfl | rfl
      · rw [hrange0] at hn ⊢
        have hn' : 1 ≤ n ∧ n % 3 ≠ 2 := hn
        exact ⟨by omega, by omega⟩
      · rw [hrange1] at hn ⊢
        have hn' : 1 ≤ n ∧ n % 3 = 2 := hn
        exact ⟨by omega, by omega⟩
    exact ⟨φ, c, hpart, hconst, hdisj, hper⟩
  have hno_interleaved :
      ¬ ∃ (ℓ : ℕ) (v : Fin ℓ → ℕ → ℝ),
        (1 ≤ ℓ ∧ ℓ ≤ 3) ∧
        (∀ i, ∃ c : ℝ, ∀ k : ℕ, v i k = c) ∧
        Pairwise (fun i j ↦ SeqDisjointValues (v i) (v j)) ∧
        IsInterleavedMerger ℓ v u := by
    rintro ⟨ℓ, v, ⟨hℓ1, hℓ3⟩, hconst, hdisj, hm⟩
    have hperℓ : IsPeriodicPos u ℓ :=
      (interleavedMerger_isPeriodicPos_iff u hm.1).mpr ⟨v, hconst, hm⟩
    have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
    rcases hℓ_cases with rfl | rfl | rfl
    · have h12 := hperℓ.2 1 le_rfl
      norm_num [u] at h12
    · exact hnot2 hperℓ
    · have hneq := (seqDisjointValues_iff_forall.mp (hdisj (by decide : (0 : Fin 3) ≠ 2))) 0 0
      have hv0 : v 0 0 = u 1 := (hm.2 0 0).symm
      have hv2 : v 2 0 = u 3 := (hm.2 2 0).symm
      rw [hv0, hv2] at hneq
      norm_num [u] at hneq
  exact ⟨hu3, hnot2, hblocks, hpart_witness, hno_interleaved⟩

/-- Converse counterexample for arbitrary partition mergers: the sequence
$u_1 = 1$, $u_{2m} = 1$, $u_{2m+1} = 2$ ($m \ge 1$) admits a $2$-part value-disjoint constant
partition merger, yet is not positive-index periodic of any period $L > 0$. -/
theorem not_isPeriodicPos_of_nonperiodic_partitionMerger :
    let u : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n % 2 = 0 then 1 else 2
    (∃ (φ : Fin 2 → ℕ → ℕ) (c : Fin 2 → ℝ),
      IsPartitionMerger 2 φ ∧
      (∀ i k, u (φ i k) = c i) ∧
      Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k)))) ∧
    (∀ L : ℕ, ¬ IsPeriodicPos u L) := by
  intro u
  let φ0 : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 2 * k
  let φ1 : ℕ → ℕ := fun k ↦ 2 * k + 3
  let φ : Fin 2 → ℕ → ℕ := fun i k ↦ if i = 0 then φ0 k else φ1 k
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hφ0_mono : StrictMono φ0 := by
    intro a b hab
    dsimp [φ0]
    split_ifs <;> omega
  have hφ1_mono : StrictMono φ1 := by
    intro a b hab
    dsimp [φ1]
    omega
  have hpart : IsPartitionMerger 2 φ := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro i
      rcases fin2_cases i with rfl | rfl
      · refine ⟨fun a b hab ↦ hφ0_mono hab, fun k ↦ ?_⟩
        dsimp [φ, φ0]
        split_ifs <;> omega
      · refine ⟨fun a b hab ↦ hφ1_mono hab, fun k ↦ ?_⟩
        dsimp [φ, φ1]
        omega
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact absurd rfl hij
      · rw [Set.disjoint_left]
        rintro n ⟨k, rfl⟩ ⟨m, hm⟩
        dsimp [φ, φ0, φ1] at hm
        split_ifs at hm <;> omega
      · rw [Set.disjoint_left]
        rintro n ⟨k, rfl⟩ ⟨m, hm⟩
        dsimp [φ, φ0, φ1] at hm
        split_ifs at hm <;> omega
      · exact absurd rfl hij
    · ext n
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_Ici]
      constructor
      · rintro ⟨i, k, rfl⟩
        rcases fin2_cases i with rfl | rfl
        · dsimp [φ, φ0]
          split_ifs <;> omega
        · dsimp [φ, φ1]
          omega
      · intro hn
        rcases Nat.eq_or_lt_of_le hn with rfl | hn2
        · exact ⟨0, 0, rfl⟩
        · by_cases hev : n % 2 = 0
          · refine ⟨0, n / 2, ?_⟩
            dsimp [φ, φ0]
            split_ifs <;> omega
          · refine ⟨1, (n - 3) / 2, ?_⟩
            dsimp [φ, φ1]
            omega
  have hconst : ∀ i k, u (φ i k) = c i := by
    intro i k
    rcases fin2_cases i with rfl | rfl
    · dsimp [φ, φ0, c, u]
      split_ifs <;> first | rfl | omega
    · dsimp [φ, φ1, c, u]
      split_ifs <;> first | rfl | omega
  have hdisj :
      Pairwise (fun i j ↦ SeqDisjointValues (fun k ↦ u (φ i k)) (fun k ↦ u (φ j k))) :=
    pairwise_seqDisjointValues_of_const hconst (fin2_ite_inj (by norm_num))
  have hnot_per : ∀ L : ℕ, ¬ IsPeriodicPos u L := by
    intro L ⟨hL, hper⟩
    by_cases hmod : L % 2 = 0
    · have h1 := hper 1 le_rfl
      simp only [u] at h1
      split_ifs at h1 <;> first | omega | norm_num at h1
    · have h2 := hper 2 (by norm_num)
      simp only [u] at h2
      split_ifs at h2 <;> first | omega | norm_num at h2
  exact ⟨⟨φ, c, hpart, hconst, hdisj⟩, hnot_per⟩

end Witnesses

end Papers.arxiv_2410_21437
