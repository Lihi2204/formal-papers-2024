module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "High order congruences for
   $M$-ary partitions", arXiv:2403.04495, https://arxiv.org/abs/2403.04495. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# $M$-ary Partitions, Generating Series, and Folsom–Homma–Ryu–Tong Counterexamples

This file formalizes the combinatorial foundations of infinite and finite $M$-ary partitions,
their block-step recurrences and formal power series generating functions in
$\mathbb{Z}\llbracket X \rrbracket$, and the explicit counterexamples refuting the general
supercongruence conjectures of Folsom, Homma, Ryu, and Tong from Błażej Żmija,
*High order congruences for $M$-ary partitions* (`arXiv:2403.04495v1`).

Given an integer sequence $M = (m_i)_{i=0}^\infty$ with $m_0 = 1$ and $m_i \ge 2$ for $i \ge 1$
(`Papers.arxiv_2403_04495.IsMarySeq`), let $M_r = m_0 m_1 \cdots m_r$
(`Papers.arxiv_2403_04495.maryPart`). An $M$-ary partition of $n$ is a partition of $n$ whose
parts all have the form $M_r$ (`Papers.arxiv_2403_04495.maryPartitions`), counted by $p_M(n)$
(`Papers.arxiv_2403_04495.maryPartitionCount`). Alongside infinite sequences $M$, we also treat
$L$-truncated sequences (`Papers.arxiv_2403_04495.IsFiniteMarySeq`) and $L$-truncated $M$-ary
partitions (`Papers.arxiv_2403_04495.finiteMaryPartitions`,
`Papers.arxiv_2403_04495.finiteMaryPartitionCount`), proving truncation stabilization
$p_{M, L}(n) = p_M(n)$ whenever $n < M_{L+1}$.

Separating parts equal to $1 = M_0$ from parts divisible by $m_1 = M_1$ relates $M$-ary partitions
to $(M')$-ary partitions for the shifted sequence $M' = (1, m_2, m_3, \dots)$
(`Papers.arxiv_2403_04495.maryShift`), yielding both the difference identity
$p_M(m_1 n) - p_M(m_1 (n - 1)) = p_{M'}(n)$ and the formal generating-series factorizations
$$F_M(X) = \frac{1}{1 - X} F_{M'}(X^{m_1}) = \prod_{j=0}^\infty \frac{1}{1 - X^{M_j}}.$$
We also construct a fast block-compressed recurrence
(`Papers.arxiv_2403_04495.finiteMaryPartitionCountCompute`) agreeing with $p_{M, L}(n)$, verify
the benchmark $b_2(5) = 4$ and the factorial-partition residue
$p_M(5! n - 2 - 4!) \equiv 10 \pmod{5! / 6}$ for $n \in \{2, 6, 8, 10, 12, 16\}$, and deduce the
failure of both Folsom–Homma–Ryu–Tong conjectures in general.

## Main declarations

- `Papers.arxiv_2403_04495.IsMarySeq`, `Papers.arxiv_2403_04495.IsFiniteMarySeq`: admissible
  infinite and $L$-truncated multiplier sequences $M = (m_i)$ with $m_0 = 1$ and $m_i \ge 2$.
- `Papers.arxiv_2403_04495.maryPart`, `Papers.arxiv_2403_04495.maryShift`: prefix products
  $M_r = \prod_{i=0}^r m_i$ and shifted multiplier sequences $M_k = (1, m_{k+1}, m_{k+2}, \dots)$.
- `Papers.arxiv_2403_04495.maryPartitions`, `Papers.arxiv_2403_04495.maryPartitionCount`,
  `Papers.arxiv_2403_04495.finiteMaryPartitions`,
  `Papers.arxiv_2403_04495.finiteMaryPartitionCount`: infinite and $L$-truncated $M$-ary
  partition finsets and counting functions.
- `Papers.arxiv_2403_04495.constMarySeq`, `Papers.arxiv_2403_04495.mAryPartitionCount`,
  `Papers.arxiv_2403_04495.factorialMarySeq`,
  `Papers.arxiv_2403_04495.mAryPartitionCount_two_five`: ordinary $m$-ary partitions ($b_m(n)$,
  including $b_2(5) = 4$) and factorial partitions ($M_r = (r + 1)!$).
- `Papers.arxiv_2403_04495.maryGenSeries`, `Papers.arxiv_2403_04495.finiteMaryGenSeries`,
  `Papers.arxiv_2403_04495.maryGenSeries_eq_invOneSubPow_mul_expand`,
  `Papers.arxiv_2403_04495.finiteMaryGenSeries_eq_prod`,
  `Papers.arxiv_2403_04495.hasProd_maryGenSeries`: formal generating series
  $F_M(X) \in \mathbb{Z}\llbracket X \rrbracket$, shift functional equation, finite product
  formula, and coefficientwise infinite product identity.
- `Papers.arxiv_2403_04495.one_sub_X_mul_mk_maryPartitionCount_mul_sub_one`,
  `Papers.arxiv_2403_04495.natCast_maryPartitionCount_mul_sub`: generating-series and difference
  identities for $(p_M(m_1(n - 1)))_{n \ge 1}$.
- `Papers.arxiv_2403_04495.folsomMu`, `Papers.arxiv_2403_04495.maryDigitSum`,
  `Papers.arxiv_2403_04495.folsomFactorialDenom`,
  `Papers.arxiv_2403_04495.maryPartitionCount_factorialMarySeq_counterexample`,
  `Papers.arxiv_2403_04495.not_folsom_mary_conjecture`,
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture`,
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_sigma`: Folsom–Homma–Ryu–Tong
  parameters (using `Mathlib`'s `primorial`) and explicit factorial-partition counterexamples.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.04495v1`, Section 1, the
generating-function discussion in Section 2, and Remark 3.1 in Section 3):
- `HCongSigma`: `Papers.arxiv_2403_04495.folsomMu`, `Papers.arxiv_2403_04495.maryDigitSum`.
- `HCongConj1`: `Papers.arxiv_2403_04495.not_folsom_mary_conjecture`.
- `HCongConj2`: `Papers.arxiv_2403_04495.folsomFactorialDenom`,
  `Papers.arxiv_2403_04495.maryPartitionCount_factorialMarySeq_counterexample`,
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture`,
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_sigma`.
- `EquRandom`: `Papers.arxiv_2403_04495.one_sub_X_mul_mk_maryPartitionCount_mul_sub_one`,
  `Papers.arxiv_2403_04495.natCast_maryPartitionCount_mul_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04495

open Finset PowerSeries Nat.Partition

/-! ### 1. Admissible $M$-sequences, prefix products, and shift operators -/

/-- An infinite sequence $M = (m_i)_{i=0}^\infty$ is an admissible $M$-sequence if $m_0 = 1$ and
$m_i \ge 2$ for every $i \ge 1$. -/
@[expose] def IsMarySeq (M : ℕ → ℕ) : Prop :=
  M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → 2 ≤ M i

theorem isMarySeq_def (M : ℕ → ℕ) :
    IsMarySeq M = (M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → 2 ≤ M i) := rfl

@[simp, grind =]
theorem isMarySeq_iff {M : ℕ → ℕ} :
    IsMarySeq M ↔ M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → 2 ≤ M i := Iff.rfl

/-- For an admissible $M$-sequence, $m_0 = 1$. -/
theorem IsMarySeq.zero_eq_one {M : ℕ → ℕ} (hM : IsMarySeq M) : M 0 = 1 :=
  hM.1

/-- For an admissible $M$-sequence, $m_i \ge 2$ whenever $i \ge 1$. -/
theorem IsMarySeq.two_le {M : ℕ → ℕ} (hM : IsMarySeq M) {i : ℕ} (hi : 1 ≤ i) : 2 ≤ M i :=
  hM.2 i hi

/-- Every term of an admissible $M$-sequence is positive. -/
theorem IsMarySeq.pos {M : ℕ → ℕ} (hM : IsMarySeq M) (i : ℕ) : 0 < M i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hM.zero_eq_one]
  · have h2 := hM.two_le hi; omega

/-- Every term of an admissible $M$-sequence is nonzero. -/
theorem IsMarySeq.ne_zero {M : ℕ → ℕ} (hM : IsMarySeq M) (i : ℕ) : M i ≠ 0 :=
  (hM.pos i).ne'

/-- A sequence $M$ is an $L$-truncated admissible $M$-sequence if $m_0 = 1$ and $m_i \ge 2$ for
all $1 \le i \le L$. -/
@[expose] def IsFiniteMarySeq (L : ℕ) (M : ℕ → ℕ) : Prop :=
  M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ L → 2 ≤ M i

theorem isFiniteMarySeq_def (L : ℕ) (M : ℕ → ℕ) :
    IsFiniteMarySeq L M = (M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ L → 2 ≤ M i) := rfl

@[simp, grind =]
theorem isFiniteMarySeq_iff {L : ℕ} {M : ℕ → ℕ} :
    IsFiniteMarySeq L M ↔ M 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ L → 2 ≤ M i := Iff.rfl

/-- Every infinite admissible $M$-sequence restricts to an $L$-truncated admissible $M$-sequence
for every $L$. -/
theorem IsMarySeq.isFiniteMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) (L : ℕ) :
    IsFiniteMarySeq L M :=
  ⟨hM.1, fun i hi _ ↦ hM.2 i hi⟩

/-- Truncating an admissible finite $M$-sequence to a smaller length preserves admissibility. -/
theorem IsFiniteMarySeq.mono {L₁ L₂ : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L₂ M) (hL : L₁ ≤ L₂) : IsFiniteMarySeq L₁ M :=
  ⟨hM.1, fun i hi hiL ↦ hM.2 i hi (hiL.trans hL)⟩

/-- For an $L$-truncated admissible $M$-sequence, $m_0 = 1$. -/
theorem IsFiniteMarySeq.zero_eq_one {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M) :
    M 0 = 1 :=
  hM.1

/-- For an $L$-truncated admissible $M$-sequence, $m_i \ge 2$ whenever $1 \le i \le L$. -/
theorem IsFiniteMarySeq.two_le {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) : 2 ≤ M i :=
  hM.2 i hi hiL

/-- Every term up to index $L$ of an $L$-truncated admissible $M$-sequence is positive. -/
theorem IsFiniteMarySeq.pos {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    {i : ℕ} (hiL : i ≤ L) : 0 < M i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hM.zero_eq_one]
  · have h2 := hM.two_le hi hiL; omega

/-- Every term up to index $L$ of an $L$-truncated admissible $M$-sequence is nonzero. -/
theorem IsFiniteMarySeq.ne_zero {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    {i : ℕ} (hiL : i ≤ L) : M i ≠ 0 :=
  (hM.pos hiL).ne'

/-- The $r$-th $M$-ary part size $M_r := \prod_{i=0}^r m_i$. -/
@[expose] def maryPart (M : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∏ i ∈ range (r + 1), M i

theorem maryPart_def (M : ℕ → ℕ) (r : ℕ) :
    maryPart M r = ∏ i ∈ range (r + 1), M i := rfl

@[simp, grind =]
theorem maryPart_zero (M : ℕ → ℕ) : maryPart M 0 = M 0 := by
  simp [maryPart]

@[simp, grind =]
theorem maryPart_succ (M : ℕ → ℕ) (r : ℕ) :
    maryPart M (r + 1) = maryPart M r * M (r + 1) := by
  simp [maryPart, prod_range_succ]

/-- When $m_0 = 1$, $M_r = \prod_{i=1}^r m_i$. -/
theorem maryPart_eq_prod_Icc_of_zero_eq_one {M : ℕ → ℕ} (h0 : M 0 = 1) (r : ℕ) :
    maryPart M r = ∏ i ∈ Icc 1 r, M i := by
  induction r with
  | zero => simp [h0]
  | succ r ih => rw [maryPart_succ, ih, prod_Icc_succ_top (Nat.le_add_left 1 r)]

/-- For an admissible $M$-sequence, $M_0 = 1$. -/
theorem maryPart_zero_of_isMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) : maryPart M 0 = 1 := by
  simp [hM.zero_eq_one]

/-- For an $L$-truncated admissible $M$-sequence, $M_0 = 1$. -/
theorem maryPart_zero_of_isFiniteMarySeq {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M) :
    maryPart M 0 = 1 := by
  simp [hM.zero_eq_one]

/-- Every prefix product $M_r$ of an admissible $M$-sequence is positive. -/
theorem maryPart_pos_of_isMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) (r : ℕ) :
    0 < maryPart M r := by
  rw [maryPart_def]; exact prod_pos fun i _ ↦ hM.pos i

/-- Every prefix product $M_r$ of an admissible $M$-sequence is nonzero. -/
theorem maryPart_ne_zero_of_isMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) (r : ℕ) :
    maryPart M r ≠ 0 :=
  (maryPart_pos_of_isMarySeq hM r).ne'

/-- For an $L$-truncated admissible $M$-sequence, $M_r > 0$ whenever $r \le L$. -/
theorem maryPart_pos_of_isFiniteMarySeq {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    {r : ℕ} (hr : r ≤ L) : 0 < maryPart M r := by
  rw [maryPart_def]
  exact prod_pos fun i hi ↦ hM.pos ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hr)

/-- For an $L$-truncated admissible $M$-sequence, $M_r \ne 0$ whenever $r \le L$. -/
theorem maryPart_ne_zero_of_isFiniteMarySeq {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    {r : ℕ} (hr : r ≤ L) : maryPart M r ≠ 0 :=
  (maryPart_pos_of_isFiniteMarySeq hM hr).ne'

/-- For an admissible $M$-sequence, the part sequence $r \mapsto M_r$ is strictly increasing. -/
theorem maryPart_strictMono_of_isMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) :
    StrictMono (maryPart M) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [maryPart_succ]
  exact lt_mul_of_one_lt_right (maryPart_pos_of_isMarySeq hM r)
    (lt_of_lt_of_le Nat.one_lt_two (hM.two_le (Nat.le_add_left 1 r)))

/-- For an $L$-truncated admissible $M$-sequence, $M_a < M_b$ whenever $a < b \le L$. -/
theorem maryPart_lt_maryPart_of_isFiniteMarySeq {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {a b : ℕ} (hab : a < b) (hb : b ≤ L) :
    maryPart M a < maryPart M b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : maryPart M b < maryPart M (b + 1) := by
      rw [maryPart_succ]
      exact lt_mul_of_one_lt_right (maryPart_pos_of_isFiniteMarySeq hM (by omega))
        (lt_of_lt_of_le Nat.one_lt_two (hM.two_le (Nat.le_add_left 1 b) hb))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih hlt (by omega)).trans hstep
    · exact hstep

/-- Whenever $a \le b$, $M_a$ divides $M_b$. -/
theorem maryPart_dvd_maryPart_of_le (M : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    maryPart M a ∣ maryPart M b := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact dvd_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · exact (ih hle).trans (by rw [maryPart_succ]; exact dvd_mul_right _ _)
    · exact dvd_rfl

/-- For an admissible $M$-sequence, $2^r \le M_r$ for every $r \ge 0$. -/
theorem two_pow_le_maryPart_of_isMarySeq {M : ℕ → ℕ} (hM : IsMarySeq M) (r : ℕ) :
    2 ^ r ≤ maryPart M r := by
  induction r with
  | zero => simp [hM.zero_eq_one]
  | succ r ih =>
    rw [pow_succ, maryPart_succ]
    exact Nat.mul_le_mul ih (hM.two_le (Nat.le_add_left 1 r))

/-- The $k$-fold shifted multiplier sequence $M_k = (1, m_{k+1}, m_{k+2}, \dots)$, normalizing
index $0$ to $1$ and mapping $i + 1 \mapsto m_{k + i + 1}$. -/
@[expose] def maryShift (M : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => M (k + i + 1)

@[simp, grind =]
theorem maryShift_apply_zero (M : ℕ → ℕ) (k : ℕ) : maryShift M k 0 = 1 := rfl

@[simp, grind =]
theorem maryShift_apply_succ (M : ℕ → ℕ) (k i : ℕ) :
    maryShift M k (i + 1) = M (k + i + 1) := rfl

/-- Shifting by $0$ leaves any sequence with $m_0 = 1$ unchanged. -/
theorem maryShift_zero {M : ℕ → ℕ} (h0 : M 0 = 1) : maryShift M 0 = M := by
  funext i; cases i with
  | zero => exact h0.symm
  | succ i => simp

@[simp]
theorem maryShift_maryShift (M : ℕ → ℕ) (k l : ℕ) :
    maryShift (maryShift M k) l = maryShift M (k + l) := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    cases l with
    | zero => simp
    | succ l => simp only [maryShift_apply_succ]; congr 1; omega

/-- Shifting an admissible $M$-sequence by $k$ yields an admissible $M$-sequence. -/
theorem IsMarySeq.maryShift {M : ℕ → ℕ} (hM : IsMarySeq M) (k : ℕ) :
    IsMarySeq (Papers.arxiv_2403_04495.maryShift M k) := by
  refine ⟨rfl, fun i hi ↦ ?_⟩; cases i with
  | zero => omega
  | succ j => simpa using hM.two_le (by omega)

/-- Shifting a $(k + L)$-truncated admissible $M$-sequence by $k$ yields an $L$-truncated
admissible $M$-sequence. -/
theorem IsFiniteMarySeq.maryShift {L k : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq (k + L) M) :
    IsFiniteMarySeq L (Papers.arxiv_2403_04495.maryShift M k) := by
  refine ⟨rfl, fun i hi hiL ↦ ?_⟩; cases i with
  | zero => omega
  | succ j => simpa using hM.two_le (by omega) (by omega)

/-- Shifting an $(L + 1)$-truncated admissible $M$-sequence by $1$ yields an $L$-truncated
admissible $M$-sequence. -/
theorem IsFiniteMarySeq.maryShift_one {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq (L + 1) M) :
    IsFiniteMarySeq L (Papers.arxiv_2403_04495.maryShift M 1) := by
  rw [Nat.add_comm] at hM; exact hM.maryShift

/-- Prefix products factor across `maryShift` as $M_{k + j} = M_k \cdot (M_k)_j$. -/
theorem maryPart_add_eq_mul_maryPart_maryShift (M : ℕ → ℕ) (k j : ℕ) :
    maryPart M (k + j) = maryPart M k * maryPart (maryShift M k) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, maryPart_succ, ih, maryPart_succ, maryShift_apply_succ, Nat.mul_assoc]

/-- When $m_0 = 1$, prefix products factor under a unit shift as $M_{j+1} = m_1 M'_j$. -/
theorem maryPart_succ_eq_mul_maryPart_maryShift_one {M : ℕ → ℕ} (h0 : M 0 = 1) (j : ℕ) :
    maryPart M (j + 1) = M 1 * maryPart (maryShift M 1) j := by
  simpa [Nat.add_comm 1 j, h0] using maryPart_add_eq_mul_maryPart_maryShift M 1 j

/-! ### 2. Infinite and finite $M$-ary partitions, $m$-ary partitions, and factorial partitions -/

/-- A natural number $x$ is an $M$-ary part if $x = M_r$ for some $r \ge 0$. -/
def IsMaryPart (M : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ r : ℕ, x = maryPart M r

theorem isMaryPart_def (M : ℕ → ℕ) (x : ℕ) :
    IsMaryPart M x = (∃ r : ℕ, x = maryPart M r) := by rfl

@[simp, grind =]
theorem isMaryPart_iff {M : ℕ → ℕ} {x : ℕ} :
    IsMaryPart M x ↔ ∃ r : ℕ, x = maryPart M r := Iff.rfl

/-- Every prefix product $M_r$ is an $M$-ary part. -/
theorem isMaryPart_maryPart (M : ℕ → ℕ) (r : ℕ) : IsMaryPart M (maryPart M r) :=
  ⟨r, rfl⟩

/-- When $m_0 = 1$, $1$ is an $M$-ary part. -/
theorem isMaryPart_one_of_zero_eq_one {M : ℕ → ℕ} (h0 : M 0 = 1) : IsMaryPart M 1 :=
  ⟨0, by simp [h0]⟩

/-- A natural number $x$ is an $L$-truncated $M$-ary part if $x = M_r$ for some $r \le L$. -/
def IsFiniteMaryPart (M : ℕ → ℕ) (L : ℕ) (x : ℕ) : Prop :=
  ∃ r ≤ L, x = maryPart M r

theorem isFiniteMaryPart_def (M : ℕ → ℕ) (L : ℕ) (x : ℕ) :
    IsFiniteMaryPart M L x = (∃ r ≤ L, x = maryPart M r) := by rfl

@[simp, grind =]
theorem isFiniteMaryPart_iff {M : ℕ → ℕ} {L x : ℕ} :
    IsFiniteMaryPart M L x ↔ ∃ r ≤ L, x = maryPart M r := Iff.rfl

/-- Membership among $L$-truncated $M$-ary parts is decidable by bounded search up to $L$. -/
instance instDecidablePredIsFiniteMaryPart (M : ℕ → ℕ) (L : ℕ) :
    DecidablePred (IsFiniteMaryPart M L) := fun x ↦
  decidable_of_iff ((List.range (L + 1)).any (fun r ↦ decide (x = maryPart M r)) = true) <| by
    simp [IsFiniteMaryPart]

/-- Every $L$-truncated $M$-ary part is an $M$-ary part. -/
theorem IsFiniteMaryPart.isMaryPart {M : ℕ → ℕ} {L x : ℕ}
    (hx : IsFiniteMaryPart M L x) : IsMaryPart M x := by
  rcases hx with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

/-- Enlarging the truncation bound preserves $L$-truncated $M$-ary parts. -/
theorem IsFiniteMaryPart.mono {M : ℕ → ℕ} {L₁ L₂ x : ℕ}
    (hx : IsFiniteMaryPart M L₁ x) (hL : L₁ ≤ L₂) : IsFiniteMaryPart M L₂ x := by
  rcases hx with ⟨r, hr, rfl⟩; exact ⟨r, hr.trans hL, rfl⟩

/-- The finset of $M$-ary partitions of $n$, i.e., partitions of $n$ whose parts all have the form
$M_r = m_0 m_1 \cdots m_r$. -/
noncomputable def maryPartitions (M : ℕ → ℕ) (n : ℕ) : Finset n.Partition := by
  classical exact restricted n (IsMaryPart M)

@[simp, grind =]
theorem mem_maryPartitions_iff {M : ℕ → ℕ} {n : ℕ} {p : n.Partition} :
    p ∈ maryPartitions M n ↔ ∀ x ∈ p.parts, IsMaryPart M x := by
  classical simp [maryPartitions, restricted]

/-- The finset of $L$-truncated $M$-ary partitions of $n$, whose parts all have the form $M_r$
with $r \le L$. -/
def finiteMaryPartitions (M : ℕ → ℕ) (L n : ℕ) : Finset n.Partition :=
  restricted n (IsFiniteMaryPart M L)

theorem finiteMaryPartitions_def (M : ℕ → ℕ) (L n : ℕ) :
    finiteMaryPartitions M L n = restricted n (IsFiniteMaryPart M L) := by rfl

@[simp, grind =]
theorem mem_finiteMaryPartitions_iff {M : ℕ → ℕ} {L n : ℕ} {p : n.Partition} :
    p ∈ finiteMaryPartitions M L n ↔ ∀ x ∈ p.parts, IsFiniteMaryPart M L x := by
  simp [finiteMaryPartitions, restricted]

/-- The $M$-ary partition function $p_M(n)$, counting partitions of $n$ into parts of the form
$M_r = m_0 m_1 \cdots m_r$. -/
noncomputable def maryPartitionCount (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  (maryPartitions M n).card

theorem maryPartitionCount_def (M : ℕ → ℕ) (n : ℕ) :
    maryPartitionCount M n = (maryPartitions M n).card := by rfl

/-- The $L$-truncated $M$-ary partition function $p_{M, L}(n)$, counting partitions of $n$ into
parts $M_r$ with $0 \le r \le L$. -/
def finiteMaryPartitionCount (M : ℕ → ℕ) (L n : ℕ) : ℕ :=
  (finiteMaryPartitions M L n).card

theorem finiteMaryPartitionCount_def (M : ℕ → ℕ) (L n : ℕ) :
    finiteMaryPartitionCount M L n = (finiteMaryPartitions M L n).card := by rfl

@[simp]
theorem maryPartitionCount_zero (M : ℕ → ℕ) : maryPartitionCount M 0 = 1 := by
  have heq : maryPartitions M 0 = {default} := by ext p; simp [Subsingleton.elim p default]
  simp [maryPartitionCount, heq]

@[simp]
theorem finiteMaryPartitionCount_zero (M : ℕ → ℕ) (L : ℕ) :
    finiteMaryPartitionCount M L 0 = 1 := by
  have heq : finiteMaryPartitions M L 0 = {default} := by ext p; simp [Subsingleton.elim p default]
  simp [finiteMaryPartitionCount, heq]

/-- When $m_0 = 1$, the $0$-truncated $M$-ary partitions of $n$ allow only parts equal to $1$,
so there is a unique such partition for every $n$. -/
theorem finiteMaryPartitionCount_zero_len {M : ℕ → ℕ} (h0 : M 0 = 1) (n : ℕ) :
    finiteMaryPartitionCount M 0 n = 1 := by
  let ones : n.Partition := ofSums n (Multiset.replicate n 1) (by simp)
  have hones : ones.parts = Multiset.replicate n 1 := by
    simp [ones, Multiset.filter_eq_self, Multiset.mem_replicate]
  have heq : finiteMaryPartitions M 0 n = {ones} := by
    ext p
    simp only [mem_finiteMaryPartitions_iff, IsFiniteMaryPart, nonpos_iff_eq_zero, exists_eq_left,
      maryPart_zero, h0, mem_singleton]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · ext1
      have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate_card.mpr hp
      have hcard : p.parts.card = n := by
        simpa using (congrArg Multiset.sum hrep.symm).trans p.parts_sum
      rw [hrep, hcard, hones]
    · subst hp; intro x hx; rw [hones] at hx; exact Multiset.eq_of_mem_replicate hx
  simp [finiteMaryPartitionCount, heq]

/-- Truncation stabilization of $M$-ary partition finsets: if $M$ is an admissible $M$-sequence and
$n < M_{L+1}$, no part $M_r$ with $r \ge L + 1$ can appear in a partition of $n$, so the
$L$-truncated and infinite $M$-ary partitions of $n$ coincide. -/
theorem finiteMaryPartitions_eq_maryPartitions_of_lt {M : ℕ → ℕ} (hM : IsMarySeq M)
    {L n : ℕ} (hn : n < maryPart M (L + 1)) :
    finiteMaryPartitions M L n = maryPartitions M n := by
  ext p
  simp only [mem_finiteMaryPartitions_iff, mem_maryPartitions_iff]
  refine ⟨fun hp x hx ↦ (hp x hx).isMaryPart, fun hp x hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hp x hx
  refine ⟨r, ?_, rfl⟩
  by_contra! hlt
  have hle : maryPart M (L + 1) ≤ maryPart M r :=
    (maryPart_strictMono_of_isMarySeq hM).monotone hlt
  have hpart : maryPart M r ≤ n := le_of_mem_parts hx
  omega

/-- Truncation stabilization of $M$-ary partition counts: if $M$ is an admissible $M$-sequence and
$n < M_{L+1}$, then $p_{M, L}(n) = p_M(n)$. -/
theorem finiteMaryPartitionCount_eq_maryPartitionCount_of_lt {M : ℕ → ℕ} (hM : IsMarySeq M)
    {L n : ℕ} (hn : n < maryPart M (L + 1)) :
    finiteMaryPartitionCount M L n = maryPartitionCount M n := by
  rw [finiteMaryPartitionCount_def, maryPartitionCount_def,
    finiteMaryPartitions_eq_maryPartitions_of_lt hM hn]

/-- Since $n < 2^{n+1} \le M_{n+1}$ for every admissible $M$-sequence, $p_{M, n}(n) = p_M(n)$. -/
theorem finiteMaryPartitionCount_self_eq_maryPartitionCount {M : ℕ → ℕ} (hM : IsMarySeq M)
    (n : ℕ) : finiteMaryPartitionCount M n n = maryPartitionCount M n := by
  refine finiteMaryPartitionCount_eq_maryPartitionCount_of_lt hM ?_
  calc
    n < n + 1 := Nat.lt_succ_self n
    _ < 2 ^ (n + 1) := Nat.lt_two_pow_self
    _ ≤ maryPart M (n + 1) := two_pow_le_maryPart_of_isMarySeq hM (n + 1)

/-- The constant multiplier sequence $M = (1, m, m, m, \dots)$ associated with ordinary $m$-ary
partitions. -/
@[expose] def constMarySeq (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | _ + 1 => m

@[simp, grind =]
theorem constMarySeq_zero (m : ℕ) : constMarySeq m 0 = 1 := rfl

@[simp, grind =]
theorem constMarySeq_succ (m i : ℕ) : constMarySeq m (i + 1) = m := rfl

@[simp]
theorem maryShift_constMarySeq (m k : ℕ) : maryShift (constMarySeq m) k = constMarySeq m := by
  funext i; cases i <;> rfl

/-- The ordinary $m$-ary partition function $b_m(n)$, counting partitions of $n$ into powers of
$m$, realized as $p_{(1, m, m, \dots)}(n)$. -/
noncomputable def mAryPartitionCount (m n : ℕ) : ℕ :=
  maryPartitionCount (constMarySeq m) n

theorem mAryPartitionCount_def (m n : ℕ) :
    mAryPartitionCount m n = maryPartitionCount (constMarySeq m) n := by rfl

/-- For $m \ge 2$, `constMarySeq m` is an admissible $M$-sequence. -/
theorem isMarySeq_constMarySeq {m : ℕ} (hm : 2 ≤ m) : IsMarySeq (constMarySeq m) := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  cases i <;> [omega; exact hm]

@[simp]
theorem maryPart_constMarySeq (m r : ℕ) : maryPart (constMarySeq m) r = m ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [maryPart_succ, ih, constMarySeq_succ, pow_succ]

/-- The factorial multiplier sequence $M = (1, 2, 3, 4, \dots)$ with $m_j = j + 1$, whose prefix
products $M_r = (r + 1)!$ generate partitions into factorials. -/
@[expose] def factorialMarySeq : ℕ → ℕ :=
  fun j ↦ j + 1

theorem factorialMarySeq_def : factorialMarySeq = fun j ↦ j + 1 := rfl

@[simp, grind =]
theorem factorialMarySeq_apply (j : ℕ) : factorialMarySeq j = j + 1 := rfl

/-- The factorial multiplier sequence $M = (1, 2, 3, \dots)$ is an admissible $M$-sequence. -/
theorem isMarySeq_factorialMarySeq : IsMarySeq factorialMarySeq :=
  ⟨rfl, fun _ hi ↦ Nat.succ_le_succ hi⟩

@[simp]
theorem maryPart_factorialMarySeq (r : ℕ) :
    maryPart factorialMarySeq r = (r + 1).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [maryPart_succ, ih, factorialMarySeq_apply, Nat.mul_comm, ← Nat.factorial_succ]

/-! ### 3. Combinatorial part-splitting recurrence, generating series, and Remark 3.1 -/

section CombinatorialDecomposition

private lemma map_mul_div_of_forall_dvd {m : ℕ} {s : Multiset ℕ}
    (hs : ∀ x ∈ s, m ∣ x) : (s.map (· / m)).map (m * ·) = s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons,
      Nat.mul_div_cancel' (hs a (Multiset.mem_cons_self a s)),
      ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]

private lemma sum_map_mul_left (m : ℕ) (s : Multiset ℕ) :
    (s.map (m * ·)).sum = m * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Nat.mul_add]

private lemma card_filter_one_mem_restricted {P : ℕ → Prop} [DecidablePred P] (hP1 : P 1)
    {n : ℕ} (hn : 1 ≤ n) :
    #((restricted n P).filter fun p ↦ 1 ∈ p.parts) = #(restricted (n - 1) P) := by
  let e := partitionWithPartEquiv (n := n) (a := 1) (le_refl 1) hn
  refine Finset.card_bij (fun p hp ↦ e ⟨p, (mem_filter.mp hp).2⟩) ?_ ?_ ?_
  · intro p hp; rcases mem_filter.mp hp with ⟨hpP, hp1⟩
    simp only [restricted, mem_filter, mem_univ, true_and] at hpP ⊢
    intro x hx; rw [partitionWithPartEquiv_apply_parts] at hx
    exact hpP x (Multiset.erase_subset 1 p.parts hx)
  · intro p₁ hp₁ p₂ hp₂ heq
    exact congrArg Subtype.val (e.injective heq)
  · intro q hq; simp only [restricted, mem_filter, mem_univ, true_and] at hq
    refine ⟨(e.symm q).1, ?_, e.apply_symm_apply q⟩
    rw [mem_filter]; refine ⟨?_, (e.symm q).2⟩
    simp only [restricted, mem_filter, mem_univ, true_and]
    intro x hx; rw [partitionWithPartEquiv_symm_apply_parts] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hxq
    · exact hP1
    · exact hq x hxq

private lemma part_ne_one_iff_dvd_of_step {m : ℕ} (hm : 2 ≤ m) {P Q : ℕ → Prop}
    (hstep : ∀ x : ℕ, P x ↔ x = 1 ∨ ∃ y : ℕ, x = m * y ∧ Q y) {x : ℕ} (hx : 0 < x) :
    P x ∧ x ≠ 1 ↔ m ∣ x ∧ Q (x / m) := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨hPx, hx1⟩
    rcases (hstep x).mp hPx with rfl | ⟨y, rfl, hQy⟩
    · exact absurd rfl hx1
    · exact ⟨⟨y, rfl⟩, by rwa [Nat.mul_div_cancel_left y hm0]⟩
  · rintro ⟨⟨y, rfl⟩, hQ⟩
    rw [Nat.mul_div_cancel_left y hm0] at hQ
    have hy : 1 ≤ y := by rcases Nat.eq_zero_or_pos y with rfl | hy <;> [simp at hx; exact hy]
    refine ⟨(hstep (m * y)).mpr (Or.inr ⟨y, rfl, hQ⟩), ?_⟩
    have hge : 2 ≤ m * y := Nat.le_trans hm (Nat.le_mul_of_pos_right m hy)
    omega

private lemma card_filter_one_notMem_restricted_of_not_dvd {m : ℕ} (hm : 2 ≤ m)
    {P Q : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ x : ℕ, P x ↔ x = 1 ∨ ∃ y : ℕ, x = m * y ∧ Q y)
    {n : ℕ} (hndvd : ¬ m ∣ n) :
    #((restricted n P).filter fun p ↦ 1 ∉ p.parts) = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  intro p hp h1; simp only [restricted, mem_filter, mem_univ, true_and] at hp
  refine hndvd ?_; rw [← p.parts_sum]; refine Multiset.dvd_sum fun x hx ↦ ?_
  have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
  exact ((part_ne_one_iff_dvd_of_step hm hstep (p.parts_pos hx)).mp ⟨hp x hx, hx1⟩).1

private lemma card_filter_one_notMem_restricted_mul {m : ℕ} (hm : 2 ≤ m)
    {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hstep : ∀ x : ℕ, P x ↔ x = 1 ∨ ∃ y : ℕ, x = m * y ∧ Q y) (k : ℕ) :
    #((restricted (m * k) P).filter fun p ↦ 1 ∉ p.parts) = #(restricted k Q) := by
  have hm0 : 0 < m := by omega
  have hdvd_parts : ∀ {p : (m * k).Partition},
      p ∈ (restricted (m * k) P).filter (fun p ↦ 1 ∉ p.parts) →
      ∀ x ∈ p.parts, m ∣ x ∧ Q (x / m) := by
    intro p hp x hx; rcases mem_filter.mp hp with ⟨hpP, h1⟩
    simp only [restricted, mem_filter, mem_univ, true_and] at hpP
    have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
    exact (part_ne_one_iff_dvd_of_step hm hstep (p.parts_pos hx)).mp ⟨hpP x hx, hx1⟩
  refine Finset.card_bij
    (fun p hp ↦
      { parts := p.parts.map (· / m)
        parts_pos := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          obtain ⟨⟨z, rfl⟩, _⟩ := hdvd_parts hp x hx
          have hpos := p.parts_pos hx
          rw [Nat.mul_div_cancel_left z hm0]
          rcases Nat.eq_zero_or_pos z with rfl | hz <;> [simp at hpos; exact hz]
        parts_sum := by
          have hmul : m * (p.parts.map (· / m)).sum = m * k := by
            rw [← sum_map_mul_left, map_mul_div_of_forall_dvd
              (fun x hx ↦ (hdvd_parts hp x hx).1), p.parts_sum]
          exact Nat.mul_left_cancel hm0 hmul })
    ?_ ?_ ?_
  · intro p hp
    simp only [restricted, mem_filter, mem_univ, true_and, Multiset.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact fun x hx ↦ (hdvd_parts hp x hx).2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hparts : p₁.parts.map (· / m) = p₂.parts.map (· / m) :=
      congrArg Nat.Partition.parts heq
    ext1
    rw [← map_mul_div_of_forall_dvd (fun x hx ↦ (hdvd_parts hp₁ x hx).1),
      ← map_mul_div_of_forall_dvd (fun x hx ↦ (hdvd_parts hp₂ x hx).1), hparts]
  · intro q hq
    simp only [restricted, mem_filter, mem_univ, true_and] at hq
    let p : (m * k).Partition :=
      { parts := q.parts.map (m * ·)
        parts_pos := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact Nat.mul_pos hm0 (q.parts_pos hy)
        parts_sum := by rw [sum_map_mul_left, q.parts_sum] }
    refine ⟨p, ?_, ?_⟩
    · rw [mem_filter]; refine ⟨?_, ?_⟩
      · simp only [restricted, mem_filter, mem_univ, true_and]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        exact (hstep (m * y)).mpr (Or.inr ⟨y, rfl, hq y hy⟩)
      · intro h1
        obtain ⟨y, hy, hy1⟩ := Multiset.mem_map.mp h1
        have hpos : 1 ≤ y := q.parts_pos hy
        have hge : 2 ≤ m * y := Nat.le_trans hm (Nat.le_mul_of_pos_right m hpos)
        omega
    · ext1; change (q.parts.map (m * ·)).map (· / m) = q.parts
      simp [Nat.mul_div_cancel_left _ hm0]

private lemma card_restricted_eq_sub_one_of_step {m : ℕ} (hm : 2 ≤ m)
    {P Q : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ x : ℕ, P x ↔ x = 1 ∨ ∃ y : ℕ, x = m * y ∧ Q y)
    {n : ℕ} (hndvd : ¬ m ∣ n) (hn : 1 ≤ n) :
    #(restricted n P) = #(restricted (n - 1) P) := by
  have hP1 : P 1 := (hstep 1).mpr (Or.inl rfl)
  rw [← card_filter_add_card_filter_not (p := fun p : n.Partition ↦ 1 ∈ p.parts),
    card_filter_one_mem_restricted hP1 hn,
    card_filter_one_notMem_restricted_of_not_dvd hm hstep hndvd, Nat.add_zero]

private lemma card_restricted_mul_eq_add_of_step {m : ℕ} (hm : 2 ≤ m)
    {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hstep : ∀ x : ℕ, P x ↔ x = 1 ∨ ∃ y : ℕ, x = m * y ∧ Q y)
    {k : ℕ} (hk : 1 ≤ k) :
    #(restricted (m * k) P) = #(restricted (m * k - 1) P) + #(restricted k Q) := by
  have hP1 : P 1 := (hstep 1).mpr (Or.inl rfl)
  have hmk : 1 ≤ m * k := Nat.mul_pos (by omega) hk
  rw [← card_filter_add_card_filter_not (p := fun p : (m * k).Partition ↦ 1 ∈ p.parts),
    card_filter_one_mem_restricted hP1 hmk,
    card_filter_one_notMem_restricted_mul hm hstep k]

private lemma isMaryPart_step {M : ℕ → ℕ} (h0 : M 0 = 1) (x : ℕ) :
    IsMaryPart M x ↔ x = 1 ∨ ∃ y : ℕ, x = M 1 * y ∧ IsMaryPart (maryShift M 1) y := by
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | zero => exact Or.inl (by simp [h0])
    | succ j =>
      exact Or.inr ⟨maryPart (maryShift M 1) j,
        maryPart_succ_eq_mul_maryPart_maryShift_one h0 j, j, rfl⟩
  · rintro (rfl | ⟨y, rfl, j, rfl⟩)
    · exact isMaryPart_one_of_zero_eq_one h0
    · exact ⟨j + 1, (maryPart_succ_eq_mul_maryPart_maryShift_one h0 j).symm⟩

private lemma isFiniteMaryPart_succ_step {L : ℕ} {M : ℕ → ℕ} (h0 : M 0 = 1) (x : ℕ) :
    IsFiniteMaryPart M (L + 1) x ↔
      x = 1 ∨ ∃ y : ℕ, x = M 1 * y ∧ IsFiniteMaryPart (maryShift M 1) L y := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    cases r with
    | zero => exact Or.inl (by simp [h0])
    | succ j =>
      exact Or.inr ⟨maryPart (maryShift M 1) j,
        maryPart_succ_eq_mul_maryPart_maryShift_one h0 j, j, Nat.le_of_succ_le_succ hr, rfl⟩
  · rintro (rfl | ⟨y, rfl, j, hj, rfl⟩)
    · exact ⟨0, Nat.zero_le _, by simp [h0]⟩
    · exact ⟨j + 1, Nat.succ_le_succ hj,
        (maryPart_succ_eq_mul_maryPart_maryShift_one h0 j).symm⟩

/-- When $m_1 \nmid n$ and $n \ge 1$, every $M$-ary partition of $n$ contains $1$ as a part, so
$p_M(n) = p_M(n - 1)$. -/
theorem maryPartitionCount_eq_sub_one_of_not_dvd {M : ℕ → ℕ} (hM : IsMarySeq M)
    {n : ℕ} (hndvd : ¬ M 1 ∣ n) (hn : 1 ≤ n) :
    maryPartitionCount M n = maryPartitionCount M (n - 1) := by
  classical
  exact card_restricted_eq_sub_one_of_step (hM.two_le (le_refl 1))
    (isMaryPart_step hM.zero_eq_one) hndvd hn

/-- Separating $M$-ary partitions of $m_1 k$ ($k \ge 1$) according to whether $1$ occurs as a part
gives $p_M(m_1 k) = p_M(m_1 k - 1) + p_{M'}(k)$, where $M' = (1, m_2, m_3, \dots)$. -/
theorem maryPartitionCount_mul_eq_add {M : ℕ → ℕ} (hM : IsMarySeq M)
    {k : ℕ} (hk : 1 ≤ k) :
    maryPartitionCount M (M 1 * k) =
      maryPartitionCount M (M 1 * k - 1) + maryPartitionCount (maryShift M 1) k := by
  classical
  exact card_restricted_mul_eq_add_of_step (hM.two_le (le_refl 1))
    (isMaryPart_step hM.zero_eq_one) hk

/-- For an admissible $M$-sequence, $p_M(m_1 k + r) = p_M(m_1 k)$ whenever $0 \le r < m_1$. -/
theorem maryPartitionCount_mul_add_of_lt {M : ℕ → ℕ} (hM : IsMarySeq M)
    (k : ℕ) {r : ℕ} (hr : r < M 1) :
    maryPartitionCount M (M 1 * k + r) = maryPartitionCount M (M 1 * k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hndvd : ¬ M 1 ∣ (M 1 * k + (r + 1)) := by
      rw [Nat.dvd_add_right (Nat.dvd_mul_right (M 1) k)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr
    rw [maryPartitionCount_eq_sub_one_of_not_dvd hM hndvd (by omega),
      ← Nat.add_assoc, Nat.add_sub_cancel, ih (by omega)]

/-- For an admissible $M$-sequence and $n \ge 1$, $p_M(m_1 n - 1) = p_M(m_1 (n - 1))$. -/
theorem maryPartitionCount_mul_sub_one {M : ℕ → ℕ} (hM : IsMarySeq M) {n : ℕ} (hn : 1 ≤ n) :
    maryPartitionCount M (M 1 * n - 1) = maryPartitionCount M (M 1 * (n - 1)) := by
  have hm1 : 2 ≤ M 1 := hM.two_le (le_refl 1)
  have heq : M 1 * n - 1 = M 1 * (n - 1) + (M 1 - 1) := by
    have : M 1 * n = M 1 * (n - 1) + M 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      ring
    omega
  rw [heq, maryPartitionCount_mul_add_of_lt hM (n - 1) (by omega)]

/-- For an admissible $M$-sequence and $n \ge 1$,
$p_M(m_1 n) = p_M(m_1 (n - 1)) + p_{M'}(n)$, where $M' = (1, m_2, m_3, \dots)$. -/
theorem maryPartitionCount_mul_eq_mul_sub_one_add {M : ℕ → ℕ} (hM : IsMarySeq M)
    {n : ℕ} (hn : 1 ≤ n) :
    maryPartitionCount M (M 1 * n) =
      maryPartitionCount M (M 1 * (n - 1)) + maryPartitionCount (maryShift M 1) n := by
  rw [maryPartitionCount_mul_eq_add hM hn, maryPartitionCount_mul_sub_one hM hn]

/-- Difference form of the $M$-ary partition recurrence in $\mathbb{Z}$: for $n \ge 1$,
$p_M(m_1 n) - p_M(m_1 (n - 1)) = p_{M'}(n)$. -/
theorem natCast_maryPartitionCount_mul_sub {M : ℕ → ℕ} (hM : IsMarySeq M)
    {n : ℕ} (hn : 1 ≤ n) :
    (maryPartitionCount M (M 1 * n) : ℤ) - maryPartitionCount M (M 1 * (n - 1)) =
      maryPartitionCount (maryShift M 1) n := by
  rw [maryPartitionCount_mul_eq_mul_sub_one_add hM hn]; push_cast; ring

/-- Truncated analogue: for an $(L + 1)$-truncated admissible $M$-sequence, if $m_1 \nmid n$ and
$n \ge 1$, then $p_{M, L+1}(n) = p_{M, L+1}(n - 1)$. -/
theorem finiteMaryPartitionCount_succ_eq_sub_one_of_not_dvd {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) {n : ℕ} (hndvd : ¬ M 1 ∣ n) (hn : 1 ≤ n) :
    finiteMaryPartitionCount M (L + 1) n = finiteMaryPartitionCount M (L + 1) (n - 1) :=
  card_restricted_eq_sub_one_of_step (hM.two_le (le_refl 1) (Nat.le_add_left 1 L))
    (isFiniteMaryPart_succ_step hM.zero_eq_one) hndvd hn

/-- Truncated analogue: for an $(L + 1)$-truncated admissible $M$-sequence and $k \ge 1$,
$p_{M, L+1}(m_1 k) = p_{M, L+1}(m_1 k - 1) + p_{M', L}(k)$. -/
theorem finiteMaryPartitionCount_succ_mul_eq_add {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) {k : ℕ} (hk : 1 ≤ k) :
    finiteMaryPartitionCount M (L + 1) (M 1 * k) =
      finiteMaryPartitionCount M (L + 1) (M 1 * k - 1) +
        finiteMaryPartitionCount (maryShift M 1) L k :=
  card_restricted_mul_eq_add_of_step (hM.two_le (le_refl 1) (Nat.le_add_left 1 L))
    (isFiniteMaryPart_succ_step hM.zero_eq_one) hk

/-- Truncated analogue: for an $(L + 1)$-truncated admissible $M$-sequence,
$p_{M, L+1}(m_1 k + r) = p_{M, L+1}(m_1 k)$ whenever $0 \le r < m_1$. -/
theorem finiteMaryPartitionCount_succ_mul_add_of_lt {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) (k : ℕ) {r : ℕ} (hr : r < M 1) :
    finiteMaryPartitionCount M (L + 1) (M 1 * k + r) =
      finiteMaryPartitionCount M (L + 1) (M 1 * k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hndvd : ¬ M 1 ∣ (M 1 * k + (r + 1)) := by
      rw [Nat.dvd_add_right (Nat.dvd_mul_right (M 1) k)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr
    rw [finiteMaryPartitionCount_succ_eq_sub_one_of_not_dvd hM hndvd (by omega),
      ← Nat.add_assoc, Nat.add_sub_cancel, ih (by omega)]

/-- Truncated analogue: for an $(L + 1)$-truncated admissible $M$-sequence and $n \ge 1$,
$p_{M, L+1}(m_1 n - 1) = p_{M, L+1}(m_1 (n - 1))$. -/
theorem finiteMaryPartitionCount_succ_mul_sub_one {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) {n : ℕ} (hn : 1 ≤ n) :
    finiteMaryPartitionCount M (L + 1) (M 1 * n - 1) =
      finiteMaryPartitionCount M (L + 1) (M 1 * (n - 1)) := by
  have hm1 : 2 ≤ M 1 := hM.two_le (le_refl 1) (Nat.le_add_left 1 L)
  have heq : M 1 * n - 1 = M 1 * (n - 1) + (M 1 - 1) := by
    have : M 1 * n = M 1 * (n - 1) + M 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      ring
    omega
  rw [heq, finiteMaryPartitionCount_succ_mul_add_of_lt hM (n - 1) (by omega)]

/-- Truncated analogue: for an $(L + 1)$-truncated admissible $M$-sequence and $n \ge 1$,
$p_{M, L+1}(m_1 n) = p_{M, L+1}(m_1 (n - 1)) + p_{M', L}(n)$. -/
theorem finiteMaryPartitionCount_succ_mul_eq_mul_sub_one_add {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) {n : ℕ} (hn : 1 ≤ n) :
    finiteMaryPartitionCount M (L + 1) (M 1 * n) =
      finiteMaryPartitionCount M (L + 1) (M 1 * (n - 1)) +
        finiteMaryPartitionCount (maryShift M 1) L n := by
  rw [finiteMaryPartitionCount_succ_mul_eq_add hM hn,
    finiteMaryPartitionCount_succ_mul_sub_one hM hn]

/-- Truncated difference recurrence in $\mathbb{Z}$: for an $(L + 1)$-truncated admissible
$M$-sequence and $n \ge 1$, $p_{M, L+1}(m_1 n) - p_{M, L+1}(m_1 (n - 1)) = p_{M', L}(n)$. -/
theorem natCast_finiteMaryPartitionCount_succ_mul_sub {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) {n : ℕ} (hn : 1 ≤ n) :
    (finiteMaryPartitionCount M (L + 1) (M 1 * n) : ℤ) -
        finiteMaryPartitionCount M (L + 1) (M 1 * (n - 1)) =
      finiteMaryPartitionCount (maryShift M 1) L n := by
  rw [finiteMaryPartitionCount_succ_mul_eq_mul_sub_one_add hM hn]; push_cast; ring

end CombinatorialDecomposition

section GeneratingSeries

/-- The formal power series generating function $F_M(X) = \sum_{n=0}^\infty p_M(n) X^n$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def maryGenSeries (M : ℕ → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (maryPartitionCount M n : ℤ)

theorem maryGenSeries_def (M : ℕ → ℕ) :
    maryGenSeries M = PowerSeries.mk fun n ↦ (maryPartitionCount M n : ℤ) := by rfl

@[simp, grind =]
theorem coeff_maryGenSeries (M : ℕ → ℕ) (n : ℕ) :
    (maryGenSeries M).coeff n = (maryPartitionCount M n : ℤ) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_maryGenSeries (M : ℕ → ℕ) :
    (maryGenSeries M).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_maryGenSeries, maryPartitionCount_zero,
    Nat.cast_one]

/-- The formal power series generating function $F_{M, L}(X) = \sum_{n=0}^\infty p_{M, L}(n) X^n$
of $L$-truncated $M$-ary partitions in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def finiteMaryGenSeries (M : ℕ → ℕ) (L : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (finiteMaryPartitionCount M L n : ℤ)

theorem finiteMaryGenSeries_def (M : ℕ → ℕ) (L : ℕ) :
    finiteMaryGenSeries M L = PowerSeries.mk fun n ↦ (finiteMaryPartitionCount M L n : ℤ) := by
  rfl

@[simp, grind =]
theorem coeff_finiteMaryGenSeries (M : ℕ → ℕ) (L n : ℕ) :
    (finiteMaryGenSeries M L).coeff n = (finiteMaryPartitionCount M L n : ℤ) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_finiteMaryGenSeries (M : ℕ → ℕ) (L : ℕ) :
    (finiteMaryGenSeries M L).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_finiteMaryGenSeries,
    finiteMaryPartitionCount_zero, Nat.cast_one]

private lemma one_sub_X_mul_mk_of_step {m : ℕ} (hm : m ≠ 0) {f g : ℕ → ℕ}
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hndvd : ∀ n : ℕ, ¬ m ∣ n → 1 ≤ n → f n = f (n - 1))
    (hmul : ∀ k : ℕ, 1 ≤ k → f (m * k) = f (m * k - 1) + g k) :
    (1 - PowerSeries.X) * PowerSeries.mk (fun n ↦ (f n : ℤ)) =
      PowerSeries.expand m hm (PowerSeries.mk fun n ↦ (g n : ℤ)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  ext (_ | n)
  · simp [hf0, hg0]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk
      have hn_eq : n = m * k - 1 := by omega
      rw [PowerSeries.coeff_mk, hk, Nat.mul_div_cancel_left k hm0, hn_eq, hmul k hk1]
      push_cast; ring
    · have hfn : f (n + 1) = f n := by simpa using hndvd (n + 1) hdvd (Nat.le_add_left 1 n)
      simp [hfn]

private lemma eq_invOneSubPow_one_mul_of_one_sub_X_mul {F G : ℤ⟦X⟧}
    (h : (1 - PowerSeries.X) * F = G) :
    F = (PowerSeries.invOneSubPow ℤ 1).val * G := by
  have hinv : (PowerSeries.invOneSubPow ℤ 1).val * (1 - PowerSeries.X) = 1 := by
    have h1 := (PowerSeries.invOneSubPow ℤ 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h1
  calc
    F = 1 * F := (one_mul F).symm
    _ = ((PowerSeries.invOneSubPow ℤ 1).val * (1 - PowerSeries.X)) * F := by rw [hinv]
    _ = (PowerSeries.invOneSubPow ℤ 1).val * G := by rw [mul_assoc, h]

/-- For an admissible $M$-sequence, $(1 - X) F_M(X) = F_{M'}(X^{m_1})$, where
$M' = (1, m_2, m_3, \dots)$. -/
theorem one_sub_X_mul_maryGenSeries {M : ℕ → ℕ} (hM : IsMarySeq M) :
    (1 - PowerSeries.X) * maryGenSeries M =
      PowerSeries.expand (M 1) (hM.ne_zero 1) (maryGenSeries (maryShift M 1)) :=
  one_sub_X_mul_mk_of_step (hM.ne_zero 1) (maryPartitionCount_zero M)
    (maryPartitionCount_zero _)
    (fun _ hnd hn ↦ maryPartitionCount_eq_sub_one_of_not_dvd hM hnd hn)
    (fun _ hk ↦ maryPartitionCount_mul_eq_add hM hk)

/-- Shift factorization of the $M$-ary partition generating series:
$F_M(X) = (1 - X)^{-1} F_{M'}(X^{m_1})$. -/
theorem maryGenSeries_eq_invOneSubPow_mul_expand {M : ℕ → ℕ} (hM : IsMarySeq M) :
    maryGenSeries M =
      (PowerSeries.invOneSubPow ℤ 1).val *
        PowerSeries.expand (M 1) (hM.ne_zero 1) (maryGenSeries (maryShift M 1)) :=
  eq_invOneSubPow_one_mul_of_one_sub_X_mul (one_sub_X_mul_maryGenSeries hM)

/-- Generating-series form of the difference identity for $(p_M(m_1 (n - 1)))_{n \ge 1}$:
$$(1 - X) \sum_{n=1}^\infty p_M(m_1 (n - 1)) X^n = X F_{M'}(X).$$ -/
theorem one_sub_X_mul_mk_maryPartitionCount_mul_sub_one {M : ℕ → ℕ} (hM : IsMarySeq M) :
    (1 - PowerSeries.X) *
        PowerSeries.mk (fun n ↦ if n = 0 then 0 else (maryPartitionCount M (M 1 * (n - 1)) : ℤ)) =
      PowerSeries.X * maryGenSeries (maryShift M 1) := by
  ext (_ | _ | n)
  · simp
  · simp [sub_mul]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_maryGenSeries]
    simpa using natCast_maryPartitionCount_mul_sub hM (Nat.le_add_left 1 n)

/-- Generating-series expression for $\sum_{n=1}^\infty p_M(m_1 n - 1) X^n =
X (1 - X)^{-1} F_{M'}(X)$. -/
theorem mk_maryPartitionCount_mul_sub_one_eq {M : ℕ → ℕ} (hM : IsMarySeq M) :
    PowerSeries.mk (fun n ↦ if n = 0 then 0 else (maryPartitionCount M (M 1 * n - 1) : ℤ)) =
      PowerSeries.X * (PowerSeries.invOneSubPow ℤ 1).val * maryGenSeries (maryShift M 1) := by
  have heq :
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (maryPartitionCount M (M 1 * n - 1) : ℤ)) =
        PowerSeries.mk fun n ↦ if n = 0 then 0 else (maryPartitionCount M (M 1 * (n - 1)) : ℤ) := by
    ext (_ | n)
    · simp
    · simp [maryPartitionCount_mul_sub_one hM (Nat.le_add_left 1 n)]
  rw [heq, eq_invOneSubPow_one_mul_of_one_sub_X_mul
    (one_sub_X_mul_mk_maryPartitionCount_mul_sub_one hM)]
  ring

/-- When $m_0 = 1$, the $0$-truncated generating series is $F_{M, 0}(X) = (1 - X)^{-1}$. -/
theorem finiteMaryGenSeries_zero {M : ℕ → ℕ} (h0 : M 0 = 1) :
    finiteMaryGenSeries M 0 = (PowerSeries.invOneSubPow ℤ 1).val := by
  ext n
  rw [coeff_finiteMaryGenSeries, finiteMaryPartitionCount_zero_len h0,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  simp

/-- Truncated shift relation: for an $(L + 1)$-truncated admissible $M$-sequence,
$(1 - X) F_{M, L+1}(X) = F_{M', L}(X^{m_1})$. -/
theorem one_sub_X_mul_finiteMaryGenSeries_succ {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq (L + 1) M) :
    (1 - PowerSeries.X) * finiteMaryGenSeries M (L + 1) =
      PowerSeries.expand (M 1) (hM.ne_zero (Nat.le_add_left 1 L))
        (finiteMaryGenSeries (maryShift M 1) L) :=
  one_sub_X_mul_mk_of_step (hM.ne_zero (Nat.le_add_left 1 L))
    (finiteMaryPartitionCount_zero M (L + 1))
    (finiteMaryPartitionCount_zero _ L)
    (fun _ hnd hn ↦ finiteMaryPartitionCount_succ_eq_sub_one_of_not_dvd hM hnd hn)
    (fun _ hk ↦ finiteMaryPartitionCount_succ_mul_eq_add hM hk)

/-- Truncated generating-series factorization: for an $(L + 1)$-truncated admissible $M$-sequence,
$F_{M, L+1}(X) = (1 - X)^{-1} F_{M', L}(X^{m_1})$. -/
theorem finiteMaryGenSeries_succ {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq (L + 1) M) :
    finiteMaryGenSeries M (L + 1) =
      (PowerSeries.invOneSubPow ℤ 1).val *
        PowerSeries.expand (M 1) (hM.ne_zero (Nat.le_add_left 1 L))
          (finiteMaryGenSeries (maryShift M 1) L) :=
  eq_invOneSubPow_one_mul_of_one_sub_X_mul (one_sub_X_mul_finiteMaryGenSeries_succ hM)

/-- Finite product formula for an $L$-truncated admissible $M$-sequence:
$$F_{M, L}(X) = \prod_{j=0}^L \frac{1}{1 - X^{M_j}}.$$ -/
theorem finiteMaryGenSeries_eq_prod_fin {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M) :
    finiteMaryGenSeries M L =
      ∏ j : Fin (L + 1),
        PowerSeries.expand (maryPart M j)
          (maryPart_ne_zero_of_isFiniteMarySeq hM (Fin.is_le j))
          (PowerSeries.invOneSubPow ℤ 1).val := by
  induction L generalizing M with
  | zero =>
    rw [Fin.prod_univ_one]
    have h0 : maryPart M 0 = 1 := maryPart_zero_of_isFiniteMarySeq hM
    simp [finiteMaryGenSeries_zero hM.zero_eq_one, h0]
  | succ L ih =>
    rw [Fin.prod_univ_succ, finiteMaryGenSeries_succ hM, ih hM.maryShift_one, map_prod]
    congr 1
    · have h0 : maryPart M 0 = 1 := maryPart_zero_of_isFiniteMarySeq hM
      simp [h0]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← PowerSeries.expand_mul]
      have heq : M 1 * maryPart (maryShift M 1) j = maryPart M j.succ :=
        (maryPart_succ_eq_mul_maryPart_maryShift_one hM.zero_eq_one j).symm
      simp only [heq]

/-- Finite product formula over `Finset.range (L + 1)` for an infinite admissible $M$-sequence:
$$F_{M, L}(X) = \prod_{j=0}^L \frac{1}{1 - X^{M_j}}.$$ -/
theorem finiteMaryGenSeries_eq_prod {M : ℕ → ℕ} (hM : IsMarySeq M) (L : ℕ) :
    finiteMaryGenSeries M L =
      ∏ j ∈ range (L + 1),
        PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
          (PowerSeries.invOneSubPow ℤ 1).val := by
  rw [finiteMaryGenSeries_eq_prod_fin (hM.isFiniteMarySeq L), ← Fin.prod_univ_eq_prod_range]

end GeneratingSeries

section InfiniteProduct

open scoped PowerSeries.WithPiTopology

/-- In the coefficientwise product topology on $\mathbb{Z}\llbracket X \rrbracket$, the Euler-type
infinite product $\prod_{j=0}^\infty (1 - X^{M_j})^{-1}$ converges to the $M$-ary partition
generating series $F_M(X)$. -/
theorem hasProd_maryGenSeries {M : ℕ → ℕ} (hM : IsMarySeq M) :
    HasProd
      (fun j ↦
        PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
          (PowerSeries.invOneSubPow ℤ 1).val)
      (maryGenSeries M) := by
  have hconst : ((PowerSeries.invOneSubPow ℤ 1).val).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun j ↦
      PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
        (PowerSeries.invOneSubPow ℤ 1).val)
    (fun n ↦ range (n + 1))
    (fun n j hj ↦ by
      have hjge : n + 1 ≤ j := not_lt.mp (by simpa using hj)
      have hle : n + 1 ≤ maryPart M j :=
        hjge.trans (Nat.lt_two_pow_self.le.trans (two_pow_le_maryPart_of_isMarySeq hM j))
      have hdvd :
          (PowerSeries.X : ℤ⟦X⟧) ^ maryPart M j ∣
            PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
              (PowerSeries.invOneSubPow ℤ 1).val - 1 := by
        simpa [hconst] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff
          (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
          (PowerSeries.invOneSubPow ℤ 1).val
      exact (pow_dvd_pow PowerSeries.X hle).trans hdvd)
  convert hprod using 1
  ext n
  rw [coeff_maryGenSeries, PowerSeries.coeff_mk, ← finiteMaryGenSeries_eq_prod hM n,
    coeff_finiteMaryGenSeries, finiteMaryPartitionCount_self_eq_maryPartitionCount hM n]

/-- For an admissible $M$-sequence, the factors $(1 - X^{M_j})^{-1}$ are multipliable in the
coefficientwise product topology on $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem multipliable_maryGenSeries {M : ℕ → ℕ} (hM : IsMarySeq M) :
    Multipliable fun j ↦
      PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
        (PowerSeries.invOneSubPow ℤ 1).val :=
  (hasProd_maryGenSeries hM).multipliable

/-- In the coefficientwise product topology on $\mathbb{Z}\llbracket X \rrbracket$, the $M$-ary
partition generating series equals the topological infinite product
$F_M(X) = \prod_{j=0}^\infty (1 - X^{M_j})^{-1}$. -/
theorem maryGenSeries_eq_tprod {M : ℕ → ℕ} (hM : IsMarySeq M) :
    maryGenSeries M =
      ∏' j,
        PowerSeries.expand (maryPart M j) (maryPart_ne_zero_of_isMarySeq hM j)
          (PowerSeries.invOneSubPow ℤ 1).val :=
  (hasProd_maryGenSeries hM).tprod_eq.symm

end InfiniteProduct

/-! ### 4. Fast block-compressed computation and Folsom–Homma–Ryu–Tong counterexamples -/

section ComputationAndCounterexamples

/-- Running prefix sums of a list starting from accumulator `acc`. -/
@[expose] def maryPrefixSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: maryPrefixSumsAux (acc + x) xs

/-- Repeat each element of a list `m` times to form constant blocks of width `m`. -/
@[expose] def maryExpandBlocks (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => List.replicate m x ++ maryExpandBlocks m xs

/-- Fuel-bounded divide-and-conquer sum of the first `len` elements of `xs`, keeping kernel
`Nat.add` expression depth logarithmic in `len` whenever `len ≤ 2 ^ fuel`. -/
@[expose] def maryTakeTreeSum : ℕ → ℕ → List ℕ → ℕ
  | _, 0, _ => 0
  | _, _, [] => 0
  | _, 1, x :: _ => x
  | 0, n + 2, xs => (xs.take (n + 2)).sum
  | fuel + 1, n + 2, xs =>
    let h := (n + 2) / 2
    maryTakeTreeSum fuel h xs + maryTakeTreeSum fuel (n + 2 - h) (xs.drop h)

/-- Computable block-compressed table returning `[p_{M, L}(0), p_{M, L}(1), ..., p_{M, L}(N)]`
when `IsFiniteMarySeq L M` holds. -/
@[expose] def finiteMaryCountTable (M : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, N => List.replicate (N + 1) 1
  | L + 1, N =>
    (maryExpandBlocks (M 1)
      (maryPrefixSumsAux 0 (finiteMaryCountTable (maryShift M 1) L (N / M 1)))).take (N + 1)

/-- Fast computable evaluation of the $L$-truncated $M$-ary partition count $p_{M, L}(n)$ via
iterated block compression. -/
@[expose] def finiteMaryPartitionCountCompute (M : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | L + 1, n =>
    let q := n / M 1
    maryTakeTreeSum 20 (q + 1) (finiteMaryCountTable (maryShift M 1) L q)

private lemma maryTakeTreeSum_eq_sum_take :
    ∀ (fuel len : ℕ) (xs : List ℕ), maryTakeTreeSum fuel len xs = (xs.take len).sum
  | _, 0, _ => by simp [maryTakeTreeSum]
  | _, 1, [] => by simp [maryTakeTreeSum]
  | _, 1, _ :: _ => by simp [maryTakeTreeSum]
  | 0, _ + 2, [] => by simp [maryTakeTreeSum]
  | 0, _ + 2, _ :: _ => rfl
  | _ + 1, _ + 2, [] => by simp [maryTakeTreeSum]
  | fuel + 1, n + 2, x :: xs => by
    simp only [maryTakeTreeSum]
    set h := (n + 2) / 2
    rw [maryTakeTreeSum_eq_sum_take fuel h, maryTakeTreeSum_eq_sum_take fuel (n + 2 - h),
      ← List.sum_append, ← List.take_add, Nat.add_sub_of_le (by omega)]

private lemma maryPrefixSumsAux_map_range' {G g : ℕ → ℕ}
    (hstep : ∀ k : ℕ, G (k + 1) = G k + g (k + 1)) :
    ∀ (k s acc : ℕ), acc + g s = G s →
      maryPrefixSumsAux acc ((List.range' s k).map g) = (List.range' s k).map G
  | 0, _, _, _ => rfl
  | k + 1, s, acc, hacc => by
    simp only [List.range'_succ, List.map_cons, maryPrefixSumsAux, hacc]
    rw [maryPrefixSumsAux_map_range' hstep k (s + 1) (G s) (hstep s).symm]

private lemma replicate_eq_map_range'_of_const {F G : ℕ → ℕ} {m : ℕ}
    (hblock : ∀ k r : ℕ, r < m → F (m * k + r) = G k) (s : ℕ) :
    List.replicate m (G s) = (List.range' (m * s) m).map F := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_replicate] at hi1
    simp [hblock s i hi1]

private lemma maryExpandBlocks_map_range' {F G : ℕ → ℕ} {m : ℕ}
    (hblock : ∀ k r : ℕ, r < m → F (m * k + r) = G k) :
    ∀ (k s : ℕ),
      maryExpandBlocks m ((List.range' s k).map G) = (List.range' (m * s) (m * k)).map F
  | 0, s => by simp [maryExpandBlocks]
  | k + 1, s => by
    simp only [List.range'_succ, List.map_cons, maryExpandBlocks]
    rw [replicate_eq_map_range'_of_const hblock s, maryExpandBlocks_map_range' hblock k (s + 1),
      ← List.map_append]
    have h1 : m * (s + 1) = m * s + 1 * m := by ring
    have h2 : m * (k + 1) = m + m * k := by ring
    rw [h1, h2, List.range'_append]

private lemma sum_map_range_succ_of_step {G g : ℕ → ℕ} (h0 : G 0 = g 0)
    (hstep : ∀ k : ℕ, G (k + 1) = G k + g (k + 1)) (q : ℕ) :
    ((List.range (q + 1)).map g).sum = G q := by
  induction q with
  | zero => simp [h0]
  | succ q ih => rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, hstep q]

/-- The block-compressed table `finiteMaryCountTable M L N` equals
`[p_{M, L}(0), ..., p_{M, L}(N)]` for every $L$-truncated admissible $M$-sequence. -/
theorem finiteMaryCountTable_eq_map_range {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M) (N : ℕ) :
    finiteMaryCountTable M L N = (List.range (N + 1)).map (finiteMaryPartitionCount M L) := by
  induction L generalizing M N with
  | zero =>
    apply List.ext_getElem
    · simp [finiteMaryCountTable]
    · intro i hi1 hi2
      simp [finiteMaryCountTable, finiteMaryPartitionCount_zero_len hM.zero_eq_one]
  | succ L ih =>
    have hm1 : 2 ≤ M 1 := hM.two_le (le_refl 1) (Nat.le_add_left 1 L)
    have hm0 : 0 < M 1 := by omega
    rw [finiteMaryCountTable, ih hM.maryShift_one (N / M 1), List.range_eq_range']
    let G : ℕ → ℕ := fun k ↦ finiteMaryPartitionCount M (L + 1) (M 1 * k)
    let g : ℕ → ℕ := finiteMaryPartitionCount (maryShift M 1) L
    have hG0 : 0 + g 0 = G 0 := by simp [G, g]
    have hGstep : ∀ k : ℕ, G (k + 1) = G k + g (k + 1) := fun k ↦ by
      simpa [G, g] using
        finiteMaryPartitionCount_succ_mul_eq_mul_sub_one_add hM (Nat.le_add_left 1 k)
    have hblock : ∀ k r : ℕ, r < M 1 →
        finiteMaryPartitionCount M (L + 1) (M 1 * k + r) = G k :=
      fun k r hr ↦ finiteMaryPartitionCount_succ_mul_add_of_lt hM k hr
    rw [maryPrefixSumsAux_map_range' hGstep (N / M 1 + 1) 0 0 hG0,
      maryExpandBlocks_map_range' hblock (N / M 1 + 1) 0, Nat.mul_zero, ← List.range_eq_range',
      ← List.map_take, List.take_range]
    have hle : N + 1 ≤ M 1 * (N / M 1 + 1) := by
      have hlt : N < M 1 * (N / M 1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have hdiv := Nat.div_add_mod N (M 1)
        have hmod := Nat.mod_lt N hm0
        omega
      omega
    rw [Nat.min_eq_left hle]

/-- The fast block-compressed algorithm computes the exact $L$-truncated $M$-ary partition count
$p_{M, L}(n)$. -/
theorem finiteMaryPartitionCountCompute_eq {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M)
    (n : ℕ) :
    finiteMaryPartitionCountCompute M L n = finiteMaryPartitionCount M L n := by
  cases L with
  | zero => simp [finiteMaryPartitionCountCompute, finiteMaryPartitionCount_zero_len hM.zero_eq_one]
  | succ L =>
    have hm1 : 2 ≤ M 1 := hM.two_le (le_refl 1) (Nat.le_add_left 1 L)
    have hm0 : 0 < M 1 := by omega
    rw [finiteMaryPartitionCountCompute, maryTakeTreeSum_eq_sum_take,
      finiteMaryCountTable_eq_map_range hM.maryShift_one, ← List.map_take, List.take_range,
      Nat.min_self]
    let G : ℕ → ℕ := fun k ↦ finiteMaryPartitionCount M (L + 1) (M 1 * k)
    let g : ℕ → ℕ := finiteMaryPartitionCount (maryShift M 1) L
    have hG0 : G 0 = g 0 := by simp [G, g]
    have hGstep : ∀ k : ℕ, G (k + 1) = G k + g (k + 1) := fun k ↦ by
      simpa [G, g] using
        finiteMaryPartitionCount_succ_mul_eq_mul_sub_one_add hM (Nat.le_add_left 1 k)
    rw [sum_map_range_succ_of_step hG0 hGstep (n / M 1)]
    change finiteMaryPartitionCount M (L + 1) (M 1 * (n / M 1)) =
      finiteMaryPartitionCount M (L + 1) n
    conv_rhs => rw [← Nat.div_add_mod n (M 1)]
    exact (finiteMaryPartitionCount_succ_mul_add_of_lt hM (n / M 1) (Nat.mod_lt n hm0)).symm

/-- Whenever $M$ is an admissible $M$-sequence and $n < M_{L+1}$, `finiteMaryPartitionCountCompute`
computes the infinite $M$-ary partition count $p_M(n)$. -/
theorem maryPartitionCount_eq_compute_of_lt {M : ℕ → ℕ} (hM : IsMarySeq M)
    {L n : ℕ} (hn : n < maryPart M (L + 1)) :
    maryPartitionCount M n = finiteMaryPartitionCountCompute M L n := by
  rw [← finiteMaryPartitionCount_eq_maryPartitionCount_of_lt hM hn,
    finiteMaryPartitionCountCompute_eq (hM.isFiniteMarySeq L)]

/-- Benchmark evaluation of the binary partition count $b_2(5) = 4$, corresponding to the four
binary partitions $5 = 1+1+1+1+1 = 1+1+1+2 = 1+2+2 = 1+4$. -/
theorem mAryPartitionCount_two_five : mAryPartitionCount 2 5 = 4 := by
  have h2 : IsMarySeq (constMarySeq 2) := isMarySeq_constMarySeq (le_refl 2)
  rw [mAryPartitionCount_def, maryPartitionCount_eq_compute_of_lt h2 (L := 2) (by simp)]
  rfl

/-- The Folsom–Homma–Ryu–Tong reduced multiplier $\mu_j := m_j / \gcd(m_j, j\#)$, where $j\#$ is
`Mathlib`'s `primorial j`. -/
@[expose] def folsomMu (M : ℕ → ℕ) (j : ℕ) : ℕ :=
  M j / Nat.gcd (M j) (primorial j)

theorem folsomMu_def (M : ℕ → ℕ) (j : ℕ) :
    folsomMu M j = M j / Nat.gcd (M j) (primorial j) := rfl

/-- The $M$-ary digit sum $\sigma := \sum_{j=1}^{r-1} \varepsilon_j M_j$. -/
@[expose] def maryDigitSum (M : ℕ → ℕ) (r : ℕ) (ε : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Icc 1 (r - 1), ε j * maryPart M j

theorem maryDigitSum_def (M : ℕ → ℕ) (r : ℕ) (ε : ℕ → ℕ) :
    maryDigitSum M r ε = ∑ j ∈ Icc 1 (r - 1), ε j * maryPart M j := rfl

@[simp]
theorem maryDigitSum_zero_right (M : ℕ → ℕ) (r : ℕ) :
    maryDigitSum M r 0 = 0 := by
  simp [maryDigitSum]

/-- When $r \le 1$, the digit sum $\sigma = \sum_{j=1}^{r-1} \varepsilon_j M_j$ is empty and
hence $0$. -/
theorem maryDigitSum_eq_zero_of_le_one (M : ℕ → ℕ) {r : ℕ} (hr : r ≤ 1) (ε : ℕ → ℕ) :
    maryDigitSum M r ε = 0 := by
  have hsub : r - 1 = 0 := by omega
  rw [maryDigitSum_def, hsub]
  simp

/-- The factorial-partition denominator $D_r := \prod_{p \le r - 2} p^{\lfloor (r - 2) / p \rfloor}$
from the Folsom–Homma–Ryu–Tong factorial partition conjecture. -/
@[expose] def folsomFactorialDenom (r : ℕ) : ℕ :=
  ((Icc 1 (r - 2)).filter Nat.Prime).prod fun p ↦ p ^ ((r - 2) / p)

theorem folsomFactorialDenom_def (r : ℕ) :
    folsomFactorialDenom r =
      ((Icc 1 (r - 2)).filter Nat.Prime).prod fun p ↦ p ^ ((r - 2) / p) := rfl

/-- At $r = 5$, $D_5 = 2^{\lfloor 3/2 \rfloor} \cdot 3^{\lfloor 3/3 \rfloor} = 6$. -/
theorem folsomFactorialDenom_five : folsomFactorialDenom 5 = 6 := by decide

/-- Exact value of the factorial partition count at $5! \cdot 2 - 2 - 4! = 214$:
$p_{(1, 2, 3, \dots)}(214) = 7890$. -/
theorem maryPartitionCount_factorialMarySeq_two_hundred_fourteen :
    maryPartitionCount factorialMarySeq 214 = 7890 := by
  have hlt : 214 < maryPart factorialMarySeq (4 + 1) := by decide
  rw [maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt]
  rfl

private lemma maryExpandBlocks_length (m : ℕ) (xs : List ℕ) :
    (maryExpandBlocks m xs).length = m * xs.length := by
  induction xs with
  | nil => simp [maryExpandBlocks]
  | cons _ _ ih =>
    simp only [maryExpandBlocks, List.length_append, List.length_replicate, List.length_cons, ih]
    ring

private lemma maryTakeTreeSum_maryExpandBlocks_take (m : ℕ) (xs : List ℕ) :
    maryTakeTreeSum 20 (m * xs.length) ((maryExpandBlocks m xs).take (m * xs.length)) =
      m * xs.sum := by
  have hsum : (maryExpandBlocks m xs).sum = m * xs.sum := by
    induction xs with
    | nil => simp [maryExpandBlocks]
    | cons _ _ ih =>
      simp only [maryExpandBlocks, List.sum_append, List.sum_replicate, smul_eq_mul,
        List.sum_cons, ih]
      ring
  rw [maryTakeTreeSum_eq_sum_take, ← maryExpandBlocks_length, List.take_length, List.take_length,
    hsum]

private lemma sum_maryPrefixSumsAux_append (acc : ℕ) (xs ys : List ℕ) :
    (maryPrefixSumsAux acc (xs ++ ys)).sum =
      (maryPrefixSumsAux acc xs).sum + (maryPrefixSumsAux (acc + xs.sum) ys).sum := by
  induction xs generalizing acc with
  | nil => simp [maryPrefixSumsAux]
  | cons _ _ ih =>
    simp only [List.cons_append, maryPrefixSumsAux, List.sum_cons, ih, Nat.add_assoc]

private def prefixSumExpand4 (acc : ℕ) : List ℕ → ℕ
  | [] => 0
  | z :: zs => 4 * acc + 10 * z + prefixSumExpand4 (acc + 4 * z) zs

private lemma sum_maryPrefixSumsAux_maryExpandBlocks4 (acc : ℕ) (zs : List ℕ) :
    (maryPrefixSumsAux acc (maryExpandBlocks 4 zs)).sum = prefixSumExpand4 acc zs := by
  induction zs generalizing acc with
  | nil => rfl
  | cons z zs ih =>
    change (maryPrefixSumsAux acc ([z, z, z, z] ++ maryExpandBlocks 4 zs)).sum = _
    rw [sum_maryPrefixSumsAux_append, show [z, z, z, z].sum = 4 * z by simp; ring, ih,
      prefixSumExpand4]
    simp only [maryPrefixSumsAux, List.sum_cons, List.sum_nil]
    ring

/-- Counterexample to the Folsom–Homma–Ryu–Tong factorial partition supercongruence: for
$M = (1, 2, 3, \dots)$ and every $n \in \{2, 6, 8, 10, 12, 16\}$,
$$p_M(5! n - 2 - 4!) \equiv 10 \pmod{5! / D_5}.$$ -/
theorem maryPartitionCount_factorialMarySeq_counterexample :
    ∀ n ∈ ({2, 6, 8, 10, 12, 16} : Finset ℕ),
      maryPartitionCount factorialMarySeq (120 * n - 2 - 24) %
        (120 / folsomFactorialDenom 5) = 10 := by
  have hpart : maryPart factorialMarySeq (5 + 1) = 5040 := by decide
  intro n hn
  have hlt : 120 * n - 2 - 24 < maryPart factorialMarySeq (5 + 1) := by
    rw [hpart]; fin_cases hn <;> decide
  rw [maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt,
    folsomFactorialDenom_five]
  have hp : ∀ a (l : List ℕ), (maryPrefixSumsAux a l).length = l.length := fun a l ↦ by
    induction l generalizing a <;> simp [maryPrefixSumsAux, *]
  have hq3 : (120 * n - 2 - 24) / 2 + 1 = 3 * ((120 * n - 2 - 24) / 2 / 3 + 1) := by
    fin_cases hn <;> decide
  have hq4 : (120 * n - 2 - 24) / 2 / 3 + 1 = 4 * ((120 * n - 2 - 24) / 2 / 3 / 4 + 1) := by
    fin_cases hn <;> decide
  have hlen4 : (maryPrefixSumsAux 0 (finiteMaryCountTable (maryShift factorialMarySeq 3) 2
      ((120 * n - 2 - 24) / 2 / 3 / 4))).length = (120 * n - 2 - 24) / 2 / 3 / 4 + 1 := by
    rw [hp, finiteMaryCountTable_eq_map_range
      ((isMarySeq_factorialMarySeq.maryShift 3).isFiniteMarySeq 2), List.length_map,
      List.length_range]
  have hstep2 : finiteMaryCountTable (maryShift factorialMarySeq 2) 3 ((120 * n - 2 - 24) / 2 / 3) =
      maryExpandBlocks 4 (maryPrefixSumsAux 0 (finiteMaryCountTable (maryShift factorialMarySeq 3) 2
        ((120 * n - 2 - 24) / 2 / 3 / 4))) := by
    have h2 : (maryExpandBlocks 4 (maryPrefixSumsAux 0 (finiteMaryCountTable
        (maryShift (maryShift factorialMarySeq 2) 1) 2 ((120 * n - 2 - 24) / 2 / 3 / 4)))).take
        ((120 * n - 2 - 24) / 2 / 3 + 1) =
        finiteMaryCountTable (maryShift factorialMarySeq 2) 3 ((120 * n - 2 - 24) / 2 / 3) := rfl
    rw [← h2, maryShift_maryShift, hq4, ← hlen4, ← maryExpandBlocks_length, List.take_length]
  have hlen3 : (maryPrefixSumsAux 0 (finiteMaryCountTable (maryShift factorialMarySeq 2) 3
      ((120 * n - 2 - 24) / 2 / 3))).length = (120 * n - 2 - 24) / 2 / 3 + 1 := by
    rw [hstep2, hp, maryExpandBlocks_length, hlen4, ← hq4]
  have hstep1 : finiteMaryPartitionCountCompute factorialMarySeq 5 (120 * n - 2 - 24) =
      maryTakeTreeSum 20 ((120 * n - 2 - 24) / 2 + 1) ((maryExpandBlocks 3 (maryPrefixSumsAux 0
        (finiteMaryCountTable (maryShift factorialMarySeq 2) 3
          ((120 * n - 2 - 24) / 2 / 3)))).take ((120 * n - 2 - 24) / 2 + 1)) := by
    change maryTakeTreeSum 20 ((120 * n - 2 - 24) / 2 + 1) ((maryExpandBlocks 3 (maryPrefixSumsAux 0
      (finiteMaryCountTable (maryShift (maryShift factorialMarySeq 1) 1) 3
        ((120 * n - 2 - 24) / 2 / 3)))).take ((120 * n - 2 - 24) / 2 + 1)) = _
    rw [maryShift_maryShift]
  rw [hstep1, hq3, ← hlen3, maryTakeTreeSum_maryExpandBlocks_take, hstep2,
    sum_maryPrefixSumsAux_maryExpandBlocks4]
  fin_cases hn <;> decide

/-- Disproof of the general Folsom–Homma–Ryu–Tong $M$-ary partition supercongruence conjecture
(evaluated on positive arguments $m_1 \cdots m_r n - \sigma - m_1 - c \ge 1$): for the admissible
factorial sequence $M = (1, 2, 3, \dots)$ with $r = 4$, $\varepsilon = (0, 0, 1)$, $n = 2$, and
$c = 0$, the argument $5! \cdot 2 - 4! - 2 = 214$ has $p_M(214) = 7890$, which is not divisible by
$\mu_1 \mu_2 \mu_3 \mu_4 = 60$. -/
theorem not_folsom_mary_conjecture :
    ¬ ∀ (M : ℕ → ℕ), IsMarySeq M → ∀ (r : ℕ), 1 ≤ r →
      ∀ (ε : ℕ → ℕ), (∀ j : ℕ, ε j ≤ 1) →
      ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ), c ≤ M 1 - 1 →
      maryDigitSum M r ε + M 1 + c < (∏ j ∈ Icc 1 r, M j) * n →
      (∏ j ∈ Icc 1 r, folsomMu M j) ∣
        maryPartitionCount M ((∏ j ∈ Icc 1 r, M j) * n - maryDigitSum M r ε - M 1 - c) := by
  intro h
  let ε : ℕ → ℕ := fun j ↦ if j = 3 then 1 else 0
  have hε : ∀ j : ℕ, ε j ≤ 1 := fun j ↦ by dsimp [ε]; split_ifs <;> omega
  have hprod : ∏ j ∈ Icc 1 4, factorialMarySeq j = 120 := by decide
  have hsig : maryDigitSum factorialMarySeq 4 ε = 24 := by decide
  have hmu : ∏ j ∈ Icc 1 4, folsomMu factorialMarySeq j = 60 := by decide
  have hdvd := h factorialMarySeq isMarySeq_factorialMarySeq 4 (by omega) ε hε 2 (by omega) 0
    (by decide) (by rw [hprod, hsig]; decide)
  rw [hprod, hsig, hmu, show 120 * 2 - 24 - factorialMarySeq 1 - 0 = 214 by rfl,
    maryPartitionCount_factorialMarySeq_two_hundred_fourteen] at hdvd
  exact absurd hdvd (by decide)

/-- Disproof of the Folsom–Homma–Ryu–Tong factorial partition supercongruence conjecture
(evaluated on positive arguments $r! n - \sigma - c \ge 1$): at $r = 5$, $\sigma = 4! = 24$,
$n = 2$, and $c = 2$, $p_M(5! \cdot 2 - 4! - 2) = 7890$ is not divisible by $5! / D_5 = 20$. -/
theorem not_folsom_factorial_conjecture :
    ¬ ∀ (r : ℕ), 1 ≤ r →
      ∀ (ε : ℕ → ℕ), (∀ j : ℕ, ε j ≤ 1) →
      ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ), c ∈ ({1, 2} : Finset ℕ) →
      maryDigitSum factorialMarySeq (r - 1) ε + c < r.factorial * n →
      (r.factorial / folsomFactorialDenom r) ∣
        maryPartitionCount factorialMarySeq
          (r.factorial * n - maryDigitSum factorialMarySeq (r - 1) ε - c) := by
  intro h
  let ε : ℕ → ℕ := fun j ↦ if j = 3 then 1 else 0
  have hε : ∀ j : ℕ, ε j ≤ 1 := fun j ↦ by dsimp [ε]; split_ifs <;> omega
  have h5 : (5 : ℕ).factorial = 120 := by decide
  have hsig : maryDigitSum factorialMarySeq (5 - 1) ε = 24 := by decide
  have hdvd := h 5 (by omega) ε hε 2 (by omega) 2 (by simp) (by rw [h5, hsig]; decide)
  rw [h5, hsig, folsomFactorialDenom_five, show 120 * 2 - 24 - 2 = 214 by rfl,
    maryPartitionCount_factorialMarySeq_two_hundred_fourteen] at hdvd
  exact absurd hdvd (by decide)

/-- Disproof of the Folsom–Homma–Ryu–Tong factorial partition supercongruence conjecture under
the $r$-indexed digit sum $\sigma = \sum_{j=1}^{r-1} \varepsilon_j M_j$
(`maryDigitSum factorialMarySeq r ε`): at $r = 5$, $\sigma = 4! = 24$, $n = 2$, and $c = 2$,
$p_M(5! \cdot 2 - 4! - 2) = 7890$ is not divisible by $5! / D_5 = 20$. -/
theorem not_folsom_factorial_conjecture_sigma :
    ¬ ∀ (r : ℕ), 1 ≤ r →
      ∀ (ε : ℕ → ℕ), (∀ j : ℕ, ε j ≤ 1) →
      ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ), c ∈ ({1, 2} : Finset ℕ) →
      maryDigitSum factorialMarySeq r ε + c < r.factorial * n →
      (r.factorial / folsomFactorialDenom r) ∣
        maryPartitionCount factorialMarySeq
          (r.factorial * n - maryDigitSum factorialMarySeq r ε - c) := by
  intro h
  let ε : ℕ → ℕ := fun j ↦ if j = 3 then 1 else 0
  have hε : ∀ j : ℕ, ε j ≤ 1 := fun j ↦ by dsimp [ε]; split_ifs <;> omega
  have h5 : (5 : ℕ).factorial = 120 := by decide
  have hsig : maryDigitSum factorialMarySeq 5 ε = 24 := by decide
  have hdvd := h 5 (by omega) ε hε 2 (by omega) 2 (by simp) (by rw [h5, hsig]; decide)
  rw [h5, hsig, folsomFactorialDenom_five, show 120 * 2 - 24 - 2 = 214 by rfl,
    maryPartitionCount_factorialMarySeq_two_hundred_fourteen] at hdvd
  exact absurd hdvd (by decide)

end ComputationAndCounterexamples

end Papers.arxiv_2403_04495
