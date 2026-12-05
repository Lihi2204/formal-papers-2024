module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Monic
public import Papers.arxiv_2403_07477.Defs

/-!
# $M$-ary Partition Polynomials: Recurrences, Small Cases, and Degrees

This module formalizes the combinatorial bijection recurrences, small-case evaluation formulas, and
degree/monicity properties of $M$-ary and $m$-ary partition polynomials from Sections 2 and 3 of
Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`).

## Main declarations

- `Papers.«arxiv-2403.07477».maryPartCount_succ_of_not_dvd`,
  `Papers.«arxiv-2403.07477».maryPartCount_succ_mul`,
  `Papers.«arxiv-2403.07477».maryPartCount_mul_add`: coefficient recurrences.
- `Papers.«arxiv-2403.07477».maryPoly_succ_of_not_dvd`,
  `Papers.«arxiv-2403.07477».maryPoly_mul_add`,
  `Papers.«arxiv-2403.07477».maryPoly_mul_add_eq_pow_mul`,
  `Papers.«arxiv-2403.07477».maryPoly_mul`, `Papers.«arxiv-2403.07477».maryPoly_mul_succ`,
  `Papers.«arxiv-2403.07477».maryPoly_of_lt_seq_one`: polynomial recurrences.
- `Papers.«arxiv-2403.07477».maryPoly_small_cases`,
  `Papers.«arxiv-2403.07477».maryPoly_small_cases_mul_sub_one`: small-case $q$-integer formula.
- `Papers.«arxiv-2403.07477».natDegree_maryPoly`, `Papers.«arxiv-2403.07477».degree_maryPoly`,
  `Papers.«arxiv-2403.07477».leadingCoeff_maryPoly`,
  `Papers.«arxiv-2403.07477».monic_maryPoly`, `Papers.«arxiv-2403.07477».maryPoly_ne_zero`:
  degree, monicity, and nonvanishing of $p_M(n, t)$.
- `Papers.«arxiv-2403.07477».mryPoly_*`, `Papers.«arxiv-2403.07477».mryPartCount_*`:
  specializations to constant $m$-ary partition polynomials $p_m(n, t)$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`):

- `\label{RecurRelationsMaryPartitions}`: `maryPoly_succ_of_not_dvd`, `maryPoly_mul_add`,
  `maryPoly_mul_add_eq_pow_mul`, `maryPoly_mul`, `maryPoly_mul_succ`, `maryPoly_of_lt_seq_one`.
- `\label{EquRelationaM}`: `maryPartCount_succ_of_not_dvd`, `maryPartCount_succ_mul`,
  `maryPartCount_mul_add`.
- `\label{ExampleSmallCases}`: `maryPoly_small_cases`, `maryPoly_small_cases_mul_sub_one`.
- `\label{ObsDegree}`: `natDegree_maryPoly`, `degree_maryPoly`, `monic_maryPoly`,
  `leadingCoeff_maryPoly`, `maryPoly_ne_zero`.
- `\label{RecurRelationsmaryPartitions}`: `mryPoly_*` and `mryPartCount_*` recurrences and degrees.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### Combinatorial Bijections and Recurrence Relations -/

private def addOnePart {n : ℕ} (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Nat.one_pos
    · exact p.parts_pos hx'
  parts_sum := by
    rw [Multiset.sum_cons, p.parts_sum, add_comm]

private theorem addOnePart_injective {n : ℕ} : Function.Injective (@addOnePart n) := by
  intro p q h
  have hparts : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp hparts)

private theorem card_maryPartitions_mem_one (M : MarySeq) (j n : ℕ) :
    #{p ∈ maryPartitions M (n + 1) | p.parts.card = j + 1 ∧ 1 ∈ p.parts} =
      maryPartCount M j n := by
  rw [maryPartCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ addOnePart p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def] at hp ⊢
    refine ⟨?_, ?_, Multiset.mem_cons_self 1 p.parts⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact ⟨0, M.prod_zero⟩
      · exact hp.1 x hx'
    · simp [addOnePart, hp.2]
  · intro p _ q _ h
    exact addOnePart_injective h
  · intro p hp
    simp only [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def] at hp
    have hcons : 1 ::ₘ p.parts.erase 1 = p.parts := Multiset.cons_erase hp.2.2
    let q : Nat.Partition n :=
      { parts := p.parts.erase 1
        parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have hsum := congrArg Multiset.sum hcons
          rw [Multiset.sum_cons, p.parts_sum] at hsum
          omega }
    refine ⟨q, ?_, Nat.Partition.ext hcons⟩
    simp only [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def]
    refine ⟨fun x hx ↦ hp.1 x (Multiset.mem_of_mem_erase hx), ?_⟩
    have hcard := congrArg Multiset.card hcons
    rw [Multiset.card_cons, hp.2.1] at hcard
    change (p.parts.erase 1).card = j
    omega

private theorem seq_one_dvd_part_of_not_mem_one {M : MarySeq} {n : ℕ} {p : Nat.Partition n}
    (hp : isMaryPartition M p) (h1 : 1 ∉ p.parts) {x : ℕ} (hx : x ∈ p.parts) :
    M.seq 1 ∣ x := by
  rw [isMaryPartition_def] at hp
  obtain ⟨i, rfl⟩ := hp x hx
  cases i with
  | zero =>
    rw [MarySeq.prod_zero] at hx
    exact absurd hx h1
  | succ k =>
    exact M.seq_one_dvd_prod (Nat.succ_pos k)

private theorem dvd_sum_of_forall_dvd {d : ℕ} {s : Multiset ℕ} (h : ∀ x ∈ s, d ∣ x) :
    d ∣ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact dvd_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private def scaleSeqOne (M : MarySeq) {n : ℕ} (q : Nat.Partition n) :
    Nat.Partition (M.seq 1 * n) where
  parts := q.parts.map (M.seq 1 * ·)
  parts_pos := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact Nat.mul_pos (M.seq_pos 1) (q.parts_pos hx)
  parts_sum := by
    rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]

private theorem scaleSeqOne_injective (M : MarySeq) {n : ℕ} :
    Function.Injective (@scaleSeqOne M n) := by
  intro p q h
  have hparts : p.parts.map (M.seq 1 * ·) = q.parts.map (M.seq 1 * ·) :=
    congrArg Nat.Partition.parts h
  have hinj : Function.Injective (M.seq 1 * ·) := mul_right_injective₀ M.seq_one_ne_zero
  exact Nat.Partition.ext (Multiset.map_injective hinj hparts)

private theorem card_maryPartitions_not_mem_one_of_not_dvd (M : MarySeq) (j : ℕ) {n : ℕ}
    (hndvd : ¬ M.seq 1 ∣ n) :
    #{p ∈ maryPartitions M n | p.parts.card = j ∧ 1 ∉ p.parts} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨_, h1⟩
  rw [mem_maryPartitions_iff] at hp
  have hdvd : M.seq 1 ∣ p.parts.sum :=
    dvd_sum_of_forall_dvd fun x hx ↦ seq_one_dvd_part_of_not_mem_one hp h1 hx
  rw [p.parts_sum] at hdvd
  exact hndvd hdvd

private theorem card_maryPartitions_not_mem_one_mul (M : MarySeq) (j n : ℕ) :
    #{p ∈ maryPartitions M (M.seq 1 * n) | p.parts.card = j ∧ 1 ∉ p.parts} =
      maryPartCount M.tail j n := by
  rw [maryPartCount_def]
  symm
  refine Finset.card_bij (fun q _ ↦ scaleSeqOne M q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def] at hq ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨i, rfl⟩ := hq.1 x hx
      exact ⟨i + 1, M.prod_succ_eq_seq_one_mul_tail_prod i⟩
    · simp [scaleSeqOne, hq.2]
    · intro h1
      obtain ⟨x, hx, hmul⟩ := Multiset.mem_map.mp h1
      have htwo := M.two_le_seq_one
      have hxpos := q.parts_pos hx
      nlinarith
  · intro p _ q _ h
    exact scaleSeqOne_injective M h
  · intro p hp
    simp only [Finset.mem_filter, mem_maryPartitions_iff] at hp
    have hp_mem : ∀ x ∈ p.parts, ∃ i, M.prod i = x := (isMaryPartition_def M p).mp hp.1
    have hmap : (p.parts.map (· / M.seq 1)).map (M.seq 1 * ·) = p.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' p.parts]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      exact Nat.mul_div_cancel' (seq_one_dvd_part_of_not_mem_one hp.1 hp.2.2 hx)
    have hq_mem : ∀ y ∈ p.parts.map (· / M.seq 1), ∃ i, M.tail.prod i = y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨i, rfl⟩ := hp_mem x hx
      cases i with
      | zero =>
        rw [MarySeq.prod_zero] at hx
        exact absurd hx hp.2.2
      | succ k =>
        refine ⟨k, ?_⟩
        rw [M.prod_succ_eq_seq_one_mul_tail_prod, Nat.mul_div_cancel_left _ (M.seq_pos 1)]
    let q : Nat.Partition n :=
      { parts := p.parts.map (· / M.seq 1)
        parts_pos := fun hy ↦ by
          obtain ⟨i, hi⟩ := hq_mem _ hy
          rw [← hi]
          exact M.tail.prod_pos i
        parts_sum := by
          have hsum := congrArg Multiset.sum hmap
          rw [Multiset.sum_map_mul_left, Multiset.map_id', p.parts_sum] at hsum
          exact mul_left_cancel₀ M.seq_one_ne_zero hsum }
    refine ⟨q, ?_, Nat.Partition.ext hmap⟩
    simp only [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def]
    exact ⟨hq_mem, by simp [q, hp.2.1]⟩

private theorem maryPartCount_split_one (M : MarySeq) (j n : ℕ) :
    maryPartCount M j n =
      #{p ∈ maryPartitions M n | p.parts.card = j ∧ 1 ∈ p.parts} +
      #{p ∈ maryPartitions M n | p.parts.card = j ∧ 1 ∉ p.parts} := by
  classical
  rw [maryPartCount_def,
    ← Finset.card_filter_add_card_filter_not (s := {p ∈ maryPartitions M n | p.parts.card = j})
      (p := fun p ↦ 1 ∈ p.parts)]
  congr 1 <;> rw [Finset.filter_filter]

/-- Coefficient recurrence when $m_1 \nmid (n + 1)$:
$a_M(j + 1, n + 1) = a_M(j, n)$. -/
theorem maryPartCount_succ_of_not_dvd (M : MarySeq) (j : ℕ) {n : ℕ}
    (hndvd : ¬ M.seq 1 ∣ n + 1) :
    maryPartCount M (j + 1) (n + 1) = maryPartCount M j n := by
  rw [maryPartCount_split_one, card_maryPartitions_mem_one,
    card_maryPartitions_not_mem_one_of_not_dvd M (j + 1) hndvd, add_zero]

/-- Coefficient recurrence at multiples of $m_1$: for every $n \ge 1$,
$a_M(j + 1, m_1 n) = a_M(j, m_1 n - 1) + a_{M'}(j + 1, n)$. -/
theorem maryPartCount_succ_mul (M : MarySeq) (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    maryPartCount M (j + 1) (M.seq 1 * n) =
      maryPartCount M j (M.seq 1 * n - 1) + maryPartCount M.tail (j + 1) n := by
  have hpos : 1 ≤ M.seq 1 * n := Nat.mul_pos (M.seq_pos 1) hn
  rw [maryPartCount_split_one, card_maryPartitions_not_mem_one_mul]
  congr 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M.seq 1 * n ≠ 0)
  have hsub : M.seq 1 * n - 1 = k := by omega
  rw [hsub, hk]
  exact card_maryPartitions_mem_one M j k

/-- Polynomial recurrence when $m_1 \nmid (n + 1)$: $p_M(n + 1, t) = t p_M(n, t)$. -/
theorem maryPoly_succ_of_not_dvd (M : MarySeq) {n : ℕ} (hndvd : ¬ M.seq 1 ∣ n + 1) :
    maryPoly M (n + 1) = Polynomial.X * maryPoly M n := by
  ext j
  cases j with
  | zero =>
    simp [maryPartCount_zero_of_pos M (Nat.succ_pos n)]
  | succ j =>
    rw [coeff_maryPoly, Polynomial.coeff_X_mul, coeff_maryPoly,
      maryPartCount_succ_of_not_dvd M j hndvd]

/-- Polynomial recurrence for non-multiples of $m_1$: for $1 \le j < m_1$,
$p_M(m_1 n + j, t) = t p_M(m_1 n + j - 1, t)$. -/
theorem maryPoly_mul_add (M : MarySeq) (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < M.seq 1) :
    maryPoly M (M.seq 1 * n + j) = Polynomial.X * maryPoly M (M.seq 1 * n + j - 1) := by
  have hndvd : ¬ M.seq 1 ∣ M.seq 1 * n + j := by
    rw [Nat.dvd_add_right (dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt hj1 hj2
  have heq : M.seq 1 * n + j - 1 + 1 = M.seq 1 * n + j := by omega
  have hrec := maryPoly_succ_of_not_dvd M (n := M.seq 1 * n + j - 1) (by rwa [heq])
  rwa [heq] at hrec

/-- Iterated polynomial recurrence for remainders $j < m_1$:
$p_M(m_1 n + j, t) = t^j p_M(m_1 n, t)$. -/
theorem maryPoly_mul_add_eq_pow_mul (M : MarySeq) (n : ℕ) {j : ℕ} (hj : j < M.seq 1) :
    maryPoly M (M.seq 1 * n + j) = Polynomial.X ^ j * maryPoly M (M.seq 1 * n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [maryPoly_mul_add M n (Nat.succ_pos j) hj]
    have hsub : M.seq 1 * n + (j + 1) - 1 = M.seq 1 * n + j := by omega
    rw [hsub, ih (by omega), ← mul_assoc, ← pow_succ']

/-- Polynomial recurrence at multiples of $m_1$: for every $n \ge 1$,
$p_M(m_1 n, t) = t p_M(m_1 n - 1, t) + p_{M'}(n, t)$. -/
theorem maryPoly_mul (M : MarySeq) {n : ℕ} (hn : 1 ≤ n) :
    maryPoly M (M.seq 1 * n) =
      Polynomial.X * maryPoly M (M.seq 1 * n - 1) + maryPoly M.tail n := by
  ext j
  cases j with
  | zero =>
    have hpos : 0 < M.seq 1 * n := Nat.mul_pos (M.seq_pos 1) hn
    simp [maryPartCount_zero_of_pos M hpos, maryPartCount_zero_of_pos M.tail hn]
  | succ j =>
    rw [coeff_maryPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_maryPoly,
      coeff_maryPoly, maryPartCount_succ_mul M j hn, Nat.cast_add]

/-- Two-step polynomial recurrence at consecutive multiples of $m_1$:
$p_M(m_1 (n + 1), t) = t^{m_1} p_M(m_1 n, t) + p_{M'}(n + 1, t)$. -/
theorem maryPoly_mul_succ (M : MarySeq) (n : ℕ) :
    maryPoly M (M.seq 1 * (n + 1)) =
      Polynomial.X ^ M.seq 1 * maryPoly M (M.seq 1 * n) + maryPoly M.tail (n + 1) := by
  rw [maryPoly_mul M (Nat.succ_pos n)]
  have htwo := M.two_le_seq_one
  have hsub : M.seq 1 * (n + 1) - 1 = M.seq 1 * n + (M.seq 1 - 1) := by
    rw [Nat.mul_succ]
    omega
  rw [hsub, maryPoly_mul_add_eq_pow_mul M n (by omega), ← mul_assoc, ← pow_succ']
  have hpow : M.seq 1 - 1 + 1 = M.seq 1 := by omega
  rw [hpow]

/-- For every $k < m_1$, $p_M(k, t) = t^k$. -/
theorem maryPoly_of_lt_seq_one (M : MarySeq) {k : ℕ} (hk : k < M.seq 1) :
    maryPoly M k = Polynomial.X ^ k := by
  simpa [maryPoly_zero] using maryPoly_mul_add_eq_pow_mul M 0 hk

/-- Shifting a multiple of $m_1$ by any remainder $r < m_1$ shifts the part count by $r$:
$a_M(j + r, m_1 n + r) = a_M(j, m_1 n)$. -/
theorem maryPartCount_mul_add (M : MarySeq) (j n : ℕ) {r : ℕ} (hr : r < M.seq 1) :
    maryPartCount M (j + r) (M.seq 1 * n + r) = maryPartCount M j (M.seq 1 * n) := by
  have h := congrArg (fun P : Polynomial ℤ ↦ P.coeff (j + r)) (maryPoly_mul_add_eq_pow_mul M n hr)
  rw [coeff_maryPoly, Polynomial.coeff_X_pow_mul, coeff_maryPoly] at h
  exact Int.ofNat.inj h

/-! ### Small-Case Evaluation and Degree Properties -/

private theorem maryPoly_mul_small_case (M : MarySeq) {k : ℕ} (hk : k < M.seq 2) :
    maryPoly M (M.seq 1 * k) =
      Polynomial.X ^ k *
        QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [maryPoly_mul_succ M k, ih (by omega)]
    have hk_tail : k + 1 < M.tail.seq 1 := by simpa using hk
    rw [maryPoly_of_lt_seq_one M.tail hk_tail]
    have h1 : 1 ≤ M.seq 1 := M.seq_pos 1
    have hexp :
        (Polynomial.X : Polynomial ℤ) ^ M.seq 1 * Polynomial.X ^ k =
          Polynomial.X ^ (k + 1) * Polynomial.X ^ (M.seq 1 - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [← mul_assoc, hexp, mul_assoc, add_comm, ← mul_one_add, ← QAnalogue.qInt_succ']

/-- Small-case formula: for $k < m_2$ and $j < m_1$,
$p_M(k m_1 + j, t) = t^{k+j} [k + 1]_{t^{m_1 - 1}}$. -/
theorem maryPoly_small_cases (M : MarySeq) {k j : ℕ} (hk : k < M.seq 2) (hj : j < M.seq 1) :
    maryPoly M (k * M.seq 1 + j) =
      Polynomial.X ^ (k + j) *
        QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (k + 1) := by
  rw [mul_comm k (M.seq 1), maryPoly_mul_add_eq_pow_mul M k hj, maryPoly_mul_small_case M hk,
    ← mul_assoc, ← pow_add, add_comm j k]

/-- Cleared-denominator form of the small-case formula: for $k < m_2$ and $j < m_1$,
$(t^{m_1 - 1} - 1) p_M(k m_1 + j, t) = t^{k+j} (t^{(m_1 - 1)(k + 1)} - 1)$. -/
theorem maryPoly_small_cases_mul_sub_one (M : MarySeq) {k j : ℕ} (hk : k < M.seq 2)
    (hj : j < M.seq 1) :
    (Polynomial.X ^ (M.seq 1 - 1) - 1) * maryPoly M (k * M.seq 1 + j) =
      Polynomial.X ^ (k + j) * (Polynomial.X ^ ((M.seq 1 - 1) * (k + 1)) - 1) := by
  rw [maryPoly_small_cases M hk hj, mul_left_comm, mul_comm (Polynomial.X ^ (M.seq 1 - 1) - 1),
    QAnalogue.qInt_mul_sub_one, ← pow_mul]

/-- Every $M$-ary partition polynomial $p_M(n, t)$ has `natDegree` equal to $n$. -/
@[simp]
theorem natDegree_maryPoly (M : MarySeq) (n : ℕ) : (maryPoly M n).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_maryPoly, maryPartCount_eq_zero_of_lt hj, Nat.cast_zero]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_maryPoly, maryPartCount_self]
    norm_num

/-- The leading coefficient of every $M$-ary partition polynomial $p_M(n, t)$ is $1$. -/
@[simp]
theorem leadingCoeff_maryPoly (M : MarySeq) (n : ℕ) : (maryPoly M n).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_maryPoly, coeff_maryPoly, maryPartCount_self,
    Nat.cast_one]

/-- Every $M$-ary partition polynomial $p_M(n, t)$ is monic. -/
theorem monic_maryPoly (M : MarySeq) (n : ℕ) : (maryPoly M n).Monic :=
  leadingCoeff_maryPoly M n

/-- Every $M$-ary partition polynomial $p_M(n, t)$ is nonzero. -/
theorem maryPoly_ne_zero (M : MarySeq) (n : ℕ) : maryPoly M n ≠ 0 :=
  (monic_maryPoly M n).ne_zero

/-- Every $M$-ary partition polynomial $p_M(n, t)$ has degree $n$. -/
@[simp]
theorem degree_maryPoly (M : MarySeq) (n : ℕ) : (maryPoly M n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (maryPoly_ne_zero M n), natDegree_maryPoly]

/-! ### Specialization to Constant $m$-ary Partition Polynomials -/

/-- Recurrence for $m$-ary partition polynomials when $m \nmid (n + 1)$:
$p_m(n + 1, t) = t p_m(n, t)$. -/
theorem mryPoly_succ_of_not_dvd (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hndvd : ¬ m ∣ n + 1) :
    mryPoly m hm (n + 1) = Polynomial.X * mryPoly m hm n := by
  simpa [mryPoly_def] using maryPoly_succ_of_not_dvd (MarySeq.const m hm) (by simpa using hndvd)

/-- Recurrence for $m$-ary partition polynomials at non-multiples of $m$: for $1 \le j < m$,
$p_m(m n + j, t) = t p_m(m n + j - 1, t)$. -/
theorem mryPoly_mul_add (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < m) :
    mryPoly m hm (m * n + j) = Polynomial.X * mryPoly m hm (m * n + j - 1) := by
  simpa [mryPoly_def] using maryPoly_mul_add (MarySeq.const m hm) n hj1 (by simpa using hj2)

/-- Iterated recurrence for $m$-ary partition polynomials: for $j < m$,
$p_m(m n + j, t) = t^j p_m(m n, t)$. -/
theorem mryPoly_mul_add_eq_pow_mul (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {j : ℕ} (hj : j < m) :
    mryPoly m hm (m * n + j) = Polynomial.X ^ j * mryPoly m hm (m * n) := by
  simpa [mryPoly_def] using maryPoly_mul_add_eq_pow_mul (MarySeq.const m hm) n (by simpa using hj)

/-- Recurrence for $m$-ary partition polynomials at multiples of $m$: for $n \ge 1$,
$p_m(m n, t) = t p_m(m n - 1, t) + p_m(n, t)$. -/
theorem mryPoly_mul (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    mryPoly m hm (m * n) = Polynomial.X * mryPoly m hm (m * n - 1) + mryPoly m hm n := by
  simpa [mryPoly_def] using maryPoly_mul (MarySeq.const m hm) hn

/-- Two-step recurrence for $m$-ary partition polynomials:
$p_m(m (n + 1), t) = t^m p_m(m n, t) + p_m(n + 1, t)$. -/
theorem mryPoly_mul_succ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPoly m hm (m * (n + 1)) =
      Polynomial.X ^ m * mryPoly m hm (m * n) + mryPoly m hm (n + 1) := by
  simpa [mryPoly_def] using maryPoly_mul_succ (MarySeq.const m hm) n

/-- For every $k < m$, $p_m(k, t) = t^k$. -/
theorem mryPoly_of_lt (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    mryPoly m hm k = Polynomial.X ^ k := by
  simpa [mryPoly_def] using maryPoly_of_lt_seq_one (MarySeq.const m hm) (by simpa using hk)

/-- Small-case formula for $m$-ary partition polynomials: for $k < m$ and $j < m$,
$p_m(k m + j, t) = t^{k+j} [k + 1]_{t^{m - 1}}$. -/
theorem mryPoly_small_cases (m : ℕ) (hm : 2 ≤ m) {k j : ℕ} (hk : k < m) (hj : j < m) :
    mryPoly m hm (k * m + j) =
      Polynomial.X ^ (k + j) * QAnalogue.qInt (Polynomial.X ^ (m - 1) : Polynomial ℤ) (k + 1) := by
  simpa [mryPoly_def] using
    maryPoly_small_cases (MarySeq.const m hm) (by simpa using hk) (by simpa using hj)

/-- Every $m$-ary partition polynomial $p_m(n, t)$ has `natDegree` equal to $n$. -/
@[simp]
theorem natDegree_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : (mryPoly m hm n).natDegree = n := by
  rw [mryPoly_def, natDegree_maryPoly]

/-- Every $m$-ary partition polynomial $p_m(n, t)$ is monic. -/
theorem monic_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : (mryPoly m hm n).Monic := by
  rw [mryPoly_def]
  exact monic_maryPoly (MarySeq.const m hm) n

/-- Every $m$-ary partition polynomial $p_m(n, t)$ is nonzero. -/
theorem mryPoly_ne_zero (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : mryPoly m hm n ≠ 0 := by
  rw [mryPoly_def]
  exact maryPoly_ne_zero (MarySeq.const m hm) n

/-- Every $m$-ary partition polynomial $p_m(n, t)$ has degree $n$. -/
@[simp]
theorem degree_mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : (mryPoly m hm n).degree = n := by
  rw [mryPoly_def, degree_maryPoly]

/-- Coefficient recurrence when $m \nmid (n + 1)$: $a_m(j + 1, n + 1) = a_m(j, n)$. -/
theorem mryPartCount_succ_of_not_dvd (m : ℕ) (hm : 2 ≤ m) (j : ℕ) {n : ℕ}
    (hndvd : ¬ m ∣ n + 1) :
    mryPartCount m hm (j + 1) (n + 1) = mryPartCount m hm j n := by
  simpa [mryPartCount_def] using
    maryPartCount_succ_of_not_dvd (MarySeq.const m hm) j (by simpa using hndvd)

/-- Coefficient recurrence at multiples of $m$: for $n \ge 1$,
$a_m(j + 1, m n) = a_m(j, m n - 1) + a_m(j + 1, n)$. -/
theorem mryPartCount_succ_mul (m : ℕ) (hm : 2 ≤ m) (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    mryPartCount m hm (j + 1) (m * n) =
      mryPartCount m hm j (m * n - 1) + mryPartCount m hm (j + 1) n := by
  simpa [mryPartCount_def] using maryPartCount_succ_mul (MarySeq.const m hm) j hn

/-- Remainder shift for $m$-ary partition counts: for $r < m$,
$a_m(j + r, m n + r) = a_m(j, m n)$. -/
theorem mryPartCount_mul_add (m : ℕ) (hm : 2 ≤ m) (j n : ℕ) {r : ℕ} (hr : r < m) :
    mryPartCount m hm (j + r) (m * n + r) = mryPartCount m hm j (m * n) := by
  simpa [mryPartCount_def] using
    maryPartCount_mul_add (MarySeq.const m hm) j n (by simpa using hr)

/-! ### Concrete Non-Vacuity Computations -/

/-- Explicit evaluation of the $4$-th binary partition polynomial:
$p_2(4, t) = t^4 + t^3 + t^2 + t$. -/
theorem mryPoly_two_four :
    mryPoly 2 le_rfl 4 =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X := by
  have h2 : mryPoly 2 le_rfl 2 = Polynomial.X ^ 2 + Polynomial.X := by
    have := mryPoly_mul 2 le_rfl (n := 1) le_rfl
    simpa [pow_two] using this
  have h3 : mryPoly 2 le_rfl 3 = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    have := mryPoly_mul_add 2 le_rfl 1 (j := 1) le_rfl (by decide)
    rw [show 2 * 1 + 1 = 3 by decide, show 3 - 1 = 2 by decide, h2] at this
    rw [this]
    ring
  have h4 := mryPoly_mul 2 le_rfl (n := 2) (by decide)
  rw [show 2 * 2 = 4 by decide, show 4 - 1 = 3 by decide, h3, h2] at h4
  rw [h4]
  ring

/-- Explicit evaluation of the $6$-th binary partition polynomial:
$p_2(6, t) = t^6 + t^5 + t^4 + 2 t^3 + t^2$ (reflecting the two $3$-part binary partitions
$4 + 1 + 1$ and $2 + 2 + 2$ of $6$). -/
theorem mryPoly_two_six :
    mryPoly 2 le_rfl 6 =
      Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  have h2 : mryPoly 2 le_rfl 2 = Polynomial.X ^ 2 + Polynomial.X := by
    have := mryPoly_mul 2 le_rfl (n := 1) le_rfl
    simpa [pow_two] using this
  have h3 : mryPoly 2 le_rfl 3 = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    have := mryPoly_mul_add 2 le_rfl 1 (j := 1) le_rfl (by decide)
    rw [show 2 * 1 + 1 = 3 by decide, show 3 - 1 = 2 by decide, h2] at this
    rw [this]
    ring
  have h5 : mryPoly 2 le_rfl 5 =
      Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    have := mryPoly_mul_add 2 le_rfl 2 (j := 1) le_rfl (by decide)
    rw [show 2 * 2 + 1 = 5 by decide, show 5 - 1 = 4 by decide, mryPoly_two_four] at this
    rw [this]
    ring
  have h6 := mryPoly_mul 2 le_rfl (n := 3) (by decide)
  rw [show 2 * 3 = 6 by decide, show 6 - 1 = 5 by decide, h5, h3] at h6
  rw [h6]
  ring

end Papers.arxiv_2403_07477
