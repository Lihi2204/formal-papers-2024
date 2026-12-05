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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2403_07477.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Coefficients of $M$-ary Partition Polynomials: Lower and Upper Bounds

This module formalizes the first part of Section 6 of Błażej Żmija, "$M$-ary partition
polynomials" (`arXiv:2403.07477`), studying the coefficient sequences $(a_m(j, n))_{n=0}^{\infty}$
for fixed $j$: the base-$m$ digit-sum lower bound for parts of $m^r n - 1$, infinitude of zeroes,
the power-multiple recurrence for $a_m(k, m^r n)$, explicit upper bounds and boundedness in $n$,
and uniform bounds in $(m, n)$.

## Main declarations

- `Papers.«arxiv-2403.07477».mul_sub_one_le_of_mryPartCount_pos`,
  `Papers.«arxiv-2403.07477».infinite_setOf_mryPartCount_eq_zero`: lower bound on the number of
  parts of an $m$-ary partition of $m^r n - 1$ ($m \nmid n$) via base-$m$ digit sums, and
  infinitude of zeroes in $(a_m(j, n))_{n=0}^{\infty}$.
- `Papers.«arxiv-2403.07477».mryPartCount_pow_mul`: recurrence for $a_m(k, m^r n)$ when
  $m \nmid n$.
- `Papers.«arxiv-2403.07477».mryPartCount_le_bound`,
  `Papers.«arxiv-2403.07477».mryPartCount_le_bound_all`,
  `Papers.«arxiv-2403.07477».bddAbove_range_mryPartCount`,
  `Papers.«arxiv-2403.07477».mryPartCount_le_uniform_bound`,
  `Papers.«arxiv-2403.07477».uniform_bound_even`,
  `Papers.«arxiv-2403.07477».uniform_bound_odd_mul`,
  `Papers.«arxiv-2403.07477».uniform_bound_odd`: explicit upper bounds and boundedness for
  $(a_m(k, n))_{n=0}^{\infty}$, together with uniform bounds in $m, n$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section 6):

- `\label{Lema_m(j,n)=0}` and infinite-zeroes remark: `mul_sub_one_le_of_mryPartCount_pos`,
  `infinite_setOf_mryPartCount_eq_zero`.
- `\label{Lema_m(k,n)Rekur}`: `mryPartCount_pow_mul`.
- `\label{Thma_m(k,n)UpperBound}` and uniform-bound remark: `mryPartCount_le_bound`,
  `mryPartCount_le_bound_all`, `bddAbove_range_mryPartCount`, `mryPartCount_le_uniform_bound`,
  `uniform_bound_even`, `uniform_bound_odd_mul`, `uniform_bound_odd`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### Lower Bound via Base-$m$ Digits and Infinitude of Zeroes -/

private theorem digits_sum_eq_card_of_count_lt {m : ℕ} (hm : 2 ≤ m) :
    ∀ (N : ℕ) (s : Multiset ℕ), s.sum = N → (∀ x ∈ s, ∃ i, m ^ i = x) →
      (∀ x, s.count x < m) → (Nat.digits m N).sum = s.card := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s hsum hpow hcnt
    rcases eq_or_ne N 0 with rfl | hN
    · have hs0 : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        obtain ⟨i, hi⟩ := hpow x hx
        have hpos : 0 < m ^ i := pow_pos (by omega) i
        have hle : x ≤ s.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
        omega
      subst hs0
      simp
    · set c := s.count 1
      set s₁ := s.filter (· ≠ 1)
      have hs_eq : s = Multiset.replicate c 1 + s₁ := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hx : x = 1
        · subst hx; simp [c]
        · simp [hx, Ne.symm hx]
      have hs₁_dvd : ∀ x ∈ s₁, m ∣ x := by
        intro x hx
        rw [Multiset.mem_filter] at hx
        obtain ⟨i, hi⟩ := hpow x hx.1
        cases i with
        | zero => rw [pow_zero] at hi; exact absurd hi.symm hx.2
        | succ k => rw [← hi, pow_succ']; exact dvd_mul_right m (m ^ k)
      set s₂ := s₁.map (· / m)
      have hmpos : 0 < m := by omega
      have hs₁_map : s₂.map (m * ·) = s₁ := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' s₁]
        exact Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (hs₁_dvd x hx)
      have hsum_eq : N = c + m * s₂.sum := by
        rw [← hsum, hs_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        congr 1
        conv_lhs => rw [← hs₁_map]
        rw [Multiset.sum_map_mul_left, Multiset.map_id']
      have hc_lt : c < m := hcnt 1
      have hmod : N % m = c := by
        rw [hsum_eq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
      have hdiv : N / m = s₂.sum := by
        rw [hsum_eq, add_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc_lt, add_zero]
      have hltN : s₂.sum < N := by
        rcases eq_or_ne s₂.sum 0 with hs₂0 | hs₂0
        · rw [hs₂0]; exact Nat.pos_of_ne_zero hN
        · have : 2 * s₂.sum ≤ m * s₂.sum := Nat.mul_le_mul_right _ hm; omega
      have hs₂_pow : ∀ y ∈ s₂, ∃ i, m ^ i = y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨i, rfl⟩ := hpow x (Multiset.mem_of_mem_filter hx)
        cases i with
        | zero => rw [Multiset.mem_filter, pow_zero] at hx; exact absurd rfl hx.2
        | succ k => exact ⟨k, by rw [pow_succ', Nat.mul_div_cancel_left _ hmpos]⟩
      have hs₂_cnt : ∀ y, s₂.count y < m := fun y ↦ by
        have hcount_le : s₂.count y ≤ s₁.count (m * y) := by
          rw [← hs₁_map]
          have hinj : Function.Injective (m * ·) := mul_right_injective₀ hmpos.ne'
          exact (Multiset.count_map_eq_count' (m * ·) s₂ hinj y).symm.le
        exact lt_of_le_of_lt
          (hcount_le.trans (Multiset.count_le_of_le _ (Multiset.filter_le _ _))) (hcnt (m * y))
      rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hN), List.sum_cons, hmod, hdiv,
        ih s₂.sum hltN s₂ rfl hs₂_pow hs₂_cnt, hs_eq, Multiset.card_add, Multiset.card_replicate,
        Multiset.card_map]

private theorem digits_sum_le_card_of_pow {m : ℕ} (hm : 2 ≤ m) :
    ∀ (k : ℕ) (s : Multiset ℕ), s.card = k → (∀ x ∈ s, ∃ i, m ^ i = x) →
      (Nat.digits m s.sum).sum ≤ s.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hpow
    by_cases hred : ∃ x ∈ s, m ≤ s.count x
    · obtain ⟨x, hx, hcnt⟩ := hred
      have hrep : Multiset.replicate m x ≤ s := Multiset.le_count_iff_replicate_le.mp hcnt
      set s' := (m * x) ::ₘ (s - Multiset.replicate m x)
      have hs'_sum : s'.sum = s.sum := by
        have hadd : s - Multiset.replicate m x + Multiset.replicate m x = s :=
          tsub_add_cancel_of_le hrep
        rw [Multiset.sum_cons]
        conv_rhs => rw [← hadd, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        ring
      have hcard_rep : m ≤ s.card := hcnt.trans (Multiset.count_le_card x s)
      have hs'_card : s'.card < k := by
        rw [Multiset.card_cons, Multiset.card_sub hrep, Multiset.card_replicate, hcard]; omega
      have hs'_pow : ∀ y ∈ s', ∃ i, m ^ i = y := by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · obtain ⟨i, rfl⟩ := hpow x hx; exact ⟨i + 1, pow_succ' m i⟩
        · exact hpow y (Multiset.mem_of_le (Multiset.sub_le_self s _) hy')
      have hih := ih s'.card hs'_card s' rfl hs'_pow
      rw [hs'_sum] at hih
      omega
    · push Not at hred
      have hcnt : ∀ x, s.count x < m := fun x ↦ by
        by_cases hx : x ∈ s
        · exact hred x hx
        · rw [Multiset.count_eq_zero.mpr hx]; omega
      rw [digits_sum_eq_card_of_count_lt hm s.sum s rfl hpow hcnt]

private theorem digits_sum_pow_mul_sub_one {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (Nat.digits m (m ^ r * n - 1)).sum = (m - 1) * r + (Nat.digits m (n - 1)).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_pow : 1 ≤ m ^ r * n := Nat.mul_pos (pow_pos (by omega) r) hn
    have hsplit : m ^ (r + 1) * n - 1 = m * (m ^ r * n - 1) + (m - 1) := by
      rw [pow_succ', mul_assoc, Nat.mul_sub_left_distrib, mul_one]
      have hle : m ≤ m * (m ^ r * n) := Nat.le_mul_of_pos_right m hm_pow
      omega
    have hpos : 0 < m ^ (r + 1) * n - 1 := by
      have : 2 ≤ m * (m ^ r * n) := by nlinarith
      rw [pow_succ', mul_assoc]; omega
    have hmod : (m ^ (r + 1) * n - 1) % m = m - 1 := by
      rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (m ^ (r + 1) * n - 1) / m = m ^ r * n - 1 := by
      rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [Nat.digits_def' (by omega) hpos, List.sum_cons, hmod, hdiv, ih]
    ring

/-- If there exists an $m$-ary partition of $m^r n - 1$ ($m \ge 2$, $r \ge 1$, $m \nmid n$) into
$j$ parts, then $(m - 1) r \le j$. -/
theorem mul_sub_one_le_of_mryPartCount_pos (m : ℕ) (hm : 2 ≤ m) {j r n : ℕ}
    (hr : 1 ≤ r) (hn : ¬ m ∣ n) (hpos : 1 ≤ mryPartCount m hm j (m ^ r * n - 1)) :
    (m - 1) * r ≤ j := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hn (h ▸ dvd_zero m)
  rw [mryPartCount_def, maryPartCount_def, Finset.one_le_card] at hpos
  obtain ⟨p, hp⟩ := hpos
  rw [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def] at hp
  have hpow : ∀ x ∈ p.parts, ∃ i, m ^ i = x := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hp.1 x hx
    rw [MarySeq.const_prod] at hi
    exact ⟨i, hi⟩
  have hle := digits_sum_le_card_of_pow hm p.parts.card p.parts rfl hpow
  rw [p.parts_sum, hp.2, digits_sum_pow_mul_sub_one hm hn1 (r' + 1)] at hle
  omega

/-- For every $m \ge 2$ and every $j \in \mathbb{N}$, there are infinitely many $N \in \mathbb{N}$
such that $a_m(j, N) = 0$. -/
theorem infinite_setOf_mryPartCount_eq_zero (m : ℕ) (hm : 2 ≤ m) (j : ℕ) :
    Set.Infinite {N : ℕ | mryPartCount m hm j N = 0} := by
  have hinj : Function.Injective (fun k : ℕ ↦ m ^ (j + 1 + k) - 1) := fun a b hab ↦ by
    have ha : 1 ≤ m ^ (j + 1 + a) := Nat.one_le_pow _ _ (by omega)
    have hb : 1 ≤ m ^ (j + 1 + b) := Nat.one_le_pow _ _ (by omega)
    have hpow : m ^ (j + 1 + a) = m ^ (j + 1 + b) := by
      calc m ^ (j + 1 + a) = m ^ (j + 1 + a) - 1 + 1 := (Nat.sub_add_cancel ha).symm
        _ = m ^ (j + 1 + b) - 1 + 1 := congrArg (· + 1) hab
        _ = m ^ (j + 1 + b) := Nat.sub_add_cancel hb
    have hidx := Nat.pow_right_injective hm hpow
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_ofPred_eq]
  by_contra hne
  have hpos : 1 ≤ mryPartCount m hm j (m ^ (j + 1 + k) * 1 - 1) := by
    rw [mul_one]; exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
  have hle := mul_sub_one_le_of_mryPartCount_pos m hm (by omega : 1 ≤ j + 1 + k)
    (Nat.not_dvd_of_pos_of_lt one_pos hm) hpos
  have hmul : j + 1 + k ≤ (m - 1) * (j + 1 + k) := by
    simpa [one_mul] using Nat.mul_le_mul_right (j + 1 + k) (by omega : 1 ≤ m - 1)
  omega

/-! ### Power-Multiple Recurrence -/

/-- Recurrence for $m$-ary partition counts at $m^r n$ when $m \nmid n$:
$a_m(k, m^r n) = \sum_{j=0}^{r-1} a_m(k - 1, m^{r-j} n - 1) + a_m(k, n)$. -/
theorem mryPartCount_pow_mul (m : ℕ) (hm : 2 ≤ m) (k r : ℕ) {n : ℕ} (hn : ¬ m ∣ n) :
    mryPartCount m hm k (m ^ r * n) =
      (∑ j ∈ Finset.range r, mryPartCount m hm (k - 1) (m ^ (r - j) * n - 1)) +
        mryPartCount m hm k n := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hn (h ▸ dvd_zero m)
  cases k with
  | zero =>
    have h0 : 0 < m ^ r * n := Nat.mul_pos (pow_pos (by omega) r) hn1
    rw [mryPartCount_zero_of_pos m hm h0, mryPartCount_zero_of_pos m hm hn1, add_zero,
      Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    have hpos_term : 0 < m ^ (r - j) * n - 1 := by
      have h2 : m ≤ m ^ (r - j) := Nat.le_self_pow (by omega : r - j ≠ 0) m
      have hprod : 2 ≤ m ^ (r - j) * n := hm.trans (h2.trans (Nat.le_mul_of_pos_right _ hn1))
      omega
    exact mryPartCount_zero_of_pos m hm hpos_term
  | succ k =>
    induction r with
    | zero => simp
    | succ r ih =>
      have hm_pow : 1 ≤ m ^ r * n := Nat.mul_pos (pow_pos (by omega) r) hn1
      have hstep : m ^ (r + 1) * n = m * (m ^ r * n) := by rw [pow_succ', mul_assoc]
      rw [hstep, mryPartCount_succ_mul m hm k hm_pow, ← hstep, ih, Nat.add_sub_cancel,
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring

/-! ### Upper Bounds and Boundedness of $(a_m(k, n))_{n=0}^{\infty}$ -/

private theorem mryPartCount_eq_zero_of_mod_lt {m : ℕ} (hm : 2 ≤ m) {k n i : ℕ}
    (hi : i < m) (hmod : n % m = i) (hki : k < i) :
    mryPartCount m hm k n = 0 := by
  induction k generalizing n i with
  | zero =>
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmod; omega
    exact mryPartCount_zero_of_pos m hm hn_pos
  | succ k ih =>
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmod; omega
    have hndvd : ¬ m ∣ n := fun hd ↦ by rw [Nat.dvd_iff_mod_eq_zero] at hd; omega
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    subst hn'
    rw [mryPartCount_succ_of_not_dvd m hm k hndvd]
    have hmod' : n' % m = i - 1 := by
      have hsub : n' + 1 = m * ((n' + 1) / m) + i := by rw [← hmod, Nat.div_add_mod]
      have hdiv : n' = m * ((n' + 1) / m) + (i - 1) := by omega
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ih (by omega) hmod' (by omega)

private theorem mryPartCount_mod_eq_div {m : ℕ} (hm : 2 ≤ m) {k n i : ℕ}
    (hi : i < m) (hmod : n % m = i) (hik : i ≤ k) :
    mryPartCount m hm k n = mryPartCount m hm (k - i) (m * (n / m)) := by
  have hdiv := (Nat.div_add_mod n m).symm
  rw [hmod] at hdiv
  have hadd := mryPartCount_mul_add m hm (k - i) (n / m) hi
  rwa [Nat.sub_add_cancel hik, ← hdiv] at hadd

private def upperBoundSeq (m : ℕ) (hm : 2 ≤ m) (k : ℕ) : ℕ :=
  if hk : k < m then 1
  else
    have h1 : k - 1 < k := Nat.sub_lt (by omega) one_pos
    have hm_pos : 0 < k - m + 1 := Nat.succ_pos _
    have h2 : k - m < k := Nat.sub_lt (by omega) (by omega)
    upperBoundSeq m hm (k - 1) + (k / (m - 1)) * upperBoundSeq m hm (k - m)
termination_by k

private theorem upperBoundSeq_of_lt {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    upperBoundSeq m hm k = 1 := by
  rw [upperBoundSeq, dite_eq_left_of_eq_true (eq_true hk)]

private theorem upperBoundSeq_of_le {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : m ≤ k) :
    upperBoundSeq m hm k =
      upperBoundSeq m hm (k - 1) + (k / (m - 1)) * upperBoundSeq m hm (k - m) := by
  conv_lhs => rw [upperBoundSeq, dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem upperBoundSeq_mono {m : ℕ} (hm : 2 ≤ m) :
    Monotone (upperBoundSeq m hm) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k + 1 < m
  · rw [upperBoundSeq_of_lt hm (by omega), upperBoundSeq_of_lt hm hk]
  · rw [upperBoundSeq_of_le hm (show m ≤ k + 1 by omega), Nat.add_sub_cancel]
    exact Nat.le_add_right _ _

private theorem mryPartCount_pow_mul_reduce {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {n₁ : ℕ}
    (hn₁ : ¬ m ∣ n₁) :
    ∀ r₁ : ℕ, mryPartCount m hm k (m ^ r₁ * n₁) =
      mryPartCount m hm k (m ^ min r₁ ((k - 1) / (m - 1)) * n₁) := by
  intro r₁
  induction r₁ with
  | zero => simp
  | succ r₁ ih =>
    by_cases hle : r₁ + 1 ≤ (k - 1) / (m - 1)
    · rw [min_eq_left hle]
    · have hgt : (k - 1) / (m - 1) < r₁ + 1 := by omega
      have hmin : min (r₁ + 1) ((k - 1) / (m - 1)) = min r₁ ((k - 1) / (m - 1)) := by omega
      rw [hmin, ← ih]
      cases k with
      | zero =>
        have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero fun h ↦ hn₁ (h ▸ dvd_zero m)
        rw [mryPartCount_zero_of_pos m hm (Nat.mul_pos (pow_pos (by omega) _) hn₁_pos),
          mryPartCount_zero_of_pos m hm (Nat.mul_pos (pow_pos (by omega) _) hn₁_pos)]
      | succ k =>
        have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero fun h ↦ hn₁ (h ▸ dvd_zero m)
        have hpos_r : 1 ≤ m ^ r₁ * n₁ := Nat.mul_pos (pow_pos (by omega) _) hn₁_pos
        rw [pow_succ', mul_assoc, mryPartCount_succ_mul m hm k hpos_r, ← mul_assoc, ← pow_succ']
        have hzero : mryPartCount m hm k (m ^ (r₁ + 1) * n₁ - 1) = 0 := by
          by_contra hne
          have hbound := mul_sub_one_le_of_mryPartCount_pos m hm (by omega : 1 ≤ r₁ + 1)
            hn₁ (Nat.pos_of_ne_zero hne)
          have hdiv_le : r₁ + 1 ≤ k / (m - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
            simpa [mul_comm] using hbound
          rw [Nat.add_sub_cancel] at hgt
          omega
        rw [hzero, zero_add]

private theorem exists_pow_mul_not_dvd {m : ℕ} (hm : 2 ≤ m) :
    ∀ n : ℕ, 0 < n → ∃ r n₁, ¬ m ∣ n₁ ∧ n = m ^ r * n₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : m ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have hq_pos : 0 < q := by cases q with | zero => simp at hn | succ _ => exact Nat.succ_pos _
      obtain ⟨r, n₁, hndvd, hq_eq⟩ := ih q (by nlinarith) hq_pos
      exact ⟨r + 1, n₁, hndvd, by rw [hq_eq, pow_succ', mul_assoc]⟩
    · exact ⟨0, n, hdvd, by simp⟩

private theorem mryPartCount_le_upperBoundSeq {m : ℕ} (hm : 2 ≤ m) :
    ∀ k n : ℕ, mryPartCount m hm k n ≤ upperBoundSeq m hm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [upperBoundSeq_of_lt hm (by omega)]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [mryPartCount_zero_zero]
      · rw [mryPartCount_zero_of_pos m hm (Nat.pos_of_ne_zero hn0)]; omega
    · rcases eq_or_ne n 0 with rfl | hn0
      · rw [mryPartCount_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]; exact Nat.zero_le _
      · by_cases hlt : k < m
        · rw [upperBoundSeq_of_lt hm hlt]
          obtain ⟨r₁, n₁, hndvd, rfl⟩ := exists_pow_mul_not_dvd hm n (Nat.pos_of_ne_zero hn0)
          rw [mryPartCount_pow_mul_reduce hm k hndvd r₁,
            Nat.div_eq_of_lt (by omega : k - 1 < m - 1), Nat.min_zero, pow_zero, one_mul]
          set i := n₁ % m
          have hi : i < m := Nat.mod_lt n₁ (by omega)
          have hi_pos : 1 ≤ i := by
            by_contra hi0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
          by_cases hki : k < i
          · rw [mryPartCount_eq_zero_of_mod_lt hm hi rfl hki]; exact Nat.zero_le _
          · rw [mryPartCount_mod_eq_div hm hi rfl (by omega)]
            have hle := ih (k - i) (by omega) (m * (n₁ / m))
            rwa [upperBoundSeq_of_lt hm (by omega)] at hle
        · have hk_ge : m ≤ k := by omega
          have hnot_dvd_bound :
              ∀ q : ℕ, ¬ m ∣ q → mryPartCount m hm k q ≤ upperBoundSeq m hm (k - 1) := by
            intro q hndvd
            set i := q % m
            have hi : i < m := Nat.mod_lt q (by omega)
            have hi_pos : 1 ≤ i := by
              by_contra hi0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
            rw [mryPartCount_mod_eq_div hm hi rfl (by omega)]
            exact (ih (k - i) (by omega) _).trans (upperBoundSeq_mono hm (by omega))
          by_cases hdvd : m ∣ n
          · obtain ⟨r₁, n₁, hndvd, rfl⟩ := exists_pow_mul_not_dvd hm n (Nat.pos_of_ne_zero hn0)
            rw [mryPartCount_pow_mul_reduce hm k hndvd r₁]
            set r := min r₁ ((k - 1) / (m - 1))
            rw [mryPartCount_pow_mul m hm k r hndvd]
            have hsum_le :
                ∑ j ∈ Finset.range r, mryPartCount m hm (k - 1) (m ^ (r - j) * n₁ - 1) ≤
                  r * upperBoundSeq m hm (k - m) := by
              calc ∑ j ∈ Finset.range r, mryPartCount m hm (k - 1) (m ^ (r - j) * n₁ - 1)
                  ≤ ∑ _j ∈ Finset.range r, upperBoundSeq m hm (k - m) := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    rw [Finset.mem_range] at hj
                    have hmod_term : (m ^ (r - j) * n₁ - 1) % m = m - 1 := by
                      obtain ⟨t, ht⟩ :=
                        dvd_mul_of_dvd_left (dvd_pow_self m (by omega : r - j ≠ 0)) n₁
                      have ht1 : 1 ≤ t := by
                        have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero fun h ↦ hndvd (h ▸ dvd_zero m)
                        have hpos_m : 1 ≤ m ^ (r - j) * n₁ :=
                          Nat.mul_pos (pow_pos (by omega) _) hn₁_pos
                        cases t with | zero => simp at ht; omega | succ _ => exact Nat.succ_pos _
                      have hle : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
                      have hsub : m * t - 1 = m * (t - 1) + (m - 1) := by
                        rw [Nat.mul_sub_left_distrib, mul_one]; omega
                      rw [ht, hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                    rw [mryPartCount_mod_eq_div hm (by omega : m - 1 < m) hmod_term (by omega),
                      show k - 1 - (m - 1) = k - m by omega]
                    exact ih (k - m) (by omega) _
                _ = r * upperBoundSeq m hm (k - m) := by simp
            have hr_le : r ≤ k / (m - 1) :=
              (min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le k 1))
            have htail_le := hnot_dvd_bound n₁ hndvd
            rw [upperBoundSeq_of_le hm hk_ge]
            have hr_mul : r * upperBoundSeq m hm (k - m) ≤
                (k / (m - 1)) * upperBoundSeq m hm (k - m) :=
              Nat.mul_le_mul_right _ hr_le
            omega
          · exact (hnot_dvd_bound n hdvd).trans (upperBoundSeq_mono hm (Nat.sub_le k 1))

private theorem upperBoundSeq_expand_steps {m : ℕ} (hm : 2 ≤ m) :
    ∀ t k : ℕ, t ≤ k - m + 1 → m ≤ k →
      upperBoundSeq m hm k = upperBoundSeq m hm (k - t) +
        ∑ j ∈ Finset.range t, ((k - j) / (m - 1)) * upperBoundSeq m hm (k - j - m) := by
  intro t
  induction t with
  | zero => intro k _ _; simp
  | succ t ih =>
    intro k htk hk
    rw [ih k (by omega) hk, Finset.sum_range_succ, upperBoundSeq_of_le hm (by omega),
      show k - t - 1 = k - (t + 1) by omega]
    ring

private theorem mul_upperBoundSeq_le {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) :
    (m - 1) * upperBoundSeq m hm k ≤ m * k * upperBoundSeq m hm (k - m) := by
  have hmono := upperBoundSeq_mono hm
  have hC_le : upperBoundSeq m hm k ≤ m * (k / (m - 1)) * upperBoundSeq m hm (k - m) := by
    by_cases hkm : m ≤ k - m + 1
    · rw [upperBoundSeq_expand_steps hm m k hkm hk]
      have h1 : ∑ j ∈ Finset.range m, ((k - j) / (m - 1)) * upperBoundSeq m hm (k - j - m) ≤
          ∑ j ∈ Finset.range m, ((k - j) / (m - 1)) * upperBoundSeq m hm (k - m) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hmono (by omega))
      have hsum_le : upperBoundSeq m hm (k - m) +
            ∑ j ∈ Finset.range m, ((k - j) / (m - 1)) * upperBoundSeq m hm (k - j - m) ≤
            (1 + ∑ j ∈ Finset.range m, (k - j) / (m - 1)) * upperBoundSeq m hm (k - m) := by
        rw [add_mul, one_mul, Finset.sum_mul]; exact Nat.add_le_add_left h1 _
      have hsplit_sum : ∑ j ∈ Finset.range m, (k - j) / (m - 1) =
          (∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1)) + (k - (m - 1)) / (m - 1) := by
        have hm_eq : m - 1 + 1 = m := by omega
        calc ∑ j ∈ Finset.range m, (k - j) / (m - 1)
            = ∑ j ∈ Finset.range (m - 1 + 1), (k - j) / (m - 1) := by rw [hm_eq]
          _ = (∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1)) + (k - (m - 1)) / (m - 1) :=
              Finset.sum_range_succ _ _
      have hlast : 1 + (k - (m - 1)) / (m - 1) = k / (m - 1) := by
        have hsub : k = (k - (m - 1)) + (m - 1) := (Nat.sub_add_cancel (by omega)).symm
        conv_rhs => rw [hsub, Nat.add_div_right _ (by omega)]
        omega
      have hrem : ∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1) ≤ (m - 1) * (k / (m - 1)) :=
        (Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (Nat.sub_le k j)).trans_eq (by simp)
      have hcoeff : 1 + ∑ j ∈ Finset.range m, (k - j) / (m - 1) ≤ m * (k / (m - 1)) := by
        rw [hsplit_sum]
        have hre : 1 + ((∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1)) +
              (k - (m - 1)) / (m - 1)) =
            (1 + (k - (m - 1)) / (m - 1)) + ∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1) := by
          omega
        rw [hre, hlast]
        calc k / (m - 1) + ∑ j ∈ Finset.range (m - 1), (k - j) / (m - 1)
            ≤ k / (m - 1) + (m - 1) * (k / (m - 1)) := Nat.add_le_add_left hrem _
          _ = (1 + (m - 1)) * (k / (m - 1)) := by ring
          _ = m * (k / (m - 1)) := by rw [show 1 + (m - 1) = m by omega]
      exact hsum_le.trans (Nat.mul_le_mul_right _ hcoeff)
    · have hkm_lt : k - m + 1 ≤ m - 1 := by omega
      rw [upperBoundSeq_expand_steps hm (k - m + 1) k le_rfl hk,
        show k - (k - m + 1) = m - 1 by omega, upperBoundSeq_of_lt hm (by omega : m - 1 < m)]
      have hsum_le : 1 + ∑ j ∈ Finset.range (k - m + 1),
            ((k - j) / (m - 1)) * upperBoundSeq m hm (k - j - m) ≤
          1 + (k - m + 1) * (k / (m - 1)) := by
        refine Nat.add_le_add_left ?_ 1
        calc ∑ j ∈ Finset.range (k - m + 1),
                ((k - j) / (m - 1)) * upperBoundSeq m hm (k - j - m)
            = ∑ j ∈ Finset.range (k - m + 1), (k - j) / (m - 1) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Finset.mem_range] at hj
                rw [upperBoundSeq_of_lt hm (by omega), mul_one]
          _ ≤ ∑ _j ∈ Finset.range (k - m + 1), (k / (m - 1)) :=
              Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (Nat.sub_le k j)
          _ = (k - m + 1) * (k / (m - 1)) := by simp
      have h1_le_div : 1 ≤ k / (m - 1) := by rw [Nat.le_div_iff_mul_le (by omega), one_mul]; omega
      have hcoeff : 1 + (k - m + 1) * (k / (m - 1)) ≤ m * (k / (m - 1)) := by
        calc 1 + (k - m + 1) * (k / (m - 1))
            ≤ k / (m - 1) + (m - 1) * (k / (m - 1)) :=
              Nat.add_le_add h1_le_div (Nat.mul_le_mul_right _ hkm_lt)
          _ = (1 + (m - 1)) * (k / (m - 1)) := by ring
          _ = m * (k / (m - 1)) := by rw [show 1 + (m - 1) = m by omega]
      exact (hsum_le.trans hcoeff).trans_eq (by
        rw [upperBoundSeq_of_lt hm (by omega : k - m < m), mul_one])
  calc (m - 1) * upperBoundSeq m hm k
      ≤ (m - 1) * (m * (k / (m - 1)) * upperBoundSeq m hm (k - m)) := Nat.mul_le_mul_left _ hC_le
    _ = m * ((m - 1) * (k / (m - 1))) * upperBoundSeq m hm (k - m) := by ring
    _ ≤ m * k * upperBoundSeq m hm (k - m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le k (m - 1)))

private theorem upperBoundSeq_le_rat {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, (upperBoundSeq m hm k : ℚ) ≤
      ((m : ℚ) / (m - 1)) ^ (k / m) * ∏ j ∈ Finset.range (k / m), ((k - j * m : ℕ) : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < m
    · rw [upperBoundSeq_of_lt hm hk, Nat.div_eq_of_lt hk]; simp
    · have hk_ge : m ≤ k := by omega
      have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
        have : (2 : ℚ) ≤ m := by exact_mod_cast hm
        linarith
      have hrat_step : (upperBoundSeq m hm k : ℚ) ≤
          ((m : ℚ) / (m - 1)) * (k : ℚ) * (upperBoundSeq m hm (k - m) : ℚ) := by
        have hq : ((m - 1 : ℕ) : ℚ) * (upperBoundSeq m hm k : ℚ) ≤
            (m : ℚ) * (k : ℚ) * (upperBoundSeq m hm (k - m) : ℚ) := by
          exact_mod_cast mul_upperBoundSeq_le hm hk_ge
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hq
        rw [mul_assoc, ← le_div_iff₀' hm1_pos] at hq
        calc (upperBoundSeq m hm k : ℚ)
            ≤ (m : ℚ) * ((k : ℚ) * (upperBoundSeq m hm (k - m) : ℚ)) / ((m : ℚ) - 1) := hq
          _ = ((m : ℚ) / (m - 1)) * (k : ℚ) * (upperBoundSeq m hm (k - m) : ℚ) := by ring
      have hdiv_ge : 1 ≤ k / m := Nat.div_pos hk_ge (by omega)
      have hdiv_sub : (k - m) / m = k / m - 1 := by
        conv_rhs => rw [show k = (k - m) + m by omega, Nat.add_div_right _ (by omega)]
        simp
      have hih := ih (k - m) (by omega)
      rw [hdiv_sub] at hih
      have hprod_eq : ∏ j ∈ Finset.range (k / m), ((k - j * m : ℕ) : ℚ) =
          (∏ j ∈ Finset.range (k / m - 1), ((k - m - j * m : ℕ) : ℚ)) * (k : ℚ) := by
        conv_lhs => rw [← show k / m - 1 + 1 = k / m by omega, Finset.prod_range_succ']
        simp only [zero_mul, Nat.sub_zero]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [show k - (j + 1) * m = k - m - j * m by rw [add_mul, one_mul, Nat.sub_sub]; omega]
      have hpow_eq : ((m : ℚ) / (m - 1)) * ((m : ℚ) / (m - 1)) ^ (k / m - 1) =
          ((m : ℚ) / (m - 1)) ^ (k / m) := by
        conv_rhs => rw [← show k / m - 1 + 1 = k / m by omega, pow_succ']
      calc (upperBoundSeq m hm k : ℚ)
          ≤ ((m : ℚ) / (m - 1)) * (k : ℚ) * (upperBoundSeq m hm (k - m) : ℚ) := hrat_step
        _ ≤ ((m : ℚ) / (m - 1)) * (k : ℚ) *
              (((m : ℚ) / (m - 1)) ^ (k / m - 1) *
                ∏ j ∈ Finset.range (k / m - 1), ((k - m - j * m : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ((m : ℚ) / (m - 1)) * ((m : ℚ) / (m - 1)) ^ (k / m - 1) *
              ((∏ j ∈ Finset.range (k / m - 1), ((k - m - j * m : ℕ) : ℚ)) * (k : ℚ)) := by
            ring
        _ = ((m : ℚ) / (m - 1)) ^ (k / m) *
              ∏ j ∈ Finset.range (k / m), ((k - j * m : ℕ) : ℚ) := by
            rw [hpow_eq, hprod_eq]

/-- Upper bound for $a_m(k, n)$ when $n \equiv i \pmod{m}$ ($0 \le i < m$, $i \le k$):
$a_m(k, n) \le \left(\frac{m}{m - 1}\right)^{\lfloor (k - i) / m \rfloor}
\prod_{j=0}^{\lfloor (k - i) / m \rfloor - 1} (k - i - j m)$. -/
theorem mryPartCount_le_bound (m : ℕ) (hm : 2 ≤ m) (k n : ℕ) {i : ℕ}
    (hi : i < m) (hmod : n % m = i) (hik : i ≤ k) :
    (mryPartCount m hm k n : ℚ) ≤
      ((m : ℚ) / (m - 1)) ^ ((k - i) / m) *
        ∏ j ∈ Finset.range ((k - i) / m), ((k - i - j * m : ℕ) : ℚ) := by
  rw [mryPartCount_mod_eq_div hm hi hmod hik]
  have hle : (mryPartCount m hm (k - i) (m * (n / m)) : ℚ) ≤
      (upperBoundSeq m hm (k - i) : ℚ) := by
    exact_mod_cast mryPartCount_le_upperBoundSeq hm (k - i) (m * (n / m))
  exact hle.trans (upperBoundSeq_le_rat hm (k - i))

/-- Unconditional upper bound for $a_m(k, n)$ for all $k, n \in \mathbb{N}$ and $i < m$ with
$n \equiv i \pmod{m}$, using `Int.floor` to handle $k < i$ as well. -/
theorem mryPartCount_le_bound_all (m : ℕ) (hm : 2 ≤ m) (k n : ℕ) {i : ℕ}
    (hi : i < m) (hmod : n % m = i) :
    (mryPartCount m hm k n : ℚ) ≤
      ((m : ℚ) / (m - 1)) ^ ⌊((k : ℚ) - i) / m⌋ *
        ∏ j ∈ Finset.range (⌊((k : ℚ) - i) / m⌋.toNat), ((k - i - j * m : ℕ) : ℚ) := by
  by_cases hik : i ≤ k
  · have hsub : (k : ℚ) - (i : ℚ) = ((k - i : ℕ) : ℚ) := by
      rw [Nat.cast_sub hik]
    have hfl : ⌊((k : ℚ) - i) / m⌋ = (((k - i) / m : ℕ) : ℤ) := by
      rw [hsub, Int.floor_eq_iff]
      have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      constructor
      · rw [Int.cast_natCast, le_div_iff₀ hm_pos]
        exact_mod_cast Nat.div_mul_le_self (k - i) m
      · rw [Int.cast_natCast, div_lt_iff₀ hm_pos]
        have hlt : k - i < ((k - i) / m + 1) * m := by
          have := Nat.div_add_mod (k - i) m
          have := Nat.mod_lt (k - i) (by omega : 0 < m)
          nlinarith
        exact_mod_cast hlt
    rw [hfl, zpow_natCast, Int.toNat_natCast]
    exact mryPartCount_le_bound m hm k n hi hmod hik
  · rw [mryPartCount_eq_zero_of_mod_lt hm hi hmod (by omega), Nat.cast_zero]
    have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (2 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    exact mul_nonneg (zpow_nonneg (div_nonneg (Nat.cast_nonneg m) hm1.le) _)
      (Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _)

/-- For every $m \ge 2$ and every $k \in \mathbb{N}$, the sequence $(a_m(k, n))_{n=0}^{\infty}$ is
bounded above. -/
theorem bddAbove_range_mryPartCount (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    BddAbove (Set.range fun n ↦ mryPartCount m hm k n) :=
  ⟨upperBoundSeq m hm k, by rintro _ ⟨n, rfl⟩; exact mryPartCount_le_upperBoundSeq hm k n⟩

/-- Uniform upper bound in $m$ and $n$: for all $m \ge 2$ and $k, n \in \mathbb{N}$,
$a_m(k, n) \le 2^{\lfloor k / 2 \rfloor} \prod_{j=0}^{\lfloor k / 2 \rfloor - 1} (k - 2 j)$. -/
theorem mryPartCount_le_uniform_bound (m : ℕ) (hm : 2 ≤ m) (k n : ℕ) :
    mryPartCount m hm k n ≤ 2 ^ (k / 2) * ∏ j ∈ Finset.range (k / 2), (k - 2 * j) := by
  set i := n % m
  have hi : i < m := Nat.mod_lt n (by omega)
  by_cases hik : i ≤ k
  · have hq := mryPartCount_le_bound m hm k n hi rfl hik
    have hdiv_le : (k - i) / m ≤ k / 2 :=
      (Nat.div_le_div_right (Nat.sub_le k i)).trans (Nat.div_le_div_left hm (by omega))
    have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (2 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    have hbase_le : (m : ℚ) / (m - 1) ≤ 2 := by
      rw [div_le_iff₀ hm1]
      have : (2 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    have hpow_le : ((m : ℚ) / (m - 1)) ^ ((k - i) / m) ≤ (2 : ℚ) ^ (k / 2) :=
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) hm1.le) hbase_le _).trans
        (pow_le_pow_right₀ (by norm_num) hdiv_le)
    have hprod_le_nat :
        ∏ j ∈ Finset.range ((k - i) / m), (k - i - j * m) ≤
          ∏ j ∈ Finset.range (k / 2), (k - 2 * j) := by
      calc ∏ j ∈ Finset.range ((k - i) / m), (k - i - j * m)
          ≤ ∏ j ∈ Finset.range ((k - i) / m), (k - 2 * j) :=
            Finset.prod_le_prod fun j _ ↦ by
              have : j * 2 ≤ j * m := Nat.mul_le_mul_left j hm
              omega
        _ ≤ ∏ j ∈ Finset.range (k / 2), (k - 2 * j) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hdiv_le) fun j hj _ ↦ by
              rw [Finset.mem_range] at hj; omega
    have hprod_le_rat :
        ∏ j ∈ Finset.range ((k - i) / m), ((k - i - j * m : ℕ) : ℚ) ≤
          ∏ j ∈ Finset.range (k / 2), ((k - 2 * j : ℕ) : ℚ) := by
      exact_mod_cast hprod_le_nat
    have hbound_rat : (mryPartCount m hm k n : ℚ) ≤
        (2 : ℚ) ^ (k / 2) * ∏ j ∈ Finset.range (k / 2), ((k - 2 * j : ℕ) : ℚ) :=
      hq.trans (mul_le_mul hpow_le hprod_le_rat
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
    exact_mod_cast hbound_rat
  · rw [mryPartCount_eq_zero_of_mod_lt hm hi rfl (by omega)]; exact Nat.zero_le _

/-- Closed form of the uniform upper bound at even $k = 2 r$:
$2^r \prod_{j=0}^{r-1} (2 r - 2 j) = 2^{2 r} r!$. -/
theorem uniform_bound_even (r : ℕ) :
    2 ^ r * ∏ j ∈ Finset.range r, (2 * r - 2 * j) = 2 ^ (2 * r) * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have hsub : ∏ j ∈ Finset.range r, (2 * (r + 1) - 2 * (j + 1)) =
        ∏ j ∈ Finset.range r, (2 * r - 2 * j) := Finset.prod_congr rfl fun j _ ↦ by omega
    rw [hsub, mul_zero, Nat.sub_zero]
    calc 2 ^ (r + 1) * ((∏ j ∈ Finset.range r, (2 * r - 2 * j)) * (2 * (r + 1)))
        = 2 ^ 2 * (r + 1) * (2 ^ r * ∏ j ∈ Finset.range r, (2 * r - 2 * j)) := by ring
      _ = 2 ^ 2 * (r + 1) * (2 ^ (2 * r) * r.factorial) := by rw [ih]
      _ = 2 ^ (2 * (r + 1)) * (r + 1).factorial := by
          rw [Nat.factorial_succ, mul_add 2 r 1, mul_one, pow_add]; ring

/-- Cleared-denominator closed form of the uniform upper bound at odd $k = 2 r + 1$:
$r! \cdot 2^r \prod_{j=0}^{r-1} (2 r + 1 - 2 j) = (2 r + 1)!$. -/
theorem uniform_bound_odd_mul (r : ℕ) :
    r.factorial * (2 ^ r * ∏ j ∈ Finset.range r, (2 * r + 1 - 2 * j)) =
      (2 * r + 1).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have hsub : ∏ j ∈ Finset.range r, (2 * (r + 1) + 1 - 2 * (j + 1)) =
        ∏ j ∈ Finset.range r, (2 * r + 1 - 2 * j) := Finset.prod_congr rfl fun j _ ↦ by omega
    rw [hsub, mul_zero, Nat.sub_zero]
    calc (r + 1).factorial * (2 ^ (r + 1) *
            ((∏ j ∈ Finset.range r, (2 * r + 1 - 2 * j)) * (2 * (r + 1) + 1)))
        = (2 * r + 3) * (2 * r + 2) *
            (r.factorial * (2 ^ r * ∏ j ∈ Finset.range r, (2 * r + 1 - 2 * j))) := by
          rw [Nat.factorial_succ, pow_succ']; ring
      _ = (2 * r + 3) * (2 * r + 2) * (2 * r + 1).factorial := by rw [ih]
      _ = (2 * (r + 1) + 1).factorial := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega]
          conv_rhs => rw [Nat.factorial_succ, show 2 * r + 2 = (2 * r + 1) + 1 by omega,
            Nat.factorial_succ]
          ring

/-- Closed form of the uniform upper bound at odd $k = 2 r + 1$:
$2^r \prod_{j=0}^{r-1} (2 r + 1 - 2 j) = \frac{(2 r + 1)!}{r!}$. -/
theorem uniform_bound_odd (r : ℕ) :
    2 ^ r * ∏ j ∈ Finset.range r, (2 * r + 1 - 2 * j) = (2 * r + 1).factorial / r.factorial :=
  Nat.eq_div_of_mul_eq_left r.factorial_ne_zero (by rw [mul_comm]; exact uniform_bound_odd_mul r)

/-! ### Concrete Non-Vacuity Computations -/

/-- For $m = 2$, $j = 2$, $r = 3$, and $n = 1$, $a_2(2, 7) = 0$ since $(2 - 1) \cdot 3 > 2$. -/
example : mryPartCount 2 le_rfl 2 7 = 0 := by
  by_contra hne
  have hle := mul_sub_one_le_of_mryPartCount_pos 2 le_rfl (r := 3) (n := 1) (by decide)
    (by decide) (by simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))
  omega

/-- The uniform bound at $k = 3$ gives $a_m(3, n) \le 6$ for all $m \ge 2$ and $n \in \mathbb{N}$
(verified concretely at $m = 2, n = 6$, where $a_2(3, 6) = 2 \le 6$). -/
example : mryPartCount 2 le_rfl 3 6 ≤ 6 := by
  have hb := mryPartCount_le_uniform_bound 2 le_rfl 3 6
  have hval : 2 ^ (3 / 2) * ∏ j ∈ Finset.range (3 / 2), (3 - 2 * j) = 6 := by
    rw [show (3 / 2 : ℕ) = 1 by decide]; simp
  omega

/-- The refined upper bound at $m = 2, k = 4, n = 6$ ($i = 0$) gives
$a_2(4, 6) \le (2 / 1)^2 \cdot 4 \cdot 2 = 32$. -/
example : (mryPartCount 2 le_rfl 4 6 : ℚ) ≤ 32 := by
  have hb := mryPartCount_le_bound 2 le_rfl 4 6 (i := 0) (by decide) rfl (by decide)
  norm_num [Finset.prod_range_succ] at hb ⊢
  exact hb

end Papers.arxiv_2403_07477
