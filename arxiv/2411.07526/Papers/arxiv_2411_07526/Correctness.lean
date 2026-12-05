module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randolph T. Bushman, Tanya M. Tebcherani,
   Alhassan S. Yasin, "QR Sort: A Novel Non-Comparative Sorting Algorithm", arXiv:2411.07526,
   https://arxiv.org/abs/2411.07526. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2411_07526.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Correctness, Stability, and Key Optimizations for QR Sort (`arXiv:2411.07526`)

Formal proofs of the sorting and stability guarantees of QR Sort (Section 2.2) together with the
quotient-sort bypass correctness (Sections 2.1 and 3.3), subtraction-free sorting (Section 3.4),
and bitwise operation substitution for power-of-two divisors (Section 3.5) from Bushman,
Tebcherani, and Yasin (`arXiv:2411.07526`).

## Main results

* `Papers.arxiv_2411_07526.lemma_quotient_lt`: Lemma 1 (`\label{Lemma}`, `main.tex:133-135`).
* `Papers.arxiv_2411_07526.theorem_qrSort_sorted`: Theorem 1 (`\label{SortTheorem}`,
  `main.tex:171-173`).
* `Papers.arxiv_2411_07526.theorem_qrSort_stable`: Theorem 2 (`\label{StableTheorem}`,
  `main.tex:183-185`).
* `Papers.arxiv_2411_07526.qrSortDest_eq_remPass_of_maxQuot_eq_zero`: quotient-sort bypass
  correctness (`main.tex:126`, Section 3.3).
* `Papers.arxiv_2411_07526.rawQRSort_isStableKeySort` and
  `Papers.arxiv_2411_07526.normalized_quotientBins_le_raw`: subtraction-free sorting
  (Section 3.4).
* `Papers.arxiv_2411_07526.bitwiseRemainderKey_eq` and
  `Papers.arxiv_2411_07526.bitwiseQuotientKey_eq`: bitwise key identities for `d = 2 ^ c`
  (Section 3.5, Equations (12)–(13)).
-/

public section

namespace Papers.arxiv_2411_07526

section SortingAndStability

/-- Equation (3) (`\label{eq_qi_leq_qj}`, `main.tex:141`): if `s_i < s_j`, then `q_i ≤ q_j`. -/
theorem quotientKey_le_of_lt {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ}
    {i j : Fin n} (hij : S i < S j) :
    quotientKey S hn d i ≤ quotientKey S hn d j := by
  rw [quotientKey_eq_toNat_div, quotientKey_eq_toNat_div]
  have hmi := minVal_le S hn i
  have hmj := minVal_le S hn j
  have hsub : (S i - minVal S hn).toNat ≤ (S j - minVal S hn).toNat := by omega
  exact Nat.div_le_div_right hsub

/-- Lemma 1 (`\label{Lemma}`, `main.tex:133-135`): for a sequence `S` of integers and positive
integer divisor `d`, if `s_i < s_j` and `r_i ≥ r_j`, then `q_i < q_j`. -/
theorem lemma_quotient_lt {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d)
    {i j : Fin n} (hs : S i < S j) (hr : remainderKey S hn d j ≤ remainderKey S hn d i) :
    quotientKey S hn d i < quotientKey S hn d j := by
  have hqr_i := quotient_remainder_eq S hn d i
  have hqr_j := quotient_remainder_eq S hn d j
  have hmul : (d : ℤ) * (quotientKey S hn d i : ℤ) < (d : ℤ) * (quotientKey S hn d j : ℤ) := by
    have hrZ : (remainderKey S hn d j : ℤ) ≤ (remainderKey S hn d i : ℤ) := by exact_mod_cast hr
    linarith
  have hqZ : (quotientKey S hn d i : ℤ) < (quotientKey S hn d j : ℤ) :=
    (mul_lt_mul_iff_right₀ (Int.natCast_pos.mpr hd)).mp hmul
  exact_mod_cast hqZ

/-- Theorem 1 (`\label{SortTheorem}`, `main.tex:171-173`): given any stable sorting subroutine `f`
satisfying Definition 1 and any positive divisor `d`, if `s_i < s_j` in `S`, then `s_i` precedes
`s_j` in the QR-sorted output sequence `S'` (`qrSortDest f S hn d i < qrSortDest f S hn d j`). -/
theorem theorem_qrSort_sorted {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d)
    {i j : Fin n} (hs : S i < S j) :
    qrSortDest f S hn d i < qrSortDest f S hn d j := by
  let destR := f S (remainderKey S hn d)
  let S_R := S ∘ destR.symm
  let Q_R := quotientKey S_R hn d
  let destQ := f S_R Q_R
  have hR : IsStableKeySort (remainderKey S hn d) destR := hf S (remainderKey S hn d)
  have hQ : IsStableKeySort Q_R destQ := hf S_R Q_R
  have hQ_i : Q_R (destR i) = quotientKey S hn d i := by
    change quotientKey (S ∘ destR.symm) hn d (destR i) = quotientKey S hn d i
    rw [quotientKey_comp_perm, Equiv.symm_apply_apply]
  have hQ_j : Q_R (destR j) = quotientKey S hn d j := by
    change quotientKey (S ∘ destR.symm) hn d (destR j) = quotientKey S hn d j
    rw [quotientKey_comp_perm, Equiv.symm_apply_apply]
  rw [qrSortDest_apply, qrSortDest_apply]
  change destQ (destR i) < destQ (destR j)
  rcases lt_or_ge (remainderKey S hn d i) (remainderKey S hn d j) with hr_lt | hr_ge
  · -- Case 2 of paper proof: r_i < r_j, so S_R places s_i before s_j, and q_i ≤ q_j preserves it.
    have hposR : destR i < destR j := hR.lt_key i j hr_lt
    have hq_le : quotientKey S hn d i ≤ quotientKey S hn d j := quotientKey_le_of_lt S hn hs
    rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
    · exact hQ.lt_key (destR i) (destR j) (by rw [hQ_i, hQ_j]; exact hq_lt)
    · exact hQ.stable (destR i) (destR j) hposR (by rw [hQ_i, hQ_j, hq_eq])
  · -- Case 1 of paper proof: r_i ≥ r_j, so Lemma 1 gives q_i < q_j.
    have hq_lt : quotientKey S hn d i < quotientKey S hn d j :=
      lemma_quotient_lt S hn hd hs hr_ge
    exact hQ.lt_key (destR i) (destR j) (by rw [hQ_i, hQ_j]; exact hq_lt)

/-- Theorem 2 (`\label{StableTheorem}`, `main.tex:183-185`): given any stable sorting subroutine
`f` satisfying Definition 1 and any positive divisor `d`, if `s_i` precedes `s_j` in `S` and
`s_i = s_j`, then `s_i` precedes `s_j` in the QR-sorted output sequence `S'`. -/
theorem theorem_qrSort_stable {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ)
    {i j : Fin n} (hij : i < j) (hs : S i = S j) :
    qrSortDest f S hn d i < qrSortDest f S hn d j := by
  let destR := f S (remainderKey S hn d)
  let S_R := S ∘ destR.symm
  let Q_R := quotientKey S_R hn d
  let destQ := f S_R Q_R
  have hR : IsStableKeySort (remainderKey S hn d) destR := hf S (remainderKey S hn d)
  have hQ : IsStableKeySort Q_R destQ := hf S_R Q_R
  have hr_eq : remainderKey S hn d i = remainderKey S hn d j :=
    remainderKey_eq_of_eq S hn d hs
  have hq_eq : Q_R (destR i) = Q_R (destR j) := by
    change quotientKey (S ∘ destR.symm) hn d (destR i) =
      quotientKey (S ∘ destR.symm) hn d (destR j)
    rw [quotientKey_comp_perm, quotientKey_comp_perm, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact quotientKey_eq_of_eq S hn d hs
  have hposR : destR i < destR j := hR.stable i j hij hr_eq
  rw [qrSortDest_apply, qrSortDest_apply]
  exact hQ.stable (destR i) (destR j) hposR hq_eq

/-- Combined Theorem 1 + Theorem 2: QR Sort satisfies Definition 1 (`IsStableKeySort`) directly
with respect to the input elements `S`. -/
theorem qrSort_isStableKeySort {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    IsStableKeySort S (qrSortDest f S hn d) where
  lt_key _ _ hs := theorem_qrSort_sorted f hf S hn hd hs
  stable _ _ hij hs := theorem_qrSort_stable f hf S hn d hij hs

/-- The QR Sort destination permutation equals Mathlib's canonical stable `(Tuple.sort S).symm`. -/
theorem qrSortDest_eq_tupleSort_symm {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    qrSortDest f S hn d = (Tuple.sort S).symm :=
  (isStableKeySort_iff_eq_sort_symm S _).mp (qrSort_isStableKeySort f hf S hn hd)

/-- The output sequence `qrSortSeq f S hn d` is monotone nondecreasing. -/
theorem qrSortSeq_monotone {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    Monotone (qrSortSeq f S hn d) := by
  rw [qrSortSeq_eq_comp]
  exact ((isStableKeySort_iff_monotone_and_isStable S _).mp (qrSort_isStableKeySort f hf S hn hd)).1

/-- The output sequence `qrSortSeq f S hn d` is a sorted permutation of `S`. -/
theorem qrSortSeq_perm_and_sortedLE {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (List.ofFn (qrSortSeq f S hn d)).Perm (List.ofFn S) ∧
      (List.ofFn (qrSortSeq f S hn d)).SortedLE := by
  refine ⟨?_, (qrSortSeq_monotone f hf S hn hd).sortedLE_ofFn⟩
  rw [qrSortSeq_eq_comp]
  exact Equiv.Perm.ofFn_comp_perm (qrSortDest f S hn d).symm S

end SortingAndStability

section QuotientBypass

/-- For positive `d`, `⌊m / d⌋ = 0` holds if and only if `d ≥ m + 1`, so `d = m + 1` is the
smallest positive integer divisor satisfying `⌊m / d⌋ = 0` (`main.tex:252`). -/
theorem div_eq_zero_iff_succ_le {m d : ℕ} (hd : 0 < d) :
    m / d = 0 ↔ m + 1 ≤ d := by
  rw [Nat.div_eq_zero_iff]
  omega

/-- Every normalized quotient key is zero iff the maximum quotient `⌊(m - 1) / d⌋` is zero. -/
theorem forall_quotientKey_eq_zero_iff {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) :
    (∀ i : Fin n, quotientKey S hn d i = 0) ↔ (rangePlusOne S hn - 1) / d = 0 := by
  constructor
  · intro hall
    obtain ⟨i, hi⟩ := exists_toNat_sub_minVal_eq S hn
    have h := hall i
    rw [quotientKey_eq_toNat_div, hi] at h
    exact h
  · intro hmax i
    exact Nat.eq_zero_of_le_zero ((quotientKey_le_maxQuot S hn d i).trans hmax.le)

/-- When `⌊m / d⌋ = 0`, every quotient key `q_i` equals zero (`main.tex:126`). -/
theorem quotientKey_eq_zero_of_div_eq_zero {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ}
    (hdiv : rangePlusOne S hn / d = 0) (i : Fin n) :
    quotientKey S hn d i = 0 := by
  have hmax : (rangePlusOne S hn - 1) / d = 0 :=
    Nat.eq_zero_of_le_zero ((Nat.div_le_div_right (Nat.sub_le _ 1)).trans hdiv.le)
  exact (forall_quotientKey_eq_zero_iff S hn d).mpr hmax i

/-- Bypass theorem (`main.tex:126`, Section 3.3, Algorithm 2 line 448): whenever
`⌊(m - 1) / d⌋ = 0` (in particular whenever `⌊m / d⌋ = 0`, such as `d = m + 1`), the quotient
sort pass is the identity permutation, so QR Sort simplifies to the single remainder pass
`S' = f(S, R)`. -/
theorem qrSortDest_eq_remPass_of_maxQuot_eq_zero {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hmax : (rangePlusOne S hn - 1) / d = 0) :
    qrSortDest f S hn d = f S (remainderKey S hn d) := by
  let destR := f S (remainderKey S hn d)
  let S_R := S ∘ destR.symm
  have hconst : ∀ p q : Fin n, quotientKey S_R hn d p = quotientKey S_R hn d q := by
    intro p q
    have hzero : ∀ i : Fin n, quotientKey S_R hn d i = 0 := by
      rw [forall_quotientKey_eq_zero_iff, rangePlusOne_comp_perm]
      exact hmax
    rw [hzero p, hzero q]
  have hid : f S_R (quotientKey S_R hn d) = Equiv.refl (Fin n) :=
    isStableKeySort_eq_refl_of_const (hf S_R (quotientKey S_R hn d)) hconst
  apply Equiv.ext
  intro i
  rw [qrSortDest_apply]
  change (f S_R (quotientKey S_R hn d)) (destR i) = destR i
  rw [hid, Equiv.refl_apply]

/-- When `⌊m / d⌋ = 0` (in particular for `d = m + 1`), the single remainder pass `f(S, R)`
already stably sorts `S`. -/
theorem remPass_isStableKeySort_of_div_eq_zero {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) (hdiv : rangePlusOne S hn / d = 0) :
    IsStableKeySort S (f S (remainderKey S hn d)) := by
  have hmax : (rangePlusOne S hn - 1) / d = 0 :=
    Nat.eq_zero_of_le_zero ((Nat.div_le_div_right (Nat.sub_le _ 1)).trans hdiv.le)
  rw [← qrSortDest_eq_remPass_of_maxQuot_eq_zero f hf S hn hmax]
  exact qrSort_isStableKeySort f hf S hn hd

end QuotientBypass

section SubtractionFree

/-- Unshifted remainder key `s_i mod d` for nonnegative integer sequences (Section 3.4,
`main.tex:259-260`). -/
def rawRemainderKey {n : ℕ} (S : Fin n → ℤ) (d : ℕ) (i : Fin n) : ℕ :=
  (S i).toNat % d

/-- Unshifted quotient key `⌊s_i / d⌋` for nonnegative integer sequences (Section 3.4,
`main.tex:259-260`). -/
def rawQuotientKey {n : ℕ} (S : Fin n → ℤ) (d : ℕ) (i : Fin n) : ℕ :=
  (S i).toNat / d

/-- Two-pass subtraction-free QR Sort destination permutation for nonnegative integer sequences
(Section 3.4, `main.tex:259-260`). -/
def rawQRSortDest {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (d : ℕ) : Equiv.Perm (Fin n) :=
  let destR := f S (rawRemainderKey S d)
  let S_R := S ∘ destR.symm
  let destQ := f S_R (rawQuotientKey S_R d)
  destR.trans destQ

/-- Section 3.4 (`main.tex:259-260`): for a sequence of nonnegative integers, skipping the
`min(S)` subtraction still produces a correct, stable sort. -/
theorem rawQRSort_isStableKeySort {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hnonneg : ∀ i : Fin n, 0 ≤ S i) {d : ℕ} (hd : 0 < d) :
    IsStableKeySort S (rawQRSortDest f S d) := by
  let destR := f S (rawRemainderKey S d)
  let S_R := S ∘ destR.symm
  let destQ := f S_R (rawQuotientKey S_R d)
  have hR : IsStableKeySort (rawRemainderKey S d) destR := hf S (rawRemainderKey S d)
  have hQ : IsStableKeySort (rawQuotientKey S_R d) destQ := hf S_R (rawQuotientKey S_R d)
  have hQ_eval : ∀ k : Fin n, rawQuotientKey S_R d (destR k) = rawQuotientKey S d k := by
    intro k
    change (S (destR.symm (destR k))).toNat / d = (S k).toNat / d
    rw [Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro i j hs
    have hi0 := hnonneg i
    have hj0 := hnonneg j
    have hlt_nat : (S i).toNat < (S j).toNat := by omega
    have hq_le : rawQuotientKey S d i ≤ rawQuotientKey S d j :=
      Nat.div_le_div_right hlt_nat.le
    change destQ (destR i) < destQ (destR j)
    rcases lt_or_ge (rawRemainderKey S d i) (rawRemainderKey S d j) with hr_lt | hr_ge
    · have hposR := hR.lt_key i j hr_lt
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · exact hQ.lt_key (destR i) (destR j) (by rw [hQ_eval, hQ_eval]; exact hq_lt)
      · exact hQ.stable (destR i) (destR j) hposR (by rw [hQ_eval, hQ_eval, hq_eq])
    · have hq_lt : rawQuotientKey S d i < rawQuotientKey S d j := by
        have hdi := Nat.div_add_mod (S i).toNat d
        have hdj := Nat.div_add_mod (S j).toNat d
        have hmul : d * rawQuotientKey S d i < d * rawQuotientKey S d j := by
          unfold rawQuotientKey
          unfold rawRemainderKey at hr_ge
          omega
        exact (mul_lt_mul_iff_right₀ hd).mp hmul
      exact hQ.lt_key (destR i) (destR j) (by rw [hQ_eval, hQ_eval]; exact hq_lt)
  · intro i j hij hs
    have hr_eq : rawRemainderKey S d i = rawRemainderKey S d j := by
      simp only [rawRemainderKey, hs]
    have hq_eq : rawQuotientKey S_R d (destR i) = rawQuotientKey S_R d (destR j) := by
      rw [hQ_eval, hQ_eval]
      simp only [rawQuotientKey, hs]
    change destQ (destR i) < destQ (destR j)
    exact hQ.stable (destR i) (destR j) (hR.stable i j hij hr_eq) hq_eq

/-- Section 3.4 (`main.tex:260`): subtracting `min(S)` never requires more quotient counting bins
than subtraction-free sorting on nonnegative sequences. -/
theorem normalized_quotientBins_le_raw {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n)
    (hnonneg : ∀ i : Fin n, 0 ≤ S i) (d : ℕ) :
    (rangePlusOne S hn - 1) / d + 1 ≤ (maxVal S hn).toNat / d + 1 := by
  have hmin0 : 0 ≤ minVal S hn := by
    obtain ⟨i, hi⟩ := exists_eq_minVal S hn
    rw [← hi]
    exact hnonneg i
  have hmax := minVal_le_maxVal S hn
  have hcoe := coe_rangePlusOne S hn
  have hsub : rangePlusOne S hn - 1 ≤ (maxVal S hn).toNat := by omega
  exact Nat.add_le_add_right (Nat.div_le_div_right hsub) 1

/-- Section 3.4 (`main.tex:260`): when `min(S) ≥ d > 0`, subtraction-free sorting allocates
strictly more quotient bins than normalized QR Sort. -/
theorem normalized_quotientBins_lt_raw {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n)
    {d : ℕ} (hd : 0 < d) (hmin : (d : ℤ) ≤ minVal S hn) :
    (rangePlusOne S hn - 1) / d + 1 < (maxVal S hn).toNat / d + 1 := by
  have hmax := minVal_le_maxVal S hn
  have hcoe := coe_rangePlusOne S hn
  have hadd : rangePlusOne S hn - 1 + d ≤ (maxVal S hn).toNat := by omega
  have hstep : (rangePlusOne S hn - 1) / d + 1 ≤ (rangePlusOne S hn - 1 + d) / d := by
    rw [Nat.add_div_right _ hd]
  exact Nat.add_lt_add_right
    (lt_of_lt_of_le (Nat.lt_succ_self _) (hstep.trans (Nat.div_le_div_right hadd))) 1

end SubtractionFree

section BitwiseSubstitution

/-- Bitwise remainder key `(s_i - min(S)) & (2^c - 1)` for power-of-two divisor `d = 2^c`
(Equation (12), `main.tex:268`). -/
def bitwiseRemainderKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) (i : Fin n) : ℕ :=
  (S i - minVal S hn).toNat &&& (2 ^ c - 1)

/-- Bitwise quotient key `(s_i - min(S)) >> c` for power-of-two divisor `d = 2^c`
(Equation (13), `main.tex:272`). -/
def bitwiseQuotientKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) (i : Fin n) : ℕ :=
  (S i - minVal S hn).toNat >>> c

/-- Equation (12) (`\label{equation_rem}`, `main.tex:268`): bitwise AND with `2^c - 1` computes
the exact normalized remainder modulo `d = 2^c`. -/
theorem bitwiseRemainderKey_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) (i : Fin n) :
    bitwiseRemainderKey S hn c i = remainderKey S hn (2 ^ c) i := by
  rw [remainderKey_eq_toNat_mod]
  unfold bitwiseRemainderKey
  exact Nat.and_two_pow_sub_one_eq_mod _ c

/-- Equation (13) (`\label{equation_quot}`, `main.tex:272`): logical right shift by `c` bits
computes the exact normalized quotient by `d = 2^c`. -/
theorem bitwiseQuotientKey_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) (i : Fin n) :
    bitwiseQuotientKey S hn c i = quotientKey S hn (2 ^ c) i := by
  rw [quotientKey_eq_toNat_div]
  unfold bitwiseQuotientKey
  exact Nat.shiftRight_eq_div_pow _ c

/-- Two-pass QR Sort destination permutation using bitwise key extraction for `d = 2^c`
(Section 3.5, `main.tex:262-273`). -/
def bitwiseQRSortDest {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) : Equiv.Perm (Fin n) :=
  let destR := f S (bitwiseRemainderKey S hn c)
  let S_R := S ∘ destR.symm
  let destQ := f S_R (bitwiseQuotientKey S_R hn c)
  destR.trans destQ

/-- Section 3.5 (`main.tex:262-273`): bitwise QR Sort for `d = 2^c` produces the exact same
destination permutation as division/modulo QR Sort. -/
theorem bitwiseQRSortDest_eq_qrSortDest {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) :
    bitwiseQRSortDest f S hn c = qrSortDest f S hn (2 ^ c) := by
  have hR : bitwiseRemainderKey S hn c = remainderKey S hn (2 ^ c) :=
    funext (bitwiseRemainderKey_eq S hn c)
  have hQ : ∀ T : Fin n → ℤ, bitwiseQuotientKey T hn c = quotientKey T hn (2 ^ c) :=
    fun T => funext (bitwiseQuotientKey_eq T hn c)
  apply Equiv.ext
  intro i
  rw [qrSortDest_apply]
  change f (S ∘ (f S (bitwiseRemainderKey S hn c)).symm)
      (bitwiseQuotientKey (S ∘ (f S (bitwiseRemainderKey S hn c)).symm) hn c)
      (f S (bitwiseRemainderKey S hn c) i) = _
  simp only [hR, hQ]

/-- Bitwise QR Sort for any power-of-two divisor `d = 2^c` is correct and stable. -/
theorem bitwiseQRSort_isStableKeySort {n : ℕ}
    (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (hf : ∀ (T : Fin n → ℤ) (K : Fin n → ℕ), IsStableKeySort K (f T K))
    (S : Fin n → ℤ) (hn : 0 < n) (c : ℕ) :
    IsStableKeySort S (bitwiseQRSortDest f S hn c) := by
  rw [bitwiseQRSortDest_eq_qrSortDest]
  exact qrSort_isStableKeySort f hf S hn (Nat.two_pow_pos c)

end BitwiseSubstitution

end Papers.arxiv_2411_07526
