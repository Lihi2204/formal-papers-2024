module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01435.BaseClassification

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Recurringly Nilpotent & Bounded Sequences

Formalization of Section 4.2 (`Recurringly Nilpotent Polynomials over \mathbb{Z}`) of Sayak
Sengupta's *Nilpotent polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`), covering the
finite-orbit remark, Theorem 4.7, Remark 4.8, Theorems 4.9 and 4.10, and Corollary 4.11.

## Main declarations

* `finite_range_of_isRecurringlyNilpotentSeq`, `finite_orbit_of_isRecurringlyNilpotentSeq`,
  `zero_mem_periodicPts_and_preperiodic_of_isRecurringlyNilpotentSeq` (**Section 4.2 Remark**): a
  recurringly nilpotent integer polynomial sequence has finite range and finite orbit at `r 0`, `0`
  is a periodic point, and `r 0` reaches a periodic point under iteration.
* `eq_zero_of_ge_of_zero_succ`, `eq_zero_add_two_mul_of_zero_add_two`,
  `eq_add_two_mul_add_one_of_zero_add_two`, `isRecurringlyNilpotentSeq_iff_exists_zero_pair`
  (**Theorem 4.7**), `exists_minimal_zero_form_of_recurringlyNilpotent`: characterization of
  recurringly nilpotent polynomial sequences via `r m = r (m + 1) = 0` (Eq. `(4.4)`) or
  `r m = r (m + 2) = 0` (Eq. `(4.5)`), together with minimal-zero-index decomposition.
* `bdd_of_isRecurringlyNilpotentSeq` (**Remark 4.8**): every recurringly nilpotent integer
  polynomial sequence is bounded.
* `recurringlyNilpotent_form44_cases`, `recurringlyNilpotent_form44_unique`,
  `exists_generatesSeq_form44` (**Theorem 4.9**): complete classification, mutual exclusivity,
  and realization of recurringly nilpotent polynomial sequences of form `(4.4)`.
* `recurringlyNilpotent_form45_cases`, `exists_generatesSeq_form45`,
  `counterexample_form45_nonminimal_m` (**Theorem 4.10**): complete classification and realization
  of recurringly nilpotent polynomial sequences of form `(4.5)` with minimal zero index `m`.
* `IsBoundedPolynomialSeqForm`, `isBoundedPolynomialSeqForm_def`,
  `bounded_polynomialSeq_classification`, `isPolynomialSeq_and_bdd_of_boundedPolynomialSeqForm`,
  `isPolynomialSeq_and_bdd_iff_isBoundedPolynomialSeqForm` (**Corollary 4.11**): exact 7-form
  classification of all bounded integer polynomial sequences.

## Source correspondence

* Section 4.2, Remark (finite orbit, `main.tex:646`): `finite_range_of_isRecurringlyNilpotentSeq`,
  `finite_orbit_of_isRecurringlyNilpotentSeq`,
  `zero_mem_periodicPts_and_preperiodic_of_isRecurringlyNilpotentSeq`.
* Section 4.2, `Theorem 4.7` (`main.tex:653-660`) and Eqs. `(4.4)`–`(4.5)` (`main.tex:664-670`):
  `eq_zero_of_ge_of_zero_succ`, `eq_zero_add_two_mul_of_zero_add_two`,
  `eq_add_two_mul_add_one_of_zero_add_two`, `isRecurringlyNilpotentSeq_iff_exists_zero_pair`,
  `exists_minimal_zero_form_of_recurringlyNilpotent`.
* Section 4.2, `Remark 4.8` (`main.tex:675-677`): `bdd_of_isRecurringlyNilpotentSeq`.
* Section 4.2, `Theorem 4.9` (`main.tex:682-692`): `recurringlyNilpotent_form44_cases`,
  `recurringlyNilpotent_form44_unique`, `exists_generatesSeq_form44`.
* Section 4.2, `Theorem 4.10` (`main.tex:703-716`): `recurringlyNilpotent_form45_cases`,
  `exists_generatesSeq_form45`, `counterexample_form45_nonminimal_m`.
* Section 4.2, `Corollary 4.11` (`main.tex:768-787`): `IsBoundedPolynomialSeqForm`,
  `isBoundedPolynomialSeqForm_def`, `bounded_polynomialSeq_classification`,
  `isPolynomialSeq_and_bdd_of_boundedPolynomialSeqForm`,
  `isPolynomialSeq_and_bdd_iff_isBoundedPolynomialSeqForm`.

## Formalization Notes

* Theorem 4.10 (`main.tex:703-716`) states the classification for sequences of form `(4.5)` with `m`
  being the minimal zero index (`r i ≠ 0` for `i < m` and `r (m + 1) ≠ 0`, as constructed in the
  proof of Theorem 4.7 and used in Cases 1–5); without minimal `m`, `m > 3` occurs
  (`counterexample_form45_nonminimal_m`). See `Papers/arxiv_2401_01435/README.md` (Formalization
  Notes).
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section RecurringlyNilpotent

/-- A recurringly nilpotent integer polynomial sequence takes only finitely many values. -/
lemma finite_range_of_isRecurringlyNilpotentSeq {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hrec : IsRecurringlyNilpotentSeq r) :
    (Set.range r).Finite := by
  obtain ⟨⟨m, hm⟩, p, hp0, hper⟩ := (isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero hu).mp hrec
  refine (Finset.finite_toSet (Finset.image r (Finset.range (m + p)))).subset ?_
  rintro _ ⟨n, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  by_cases hn : n < m
  · exact ⟨n, by omega, rfl⟩
  · have hnm : m ≤ n := Nat.le_of_not_lt hn
    let k := (n - m) / p
    let j := (n - m) % p
    have hj_lt : j < p := Nat.mod_lt _ hp0
    have hdecomp : n = m + (k * p + j) := by
      calc n = m + (n - m) := (Nat.add_sub_cancel' hnm).symm
        _ = m + (p * k + j) := by rw [← Nat.div_add_mod (n - m) p]
        _ = m + (k * p + j) := by rw [mul_comm]
    refine ⟨m + j, by omega, ?_⟩
    symm
    calc r n = r (m + (k * p + j)) := by rw [hdecomp]
      _ = (fun x ↦ u.eval x)^[j + (k * p + m)] (r 0) := by
        rw [← hu (m + (k * p + j)), show m + (k * p + j) = j + (k * p + m) by omega]
      _ = (fun x ↦ u.eval x)^[j]
          ((fun x ↦ u.eval x)^[k * p] ((fun x ↦ u.eval x)^[m] (r 0))) := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
      _ = (fun x ↦ u.eval x)^[j] 0 := by rw [hu m, hm, hper.const_mul k]
      _ = (fun x ↦ u.eval x)^[j + m] (r 0) := by
        rw [Function.iterate_add_apply, hu m, hm]
      _ = r (m + j) := by rw [add_comm j m, hu (m + j)]

/-- The orbit of a generating polynomial `u` at `r 0` is finite whenever `r` is recurringly
nilpotent. -/
lemma finite_orbit_of_isRecurringlyNilpotentSeq {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hrec : IsRecurringlyNilpotentSeq r) :
    (orbit u (r 0)).Finite := by
  refine (finite_range_of_isRecurringlyNilpotentSeq hu hrec).subset ?_
  intro z hz
  rw [mem_orbit_iff] at hz
  obtain ⟨n, _, hn⟩ := hz
  exact ⟨n, (hu n).symm.trans hn⟩

/-- If `u` generates a recurringly nilpotent sequence `r`, then `0` is a periodic point of `u` and
`r 0` is pre-periodic under `u` (some iterate of `r 0` lies in `Function.periodicPts`). -/
theorem zero_mem_periodicPts_and_preperiodic_of_isRecurringlyNilpotentSeq {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hrec : IsRecurringlyNilpotentSeq r) :
    0 ∈ Function.periodicPts (fun x ↦ u.eval x) ∧
    ∃ m : ℕ, (fun x ↦ u.eval x)^[m] (r 0) ∈ Function.periodicPts (fun x ↦ u.eval x) := by
  obtain ⟨⟨m, hm⟩, p, hp0, hper⟩ := (isRecurringlyNilpotentSeq_iff_isPeriodicPt_zero hu).mp hrec
  have hz : 0 ∈ Function.periodicPts (fun x ↦ u.eval x) := ⟨p, hp0, hper⟩
  exact ⟨hz, m, by rwa [hu m, hm]⟩

/-- If `u` generates `r` and `r m = r (m + 1) = 0`, then `r n = 0` for all `n ≥ m`. -/
lemma eq_zero_of_ge_of_zero_succ {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hm0 : r m = 0) (hm1 : r (m + 1) = 0) :
    ∀ n : ℕ, m ≤ n → r n = 0 := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu0 : u.eval 0 = 0 := by
    calc u.eval 0 = u.eval (r m) := by rw [hm0]
      _ = r (m + 1) := hstep m
      _ = 0 := hm1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm0
  | succ k _ ih => rw [← hstep k, ih, hu0]

/-- If `u` generates `r` and `r m = r (m + 2) = 0`, then `r (m + 2 * k) = 0` for all `k : ℕ`. -/
lemma eq_zero_add_two_mul_of_zero_add_two {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hm0 : r m = 0) (hm2 : r (m + 2) = 0) :
    ∀ k : ℕ, r (m + 2 * k) = 0 := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu2 : u.eval (u.eval 0) = 0 := by
    calc u.eval (u.eval 0) = u.eval (u.eval (r m)) := by rw [hm0]
      _ = u.eval (r (m + 1)) := by rw [hstep m]
      _ = r (m + 2) := hstep (m + 1)
      _ = 0 := hm2
  intro k
  induction k with
  | zero => simpa using hm0
  | succ j ih =>
    rw [show m + 2 * (j + 1) = (m + 2 * j + 1) + 1 by omega]
    rw [← hstep (m + 2 * j + 1), ← hstep (m + 2 * j), ih, hu2]

/-- If `u` generates `r` and `r m = r (m + 2) = 0`, then `r (m + 2 * k + 1) = r (m + 1)` for all
`k : ℕ`. -/
lemma eq_add_two_mul_add_one_of_zero_add_two {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hm0 : r m = 0) (hm2 : r (m + 2) = 0) :
    ∀ k : ℕ, r (m + 2 * k + 1) = r (m + 1) := by
  have hstep := generatesSeq_iff_succ.mp hu
  have heven := eq_zero_add_two_mul_of_zero_add_two hu hm0 hm2
  intro k
  rw [← hstep (m + 2 * k), heven k, ← hm0, hstep m]

/-- A polynomial sequence generated by `u` is recurringly nilpotent if and only if there exists
`m > 0` with `r m = r (m + 1) = 0` or `r m = r (m + 2) = 0`. -/
theorem isRecurringlyNilpotentSeq_iff_exists_zero_pair {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) :
    IsRecurringlyNilpotentSeq r ↔
      ∃ m : ℕ, 0 < m ∧ ((r m = 0 ∧ r (m + 1) = 0) ∨ (r m = 0 ∧ r (m + 2) = 0)) := by
  rw [isRecurringlyNilpotentSeq_iff_forall_exists_gt]
  constructor
  · intro hinf
    obtain ⟨m, hm_pos, hm⟩ := hinf 0
    obtain ⟨q, hqm, hq⟩ := hinf m
    have hu_nil : u ∈ nilpotentSet 0 := by
      refine ⟨q - m, Nat.sub_pos_of_lt hqm, ?_⟩
      calc (fun x ↦ u.eval x)^[q - m] 0
          = (fun x ↦ u.eval x)^[q - m] ((fun x ↦ u.eval x)^[m] (r 0)) := by rw [hu m, hm]
        _ = (fun x ↦ u.eval x)^[q] (r 0) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hqm.le]
        _ = 0 := by rw [hu q, hq]
    let p := nilpotencyIndex u 0
    have hp_pos : 0 < p := nilpotencyIndex_pos hu_nil
    have hp_le : p ≤ 2 := nilpotencyIndex_le_two_of_mem_zero hu_nil
    have hp_zero : r (m + p) = 0 := by
      rw [← hu (m + p), add_comm m p, Function.iterate_add_apply, hu m, hm]
      exact iterate_eval_nilpotencyIndex hu_nil
    refine ⟨m, hm_pos, ?_⟩
    rcases show p = 1 ∨ p = 2 by omega with hp1 | hp2
    · left; exact ⟨hm, by rwa [hp1] at hp_zero⟩
    · right; exact ⟨hm, by rwa [hp2] at hp_zero⟩
  · rintro ⟨m, _, ⟨hm0, hm1⟩ | ⟨hm0, hm2⟩⟩ N
    · refine ⟨max m (N + 1), by omega, ?_⟩
      exact eq_zero_of_ge_of_zero_succ hu hm0 hm1 _ (le_max_left m (N + 1))
    · refine ⟨m + 2 * (N + 1), by omega, ?_⟩
      exact eq_zero_add_two_mul_of_zero_add_two hu hm0 hm2 (N + 1)

/-- Taking `m` minimal with `r m = 0`, every recurringly nilpotent polynomial sequence splits into
the permanently zero tail `∀ n ≥ m, r n = 0` or the alternating zero tail with `r (m + 1) ≠ 0` and
`∀ k, r (m + 2 * k) = 0`. -/
lemma exists_minimal_zero_form_of_recurringlyNilpotent {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hrec : IsRecurringlyNilpotentSeq r) :
    ∃ m : ℕ, (∀ i : ℕ, i < m → r i ≠ 0) ∧
      ((∀ n : ℕ, m ≤ n → r n = 0) ∨
       (r m = 0 ∧ r (m + 1) ≠ 0 ∧ ∀ k : ℕ, r (m + 2 * k) = 0)) := by
  classical
  have hhit : ∃ k : ℕ, r k = 0 := by
    obtain ⟨k, _, hk⟩ := isRecurringlyNilpotentSeq_iff_forall_exists_gt.mp hrec 0
    exact ⟨k, hk⟩
  let m := Nat.find hhit
  have hm0 : r m = 0 := Nat.find_spec hhit
  have hpre : ∀ i : ℕ, i < m → r i ≠ 0 := fun i hi ↦ Nat.find_min hhit hi
  refine ⟨m, hpre, ?_⟩
  by_cases hm1 : r (m + 1) = 0
  · left
    exact eq_zero_of_ge_of_zero_succ hu hm0 hm1
  · right
    obtain ⟨q, hqm, hq⟩ := isRecurringlyNilpotentSeq_iff_forall_exists_gt.mp hrec m
    have hu_nil : u ∈ nilpotentSet 0 := by
      refine ⟨q - m, Nat.sub_pos_of_lt hqm, ?_⟩
      calc (fun x ↦ u.eval x)^[q - m] 0
          = (fun x ↦ u.eval x)^[q - m] ((fun x ↦ u.eval x)^[m] (r 0)) := by rw [hu m, hm0]
        _ = (fun x ↦ u.eval x)^[q] (r 0) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hqm.le]
        _ = 0 := by rw [hu q, hq]
    have hp_pos : 0 < nilpotencyIndex u 0 := nilpotencyIndex_pos hu_nil
    have hp_le : nilpotencyIndex u 0 ≤ 2 := nilpotencyIndex_le_two_of_mem_zero hu_nil
    have hp_ne1 : nilpotencyIndex u 0 ≠ 1 := by
      intro h1
      apply hm1
      rw [← generatesSeq_iff_succ.mp hu m, hm0]
      exact nilpotencyIndex_eq_one_iff.mp h1
    have hp2 : nilpotencyIndex u 0 = 2 := by omega
    have hm2 : r (m + 2) = 0 := by
      rw [← hu (m + 2), add_comm m 2, Function.iterate_add_apply, hu m, hm0, ← hp2]
      exact iterate_eval_nilpotencyIndex hu_nil
    exact ⟨hm0, hm1, eq_zero_add_two_mul_of_zero_add_two hu hm0 hm2⟩

/-- Every recurringly nilpotent integer polynomial sequence is bounded. -/
lemma bdd_of_isRecurringlyNilpotentSeq {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hrec : IsRecurringlyNilpotentSeq r) :
    ∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B := by
  obtain ⟨m, _, htail⟩ := exists_minimal_zero_form_of_recurringlyNilpotent hu hrec
  refine ⟨∑ i ∈ Finset.range (m + 2), |r i|, fun n ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (m + 2), |r i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hn : n < m + 2
  · exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i)) (Finset.mem_range.mpr hn)
  · rcases htail with h44 | ⟨hm0, _, h45⟩
    · rw [h44 n (by omega), abs_zero]
      exact hsum_nonneg
    · have hmod := Nat.div_add_mod (n - m) 2
      rcases Nat.mod_two_eq_zero_or_one (n - m) with h0 | h1
      · have hn_eq : n = m + 2 * ((n - m) / 2) := by omega
        rw [hn_eq, h45 _, abs_zero]
        exact hsum_nonneg
      · have hn_eq : n = m + 2 * ((n - m) / 2) + 1 := by omega
        have hodd := eq_add_two_mul_add_one_of_zero_add_two hu hm0 (h45 1) ((n - m) / 2)
        rw [hn_eq, hodd]
        exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i))
          (Finset.mem_range.mpr (by omega))

end RecurringlyNilpotent

section ClassificationHelpers

private lemma generatesSeq_const_tail {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ} {a : ℤ}
    (hinit : ∀ i : ℕ, i < m → u.eval (r i) = r (i + 1))
    (htail : ∀ n : ℕ, m ≤ n → r n = a) (ha : u.eval a = a) :
    GeneratesSeq u r := by
  rw [generatesSeq_iff_succ]
  intro n
  by_cases hn : n < m
  · exact hinit n hn
  · have hmn : m ≤ n := Nat.le_of_not_lt hn
    rw [htail n hmn, htail (n + 1) (by omega), ha]

private lemma generatesSeq_alt_tail {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ} {a b : ℤ}
    (hinit : ∀ i : ℕ, i < m → u.eval (r i) = r (i + 1))
    (heven : ∀ k : ℕ, r (m + 2 * k) = a) (hodd : ∀ k : ℕ, r (m + 2 * k + 1) = b)
    (ha : u.eval a = b) (hb : u.eval b = a) :
    GeneratesSeq u r := by
  rw [generatesSeq_iff_succ]
  intro n
  by_cases hn : n < m
  · exact hinit n hn
  · have hmn : m ≤ n := Nat.le_of_not_lt hn
    have hmod := Nat.div_add_mod (n - m) 2
    rcases Nat.mod_two_eq_zero_or_one (n - m) with h0 | h1
    · have hn0 : n = m + 2 * ((n - m) / 2) := by omega
      have hn1 : n + 1 = m + 2 * ((n - m) / 2) + 1 := by omega
      have hl : u.eval (r n) = b := by rw [hn0, heven _, ha]
      have hr : r (n + 1) = b := by rw [hn1, hodd _]
      exact hl.trans hr.symm
    · have hn0 : n = m + 2 * ((n - m) / 2) + 1 := by omega
      have hn1 : n + 1 = m + 2 * ((n - m) / 2 + 1) := by omega
      have hl : u.eval (r n) = a := by rw [hn0, hodd _, hb]
      have hr : r (n + 1) = a := by rw [hn1, heven _]
      exact hl.trans hr.symm

private lemma generatesSeq_negConj {u : ℤ[X]} {r : ℕ → ℤ} (hu : GeneratesSeq u r) :
    GeneratesSeq (negConj u) (fun n ↦ -r n) := by
  rw [generatesSeq_iff_succ] at hu ⊢
  intro n
  simp [eval_negConj, hu n]

private lemma generatesSeq_shift {u : ℤ[X]} {r : ℕ → ℤ} (hu : GeneratesSeq u r) (k : ℕ) :
    GeneratesSeq u (fun n ↦ r (n + k)) := by
  rw [generatesSeq_iff_succ] at hu ⊢
  intro n
  simpa [Nat.succ_add] using hu (n + k)

private lemma generatesSeq_comp_add {u : ℤ[X]} {r : ℕ → ℤ} (hu : GeneratesSeq u r) (S : ℤ) :
    GeneratesSeq (u.comp (X + C S) - C S) (fun n ↦ r n - S) := by
  rw [generatesSeq_iff_succ] at hu ⊢
  intro n
  simp [eval_comp, hu n]

private lemma generatesSeq_comp_sub {v : ℤ[X]} {r : ℕ → ℤ} {S : ℤ}
    (hv : GeneratesSeq v (fun n ↦ r n - S)) :
    GeneratesSeq (v.comp (X - C S) + C S) r := by
  rw [generatesSeq_iff_succ] at hv ⊢
  intro n
  have hn := hv n
  simp only [eval_add, eval_comp, eval_sub, eval_X, eval_C]
  linarith

private lemma eq_one_or_neg_one_of_dvd_one {a : ℤ} (h : a ∣ 1) :
    a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp (isUnit_of_dvd_one h)

private lemma eq_one_or_neg_one_of_mul_eq_one {a b : ℤ} (h : a * b = 1) :
    a = 1 ∨ a = -1 :=
  eq_one_or_neg_one_of_dvd_one ⟨b, h.symm⟩

private lemma eq_one_or_neg_one_of_dvd_pm_one {a ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : a ∣ ε) :
    a = 1 ∨ a = -1 := by
  rcases hε with rfl | rfl
  · exact eq_one_or_neg_one_of_dvd_one h
  · exact eq_one_or_neg_one_of_dvd_one (dvd_neg.mp h)

private lemma sq_eq_one_of_pm_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private lemma abs_add_mul_le (S c ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    |S + c * ε| ≤ |S| + |c| := by
  have h := abs_add_le S (c * ε)
  rcases hε with rfl | rfl
  · simpa only [mul_one] using h
  · simpa only [mul_neg, mul_one, abs_neg] using h

end ClassificationHelpers

section Form44Classification

/-- Classification of recurringly nilpotent integer polynomial sequences of form `(4.4)`:
`m = 0` (the zero sequence), `m = 1` (`r 0 ≠ 0` arbitrary), or `m = 2` (`r 0 ∣ 2` and
`r 1 = 2 * r 0`). -/
theorem recurringlyNilpotent_form44_cases {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hpre : ∀ i : ℕ, i < m → r i ≠ 0)
    (hpost : ∀ n : ℕ, m ≤ n → r n = 0) :
    (m = 0 ∧ ∀ n : ℕ, r n = 0) ∨
    (m = 1 ∧ r 0 ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → r n = 0) ∨
    (m = 2 ∧ r 0 ≠ 0 ∧ r 0 ∣ 2 ∧ r 1 = 2 * r 0 ∧ ∀ n : ℕ, 2 ≤ n → r n = 0) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · left
    exact ⟨rfl, fun n ↦ hpost n (Nat.zero_le n)⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hr0 : r 0 ≠ 0 := hpre 0 hm_pos
    have hu0 : u.eval 0 = 0 := by
      have hstep := generatesSeq_iff_succ.mp hu
      calc u.eval 0 = u.eval (r m) := by rw [hpost m le_rfl]
        _ = r (m + 1) := hstep m
        _ = 0 := hpost (m + 1) (by omega)
    obtain ⟨v, hv⟩ :=
      exists_scaleDiv_of_dvd_eval_zero u (a := r 0) (by rw [hu0]; exact dvd_zero _)
    have hv0 : v.eval 0 = 0 := by
      have h := congrArg (fun f : ℤ[X] ↦ f.eval 0) hv
      simp only [eval_mul, eval_C, eval_comp, eval_X, mul_zero, hu0] at h
      exact (mul_eq_zero.mp h).resolve_left hr0
    have hu_mem : u ∈ nilpotentIndexSet (r 0) m := by
      rw [mem_nilpotentIndexSet_iff_pos hm_pos]
      refine ⟨?_, ?_⟩
      · rw [hu m, hpost m le_rfl]
      · intro k _ hkm
        rw [hu k]
        exact hpre k hkm
    have hv_mem : v ∈ nilpotentIndexSet 1 m := by
      have h := scaleDiv_mem_nilpotentIndexSet (b := 1) hr0 hv hm_pos hu_mem (by simp)
      simpa using h
    rw [mem_nilpotentIndexSet_one_iff] at hv_mem
    rcases hv_mem with ⟨rfl, _, _⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩
    · right; left
      exact ⟨rfl, hr0, hpost⟩
    · right; right
      have hv1 : v.eval 1 = 2 := by
        rw [hp]
        simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
        ring
      have hr1 : r 1 = 2 * r 0 := by
        have hstep := generatesSeq_iff_succ.mp hu 0
        have he := congrArg (fun f : ℤ[X] ↦ f.eval 1) hv
        simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, hv1] at he
        linarith
      have hr0_ne_r1 : r 0 ≠ r 1 := by omega
      let f : ℤ[X] := -C 2 * X + C (4 * r 0)
      have ha : u.eval (r 0) = f.eval (r 0) := by
        rw [generatesSeq_iff_succ.mp hu 0, hr1]
        simp only [f, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        ring
      have hb : u.eval (r 1) = f.eval (r 1) := by
        rw [generatesSeq_iff_succ.mp hu 1, hpost 2 le_rfl, hr1]
        simp only [f, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        ring
      obtain ⟨P, hP⟩ := poly_eq_add_mul2 hr0_ne_r1 ha hb
      have he0 := congrArg (fun g : ℤ[X] ↦ g.eval 0) hP
      simp only [hu0, f, hr1, eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_X] at he0
      have hmul : r 0 * (4 + 2 * r 0 * P.eval 0) = 0 := by linarith
      have hfac := (mul_eq_zero.mp hmul).resolve_left hr0
      have hdvd : r 0 ∣ 2 := ⟨-P.eval 0, by linarith⟩
      exact ⟨rfl, hr0, hdvd, hr1, hpost⟩
    · exfalso
      have he0 := congrArg (fun g : ℤ[X] ↦ g.eval 0) hp
      rw [hv0] at he0
      simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_pow, eval_C, eval_X] at he0
      omega

/-- Mutual exclusivity and exhaustiveness of the three cases in
`recurringlyNilpotent_form44_cases`: under the minimal zero-tail hypotheses for form `(4.4)`,
exactly one of the three cases holds. -/
theorem recurringlyNilpotent_form44_unique {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hpre : ∀ i : ℕ, i < m → r i ≠ 0)
    (hpost : ∀ n : ℕ, m ≤ n → r n = 0) :
    ((m = 0 ∧ ∀ n : ℕ, r n = 0) ∧
      ¬(m = 1 ∧ r 0 ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → r n = 0) ∧
      ¬(m = 2 ∧ r 0 ≠ 0 ∧ r 0 ∣ 2 ∧ r 1 = 2 * r 0 ∧ ∀ n : ℕ, 2 ≤ n → r n = 0)) ∨
    (¬(m = 0 ∧ ∀ n : ℕ, r n = 0) ∧
      (m = 1 ∧ r 0 ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → r n = 0) ∧
      ¬(m = 2 ∧ r 0 ≠ 0 ∧ r 0 ∣ 2 ∧ r 1 = 2 * r 0 ∧ ∀ n : ℕ, 2 ≤ n → r n = 0)) ∨
    (¬(m = 0 ∧ ∀ n : ℕ, r n = 0) ∧
      ¬(m = 1 ∧ r 0 ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → r n = 0) ∧
      (m = 2 ∧ r 0 ≠ 0 ∧ r 0 ∣ 2 ∧ r 1 = 2 * r 0 ∧ ∀ n : ℕ, 2 ≤ n → r n = 0)) := by
  rcases recurringlyNilpotent_form44_cases hu hpre hpost with h0 | h1 | h2
  · left
    refine ⟨h0, fun h ↦ ?_, fun h ↦ ?_⟩ <;> exact absurd (h0.1.symm.trans h.1) (by decide)
  · right; left
    refine ⟨fun h ↦ ?_, h1, fun h ↦ ?_⟩ <;> exact absurd (h1.1.symm.trans h.1) (by decide)
  · right; right
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, h2⟩ <;> exact absurd (h2.1.symm.trans h.1) (by decide)

/-- Realizability of all three cases in the form-`(4.4)` classification by explicit integer
polynomials. -/
theorem exists_generatesSeq_form44 :
    (∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧ ∀ n : ℕ, r n = 0) ∧
    (∀ r₀ : ℤ, r₀ ≠ 0 → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      r 0 = r₀ ∧ (∀ i : ℕ, i < 1 → r i ≠ 0) ∧ (∀ n : ℕ, 1 ≤ n → r n = 0)) ∧
    (∀ r₀ : ℤ, r₀ ≠ 0 → r₀ ∣ 2 → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      r 0 = r₀ ∧ r 1 = 2 * r₀ ∧ (∀ i : ℕ, i < 2 → r i ≠ 0) ∧
      (∀ n : ℕ, 2 ≤ n → r n = 0)) := by
  refine ⟨⟨0, fun _ ↦ 0, ?_, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rw [generatesSeq_iff_succ]
    intro n
    simp
  · intro r₀ hr₀
    let r : ℕ → ℤ := fun n ↦ if n = 0 then r₀ else 0
    refine ⟨X * (X - C r₀), r, ?_, rfl, ?_, ?_⟩
    · refine generatesSeq_const_tail (m := 1) (a := 0) ?_ (fun n hn ↦ ?_) (by simp)
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [r]
      · simp [r, show n ≠ 0 by omega]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [r] using hr₀
    · intro n hn
      simp [r, show n ≠ 0 by omega]
  · intro r₀ hr₀ hdvd
    obtain ⟨c, hc⟩ := hdvd
    let r : ℕ → ℤ := fun n ↦ if n = 0 then r₀ else if n = 1 then 2 * r₀ else 0
    let u : ℤ[X] := -C 2 * X + C (4 * r₀) - C c * (X - C r₀) * (X - C (2 * r₀))
    refine ⟨u, r, ?_, rfl, rfl, ?_, ?_⟩
    · refine generatesSeq_const_tail (m := 2) (a := 0) ?_ (fun n hn ↦ ?_) ?_
      · intro i hi
        rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
          simp [r, u] <;> ring
      · simp [r, show n ≠ 0 by omega, show n ≠ 1 by omega]
      · simp only [u, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        calc -2 * 0 + 4 * r₀ - c * (0 - r₀) * (0 - 2 * r₀)
            = 4 * r₀ - 2 * (r₀ * c) * r₀ := by ring
          _ = 4 * r₀ - 2 * 2 * r₀ := by rw [← hc]
          _ = 0 := by ring
    · intro i hi
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · simpa [r] using hr₀
      · simp [r]; omega
    · intro n hn
      simp [r, show n ≠ 0 by omega, show n ≠ 1 by omega]

end Form44Classification

section Form45Classification

private lemma exists_poly_form45 {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hm0 : r m = 0) (hm1 : r (m + 1) ≠ 0) (hm2 : r (m + 2) = 0) :
    ∃ p : ℤ[X], u = (X - C (r (m + 1))) * (X * p - 1) := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu0 : u.eval 0 = r (m + 1) := by
    rw [← hm0, hstep m]
  have hu2 : u.eval (r (m + 1)) = 0 := by
    rw [hstep (m + 1), hm2]
  have hu_mem : u ∈ nilpotentIndexSet 0 2 := by
    rw [mem_nilpotentIndexSet_iff_pos (by decide : 0 < 2)]
    refine ⟨?_, ?_⟩
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        hu0, hu2]
    · intro k hk0 hk2
      have hk1 : k = 1 := by omega
      subst hk1
      rw [Function.iterate_one, hu0]
      exact hm1
  rw [mem_nilpotentIndexSet_iff] at hu_mem
  have hu_zero := mem_nilpotentIndexSet_zero_iff.mp hu_mem
  rcases hu_zero with ⟨h1, _⟩ | ⟨_, a, _, p, hp⟩
  · omega
  · have ha_eq : a = r (m + 1) := by
      have he0 := congrArg (fun f : ℤ[X] ↦ f.eval 0) hp
      rw [hu0] at he0
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, zero_mul, zero_sub] at he0
      linarith
    exact ⟨p, by rwa [← ha_eq]⟩

private lemma form45_m1 {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr1 : r 1 = 0) (hr2 : r 2 ≠ 0) (hr3 : r 3 = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (r 0 = r 2 ∨ r 0 = ε) := by
  obtain ⟨p, hp⟩ := exists_poly_form45 (m := 1) hu hr1 hr2 hr3
  have hstep0 : u.eval (r 0) = 0 := by rw [generatesSeq_iff_succ.mp hu 0, hr1]
  have he := congrArg (fun f : ℤ[X] ↦ f.eval (r 0)) hp
  rw [hstep0] at he
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at he
  rcases mul_eq_zero.mp he.symm with hdiff | hfac
  · exact ⟨1, Or.inl rfl, Or.inl (sub_eq_zero.mp hdiff)⟩
  · have hmul : r 0 * p.eval (r 0) = 1 := by linarith
    exact ⟨r 0, eq_one_or_neg_one_of_mul_eq_one hmul, Or.inr rfl⟩

private lemma form45_m2_one {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr0 : r 0 ≠ 0) (hr1 : r 1 = 1) (hr2 : r 2 = 0)
    (hr3 : r 3 ≠ 0) (hr4 : r 4 = 0) (hne : r 1 ≠ r 3) :
    r 0 = 2 ∧ r 3 = 3 := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu1 : u.eval 1 = 0 := by rw [← hr1, hstep 1, hr2]
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hu1
  have hr0_eval : u.eval (r 0) = 1 := by rw [hstep 0, hr1]
  have he0 := congrArg (fun f : ℤ[X] ↦ f.eval (r 0)) hp
  rw [hr0_eval] at he0
  simp only [eval_mul, eval_sub, eval_X, eval_C] at he0
  have hr0_sub : r 0 - 1 = 1 ∨ r 0 - 1 = -1 := eq_one_or_neg_one_of_mul_eq_one he0.symm
  have hr0_eq : r 0 = 2 := by omega
  have hp2 : p.eval 2 = 1 := by
    have he2 := congrArg (fun f : ℤ[X] ↦ f.eval (r 0)) hp
    rw [hr0_eval, hr0_eq] at he2
    simp only [eval_mul, eval_sub, eval_X, eval_C] at he2
    linarith
  have hu3 : u.eval (r 3) = 0 := by rw [hstep 3, hr4]
  have hp3 : p.eval (r 3) = 0 := by
    have he3 := congrArg (fun f : ℤ[X] ↦ f.eval (r 3)) hp
    rw [hu3] at he3
    simp only [eval_mul, eval_sub, eval_X, eval_C] at he3
    exact (mul_eq_zero.mp he3.symm).resolve_left (by omega)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hp3
  have he_p2 := congrArg (fun f : ℤ[X] ↦ f.eval 2) hq
  rw [hp2] at he_p2
  simp only [eval_mul, eval_sub, eval_X, eval_C] at he_p2
  have h2_sub : 2 - r 3 = 1 ∨ 2 - r 3 = -1 := eq_one_or_neg_one_of_mul_eq_one he_p2.symm
  have hr3_eq : r 3 = 3 := by omega
  exact ⟨hr0_eq, hr3_eq⟩

private lemma form45_m2_eq {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr0 : r 0 ≠ 0) (hr2 : r 2 = 0)
    (hr3 : r 3 ≠ 0) (hr4 : r 4 = 0) (h13 : r 1 = r 3) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((r 3 = r 1 ∧ r 1 = r 0 + ε) ∨ (r 0 = 2 * ε ∧ r 1 = ε ∧ r 3 = 3 * ε)) := by
  obtain ⟨p, hp⟩ := exists_poly_form45 (m := 2) hu hr2 hr3 hr4
  rw [← h13] at hp
  have he0 := congrArg (fun f : ℤ[X] ↦ f.eval (r 0)) hp
  have hu0 : u.eval (r 0) = r 1 := generatesSeq_iff_succ.mp hu 0
  rw [hu0] at he0
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at he0
  have hfac : r 0 * ((r 0 - r 1) * p.eval (r 0) - 1) = 0 := by linarith
  have hmul : (r 0 - r 1) * p.eval (r 0) = 1 := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left hr0
    linarith
  have hdiff := eq_one_or_neg_one_of_mul_eq_one hmul
  refine ⟨r 1 - r 0, ?_, Or.inl ⟨h13.symm, by ring⟩⟩
  omega

private lemma form45_m2 {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr0 : r 0 ≠ 0) (hr2 : r 2 = 0)
    (hr3 : r 3 ≠ 0) (hr4 : r 4 = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((r 3 = r 1 ∧ r 1 = r 0 + ε) ∨ (r 0 = 2 * ε ∧ r 1 = ε ∧ r 3 = 3 * ε)) := by
  have hu' := generatesSeq_shift hu 1
  obtain ⟨ε, hε, hcase⟩ := form45_m1 hu' hr2 hr3 hr4
  simp only [Nat.zero_add, Nat.reduceAdd] at hcase
  rcases hcase with h13 | h1ε
  · exact form45_m2_eq hu hr0 hr2 hr3 hr4 h13
  · by_cases h13 : r 1 = r 3
    · exact form45_m2_eq hu hr0 hr2 hr3 hr4 h13
    · rcases hε with rfl | rfl
      · obtain ⟨h0, h3⟩ := form45_m2_one hu hr0 h1ε hr2 hr3 hr4 h13
        exact ⟨1, Or.inl rfl, Or.inr ⟨h0, h1ε, h3⟩⟩
      · have hu_neg := generatesSeq_negConj hu
        have h0' : -r 0 ≠ 0 := neg_ne_zero.mpr hr0
        have h1' : -r 1 = 1 := by omega
        have h2' : -r 2 = 0 := by omega
        have h3' : -r 3 ≠ 0 := neg_ne_zero.mpr hr3
        have h4' : -r 4 = 0 := by omega
        have hne' : -r 1 ≠ -r 3 := by omega
        obtain ⟨h0, h3⟩ := form45_m2_one hu_neg h0' h1' h2' h3' h4' hne'
        exact ⟨-1, Or.inr rfl, Or.inr ⟨by omega, by omega, by omega⟩⟩

private lemma form45_m3_one {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr1 : r 1 ≠ 0) (hr2 : r 2 ≠ 0)
    (hr3 : r 3 = 0) (h24 : r 4 = r 2) (h12 : r 2 = r 1 + 1) :
    r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 3 ∧ r 4 = 3 := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hdvd : r 1 - r 0 ∣ r 2 - r 1 := by
    have h := u.sub_dvd_eval_sub (r 1) (r 0)
    rwa [hstep 1, hstep 0] at h
  have hdvd1 : r 1 - r 0 ∣ 1 := by rwa [show r 2 - r 1 = 1 by omega] at hdvd
  have hdiff := eq_one_or_neg_one_of_dvd_one hdvd1
  have hr1_eq : r 1 = r 0 + 1 := by
    rcases hdiff with h | h
    · omega
    · exfalso
      have hr02 : r 0 = r 2 := by omega
      have h0 : r 1 = 0 := by
        rw [← hstep 0, hr02, hstep 2, hr3]
      exact hr1 h0
  have hr2_eq : r 2 = r 0 + 2 := by omega
  have hu2 : u.eval (r 2) = 0 := by rw [hstep 2, hr3]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hu2
  have hQ0 : Q.eval 0 = -1 := by
    have hu0 : u.eval 0 = r 2 := by
      calc u.eval 0 = u.eval (r 3) := by rw [hr3]
        _ = r 4 := hstep 3
        _ = r 2 := h24
    have he0 := congrArg (fun f : ℤ[X] ↦ f.eval 0) hQ
    rw [hu0] at he0
    simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at he0
    have hmul : r 2 * (Q.eval 0 + 1) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hmul).resolve_left hr2
    linarith
  have hQdvd : r 0 ∣ Q.eval (r 0) + 1 := by
    have h := Q.sub_dvd_eval_sub (r 0) 0
    rwa [sub_zero, hQ0, sub_neg_eq_add] at h
  obtain ⟨k, hk⟩ := hQdvd
  have hu0' := congrArg (fun f : ℤ[X] ↦ f.eval (r 0)) hQ
  rw [hstep 0, hr1_eq, hr2_eq] at hu0'
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hu0'
  have hQr0 : Q.eval (r 0) = r 0 * k - 1 := by linarith
  rw [hQr0] at hu0'
  have hmul1 : r 0 * (1 + 2 * k) = 1 := by linarith
  have hr0_pm := eq_one_or_neg_one_of_mul_eq_one hmul1
  have hr0_1 : r 0 = 1 := by
    rcases hr0_pm with h | h
    · exact h
    · exfalso; apply hr1; omega
  exact ⟨hr0_1, by omega, by omega, by omega⟩

private lemma form45_m3 {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hr1 : r 1 ≠ 0) (hr2 : r 2 ≠ 0)
    (hr3 : r 3 = 0) (hr4 : r 4 ≠ 0) (hr5 : r 5 = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      r 0 = ε ∧ r 1 = 2 * ε ∧ r 4 = r 2 ∧ r 2 = 3 * ε := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu' := generatesSeq_shift hu 1
  obtain ⟨ε, hε, hcase⟩ := form45_m2 hu' hr1 hr3 hr4 hr5
  simp only [Nat.zero_add, Nat.reduceAdd] at hcase
  rcases hcase with ⟨h42, h21⟩ | ⟨h1, h2, h4⟩
  · rcases hε with rfl | rfl
    · obtain ⟨h0, h1, h2, h4⟩ := form45_m3_one hu hr1 hr2 hr3 h42 h21
      exact ⟨1, Or.inl rfl, h0, h1, h4.trans h2.symm, h2⟩
    · have hu_neg := generatesSeq_negConj hu
      have h1' : -r 1 ≠ 0 := neg_ne_zero.mpr hr1
      have h2' : -r 2 ≠ 0 := neg_ne_zero.mpr hr2
      have h3' : -r 3 = 0 := by omega
      have h24' : -r 4 = -r 2 := by omega
      have h12' : -r 2 = -r 1 + 1 := by omega
      obtain ⟨h0, h1, h2, h4⟩ := form45_m3_one hu_neg h1' h2' h3' h24' h12'
      exact ⟨-1, Or.inr rfl, by omega, by omega, by omega, by omega⟩
  · exfalso
    have hdvd : r 1 - r 0 ∣ r 2 - r 1 := by
      have h := u.sub_dvd_eval_sub (r 1) (r 0)
      rwa [hstep 1, hstep 0] at h
    have hdvd_eps : r 1 - r 0 ∣ ε := by
      have h_eq : r 2 - r 1 = -ε := by rw [h1, h2]; ring
      rwa [h_eq, dvd_neg] at hdvd
    have hdiff := eq_one_or_neg_one_of_dvd_pm_one hε hdvd_eps
    have hr0_cases : r 0 = ε ∨ r 0 = 3 * ε := by
      rcases hε with rfl | rfl <;> rcases hdiff with hd | hd <;> omega
    rcases hr0_cases with h0e | h03e
    · have h0' : r 1 = 0 := by rw [← hstep 0, h0e, ← h2, hstep 2, hr3]
      exact hr1 h0'
    · have h0' : r 1 = 0 := by rw [← hstep 0, h03e, ← h4, hstep 4, hr5]
      exact hr1 h0'

private lemma form45_m4_false {u : ℤ[X]} {r : ℕ → ℤ}
    (hu : GeneratesSeq u r) (hpre : ∀ i : ℕ, i < 4 → r i ≠ 0)
    (hm0 : r 4 = 0) (hm1 : r 5 ≠ 0) (hpost : ∀ k : ℕ, r (4 + 2 * k) = 0) :
    False := by
  have hstep := generatesSeq_iff_succ.mp hu
  have hu' := generatesSeq_shift hu 1
  have hr2 : r 2 ≠ 0 := hpre 2 (by decide)
  have hr3 : r 3 ≠ 0 := hpre 3 (by decide)
  have hr6 : r 6 = 0 := hpost 1
  obtain ⟨ε, hε, h1, h2, _, h3⟩ := form45_m3 hu' hr2 hr3 hm0 hm1 hr6
  simp only [Nat.zero_add, Nat.reduceAdd] at h1 h2 h3
  have hdvd : r 1 - r 0 ∣ r 2 - r 1 := by
    have h := u.sub_dvd_eval_sub (r 1) (r 0)
    rwa [hstep 1, hstep 0] at h
  have hdvd_eps : r 1 - r 0 ∣ ε := by
    have h_eq : r 2 - r 1 = ε := by rw [h1, h2]; ring
    rwa [h_eq] at hdvd
  have hdiff := eq_one_or_neg_one_of_dvd_pm_one hε hdvd_eps
  have hr0_cases : r 0 = 0 ∨ r 0 = 2 * ε := by
    rcases hε with rfl | rfl <;> rcases hdiff with hd | hd <;> omega
  rcases hr0_cases with h0 | h02
  · exact hpre 0 (by decide) h0
  · have h_eq : r 1 = r 3 := by
      rw [← hstep 0, h02, ← h2, hstep 2]
    rcases hε with rfl | rfl <;> omega

/-- Classification of recurringly nilpotent integer polynomial sequences of form `(4.5)` with
minimal zero index `m`: necessarily `m ≤ 3`, falling into four explicit parameter families. -/
theorem recurringlyNilpotent_form45_cases {u : ℤ[X]} {r : ℕ → ℤ} {m : ℕ}
    (hu : GeneratesSeq u r) (hpre : ∀ i : ℕ, i < m → r i ≠ 0)
    (hm0 : r m = 0) (hm1 : r (m + 1) ≠ 0) (hpost : ∀ k : ℕ, r (m + 2 * k) = 0) :
    (m = 0 ∧ r 0 = 0 ∧ r 1 ≠ 0 ∧ ∀ k : ℕ, r (2 * k) = 0 ∧ r (2 * k + 1) = r 1) ∨
    (m = 1 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (r 0 = r 2 ∨ r 0 = ε)) ∨
    (m = 2 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((r 3 = r 1 ∧ r 1 = r 0 + ε) ∨ (r 0 = 2 * ε ∧ r 1 = ε ∧ r 3 = 3 * ε))) ∨
    (m = 3 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      r 0 = ε ∧ r 1 = 2 * ε ∧ r 4 = r 2 ∧ r 2 = 3 * ε) := by
  rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega with
      rfl | rfl | rfl | rfl | hm4
  · left
    have hodd := eq_add_two_mul_add_one_of_zero_add_two hu hm0 (hpost 1)
    refine ⟨rfl, hm0, hm1, fun k ↦ ⟨?_, ?_⟩⟩
    · simpa using hpost k
    · simpa using hodd k
  · right; left
    exact ⟨rfl, form45_m1 hu hm0 hm1 (hpost 1)⟩
  · right; right; left
    exact ⟨rfl, form45_m2 hu (hpre 0 (by decide)) hm0 hm1 (hpost 1)⟩
  · right; right; right
    exact ⟨rfl, form45_m3 hu (hpre 1 (by decide)) (hpre 2 (by decide))
      hm0 hm1 (hpost 1)⟩
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm4
    clear hm4
    induction d generalizing r with
    | zero => exact form45_m4_false hu hpre hm0 hm1 hpost
    | succ d ih =>
      refine ih (generatesSeq_shift hu 1) (fun i hi ↦ hpre (i + 1) (by omega))
        (by simpa only [show d + 4 + 1 = d + 1 + 4 by omega] using hm0)
        (by simpa only [show d + 4 + 1 + 1 = d + 1 + 4 + 1 by omega] using hm1)
        (fun k ↦ by simpa only [show d + 4 + 2 * k + 1 = d + 1 + 4 + 2 * k by omega] using hpost k)

/-- Realizability of all four cases (and subcases) in the form-`(4.5)` classification by
explicit integer polynomials. -/
theorem exists_generatesSeq_form45 :
    (∀ r₁ : ℤ, r₁ ≠ 0 → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      r 0 = 0 ∧ r 1 = r₁ ∧ r 1 ≠ 0 ∧ ∀ k : ℕ, r (2 * k) = 0 ∧ r (2 * k + 1) = r₁) ∧
    (∀ r₀ : ℤ, r₀ ≠ 0 → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      (∀ i : ℕ, i < 1 → r i ≠ 0) ∧ r 1 = 0 ∧ r 2 ≠ 0 ∧ r 0 = r₀ ∧ r 2 = r₀ ∧
      ∀ k : ℕ, r (1 + 2 * k) = 0 ∧ r (1 + 2 * k + 1) = r₀) ∧
    (∀ ε r₂ : ℤ, (ε = 1 ∨ ε = -1) → r₂ ≠ 0 → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      (∀ i : ℕ, i < 1 → r i ≠ 0) ∧ r 1 = 0 ∧ r 2 ≠ 0 ∧ r 0 = ε ∧ r 2 = r₂ ∧
      ∀ k : ℕ, r (1 + 2 * k) = 0 ∧ r (1 + 2 * k + 1) = r₂) ∧
    (∀ ε r₀ : ℤ, (ε = 1 ∨ ε = -1) → r₀ ≠ 0 → r₀ + ε ≠ 0 →
      ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      (∀ i : ℕ, i < 2 → r i ≠ 0) ∧ r 2 = 0 ∧ r 3 ≠ 0 ∧ r 1 = r₀ + ε ∧ r 3 = r₀ + ε ∧
      ∀ k : ℕ, r (2 + 2 * k) = 0 ∧ r (2 + 2 * k + 1) = r₀ + ε) ∧
    (∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      (∀ i : ℕ, i < 2 → r i ≠ 0) ∧ r 2 = 0 ∧ r 3 ≠ 0 ∧
      r 0 = 2 * ε ∧ r 1 = ε ∧ r 3 = 3 * ε ∧
      ∀ k : ℕ, r (2 + 2 * k) = 0 ∧ r (2 + 2 * k + 1) = 3 * ε) ∧
    (∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∃ u : ℤ[X], ∃ r : ℕ → ℤ, GeneratesSeq u r ∧
      (∀ i : ℕ, i < 3 → r i ≠ 0) ∧ r 3 = 0 ∧ r 4 ≠ 0 ∧
      r 0 = ε ∧ r 1 = 2 * ε ∧ r 2 = 3 * ε ∧ r 4 = 3 * ε ∧
      ∀ k : ℕ, r (3 + 2 * k) = 0 ∧ r (3 + 2 * k + 1) = 3 * ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ hr₁
    let r : ℕ → ℤ := fun n ↦ if n % 2 = 0 then 0 else r₁
    refine ⟨C r₁ - X, r, ?_, rfl, rfl, hr₁, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 0) (a := 0) (b := r₁)
        (fun _ h ↦ by omega) (fun k ↦ ?_) (fun k ↦ ?_) (by simp) (by simp)
      · simp [r]
      · simp [r, show (2 * k + 1) % 2 = 1 by omega]
    · exact ⟨by simp [r], by simp [r, show (2 * k + 1) % 2 = 1 by omega]⟩
  · intro r₀ hr₀
    let r : ℕ → ℤ := fun n ↦ if n % 2 = 0 then r₀ else 0
    refine ⟨C r₀ - X, r, ?_, fun i hi ↦ ?_, rfl, ?_, rfl, rfl, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 1) (a := 0) (b := r₀)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (by simp) (by simp)
      · have hi0 : i = 0 := by omega
        subst hi0; simp [r]
      · simp [r, show (1 + 2 * k) % 2 = 1 by omega]
      · simp [r, show (1 + 2 * k + 1) % 2 = 0 by omega]
    · have hi0 : i = 0 := by omega
      subst hi0; simpa [r] using hr₀
    · simpa [r] using hr₀
    · exact ⟨by simp [r, show (1 + 2 * k) % 2 = 1 by omega],
        by simp [r, show (1 + 2 * k + 1) % 2 = 0 by omega]⟩
  · intro ε r₂ hε hr₂
    let r : ℕ → ℤ := fun n ↦ if n = 0 then ε else if n % 2 = 1 then 0 else r₂
    let u : ℤ[X] := C ε * (X - C r₂) * (X - C ε)
    have hsq := sq_eq_one_of_pm_one hε
    refine ⟨u, r, ?_, fun i hi ↦ ?_, rfl, ?_, rfl, rfl, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 1) (a := 0) (b := r₂)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · have hi0 : i = 0 := by omega
        subst hi0; simp [r, u]
      · simp [r, show (1 + 2 * k) % 2 = 1 by omega]
      · simp [r, show (1 + 2 * k + 1) % 2 = 0 by omega]
      · simp only [u, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
        calc ε * (-r₂) * (-ε) = (ε * ε) * r₂ := by ring
          _ = r₂ := by rw [hsq, one_mul]
      · simp [u]
    · have hi0 : i = 0 := by omega
      subst hi0
      rcases hε with rfl | rfl <;> simp [r]
    · simpa [r] using hr₂
    · exact ⟨by simp [r, show (1 + 2 * k) % 2 = 1 by omega],
        by simp [r, show (1 + 2 * k + 1) % 2 = 0 by omega]⟩
  · intro ε r₀ hε hr₀ hr₁
    let r : ℕ → ℤ := fun n ↦ if n = 0 then r₀ else if n % 2 = 1 then r₀ + ε else 0
    let u : ℤ[X] := C ε * (C (r₀ + ε) - X) * (X + C ε)
    have hsq := sq_eq_one_of_pm_one hε
    refine ⟨u, r, ?_, fun i hi ↦ ?_, rfl, ?_, rfl, rfl, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 2) (a := 0) (b := r₀ + ε)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · simp only [r, u, eval_mul, eval_C, eval_sub, eval_add, eval_X]
          calc ε * (r₀ + ε - r₀) * (r₀ + ε) = (ε * ε) * (r₀ + ε) := by ring
            _ = r₀ + ε := by rw [hsq, one_mul]
        · simp [r, u]
      · simp [r, show (2 + 2 * k) % 2 = 0 by omega]
      · simp [r, show (2 + 2 * k + 1) % 2 = 1 by omega]
      · simp only [u, eval_mul, eval_C, eval_sub, eval_add, eval_X, sub_zero, zero_add]
        calc ε * (r₀ + ε) * ε = (ε * ε) * (r₀ + ε) := by ring
          _ = r₀ + ε := by rw [hsq, one_mul]
      · simp [u]
    · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · simpa [r] using hr₀
      · simpa [r] using hr₁
    · simpa [r] using hr₁
    · exact ⟨by simp [r, show (2 + 2 * k) % 2 = 0 by omega],
        by simp [r, show (2 + 2 * k + 1) % 2 = 1 by omega]⟩
  · intro ε hε
    let r : ℕ → ℤ := fun n ↦
      if n = 0 then 2 * ε else if n = 1 then ε else if n % 2 = 0 then 0 else 3 * ε
    let u : ℤ[X] := (X - C ε) ^ 2 * (C (3 * ε) - X)
    have hsq := sq_eq_one_of_pm_one hε
    refine ⟨u, r, ?_, fun i hi ↦ ?_, rfl, ?_, rfl, rfl, rfl, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 2) (a := 0) (b := 3 * ε)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · simp only [r, u, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          norm_num
          calc (2 * ε - ε) ^ 2 * (3 * ε - 2 * ε) = (ε * ε) * ε := by ring
            _ = ε := by rw [hsq, one_mul]
        · simp [r, u]
      · simp [r, show 2 + 2 * k ≠ 1 by omega, show (2 + 2 * k) % 2 = 0 by omega]
      · simp [r, show (2 + 2 * k + 1) % 2 = 1 by omega]
      · simp only [u, eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, sub_zero]
        calc (-ε) ^ 2 * (3 * ε) = (ε * ε) * (3 * ε) := by ring
          _ = 3 * ε := by rw [hsq, one_mul]
      · simp [u]
    · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
        rcases hε with rfl | rfl <;> simp [r]
    · rcases hε with rfl | rfl <;> simp [r]
    · exact ⟨by simp [r, show 2 + 2 * k ≠ 1 by omega, show (2 + 2 * k) % 2 = 0 by omega],
        by simp [r, show (2 + 2 * k + 1) % 2 = 1 by omega]⟩
  · intro ε hε
    let r : ℕ → ℤ := fun n ↦
      if n = 0 then ε else if n = 1 then 2 * ε else if n = 2 then 3 * ε else
        if n % 2 = 1 then 0 else 3 * ε
    let u : ℤ[X] := -X ^ 3 + C (4 * ε) * X ^ 2 - C 4 * X + C (3 * ε)
    have hsq := sq_eq_one_of_pm_one hε
    have hr0' : r 0 = ε := rfl
    have hr1' : r 1 = 2 * ε := rfl
    have hr2' : r 2 = 3 * ε := rfl
    have hr3' : r 3 = 0 := rfl
    refine ⟨u, r, ?_, fun i hi ↦ ?_, rfl, ?_, rfl, rfl, rfl, rfl, fun k ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 3) (a := 0) (b := 3 * ε)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
        · rw [hr0', hr1']
          simp only [u, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C]
          calc -ε ^ 3 + 4 * ε * ε ^ 2 - 4 * ε + 3 * ε
              = 3 * (ε * ε) * ε - ε := by ring
            _ = 2 * ε := by rw [hsq]; ring
        · rw [hr1', hr2']
          simp only [u, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C]
          calc -(2 * ε) ^ 3 + 4 * ε * (2 * ε) ^ 2 - 4 * (2 * ε) + 3 * ε
              = 8 * (ε * ε) * ε - 5 * ε := by ring
            _ = 3 * ε := by rw [hsq]; ring
        · rw [hr2', hr3']
          simp only [u, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C]
          calc -(3 * ε) ^ 3 + 4 * ε * (3 * ε) ^ 2 - 4 * (3 * ε) + 3 * ε
              = 9 * (ε * ε) * ε - 9 * ε := by ring
            _ = 0 := by rw [hsq]; ring
      · simp [r, show 3 + 2 * k ≠ 1 by omega, show 3 + 2 * k ≠ 2 by omega,
          show (3 + 2 * k) % 2 = 1 by omega]
      · simp [r, show 3 + 2 * k + 1 ≠ 2 by omega, show (3 + 2 * k + 1) % 2 = 0 by omega]
      · simp [u]
      · simp only [u, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C]
        calc -(3 * ε) ^ 3 + 4 * ε * (3 * ε) ^ 2 - 4 * (3 * ε) + 3 * ε
            = 9 * (ε * ε) * ε - 9 * ε := by ring
          _ = 0 := by rw [hsq]; ring
    · rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;>
        rcases hε with rfl | rfl <;> simp [r]
    · rcases hε with rfl | rfl <;> simp [r]
    · exact ⟨by simp [r, show 3 + 2 * k ≠ 1 by omega, show 3 + 2 * k ≠ 2 by omega,
          show (3 + 2 * k) % 2 = 1 by omega],
        by simp [r, show 3 + 2 * k + 1 ≠ 2 by omega, show (3 + 2 * k + 1) % 2 = 0 by omega]⟩

/-- Counterexample showing that `recurringlyNilpotent_form45_cases` requires `m` to be the minimal
zero index (`∀ i < m, r i ≠ 0`): `u = 1 - X` generates the `2`-periodic recurringly nilpotent
sequence `r = (0, 1, 0, 1, …)`, which satisfies `r 4 = 0`, `r 5 ≠ 0`, and `∀ k, r (4 + 2 * k) = 0`
at `m = 4 > 3`. -/
theorem counterexample_form45_nonminimal_m :
    ∃ (u : ℤ[X]) (r : ℕ → ℤ) (m : ℕ),
      GeneratesSeq u r ∧ IsRecurringlyNilpotentSeq r ∧
      r m = 0 ∧ r (m + 1) ≠ 0 ∧ (∀ k : ℕ, r (m + 2 * k) = 0) ∧ 3 < m := by
  let r : ℕ → ℤ := fun n ↦ if n % 2 = 0 then 0 else 1
  refine ⟨C 1 - X, r, 4, ?_, ?_, rfl, by decide, ?_, by decide⟩
  · refine generatesSeq_alt_tail (m := 0) (a := 0) (b := 1)
      (fun _ h ↦ by omega) (fun k ↦ by simp [r])
      (fun k ↦ by simp [r, show (2 * k + 1) % 2 = 1 by omega]) (by simp) (by simp)
  · rw [isRecurringlyNilpotentSeq_iff_forall_exists_gt]
    intro N
    refine ⟨2 * (N + 1), by omega, by simp [r]⟩
  · intro k
    simp [r, show (4 + 2 * k) % 2 = 0 by omega]

end Form45Classification

section BoundedSequences

/-- The seven explicit forms of bounded integer polynomial sequences (`S, R : ℤ` and
`ε ∈ {1, -1}`):
1. constant `S, S, S, ...`;
2. `R, S, S, S, ...`;
3. `S + ε, S + 2ε, S, S, ...`;
4. `S + 2ε, S + 4ε, S, S, ...`;
5. `2`-periodic `S, R, S, R, ...`;
6. `S + ε, S, R, S, R, ...` with `R - S ≠ ε`;
7. `S + 2ε, S + ε, S, S + 3ε, S, ...`. -/
def IsBoundedPolynomialSeqForm (r : ℕ → ℤ) : Prop :=
  (∃ S : ℤ, ∀ n : ℕ, r n = S) ∨
  (∃ S R : ℤ, r 0 = R ∧ ∀ n : ℕ, 1 ≤ n → r n = S) ∨
  (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    r 0 = S + ε ∧ r 1 = S + 2 * ε ∧ ∀ n : ℕ, 2 ≤ n → r n = S) ∨
  (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    r 0 = S + 2 * ε ∧ r 1 = S + 4 * ε ∧ ∀ n : ℕ, 2 ≤ n → r n = S) ∨
  (∃ S R : ℤ, ∀ k : ℕ, r (2 * k) = S ∧ r (2 * k + 1) = R) ∨
  (∃ S R ε : ℤ, (ε = 1 ∨ ε = -1) ∧ R - S ≠ ε ∧
    r 0 = S + ε ∧ ∀ k : ℕ, r (2 * k + 1) = S ∧ r (2 * k + 2) = R) ∨
  (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    r 0 = S + 2 * ε ∧ r 1 = S + ε ∧ r 2 = S ∧
    ∀ k : ℕ, r (2 * k + 3) = S + 3 * ε ∧ r (2 * k + 4) = S)

lemma isBoundedPolynomialSeqForm_def (r : ℕ → ℤ) :
    IsBoundedPolynomialSeqForm r ↔
      (∃ S : ℤ, ∀ n : ℕ, r n = S) ∨
      (∃ S R : ℤ, r 0 = R ∧ ∀ n : ℕ, 1 ≤ n → r n = S) ∨
      (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        r 0 = S + ε ∧ r 1 = S + 2 * ε ∧ ∀ n : ℕ, 2 ≤ n → r n = S) ∨
      (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        r 0 = S + 2 * ε ∧ r 1 = S + 4 * ε ∧ ∀ n : ℕ, 2 ≤ n → r n = S) ∨
      (∃ S R : ℤ, ∀ k : ℕ, r (2 * k) = S ∧ r (2 * k + 1) = R) ∨
      (∃ S R ε : ℤ, (ε = 1 ∨ ε = -1) ∧ R - S ≠ ε ∧
        r 0 = S + ε ∧ ∀ k : ℕ, r (2 * k + 1) = S ∧ r (2 * k + 2) = R) ∨
      (∃ S ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        r 0 = S + 2 * ε ∧ r 1 = S + ε ∧ r 2 = S ∧
        ∀ k : ℕ, r (2 * k + 3) = S + 3 * ε ∧ r (2 * k + 4) = S) :=
  Iff.rfl

private lemma exists_infinite_fiber_of_bdd {r : ℕ → ℤ} {B : ℤ} (hB : ∀ n : ℕ, |r n| ≤ B) :
    ∃ S : ℤ, {n : ℕ | r n = S}.Infinite := by
  let f : ℕ → ↥(Finset.Icc (-B) B) := fun n ↦
    ⟨r n, Finset.mem_Icc.mpr (abs_le.mp (hB n))⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  refine ⟨y.1, ?_⟩
  have hinf := Set.infinite_coe_iff.mp hy
  have hEq : f ⁻¹' {y} = {n : ℕ | r n = y.1} := by
    ext n
    simp [f, Subtype.ext_iff]
  rwa [← hEq]

/-- Every bounded integer polynomial sequence matches one of the seven explicit forms of
`IsBoundedPolynomialSeqForm`. -/
theorem bounded_polynomialSeq_classification {r : ℕ → ℤ}
    (hpoly : IsPolynomialSeq r) (hbdd : ∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B) :
    IsBoundedPolynomialSeqForm r := by
  obtain ⟨u, hu⟩ := (isPolynomialSeq_def r).mp hpoly
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨S, hS_inf⟩ := exists_infinite_fiber_of_bdd hB
  let s : ℕ → ℤ := fun n ↦ r n - S
  let v : ℤ[X] := u.comp (X + C S) - C S
  have hv : GeneratesSeq v s := generatesSeq_comp_add hu S
  have hs_rec : IsRecurringlyNilpotentSeq s := by
    rw [isRecurringlyNilpotentSeq_def]
    simpa [s, sub_eq_zero] using hS_inf
  obtain ⟨m, hpre, htail⟩ := exists_minimal_zero_form_of_recurringlyNilpotent hv hs_rec
  rw [isBoundedPolynomialSeqForm_def]
  rcases htail with h44 | ⟨hm0, hm1, h45⟩
  · rcases recurringlyNilpotent_form44_cases hv hpre h44 with
        ⟨rfl, hs0⟩ | ⟨rfl, _, hs1⟩ | ⟨rfl, hs0, hdvd, hs1, hs2⟩
    · left
      exact ⟨S, fun n ↦ sub_eq_zero.mp (hs0 n)⟩
    · right; left
      exact ⟨S, r 0, rfl, fun n hn ↦ sub_eq_zero.mp (hs1 n hn)⟩
    · rcases dvd_two_cases hdvd with h1 | hneg1 | h2 | hneg2
      · right; right; left
        refine ⟨S, 1, Or.inl rfl, by dsimp [s] at h1; omega,
          by dsimp [s] at hs1 h1; omega, fun n hn ↦ sub_eq_zero.mp (hs2 n hn)⟩
      · right; right; left
        refine ⟨S, -1, Or.inr rfl, by dsimp [s] at hneg1; omega,
          by dsimp [s] at hs1 hneg1; omega, fun n hn ↦ sub_eq_zero.mp (hs2 n hn)⟩
      · right; right; right; left
        refine ⟨S, 1, Or.inl rfl, by dsimp [s] at h2; omega,
          by dsimp [s] at hs1 h2; omega, fun n hn ↦ sub_eq_zero.mp (hs2 n hn)⟩
      · right; right; right; left
        refine ⟨S, -1, Or.inr rfl, by dsimp [s] at hneg2; omega,
          by dsimp [s] at hs1 hneg2; omega, fun n hn ↦ sub_eq_zero.mp (hs2 n hn)⟩
  · have hodd := eq_add_two_mul_add_one_of_zero_add_two hv hm0 (h45 1)
    rcases recurringlyNilpotent_form45_cases hv hpre hm0 hm1 h45 with
        ⟨rfl, _, _, hs⟩ | ⟨rfl, ε, hε, hcase⟩ | ⟨rfl, ε, hε, hcase⟩ |
        ⟨rfl, ε, hε, hs0, hs1, hs4, hs2⟩
    · right; right; right; right; left
      refine ⟨S, r 1, fun k ↦ ⟨?_, ?_⟩⟩
      · exact sub_eq_zero.mp (hs k).1
      · have hk := (hs k).2
        dsimp [s] at hk
        omega
    · rcases hcase with h02 | h0ε
      · right; right; right; right; left
        refine ⟨r 0, S, fun k ↦ ⟨?_, ?_⟩⟩
        · cases k with
          | zero => rfl
          | succ j =>
            have hj := hodd j
            rw [show 1 + 2 * j + 1 = 2 * (j + 1) by omega] at hj
            dsimp [s] at hj h02
            omega
        · have hj := h45 k
          rw [show 1 + 2 * k = 2 * k + 1 by omega] at hj
          exact sub_eq_zero.mp hj
      · by_cases hR : r 2 - S = ε
        · right; right; right; right; left
          refine ⟨S + ε, S, fun k ↦ ⟨?_, ?_⟩⟩
          · cases k with
            | zero => simp only [mul_zero]; dsimp [s] at h0ε; omega
            | succ j =>
              have hj := hodd j
              rw [show 1 + 2 * j + 1 = 2 * (j + 1) by omega] at hj
              norm_num at hj
              dsimp [s] at hj
              omega
          · have hj := h45 k
            rw [show 1 + 2 * k = 2 * k + 1 by omega] at hj
            exact sub_eq_zero.mp hj
        · right; right; right; right; right; left
          refine ⟨S, r 2, ε, hε, hR, by dsimp [s] at h0ε; omega, fun k ↦ ⟨?_, ?_⟩⟩
          · have hj := h45 k
            rw [show 1 + 2 * k = 2 * k + 1 by omega] at hj
            exact sub_eq_zero.mp hj
          · have hj := hodd k
            rw [show 1 + 2 * k + 1 = 2 * k + 2 by omega] at hj
            dsimp [s] at hj
            omega
    · rcases hcase with ⟨h31, h10⟩ | ⟨hs0, hs1, hs3⟩
      · right; right; right; right; right; left
        have hs0_ne : s 0 ≠ 0 := hpre 0 (by decide)
        refine ⟨r 1, S, -ε, ?_, ?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩
        · rcases hε with rfl | rfl <;> simp
        · intro heq
          apply hs0_ne
          dsimp [s] at h10 ⊢
          omega
        · dsimp [s] at h10
          omega
        · cases k with
          | zero => rfl
          | succ j =>
            have hj := hodd j
            rw [show 2 + 2 * j + 1 = 2 * (j + 1) + 1 by omega] at hj
            dsimp [s] at hj h31
            omega
        · have hj := h45 k
          rw [show 2 + 2 * k = 2 * k + 2 by omega] at hj
          exact sub_eq_zero.mp hj
      · right; right; right; right; right; right
        refine ⟨S, ε, hε, by dsimp [s] at hs0; omega, by dsimp [s] at hs1; omega,
          sub_eq_zero.mp hm0, fun k ↦ ⟨?_, ?_⟩⟩
        · have hj := hodd k
          rw [show 2 + 2 * k + 1 = 2 * k + 3 by omega] at hj
          dsimp [s] at hj hs3
          omega
        · have hj := h45 (k + 1)
          rw [show 2 + 2 * (k + 1) = 2 * k + 4 by omega] at hj
          exact sub_eq_zero.mp hj
    · right; right; right; right; right; right
      refine ⟨S + 3 * ε, -ε, ?_, ?_, ?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩
      · rcases hε with rfl | rfl <;> simp
      · dsimp [s] at hs0; omega
      · dsimp [s] at hs1; omega
      · dsimp [s] at hs2; omega
      · have hj := h45 k
        rw [show 3 + 2 * k = 2 * k + 3 by omega] at hj
        have h0 := sub_eq_zero.mp hj
        omega
      · have hj := hodd k
        rw [show 3 + 2 * k + 1 = 2 * k + 4 by omega] at hj
        dsimp [s] at hj hs4 hs2
        omega

/-- Converse to the bounded-sequence classification: every sequence of the form
`IsBoundedPolynomialSeqForm r` is both a polynomial sequence (`IsPolynomialSeq r`) and bounded. -/
theorem isPolynomialSeq_and_bdd_of_boundedPolynomialSeqForm {r : ℕ → ℤ}
    (hr : IsBoundedPolynomialSeqForm r) :
    IsPolynomialSeq r ∧ ∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B := by
  rw [isBoundedPolynomialSeqForm_def] at hr
  rw [isPolynomialSeq_def]
  rcases hr with
      ⟨S, h⟩ |
      ⟨S, R, h0, htail⟩ |
      ⟨S, ε, hε, h0, h1, htail⟩ |
      ⟨S, ε, hε, h0, h1, htail⟩ |
      ⟨S, R, hper⟩ |
      ⟨S, R, ε, hε, _, h0, htail⟩ |
      ⟨S, ε, hε, h0, h1, h2, htail⟩
  · refine ⟨⟨C S, ?_⟩, |S|, fun n ↦ by rw [h n]⟩
    refine generatesSeq_const_tail (m := 0) (fun _ hlt ↦ by omega) (fun n _ ↦ h n) (by simp)
  · refine ⟨⟨(X - C S) * (X - C R) + C S, ?_⟩, |R| + |S|, fun n ↦ ?_⟩
    · refine generatesSeq_const_tail (m := 1) (fun i hi ↦ ?_) htail (by simp)
      have hi0 : i = 0 := by omega
      subst hi0
      rw [h0, htail 1 le_rfl]
      simp
    · cases n with
      | zero => rw [h0]; linarith [abs_nonneg S]
      | succ k => rw [htail (k + 1) (by omega)]; linarith [abs_nonneg R]
  · have hsq := sq_eq_one_of_pm_one hε
    let v : ℤ[X] := -C 2 * X + C (4 * ε) - C (2 * ε) * (X - C ε) * (X - C (2 * ε))
    refine ⟨⟨v.comp (X - C S) + C S, generatesSeq_comp_sub ?_⟩, |S| + 2, fun n ↦ ?_⟩
    · refine generatesSeq_const_tail (m := 2) (a := 0) (fun i hi ↦ ?_) (fun n hn ↦ ?_) ?_
      · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · rw [h0, h1]
          simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
          ring
        · rw [h1, htail 2 le_rfl]
          simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
          ring
      · rw [htail n hn, sub_self]
      · simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        calc -2 * 0 + 4 * ε - 2 * ε * (0 - ε) * (0 - 2 * ε)
            = 4 * ε - 4 * (ε * ε) * ε := by ring
          _ = 0 := by rw [hsq]; ring
    · rcases show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with rfl | rfl | hn
      · rw [h0]
        have hle := abs_add_mul_le S 1 ε hε
        norm_num at hle
        linarith
      · rw [h1]
        have hle := abs_add_mul_le S 2 ε hε
        norm_num at hle
        linarith
      · rw [htail n hn]; omega
  · have hsq := sq_eq_one_of_pm_one hε
    let v : ℤ[X] := -C 2 * X + C (8 * ε) - C ε * (X - C (2 * ε)) * (X - C (4 * ε))
    refine ⟨⟨v.comp (X - C S) + C S, generatesSeq_comp_sub ?_⟩, |S| + 4, fun n ↦ ?_⟩
    · refine generatesSeq_const_tail (m := 2) (a := 0) (fun i hi ↦ ?_) (fun n hn ↦ ?_) ?_
      · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
        · rw [h0, h1]
          simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
          ring
        · rw [h1, htail 2 le_rfl]
          simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
          ring
      · rw [htail n hn, sub_self]
      · simp only [v, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        calc -2 * 0 + 8 * ε - ε * (0 - 2 * ε) * (0 - 4 * ε)
            = 8 * ε - 8 * (ε * ε) * ε := by ring
          _ = 0 := by rw [hsq]; ring
    · rcases show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with rfl | rfl | hn
      · rw [h0]
        have hle := abs_add_mul_le S 2 ε hε
        norm_num at hle
        linarith
      · rw [h1]
        have hle := abs_add_mul_le S 4 ε hε
        norm_num at hle
        linarith
      · rw [htail n hn]; omega
  · refine ⟨⟨C (R + S) - X, ?_⟩, |S| + |R|, fun n ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 0) (a := S) (b := R) (fun _ h ↦ by omega)
        (fun k ↦ by simpa using (hper k).1) (fun k ↦ by simpa using (hper k).2)
        (by simp) (by simp)
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [(hper k).1]; linarith [abs_nonneg R]
      · rw [(hper k).2]; linarith [abs_nonneg S]
  · have hsq := sq_eq_one_of_pm_one hε
    let u : ℤ[X] := C ε * (X - C R) * (X - C (S + ε)) + C S
    refine ⟨⟨u, ?_⟩, |S| + |R| + 1, fun n ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 1) (a := S) (b := R) (fun i hi ↦ ?_)
        (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [h0, show (1 : ℕ) = 2 * 0 + 1 by rfl, (htail 0).1]
        simp [u]
      · rw [show 1 + 2 * k = 2 * k + 1 by omega]
        exact (htail k).1
      · rw [show 1 + 2 * k + 1 = 2 * k + 2 by omega]
        exact (htail k).2
      · simp only [u, eval_add, eval_mul, eval_C, eval_sub, eval_X]
        calc ε * (S - R) * (S - (S + ε)) + S
            = (ε * ε) * (R - S) + S := by ring
          _ = R := by rw [hsq]; ring
      · simp [u]
    · cases n with
      | zero =>
        rw [h0]
        have hle := abs_add_mul_le S 1 ε hε
        norm_num at hle
        linarith [abs_nonneg R]
      | succ m =>
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · rw [(htail k).1]; linarith [abs_nonneg R]
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, (htail k).2]
          linarith [abs_nonneg S]
  · have hsq := sq_eq_one_of_pm_one hε
    let v : ℤ[X] := (X - C ε) ^ 2 * (C (3 * ε) - X)
    refine ⟨⟨v.comp (X - C S) + C S, generatesSeq_comp_sub ?_⟩, |S| + 3, fun n ↦ ?_⟩
    · refine generatesSeq_alt_tail (m := 3) (a := 3 * ε) (b := 0)
        (fun i hi ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_
      · rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
        · rw [h0, h1]
          simp only [v, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          calc (S + 2 * ε - S - ε) ^ 2 * (3 * ε - (S + 2 * ε - S))
              = (ε * ε) * ε := by ring
            _ = S + ε - S := by rw [hsq]; ring
        · rw [h1, h2]
          simp [v]
        · rw [h2, show (2 + 1 : ℕ) = 2 * 0 + 3 by rfl, (htail 0).1]
          simp only [v, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          calc (S - S - ε) ^ 2 * (3 * ε - (S - S))
              = (ε * ε) * (3 * ε) := by ring
            _ = S + 3 * ε - S := by rw [hsq]; ring
      · rw [show 3 + 2 * k = 2 * k + 3 by omega, (htail k).1]
        ring
      · rw [show 3 + 2 * k + 1 = 2 * k + 4 by omega, (htail k).2, sub_self]
      · simp [v]
      · simp only [v, eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, sub_zero]
        calc (-ε) ^ 2 * (3 * ε) = (ε * ε) * (3 * ε) := by ring
          _ = 3 * ε := by rw [hsq, one_mul]
    · rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | rfl | hn
      · rw [h0]
        have hle := abs_add_mul_le S 2 ε hε
        norm_num at hle
        linarith
      · rw [h1]
        have hle := abs_add_mul_le S 1 ε hε
        norm_num at hle
        linarith
      · rw [h2]; omega
      · rcases Nat.even_or_odd' (n - 3) with ⟨k, hk | hk⟩
        · have hn_eq : n = 2 * k + 3 := by omega
          rw [hn_eq, (htail k).1]
          have hle := abs_add_mul_le S 3 ε hε
          norm_num at hle
          linarith
        · have hn_eq : n = 2 * k + 4 := by omega
          rw [hn_eq, (htail k).2]
          omega

/-- Equivalence between `∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B` and order boundedness of `Set.range r` in
`ℤ`. -/
lemma bddBelow_and_bddAbove_range_iff_exists_abs_le {r : ℕ → ℤ} :
    (BddBelow (Set.range r) ∧ BddAbove (Set.range r)) ↔ ∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B := by
  constructor
  · rintro ⟨⟨L, hL⟩, ⟨U, hU⟩⟩
    refine ⟨max (-L) U, fun n ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have := hL ⟨n, rfl⟩
      omega
    · have := hU ⟨n, rfl⟩
      omega
  · rintro ⟨B, hB⟩
    refine ⟨⟨-B, ?_⟩, ⟨B, ?_⟩⟩ <;> rintro _ ⟨n, rfl⟩
    · exact (abs_le.mp (hB n)).1
    · exact (abs_le.mp (hB n)).2

/-- Complete `↔` characterization of bounded integer polynomial sequences. -/
theorem isPolynomialSeq_and_bdd_iff_isBoundedPolynomialSeqForm {r : ℕ → ℤ} :
    (IsPolynomialSeq r ∧ ∃ B : ℤ, ∀ n : ℕ, |r n| ≤ B) ↔ IsBoundedPolynomialSeqForm r :=
  ⟨fun ⟨hp, hb⟩ ↦ bounded_polynomialSeq_classification hp hb,
   isPolynomialSeq_and_bdd_of_boundedPolynomialSeqForm⟩

end BoundedSequences

end Papers.arxiv_2401_01435
