module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2406_06436.Basic

/-!
# Polynomial Decomposition Identity for C-Recursive Sequences

This module formalizes the remainder polynomial `C_k(X) = (B_s(X) * S_k(X)) %ₘ X ^ d`, the
numerator polynomial `A_s(X) = (B_s(X) * S_{d-1}(X)) /ₘ X ^ d`, the polynomial decomposition
theorem `B_s(X) * S_k(X) = C_k(X) + X ^ (k + 1) * A_s(X)` over an arbitrary ring `R`, explicit
low-degree formulas, and integer modular congruence lemmas.

## Main declarations

* `remPoly`, `numPoly`: remainder polynomial `C_k(X)` and numerator polynomial `A_s(X)` with
  degree bounds and explicit coefficient formulas.
* `mul_revPrefixPoly_eq_remPoly_add`, `eq_remPoly_and_numPoly_of_eq`, `decomposition`:
  polynomial decomposition identity and uniqueness theorem over an arbitrary ring `R`.
* `recurrencePoly_two`, `numPoly_two`, `remPoly_two`, `recurrencePoly_three`, `numPoly_three`,
  `remPoly_three`: explicit degree-`2` and degree-`3` polynomial formulas.
* `eval_mul_revPrefixPoly`, `emod_recurrencePoly_add_eq`, `emod_recurrencePoly_sub_eq`,
  `neg_remPoly_eval_add_emod_eq`: evaluation and integer modular congruence helpers.

## Source correspondence

* Section 2 (`arXiv:2406.06436`, `decomposition`): `remPoly`, `numPoly`,
  `mul_revPrefixPoly_eq_remPoly_add`, `decomposition`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section Decomposition

variable {R : Type*} [Ring R]

/-- The remainder polynomial `C_k(X) = (B_s(X) * S_k(X)) %ₘ X ^ d`. -/
noncomputable def remPoly (d : ℕ) (α : Fin d → R) (s : ℕ → R) (k : ℕ) : R[X] :=
  (recurrencePoly d α * revPrefixPoly s k) %ₘ (Polynomial.X ^ d)

/-- Definitional formula for `remPoly`. -/
theorem remPoly_def (d : ℕ) (α : Fin d → R) (s : ℕ → R) (k : ℕ) :
    remPoly d α s k = (recurrencePoly d α * revPrefixPoly s k) %ₘ (Polynomial.X ^ d) :=
  rfl

/-- The numerator polynomial `A_s(X) = (B_s(X) * S_{d-1}(X)) /ₘ X ^ d`. -/
noncomputable def numPoly (d : ℕ) (α : Fin d → R) (s : ℕ → R) : R[X] :=
  (recurrencePoly d α * revPrefixPoly s (d - 1)) /ₘ (Polynomial.X ^ d)

/-- Definitional formula for `numPoly`. -/
theorem numPoly_def (d : ℕ) (α : Fin d → R) (s : ℕ → R) :
    numPoly d α s = (recurrencePoly d α * revPrefixPoly s (d - 1)) /ₘ (Polynomial.X ^ d) :=
  rfl

/-- The degree of `remPoly d α s k` is strictly less than `d` in `WithBot ℕ`. -/
theorem degree_remPoly_lt (d : ℕ) (α : Fin d → R) (s : ℕ → R) (k : ℕ) :
    (remPoly d α s k).degree < d := by
  by_cases hR : Nontrivial R
  · rw [remPoly_def, ← degree_X_pow (R := R) d]
    exact degree_modByMonic_lt _ (monic_X_pow d)
  · rw [not_nontrivial_iff_subsingleton] at hR
    rw [Subsingleton.elim (remPoly d α s k) 0, degree_zero]
    exact WithBot.bot_lt_coe d

/-- Every coefficient of `remPoly d α s k` at degree `m ≥ d` vanishes. -/
@[simp, grind =]
theorem coeff_remPoly_of_le (d : ℕ) (α : Fin d → R) (s : ℕ → R) (k : ℕ) {m : ℕ}
    (hm : d ≤ m) : (remPoly d α s k).coeff m = 0 :=
  coeff_eq_zero_of_degree_lt ((degree_remPoly_lt d α s k).trans_le (Nat.cast_le.mpr hm))

/-- For `m < d`, the degree-`m` coefficient of `remPoly d α s k` equals the degree-`m` coefficient
of `recurrencePoly d α * revPrefixPoly s k`. -/
theorem coeff_remPoly_of_lt {d : ℕ} (α : Fin d → R) (s : ℕ → R) (k : ℕ) {m : ℕ}
    (hm : m < d) :
    (remPoly d α s k).coeff m = (recurrencePoly d α * revPrefixPoly s k).coeff m := by
  have hdiv := modByMonic_add_div (recurrencePoly d α * revPrefixPoly s k) (Polynomial.X ^ d)
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff m) hdiv
  rw [← remPoly_def, coeff_add, coeff_X_pow_mul', ite_eq_right (not_le_of_gt hm), add_zero]
    at hcoeff
  exact hcoeff

/-- Explicit product coefficient formula for `recurrencePoly d α * revPrefixPoly s k` at any
degree `m < d` with `m ≤ k`. -/
private theorem coeff_mul_revPrefixPoly_of_lt_of_le {d : ℕ} (α : Fin d → R) (s : ℕ → R)
    {k i : ℕ} (hid : i < d) (hik : i ≤ k) :
    (recurrencePoly d α * revPrefixPoly s k).coeff i =
      ∑ j ∈ Finset.range (i + 1), α ⟨d - 1 - j, by omega⟩ * s (k - (i - j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_recurrencePoly_of_lt α (hji.trans_lt hid),
    coeff_revPrefixPoly_of_le s ((Nat.sub_le i j).trans hik)]

/-- When `0 < d`, the constant coefficient of `remPoly d α s k` is `α ⟨d - 1, _⟩ * s k`. -/
theorem coeff_remPoly_zero {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R) (k : ℕ) :
    (remPoly d α s k).coeff 0 = α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ * s k := by
  rw [coeff_remPoly_of_lt α s k hd,
    coeff_mul_revPrefixPoly_of_lt_of_le α s hd (Nat.zero_le k)]
  simp

/-- For `i < d` and `i ≤ k`, the degree-`i` coefficient of `remPoly d α s k` is an explicit
`k`-independent linear combination of `s k, s (k - 1), …, s (k - i)`. -/
theorem coeff_remPoly_eq_sum {d : ℕ} (α : Fin d → R) (s : ℕ → R) {k i : ℕ}
    (hid : i < d) (hik : i ≤ k) :
    (remPoly d α s k).coeff i =
      ∑ j ∈ Finset.range (i + 1), α ⟨d - 1 - j, by omega⟩ * s (k - (i - j)) := by
  rw [coeff_remPoly_of_lt α s k hid, coeff_mul_revPrefixPoly_of_lt_of_le α s hid hik]

private theorem coeff_remPoly_top_of_pos {d : ℕ} (hd : 0 < d) (α : Fin d → R) {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) :
    (remPoly d α s k).coeff (d - 1) = -s (k + 1) := by
  rw [coeff_remPoly_eq_sum α s (Nat.sub_lt hd zero_lt_one) hk]
  have hsum :
      ∑ j ∈ Finset.range (d - 1 + 1),
          α ⟨d - 1 - j, by omega⟩ * s (k - (d - 1 - j)) =
        ∑ u : Fin d, α u * s ((k - (d - 1)) + (d - 1 - (u : ℕ))) := by
    rw [Nat.sub_add_cancel hd, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun u ↦ ?_
    have hu : (u : ℕ) < d := u.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    exact congrArg₂ (· * ·) (congrArg α (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)))
      (congrArg s (by omega))
  rw [hsum]
  have hrec := hs (k - (d - 1))
  have hkd : k - (d - 1) + d = k + 1 := by omega
  rw [hkd] at hrec
  exact eq_neg_of_add_eq_zero_right hrec

/-- For `2 ≤ d`, `d - 1 ≤ k`, and `IsHomogRecurrence d α s`, the degree-`(d - 1)` coefficient of
`remPoly d α s k` equals `-s (k + 1)`. -/
theorem coeff_remPoly_top {d : ℕ} (hd : 2 ≤ d) (α : Fin d → R) {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) :
    (remPoly d α s k).coeff (d - 1) = -s (k + 1) :=
  coeff_remPoly_top_of_pos (Nat.lt_of_lt_of_le (by decide) hd) α hs hk

/-- For `d ≤ m ≤ k`, the degree-`m` coefficient of `recurrencePoly d α * revPrefixPoly s k`
vanishes when `IsHomogRecurrence d α s`. -/
private theorem coeff_mul_revPrefixPoly_eq_zero_of_le {d : ℕ} {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k m : ℕ} (hdm : d ≤ m) (hmk : m ≤ k) :
    (recurrencePoly d α * revPrefixPoly s k).coeff m = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    ← Nat.add_sub_cancel' hdm, add_assoc, Finset.sum_range_add]
  have htail :
      ∑ x ∈ Finset.range (m - d + 1),
          (recurrencePoly d α).coeff (d + x) * (revPrefixPoly s k).coeff (d + (m - d) - (d + x)) =
        s ((k - m) + d) := by
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, coeff_recurrencePoly_self, one_mul,
        coeff_revPrefixPoly_of_le s (Nat.sub_le_of_le_add (by omega))]
      congr 1
      omega
    · intro x _ hx0
      rw [coeff_recurrencePoly_of_gt α (by omega), zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  have hhead :
      ∑ x ∈ Finset.range d,
          (recurrencePoly d α).coeff x * (revPrefixPoly s k).coeff (d + (m - d) - x) =
        ∑ j : Fin d, α j * s ((k - m) + (d - 1 - (j : ℕ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hj : (j : ℕ) < d := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [coeff_recurrencePoly_of_lt α (by omega),
      coeff_revPrefixPoly_of_le s (Nat.sub_le_of_le_add (by omega))]
    exact congrArg₂ (· * ·) (congrArg α (Fin.ext (by dsimp only; rw [Fin.val_rev]; omega)))
      (congrArg s (by omega))
  rw [hhead, htail, add_comm]
  exact hs (k - m)

/-- For `d - 1 ≤ k` and `r < d`, the coefficient of `X ^ (k + 1 + r)` in
`recurrencePoly d α * revPrefixPoly s k` is given by an explicit `k`-independent linear combination
of `s 0, …, s (d - 1 - r)`. -/
private theorem coeff_mul_revPrefixPoly_add_succ {d : ℕ} (α : Fin d → R) (s : ℕ → R)
    {k r : ℕ} (hk : d - 1 ≤ k) (hr : r < d) :
    (recurrencePoly d α * revPrefixPoly s k).coeff (k + 1 + r) =
      s (d - 1 - r) +
        ∑ j : Fin (d - 1 - r), α ⟨(j : ℕ), by omega⟩ * s (d - 1 - r - 1 - (j : ℕ)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hr
  have hdm : d ≤ k + 1 + r := by omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    ← Nat.add_sub_cancel' hdm, add_assoc, Finset.sum_range_add]
  have htail :
      ∑ x ∈ Finset.range (k + 1 + r - d + 1),
          (recurrencePoly d α).coeff (d + x) *
            (revPrefixPoly s k).coeff (d + (k + 1 + r - d) - (d + x)) =
        s (d - 1 - r) := by
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, coeff_recurrencePoly_self, one_mul,
        coeff_revPrefixPoly_of_le s (by omega)]
      congr 1
      omega
    · intro x _ hx0
      rw [coeff_recurrencePoly_of_gt α (by omega), zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  have hhead :
      ∑ x ∈ Finset.range d,
          (recurrencePoly d α).coeff x * (revPrefixPoly s k).coeff (d + (k + 1 + r - d) - x) =
        ∑ j : Fin (d - 1 - r), α ⟨(j : ℕ), by omega⟩ * s (d - 1 - r - 1 - (j : ℕ)) := by
    nth_rw 1 [← Nat.add_sub_cancel' (Nat.succ_le_of_lt hr)]
    rw [Finset.sum_range_add]
    have hvan :
        ∑ x ∈ Finset.range (r + 1),
            (recurrencePoly d α).coeff x *
              (revPrefixPoly s k).coeff (d + (k + 1 + r - d) - x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_le : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [coeff_revPrefixPoly_of_gt s (by omega), mul_zero]
    rw [hvan, zero_add, ← Fin.sum_univ_eq_sum_range]
    have hdr : d - (r + 1) = d - 1 - r := by omega
    refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr hdr)) _ _ fun j ↦ ?_
    have hj : (j : ℕ) < d - (r + 1) := j.isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
    rw [coeff_recurrencePoly_of_lt α (by omega),
      coeff_revPrefixPoly_of_le s (by omega)]
    exact congrArg₂ (· * ·) (congrArg α (Fin.ext (by dsimp only; omega)))
      (congrArg s (by omega))
  rw [hhead, htail, add_comm]

/-- For `p : R[X]` and `d r : ℕ`, the degree-`r` coefficient of `p /ₘ X ^ d` equals
`p.coeff (d + r)`. -/
private theorem coeff_divByMonic_X_pow (p : R[X]) (d r : ℕ) :
    (p /ₘ (Polynomial.X ^ d)).coeff r = p.coeff (d + r) := by
  have hdiv := modByMonic_add_div p (Polynomial.X ^ d)
  have hcoeff := congrArg (fun q : R[X] ↦ q.coeff (d + r)) hdiv
  have hmod : (p %ₘ (Polynomial.X ^ d)).coeff (d + r) = 0 := by
    by_cases hR : Nontrivial R
    · refine coeff_eq_zero_of_degree_lt ?_
      refine (degree_modByMonic_lt p (monic_X_pow d)).trans_le ?_
      rw [degree_X_pow]
      exact Nat.cast_le.mpr (Nat.le_add_right d r)
    · rw [not_nontrivial_iff_subsingleton] at hR
      rw [Subsingleton.elim (p %ₘ (Polynomial.X ^ d)) 0, coeff_zero]
  rw [coeff_add, hmod, zero_add, add_comm d r, coeff_X_pow_mul] at hcoeff
  rw [add_comm d r]
  exact hcoeff

/-- When `0 < d`, the degree of `numPoly d α s` is strictly less than `d` in `WithBot ℕ`. -/
theorem degree_numPoly_lt {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R) :
    (numPoly d α s).degree < d := by
  by_cases hR : Nontrivial R
  · by_cases hnum : numPoly d α s = 0
    · rw [hnum, degree_zero]
      exact WithBot.bot_lt_coe d
    · have hdiv := modByMonic_add_div
        (recurrencePoly d α * revPrefixPoly s (d - 1)) (Polynomial.X ^ d)
      rw [← numPoly_def] at hdiv
      have hdeg_rem :
          ((recurrencePoly d α * revPrefixPoly s (d - 1)) %ₘ (Polynomial.X ^ d)).degree <
            (Polynomial.X ^ d * numPoly d α s).degree := by
        have h1 :
            ((recurrencePoly d α * revPrefixPoly s (d - 1)) %ₘ (Polynomial.X ^ d)).degree <
              (d : WithBot ℕ) := by
          rw [← degree_X_pow (R := R) d]
          exact degree_modByMonic_lt _ (monic_X_pow d)
        have h2 : (d : WithBot ℕ) ≤ (Polynomial.X ^ d * numPoly d α s).degree := by
          rw [(commute_X_pow (numPoly d α s) d).eq, degree_mul_X_pow, degree_eq_natDegree hnum]
          exact_mod_cast Nat.le_add_left d (numPoly d α s).natDegree
        exact h1.trans_le h2
      have hsum_deg :
          (Polynomial.X ^ d * numPoly d α s).degree =
            (recurrencePoly d α * revPrefixPoly s (d - 1)).degree := by
        rw [← hdiv, degree_add_eq_right_of_degree_lt hdeg_rem]
      have hmul_deg :
          (recurrencePoly d α * revPrefixPoly s (d - 1)).degree ≤
            ((d + (d - 1) : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        rw [degree_recurrencePoly d α, Nat.cast_add]
        exact add_le_add le_rfl (degree_revPrefixPoly_le s (d - 1))
      have hle : (numPoly d α s).degree + d ≤ (d : WithBot ℕ) + (d - 1 : ℕ) := by
        rw [← degree_mul_X_pow (p := numPoly d α s) (n := d),
          ← (commute_X_pow (numPoly d α s) d).eq, hsum_deg]
        simpa [Nat.cast_add] using hmul_deg
      rw [degree_eq_natDegree hnum] at hle ⊢
      norm_cast at hle ⊢
      omega
  · rw [not_nontrivial_iff_subsingleton] at hR
    rw [Subsingleton.elim (numPoly d α s) 0, degree_zero]
    exact WithBot.bot_lt_coe d

/-- When `0 < d`, every coefficient of `numPoly d α s` at degree `m ≥ d` vanishes. -/
@[simp, grind =]
theorem coeff_numPoly_of_le {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R) {m : ℕ}
    (hm : d ≤ m) : (numPoly d α s).coeff m = 0 :=
  coeff_eq_zero_of_degree_lt ((degree_numPoly_lt hd α s).trans_le (Nat.cast_le.mpr hm))

/-- For `i < d`, the degree-`(d - 1 - i)` coefficient of `numPoly d α s` equals
`s i + ∑ j : Fin i, α ⟨j, _⟩ * s (i - 1 - j)`. -/
theorem coeff_numPoly_eq_sum {d : ℕ} (α : Fin d → R) (s : ℕ → R) {i : ℕ} (hi : i < d) :
    (numPoly d α s).coeff (d - 1 - i) =
      s i + ∑ j : Fin i, α ⟨(j : ℕ), j.isLt.trans hi⟩ * s (i - 1 - (j : ℕ)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hi
  rw [numPoly_def, coeff_divByMonic_X_pow]
  have hid : d + (d - 1 - i) = (d - 1) + 1 + (d - 1 - i) := by omega
  rw [hid, coeff_mul_revPrefixPoly_add_succ α s le_rfl (by omega)]
  have hii : d - 1 - (d - 1 - i) = i := by omega
  nth_rw 1 [hii]
  congr 1
  refine Fintype.sum_equiv (finCongr hii)
    (fun j : Fin (d - 1 - (d - 1 - i)) ↦
      α ⟨(j : ℕ), by omega⟩ * s (d - 1 - (d - 1 - i) - 1 - (j : ℕ)))
    (fun j : Fin i ↦ α ⟨(j : ℕ), j.isLt.trans hi⟩ * s (i - 1 - (j : ℕ))) fun j ↦ ?_
  simp only [finCongr_apply, Fin.val_cast]
  exact congrArg₂ (· * ·) (congrArg α (Fin.ext rfl)) (congrArg s (by omega))

/-- When `0 < d`, the degree-`(d - 1)` coefficient of `numPoly d α s` equals `s 0`. -/
theorem coeff_numPoly_top {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R) :
    (numPoly d α s).coeff (d - 1) = s 0 := by
  have h := coeff_numPoly_eq_sum α s hd
  simpa using h

/-- The polynomial decomposition identity: for `2 ≤ d`, `IsHomogRecurrence d α s`, and
`d - 1 ≤ k`, `B_s(X) * S_k(X) = C_k(X) + X ^ (k + 1) * A_s(X)`. -/
theorem mul_revPrefixPoly_eq_remPoly_add {d : ℕ} (hd : 2 ≤ d) {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) :
    recurrencePoly d α * revPrefixPoly s k =
      remPoly d α s k + Polynomial.X ^ (k + 1) * numPoly d α s := by
  have hd0 : 0 < d := by omega
  ext m
  rw [coeff_add, coeff_X_pow_mul']
  rcases lt_or_ge m d with hmd | hdm
  · rw [coeff_remPoly_of_lt α s k hmd, ite_eq_right (by omega), add_zero]
  · rw [coeff_remPoly_of_le d α s k hdm, zero_add]
    rcases le_or_gt m k with hmk | hkm
    · rw [coeff_mul_revPrefixPoly_eq_zero_of_le hs hdm hmk, ite_eq_right (by omega)]
    · have hk1m : k + 1 ≤ m := hkm
      rw [ite_eq_left hk1m]
      set r := m - (k + 1)
      have hm_eq : m = k + 1 + r := by omega
      rw [hm_eq]
      rcases lt_or_ge r d with hrd | hdr
      · rw [coeff_mul_revPrefixPoly_add_succ α s hk hrd, numPoly_def, coeff_divByMonic_X_pow]
        have hdd : d + r = (d - 1) + 1 + r := by omega
        rw [hdd, coeff_mul_revPrefixPoly_add_succ α s le_rfl hrd]
      · rw [coeff_numPoly_of_le hd0 α s hdr]
        refine coeff_eq_zero_of_degree_lt ?_
        calc
          (recurrencePoly d α * revPrefixPoly s k).degree
            ≤ (recurrencePoly d α).degree + (revPrefixPoly s k).degree := degree_mul_le _ _
          _ ≤ (d : WithBot ℕ) + (k : WithBot ℕ) := by
            by_cases hR : Nontrivial R
            · rw [degree_recurrencePoly d α]
              exact add_le_add le_rfl (degree_revPrefixPoly_le s k)
            · rw [not_nontrivial_iff_subsingleton] at hR
              rw [Subsingleton.elim (recurrencePoly d α) 0, degree_zero]
              exact bot_le
          _ < ((k + 1 + r : ℕ) : WithBot ℕ) := by
            norm_cast
            omega

/-- Uniqueness of the remainder and numerator polynomials in the decomposition identity
`B_s(X) * S_k(X) = C + X ^ (k + 1) * A`. -/
theorem eq_remPoly_and_numPoly_of_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) {A C : R[X]}
    (hCdeg : C.degree < d)
    (hEq : recurrencePoly d α * revPrefixPoly s k = C + Polynomial.X ^ (k + 1) * A) :
    C = remPoly d α s k ∧ A = numPoly d α s := by
  have hmain := mul_revPrefixPoly_eq_remPoly_add hd hs hk
  have hdiff : C - remPoly d α s k = Polynomial.X ^ (k + 1) * (numPoly d α s - A) := by
    rw [mul_sub]
    calc
      C - remPoly d α s k = (C + Polynomial.X ^ (k + 1) * A) -
          (remPoly d α s k + Polynomial.X ^ (k + 1) * A) := by noncomm_ring
      _ = (remPoly d α s k + Polynomial.X ^ (k + 1) * numPoly d α s) -
          (remPoly d α s k + Polynomial.X ^ (k + 1) * A) := by rw [← hEq, hmain]
      _ = Polynomial.X ^ (k + 1) * numPoly d α s - Polynomial.X ^ (k + 1) * A := by noncomm_ring
  have hA : A = numPoly d α s := by
    by_contra hne
    have hsub_ne : numPoly d α s - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hR : Nontrivial R := Nontrivial.of_polynomial_ne hsub_ne
    have hdeg_lhs : (C - remPoly d α s k).degree < d :=
      (degree_sub_le C (remPoly d α s k)).trans_lt (max_lt hCdeg (degree_remPoly_lt d α s k))
    have hdeg_rhs :
        ((d : ℕ) : WithBot ℕ) ≤
          (Polynomial.X ^ (k + 1) * (numPoly d α s - A)).degree := by
      rw [(commute_X_pow (numPoly d α s - A) (k + 1)).eq, degree_mul_X_pow,
        degree_eq_natDegree hsub_ne]
      norm_cast
      omega
    rw [hdiff] at hdeg_lhs
    exact (not_le_of_gt hdeg_lhs) hdeg_rhs
  subst hA
  refine ⟨?_, rfl⟩
  rw [hmain] at hEq
  exact add_right_cancel hEq.symm

/-- **Polynomial decomposition theorem for C-recursive sequences.** Over any ring `R`, if
`s : ℕ → R` satisfies a homogeneous linear recurrence of order `d ≥ 2` with coefficients `α`, there
is a unique polynomial `A : R[X]` of degree `< d` (namely `numPoly d α s`) such that for every
`k ≥ d - 1` there is a unique polynomial `C : R[X]` of degree `< d` (namely `remPoly d α s k`)
satisfying:
1. `recurrencePoly d α * revPrefixPoly s k = C + X ^ (k + 1) * A`;
2. `A.coeff (d - 1) = s 0` and each coefficient `A.coeff (d - 1 - i)` (`i < d`) is the fixed
   linear combination `s i + ∑ j : Fin i, α ⟨j, _⟩ * s (i - 1 - j)`;
3. `C.coeff 0 = α ⟨d - 1, _⟩ * s k` and each coefficient `C.coeff i` (`i ≤ d - 2`) is the
   `k`-independent linear combination `∑ j ≤ i, α ⟨d - 1 - j, _⟩ * s (k - (i - j))`;
4. `C.coeff (d - 1) = -s (k + 1)`. -/
theorem decomposition {d : ℕ} (hd : 2 ≤ d) (α : Fin d → R) {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) :
    ∃! A : R[X],
      A.degree < d ∧
      A.coeff (d - 1) = s 0 ∧
      (∀ (i : ℕ) (hi : i < d),
        A.coeff (d - 1 - i) =
          s i + ∑ j : Fin i, α ⟨(j : ℕ), j.isLt.trans hi⟩ * s (i - 1 - (j : ℕ))) ∧
      ∀ k : ℕ, d - 1 ≤ k →
        ∃! C : R[X],
          C.degree < d ∧
          recurrencePoly d α * revPrefixPoly s k = C + Polynomial.X ^ (k + 1) * A ∧
          C.coeff 0 = α ⟨d - 1, by omega⟩ * s k ∧
          (∀ i : ℕ, i ≤ d - 2 →
            C.coeff i =
              ∑ j ∈ Finset.range (i + 1), α ⟨d - 1 - j, by omega⟩ * s (k - (i - j))) ∧
          C.coeff (d - 1) = -s (k + 1) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
  refine ⟨numPoly d α s, ⟨degree_numPoly_lt hd0 α s, coeff_numPoly_top hd0 α s,
      fun i hi ↦ coeff_numPoly_eq_sum α s hi, fun k hk ↦ ?_⟩, ?_⟩
  · refine ⟨remPoly d α s k, ⟨degree_remPoly_lt d α s k,
        mul_revPrefixPoly_eq_remPoly_add hd hs hk,
        coeff_remPoly_zero hd0 α s k,
        fun i hi ↦ coeff_remPoly_eq_sum α s (by omega) (by omega),
        coeff_remPoly_top hd α hs hk⟩, ?_⟩
    rintro C ⟨hCdeg, hCEq, _⟩
    exact (eq_remPoly_and_numPoly_of_eq hd hs hk hCdeg hCEq).1
  · rintro A ⟨_, _, _, hA⟩
    obtain ⟨C, ⟨hCdeg, hCEq, _⟩, _⟩ := hA (d - 1) le_rfl
    exact (eq_remPoly_and_numPoly_of_eq hd hs le_rfl hCdeg hCEq).2

end Decomposition

section Evaluation

section Ring

variable {R : Type*} [Ring R]

/-- Evaluates `remPoly d α s k` at `x : R` as the degree-`< d` coefficient sum. -/
theorem eval_remPoly_eq_sum (d : ℕ) (α : Fin d → R) (s : ℕ → R) (k : ℕ) (x : R) :
    (remPoly d α s k).eval x =
      ∑ i ∈ Finset.range d, (remPoly d α s k).coeff i * x ^ i := by
  by_cases hd : 0 < d
  · refine eval_eq_sum_range' ?_ x
    by_cases hrem : remPoly d α s k = 0
    · simpa [hrem] using hd
    · have hlt : ((remPoly d α s k).natDegree : WithBot ℕ) < d := by
        rw [← degree_eq_natDegree hrem]
        exact degree_remPoly_lt d α s k
      exact WithBot.coe_lt_coe.mp hlt
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hrem0 : remPoly 0 α s k = 0 := by
      cases hdeg : (remPoly 0 α s k).degree with
      | bot => exact degree_eq_bot.mp hdeg
      | coe n =>
        exfalso
        have hlt := degree_remPoly_lt 0 α s k
        rw [hdeg] at hlt
        exact Nat.not_lt_zero n (Nat.cast_lt.mp hlt)
    simp [hrem0]

/-- Evaluates `remPoly d α s k` at `x : R` splitting off its top term
`-s (k + 1) * x ^ (d - 1)`. -/
theorem eval_remPoly_eq_sum_sub {d : ℕ} (hd : 2 ≤ d) {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (x : R) :
    (remPoly d α s k).eval x =
      (∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i) -
        s (k + 1) * x ^ (d - 1) := by
  rw [eval_remPoly_eq_sum]
  nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [Finset.sum_range_succ, coeff_remPoly_top hd α hs hk, neg_mul, ← sub_eq_add_neg]

/-- Evaluates `-(remPoly d α s k).eval x` as `s (k + 1) * x ^ (d - 1)` minus the lower-degree
terms. -/
theorem neg_eval_remPoly {d : ℕ} (hd : 2 ≤ d) {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (x : R) :
    -(remPoly d α s k).eval x =
      s (k + 1) * x ^ (d - 1) -
        ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i := by
  rw [eval_remPoly_eq_sum_sub hd hs hk x, neg_sub]

/-- When `0 < d`, evaluates `numPoly d α s` at `x : R` as a degree-`< d` coefficient sum. -/
theorem eval_numPoly_eq_sum {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R) (x : R) :
    (numPoly d α s).eval x = ∑ i ∈ Finset.range d, (numPoly d α s).coeff i * x ^ i := by
  refine eval_eq_sum_range' ?_ x
  by_cases hnum : numPoly d α s = 0
  · simpa [hnum] using hd
  · have hlt : ((numPoly d α s).natDegree : WithBot ℕ) < d := by
      rw [← degree_eq_natDegree hnum]
      exact degree_numPoly_lt hd α s
    exact WithBot.coe_lt_coe.mp hlt

/-- Explicit formula for `recurrencePoly 2 ![α₁, α₂]`. -/
theorem recurrencePoly_two (α₁ α₂ : R) :
    recurrencePoly 2 ![α₁, α₂] =
      Polynomial.X ^ 2 + Polynomial.C α₁ * Polynomial.X + Polynomial.C α₂ := by
  ext m
  rcases m with _ | _ | _ | m
  · simp [coeff_recurrencePoly]
  · simp [coeff_recurrencePoly]
  · simp [coeff_recurrencePoly]
  · simp

/-- Explicit formula for `numPoly 2 ![α₁, α₂] s`. -/
theorem numPoly_two (α₁ α₂ : R) (s : ℕ → R) :
    numPoly 2 ![α₁, α₂] s = Polynomial.C (s 0) * Polynomial.X + Polynomial.C (s 1 + α₁ * s 0) := by
  ext m
  rcases m with _ | _ | m
  · have h := coeff_numPoly_eq_sum ![α₁, α₂] s (i := 1) (by decide)
    simpa [Fin.sum_univ_one] using h
  · have h := coeff_numPoly_top (by decide : 0 < 2) ![α₁, α₂] s
    simpa using h
  · simp [coeff_numPoly_of_le (by decide : 0 < 2)]

/-- Explicit formula for `remPoly 2 ![α₁, α₂] s k` when `1 ≤ k` and
`IsHomogRecurrence 2 ![α₁, α₂] s`. -/
theorem remPoly_two (α₁ α₂ : R) {s : ℕ → R} (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {k : ℕ}
    (hk : 1 ≤ k) :
    remPoly 2 ![α₁, α₂] s k =
      -(Polynomial.C (s (k + 1)) * Polynomial.X) + Polynomial.C (α₂ * s k) := by
  ext m
  rcases m with _ | _ | m
  · have h := coeff_remPoly_zero (by decide : 0 < 2) ![α₁, α₂] s k
    simpa using h
  · have h := coeff_remPoly_top (by decide : 2 ≤ 2) ![α₁, α₂] hs hk
    simpa using h
  · simp

/-- Explicit formula for `recurrencePoly 3 ![α₁, α₂, α₃]`. -/
theorem recurrencePoly_three (α₁ α₂ α₃ : R) :
    recurrencePoly 3 ![α₁, α₂, α₃] =
      Polynomial.X ^ 3 + Polynomial.C α₁ * Polynomial.X ^ 2 + Polynomial.C α₂ * Polynomial.X +
        Polynomial.C α₃ := by
  ext m
  rcases m with _ | _ | _ | _ | m
  · simp [coeff_recurrencePoly]
  · simp [coeff_recurrencePoly]
  · simp [coeff_recurrencePoly]
  · simp [coeff_recurrencePoly]
  · simp

/-- Explicit formula for `numPoly 3 ![α₁, α₂, α₃] s`. -/
theorem numPoly_three (α₁ α₂ α₃ : R) (s : ℕ → R) :
    numPoly 3 ![α₁, α₂, α₃] s =
      Polynomial.C (s 0) * Polynomial.X ^ 2 + Polynomial.C (s 1 + α₁ * s 0) * Polynomial.X +
        Polynomial.C (s 2 + α₁ * s 1 + α₂ * s 0) := by
  ext m
  rcases m with _ | _ | _ | m
  · have h := coeff_numPoly_eq_sum ![α₁, α₂, α₃] s (i := 2) (by decide)
    simpa [Fin.sum_univ_two, add_assoc] using h
  · have h := coeff_numPoly_eq_sum ![α₁, α₂, α₃] s (i := 1) (by decide)
    simpa [Fin.sum_univ_one] using h
  · have h := coeff_numPoly_top (by decide : 0 < 3) ![α₁, α₂, α₃] s
    simpa using h
  · simp [coeff_numPoly_of_le (by decide : 0 < 3)]

/-- Explicit formula for `remPoly 3 ![α₁, α₂, α₃] s k` when `2 ≤ k` and
`IsHomogRecurrence 3 ![α₁, α₂, α₃] s`. -/
theorem remPoly_three (α₁ α₂ α₃ : R) {s : ℕ → R} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] s)
    {k : ℕ} (hk : 2 ≤ k) :
    remPoly 3 ![α₁, α₂, α₃] s k =
      -(Polynomial.C (s (k + 1)) * Polynomial.X ^ 2) +
        Polynomial.C (α₃ * s (k - 1) + α₂ * s k) * Polynomial.X + Polynomial.C (α₃ * s k) := by
  ext m
  rcases m with _ | _ | _ | m
  · have h := coeff_remPoly_zero (by decide : 0 < 3) ![α₁, α₂, α₃] s k
    simpa using h
  · have h := coeff_remPoly_eq_sum ![α₁, α₂, α₃] s (k := k) (i := 1) (by decide) (by omega)
    simpa [Finset.sum_range_succ] using h
  · have h := coeff_remPoly_top (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hs hk
    simpa using h
  · simp

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluation of the decomposition identity at `x : R` over a commutative ring `R`. -/
theorem eval_mul_revPrefixPoly {d : ℕ} (hd : 2 ≤ d) {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (x : R) :
    (recurrencePoly d α).eval x * (revPrefixPoly s k).eval x =
      (remPoly d α s k).eval x + x ^ (k + 1) * (numPoly d α s).eval x := by
  have h := congrArg (Polynomial.eval x) (mul_revPrefixPoly_eq_remPoly_add hd hs hk)
  simpa only [eval_mul, eval_add, eval_pow, eval_X] using h

/-- Evaluates `remPoly d α s k` at `x : R` splitting off its constant term `α ⟨d - 1, _⟩ * s k`. -/
theorem eval_remPoly_eq_add_mul_sum {d : ℕ} (hd : 0 < d) (α : Fin d → R) (s : ℕ → R)
    (k : ℕ) (x : R) :
    (remPoly d α s k).eval x =
      α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ * s k +
        x * ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff (i + 1) * x ^ i := by
  rw [eval_remPoly_eq_sum]
  nth_rw 1 [← Nat.sub_add_cancel hd]
  rw [add_comm (d - 1) 1, Finset.sum_range_add, Finset.sum_range_one, pow_zero, mul_one,
    coeff_remPoly_zero hd α s k, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i, pow_succ']
  ring

end CommRing

section Int

/-- Congruence identity over `ℤ` modulo `(recurrencePoly d α).eval x`: adding a multiple of
`x ^ (k + 1) * (numPoly d α s).eval x` matches subtracting the corresponding multiple of
`(remPoly d α s k).eval x`. -/
theorem emod_recurrencePoly_add_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (t σ x : ℤ) :
    (t + σ * (x ^ (k + 1) * (numPoly d α s).eval x)) % (recurrencePoly d α).eval x =
      (t - σ * (remPoly d α s k).eval x) % (recurrencePoly d α).eval x := by
  have hev := eval_mul_revPrefixPoly hd hs hk x
  have hrew :
      t + σ * (x ^ (k + 1) * (numPoly d α s).eval x) =
        (t - σ * (remPoly d α s k).eval x) +
          (recurrencePoly d α).eval x * (σ * (revPrefixPoly s k).eval x) := by
    calc
      t + σ * (x ^ (k + 1) * (numPoly d α s).eval x)
        = t + σ * ((recurrencePoly d α).eval x * (revPrefixPoly s k).eval x -
            (remPoly d α s k).eval x) := by rw [hev, add_sub_cancel_left]
      _ = (t - σ * (remPoly d α s k).eval x) +
            (recurrencePoly d α).eval x * (σ * (revPrefixPoly s k).eval x) := by ring
  rw [hrew, Int.add_mul_emod_self_left]

/-- Congruence identity over `ℤ` modulo `(recurrencePoly d α).eval x`: subtracting a multiple of
`x ^ (k + 1) * (numPoly d α s).eval x` matches adding the corresponding multiple of
`(remPoly d α s k).eval x`. -/
theorem emod_recurrencePoly_sub_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (t σ x : ℤ) :
    (t - σ * (x ^ (k + 1) * (numPoly d α s).eval x)) % (recurrencePoly d α).eval x =
      (t + σ * (remPoly d α s k).eval x) % (recurrencePoly d α).eval x := by
  rw [sub_eq_add_neg, ← neg_mul, emod_recurrencePoly_add_eq hd hs hk t (-σ) x, neg_mul,
    sub_neg_eq_add]

/-- Specialized congruence identity over `ℤ` (`σ = 1`) for remainder-quotient representations. -/
theorem neg_remPoly_eval_add_emod_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℤ} {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (t x : ℤ) :
    (t + x ^ (k + 1) * (numPoly d α s).eval x) % (recurrencePoly d α).eval x =
      (t - (remPoly d α s k).eval x) % (recurrencePoly d α).eval x := by
  simpa only [one_mul] using emod_recurrencePoly_add_eq hd hs hk t 1 x

end Int

end Evaluation

section Witnesses

private def fibTest : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibTest (n + 1) + fibTest n

/-- Non-vacuity witness: the Fibonacci sequence is C-recursive of degree `2` over `ℤ` and
satisfies the polynomial decomposition identity. -/
example :
    IsCRecursiveDeg 2 fibTest ∧
      recurrencePoly 2 ![-1, -1] * revPrefixPoly fibTest 3 =
        remPoly 2 ![-1, -1] fibTest 3 + Polynomial.X ^ 4 * numPoly 2 ![-1, -1] fibTest := by
  have hrec : IsHomogRecurrence 2 ![-1, -1] fibTest := by
    intro n
    simp [fibTest, Fin.sum_univ_two]
    ring
  refine ⟨⟨by decide, ![-1, -1], by decide, hrec⟩, ?_⟩
  exact mul_revPrefixPoly_eq_remPoly_add (by decide) hrec (by decide)

/-- Non-tautology witness: there exists an integer sequence that is not C-recursive. -/
theorem exists_not_isCRecursive_int : ∃ u : ℕ → ℤ, ¬ IsCRecursive u := by
  obtain ⟨u, hu⟩ := LinearRecurrence.exists_not_isCFinite_int
  exact ⟨u, fun h ↦ hu h.isCFinite⟩

end Witnesses

end Papers.arxiv_2406_06436

end
