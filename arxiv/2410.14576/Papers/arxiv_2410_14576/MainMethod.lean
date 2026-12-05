module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14576.ExactDivisorEquiv
public import Papers.arxiv_2410_14576.SibleyUniqueness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Main Method for Idempotents of $\mathbb{Z}_n$

This module formalizes the three main structural theorems from Section 3 (The Main Result) of
Suman Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576`
(lines 175–242).

## Main declarations

- `Papers.arxiv_2410_14576.isNontrivialIdempotent_pair_of_dvd`: for arbitrary `k` with
  `p = ∏ i : Fin k, p_ i ^ α i`, `p ∣ r * t + 1` implies that `(r * m + 1 : ZMod n)` and
  `((p - r) * m : ZMod n)` are nontrivial idempotents.
- `Papers.arxiv_2410_14576.isNontrivialIdempotent_pair_iff_of_k_eq_one`: when `k = 1`
  (prime-power `p`), the divisibility condition `p ∣ r * t + 1` is both necessary and sufficient.
- `Papers.arxiv_2410_14576.existsUnique_idempotentCoeff_rem`,
  `Papers.arxiv_2410_14576.existsUnique_idempotent_pair_of_k_eq_one`: existence and uniqueness
  of `r ∈ [1, p - 1]` with `p ∣ r * t + 1`, and for `k = 1` uniqueness of `r ∈ [1, p - 1]`
  producing the nontrivial idempotent pair.
- `Papers.arxiv_2410_14576.isIdempotentElem_reflect_of_isIdempotentElem`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_reflect_of_isNontrivialIdempotent`,
  `Papers.arxiv_2410_14576.isNontrivialIdempotent_reflect_iff`: reflection across `t ↦ p - t`
  (`m = p * s + t` to `m₁ = p * s + (p - t)`), unguarded for idempotency and repaired with
  `2 ≤ m` and `2 ≤ m₁` for nontrivial idempotency across all `k ≥ 1`.
- `Papers.arxiv_2410_14576.idempotentCoeff_quot_bounds_and_coprime`,
  `Papers.arxiv_2410_14576.idempotentCoeff_quot_bounds_of_k_eq_one`: bounds
  `1 ≤ (r * t + 1) / p ≤ t` (both in `ℕ` and in `ℚ`) and coprimality `p.Coprime r`,
  `p.Coprime (r * m)` under `p ∣ r * t + 1` or `k = 1`.

## Source correspondence

- Section 3, main divisibility and reflection theorem (lines 178–180):
  `isNontrivialIdempotent_pair_of_dvd`, `isNontrivialIdempotent_pair_iff_of_k_eq_one`,
  `existsUnique_idempotentCoeff_rem`, `existsUnique_idempotent_pair_of_k_eq_one`,
  `isIdempotentElem_reflect_of_isIdempotentElem`,
  `isNontrivialIdempotent_reflect_of_isNontrivialIdempotent`.
- Section 3, reflection equivalence (lines 216–218): `isNontrivialIdempotent_reflect_iff`.
- Section 3, quotient bounds and coprimality (lines 233–235):
  `idempotentCoeff_quot_bounds_and_coprime`, `idempotentCoeff_quot_bounds_of_k_eq_one`.

## Formalization Notes

- See `Papers/arxiv_2410_14576/MainMethodExamples.lean` and `README.md#formalization-notes` for
  compiling counterexamples covering the prime-power (`k = 1`) restriction of the converse,
  uniqueness, and quotient-bound theorems and the `2 ≤ m`, `2 ≤ m₁` boundary guards in the
  reflection statements.
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576 TauCeti.ExactDivisor

private lemma isNontrivialIdempotent_natCast_of_dvd {n a : ℕ}
    (ha2 : 2 ≤ a) (han : a ≤ n - 1) (hdvd : n ∣ a ^ 2 - a) :
    IsNontrivialIdempotent ((a : ℕ) : ZMod n) := by
  have hn_gt : a < n := by omega
  have hn0 : NeZero n := ⟨by omega⟩
  rw [isNontrivialIdempotent_iff]
  refine ⟨isIdempotentElem_natCast_iff_dvd.mpr hdvd, ?_, ?_⟩
  · intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hn_gt, ZMod.val_zero] at hv
    omega
  · intro h1
    have hv := congrArg ZMod.val h1
    have hn1 : Fact (1 < n) := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt hn_gt, ZMod.val_one] at hv
    omega

private lemma coprime_prod_of_forall {k p m : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hcop_i : ∀ i, Nat.Coprime (p_ i) m) :
    p.Coprime m := by
  rw [hp_eq]
  exact Nat.coprime_prod_left_iff.mpr fun i _ ↦ (hcop_i i).pow_left (α i)

private lemma isPrimePow_of_k_eq_one {k p : ℕ} {p_ α : Fin k → ℕ}
    (hk1 : k = 1) (hp_eq : p = ∏ i : Fin k, p_ i ^ α i)
    (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i) : IsPrimePow p := by
  subst hk1
  rw [hp_eq, Fin.prod_univ_one]
  exact (hp_prime 0).isPrimePow.pow (by have := hα 0; omega)

/-! ### Divisibility criterion, uniqueness, and reflection -/

/-- For any factorization `p = ∏ i : Fin k, p_ i ^ α i` with `Nat.Coprime (p_ i) m`, `2 ≤ m`,
`m = p * s + t`, and `1 ≤ r ≤ p - 1`, if `p ∣ r * t + 1`, then `(r * m + 1 : ZMod n)` and
`((p - r) * m : ZMod n)` are nontrivial idempotents of `ZMod n` (`n = p * m`). -/
theorem isNontrivialIdempotent_pair_of_dvd
    {k p n m s t r : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hn_eq : n = p * m)
    (hm : 2 ≤ m) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1)
    (hdvd : p ∣ r * t + 1) :
    IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) ∧
    IsNontrivialIdempotent (((p - r) * m : ℕ) : ZMod n) := by
  have hcop : p.Coprime m := coprime_prod_of_forall hp_eq hcop_i
  have hp2 : 2 ≤ p := by omega
  have hpm_dvd : p ∣ r * m + 1 := by
    rw [show r * m + 1 = p * (r * s) + (r * t + 1) by rw [hm_eq]; ring]
    exact dvd_add (dvd_mul_right p _) hdvd
  have hdvd_n : n ∣ (r * m + 1) ^ 2 - (r * m + 1) := by
    have hsq : (r * m + 1) ^ 2 - (r * m + 1) = (r * m + 1) * (r * m) := by
      rw [sq, mul_add, mul_one, Nat.add_sub_cancel]
    rw [hn_eq, hsq]
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_left hpm_dvd _)
      (dvd_mul_of_dvd_right (dvd_mul_left m r) _)
  have hrm_ge : 2 ≤ r * m + 1 := by
    have h1m : 1 * m ≤ r * m := Nat.mul_le_mul_right m hr1
    omega
  have hrm_le : r * m + 1 ≤ n - 1 := by
    have hpm : r * m ≤ (p - 1) * m := Nat.mul_le_mul_right m hrp
    have hsub : (p - 1) * m + m = p * m := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m (by omega))]
    omega
  have he : IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) :=
    isNontrivialIdempotent_natCast_of_dvd hrm_ge hrm_le hdvd_n
  have hcomp : (((p - r) * m : ℕ) : ZMod n) = 1 - ((r * m + 1 : ℕ) : ZMod n) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := n) (a := r * m + 1) (by omega) hrm_le
    have hadd : (p - r) * m + r * m = p * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ p)]
    rwa [show n + 1 - (r * m + 1) = (p - r) * m by omega] at h1
  exact ⟨he, hcomp ▸ he.one_sub⟩

/-- When `k = 1` (so `p = p_ 0 ^ α 0` is a prime power) and `n = p * m` with `2 ≤ m`,
`Nat.Coprime (p_ i) m`, `m = p * s + t`, and `1 ≤ r ≤ p - 1`, the elements `(r * m + 1 : ZMod n)`
and `((p - r) * m : ZMod n)` are both nontrivial idempotents if and only if `p ∣ r * t + 1`. -/
theorem isNontrivialIdempotent_pair_iff_of_k_eq_one
    {k p n m s t r : ℕ} {p_ α : Fin k → ℕ}
    (hk1 : k = 1) (hp_eq : p = ∏ i : Fin k, p_ i ^ α i)
    (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn_eq : n = p * m) (hm : 2 ≤ m) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    (IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) ∧
      IsNontrivialIdempotent (((p - r) * m : ℕ) : ZMod n)) ↔
    p ∣ r * t + 1 := by
  refine ⟨fun ⟨_, h2⟩ ↦ ?_,
    isNontrivialIdempotent_pair_of_dvd hp_eq hn_eq hm hcop_i hm_eq hr1 hrp⟩
  have hcop : p.Coprime m := coprime_prod_of_forall hp_eq hcop_i
  have hp_pp : IsPrimePow p := isPrimePow_of_k_eq_one hk1 hp_eq hp_prime hα
  have hp2 : 2 ≤ p := hp_pp.two_le
  have hm1 : 1 ≤ m := by omega
  obtain ⟨⟨e_uniq, _, h_uniq⟩, _, _⟩ :=
    existsUnique_idempotent_mul_of_coprime hn_eq hp_pp hm1 hcop
  have h2' := isNontrivialIdempotent_iff.mp h2
  have he1 : (((p - r) * m : ℕ) : ZMod n) = e_uniq :=
    h_uniq _ ⟨h2'.2.1, h2'.1, ⟨p - r, rfl⟩⟩
  have hsub := natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent hn_eq hp2 hm1 hcop
  have hp_ex : p ∥ n :=
    ⟨⟨m, hn_eq⟩, by rw [hn_eq, Nat.mul_div_right m (by omega : 0 < p)]; exact hcop⟩
  have h_ed_ne : TauCeti.exactDivisorIdempotent n p ≠ 0 := fun h0 ↦ by
    have h1 := hp_ex.castHom_exactDivisorIdempotent_left
    rw [h0, map_zero] at h1
    have hp_gt1 : Fact (1 < p) := ⟨by omega⟩
    exact zero_ne_one h1
  have he2 : (((p - idempotentCoeff p m) * m : ℕ) : ZMod n) = e_uniq :=
    hsub.trans (h_uniq _ ⟨h_ed_ne, hp_ex.isIdempotentElem_exactDivisorIdempotent,
      ⟨p - idempotentCoeff p m, hsub.symm⟩⟩)
  have heq_cast : (((p - r) * m : ℕ) : ZMod n) =
      (((p - idempotentCoeff p m) * m : ℕ) : ZMod n) := he1.trans he2.symm
  have hn0 : NeZero n := ⟨by rw [hn_eq]; exact Nat.mul_ne_zero (by omega) (by omega)⟩
  have hlt1 : (p - r) * m < n := by
    rw [hn_eq]; exact (Nat.mul_lt_mul_right (by omega : 0 < m)).mpr (by omega)
  have hlt2 : (p - idempotentCoeff p m) * m < n := by
    have := one_le_idempotentCoeff hp2 hcop
    rw [hn_eq]; exact (Nat.mul_lt_mul_right (by omega : 0 < m)).mpr (by omega)
  have hnat_mul : (p - r) * m = (p - idempotentCoeff p m) * m := by
    have hv := congrArg ZMod.val heq_cast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  have hsub_eq : p - r = p - idempotentCoeff p m := Nat.mul_right_cancel (by omega) hnat_mul
  have hr_eq : r = idempotentCoeff p m := by
    have := idempotentCoeff_le (m := m) hp2
    omega
  have hdvd_m : p ∣ r * m + 1 := hr_eq ▸ dvd_idempotentCoeff_mul_add_one hp2 hcop
  rw [show r * m + 1 = p * (r * s) + (r * t + 1) by rw [hm_eq]; ring] at hdvd_m
  exact (Nat.dvd_add_right (dvd_mul_right p (r * s))).mp hdvd_m

/-- For `p = ∏ i : Fin k, p_ i ^ α i` with `Nat.Coprime (p_ i) m`, `m = p * s + t`, and
`1 ≤ t ≤ p - 1`, there exists a unique `r` with `1 ≤ r ≤ p - 1` and `p ∣ r * t + 1`. -/
theorem existsUnique_idempotentCoeff_rem
    {k p m s t : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * t + 1 := by
  have hcop_m : p.Coprime m := coprime_prod_of_forall hp_eq hcop_i
  have hcop_t : p.Coprime t := by
    refine Nat.coprime_of_dvd' fun q _ hqp hqt ↦ ?_
    have hqm : q ∣ m := by
      rw [hm_eq]
      exact dvd_add (dvd_mul_of_dvd_left hqp s) hqt
    exact dvd_trans (Nat.dvd_gcd hqp hqm) (by rw [hcop_m.gcd_eq_one])
  exact (existsUnique_idempotentCoeff (by omega : 2 ≤ p) hcop_t).1

/-- When `k = 1`, `p = p_ 0 ^ α 0` with `p_ 0` prime and `1 ≤ α 0`, and `n = p * m` with
`2 ≤ m` and `Nat.Coprime (p_ i) m`, there exists a unique `r` with `1 ≤ r ≤ p - 1` such that
`(r * m + 1 : ZMod n)` and `((p - r) * m : ZMod n)` are nontrivial idempotents of `ZMod n`. -/
theorem existsUnique_idempotent_pair_of_k_eq_one
    {k p n m : ℕ} {p_ α : Fin k → ℕ}
    (hk1 : k = 1) (hp_eq : p = ∏ i : Fin k, p_ i ^ α i)
    (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn_eq : n = p * m) (hm : 2 ≤ m) (hcop_i : ∀ i, Nat.Coprime (p_ i) m) :
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧
      IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) ∧
      IsNontrivialIdempotent (((p - r) * m : ℕ) : ZMod n) := by
  have hp_pp : IsPrimePow p := isPrimePow_of_k_eq_one hk1 hp_eq hp_prime hα
  have hp2 : 2 ≤ p := hp_pp.two_le
  have hcop_m : p.Coprime m := coprime_prod_of_forall hp_eq hcop_i
  let s := m / p
  let t := m % p
  have hm_eq : m = p * s + t := (Nat.div_add_mod m p).symm
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    have hpm : p ∣ m := by rw [hm_eq, ht0, add_zero]; exact dvd_mul_right p s
    have hgcd := Nat.dvd_gcd (dvd_refl p) hpm
    rw [hcop_m.gcd_eq_one] at hgcd
    have hle : p ≤ 1 := Nat.le_of_dvd one_pos hgcd
    omega
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_ne
  have htp : t ≤ p - 1 := by
    have hlt := Nat.mod_lt m (by omega : 0 < p)
    omega
  obtain ⟨r, hr, hr_uniq⟩ := existsUnique_idempotentCoeff_rem hp_eq hcop_i hm_eq ht1 htp
  refine ⟨r, ⟨hr.1, hr.2.1,
    (isNontrivialIdempotent_pair_iff_of_k_eq_one hk1 hp_eq hp_prime hα hn_eq hm hcop_i hm_eq
      hr.1 hr.2.1).mpr hr.2.2⟩, fun r' ⟨hr'1, hr'p, hpair'⟩ ↦ ?_⟩
  exact hr_uniq r' ⟨hr'1, hr'p,
    (isNontrivialIdempotent_pair_iff_of_k_eq_one hk1 hp_eq hp_prime hα hn_eq hm hcop_i hm_eq
      hr'1 hr'p).mp hpair'⟩

private lemma isIdempotentElem_reflect_of_coprime
    {p m s t r m₁ : ℕ} (hcop : p.Coprime m) (hm_eq : m = p * s + t)
    (htp : t ≤ p) (hm₁_eq : m₁ = p * s + (p - t)) (hrp : r ≤ p)
    (he : IsIdempotentElem ((r * m + 1 : ℕ) : ZMod (p * m))) :
    IsIdempotentElem (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) ∧
    IsIdempotentElem ((r * m₁ : ℕ) : ZMod (p * m₁)) := by
  have hdvd_pm : p * m ∣ (r * m + 1) ^ 2 - (r * m + 1) :=
    isIdempotentElem_natCast_iff_dvd.mp he
  have hsq : (r * m + 1) ^ 2 - (r * m + 1) = (r * m + 1) * (r * m) := by
    rw [sq, mul_add, mul_one, Nat.add_sub_cancel]
  rw [hsq] at hdvd_pm
  have hdvd_p_mul : p ∣ ((r * m + 1) * r) * m := by
    rw [mul_assoc]
    exact dvd_trans (dvd_mul_right p m) hdvd_pm
  have hdvd_p : p ∣ r * (r * m + 1) := by
    rw [mul_comm r (r * m + 1)]
    exact hcop.dvd_of_dvd_mul_right hdvd_p_mul
  have hrel : (r : ℤ) * ((r : ℤ) * m₁ - 1) + (r : ℤ) * ((r : ℤ) * m + 1) =
      (p : ℤ) * ((r : ℤ) * r * (2 * s + 1)) := by
    have hm_z : (m : ℤ) = p * s + t := by exact_mod_cast hm_eq
    have hm₁_z : (m₁ : ℤ) = p * s + (p - t) := by
      have : m₁ = p * s + (p - t) := hm₁_eq
      rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_sub htp]
    rw [hm_z, hm₁_z]
    ring
  have hdvd_pz : (p : ℤ) ∣ (r : ℤ) * ((r : ℤ) * m + 1) := by exact_mod_cast hdvd_p
  have hdvd_rm1_z : (p : ℤ) ∣ (r : ℤ) * ((r : ℤ) * m₁ - 1) := by
    have hsum : (p : ℤ) ∣ (r : ℤ) * ((r : ℤ) * m₁ - 1) + (r : ℤ) * ((r : ℤ) * m + 1) :=
      ⟨(r : ℤ) * r * (2 * s + 1), hrel⟩
    exact (Int.dvd_add_left hdvd_pz).mp hsum
  have hdvd_pm1_z : ((p * m₁ : ℕ) : ℤ) ∣
      ((r * m₁ : ℕ) : ℤ) ^ 2 - ((r * m₁ : ℕ) : ℤ) := by
    have hsq_z : ((r * m₁ : ℕ) : ℤ) ^ 2 - ((r * m₁ : ℕ) : ℤ) =
        (m₁ : ℤ) * ((r : ℤ) * ((r : ℤ) * m₁ - 1)) := by
      push_cast
      ring
    rw [hsq_z, Nat.cast_mul, mul_comm (p : ℤ) (m₁ : ℤ)]
    exact mul_dvd_mul_left (m₁ : ℤ) hdvd_rm1_z
  have he_rm1 : IsIdempotentElem ((r * m₁ : ℕ) : ZMod (p * m₁)) := by
    simpa only [Int.cast_natCast] using isIdempotentElem_intCast_iff_dvd.mpr hdvd_pm1_z
  have hcomp : (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) =
      1 - ((r * m₁ : ℕ) : ZMod (p * m₁)) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrp, Nat.cast_one, sub_mul,
      ← Nat.cast_mul, ZMod.natCast_self, zero_sub, neg_add_eq_sub, Nat.cast_mul]
  exact ⟨hcomp ▸ he_rm1.one_sub, he_rm1⟩

/-- Unguarded reflection of idempotency across `t ↦ p - t`: if `((r * m + 1 : ℕ) : ZMod (p * m))`
is idempotent for `p = ∏ i : Fin k, p_ i ^ α i` with `Nat.Coprime (p_ i) m`, `m = p * s + t`,
`t ≤ p`, and `r ≤ p`, then `(((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁))` and
`((r * m₁ : ℕ) : ZMod (p * m₁))` are idempotent for `m₁ = p * s + (p - t)` without requiring
`2 ≤ m₁`. -/
theorem isIdempotentElem_reflect_of_isIdempotentElem
    {k p m s t r m₁ : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (htp : t ≤ p) (hm₁_eq : m₁ = p * s + (p - t))
    (hrp : r ≤ p) (he : IsIdempotentElem ((r * m + 1 : ℕ) : ZMod (p * m))) :
    IsIdempotentElem (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) ∧
    IsIdempotentElem ((r * m₁ : ℕ) : ZMod (p * m₁)) :=
  isIdempotentElem_reflect_of_coprime (coprime_prod_of_forall hp_eq hcop_i)
    hm_eq htp hm₁_eq hrp he

private lemma isNontrivialIdempotent_reflect_of_coprime
    {p m s t r m₁ : ℕ} (hcop : p.Coprime m) (hm_eq : m = p * s + t)
    (htp : t ≤ p - 1) (hm₁_eq : m₁ = p * s + (p - t)) (hm₁ : 2 ≤ m₁)
    (hr1 : 1 ≤ r) (hrp : r ≤ p - 1)
    (he : IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod (p * m))) :
    IsNontrivialIdempotent (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) ∧
    IsNontrivialIdempotent ((r * m₁ : ℕ) : ZMod (p * m₁)) := by
  have he_idem : IsIdempotentElem ((r * m + 1 : ℕ) : ZMod (p * m)) :=
    (isNontrivialIdempotent_iff.mp he).1
  have hrefl := isIdempotentElem_reflect_of_coprime hcop hm_eq
    (le_trans htp (Nat.sub_le p 1)) hm₁_eq (le_trans hrp (Nat.sub_le p 1)) he_idem
  have hdvd_rm1 : p * m₁ ∣ (r * m₁) ^ 2 - r * m₁ :=
    isIdempotentElem_natCast_iff_dvd.mp hrefl.2
  have hge2 : 2 ≤ r * m₁ := by
    have h1m₁ : 1 * m₁ ≤ r * m₁ := Nat.mul_le_mul_right m₁ hr1
    omega
  have hle_n1 : r * m₁ ≤ p * m₁ - 1 := by
    have hpm1 : r * m₁ ≤ (p - 1) * m₁ := Nat.mul_le_mul_right m₁ hrp
    have hsub : (p - 1) * m₁ + m₁ = p * m₁ := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m₁ (by omega))]
    omega
  have hnt_rm1 : IsNontrivialIdempotent ((r * m₁ : ℕ) : ZMod (p * m₁)) :=
    isNontrivialIdempotent_natCast_of_dvd hge2 hle_n1 hdvd_rm1
  have hcomp : (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) =
      1 - ((r * m₁ : ℕ) : ZMod (p * m₁)) := by
    have h1 := natCast_add_one_sub_eq_one_sub (n := p * m₁) (a := r * m₁) (by omega) hle_n1
    have hadd : (p - r) * m₁ + r * m₁ = p * m₁ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ p)]
    rwa [show p * m₁ + 1 - r * m₁ = (p - r) * m₁ + 1 by omega] at h1
  exact ⟨hcomp ▸ hnt_rm1.one_sub, hnt_rm1⟩

/-- Repaired reflection of nontrivial idempotency across `t ↦ p - t` for all `k ≥ 1`: under
`p = ∏ i : Fin k, p_ i ^ α i`, `Nat.Coprime (p_ i) m`, `m = p * s + t`, `t ≤ p - 1`,
`m₁ = p * s + (p - t)` with `2 ≤ m₁`, and `1 ≤ r ≤ p - 1`, if `((r * m + 1 : ℕ) : ZMod (p * m))`
is a nontrivial idempotent of `ZMod (p * m)`, then `(((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁))`
and `((r * m₁ : ℕ) : ZMod (p * m₁))` are nontrivial idempotents of `ZMod (p * m₁)`. -/
theorem isNontrivialIdempotent_reflect_of_isNontrivialIdempotent
    {k p m s t r m₁ : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (htp : t ≤ p - 1) (hm₁_eq : m₁ = p * s + (p - t))
    (hm₁ : 2 ≤ m₁) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1)
    (he : IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod (p * m))) :
    IsNontrivialIdempotent (((p - r) * m₁ + 1 : ℕ) : ZMod (p * m₁)) ∧
    IsNontrivialIdempotent ((r * m₁ : ℕ) : ZMod (p * m₁)) :=
  isNontrivialIdempotent_reflect_of_coprime (coprime_prod_of_forall hp_eq hcop_i)
    hm_eq htp hm₁_eq hm₁ hr1 hrp he

/-- Repaired reflection equivalence valid for every `p` (`k ≥ 1`): assuming `1 ≤ t ≤ p - 1`,
`1 ≤ r ≤ p - 1`, `p.Coprime (p * s + t)`, `2 ≤ p * s + t`, and `2 ≤ p * s + (p - t)`, the pair
`(r * (p * s + t) + 1, (p - r) * (p * s + t))` consists of nontrivial idempotents in
`ZMod (p * (p * s + t))` if and only if `((p - r) * (p * s + (p - t)) + 1, r * (p * s + (p - t)))`
consists of nontrivial idempotents in `ZMod (p * (p * s + (p - t)))`. -/
theorem isNontrivialIdempotent_reflect_iff
    {p s t r : ℕ} (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hm : 2 ≤ p * s + t) (hm₁ : 2 ≤ p * s + (p - t))
    (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) (hcop : p.Coprime (p * s + t)) :
    (IsNontrivialIdempotent ((r * (p * s + t) + 1 : ℕ) : ZMod (p * (p * s + t))) ∧
      IsNontrivialIdempotent (((p - r) * (p * s + t) : ℕ) : ZMod (p * (p * s + t)))) ↔
    (IsNontrivialIdempotent
        (((p - r) * (p * s + (p - t)) + 1 : ℕ) : ZMod (p * (p * s + (p - t)))) ∧
      IsNontrivialIdempotent
        ((r * (p * s + (p - t)) : ℕ) : ZMod (p * (p * s + (p - t))))) := by
  constructor
  · rintro ⟨h1, _⟩
    exact isNontrivialIdempotent_reflect_of_coprime hcop rfl htp rfl hm₁ hr1 hrp h1
  · rintro ⟨h1, _⟩
    have hcop₁ : p.Coprime (p * s + (p - t)) := by
      refine Nat.coprime_of_dvd' fun q _ hqp hqm₁ ↦ ?_
      have hsum : p * s + (p - t) + (p * s + t) = p * (2 * s + 1) := by
        have hsub : (p - t) + t = p := Nat.sub_add_cancel (by omega : t ≤ p)
        calc
          p * s + (p - t) + (p * s + t) = p * s + p * s + ((p - t) + t) := by ring
          _ = p * s + p * s + p := by rw [hsub]
          _ = p * (2 * s + 1) := by ring
      have hqm : q ∣ p * s + t := by
        have hqsum : q ∣ p * s + (p - t) + (p * s + t) := by
          rw [hsum]; exact dvd_mul_of_dvd_left hqp _
        exact (Nat.dvd_add_right hqm₁).mp hqsum
      exact dvd_trans (Nat.dvd_gcd hqp hqm) (by rw [hcop.gcd_eq_one])
    have ht'p : p - t ≤ p - 1 := by omega
    have hr'1 : 1 ≤ p - r := by omega
    have hr'p : p - r ≤ p - 1 := by omega
    have hm_back : p * s + (p - (p - t)) = p * s + t := by
      rw [Nat.sub_sub_self (by omega : t ≤ p)]
    have hr_back : p - (p - r) = r := Nat.sub_sub_self (by omega : r ≤ p)
    have href :=
      isNontrivialIdempotent_reflect_of_coprime hcop₁ rfl ht'p hm_back.symm hm hr'1 hr'p h1
    rwa [hr_back] at href

/-! ### Quotient bounds and coprimality -/

/-- For any `p = ∏ i : Fin k, p_ i ^ α i` with `Nat.Coprime (p_ i) m`, `1 ≤ t ≤ p - 1`,
`r ≤ p - 1`, and `p ∣ r * t + 1`, the quotient `u = (r * t + 1) / p` satisfies `1 ≤ u ≤ t` (in
both `ℕ` and `ℚ`), and `p` is coprime to both `r` and `r * m`. -/
theorem idempotentCoeff_quot_bounds_and_coprime
    {k p m t r : ℕ} {p_ α : Fin k → ℕ}
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) (hrp : r ≤ p - 1) (hdvd : p ∣ r * t + 1) :
    1 ≤ (r * t + 1) / p ∧ (r * t + 1) / p ≤ t ∧
    (1 : ℚ) ≤ ((r : ℚ) * t + 1) / p ∧ ((r : ℚ) * t + 1) / p ≤ t ∧
    p.Coprime r ∧ p.Coprime (r * m) := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  obtain ⟨u, hu⟩ := hdvd
  have hdiv_eq : (r * t + 1) / p = u := by
    rw [hu, mul_comm, Nat.mul_div_left u hp_pos]
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have h0 : u = 0 := by omega
    rw [h0, mul_zero] at hu
    omega
  have hut : u ≤ t := by
    have hle1 : p * u ≤ (p - 1) * t + 1 := by
      rw [← hu]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right t hrp) 1
    have hle2 : (p - 1) * t + 1 ≤ p * t := by
      have hmul : (p - 1) * t + t = p * t := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t (by omega))]
      omega
    exact Nat.le_of_mul_le_mul_left (le_trans hle1 hle2) hp_pos
  have hrat_eq : ((r : ℚ) * t + 1) / p = u := by
    have hp_q0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hu_q : (r : ℚ) * t + 1 = p * u := by exact_mod_cast hu
    rw [hu_q, mul_div_cancel_left₀ _ hp_q0]
  have hcop_r : p.Coprime r := by
    refine Nat.coprime_of_dvd' fun q _ hqp hqr ↦ ?_
    have h1 : q ∣ r * t + 1 := dvd_trans hqp ⟨u, hu⟩
    have h2 : q ∣ r * t := dvd_mul_of_dvd_left hqr t
    exact (Nat.dvd_add_right h2).mp h1
  have hcop_m : p.Coprime m := coprime_prod_of_forall hp_eq hcop_i
  have hcop_rm : p.Coprime (r * m) := hcop_r.mul_right hcop_m
  refine ⟨hdiv_eq ▸ hu1, hdiv_eq ▸ hut, ?_, ?_, hcop_r, hcop_rm⟩
  · rw [hrat_eq]; exact_mod_cast hu1
  · rw [hrat_eq]; exact_mod_cast hut

/-- When `k = 1` (prime-power `p`) and `n = p * m` with `2 ≤ m`, `Nat.Coprime (p_ i) m`,
`m = p * s + t`, `1 ≤ t ≤ p - 1`, and `1 ≤ r ≤ p - 1`, if `(r * m + 1 : ZMod n)` and
`((p - r) * m : ZMod n)` are nontrivial idempotents, then `1 ≤ (r * t + 1) / p ≤ t` (in `ℕ` and
`ℚ`) and `p` is coprime to `r` and `r * m`. -/
theorem idempotentCoeff_quot_bounds_of_k_eq_one
    {k p n m s t r : ℕ} {p_ α : Fin k → ℕ}
    (hk1 : k = 1) (hp_eq : p = ∏ i : Fin k, p_ i ^ α i)
    (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn_eq : n = p * m) (hm : 2 ≤ m) (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hm_eq : m = p * s + t) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hr1 : 1 ≤ r) (hrp : r ≤ p - 1)
    (hpair : IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) ∧
      IsNontrivialIdempotent (((p - r) * m : ℕ) : ZMod n)) :
    1 ≤ (r * t + 1) / p ∧ (r * t + 1) / p ≤ t ∧
    (1 : ℚ) ≤ ((r : ℚ) * t + 1) / p ∧ ((r : ℚ) * t + 1) / p ≤ t ∧
    p.Coprime r ∧ p.Coprime (r * m) :=
  idempotentCoeff_quot_bounds_and_coprime hp_eq hcop_i ht1 htp hrp
    ((isNontrivialIdempotent_pair_iff_of_k_eq_one hk1 hp_eq hp_prime hα hn_eq hm hcop_i hm_eq
      hr1 hrp).mp hpair)

end Papers.arxiv_2410_14576
