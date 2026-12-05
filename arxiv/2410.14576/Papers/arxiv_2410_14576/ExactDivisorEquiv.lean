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

public import TauCeti.Data.ZMod.ExactDivisor

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Data.ZMod.Divisibility
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Idempotent Elements and Exact Divisors in $\mathbb{Z}_n$

This module formalizes the foundational definitions, congruence characterizations, prime-power
rigidity, exact-divisor bijection, and $2^k$ counting theorem from Section 1 of Suman Mondal and
Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576` (lines 80–91).

## Main declarations

- `Papers.arxiv_2410_14576.IsNontrivialIdempotent`: an idempotent element distinct from `0` and
  `1`, with `isNontrivialIdempotent_def`, `isNontrivialIdempotent_iff`, and `one_sub`.
- `Papers.arxiv_2410_14576.isIdempotentElem_intCast_iff_dvd`,
  `Papers.arxiv_2410_14576.isIdempotentElem_natCast_iff_dvd`,
  `Papers.arxiv_2410_14576.isIdempotentElem_natCast_iff_modEq`,
  `Papers.arxiv_2410_14576.isIdempotentElem_one_sub`,
  `Papers.arxiv_2410_14576.natCast_add_one_sub_eq_one_sub`: divisibility, congruence, and
  complementation properties of idempotents in `ZMod n`.
- `Papers.arxiv_2410_14576.isIdempotentElem_primePow_iff`,
  `Papers.arxiv_2410_14576.isIdempotentElem_isPrimePow_iff`: `ZMod Q` has only trivial
  idempotents `0` and `1` when `Q` is a prime power.
- `Papers.arxiv_2410_14576.isIdempotentElemEquivExactDivisor`: bijection between idempotents of
  `ZMod n` and `TauCeti.Nat.ExactDivisor n` for `n ≠ 0`.
- `Papers.arxiv_2410_14576.card_idempotent_zmod`,
  `Papers.arxiv_2410_14576.card_idempotent_zmod_of_factorization`: exact count `2 ^ k` of
  idempotents in `ZMod n`.
- `Papers.arxiv_2410_14576.idempotents_thirty`: complete list of the `8` idempotents of
  `ZMod 30`.

## Source correspondence

- Section 1 (Introduction, lines 80–91): `IsNontrivialIdempotent`,
  `isIdempotentElem_intCast_iff_dvd`, `isIdempotentElem_natCast_iff_dvd`,
  `isIdempotentElem_natCast_iff_modEq`, `isIdempotentElem_one_sub`,
  `natCast_add_one_sub_eq_one_sub`, `card_idempotent_zmod`,
  `card_idempotent_zmod_of_factorization`, `idempotents_thirty`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2410_14576

open scoped TauCeti.ExactDivisor

section NontrivialIdempotent

variable {R : Type*} [MulZeroOneClass R]

/-- An element `e` is a nontrivial idempotent if `e * e = e`, `e ≠ 0`, and `e ≠ 1`. -/
@[expose] def IsNontrivialIdempotent (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1

theorem isNontrivialIdempotent_def (e : R) :
    IsNontrivialIdempotent e = (IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) := rfl

@[simp, grind =]
theorem isNontrivialIdempotent_iff {e : R} :
    IsNontrivialIdempotent e ↔ IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := Iff.rfl

/-- Decidability of `IsNontrivialIdempotent` when equality is decidable. -/
instance instDecidableIsNontrivialIdempotent [DecidableEq R] (e : R) :
    Decidable (IsNontrivialIdempotent e) :=
  inferInstanceAs (Decidable (e * e = e ∧ e ≠ 0 ∧ e ≠ 1))

end NontrivialIdempotent

section RingComplementation

variable {R : Type*} [Ring R]

/-- If `e` is a nontrivial idempotent in a ring, then `1 - e` is also a nontrivial idempotent. -/
theorem IsNontrivialIdempotent.one_sub {e : R} (he : IsNontrivialIdempotent e) :
    IsNontrivialIdempotent (1 - e) :=
  ⟨he.1.one_sub, sub_ne_zero.mpr he.2.2.symm, fun h ↦ he.2.1 (sub_eq_self.mp h)⟩

end RingComplementation

/-- Scoped decidability of `IsIdempotentElem` on any type with multiplication and decidable
equality. -/
scoped instance instDecidableIsIdempotentElem {M : Type*} [Mul M] [DecidableEq M]
    (a : M) : Decidable (IsIdempotentElem a) :=
  inferInstanceAs (Decidable (a * a = a))

/-! ### Basic congruences and complementation for idempotents in `ZMod n` -/

section Congruences

variable {n : ℕ}

/-- An integer cast `(a : ZMod n)` is idempotent if and only if `(n : ℤ) ∣ a ^ 2 - a`. -/
theorem isIdempotentElem_intCast_iff_dvd {a : ℤ} :
    IsIdempotentElem (a : ZMod n) ↔ (n : ℤ) ∣ a ^ 2 - a := by
  rw [IsIdempotentElem, ← sq, ← Int.cast_pow, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- A natural number cast `(a : ZMod n)` is idempotent if and only if `n ∣ a ^ 2 - a`. -/
theorem isIdempotentElem_natCast_iff_dvd {a : ℕ} :
    IsIdempotentElem (a : ZMod n) ↔ n ∣ a ^ 2 - a := by
  have hle : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  rw [← Int.cast_natCast a, isIdempotentElem_intCast_iff_dvd]
  norm_cast

/-- A natural number cast `(a : ZMod n)` is idempotent if and only if `a ^ 2 ≡ a [MOD n]`. -/
theorem isIdempotentElem_natCast_iff_modEq {a : ℕ} :
    IsIdempotentElem (a : ZMod n) ↔ a ^ 2 ≡ a [MOD n] := by
  rw [IsIdempotentElem, ← sq, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]

/-- If `e : ZMod n` is idempotent, then `1 - e` is also idempotent. -/
theorem isIdempotentElem_one_sub {e : ZMod n} (he : IsIdempotentElem e) :
    IsIdempotentElem (1 - e) :=
  he.one_sub

/-- For `1 ≤ a` and `a ≤ n - 1`, the residue of `n + 1 - a` in `ZMod n` equals `1 - a`. -/
theorem natCast_add_one_sub_eq_one_sub {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n - 1) :
    ((n + 1 - a : ℕ) : ZMod n) = 1 - (a : ZMod n) := by
  have hn2 : 2 ≤ n := by omega
  have hal : a ≤ n + 1 := le_trans han (by omega)
  have hn0 : NeZero n := ⟨by omega⟩
  rw [Nat.cast_sub hal, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

end Congruences

/-! ### Prime-power idempotents, exact-divisor equivalence, and idempotent counting -/

/-- In `ZMod (p ^ k)` with `p` prime and `k ≠ 0`, the only idempotent elements are `0` and `1`. -/
theorem isIdempotentElem_primePow_iff {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (e : ZMod (p ^ k)) : IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hk_ne : NeZero k := ⟨hk⟩
  refine ⟨IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing, ?_⟩
  rintro (rfl | rfl)
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one

/-- In `ZMod Q` for a prime power `Q`, the only idempotent elements are `0` and `1`. -/
theorem isIdempotentElem_isPrimePow_iff {Q : ℕ} (hQ : IsPrimePow Q) (e : ZMod Q) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff Q).mp hQ
  exact isIdempotentElem_primePow_iff hp hk.ne' e

private lemma castHom_exactDivisorIdempotent_primePow {n p : ℕ} (hn : n ≠ 0)
    {Q : ℕ} (hQ : Q ∥ n) :
    ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
        (TauCeti.exactDivisorIdempotent n Q) =
      if p ∈ Q.primeFactors then 1 else 0 := by
  split_ifs with hpQ
  · have hfac := ((TauCeti.Nat.isExactDivisor_iff_factorization hn).mp hQ).2 p
    have hQ_pos : Q.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hdvdQ : p ^ n.factorization p ∣ Q :=
      (show Q.factorization p = n.factorization p by omega) ▸ Nat.ordProj_dvd Q p
    have happ := RingHom.congr_fun (ZMod.castHom_comp hdvdQ hQ.dvd)
      (TauCeti.exactDivisorIdempotent n Q)
    rw [RingHom.comp_apply, hQ.castHom_exactDivisorIdempotent_left, map_one] at happ
    exact happ.symm
  · have hQ_zero : Q.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have hdiv_fac : (n / Q).factorization p = n.factorization p := by
      rw [Nat.factorization_div hQ.dvd, Finsupp.tsub_apply, hQ_zero, Nat.sub_zero]
    have hdvd_div : p ^ n.factorization p ∣ n / Q := hdiv_fac ▸ Nat.ordProj_dvd (n / Q) p
    have happ := RingHom.congr_fun (ZMod.castHom_comp hdvd_div (Nat.div_dvd_of_dvd hQ.dvd))
      (TauCeti.exactDivisorIdempotent n Q)
    rw [RingHom.comp_apply, hQ.castHom_exactDivisorIdempotent_right, map_zero] at happ
    exact happ.symm

/-- For `n ≠ 0`, the idempotent elements of `ZMod n` correspond bijectively to the exact divisors
of `n`: an idempotent `e` maps to the product of maximal prime powers `p ^ n.factorization p` where
`e` reduces to `1`, and an exact divisor `Q` maps back to `TauCeti.exactDivisorIdempotent n Q`. -/
def isIdempotentElemEquivExactDivisor {n : ℕ} (hn : n ≠ 0) :
    {e : ZMod n // IsIdempotentElem e} ≃ TauCeti.Nat.ExactDivisor n where
  toFun e :=
    ⟨TauCeti.Nat.prodPrimePow n
      (n.primeFactors.filter fun p ↦
        ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) e.val = 1),
      TauCeti.Nat.isExactDivisor_prodPrimePow⟩
  invFun Q :=
    ⟨TauCeti.exactDivisorIdempotent n Q.val, Q.property.isIdempotentElem_exactDivisorIdempotent⟩
  left_inv e := by
    ext
    let s := n.primeFactors.filter fun p ↦
      ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) e.val = 1
    let Q := TauCeti.Nat.prodPrimePow n s
    have hQ : Q ∥ n := TauCeti.Nat.isExactDivisor_prodPrimePow
    refine (ZMod.equivPi n hn).injective ?_
    ext ⟨p, hp⟩
    rw [ZMod.equivPi_apply, ZMod.equivPi_apply,
      castHom_exactDivisorIdempotent_primePow hn hQ]
    have hsQ : Q.primeFactors = s := by
      rw [TauCeti.Nat.primeFactors_prodPrimePow]
      exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
    rw [hsQ]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hvp_ne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have he_idem : IsIdempotentElem
        (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) e.val) :=
      e.property.map _
    rcases (isIdempotentElem_primePow_iff hp_prime hvp_ne _).mp he_idem with h0 | h1
    · have hp_not_s : p ∉ s := by
        simp only [s, Finset.mem_filter, hp, true_and, h0]
        have hlt_pk : Fact (1 < p ^ n.factorization p) :=
          ⟨Nat.one_lt_pow hvp_ne hp_prime.one_lt⟩
        exact zero_ne_one
      simp [hp_not_s, h0]
    · have hp_mem_s : p ∈ s := Finset.mem_filter.mpr ⟨hp, h1⟩
      simp [hp_mem_s, h1]
  right_inv Q := by
    refine TauCeti.Nat.ExactDivisor.ext ?_
    dsimp only
    have hfilter :
        (n.primeFactors.filter fun p ↦
          ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
            (TauCeti.exactDivisorIdempotent n Q.val) = 1) = Q.val.primeFactors := by
      ext p
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hp, h1⟩ ↦ ?_, fun hpQ ↦ ⟨Q.property.primeFactors_subset hpQ, ?_⟩⟩
      · rw [castHom_exactDivisorIdempotent_primePow hn Q.property] at h1
        split_ifs at h1 with hpQ
        · exact hpQ
        · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hvp_ne : n.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          have hlt_pk : Fact (1 < p ^ n.factorization p) :=
            ⟨Nat.one_lt_pow hvp_ne hp_prime.one_lt⟩
          exact (zero_ne_one h1).elim
      · rw [castHom_exactDivisorIdempotent_primePow hn Q.property,
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hpQ).elim]
    rw [hfilter, Q.property.prodPrimePow_primeFactors]

@[simp]
theorem val_isIdempotentElemEquivExactDivisor_apply {n : ℕ} (hn : n ≠ 0)
    (e : {e : ZMod n // IsIdempotentElem e}) :
    (isIdempotentElemEquivExactDivisor hn e).val =
      TauCeti.Nat.prodPrimePow n
        (n.primeFactors.filter fun p ↦
          ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) e.val = 1) :=
  (rfl)

@[simp]
theorem coe_isIdempotentElemEquivExactDivisor_symm_apply {n : ℕ} (hn : n ≠ 0)
    (Q : TauCeti.Nat.ExactDivisor n) :
    ((isIdempotentElemEquivExactDivisor hn).symm Q : ZMod n) =
      TauCeti.exactDivisorIdempotent n Q.val :=
  (rfl)

theorem isIdempotentElemEquivExactDivisor_symm_apply {n : ℕ} (hn : n ≠ 0)
    (Q : TauCeti.Nat.ExactDivisor n) :
    (isIdempotentElemEquivExactDivisor hn).symm Q =
      ⟨TauCeti.exactDivisorIdempotent n Q.val,
        Q.property.isIdempotentElem_exactDivisorIdempotent⟩ :=
  (rfl)

/-- For nonzero `n`, the ring `ZMod n` has `2 ^ n.primeFactors.card` idempotent elements. -/
theorem card_idempotent_zmod {n : ℕ} [NeZero n] :
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card =
      2 ^ n.primeFactors.card := by
  have hn : n ≠ 0 := NeZero.ne n
  rw [← Fintype.card_subtype (fun e : ZMod n ↦ IsIdempotentElem e)]
  let equivPowerset :
      {s : Finset ℕ // s ⊆ n.primeFactors} ≃ {s : Finset ℕ // s ∈ n.primeFactors.powerset} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  let fullEquiv :=
    (isIdempotentElemEquivExactDivisor hn).trans
      ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).trans equivPowerset)
  rw [Fintype.card_congr fullEquiv, Fintype.card_coe, Finset.card_powerset]

/-- If `n = ∏ i : Fin k, p_ i ^ α i` where `p_` is an injective family of primes and `1 ≤ α i`
for every `i`, then `ZMod n` has `2 ^ k` idempotent elements. -/
theorem card_idempotent_zmod_of_factorization {n k : ℕ} [NeZero n] {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    (hn_eq : n = ∏ i : Fin k, p_ i ^ α i) :
    (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = 2 ^ k := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [card_idempotent_zmod]
  suffices hpf : n.primeFactors = Finset.univ.image p_ by
    rw [hpf, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hn0, not_false_eq_true, and_true, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hq_prime, hq_dvd⟩
    rw [hn_eq] at hq_dvd
    obtain ⟨i, -, hi⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd
    exact
      ⟨i, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i)).mp
        (hq_prime.dvd_of_dvd_pow hi)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨hp_prime i, ?_⟩
    rw [hn_eq]
    exact dvd_trans (dvd_pow_self (p_ i) (by have := hα i; omega))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- The ring `ZMod 30` has `8` idempotent elements, namely `{0, 1, 6, 10, 15, 16, 21, 25}`. -/
theorem idempotents_thirty :
    Finset.univ.filter (fun e : ZMod 30 ↦ IsIdempotentElem e) =
      {0, 1, 6, 10, 15, 16, 21, 25} ∧
    (Finset.univ.filter (fun e : ZMod 30 ↦ IsIdempotentElem e)).card = 8 := by
  decide

end Papers.arxiv_2410_14576
