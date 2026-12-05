module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2408_08427.Defs

import Papers.arxiv_2408_08427.AutomorphismSplitting
import Papers.arxiv_2408_08427.SemidirectConstructions

/-!
# Characterizations of Nilpotent, Abelian, and Cyclic Numbers

This module formalizes the prime-factorization characterizations of nilpotent, abelian, and cyclic
numbers, Szele's criterion via Euler's totient function, and concrete benchmark examples from
Section 1 of Iulia Cătălina Pleşca and Marius Tărnăuceanu, "Almost abelian numbers"
(`arXiv:2408.08427`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_08427.isNilpotentNumber_iff_hasNilpotentFactorization`: a positive integer
  is a nilpotent number if and only if it has nilpotent factorization.
- `Papers.arxiv_2408_08427.isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization`: a
  positive integer is an abelian number if and only if it is cube-free with nilpotent
  factorization.
- `Papers.arxiv_2408_08427.isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization`: a
  positive integer is a cyclic number if and only if it is square-free with nilpotent
  factorization.
- `Papers.arxiv_2408_08427.isCyclicNumber_iff_coprime_totient`,
  `Papers.arxiv_2408_08427.isCyclicNumber_iff_gcd_totient_eq_one`: Szele's criterion
  characterizing cyclic numbers `n` by `Nat.gcd n (Nat.totient n) = 1`.
- `Papers.arxiv_2408_08427.isCyclicNumber_of_prime`,
  `Papers.arxiv_2408_08427.isNilpotentNumber_prime_pow`,
  `Papers.arxiv_2408_08427.isAbelianNumber_prime_sq`: prime, prime-power, and prime-square
  applications.
- `Papers.arxiv_2408_08427.isNilpotentNumber_of_dvd`,
  `Papers.arxiv_2408_08427.isAbelianNumber_of_dvd`,
  `Papers.arxiv_2408_08427.isCyclicNumber_of_dvd`: inheritance by positive divisors.
- `Papers.arxiv_2408_08427.isCyclicNumber_fifteen`,
  `Papers.arxiv_2408_08427.isAbelianNumber_fortyFive`,
  `Papers.arxiv_2408_08427.not_isCyclicNumber_fortyFive`,
  `Papers.arxiv_2408_08427.isNilpotentNumber_eight`,
  `Papers.arxiv_2408_08427.not_isAbelianNumber_eight`: concrete non-vacuity and separation
  checks.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - Proposition (L96-107): `isNilpotentNumber_iff_hasNilpotentFactorization`,
    `isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization`,
    `isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization`.
  - Proposition (L109-112, Szele's criterion): `isCyclicNumber_iff_gcd_totient_eq_one`,
    `isCyclicNumber_iff_coprime_totient`.
  - Example (L113-115): `isCyclicNumber_of_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08427

universe u

/-! ### 1. Characterizations of nilpotent, abelian, and cyclic numbers -/

/-- A natural number `n` is a nilpotent number if and only if `n` has nilpotent factorization. -/
theorem isNilpotentNumber_iff_hasNilpotentFactorization {n : ℕ} :
    IsNilpotentNumber.{u} n ↔ HasNilpotentFactorization n := by
  rw [isNilpotentNumber_iff_zero]
  constructor
  · intro h
    rw [isNilpotentNumber_iff] at h
    obtain ⟨hnpos, hall⟩ := h
    by_contra hnot
    rw [hasNilpotentFactorization_iff_not_dvd] at hnot
    have hnot' : ¬ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
        ∀ l : ℕ, 1 ≤ l → l ≤ n.factorization p → ¬ (q ∣ p ^ l - 1) :=
      fun hforall ↦ hnot ⟨hnpos, hforall⟩
    push Not at hnot'
    obtain ⟨p, hp_mem, q, hq_mem, l, hl1, hle, hdvd⟩ := hnot'
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hpq : p ≠ q := ne_of_dvd_pow_sub_one hp hq hl1 hdvd
    have hpl_dvd : p ^ l ∣ n := (hp.pow_dvd_iff_le_factorization hnpos.ne').mpr hle
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime (p ^ l) q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left l
    have hplq_dvd : p ^ l * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpl_dvd hq_dvd
    set m := n / (p ^ l * q)
    have hm_mul : p ^ l * q * m = n := Nat.mul_div_cancel' hplq_dvd
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm_mul; omega
    have : NeZero m := ⟨hm_pos.ne'⟩
    let G : Type := FieldPrimeSemidirect p l q hl1 hdvd × Multiplicative (ZMod m)
    have hcardG : Nat.card G = n := by
      rw [Nat.card_prod, natCard_fieldPrimeSemidirect p l q hl1 hdvd,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hm_mul]
    have hnilG : Group.IsNilpotent G := hall G hcardG
    exact not_isNilpotent_prod_left (not_isNilpotent_fieldPrimeSemidirect p l q hl1 hdvd) hnilG
  · intro h
    rw [isNilpotentNumber_iff]
    refine ⟨(hasNilpotentFactorization_iff.mp h).1, fun G _ hcard ↦ ?_⟩
    exact isNilpotent_of_hasNilpotentFactorization (hcard.symm ▸ h)

/-- A natural number `n` is an abelian number if and only if `n` is cube-free and has nilpotent
factorization. -/
theorem isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization {n : ℕ} :
    IsAbelianNumber.{u} n ↔ n.Cubefree ∧ HasNilpotentFactorization n := by
  rw [isAbelianNumber_iff_zero]
  constructor
  · intro h
    have hnil : IsNilpotentNumber.{0} n := isNilpotentNumber_of_isAbelianNumber h
    have hnf : HasNilpotentFactorization n :=
      isNilpotentNumber_iff_hasNilpotentFactorization.mp hnil
    have hn : 0 < n := (hasNilpotentFactorization_iff.mp hnf).1
    refine ⟨?_, hnf⟩
    by_contra hncf
    obtain ⟨G₁, _, i₁, _, hc₁, _, hnc₁, _, _, _, _⟩ :=
      exists_two_nonisomorphic_nonabelian_of_not_cubefree hn hncf
    let _ : Group G₁ := i₁
    rw [isAbelianNumber_iff] at h
    exact hnc₁ (h.2 G₁ hc₁)
  · rintro ⟨hcf, hnf⟩
    rw [isAbelianNumber_iff]
    refine ⟨(hasNilpotentFactorization_iff.mp hnf).1, fun G _ hcard ↦ ?_⟩
    exact isMulCommutative_of_cubefree_of_hasNilpotentFactorization
      (hcard.symm ▸ hcf) (hcard.symm ▸ hnf)

/-- A natural number `n` is a cyclic number if and only if `n` is square-free and has nilpotent
factorization. -/
theorem isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization {n : ℕ} :
    IsCyclicNumber.{u} n ↔ Squarefree n ∧ HasNilpotentFactorization n := by
  rw [isCyclicNumber_iff_zero]
  constructor
  · intro h
    have hab : IsAbelianNumber.{0} n := isAbelianNumber_of_isCyclicNumber h
    have hnf : HasNilpotentFactorization n :=
      (isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization.mp hab).2
    have hn : 0 < n := (hasNilpotentFactorization_iff.mp hnf).1
    refine ⟨?_, hnf⟩
    by_contra hnsq
    rw [squarefree_iff_forall_factorization_eq_one hn] at hnsq
    push Not at hnsq
    obtain ⟨p, hp_mem, hne1⟩ := hnsq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hpos_fac : 0 < n.factorization p :=
      hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have h2le : 2 ≤ n.factorization p := by omega
    have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr h2le
    set m := n / p ^ 2
    have hm_mul : p ^ 2 * m = n := Nat.mul_div_cancel' hp2_dvd
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm_mul; omega
    have : NeZero m := ⟨hm_pos.ne'⟩
    let G : Type := Multiplicative (GaloisField p 2) × Multiplicative (ZMod m)
    have hcardG : Nat.card G = n := by
      rw [Nat.card_prod, natCard_multiplicative_galoisField p 2 (by decide),
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hm_mul]
    rw [isCyclicNumber_iff] at h
    have hcycG : IsCyclic G := h.2 G hcardG
    have hcycF : IsCyclic (Multiplicative (GaloisField p 2)) :=
      isCyclic_of_surjective
        (MonoidHom.fst (Multiplicative (GaloisField p 2)) (Multiplicative (ZMod m)))
        Prod.fst_surjective
    exact not_isCyclic_multiplicative_galoisField (p := p) (d := 2) (by decide) hcycF
  · rintro ⟨hsq, hnf⟩
    rw [isCyclicNumber_iff]
    have hn : 0 < n := (hasNilpotentFactorization_iff.mp hnf).1
    refine ⟨hn, fun G _ hcard ↦ ?_⟩
    have : IsMulCommutative G := isMulCommutative_of_cubefree_of_hasNilpotentFactorization
      (hcard.symm ▸ hsq.cubefree) (hcard.symm ▸ hnf)
    exact isCyclic_of_isMulCommutative_of_squarefree (hcard.symm ▸ hn) (hcard.symm ▸ hsq)

/-- Every positive divisor of a nilpotent number is a nilpotent number. -/
theorem isNilpotentNumber_of_dvd {d n : ℕ} (hn : IsNilpotentNumber.{u} n) (hd : d ∣ n)
    (hdpos : 0 < d) : IsNilpotentNumber.{u} d := by
  rw [isNilpotentNumber_iff_hasNilpotentFactorization] at hn ⊢
  exact hn.of_dvd hd hdpos

/-- Every positive divisor of an abelian number is an abelian number. -/
theorem isAbelianNumber_of_dvd {d n : ℕ} (hn : IsAbelianNumber.{u} n) (hd : d ∣ n)
    (hdpos : 0 < d) : IsAbelianNumber.{u} d := by
  rw [isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization] at hn ⊢
  exact ⟨cubefree_of_dvd hn.1 hd, hn.2.of_dvd hd hdpos⟩

/-- Every positive divisor of a cyclic number is a cyclic number. -/
theorem isCyclicNumber_of_dvd {d n : ℕ} (hn : IsCyclicNumber.{u} n) (hd : d ∣ n)
    (hdpos : 0 < d) : IsCyclicNumber.{u} d := by
  rw [isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization] at hn ⊢
  exact ⟨hn.1.squarefree_of_dvd hd, hn.2.of_dvd hd hdpos⟩

/-! ### 2. Szele's criterion and prime-power applications -/

private lemma squarefree_and_hasNilpotentFactorization_iff_coprime_totient {n : ℕ} :
    Squarefree n ∧ HasNilpotentFactorization n ↔ n.Coprime n.totient := by
  constructor
  · rintro ⟨hsq, hnf⟩
    obtain ⟨hn, hnodvd⟩ := hasNilpotentFactorization_iff_not_dvd.mp hnf
    by_contra hncop
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hncop
    have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n n.totient)
    have hqtot : q ∣ n.totient := hqg.trans (Nat.gcd_dvd_right n n.totient)
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    have hnot := not_dvd_card_mulAut_zmod_of_squarefree hn hsq hq fun p hp_mem ↦ by
      have hp_pos : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hn.ne'
          (Nat.dvd_of_mem_primeFactors hp_mem)
      simpa using hnodvd p hp_mem q hq_mem 1 le_rfl hp_pos
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card] at hnot
    exact hnot hqtot
  · intro hcop
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.totient_zero, Nat.coprime_zero_left] at hcop
      exact one_ne_zero hcop.symm
    have hsq : Squarefree n := by
      by_contra hnsq
      rw [squarefree_iff_forall_factorization_eq_one hn] at hnsq
      push Not at hnsq
      obtain ⟨p, hp_mem, hne1⟩ := hnsq
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpos_fac : 0 < n.factorization p :=
        hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      set e := n.factorization p
      have he2 : 2 ≤ e := by omega
      have hdvd_pe : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
      set m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hdvd_pe
      have hp_not_dvd_m : ¬ (p ∣ m) := fun hpm ↦ by
        have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp
          (pow_succ p e ▸ hmul ▸ mul_dvd_mul_left (p ^ e) hpm)
        omega
      have hcop_pm : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
      have hptot : p ∣ n.totient := by
        rw [← hmul, Nat.totient_mul hcop_pm, Nat.totient_prime_pow hp (by omega : 0 < e)]
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e - 1 ≠ 0)) (p - 1)) m.totient
      have hpgcd : p ∣ Nat.gcd n n.totient :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp_mem) hptot
      rw [hcop.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd
    have hnf : HasNilpotentFactorization n := by
      rw [hasNilpotentFactorization_iff_not_dvd]
      refine ⟨hn, fun p hp_mem q hq_mem l hl1 hle hdvd ↦ ?_⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hfac1 : n.factorization p = 1 :=
        (squarefree_iff_forall_factorization_eq_one hn).mp hsq p hp_mem
      have hl_eq : l = 1 := by omega
      subst hl_eq
      rw [pow_one] at hdvd
      set k := n / p
      have hpk : p * k = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_mem)
      have hp_not_dvd_k : ¬ (p ∣ k) := fun ⟨r, hr⟩ ↦
        hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨r, by rw [← hpk, hr, mul_assoc]⟩))
      have hcop_pk : p.Coprime k := hp.coprime_iff_not_dvd.mpr hp_not_dvd_k
      have hqtot : q ∣ n.totient := by
        rw [← hpk, Nat.totient_mul hcop_pk, Nat.totient_prime hp]
        exact dvd_mul_of_dvd_left hdvd k.totient
      have hqgcd : q ∣ Nat.gcd n n.totient :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq_mem) hqtot
      rw [hcop.gcd_eq_one] at hqgcd
      exact hq.not_dvd_one hqgcd
    exact ⟨hsq, hnf⟩

/-- Szele's criterion: a natural number `n` is a cyclic number if and only if `n` and `n.totient`
are coprime. -/
theorem isCyclicNumber_iff_coprime_totient {n : ℕ} :
    IsCyclicNumber.{u} n ↔ n.Coprime n.totient :=
  isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization.trans
    squarefree_and_hasNilpotentFactorization_iff_coprime_totient

/-- Szele's criterion: a natural number `n` is a cyclic number if and only if
`Nat.gcd n (Nat.totient n) = 1`. -/
theorem isCyclicNumber_iff_gcd_totient_eq_one {n : ℕ} :
    IsCyclicNumber.{u} n ↔ Nat.gcd n (Nat.totient n) = 1 :=
  isCyclicNumber_iff_coprime_totient.trans Nat.coprime_iff_gcd_eq_one

/-- Every prime number is a cyclic number. -/
theorem isCyclicNumber_of_prime {p : ℕ} (hp : p.Prime) : IsCyclicNumber.{u} p := by
  rw [isCyclicNumber_iff]
  refine ⟨hp.pos, fun G _ hcard ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact isCyclic_of_prime_card hcard

private lemma hasNilpotentFactorization_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HasNilpotentFactorization (p ^ k) := by
  rw [hasNilpotentFactorization_iff_not_dvd]
  refine ⟨pow_pos hp.pos k, fun r hr q hq l hl1 _ hdvd ↦ ?_⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp).mp
    (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
  have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp
    (hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))
  rw [hr_eq, hq_eq] at hdvd
  have hsub := Nat.dvd_sub (dvd_pow_self p (by omega : l ≠ 0)) hdvd
  rw [Nat.sub_sub_self (Nat.one_le_pow l p hp.pos)] at hsub
  exact hp.not_dvd_one hsub

/-- Every prime power `p ^ k` is a nilpotent number. -/
theorem isNilpotentNumber_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsNilpotentNumber.{u} (p ^ k) :=
  isNilpotentNumber_iff_hasNilpotentFactorization.mpr (hasNilpotentFactorization_prime_pow hp k)

/-- The square `p ^ 2` of any prime `p` is an abelian number. -/
theorem isAbelianNumber_prime_sq {p : ℕ} (hp : p.Prime) : IsAbelianNumber.{u} (p ^ 2) := by
  rw [isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization]
  refine ⟨?_, hasNilpotentFactorization_prime_pow hp 2⟩
  rw [cubefree_iff_pos_and_factorization_le_two]
  refine ⟨pow_pos hp.pos 2, fun q hq ↦ ?_⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp
    (hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))
  subst hq_eq
  rw [hp.factorization_pow, Finsupp.single_eq_same]

/-! ### 3. Boundary checks and concrete benchmark witnesses -/

/-- `0` is not a nilpotent number. -/
theorem not_isNilpotentNumber_zero : ¬ IsNilpotentNumber.{u} 0 := by
  rw [isNilpotentNumber_iff]
  exact fun h ↦ absurd h.1 (Nat.lt_irrefl 0)

/-- `0` is not an abelian number. -/
theorem not_isAbelianNumber_zero : ¬ IsAbelianNumber.{u} 0 :=
  fun h ↦ not_isNilpotentNumber_zero (isNilpotentNumber_of_isAbelianNumber h)

/-- `0` is not a cyclic number. -/
theorem not_isCyclicNumber_zero : ¬ IsCyclicNumber.{u} 0 :=
  fun h ↦ not_isAbelianNumber_zero (isAbelianNumber_of_isCyclicNumber h)

/-- `1` is a cyclic number. -/
theorem isCyclicNumber_one : IsCyclicNumber.{u} 1 :=
  isCyclicNumber_iff_gcd_totient_eq_one.mpr (by decide)

/-- `1` is an abelian number. -/
theorem isAbelianNumber_one : IsAbelianNumber.{u} 1 :=
  isAbelianNumber_of_isCyclicNumber isCyclicNumber_one

/-- `1` is a nilpotent number. -/
theorem isNilpotentNumber_one : IsNilpotentNumber.{u} 1 :=
  isNilpotentNumber_of_isAbelianNumber isAbelianNumber_one

/-- `15 = 3 * 5` is a cyclic number. -/
theorem isCyclicNumber_fifteen : IsCyclicNumber.{u} 15 := by
  rw [isCyclicNumber_iff_gcd_totient_eq_one]
  have htot : Nat.totient 15 = 8 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.totient_mul (by decide),
      Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
  rw [htot]
  decide

/-- `45 = 3 ^ 2 * 5` is an abelian number. -/
theorem isAbelianNumber_fortyFive : IsAbelianNumber.{u} 45 := by
  rw [isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization]
  refine ⟨by decide, ?_⟩
  rw [hasNilpotentFactorization_iff_not_dvd]
  refine ⟨by decide, fun p hp_mem q hq_mem l hl1 hle hdvd ↦ ?_⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_dvd : p ∣ 3 ^ 2 * 5 := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ 3 ^ 2 * 5 := Nat.dvd_of_mem_primeFactors hq_mem
  have hp_cases : p = 3 ∨ p = 5 := by
    rcases hp.dvd_mul.mp hp_dvd with h3 | h5
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5)
  have hq_cases : q = 3 ∨ q = 5 := by
    rcases hq.dvd_mul.mp hq_dvd with h3 | h5
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h5)
  rcases hp_cases with rfl | rfl
  · have hle2 : (45 : ℕ).factorization 3 ≤ 2 :=
      (cubefree_iff_pos_and_factorization_le_two.mp (by decide)).2 3 hp_mem
    have hl_cases : l = 1 ∨ l = 2 := by omega
    rcases hl_cases with rfl | rfl <;> rcases hq_cases with rfl | rfl <;>
      exact absurd hdvd (by decide)
  · have hnot2 : ¬ (2 ≤ (45 : ℕ).factorization 5) :=
      (Nat.prime_five.pow_dvd_iff_le_factorization (by decide)).not.mp (by decide)
    have hl_eq : l = 1 := by omega
    subst hl_eq
    rcases hq_cases with rfl | rfl <;> exact absurd hdvd (by decide)

/-- `45 = 3 ^ 2 * 5` is not a cyclic number. -/
theorem not_isCyclicNumber_fortyFive : ¬ IsCyclicNumber.{u} 45 := by
  rw [isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization]
  intro h
  exact absurd (Nat.isUnit_iff.mp (h.1 3 ⟨5, rfl⟩)) (by decide)

/-- `8 = 2 ^ 3` is a nilpotent number. -/
theorem isNilpotentNumber_eight : IsNilpotentNumber.{u} 8 :=
  isNilpotentNumber_prime_pow Nat.prime_two 3

/-- `8 = 2 ^ 3` is not an abelian number. -/
theorem not_isAbelianNumber_eight : ¬ IsAbelianNumber.{u} 8 := fun h ↦
  Nat.not_cubefree_eight (isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization.mp h).1

end Papers.arxiv_2408_08427

end
