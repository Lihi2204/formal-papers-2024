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
public import Papers.arxiv_2410_14576.MainMethod
public import Papers.arxiv_2410_14576.SibleyUniqueness

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Prime-Power Subset Splits and Idempotent Families $h_+$

This module formalizes the prime-power subset splitting constructions and the definition and basic
properties of the idempotent family $h_+$ from Section 4 (Some Further Investigation) of Suman
Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576`
(lines 254–266).

## Main declarations

- `Papers.arxiv_2410_14576.splitProd`, `Papers.arxiv_2410_14576.splitComp`: complementary
  prime-power products $p_S$ and $m_S$, with `splitProd_mul_splitComp`,
  `coprime_splitProd_splitComp`, `isExactDivisor_splitProd`, `isExactDivisor_splitComp`, and
  `primeFactors_splitProd` / `primeFactors_splitComp` APIs.
- `Papers.arxiv_2410_14576.splitIdemAddOne`, `Papers.arxiv_2410_14576.splitIdemMul`: the
  canonical nontrivial idempotents `((r * m_S + 1 : ℕ) : ZMod n)` and
  `(((p_S - r) * m_S : ℕ) : ZMod n)` for $r = \mathrm{idempotentCoeff}\ p_S\ m_S$, linked to
  `TauCeti.exactDivisorIdempotent` (`splitIdemAddOne_eq_exactDivisorIdempotent`,
  `splitIdemMul_eq_exactDivisorIdempotent`) and `TauCeti.Nat.ExactDivisor.primeFactorsEquiv`
  (`primeFactorsEquiv_splitIdemAddOne`, `primeFactorsEquiv_splitIdemMul`).
- `Papers.arxiv_2410_14576.idempotentFamily`: the family $h_+$ of idempotents obtained from all
  $h$-element subsets, with `idempotentFamily_def`, `mem_idempotentFamily_iff`,
  `mem_idempotentFamily_iff_exists_inj`, `card_idempotentFamily_le`, and
  `isNontrivialIdempotent_of_mem_idempotentFamily`.

## Source correspondence

- Section 4, definition of $h_+$ and $|h_+| \le 2\binom{k}{h}$ (lines 257–266):
  `splitProd`, `splitComp`, `splitIdemAddOne`, `splitIdemMul`, `idempotentFamily`,
  `mem_idempotentFamily_iff_exists_inj`, `card_idempotentFamily_le`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576 TauCeti.ExactDivisor

section PrimeSplit

variable {k : ℕ} (p_ α : Fin k → ℕ)

/-- Product of prime powers `p_ i ^ α i` over a subset `S : Finset (Fin k)`. -/
def splitProd (S : Finset (Fin k)) : ℕ :=
  ∏ i ∈ S, p_ i ^ α i

theorem splitProd_def (S : Finset (Fin k)) :
    splitProd p_ α S = ∏ i ∈ S, p_ i ^ α i := (rfl)

/-- Complementary product `∏ i ∈ Sᶜ, p_ i ^ α i`. -/
def splitComp (S : Finset (Fin k)) : ℕ :=
  ∏ i ∈ Sᶜ, p_ i ^ α i

theorem splitComp_def (S : Finset (Fin k)) :
    splitComp p_ α S = ∏ i ∈ Sᶜ, p_ i ^ α i := (rfl)

@[simp]
theorem splitProd_compl (S : Finset (Fin k)) :
    splitProd p_ α Sᶜ = splitComp p_ α S := (rfl)

@[simp]
theorem splitComp_compl (S : Finset (Fin k)) :
    splitComp p_ α Sᶜ = splitProd p_ α S := by
  simp [splitComp_def, splitProd_def]

/-- For every subset `S : Finset (Fin k)`, `splitProd p_ α S * splitComp p_ α S = ∏ i, p_ i ^ α i`.
-/
theorem splitProd_mul_splitComp (S : Finset (Fin k)) :
    splitProd p_ α S * splitComp p_ α S = ∏ i : Fin k, p_ i ^ α i := by
  rw [splitProd_def, splitComp_def]
  exact Finset.prod_mul_prod_compl S (fun i ↦ p_ i ^ α i)

private lemma prod_primePow_pos (hp_prime : ∀ i, (p_ i).Prime) :
    0 < ∏ i : Fin k, p_ i ^ α i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)

private lemma splitProd_pos (hp_prime : ∀ i, (p_ i).Prime) (S : Finset (Fin k)) :
    0 < splitProd p_ α S := by
  rw [splitProd_def]
  exact Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)

private lemma splitComp_pos (hp_prime : ∀ i, (p_ i).Prime) (S : Finset (Fin k)) :
    0 < splitComp p_ α S := by
  rw [← splitProd_compl]
  exact splitProd_pos p_ α hp_prime Sᶜ

/-- If `S.Nonempty` and every `p_ i` is prime with `1 ≤ α i`, then `2 ≤ splitProd p_ α S`. -/
theorem two_le_splitProd (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) : 2 ≤ splitProd p_ α S := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hp2 : 2 ≤ p_ i₀ ^ α i₀ :=
    le_trans (hp_prime i₀).two_le (Nat.le_self_pow (by have := hα i₀; omega) _)
  have hdvd : p_ i₀ ^ α i₀ ∣ splitProd p_ α S := by
    rw [splitProd_def]
    exact Finset.dvd_prod_of_mem _ hi₀
  exact le_trans hp2 (Nat.le_of_dvd (splitProd_pos p_ α hp_prime S) hdvd)

/-- If `Sᶜ.Nonempty` and every `p_ i` is prime with `1 ≤ α i`, then `2 ≤ splitComp p_ α S`. -/
theorem two_le_splitComp (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hSc : Sᶜ.Nonempty) : 2 ≤ splitComp p_ α S :=
  two_le_splitProd p_ α hp_prime hα hSc

/-- When `p_` is an injective family of primes, `splitProd p_ α S` and `splitComp p_ α S` are
coprime for every `S : Finset (Fin k)`. -/
theorem coprime_splitProd_splitComp (hp_prime : ∀ i, (p_ i).Prime)
    (hp_inj : Function.Injective p_) (S : Finset (Fin k)) :
    (splitProd p_ α S).Coprime (splitComp p_ α S) := by
  rw [splitProd_def, splitComp_def]
  refine Nat.coprime_prod_left_iff.mpr fun i hi ↦
    Nat.coprime_prod_right_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ by
    subst h
    exact (Finset.mem_compl.mp hj) hi
  exact ((Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr
    (fun h ↦ hij (hp_inj h))).pow (α i) (α j)

/-- When `p_` is an injective family of primes, `splitProd p_ α S` is an exact divisor of
`∏ i, p_ i ^ α i`. -/
theorem isExactDivisor_splitProd (hp_prime : ∀ i, (p_ i).Prime)
    (hp_inj : Function.Injective p_) (S : Finset (Fin k)) :
    splitProd p_ α S ∥ ∏ i : Fin k, p_ i ^ α i := by
  have hpos := splitProd_pos p_ α hp_prime S
  have hmul := splitProd_mul_splitComp p_ α S
  refine ⟨⟨splitComp p_ α S, hmul.symm⟩, ?_⟩
  rw [← hmul, Nat.mul_div_right _ hpos]
  exact coprime_splitProd_splitComp p_ α hp_prime hp_inj S

/-- When `p_` is an injective family of primes, `splitComp p_ α S` is an exact divisor of
`∏ i, p_ i ^ α i`. -/
theorem isExactDivisor_splitComp (hp_prime : ∀ i, (p_ i).Prime)
    (hp_inj : Function.Injective p_) (S : Finset (Fin k)) :
    splitComp p_ α S ∥ ∏ i : Fin k, p_ i ^ α i := by
  rw [← splitProd_compl]
  exact isExactDivisor_splitProd p_ α hp_prime hp_inj Sᶜ

/-- The set of prime factors of `splitProd p_ α S` is `S.image p_` when `p_` is a family of
primes with `1 ≤ α i`. -/
@[simp]
theorem primeFactors_splitProd (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (S : Finset (Fin k)) :
    (splitProd p_ α S).primeFactors = S.image p_ := by
  have hne : splitProd p_ α S ≠ 0 := (splitProd_pos p_ α hp_prime S).ne'
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · rintro ⟨hq_prime, hq_dvd⟩
    rw [splitProd_def] at hq_dvd
    obtain ⟨i, hi, hidvd⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd
    exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i)).mp
      (hq_prime.dvd_of_dvd_pow hidvd)).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨hp_prime i, ?_⟩
    rw [splitProd_def]
    exact dvd_trans (dvd_pow_self (p_ i) (by have := hα i; omega))
      (Finset.dvd_prod_of_mem _ hi)

/-- The set of prime factors of `splitComp p_ α S` is `Sᶜ.image p_`. -/
@[simp]
theorem primeFactors_splitComp (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (S : Finset (Fin k)) :
    (splitComp p_ α S).primeFactors = Sᶜ.image p_ := by
  rw [← splitProd_compl]
  exact primeFactors_splitProd p_ α hp_prime hα Sᶜ

/-- The first idempotent `(r * m_S + 1 : ZMod n)` associated to the split `(splitProd, splitComp)`
where `r = idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)`. -/
def splitIdemAddOne (S : Finset (Fin k)) : ZMod (∏ i : Fin k, p_ i ^ α i) :=
  ((idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) * splitComp p_ α S + 1 : ℕ) :
    ZMod (∏ i : Fin k, p_ i ^ α i))

theorem splitIdemAddOne_def (S : Finset (Fin k)) :
    splitIdemAddOne p_ α S =
      ((idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) * splitComp p_ α S + 1 : ℕ) :
        ZMod (∏ i : Fin k, p_ i ^ α i)) := (rfl)

/-- The second idempotent `((p_S - r) * m_S : ZMod n)` associated to the split
`(splitProd, splitComp)` where `r = idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)`. -/
def splitIdemMul (S : Finset (Fin k)) : ZMod (∏ i : Fin k, p_ i ^ α i) :=
  (((splitProd p_ α S - idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)) *
      splitComp p_ α S : ℕ) :
    ZMod (∏ i : Fin k, p_ i ^ α i))

theorem splitIdemMul_def (S : Finset (Fin k)) :
    splitIdemMul p_ α S =
      (((splitProd p_ α S - idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)) *
          splitComp p_ α S : ℕ) :
        ZMod (∏ i : Fin k, p_ i ^ α i)) := (rfl)

/-- `splitIdemAddOne p_ α S` equals `TauCeti.exactDivisorIdempotent n (splitComp p_ α S)`. -/
theorem splitIdemAddOne_eq_exactDivisorIdempotent
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    splitIdemAddOne p_ α S =
      TauCeti.exactDivisorIdempotent (∏ i : Fin k, p_ i ^ α i) (splitComp p_ α S) :=
  natCast_idempotentCoeff_mul_add_one_eq_exactDivisorIdempotent
    (splitProd_mul_splitComp p_ α S).symm
    (two_le_splitProd p_ α hp_prime hα hS)
    (splitComp_pos p_ α hp_prime S)
    (coprime_splitProd_splitComp p_ α hp_prime hp_inj S)

/-- `splitIdemMul p_ α S` equals `TauCeti.exactDivisorIdempotent n (splitProd p_ α S)`. -/
theorem splitIdemMul_eq_exactDivisorIdempotent
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    splitIdemMul p_ α S =
      TauCeti.exactDivisorIdempotent (∏ i : Fin k, p_ i ^ α i) (splitProd p_ α S) :=
  natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent
    (splitProd_mul_splitComp p_ α S).symm
    (two_le_splitProd p_ α hp_prime hα hS)
    (splitComp_pos p_ α hp_prime S)
    (coprime_splitProd_splitComp p_ α hp_prime hp_inj S)

/-- Complementing the subset `S` swaps `splitIdemAddOne` and `splitIdemMul`. -/
@[simp]
theorem splitIdemAddOne_compl
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    splitIdemAddOne p_ α Sᶜ = splitIdemMul p_ α S := by
  rw [splitIdemAddOne_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hSc,
    splitComp_compl, splitIdemMul_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS]

/-- Complementing the subset `S` swaps `splitIdemMul` and `splitIdemAddOne`. -/
@[simp]
theorem splitIdemMul_compl
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    splitIdemMul p_ α Sᶜ = splitIdemAddOne p_ α S := by
  rw [splitIdemMul_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hSc,
    splitProd_compl, splitIdemAddOne_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS]

/-- For nonempty proper `S`, `splitIdemAddOne p_ α S` is a nontrivial idempotent. -/
theorem isNontrivialIdempotent_splitIdemAddOne
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    IsNontrivialIdempotent (splitIdemAddOne p_ α S) := by
  have hp2 : 2 ≤ splitProd p_ α S := two_le_splitProd p_ α hp_prime hα hS
  have hm2 : 2 ≤ splitComp p_ α S := two_le_splitComp p_ α hp_prime hα hSc
  have hcop : (splitProd p_ α S).Coprime (splitComp p_ α S) :=
    coprime_splitProd_splitComp p_ α hp_prime hp_inj S
  let r := idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)
  let t := splitComp p_ α S % splitProd p_ α S
  have hpair := isNontrivialIdempotent_pair_of_dvd
    (k := 1) (p := splitProd p_ α S) (n := ∏ i : Fin k, p_ i ^ α i)
    (m := splitComp p_ α S) (s := splitComp p_ α S / splitProd p_ α S) (t := t) (r := r)
    (p_ := ![splitProd p_ α S]) (α := ![1])
    (by rw [Fin.prod_univ_one]; simp) (splitProd_mul_splitComp p_ α S).symm hm2
    (fun i ↦ by fin_cases i; exact hcop) (Nat.div_add_mod _ _).symm
    (one_le_idempotentCoeff hp2 hcop) (idempotentCoeff_le hp2)
    (dvd_idempotentCoeff_mul_mod_add_one hp2 hcop)
  exact hpair.1

/-- For nonempty proper `S`, `splitIdemMul p_ α S` is a nontrivial idempotent. -/
theorem isNontrivialIdempotent_splitIdemMul
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    IsNontrivialIdempotent (splitIdemMul p_ α S) := by
  rw [← splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS hSc]
  exact isNontrivialIdempotent_splitIdemAddOne p_ α hp_prime hp_inj hα hSc
    (by simpa using hS)

/-- For nonempty `S`, `splitIdemAddOne p_ α S` is an idempotent element. -/
theorem isIdempotentElem_splitIdemAddOne
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    IsIdempotentElem (splitIdemAddOne p_ α S) := by
  rw [splitIdemAddOne_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS]
  exact (isExactDivisor_splitComp p_ α hp_prime hp_inj S).isIdempotentElem_exactDivisorIdempotent

/-- For nonempty `S`, `splitIdemMul p_ α S` is an idempotent element. -/
theorem isIdempotentElem_splitIdemMul
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    IsIdempotentElem (splitIdemMul p_ α S) := by
  rw [splitIdemMul_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS]
  exact (isExactDivisor_splitProd p_ α hp_prime hp_inj S).isIdempotentElem_exactDivisorIdempotent

/-- For nonempty `S`, `splitIdemAddOne p_ α S` and `splitIdemMul p_ α S` are distinct. -/
theorem splitIdemAddOne_ne_splitIdemMul
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    splitIdemAddOne p_ α S ≠ splitIdemMul p_ α S := by
  intro heq
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  let qComp : TauCeti.Nat.ExactDivisor n :=
    ⟨splitComp p_ α S, isExactDivisor_splitComp p_ α hp_prime hp_inj S⟩
  let qProd : TauCeti.Nat.ExactDivisor n :=
    ⟨splitProd p_ α S, isExactDivisor_splitProd p_ α hp_prime hp_inj S⟩
  have hsub : (isIdempotentElemEquivExactDivisor hn0).symm qComp =
      (isIdempotentElemEquivExactDivisor hn0).symm qProd := by
    refine Subtype.ext ?_
    simp only [coe_isIdempotentElemEquivExactDivisor_symm_apply, qComp, qProd]
    rw [← splitIdemAddOne_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS,
      ← splitIdemMul_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS]
    exact heq
  have hq : qComp = qProd := (isIdempotentElemEquivExactDivisor hn0).symm.injective hsub
  have hpf := congrArg (fun q : TauCeti.Nat.ExactDivisor n ↦ q.val.primeFactors) hq
  simp only [qComp, qProd, primeFactors_splitComp p_ α hp_prime hα,
    primeFactors_splitProd p_ α hp_prime hα] at hpf
  obtain ⟨i₀, hi₀⟩ := hS
  have him : p_ i₀ ∈ Sᶜ.image p_ := hpf ▸ Finset.mem_image_of_mem p_ hi₀
  obtain ⟨j₀, hj₀, hpeq⟩ := Finset.mem_image.mp him
  have hij : j₀ = i₀ := hp_inj hpeq
  subst hij
  exact (Finset.mem_compl.mp hj₀) hi₀

/-- Under `isIdempotentElemEquivExactDivisor` followed by `primeFactorsEquiv`, `splitIdemMul p_ α S`
corresponds to `S.image p_`. -/
theorem primeFactorsEquiv_splitIdemMul
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    (TauCeti.Nat.ExactDivisor.primeFactorsEquiv (∏ i : Fin k, p_ i ^ α i)
      (isIdempotentElemEquivExactDivisor
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)
        ⟨splitIdemMul p_ α S,
          isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hS⟩)).1 =
      S.image p_ := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  let qProd : TauCeti.Nat.ExactDivisor n :=
    ⟨splitProd p_ α S, isExactDivisor_splitProd p_ α hp_prime hp_inj S⟩
  have h_sub :
      (⟨splitIdemMul p_ α S,
          isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hS⟩ :
          {e : ZMod n // IsIdempotentElem e}) =
        (isIdempotentElemEquivExactDivisor hn0).symm qProd := by
    refine Subtype.ext ?_
    simp only [coe_isIdempotentElemEquivExactDivisor_symm_apply, qProd]
    exact splitIdemMul_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS
  rw [h_sub, (isIdempotentElemEquivExactDivisor hn0).apply_symm_apply,
    TauCeti.Nat.ExactDivisor.coe_primeFactorsEquiv]
  exact primeFactors_splitProd p_ α hp_prime hα S

/-- Under `isIdempotentElemEquivExactDivisor` followed by `primeFactorsEquiv`,
`splitIdemAddOne p_ α S` corresponds to `Sᶜ.image p_`. -/
theorem primeFactorsEquiv_splitIdemAddOne
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    (TauCeti.Nat.ExactDivisor.primeFactorsEquiv (∏ i : Fin k, p_ i ^ α i)
      (isIdempotentElemEquivExactDivisor
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)
        ⟨splitIdemAddOne p_ α S,
          isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hS⟩)).1 =
      Sᶜ.image p_ := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  let qComp : TauCeti.Nat.ExactDivisor n :=
    ⟨splitComp p_ α S, isExactDivisor_splitComp p_ α hp_prime hp_inj S⟩
  have h_sub :
      (⟨splitIdemAddOne p_ α S,
          isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hS⟩ :
          {e : ZMod n // IsIdempotentElem e}) =
        (isIdempotentElemEquivExactDivisor hn0).symm qComp := by
    refine Subtype.ext ?_
    simp only [coe_isIdempotentElemEquivExactDivisor_symm_apply, qComp]
    exact splitIdemAddOne_eq_exactDivisorIdempotent p_ α hp_prime hp_inj hα hS
  rw [h_sub, (isIdempotentElemEquivExactDivisor hn0).apply_symm_apply,
    TauCeti.Nat.ExactDivisor.coe_primeFactorsEquiv]
  exact primeFactors_splitComp p_ α hp_prime hα S

/-- The family `h_+` of nontrivial idempotents of `ZMod n` obtained via the main method from all
`h`-element subsets of the `k` prime-power factors of `n = ∏ i : Fin k, p_ i ^ α i`. -/
def idempotentFamily (h : ℕ) : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)) :=
  (Finset.univ.powersetCard h).biUnion fun S ↦ {splitIdemAddOne p_ α S, splitIdemMul p_ α S}

theorem idempotentFamily_def (h : ℕ) :
    idempotentFamily p_ α h =
      (Finset.univ.powersetCard h).biUnion fun S ↦
        {splitIdemAddOne p_ α S, splitIdemMul p_ α S} := (rfl)

@[simp]
theorem mem_idempotentFamily_iff {h : ℕ} {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ idempotentFamily p_ α h ↔
      ∃ S : Finset (Fin k), S.card = h ∧
        (e = splitIdemAddOne p_ α S ∨ e = splitIdemMul p_ α S) := by
  simp [idempotentFamily_def]

/-- For an injective family of primes `p_` with positive exponents `1 ≤ α i` and `1 ≤ h`,
characterizes `idempotentFamily p_ α h` via injective tuples `j : Fin h → Fin k`,
`m = p * s + t` with `1 ≤ t ≤ p - 1`, `1 ≤ r ≤ p - 1`, and `p ∣ r * t + 1`. -/
theorem mem_idempotentFamily_iff_exists_inj
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h)
    {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ idempotentFamily p_ α h ↔
      ∃ (j : Fin h → Fin k) (p m s t r : ℕ),
        Function.Injective j ∧
        p = ∏ a : Fin h, p_ (j a) ^ α (j a) ∧
        m = ∏ i ∈ (Finset.univ.image j)ᶜ, p_ i ^ α i ∧
        m = p * s + t ∧ 1 ≤ t ∧ t ≤ p - 1 ∧
        1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * t + 1 ∧
        (e = ((r * m + 1 : ℕ) : ZMod (∏ i : Fin k, p_ i ^ α i)) ∨
          e = (((p - r) * m : ℕ) : ZMod (∏ i : Fin k, p_ i ^ α i))) := by
  rw [mem_idempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, he⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let e_fin : Fin h ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let jEmb : Fin h ↪ Fin k :=
      ⟨fun a ↦ (e_fin a).1, fun a b hab ↦ e_fin.injective (Subtype.ext hab)⟩
    have hj_eq : Finset.univ.map jEmb = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact (e_fin a).2
      · intro hx
        refine ⟨e_fin.symm ⟨x, hx⟩, ?_⟩
        exact congrArg Subtype.val (e_fin.apply_symm_apply ⟨x, hx⟩)
    have hj_img : Finset.univ.image jEmb = S := by
      rw [← Finset.map_eq_image, hj_eq]
    have hp_eq : splitProd p_ α S = ∏ a : Fin h, p_ (jEmb a) ^ α (jEmb a) := by
      rw [splitProd_def, ← hj_eq, Finset.prod_map]
    have hm_eq : splitComp p_ α S = ∏ i ∈ (Finset.univ.image jEmb)ᶜ, p_ i ^ α i := by
      rw [splitComp_def, hj_img]
    have hp2 : 2 ≤ splitProd p_ α S := two_le_splitProd p_ α hp_prime hα hS_ne
    have hcop : (splitProd p_ α S).Coprime (splitComp p_ α S) :=
      coprime_splitProd_splitComp p_ α hp_prime hp_inj S
    let s := splitComp p_ α S / splitProd p_ α S
    let t := splitComp p_ α S % splitProd p_ α S
    have hst : splitComp p_ α S = splitProd p_ α S * s + t := (Nat.div_add_mod _ _).symm
    have ht_ne : t ≠ 0 := fun ht0 ↦ by
      have hdvd : splitProd p_ α S ∣ splitComp p_ α S := by
        rw [hst, ht0, add_zero]
        exact dvd_mul_right _ _
      have hle : splitProd p_ α S ≤ 1 :=
        Nat.le_of_dvd one_pos (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd)
      omega
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_ne
    have htp : t ≤ splitProd p_ α S - 1 := by
      have hlt := Nat.mod_lt (splitComp p_ α S) (by omega : 0 < splitProd p_ α S)
      omega
    let r := idempotentCoeff (splitProd p_ α S) (splitComp p_ α S)
    refine ⟨jEmb, splitProd p_ α S, splitComp p_ α S, s, t, r, jEmb.injective, hp_eq,
      hm_eq, hst, ht1, htp, one_le_idempotentCoeff hp2 hcop, idempotentCoeff_le hp2,
      dvd_idempotentCoeff_mul_mod_add_one hp2 hcop, ?_⟩
    exact he.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr h2)
  · rintro ⟨j, p, m, s, t, r, hj_inj, hp_eq, hm_eq, hst, ht1, htp, hr1, hrp, hdvd, he⟩
    let S := Finset.univ.image j
    have hS_card : S.card = h := by
      rw [Finset.card_image_of_injective _ hj_inj, Finset.card_fin]
    have hpS_eq : p = splitProd p_ α S := by
      rw [hp_eq, splitProd_def, ← Finset.prod_image (f := fun i ↦ p_ i ^ α i)
        (fun a _ b _ h ↦ hj_inj h)]
    have hmS_eq : m = splitComp p_ α S := hm_eq
    have hp2 : 2 ≤ p := by omega
    have hcop : p.Coprime m := by
      rw [hpS_eq, hmS_eq]
      exact coprime_splitProd_splitComp p_ α hp_prime hp_inj S
    have hdvd_m : p ∣ r * m + 1 := by
      rw [show r * m + 1 = p * (r * s) + (r * t + 1) by rw [hst]; ring]
      exact dvd_add (dvd_mul_right p _) hdvd
    have hr_eq : idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) = r := by
      rw [← hpS_eq, ← hmS_eq]
      exact (idempotentCoeff_eq_iff hp2 hcop).mpr ⟨hr1, hrp, hdvd_m⟩
    refine ⟨S, hS_card, ?_⟩
    rcases he with rfl | rfl
    · left
      rw [splitIdemAddOne_def, hr_eq, ← hmS_eq]
    · right
      rw [splitIdemMul_def, hr_eq, ← hpS_eq, ← hmS_eq]

/-- Trivial cardinality bound `|h_+| ≤ 2 * Nat.choose k h`. -/
theorem card_idempotentFamily_le (h : ℕ) :
    (idempotentFamily p_ α h).card ≤ 2 * Nat.choose k h := by
  rw [idempotentFamily_def]
  calc
    ((Finset.univ.powersetCard h).biUnion fun S ↦
        {splitIdemAddOne p_ α S, splitIdemMul p_ α S}).card
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard h,
          ({splitIdemAddOne p_ α S, splitIdemMul p_ α S} :
            Finset (ZMod (∏ i : Fin k, p_ i ^ α i))).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard h, 2 :=
        Finset.sum_le_sum fun S _ ↦ Finset.card_le_two
    _ = 2 * Nat.choose k h := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin, mul_comm]

/-- Every element of `idempotentFamily p_ α h` (`1 ≤ h ≤ k - 1`) is a nontrivial idempotent. -/
theorem isNontrivialIdempotent_of_mem_idempotentFamily
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1)
    {e : ZMod (∏ i : Fin k, p_ i ^ α i)} (he : e ∈ idempotentFamily p_ α h) :
    IsNontrivialIdempotent e := by
  rw [mem_idempotentFamily_iff] at he
  obtain ⟨S, hS_card, rfl | rfl⟩ := he
  · exact isNontrivialIdempotent_splitIdemAddOne p_ α hp_prime hp_inj hα
      (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega))
  · exact isNontrivialIdempotent_splitIdemMul p_ α hp_prime hp_inj hα
      (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega))

end PrimeSplit

end Papers.arxiv_2410_14576
