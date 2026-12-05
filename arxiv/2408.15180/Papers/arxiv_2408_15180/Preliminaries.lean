module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, Seewoo Lee, "Formalizing
   Mason-Stothers Theorem and its Corollaries in Lean 4", arXiv:2408.15180 (v1),
   https://arxiv.org/abs/2408.15180v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Radical
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Preliminaries: Wronskian, Radical, and Division by Radical

This module formalizes the foundational definitions and lemmas from Sections 1, 3, 4, and 7.2 of
Jineon Baek and Seewoo Lee, *Formalizing Mason--Stothers Theorem and its Corollaries in Lean 4*
(`arXiv:2408.15180v1`) directly on the canonical `Polynomial.wronskian`,
`UniqueFactorizationMonoid.primeFactors`, `UniqueFactorizationMonoid.radical`,
`EuclideanDomain.divRadical`, and `TauCeti.AbcConjecture` carriers:

1. **The $abc$ Conjecture** (Section 1, Conjecture 1): equivalence between the canonical
   `TauCeti.AbcConjecture` proposition and the finiteness of coprime positive integer triples
   $(a, b, c)$ with $a + b = c$ and $c > \mathrm{rad}(a b c)^{1 + \varepsilon}$.
2. **Wronskian and Alternating Bilinear Forms**: direct proofs of the degree bounds
   $\deg W(a, b) < \deg a + \deg b$ (`WithBot ℕ` and `ℕ`), the alternating bilinear form identity
   $B(a, b) = B(b, c)$ for $a + b + c = 0$ into a cancellative additive monoid, the cyclic
   equality $W(a, b) = W(b, c) = W(c, a)$, and the coprime vanishing criterion
   $W(a, b) = 0 \iff a' = 0 \wedge b' = 0$.
3. **Radical in Unique Factorization Monoids and Polynomial Rings**: prime-factor
characterization over a field as
   monic irreducible divisors, monicity of $\mathrm{rad}(f)$, $\mathrm{rad}(c) = 1$ for every
   constant $c \in k$ (including $c = 0$), power invariance $\mathrm{rad}(a^n) = \mathrm{rad}(a)$,
   divisibility $\mathrm{rad}(a) \mid a$, coprime multiplicativity
   $\mathrm{rad}(a b) = \mathrm{rad}(a)\mathrm{rad}(b)$, negation invariance
   $\mathrm{rad}(-a) = \mathrm{rad}(a)$, prime divisibility equivalence
   $p \mid \mathrm{rad}(a) \iff p \mid a$, unit equivalence
   $\mathrm{IsUnit}(\mathrm{rad}(a)) \iff \mathrm{IsUnit}(a)$, and degree positivity equivalence
   $\deg(\mathrm{rad}(a)) = 0 \iff \deg(a) = 0$ and $\deg(\mathrm{rad}(a)) \ge 1$ for
   $\deg(a) \ge 1$.
4. **Division by the Radical and Derivative Divisibility** (`\label{lem:main}`, Section 3,
   Section 4.2, Section 7.2): `eq_divRadical`, `mul_radical_divRadical`, a direct proof of
   $a / \mathrm{rad}(a) \mid a'$ by coprime induction (`induction_on_coprime`), Wronskian
   divisibility $a / \mathrm{rad}(a) \mid W(a, b)$ and $a b c / \mathrm{rad}(a b c) \mid W(a, b)$,
   and Wagemaker's gcd-degree bound $\deg(a) \le \deg(\gcd(a, a')) + \deg(\mathrm{rad}(a))$.

## Main declarations

* `Papers.arxiv_2408_15180.abcConjecture_iff_forall_finite`: Conjecture 1 in Section 1.
* `Papers.arxiv_2408_15180.wronskian_def`,
  `Papers.arxiv_2408_15180.wronskian_degree_lt_add`,
  `Papers.arxiv_2408_15180.wronskian_natDegree_lt_add`,
  `Papers.arxiv_2408_15180.eq_of_add_add_eq_zero`,
  `Papers.arxiv_2408_15180.wronskian_eq_of_add_add_eq_zero`,
  `Papers.arxiv_2408_15180.isCoprime_wronskian_eq_zero_iff`: Definition 2 and Section 4.1.
* `Papers.arxiv_2408_15180.primeFactors_def`, `Papers.arxiv_2408_15180.radical_def`,
  `Papers.arxiv_2408_15180.radical_pow`, `Papers.arxiv_2408_15180.radical_dvd_self`,
  `Papers.arxiv_2408_15180.radical_mul`, `Papers.arxiv_2408_15180.radical_neg`,
  `Papers.arxiv_2408_15180.prime_dvd_radical_iff`,
  `Papers.arxiv_2408_15180.radical_isUnit_iff`,
  `Papers.arxiv_2408_15180.mem_primeFactors_iff_monic_irreducible_dvd`,
  `Papers.arxiv_2408_15180.monic_radical`, `Papers.arxiv_2408_15180.radical_C`,
  `Papers.arxiv_2408_15180.natDegree_radical_eq_zero_iff`,
  `Papers.arxiv_2408_15180.one_le_natDegree_radical_iff`,
  `Papers.arxiv_2408_15180.one_le_natDegree_radical`: Definition 1, Lemma 3, and Section 4.2.
* `Papers.arxiv_2408_15180.divRadical_def`, `Papers.arxiv_2408_15180.eq_divRadical`,
  `Papers.arxiv_2408_15180.mul_radical_divRadical`,
  `Papers.arxiv_2408_15180.divRadical_dvd_derivative`,
  `Papers.arxiv_2408_15180.divRadical_dvd_wronskian_left`,
  `Papers.arxiv_2408_15180.divRadical_dvd_wronskian_right`,
  `Papers.arxiv_2408_15180.divRadical_mul_dvd_wronskian`,
  `Papers.arxiv_2408_15180.natDegree_le_natDegree_gcd_derivative_add_natDegree_radical`:
  Lemma 1, Section 3 Lemma 2, Section 4.2, and Section 7.2.

## Source correspondence

* `1introduction.tex`:
  * Conjecture 1 (lines 12--18) — `Papers.arxiv_2408_15180.abcConjecture_iff_forall_finite`.
  * `\label{def:radical}` (lines 32--35) —
    `Papers.arxiv_2408_15180.mem_primeFactors_iff_monic_irreducible_dvd`,
    `Papers.arxiv_2408_15180.monic_radical`, `Papers.arxiv_2408_15180.radical_C`.
* `3mason-stothers-proof-informal.tex`:
  * `\label{def:wronskian}` (lines 5--10) — `Papers.arxiv_2408_15180.wronskian_def`,
    `Papers.arxiv_2408_15180.wronskian_eq_of_add_add_eq_zero`.
  * `\label{lem:main}` (lines 12--21) — `Papers.arxiv_2408_15180.divRadical_dvd_derivative`.
  * Lemma 2 (lines 27--29) — `Papers.arxiv_2408_15180.divRadical_dvd_wronskian_left`,
    `Papers.arxiv_2408_15180.divRadical_dvd_wronskian_right`,
    `Papers.arxiv_2408_15180.divRadical_mul_dvd_wronskian`.
* `4prelims.tex`:
  * `\label{subsec:wronskian}` (lines 16--45) — `Papers.arxiv_2408_15180.wronskian_def`,
    `Papers.arxiv_2408_15180.wronskian_degree_lt_add`,
    `Papers.arxiv_2408_15180.wronskian_natDegree_lt_add`,
    `Papers.arxiv_2408_15180.eq_of_add_add_eq_zero`.
  * `\label{subsec:radical}` (lines 77--164), `\label{lem:nzdeg}` (lines 118--137) —
    `Papers.arxiv_2408_15180.primeFactors_def`, `Papers.arxiv_2408_15180.radical_def`,
    `Papers.arxiv_2408_15180.radical_pow`, `Papers.arxiv_2408_15180.radical_dvd_self`,
    `Papers.arxiv_2408_15180.radical_mul`, `Papers.arxiv_2408_15180.radical_neg`,
    `Papers.arxiv_2408_15180.prime_dvd_radical_iff`,
    `Papers.arxiv_2408_15180.radical_isUnit_iff`,
    `Papers.arxiv_2408_15180.natDegree_radical_eq_zero_iff`,
    `Papers.arxiv_2408_15180.one_le_natDegree_radical_iff`,
    `Papers.arxiv_2408_15180.one_le_natDegree_radical`,
    `Papers.arxiv_2408_15180.divRadical_def`, `Papers.arxiv_2408_15180.eq_divRadical`,
    `Papers.arxiv_2408_15180.mul_radical_divRadical`,
    `Papers.arxiv_2408_15180.divRadical_dvd_derivative`.
* `7comparison.tex`:
  * `\label{subsec:comp-wagemaker}` (lines 79--83) —
    `Papers.arxiv_2408_15180.natDegree_le_natDegree_gcd_derivative_add_natDegree_radical`.

## Formalization Notes

None in the sections formalized by this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid EuclideanDomain
open scoped Polynomial

namespace Papers.arxiv_2408_15180

/-! ### Section 1: The $abc$ Conjecture -/

/-- Equivalence between the canonical `TauCeti.AbcConjecture` proposition and the finiteness of
pairwise coprime positive integer triples $(a, b, c)$ satisfying $a + b = c$ and
$\mathrm{rad}(a b c)^{1 + \varepsilon} < c$ for every $\varepsilon > 0$. -/
theorem abcConjecture_iff_forall_finite :
    TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        {(a, b, c) : ℕ × ℕ × ℕ |
          0 < a ∧ 0 < b ∧ 0 < c ∧
          ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
          a + b = c ∧
          ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite :=
  TauCeti.abcConjecture_iff_forall_finite

/-! ### Section 3 & Section 4.1: Wronskian and Alternating Bilinear Maps -/

section Wronskian

variable {R : Type*} [CommRing R]

/-- Definitional formula $W(a, b) = a b' - a' b$ for `Polynomial.wronskian`. -/
theorem wronskian_def (a b : R[X]) :
    Polynomial.wronskian a b = a * derivative b - derivative a * b :=
  rfl

/-- For nonzero polynomials $a, b \in R[X]$, the `WithBot ℕ`-valued degree of $W(a, b)$ is strictly
less than $\deg(a) + \deg(b)$. -/
theorem wronskian_degree_lt_add {a b : R[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Polynomial.wronskian a b).degree < a.degree + b.degree := by
  calc (Polynomial.wronskian a b).degree
      ≤ max (a * derivative b).degree (derivative a * b).degree :=
        Polynomial.degree_sub_le _ _
    _ < a.degree + b.degree := by
        rw [max_lt_iff]
        constructor
        · refine (Polynomial.degree_mul_le a (derivative b)).trans_lt ?_
          rw [← Polynomial.degree_ne_bot] at ha
          rw [WithBot.add_lt_add_iff_left ha]
          exact Polynomial.degree_derivative_lt hb
        · refine (Polynomial.degree_mul_le (derivative a) b).trans_lt ?_
          rw [← Polynomial.degree_ne_bot] at hb
          rw [WithBot.add_lt_add_iff_right hb]
          exact Polynomial.degree_derivative_lt ha

/-- If the Wronskian $W(a, b)$ is nonzero, its natural degree is strictly less than
$\deg(a) + \deg(b)$. -/
theorem wronskian_natDegree_lt_add {a b : R[X]} (hw : Polynomial.wronskian a b ≠ 0) :
    (Polynomial.wronskian a b).natDegree < a.natDegree + b.natDegree := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hw (by simp [wronskian_def])
  have hb : b ≠ 0 := by
    rintro rfl
    exact hw (by simp [wronskian_def])
  have hlt := wronskian_degree_lt_add ha hb
  rw [Polynomial.degree_eq_natDegree hw, Polynomial.degree_eq_natDegree ha,
    Polynomial.degree_eq_natDegree hb, ← Nat.cast_add, Nat.cast_lt] at hlt
  exact hlt

/-- For any alternating bilinear map $B : M \to_R M \to_R N$ into a cancellative additive monoid
and elements $a, b, c \in M$ satisfying $a + b + c = 0$, $B(a, b) = B(b, c)$. -/
theorem eq_of_add_add_eq_zero {R₁ M N : Type*} [CommSemiring R₁] [AddCommGroup M]
    [AddCommMonoid N] [IsCancelAdd N] [Module R₁ M] [Module R₁ N]
    {B : M →ₗ[R₁] M →ₗ[R₁] N} {a b c : M} (H : B.IsAlt) (hAdd : a + b + c = 0) :
    B a b = B b c := by
  have h1 : B (a + b + c) b = 0 := by rw [hAdd, map_zero, LinearMap.zero_apply]
  have h2 : B a b + B c b = 0 := by
    simpa only [map_add, LinearMap.add_apply, H b, add_zero] using h1
  have hskew : B b c + B c b = 0 := by
    have hbc : B (b + c) (b + c) = 0 := H (b + c)
    rw [add_comm]
    simpa only [map_add, LinearMap.add_apply, H b, H c, zero_add, add_zero] using hbc
  exact add_right_cancel (h2.trans hskew.symm)

/-- If $a, b, c \in R[X]$ satisfy $a + b + c = 0$, then $W(a, b) = W(b, c)$ and
$W(b, c) = W(c, a)$. -/
theorem wronskian_eq_of_add_add_eq_zero {a b c : R[X]} (hAdd : a + b + c = 0) :
    Polynomial.wronskian a b = Polynomial.wronskian b c ∧
      Polynomial.wronskian b c = Polynomial.wronskian c a := by
  have h1 : Polynomial.wronskian a b = Polynomial.wronskian b c :=
    eq_of_add_add_eq_zero (B := Polynomial.wronskianBilin R) Polynomial.isAlt_wronskianBilin hAdd
  have hAdd' : b + c + a = 0 := by rwa [add_rotate] at hAdd
  have h2 : Polynomial.wronskian b c = Polynomial.wronskian c a :=
    eq_of_add_add_eq_zero (B := Polynomial.wronskianBilin R) Polynomial.isAlt_wronskianBilin hAdd'
  exact ⟨h1, h2⟩

/-- Over a commutative ring without zero divisors, the Wronskian of two coprime polynomials vanishes
if and only if both formal derivatives vanish. -/
theorem isCoprime_wronskian_eq_zero_iff [NoZeroDivisors R] {a b : R[X]} (hc : IsCoprime a b) :
    Polynomial.wronskian a b = 0 ↔ derivative a = 0 ∧ derivative b = 0 := by
  constructor
  · intro hw
    rw [wronskian_def, sub_eq_zero] at hw
    constructor
    · rw [← Polynomial.dvd_derivative_iff]
      exact hc.dvd_of_dvd_mul_right (hw ▸ dvd_mul_right a (derivative b))
    · rw [← Polynomial.dvd_derivative_iff]
      exact hc.symm.dvd_of_dvd_mul_left (hw.symm ▸ dvd_mul_left b (derivative a))
  · rintro ⟨hda, hdb⟩
    rw [wronskian_def, hda, hdb, mul_zero, zero_mul, sub_self]

end Wronskian

/-! ### Section 4.2: Radical in Unique Factorization Monoids and Domains -/

section RadicalMonoid

variable {M : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M]
  [NormalizationMonoid M]

/-- Definitional formula for `UniqueFactorizationMonoid.primeFactors` as
`(normalizedFactors a).toFinset`. -/
theorem primeFactors_def [DecidableEq M] (a : M) :
    UniqueFactorizationMonoid.primeFactors a = (normalizedFactors a).toFinset :=
  (UniqueFactorizationMonoid.toFinset_normalizedFactors (a := a)).symm

/-- Definitional formula for `UniqueFactorizationMonoid.radical` as
`(primeFactors a).prod id`. -/
theorem radical_def (a : M) :
    UniqueFactorizationMonoid.radical a = (UniqueFactorizationMonoid.primeFactors a).prod id :=
  rfl

/-- Power invariance of the radical: $\mathrm{rad}(a^n) = \mathrm{rad}(a)$ for every $n > 0$. -/
theorem radical_pow (a : M) {n : ℕ} (hn : 0 < n) :
    UniqueFactorizationMonoid.radical (a ^ n) = UniqueFactorizationMonoid.radical a := by
  classical
  rw [radical_def, radical_def, primeFactors_def, primeFactors_def,
    normalizedFactors_pow, Multiset.toFinset_nsmul _ _ hn.ne']

/-- The radical $\mathrm{rad}(a)$ divides $a$ for every $a \in M$ (via
`Multiset.prod_dvd_prod_of_le` on the deduped multiset of normalized prime factors). -/
theorem radical_dvd_self (a : M) :
    UniqueFactorizationMonoid.radical a ∣ a := by
  classical
  by_cases ha : a = 0
  · subst ha
    exact dvd_zero _
  · rw [radical_def, primeFactors_def, Finset.prod_eq_multiset_prod, Multiset.map_id]
    have hle : (normalizedFactors a).toFinset.val ≤ normalizedFactors a :=
      Multiset.dedup_le _
    exact (Multiset.prod_dvd_prod_of_le hle).trans (prod_normalizedFactors ha).dvd

/-- For a nonzero element $a \in M$ and a prime element $p \in M$, $p$ divides $\mathrm{rad}(a)$ if
and only if $p$ divides $a$. -/
theorem prime_dvd_radical_iff {a p : M} (ha : a ≠ 0) (hp : Prime p) :
    p ∣ UniqueFactorizationMonoid.radical a ↔ p ∣ a := by
  classical
  refine ⟨fun h ↦ h.trans (radical_dvd_self a), fun hpa ↦ ?_⟩
  have hmem : normalize p ∈ UniqueFactorizationMonoid.primeFactors a := by
    rw [UniqueFactorizationMonoid.mem_primeFactors]
    refine Multiset.subset_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors hp.ne_zero ha).mp hpa) ?_
    rw [normalizedFactors_irreducible hp.irreducible]
    exact Multiset.mem_singleton_self _
  have hnorm_dvd : normalize p ∣ UniqueFactorizationMonoid.radical a := by
    rw [radical_def]
    simpa only [id_eq] using Finset.dvd_prod_of_mem id hmem
  exact (associated_normalize p).dvd.trans hnorm_dvd

/-- For a nonzero element $a \in M$, $\mathrm{rad}(a)$ is a unit if and only if $a$ is a unit. -/
theorem radical_isUnit_iff {a : M} (h : a ≠ 0) :
    IsUnit (UniqueFactorizationMonoid.radical a) ↔ IsUnit a := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hnu
    obtain ⟨p, hp⟩ := exists_mem_normalizedFactors h hnu
    have hprime : Prime p := prime_of_normalized_factor p hp
    have hdvd : p ∣ a := dvd_of_mem_normalizedFactors hp
    have hp_rad : p ∣ UniqueFactorizationMonoid.radical a :=
      (prime_dvd_radical_iff h hprime).mpr hdvd
    exact hprime.not_isUnit (isUnit_of_dvd_unit hp_rad hu)
  · rw [UniqueFactorizationMonoid.radical_of_isUnit hu]
    exact isUnit_one

end RadicalMonoid

section RadicalDomain

variable {R : Type*} [CommRing R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R]

/-- Multiplicativity of the radical on coprime elements: $\mathrm{rad}(a b) =
\mathrm{rad}(a)\mathrm{rad}(b)$ whenever `IsCoprime a b`. -/
theorem radical_mul {a b : R} (hc : IsCoprime a b) :
    UniqueFactorizationMonoid.radical (a * b) =
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hbu : IsUnit b := isCoprime_zero_left.mp hc
    rw [zero_mul, UniqueFactorizationMonoid.radical_zero,
      UniqueFactorizationMonoid.radical_of_isUnit hbu, mul_one]
  · by_cases hb : b = 0
    · subst hb
      have hau : IsUnit a := isCoprime_zero_right.mp hc
      rw [mul_zero, UniqueFactorizationMonoid.radical_zero,
        UniqueFactorizationMonoid.radical_of_isUnit hau, one_mul]
    · have hdisj : Disjoint (UniqueFactorizationMonoid.primeFactors a)
          (UniqueFactorizationMonoid.primeFactors b) := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        rw [UniqueFactorizationMonoid.mem_primeFactors] at hpa hpb
        have hprime : Prime p := prime_of_normalized_factor p hpa
        exact hprime.not_isUnit (hc.isUnit_of_dvd' (dvd_of_mem_normalizedFactors hpa)
          (dvd_of_mem_normalizedFactors hpb))
      have hunion : UniqueFactorizationMonoid.primeFactors (a * b) =
          UniqueFactorizationMonoid.primeFactors a ∪ UniqueFactorizationMonoid.primeFactors b := by
        rw [primeFactors_def, primeFactors_def, primeFactors_def,
          normalizedFactors_mul ha hb, Multiset.toFinset_add]
      rw [radical_def, radical_def, radical_def, hunion, Finset.prod_union hdisj]

/-- Negation invariance of the radical: $\mathrm{rad}(-a) = \mathrm{rad}(a)$. -/
theorem radical_neg {a : R} :
    UniqueFactorizationMonoid.radical (-a) = UniqueFactorizationMonoid.radical a :=
  UniqueFactorizationMonoid.radical_eq_of_associated (Associated.neg_left Associated.rfl)

end RadicalDomain

/-! ### Section 4.2 & Section 7.2: Polynomial Radical and `divRadical` over a Field -/

section PolynomialRadical

variable {k : Type*} [Field k] [DecidableEq k]

/-- Over a field $k$, the prime factors of a nonzero polynomial $f \in k[X]$ are precisely its
monic irreducible divisors. -/
theorem mem_primeFactors_iff_monic_irreducible_dvd {f p : k[X]} (hf : f ≠ 0) :
    p ∈ UniqueFactorizationMonoid.primeFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_primeFactors, Polynomial.mem_normalizedFactors_iff hf]
  tauto

/-- For every polynomial $f \in k[X]$ over a field $k$, $\mathrm{rad}(f)$ is monic. -/
theorem monic_radical (f : k[X]) : (UniqueFactorizationMonoid.radical f).Monic := by
  rw [radical_def]
  refine Polynomial.monic_prod_of_monic _ _ fun p hp ↦ ?_
  by_cases hf : f = 0
  · subst hf
    simp at hp
  · exact ((mem_primeFactors_iff_monic_irreducible_dvd hf).mp hp).1

/-- For every constant polynomial `C c : k[X]` (including `c = 0`), $\mathrm{rad}(C c) = 1$. -/
theorem radical_C (c : k) : UniqueFactorizationMonoid.radical (C c : k[X]) = 1 := by
  by_cases hc : c = 0
  · subst hc
    simp
  · exact UniqueFactorizationMonoid.radical_of_isUnit (Polynomial.isUnit_C.mpr (Ne.isUnit hc))

/-- For any polynomial $a \in k[X]$ over a field $k$, $\deg(\mathrm{rad}(a)) = 0$ if and only if
$\deg(a) = 0$. -/
theorem natDegree_radical_eq_zero_iff {a : k[X]} :
    (UniqueFactorizationMonoid.radical a).natDegree = 0 ↔ a.natDegree = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hrad_ne : UniqueFactorizationMonoid.radical a ≠ 0 :=
      UniqueFactorizationMonoid.radical_ne_zero
    have hu_rad : (UniqueFactorizationMonoid.radical a).natDegree = 0 ↔
        IsUnit (UniqueFactorizationMonoid.radical a) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hrad_ne,
        Nat.cast_eq_zero]
    have hu_a : a.natDegree = 0 ↔ IsUnit a := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha,
        Nat.cast_eq_zero]
    rw [hu_rad, hu_a]
    exact radical_isUnit_iff ha

/-- For any polynomial $a \in k[X]$ over a field $k$, $\deg(\mathrm{rad}(a)) \ge 1$ if and only if
$\deg(a) \ge 1$. -/
theorem one_le_natDegree_radical_iff {a : k[X]} :
    1 ≤ (UniqueFactorizationMonoid.radical a).natDegree ↔ 1 ≤ a.natDegree := by
  have h := natDegree_radical_eq_zero_iff (a := a)
  omega

/-- If a polynomial $a \in k[X]$ has degree at least $1$, then its radical $\mathrm{rad}(a)$ also
has degree at least $1$. -/
theorem one_le_natDegree_radical {a : k[X]} (ha : 1 ≤ a.natDegree) :
    1 ≤ (UniqueFactorizationMonoid.radical a).natDegree :=
  one_le_natDegree_radical_iff.mpr ha

/-- Definitional formula `EuclideanDomain.divRadical a = a / radical a`. -/
theorem divRadical_def (a : k[X]) :
    EuclideanDomain.divRadical a = a / UniqueFactorizationMonoid.radical a :=
  rfl

/-- If $\mathrm{rad}(a) \cdot x = a$ in $k[X]$, then $x = a / \mathrm{rad}(a)$. -/
theorem eq_divRadical {a x : k[X]} (h : UniqueFactorizationMonoid.radical a * x = a) :
    x = EuclideanDomain.divRadical a :=
  EuclideanDomain.eq_divRadical h

/-- For every polynomial $a \in k[X]$, $\mathrm{rad}(a) \cdot (a / \mathrm{rad}(a)) = a$. -/
theorem mul_radical_divRadical (a : k[X]) :
    UniqueFactorizationMonoid.radical a * EuclideanDomain.divRadical a = a :=
  EuclideanDomain.radical_mul_divRadical

/-- For every polynomial $a \in k[X]$, $a / \mathrm{rad}(a)$ divides the formal derivative $a'$,
proved by coprime induction (`induction_on_coprime`). -/
theorem divRadical_dvd_derivative (a : k[X]) :
    EuclideanDomain.divRadical a ∣ derivative a := by
  induction a using induction_on_coprime
  · case h0 =>
    rw [derivative_zero]
    exact dvd_zero _
  · case h1 u hu =>
    exact (EuclideanDomain.divRadical_isUnit hu).dvd
  · case hpr p i hp =>
    cases i with
    | zero =>
      rw [pow_zero, derivative_one]
      exact dvd_zero _
    | succ i =>
      rw [← mul_dvd_mul_iff_left UniqueFactorizationMonoid.radical_ne_zero,
        mul_radical_divRadical,
        UniqueFactorizationMonoid.radical_pow_of_prime hp i.succ_ne_zero,
        derivative_pow_succ, ← mul_assoc]
      refine dvd_mul_of_dvd_left ?_ _
      rw [mul_comm, mul_assoc]
      refine dvd_mul_of_dvd_right ?_ _
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i hp.ne_zero), dvd_normalize_iff]
  · case hcp x y hpxy hx hy =>
    have hc : IsCoprime x y :=
      EuclideanDomain.isCoprime_of_dvd
        (fun ⟨hx0, hy0⟩ ↦ not_isUnit_zero (hpxy (zero_dvd_iff.mpr hx0) (zero_dvd_iff.mpr hy0)))
        fun p hp _ hpx hpy ↦ hp (hpxy hpx hpy)
    rw [EuclideanDomain.divRadical_mul hc, derivative_mul]
    exact dvd_add (mul_dvd_mul hx (EuclideanDomain.divRadical_dvd_self y))
      (mul_dvd_mul (EuclideanDomain.divRadical_dvd_self x) hy)

/-- For any polynomials $a, b \in k[X]$, $a / \mathrm{rad}(a)$ divides the Wronskian
$W(a, b) = a b' - a' b$. -/
theorem divRadical_dvd_wronskian_left (a b : k[X]) :
    EuclideanDomain.divRadical a ∣ Polynomial.wronskian a b := by
  rw [wronskian_def]
  exact dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.divRadical_dvd_self a) _)
    (dvd_mul_of_dvd_left (divRadical_dvd_derivative a) _)

/-- For any polynomials $a, b \in k[X]$, $b / \mathrm{rad}(b)$ divides the Wronskian
$W(a, b) = a b' - a' b$. -/
theorem divRadical_dvd_wronskian_right (a b : k[X]) :
    EuclideanDomain.divRadical b ∣ Polynomial.wronskian a b := by
  rw [wronskian_def]
  exact dvd_sub (dvd_mul_of_dvd_right (divRadical_dvd_derivative b) _)
    (dvd_mul_of_dvd_right (EuclideanDomain.divRadical_dvd_self b) _)

/-- Key divisibility step in the proof of the Mason--Stothers theorem: for coprime $a, b \in k[X]$
with $a + b + c = 0$, $(a b c) / \mathrm{rad}(a b c)$ divides $W(a, b)$. -/
theorem divRadical_mul_dvd_wronskian {a b c : k[X]} (hab : IsCoprime a b)
    (hsum : a + b + c = 0) :
    EuclideanDomain.divRadical (a * b * c) ∣ Polynomial.wronskian a b := by
  have hbc : IsCoprime b c := by
    rw [add_eq_zero_iff_neg_eq] at hsum
    rw [← hsum, IsCoprime.neg_right_iff]
    simpa only [mul_one] using IsCoprime.add_mul_left_right hab.symm 1
  have hca : IsCoprime c a := by
    have hsum' : b + c + a = 0 := by rwa [add_rotate] at hsum
    rw [add_eq_zero_iff_neg_eq] at hsum'
    rw [← hsum', IsCoprime.neg_right_iff]
    simpa only [mul_one] using IsCoprime.add_mul_left_right hbc.symm 1
  have ha_dvd : EuclideanDomain.divRadical a ∣ Polynomial.wronskian a b :=
    divRadical_dvd_wronskian_left a b
  have hb_dvd : EuclideanDomain.divRadical b ∣ Polynomial.wronskian a b :=
    divRadical_dvd_wronskian_right a b
  have hc_dvd : EuclideanDomain.divRadical c ∣ Polynomial.wronskian a b := by
    rw [(wronskian_eq_of_add_add_eq_zero hsum).1]
    exact divRadical_dvd_wronskian_right b c
  rw [EuclideanDomain.divRadical_mul (hca.symm.mul_left hbc),
    EuclideanDomain.divRadical_mul hab]
  exact (hca.divRadical.symm.mul_left hbc.divRadical).mul_dvd
    (hab.divRadical.mul_dvd ha_dvd hb_dvd) hc_dvd

/-- Wagemaker's gcd-degree bound: for any polynomial $a \in k[X]$,
$\deg(a) \le \deg(\gcd(a, a')) + \deg(\mathrm{rad}(a))$. -/
theorem natDegree_le_natDegree_gcd_derivative_add_natDegree_radical (a : k[X]) :
    a.natDegree ≤
      (EuclideanDomain.gcd a (derivative a)).natDegree +
        (UniqueFactorizationMonoid.radical a).natDegree := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hdvd_gcd : EuclideanDomain.divRadical a ∣ EuclideanDomain.gcd a (derivative a) :=
      EuclideanDomain.dvd_gcd (EuclideanDomain.divRadical_dvd_self a)
        (divRadical_dvd_derivative a)
    have hgcd_ne : EuclideanDomain.gcd a (derivative a) ≠ 0 :=
      fun h ↦ ha (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left a (derivative a)))
    have hdeg_le : (EuclideanDomain.divRadical a).natDegree ≤
        (EuclideanDomain.gcd a (derivative a)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_gcd hgcd_ne
    have hrad_ne : UniqueFactorizationMonoid.radical a ≠ 0 :=
      UniqueFactorizationMonoid.radical_ne_zero
    have hdiv_ne : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
    have hdeg_eq : a.natDegree =
        (UniqueFactorizationMonoid.radical a).natDegree +
          (EuclideanDomain.divRadical a).natDegree := by
      conv_lhs => rw [← mul_radical_divRadical a]
      exact Polynomial.natDegree_mul hrad_ne hdiv_ne
    omega

end PolynomialRadical

end Papers.arxiv_2408_15180
