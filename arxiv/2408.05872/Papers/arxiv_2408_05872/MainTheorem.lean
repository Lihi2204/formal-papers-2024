module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials with factors
   of the form $(x^q-a)$ with roots modulo every integer", arXiv:2408.05872,
   https://arxiv.org/abs/2408.05872, DOI: https://doi.org/10.1080/00927872.2024.2362332.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Submodule.LinearCovering.FiniteField
public import PaperLib.NumberTheory.Diophantine.IntersectivePolynomial
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.HyperplaneCoveringCriterion
public import Papers.arxiv_2408_05872.Elementary

/-!
# Intersectivity Criterion for Products $\prod_{j=1}^l (x^q - a_j)$

This module formalizes Propositions 1 and 2, the single-prime ($k = 1$) remark, and the main
theorem (Theorem 1) of Bhawesh Mishra, *"Polynomials with factors of the form $(x^q - a)$ with
roots modulo every integer"* (`main.tex`, Sections 1.4, 1.5, 2,
and 3), stated on the canonical `PaperLib` carriers `Polynomial.IsIntersective` and
`Polynomial.IsEverywhereModSolvable`:

1. **Product polynomial `powSubProd`**: the monic degree-$ql$ integer polynomial
   $f(x) = \prod_{j=1}^l (x^q - a_j) \in \mathbb{Z}[X]$ and its Kamae--Mendès France reduction
   to modular solvability (`powSubProd_isIntersective_iff_isEverywhereModSolvable`).
2. **Proposition 1 (`\label{ILC}`, `prop1_linearCoveringNumber_eq`)**: Clark's theorem stating
   that every vector space $V$ over $\mathbb{F}_q$ of dimension $\ge 2$ has linear covering
   number $q + 1$.
3. **Proposition 2 (`\label{Mainresult2}`, `prop2_containsPowerResidueAlmostEveryPrime_tfae`)**:
   equivalence between containing a $q$-th power residue modulo almost every prime, containing a
   $q$-th power residue modulo every prime $p \notin \{q, p_1, \dots, p_k\}$, and the associated
   coordinate hyperplanes containing a linear covering of $\mathbb{F}_q^k$ ($k \ge 2$).
4. **Theorem 1 (`\label{mainresult}`, `theorem1_powSubProd_isIntersective_iff`)**: necessary and
   sufficient conditions for $f(x) = \prod_{j=1}^l (x^q - a_j)$ ($q$ odd prime, $a_j \in
   \mathbb{Z} \setminus \{-1, 0, 1\}$ $q$-free, $k \ge 2$ prime factors) to be intersective:
   (1) the associated coordinate hyperplanes form a linear covering of $\mathbb{F}_q^k$,
   (2) some $a_j$ is a $q$-th power modulo $q^q$, and
   (3) for every prime factor $p_i$, some $a_j$ with $p_i \nmid a_j$ is a $q$-th power modulo $p_i$.
5. **Single-prime ($k = 1$) remark (`note_single_prime_not_isIntersective`,
   `note_single_prime_powers_not_isIntersective`)**: necessity of $k \ge 2$, illustrated by
   $(x^q - p_1)(x^q - p_1^2)\cdots(x^q - p_1^{q-1})$ failing to be intersective.

## Main declarations

* `Papers.arxiv_2408_05872.powSubProd`: the polynomial $\prod_{j=1}^l (X^q - a_j) \in
  \mathbb{Z}[X]$.
* `Papers.arxiv_2408_05872.prop1_linearCoveringNumber_eq`: Proposition 1.
* `Papers.arxiv_2408_05872.prop2_containsPowerResidueAlmostEveryPrime_tfae`: Proposition 2.
* `Papers.arxiv_2408_05872.theorem1_powSubProd_isIntersective_iff`: Theorem 1.
* `Papers.arxiv_2408_05872.note_single_prime_powers_not_isIntersective`: Section 1.5 remark
  showing $(x^q - p_1)\cdots(x^q - p_1^{q-1})$ is not intersective.

## Source correspondence

* `main.tex`:
  - Proposition 1 (`\label{ILC}`, lines 78–80): `prop1_linearCoveringNumber_eq`,
    `prop1_linearCoveringNumber_fin_eq`.
  - Theorem 1 (`\label{mainresult}`, lines 84–94) and Section 3 proof (lines 130–164):
    `theorem1_powSubProd_isIntersective_iff`.
  - Section 1.5 single-prime note (line 96): `note_single_prime_not_isIntersective`,
    `note_single_prime_powers_not_isIntersective`.
  - Proposition 2 (`\label{Mainresult2}`, lines 101–110):
    `prop2_containsPowerResidueAlmostEveryPrime_tfae`, `prop2_of_isPowerFree_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Polynomial
open scoped BigOperators

namespace Papers.arxiv_2408_05872

/-- The integer polynomial $f(x) = \prod_{j=1}^l (x^q - a_j) \in \mathbb{Z}[X]$ attached to an
exponent $q \in \mathbb{N}$ and a finite family $a : \mathrm{Fin}\, l \to \mathbb{Z}$. -/
noncomputable def powSubProd (q : ℕ) {l : ℕ} (a : Fin l → ℤ) : ℤ[X] :=
  ∏ j : Fin l, (X ^ q - C (a j))

/-- Definitional unfolding of `powSubProd`. -/
theorem powSubProd_def (q : ℕ) {l : ℕ} (a : Fin l → ℤ) :
    powSubProd q a = ∏ j : Fin l, (X ^ q - C (a j)) :=
  rfl

/-- Evaluation of `powSubProd q a` at an integer $x \in \mathbb{Z}$. -/
@[simp]
theorem eval_powSubProd (q : ℕ) {l : ℕ} (a : Fin l → ℤ) (x : ℤ) :
    (powSubProd q a).eval x = ∏ j : Fin l, (x ^ q - a j) := by
  simp [powSubProd_def, eval_prod]

private lemma X_pow_sub_C_monic {q : ℕ} (hq : 1 ≤ q) (c : ℤ) :
    (X ^ q - C c : ℤ[X]).Monic := by
  refine monic_X_pow_sub ?_
  exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < q))

/-- For $q \ge 1$, `powSubProd q a` is monic. -/
theorem monic_powSubProd {q : ℕ} (hq : 1 ≤ q) {l : ℕ} (a : Fin l → ℤ) :
    (powSubProd q a).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ X_pow_sub_C_monic hq (a j)

/-- For $q \ge 1$, `powSubProd q a` is nonzero. -/
theorem powSubProd_ne_zero {q : ℕ} (hq : 1 ≤ q) {l : ℕ} (a : Fin l → ℤ) :
    powSubProd q a ≠ 0 :=
  (monic_powSubProd hq a).ne_zero

/-- For $q \ge 1$, `powSubProd q a` has degree $q \cdot l$. -/
theorem natDegree_powSubProd {q : ℕ} (hq : 1 ≤ q) {l : ℕ} (a : Fin l → ℤ) :
    (powSubProd q a).natDegree = q * l := by
  rw [powSubProd_def, natDegree_prod_of_monic _ _ fun j _ ↦ X_pow_sub_C_monic hq (a j)]
  have hdeg : ∀ j ∈ (Finset.univ : Finset (Fin l)), (X ^ q - C (a j) : ℤ[X]).natDegree = q := by
    intro j _
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_C, natDegree_X_pow]
      omega
  rw [Finset.sum_congr rfl hdeg]
  simp [mul_comm]

/-- By the Kamae--Mendès France theorem, for $q \ge 1$ and $l \ge 1$ the polynomial
`powSubProd q a` is intersective if and only if it is everywhere modularly solvable. -/
theorem powSubProd_isIntersective_iff_isEverywhereModSolvable {q : ℕ} (hq : 1 ≤ q) {l : ℕ}
    (hl : 1 ≤ l) (a : Fin l → ℤ) :
    Polynomial.IsIntersective (powSubProd q a) ↔
      Polynomial.IsEverywhereModSolvable (powSubProd q a) :=
  Polynomial.isIntersective_iff_isEverywhereModSolvable
    (by rw [natDegree_powSubProd hq a]; exact Nat.mul_pos (by omega) hl)

/-- **Proposition 1**: For every vector space $V$ over $\mathbb{F}_q$ of
dimension $\ge 2$, the linear covering number $\#\mathrm{LC}(V)$ equals $q + 1$. -/
theorem prop1_linearCoveringNumber_eq (q : ℕ) [Fact q.Prime] (V : Type*) [AddCommGroup V]
    [Module (ZMod q) V] (hrank : 2 ≤ Module.rank (ZMod q) V) :
    Submodule.linearCoveringNumber (ZMod q) V = (q : ℕ∞) + 1 := by
  rw [Submodule.linearCoveringNumber_eq_natCard_add_one (ZMod q) V hrank, Nat.card_zmod]

/-- Coordinate-space specialization of Proposition 1 to $\mathbb{F}_q^k$ with
$k \ge 2$. -/
theorem prop1_linearCoveringNumber_fin_eq (q k : ℕ) [Fact q.Prime] (hk : 2 ≤ k) :
    Submodule.linearCoveringNumber (ZMod q) (Fin k → ZMod q) = (q : ℕ∞) + 1 := by
  refine prop1_linearCoveringNumber_eq q (Fin k → ZMod q) ?_
  rw [rank_fin_fun]
  exact_mod_cast hk

/-- **Proposition 2**: Let $q$ be an odd prime and let
$A = \{a_1, \dots, a_l\} \subset \mathbb{Z} \setminus \{0\}$ not containing a perfect $q$-th
power. Let $p_1, \dots, p_k$ ($k \ge 2$) be all the primes dividing elements of
$\{\mathrm{rad}_q(|a_j|) : 1 \le j \le l\}$ such that $p_i^{\nu_{ij}} \parallel
\mathrm{rad}_q(|a_j|)$. Then the following three conditions are equivalent:
1. $A$ contains a $q$-th power residue modulo almost every prime.
2. For every prime $p \notin \{q, p_1, \dots, p_k\}$, $A$ contains a $q$-th power modulo $p$.
3. The set of hyperplanes $\{\sum_{i=1}^k \nu_{ij} x_i = 0 : 1 \le j \le l\}$ associated with
   $A$ contains a linear covering of $\mathbb{F}_q^k$. -/
theorem prop2_containsPowerResidueAlmostEveryPrime_tfae {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {l : ℕ} {a : Fin l → ℤ} (ha0 : ∀ j, a j ≠ 0) (ha_pow : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j)
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ} (hp_prime : ∀ i, (p i).Prime)
    (hp_inj : Function.Injective p)
    (hp_supp : ∀ r : ℕ, r.Prime →
      ((∃ j : Fin l, (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs) ↔ r ∈ Set.range p))
    {ν : Fin k → Fin l → ℕ}
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Int.powerFreePart q (a j).natAbs)) :
    [Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a),
      ∀ r : ℕ, r.Prime → r ≠ q → r ∉ Set.range p → ∃ j : Fin l, ∃ x : ℤ, (r : ℤ) ∣ x ^ q - a j,
      ∃ S : Set (Submodule (ZMod q) (Fin k → ZMod q)),
        S ⊆ Set.range (fun j : Fin l ↦ ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q))) ∧
          Submodule.IsLinearCovering S].TFAE := by
  have htfae := Nat.powerResidue_hyperplane_covering_tfae hq ha0 ha_pow hk hp_prime hp_inj
    hp_supp hν
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_finish

private lemma powerFreePart_natAbs_eq_of_isPowerFree {q : ℕ} {a : ℤ}
    (ha : Int.IsPowerFree q a) :
    Int.powerFreePart q a.natAbs = (a.natAbs : ℤ) := by
  rw [Int.powerFreePart_natCast]
  congr 1
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.ne_zero
  apply Nat.eq_of_factorization_eq (Nat.powerFreePart_pos hna).ne' hna
  intro r
  rw [Nat.factorization_powerFreePart hna]
  by_cases hr : r.Prime
  · exact Nat.mod_eq_of_lt ((Int.isPowerFree_iff_factorization_lt.mp ha).2 r hr)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

private lemma not_exists_pow_of_isPowerFree_of_not_mem {q : ℕ} (hq : Odd q)
    {a : ℤ} (ha_ne : a ∉ ({-1, 0, 1} : Set ℤ)) (ha_pf : Int.IsPowerFree q a) :
    ¬ ∃ y : ℤ, y ^ q = a := by
  rw [← Int.powerFreePart_not_mem_iff_not_exists_pow hq,
    Int.powerFreePart_eq_self_of_isPowerFree ha_pf]
  exact ha_ne

/-- Specialization of Proposition 2 to $q$-free integers
$a_1, \dots, a_l \in \mathbb{Z} \setminus \{-1, 0, 1\}$, showing equivalence with the full set of
associated coordinate hyperplanes forming a linear covering of $\mathbb{F}_q^k$. -/
theorem prop2_of_isPowerFree_tfae {q : ℕ} [Fact q.Prime] (hq : Odd q) {l : ℕ} {a : Fin l → ℤ}
    (ha_ne : ∀ j, a j ∉ ({-1, 0, 1} : Set ℤ)) (ha_pf : ∀ j, Int.IsPowerFree q (a j))
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ} (hp_prime : ∀ i, (p i).Prime)
    (hp_inj : Function.Injective p)
    (hp_supp : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin l, a j) ↔ r ∈ Set.range p))
    {ν : Fin k → Fin l → ℕ} (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (a j)) :
    [Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a),
      ∀ r : ℕ, r.Prime → r ≠ q → r ∉ Set.range p → ∃ j : Fin l, ∃ x : ℤ, (r : ℤ) ∣ x ^ q - a j,
      Submodule.IsLinearCovering
        (Set.range (fun j : Fin l ↦
          ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q))))].TFAE := by
  have ha0 : ∀ j, a j ≠ 0 := fun j ↦ (ha_pf j).ne_zero
  have ha_pow : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j :=
    fun j ↦ not_exists_pow_of_isPowerFree_of_not_mem hq (ha_ne j) (ha_pf j)
  have hp_supp' : ∀ r : ℕ, r.Prime →
      ((∃ j : Fin l, (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs) ↔ r ∈ Set.range p) := by
    intro r hr
    rw [← hp_supp r hr]
    simp_rw [powerFreePart_natAbs_eq_of_isPowerFree (ha_pf _)]
    have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    constructor
    · rintro ⟨j, hj⟩
      exact dvd_trans (Int.dvd_natAbs.mp hj) (Finset.dvd_prod_of_mem a (Finset.mem_univ j))
    · intro hdvd
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd hr_int hdvd
      exact ⟨j, Int.dvd_natAbs.mpr hj⟩
  have hν' : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Int.powerFreePart q (a j).natAbs) := by
    intro i j
    rw [powerFreePart_natAbs_eq_of_isPowerFree (ha_pf j), Int.natCast_natAbs]
    exact Int.exactPrimePowDvd_abs_iff.mpr (hν i j)
  have htfae := Nat.powerResidue_hyperplane_covering_tfae hq ha0 ha_pow hk hp_prime hp_inj
    hp_supp' hν'
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := htfae.out 1 4
  tfae_finish

/-- **Theorem 1**: Let $q$ be an odd prime and let
$\{a_j\}_{j=1}^l \subseteq \mathbb{Z} \setminus \{-1, 1\}$ be a finite set of non-zero $q$-free
integers. Let $p_1, \dots, p_k$ ($k \ge 2$) be all the primes dividing $\prod_{j=1}^l a_j$ and
let $\nu_{ij} \ge 0$ such that $p_i^{\nu_{ij}} \parallel a_j$ for every $1 \le i \le k$ and
$1 \le j \le l$. Then the polynomial
$$f(x) = (x^q - a_1)(x^q - a_2)\cdots(x^q - a_l)$$
is intersective if and only if:
1. The set of hyperplanes $\{\{(x_i)_{i=1}^k \in \mathbb{F}_q^k : \sum_{i=1}^k \nu_{ij} x_i = 0\}
   : 1 \le j \le l\}$ forms a linear covering of $\mathbb{F}_q^k$.
2. One of the $a_j$ is a $q$-th power modulo $q^q$.
3. For every $1 \le i \le k$, there exists $j \in \{1, \dots, l\}$ such that $p_i \nmid a_j$ and
   $a_j$ is a $q$-th power modulo $p_i$. -/
theorem theorem1_powSubProd_isIntersective_iff {q : ℕ} [Fact q.Prime] (hq : Odd q) {l : ℕ}
    {a : Fin l → ℤ} (ha_ne : ∀ j : Fin l, a j ∉ ({-1, 0, 1} : Set ℤ))
    (ha_pf : ∀ j : Fin l, Int.IsPowerFree q (a j)) {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_supp : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin l, a j) ↔ r ∈ Set.range p))
    {ν : Fin k → Fin l → ℕ} (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (a j)) :
    Polynomial.IsIntersective (powSubProd q a) ↔
      Submodule.IsLinearCovering
        (Set.range (fun j : Fin l ↦
          ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q)))) ∧
      (∃ j : Fin l, ∃ x : ℤ, ((q : ℤ) ^ q) ∣ x ^ q - a j) ∧
      (∀ i : Fin k, ∃ j : Fin l, ¬ ((p i : ℤ) ∣ a j) ∧ ∃ x : ℤ, (p i : ℤ) ∣ x ^ q - a j) := by
  have hq_pos : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hl_pos : 1 ≤ l := by
    by_contra hl0
    have hlz : l = 0 := by omega
    subst hlz
    have hk_pos : 0 < k := by omega
    have hdvd := (hp_supp (p ⟨0, hk_pos⟩) (hp_prime ⟨0, hk_pos⟩)).mpr ⟨⟨0, hk_pos⟩, rfl⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, Int.ofNat_dvd_left] at hdvd
    exact (hp_prime ⟨0, hk_pos⟩).not_dvd_one hdvd
  have htfae := prop2_of_isPowerFree_tfae hq ha_ne ha_pf hk hp_prime hp_inj hp_supp hν
  rw [powSubProd_isIntersective_iff_isEverywhereModSolvable hq_pos hl_pos a,
    Polynomial.isEverywhereModSolvable_iff_forall_prime_pow]
  simp_rw [Int.natCast_pow, eval_powSubProd]
  constructor
  · intro hpp
    refine ⟨?_, ?_, ?_⟩
    · refine (htfae.out 2 3).mp fun r hr hrq hr_not ↦ ?_
      obtain ⟨x, hx⟩ := hpp r 1 hr le_rfl
      rw [pow_one] at hx
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd (Nat.prime_iff_prime_int.mp hr) hx
      exact ⟨j, x, hj⟩
    · by_contra hnot
      push Not at hnot
      exact lemma2_prod_not_solvable_mod_prime_pow Fact.out Fact.out hl_pos
        (fun j ⟨x, hx⟩ ↦ hnot j x hx)
        (hpp q (q * l) Fact.out (Nat.mul_pos (Fact.out : q.Prime).pos hl_pos))
    · intro i
      by_contra hnot_i
      push Not at hnot_i
      have hnot_mod_pq : ∀ j : Fin l, ¬ ∃ x : ℤ, ((p i : ℤ) ^ q) ∣ x ^ q - a j := by
        intro j ⟨x, hx⟩
        by_cases hdvd : (p i : ℤ) ∣ a j
        · exact Int.not_exists_pow_sub_pow_dvd_of_isPowerFree_of_dvd (hp_prime i) (ha_pf j) hdvd
            ⟨x, hx⟩
        · exact hnot_i j hdvd x
            (dvd_trans (dvd_pow_self (p i : ℤ) (Fact.out : q.Prime).ne_zero) hx)
      exact lemma2_prod_not_solvable_mod_prime_pow Fact.out (hp_prime i) hl_pos hnot_mod_pq
        (hpp (p i) (q * l) (hp_prime i) (Nat.mul_pos (Fact.out : q.Prime).pos hl_pos))
  · rintro ⟨hcov, hmod_qq, hmod_pi⟩ r b hr _
    by_cases hrq : r = q
    · subst hrq
      obtain ⟨j, x₀, hx₀⟩ := hmod_qq
      obtain ⟨x, hx⟩ := hensel_pow_sub_of_prime_pow_self Fact.out hq (ha_pf j) ⟨x₀, hx₀⟩ b
      exact ⟨x, dvd_trans hx (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩
    · by_cases hrp : r ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hrp
        obtain ⟨j, ha_ndvd, x₀, hx₀⟩ := hmod_pi i
        obtain ⟨x, hx⟩ := hensel_pow_sub_of_ne_prime Fact.out (hp_prime i) hrq ha_ndvd ⟨x₀, hx₀⟩ b
        exact ⟨x, dvd_trans hx (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩
      · have hmod_other :
            ∀ r : ℕ, r.Prime → r ≠ q → r ∉ Set.range p →
              ∃ j : Fin l, ∃ x : ℤ, (r : ℤ) ∣ x ^ q - a j :=
          (htfae.out 3 2).mp hcov
        obtain ⟨j, x₀, hx₀⟩ := hmod_other r hr hrq hrp
        have ha_ndvd : ¬ ((r : ℤ) ∣ a j) := fun hdvd ↦
          hrp ((hp_supp r hr).mp (dvd_trans hdvd (Finset.dvd_prod_of_mem a (Finset.mem_univ j))))
        obtain ⟨x, hx⟩ := hensel_pow_sub_of_ne_prime Fact.out hr hrq ha_ndvd ⟨x₀, hx₀⟩ b
        exact ⟨x, dvd_trans hx (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩

/-- **Section 1.5 single-prime ($k = 1$) remark**: if $q$ is an odd prime, $p_1$ is a prime, and
$a_1, \dots, a_l \in \mathbb{Z} \setminus \{0\}$ are non-$q$-th powers whose $q$-free parts
$\mathrm{rad}_q(|a_j|)$ are only divisible by $p_1$, then $\prod_{j=1}^l (x^q - a_j)$ is not
intersective. -/
theorem note_single_prime_not_isIntersective {q : ℕ} [Fact q.Prime] (hq : Odd q) {p₁ : ℕ}
    (hp₁ : p₁.Prime) {l : ℕ} {a : Fin l → ℤ} (ha0 : ∀ j, a j ≠ 0)
    (ha_pow : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j)
    (ha_supp : ∀ j : Fin l, ∀ r : ℕ, r.Prime →
      (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs → r = p₁) :
    ¬ Polynomial.IsIntersective (powSubProd q a) := by
  intro hf
  obtain ⟨⟨S, hS_inf, hS_prop⟩, _⟩ :=
    Nat.not_containsPowerResidueAlmostEveryPrime_of_single_prime hq hp₁ ha0 ha_pow ha_supp
  obtain ⟨r, hrS⟩ := hS_inf.nonempty
  obtain ⟨hr, _, _, hno_res⟩ := hS_prop r hrS
  have hpp := Polynomial.isEverywhereModSolvable_iff_forall_prime_pow.mp
    hf.isEverywhereModSolvable
  obtain ⟨x, hx⟩ := hpp r 1 hr le_rfl
  rw [Int.natCast_pow, pow_one, eval_powSubProd] at hx
  obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd (Nat.prime_iff_prime_int.mp hr) hx
  exact hno_res j x hj

/-- **Section 1.5 single-prime ($k = 1$) explicit witness**: for an odd prime $q$ and any prime
$p_1$, the polynomial $(x^q - p_1)(x^q - p_1^2)\cdots(x^q - p_1^{q-1})$ is not intersective. -/
theorem note_single_prime_powers_not_isIntersective {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {p₁ : ℕ} (hp₁ : p₁.Prime) :
    ¬ Polynomial.IsIntersective (powSubProd q (fun m : Fin (q - 1) ↦ (p₁ : ℤ) ^ (m.val + 1))) := by
  let a : Fin (q - 1) → ℤ := fun m ↦ (p₁ : ℤ) ^ (m.val + 1)
  have ha_pf : ∀ m : Fin (q - 1), Int.IsPowerFree q (a m) := by
    intro m
    rw [Int.isPowerFree_def]
    intro r hr hdvd
    have hnat : r ^ q ∣ p₁ ^ (m.val + 1) := by
      dsimp only [a] at hdvd
      exact_mod_cast hdvd
    have hrp₁ : r = p₁ := (Nat.prime_dvd_prime_iff_eq hr hp₁).mp
      (hr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (Fact.out : q.Prime).ne_zero) hnat))
    subst hrp₁
    have hle := Nat.pow_dvd_pow_iff_le_right hp₁.one_lt |>.mp hnat
    omega
  have ha_ne : ∀ m : Fin (q - 1), a m ∉ ({-1, 0, 1} : Set ℤ) := by
    intro m hmem
    have hgt : (1 : ℤ) < a m := by
      dsimp only [a]
      exact_mod_cast one_lt_pow₀ hp₁.one_lt (by omega : m.val + 1 ≠ 0)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  refine note_single_prime_not_isIntersective hq hp₁ (fun m ↦ (ha_pf m).ne_zero)
    (fun m ↦ not_exists_pow_of_isPowerFree_of_not_mem hq (ha_ne m) (ha_pf m)) ?_
  intro m r hr hdvd
  rw [powerFreePart_natAbs_eq_of_isPowerFree (ha_pf m)] at hdvd
  dsimp only [a] at hdvd
  rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natCast_dvd_natCast] at hdvd
  exact (Nat.prime_dvd_prime_iff_eq hr hp₁).mp (hr.dvd_of_dvd_pow hdvd)

end Papers.arxiv_2408_05872

end
