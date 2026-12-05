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

public import Papers.arxiv_2408_05872.MainTheorem

/-!
# General Corollaries: Lower Bound on Factors and Unit-Exponentiation Invariance

This module formalizes Corollaries 1 and 2 of Bhawesh Mishra, *"Polynomials with factors of the
form $(x^q - a)$ with roots modulo every integer"* (`main.tex`,
Section 4, lines 165–195), stated on the canonical `PaperLib` carrier
`Polynomial.IsIntersective`:

1. **Corollary 1 (`\label{corlowerbound}`, `corollary1_exists_isPow_of_isIntersective_of_le`)**:
   if $q$ is a prime and $l \le q$, then $\prod_{j=1}^l (x^q - a_j) \in \mathbb{Z}[X]$ is
   intersective only if at least one $a_{j_0}$ is a perfect $q$-th power in $\mathbb{Z}$.
2. **Corollary 2 (`\label{corexponentiation}`,
   `corollary2_isIntersective_iff_powerFreePart_pow`)**: invariance of intersectivity of
   $\prod_{j=1}^l (x^q - a_j)$ under replacing each $q$-free integer $a_j \notin \{-1, 0, 1\}$ by
   $\mathrm{rad}_q(a_j^{c_j})$ for any $(c_j)_{j=1}^l \in (\mathbb{F}_q^\times)^l$.

## Main declarations

* `Papers.arxiv_2408_05872.corollary1_exists_isPow_of_isIntersective_of_le`: Corollary 1.
* `Papers.arxiv_2408_05872.corollary2_isIntersective_iff_powerFreePart_pow_nat`: natural-exponent
  form of Corollary 2.
* `Papers.arxiv_2408_05872.corollary2_isIntersective_iff_powerFreePart_pow`: Corollary 2.

## Source correspondence

* `main.tex`:
  - Corollary 1 (`\label{corlowerbound}`, lines 167–173):
    `corollary1_exists_isPow_of_isIntersective_of_le`.
  - Corollary 2 (`\label{corexponentiation}`, lines 177–194):
    `corollary2_isIntersective_iff_powerFreePart_pow_nat`,
    `corollary2_isIntersective_iff_powerFreePart_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Polynomial
open scoped BigOperators

namespace Papers.arxiv_2408_05872

/-- **Corollary 1**: Let $q$ be a prime and let $l \in \mathbb{N}$ such
that $l \le q$. If $\prod_{j=1}^l (x^q - a_j) \in \mathbb{Z}[X]$ is intersective, then there
exists $j_0 \in \{1, \dots, l\}$ such that $a_{j_0}$ is a perfect $q$-th power in $\mathbb{Z}$. -/
theorem corollary1_exists_isPow_of_isIntersective_of_le {q : ℕ} [Fact q.Prime] {l : ℕ}
    (hl : l ≤ q) {a : Fin l → ℤ} (hf : Polynomial.IsIntersective (powSubProd q a)) :
    ∃ j₀ : Fin l, ∃ y : ℤ, y ^ q = a j₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨S, hS_inf, hS_prop⟩, _⟩ :=
    Nat.not_containsPowerResidueAlmostEveryPrime_of_card_le hl (fun j ⟨y, hy⟩ ↦ hnot j y hy)
  obtain ⟨r, hrS⟩ := hS_inf.nonempty
  obtain ⟨hr, _, hno_res⟩ := hS_prop r hrS
  have hpp := Polynomial.isEverywhereModSolvable_iff_forall_prime_pow.mp
    hf.isEverywhereModSolvable
  obtain ⟨x, hx⟩ := hpp r 1 hr le_rfl
  rw [Int.natCast_pow, pow_one, eval_powSubProd] at hx
  obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd (Nat.prime_iff_prime_int.mp hr) hx
  exact hno_res j x hj

private lemma prime_dvd_powerFreePart_pow_iff {q c : ℕ} (hc : Nat.Coprime c q)
    {a : ℤ} (ha : Int.IsPowerFree q a) {r : ℕ} (hr : r.Prime) :
    (r : ℤ) ∣ Int.powerFreePart q (a ^ c) ↔ (r : ℤ) ∣ a := by
  have hac_ne : a ^ c ≠ 0 := pow_ne_zero c ha.ne_zero
  have ha_ne : a ≠ 0 := ha.ne_zero
  rw [Int.dvd_powerFreePart_iff hr hac_ne, Int.natAbs_pow, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, hc.symm.dvd_mul_left]
  have hlt : a.natAbs.factorization r < q := (Int.isPowerFree_iff_factorization_lt.mp ha).2 r hr
  rw [Int.natCast_dvd, hr.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr ha_ne)]
  constructor
  · intro hndvd
    by_contra h0
    exact hndvd (by rw [show a.natAbs.factorization r = 0 by omega]; exact dvd_zero q)
  · intro h1 hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma powerFreePart_pow_not_mem {q c : ℕ} (hq : q.Prime) (hc : Nat.Coprime c q)
    {a : ℤ} (ha_ne : a ∉ ({-1, 0, 1} : Set ℤ)) (ha_pf : Int.IsPowerFree q a) :
    Int.powerFreePart q (a ^ c) ∉ ({-1, 0, 1} : Set ℤ) := by
  have hac_ne : a ^ c ≠ 0 := pow_ne_zero c ha_pf.ne_zero
  have ha'_ne : Int.powerFreePart q (a ^ c) ≠ 0 :=
    (Int.isPowerFree_powerFreePart hq.pos hac_ne).ne_zero
  have ha_gt : 1 < a.natAbs := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_ne
    omega
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd ha_gt.ne'
  have hr_dvd_a' : (r : ℤ) ∣ Int.powerFreePart q (a ^ c) :=
    (prime_dvd_powerFreePart_pow_iff hc ha_pf hr).mpr (Int.natCast_dvd.mpr hrdvd)
  have hr_le : r ≤ (Int.powerFreePart q (a ^ c)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ha'_ne) (Int.natCast_dvd.mp hr_dvd_a')
  have hr2 := hr.two_le
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  omega

/-- Coprime natural-exponent form of **Corollary 2**: for an odd
prime $q$, $q$-free integers $a_1, \dots, a_l \in \mathbb{Z} \setminus \{-1, 0, 1\}$, and
exponents $c_1, \dots, c_l \in \mathbb{N}$ coprime to $q$, $\prod_{j=1}^l (x^q - a_j)$ is
intersective if and only if $\prod_{j=1}^l (x^q - \mathrm{rad}_q(a_j^{c_j}))$ is intersective. -/
theorem corollary2_isIntersective_iff_powerFreePart_pow_nat {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {l : ℕ} {a : Fin l → ℤ} (ha_ne : ∀ j : Fin l, a j ∉ ({-1, 0, 1} : Set ℤ))
    (ha_pf : ∀ j : Fin l, Int.IsPowerFree q (a j)) {c : Fin l → ℕ}
    (hc : ∀ j : Fin l, Nat.Coprime (c j) q) :
    Polynomial.IsIntersective (powSubProd q a) ↔
      Polynomial.IsIntersective
        (powSubProd q (fun j : Fin l ↦ Int.powerFreePart q (a j ^ c j))) := by
  let a' : Fin l → ℤ := fun j ↦ Int.powerFreePart q (a j ^ c j)
  have ha'_ne : ∀ j : Fin l, a' j ∉ ({-1, 0, 1} : Set ℤ) :=
    fun j ↦ powerFreePart_pow_not_mem Fact.out (hc j) (ha_ne j) (ha_pf j)
  have ha'_pf : ∀ j : Fin l, Int.IsPowerFree q (a' j) := fun j ↦
    Int.isPowerFree_powerFreePart (Fact.out : q.Prime).pos
      (pow_ne_zero (c j) (ha_pf j).ne_zero)
  have hprod_ne : (∏ j : Fin l, a j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha_pf j).ne_zero
  let P : Finset ℕ := (∏ j : Fin l, a j).natAbs.primeFactors
  let k : ℕ := P.card
  let e : Fin k ≃ P := P.equivFin.symm
  let p : Fin k → ℕ := fun i ↦ (e i : ℕ)
  have hp_prime : ∀ i : Fin k, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (e i).2
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hp_supp : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin l, a j) ↔ r ∈ Set.range p) := by
    intro r hr
    rw [Int.natCast_dvd]
    constructor
    · intro hdvd
      have hrP : r ∈ P :=
        Nat.mem_primeFactors.mpr ⟨hr, hdvd, Int.natAbs_ne_zero.mpr hprod_ne⟩
      exact ⟨e.symm ⟨r, hrP⟩, by simp [p]⟩
    · rintro ⟨i, rfl⟩
      exact (Nat.mem_primeFactors.mp (e i).2).2.1
  have hp_supp' : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin l, a' j) ↔ r ∈ Set.range p) := by
    intro r hr
    rw [← hp_supp r hr]
    have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    constructor
    · intro hdvd
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd hr_int hdvd
      exact dvd_trans ((prime_dvd_powerFreePart_pow_iff (hc j) (ha_pf j) hr).mp hj)
        (Finset.dvd_prod_of_mem a (Finset.mem_univ j))
    · intro hdvd
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd hr_int hdvd
      exact dvd_trans ((prime_dvd_powerFreePart_pow_iff (hc j) (ha_pf j) hr).mpr hj)
        (Finset.dvd_prod_of_mem a' (Finset.mem_univ j))
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hl0 : l = 0 := by
      by_contra hl_ne
      have hl_pos : 0 < l := Nat.pos_of_ne_zero hl_ne
      have ha0_gt : 1 < (a ⟨0, hl_pos⟩).natAbs := by
        have hmem := ha_ne ⟨0, hl_pos⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
        omega
      obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd ha0_gt.ne'
      have hr_prod : (r : ℤ) ∣ ∏ j : Fin l, a j :=
        dvd_trans (Int.natCast_dvd.mpr hrdvd)
          (Finset.dvd_prod_of_mem a (Finset.mem_univ (⟨0, hl_pos⟩ : Fin l)))
      obtain ⟨i, _⟩ := (hp_supp r hr).mp hr_prod
      have hi := i.isLt
      omega
    subst hl0
    have ha_eq : a = a' := funext fun j ↦ j.elim0
    exact iff_of_eq (congrArg (fun f ↦ Polynomial.IsIntersective (powSubProd q f)) ha_eq)
  · have hk_pos : 0 < k := by omega
    let p₁ : ℕ := p ⟨0, hk_pos⟩
    have hp₁ : p₁.Prime := hp_prime ⟨0, hk_pos⟩
    have ha_pow : ∀ j : Fin l, ¬ ∃ y : ℤ, y ^ q = a j := by
      intro j
      rw [← Int.powerFreePart_not_mem_iff_not_exists_pow hq,
        Int.powerFreePart_eq_self_of_isPowerFree (ha_pf j)]
      exact ha_ne j
    have ha'_pow : ∀ j : Fin l, ¬ ∃ y : ℤ, y ^ q = a' j := by
      intro j
      rw [← Int.powerFreePart_not_mem_iff_not_exists_pow hq,
        Int.powerFreePart_eq_self_of_isPowerFree (ha'_pf j)]
      exact ha'_ne j
    have ha_single : ∀ j : Fin l, ∀ r : ℕ, r.Prime →
        (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs → r = p₁ := by
      intro j r hr hdvd
      have hdvd_a : (r : ℤ) ∣ a j := by
        rw [Int.powerFreePart_natCast, Int.natCast_dvd] at hdvd
        obtain ⟨s, hs_eq, _⟩ := Int.exists_eq_powerFreePart_mul_pow q (a j).natAbs
        have hnat : (a j).natAbs = Nat.powerFreePart q (a j).natAbs * s ^ q := by
          rw [Int.powerFreePart_natCast] at hs_eq
          exact_mod_cast hs_eq
        exact Int.natCast_dvd.mpr (dvd_trans hdvd ⟨s ^ q, hnat⟩)
      obtain ⟨i, rfl⟩ := (hp_supp r hr).mp
        (dvd_trans hdvd_a (Finset.dvd_prod_of_mem a (Finset.mem_univ j)))
      congr 1
      ext
      have hi := i.isLt
      omega
    have ha'_single : ∀ j : Fin l, ∀ r : ℕ, r.Prime →
        (r : ℤ) ∣ Int.powerFreePart q (a' j).natAbs → r = p₁ := by
      intro j r hr hdvd
      have hdvd_a' : (r : ℤ) ∣ a' j := by
        rw [Int.powerFreePart_natCast, Int.natCast_dvd] at hdvd
        obtain ⟨s, hs_eq, _⟩ := Int.exists_eq_powerFreePart_mul_pow q (a' j).natAbs
        have hnat : (a' j).natAbs = Nat.powerFreePart q (a' j).natAbs * s ^ q := by
          rw [Int.powerFreePart_natCast] at hs_eq
          exact_mod_cast hs_eq
        exact Int.natCast_dvd.mpr (dvd_trans hdvd ⟨s ^ q, hnat⟩)
      obtain ⟨i, rfl⟩ := (hp_supp' r hr).mp
        (dvd_trans hdvd_a' (Finset.dvd_prod_of_mem a' (Finset.mem_univ j)))
      congr 1
      ext
      have hi := i.isLt
      omega
    exact iff_of_false
      (note_single_prime_not_isIntersective hq hp₁ (fun j ↦ (ha_pf j).ne_zero) ha_pow ha_single)
      (note_single_prime_not_isIntersective hq hp₁ (fun j ↦ (ha'_pf j).ne_zero) ha'_pow ha'_single)
  · have hk_ge : 2 ≤ k := by omega
    let ν : Fin k → Fin l → ℕ := fun i j ↦ (a j).natAbs.factorization (p i)
    let ν' : Fin k → Fin l → ℕ := fun i j ↦ (a' j).natAbs.factorization (p i)
    have hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (a j) :=
      fun i j ↦ Int.exactPrimePowDvd_factorization (hp_prime i) (ha_pf j).ne_zero
    have hν' : ∀ i j, Int.ExactPrimePowDvd (p i) (ν' i j) (a' j) :=
      fun i j ↦ Int.exactPrimePowDvd_factorization (hp_prime i) (ha'_pf j).ne_zero
    have hν'_eq : ∀ i j, ν' i j = (c j * ν i j) % q := by
      intro i j
      dsimp only [ν', ν, a']
      have hac0 : (a j ^ c j).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (pow_ne_zero (c j) (ha_pf j).ne_zero)
      rw [Int.natAbs_powerFreePart, Nat.factorization_powerFreePart hac0,
        Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hhyp_eq :
        (Set.range (fun j : Fin l ↦
          ZMod.coordHyperplane (fun i : Fin k ↦ (ν' i j : ZMod q)))) =
        (Set.range (fun j : Fin l ↦
          ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q)))) := by
      congr 1
      ext j
      obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime (c j) q).mpr (hc j)).exists_left_inv
      let u_unit : (ZMod q)ˣ :=
        { val := (c j : ZMod q)
          inv := u
          val_inv := by rw [mul_comm]; exact hu
          inv_val := hu }
      have hvec :
          (fun i : Fin k ↦ (ν' i j : ZMod q)) =
            u_unit • (fun i : Fin k ↦ (ν i j : ZMod q)) := by
        ext i
        rw [hν'_eq i j, Pi.smul_apply, Units.smul_def, smul_eq_mul]
        change (((c j * ν i j) % q : ℕ) : ZMod q) = (c j : ZMod q) * (ν i j : ZMod q)
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      rw [hvec, ZMod.coordHyperplane_units_smul]
    rw [theorem1_powSubProd_isIntersective_iff hq ha_ne ha_pf hk_ge hp_prime hp_inj hp_supp hν,
      theorem1_powSubProd_isIntersective_iff hq ha'_ne ha'_pf hk_ge hp_prime hp_inj hp_supp' hν',
      hhyp_eq]
    refine and_congr_right' (and_congr ?_ ?_)
    · refine exists_congr fun j ↦ ?_
      exact Int.exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow_of_isPowerFree Fact.out
        (ha_pf j) (hc j)
    · refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
      have hdvd_iff : ¬ ((p i : ℤ) ∣ a j) ↔ ¬ ((p i : ℤ) ∣ a' j) :=
        not_congr (prime_dvd_powerFreePart_pow_iff (hc j) (ha_pf j) (hp_prime i)).symm
      refine and_congr hdvd_iff ?_
      by_cases hpa : (p i : ℤ) ∣ a j
      · have hpa' : (p i : ℤ) ∣ a' j :=
          (prime_dvd_powerFreePart_pow_iff (hc j) (ha_pf j) (hp_prime i)).mpr hpa
        refine iff_of_true ⟨0, ?_⟩ ⟨0, ?_⟩
        · simpa [zero_pow (Fact.out : q.Prime).ne_zero] using dvd_neg.mpr hpa
        · simpa [zero_pow (Fact.out : q.Prime).ne_zero] using dvd_neg.mpr hpa'
      · exact Int.exists_pow_sub_dvd_iff_powerFreePart_pow Fact.out (hp_prime i) hpa (hc j)

/-- **Corollary 2**: Let $q$ be an odd prime,
$\{a_1, \dots, a_l\} \subseteq \mathbb{Z} \setminus \{-1, 1\}$ be a finite subset of non-zero
$q$-free integers, and $(c_j)_{j=1}^l \in (\mathbb{F}_q \setminus \{0\})^l$. Then
$$\prod_{j=1}^l (x^q - a_j) \text{ is intersective} \iff
  \prod_{j=1}^l \bigl(x^q - \mathrm{rad}_q(a_j^{c_j})\bigr) \text{ is intersective}.$$ -/
theorem corollary2_isIntersective_iff_powerFreePart_pow {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {l : ℕ} {a : Fin l → ℤ} (ha_ne : ∀ j : Fin l, a j ∉ ({-1, 0, 1} : Set ℤ))
    (ha_pf : ∀ j : Fin l, Int.IsPowerFree q (a j)) (c : Fin l → (ZMod q)ˣ) :
    Polynomial.IsIntersective (powSubProd q a) ↔
      Polynomial.IsIntersective (powSubProd q
        (fun j : Fin l ↦ Int.powerFreePart q (a j ^ (c j).val.val))) := by
  refine corollary2_isIntersective_iff_powerFreePart_pow_nat hq ha_ne ha_pf fun j ↦ ?_
  have hunit : IsUnit ((c j).val.val : ZMod q) := by
    rw [ZMod.natCast_zmod_val]
    exact (c j).isUnit
  exact (ZMod.isUnit_iff_coprime (c j).val.val q).mp hunit

end Papers.arxiv_2408_05872

end
