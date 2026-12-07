module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Inversion Statistics, Divisor Identities, and Symmetry Lemmas

Formalization of the inversion and non-inversion API, divisor-function parity and counting
identities, and the symmetry lemmas (`\label{independent}` and `\label{clm:often_half}`) from
Section 2 of Stijn Cambie and Jun Yan, *Descents and inversions in powers of permutations*
(`arXiv:2408.01211`).

## Main declarations

* `Papers.«arxiv-2408.01211».inversionSet`, `Papers.«arxiv-2408.01211».inversionCount`,
  `Papers.«arxiv-2408.01211».nonInversionSet`, `Papers.«arxiv-2408.01211».nonInversionCount`,
  `Papers.«arxiv-2408.01211».inversionCount_add_nonInversionCount`,
  `Papers.«arxiv-2408.01211».descentCount_succ_eq_sum_ite`,
  `Papers.«arxiv-2408.01211».ascentCount_succ_eq_sum_ite`: inversion, non-inversion, descent,
  and ascent finsets, indicator sums, and counts on `Equiv.Perm (Fin n)` with complementary sum
  $\binom{n}{2}$.
* `Papers.«arxiv-2408.01211».oddDivisorCount`, `Papers.«arxiv-2408.01211».largestProperDivisor`,
  `Papers.«arxiv-2408.01211».two_dvd_tau_sq_sub_tau`,
  `Papers.«arxiv-2408.01211».two_dvd_sigma_sub_oddDivisorCount`,
  `Papers.«arxiv-2408.01211».two_dvd_divisorCombination_int`: the odd-divisor count
  $\tau_{\mathrm{o}}(k) = \tau(k / 2^{\nu_2(k)})$, the largest proper divisor $\ell(k)$, and the
  parity lemmas from Section 2.
* `Papers.«arxiv-2408.01211».card_pow_pair_eq_independent` (`\label{independent}`): invariance of
  the count of $\pi \in \mathfrak{S}_n$ with $(\pi^k(i), \pi^k(j)) = (x, y)$ across off-diagonal
  pairs $(x, y)$ avoiding $\{i, j\}$.
* `Papers.«arxiv-2408.01211».card_often_half_descent_eq_ascent` (`\label{clm:often_half}`):
  equidistribution of descents and ascents of $\pi^k$ at position $i$ whenever
  $\{\pi^k(i), \pi^k(i + 1)\} \neq \{i, i + 1\}$.

## Source correspondence

- `main.tex` (`arXiv:2408.01211v2`):
  - Inversion and non-inversion definitions (lines 61, 227): `inversionSet`, `inversionCount`,
    `nonInversionSet`, `nonInversionCount`, `inversionCount_add_nonInversionCount`.
  - Divisor definitions and parity note (lines 69, 284, 286): `oddDivisorCount`,
    `largestProperDivisor`, `two_dvd_tau_sq_sub_tau`, `two_dvd_sigma_sub_oddDivisorCount`,
    `two_dvd_divisorCombination_int`.
  - Lemma `\label{independent}` (lines 139--144): `card_pow_pair_eq_independent`.
  - Lemma `\label{clm:often_half}` (lines 154--162): `card_often_half_descent_eq_ascent`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm Finset Function

/-! ### Inversions and non-inversions on `Equiv.Perm (Fin n)` -/

section Inversions

variable {n : ℕ}

/-- The finset of inversions $\{(i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n \mid
i < j \land \sigma(j) < \sigma(i)\}$ of a permutation $\sigma \in \mathfrak{S}_n$. -/
def inversionSet (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

/-- Definitional filtering expression for `inversionSet`. -/
theorem inversionSet_def (σ : Perm (Fin n)) :
    inversionSet σ = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := rfl

/-- Membership characterization for `inversionSet`. -/
@[simp]
theorem mem_inversionSet_iff (σ : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ inversionSet σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  simp [inversionSet_def]

/-- Every permutation on `Fin 0` has empty inversion finset. -/
@[simp]
theorem inversionSet_zero (σ : Perm (Fin 0)) : inversionSet σ = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty inversion finset. -/
@[simp]
theorem inversionSet_perm_one : inversionSet (1 : Perm (Fin n)) = ∅ := by
  ext p
  simp only [mem_inversionSet_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_and, not_lt]
  exact fun h ↦ le_of_lt h

/-- The inversion count $\mathrm{inv}(\sigma)$ of a permutation $\sigma \in \mathfrak{S}_n$,
counting pairs $(i, j)$ with $i < j$ and $\sigma(j) < \sigma(i)$. -/
def inversionCount (σ : Perm (Fin n)) : ℕ :=
  (inversionSet σ).card

/-- Definitional cardinality expression for `inversionCount`. -/
theorem inversionCount_def (σ : Perm (Fin n)) :
    inversionCount σ = (inversionSet σ).card := rfl

/-- Every permutation on `Fin 0` has `0` inversions. -/
@[simp]
theorem inversionCount_zero (σ : Perm (Fin 0)) : inversionCount σ = 0 := by
  simp [inversionCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has `0` inversions. -/
@[simp]
theorem inversionCount_perm_one : inversionCount (1 : Perm (Fin n)) = 0 := by
  simp [inversionCount_def]

/-- The finset of non-inversions $\{(i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n \mid
i < j \land \sigma(i) < \sigma(j)\}$ of a permutation $\sigma \in \mathfrak{S}_n$. -/
def nonInversionSet (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.1 < σ p.2

/-- Definitional filtering expression for `nonInversionSet`. -/
theorem nonInversionSet_def (σ : Perm (Fin n)) :
    nonInversionSet σ = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.1 < σ p.2 :=
  rfl

/-- Membership characterization for `nonInversionSet`. -/
@[simp]
theorem mem_nonInversionSet_iff (σ : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ nonInversionSet σ ↔ p.1 < p.2 ∧ σ p.1 < σ p.2 := by
  simp [nonInversionSet_def]

/-- Every permutation on `Fin 0` has empty non-inversion finset. -/
@[simp]
theorem nonInversionSet_zero (σ : Perm (Fin 0)) : nonInversionSet σ = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- Every ordered pair $i < j$ in `Fin n` is a non-inversion of the identity permutation. -/
theorem nonInversionSet_perm_one :
    nonInversionSet (1 : Perm (Fin n)) = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
  ext p
  simp only [mem_nonInversionSet_iff, Perm.one_apply, Finset.mem_filter, Finset.mem_univ,
    true_and, and_self]

/-- The non-inversion count $\mathrm{ninv}(\sigma)$ of a permutation $\sigma \in \mathfrak{S}_n$,
counting pairs $(i, j)$ with $i < j$ and $\sigma(i) < \sigma(j)$. -/
def nonInversionCount (σ : Perm (Fin n)) : ℕ :=
  (nonInversionSet σ).card

/-- Definitional cardinality expression for `nonInversionCount`. -/
theorem nonInversionCount_def (σ : Perm (Fin n)) :
    nonInversionCount σ = (nonInversionSet σ).card := rfl

/-- Every permutation on `Fin 0` has `0` non-inversions. -/
@[simp]
theorem nonInversionCount_zero (σ : Perm (Fin 0)) : nonInversionCount σ = 0 := by
  simp [nonInversionCount_def]

/-- The inversion and non-inversion finsets of a permutation `σ : Perm (Fin n)` are disjoint. -/
theorem disjoint_inversionSet_nonInversionSet (σ : Perm (Fin n)) :
    _root_.Disjoint (inversionSet σ) (nonInversionSet σ) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  rw [mem_inversionSet_iff] at h1
  rw [mem_nonInversionSet_iff] at h2
  exact lt_asymm h1.2 h2.2

/-- The disjoint union of `inversionSet σ` and `nonInversionSet σ` is the set of all ordered pairs
`i < j` in `Fin n`. -/
theorem inversionSet_union_nonInversionSet (σ : Perm (Fin n)) :
    inversionSet σ ∪ nonInversionSet σ = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
  ext p
  simp only [Finset.mem_union, mem_inversionSet_iff, mem_nonInversionSet_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_trichotomy (σ p.1) (σ p.2) with hlt | heq | hgt
    · exact Or.inr ⟨h, hlt⟩
    · exact False.elim (h.ne (σ.injective heq))
    · exact Or.inl ⟨h, hgt⟩

/-- The cardinality of ordered pairs `(i, j)` in `Fin n` with `i < j` equals `n.choose 2`. -/
theorem card_filter_lt_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 = ({p₁.1, p₁.2} : Finset (Fin n)).min' (by simp) := by
        rw [Finset.min'_pair, min_eq_left hp₁.le]
      have h2 : p₂.1 = ({p₂.1, p₂.2} : Finset (Fin n)).min' (by simp) := by
        rw [Finset.min'_pair, min_eq_left hp₂.le]
      have h3 : p₁.2 = ({p₁.1, p₁.2} : Finset (Fin n)).max' (by simp) := by
        rw [Finset.max'_pair, max_eq_right hp₁.le]
      have h4 : p₂.2 = ({p₂.1, p₂.2} : Finset (Fin n)).max' (by simp) := by
        rw [Finset.max'_pair, max_eq_right hp₂.le]
      ext
      · rw [h1, h2]; simp [hset]
      · rw [h3, h4]; simp [hset]
    · intro s hs
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
      rcases hs with ⟨_, a, b, hab, rfl⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact False.elim (hab rfl)
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For every permutation $\sigma \in \mathfrak{S}_n$,
$\mathrm{inv}(\sigma) + \mathrm{ninv}(\sigma) = \binom{n}{2}$. -/
theorem inversionCount_add_nonInversionCount (σ : Perm (Fin n)) :
    inversionCount σ + nonInversionCount σ = n.choose 2 := by
  rw [inversionCount_def, nonInversionCount_def,
    ← Finset.card_union_of_disjoint (disjoint_inversionSet_nonInversionSet σ),
    inversionSet_union_nonInversionSet, card_filter_lt_fin]

/-- Non-inversion count expressed via inversion count:
$\mathrm{ninv}(\sigma) = \binom{n}{2} - \mathrm{inv}(\sigma)$. -/
theorem nonInversionCount_eq_choose_two_sub_inversionCount (σ : Perm (Fin n)) :
    nonInversionCount σ = n.choose 2 - inversionCount σ := by
  have h := inversionCount_add_nonInversionCount σ
  omega

/-- Indicator double-sum representation of `inversionCount`. -/
theorem inversionCount_eq_sum_ite (σ : Perm (Fin n)) :
    inversionCount σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then (1 : ℕ) else 0 := by
  rw [inversionCount_def, inversionSet_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Indicator double-sum representation of `nonInversionCount`. -/
theorem nonInversionCount_eq_sum_ite (σ : Perm (Fin n)) :
    nonInversionCount σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ i < σ j then (1 : ℕ) else 0 := by
  rw [nonInversionCount_def, nonInversionSet_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Indicator sum representation of `descentCount` on `Fin (m + 1)`. -/
theorem descentCount_succ_eq_sum_ite {m : ℕ} (σ : Perm (Fin (m + 1))) :
    σ.descentCount = ∑ j : Fin m, if σ j.succ < σ j.castSucc then (1 : ℕ) else 0 := by
  rw [descentCount_succ_eq_card_filter, Finset.card_filter]

/-- Indicator sum representation of `ascentCount` on `Fin (m + 1)`. -/
theorem ascentCount_succ_eq_sum_ite {m : ℕ} (σ : Perm (Fin (m + 1))) :
    σ.ascentCount = ∑ j : Fin m, if σ j.castSucc < σ j.succ then (1 : ℕ) else 0 := by
  rw [ascentCount_succ_eq_card_filter, Finset.card_filter]

end Inversions

/-! ### Divisor functions and arithmetic identities -/

section Divisors

/-- The number of odd positive divisors $\tau_{\mathrm{o}}(k) = \tau(k / 2^{\nu_2(k)})$ of $k$. -/
noncomputable def oddDivisorCount (k : ℕ) : ℕ :=
  ArithmeticFunction.sigma 0 (k / 2 ^ padicValNat 2 k)

/-- Definitional expression for `oddDivisorCount`. -/
theorem oddDivisorCount_def (k : ℕ) :
    oddDivisorCount k = ArithmeticFunction.sigma 0 (k / 2 ^ padicValNat 2 k) := rfl

/-- At `k = 0`, `oddDivisorCount 0 = 0`. -/
@[simp]
theorem oddDivisorCount_zero : oddDivisorCount 0 = 0 := by
  simp [oddDivisorCount_def]

/-- At `k = 1`, `oddDivisorCount 1 = 1`. -/
@[simp]
theorem oddDivisorCount_one : oddDivisorCount 1 = 1 := by
  rw [oddDivisorCount_def, Nat.padicValNat_def]
  simp

/-- The largest proper divisor $\ell(k) = k / p_{\min}(k)$ of $k$, equal to the maximum of
`k.properDivisors` for $k \ge 2$. -/
def largestProperDivisor (k : ℕ) : ℕ :=
  k / k.minFac

/-- Definitional expression for `largestProperDivisor`. -/
theorem largestProperDivisor_def (k : ℕ) :
    largestProperDivisor k = k / k.minFac := rfl

/-- For `2 ≤ k`, `largestProperDivisor k` divides `k` and is strictly less than `k`. -/
theorem largestProperDivisor_mem_properDivisors {k : ℕ} (hk : 2 ≤ k) :
    largestProperDivisor k ∈ k.properDivisors := by
  rw [Nat.mem_properDivisors, largestProperDivisor_def]
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd k), ?_⟩
  exact Nat.div_lt_self (by omega) hp.one_lt

/-- For `2 ≤ k`, every proper divisor `d` of `k` satisfies `d ≤ largestProperDivisor k`. -/
theorem le_largestProperDivisor_of_mem_properDivisors {k d : ℕ} (hk : 2 ≤ k)
    (hd : d ∈ k.properDivisors) : d ≤ largestProperDivisor k := by
  rw [Nat.mem_properDivisors] at hd
  rcases hd with ⟨⟨q, hq⟩, hlt⟩
  have hq1 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp [hq] at hk
    · simp [hq] at hlt
    · omega
  have hmin : k.minFac ≤ q := Nat.minFac_le_of_dvd hq1 ⟨d, by linarith⟩
  rw [largestProperDivisor_def]
  have hdiv : (d * q) / q ≤ (d * q) / k.minFac :=
    Nat.div_le_div_left hmin (Nat.minFac_pos k)
  rwa [Nat.mul_div_cancel d (by omega), ← hq] at hdiv

private lemma two_pow_padicValNat_dvd (k : ℕ) : 2 ^ padicValNat 2 k ∣ k := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 k

private lemma two_pow_succ_padicValNat_not_dvd {k : ℕ} (hk0 : k ≠ 0) :
    ¬ 2 ^ (padicValNat 2 k + 1) ∣ k := by
  rw [Nat.padicValNat_def]
  exact pow_succ_multiplicity_not_dvd hk0

/-- For `1 ≤ k`, `2 ^ padicValNat 2 k` divides `k` and `k / 2 ^ padicValNat 2 k` is odd. -/
theorem odd_div_pow_padicValNat {k : ℕ} (hk : 1 ≤ k) :
    Odd (k / 2 ^ padicValNat 2 k) := by
  have hk0 : k ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 k ∣ k := two_pow_padicValNat_dvd k
  have hndvd : ¬ 2 ^ (padicValNat 2 k + 1) ∣ k := two_pow_succ_padicValNat_not_dvd hk0
  rw [Nat.odd_iff]
  by_contra heven
  have h2 : 2 ∣ k / 2 ^ padicValNat 2 k := Nat.dvd_of_mod_eq_zero (by omega)
  rcases h2 with ⟨m, hm⟩
  apply hndvd
  refine ⟨m, ?_⟩
  calc
    k = 2 ^ padicValNat 2 k * (k / 2 ^ padicValNat 2 k) := (Nat.mul_div_cancel' hdvd).symm
    _ = 2 ^ padicValNat 2 k * (2 * m) := by rw [hm]
    _ = 2 ^ (padicValNat 2 k + 1) * m := by ring

/-- For `1 ≤ k`, `oddDivisorCount k` equals the number of odd divisors of `k`. -/
theorem oddDivisorCount_eq_card_filter {k : ℕ} (hk : 1 ≤ k) :
    oddDivisorCount k = (k.divisors.filter Odd).card := by
  have hk0 : k ≠ 0 := by omega
  set b := k / 2 ^ padicValNat 2 k
  have hb_odd : Odd b := odd_div_pow_padicValNat hk
  have hk_eq : 2 ^ padicValNat 2 k * b = k := Nat.mul_div_cancel' (two_pow_padicValNat_dvd k)
  have hb0 : b ≠ 0 := by
    intro hb0; rw [hb0, mul_zero] at hk_eq; exact hk0 hk_eq.symm
  rw [oddDivisorCount_def, ArithmeticFunction.sigma_zero_apply]
  refine Finset.card_bij (fun d _ ↦ d) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    change d ∣ b ∧ b ≠ 0 at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_trans hd.1 ⟨2 ^ padicValNat 2 k, by linarith⟩, hk0⟩, ?_⟩
    exact hb_odd.of_dvd_nat hd.1
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, hb0⟩, rfl⟩
    have hcop : Nat.Coprime d (2 ^ padicValNat 2 k) :=
      Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two
        (fun h2 ↦ Nat.not_even_iff_odd.mpr hd.2 (even_iff_two_dvd.mpr h2))
    rw [← hk_eq, Nat.mul_comm] at hd
    exact hcop.dvd_of_dvd_mul_right hd.1.1

/-- For `1 ≤ k`, `oddDivisorCount k` equals the number of divisors `t` of `k` with `¬ 2 * t ∣ k`. -/
theorem oddDivisorCount_eq_card_filter_not_dvd {k : ℕ} (hk : 1 ≤ k) :
    oddDivisorCount k = (k.divisors.filter fun t ↦ ¬ 2 * t ∣ k).card := by
  have hk0 : k ≠ 0 := by omega
  set a := padicValNat 2 k
  set b := k / 2 ^ a
  have hb_odd : Odd b := odd_div_pow_padicValNat hk
  have hk_eq : 2 ^ a * b = k := Nat.mul_div_cancel' (two_pow_padicValNat_dvd k)
  have hb0 : b ≠ 0 := by
    intro hb0; rw [hb0, mul_zero] at hk_eq; exact hk0 hk_eq.symm
  rw [oddDivisorCount_def, ArithmeticFunction.sigma_zero_apply]
  refine Finset.card_bij (fun d _ ↦ 2 ^ a * d) ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    change d ∣ b ∧ b ≠ 0 at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hk0⟩, ?_⟩
    · rw [← hk_eq]; exact mul_dvd_mul_left (2 ^ a) hd.1
    · rintro ⟨q, hq⟩
      rw [← hk_eq] at hq
      have hmul : 2 ^ a * b = 2 ^ a * (2 * q * d) := by linarith
      have hb2 : b = 2 * (q * d) := by
        have := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) a) hmul
        linarith
      rcases hb_odd with ⟨r, hr⟩; omega
  · intro d₁ _ d₂ _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) a) h
  · intro t ht
    rw [Finset.mem_filter, Nat.mem_divisors] at ht
    rcases ht with ⟨⟨⟨q, hq⟩, _⟩, hndvd⟩
    have hq_odd : Odd q := by
      rw [Nat.odd_iff]
      by_contra hq_even
      apply hndvd
      refine ⟨q / 2, ?_⟩
      calc
        k = t * q := hq
        _ = t * (2 * (q / 2)) := by congr 1; omega
        _ = 2 * t * (q / 2) := by ring
    have hq_dvd_b : q ∣ b := by
      have hcop : Nat.Coprime q (2 ^ a) :=
        Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two
          (fun h2 ↦ Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr h2))
      rw [← hk_eq] at hq
      exact hcop.dvd_of_dvd_mul_right ⟨t, by linarith⟩
    rcases hq_dvd_b with ⟨d, hd⟩
    have hd_dvd_b : d ∣ b := ⟨q, by linarith⟩
    refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd_b, hb0⟩, ?_⟩
    have hmul : 2 ^ a * (q * d) = t * q := by
      calc
        2 ^ a * (q * d) = 2 ^ a * b := by rw [hd]
        _ = k := hk_eq
        _ = t * q := hq
    have hq_pos : 0 < q := by rcases hq_odd with ⟨r, hr⟩; omega
    exact Nat.eq_of_mul_eq_mul_right hq_pos (by linarith)

/-- For `1 ≤ k`, the number of `ℓ ∈ [1, k]` not dividing `k` such that `2 * k` is an odd multiple
of `ℓ` equals `oddDivisorCount k - 1`. -/
theorem card_filter_odd_mul_eq_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 k).filter fun l ↦
      ¬ l ∣ k ∧ ((Finset.Icc 1 (2 * k)).filter fun m ↦ m % 2 = 1 ∧ 2 * k = m * l).Nonempty).card =
      oddDivisorCount k - 1 := by
  have hk0 : k ≠ 0 := by omega
  set a := padicValNat 2 k
  set b := k / 2 ^ a
  have hb_odd : Odd b := odd_div_pow_padicValNat hk
  have hk_eq : 2 ^ a * b = k := Nat.mul_div_cancel' (two_pow_padicValNat_dvd k)
  have hb_pos : 1 ≤ b := by rcases hb_odd with ⟨r, hr⟩; omega
  have hb0 : b ≠ 0 := by omega
  have h1 : (b.properDivisors).card = oddDivisorCount k - 1 := by
    have hsub : b.properDivisors = b.divisors.erase b := by
      ext d
      simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors, ne_eq]
      constructor
      · rintro ⟨hd1, hd2⟩
        exact ⟨hd2.ne, hd1, hb0⟩
      · rintro ⟨hne, hd1, _⟩
        exact ⟨hd1, lt_of_le_of_ne (Nat.divisor_le (Nat.mem_divisors.mpr ⟨hd1, hb0⟩)) hne⟩
    have hmem : b ∈ b.divisors := Nat.mem_divisors.mpr ⟨dvd_refl b, hb0⟩
    rw [hsub, Finset.card_erase_of_mem hmem, oddDivisorCount_def,
      ArithmeticFunction.sigma_zero_apply]
  rw [← h1]
  symm
  refine Finset.card_bij (fun d _ ↦ 2 ^ (a + 1) * d) ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_properDivisors] at hd
    rcases hd with ⟨⟨m, hm⟩, hd_lt⟩
    have hm_odd : Odd m := hb_odd.of_dvd_nat ⟨d, by linarith⟩
    have hm_ge3 : 3 ≤ m := by
      rcases hm_odd with ⟨r, hr⟩
      rcases r with _ | r
      · simp [hr] at hm; omega
      · omega
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hm; omega
    have hm_le : m ≤ 2 * k := by
      have : m ≤ b := by nlinarith
      have : b ≤ k := by
        calc
          b = 1 * b := (one_mul b).symm
          _ ≤ 2 ^ a * b := Nat.mul_le_mul_right b (Nat.one_le_pow _ _ (by omega))
          _ = k := hk_eq
      omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, Nat.odd_iff.mp hm_odd, ?_⟩⟩⟩
    · have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega); nlinarith
    · rw [← hk_eq, hm]
      have : 2 ^ (a + 1) * d = 2 ^ a * (2 * d) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by nlinarith)
    · rintro ⟨q, hq⟩
      rw [← hk_eq] at hq
      have hmul : 2 ^ a * b = 2 ^ a * (2 * d * q) := by
        calc
          2 ^ a * b = 2 ^ (a + 1) * d * q := hq
          _ = 2 ^ a * (2 * d * q) := by ring
      have hb_even : b = 2 * (d * q) := by
        have := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) a) hmul
        linarith
      rcases hb_odd with ⟨r, hr⟩; omega
    · calc
        2 * k = 2 * (2 ^ a * b) := by rw [hk_eq]
        _ = 2 ^ (a + 1) * (d * m) := by rw [hm]; ring
        _ = m * (2 ^ (a + 1) * d) := by ring
  · intro d₁ _ d₂ _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (a + 1)) h
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rcases hl with ⟨⟨hl1, hlk⟩, hl_ndvd, ⟨m, hm_mem⟩⟩
    rw [Finset.mem_filter] at hm_mem
    rcases hm_mem with ⟨_, hm_mod, h2k⟩
    have hm_odd : Odd m := Nat.odd_iff.mpr hm_mod
    have hm_pos : 1 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
    have hl_div : 2 ^ (a + 1) ∣ l := by
      have hcop : Nat.Coprime (2 ^ (a + 1)) m :=
        (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two
          (fun h2 ↦ Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr h2))).symm
      have h2k_eq : 2 ^ (a + 1) * b = m * l := by
        calc
          2 ^ (a + 1) * b = 2 * (2 ^ a * b) := by ring
          _ = 2 * k := by rw [hk_eq]
          _ = m * l := h2k
      exact hcop.dvd_of_dvd_mul_left ⟨b, h2k_eq.symm⟩
    rcases hl_div with ⟨d, rfl⟩
    refine ⟨d, Nat.mem_properDivisors.mpr ⟨⟨m, ?_⟩, ?_⟩, rfl⟩
    · have h2k_eq : 2 ^ (a + 1) * b = 2 ^ (a + 1) * (d * m) := by
        calc
          2 ^ (a + 1) * b = 2 * (2 ^ a * b) := by ring
          _ = 2 * k := by rw [hk_eq]
          _ = m * (2 ^ (a + 1) * d) := h2k
          _ = 2 ^ (a + 1) * (d * m) := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (a + 1)) h2k_eq
    · by_contra hge; rw [not_lt] at hge
      have hle_k : k ≤ 2 ^ (a + 1) * d := by
        calc
          k = 2 ^ a * b := hk_eq.symm
          _ ≤ 2 ^ a * d := Nat.mul_le_mul_left _ hge
          _ ≤ 2 ^ (a + 1) * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) (by omega))
      have h_eq : 2 ^ (a + 1) * d = k := le_antisymm hlk hle_k
      exact hl_ndvd ⟨1, by linarith⟩

/-- For every `k : ℕ`, $\tau(k)^2 - \tau(k)$ is even. -/
theorem two_dvd_tau_sq_sub_tau (k : ℕ) :
    2 ∣ ArithmeticFunction.sigma 0 k ^ 2 - ArithmeticFunction.sigma 0 k := by
  set t := ArithmeticFunction.sigma 0 k
  have hfact : t ^ 2 - t = t * (t - 1) := by
    rcases t with _ | t
    · simp
    · calc
        (t + 1) ^ 2 - (t + 1) = ((t + 1) * t + (t + 1)) - (t + 1) := by congr 1; ring
        _ = (t + 1) * t := Nat.add_sub_cancel _ _
  rw [hfact]
  rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r * (t - 1), by rw [hr]; ring⟩
  · refine ⟨t * r, ?_⟩
    rw [hr]
    simp only [Nat.add_sub_cancel]
    ring

/-- For `1 ≤ k`, $\tau_{\mathrm{o}}(k) \le \sigma(k)$. -/
theorem oddDivisorCount_le_sigma {k : ℕ} (hk : 1 ≤ k) :
    oddDivisorCount k ≤ ArithmeticFunction.sigma 1 k := by
  rw [oddDivisorCount_eq_card_filter hk, ArithmeticFunction.sigma_one_apply,
    Finset.card_eq_sum_ones]
  calc
    ∑ _d ∈ k.divisors.filter Odd, 1 ≤ ∑ d ∈ k.divisors.filter Odd, d := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hd.1)
    _ ≤ ∑ d ∈ k.divisors, d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

/-- For `1 ≤ k`, $\tau_{\mathrm{o}}(k)$ and $\sigma(k)$ have the same parity. -/
theorem two_dvd_sigma_sub_oddDivisorCount {k : ℕ} (hk : 1 ≤ k) :
    2 ∣ ArithmeticFunction.sigma 1 k - oddDivisorCount k := by
  rw [oddDivisorCount_eq_card_filter hk, ArithmeticFunction.sigma_one_apply]
  have hmod : (∑ d ∈ k.divisors, d) % 2 = (k.divisors.filter Odd).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases Nat.even_or_odd d with he | ho
    · simp [Nat.even_iff.mp he, Nat.not_odd_iff_even.mpr he]
    · simp [Nat.odd_iff.mp ho, ho]
  have hle := oddDivisorCount_le_sigma hk
  rw [oddDivisorCount_eq_card_filter hk, ArithmeticFunction.sigma_one_apply] at hle
  omega

/-- For `1 ≤ k`, $(2 : \mathbb{Z})$ divides
$\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)$. -/
theorem two_dvd_divisorCombination_int {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ∣ ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
      (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) := by
  have h1 := two_dvd_tau_sq_sub_tau k
  have h2 := two_dvd_sigma_sub_oddDivisorCount hk
  have hle1_nat : ArithmeticFunction.sigma 0 k ≤ ArithmeticFunction.sigma 0 k ^ 2 :=
    Nat.le_self_pow (by omega : 2 ≠ 0) (ArithmeticFunction.sigma 0 k)
  have hle2 : oddDivisorCount k ≤ ArithmeticFunction.sigma 1 k := oddDivisorCount_le_sigma hk
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have ha_z : (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) =
      2 * (a : ℤ) := by
    zify [hle1_nat] at ha
    exact ha
  refine ⟨(a : ℤ) + (b : ℤ), ?_⟩
  omega

/-- Nonnegativity of $\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)$ for `1 ≤ k`. -/
theorem divisorCombination_nonneg {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℤ) ≤ (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
      (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ) := by
  have hle1_nat : ArithmeticFunction.sigma 0 k ≤ ArithmeticFunction.sigma 0 k ^ 2 :=
    Nat.le_self_pow (by omega : 2 ≠ 0) (ArithmeticFunction.sigma 0 k)
  have hle1 : (ArithmeticFunction.sigma 0 k : ℤ) ≤ (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 := by
    exact_mod_cast hle1_nat
  have hle2 : oddDivisorCount k ≤ ArithmeticFunction.sigma 1 k := oddDivisorCount_le_sigma hk
  omega

end Divisors

/-! ### Symmetry lemmas (`\label{independent}` and `\label{clm:often_half}`) -/

section SymmetryLemmas

/-- **Lemma (`\label{independent}`)**: For distinct `i, j : Fin n` and pairs `(x, y)`, `(x', y')`
outside `{i, j}` with `(x = y ↔ x' = y')` (in particular, whenever `x ≠ y` and `x' ≠ y'`), the
number of permutations `π : Perm (Fin n)` with `(π ^ k) i = x` and `(π ^ k) j = y` is independent
of `(x, y)`. -/
theorem card_pow_pair_eq_independent (n k : ℕ) {i j x y x' y' : Fin n}
    (hxi : x ≠ i) (hxj : x ≠ j) (hyi : y ≠ i) (hyj : y ≠ j)
    (hx'i : x' ≠ i) (hx'j : x' ≠ j) (hy'i : y' ≠ i) (hy'j : y' ≠ j)
    (hxy : x = y ↔ x' = y') :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = x ∧ (π ^ k) j = y).card =
      (Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = x' ∧ (π ^ k) j = y').card := by
  obtain ⟨g, hgi, hgj, hgx, hgy⟩ : ∃ g : Perm (Fin n), g i = i ∧ g j = j ∧ g x = x' ∧ g y = y' := by
    by_cases heq : x = y
    · subst heq
      obtain rfl := hxy.mp rfl
      refine ⟨Equiv.swap x x', ?_, ?_, Equiv.swap_apply_left x x', Equiv.swap_apply_left x x'⟩
      · exact Equiv.swap_apply_of_ne_of_ne hxi.symm hx'i.symm
      · exact Equiv.swap_apply_of_ne_of_ne hxj.symm hx'j.symm
    · have heq' : x' ≠ y' := fun h ↦ heq (hxy.mpr h)
      let g₁ := Equiv.swap x x'
      let g₂ := Equiv.swap y' (g₁ y)
      refine ⟨g₂ * g₁, ?_, ?_, ?_, ?_⟩
      · have hg1i : g₁ i = i := Equiv.swap_apply_of_ne_of_ne hxi.symm hx'i.symm
        rw [Perm.mul_apply, hg1i]
        have hg1y_ne_i : g₁ y ≠ i := fun h ↦ hyi (g₁.injective (h.trans hg1i.symm))
        exact Equiv.swap_apply_of_ne_of_ne hy'i.symm hg1y_ne_i.symm
      · have hg1j : g₁ j = j := Equiv.swap_apply_of_ne_of_ne hxj.symm hx'j.symm
        rw [Perm.mul_apply, hg1j]
        have hg1y_ne_j : g₁ y ≠ j := fun h ↦ hyj (g₁.injective (h.trans hg1j.symm))
        exact Equiv.swap_apply_of_ne_of_ne hy'j.symm hg1y_ne_j.symm
      · rw [Perm.mul_apply]
        have hg1x : g₁ x = x' := Equiv.swap_apply_left x x'
        rw [hg1x]
        have hg1y_ne : g₁ y ≠ x' := by
          rw [← hg1x]; exact g₁.injective.ne (Ne.symm heq)
        exact Equiv.swap_apply_of_ne_of_ne heq' hg1y_ne.symm
      · rw [Perm.mul_apply]
        exact Equiv.swap_apply_right y' (g₁ y)
  have hginv_i : g⁻¹ i = i := g.inv_eq_iff_eq.mpr hgi.symm
  have hginv_j : g⁻¹ j = j := g.inv_eq_iff_eq.mpr hgj.symm
  have hginv_x' : g⁻¹ x' = x := g.inv_eq_iff_eq.mpr hgx.symm
  have hginv_y' : g⁻¹ y' = y := g.inv_eq_iff_eq.mpr hgy.symm
  refine Finset.card_bij (fun π _ ↦ g * π * g⁻¹) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    rcases hπ with ⟨_, h1, h2⟩
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [conj_pow, Perm.mul_apply, Perm.mul_apply, hginv_i, h1, hgx]
    · rw [conj_pow, Perm.mul_apply, Perm.mul_apply, hginv_j, h2, hgy]
  · intro π₁ _ π₂ _ h
    have h1 := congrArg (fun σ ↦ g⁻¹ * σ * g) h
    simpa [mul_assoc] using h1
  · intro π hπ
    rw [Finset.mem_filter] at hπ
    rcases hπ with ⟨_, h1, h2⟩
    have hconj' : (g⁻¹ * π * g) ^ k = g⁻¹ * (π ^ k) * g := by
      have : g⁻¹ * π * g = g⁻¹ * π * (g⁻¹)⁻¹ := by simp
      rw [this, conj_pow, inv_inv]
    refine ⟨g⁻¹ * π * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [mul_assoc]⟩
    · rw [hconj', Perm.mul_apply, Perm.mul_apply, hgi, h1, hginv_x']
    · rw [hconj', Perm.mul_apply, Perm.mul_apply, hgj, h2, hginv_y']

/-- **Lemma (`\label{clm:often_half}`)**: For every `j : Fin m`, among permutations
`π : Perm (Fin (m + 1))` with `{(π ^ k) j.castSucc, (π ^ k) j.succ} ≠ {j.castSucc, j.succ}`,
equally many satisfy `(π ^ k) j.succ < (π ^ k) j.castSucc` (a descent at `j.castSucc`) and
`(π ^ k) j.castSucc < (π ^ k) j.succ` (an ascent at `j.castSucc`). -/
theorem card_often_half_descent_eq_ascent (m k : ℕ) (j : Fin m) :
    (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
      ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))) ≠ {j.castSucc, j.succ} ∧
        (π ^ k) j.succ < (π ^ k) j.castSucc).card =
    (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
      ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))) ≠ {j.castSucc, j.succ} ∧
        (π ^ k) j.castSucc < (π ^ k) j.succ).card := by
  let s := Equiv.swap j.castSucc j.succ
  have hs_inv : s⁻¹ = s := Equiv.swap_inv _ _
  have hs_cast : s j.castSucc = j.succ := Equiv.swap_apply_left _ _
  have hs_succ : s j.succ = j.castSucc := Equiv.swap_apply_right _ _
  have hlt_pres : ∀ x y : Fin (m + 1), x ≠ y →
      ({x, y} : Finset (Fin (m + 1))) ≠ {j.castSucc, j.succ} →
      (x < y ↔ s x < s y) := by
    intro x y hxy hpair
    have hnot : ¬ ((x = j.castSucc ∧ y = j.succ) ∨ (x = j.succ ∧ y = j.castSucc)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hpair rfl
      · exact hpair (Finset.pair_comm _ _)
    by_cases hx0 : x = j.castSucc
    · subst hx0
      have hy0 : y ≠ j.castSucc := hxy.symm
      have hy1 : y ≠ j.succ := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
      have hsy : s y = y := Equiv.swap_apply_of_ne_of_ne hy0 hy1
      rw [hs_cast, hsy]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      have hy_ne0 : y.1 ≠ j.1 := fun h ↦ hy0 (Fin.ext (by simp [h]))
      have hy_ne1 : y.1 ≠ j.1 + 1 := fun h ↦ hy1 (Fin.ext (by simp [h]))
      omega
    · by_cases hx1 : x = j.succ
      · subst hx1
        have hy1 : y ≠ j.succ := hxy.symm
        have hy0 : y ≠ j.castSucc := fun h ↦ hnot (Or.inr ⟨rfl, h⟩)
        have hsy : s y = y := Equiv.swap_apply_of_ne_of_ne hy0 hy1
        rw [hs_succ, hsy]
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        have hy_ne0 : y.1 ≠ j.1 := fun h ↦ hy0 (Fin.ext (by simp [h]))
        have hy_ne1 : y.1 ≠ j.1 + 1 := fun h ↦ hy1 (Fin.ext (by simp [h]))
        omega
      · have hsx : s x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
        rw [hsx]
        by_cases hy0 : y = j.castSucc
        · subst hy0
          rw [hs_cast]
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          have hx_ne0 : x.1 ≠ j.1 := fun h ↦ hx0 (Fin.ext (by simp [h]))
          have hx_ne1 : x.1 ≠ j.1 + 1 := fun h ↦ hx1 (Fin.ext (by simp [h]))
          omega
        · by_cases hy1 : y = j.succ
          · subst hy1
            rw [hs_succ]
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
            have hx_ne0 : x.1 ≠ j.1 := fun h ↦ hx0 (Fin.ext (by simp [h]))
            have hx_ne1 : x.1 ≠ j.1 + 1 := fun h ↦ hx1 (Fin.ext (by simp [h]))
            omega
          · have hsy : s y = y := Equiv.swap_apply_of_ne_of_ne hy0 hy1
            rw [hsy]
  refine Finset.card_bij (fun π _ ↦ s * π * s) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    rcases hπ with ⟨_, hpair, hdesc⟩
    have hconj : (s * π * s) ^ k = s * (π ^ k) * s := by
      have : s * π * s = s * π * s⁻¹ := by rw [hs_inv]
      rw [this, conj_pow, hs_inv]
    have h0 : ((s * π * s) ^ k) j.castSucc = s ((π ^ k) j.succ) := by
      rw [hconj, Perm.mul_apply, Perm.mul_apply, hs_cast]
    have h1 : ((s * π * s) ^ k) j.succ = s ((π ^ k) j.castSucc) := by
      rw [hconj, Perm.mul_apply, Perm.mul_apply, hs_succ]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [h0, h1]
      intro heq
      apply hpair
      have himg : ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))).map s.toEmbedding =
          ({j.castSucc, j.succ} : Finset (Fin (m + 1))).map s.toEmbedding := by
        simp [Finset.map_insert, Finset.map_singleton, Finset.pair_comm, heq, hs_cast, hs_succ]
      exact Finset.map_injective s.toEmbedding himg
    · rw [h0, h1]
      exact (hlt_pres ((π ^ k) j.succ) ((π ^ k) j.castSucc)
        ((π ^ k).injective.ne Fin.castSucc_lt_succ.ne.symm)
        (by rwa [Finset.pair_comm])).mp hdesc
  · intro π₁ _ π₂ _ h
    have h1 := congrArg (fun σ ↦ s * σ * s) h
    have hss : s * s = 1 := Equiv.swap_mul_self _ _
    simpa [mul_assoc, hss] using h1
  · intro π hπ
    rw [Finset.mem_filter] at hπ
    rcases hπ with ⟨_, hpair, hasc⟩
    have hss : s * s = 1 := Equiv.swap_mul_self _ _
    have hconj : (s * π * s) ^ k = s * (π ^ k) * s := by
      have : s * π * s = s * π * s⁻¹ := by rw [hs_inv]
      rw [this, conj_pow, hs_inv]
    have h0 : ((s * π * s) ^ k) j.castSucc = s ((π ^ k) j.succ) := by
      rw [hconj, Perm.mul_apply, Perm.mul_apply, hs_cast]
    have h1 : ((s * π * s) ^ k) j.succ = s ((π ^ k) j.castSucc) := by
      rw [hconj, Perm.mul_apply, Perm.mul_apply, hs_succ]
    refine ⟨s * π * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [h0, h1]
      intro heq
      apply hpair
      have himg : ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))).map s.toEmbedding =
          ({j.castSucc, j.succ} : Finset (Fin (m + 1))).map s.toEmbedding := by
        simp [Finset.map_insert, Finset.map_singleton, Finset.pair_comm, heq, hs_cast, hs_succ]
      exact Finset.map_injective s.toEmbedding himg
    · rw [h0, h1]
      exact (hlt_pres ((π ^ k) j.castSucc) ((π ^ k) j.succ)
        ((π ^ k).injective.ne Fin.castSucc_lt_succ.ne) hpair).mp hasc
    · rw [← mul_assoc, ← mul_assoc, hss, one_mul]
      simp [mul_assoc, hss]

end SymmetryLemmas

end Papers.arxiv_2408_01211
