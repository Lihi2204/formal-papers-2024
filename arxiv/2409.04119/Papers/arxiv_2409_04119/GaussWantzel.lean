module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "On Kepler's geometric
   approach to consonances", arXiv:2409.04119 (v1), https://arxiv.org/abs/2409.04119v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Fermat
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Gauss–Wantzel and Euclidean Gauss–Wantzel Numbers

This module formalizes the arithmetic of Fermat primes, Gauss–Wantzel numbers $\mathfrak{G}$, and
Euclidean Gauss–Wantzel numbers $\mathfrak{E}$ underlying Kepler's geometric approach to musical
consonances. All results are proved under standard Lean axioms.

We establish the characterization of Fermat primes via `Nat.fermatNumber`, verify the five known
Fermat primes $F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537$, define the set $\mathfrak{G}$
of Gauss–Wantzel numbers $n = 2^k \prod_{i=1}^\ell p_i > 1$ (products of a power of $2$ and
distinct Fermat primes) together with its `Finset` product characterization, and define the strict
subset $\mathfrak{E} \subset \mathfrak{G}$ of Euclidean Gauss–Wantzel numbers $n = 2^k 3^\ell 5^m$
with $\ell, m \in \{0, 1\}$. We prove closure under multiplication by powers of $2$, characterize
odd Euclidean Gauss–Wantzel numbers as $\{3, 5, 15\}$ and those coprime to $3$ and $5$ as positive
powers of $2$, determine the eleven Euclidean Gauss–Wantzel numbers up to $20$, and show that $17$
is the smallest Gauss–Wantzel number that is not Euclidean.

## Main declarations

- `Papers.arxiv_2409_04119.isFermatPrime_iff_exists_fermatNumber`,
  `Papers.arxiv_2409_04119.known_five_fermatPrimes`
- `Papers.arxiv_2409_04119.IsGaussWantzelNumber`,
  `Papers.arxiv_2409_04119.gaussWantzelNumbers`,
  `Papers.arxiv_2409_04119.isGaussWantzelNumber_iff_finset`
- `Papers.arxiv_2409_04119.IsEuclideanGaussWantzelNumber`,
  `Papers.arxiv_2409_04119.euclideanGaussWantzelNumbers`,
  `Papers.arxiv_2409_04119.isEuclideanGaussWantzelNumber_iff`,
  `Papers.arxiv_2409_04119.euclideanGaussWantzelNumbers_ssubset_gaussWantzelNumbers`
- `Papers.arxiv_2409_04119.odd_isEuclideanGaussWantzelNumber_iff`,
  `Papers.arxiv_2409_04119.isEuclideanGaussWantzelNumber_of_coprime_three_five`
- `Papers.arxiv_2409_04119.first_eleven_euclideanGaussWantzelNumbers`,
  `Papers.arxiv_2409_04119.smallest_non_euclidean_gaussWantzelNumber`

## Source correspondence

- Urs Frauenfelder, *On Kepler's geometric approach to consonances*, `arXiv:2409.04119v1`:
  - `main.tex` lines 230–235, equation `\label{fermat}`: Fermat primes $p = 2^{2^n} + 1$ and the
    five known Fermat primes $F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537$.
  - `main.tex` lines 238–245: Gauss–Wantzel numbers and their set $\mathfrak{G}$.
  - `main.tex` lines 249–261: Euclidean Gauss–Wantzel numbers, their set $\mathfrak{E}$, the first
    eleven elements $2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20$, minimality of $17 \in \mathfrak{G}
    \setminus \mathfrak{E}$, and strict inclusion $\mathfrak{E} \subset \mathfrak{G}$.
  - `main.tex` lines 292–296, 315, 317: invariance of $\mathfrak{E}$ under multiplication by $2$
    and $2^\ell$, classification of odd elements of $\mathfrak{E}$ as $\{3, 5, 15\}$, and reduction
    to positive powers of $2$ when coprime to $3$ and $5$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04119

/-! ### Fermat Primes and the Five Known Fermat Primes -/

/-- A natural number $p$ is a Fermat prime if and only if $p$ is prime and $p = F_n = 2^{2^n} + 1$
for some natural number $n$. -/
theorem isFermatPrime_iff_exists_fermatNumber (p : ℕ) :
    Nat.IsFermatPrime p ↔ p.Prime ∧ ∃ n : ℕ, p = Nat.fermatNumber n :=
  Nat.isFermatPrime_iff_exists_two_pow_pow

/-- The third Fermat number $F_3 = 2^{2^3} + 1$ equals $257$. -/
theorem fermatNumber_three : Nat.fermatNumber 3 = 257 := by
  rw [Nat.fermatNumber_succ, Nat.fermatNumber_two]
  norm_num

/-- The fourth Fermat number $F_4 = 2^{2^4} + 1$ equals $65537$. -/
theorem fermatNumber_four : Nat.fermatNumber 4 = 65537 := by
  rw [Nat.fermatNumber_succ, fermatNumber_three]
  norm_num

/-- The integer $257 = F_3$ is a Fermat prime. -/
theorem isFermatPrime_257 : Nat.IsFermatPrime 257 := by
  rw [isFermatPrime_iff_exists_fermatNumber]
  exact ⟨by norm_num, 3, fermatNumber_three.symm⟩

/-- The integer $65537 = F_4$ is a Fermat prime. -/
theorem isFermatPrime_65537 : Nat.IsFermatPrime 65537 := by
  rw [isFermatPrime_iff_exists_fermatNumber]
  exact ⟨by norm_num, 4, fermatNumber_four.symm⟩

/-- For every $i < 5$, the $i$-th Fermat number $F_i$ is a Fermat prime, giving the five known
Fermat primes $3, 5, 17, 257, 65537$. -/
theorem known_five_fermatPrimes : ∀ i < 5, Nat.IsFermatPrime (Nat.fermatNumber i) := by
  intro i hi
  interval_cases i
  · rw [Nat.fermatNumber_zero]
    exact Nat.isFermatPrime_three
  · rw [Nat.fermatNumber_one]
    exact Nat.isFermatPrime_five
  · rw [Nat.fermatNumber_two]
    exact Nat.isFermatPrime_seventeen
  · rw [fermatNumber_three]
    exact isFermatPrime_257
  · rw [fermatNumber_four]
    exact isFermatPrime_65537

private lemma eq_three_or_five_of_isFermatPrime_lt_seventeen {p : ℕ} (hp : Nat.IsFermatPrime p)
    (hlt : p < 17) : p = 3 ∨ p = 5 := by
  obtain ⟨_, m, rfl⟩ := (isFermatPrime_iff_exists_fermatNumber p).mp hp
  have hm : m < 2 := by
    by_contra hm2
    have hle : 17 ≤ Nat.fermatNumber m := by
      rw [← Nat.fermatNumber_two]
      exact Nat.fermatNumber_mono (by omega)
    omega
  interval_cases m
  · exact Or.inl Nat.fermatNumber_zero
  · exact Or.inr Nat.fermatNumber_one

/-! ### Gauss–Wantzel Numbers -/

/-- A natural number $n > 1$ is a Gauss–Wantzel number if $n = 2^k p_1 \cdots p_\ell$ for some
$k, \ell \in \mathbb{N}$ and pairwise distinct Fermat primes $p_1, \ldots, p_\ell$. -/
def IsGaussWantzelNumber (n : ℕ) : Prop :=
  1 < n ∧ ∃ (k ℓ : ℕ) (p : Fin ℓ → ℕ),
    Function.Injective p ∧ (∀ i, Nat.IsFermatPrime (p i)) ∧ n = 2 ^ k * ∏ i, p i

/-- Definitional unfolding of `IsGaussWantzelNumber`. -/
theorem isGaussWantzelNumber_def (n : ℕ) :
    IsGaussWantzelNumber n = (1 < n ∧ ∃ (k ℓ : ℕ) (p : Fin ℓ → ℕ),
      Function.Injective p ∧ (∀ i, Nat.IsFermatPrime (p i)) ∧ n = 2 ^ k * ∏ i, p i) := by
  rfl

/-- The set $\mathfrak{G} \subseteq \mathbb{N}$ of Gauss–Wantzel numbers. -/
def gaussWantzelNumbers : Set ℕ :=
  { n : ℕ | IsGaussWantzelNumber n }

/-- Membership in `gaussWantzelNumbers` is equivalent to `IsGaussWantzelNumber`. -/
@[simp]
theorem mem_gaussWantzelNumbers_iff {n : ℕ} :
    n ∈ gaussWantzelNumbers ↔ IsGaussWantzelNumber n := by
  rfl

/-- Characterization of Gauss–Wantzel numbers as integers $n > 1$ of the form
$2^k \prod_{p \in S} p$ for a finite set $S$ of Fermat primes. -/
theorem isGaussWantzelNumber_iff_finset {n : ℕ} :
    IsGaussWantzelNumber n ↔
      1 < n ∧ ∃ (k : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, Nat.IsFermatPrime p) ∧ n = 2 ^ k * ∏ p ∈ S, p := by
  constructor
  · rintro ⟨hn1, k, ℓ, p, hinj, hp, hn_eq⟩
    refine ⟨hn1, k, Finset.univ.image p, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact hp i
    · rw [Finset.prod_image (fun i _ j _ hij ↦ hinj hij)]
      exact hn_eq
  · rintro ⟨hn1, k, S, hS, hn_eq⟩
    let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨hn1, k, S.card, fun i ↦ (e i : ℕ), Subtype.val_injective.comp e.injective,
      fun i ↦ hS (e i) (e i).prop, ?_⟩
    have hprod : (∏ i : Fin S.card, (e i : ℕ)) = ∏ p ∈ S, p := by
      rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv e (fun i ↦ (e i : ℕ)) (fun x : S ↦ (x : ℕ)) (fun _ ↦ rfl)
    rw [hprod]
    exact hn_eq

/-- Every Gauss–Wantzel number is strictly greater than $1$. -/
theorem IsGaussWantzelNumber.one_lt {n : ℕ} (hn : IsGaussWantzelNumber n) : 1 < n :=
  hn.1

/-- Zero is not a Gauss–Wantzel number. -/
@[simp]
theorem not_isGaussWantzelNumber_zero : ¬ IsGaussWantzelNumber 0 :=
  fun h ↦ absurd h.one_lt (by decide)

/-- One is not a Gauss–Wantzel number. -/
@[simp]
theorem not_isGaussWantzelNumber_one : ¬ IsGaussWantzelNumber 1 :=
  fun h ↦ lt_irrefl 1 h.one_lt

/-- Two is a Gauss–Wantzel number. -/
theorem isGaussWantzelNumber_two : IsGaussWantzelNumber 2 :=
  ⟨by norm_num, 1, 0, Fin.elim0, Function.injective_of_subsingleton _, fun i ↦ i.elim0, by simp⟩

/-- Every positive power $2^k$ ($k > 0$) is a Gauss–Wantzel number. -/
theorem isGaussWantzelNumber_two_pow {k : ℕ} (hk : 0 < k) : IsGaussWantzelNumber (2 ^ k) :=
  ⟨Nat.one_lt_two_pow hk.ne', k, 0, Fin.elim0, Function.injective_of_subsingleton _,
    fun i ↦ i.elim0, by simp⟩

/-- Every Fermat prime is a Gauss–Wantzel number. -/
theorem isGaussWantzelNumber_of_isFermatPrime {p : ℕ} (hp : Nat.IsFermatPrime p) :
    IsGaussWantzelNumber p :=
  ⟨hp.prime.one_lt, 0, 1, fun _ ↦ p, Function.injective_of_subsingleton _, fun _ ↦ hp, by simp⟩

/-- Multiplying a Gauss–Wantzel number by $2$ yields a Gauss–Wantzel number. -/
theorem IsGaussWantzelNumber.two_mul {n : ℕ} (hn : IsGaussWantzelNumber n) :
    IsGaussWantzelNumber (2 * n) := by
  obtain ⟨hn1, k, ℓ, p, hinj, hp, rfl⟩ := hn
  refine ⟨by omega, k + 1, ℓ, p, hinj, hp, ?_⟩
  ring

/-- Multiplying a Gauss–Wantzel number by any power $2^k$ yields a Gauss–Wantzel number. -/
theorem IsGaussWantzelNumber.two_pow_mul {n : ℕ} (hn : IsGaussWantzelNumber n) (k : ℕ) :
    IsGaussWantzelNumber (2 ^ k * n) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.two_mul

/-- Seven is not a Gauss–Wantzel number. -/
theorem not_isGaussWantzelNumber_seven : ¬ IsGaussWantzelNumber 7 := by
  intro h7
  obtain ⟨_, k, S, hS, h7_eq⟩ := isGaussWantzelNumber_iff_finset.mp h7
  have hp7 : Nat.Prime 7 := by norm_num
  have hdvd : 7 ∣ 2 ^ k * ∏ p ∈ S, p := h7_eq ▸ dvd_rfl
  rcases hp7.dvd_mul.mp hdvd with h2 | hprod
  · have h72 : 7 ∣ 2 := hp7.dvd_of_dvd_pow h2
    omega
  · obtain ⟨p, hpS, h7p⟩ := hp7.prime.exists_mem_finset_dvd hprod
    have hp_eq : 7 = p := (Nat.prime_dvd_prime_iff_eq hp7 (hS p hpS).prime).mp h7p
    exact Nat.not_isFermatPrime_seven (hp_eq ▸ hS p hpS)

/-- Seventeen is a Gauss–Wantzel number. -/
theorem isGaussWantzelNumber_seventeen : IsGaussWantzelNumber 17 :=
  isGaussWantzelNumber_of_isFermatPrime Nat.isFermatPrime_seventeen

/-! ### Euclidean Gauss–Wantzel Numbers -/

/-- A Gauss–Wantzel number $n$ is Euclidean if $n = 2^k 3^\ell 5^m$ for some $k \in \mathbb{N}$
and $\ell, m \in \{0, 1\}$. -/
def IsEuclideanGaussWantzelNumber (n : ℕ) : Prop :=
  IsGaussWantzelNumber n ∧ ∃ k ℓ m : ℕ,
    ℓ ∈ ({0, 1} : Set ℕ) ∧ m ∈ ({0, 1} : Set ℕ) ∧ n = 2 ^ k * 3 ^ ℓ * 5 ^ m

/-- Definitional unfolding of `IsEuclideanGaussWantzelNumber`. -/
theorem isEuclideanGaussWantzelNumber_def (n : ℕ) :
    IsEuclideanGaussWantzelNumber n = (IsGaussWantzelNumber n ∧ ∃ k ℓ m : ℕ,
      ℓ ∈ ({0, 1} : Set ℕ) ∧ m ∈ ({0, 1} : Set ℕ) ∧ n = 2 ^ k * 3 ^ ℓ * 5 ^ m) := by
  rfl

/-- The set $\mathfrak{E} \subseteq \mathbb{N}$ of Euclidean Gauss–Wantzel numbers. -/
def euclideanGaussWantzelNumbers : Set ℕ :=
  { n : ℕ | IsEuclideanGaussWantzelNumber n }

/-- Membership in `euclideanGaussWantzelNumbers` is equivalent to
`IsEuclideanGaussWantzelNumber`. -/
@[simp]
theorem mem_euclideanGaussWantzelNumbers_iff {n : ℕ} :
    n ∈ euclideanGaussWantzelNumbers ↔ IsEuclideanGaussWantzelNumber n := by
  rfl

/-- Every Euclidean Gauss–Wantzel number is a Gauss–Wantzel number. -/
theorem IsEuclideanGaussWantzelNumber.isGaussWantzelNumber {n : ℕ}
    (hn : IsEuclideanGaussWantzelNumber n) : IsGaussWantzelNumber n :=
  hn.1

/-- Every Euclidean Gauss–Wantzel number is strictly greater than $1$. -/
theorem IsEuclideanGaussWantzelNumber.one_lt {n : ℕ}
    (hn : IsEuclideanGaussWantzelNumber n) : 1 < n :=
  hn.1.one_lt

/-- A natural number $n$ is a Euclidean Gauss–Wantzel number if and only if $n > 1$ and
$n = 2^k 3^\ell 5^m$ for some $k, \ell, m \in \mathbb{N}$ with $\ell \le 1$ and $m \le 1$. -/
theorem isEuclideanGaussWantzelNumber_iff {n : ℕ} :
    IsEuclideanGaussWantzelNumber n ↔
      1 < n ∧ ∃ k ℓ m : ℕ, ℓ ≤ 1 ∧ m ≤ 1 ∧ n = 2 ^ k * 3 ^ ℓ * 5 ^ m := by
  constructor
  · rintro ⟨hnGW, k, ℓ, m, hℓ, hm, hn_eq⟩
    have hℓ' : ℓ ≤ 1 := by simp at hℓ; omega
    have hm' : m ≤ 1 := by simp at hm; omega
    exact ⟨hnGW.one_lt, k, ℓ, m, hℓ', hm', hn_eq⟩
  · rintro ⟨hn1, k, ℓ, m, hℓ, hm, hn_eq⟩
    refine ⟨isGaussWantzelNumber_iff_finset.mpr ⟨hn1, ?_⟩,
      k, ℓ, m, by interval_cases ℓ <;> simp, by interval_cases m <;> simp, hn_eq⟩
    interval_cases ℓ <;> interval_cases m
    · exact ⟨k, ∅, by simp, by simpa using hn_eq⟩
    · refine ⟨k, {5}, ?_, by simpa using hn_eq⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact Nat.isFermatPrime_five
    · refine ⟨k, {3}, ?_, by simpa using hn_eq⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact Nat.isFermatPrime_three
    · refine ⟨k, {3, 5}, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.isFermatPrime_three, Nat.isFermatPrime_five⟩
      · rw [Finset.prod_pair (by decide)]
        omega

/-- The set $\mathfrak{E}$ of Euclidean Gauss–Wantzel numbers is contained in the set
$\mathfrak{G}$ of Gauss–Wantzel numbers. -/
theorem euclideanGaussWantzelNumbers_subset_gaussWantzelNumbers :
    euclideanGaussWantzelNumbers ⊆ gaussWantzelNumbers :=
  fun _ hn ↦ hn.isGaussWantzelNumber

private lemma prime_dvd_of_isEuclideanGaussWantzelNumber {n p : ℕ}
    (hn : IsEuclideanGaussWantzelNumber n) (hp : p.Prime) (hdvd : p ∣ n) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  obtain ⟨_, k, ℓ, m, _, _, rfl⟩ := isEuclideanGaussWantzelNumber_iff.mp hn
  rcases hp.dvd_mul.mp hdvd with h23 | h5
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
  · exact Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h5)))

/-- Seventeen is not a Euclidean Gauss–Wantzel number. -/
theorem not_isEuclideanGaussWantzelNumber_seventeen : ¬ IsEuclideanGaussWantzelNumber 17 := by
  intro h
  have hp := prime_dvd_of_isEuclideanGaussWantzelNumber h (by norm_num) dvd_rfl
  omega

/-- Seven is not a Euclidean Gauss–Wantzel number. -/
theorem not_isEuclideanGaussWantzelNumber_seven : ¬ IsEuclideanGaussWantzelNumber 7 :=
  fun h ↦ not_isGaussWantzelNumber_seven h.isGaussWantzelNumber

/-- The Fermat prime $257$ is not a Euclidean Gauss–Wantzel number. -/
theorem not_isEuclideanGaussWantzelNumber_257 : ¬ IsEuclideanGaussWantzelNumber 257 := by
  intro h
  have hp := prime_dvd_of_isEuclideanGaussWantzelNumber h (by norm_num) dvd_rfl
  omega

/-- The Fermat prime $65537$ is not a Euclidean Gauss–Wantzel number. -/
theorem not_isEuclideanGaussWantzelNumber_65537 : ¬ IsEuclideanGaussWantzelNumber 65537 := by
  intro h
  have hp := prime_dvd_of_isEuclideanGaussWantzelNumber h (by norm_num) dvd_rfl
  omega

/-- The set $\mathfrak{E}$ of Euclidean Gauss–Wantzel numbers is a strict subset of the set
$\mathfrak{G}$ of Gauss–Wantzel numbers. -/
theorem euclideanGaussWantzelNumbers_ssubset_gaussWantzelNumbers :
    euclideanGaussWantzelNumbers ⊂ gaussWantzelNumbers :=
  ⟨euclideanGaussWantzelNumbers_subset_gaussWantzelNumbers,
    fun h ↦ not_isEuclideanGaussWantzelNumber_seventeen (h isGaussWantzelNumber_seventeen)⟩

/-- Multiplying a Euclidean Gauss–Wantzel number by $2$ yields a Euclidean Gauss–Wantzel
number. -/
theorem IsEuclideanGaussWantzelNumber.two_mul {n : ℕ} (hn : IsEuclideanGaussWantzelNumber n) :
    IsEuclideanGaussWantzelNumber (2 * n) := by
  obtain ⟨hn1, k, ℓ, m, hℓ, hm, rfl⟩ := isEuclideanGaussWantzelNumber_iff.mp hn
  refine isEuclideanGaussWantzelNumber_iff.mpr ⟨by omega, k + 1, ℓ, m, hℓ, hm, ?_⟩
  ring

/-- Multiplying a Euclidean Gauss–Wantzel number by any power $2^k$ yields a Euclidean
Gauss–Wantzel number. -/
theorem IsEuclideanGaussWantzelNumber.two_pow_mul {n : ℕ} (hn : IsEuclideanGaussWantzelNumber n)
    (k : ℕ) : IsEuclideanGaussWantzelNumber (2 ^ k * n) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.two_mul

/-- Every positive power $2^k$ ($k > 0$) is a Euclidean Gauss–Wantzel number. -/
theorem isEuclideanGaussWantzelNumber_two_pow {k : ℕ} (hk : 0 < k) :
    IsEuclideanGaussWantzelNumber (2 ^ k) :=
  isEuclideanGaussWantzelNumber_iff.mpr
    ⟨Nat.one_lt_two_pow hk.ne', k, 0, 0, by omega, by omega, by simp⟩

/-- The odd Euclidean Gauss–Wantzel numbers are precisely $3$, $5$, and $15$. -/
theorem odd_isEuclideanGaussWantzelNumber_iff {n : ℕ} :
    IsEuclideanGaussWantzelNumber n ∧ Odd n ↔ n ∈ ({3, 5, 15} : Set ℕ) := by
  constructor
  · rintro ⟨hn, hodd⟩
    obtain ⟨hn1, k, ℓ, m, hℓ, hm, rfl⟩ := isEuclideanGaussWantzelNumber_iff.mp hn
    have hk : k = 0 := by
      by_contra hk0
      have heven : Even (2 ^ k * 3 ^ ℓ * 5 ^ m) :=
        even_iff_two_dvd.mpr (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow_self 2 hk0) _) _)
      exact (Nat.not_even_iff_odd.mpr hodd) heven
    subst hk
    interval_cases ℓ <;> interval_cases m <;> simp at hn1 ⊢
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨isEuclideanGaussWantzelNumber_iff.mpr ⟨by norm_num, 0, 1, 0, by omega, by omega,
        by norm_num⟩, by decide⟩
    · exact ⟨isEuclideanGaussWantzelNumber_iff.mpr ⟨by norm_num, 0, 0, 1, by omega, by omega,
        by norm_num⟩, by decide⟩
    · exact ⟨isEuclideanGaussWantzelNumber_iff.mpr ⟨by norm_num, 0, 1, 1, by omega, by omega,
        by norm_num⟩, by decide⟩

/-- Every Euclidean Gauss–Wantzel number coprime to both $3$ and $5$ is a positive power of
$2$. -/
theorem isEuclideanGaussWantzelNumber_of_coprime_three_five {n : ℕ}
    (hn : IsEuclideanGaussWantzelNumber n) (h3 : Nat.Coprime n 3) (h5 : Nat.Coprime n 5) :
    ∃ k > 0, n = 2 ^ k := by
  obtain ⟨hn1, k, ℓ, m, hℓ, hm, hn_eq⟩ := isEuclideanGaussWantzelNumber_iff.mp hn
  have hℓ0 : ℓ = 0 := by
    interval_cases ℓ
    · rfl
    · exfalso
      have hdvd : 3 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_left 3 (2 ^ k)) (5 ^ m)
      have h1 : 3 ∣ 1 := h3 ▸ Nat.dvd_gcd hdvd dvd_rfl
      omega
  have hm0 : m = 0 := by
    interval_cases m
    · rfl
    · exfalso
      have hdvd : 5 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_left 5 (2 ^ k * 3 ^ ℓ)
      have h1 : 5 ∣ 1 := h5 ▸ Nat.dvd_gcd hdvd dvd_rfl
      omega
  subst hℓ0 hm0
  have hn_pow : n = 2 ^ k := by simpa using hn_eq
  have hk_pos : k > 0 := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    omega
  exact ⟨k, hk_pos, hn_pow⟩

/-- The Euclidean Gauss–Wantzel numbers less than or equal to $20$ are precisely the eleven
integers $2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20$. -/
theorem first_eleven_euclideanGaussWantzelNumbers :
    { n : ℕ | n ≤ 20 ∧ IsEuclideanGaussWantzelNumber n } =
      ({2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20} : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn20, hn⟩
    obtain ⟨hn1, k, ℓ, m, hℓ, hm, rfl⟩ := isEuclideanGaussWantzelNumber_iff.mp hn
    have hk : k < 5 := by
      by_contra hk5
      have h32 : 32 ≤ 2 ^ k := by
        calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos3 : 0 < 3 ^ ℓ := by positivity
      have hpos5 : 0 < 5 ^ m := by positivity
      have hle1 : 2 ^ k ≤ 2 ^ k * 3 ^ ℓ := Nat.le_mul_of_pos_right _ hpos3
      have hle2 : 2 ^ k * 3 ^ ℓ ≤ 2 ^ k * 3 ^ ℓ * 5 ^ m := Nat.le_mul_of_pos_right _ hpos5
      omega
    interval_cases k <;> interval_cases ℓ <;> interval_cases m <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 1, 0, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 0, 1, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 2, 0, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 0, 0, 1, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 1, 1, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 3, 0, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 1, 0, 1, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 2, 1, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 0, 1, 1, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 4, 0, 0, by omega, by omega, by norm_num⟩⟩
    · exact ⟨by norm_num, isEuclideanGaussWantzelNumber_iff.mpr
        ⟨by norm_num, 2, 0, 1, by omega, by omega, by norm_num⟩⟩

/-- Seventeen is the smallest Gauss–Wantzel number that is not a Euclidean Gauss–Wantzel
number. -/
theorem smallest_non_euclidean_gaussWantzelNumber :
    17 ∈ gaussWantzelNumbers \ euclideanGaussWantzelNumbers ∧
      ∀ n < 17, n ∈ gaussWantzelNumbers → n ∈ euclideanGaussWantzelNumbers := by
  refine ⟨⟨isGaussWantzelNumber_seventeen, not_isEuclideanGaussWantzelNumber_seventeen⟩, ?_⟩
  intro n hn17 hn
  rw [mem_gaussWantzelNumbers_iff] at hn
  rw [mem_euclideanGaussWantzelNumbers_iff]
  obtain ⟨hn1, k, S, hS, hn_eq⟩ := isGaussWantzelNumber_iff_finset.mp hn
  have hS_sub : ∀ p ∈ S, p = 3 ∨ p = 5 := by
    intro p hp
    have hdvd : p ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) (2 ^ k)
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact eq_three_or_five_of_isFermatPrime_lt_seventeen (hS p hp) (by omega)
  by_cases h3 : 3 ∈ S <;> by_cases h5 : 5 ∈ S
  · have hS_eq : S = {3, 5} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hS_sub p, by rintro (rfl | rfl) <;> assumption⟩
    subst hS_eq
    refine ⟨hn, k, 1, 1, by simp, by simp, ?_⟩
    rw [Finset.prod_pair (by decide)] at hn_eq
    omega
  · have hS_eq : S = {3} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hp ↦ (hS_sub p hp).resolve_right (fun hp5 ↦ h5 (hp5 ▸ hp)),
        fun hp ↦ hp ▸ h3⟩
    subst hS_eq
    exact ⟨hn, k, 1, 0, by simp, by simp, by simpa using hn_eq⟩
  · have hS_eq : S = {5} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hp ↦ (hS_sub p hp).resolve_left (fun hp3 ↦ h3 (hp3 ▸ hp)),
        fun hp ↦ hp ▸ h5⟩
    subst hS_eq
    exact ⟨hn, k, 0, 1, by simp, by simp, by simpa using hn_eq⟩
  · have hS_eq : S = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      rcases hS_sub p hp with rfl | rfl
      · exact h3 hp
      · exact h5 hp
    subst hS_eq
    exact ⟨hn, k, 0, 0, by simp, by simp, by simpa using hn_eq⟩

end Papers.arxiv_2409_04119
