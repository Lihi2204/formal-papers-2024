module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "Carmichael numbers and
   least common multiples of $p-1$", arXiv:2409.16397 (v2), https://arxiv.org/abs/2409.16397.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.CarmichaelNumber
public import PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions for Carmichael Numbers with Bounded $\gcd(p - 1)$

This module defines the arithmetic invariants, counting functions, and sieve/construction sets
from Thomas Wright, *Carmichael numbers and least common multiples of $p-1$* (`arXiv:2409.16397v2`,
Sections 1--7):

- `carmichaelPrimeSubOneGcd`: the invariant $K(n) = \gcd\{p - 1 : p \mid n,\ p \text{ prime}\}$.
- `carmichaelCount` and `carmichaelCountWithGcd`: the Carmichael counting function $C(X)$ and
  the restricted counting function $C_\nu(X)$ of Carmichael numbers $n \le X$ with $K(n) = \nu$.
- `korselt_criterion`: Korselt's necessary and sufficient criterion for Carmichael numbers
  (Section 2).
- `primeIntervalProd` ($J$), `smoothPrimeSet` ($\mathcal{R}_j$), and `smoothBaseCard`:
  the smooth-shifted prime sets from Section 3.
- `arithProgPrimeSet` ($\mathcal{P}_k^{(i)}$): the arithmetic-progression prime sets from
  Sections 5--6.
- `carmichaelFactorSet` ($F_i(z, Y)$) and `targetBoundX` ($X(z)$): the Carmichael factor sets
  and parameter scale from Section 7.
- Concrete small Carmichael evaluations (`carmichaelPrimeSubOneGcd_561`,
  `carmichaelPrimeSubOneGcd_1105`, `carmichaelPrimeSubOneGcd_1729`) witnessing joint
  inhabitation of `Nat.IsCarmichael n ∧ carmichaelPrimeSubOneGcd n = ν` for positive even $\nu$.

## Main declarations

- `Papers.arxiv_2409_16397.carmichaelPrimeSubOneGcd`
- `Papers.arxiv_2409_16397.carmichaelCount`
- `Papers.arxiv_2409_16397.carmichaelCountWithGcd`
- `Papers.arxiv_2409_16397.korselt_criterion`
- `Papers.arxiv_2409_16397.primeIntervalProd`
- `Papers.arxiv_2409_16397.smoothPrimeSet`
- `Papers.arxiv_2409_16397.smoothBaseCard`
- `Papers.arxiv_2409_16397.arithProgPrimeSet`
- `Papers.arxiv_2409_16397.carmichaelFactorSet`
- `Papers.arxiv_2409_16397.targetBoundX`

## Source correspondence

- `main.tex`, Abstract & Section 1 (lines 30, 53, 83):
  `carmichaelPrimeSubOneGcd`, `carmichaelCount`, `carmichaelCountWithGcd`.
- `main.tex`, Section 2 (`\begin{Ko}`, Korselt's Criterion):
  `korselt_criterion`.
- `main.tex`, Section 3 (lines 133, 138, 161):
  `primeIntervalProd`, `smoothPrimeSet`, `smoothBaseCard`.
- `main.tex`, Sections 5--6 (lines 206, 264):
  `arithProgPrimeSet`.
- `main.tex`, Section 7 (lines 337--342, 385):
  `carmichaelFactorSet`, `targetBoundX`.

## Formalization Notes

- Note on paper title vs. body: the paper title reads *least common multiples of $p-1$*, whereas
  the abstract, introduction, Lemma `\ref{K=nu}`, and Section 7 uniformly define and prove
  $K = \mathrm{GCD}[p_1 - 1, \dots, p_m - 1] = \nu$. We formalize the mathematical invariant
  $K = \gcd_{p \mid n}(p - 1)$ as defined throughout the text.
-/

@[expose] public section

namespace Papers.arxiv_2409_16397

/-! ### 1. The invariant $K(n) = \gcd_{p \mid n} (p - 1)$ and counting functions $C(X), C_\nu(X)$ -/

/-- For a natural number $n$ with prime factors $p_1, \dots, p_m$, the greatest common divisor
$K(n) = \gcd(p_1 - 1, \dots, p_m - 1)$. -/
def carmichaelPrimeSubOneGcd (n : ℕ) : ℕ :=
  n.primeFactors.gcd (fun p ↦ p - 1)

/-- Definitional unfolding of `carmichaelPrimeSubOneGcd`. -/
theorem carmichaelPrimeSubOneGcd_def (n : ℕ) :
    carmichaelPrimeSubOneGcd n = n.primeFactors.gcd (fun p ↦ p - 1) := rfl

/-- For every prime $p \mid n$ ($n \neq 0$), $K(n)$ divides $p - 1$. -/
theorem carmichaelPrimeSubOneGcd_dvd_sub_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ∣ n) : carmichaelPrimeSubOneGcd n ∣ p - 1 :=
  Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

/-- Every common divisor $d$ of $p - 1$ over all primes $p \mid n$ divides $K(n)$. -/
theorem dvd_carmichaelPrimeSubOneGcd {n d : ℕ}
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → d ∣ p - 1) :
    d ∣ carmichaelPrimeSubOneGcd n := by
  refine Finset.dvd_gcd fun p hp ↦ ?_
  rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hpn, _⟩
  exact hd p hp_prime hpn

/-- For coprime natural numbers $n_1, n_2$, $K(n_1 n_2) = \gcd(K(n_1), K(n_2))$. -/
theorem carmichaelPrimeSubOneGcd_mul_of_coprime {n₁ n₂ : ℕ}
    (hcop : Nat.Coprime n₁ n₂) :
    carmichaelPrimeSubOneGcd (n₁ * n₂) =
      Nat.gcd (carmichaelPrimeSubOneGcd n₁) (carmichaelPrimeSubOneGcd n₂) := by
  simp only [carmichaelPrimeSubOneGcd, Nat.Coprime.primeFactors_mul hcop, Finset.gcd_union]
  rfl

/-- If every prime factor of $n_1$ belongs to a prime set $S_1$, every prime factor of $n_2$
belongs to a prime set $S_2$, $n_1 > 1$, $n_2 > 1$, and $\gcd(p_1 - 1, p_2 - 1) = \nu$ for all
$p_1 \in S_1$ and $p_2 \in S_2$, then $K(n_1 n_2) = \nu$. -/
theorem carmichaelPrimeSubOneGcd_mul_eq_of_pairwise_gcd {n₁ n₂ ν : ℕ} {S₁ S₂ : Finset ℕ}
    (hn₁ : 1 < n₁) (hn₂ : 1 < n₂) (hcop : Nat.Coprime n₁ n₂)
    (hS₁ : ∀ p ∈ n₁.primeFactors, p ∈ S₁)
    (hS₂ : ∀ p ∈ n₂.primeFactors, p ∈ S₂)
    (hgcd : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, Nat.gcd (p₁ - 1) (p₂ - 1) = ν) :
    carmichaelPrimeSubOneGcd (n₁ * n₂) = ν := by
  rw [carmichaelPrimeSubOneGcd_mul_of_coprime hcop]
  obtain ⟨p₁, hp₁⟩ := Nat.exists_prime_and_dvd (by omega : n₁ ≠ 1)
  obtain ⟨p₂, hp₂⟩ := Nat.exists_prime_and_dvd (by omega : n₂ ≠ 1)
  have hp₁_mem : p₁ ∈ n₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁.1, hp₁.2, by omega⟩
  have hp₂_mem : p₂ ∈ n₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₂.1, hp₂.2, by omega⟩
  refine Nat.dvd_antisymm ?_ ?_
  · have hdvd1 : Nat.gcd (carmichaelPrimeSubOneGcd n₁) (carmichaelPrimeSubOneGcd n₂) ∣
        p₁ - 1 :=
      (Nat.gcd_dvd_left _ _).trans
        (carmichaelPrimeSubOneGcd_dvd_sub_one (by omega) hp₁.1 hp₁.2)
    have hdvd2 : Nat.gcd (carmichaelPrimeSubOneGcd n₁) (carmichaelPrimeSubOneGcd n₂) ∣
        p₂ - 1 :=
      (Nat.gcd_dvd_right _ _).trans
        (carmichaelPrimeSubOneGcd_dvd_sub_one (by omega) hp₂.1 hp₂.2)
    have hdvd_g : Nat.gcd (carmichaelPrimeSubOneGcd n₁) (carmichaelPrimeSubOneGcd n₂) ∣
        Nat.gcd (p₁ - 1) (p₂ - 1) := Nat.dvd_gcd hdvd1 hdvd2
    rwa [hgcd p₁ (hS₁ p₁ hp₁_mem) p₂ (hS₂ p₂ hp₂_mem)] at hdvd_g
  · refine Nat.dvd_gcd ?_ ?_
    · refine dvd_carmichaelPrimeSubOneGcd fun q hq hqn ↦ ?_
      have hq_mem : q ∈ n₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
      have hq_gcd := hgcd q (hS₁ q hq_mem) p₂ (hS₂ p₂ hp₂_mem)
      rw [← hq_gcd]
      exact Nat.gcd_dvd_left _ _
    · refine dvd_carmichaelPrimeSubOneGcd fun q hq hqn ↦ ?_
      have hq_mem : q ∈ n₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
      have hq_gcd := hgcd p₁ (hS₁ p₁ hp₁_mem) q (hS₂ q hq_mem)
      rw [← hq_gcd]
      exact Nat.gcd_dvd_right _ _

/-- The number $C(X)$ of Carmichael numbers $n \le X$. -/
noncomputable def carmichaelCount (X : ℝ) : ℕ :=
  {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael}.ncard

/-- Definitional unfolding of `carmichaelCount`. -/
theorem carmichaelCount_def (X : ℝ) :
    carmichaelCount X = {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael}.ncard := rfl

/-- The number $C_\nu(X)$ of Carmichael numbers $n \le X$ satisfying $K(n) = \nu$. -/
noncomputable def carmichaelCountWithGcd (ν : ℕ) (X : ℝ) : ℕ :=
  {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν}.ncard

/-- Definitional unfolding of `carmichaelCountWithGcd`. -/
theorem carmichaelCountWithGcd_def (ν : ℕ) (X : ℝ) :
    carmichaelCountWithGcd ν X =
      {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν}.ncard := rfl

private lemma finite_carmichaelWithGcd_le (ν : ℕ) (X : ℝ) :
    {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν}.Finite := by
  by_cases hX : 0 ≤ X
  · refine (Finset.Iic ⌊X⌋₊).finite_toSet.subset fun n hn ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Iic]
    exact (Nat.le_floor_iff hX).mpr hn.1
  · push Not at hX
    have hemp : {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    rw [hemp]
    exact Set.finite_empty

/-- Monotonicity of $C_\nu(X)$ in $X$. -/
theorem carmichaelCountWithGcd_mono (ν : ℕ) {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    carmichaelCountWithGcd ν X₁ ≤ carmichaelCountWithGcd ν X₂ := by
  refine Set.ncard_le_ncard (fun n hn ↦ ⟨hn.1.trans hX, hn.2⟩) (finite_carmichaelWithGcd_le ν X₂)

/-- Lower bound on $C_\nu(X)$ from any finite set $S$ of Carmichael numbers $n \le X$ with
$K(n) = \nu$. -/
theorem card_le_carmichaelCountWithGcd {ν : ℕ} {X : ℝ} {S : Finset ℕ}
    (hS : ∀ n ∈ S, (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν) :
    S.card ≤ carmichaelCountWithGcd ν X := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun n hn ↦ hS n hn) (finite_carmichaelWithGcd_le ν X)

/-! ### 2. Korselt's Criterion and small Carmichael witnesses -/

/-- **Korselt's Criterion (1899)**: a positive integer $n$ is a Carmichael number if and only if
$n > 2$ is composite, squarefree, and $p - 1 \mid n - 1$ for every prime $p \mid n$. -/
theorem korselt_criterion (n : ℕ) :
    n.IsCarmichael ↔
      2 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 :=
  Nat.isCarmichael_iff_korselt

/-- For any prime $p$, $K(p) = p - 1$. -/
@[simp]
theorem carmichaelPrimeSubOneGcd_of_prime {p : ℕ} (hp : p.Prime) :
    carmichaelPrimeSubOneGcd p = p - 1 := by
  simp [carmichaelPrimeSubOneGcd, hp.primeFactors]

private lemma carmichaelPrimeSubOneGcd_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpqr : Nat.Coprime p (q * r)) (hqr : Nat.Coprime q r) :
    carmichaelPrimeSubOneGcd (p * (q * r)) = Nat.gcd (p - 1) (Nat.gcd (q - 1) (r - 1)) := by
  rw [carmichaelPrimeSubOneGcd_mul_of_coprime hpqr,
    carmichaelPrimeSubOneGcd_mul_of_coprime hqr,
    carmichaelPrimeSubOneGcd_of_prime hp,
    carmichaelPrimeSubOneGcd_of_prime hq,
    carmichaelPrimeSubOneGcd_of_prime hr]

/-- Witness for $K(561) = 2$: $561 = 3 \cdot 11 \cdot 17$ is a Carmichael number with
$\gcd(2, 10, 16) = 2$. -/
theorem carmichaelPrimeSubOneGcd_561 :
    Nat.IsCarmichael 561 ∧ carmichaelPrimeSubOneGcd 561 = 2 := by
  refine ⟨Nat.isCarmichael_561, ?_⟩
  rw [show (561 : ℕ) = 3 * (11 * 17) by decide,
    carmichaelPrimeSubOneGcd_three_primes (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  decide

/-- Witness for $K(1105) = 4$: $1105 = 5 \cdot 13 \cdot 17$ is a Carmichael number with
$\gcd(4, 12, 16) = 4$. -/
theorem carmichaelPrimeSubOneGcd_1105 :
    Nat.IsCarmichael 1105 ∧ carmichaelPrimeSubOneGcd 1105 = 4 := by
  refine ⟨Nat.isCarmichael_1105, ?_⟩
  rw [show (1105 : ℕ) = 5 * (13 * 17) by decide,
    carmichaelPrimeSubOneGcd_three_primes (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  decide

/-- Witness for $K(1729) = 6$: $1729 = 7 \cdot 13 \cdot 19$ is a Carmichael number with
$\gcd(6, 12, 18) = 6$. -/
theorem carmichaelPrimeSubOneGcd_1729 :
    Nat.IsCarmichael 1729 ∧ carmichaelPrimeSubOneGcd 1729 = 6 := by
  refine ⟨?_, ?_⟩
  · rw [korselt_criterion]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [show (1729 : ℕ) = 7 * (13 * 19) by decide]
      exact Nat.not_prime_mul (by decide) (by decide)
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hdvd : p ∣ 7 * (13 * 19) := (dvd_mul_left p p).trans hp2
      rcases hp.dvd_mul.mp hdvd with h7 | h13_19
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7] at hp2; revert hp2; decide
      · rcases hp.dvd_mul.mp h13_19 with h13 | h19
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13] at hp2; revert hp2; decide
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19] at hp2; revert hp2; decide
    · intro p hp hdvd
      rw [show (1729 : ℕ) = 7 * (13 * 19) by decide] at hdvd
      rcases hp.dvd_mul.mp hdvd with h7 | h13_19
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7]; decide
      · rcases hp.dvd_mul.mp h13_19 with h13 | h19
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13]; decide
        · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19]; decide
  · rw [show (1729 : ℕ) = 7 * (13 * 19) by decide,
      carmichaelPrimeSubOneGcd_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    decide

/-! ### 3. Construction sets $J$, $\mathcal{R}_j$, $\mathcal{Q}_i$, $\mathcal{P}_k^{(i)}$,
and $F_i(z, Y)$ -/

/-- The product $J(z) = \prod_{z/2 \le r \le z,\ r \text{ prime}} r$ of all primes in
$[\lceil z / 2 \rceil, z]$ (for $z \in \mathbb{N}$). -/
def primeIntervalProd (z : ℕ) : ℕ :=
  ∏ r ∈ (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime, r

/-- Definitional unfolding of `primeIntervalProd`. -/
theorem primeIntervalProd_def (z : ℕ) :
    primeIntervalProd z = ∏ r ∈ (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime, r := rfl

/-- The set $\mathcal{R}_j(z)$ of primes $q = g j + 1 \le (z^{\log z}) j + 1$ where $g \mid J(z)$
has $\omega(g) = \lfloor \log z \rfloor$ distinct prime factors. -/
noncomputable def smoothPrimeSet (z j : ℕ) : Finset ℕ :=
  ((primeIntervalProd z).divisors.filter fun g ↦ g.primeFactors.card = ⌊Real.log z⌋₊).image
    (fun g ↦ g * j + 1) |>.filter Nat.Prime

/-- Membership characterization for `smoothPrimeSet`. -/
theorem mem_smoothPrimeSet_iff {z j q : ℕ} :
    q ∈ smoothPrimeSet z j ↔
      q.Prime ∧ ∃ g : ℕ, g ∣ primeIntervalProd z ∧
        g.primeFactors.card = ⌊Real.log z⌋₊ ∧ g * j + 1 = q := by
  simp only [smoothPrimeSet, Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  refine ⟨fun ⟨⟨g, ⟨⟨hg_dvd, _⟩, hg_card⟩, hg_eq⟩, hq⟩ ↦ ⟨hq, g, hg_dvd, hg_card, hg_eq⟩, ?_⟩
  rintro ⟨hq, g, hg_dvd, hg_card, hg_eq⟩
  have hJ_ne : primeIntervalProd z ≠ 0 := by
    unfold primeIntervalProd
    exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ (Finset.mem_filter.mp hr).2.ne_zero
  exact ⟨⟨g, ⟨⟨hg_dvd, hJ_ne⟩, hg_card⟩, hg_eq⟩, hq⟩

/-- The target cardinality $\lceil (z / (16 \log^2 z))^{\log z} \rceil$ of each prime subset
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}$. -/
noncomputable def smoothBaseCard (z : ℕ) : ℕ :=
  ⌈((z : ℝ) / (16 * (Real.log z) ^ 2)) ^ Real.log z⌉₊

/-- Definitional unfolding of `smoothBaseCard`. -/
theorem smoothBaseCard_def (z : ℕ) :
    smoothBaseCard z = ⌈((z : ℝ) / (16 * (Real.log z) ^ 2)) ^ Real.log z⌉₊ := rfl

/-- The prime set $\mathcal{P}_k^{(i)}(z)$ consisting of primes $p = d k \nu + 1$ with
$d \mid L_i$, $\omega(d) = z$, and $\gcd(k, \nu L_1 L_2) = 1$. -/
def arithProgPrimeSet (ν L₁ L₂ Lᵢ z k : ℕ) : Finset ℕ :=
  if Nat.Coprime k (ν * L₁ * L₂) then
    (Lᵢ.divisors.filter fun d ↦ d.primeFactors.card = z).image
      (fun d ↦ d * k * ν + 1) |>.filter Nat.Prime
  else
    ∅

/-- Membership characterization for `arithProgPrimeSet`. -/
theorem mem_arithProgPrimeSet_iff {ν L₁ L₂ Lᵢ z k p : ℕ} (hLi : Lᵢ ≠ 0) :
    p ∈ arithProgPrimeSet ν L₁ L₂ Lᵢ z k ↔
      p.Prime ∧ Nat.Coprime k (ν * L₁ * L₂) ∧
        ∃ d : ℕ, d ∣ Lᵢ ∧ d.primeFactors.card = z ∧ d * k * ν + 1 = p := by
  unfold arithProgPrimeSet
  split_ifs with hcop
  · simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
    refine ⟨fun ⟨⟨d, ⟨⟨hd_dvd, _⟩, hd_card⟩, hd_eq⟩, hp⟩ ↦
      ⟨hp, hcop, d, hd_dvd, hd_card, hd_eq⟩, ?_⟩
    rintro ⟨hp, _, d, hd_dvd, hd_card, hd_eq⟩
    exact ⟨⟨d, ⟨⟨hd_dvd, hLi⟩, hd_card⟩, hd_eq⟩, hp⟩
  · simp [hcop]

/-- The set $F_i(z, Y)$ of squarefree products $n_i \le Y$ of primes in $\mathcal{P}_{k_i}^{(i)}$
(with $n_i > 1$) satisfying $n_i \equiv 1 \pmod{L_1 L_2 k_1 k_2 \nu}$. -/
def carmichaelFactorSet (ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y : ℕ) : Finset ℕ :=
  ((arithProgPrimeSet ν L₁ L₂ Lᵢ z kᵢ).powerset.filter fun S ↦
    S.Nonempty ∧ (∏ p ∈ S, p) ≤ Y ∧
      (∏ p ∈ S, p) ≡ 1 [MOD L₁ * L₂ * k₁ * k₂ * ν]).image (fun S ↦ ∏ p ∈ S, p)

/-- Definitional unfolding of `carmichaelFactorSet`. -/
theorem carmichaelFactorSet_def (ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y : ℕ) :
    carmichaelFactorSet ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y =
      ((arithProgPrimeSet ν L₁ L₂ Lᵢ z kᵢ).powerset.filter fun S ↦
        S.Nonempty ∧ (∏ p ∈ S, p) ≤ Y ∧
          (∏ p ∈ S, p) ≡ 1 [MOD L₁ * L₂ * k₁ * k₂ * ν]).image (fun S ↦ ∏ p ∈ S, p) := rfl

/-- Membership characterization for `carmichaelFactorSet`. -/
theorem mem_carmichaelFactorSet_iff {ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y n : ℕ} :
    n ∈ carmichaelFactorSet ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y ↔
      ∃ S : Finset ℕ, S ⊆ arithProgPrimeSet ν L₁ L₂ Lᵢ z kᵢ ∧
        S.Nonempty ∧ (∏ p ∈ S, p) ≤ Y ∧
        (∏ p ∈ S, p) ≡ 1 [MOD L₁ * L₂ * k₁ * k₂ * ν] ∧
        ∏ p ∈ S, p = n := by
  simp only [carmichaelFactorSet, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨S, ⟨hS, hne, hY, hmod⟩, hprod⟩ ↦ ⟨S, hS, hne, hY, hmod, hprod⟩, ?_⟩
  rintro ⟨S, hS, hne, hY, hmod, hprod⟩
  exact ⟨S, ⟨hS, hne, hY, hmod⟩, hprod⟩

/-- The benchmark parameter scale
$X(z) = z^{2 z^{z+1} (\log z + 2 A \frac{\log\log z}{\log z})}$. -/
noncomputable def targetBoundX (A : ℝ) (z : ℕ) : ℝ :=
  (z : ℝ) ^ ((2 : ℝ) * (z : ℝ) ^ (z + 1) *
    (Real.log z + 2 * A * Real.log (Real.log z) / Real.log z))

/-- Definitional unfolding of `targetBoundX`. -/
theorem targetBoundX_def (A : ℝ) (z : ℕ) :
    targetBoundX A z =
      (z : ℝ) ^ ((2 : ℝ) * (z : ℝ) ^ (z + 1) *
        (Real.log z + 2 * A * Real.log (Real.log z) / Real.log z)) := rfl

end Papers.arxiv_2409_16397
