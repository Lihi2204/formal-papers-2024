module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "Carmichael numbers and
   least common multiples of $p-1$", arXiv:2409.16397 (v1), https://arxiv.org/abs/2409.16397.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2409_16397.Defs

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ExplicitPrimeBounds.Rosser1941
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Squarefree

/-!
# Smooth-Shifted Prime Construction of the Auxiliary Moduli $L_1, L_2$

This module formalizes Sections 3 and 4 of Thomas Wright, *Carmichael numbers and least common
multiples of $p-1$* (`arXiv:2409.16397v1`, lines 128--202):

- **Section 3 (Constructing $L_i$)**:
  - Size bounds on divisors $g \mid J(z)$ with $\omega(g) = \lfloor \log z \rfloor$:
    $g \le z^{\log z}$ and $(\log g)^A \le (\log z)^{2A}$ (`dvd_primeIntervalProd_le_rpow_log`,
    `rpow_log_le_rpow_two_mul`, `dvd_primeIntervalProd_log_rpow_le`, eq. `(\ref{gbound})`).
  - Pairwise disjointness of the prime sets $\mathcal{R}_j(z)$ for $1 \le j < z / 2$
    (`smoothPrimeSet_disjoint`, `smoothPrimeSet_pairwiseDisjoint`).
  - The binomial lower bound $\binom{n}{k} \ge (n / k)^k$ (`div_pow_le_choose`,
    eq. `(\ref{combid})`) and two-sided prime-interval bounds for primes in
    $[\lceil z / 2 \rceil, z]$ via Rosser's 1941 estimates (`primeInterval_card_lower_bound`,
    `primeInterval_card_upper_bound`).
  - Pigeonhole existence of $j_0 \le (\log z)^{2A}$ and two disjoint subsets
    $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ of cardinality
    $\lceil (z / (16 \log^2 z))^{\log z} \rceil$ under Heath-Brown's conjecture
    (`exists_smoothPrimeSubsets`).
- **Section 4 (The sizes of $q$, $L_i$, and $\lambda(L_i)$)**:
  - Upper and lower bounds $(z / 6)^{\log z} \le q \le 2 z^{\log z} (\log z)^{2A}$ for
    $q \in \mathcal{Q}_i$ (`mem_smoothPrimeSubset_bounds`, Lemma `\ref{qbound}`).
  - Upper bounds on $L_i = \prod_{q \in \mathcal{Q}_i} q$ and $\log L_i \le z^{\frac{3}{2} \log z}$
    (`smoothModulus_le`, `log_smoothModulus_le`, Lemma `\ref{Lbound}` and eq. `(\ref{logL})`).
  - Divisibility $\lambda(L_1 L_2) \mid J(z) j_0$ and the upper bound
    $\lambda(L_1 L_2) \le e^{\frac{4}{5} z}$ (`carmichael_smoothModulus_mul_dvd`,
    `carmichael_smoothModulus_mul_le`, Lemma `\ref{lambdaL}`).

## Main declarations

- `Papers.arxiv_2409_16397.dvd_primeIntervalProd_le_rpow_log`
- `Papers.arxiv_2409_16397.rpow_log_le_rpow_two_mul`
- `Papers.arxiv_2409_16397.dvd_primeIntervalProd_log_rpow_le`
- `Papers.arxiv_2409_16397.smoothPrimeSet_disjoint`
- `Papers.arxiv_2409_16397.smoothPrimeSet_pairwiseDisjoint`
- `Papers.arxiv_2409_16397.div_pow_le_choose`
- `Papers.arxiv_2409_16397.primeInterval_card_lower_bound`
- `Papers.arxiv_2409_16397.primeInterval_card_upper_bound`
- `Papers.arxiv_2409_16397.exists_smoothPrimeSubsets`
- `Papers.arxiv_2409_16397.mem_smoothPrimeSubset_bounds`
- `Papers.arxiv_2409_16397.smoothModulus_le`
- `Papers.arxiv_2409_16397.log_smoothModulus_le`
- `Papers.arxiv_2409_16397.carmichael_smoothModulus_mul_dvd`
- `Papers.arxiv_2409_16397.carmichael_smoothModulus_mul_le`

## Source correspondence

- `main.tex`, Section 3 (lines 128--165, eqs. `(\ref{gbound})`,
  `(\ref{combid})`): `dvd_primeIntervalProd_le_rpow_log`, `rpow_log_le_rpow_two_mul`,
  `dvd_primeIntervalProd_log_rpow_le`, `smoothPrimeSet_disjoint`,
  `smoothPrimeSet_pairwiseDisjoint`, `div_pow_le_choose`, `primeInterval_card_lower_bound`,
  `exists_smoothPrimeSubsets`.
- `main.tex`, Section 4 (lines 166--202, Lemmas `\ref{qbound}`,
  `\ref{Lbound}`, `\ref{lambdaL}`, eq. `(\ref{logL})`): `mem_smoothPrimeSubset_bounds`,
  `smoothModulus_le`, `log_smoothModulus_le`, `primeInterval_card_upper_bound`,
  `carmichael_smoothModulus_mul_dvd`, `carmichael_smoothModulus_mul_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16397

/-! ### 1. Divisors of $J(z)$ and Eq. `(\ref{gbound})` -/

/-- Positivity of $J(z) = \prod_{\lceil z / 2 \rceil \le r \le z,\, r \text{ prime}} r$. -/
theorem primeIntervalProd_pos (z : ℕ) : 0 < primeIntervalProd z := by
  rw [primeIntervalProd_def]
  exact Finset.prod_pos fun r hr ↦ (Finset.mem_filter.mp hr).2.pos

/-- Non-vanishing of $J(z)$. -/
theorem primeIntervalProd_ne_zero (z : ℕ) : primeIntervalProd z ≠ 0 :=
  (primeIntervalProd_pos z).ne'

/-- $J(z)$ is squarefree, being a product of distinct primes. -/
theorem squarefree_primeIntervalProd (z : ℕ) : Squarefree (primeIntervalProd z) := by
  rw [primeIntervalProd_def]
  set S := (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hpf : (∏ r ∈ S, r).primeFactors = S := Nat.primeFactors_prod hS
  rw [← hpf]
  exact Nat.squarefree_prod_primeFactors _

/-- Every prime factor $r$ of a divisor $g \mid J(z)$ is a prime in $[\lceil z / 2 \rceil, z]$. -/
theorem mem_primeFactors_dvd_primeIntervalProd {z g r : ℕ}
    (hg : g ∣ primeIntervalProd z) (hr : r ∈ g.primeFactors) :
    r.Prime ∧ (z + 1) / 2 ≤ r ∧ r ≤ z := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ primeIntervalProd z := (Nat.dvd_of_mem_primeFactors hr).trans hg
  rw [primeIntervalProd_def] at hrdvd
  obtain ⟨p, hp, hrp_dvd⟩ := hrp.prime.dvd_finsetProd_iff _ |>.mp hrdvd
  obtain ⟨hp_icc, hp_prime⟩ := Finset.mem_filter.mp hp
  have heq : r = p := ((hp_prime.dvd_iff_eq hrp.ne_one).mp hrp_dvd).symm
  subst heq
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hp_icc
  exact ⟨hrp, hlo, hhi⟩

/-- Any divisor $g \mid J(z)$ equals the product of its prime factors. -/
theorem prod_primeFactors_of_dvd_primeIntervalProd {z g : ℕ}
    (hg : g ∣ primeIntervalProd z) :
    ∏ r ∈ g.primeFactors, r = g :=
  Nat.prod_primeFactors_of_squarefree ((squarefree_primeIntervalProd z).squarefree_of_dvd hg)

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : (1 : ℝ) < Real.log (z : ℝ) := by
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  exact hlog3.trans_le (Real.log_le_log (by norm_num) hz3)

private lemma le_three_rpow_log {z : ℕ} (hz : 3 ≤ z) :
    (z : ℝ) ≤ (3 : ℝ) ^ Real.log (z : ℝ) := by
  have hlog1 : (1 : ℝ) < Real.log (z : ℝ) := one_lt_log_of_three_le hz
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  calc (z : ℝ) = Real.exp (Real.log (z : ℝ)) := (Real.exp_log hz_pos).symm
    _ ≤ Real.exp (Real.log 3 * Real.log (z : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = (3 : ℝ) ^ Real.log (z : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num)]

/-- For $z \ge 3$ and any divisor $g \mid J(z)$ with $\omega(g) = \lfloor \log z \rfloor$,
we have $g \le z^{\log z}$. -/
theorem dvd_primeIntervalProd_le_rpow_log {z g : ℕ} (hz : 3 ≤ z)
    (hg_dvd : g ∣ primeIntervalProd z) (hg_card : g.primeFactors.card = ⌊Real.log z⌋₊) :
    (g : ℝ) ≤ (z : ℝ) ^ Real.log (z : ℝ) := by
  have hprod : g ≤ z ^ ⌊Real.log z⌋₊ := by
    calc g = ∏ r ∈ g.primeFactors, r := (prod_primeFactors_of_dvd_primeIntervalProd hg_dvd).symm
      _ ≤ ∏ _r ∈ g.primeFactors, z :=
          Finset.prod_le_prod fun r hr ↦ (mem_primeFactors_dvd_primeIntervalProd hg_dvd hr).2.2
      _ = z ^ g.primeFactors.card := by simp
      _ = z ^ ⌊Real.log z⌋₊ := by rw [hg_card]
  have hcast : (g : ℝ) ≤ (z : ℝ) ^ (⌊Real.log z⌋₊ : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hprod
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz1
  exact hcast.trans (Real.rpow_le_rpow_of_exponent_le hz1 (Nat.floor_le hlog_nn))

/-- If $z \ge 3$, $g \ge 1$, $g \le z^{\log z}$, and $A \ge 2$, then
$(\log g)^A \le (\log z)^{2A}$. -/
theorem rpow_log_le_rpow_two_mul {z g : ℕ} {A : ℝ} (hz : 3 ≤ z)
    (hg_pos : 1 ≤ g) (hg_le : (g : ℝ) ≤ (z : ℝ) ^ Real.log (z : ℝ)) (hA : 2 ≤ A) :
    (Real.log (g : ℝ)) ^ A ≤ (Real.log (z : ℝ)) ^ (2 * A) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz1
  have hlog_le : Real.log (g : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 : ℝ) := by
    calc Real.log (g : ℝ) ≤ Real.log ((z : ℝ) ^ Real.log (z : ℝ)) :=
          Real.log_le_log hg_posR hg_le
      _ = Real.log (z : ℝ) * Real.log (z : ℝ) := Real.log_rpow hz_pos _
      _ = (Real.log (z : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  calc (Real.log (g : ℝ)) ^ A ≤ ((Real.log (z : ℝ)) ^ (2 : ℝ)) ^ A :=
        Real.rpow_le_rpow (Real.log_nonneg hg1) hlog_le (by linarith)
    _ = (Real.log (z : ℝ)) ^ (2 * A) := by
        rw [← Real.rpow_mul hlog_nn]

/-- For $z \ge 3$, $A \ge 2$, and any divisor $g \mid J(z)$ with
$\omega(g) = \lfloor \log z \rfloor$, we have $(\log g)^A \le (\log z)^{2A}$. -/
theorem dvd_primeIntervalProd_log_rpow_le {z g : ℕ} {A : ℝ} (hz : 3 ≤ z)
    (hg_dvd : g ∣ primeIntervalProd z) (hg_card : g.primeFactors.card = ⌊Real.log z⌋₊)
    (hA : 2 ≤ A) :
    (Real.log (g : ℝ)) ^ A ≤ (Real.log (z : ℝ)) ^ (2 * A) := by
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (primeIntervalProd_pos z)
  exact rpow_log_le_rpow_two_mul hz hg_pos
    (dvd_primeIntervalProd_le_rpow_log hz hg_dvd hg_card) hA

/-! ### 2. Pairwise Disjointness of $\mathcal{R}_j(z)$ -/

/-- For distinct $j_1, j_2$ with $1 \le j_1, j_2 < z / 2$, the prime sets
$\mathcal{R}_{j_1}(z)$ and $\mathcal{R}_{j_2}(z)$ are disjoint. -/
theorem smoothPrimeSet_disjoint {z j₁ j₂ : ℕ}
    (hj₁_pos : 1 ≤ j₁) (hj₂_pos : 1 ≤ j₂)
    (hj₁_lt : (j₁ : ℝ) < (z : ℝ) / 2) (hj₂_lt : (j₂ : ℝ) < (z : ℝ) / 2)
    (hne : j₁ ≠ j₂) :
    Disjoint (smoothPrimeSet z j₁) (smoothPrimeSet z j₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  obtain ⟨_, g₁, hg₁_dvd, _, hg₁_eq⟩ := mem_smoothPrimeSet_iff.mp hq₁
  obtain ⟨_, g₂, hg₂_dvd, _, hg₂_eq⟩ := mem_smoothPrimeSet_iff.mp hq₂
  have hprod_eq : g₁ * j₁ = g₂ * j₂ := by omega
  have hcop₁ : Nat.Coprime j₁ g₂ := by
    refine Nat.coprime_of_dvd fun r hr hrj₁ hrg₂ ↦ ?_
    have hr_mem : r ∈ g₂.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrg₂, (Nat.pos_of_dvd_of_pos hg₂_dvd
        (primeIntervalProd_pos z)).ne'⟩
    have hr_lo : (z + 1) / 2 ≤ r := (mem_primeFactors_dvd_primeIntervalProd hg₂_dvd hr_mem).2.1
    have hr_le_j₁ : r ≤ j₁ := Nat.le_of_dvd hj₁_pos hrj₁
    have hj₁_2 : 2 * j₁ < z := by
      have : (2 : ℝ) * (j₁ : ℝ) < (z : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hcop₂ : Nat.Coprime j₂ g₁ := by
    refine Nat.coprime_of_dvd fun r hr hrj₂ hrg₁ ↦ ?_
    have hr_mem : r ∈ g₁.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrg₁, (Nat.pos_of_dvd_of_pos hg₁_dvd
        (primeIntervalProd_pos z)).ne'⟩
    have hr_lo : (z + 1) / 2 ≤ r := (mem_primeFactors_dvd_primeIntervalProd hg₁_dvd hr_mem).2.1
    have hr_le_j₂ : r ≤ j₂ := Nat.le_of_dvd hj₂_pos hrj₂
    have hj₂_2 : 2 * j₂ < z := by
      have : (2 : ℝ) * (j₂ : ℝ) < (z : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hg₂_dvd_g₁ : g₂ ∣ g₁ :=
    hcop₁.symm.dvd_of_dvd_mul_right (hprod_eq ▸ dvd_mul_right g₂ j₂)
  have hg₁_dvd_g₂ : g₁ ∣ g₂ :=
    hcop₂.symm.dvd_of_dvd_mul_right (hprod_eq.symm ▸ dvd_mul_right g₁ j₁)
  have hg_eq : g₁ = g₂ := Nat.dvd_antisymm hg₁_dvd_g₂ hg₂_dvd_g₁
  have hg₁_ne : g₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hg₁_dvd (primeIntervalProd_pos z)).ne'
  rw [hg_eq] at hprod_eq
  exact hne (Nat.mul_left_cancel (Nat.pos_of_ne_zero (hg_eq ▸ hg₁_ne)) hprod_eq)

/-- Pairwise disjointness of $j \mapsto \mathcal{R}_j(z)$ on
$\{j \in \mathbb{N} : 1 \le j < z/2\}$. -/
theorem smoothPrimeSet_pairwiseDisjoint (z : ℕ) :
    Set.PairwiseDisjoint {j : ℕ | 1 ≤ j ∧ (j : ℝ) < (z : ℝ) / 2} (smoothPrimeSet z) :=
  fun _ hj₁ _ hj₂ hne ↦ smoothPrimeSet_disjoint hj₁.1 hj₂.1 hj₁.2 hj₂.2 hne

/-! ### 3. Binomial Lower Bound Eq. `(\ref{combid})` and Rosser Prime Interval Bounds -/

private lemma prod_range_sub_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.sub_zero, mul_comm]
    simp only [Nat.succ_sub_succ_eq_sub, ih]

/-- Elementary binomial lower bound: for $1 \le k \le n$, $(n / k)^k \le \binom{n}{k}$. -/
theorem div_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hprod_term :
      ∏ i ∈ Finset.range k, n * (k - i) ≤ ∏ i ∈ Finset.range k, (n - i) * k := by
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have h1 : i * k ≤ n * i := by
      rw [mul_comm i k]
      exact Nat.mul_le_mul_right i hkn
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    exact Nat.sub_le_sub_left h1 (n * k)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_sub_eq_factorial, Finset.prod_mul_distrib,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Finset.prod_const, Finset.card_range, mul_comm (k.factorial),
    mul_right_comm (n.choose k)] at hprod_term
  have hnat : n ^ k ≤ n.choose k * k ^ k :=
    Nat.le_of_mul_le_mul_right hprod_term (Nat.factorial_pos k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  exact_mod_cast hnat

/-- Exact prime-counting decomposition for primes in $[\lceil z / 2 \rceil, z]$ ($z \ge 2$). -/
theorem card_primeInterval_eq_sub {z : ℕ} (hz : 2 ≤ z) :
    (((Finset.Icc ((z + 1) / 2) z).filter Nat.Prime).card : ℝ) =
      (z.primeCounting : ℝ) - (((z - 1) / 2).primeCounting : ℝ) := by
  have ha_le : (z + 1) / 2 ≤ z + 1 := by omega
  have hsub_eq : (z + 1) / 2 = (z - 1) / 2 + 1 := by omega
  have hfilter :
      (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime =
        (Finset.range (z + 1)).filter Nat.Prime \
          (Finset.range ((z + 1) / 2)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩
    · rintro ⟨⟨h1, hp⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hp⟩
      by_contra hlt
      exact hnot ⟨by omega, hp⟩
  have hsub :
      (Finset.range ((z + 1) / 2)).filter Nat.Prime ⊆
        (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono ha_le)
  have hcard_nat :
      ((Finset.Icc ((z + 1) / 2) z).filter Nat.Prime).card =
        z.primeCounting - ((z - 1) / 2).primeCounting := by
    rw [hfilter, Finset.card_sdiff_of_subset hsub, hsub_eq,
      ← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
    rfl
  rw [hcard_nat, Nat.cast_sub (Nat.monotone_primeCounting (by omega))]

private lemma forty_lt_log_of_two_pow_sixty_le {z : ℕ} (hz : 2 ^ 60 ≤ z) :
    (40 : ℝ) < Real.log (z : ℝ) ∧ (40 : ℝ) < Real.log (((z - 1) / 2 : ℕ) : ℝ) := by
  have hlog2 := Real.log_two_gt_d9
  have hm_ge : 2 ^ 58 ≤ (z - 1) / 2 := by omega
  have hzR : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hmR : ((2 ^ 58 : ℕ) : ℝ) ≤ (((z - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hm_ge
  have hlogz : Real.log ((2 ^ 60 : ℕ) : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by positivity) hzR
  have hlogm : Real.log ((2 ^ 58 : ℕ) : ℝ) ≤ Real.log (((z - 1) / 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hmR
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlogz hlogm
  push_cast at hlogz hlogm
  exact ⟨by linarith, by linarith⟩

/-- Rosser (1941) prime-interval lower bound: for $z \ge 2^{60}$, the number of primes in
$[\lceil z / 2 \rceil, z]$ is at least $\frac{z}{4 \log z}$. -/
theorem primeInterval_card_lower_bound {z : ℕ} (hz : 2 ^ 60 ≤ z) :
    (z : ℝ) / (4 * Real.log (z : ℝ)) ≤
      (((Finset.Icc ((z + 1) / 2) z).filter Nat.Prime).card : ℝ) := by
  set m : ℕ := (z - 1) / 2
  have hz55 : 55 ≤ z := by omega
  have hm55 : 55 ≤ m := by dsimp [m]; omega
  obtain ⟨hLz, hLm⟩ := forty_lt_log_of_two_pow_sixty_le hz
  have hpi_z := Nat.div_log_add_two_lt_primeCounting hz55
  have hpi_m := Nat.primeCounting_lt_div_log_sub_four hm55
  have hm_le_half : (m : ℝ) ≤ (z : ℝ) / 2 := by
    have : 2 * m ≤ z := by dsimp [m]; omega
    have : (2 : ℝ) * (m : ℝ) ≤ (z : ℝ) := by exact_mod_cast this
    linarith
  have hz_le_4m : (z : ℝ) ≤ 4 * (m : ℝ) := by
    have : z ≤ 4 * m := by dsimp [m]; omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (27 / 10 : ℝ) ^ 2 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    linarith
  have hLz_le_Lm : Real.log (z : ℝ) ≤ Real.log (m : ℝ) + 2 := by
    calc Real.log (z : ℝ) ≤ Real.log (4 * (m : ℝ)) := Real.log_le_log (by positivity) hz_le_4m
      _ = Real.log 4 + Real.log (m : ℝ) := Real.log_mul (by norm_num) hm_pos.ne'
      _ ≤ Real.log (m : ℝ) + 2 := by linarith
  have hpi_z_lb : (20 / 21 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) ≤ (z.primeCounting : ℝ) := by
    have hdiv :
        (20 / 21 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) ≤ (z : ℝ) / (Real.log (z : ℝ) + 2) := by
      rw [show (20 / 21 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) =
        (20 * (z : ℝ)) / (21 * Real.log (z : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [show (0 : ℝ) < (z : ℝ) by positivity]
    exact hdiv.trans hpi_z.le
  have hpi_m_ub : (m.primeCounting : ℝ) ≤ (10 / 17 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by
    have hdiv : (m : ℝ) / (Real.log (m : ℝ) - 4) ≤
        (10 / 17 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by
      rw [show (10 / 17 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) =
        (10 * (z : ℝ)) / (17 * Real.log (z : ℝ)) by ring]
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [show (0 : ℝ) < (z : ℝ) by positivity]
    exact hpi_m.le.trans hdiv
  rw [card_primeInterval_eq_sub (by omega)]
  have hcoeff : (1 : ℝ) / 4 ≤ 20 / 21 - 10 / 17 := by norm_num
  have hzq_nn : 0 ≤ (z : ℝ) / Real.log (z : ℝ) := by positivity
  calc (z : ℝ) / (4 * Real.log (z : ℝ)) = (1 / 4 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by ring
    _ ≤ (20 / 21 - 10 / 17 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff hzq_nn
    _ ≤ (z.primeCounting : ℝ) - (m.primeCounting : ℝ) := by linarith

/-- Rosser (1941) prime-interval upper bound: for $z \ge 2^{60}$, the number of primes in
$[\lceil z / 2 \rceil, z]$ is at most $\frac{3 z}{4 \log z}$. -/
theorem primeInterval_card_upper_bound {z : ℕ} (hz : 2 ^ 60 ≤ z) :
    (((Finset.Icc ((z + 1) / 2) z).filter Nat.Prime).card : ℝ) ≤
      3 * (z : ℝ) / (4 * Real.log (z : ℝ)) := by
  set m : ℕ := (z - 1) / 2
  have hz55 : 55 ≤ z := by omega
  have hm55 : 55 ≤ m := by dsimp [m]; omega
  obtain ⟨hLz, hLm⟩ := forty_lt_log_of_two_pow_sixty_le hz
  have hpi_z := Nat.primeCounting_lt_div_log_sub_four hz55
  have hpi_m := Nat.div_log_add_two_lt_primeCounting hm55
  have hm_le : m ≤ z := by dsimp [m]; omega
  have hLm_le_Lz : Real.log (m : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le)
  have hm_ge : (49 / 100 : ℝ) * (z : ℝ) ≤ (m : ℝ) := by
    have : 49 * z ≤ 100 * m := by dsimp [m]; omega
    have : (49 : ℝ) * (z : ℝ) ≤ 100 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hpi_z_ub : (z.primeCounting : ℝ) ≤ (10 / 9 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by
    have hdiv : (z : ℝ) / (Real.log (z : ℝ) - 4) ≤ (10 / 9 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by
      rw [show (10 / 9 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) =
        (10 * (z : ℝ)) / (9 * Real.log (z : ℝ)) by ring]
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [show (0 : ℝ) < (z : ℝ) by positivity]
    exact hpi_z.le.trans hdiv
  have hpi_m_lb : (7 / 15 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) ≤ (m.primeCounting : ℝ) := by
    have hdiv : (7 / 15 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) ≤ (m : ℝ) / (Real.log (m : ℝ) + 2) := by
      rw [show (7 / 15 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) =
        (7 * (z : ℝ)) / (15 * Real.log (z : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [show (0 : ℝ) < (z : ℝ) by positivity]
    exact hdiv.trans hpi_m.le
  rw [card_primeInterval_eq_sub (by omega)]
  have hcoeff : 10 / 9 - 7 / 15 ≤ (3 : ℝ) / 4 := by norm_num
  have hzq_nn : 0 ≤ (z : ℝ) / Real.log (z : ℝ) := by positivity
  calc (z.primeCounting : ℝ) - (m.primeCounting : ℝ)
      ≤ (10 / 9 - 7 / 15 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by linarith
    _ ≤ (3 / 4 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff hzq_nn
    _ = 3 * (z : ℝ) / (4 * Real.log (z : ℝ)) := by ring

/-! ### 4. Pigeonhole Construction of $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}$ -/

private lemma eventually_log_rpow_le_rpow {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ B ≤ x ^ r := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Real.rpow_zero]
    exact Real.one_le_rpow hx hr.le
  · have hc : 0 < r / B := div_pos hr hB_pos
    filter_upwards [(isLittleO_log_rpow_atTop hc).def zero_lt_one,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow_nn : 0 ≤ x ^ (r / B) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn, one_mul] at hx
    calc (Real.log x) ^ B ≤ (x ^ (r / B)) ^ B := Real.rpow_le_rpow hlog_nn hx hB
      _ = x ^ (r / B * B) := (Real.rpow_mul (by linarith) _ _).symm
      _ = x ^ r := by rw [div_mul_cancel₀ r hB_pos.ne']

private lemma smoothDivisorSet_card_ge {z : ℕ} (hz : 2 ^ 60 ≤ z) :
    ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) ≤
      (((primeIntervalProd z).divisors.filter fun g ↦
        g.primeFactors.card = ⌊Real.log z⌋₊).card : ℝ) := by
  set P := (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime
  set G := (primeIntervalProd z).divisors.filter fun g ↦ g.primeFactors.card = ⌊Real.log z⌋₊
  set k := ⌊Real.log z⌋₊
  set N₀ := ⌊(z : ℝ) / (4 * Real.log (z : ℝ))⌋₊
  have hLz : (40 : ℝ) < Real.log (z : ℝ) := (forty_lt_log_of_two_pow_sixty_le hz).1
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hP_prime : ∀ r ∈ P, r.Prime := fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ r ∈ S, r) (P.powersetCard k) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Nat.primeFactors_prod (fun r hr ↦ hP_prime r ((Finset.mem_powersetCard.mp hS₁).1 hr))
    have h2 := Nat.primeFactors_prod (fun r hr ↦ hP_prime r ((Finset.mem_powersetCard.mp hS₂).1 hr))
    calc S₁ = (∏ r ∈ S₁, r).primeFactors := h1.symm
      _ = (∏ r ∈ S₂, r).primeFactors := congrArg Nat.primeFactors heq
      _ = S₂ := h2
  have hmaps : ∀ S ∈ P.powersetCard k, (∏ r ∈ S, r) ∈ G := by
    intro S hS
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
    simp only [G, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, primeIntervalProd_ne_zero z⟩, ?_⟩
    · rw [primeIntervalProd_def]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hSP
    · rw [Nat.primeFactors_prod (fun r hr ↦ hP_prime r (hSP hr)), hScard]
  have hcard_choose : N₀.choose k ≤ G.card := by
    have h1 : (P.powersetCard k).card ≤ G.card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_powersetCard] at h1
    have hN₀_le : N₀ ≤ P.card := by
      have hcast : (N₀ : ℝ) ≤ (P.card : ℝ) :=
        (Nat.floor_le (by positivity)).trans (primeInterval_card_lower_bound hz)
      exact_mod_cast hcast
    exact (Nat.choose_le_choose k hN₀_le).trans h1
  have hk_pos : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hN₀_ge : (z : ℝ) / (5 * Real.log (z : ℝ)) ≤ (N₀ : ℝ) := by
    have hfl : (z : ℝ) / (4 * Real.log (z : ℝ)) - 1 ≤ (N₀ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hbig : (5 : ℝ) ≤ (z : ℝ) / (4 * Real.log (z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hz2 : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlog_quarter : Real.log (z : ℝ) ≤ 4 * (z : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hz_pos] at h1; linarith
      have hquarter_le : (z : ℝ) ^ (1 / 4 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) (by norm_num)
      have hsqrt_ge : (2 ^ 30 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        have h60 : ((2 ^ 30 : ℝ) ^ 2) = ((2 ^ 60 : ℕ) : ℝ) := by push_cast; norm_num
        linarith
      have hsqrt_sq : ((z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (z : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
      nlinarith
    have hquot : (z : ℝ) / (5 * Real.log (z : ℝ)) ≤ (z : ℝ) / (4 * Real.log (z : ℝ)) - 1 := by
      have hid : (z : ℝ) / (4 * Real.log (z : ℝ)) - (z : ℝ) / (5 * Real.log (z : ℝ)) =
          (1 / 5 : ℝ) * ((z : ℝ) / (4 * Real.log (z : ℝ))) := by field_simp [hLz.ne']; ring
      linarith
    exact hquot.trans hfl
  have hk_le_N₀ : k ≤ N₀ := by
    have hkR : (k : ℝ) ≤ Real.log (z : ℝ) := Nat.floor_le (by linarith)
    have hlog_lt : Real.log (z : ℝ) ≤ (z : ℝ) / (5 * Real.log (z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hz2 : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlog_quarter : Real.log (z : ℝ) ≤ 4 * (z : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hz_pos] at h1; linarith
      have hsq : (Real.log (z : ℝ)) ^ 2 ≤ 16 * (z : ℝ) ^ (1 / 2 : ℝ) := by
        calc (Real.log (z : ℝ)) ^ 2 ≤ (4 * (z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hlog_quarter 2
          _ = 16 * ((z : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
          _ = 16 * (z : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hz_pos.le]; norm_num
      have hsqrt_ge : (2 ^ 30 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        have h60 : ((2 ^ 30 : ℝ) ^ 2) = ((2 ^ 60 : ℕ) : ℝ) := by push_cast; norm_num
        linarith
      have hsqrt_sq : ((z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (z : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
      nlinarith
    exact_mod_cast hkR.trans (hlog_lt.trans hN₀_ge)
  have hchoose_cast : ((N₀ : ℝ) / (k : ℝ)) ^ k ≤ (G.card : ℝ) :=
    (div_pow_le_choose hk_pos hk_le_N₀).trans (by exact_mod_cast hcard_choose)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hkR_le : (k : ℝ) ≤ Real.log (z : ℝ) := Nat.floor_le (by linarith)
  have hbase_le : (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2) ≤ (N₀ : ℝ) / (k : ℝ) := by
    calc (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2)
        = ((z : ℝ) / (5 * Real.log (z : ℝ))) / Real.log (z : ℝ) := by ring
      _ ≤ (N₀ : ℝ) / Real.log (z : ℝ) := div_le_div_of_nonneg_right hN₀_ge (by linarith)
      _ ≤ (N₀ : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hkR_pos hkR_le
  have hbase_ge1 : (1 : ℝ) ≤ (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2) := by
    rw [one_le_div (by positivity)]
    have hz2 : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hlog_quarter : Real.log (z : ℝ) ≤ 4 * (z : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hz_pos] at h1; linarith
    have hsq : (Real.log (z : ℝ)) ^ 2 ≤ 16 * (z : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log (z : ℝ)) ^ 2 ≤ (4 * (z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlog_quarter 2
        _ = 16 * ((z : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ = 16 * (z : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hz_pos.le]; norm_num
    have hsqrt_ge : (2 ^ 30 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have h60 : ((2 ^ 30 : ℝ) ^ 2) = ((2 ^ 60 : ℕ) : ℝ) := by push_cast; norm_num
      linarith
    have hsqrt_sq : ((z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
    nlinarith
  have hbase_le_z : (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2) ≤ (z : ℝ) :=
    div_le_self hz_pos.le (by nlinarith)
  have hpow_step :
      ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) ≤
        ((z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2)) ^ k := by
    set B := (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2)
    have hB_pos : 0 < B := by positivity
    have h3z := le_three_rpow_log (by omega : 3 ≤ z)
    have h15 : (z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2) = B * (1 / 3 : ℝ) := by
      dsimp [B]; ring
    rw [h15, Real.mul_rpow hB_pos.le (by norm_num), ← Real.rpow_natCast]
    have h13 : (1 / 3 : ℝ) ^ Real.log (z : ℝ) ≤ 1 / (z : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), one_div, inv_le_inv₀ (by positivity) hz_pos]
      exact h3z
    have hsub_le : Real.log (z : ℝ) - 1 ≤ (k : ℝ) := (Nat.sub_one_lt_floor _).le
    calc B ^ Real.log (z : ℝ) * (1 / 3 : ℝ) ^ Real.log (z : ℝ)
        ≤ B ^ Real.log (z : ℝ) * (1 / (z : ℝ)) :=
          mul_le_mul_of_nonneg_left h13 (Real.rpow_nonneg hB_pos.le _)
      _ ≤ B ^ Real.log (z : ℝ) * (1 / B) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hB_pos hbase_le_z)
            (Real.rpow_nonneg hB_pos.le _)
      _ = B ^ (Real.log (z : ℝ) - 1) := by
          rw [Real.rpow_sub hB_pos, Real.rpow_one, one_div, div_eq_mul_inv]
      _ ≤ B ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hsub_le
  exact hpow_step.trans
    ((pow_le_pow_left₀ (by positivity) hbase_le k).trans hchoose_cast)

/-- Existence of a shift $j_0 \le (\log z)^{2A}$ and two disjoint prime subsets
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ of cardinality
`smoothBaseCard z` for all sufficiently large $z$, given a fixed Heath-Brown exponent $A \ge 2$
and threshold $L_0$. -/
theorem exists_smoothPrimeSubsets_of_exponent {A : ℝ} (hA : 2 ≤ A) {L₀ : ℕ}
    (hHB_ap : ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧ (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z →
      ∃ j₀ : ℕ, 1 ≤ j₀ ∧ (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) ∧
        ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ smoothPrimeSet z j₀ ∧ Q₂ ⊆ smoothPrimeSet z j₀ ∧
          Disjoint Q₁ Q₂ ∧ Q₁.card = smoothBaseCard z ∧ Q₂.card = smoothBaseCard z := by
  have hlog_quarter :=
    eventually_log_rpow_le_rpow (B := 2 * A) (r := 1 / 4) (by linarith) (by norm_num)
  have hlog1615 : 0 < Real.log (16 / 15 : ℝ) / 2 :=
    half_pos (Real.log_pos (by norm_num))
  have hlog_ratio := eventually_log_rpow_le_rpow (B := 2 * A) (r := Real.log (16 / 15) / 2)
    (by linarith) hlog1615
  have hlog_base := eventually_log_rpow_le_rpow (B := 2) (r := 1 / 2) (by norm_num) (by norm_num)
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      2 ^ 65 ≤ z ∧ 2 * L₀ + 2 ≤ z ∧
      (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (1 / 4 : ℝ) ∧
      (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (Real.log (16 / 15) / 2) ∧
      (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 65), Filter.eventually_ge_atTop (2 * L₀ + 2),
      tendsto_natCast_atTop_atTop.eventually hlog_quarter,
      tendsto_natCast_atTop_atTop.eventually hlog_ratio,
      tendsto_natCast_atTop_atTop.eventually hlog_base] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, by simpa only [Real.rpow_two] using h5⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz ↦ ?_⟩
  obtain ⟨hz65, hzL₀, hquarter, hratio, hbase_sq⟩ := hZ₀ z hz
  have hz60 : 2 ^ 60 ≤ z := le_trans (by norm_num) hz65
  have hLz : (40 : ℝ) < Real.log (z : ℝ) := (forty_lt_log_of_two_pow_sixty_le hz60).1
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz2_60 : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz60
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 4 ≤ z)
  have hquarter_lt : (Real.log (z : ℝ)) ^ (2 * A) < (z : ℝ) / 2 := by
    have hsqrt : (z : ℝ) ^ (1 / 4 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
    have hsq : ((z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
    have hsqrt_pos : 0 < (z : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz_pos _
    have hsqrt_ge2 : (2 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  set G := (primeIntervalProd z).divisors.filter fun g ↦ g.primeFactors.card = ⌊Real.log z⌋₊
  set Jmax := ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊
  set Ij := Finset.Icc 1 Jmax
  have hJmax_pos : 1 ≤ Jmax := by
    refine Nat.floor_pos.mpr ?_
    calc (1 : ℝ) = (1 : ℝ) ^ (2 * A) := (Real.one_rpow _).symm
      _ ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  have hJmax_lt : (Jmax : ℝ) < (z : ℝ) / 2 :=
    (Nat.floor_le (by positivity)).trans_lt hquarter_lt
  have hG_step : ∀ g : ℕ, g ∈ G → ∃ j ∈ Ij, ∃ q ∈ smoothPrimeSet z j, q = g * j + 1 := by
    intro g hg
    obtain ⟨hg_div, hg_card⟩ := Finset.mem_filter.mp hg
    obtain ⟨hg_dvd, _⟩ := Nat.mem_divisors.mp hg_div
    have hk_pos : 1 ≤ g.primeFactors.card := by
      rw [hg_card]
      exact Nat.floor_pos.mpr (by linarith)
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hk_pos
    have hr_lo := (mem_primeFactors_dvd_primeIntervalProd hg_dvd hr).2.1
    have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (primeIntervalProd_pos z)
    have hr_le_g : r ≤ g := Nat.le_of_dvd hg_pos hr_dvd_g
    have hg_ge_L₀ : L₀ ≤ g := by omega
    obtain ⟨q, hq_prime, hq_mod, hq_lt⟩ := hHB_ap g hg_ge_L₀ 1 (Nat.coprime_one_left g)
    have hq_mod1 : q % g = 1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < g)] at hq_mod
      exact hq_mod
    set j := q / g
    have hq_eq : g * j + 1 = q := by
      have hdiv := Nat.div_add_mod q g
      dsimp [j]; linarith
    have hj_pos : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · exfalso
        have hq2 := hq_prime.two_le
        rw [hj0, mul_zero, zero_add] at hq_eq
        omega
      · exact hjpos
    have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hj_lt_logg : (j : ℝ) < (Real.log (g : ℝ)) ^ A := by
      have h1 : (g : ℝ) * (j : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : g * j < q)
      have h2 := h1.trans hq_lt
      exact ((lt_div_iff₀' hg_posR).mpr h2).trans_eq (mul_div_cancel_left₀ _ hg_posR.ne')
    have hj_le_Jmax : j ≤ Jmax := by
      refine (Nat.le_floor_iff (by positivity)).mpr ?_
      exact hj_lt_logg.le.trans
        (dvd_primeIntervalProd_log_rpow_le (by omega : 3 ≤ z) hg_dvd hg_card hA)
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le_Jmax⟩, q, ?_, hq_eq.symm⟩
    exact mem_smoothPrimeSet_iff.mpr ⟨hq_prime, g, hg_dvd, hg_card, hq_eq⟩
  have hG_step' : ∀ g : ℕ, ∃ j q : ℕ,
      g ∈ G → j ∈ Ij ∧ q ∈ smoothPrimeSet z j ∧ q = g * j + 1 := by
    intro g
    by_cases hg : g ∈ G
    · obtain ⟨j, hj, q, hq, heq⟩ := hG_step g hg
      exact ⟨j, q, fun _ ↦ ⟨hj, hq, heq⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hg⟩
  choose j_of q_of h_of using hG_step'
  have hq_inj : Set.InjOn q_of (G : Set ℕ) := by
    intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨hj₁_mem, hq₁_mem, hq₁_eq⟩ := h_of g₁ hg₁
    obtain ⟨hj₂_mem, hq₂_mem, hq₂_eq⟩ := h_of g₂ hg₂
    obtain ⟨hj₁_lo, hj₁_hi⟩ := Finset.mem_Icc.mp hj₁_mem
    obtain ⟨hj₂_lo, hj₂_hi⟩ := Finset.mem_Icc.mp hj₂_mem
    have hj_eq : j_of g₁ = j_of g₂ := by
      by_contra hne
      have hdisj := smoothPrimeSet_disjoint hj₁_lo hj₂_lo
        ((Nat.cast_le.mpr hj₁_hi).trans_lt hJmax_lt)
        ((Nat.cast_le.mpr hj₂_hi).trans_lt hJmax_lt) hne
      exact Finset.disjoint_left.mp hdisj hq₁_mem (heq ▸ hq₂_mem)
    rw [hq₁_eq, hq₂_eq, hj_eq] at heq
    exact Nat.mul_right_cancel (by omega : 0 < j_of g₂) (by omega)
  have hG_le_sum : G.card ≤ ∑ j ∈ Ij, (smoothPrimeSet z j).card := by
    have hmaps_union : ∀ g ∈ G, q_of g ∈ Ij.biUnion (smoothPrimeSet z) := by
      intro g hg
      obtain ⟨hj_mem, hq_mem, _⟩ := h_of g hg
      exact Finset.mem_biUnion.mpr ⟨j_of g, hj_mem, hq_mem⟩
    have h1 := Finset.card_le_card_of_injOn q_of hmaps_union hq_inj
    have hdisj_Ij : (Ij : Set ℕ).PairwiseDisjoint (smoothPrimeSet z) := by
      intro j₁ hj₁ j₂ hj₂ hne
      obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Icc.mp hj₁
      obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Icc.mp hj₂
      exact smoothPrimeSet_disjoint h1_lo h2_lo
        ((Nat.cast_le.mpr h1_hi).trans_lt hJmax_lt)
        ((Nat.cast_le.mpr h2_hi).trans_lt hJmax_lt) hne
    rwa [Finset.card_biUnion hdisj_Ij] at h1
  have hex_j₀ : ∃ j₀ ∈ Ij,
      ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) / (Real.log (z : ℝ)) ^ (2 * A) ≤
        ((smoothPrimeSet z j₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ j ∈ Ij, ((smoothPrimeSet z j).card : ℝ) <
          (Ij.card : ℝ) *
            (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
              (Real.log (z : ℝ)) ^ (2 * A)) := by
      calc ∑ j ∈ Ij, ((smoothPrimeSet z j).card : ℝ)
          < ∑ _j ∈ Ij,
              (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
                (Real.log (z : ℝ)) ^ (2 * A)) :=
            Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJmax_pos⟩⟩ hall
        _ = (Ij.card : ℝ) *
              (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
                (Real.log (z : ℝ)) ^ (2 * A)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hIj_card : (Ij.card : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) := by
      have : Ij.card = Jmax := by simp [Ij]
      rw [this]
      exact Nat.floor_le (by positivity)
    have hsum_cast : (G.card : ℝ) ≤ ∑ j ∈ Ij, ((smoothPrimeSet z j).card : ℝ) := by
      exact_mod_cast hG_le_sum
    have hG_lb := smoothDivisorSet_card_ge hz60
    have hprod_le :
        (Ij.card : ℝ) *
            (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
              (Real.log (z : ℝ)) ^ (2 * A)) ≤
          ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) := by
      calc (Ij.card : ℝ) *
              (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
                (Real.log (z : ℝ)) ^ (2 * A))
          ≤ (Real.log (z : ℝ)) ^ (2 * A) *
              (((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) /
                (Real.log (z : ℝ)) ^ (2 * A)) :=
            mul_le_mul_of_nonneg_right hIj_card (by positivity)
        _ = ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) :=
            mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨j₀, hj₀_mem, hj₀_card⟩ := hex_j₀
  obtain ⟨hj₀_lo, hj₀_hi⟩ := Finset.mem_Icc.mp hj₀_mem
  have hj₀_le : (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
    (Nat.cast_le.mpr hj₀_hi).trans (Nat.floor_le (by positivity))
  have htwo_base_le : 2 * smoothBaseCard z ≤ (smoothPrimeSet z j₀).card := by
    set B16 := ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ)
    have hB16_ge1 : (1 : ℝ) ≤ B16 := by
      refine Real.one_le_rpow ?_ (by linarith)
      rw [one_le_div (by positivity)]
      have hsqrt_ge : (2 ^ 30 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        have h60 : ((2 ^ 30 : ℝ) ^ 2) = ((2 ^ 60 : ℕ) : ℝ) := by push_cast; norm_num
        linarith
      have hsqrt_sq : ((z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (z : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
      nlinarith
    have hbase_ub : (smoothBaseCard z : ℝ) ≤ 2 * B16 := by
      rw [smoothBaseCard_def]
      have hceil : (⌈B16⌉₊ : ℝ) ≤ B16 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      linarith
    have h1615_eq :
        ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ) =
          B16 * (16 / 15 : ℝ) ^ Real.log (z : ℝ) := by
      dsimp [B16]
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1; ring
    have h4_le_1615 : 4 * (Real.log (z : ℝ)) ^ (2 * A) ≤ (16 / 15 : ℝ) ^ Real.log (z : ℝ) := by
      have hhalf_sq :
          ((z : ℝ) ^ (Real.log (16 / 15) / 2)) ^ (2 : ℝ) = (16 / 15 : ℝ) ^ Real.log (z : ℝ) := by
        rw [← Real.rpow_mul hz_pos.le, div_mul_cancel₀ _ (by norm_num),
          Real.rpow_def_of_pos hz_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
        congr 1; ring
      have h4_le_half : (4 : ℝ) ≤ (z : ℝ) ^ (Real.log (16 / 15) / 2) := by
        rw [Real.rpow_def_of_pos hz_pos]
        have h1615_gt : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
          norm_num at h1; linarith
        have h4_lt_exp : (4 : ℝ) ≤ Real.exp (7 / 5 : ℝ) := by
          have h7 : ((2718 / 1000 : ℝ) ^ 7) ≤ (Real.exp (7 / 5 : ℝ)) ^ 5 := by
            rw [← Real.exp_nat_mul, show (5 : ℕ) * (7 / 5 : ℝ) = (7 : ℕ) * 1 by norm_num,
              Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
          have h4_5 : (4 : ℝ) ^ 5 ≤ (2718 / 1000 : ℝ) ^ 7 := by norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le (h4_5.trans h7)
        have h1_lt_2 : (7 / 5 : ℝ) ≤ Real.log (z : ℝ) * (Real.log (16 / 15 : ℝ) / 2) := by
          have h45_gt : (45 : ℝ) < Real.log (z : ℝ) := by
            have hlog2 := Real.log_two_gt_d9
            have hzR : ((2 ^ 65 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz65
            have hlogz := Real.log_le_log (by positivity) hzR
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlogz
            push_cast at hlogz
            linarith
          nlinarith
        exact h4_lt_exp.trans (Real.exp_le_exp.mpr h1_lt_2)
      have hsq_pos : 0 ≤ (z : ℝ) ^ (Real.log (16 / 15) / 2) := Real.rpow_nonneg hz_pos.le _
      calc 4 * (Real.log (z : ℝ)) ^ (2 * A)
          ≤ (z : ℝ) ^ (Real.log (16 / 15) / 2) * (z : ℝ) ^ (Real.log (16 / 15) / 2) :=
            mul_le_mul h4_le_half hratio (by positivity) hsq_pos
        _ = ((z : ℝ) ^ (Real.log (16 / 15) / 2)) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ = (16 / 15 : ℝ) ^ Real.log (z : ℝ) := hhalf_sq
    have h4B_le : 4 * B16 ≤ ((smoothPrimeSet z j₀).card : ℝ) := by
      have h1 :
          4 * B16 ≤
            B16 * (16 / 15 : ℝ) ^ Real.log (z : ℝ) / (Real.log (z : ℝ)) ^ (2 * A) := by
        rw [le_div_iff₀ (by positivity)]
        calc 4 * B16 * (Real.log (z : ℝ)) ^ (2 * A)
            = B16 * (4 * (Real.log (z : ℝ)) ^ (2 * A)) := by ring
          _ ≤ B16 * (16 / 15 : ℝ) ^ Real.log (z : ℝ) :=
              mul_le_mul_of_nonneg_left h4_le_1615 (by positivity)
      rw [h1615_eq] at hj₀_card
      exact h1.trans hj₀_card
    have hcast :
        ((2 * smoothBaseCard z : ℕ) : ℝ) ≤ ((smoothPrimeSet z j₀).card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  obtain ⟨Q₁, hQ₁_sub, hQ₁_card⟩ :=
    Finset.exists_subset_card_eq (by omega : smoothBaseCard z ≤ (smoothPrimeSet z j₀).card)
  have hdiff_card : smoothBaseCard z ≤ ((smoothPrimeSet z j₀) \ Q₁).card := by
    rw [Finset.card_sdiff_of_subset hQ₁_sub, hQ₁_card]
    omega
  obtain ⟨Q₂, hQ₂_sub_diff, hQ₂_card⟩ := Finset.exists_subset_card_eq hdiff_card
  have hQ₂_sub : Q₂ ⊆ smoothPrimeSet z j₀ := hQ₂_sub_diff.trans Finset.sdiff_subset
  have hdisj : Disjoint Q₁ Q₂ :=
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ (Finset.mem_sdiff.mp (hQ₂_sub_diff hq₂)).2 hq₁
  exact ⟨j₀, hj₀_lo, hj₀_le, Q₁, Q₂, hQ₁_sub, hQ₂_sub, hdisj, hQ₁_card, hQ₂_card⟩

/-- Existence of a shift $j_0 \le (\log z)^{2A}$ and two disjoint prime subsets
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ of cardinality
`smoothBaseCard z` for all sufficiently large $z$, assuming Heath-Brown's conjecture. -/
theorem exists_smoothPrimeSubsets (hHB : Nat.HeathBrownLeastPrimeAPConjecture) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z →
      ∃ j₀ : ℕ, 1 ≤ j₀ ∧ (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) ∧
        ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ smoothPrimeSet z j₀ ∧ Q₂ ⊆ smoothPrimeSet z j₀ ∧
          Disjoint Q₁ Q₂ ∧ Q₁.card = smoothBaseCard z ∧ Q₂.card = smoothBaseCard z := by
  obtain ⟨A, hA, L₀, _, hHB_ap⟩ := hHB
  exact ⟨A, hA, exists_smoothPrimeSubsets_of_exponent hA hHB_ap⟩

/-! ### 5. Size Bounds on $q \in \mathcal{Q}_i$, $L_i$, and $\lambda(L_1 L_2)$ -/

/-- For any prime $q \in \mathcal{Q} \subseteq \mathcal{R}_{j_0}(z)$ with
$1 \le j_0 \le (\log z)^{2A}$ and $z \ge 3$,
$(z / 6)^{\log z} \le q \le 2 z^{\log z} (\log z)^{2A}$. -/
theorem mem_smoothPrimeSubset_bounds {z j₀ q : ℕ} {A : ℝ} {Q : Finset ℕ}
    (hz : 3 ≤ z) (hj₀_pos : 1 ≤ j₀) (hj₀_le : (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A))
    (hQ : Q ⊆ smoothPrimeSet z j₀) (hq : q ∈ Q) :
    ((z : ℝ) / 6) ^ Real.log (z : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) := by
  obtain ⟨_, g, hg_dvd, hg_card, hg_eq⟩ := mem_smoothPrimeSet_iff.mp (hQ hq)
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (primeIntervalProd_pos z)
  have hg_ub := dvd_primeIntervalProd_le_rpow_log hz hg_dvd hg_card
  refine ⟨?_, ?_⟩
  · have hhalf_ge1 : (1 : ℝ) ≤ (z : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    have hhalf_le_z : (z : ℝ) / 2 ≤ (z : ℝ) := by
      have : (0 : ℝ) ≤ (z : ℝ) := by positivity
      linarith
    have hprod_lb : ((z + 1) / 2) ^ ⌊Real.log z⌋₊ ≤ g := by
      calc ((z + 1) / 2) ^ ⌊Real.log z⌋₊
          = ∏ _r ∈ g.primeFactors, ((z + 1) / 2) := by simp [hg_card]
        _ ≤ ∏ r ∈ g.primeFactors, r :=
            Finset.prod_le_prod fun r hr ↦ (mem_primeFactors_dvd_primeIntervalProd hg_dvd hr).2.1
        _ = g := prod_primeFactors_of_dvd_primeIntervalProd hg_dvd
    have hhalf_pow : ((z : ℝ) / 2) ^ (⌊Real.log z⌋₊ : ℝ) ≤ (q : ℝ) := by
      have h1 : ((z : ℝ) / 2) ≤ (((z + 1) / 2 : ℕ) : ℝ) := by
        have : z ≤ 2 * ((z + 1) / 2) := by omega
        have : (z : ℝ) ≤ 2 * (((z + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (((z + 1) / 2 : ℕ) : ℝ) ^ ⌊Real.log z⌋₊ ≤ (q : ℝ) := by
        have hle_q : ((z + 1) / 2) ^ ⌊Real.log z⌋₊ ≤ q :=
          hprod_lb.trans ((Nat.le_mul_of_pos_right g hj₀_pos).trans (by omega))
        exact_mod_cast hle_q
      rw [Real.rpow_natCast]
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans h2
    have hsub_le : Real.log (z : ℝ) - 1 ≤ (⌊Real.log z⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    have h3z := le_three_rpow_log hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h13 : (1 / 3 : ℝ) ^ Real.log (z : ℝ) ≤ 1 / (z : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), one_div, inv_le_inv₀ (by positivity) hz_pos]
      exact h3z
    calc ((z : ℝ) / 6) ^ Real.log (z : ℝ)
        = ((z : ℝ) / 2 * (1 / 3 : ℝ)) ^ Real.log (z : ℝ) := by congr 1; ring
      _ = ((z : ℝ) / 2) ^ Real.log (z : ℝ) * (1 / 3 : ℝ) ^ Real.log (z : ℝ) :=
          Real.mul_rpow (by positivity) (by norm_num)
      _ ≤ ((z : ℝ) / 2) ^ Real.log (z : ℝ) * (1 / (z : ℝ)) :=
          mul_le_mul_of_nonneg_left h13 (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((z : ℝ) / 2) ^ Real.log (z : ℝ) * (1 / ((z : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hhalf_le_z)
            (Real.rpow_nonneg (by positivity) _)
      _ = ((z : ℝ) / 2) ^ (Real.log (z : ℝ) - 1) := by
          rw [Real.rpow_sub (by positivity), Real.rpow_one]; ring
      _ ≤ ((z : ℝ) / 2) ^ (⌊Real.log z⌋₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hhalf_ge1 hsub_le
      _ ≤ (q : ℝ) := hhalf_pow
  · have hq_le_2gj : (q : ℝ) ≤ 2 * (g : ℝ) * (j₀ : ℝ) := by
      have : q ≤ 2 * (g * j₀) := by
        have : 1 ≤ g * j₀ := Nat.mul_pos hg_pos hj₀_pos
        omega
      have : (q : ℝ) ≤ ((2 * (g * j₀) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    calc (q : ℝ) ≤ 2 * (g : ℝ) * (j₀ : ℝ) := hq_le_2gj
      _ ≤ 2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) := by
          have h1 := mul_le_mul_of_nonneg_left hg_ub (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul h1 hj₀_le (by positivity) (by positivity)

/-- Upper bound on any divisor $d \mid \prod_{q \in \mathcal{Q}} q$ with $\omega(d) = k$:
$d \le (2 z^{\log z} (\log z)^{2A})^k$. -/
theorem dvd_smoothModulus_le {z j₀ d k : ℕ} {A : ℝ} {Q : Finset ℕ}
    (hz : 3 ≤ z) (hj₀_pos : 1 ≤ j₀) (hj₀_le : (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A))
    (hQ : Q ⊆ smoothPrimeSet z j₀) (hd_dvd : d ∣ ∏ q ∈ Q, q)
    (hd_card : d.primeFactors.card = k) :
    (d : ℝ) ≤ (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ k := by
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦ (mem_smoothPrimeSet_iff.mp (hQ hq)).1
  have hL_pf : (∏ q ∈ Q, q).primeFactors = Q := Nat.primeFactors_prod hQ_prime
  have hL_sq : Squarefree (∏ q ∈ Q, q) := by
    rw [← hL_pf]
    exact Nat.squarefree_prod_primeFactors _
  have hd_prod : ∏ q ∈ d.primeFactors, q = d :=
    Nat.prod_primeFactors_of_squarefree (hL_sq.squarefree_of_dvd hd_dvd)
  have hL_ne : ∏ q ∈ Q, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hQ_prime q hq).ne_zero
  have hd_sub : d.primeFactors ⊆ Q := by
    rw [← hL_pf]
    exact Nat.primeFactors_mono hd_dvd hL_ne
  calc (d : ℝ) = ((∏ q ∈ d.primeFactors, q : ℕ) : ℝ) := by rw [hd_prod]
    _ = ∏ q ∈ d.primeFactors, (q : ℝ) := by simp
    _ ≤ ∏ _q ∈ d.primeFactors,
          (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
        exact (mem_smoothPrimeSubset_bounds hz hj₀_pos hj₀_le hQ (hd_sub hq)).2
    _ = (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ k := by
        simp [hd_card]

/-- Positivity of the auxiliary modulus $L = \prod_{q \in \mathcal{Q}} q$. -/
theorem smoothModulus_pos {z j₀ : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ smoothPrimeSet z j₀) :
    0 < ∏ q ∈ Q, q :=
  Finset.prod_pos fun _ hq ↦ (mem_smoothPrimeSet_iff.mp (hQ hq)).1.pos

/-- Disjoint subsets $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ yield coprime
moduli $L_1 = \prod_{q \in \mathcal{Q}_1} q$ and $L_2 = \prod_{q \in \mathcal{Q}_2} q$. -/
theorem smoothModulus_coprime {z j₀ : ℕ} {Q₁ Q₂ : Finset ℕ}
    (hQ₁ : Q₁ ⊆ smoothPrimeSet z j₀) (hQ₂ : Q₂ ⊆ smoothPrimeSet z j₀)
    (hdisj : Disjoint Q₁ Q₂) :
    Nat.Coprime (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) := by
  refine Nat.Coprime.prod_left fun q₁ hq₁ ↦ Nat.Coprime.prod_right fun q₂ hq₂ ↦ ?_
  have hp₁ := (mem_smoothPrimeSet_iff.mp (hQ₁ hq₁)).1
  have hp₂ := (mem_smoothPrimeSet_iff.mp (hQ₂ hq₂)).1
  exact (Nat.coprime_primes hp₁ hp₂).mpr fun heq ↦
    Finset.disjoint_left.mp hdisj hq₁ (heq ▸ hq₂)

/-- For $L = \prod_{q \in \mathcal{Q}} q$ with $|\mathcal{Q}| = \mathrm{smoothBaseCard}(z)$ and
$1 \le j_0 \le (\log z)^{2A}$,
$L \le \exp\bigl(\mathrm{smoothBaseCard}(z) \cdot (\log^2 z + 2A \log\log z + \log 2)\bigr)$. -/
theorem smoothModulus_le {z j₀ : ℕ} {A : ℝ} {Q : Finset ℕ}
    (hz : 3 ≤ z) (hj₀_pos : 1 ≤ j₀) (hj₀_le : (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A))
    (hQ : Q ⊆ smoothPrimeSet z j₀) (hcard : Q.card = smoothBaseCard z) :
    ((∏ q ∈ Q, q : ℕ) : ℝ) ≤
      Real.exp ((smoothBaseCard z : ℝ) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2)) := by
  have hLz : (1 : ℝ) < Real.log (z : ℝ) := one_lt_log_of_three_le hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hbase_eq :
      2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) =
        Real.exp ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2) := by
    rw [Real.rpow_def_of_pos hz_pos, Real.rpow_def_of_pos hlogz_pos]
    nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc ((∏ q ∈ Q, q : ℕ) : ℝ) = ∏ q ∈ Q, (q : ℝ) := by simp
    _ ≤ ∏ _q ∈ Q, (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦
          (mem_smoothPrimeSubset_bounds hz hj₀_pos hj₀_le hQ hq).2
    _ = (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ smoothBaseCard z := by
        simp [hcard]
    _ = (Real.exp ((Real.log (z : ℝ)) ^ 2 +
          2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2)) ^ smoothBaseCard z := by
        rw [hbase_eq]
    _ = Real.exp ((smoothBaseCard z : ℝ) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2)) := by
        rw [← Real.exp_nat_mul]

/-- For $A \ge 2$ and all sufficiently large $z$, the auxiliary modulus
$L = \prod_{q \in \mathcal{Q}} q$ satisfies $\log L \le z^{\frac{3}{2} \log z}$. -/
theorem log_smoothModulus_le {A : ℝ} (hA : 2 ≤ A) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ : ℕ} {Q : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q ⊆ smoothPrimeSet z j₀ → Q.card = smoothBaseCard z →
      Real.log ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
  have hlog_base := eventually_log_rpow_le_rpow (B := 2) (r := 1 / 2) (by norm_num) (by norm_num)
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      55 ≤ z ∧ 2 * (2 + 2 * A) ≤ (z : ℝ) ∧
      (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 55,
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 * (2 + 2 * A))),
      tendsto_natCast_atTop_atTop.eventually hlog_base] with z h1 h2 h3
    exact ⟨h1, h2, by simpa only [Real.rpow_two] using h3⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz {j₀ Q} hj₀_pos hj₀_le hQ hcard ↦ ?_⟩
  obtain ⟨hz55, hz_A, hlog_sq⟩ := hZ₀ z hz
  have hLz4 : (4 : ℝ) < Real.log (z : ℝ) := Nat.four_lt_log hz55
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hL_pos : (0 : ℝ) < ((∏ q ∈ Q, q : ℕ) : ℝ) := by exact_mod_cast smoothModulus_pos hQ
  have hlog_ub :
      Real.log ((∏ q ∈ Q, q : ℕ) : ℝ) ≤
        (smoothBaseCard z : ℝ) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2) :=
    (Real.log_le_iff_le_exp hL_pos).mpr
      (smoothModulus_le (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ hcard)
  have hbase_le : (smoothBaseCard z : ℝ) ≤ 2 * (z : ℝ) ^ Real.log (z : ℝ) := by
    rw [smoothBaseCard_def]
    set B16 := ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ)
    have hB16_le : B16 ≤ (z : ℝ) ^ Real.log (z : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact div_le_self hz_pos.le (by nlinarith)
    have hpow_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ Real.log (z : ℝ) := Real.one_le_rpow hz1 (by linarith)
    have hceil : (⌈B16⌉₊ : ℝ) ≤ B16 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hlog2_lt : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hllog_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := Real.log_nonneg (by linarith)
  have hllog_le : Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ)) ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (z : ℝ))
    nlinarith
  have hquad_le :
      (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2 ≤
        (2 + 2 * A) * (Real.log (z : ℝ)) ^ 2 := by
    nlinarith
  have hquad_nn :
      0 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2 := by
    nlinarith
  have hpref_le :
      2 * ((2 + 2 * A) * (Real.log (z : ℝ)) ^ 2) ≤ (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) := by
    have hhalf_ge2 : (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by linarith
    have hpow2 : (z : ℝ) ^ (2 : ℝ) ≤ (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hz1 hhalf_ge2
    rw [Real.rpow_two] at hpow2
    have hlog_le_z : (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) :=
      hlog_sq.trans (Real.rpow_le_self_of_one_le hz1 (by norm_num))
    nlinarith
  calc Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)
      ≤ (smoothBaseCard z : ℝ) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) + Real.log 2) := hlog_ub
    _ ≤ (2 * (z : ℝ) ^ Real.log (z : ℝ)) * ((2 + 2 * A) * (Real.log (z : ℝ)) ^ 2) :=
        mul_le_mul hbase_le hquad_le hquad_nn (by positivity)
    _ = (2 * ((2 + 2 * A) * (Real.log (z : ℝ)) ^ 2)) * (z : ℝ) ^ Real.log (z : ℝ) := by ring
    _ ≤ (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) * (z : ℝ) ^ Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_right hpref_le (by positivity)
    _ = (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
        rw [← Real.rpow_add hz_pos]
        congr 1; ring

/-- For disjoint subsets $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$, the
Carmichael function of $L_1 L_2 = (\prod_{q \in \mathcal{Q}_1} q)(\prod_{q \in \mathcal{Q}_2} q)$
divides $J(z) j_0$. -/
theorem carmichael_smoothModulus_mul_dvd {z j₀ : ℕ} {Q₁ Q₂ : Finset ℕ}
    (hQ₁ : Q₁ ⊆ smoothPrimeSet z j₀) (hQ₂ : Q₂ ⊆ smoothPrimeSet z j₀)
    (hdisj : Disjoint Q₁ Q₂) :
    ArithmeticFunction.carmichael ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) ∣
      primeIntervalProd z * j₀ := by
  rw [← Finset.prod_union hdisj]
  have hQ_union : Q₁ ∪ Q₂ ⊆ smoothPrimeSet z j₀ := Finset.union_subset hQ₁ hQ₂
  have hprime : ∀ q ∈ Q₁ ∪ Q₂, q.Prime :=
    fun q hq ↦ (mem_smoothPrimeSet_iff.mp (hQ_union hq)).1
  have hprod_pow :
      (∏ q ∈ Q₁ ∪ Q₂, q) = ∏ q ∈ Q₁ ∪ Q₂, q ^ 1 := by simp
  rw [hprod_pow,
    ArithmeticFunction.carmichael_prod_prime_pow (Q₁ ∪ Q₂) (fun q ↦ q) (fun _ ↦ 1)
      hprime (Set.injOn_id _)]
  refine Finset.lcm_dvd fun q hq ↦ ?_
  simp only [pow_one, ArithmeticFunction.carmichael_of_prime (hprime q hq)]
  obtain ⟨_, g, hg_dvd, _, hg_eq⟩ := mem_smoothPrimeSet_iff.mp (hQ_union hq)
  have hsub : q - 1 = g * j₀ := by omega
  rw [hsub]
  exact mul_dvd_mul_right hg_dvd j₀

/-- For $A \ge 2$ and all sufficiently large $z$, disjoint subsets
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ with $1 \le j_0 \le (\log z)^{2A}$
satisfy $\lambda(L_1 L_2) \le e^{\frac{4}{5} z}$. -/
theorem carmichael_smoothModulus_mul_le {A : ℝ} (hA : 2 ≤ A) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ → Disjoint Q₁ Q₂ →
      (ArithmeticFunction.carmichael ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) : ℝ) ≤
        Real.exp ((4 / 5 : ℝ) * (z : ℝ)) := by
  have hlog_lin := eventually_log_rpow_le_rpow (B := 2 * A) (r := 1) (by linarith) zero_lt_one
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      2 ^ 60 ≤ z ∧ (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 60),
      tendsto_natCast_atTop_atTop.eventually hlog_lin] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz {j₀ Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj ↦ ?_⟩
  obtain ⟨hz60, hlog_le_z⟩ := hZ₀ z hz
  rw [Real.rpow_one] at hlog_le_z
  have hLz : (40 : ℝ) < Real.log (z : ℝ) := (forty_lt_log_of_two_pow_sixty_le hz60).1
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hz2_60 : ((2 ^ 60 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz60
  have hdvd := carmichael_smoothModulus_mul_dvd hQ₁ hQ₂ hdisj
  have hJj_pos : 0 < primeIntervalProd z * j₀ := mul_pos (primeIntervalProd_pos z) hj₀_pos
  have hle_Jj :
      (ArithmeticFunction.carmichael ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) : ℝ) ≤
        (primeIntervalProd z : ℝ) * (j₀ : ℝ) := by
    have hnat : ArithmeticFunction.carmichael ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) ≤
        primeIntervalProd z * j₀ := Nat.le_of_dvd hJj_pos hdvd
    exact_mod_cast hnat
  set P := (Finset.Icc ((z + 1) / 2) z).filter Nat.Prime
  have hJ_le_pow : (primeIntervalProd z : ℝ) ≤ (z : ℝ) ^ (P.card : ℝ) := by
    have hnat : primeIntervalProd z ≤ z ^ P.card := by
      rw [primeIntervalProd_def]
      calc ∏ r ∈ P, r ≤ ∏ _r ∈ P, z :=
            Finset.prod_le_prod fun r hr ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        _ = z ^ P.card := by simp
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hJ_le_exp : (primeIntervalProd z : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * (z : ℝ)) := by
    calc (primeIntervalProd z : ℝ) ≤ (z : ℝ) ^ (P.card : ℝ) := hJ_le_pow
      _ ≤ (z : ℝ) ^ (3 * (z : ℝ) / (4 * Real.log (z : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hz1 (primeInterval_card_upper_bound hz60)
      _ = Real.exp ((3 / 4 : ℝ) * (z : ℝ)) := by
          rw [Real.rpow_def_of_pos hz_pos]
          congr 1
          field_simp [hLz.ne']
  have hj₀_le_exp : (j₀ : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * (z : ℝ)) := by
    have hz_le_exp : (z : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * (z : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hz_pos.le) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      have hz800 : (800 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 800 ≤ z)
      nlinarith
    exact hj₀_le.trans (hlog_le_z.trans hz_le_exp)
  calc (ArithmeticFunction.carmichael ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) : ℝ)
      ≤ (primeIntervalProd z : ℝ) * (j₀ : ℝ) := hle_Jj
    _ ≤ Real.exp ((3 / 4 : ℝ) * (z : ℝ)) * Real.exp ((1 / 20 : ℝ) * (z : ℝ)) :=
        mul_le_mul hJ_le_exp hj₀_le_exp (by positivity) (by positivity)
    _ = Real.exp ((4 / 5 : ℝ) * (z : ℝ)) := by
        rw [← Real.exp_add]
        congr 1; ring

end Papers.arxiv_2409_16397
