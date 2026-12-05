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
public import Papers.arxiv_2409_16397.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2409_16397.CarmichaelFactors
import Papers.arxiv_2409_16397.PrimeSets
import Papers.arxiv_2409_16397.SmoothConstruction

/-!
# Construction of Carmichael Numbers with Fixed $\gcd(p - 1) = \nu$ and Main Theorem

This module completes Section 7 and the Main Theorem of Thomas Wright, *Carmichael numbers and
least common multiples of $p-1$* (`arXiv:2409.16397v1`, lines 383--415), together with the
$\nu = 0$ boundary evaluation:

- `disjoint_arithProgPrimeSet_one_two`: disjointness of $\mathcal{P}_{k_1}^{(1)}$ and
  $\mathcal{P}_{k_2}^{(2)}$ whenever $z \ge 1$ and $k_1 \neq k_2$.
- `carmichael_and_gcd_of_mem_carmichaelFactorSet`: every pair $n_1 \in F_1(z, Y)$ and
  $n_2 \in F_2(z, Y)$ is coprime and multiplies to a Carmichael number $n = n_1 n_2$ satisfying
  $K(n) = \gcd_{p \mid n}(p - 1) = \nu$.
- `injOn_mul_carmichaelFactorSet`: injectivity of $(n_1, n_2) \mapsto n_1 n_2$ on
  $F_1(z, Y) \times F_2(z, Y)$.
- `iterated_log_targetBoundX`: iterated-logarithm comparison identities for the parameter scale
  $X(z) = \mathrm{targetBoundX}(B, z)$.
- `carmichaelCountWithGcd_lower_bound_along_scale` and `carmichaelCountWithGcd_lower_bound`:
  conditional lower bound on $C_\nu(X)$ under Heath-Brown's least-prime conjecture
  (`Nat.HeathBrownLeastPrimeAPConjecture`) for every positive even integer $\nu \ge 2$ and every
  $\varepsilon > 0$, both along the explicit unbounded scale $X(z)$ and for all sufficiently large
  real $X$ (`∀ᶠ X : ℝ in Filter.atTop`).
- `carmichaelPrimeSubOneGcd_pos_of_isCarmichael` and `carmichaelCountWithGcd_zero_eq_zero`:
  verified counterexample showing $K(n) \ge 1$ for every Carmichael number $n$, so $C_0(X) = 0$
  for all $X \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2409_16397.disjoint_arithProgPrimeSet_one_two`
- `Papers.arxiv_2409_16397.carmichael_and_gcd_of_mem_carmichaelFactorSet`
- `Papers.arxiv_2409_16397.injOn_mul_carmichaelFactorSet`
- `Papers.arxiv_2409_16397.iterated_log_targetBoundX`
- `Papers.arxiv_2409_16397.carmichaelCountWithGcd_lower_bound_along_scale`
- `Papers.arxiv_2409_16397.carmichaelCountWithGcd_lower_bound`
- `Papers.arxiv_2409_16397.carmichaelPrimeSubOneGcd_pos_of_isCarmichael`
- `Papers.arxiv_2409_16397.carmichaelCountWithGcd_zero_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2409.16397v1`), Section 7 (lines 383--392):
  `iterated_log_targetBoundX`.
- `main.tex` (`arXiv:2409.16397v1`), Abstract, Section 1
  (`Main Theorem`, lines 84--87), and Section 7 (lines 393--414):
  `disjoint_arithProgPrimeSet_one_two`, `carmichael_and_gcd_of_mem_carmichaelFactorSet`,
  `injOn_mul_carmichaelFactorSet`, `carmichaelCountWithGcd_lower_bound_along_scale`,
  `carmichaelCountWithGcd_lower_bound`, `carmichaelPrimeSubOneGcd_pos_of_isCarmichael`,
  `carmichaelCountWithGcd_zero_eq_zero`.

## Formalization Notes

- **Positive even $\nu$**: the Abstract (line 31) and Main Theorem (line 85) state the lower bound
  for any even natural number $\nu$, which does not hold at $\nu = 0$ because every prime factor
  $p \mid n$ of a Carmichael number satisfies $p \ge 3$ and $K(n) \mid p - 1$, giving $K(n) \ge 1$
  and $C_0(X) = 0$ for all $X$ (`carmichaelCountWithGcd_zero_eq_zero`). We state the lower bound
  for positive even integers (`2 ≤ ν` and `Even ν`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16397

/-! ### 1. Disjointness of $\mathcal{P}_{k_1}^{(1)}$ and $\mathcal{P}_{k_2}^{(2)}$, Korselt
verification, and unique factorization of $n_1 n_2$ -/

private lemma squarefree_prod_primes_subset {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hprime
  rw [← hpf]
  exact Nat.squarefree_prod_primeFactors _

/-- For coprime auxiliary moduli $L_1, L_2 \neq 0$, positive $\nu$, $z \ge 1$, and coprime
multipliers $\gcd(k_1, k_2) = 1$, the arithmetic-progression prime sets $\mathcal{P}_{k_1}^{(1)}$
and $\mathcal{P}_{k_2}^{(2)}$ are disjoint. -/
theorem disjoint_arithProgPrimeSet_one_two {ν L₁ L₂ z k₁ k₂ : ℕ}
    (hν : 0 < ν) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hz : 1 ≤ z)
    (hL_cop : Nat.Coprime L₁ L₂) (hk_cop : Nat.Coprime k₁ k₂) :
    Disjoint (arithProgPrimeSet ν L₁ L₂ L₁ z k₁) (arithProgPrimeSet ν L₁ L₂ L₂ z k₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  obtain ⟨_, hk₁_cop, d₁, _, hd₁_card, hd₁_eq⟩ := (mem_arithProgPrimeSet_iff hL₁).mp hp₁
  obtain ⟨_, hk₂_cop, _, _, _, _⟩ := (mem_arithProgPrimeSet_iff hL₂).mp hp₂
  have hgcd := gcd_sub_one_eq_of_mem_arithProgPrimeSet hL₁ hL₂ hL_cop hk₁_cop hk₂_cop hk_cop
    hp₁ hp₂
  rw [Nat.gcd_self] at hgcd
  have hd₁k₁_eq : d₁ * k₁ = 1 := by
    have hmul : (d₁ * k₁) * ν = 1 * ν := by omega
    exact Nat.eq_of_mul_eq_mul_right hν hmul
  have hd₁_eq_one : d₁ = 1 := Nat.eq_one_of_mul_eq_one_right hd₁k₁_eq
  rw [hd₁_eq_one, Nat.primeFactors_one, Finset.card_empty] at hd₁_card
  omega

/-- Every pair of factors $n_1 \in F_1(z, Y)$ and $n_2 \in F_2(z, Y)$ satisfies
$\gcd(n_1, n_2) = 1$, produces a Carmichael number $n = n_1 n_2$, and achieves
$K(n_1 n_2) = \nu$. -/
theorem carmichael_and_gcd_of_mem_carmichaelFactorSet {ν L₁ L₂ z k₁ k₂ Y n₁ n₂ : ℕ}
    (hν : 0 < ν) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hz : 1 ≤ z)
    (hL_cop : Nat.Coprime L₁ L₂) (hk_cop : Nat.Coprime k₁ k₂)
    (hn₁ : n₁ ∈ carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y)
    (hn₂ : n₂ ∈ carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y) :
    Nat.Coprime n₁ n₂ ∧ (n₁ * n₂).IsCarmichael ∧ carmichaelPrimeSubOneGcd (n₁ * n₂) = ν := by
  have hdisj := disjoint_arithProgPrimeSet_one_two hν hL₁ hL₂ hz hL_cop hk_cop
  obtain ⟨S₁, hS₁_sub, hS₁_ne, _, hmod₁, hprod₁⟩ := mem_carmichaelFactorSet_iff.mp hn₁
  obtain ⟨S₂, hS₂_sub, hS₂_ne, _, hmod₂, hprod₂⟩ := mem_carmichaelFactorSet_iff.mp hn₂
  have hS₁_prime : ∀ p ∈ S₁, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₁).mp (hS₁_sub hp)).1
  have hS₂_prime : ∀ p ∈ S₂, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₂).mp (hS₂_sub hp)).1
  have hdisj_S : Disjoint S₁ S₂ := Disjoint.mono hS₁_sub hS₂_sub hdisj
  have hcop_n : Nat.Coprime n₁ n₂ := by
    rw [← hprod₁, ← hprod₂]
    refine Nat.Coprime.prod_left fun p₁ hp₁ ↦ Nat.Coprime.prod_right fun p₂ hp₂ ↦ ?_
    exact (Nat.coprime_primes (hS₁_prime p₁ hp₁) (hS₂_prime p₂ hp₂)).mpr fun heq ↦
      Finset.disjoint_left.mp hdisj_S hp₁ (heq ▸ hp₂)
  obtain ⟨p₁₀, hp₁₀⟩ := hS₁_ne
  obtain ⟨p₂₀, hp₂₀⟩ := hS₂_ne
  have hn₁_ge2 : 2 ≤ n₁ := by
    rw [← hprod₁]
    have hdvd : p₁₀ ∣ ∏ p ∈ S₁, p := Finset.dvd_prod_of_mem _ hp₁₀
    have hpos : 0 < ∏ p ∈ S₁, p := Finset.prod_pos fun p hp ↦ (hS₁_prime p hp).pos
    exact (hS₁_prime p₁₀ hp₁₀).two_le.trans (Nat.le_of_dvd hpos hdvd)
  have hn₂_ge2 : 2 ≤ n₂ := by
    rw [← hprod₂]
    have hdvd : p₂₀ ∣ ∏ p ∈ S₂, p := Finset.dvd_prod_of_mem _ hp₂₀
    have hpos : 0 < ∏ p ∈ S₂, p := Finset.prod_pos fun p hp ↦ (hS₂_prime p hp).pos
    exact (hS₂_prime p₂₀ hp₂₀).two_le.trans (Nat.le_of_dvd hpos hdvd)
  have hgt2 : 2 < n₁ * n₂ := by nlinarith
  have hnot_prime : ¬ (n₁ * n₂).Prime := Nat.not_prime_mul (by omega) (by omega)
  have hsf₁ : Squarefree n₁ := hprod₁ ▸ squarefree_prod_primes_subset hS₁_prime
  have hsf₂ : Squarefree n₂ := hprod₂ ▸ squarefree_prod_primes_subset hS₂_prime
  have hsf : Squarefree (n₁ * n₂) := (Nat.squarefree_mul hcop_n).mpr ⟨hsf₁, hsf₂⟩
  have hmod_prod : n₁ * n₂ ≡ 1 [MOD L₁ * L₂ * k₁ * k₂ * ν] := by
    rw [hprod₁] at hmod₁
    rw [hprod₂] at hmod₂
    simpa using hmod₁.mul hmod₂
  have hdvd_M_sub : L₁ * L₂ * k₁ * k₂ * ν ∣ n₁ * n₂ - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ n₁ * n₂)).mp hmod_prod.symm
  have hpf₁ : n₁.primeFactors = S₁ := hprod₁ ▸ Nat.primeFactors_prod hS₁_prime
  have hpf₂ : n₂.primeFactors = S₂ := hprod₂ ▸ Nat.primeFactors_prod hS₂_prime
  have hkorselt : ∀ p : ℕ, p.Prime → p ∣ n₁ * n₂ → p - 1 ∣ n₁ * n₂ - 1 := by
    intro p hp hp_dvd
    rcases hp.dvd_mul.mp hp_dvd with hdvd₁ | hdvd₂
    · have hp_mem₁ : p ∈ S₁ := by
        rw [← hpf₁]
        exact Nat.mem_primeFactors.mpr ⟨hp, hdvd₁, by omega⟩
      obtain ⟨_, _, d₁, hd₁_dvd, _, hd₁_eq⟩ := (mem_arithProgPrimeSet_iff hL₁).mp (hS₁_sub hp_mem₁)
      have hp_sub : p - 1 = d₁ * k₁ * ν := by omega
      have hdvd_M : p - 1 ∣ L₁ * L₂ * k₁ * k₂ * ν := by
        rw [hp_sub]
        refine ⟨(L₁ / d₁) * L₂ * k₂, ?_⟩
        have hL₁_eq : d₁ * (L₁ / d₁) = L₁ := Nat.mul_div_cancel' hd₁_dvd
        calc L₁ * L₂ * k₁ * k₂ * ν
            = (d₁ * (L₁ / d₁)) * L₂ * k₁ * k₂ * ν := by rw [hL₁_eq]
          _ = d₁ * k₁ * ν * (L₁ / d₁ * L₂ * k₂) := by ring
      exact hdvd_M.trans hdvd_M_sub
    · have hp_mem₂ : p ∈ S₂ := by
        rw [← hpf₂]
        exact Nat.mem_primeFactors.mpr ⟨hp, hdvd₂, by omega⟩
      obtain ⟨_, _, d₂, hd₂_dvd, _, hd₂_eq⟩ := (mem_arithProgPrimeSet_iff hL₂).mp (hS₂_sub hp_mem₂)
      have hp_sub : p - 1 = d₂ * k₂ * ν := by omega
      have hdvd_M : p - 1 ∣ L₁ * L₂ * k₁ * k₂ * ν := by
        rw [hp_sub]
        refine ⟨(L₂ / d₂) * L₁ * k₁, ?_⟩
        have hL₂_eq : d₂ * (L₂ / d₂) = L₂ := Nat.mul_div_cancel' hd₂_dvd
        calc L₁ * L₂ * k₁ * k₂ * ν
            = L₁ * (d₂ * (L₂ / d₂)) * k₁ * k₂ * ν := by rw [hL₂_eq]
          _ = d₂ * k₂ * ν * (L₂ / d₂ * L₁ * k₁) := by ring
      exact hdvd_M.trans hdvd_M_sub
  have hcarm : (n₁ * n₂).IsCarmichael :=
    (korselt_criterion (n₁ * n₂)).mpr ⟨hgt2, hnot_prime, hsf, hkorselt⟩
  obtain ⟨_, hk₁_cop, _, _, _, _⟩ := (mem_arithProgPrimeSet_iff hL₁).mp (hS₁_sub hp₁₀)
  obtain ⟨_, hk₂_cop, _, _, _, _⟩ := (mem_arithProgPrimeSet_iff hL₂).mp (hS₂_sub hp₂₀)
  have hK : carmichaelPrimeSubOneGcd (n₁ * n₂) = ν :=
    carmichaelPrimeSubOneGcd_mul_eq_of_pairwise_gcd
      (S₁ := arithProgPrimeSet ν L₁ L₂ L₁ z k₁)
      (S₂ := arithProgPrimeSet ν L₁ L₂ L₂ z k₂)
      (by omega) (by omega) hcop_n
      (fun p hp ↦ hS₁_sub (hpf₁ ▸ hp))
      (fun p hp ↦ hS₂_sub (hpf₂ ▸ hp))
      (fun q₁ hq₁ q₂ hq₂ ↦
        gcd_sub_one_eq_of_mem_arithProgPrimeSet hL₁ hL₂ hL_cop hk₁_cop hk₂_cop hk_cop hq₁ hq₂)
  exact ⟨hcop_n, hcarm, hK⟩

/-- Multiplication `(n₁, n₂) ↦ n₁ * n₂` is injective on $F_1(z, Y) \times F_2(z, Y)$ whenever
$\gcd(L_1, L_2) = 1$, $\gcd(k_1, k_2) = 1$, $\nu > 0$, and $z \ge 1$. -/
theorem injOn_mul_carmichaelFactorSet {ν L₁ L₂ z k₁ k₂ Y : ℕ}
    (hν : 0 < ν) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hz : 1 ≤ z)
    (hL_cop : Nat.Coprime L₁ L₂) (hk_cop : Nat.Coprime k₁ k₂) :
    Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
      (((carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y ×ˢ
        carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  have hdisj := disjoint_arithProgPrimeSet_one_two hν hL₁ hL₂ hz hL_cop hk_cop
  set P₁ := arithProgPrimeSet ν L₁ L₂ L₁ z k₁
  rintro ⟨n₁, n₂⟩ hmem ⟨m₁, m₂⟩ hmem' hmul_eq
  dsimp only at hmul_eq
  have hmem_fin : (n₁, n₂) ∈
      carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y ×ˢ
        carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y := hmem
  have hmem'_fin : (m₁, m₂) ∈
      carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y ×ˢ
        carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y := hmem'
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_product.mp hmem_fin
  obtain ⟨hm₁, hm₂⟩ := Finset.mem_product.mp hmem'_fin
  dsimp only at hn₁ hn₂ hm₁ hm₂
  obtain ⟨hcop_n, _, _⟩ := carmichael_and_gcd_of_mem_carmichaelFactorSet hν hL₁ hL₂ hz
    hL_cop hk_cop hn₁ hn₂
  obtain ⟨hcop_m, _, _⟩ := carmichael_and_gcd_of_mem_carmichaelFactorSet hν hL₁ hL₂ hz
    hL_cop hk_cop hm₁ hm₂
  obtain ⟨S₁, hS₁_sub, _, _, _, hprod₁⟩ := mem_carmichaelFactorSet_iff.mp hn₁
  obtain ⟨S₂, hS₂_sub, _, _, _, hprod₂⟩ := mem_carmichaelFactorSet_iff.mp hn₂
  obtain ⟨T₁, hT₁_sub, _, _, _, hprodT₁⟩ := mem_carmichaelFactorSet_iff.mp hm₁
  obtain ⟨T₂, hT₂_sub, _, _, _, hprodT₂⟩ := mem_carmichaelFactorSet_iff.mp hm₂
  have hS₁_prime : ∀ p ∈ S₁, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₁).mp (hS₁_sub hp)).1
  have hS₂_prime : ∀ p ∈ S₂, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₂).mp (hS₂_sub hp)).1
  have hT₁_prime : ∀ p ∈ T₁, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₁).mp (hT₁_sub hp)).1
  have hT₂_prime : ∀ p ∈ T₂, p.Prime :=
    fun p hp ↦ ((mem_arithProgPrimeSet_iff hL₂).mp (hT₂_sub hp)).1
  have hpf_n₁ : n₁.primeFactors = S₁ := by rw [← hprod₁]; exact Nat.primeFactors_prod hS₁_prime
  have hpf_n₂ : n₂.primeFactors = S₂ := by rw [← hprod₂]; exact Nat.primeFactors_prod hS₂_prime
  have hpf_m₁ : m₁.primeFactors = T₁ := by rw [← hprodT₁]; exact Nat.primeFactors_prod hT₁_prime
  have hpf_m₂ : m₂.primeFactors = T₂ := by rw [← hprodT₂]; exact Nat.primeFactors_prod hT₂_prime
  have hdisj_S₂ : S₂ ∩ P₁ = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hS₂_sub hdisj.symm)
  have hdisj_T₂ : T₂ ∩ P₁ = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hT₂_sub hdisj.symm)
  have hfilter_n : (n₁ * n₂).primeFactors ∩ P₁ = S₁ := by
    rw [Nat.Coprime.primeFactors_mul hcop_n, hpf_n₁, hpf_n₂, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr hS₁_sub, hdisj_S₂, Finset.union_empty]
  have hfilter_m : (m₁ * m₂).primeFactors ∩ P₁ = T₁ := by
    rw [Nat.Coprime.primeFactors_mul hcop_m, hpf_m₁, hpf_m₂, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr hT₁_sub, hdisj_T₂, Finset.union_empty]
  have hST₁ : S₁ = T₁ := by rw [← hfilter_n, hmul_eq, hfilter_m]
  have hn₁_eq_m₁ : n₁ = m₁ := by rw [← hprod₁, hST₁, hprodT₁]
  subst hn₁_eq_m₁
  have hn₁_pos : 0 < n₁ := by
    rw [← hprod₁]
    exact Finset.prod_pos fun p hp ↦ (hS₁_prime p hp).pos
  have hn₂_eq_m₂ : n₂ = m₂ := Nat.eq_of_mul_eq_mul_left hn₁_pos hmul_eq
  exact Prod.ext rfl hn₂_eq_m₂

/-! ### 2. Iterated-logarithm asymptotics for $X(z) = \mathrm{targetBoundX}(A + \frac{1}{2}, z)$ -/

private lemma log_bounds_of_ge_28 {z : ℕ} (hz28 : 28 ≤ z) :
    (0 : ℝ) < (z : ℝ) ∧ (1 : ℝ) ≤ (z : ℝ) ∧ Real.exp 1 ≤ Real.log (z : ℝ) ∧
      (1 : ℝ) < Real.log (z : ℝ) ∧ 0 < Real.log (z : ℝ) ∧
      (1 : ℝ) ≤ Real.log (Real.log (z : ℝ)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hz28R : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz28
  have hz_ge_ee : Real.exp (Real.exp 1) ≤ (z : ℝ) := by
    calc Real.exp (Real.exp 1) ≤ Real.exp 3 :=
          Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
      _ = (Real.exp 1) ^ 3 := by simp
      _ ≤ (3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
      _ ≤ (z : ℝ) := by linarith
  have hlog_ge_e : Real.exp 1 ≤ Real.log (z : ℝ) := (Real.le_log_iff_exp_le hz_pos).mpr hz_ge_ee
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  exact ⟨hz_pos, hz1, hlog_ge_e, hlog_gt1, hlog_pos,
    (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge_e⟩

/-- Iterated-logarithm bounds for the parameter scale $X(z) = \mathrm{targetBoundX}(B, z)$:
for any $B \ge 2$ and $\eta > 0$, for all sufficiently large $z$:
- $\log X(z) = 2 z^{z+1} \bigl((\log z)^2 + 2 B \log \log z\bigr)$,
- $z \log z \le \log \log X(z) \le (z + 4) \log z$,
- $(1 - \eta) \log z \le \log \log \log X(z) \le (1 + \eta) \log z$,
- $(1 - \eta) \log \log z \le \log \log \log \log X(z) \le (1 + \eta) \log \log z$. -/
theorem iterated_log_targetBoundX {B : ℝ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := targetBoundX B z
      Real.log X =
        2 * (z : ℝ) ^ (z + 1) * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) ∧
      (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log X) ∧
      Real.log (Real.log X) ≤ ((z : ℝ) + 4) * Real.log (z : ℝ) ∧
      0 < Real.log (Real.log (Real.log X)) ∧
      (1 - η) * Real.log (z : ℝ) ≤ Real.log (Real.log (Real.log X)) ∧
      Real.log (Real.log (Real.log X)) ≤ (1 + η) * Real.log (z : ℝ) ∧
      (1 - η) * Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (Real.log X))) ∧
      Real.log (Real.log (Real.log (Real.log X))) ≤ (1 + η) * Real.log (Real.log (z : ℝ)) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_atTop := Real.tendsto_log_atTop.comp hlog_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    hlog_atTop.eventually (Filter.eventually_ge_atTop (max (2 * B + 1) (2 / η))),
    hllog_atTop.eventually (Filter.eventually_ge_atTop (max 2 (2 / η))),
    h2.eventually (eventually_lt_nhds (half_pos hη))] with
    z hz28 hlog_ge hllog_ge hrat
  dsimp only [Function.comp_apply] at hlog_ge hllog_ge hrat
  obtain ⟨hz_pos, _, _, hlog_gt1, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hz28R : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := by linarith
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  set X := targetBoundX B z
  have hlogX :
      Real.log X =
        2 * (z : ℝ) ^ (z + 1) * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) := by
    dsimp [X]
    rw [targetBoundX_def, Real.log_rpow hz_pos]
    field_simp [hlog_pos.ne']
  have hquad_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)) := by
    have hsq : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 := one_le_pow₀ hlog_gt1.le
    have hterm : 0 ≤ 2 * B * Real.log (Real.log (z : ℝ)) := by positivity
    linarith
  have h2B_le : 2 * B + 1 ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hlog_ge
  have hquad_le_pow3 :
      2 * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) ≤ (z : ℝ) ^ 3 := by
    have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    have h1a : 2 * B * Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ) - 1) * Real.log (z : ℝ) :=
      calc 2 * B * Real.log (Real.log (z : ℝ))
          ≤ (Real.log (z : ℝ) - 1) * Real.log (Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hll_pos.le
        _ ≤ (Real.log (z : ℝ) - 1) * Real.log (z : ℝ) :=
            mul_le_mul_of_nonneg_left hll_le_log (by linarith)
    have h1b :
        2 * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) ≤
          4 * (Real.log (z : ℝ)) ^ 2 := by
      have hexp :
          (Real.log (z : ℝ) - 1) * Real.log (z : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 := by
        calc (Real.log (z : ℝ) - 1) * Real.log (z : ℝ)
            = (Real.log (z : ℝ)) ^ 2 - Real.log (z : ℝ) := by ring
          _ ≤ (Real.log (z : ℝ)) ^ 2 := by linarith
      linarith
    have hsq_le : (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_z 2
    calc 2 * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)))
        ≤ 4 * (Real.log (z : ℝ)) ^ 2 := h1b
      _ ≤ 4 * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ ≤ (z : ℝ) * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (z : ℝ) ^ 3 := by ring
  have hlogX_lo : (z : ℝ) ^ z ≤ Real.log X := by
    rw [hlogX, pow_succ (z : ℝ) z]
    calc (z : ℝ) ^ z = 1 * (z : ℝ) ^ z * 1 := by ring
      _ ≤ 2 * ((z : ℝ) ^ z * (z : ℝ)) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) := by
          have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by linarith
          have hzz_ge : (z : ℝ) ^ z ≤ (z : ℝ) ^ z * (z : ℝ) :=
            le_mul_of_one_le_right (by positivity) hz_ge1
          exact mul_le_mul (mul_le_mul (by norm_num) hzz_ge (by positivity) (by norm_num))
            hquad_ge1 (by norm_num) (by positivity)
  have hlogX_hi : Real.log X ≤ (z : ℝ) ^ (z + 4) := by
    rw [hlogX]
    calc 2 * (z : ℝ) ^ (z + 1) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)))
        = (z : ℝ) ^ (z + 1) *
            (2 * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)))) := by ring
      _ ≤ (z : ℝ) ^ (z + 1) * (z : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hquad_le_pow3 (by positivity)
      _ = (z : ℝ) ^ (z + 4) := by rw [← pow_add]
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (pow_pos hz_pos z) hlogX_lo
  have hllX_lo : (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log X) := by
    calc (z : ℝ) * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ z) := (Real.log_pow (z : ℝ) z).symm
      _ ≤ Real.log (Real.log X) := Real.log_le_log (pow_pos hz_pos z) hlogX_lo
  have hllX_hi : Real.log (Real.log X) ≤ ((z : ℝ) + 4) * Real.log (z : ℝ) := by
    calc Real.log (Real.log X) ≤ Real.log ((z : ℝ) ^ (z + 4)) :=
          Real.log_le_log hlogX_pos hlogX_hi
      _ = ((z + 4 : ℕ) : ℝ) * Real.log (z : ℝ) := Real.log_pow (z : ℝ) (z + 4)
      _ = ((z : ℝ) + 4) * Real.log (z : ℝ) := by push_cast; ring
  have hllX_pos : 0 < Real.log (Real.log X) :=
    lt_of_lt_of_le (mul_pos hz_pos hlog_pos) hllX_lo
  have hl3X_lo_raw :
      Real.log (z : ℝ) + Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log X)) := by
    calc Real.log (z : ℝ) + Real.log (Real.log (z : ℝ))
        = Real.log ((z : ℝ) * Real.log (z : ℝ)) :=
            (Real.log_mul hz_pos.ne' hlog_pos.ne').symm
      _ ≤ Real.log (Real.log (Real.log X)) := Real.log_le_log (mul_pos hz_pos hlog_pos) hllX_lo
  have hl3X_hi_raw :
      Real.log (Real.log (Real.log X)) ≤
        Real.log (z : ℝ) + Real.log (Real.log (z : ℝ)) + 1 := by
    have hz4_le : (z : ℝ) + 4 ≤ 2 * (z : ℝ) := by linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_e).le
    calc Real.log (Real.log (Real.log X))
        ≤ Real.log (((z : ℝ) + 4) * Real.log (z : ℝ)) :=
            Real.log_le_log hllX_pos hllX_hi
      _ ≤ Real.log ((2 * (z : ℝ)) * Real.log (z : ℝ)) :=
            Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hz4_le hlog_pos.le)
      _ = Real.log 2 + Real.log (z : ℝ) + Real.log (Real.log (z : ℝ)) := by
            rw [Real.log_mul (by positivity) hlog_pos.ne', Real.log_mul (by norm_num) hz_pos.ne']
      _ ≤ Real.log (z : ℝ) + Real.log (Real.log (z : ℝ)) + 1 := by linarith
  have hl3X_pos : 0 < Real.log (Real.log (Real.log X)) :=
    lt_of_lt_of_le (by positivity) hl3X_lo_raw
  have hll_div_lt : Real.log (Real.log (z : ℝ)) < (η / 2) * Real.log (z : ℝ) := by
    have hmul := (div_lt_iff₀ hlog_pos).mp hrat
    linarith
  have h1_le_half_eta_log : 1 ≤ (η / 2) * Real.log (z : ℝ) := by
    have h2_eta : 2 / η ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hlog_ge
    have hmul := (div_le_iff₀ hη).mp h2_eta
    linarith
  have hl3X_lo : (1 - η) * Real.log (z : ℝ) ≤ Real.log (Real.log (Real.log X)) := by
    have : (1 - η) * Real.log (z : ℝ) ≤ Real.log (z : ℝ) := by
      have : 0 ≤ η * Real.log (z : ℝ) := by positivity
      linarith
    linarith
  have hl3X_hi : Real.log (Real.log (Real.log X)) ≤ (1 + η) * Real.log (z : ℝ) := by
    linarith
  have hl4X_lo :
      (1 - η) * Real.log (Real.log (z : ℝ)) ≤
        Real.log (Real.log (Real.log (Real.log X))) := by
    have h1 : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (Real.log X))) := by
      refine Real.log_le_log hlog_pos ?_
      linarith
    have h2 : 0 ≤ η * Real.log (Real.log (z : ℝ)) := by positivity
    linarith
  have hl4X_hi :
      Real.log (Real.log (Real.log (Real.log X))) ≤
        (1 + η) * Real.log (Real.log (z : ℝ)) := by
    have hl3_le_2log : Real.log (Real.log (Real.log X)) ≤ 2 * Real.log (z : ℝ) := by
      have h1_le_log : 1 ≤ Real.log (z : ℝ) := hlog_gt1.le
      have hll_plus1 : Real.log (Real.log (z : ℝ)) + 1 ≤ Real.log (z : ℝ) := by
        have hsub := Real.log_le_sub_one_of_pos hlog_pos
        linarith
      linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_e).le
    have h1_le_eta_ll : 1 ≤ η * Real.log (Real.log (z : ℝ)) := by
      have h2_eta : 2 / η ≤ Real.log (Real.log (z : ℝ)) := (le_max_right _ _).trans hllog_ge
      have hmul := (div_le_iff₀ hη).mp h2_eta
      linarith
    calc Real.log (Real.log (Real.log (Real.log X)))
        ≤ Real.log (2 * Real.log (z : ℝ)) := Real.log_le_log hl3X_pos hl3_le_2log
      _ = Real.log 2 + Real.log (Real.log (z : ℝ)) := Real.log_mul (by norm_num) hlog_pos.ne'
      _ ≤ 1 + Real.log (Real.log (z : ℝ)) := by linarith
      _ ≤ η * Real.log (Real.log (z : ℝ)) + Real.log (Real.log (z : ℝ)) := by linarith
      _ = (1 + η) * Real.log (Real.log (z : ℝ)) := by ring
  exact ⟨hlogX, hllX_lo, hllX_hi, hl3X_pos, hl3X_lo, hl3X_hi, hl4X_lo, hl4X_hi⟩

private lemma tendsto_targetBoundX {B : ℝ} (hB : 2 ≤ B) :
    Filter.Tendsto (targetBoundX B) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 28] with z hz28
  obtain ⟨_, hz1, _, hlog_gt1, _, _⟩ := log_bounds_of_ge_28 hz28
  have hll_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := Real.log_nonneg hlog_gt1.le
  have hexp_ge1 :
      (1 : ℝ) ≤
        (2 : ℝ) * (z : ℝ) ^ (z + 1) *
          (Real.log (z : ℝ) +
            2 * B * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) * (z : ℝ) ^ (z + 1) := by
      have : (1 : ℝ) ≤ (z : ℝ) ^ (z + 1) := one_le_pow₀ hz1
      linarith
    have h2 :
        (1 : ℝ) ≤ Real.log (z : ℝ) +
          2 * B * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) := by
      have : 0 ≤ 2 * B * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ targetBoundX B z := by
        rw [targetBoundX_def]
        exact Real.rpow_le_rpow_of_exponent_le hz1 hexp_ge1

private lemma log_targetBoundX_succ_lt_mul_pow_two_mul {B : ℝ} (hB : 2 ≤ B) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (targetBoundX B (z + 1)) <
        2 * ((z ^ (2 * z) : ℕ) : ℝ) *
          ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
            2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
  have hsucc_it :=
    (Filter.tendsto_add_atTop_nat 1).eventually (iterated_log_targetBoundX hB zero_lt_one)
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    hsucc_it,
    hlog_atTop.eventually (Filter.eventually_ge_atTop (2 * B + 1))] with z hz28 hit1 hlogB
  dsimp only [Function.comp_apply] at hit1 hlogB
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  obtain ⟨hz1_pos, hz1_1, _, hlog1_gt1, hlog1_pos, hll1_ge1⟩ :=
    log_bounds_of_ge_28 (by omega : 28 ≤ z + 1)
  obtain ⟨hlogX1, _, _, _, _, _, _, _⟩ := hit1
  have hz28R : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz28
  have hlog1_le_z1 : Real.log ((z + 1 : ℕ) : ℝ) ≤ ((z + 1 : ℕ) : ℝ) :=
    (Real.log_le_sub_one_of_pos hz1_pos).trans (by linarith)
  have hll1_le_log1 : Real.log (Real.log ((z + 1 : ℕ) : ℝ)) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog1_pos).trans (by linarith)
  have hlog1_ge_log : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log hz_pos (by push_cast; linarith)
  have hquad1_le :
      (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 + 2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)) ≤
        2 * ((z + 1 : ℕ) : ℝ) ^ 2 := by
    have h2B_le : 2 * B ≤ Real.log ((z + 1 : ℕ) : ℝ) := by linarith
    have hterm :
        2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)) ≤ (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 := by
      calc 2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ))
          ≤ Real.log ((z + 1 : ℕ) : ℝ) * Real.log ((z + 1 : ℕ) : ℝ) :=
            mul_le_mul h2B_le hll1_le_log1 (by linarith) hlog1_pos.le
        _ = (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 := (sq _).symm
    have hsq_le : (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 ≤ ((z + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog1_pos.le hlog1_le_z1 2
    linarith
  have hlogX1_le : Real.log (targetBoundX B (z + 1)) ≤ 4 * ((z + 1 : ℕ) : ℝ) ^ (z + 4) := by
    rw [hlogX1]
    calc 2 * ((z + 1 : ℕ) : ℝ) ^ (z + 1 + 1) *
            ((Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 +
              2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)))
        ≤ 2 * ((z + 1 : ℕ) : ℝ) ^ (z + 2) * (2 * ((z + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad1_le (by positivity)
      _ = 4 * (((z + 1 : ℕ) : ℝ) ^ (z + 2) * ((z + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ = 4 * ((z + 1 : ℕ) : ℝ) ^ (z + 4) := by rw [← pow_add]
  have hpow_lt : 4 * (z + 1) ^ (z + 4) < 2 * z ^ (2 * z + 1) := by
    have h2_pow : 2 ^ (z + 5) < z ^ (z - 3) := by
      have h1 : 2 ^ (z + 5) ≤ 2 ^ (4 * (z - 3)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (4 * (z - 3)) = 16 ^ (z - 3) := by
        rw [pow_mul]; norm_num
      have h3 : 16 ^ (z - 3) < z ^ (z - 3) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    have hstep1 : 4 * (z + 1) ^ (z + 4) ≤ 2 * (2 ^ (z + 5) * z ^ (z + 4)) := by
      have hsub : (z + 1) ^ (z + 4) ≤ (2 * z) ^ (z + 4) :=
        Nat.pow_le_pow_left (by omega) (z + 4)
      rw [mul_pow] at hsub
      have h4 : 4 * (2 ^ (z + 4) * z ^ (z + 4)) = 2 * (2 ^ (z + 5) * z ^ (z + 4)) := by
        rw [pow_succ]; ring
      calc 4 * (z + 1) ^ (z + 4) ≤ 4 * (2 ^ (z + 4) * z ^ (z + 4)) :=
            Nat.mul_le_mul_left 4 hsub
        _ = 2 * (2 ^ (z + 5) * z ^ (z + 4)) := h4
    have hstep2 : 2 ^ (z + 5) * z ^ (z + 4) < z ^ (2 * z + 1) := by
      have hexp : (z - 3) + (z + 4) = 2 * z + 1 := by omega
      calc 2 ^ (z + 5) * z ^ (z + 4) < z ^ (z - 3) * z ^ (z + 4) :=
            Nat.mul_lt_mul_of_pos_right h2_pow (Nat.pow_pos (by omega))
        _ = z ^ ((z - 3) + (z + 4)) := (pow_add z _ _).symm
        _ = z ^ (2 * z + 1) := by rw [hexp]
    omega
  have hpow_ltR : 4 * ((z + 1 : ℕ) : ℝ) ^ (z + 4) < 2 * (z : ℝ) ^ (2 * z + 1) := by
    exact_mod_cast hpow_lt
  have hfactor_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)) := by
    have hsq : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 := one_le_pow₀ hlog_gt1.le
    have hterm : 0 ≤ 2 * B * Real.log (Real.log (z : ℝ)) := by positivity
    linarith
  have hrhs_ge :
      2 * (z : ℝ) ^ (2 * z + 1) ≤
        2 * ((z ^ (2 * z) : ℕ) : ℝ) *
          ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
            2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    push_cast
    calc 2 * (z : ℝ) ^ (2 * z + 1)
        = 2 * (z : ℝ) ^ (2 * z) * (z : ℝ) * 1 := by rw [pow_succ]; ring
      _ ≤ 2 * (z : ℝ) ^ (2 * z) * (z : ℝ) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hfactor_ge1 (by positivity)
      _ = 2 * (z : ℝ) ^ (2 * z) *
            ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
              2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by ring
  exact (hlogX1_le.trans_lt hpow_ltR).trans_le hrhs_ge

private lemma interval_coef_bound {ε η : ℝ} (hη_pos : 0 < η)
    (hη_le_quarter : η ≤ 1 / 4) (hη_le_eps : η ≤ ε / (24 + 8 * ε)) (hε : 0 < ε) :
    2 + ε / 2 ≤ (2 + ε) * ((1 - η) / (1 + 3 * η)) := by
  have h1_add_3eta_pos : 0 < 1 + 3 * η := by linarith
  have hmul : η * (24 + 8 * ε) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le_eps
  have hprod : (2 + ε / 2) * (1 + 3 * η) ≤ (2 + ε) * (1 - η) := by
    have hexp :
        (2 + ε) * (1 - η) - (2 + ε / 2) * (1 + 3 * η) =
          ε / 2 - η * (8 + (5 / 2) * ε) := by ring
    have hsmall : η * (8 + (5 / 2) * ε) ≤ ε / 2 := by
      have h1 : 8 + (5 / 2) * ε ≤ (24 + 8 * ε) / 2 := by linarith
      calc η * (8 + (5 / 2) * ε)
          ≤ η * ((24 + 8 * ε) / 2) := mul_le_mul_of_nonneg_left h1 hη_pos.le
        _ = (η * (24 + 8 * ε)) / 2 := by ring
        _ ≤ ε / 2 := by linarith
    linarith
  have hdiv : 2 + ε / 2 ≤ ((2 + ε) * (1 - η)) / (1 + 3 * η) :=
    (le_div_iff₀ h1_add_3eta_pos).mpr hprod
  rwa [mul_div_assoc] at hdiv

private lemma interval_log_bound_step
    {B ε X : ℝ} {z t : ℕ}
    (hB : 2 ≤ B) (hε : 0 < ε) (hz28 : 28 ≤ z)
    (hz_eps : Nat.ceil (8 / ε) + 4 ≤ z)
    (hlog_2B : 2 * B ≤ Real.log (z : ℝ))
    (hlog_B : 4 * B / (ε / 8) + 1 ≤ Real.log (z : ℝ))
    (hcoef_lt : Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) < 1 / (2 + ε / 2))
    (hX_pos : 0 < X) (hlogX_pos : 0 < Real.log X)
    (ht_lo : z ^ z ≤ t)
    (hlogX_lt : Real.log X < 2 * ((t + 1 : ℕ) : ℝ) *
      ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 + 2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))))
    (hpen_ge :
      (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) ≤
        (2 + ε) *
          (Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)))) :
    X ^ (1 - (2 + ε) * (Real.log (Real.log (Real.log (Real.log X))) /
        Real.log (Real.log (Real.log X)))) ≤
      (z : ℝ) ^ ((2 : ℝ) * (t : ℝ) * (z : ℝ) *
        (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)))) := by
  obtain ⟨hz_pos, _, _, _, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := by linarith
  obtain ⟨M, hM_def⟩ :
      ∃ M : ℝ, M = (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
        2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ)) := ⟨_, rfl⟩
  rw [← hM_def] at hlogX_lt
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  have h2B_prod :
      2 * B * Real.log (Real.log (z : ℝ)) ≤
        (ε / 8) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by
    have h4B : 4 * B / (ε / 8) ≤ Real.log (z : ℝ) := by linarith
    have h2B_le : 2 * B ≤ (ε / 8) * Real.log (z : ℝ) := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 8)).mp h4B
      linarith
    calc 2 * B * Real.log (Real.log (z : ℝ))
        ≤ ((ε / 8) * Real.log (z : ℝ)) * Real.log (Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_right h2B_le hll_pos.le
      _ = (ε / 8) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by ring
  have hlogX_step1 :
      (1 - (2 + ε) *
          (Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)))) *
        Real.log X ≤
      (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) * Real.log X :=
    mul_le_mul_of_nonneg_right (by linarith) hlogX_pos.le
  have hht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := (Nat.one_le_pow z z (by omega)).trans ht_lo
    exact_mod_cast this
  have hcoef_nn :
      0 ≤ 1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hcoef_lt (by positivity : (0 : ℝ) < 2 + ε / 2)
    rw [mul_one_div_cancel (by positivity : (2 + ε / 2 : ℝ) ≠ 0)] at hmul
    linarith
  have hcoef_le_1 :
      1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) ≤ 1 := by
    have : 0 ≤ (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by positivity
    linarith
  have hz_ge_8eps : 8 / ε ≤ (z : ℝ) := by
    have hce : (Nat.ceil (8 / ε) : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (8 / ε) ≤ z)
    exact (Nat.le_ceil (8 / ε)).trans hce
  have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hM_le_2 : M ≤ 2 * (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
    have hterm :
        2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ)) ≤ (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
      calc 2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))
          = (z : ℝ) * (2 * B * Real.log (Real.log (z : ℝ))) := by ring
        _ ≤ (z : ℝ) * (Real.log (z : ℝ) * Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hlog_2B hll_le_log hll_pos.le hlog_pos.le) hz_pos.le
        _ = (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by ring
    rw [hM_def]; linarith
  have h1_M_le_gap :
      M ≤ (ε / 8) * (t : ℝ) * (z : ℝ) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by
    have h2z_le_t : 2 * (z : ℝ) * (z : ℝ) ≤ (t : ℝ) := by
      have h2z2_nat : 2 * z * z ≤ z ^ z := by
        have h1 : 2 * z * z ≤ z * z * z := by nlinarith
        have h2 : z * z * z = z ^ 3 := by ring
        have h3 : z ^ 3 ≤ z ^ z := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcast : (2 * (z : ℝ) * (z : ℝ)) ≤ (z : ℝ) ^ z := by exact_mod_cast h2z2_nat
      have ht_ge : (z : ℝ) ^ z ≤ (t : ℝ) := by exact_mod_cast ht_lo
      exact hcast.trans ht_ge
    have h2log_le_eps_t : 2 * Real.log (z : ℝ) ≤ (ε / 8) * (t : ℝ) := by
      have h1 : 1 ≤ (ε / 8) * (z : ℝ) := by
        have hmul := (div_le_iff₀ hε).mp hz_ge_8eps
        linarith
      calc 2 * Real.log (z : ℝ) ≤ 2 * (z : ℝ) := by linarith
        _ = 1 * (2 * (z : ℝ)) := (one_mul _).symm
        _ ≤ ((ε / 8) * (z : ℝ)) * (2 * (z : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (ε / 8) * (2 * (z : ℝ) * (z : ℝ)) := by ring
        _ ≤ (ε / 8) * (t : ℝ) := mul_le_mul_of_nonneg_left h2z_le_t (by positivity)
    calc M ≤ 2 * (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := hM_le_2
      _ = (2 * Real.log (z : ℝ)) * ((z : ℝ) * Real.log (z : ℝ)) := by ring
      _ ≤ ((ε / 8) * (t : ℝ)) * ((z : ℝ) * Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_right h2log_le_eps_t (by positivity)
      _ = ((ε / 8) * (t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) * 1 := by ring
      _ ≤ ((ε / 8) * (t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) * Real.log (Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hll_ge1 (by positivity)
      _ = (ε / 8) * (t : ℝ) * (z : ℝ) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by
          ring
  have hlog_lhs_le :
      (1 - (2 + ε) *
          (Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)))) *
        Real.log X ≤
      ((2 : ℝ) * (t : ℝ) * (z : ℝ) *
          (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)))) *
        Real.log (z : ℝ) := by
    have hstep_t :
        (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) * Real.log X ≤
          (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
              (2 * (t : ℝ) * M) + 2 * M := by
      have hmul :
          (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) * Real.log X ≤
            (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
              (2 * ((t + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hlogX_lt.le hcoef_nn
      have hexp :
          (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
              (2 * ((t + 1 : ℕ) : ℝ) * M) =
            (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
                (2 * (t : ℝ) * M) +
              (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) * (2 * M) := by
        push_cast; ring
      have htail :
          (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) * (2 * M) ≤
            2 * M :=
        mul_le_of_le_one_left (by positivity) hcoef_le_1
      linarith
    have hstep2 :
        (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) ≤
        (Real.log (z : ℝ) - (2 + 3 * ε / 8) * Real.log (Real.log (z : ℝ))) *
          Real.log (z : ℝ) := by
      have hexp1 :
          (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) =
          (Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)) -
            (2 + ε / 2) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) -
            (2 + ε / 2) * 2 * B * (Real.log (Real.log (z : ℝ))) ^ 2 / Real.log (z : ℝ) := by
        field_simp [hlog_pos.ne']
        ring
      have hnonneg_tail :
          0 ≤ (2 + ε / 2) * 2 * B * (Real.log (Real.log (z : ℝ))) ^ 2 / Real.log (z : ℝ) := by
        positivity
      have hrhs_expand :
          (Real.log (z : ℝ) - (2 + 3 * ε / 8) * Real.log (Real.log (z : ℝ))) * Real.log (z : ℝ) =
            (Real.log (z : ℝ)) ^ 2 -
              (2 + 3 * ε / 8) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by ring
      rw [hexp1, hrhs_expand]
      linarith
    have hmain :
        (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
            (2 * (t : ℝ) * M) ≤
          2 * (t : ℝ) * (z : ℝ) *
            ((Real.log (z : ℝ) - (2 + 3 * ε / 8) * Real.log (Real.log (z : ℝ))) *
              Real.log (z : ℝ)) := by
      calc (1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
              (2 * (t : ℝ) * M)
          = (2 * (t : ℝ) * (z : ℝ)) *
              ((1 - (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) *
                ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)))) := by
              rw [hM_def]; ring
        _ ≤ (2 * (t : ℝ) * (z : ℝ)) *
              ((Real.log (z : ℝ) - (2 + 3 * ε / 8) * Real.log (Real.log (z : ℝ))) *
                Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
    linarith
  refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hX_pos _)
    (Real.rpow_pos_of_pos hz_pos _)).mp ?_
  rw [Real.log_rpow hX_pos, Real.log_rpow hz_pos]
  exact hlog_lhs_le

private lemma targetBoundX_strictMono_step {B : ℝ} (hB : 2 ≤ B) {z : ℕ} (hz28 : 28 ≤ z)
    (hlogXz : Real.log (targetBoundX B z) =
      2 * (z : ℝ) ^ (z + 1) * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))))
    (hlogXz1 : Real.log (targetBoundX B (z + 1)) =
      2 * ((z + 1 : ℕ) : ℝ) ^ (z + 1 + 1) *
        ((Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 + 2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)))) :
    targetBoundX B z < targetBoundX B (z + 1) := by
  obtain ⟨hz_pos, _, _, _, hlog_pos, _⟩ := log_bounds_of_ge_28 hz28
  have hXz_pos : 0 < targetBoundX B z := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos hz_pos _
  have hXz1_pos : 0 < targetBoundX B (z + 1) := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos (by positivity) _
  refine (Real.log_lt_log_iff hXz_pos hXz1_pos).mp ?_
  rw [hlogXz, hlogXz1]
  have hpow_lt : (z : ℝ) ^ (z + 1) < ((z + 1 : ℕ) : ℝ) ^ (z + 1 + 1) := by
    have hz_lt : (z : ℝ) < ((z + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (z : ℝ) ^ (z + 1) < ((z + 1 : ℕ) : ℝ) ^ (z + 1) :=
      pow_lt_pow_left₀ hz_lt hz_pos.le (by omega)
    have h2 : ((z + 1 : ℕ) : ℝ) ^ (z + 1) ≤ ((z + 1 : ℕ) : ℝ) ^ (z + 2) :=
      pow_le_pow_right₀ (by push_cast; linarith) (by omega)
    exact h1.trans_le h2
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log hz_pos (by push_cast; linarith)
  have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log ((z + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hlog_pos hlog_le
  have hquad_le :
      (Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)) ≤
        (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 + 2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)) := by
    have hsq : (Real.log (z : ℝ)) ^ 2 ≤ (Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have h2B : 2 * B * Real.log (Real.log (z : ℝ)) ≤
        2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hll_le (by positivity)
    linarith
  have hquad_pos : 0 < (Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)) := by
    positivity
  calc 2 * (z : ℝ) ^ (z + 1) * ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ)))
      < 2 * ((z + 1 : ℕ) : ℝ) ^ (z + 1 + 1) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * B * Real.log (Real.log (z : ℝ))) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt (by norm_num)) hquad_pos
    _ ≤ 2 * ((z + 1 : ℕ) : ℝ) ^ (z + 1 + 1) *
          ((Real.log ((z + 1 : ℕ) : ℝ)) ^ 2 + 2 * B * Real.log (Real.log ((z + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hquad_le (by positivity)

private lemma interval_iterated_log_ratio_ge
    {ε η X_z X_z1 X : ℝ} {z : ℕ}
    (hε : 0 < ε) (hη_pos : 0 < η) (hη_le_quarter : η ≤ 1 / 4)
    (hcoef_ge : 2 + ε / 2 ≤ (2 + ε) * ((1 - η) / (1 + 3 * η)))
    (hz28 : 28 ≤ z) (hlog_eta : 1 / η ≤ Real.log (z : ℝ))
    (hXz_pos : 0 < X_z) (hlogXz_pos : 0 < Real.log X_z)
    (hllXz_lo : (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log X_z))
    (hl3Xz_pos : 0 < Real.log (Real.log (Real.log X_z)))
    (hl4Xz_lo : (1 - η) * Real.log (Real.log (z : ℝ)) ≤
      Real.log (Real.log (Real.log (Real.log X_z))))
    (hl3Xz1_hi : Real.log (Real.log (Real.log X_z1)) ≤ (1 + η) * Real.log ((z + 1 : ℕ) : ℝ))
    (hX_lo : X_z ≤ X) (hX_hi : X < X_z1) :
    (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) ≤
      (2 + ε) *
        (Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X))) := by
  obtain ⟨hz_pos, _, _, _, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := lt_of_lt_of_le zero_lt_one hll_ge1
  have hX_pos : 0 < X := lt_of_lt_of_le hXz_pos hX_lo
  have hlogX_ge : Real.log X_z ≤ Real.log X := Real.log_le_log hXz_pos hX_lo
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlogXz_pos hlogX_ge
  have hlogX_le_1 : Real.log X ≤ Real.log X_z1 := Real.log_le_log hX_pos hX_hi.le
  have hllXz_pos : 0 < Real.log (Real.log X_z) := lt_of_lt_of_le (mul_pos hz_pos hlog_pos) hllXz_lo
  have hllX_ge : Real.log (Real.log X_z) ≤ Real.log (Real.log X) :=
    Real.log_le_log hlogXz_pos hlogX_ge
  have hllX_pos : 0 < Real.log (Real.log X) := lt_of_lt_of_le hllXz_pos hllX_ge
  have hllX_le_1 : Real.log (Real.log X) ≤ Real.log (Real.log X_z1) :=
    Real.log_le_log hlogX_pos hlogX_le_1
  have hl3X_ge : Real.log (Real.log (Real.log X_z)) ≤ Real.log (Real.log (Real.log X)) :=
    Real.log_le_log hllXz_pos hllX_ge
  have hl3X_pos : 0 < Real.log (Real.log (Real.log X)) := lt_of_lt_of_le hl3Xz_pos hl3X_ge
  have hl3X_le_1 : Real.log (Real.log (Real.log X)) ≤ Real.log (Real.log (Real.log X_z1)) :=
    Real.log_le_log hllX_pos hllX_le_1
  have hl4X_ge :
      (1 - η) * Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (Real.log X))) :=
    hl4Xz_lo.trans (Real.log_le_log hl3Xz_pos hl3X_ge)
  have hlog_z1_le : Real.log ((z + 1 : ℕ) : ℝ) ≤ (1 + η) * Real.log (z : ℝ) := by
    have hz1_div : ((z + 1 : ℕ) : ℝ) / (z : ℝ) ≤ Real.exp 1 := by
      have h1 : ((z + 1 : ℕ) : ℝ) / (z : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hz_pos]; push_cast; linarith
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact h1.trans hexp1
    have hlog_diff : Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ) ≤ 1 := by
      rw [← Real.log_div (by positivity) hz_pos.ne']
      exact (Real.log_le_iff_le_exp (by positivity)).mpr hz1_div
    have hmul_eta := (div_le_iff₀ hη_pos).mp hlog_eta
    have h1_le_eta_log : 1 ≤ η * Real.log (z : ℝ) := by rwa [mul_comm]
    have hexpand : (1 + η) * Real.log (z : ℝ) = Real.log (z : ℝ) + η * Real.log (z : ℝ) :=
      add_mul 1 η (Real.log (z : ℝ)) |>.trans (by rw [one_mul])
    linarith
  have hl3X_hi : Real.log (Real.log (Real.log X)) ≤ (1 + 3 * η) * Real.log (z : ℝ) := by
    have hmul_le : (1 + η) * (1 + η) ≤ 1 + 3 * η := by
      have hsq : η * η ≤ η :=
        mul_le_of_le_one_left hη_pos.le (hη_le_quarter.trans (by norm_num))
      have hexp : (1 + η) * (1 + η) = 1 + 2 * η + η * η := by ring
      linarith
    calc Real.log (Real.log (Real.log X))
        ≤ Real.log (Real.log (Real.log X_z1)) := hl3X_le_1
      _ ≤ (1 + η) * Real.log ((z + 1 : ℕ) : ℝ) := hl3Xz1_hi
      _ ≤ (1 + η) * ((1 + η) * Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_z1_le (by linarith)
      _ = ((1 + η) * (1 + η)) * Real.log (z : ℝ) := by ring
      _ ≤ (1 + 3 * η) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_right hmul_le hlog_pos.le
  have h1_sub_eta_pos : 0 < 1 - η := by linarith
  have h1_add_3eta_pos : 0 < 1 + 3 * η := by linarith
  have hratio_ge :
      ((1 - η) / (1 + 3 * η)) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) ≤
        Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)) := by
    have hl4_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log X))) :=
      le_trans (mul_nonneg h1_sub_eta_pos.le hll_pos.le) hl4X_ge
    calc ((1 - η) / (1 + 3 * η)) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
        = ((1 - η) * Real.log (Real.log (z : ℝ))) / ((1 + 3 * η) * Real.log (z : ℝ)) :=
          (mul_div_mul_comm (1 - η) (Real.log (Real.log (z : ℝ)))
            (1 + 3 * η) (Real.log (z : ℝ))).symm
      _ ≤ Real.log (Real.log (Real.log (Real.log X))) / ((1 + 3 * η) * Real.log (z : ℝ)) :=
          div_le_div_of_nonneg_right hl4X_ge (mul_nonneg h1_add_3eta_pos.le hlog_pos.le)
      _ ≤ Real.log (Real.log (Real.log (Real.log X))) / Real.log (Real.log (Real.log X)) :=
          div_le_div_of_nonneg_left hl4_nn hl3X_pos hl3X_hi
  calc (2 + ε / 2) * (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))
      ≤ ((2 + ε) * ((1 - η) / (1 + 3 * η))) *
          (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef_ge (div_nonneg hll_pos.le hlog_pos.le)
    _ = (2 + ε) * (((1 - η) / (1 + 3 * η)) *
          (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ))) := by ring
    _ ≤ (2 + ε) *
          (Real.log (Real.log (Real.log (Real.log X))) /
            Real.log (Real.log (Real.log X))) :=
        mul_le_mul_of_nonneg_left hratio_ge (by linarith)

private lemma eventually_interval_exponent_comparison {A : ℝ} (hA : 2 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let B := A + 1 / 2
      let M := (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
        2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))
      0 < M ∧
      targetBoundX B z < targetBoundX B (z + 1) ∧
      Real.log (targetBoundX B (z + 1)) < 2 * ((z ^ (2 * z) : ℕ) : ℝ) * M ∧
      ∀ X : ℝ, targetBoundX B z ≤ X → X < targetBoundX B (z + 1) →
        ∀ t : ℕ, z ^ z ≤ t → Real.log X < 2 * ((t + 1 : ℕ) : ℝ) * M →
          X ^ (1 - (2 + ε) * (Real.log (Real.log (Real.log (Real.log X))) /
              Real.log (Real.log (Real.log X)))) ≤
            (z : ℝ) ^ ((2 : ℝ) * (t : ℝ) * (z : ℝ) *
              (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ)))) := by
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = A + 1 / 2 := ⟨_, rfl⟩
  have hB : 2 ≤ B := by rw [hB_def]; linarith
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (1 / 4) (ε / (24 + 8 * ε)) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := by rw [hη_def]; exact min_le_left _ _
  have hη_le_eps : η ≤ ε / (24 + 8 * ε) := by rw [hη_def]; exact min_le_right _ _
  have hcoef_ge := interval_coef_bound hη_pos hη_le_quarter hη_le_eps hε
  have hsucc_it :=
    (Filter.tendsto_add_atTop_nat 1).eventually (iterated_log_targetBoundX hB hη_pos)
  have h1_tend := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1_tend
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_div_log := h1_tend.comp hlog_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    iterated_log_targetBoundX hB hη_pos,
    hsucc_it,
    log_targetBoundX_succ_lt_mul_pow_two_mul hB,
    hlog_atTop.eventually (Filter.eventually_ge_atTop (2 * B + 1)),
    hlog_atTop.eventually (Filter.eventually_ge_atTop (4 * B / (ε / 8) + 1)),
    hlog_atTop.eventually (Filter.eventually_ge_atTop (1 / η)),
    hll_div_log.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 + ε / 2))),
    Filter.eventually_ge_atTop (Nat.ceil (8 / ε) + 4)] with
    z hz28 hit hit1 hlogX1_lt hlog_2B1 hlog_B hlog_eta hcoef_lt hz_eps
  dsimp only [Function.comp_apply] at hit hit1 hlogX1_lt hlog_2B1 hlog_B hlog_eta hcoef_lt
  obtain ⟨hz_pos, _, _, _, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := lt_of_lt_of_le zero_lt_one hll_ge1
  dsimp only
  rw [← hB_def]
  obtain ⟨hlogXz, hllXz_lo, _, hl3Xz_pos, _, _, hl4Xz_lo, _⟩ := hit
  obtain ⟨hlogXz1, _, _, _, _, hl3Xz1_hi, _, _⟩ := hit1
  have hM_pos : 0 < (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
      2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by positivity
  have hXz_pos : 0 < targetBoundX B z := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos hz_pos _
  have hlogXz_pos : 0 < Real.log (targetBoundX B z) := by rw [hlogXz]; positivity
  refine ⟨hM_pos, targetBoundX_strictMono_step hB hz28 hlogXz hlogXz1, hlogX1_lt,
    fun X hX_lo hX_hi t ht_lo hlogX_lt ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le hXz_pos hX_lo
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlogXz_pos (Real.log_le_log hXz_pos hX_lo)
  have hpen_ge := interval_iterated_log_ratio_ge hε hη_pos hη_le_quarter hcoef_ge hz28 hlog_eta
    hXz_pos hlogXz_pos hllXz_lo hl3Xz_pos hl4Xz_lo hl3Xz1_hi hX_lo hX_hi
  exact interval_log_bound_step hB hε hz28 hz_eps (by linarith [hlog_2B1]) hlog_B hcoef_lt
    hX_pos hlogX_pos ht_lo hlogX_lt hpen_ge

/-! ### 3. Main Theorem and $\nu = 0$ boundary evaluation -/

/-- Conditional lower bound on $C_\nu(X)$ along the explicit unbounded parameter scale
$X(z) = \mathrm{targetBoundX}(A + \frac{1}{2}, z)$: assuming Heath-Brown's least-prime conjecture
(`Nat.HeathBrownLeastPrimeAPConjecture`), there exists $A \ge 2$ such that for every positive even
natural number $\nu \ge 2$ and every $\varepsilon > 0$, $X(z) \to +\infty$ as $z \to \infty$ and,
for all sufficiently large $z$,
\[
  C_\nu(X(z)) \ge
    X(z)^{1 - (2 + \varepsilon)\frac{\log\log\log\log X(z)}{\log\log\log X(z)}}.
\] -/
theorem carmichaelCountWithGcd_lower_bound_along_scale
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture) {ν : ℕ} (hν_ge : 2 ≤ ν) (hν_even : Even ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧
      Filter.Tendsto (targetBoundX (A + 1 / 2)) Filter.atTop Filter.atTop ∧
      ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z →
        let X := targetBoundX (A + 1 / 2) z
        X ^ (1 - (2 + ε) * (Real.log (Real.log (Real.log (Real.log X))) /
            Real.log (Real.log (Real.log X)))) ≤
          (carmichaelCountWithGcd ν X : ℝ) := by
  obtain ⟨A, hA, L_HB, _, hHB_spec⟩ := hHB
  have hν_pos : 0 < ν := by omega
  have hB : 2 ≤ A + 1 / 2 := by linarith
  refine ⟨A, hA, tendsto_targetBoundX hB, ?_⟩
  set δ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Z_sm, hZ_sm⟩ := exists_smoothPrimeSubsets_of_exponent hA hHB_spec
  obtain ⟨Z_p1, hZ_p1⟩ :=
    exists_arithProgPrimeSet_one_lower_bound hA hHB_spec hν_ge (half_pos hδ_pos)
  obtain ⟨Z_p2, hZ_p2⟩ :=
    exists_arithProgPrimeSet_two_lower_bound hA hHB_spec hν_ge hν_even (half_pos hδ_pos)
  obtain ⟨Z_ni, hZ_ni⟩ := card_carmichaelFactorSet_lower_bound hA hν_ge hδ_pos zero_lt_one
  obtain ⟨Z_ex, hZ_ex⟩ := Filter.eventually_atTop.mp (eventually_interval_exponent_comparison hA hε)
  refine ⟨max 28 (max (max Z_sm Z_p1) (max Z_p2 (max Z_ni Z_ex))), fun z hz ↦ ?_⟩
  have hz28 : 28 ≤ z := (le_max_left _ _).trans hz
  have hz_rest := (le_max_right _ _).trans hz
  have hz_sm : Z_sm ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz_rest)
  have hz_p1 : Z_p1 ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz_rest)
  have hz_p2 : Z_p2 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz_rest)
  have hz_ni : Z_ni ≤ z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz_rest))
  have hz_ex : Z_ex ≤ z :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz_rest))
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, _⟩ := log_bounds_of_ge_28 hz28
  obtain ⟨j₀, hj₀_pos, hj₀_le, Q₁, Q₂, hQ₁, hQ₂, hdisj, hQ₁_card, hQ₂_card⟩ := hZ_sm z hz_sm
  obtain ⟨k₁, hk₁_pos, hk₁_ub, hk₁_cop, hP₁_card⟩ :=
    hZ_p1 z hz_p1 hj₀_pos hj₀_le hQ₁ hQ₂ hQ₁_card
  obtain ⟨k₂, hk₂_pos, hk₂_ub, hk₂_cop, hk_cop, hP₂_card⟩ :=
    hZ_p2 z hz_p2 hj₀_pos hj₀_le hQ₁ hQ₂ hQ₂_card hk₁_pos hk₁_ub hk₁_cop
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  set X := targetBoundX (A + 1 / 2) z
  set Y := ⌊X.sqrt⌋₊
  have hL₁_pos : 0 < L₁ := smoothModulus_pos hQ₁
  have hL₂_pos : 0 < L₂ := smoothModulus_pos hQ₂
  have hL_cop : Nat.Coprime L₁ L₂ := smoothModulus_coprime hQ₁ hQ₂ hdisj
  have hX_pos : 0 < X := by
    dsimp [X]; rw [targetBoundX_def]; exact Real.rpow_pos_of_pos hz_pos _
  have hk₁_ub2 :
      (k₁ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
    have h1 : (z : ℝ) ^ A ≤ (z : ℝ) ^ (2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have h2 : (Real.log (z : ℝ)) ^ (2 * A) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
      Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
    have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge
    have hν_le_sq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    calc (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := hk₁_ub
      _ ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
          gcongr; norm_num
  have hF₁_card :
      (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y).card : ℝ) :=
    hZ_ni z hz_ni hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card hQ₁
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub hk₁_pos hk₁_ub2 hP₁_card le_rfl
  have hF₂_card :
      (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y).card : ℝ) :=
    hZ_ni z hz_ni hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card hQ₂
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub hk₂_pos hk₂_ub hP₂_card le_rfl
  set F₁ := carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y
  set F₂ := carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y
  let S_prod := (F₁ ×ˢ F₂).image fun x : ℕ × ℕ ↦ x.1 * x.2
  have hinj_mul :
      Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2) (((F₁ ×ˢ F₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
    injOn_mul_carmichaelFactorSet hν_pos hL₁_pos.ne' hL₂_pos.ne' (by omega) hL_cop hk_cop
  have hS_prod_card : S_prod.card = F₁.card * F₂.card := by
    rw [Finset.card_image_of_injOn hinj_mul, Finset.card_product]
  have hS_prod_spec :
      ∀ n ∈ S_prod, (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν := by
    intro n hn
    obtain ⟨⟨n₁, n₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hn₁, hn₂⟩ : n₁ ∈ F₁ ∧ n₂ ∈ F₂ := Finset.mem_product.mp hmem
    obtain ⟨_, hcarm, hK⟩ :=
      carmichael_and_gcd_of_mem_carmichaelFactorSet hν_pos hL₁_pos.ne' hL₂_pos.ne'
        (by omega) hL_cop hk_cop hn₁ hn₂
    obtain ⟨S₁, _, _, hY₁, _, hprod₁⟩ := mem_carmichaelFactorSet_iff.mp hn₁
    obtain ⟨S₂, _, _, hY₂, _, hprod₂⟩ := mem_carmichaelFactorSet_iff.mp hn₂
    have hn₁_le : (n₁ : ℝ) ≤ X.sqrt := by
      have hn₁_Y : n₁ ≤ Y := by rw [← hprod₁]; exact hY₁
      exact (Nat.cast_le.mpr hn₁_Y).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hn₂_le : (n₂ : ℝ) ≤ X.sqrt := by
      have hn₂_Y : n₂ ≤ Y := by rw [← hprod₂]; exact hY₂
      exact (Nat.cast_le.mpr hn₂_Y).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hprod_le_X : ((n₁ * n₂ : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_mul]
      calc (n₁ : ℝ) * (n₂ : ℝ) ≤ X.sqrt * X.sqrt :=
            mul_le_mul hn₁_le hn₂_le (Nat.cast_nonneg _) (Real.sqrt_nonneg X)
        _ = X := Real.mul_self_sqrt hX_pos.le
    exact ⟨hprod_le_X, hcarm, hK⟩
  have hcount_ge_card : (F₁.card : ℝ) * (F₂.card : ℝ) ≤ (carmichaelCountWithGcd ν X : ℝ) := by
    have hnat : F₁.card * F₂.card ≤ carmichaelCountWithGcd ν X := by
      rw [← hS_prod_card]
      exact card_le_carmichaelCountWithGcd hS_prod_spec
    exact_mod_cast hnat
  have hprod_F_ge :
      (z : ℝ) ^ ((2 : ℝ) * (z : ℝ) ^ (z + 1) *
        (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
      (F₁.card : ℝ) * (F₂.card : ℝ) := by
    calc (z : ℝ) ^ ((2 : ℝ) * (z : ℝ) ^ (z + 1) *
            (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))))
        = (z : ℝ) ^ ((z : ℝ) ^ (z + 1) *
              (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) *
            (z : ℝ) ^ ((z : ℝ) ^ (z + 1) *
              (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
      _ ≤ (F₁.card : ℝ) * (F₂.card : ℝ) :=
          mul_le_mul hF₁_card hF₂_card (by positivity) (by positivity)
  obtain ⟨hM_pos, hXz_lt, _, hex_int⟩ := hZ_ex z hz_ex
  have hlogX_lt :
      Real.log X < 2 * (((z ^ z + 1 : ℕ) : ℝ)) *
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          2 * (A + 1 / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    have hlogX_eq :
        Real.log X = 2 * ((z ^ z : ℕ) : ℝ) *
          ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
            2 * (A + 1 / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
      dsimp [X]
      rw [targetBoundX_def, Real.log_rpow hz_pos, Nat.cast_pow, pow_succ]
      field_simp [hlog_pos.ne']
    rw [hlogX_eq]
    have hlt : ((z ^ z : ℕ) : ℝ) < ((z ^ z + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hex_cmp := hex_int X le_rfl hXz_lt (z ^ z) le_rfl hlogX_lt
  have hex_cmp' :
      X ^ (1 - (2 + ε) * (Real.log (Real.log (Real.log (Real.log X))) /
          Real.log (Real.log (Real.log X)))) ≤
        (z : ℝ) ^ ((2 : ℝ) * (z : ℝ) ^ (z + 1) *
          (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) := by
    have heq :
        (2 : ℝ) * ((z ^ z : ℕ) : ℝ) * (z : ℝ) *
          (Real.log (z : ℝ) - (2 + ε / 4) * Real.log (Real.log (z : ℝ))) =
        (2 : ℝ) * (z : ℝ) ^ (z + 1) *
          (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))) := by
      dsimp [δ]
      rw [Nat.cast_pow, pow_succ]
      ring
    rwa [heq] at hex_cmp
  exact (hex_cmp'.trans hprod_F_ge).trans hcount_ge_card

/-- Conditional asymptotic lower bound on $C_\nu(X)$ for all sufficiently large real $X$:
assuming Heath-Brown's conjecture on the least prime in an arithmetic progression
(`Nat.HeathBrownLeastPrimeAPConjecture`), for every positive even integer $\nu \ge 2$ and every
$\varepsilon > 0$, all sufficiently large real $X$ satisfy
\[
  C_\nu(X) \ge X^{1 - (2 + \varepsilon)\frac{\log\log\log\log X}{\log\log\log X}}.
\] -/
theorem carmichaelCountWithGcd_lower_bound
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture) {ν : ℕ} (hν_ge : 2 ≤ ν) (hν_even : Even ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * (Real.log (Real.log (Real.log (Real.log X))) /
          Real.log (Real.log (Real.log X)))) ≤
        (carmichaelCountWithGcd ν X : ℝ) := by
  classical
  obtain ⟨A, hA, L_HB, _, hHB_spec⟩ := hHB
  have hν_pos : 0 < ν := by omega
  set B := A + 1 / 2
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have htend := tendsto_targetBoundX hB
  set δ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Z_sm, hZ_sm⟩ := exists_smoothPrimeSubsets_of_exponent hA hHB_spec
  obtain ⟨Z_p1, hZ_p1⟩ :=
    exists_arithProgPrimeSet_one_lower_bound hA hHB_spec hν_ge (half_pos hδ_pos)
  obtain ⟨Z_p2, hZ_p2⟩ :=
    exists_arithProgPrimeSet_two_lower_bound hA hHB_spec hν_ge hν_even (half_pos hδ_pos)
  obtain ⟨Z_ni, hZ_ni⟩ :=
    card_carmichaelFactorSet_lower_bound_of_subseq_len hA hν_ge hδ_pos zero_lt_one
  obtain ⟨Z_ex, hZ_ex⟩ := Filter.eventually_atTop.mp (eventually_interval_exponent_comparison hA hε)
  set Z₀ := max 28 (max (max Z_sm Z_p1) (max Z_p2 (max Z_ni Z_ex)))
  refine Filter.eventually_atTop.mpr ⟨targetBoundX B Z₀, fun X hX_ge ↦ ?_⟩
  have hex_gt : ∃ m : ℕ, Z₀ < m ∧ X < targetBoundX B m := by
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop X))
    exact ⟨max (Z₀ + 1) M₁, by omega, hM₁ _ (le_max_right _ _)⟩
  let m := Nat.find hex_gt
  have hm_spec : Z₀ < m ∧ X < targetBoundX B m := Nat.find_spec hex_gt
  set z := m - 1
  have hm_eq : m = z + 1 := by omega
  have hz_ge : Z₀ ≤ z := by omega
  have hX_lo : targetBoundX B z ≤ X := by
    by_cases hzeq : z = Z₀
    · exact hzeq ▸ hX_ge
    · have hz_gt : Z₀ < z := by omega
      have hnot : ¬ (Z₀ < z ∧ X < targetBoundX B z) := Nat.find_min hex_gt (by omega)
      exact not_lt.mp fun hlt ↦ hnot ⟨hz_gt, hlt⟩
  have hX_hi : X < targetBoundX B (z + 1) := hm_eq ▸ hm_spec.2
  have hz28 : 28 ≤ z := (le_max_left _ _).trans hz_ge
  have hz_rest := (le_max_right _ _).trans hz_ge
  have hz_sm : Z_sm ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz_rest)
  have hz_p1 : Z_p1 ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz_rest)
  have hz_p2 : Z_p2 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz_rest)
  have hz_ni : Z_ni ≤ z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz_rest))
  have hz_ex : Z_ex ≤ z :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz_rest))
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, _⟩ := log_bounds_of_ge_28 hz28
  obtain ⟨hM_pos, _, hlogXz1_lt, hex_int⟩ := hZ_ex z hz_ex
  set M := (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + 2 * B * (z : ℝ) * Real.log (Real.log (z : ℝ))
  have hXz_pos : 0 < targetBoundX B z := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos hz_pos _
  have hX_pos : 0 < X := lt_of_lt_of_le hXz_pos hX_lo
  have hXz1_pos : 0 < targetBoundX B (z + 1) := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have hlogXz_eq : Real.log (targetBoundX B z) = 2 * ((z ^ z : ℕ) : ℝ) * M := by
    rw [targetBoundX_def, Real.log_rpow hz_pos, Nat.cast_pow, pow_succ]
    dsimp [M]
    field_simp [hlog_pos.ne']
  have hlogX_lo : 2 * ((z ^ z : ℕ) : ℝ) * M ≤ Real.log X :=
    hlogXz_eq ▸ Real.log_le_log hXz_pos hX_lo
  have hlogX_hi : Real.log X < 2 * ((z ^ (2 * z) : ℕ) : ℝ) * M :=
    (Real.log_lt_log hX_pos hX_hi).trans hlogXz1_lt
  set t := ⌊Real.log X / (2 * M)⌋₊
  have ht_lo : z ^ z ≤ t := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ht_hi : t ≤ z ^ (2 * z) := by
    have hdiv_lt : Real.log X / (2 * M) < ((z ^ (2 * z) : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact (Nat.floor_le_of_le hdiv_lt.le)
  have h2M_pos : 0 < 2 * M := by positivity
  have h2tM_le : 2 * (t : ℝ) * M ≤ Real.log X := by
    have hlogX_nn : 0 ≤ Real.log X :=
      le_trans (by positivity : (0 : ℝ) ≤ 2 * ((z ^ z : ℕ) : ℝ) * M) hlogX_lo
    have h1 : (t : ℝ) ≤ Real.log X / (2 * M) := Nat.floor_le (div_nonneg hlogX_nn h2M_pos.le)
    have h2 := (le_div_iff₀ h2M_pos).mp h1
    linarith
  have hlogX_lt_t1 : Real.log X < 2 * ((t + 1 : ℕ) : ℝ) * M := by
    have h1 := Nat.lt_floor_add_one (Real.log X / (2 * M))
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp h1
    dsimp [t] at *
    push_cast
    linarith
  obtain ⟨j₀, hj₀_pos, hj₀_le, Q₁, Q₂, hQ₁, hQ₂, hdisj, hQ₁_card, hQ₂_card⟩ := hZ_sm z hz_sm
  obtain ⟨k₁, hk₁_pos, hk₁_ub, hk₁_cop, hP₁_card⟩ :=
    hZ_p1 z hz_p1 hj₀_pos hj₀_le hQ₁ hQ₂ hQ₁_card
  obtain ⟨k₂, hk₂_pos, hk₂_ub, hk₂_cop, hk_cop, hP₂_card⟩ :=
    hZ_p2 z hz_p2 hj₀_pos hj₀_le hQ₁ hQ₂ hQ₂_card hk₁_pos hk₁_ub hk₁_cop
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  set Y := ⌊X.sqrt⌋₊
  have hL₁_pos : 0 < L₁ := smoothModulus_pos hQ₁
  have hL₂_pos : 0 < L₂ := smoothModulus_pos hQ₂
  have hL_cop : Nat.Coprime L₁ L₂ := smoothModulus_coprime hQ₁ hQ₂ hdisj
  have hk₁_ub2 :
      (k₁ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
    have h1 : (z : ℝ) ^ A ≤ (z : ℝ) ^ (2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have h2 : (Real.log (z : ℝ)) ^ (2 * A) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
      Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
    have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge
    have hν_le_sq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    calc (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := hk₁_ub
      _ ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
          gcongr; norm_num
  have hY_ge :
      ⌊Real.exp ((t : ℝ) *
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          (2 * A + 1) * (z : ℝ) * Real.log (Real.log (z : ℝ))))⌋₊ ≤ Y := by
    refine Nat.floor_mono ?_
    have hexp_le : Real.exp ((t : ℝ) * M) ≤ X.sqrt := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.sqrt_pos.mpr hX_pos),
        Real.log_exp, Real.log_sqrt hX_pos.le]
      linarith
    have hM_eq :
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + (2 * A + 1) * (z : ℝ) * Real.log (Real.log (z : ℝ)) =
          M := by
      dsimp [M, B]; ring
    rwa [hM_eq]
  have hF₁_card :
      (z : ℝ) ^ ((t : ℝ) * (z : ℝ) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y).card : ℝ) :=
    hZ_ni z hz_ni hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card hQ₁
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub hk₁_pos hk₁_ub2 hP₁_card ht_lo ht_hi hY_ge
  have hF₂_card :
      (z : ℝ) ^ ((t : ℝ) * (z : ℝ) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y).card : ℝ) :=
    hZ_ni z hz_ni hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card hQ₂
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub hk₂_pos hk₂_ub hP₂_card ht_lo ht_hi hY_ge
  set F₁ := carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₁ z k₁ Y
  set F₂ := carmichaelFactorSet ν L₁ L₂ k₁ k₂ L₂ z k₂ Y
  let S_prod := (F₁ ×ˢ F₂).image fun x : ℕ × ℕ ↦ x.1 * x.2
  have hinj_mul :
      Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2) (((F₁ ×ˢ F₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
    injOn_mul_carmichaelFactorSet hν_pos hL₁_pos.ne' hL₂_pos.ne' (by omega) hL_cop hk_cop
  have hS_prod_card : S_prod.card = F₁.card * F₂.card := by
    rw [Finset.card_image_of_injOn hinj_mul, Finset.card_product]
  have hS_prod_spec :
      ∀ n ∈ S_prod, (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = ν := by
    intro n hn
    obtain ⟨⟨n₁, n₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hn₁, hn₂⟩ : n₁ ∈ F₁ ∧ n₂ ∈ F₂ := Finset.mem_product.mp hmem
    obtain ⟨_, hcarm, hK⟩ :=
      carmichael_and_gcd_of_mem_carmichaelFactorSet hν_pos hL₁_pos.ne' hL₂_pos.ne'
        (by omega) hL_cop hk_cop hn₁ hn₂
    obtain ⟨S₁, _, _, hY₁, _, hprod₁⟩ := mem_carmichaelFactorSet_iff.mp hn₁
    obtain ⟨S₂, _, _, hY₂, _, hprod₂⟩ := mem_carmichaelFactorSet_iff.mp hn₂
    have hn₁_le : (n₁ : ℝ) ≤ X.sqrt := by
      have hn₁_Y : n₁ ≤ Y := by rw [← hprod₁]; exact hY₁
      exact (Nat.cast_le.mpr hn₁_Y).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hn₂_le : (n₂ : ℝ) ≤ X.sqrt := by
      have hn₂_Y : n₂ ≤ Y := by rw [← hprod₂]; exact hY₂
      exact (Nat.cast_le.mpr hn₂_Y).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hprod_le_X : ((n₁ * n₂ : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_mul]
      calc (n₁ : ℝ) * (n₂ : ℝ) ≤ X.sqrt * X.sqrt :=
            mul_le_mul hn₁_le hn₂_le (Nat.cast_nonneg _) (Real.sqrt_nonneg X)
        _ = X := Real.mul_self_sqrt hX_pos.le
    exact ⟨hprod_le_X, hcarm, hK⟩
  have hcount_ge_card : (F₁.card : ℝ) * (F₂.card : ℝ) ≤ (carmichaelCountWithGcd ν X : ℝ) := by
    have hnat : F₁.card * F₂.card ≤ carmichaelCountWithGcd ν X := by
      rw [← hS_prod_card]
      exact card_le_carmichaelCountWithGcd hS_prod_spec
    exact_mod_cast hnat
  have hprod_F_ge :
      (z : ℝ) ^ ((2 : ℝ) * (t : ℝ) * (z : ℝ) *
        (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
      (F₁.card : ℝ) * (F₂.card : ℝ) := by
    calc (z : ℝ) ^ ((2 : ℝ) * (t : ℝ) * (z : ℝ) *
            (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))))
        = (z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
              (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) *
            (z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
              (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
      _ ≤ (F₁.card : ℝ) * (F₂.card : ℝ) :=
          mul_le_mul hF₁_card hF₂_card (Real.rpow_nonneg hz_pos.le _) (Nat.cast_nonneg _)
  have hex_cmp := hex_int X hX_lo hX_hi t ht_lo hlogX_lt_t1
  exact (hex_cmp.trans hprod_F_ge).trans hcount_ge_card

/-- Every Carmichael number $n$ satisfies $K(n) \ge 1$ (in fact $K(n) \ge 2$ since every prime
factor of a Carmichael number is odd), so $K(n) \neq 0$. -/
theorem carmichaelPrimeSubOneGcd_pos_of_isCarmichael {n : ℕ} (hn : n.IsCarmichael) :
    0 < carmichaelPrimeSubOneGcd n := by
  obtain ⟨hgt2, _, _, _⟩ := (korselt_criterion n).mp hn
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hdvd : carmichaelPrimeSubOneGcd n ∣ p - 1 :=
    carmichaelPrimeSubOneGcd_dvd_sub_one (by omega) hp_prime hp_dvd
  have hp_sub_pos : 0 < p - 1 := by
    have := hp_prime.two_le
    omega
  exact Nat.pos_of_dvd_of_pos hdvd hp_sub_pos

/-- Boundary evaluation at $\nu = 0$: $C_0(X) = 0$ for every $X \in \mathbb{R}$, witnessing that
the hypothesis $\nu \ge 2$ (positive even $\nu$) in the Main Theorem cannot be dropped at the even
integer $\nu = 0$. -/
theorem carmichaelCountWithGcd_zero_eq_zero (X : ℝ) :
    carmichaelCountWithGcd 0 X = 0 := by
  rw [carmichaelCountWithGcd_def]
  have hemp : {n : ℕ | (n : ℝ) ≤ X ∧ n.IsCarmichael ∧ carmichaelPrimeSubOneGcd n = 0} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hcarm hK0
    exact (carmichaelPrimeSubOneGcd_pos_of_isCarmichael hcarm).ne' hK0
  rw [hemp, Set.ncard_empty]

end Papers.arxiv_2409_16397
