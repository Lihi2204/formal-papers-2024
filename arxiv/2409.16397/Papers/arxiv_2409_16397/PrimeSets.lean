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

public import PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture
public import Papers.arxiv_2409_16397.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Papers.arxiv_2409_16397.SmoothConstruction

/-!
# Arithmetic-Progression Prime Sets $\mathcal{P}_{k_1}^{(1)}$ and $\mathcal{P}_{k_2}^{(2)}$

This module formalizes Sections 5 and 6 of Thomas Wright, *Carmichael numbers and least common
multiples of $p-1$* (`arXiv:2409.16397v2`, lines 204--314):

- **Section 5 (The set $\mathcal{P}_k^1$)**:
  - `exists_arithProgPrimeSet_one_lower_bound` (Lemma `\ref{P1bound}`): for any integer
    $\nu \ge 2$, any $\delta > 0$, and sufficiently large $z$ (assuming Heath-Brown's least-prime
    conjecture with exponent $A \ge 2$), there exists $1 \le k_1 \le 3 \nu z^A (\log z)^{2A}$
    with $\gcd(k_1, \nu L_1 L_2) = 1$ such that
    $|\mathcal{P}_{k_1}^{(1)}| \ge z^{z \log z - (2 + \delta) z \log \log z}$.
- **Section 6 (The set $\mathcal{P}_k^2$ and $K = \nu$)**:
  - `exists_arithProgPrimeSet_two_lower_bound` (Lemma `\ref{P2bound}`): for any positive even
    $\nu \ge 2$, using the Chinese Remainder Theorem to enforce $\gcd(k, k_1) = 1$ alongside
    $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2}$, there exists
    $1 \le k_2 \le 7 \nu^2 z^{2A} (\log z)^{4A}$ with $\gcd(k_2, \nu L_1 L_2) = 1$,
    $\gcd(k_1, k_2) = 1$, and
    $|\mathcal{P}_{k_2}^{(2)}| \ge z^{z \log z - (2 + \delta) z \log \log z}$.
  - `not_coprime_one_add_mul_modulus_witness`: concrete witness ($\nu = 2, L_1 = 5, L_2 = 7,
    d_2 = 7, k_1 = 3$) confirming that $1 + d_2 \nu$ need not be coprime to $d_2 \nu^2 k_1$.
  - `gcd_sub_one_eq_of_mem_arithProgPrimeSet` (Lemma `\ref{K=nu}`): for every
    $p_1 \in \mathcal{P}_{k_1}^{(1)}$ and $p_2 \in \mathcal{P}_{k_2}^{(2)}$,
    $\gcd(p_1 - 1, p_2 - 1) = \nu$.

## Main declarations

- `Papers.arxiv_2409_16397.exists_arithProgPrimeSet_one_lower_bound`
- `Papers.arxiv_2409_16397.exists_arithProgPrimeSet_two_lower_bound`
- `Papers.arxiv_2409_16397.not_coprime_one_add_mul_modulus_witness`
- `Papers.arxiv_2409_16397.gcd_sub_one_eq_of_mem_arithProgPrimeSet`

## Source correspondence

- `main.tex`, Section 5 (lines 204--258, Lemma `\ref{P1bound}`):
  `exists_arithProgPrimeSet_one_lower_bound`.
- `main.tex`, Section 6 (lines 259--314, Lemmas `\ref{P2bound}`,
  `\ref{K=nu}`): `exists_arithProgPrimeSet_two_lower_bound`,
  `not_coprime_one_add_mul_modulus_witness`, `gcd_sub_one_eq_of_mem_arithProgPrimeSet`.

## Formalization Notes

- In Lemma `\ref{P2bound}` (`main.tex`, line 276), the proof
  writes a single congruence $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2 k_1}$ without verifying
  $\gcd(1 + d_2 \nu, k_1) = 1$ (refuted in general by `not_coprime_one_add_mul_modulus_witness`).
  Combining $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2}$ with $p \equiv 2 \pmod{k_1}$ via the Chinese
  Remainder Theorem (`Nat.chineseRemainder`, valid since $\gcd(d_2 \nu^2, k_1) = 1$ and
  $\gcd(2, k_1) = 1$ for odd $k_1$) guarantees $\gcd(b, d_2 \nu^2 k_1) = 1$ and
  $\gcd(k, k_1) = 1$ unconditionally, preserving the exact statement of Lemma `\ref{P2bound}`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16397

/-! ### 1. Counting divisors $d \mid L_i$ with $\omega(d) = z$ -/

private lemma card_powersetCard_le_card_divisors_primeFactors {Q : Finset ℕ}
    (hQ_prime : ∀ q ∈ Q, q.Prime) (z : ℕ) :
    Q.card.choose z ≤ ((∏ q ∈ Q, q).divisors.filter fun d ↦ d.primeFactors.card = z).card := by
  set L := ∏ q ∈ Q, q
  have hL_ne : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hQ_prime q hq).ne_zero
  let 𝒟 := L.divisors.filter fun d ↦ d.primeFactors.card = z
  have hmaps : Set.MapsTo (fun S : Finset ℕ ↦ ∏ q ∈ S, q) (Q.powersetCard z) 𝒟 := by
    intro S hS
    obtain ⟨hSQ, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq ↦ hQ_prime q (hSQ hq)
    have hdvd : (∏ q ∈ S, q) ∣ L := Finset.prod_dvd_prod_of_subset S Q (fun q ↦ q) hSQ
    have hpf : (∏ q ∈ S, q).primeFactors = S := Nat.primeFactors_prod hS_prime
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hL_ne⟩, by rw [hpf, hScard]⟩
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ q ∈ S, q) (Q.powersetCard z) := by
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have hS₁_prime : ∀ q ∈ S₁, q.Prime :=
      fun q hq ↦ hQ_prime q ((Finset.mem_powersetCard.mp hS₁).1 hq)
    have hS₂_prime : ∀ q ∈ S₂, q.Prime :=
      fun q hq ↦ hQ_prime q ((Finset.mem_powersetCard.mp hS₂).1 hq)
    have h1 := Nat.primeFactors_prod hS₁_prime
    have h2 := Nat.primeFactors_prod hS₂_prime
    rw [← h1, ← h2, heq]
  calc Q.card.choose z = (Q.powersetCard z).card := (Finset.card_powersetCard z Q).symm
    _ ≤ 𝒟.card := Finset.card_le_card_of_injOn _ hmaps hinj

private lemma tendsto_log_log_atTop :
    Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma log_bounds_of_ge_28 {z : ℕ} (hz28 : 28 ≤ z) :
    (0 : ℝ) < (z : ℝ) ∧ (1 : ℝ) ≤ (z : ℝ) ∧ Real.exp 1 ≤ Real.log (z : ℝ) ∧
      (1 : ℝ) < Real.log (z : ℝ) ∧ 0 < Real.log (z : ℝ) := by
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
  exact ⟨hz_pos, hz1, hlog_ge_e, hlog_gt1, by linarith⟩

private lemma eventually_mul_log_log_le_log {C : ℝ} (hC : 0 < C) :
    ∀ᶠ z : ℕ in Filter.atTop, C * Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 28,
    h2.eventually (eventually_lt_nhds (inv_pos.mpr hC))] with z hz28 hlt
  obtain ⟨_, _, _, _, hlog_pos⟩ := log_bounds_of_ge_28 hz28
  dsimp only [Function.comp_apply] at hlt
  have hdiv_lt : Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) < C⁻¹ := hlt
  have hmul := (div_lt_iff₀ hlog_pos).mp hdiv_lt
  have hmul' := mul_lt_mul_of_pos_left hmul hC
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul'
  linarith

private lemma choose_smoothBaseCard_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        ((smoothBaseCard z).choose z : ℝ) := by
  have hllog := tendsto_log_log_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    hllog.eventually (Filter.eventually_ge_atTop (max 1 ((Real.log 16 + 1) / δ))),
    eventually_mul_log_log_le_log (by positivity : 0 < 3 + δ)] with z hz3 hll hrat
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hz_pos]
    have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (z : ℝ)) := le_trans (le_max_left _ _) hll
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := by linarith
  have hlog16_le : Real.log 16 + 1 ≤ δ * Real.log (Real.log (z : ℝ)) := by
    have h2 : (Real.log 16 + 1) / δ ≤ Real.log (Real.log (z : ℝ)) :=
      le_trans (le_max_right _ _) hll
    have h3 := (div_le_iff₀ hδ).mp h2
    linarith
  set B16 := ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ Real.log (z : ℝ)
  have hlog_B16 :
      Real.log B16 =
        Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 16 - 2 * Real.log (Real.log (z : ℝ))) := by
    dsimp [B16]
    rw [Real.log_rpow (by positivity), Real.log_div hz_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog_div_ge :
      Real.log (z : ℝ) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))) ≤
        Real.log (B16 / (z : ℝ)) := by
    rw [Real.log_div (by positivity) hz_pos.ne', hlog_B16]
    have hinner :
        Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)) ≤
          Real.log (z : ℝ) - Real.log 16 - 2 * Real.log (Real.log (z : ℝ)) - 1 := by
      linarith
    calc Real.log (z : ℝ) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))
        ≤ Real.log (z : ℝ) *
            (Real.log (z : ℝ) - Real.log 16 - 2 * Real.log (Real.log (z : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left hinner hlog_pos.le
      _ = Real.log (z : ℝ) *
            (Real.log (z : ℝ) - Real.log 16 - 2 * Real.log (Real.log (z : ℝ))) -
          Real.log (z : ℝ) := by ring
  have hbase_ge :
      (z : ℝ) ^ (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))) ≤ B16 / (z : ℝ) := by
    rw [Real.rpow_def_of_pos hz_pos]
    exact (Real.le_log_iff_exp_le (by positivity)).mp hlog_div_ge
  have hbase_ge1 :
      (1 : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))) :=
    Real.one_le_rpow hz1 (by linarith)
  have hQ_ge_B16 : B16 ≤ (smoothBaseCard z : ℝ) := by
    rw [smoothBaseCard_def]
    exact Nat.le_ceil B16
  have hz_le_Q : z ≤ smoothBaseCard z := by
    have h1 : (1 : ℝ) ≤ B16 / (z : ℝ) := hbase_ge1.trans hbase_ge
    have hzR : (z : ℝ) ≤ B16 := (one_le_div hz_pos).mp h1
    exact_mod_cast hzR.trans hQ_ge_B16
  calc (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ)))
      = ((z : ℝ) ^ (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ^ (z : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
          congr 1; ring
    _ ≤ (B16 / (z : ℝ)) ^ (z : ℕ) := pow_le_pow_left₀ (by positivity) hbase_ge z
    _ ≤ ((smoothBaseCard z : ℝ) / (z : ℝ)) ^ (z : ℕ) :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hQ_ge_B16 hz_pos.le) z
    _ ≤ ((smoothBaseCard z).choose z : ℝ) :=
          div_pow_le_choose (by omega : 1 ≤ z) hz_le_Q

/-! ### 2. Analytic log-power and quotient bounds -/

private lemma eventually_log_divisor_rpow_le {A : ℝ} (hA : 2 ≤ A) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ∀ {d : ℕ}, 1 ≤ d →
        (d : ℝ) ≤ (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z →
        (Real.log ((d : ℝ) * c * (z : ℝ) ^ (3 * A))) ^ A ≤
          2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
  have hA_pos : 0 < A := by linarith
  have hc_pos : 0 < c := by linarith
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ (1 / A) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hA_pos)
  set η := (2 : ℝ) ^ (1 / A) - 1
  have hη : 0 < η := by linarith
  filter_upwards [Filter.eventually_ge_atTop 28,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.log c)),
    eventually_mul_log_log_le_log (by positivity : 0 < (5 * A + 2) / η)] with z hz28 hzc hrat
  intro d hd1 hd_le
  obtain ⟨hz_pos, hz1, hlog_ge_e, hlog_gt1, hlog_pos⟩ := log_bounds_of_ge_28 hz28
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (z : ℝ)) :=
    (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge_e
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (Real.log (z : ℝ)) := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_e
    linarith
  have hz3A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (3 * A) := Real.one_le_rpow hz1 (by positivity)
  have hlog_dc :
      Real.log ((d : ℝ) * c * (z : ℝ) ^ (3 * A)) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 *
          (1 + (5 * A + 2) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
    have hlog_d :
        Real.log (d : ℝ) ≤
          (z : ℝ) *
            (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
      calc Real.log (d : ℝ)
          ≤ Real.log ((2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z) :=
            Real.log_le_log hd_pos hd_le
        _ = (z : ℝ) * Real.log (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) :=
            Real.log_pow _ z
        _ = (z : ℝ) *
              (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
            ring
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hd_pos.ne' hc_pos.ne',
      Real.log_rpow hz_pos]
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
    have hsum_le :
        (z : ℝ) * (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) +
          Real.log c + 3 * A * Real.log (z : ℝ) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          (5 * A + 2) * (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
      have hterm1 : Real.log 2 ≤ Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by nlinarith
      have hterm2 :
          (2 * A + 1) * Real.log (Real.log (z : ℝ)) ≤
            (2 * A + 1) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
        have h1 : 0 ≤ (2 * A + 1) * Real.log (Real.log (z : ℝ)) := by positivity
        calc (2 * A + 1) * Real.log (Real.log (z : ℝ))
            = (2 * A + 1) * Real.log (Real.log (z : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (2 * A + 1) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_gt1.le h1
          _ = (2 * A + 1) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
      have hterm3 : Real.log c ≤ (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by nlinarith
        calc Real.log c ≤ (z : ℝ) * 1 := by linarith
          _ ≤ (z : ℝ) * (Real.log (z : ℝ) * Real.log (Real.log (z : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 hz_pos.le
          _ = (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
      have hterm4 :
          3 * A * Real.log (z : ℝ) ≤
            3 * A * (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (z : ℝ) * Real.log (Real.log (z : ℝ)) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * A * Real.log (z : ℝ))
        linarith
      nlinarith
    have hrhs_eq :
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 *
          (1 + (5 * A + 2) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) =
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          (5 * A + 2) * (z : ℝ) * Real.log (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
      field_simp [hlog_pos.ne']
    linarith
  have hfactor_le :
      1 + (5 * A + 2) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) ≤ (2 : ℝ) ^ (1 / A) := by
    have h1 : (5 * A + 2) * Real.log (Real.log (z : ℝ)) ≤ η * Real.log (z : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hrat hη.le
      rw [← mul_assoc, mul_div_cancel₀ _ hη.ne'] at hmul
      linarith
    have h2 : (5 * A + 2) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ) ≤ η :=
      (div_le_iff₀ hlog_pos).mpr h1
    dsimp [η] at h2
    linarith
  have hdc_ge1 : (1 : ℝ) ≤ (d : ℝ) * c := by nlinarith
  have hlog_dc_nn : 0 ≤ Real.log ((d : ℝ) * c * (z : ℝ) ^ (3 * A)) :=
    Real.log_nonneg (by nlinarith)
  have hbase_le :
      Real.log ((d : ℝ) * c * (z : ℝ) ^ (3 * A)) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 * (2 : ℝ) ^ (1 / A) :=
    hlog_dc.trans (mul_le_mul_of_nonneg_left hfactor_le (by positivity))
  calc (Real.log ((d : ℝ) * c * (z : ℝ) ^ (3 * A))) ^ A
      ≤ ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 * (2 : ℝ) ^ (1 / A)) ^ A :=
          Real.rpow_le_rpow hlog_dc_nn hbase_le hA_pos.le
    _ = ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) ^ A * ((2 : ℝ) ^ (1 / A)) ^ A :=
          Real.mul_rpow (by positivity) (by positivity)
    _ = (z : ℝ) ^ A * ((Real.log (z : ℝ)) ^ 2) ^ A * 2 := by
          rw [Real.mul_rpow hz_pos.le (by positivity), ← Real.rpow_mul (by norm_num),
            one_div_mul_cancel hA_pos.ne', Real.rpow_one]
    _ = 2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
          rw [← Real.rpow_natCast (Real.log (z : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
          push_cast; ring

private lemma eventually_poly_log_le_z_rpow {A δ : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ)
    {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ z : ℕ in Filter.atTop,
      C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
        (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
  have hC_pos : 0 < C := by linarith
  filter_upwards [Filter.eventually_ge_atTop 28,
    tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop (max C ((6 * A + 1) / (δ / 2))))] with z hz28 hz_ge
  obtain ⟨hz_pos, _, hlog_ge_e, hlog_gt1, hlog_pos⟩ := log_bounds_of_ge_28 hz28
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (z : ℝ)) :=
    (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge_e
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hlogC : Real.log C ≤ Real.log (z : ℝ) :=
    Real.log_le_log hC_pos (le_trans (le_max_left _ _) hz_ge)
  have hz_bound : (6 * A + 1) / (δ / 2) ≤ (z : ℝ) := le_trans (le_max_right _ _) hz_ge
  have hA_nn : 0 ≤ A := by linarith
  have hlog_lhs :
      Real.log (C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) ≤
        Real.log (z : ℝ) * ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
    have h1 : Real.log C + 2 * A * Real.log (z : ℝ) + 4 * A * Real.log (Real.log (z : ℝ)) ≤
        (6 * A + 1) * Real.log (z : ℝ) := by nlinarith
    have h2 : (6 * A + 1) ≤ (δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
      have h2a := (div_le_iff₀ (by positivity : 0 < δ / 2)).mp hz_bound
      nlinarith
    nlinarith
  calc C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)
      ≤ Real.exp (Real.log (z : ℝ) * ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)))) :=
          (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs
    _ = (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) :=
          (Real.rpow_def_of_pos hz_pos _).symm

private lemma eventually_poly_log_lt_q_lower_bound {A : ℝ} (hA : 2 ≤ A)
    {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ z : ℕ in Filter.atTop,
      C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) + 1 <
        ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    hlog_atTop.eventually
      (Filter.eventually_ge_atTop (Real.log 6 + 6 * A + Real.log (C + 1) + 1))] with z hz28 hlog_ge
  dsimp only [Function.comp_apply] at hlog_ge
  obtain ⟨hz_pos, hz1, _, _, hlog_pos⟩ := log_bounds_of_ge_28 hz28
  have hA_nn : 0 ≤ A := by linarith
  have hlhs_le :
      C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) + 1 ≤
        (C + 1) * (z : ℝ) ^ (6 * A) := by
    have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    have hlog4A : (Real.log (z : ℝ)) ^ (4 * A) ≤ (z : ℝ) ^ (4 * A) :=
      Real.rpow_le_rpow hlog_pos.le hlog_le_z (by positivity)
    have hz2A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hz4A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (4 * A) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hprod_eq : (z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A) = (z : ℝ) ^ (6 * A) := by
      rw [← Real.rpow_add hz_pos]
      congr 1; ring
    have h1 : C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤ C * (z : ℝ) ^ (6 * A) := by
      calc C * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)
          ≤ C * (z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A) :=
              mul_le_mul_of_nonneg_left hlog4A (by positivity)
        _ = C * ((z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A)) := by ring
        _ = C * (z : ℝ) ^ (6 * A) := by rw [hprod_eq]
    have h2 : (1 : ℝ) ≤ (z : ℝ) ^ (6 * A) := by
      rw [← hprod_eq]; nlinarith
    linarith
  have hlog_cmp :
      Real.log ((C + 1) * (z : ℝ) ^ (6 * A)) < Real.log (((z : ℝ) / 6) ^ Real.log (z : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hz_pos,
      Real.log_rpow (by positivity), Real.log_div hz_pos.ne' (by norm_num)]
    have hsub_ge : 6 * A + Real.log (C + 1) + 1 ≤ Real.log (z : ℝ) - Real.log 6 := by linarith
    have hmul_ge :
        (6 * A + Real.log (C + 1) + 1) * Real.log (z : ℝ) ≤
          Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6) := by
      nlinarith
    have hlogC1_nn : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
    nlinarith
  exact hlhs_le.trans_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_cmp)

/-! ### 3. Lemma `\ref{P1bound}`: existence of $k_1$ with large $\mathcal{P}_{k_1}^{(1)}$ -/

/-- Assuming Heath-Brown's least-prime bound with exponent $A \ge 2$, for every integer
$\nu \ge 2$, every $\delta > 0$, and all sufficiently large $z$, given subsets
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ with
$|\mathcal{Q}_1| = \mathrm{smoothBaseCard}(z)$, there exists
$1 \le k_1 \le 3 \nu z^A (\log z)^{2A}$ coprime to $\nu L_1 L_2$ such that
\[
  |\mathcal{P}_{k_1}^{(1)}| \ge z^{z \log z - (2 + \delta) z \log \log z}.
\] -/
theorem exists_arithProgPrimeSet_one_lower_bound
    {A : ℝ} (hA : 2 ≤ A) {L_HB : ℕ}
    (hHB_spec : ∀ l : ℕ, L_HB ≤ l → ∀ b : ℕ, Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧ (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A)
    {ν : ℕ} (hν_ge : 2 ≤ ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Q₁.card = smoothBaseCard z →
      ∃ k₁ : ℕ, 1 ≤ k₁ ∧
        (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ∧
        Nat.Coprime k₁ (ν * (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((arithProgPrimeSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) (∏ q ∈ Q₁, q) z k₁).card : ℝ) := by
  have hν_pos : 0 < ν := by omega
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge
  have hνsq_ge1 : (1 : ℝ) ≤ ((ν ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν hν_pos
    exact_mod_cast this
  have hC_ge1 : (1 : ℝ) ≤ 3 * (ν : ℝ) := by linarith
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      16 ≤ z ∧ 2 * L_HB + 2 ≤ z ∧
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        ((smoothBaseCard z).choose z : ℝ) ∧
      (∀ {d : ℕ}, 1 ≤ d →
        (d : ℝ) ≤ (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z →
        (Real.log ((d : ℝ) * ((ν ^ 2 : ℕ) : ℝ) * (z : ℝ) ^ (3 * A))) ^ A ≤
          2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) ∧
      3 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
        (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ∧
      3 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) + 1 <
        ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      Filter.eventually_ge_atTop (2 * L_HB + 2),
      choose_smoothBaseCard_lower_bound (half_pos hδ),
      eventually_log_divisor_rpow_le hA hνsq_ge1,
      eventually_poly_log_le_z_rpow hA hδ hC_ge1,
      eventually_poly_log_lt_q_lower_bound hA hC_ge1] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz {j₀ Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hQ₁_card ↦ ?_⟩
  obtain ⟨hz16, hz_LHB, hchoose_lb, hlog_d_ub, hpoly_z_rpow, hpoly_lt_q⟩ := hZ₀ z hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hz_pos]
    have : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hzA_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ A := Real.one_le_rpow hz1 (by positivity)
  have hlog2A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
    Real.one_le_rpow hlog_gt1.le (by positivity)
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  have hL₁_pos : 0 < L₁ := smoothModulus_pos hQ₁
  have hL₂_pos : 0 < L₂ := smoothModulus_pos hQ₂
  have hQ₁_prime : ∀ q ∈ Q₁, q.Prime := fun q hq ↦ (mem_smoothPrimeSet_iff.mp (hQ₁ hq)).1
  have hQ₂_prime : ∀ q ∈ Q₂, q.Prime := fun q hq ↦ (mem_smoothPrimeSet_iff.mp (hQ₂ hq)).1
  set K₁' := ⌊2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)⌋₊
  have hK₁'_pos : 1 ≤ K₁' := by
    have h2_le : (2 : ℝ) ≤ 2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by nlinarith
    exact Nat.le_floor (by push_cast; linarith)
  have hK₁'_le : (K₁' : ℝ) ≤ 2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) :=
    Nat.floor_le (by positivity)
  have hk_bound_of_le : ∀ k' : ℕ, k' ≤ K₁' →
      1 ≤ ν * k' + 1 ∧
      ((ν * k' + 1 : ℕ) : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ∧
      Nat.Coprime (ν * k' + 1) (ν * L₁ * L₂) := by
    intro k' hk'
    have hk'R : (k' : ℝ) ≤ 2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) :=
      (Nat.cast_le.mpr hk').trans hK₁'_le
    have hk_ub :
        ((ν * k' + 1 : ℕ) : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
      push_cast
      nlinarith
    have hk_lt_q_lb : ((ν * k' + 1 : ℕ) : ℝ) < ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
      have h1 : (z : ℝ) ^ A ≤ (z : ℝ) ^ (2 * A) :=
        Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
      have h2 : (Real.log (z : ℝ)) ^ (2 * A) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
      have h3 :
          3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ≤
            3 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        gcongr
      linarith
    have hk_cop_ν : Nat.Coprime (ν * k' + 1) ν := by
      refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_antisymm ?_ (Nat.one_dvd _))
      have h1 : Nat.gcd (ν * k' + 1) ν ∣ ν * k' + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (ν * k' + 1) ν ∣ ν * k' := (Nat.gcd_dvd_right _ _).mul_right k'
      exact (Nat.dvd_add_right h2).mp h1
    have hk_cop_prod : ∀ {Q : Finset ℕ}, Q ⊆ smoothPrimeSet z j₀ →
        Nat.Coprime (ν * k' + 1) (∏ q ∈ Q, q) := by
      intro Q hQ
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hqp := (mem_smoothPrimeSet_iff.mp (hQ hq)).1
      have hq_lb := (mem_smoothPrimeSubset_bounds (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ hq).1
      have hk_lt_q : ν * k' + 1 < q := by exact_mod_cast hk_lt_q_lb.trans_le hq_lb
      exact (hqp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hk_lt_q).symm
    refine ⟨by omega, hk_ub, ?_⟩
    exact (hk_cop_ν.mul_right (hk_cop_prod hQ₁)).mul_right (hk_cop_prod hQ₂)
  let 𝒟₁ := L₁.divisors.filter fun d ↦ d.primeFactors.card = z
  have hex_prime : ∀ d₁ : ℕ, d₁ ∈ 𝒟₁ →
      ∃ k' : ℕ, ∃ p : ℕ, k' ≤ K₁' ∧
        p ∈ arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1) ∧
        d₁ * (ν * k' + 1) * ν + 1 = p := by
    intro d₁ hd₁
    obtain ⟨hd₁_mem, hd₁_card⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨hd₁_dvd, _⟩ := Nat.mem_divisors.mp hd₁_mem
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd hL₁_pos
    have hd₁_ge_LHB : L_HB ≤ d₁ * ν ^ 2 := by
      have hpf_ne : d₁.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq_pf⟩ := hpf_ne
      have hq_dvd_d₁ : q ∣ d₁ := Nat.dvd_of_mem_primeFactors hq_pf
      have hq_dvd_L₁ : q ∣ L₁ := hq_dvd_d₁.trans hd₁_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      obtain ⟨q', hq'Q₁, hq_dvd_q'⟩ := hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd_L₁
      have hqq' : q = q' := (Nat.prime_dvd_prime_iff_eq hq_prime (hQ₁_prime q' hq'Q₁)).mp hq_dvd_q'
      subst hqq'
      obtain ⟨_, g, hg_dvd, hg_card, hg_eq⟩ := mem_smoothPrimeSet_iff.mp (hQ₁ hq'Q₁)
      have hg_pf_ne : g.primeFactors.Nonempty :=
        Finset.card_pos.mp (by rw [hg_card]; exact Nat.floor_pos.mpr hlog_gt1.le)
      obtain ⟨r, hr_pf⟩ := hg_pf_ne
      obtain ⟨_, hr_lo, _⟩ := mem_primeFactors_dvd_primeIntervalProd hg_dvd hr_pf
      have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_pf
      have hr_le_g : r ≤ g :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg_dvd (primeIntervalProd_pos z)) hr_dvd_g
      have hLHB_le : L_HB ≤ (z + 1) / 2 := by omega
      have h1 : (z + 1) / 2 ≤ d₁ := by
        have hg_le_gj : g ≤ g * j₀ := Nat.le_mul_of_pos_right g hj₀_pos
        have hr_le_q : r ≤ q := by omega
        exact hr_lo.trans (hr_le_q.trans (Nat.le_of_dvd hd₁_pos hq_dvd_d₁))
      have h2 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν hν_pos
      nlinarith
    have hcop_b₁ : Nat.Coprime (1 + d₁ * ν) (d₁ * ν ^ 2) := by
      have hmod_eq : d₁ * ν ^ 2 = (d₁ * ν) * ν := by ring
      rw [hmod_eq]
      have hc1 : Nat.Coprime (1 + d₁ * ν) (d₁ * ν) := by
        rw [Nat.add_comm]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have hc2 : Nat.Coprime (1 + d₁ * ν) ν := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.coprime_mul_left_add_left]
        exact Nat.coprime_one_left _
      exact hc1.mul_right hc2
    obtain ⟨p, hp_prime, hp_mod, hp_lt⟩ := hHB_spec (d₁ * ν ^ 2) hd₁_ge_LHB (1 + d₁ * ν) hcop_b₁
    have hp_ge_b₁ : 1 + d₁ * ν ≤ p := by
      have hb₁_lt_mod : 1 + d₁ * ν < d₁ * ν ^ 2 := by
        have : 2 ≤ d₁ * ν := by nlinarith
        have : d₁ * ν * 2 ≤ d₁ * ν ^ 2 := by
          calc d₁ * ν * 2 ≤ d₁ * ν * ν := Nat.mul_le_mul_left _ hν_ge
            _ = d₁ * ν ^ 2 := by ring
        omega
      by_contra hlt
      push Not at hlt
      have heq_mod : p % (d₁ * ν ^ 2) = (1 + d₁ * ν) % (d₁ * ν ^ 2) := hp_mod
      rw [Nat.mod_eq_of_lt (lt_trans hlt hb₁_lt_mod), Nat.mod_eq_of_lt hb₁_lt_mod] at heq_mod
      omega
    have hdvd_diff : d₁ * ν ^ 2 ∣ p - (1 + d₁ * ν) :=
      (Nat.modEq_iff_dvd' hp_ge_b₁).mp hp_mod.symm
    obtain ⟨k', hk'_eq⟩ := hdvd_diff
    have hp_form : p = d₁ * (ν * k' + 1) * ν + 1 := by
      have : p = (1 + d₁ * ν) + d₁ * ν ^ 2 * k' := by omega
      linarith
    have hk'_le : k' ≤ K₁' := by
      have hd₁_ub := dvd_smoothModulus_le (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ₁ hd₁_dvd hd₁_card
      have hlog_ub := hlog_d_ub hd₁_pos hd₁_ub
      have hl₁_pos : (0 : ℝ) < ((d₁ * ν ^ 2 : ℕ) : ℝ) := by positivity
      have hk'_lt_rpow : (k' : ℝ) < (Real.log ((d₁ * ν ^ 2 : ℕ) : ℝ)) ^ A := by
        have hp_gt_nat : d₁ * ν ^ 2 * k' < p := by
          have hexp : d₁ * (ν * k' + 1) * ν = d₁ * ν ^ 2 * k' + d₁ * ν := by ring
          have hpos : 1 ≤ d₁ * ν := Nat.mul_pos hd₁_pos hν_pos
          omega
        have hp_gt : ((d₁ * ν ^ 2 : ℕ) : ℝ) * (k' : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_nat
        exact (mul_lt_mul_iff_of_pos_left hl₁_pos).mp (hp_gt.trans hp_lt)
      have hle_z3A :
          ((d₁ * ν ^ 2 : ℕ) : ℝ) ≤ (d₁ : ℝ) * ((ν ^ 2 : ℕ) : ℝ) * (z : ℝ) ^ (3 * A) := by
        have hz3A : (1 : ℝ) ≤ (z : ℝ) ^ (3 * A) := Real.one_le_rpow hz1 (by positivity)
        have hcast_eq : ((d₁ * ν ^ 2 : ℕ) : ℝ) = (d₁ : ℝ) * ((ν ^ 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast_eq]
        nlinarith
      have hrpow_mono :
          (Real.log ((d₁ * ν ^ 2 : ℕ) : ℝ)) ^ A ≤
            (Real.log ((d₁ : ℝ) * ((ν ^ 2 : ℕ) : ℝ) * (z : ℝ) ^ (3 * A))) ^ A := by
        have h1 : (1 : ℝ) ≤ ((d₁ * ν ^ 2 : ℕ) : ℝ) := by
          have : 1 ≤ d₁ * ν ^ 2 := Nat.mul_pos hd₁_pos (Nat.one_le_pow 2 ν hν_pos)
          exact_mod_cast this
        exact Real.rpow_le_rpow (Real.log_nonneg h1)
          (Real.log_le_log hl₁_pos hle_z3A) (by positivity)
      exact Nat.le_floor ((hk'_lt_rpow.le.trans hrpow_mono).trans hlog_ub)
    obtain ⟨_, _, hk_cop⟩ := hk_bound_of_le k' hk'_le
    have hp_mem : p ∈ arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1) :=
      (mem_arithProgPrimeSet_iff hL₁_pos.ne').mpr
        ⟨hp_prime, hk_cop, d₁, hd₁_dvd, hd₁_card, hp_form.symm⟩
    exact ⟨k', p, hk'_le, hp_mem, hp_form.symm⟩
  choose fk fp hfk_le hfp_mem hfp_eq using hex_prime
  let sigP1 := (Finset.Icc 0 K₁').sigma fun k' ↦ arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1)
  have hmaps :
      Set.MapsTo (fun d₁ : 𝒟₁ ↦ (⟨fk d₁.1 d₁.2, fp d₁.1 d₁.2⟩ : (_k' : ℕ) × ℕ))
        (𝒟₁.attach : Finset 𝒟₁) sigP1 := by
    intro d₁ _
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfk_le d₁.1 d₁.2⟩, hfp_mem d₁.1 d₁.2⟩
  have hinj :
      Set.InjOn (fun d₁ : 𝒟₁ ↦ (⟨fk d₁.1 d₁.2, fp d₁.1 d₁.2⟩ : (_k' : ℕ) × ℕ))
        (𝒟₁.attach : Finset 𝒟₁) := by
    intro d₁ _ d₂ _ heq
    obtain ⟨hm_eq, hp_heq⟩ := Sigma.mk.inj_iff.mp heq
    have hp_eq' : fp d₁.1 d₁.2 = fp d₂.1 d₂.2 := eq_of_heq hp_heq
    have hprod_eq :
        d₁.1 * (ν * fk d₁.1 d₁.2 + 1) * ν + 1 = d₂.1 * (ν * fk d₂.1 d₂.2 + 1) * ν + 1 := by
      rw [hfp_eq d₁.1 d₁.2, hfp_eq d₂.1 d₂.2, hp_eq']
    rw [hm_eq] at hprod_eq
    have hfac_pos : 0 < (ν * fk d₂.1 d₂.2 + 1) * ν := Nat.mul_pos (by omega) hν_pos
    have hmul_eq :
        d₁.1 * ((ν * fk d₂.1 d₂.2 + 1) * ν) = d₂.1 * ((ν * fk d₂.1 d₂.2 + 1) * ν) := by
      linarith
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hfac_pos hmul_eq)
  have h𝒟₁_le_sum :
      𝒟₁.card ≤ ∑ k' ∈ Finset.Icc 0 K₁', (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1)).card := by
    calc 𝒟₁.card = 𝒟₁.attach.card := Finset.card_attach.symm
      _ ≤ sigP1.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = ∑ k' ∈ Finset.Icc 0 K₁', (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1)).card :=
          Finset.card_sigma _ _
  have h𝒟₁_ge : (smoothBaseCard z).choose z ≤ 𝒟₁.card := by
    rw [← hQ₁_card]
    exact card_powersetCard_le_card_divisors_primeFactors hQ₁_prime z
  have hsum_le_max :
      ∃ k'₀ ∈ Finset.Icc 0 K₁',
        𝒟₁.card ≤ (K₁' + 1) * (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card := by
    have hne : (Finset.Icc 0 K₁').Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    obtain ⟨k'₀, hk'₀_mem, hk'₀_max⟩ :=
      Finset.exists_max_image (Finset.Icc 0 K₁')
        (fun k' ↦ (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1)).card) hne
    refine ⟨k'₀, hk'₀_mem, ?_⟩
    calc 𝒟₁.card
        ≤ ∑ k' ∈ Finset.Icc 0 K₁', (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k' + 1)).card := h𝒟₁_le_sum
      _ ≤ ∑ _k' ∈ Finset.Icc 0 K₁', (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card :=
          Finset.sum_le_sum hk'₀_max
      _ = (Finset.Icc 0 K₁').card * (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card := by
          simp
      _ = (K₁' + 1) * (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card := by
          simp [Nat.card_Icc]
  obtain ⟨k'₀, hk'₀_mem, hmax_bound⟩ := hsum_le_max
  have hk'₀_le : k'₀ ≤ K₁' := (Finset.mem_Icc.mp hk'₀_mem).2
  obtain ⟨hk₁_pos, hk₁_ub, hk₁_cop⟩ := hk_bound_of_le k'₀ hk'₀_le
  refine ⟨ν * k'₀ + 1, hk₁_pos, hk₁_ub, hk₁_cop, ?_⟩
  have hK₁'_plus1_le :
      ((K₁' + 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    have h1 :
        ((K₁' + 1 : ℕ) : ℝ) ≤
          3 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
      push_cast
      have h2 : (z : ℝ) ^ A ≤ (z : ℝ) ^ (2 * A) :=
        Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
      have h3 : (Real.log (z : ℝ)) ^ (2 * A) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
      have hz2A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) := Real.one_le_rpow hz1 (by positivity)
      have hlog4A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.one_le_rpow hlog_gt1.le (by positivity)
      have h1_le :
          (1 : ℝ) ≤ (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith) hz2A_ge1) hlog4A_ge1
      have h2_le :
          2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ≤
            2 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        calc 2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)
            ≤ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by gcongr
          _ = 2 * 1 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by ring
          _ ≤ 2 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by gcongr; linarith
      linarith
    exact h1.trans hpoly_z_rpow
  have hK_pos : (0 : ℝ) < ((K₁' + 1 : ℕ) : ℝ) := by positivity
  have hcast_max :
      ((smoothBaseCard z).choose z : ℝ) ≤
        ((K₁' + 1 : ℕ) : ℝ) *
          ((arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card : ℝ) := by
    have hnat : (smoothBaseCard z).choose z ≤
        (K₁' + 1) * (arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card :=
      h𝒟₁_ge.trans hmax_bound
    exact_mod_cast hnat
  have hdiv_le :
      ((smoothBaseCard z).choose z : ℝ) / ((K₁' + 1 : ℕ) : ℝ) ≤
        ((arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card : ℝ) :=
    (div_le_iff₀ hK_pos).mpr (by linarith)
  calc (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ)))
      = (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
            (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) /
          (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
          rw [← Real.rpow_sub hz_pos]
          congr 1; ring
    _ ≤ ((smoothBaseCard z).choose z : ℝ) / ((K₁' + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) hchoose_lb hK_pos hK₁'_plus1_le
    _ ≤ ((arithProgPrimeSet ν L₁ L₂ L₁ z (ν * k'₀ + 1)).card : ℝ) := hdiv_le

/-! ### 4. Lemma `\ref{P2bound}`: existence of $k_2$ coprime to $k_1$ with large
$\mathcal{P}_{k_2}^{(2)}$ -/

/-- Assuming Heath-Brown's least-prime bound with exponent $A \ge 2$, for every positive even
integer $\nu \ge 2$, every $\delta > 0$, and all sufficiently large $z$, given subsets
$\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ with
$|\mathcal{Q}_2| = \mathrm{smoothBaseCard}(z)$ and a multiplier
$1 \le k_1 \le 3 \nu z^A (\log z)^{2A}$ coprime to $\nu L_1 L_2$, there exists
$1 \le k_2 \le 7 \nu^2 z^{2A} (\log z)^{4A}$ coprime to $\nu L_1 L_2$ and $k_1$ such that
\[
  |\mathcal{P}_{k_2}^{(2)}| \ge z^{z \log z - (2 + \delta) z \log \log z}.
\] -/
theorem exists_arithProgPrimeSet_two_lower_bound
    {A : ℝ} (hA : 2 ≤ A) {L_HB : ℕ}
    (hHB_spec : ∀ l : ℕ, L_HB ≤ l → ∀ b : ℕ, Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧ (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A)
    {ν : ℕ} (hν_ge : 2 ≤ ν) (hν_even : Even ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k₁ : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Q₂.card = smoothBaseCard z →
      1 ≤ k₁ → (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) →
      Nat.Coprime k₁ (ν * (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) →
      ∃ k₂ : ℕ, 1 ≤ k₂ ∧
        (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ∧
        Nat.Coprime k₂ (ν * (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q)) ∧
        Nat.Coprime k₁ k₂ ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((arithProgPrimeSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) (∏ q ∈ Q₂, q) z k₂).card : ℝ) := by
  have hν_pos : 0 < ν := by omega
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge
  have hν3 : (8 : ℝ) ≤ (ν : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (ν : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hνR 3
  have hC_ge1 : (1 : ℝ) ≤ 3 * (ν : ℝ) ^ 3 := by linarith
  have hC7_ge1 : (1 : ℝ) ≤ 7 * (ν : ℝ) ^ 2 := by nlinarith
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      16 ≤ z ∧ 2 * L_HB + 2 ≤ z ∧
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        ((smoothBaseCard z).choose z : ℝ) ∧
      (∀ {d : ℕ}, 1 ≤ d →
        (d : ℝ) ≤ (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z →
        (Real.log ((d : ℝ) * (3 * (ν : ℝ) ^ 3) * (z : ℝ) ^ (3 * A))) ^ A ≤
          2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) ∧
      7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
        (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ∧
      7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) + 1 <
        ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      Filter.eventually_ge_atTop (2 * L_HB + 2),
      choose_smoothBaseCard_lower_bound (half_pos hδ),
      eventually_log_divisor_rpow_le hA hC_ge1,
      eventually_poly_log_le_z_rpow hA hδ hC7_ge1,
      eventually_poly_log_lt_q_lower_bound hA hC7_ge1] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz {j₀ k₁ Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hQ₂_card
      hk₁_pos hk₁_ub hk₁_cop ↦ ?_⟩
  obtain ⟨hz16, hz_LHB, hchoose_lb, hlog_d_ub, hpoly_z_rpow, hpoly_lt_q⟩ := hZ₀ z hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hz_pos]
    have : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hzA_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ A := Real.one_le_rpow hz1 (by positivity)
  have hlog2A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
    Real.one_le_rpow hlog_gt1.le (by positivity)
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  have hL₁_pos : 0 < L₁ := smoothModulus_pos hQ₁
  have hL₂_pos : 0 < L₂ := smoothModulus_pos hQ₂
  have hQ₂_prime : ∀ q ∈ Q₂, q.Prime := fun q hq ↦ (mem_smoothPrimeSet_iff.mp (hQ₂ hq)).1
  have hk₁_cop_ν : Nat.Coprime k₁ ν :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ν L₁) L₂) hk₁_cop
  have hk₁_cop_L₂ : Nat.Coprime k₁ L₂ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left L₂ (ν * L₁)) hk₁_cop
  have hcop_2_k₁ : Nat.Coprime 2 k₁ := by
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    obtain ⟨s, hs⟩ := hdvd
    obtain ⟨t, ht⟩ := hν_even
    have h2_dvd : 2 ∣ Nat.gcd k₁ ν := Nat.dvd_gcd ⟨s, hs⟩ ⟨t, by omega⟩
    rw [hk₁_cop_ν.gcd_eq_one] at h2_dvd
    omega
  set M₂' := ⌊6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)⌋₊
  have hM₂'_pos : 1 ≤ M₂' := by
    have h6_le : (6 : ℝ) ≤ 6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
      have hz2A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) := Real.one_le_rpow hz1 (by positivity)
      have hlog4A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.one_le_rpow hlog_gt1.le (by positivity)
      have hprod1 : (1 : ℝ) ≤ (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith) hz2A_ge1) hlog4A_ge1
      linarith
    exact Nat.le_floor (by push_cast; linarith)
  have hM₂'_le : (M₂' : ℝ) ≤ 6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
    Nat.floor_le (by positivity)
  have hk_bound_of_le : ∀ m : ℕ, m ≤ M₂' →
      1 ≤ ν * m + 1 ∧
      ((ν * m + 1 : ℕ) : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ∧
      Nat.Coprime (ν * m + 1) (ν * L₁ * L₂) := by
    intro m hm
    have hmR : (m : ℝ) ≤ 6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
      (Nat.cast_le.mpr hm).trans hM₂'_le
    have hk_ub :
        ((ν * m + 1 : ℕ) : ℝ) ≤
          7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
      push_cast
      have hz2A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) := Real.one_le_rpow hz1 (by positivity)
      have hlog4A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.one_le_rpow hlog_gt1.le (by positivity)
      have hmul_ν :
          (ν : ℝ) * (m : ℝ) ≤
            6 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        have h1 := mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ (ν : ℝ))
        linarith
      have hν2_ge1 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
      have h1_le :
          (1 : ℝ) ≤ (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hν2_ge1 hz2A_ge1) hlog4A_ge1
      linarith
    have hk_lt_q_lb : ((ν * m + 1 : ℕ) : ℝ) < ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
      linarith
    have hk_cop_ν : Nat.Coprime (ν * m + 1) ν := by
      refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_antisymm ?_ (Nat.one_dvd _))
      have h1 : Nat.gcd (ν * m + 1) ν ∣ ν * m + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (ν * m + 1) ν ∣ ν * m := (Nat.gcd_dvd_right _ _).mul_right m
      exact (Nat.dvd_add_right h2).mp h1
    have hk_cop_prod : ∀ {Q : Finset ℕ}, Q ⊆ smoothPrimeSet z j₀ →
        Nat.Coprime (ν * m + 1) (∏ q ∈ Q, q) := by
      intro Q hQ
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hqp := (mem_smoothPrimeSet_iff.mp (hQ hq)).1
      have hq_lb := (mem_smoothPrimeSubset_bounds (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ hq).1
      have hk_lt_q : ν * m + 1 < q := by exact_mod_cast hk_lt_q_lb.trans_le hq_lb
      exact (hqp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hk_lt_q).symm
    refine ⟨by omega, hk_ub, ?_⟩
    exact (hk_cop_ν.mul_right (hk_cop_prod hQ₁)).mul_right (hk_cop_prod hQ₂)
  have hmodEq_coprime : ∀ {a b n : ℕ}, a ≡ b [MOD n] → (Nat.Coprime a n ↔ Nat.Coprime b n) := by
    intro a b n hmod
    simp only [Nat.coprime_iff_gcd_eq_one]
    rw [Nat.gcd_comm a n, Nat.gcd_rec n a, hmod, ← Nat.gcd_rec n b, Nat.gcd_comm n b]
  let 𝒟₂ := L₂.divisors.filter fun d ↦ d.primeFactors.card = z
  have hex_prime : ∀ d₂ : ℕ, d₂ ∈ 𝒟₂ →
      ∃ m : ℕ, ∃ p : ℕ, m ≤ M₂' ∧
        Nat.Coprime k₁ (ν * m + 1) ∧
        p ∈ arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1) ∧
        d₂ * (ν * m + 1) * ν + 1 = p := by
    intro d₂ hd₂
    obtain ⟨hd₂_mem, hd₂_card⟩ := Finset.mem_filter.mp hd₂
    obtain ⟨hd₂_dvd, _⟩ := Nat.mem_divisors.mp hd₂_mem
    have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd hL₂_pos
    have hd₂_ge_LHB : L_HB ≤ d₂ * ν ^ 2 * k₁ := by
      have hpf_ne : d₂.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq_pf⟩ := hpf_ne
      have hq_dvd_d₂ : q ∣ d₂ := Nat.dvd_of_mem_primeFactors hq_pf
      have hq_dvd_L₂ : q ∣ L₂ := hq_dvd_d₂.trans hd₂_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      obtain ⟨q', hq'Q₂, hq_dvd_q'⟩ := hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd_L₂
      have hqq' : q = q' := (Nat.prime_dvd_prime_iff_eq hq_prime (hQ₂_prime q' hq'Q₂)).mp hq_dvd_q'
      subst hqq'
      obtain ⟨_, g, hg_dvd, hg_card, hg_eq⟩ := mem_smoothPrimeSet_iff.mp (hQ₂ hq'Q₂)
      have hg_pf_ne : g.primeFactors.Nonempty :=
        Finset.card_pos.mp (by rw [hg_card]; exact Nat.floor_pos.mpr hlog_gt1.le)
      obtain ⟨r, hr_pf⟩ := hg_pf_ne
      obtain ⟨_, hr_lo, _⟩ := mem_primeFactors_dvd_primeIntervalProd hg_dvd hr_pf
      have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_pf
      have hr_le_g : r ≤ g :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg_dvd (primeIntervalProd_pos z)) hr_dvd_g
      have hLHB_le : L_HB ≤ (z + 1) / 2 := by omega
      have h1 : (z + 1) / 2 ≤ d₂ := by
        have hg_le_gj : g ≤ g * j₀ := Nat.le_mul_of_pos_right g hj₀_pos
        have hr_le_q : r ≤ q := by omega
        exact hr_lo.trans (hr_le_q.trans (Nat.le_of_dvd hd₂_pos hq_dvd_d₂))
      have h2 : 1 ≤ ν ^ 2 * k₁ := Nat.mul_pos (Nat.one_le_pow 2 ν hν_pos) hk₁_pos
      have hd₂_le_prod : d₂ ≤ d₂ * ν ^ 2 * k₁ := by
        calc d₂ = d₂ * 1 := (Nat.mul_one d₂).symm
          _ ≤ d₂ * (ν ^ 2 * k₁) := Nat.mul_le_mul_left d₂ h2
          _ = d₂ * ν ^ 2 * k₁ := by ring
      exact hLHB_le.trans (h1.trans hd₂_le_prod)
    have hcop_mod_k₁ : Nat.Coprime (d₂ * ν ^ 2) k₁ := by
      have hd₂_cop_k₁ : Nat.Coprime d₂ k₁ := (hk₁_cop_L₂.coprime_dvd_right hd₂_dvd).symm
      have hν2_cop_k₁ : Nat.Coprime (ν ^ 2) k₁ := hk₁_cop_ν.symm.pow_left 2
      exact hd₂_cop_k₁.mul_left hν2_cop_k₁
    obtain ⟨b₂, hb₂_mod1, hb₂_mod2⟩ := Nat.chineseRemainder hcop_mod_k₁ (1 + d₂ * ν) 2
    have hcop_b₂_mod1 : Nat.Coprime b₂ (d₂ * ν ^ 2) := by
      rw [hmodEq_coprime hb₂_mod1]
      have hmod_eq : d₂ * ν ^ 2 = (d₂ * ν) * ν := by ring
      rw [hmod_eq]
      have hc1 : Nat.Coprime (1 + d₂ * ν) (d₂ * ν) := by
        rw [Nat.add_comm]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have hc2 : Nat.Coprime (1 + d₂ * ν) ν := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.coprime_mul_left_add_left]
        exact Nat.coprime_one_left _
      exact hc1.mul_right hc2
    have hcop_b₂_k₁ : Nat.Coprime b₂ k₁ := by
      rw [hmodEq_coprime hb₂_mod2]
      exact hcop_2_k₁
    have hcop_b₂ : Nat.Coprime b₂ (d₂ * ν ^ 2 * k₁) := hcop_b₂_mod1.mul_right hcop_b₂_k₁
    obtain ⟨p, hp_prime, hp_mod, hp_lt⟩ :=
      hHB_spec (d₂ * ν ^ 2 * k₁) hd₂_ge_LHB b₂ hcop_b₂
    have hp_mod1 : p ≡ 1 + d₂ * ν [MOD d₂ * ν ^ 2] :=
      (hp_mod.of_mul_right k₁).trans hb₂_mod1
    have hp_mod2 : p ≡ 2 [MOD k₁] :=
      (hp_mod.of_mul_left (d₂ * ν ^ 2)).trans hb₂_mod2
    have hp_ge_b₁ : 1 + d₂ * ν ≤ p := by
      have hb₁_lt_mod : 1 + d₂ * ν < d₂ * ν ^ 2 := by
        have hdn_ge2 : 2 ≤ d₂ * ν := by
          calc 2 = 1 * 2 := by norm_num
            _ ≤ d₂ * ν := Nat.mul_le_mul hd₂_pos hν_ge
        have hdn_sq : d₂ * ν * 2 ≤ d₂ * ν ^ 2 := by
          calc d₂ * ν * 2 ≤ d₂ * ν * ν := Nat.mul_le_mul_left _ hν_ge
            _ = d₂ * ν ^ 2 := by ring
        omega
      by_contra hlt
      push Not at hlt
      have heq_mod : p % (d₂ * ν ^ 2) = (1 + d₂ * ν) % (d₂ * ν ^ 2) := hp_mod1
      rw [Nat.mod_eq_of_lt (lt_trans hlt hb₁_lt_mod), Nat.mod_eq_of_lt hb₁_lt_mod] at heq_mod
      omega
    have hdvd_diff : d₂ * ν ^ 2 ∣ p - (1 + d₂ * ν) :=
      (Nat.modEq_iff_dvd' hp_ge_b₁).mp hp_mod1.symm
    obtain ⟨m, hm_eq⟩ := hdvd_diff
    have hp_form : p = d₂ * (ν * m + 1) * ν + 1 := by
      have : p = (1 + d₂ * ν) + d₂ * ν ^ 2 * m := by omega
      linarith
    have hk_cop_k₁ : Nat.Coprime k₁ (ν * m + 1) := by
      have hmod_one : d₂ * (ν * m + 1) * ν + 1 ≡ 1 + 1 [MOD k₁] := by
        rw [← hp_form]
        exact hp_mod2
      have hmod_one' : d₂ * (ν * m + 1) * ν ≡ 1 [MOD k₁] :=
        Nat.ModEq.add_right_cancel' 1 hmod_one
      have hcop_prod : Nat.Coprime (d₂ * (ν * m + 1) * ν) k₁ := by
        rw [hmodEq_coprime hmod_one']
        exact Nat.coprime_one_left k₁
      exact (Nat.Coprime.coprime_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left (ν * m + 1) d₂) ν) hcop_prod).symm
    have hm_le : m ≤ M₂' := by
      have hd₂_ub := dvd_smoothModulus_le (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ₂ hd₂_dvd hd₂_card
      have hlog_ub := hlog_d_ub hd₂_pos hd₂_ub
      have hl₂_pos : (0 : ℝ) < ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ) := by positivity
      have hm_lt_rpow : (m : ℝ) < (k₁ : ℝ) * (Real.log ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ)) ^ A := by
        have hp_gt_nat : d₂ * ν ^ 2 * m < p := by
          have hexp : d₂ * (ν * m + 1) * ν = d₂ * ν ^ 2 * m + d₂ * ν := by ring
          have hpos : 1 ≤ d₂ * ν := Nat.mul_pos hd₂_pos hν_pos
          omega
        have hp_gt : ((d₂ * ν ^ 2 : ℕ) : ℝ) * (m : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_nat
        have hcast_l :
            ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ) = ((d₂ * ν ^ 2 : ℕ) : ℝ) * (k₁ : ℝ) := by
          push_cast; ring
        have hmul_lt :
            ((d₂ * ν ^ 2 : ℕ) : ℝ) * (m : ℝ) <
              ((d₂ * ν ^ 2 : ℕ) : ℝ) * ((k₁ : ℝ) * (Real.log ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ)) ^ A) := by
          rw [← mul_assoc, ← hcast_l]
          exact hp_gt.trans hp_lt
        exact (mul_lt_mul_iff_of_pos_left (by positivity)).mp hmul_lt
      have hle_z3A :
          ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ) ≤ (d₂ : ℝ) * (3 * (ν : ℝ) ^ 3) * (z : ℝ) ^ (3 * A) := by
        have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
          (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
        have hlog2A_le_z2A : (Real.log (z : ℝ)) ^ (2 * A) ≤ (z : ℝ) ^ (2 * A) :=
          Real.rpow_le_rpow hlog_pos.le hlog_le_z (by positivity)
        have hz_prod : (z : ℝ) ^ A * (z : ℝ) ^ (2 * A) = (z : ℝ) ^ (3 * A) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        have hcast_eq :
            ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ) = (d₂ : ℝ) * (ν : ℝ) ^ 2 * (k₁ : ℝ) := by
          push_cast; ring
        rw [hcast_eq]
        calc (d₂ : ℝ) * (ν : ℝ) ^ 2 * (k₁ : ℝ)
            ≤ (d₂ : ℝ) * (ν : ℝ) ^ 2 * (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) :=
                mul_le_mul_of_nonneg_left hk₁_ub (by positivity)
          _ ≤ (d₂ : ℝ) * (ν : ℝ) ^ 2 * (3 * (ν : ℝ) * (z : ℝ) ^ A * (z : ℝ) ^ (2 * A)) := by
                gcongr
          _ = (d₂ : ℝ) * (3 * (ν : ℝ) ^ 3) * ((z : ℝ) ^ A * (z : ℝ) ^ (2 * A)) := by ring
          _ = (d₂ : ℝ) * (3 * (ν : ℝ) ^ 3) * (z : ℝ) ^ (3 * A) := by rw [hz_prod]
      have hrpow_mono :
          (Real.log ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ)) ^ A ≤
            (Real.log ((d₂ : ℝ) * (3 * (ν : ℝ) ^ 3) * (z : ℝ) ^ (3 * A))) ^ A := by
        have h1 : (1 : ℝ) ≤ ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ) := by
          have : 1 ≤ d₂ * ν ^ 2 * k₁ :=
            Nat.mul_pos (Nat.mul_pos hd₂_pos (Nat.one_le_pow 2 ν hν_pos)) hk₁_pos
          exact_mod_cast this
        exact Real.rpow_le_rpow (Real.log_nonneg h1)
          (Real.log_le_log hl₂_pos hle_z3A) (by positivity)
      have hm_le_prod :
          (m : ℝ) ≤
            (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
              (2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) := by
        calc (m : ℝ)
            ≤ (k₁ : ℝ) * (Real.log ((d₂ * ν ^ 2 * k₁ : ℕ) : ℝ)) ^ A := hm_lt_rpow.le
          _ ≤ (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
                (2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) :=
              mul_le_mul hk₁_ub (hrpow_mono.trans hlog_ub) (by positivity) (by positivity)
      have hprod_simp :
          (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
            (2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) =
          6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        have hzA2 : (z : ℝ) ^ A * (z : ℝ) ^ A = (z : ℝ) ^ (2 * A) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        have hl2A2 :
            (Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (2 * A) =
              (Real.log (z : ℝ)) ^ (4 * A) := by
          rw [← Real.rpow_add hlog_pos]
          congr 1; ring
        calc (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
              (2 * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A))
            = 6 * (ν : ℝ) * ((z : ℝ) ^ A * (z : ℝ) ^ A) *
                ((Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (2 * A)) := by ring
          _ = 6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
                rw [hzA2, hl2A2]
      exact Nat.le_floor (hprod_simp ▸ hm_le_prod)
    obtain ⟨_, _, hk_cop⟩ := hk_bound_of_le m hm_le
    have hp_mem : p ∈ arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1) :=
      (mem_arithProgPrimeSet_iff hL₂_pos.ne').mpr
        ⟨hp_prime, hk_cop, d₂, hd₂_dvd, hd₂_card, hp_form.symm⟩
    exact ⟨m, p, hm_le, hk_cop_k₁, hp_mem, hp_form.symm⟩
  choose fm fp hfm_le hfm_cop hfp_mem hfp_eq using hex_prime
  let goodM := (Finset.Icc 0 M₂').filter fun m ↦ Nat.Coprime k₁ (ν * m + 1)
  let sigP := goodM.sigma fun m ↦ arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1)
  have hmaps :
      Set.MapsTo (fun d₂ : 𝒟₂ ↦ (⟨fm d₂.1 d₂.2, fp d₂.1 d₂.2⟩ : (_m : ℕ) × ℕ))
        (𝒟₂.attach : Finset 𝒟₂) sigP := by
    intro d₂ _
    refine Finset.mem_sigma.mpr ⟨?_, hfp_mem d₂.1 d₂.2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfm_le d₂.1 d₂.2⟩, hfm_cop d₂.1 d₂.2⟩
  have hinj :
      Set.InjOn (fun d₂ : 𝒟₂ ↦ (⟨fm d₂.1 d₂.2, fp d₂.1 d₂.2⟩ : (_m : ℕ) × ℕ))
        (𝒟₂.attach : Finset 𝒟₂) := by
    intro d₂ _ d₂' _ heq
    obtain ⟨hm_eq, hp_heq⟩ := Sigma.mk.inj_iff.mp heq
    have hp_eq' : fp d₂.1 d₂.2 = fp d₂'.1 d₂'.2 := eq_of_heq hp_heq
    have hprod_eq :
        d₂.1 * (ν * fm d₂.1 d₂.2 + 1) * ν + 1 = d₂'.1 * (ν * fm d₂'.1 d₂'.2 + 1) * ν + 1 := by
      rw [hfp_eq d₂.1 d₂.2, hfp_eq d₂'.1 d₂'.2, hp_eq']
    rw [hm_eq] at hprod_eq
    have hfac_pos : 0 < (ν * fm d₂'.1 d₂'.2 + 1) * ν := Nat.mul_pos (by omega) hν_pos
    have hmul_eq :
        d₂.1 * ((ν * fm d₂'.1 d₂'.2 + 1) * ν) = d₂'.1 * ((ν * fm d₂'.1 d₂'.2 + 1) * ν) := by
      linarith
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hfac_pos hmul_eq)
  have h𝒟₂_le_sum :
      𝒟₂.card ≤ ∑ m ∈ goodM, (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1)).card := by
    calc 𝒟₂.card = 𝒟₂.attach.card := Finset.card_attach.symm
      _ ≤ sigP.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = ∑ m ∈ goodM, (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1)).card :=
          Finset.card_sigma _ _
  have h𝒟₂_ge : (smoothBaseCard z).choose z ≤ 𝒟₂.card := by
    rw [← hQ₂_card]
    exact card_powersetCard_le_card_divisors_primeFactors hQ₂_prime z
  have h𝒟₂_pos : 0 < 𝒟₂.card := by
    have hchoose_pos : (0 : ℝ) < ((smoothBaseCard z).choose z : ℝ) :=
      lt_of_lt_of_le (by positivity) hchoose_lb
    have hnat_pos : 0 < (smoothBaseCard z).choose z := by exact_mod_cast hchoose_pos
    exact lt_of_lt_of_le hnat_pos h𝒟₂_ge
  have hgoodM_ne : goodM.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at h𝒟₂_le_sum
    omega
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ :=
    Finset.exists_max_image goodM
      (fun m ↦ (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1)).card) hgoodM_ne
  obtain ⟨hm₀_icc, hm₀_cop_k₁⟩ := Finset.mem_filter.mp hm₀_mem
  have hm₀_le : m₀ ≤ M₂' := (Finset.mem_Icc.mp hm₀_icc).2
  have hgoodM_card : goodM.card ≤ M₂' + 1 := by
    calc goodM.card ≤ (Finset.Icc 0 M₂').card := Finset.card_filter_le _ _
      _ = M₂' + 1 := by simp [Nat.card_Icc]
  have hmax_bound :
      𝒟₂.card ≤ (M₂' + 1) * (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card := by
    calc 𝒟₂.card
        ≤ ∑ m ∈ goodM, (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m + 1)).card := h𝒟₂_le_sum
      _ ≤ ∑ _m ∈ goodM, (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card :=
          Finset.sum_le_sum hm₀_max
      _ = goodM.card * (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card := by simp
      _ ≤ (M₂' + 1) * (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card :=
          Nat.mul_le_mul_right _ hgoodM_card
  obtain ⟨hk₂_pos, hk₂_ub, hk₂_cop⟩ := hk_bound_of_le m₀ hm₀_le
  refine ⟨ν * m₀ + 1, hk₂_pos, hk₂_ub, hk₂_cop, hm₀_cop_k₁, ?_⟩
  have hM₂'_plus1_le :
      ((M₂' + 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
    have h1 :
        ((M₂' + 1 : ℕ) : ℝ) ≤
          7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
      push_cast
      have hz2A_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) := Real.one_le_rpow hz1 (by positivity)
      have hlog4A_ge1 : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
        Real.one_le_rpow hlog_gt1.le (by positivity)
      have hν_le_sq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
      have hν2_ge1 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
      have h6_le :
          6 * (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
            6 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        gcongr
      have h1_le :
          (1 : ℝ) ≤ (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hν2_ge1 hz2A_ge1) hlog4A_ge1
      linarith
    exact h1.trans hpoly_z_rpow
  have hM_pos : (0 : ℝ) < ((M₂' + 1 : ℕ) : ℝ) := by positivity
  have hcast_max :
      ((smoothBaseCard z).choose z : ℝ) ≤
        ((M₂' + 1 : ℕ) : ℝ) *
          ((arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card : ℝ) := by
    have hnat : (smoothBaseCard z).choose z ≤
        (M₂' + 1) * (arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card :=
      h𝒟₂_ge.trans hmax_bound
    exact_mod_cast hnat
  have hdiv_le :
      ((smoothBaseCard z).choose z : ℝ) / ((M₂' + 1 : ℕ) : ℝ) ≤
        ((arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card : ℝ) :=
    (div_le_iff₀ hM_pos).mpr (by linarith)
  calc (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ) * (z : ℝ) * Real.log (Real.log (z : ℝ)))
      = (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
            (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) /
          (z : ℝ) ^ ((δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) := by
          rw [← Real.rpow_sub hz_pos]
          congr 1; ring
    _ ≤ ((smoothBaseCard z).choose z : ℝ) / ((M₂' + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) hchoose_lb hM_pos hM₂'_plus1_le
    _ ≤ ((arithProgPrimeSet ν L₁ L₂ L₂ z (ν * m₀ + 1)).card : ℝ) := hdiv_le

/-- Concrete witness showing that for even $\nu = 2$, coprime primes $L_1 = 5$ and $L_2 = 7$,
divisor $d_2 = 7 \mid L_2$, and multiplier $k_1 = 3$ coprime to $\nu L_1 L_2 = 70$, the single
progression residue $1 + d_2 \nu = 15$ is not coprime to the modulus $d_2 \nu^2 k_1 = 84$
($\gcd(15, 84) = 3$). -/
theorem not_coprime_one_add_mul_modulus_witness :
    2 ≤ 2 ∧ Even 2 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Coprime 5 7 ∧ (7 ∣ 7) ∧
      Nat.Coprime 3 (2 * 5 * 7) ∧ ¬ Nat.Coprime (1 + 7 * 2) (7 * 2 ^ 2 * 3) := by
  decide

/-! ### 5. Lemma `\ref{K=nu}`: $\gcd(p_1 - 1, p_2 - 1) = \nu$ -/

/-- For coprime auxiliary moduli $L_1, L_2 \neq 0$ and coprime multipliers $k_1, k_2$ each coprime
to $\nu L_1 L_2$, every $p_1 \in \mathcal{P}_{k_1}^{(1)}$ and $p_2 \in \mathcal{P}_{k_2}^{(2)}$
satisfy $\gcd(p_1 - 1, p_2 - 1) = \nu$. -/
theorem gcd_sub_one_eq_of_mem_arithProgPrimeSet {ν L₁ L₂ z k₁ k₂ p₁ p₂ : ℕ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hL_cop : Nat.Coprime L₁ L₂)
    (hk₁_cop : Nat.Coprime k₁ (ν * L₁ * L₂)) (hk₂_cop : Nat.Coprime k₂ (ν * L₁ * L₂))
    (hk_cop : Nat.Coprime k₁ k₂)
    (hp₁ : p₁ ∈ arithProgPrimeSet ν L₁ L₂ L₁ z k₁)
    (hp₂ : p₂ ∈ arithProgPrimeSet ν L₁ L₂ L₂ z k₂) :
    Nat.gcd (p₁ - 1) (p₂ - 1) = ν := by
  obtain ⟨_, _, d₁, hd₁_dvd, _, hd₁_eq⟩ := (mem_arithProgPrimeSet_iff hL₁).mp hp₁
  obtain ⟨_, _, d₂, hd₂_dvd, _, hd₂_eq⟩ := (mem_arithProgPrimeSet_iff hL₂).mp hp₂
  have hp₁_sub : p₁ - 1 = (d₁ * k₁) * ν := by omega
  have hp₂_sub : p₂ - 1 = (d₂ * k₂) * ν := by omega
  have hp₁_dvd : p₁ - 1 ∣ (L₁ * k₁) * ν := by
    rw [hp₁_sub]
    exact mul_dvd_mul_right (mul_dvd_mul_right hd₁_dvd k₁) ν
  have hp₂_dvd : p₂ - 1 ∣ (L₂ * k₂) * ν := by
    rw [hp₂_sub]
    exact mul_dvd_mul_right (mul_dvd_mul_right hd₂_dvd k₂) ν
  have hν_dvd_g : ν ∣ Nat.gcd (p₁ - 1) (p₂ - 1) :=
    Nat.dvd_gcd (hp₁_sub ▸ dvd_mul_left ν (d₁ * k₁)) (hp₂_sub ▸ dvd_mul_left ν (d₂ * k₂))
  have hk₁_cop_L₂ : Nat.Coprime k₁ L₂ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left L₂ (ν * L₁)) hk₁_cop
  have hk₂_cop_L₁ : Nat.Coprime k₂ L₁ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left L₁ ν) L₂) hk₂_cop
  have hcop_Lk : Nat.Coprime (L₁ * k₁) (L₂ * k₂) :=
    (hL_cop.mul_right hk₂_cop_L₁.symm).mul_left (hk₁_cop_L₂.mul_right hk_cop)
  have hg_dvd_ν : Nat.gcd (p₁ - 1) (p₂ - 1) ∣ ν := by
    have hdvd_prod : Nat.gcd (p₁ - 1) (p₂ - 1) ∣ Nat.gcd ((L₁ * k₁) * ν) ((L₂ * k₂) * ν) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hp₁_dvd) ((Nat.gcd_dvd_right _ _).trans hp₂_dvd)
    rwa [Nat.gcd_mul_right, hcop_Lk.gcd_eq_one, one_mul] at hdvd_prod
  exact Nat.dvd_antisymm hg_dvd_ν hν_dvd_g

end Papers.arxiv_2409_16397
