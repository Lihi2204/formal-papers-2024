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

public import Papers.arxiv_2409_16397.Defs

import PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Papers.arxiv_2409_16397.DavenportBound
import Papers.arxiv_2409_16397.PrimeSets
import Papers.arxiv_2409_16397.SmoothConstruction

/-!
# Cardinality Lower Bound for Carmichael Factor Sets $F_i(z, Y)$ (Lemma 7.3)

This module formalizes Lemma 7.3 of Thomas Wright, *Carmichael numbers and least common
multiples of $p-1$* (`arXiv:2409.16397v1`, Section 7, lines 337--382), together with its
variable-subsequence-length form used to cover all sufficiently large real thresholds $X$:

- `card_carmichaelFactorSet_lower_bound_of_subseq_len`: for $i \in \{1, 2\}$, any $\delta > 0$,
  any $\eta > 0$, all sufficiently large $z$, and every integer $t \in [z^z, z^{2z}]$,
  \[
    |F_i(z, Y)| \ge z^{t z (\log z - (2 + \delta)\log \log z)}
  \]
  whenever $|\mathcal{P}_{k_i}^{(i)}| \ge z^{z \log z - (2 + \delta / 2) z \log \log z}$ and
  $Y \ge \lfloor \exp(t (z (\log z)^2 + (2A + \eta) z \log \log z)) \rfloor$, obtained via
  `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets` on $(\mathbb{Z}/M\mathbb{Z})^\times$
  with $M = L_1 L_2 k_1 k_2 \nu$.
- `card_carmichaelFactorSet_lower_bound`: the specialization at $t = z^z$ (Lemma 7.3),
  giving $|F_i(z, Y)| \ge z^{z^{z+1}(\log z - (2 + \delta)\log \log z)}$ for every $\eta > 0$ and
  $Y \ge \lfloor \sqrt{\mathrm{targetBoundX}(A + \eta / 2, z)} \rfloor$.

## Main declarations

- `Papers.arxiv_2409_16397.card_carmichaelFactorSet_lower_bound_of_subseq_len`
- `Papers.arxiv_2409_16397.card_carmichaelFactorSet_lower_bound`

## Source correspondence

- `main.tex`, Section 7 (lines 337--382, Lemma 7.3):
  `card_carmichaelFactorSet_lower_bound_of_subseq_len`, `card_carmichaelFactorSet_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16397

private lemma exp_exp_one_le_of_le {z : ℕ} (hz : 28 ≤ z) :
    Real.exp (Real.exp 1) ≤ (z : ℝ) := by
  have hzR : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  calc Real.exp (Real.exp 1) ≤ Real.exp 3 :=
        Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
    _ = (Real.exp 1) ^ 3 := by simp
    _ ≤ (3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
    _ ≤ (z : ℝ) := by linarith

private lemma log_bounds_of_ge_28 {z : ℕ} (hz28 : 28 ≤ z) :
    (0 : ℝ) < (z : ℝ) ∧ (1 : ℝ) ≤ (z : ℝ) ∧ Real.exp 1 ≤ Real.log (z : ℝ) ∧
      (1 : ℝ) < Real.log (z : ℝ) ∧ 0 < Real.log (z : ℝ) ∧
      (1 : ℝ) ≤ Real.log (Real.log (z : ℝ)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_ge_e : Real.exp 1 ≤ Real.log (z : ℝ) :=
    (Real.le_log_iff_exp_le hz_pos).mpr (exp_exp_one_le_of_le hz28)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  exact ⟨hz_pos, hz1, hlog_ge_e, hlog_gt1, hlog_pos,
    (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge_e⟩

private lemma two_mul_exp_le_half_pow_self {z : ℕ} (hz : 28 ≤ z) :
    (2 : ℝ) * Real.exp (z : ℝ) ≤ ((z : ℝ) / 2) ^ z := by
  have hzR : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have h2e_le_half : 2 * Real.exp 1 ≤ (z : ℝ) / 2 := by linarith [Real.exp_one_lt_d9]
  have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ z := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one (2 : ℝ)).symm
      _ ≤ (2 : ℝ) ^ z := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℝ) * Real.exp (z : ℝ)
      = (2 : ℝ) * (Real.exp 1) ^ z := by
          rw [show (z : ℝ) = (z : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    _ ≤ (2 : ℝ) ^ z * (Real.exp 1) ^ z :=
          mul_le_mul_of_nonneg_right h2_le_pow (by positivity)
    _ = (2 * Real.exp 1) ^ z := (mul_pow (2 : ℝ) (Real.exp 1) z).symm
    _ ≤ ((z : ℝ) / 2) ^ z := pow_le_pow_left₀ (by positivity) h2e_le_half z

private lemma two_mul_exp_le_pow_self {z : ℕ} (hz : 28 ≤ z) :
    (2 : ℝ) * Real.exp (z : ℝ) ≤ (z : ℝ) ^ z := by
  have hzR : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  exact (two_mul_exp_le_half_pow_self hz).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) z)

private lemma log_sq_le_two_pow {z : ℕ} (hz : 28 ≤ z) :
    (Real.log (z : ℝ)) ^ 2 ≤ (2 : ℝ) ^ z := by
  have hz_sq_nat : z ^ 2 ≤ 2 ^ z := by
    induction hz with
    | refl => decide
    | step hk ih =>
      rename_i k
      have hk28 : 28 ≤ k := hk
      have hk1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hk1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
  have hz_sqR : ((z : ℝ)) ^ 2 ≤ (2 : ℝ) ^ z := by exact_mod_cast hz_sq_nat
  exact (pow_le_pow_left₀ hlog_nn hlog_le_z 2).trans hz_sqR

private lemma succ_mul_choose_eq (m k : ℕ) :
    (m + 1) * m.choose k = (m + 1).choose k * (m + 1 - k) := by
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc k.factorial * ((m + 1) * m.choose k)
      = (m + 1) * (k.factorial * m.choose k) := by ring
    _ = (m + 1) * m.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (m + 1).descFactorial (k + 1) := (Nat.succ_descFactorial_succ m k).symm
    _ = (m + 1).descFactorial k * (m + 1 - k) :=
          (Nat.descFactorial_succ (m + 1) k).trans (mul_comm _ _)
    _ = (k.factorial * (m + 1).choose k) * (m + 1 - k) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = k.factorial * ((m + 1).choose k * (m + 1 - k)) := by ring

private lemma choose_ratio_mono_step {m t s : ℕ} (hst : s ≤ t) (htm : t ≤ m) :
    (m.choose t : ℝ) / (m.choose s : ℝ) ≤ ((m + 1).choose t : ℝ) / ((m + 1).choose s : ℝ) := by
  have h1 := succ_mul_choose_eq m t
  have h2 := succ_mul_choose_eq m s
  have hprod_le :
      (m.choose t * (m + 1).choose s) * ((m + 1 - t) * (m + 1 - s)) ≤
        ((m + 1).choose t * m.choose s) * ((m + 1 - t) * (m + 1 - s)) := by
    calc (m.choose t * (m + 1).choose s) * ((m + 1 - t) * (m + 1 - s))
        = m.choose t * ((m + 1).choose s * (m + 1 - s)) * (m + 1 - t) := by ring
      _ = m.choose t * ((m + 1) * m.choose s) * (m + 1 - t) := by rw [← h2]
      _ = ((m + 1) * m.choose t * m.choose s) * (m + 1 - t) := by ring
      _ ≤ ((m + 1) * m.choose t * m.choose s) * (m + 1 - s) :=
            Nat.mul_le_mul_left _ (by omega)
      _ = ((m + 1) * m.choose t) * m.choose s * (m + 1 - s) := by ring
      _ = ((m + 1).choose t * (m + 1 - t)) * m.choose s * (m + 1 - s) := by rw [h1]
      _ = ((m + 1).choose t * m.choose s) * ((m + 1 - t) * (m + 1 - s)) := by ring
  have hnat : m.choose t * (m + 1).choose s ≤ (m + 1).choose t * m.choose s :=
    Nat.le_of_mul_le_mul_right hprod_le (Nat.mul_pos (by omega) (by omega))
  have hpos1 : (0 : ℝ) < (m.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hst.trans htm))
  have hpos2 : (0 : ℝ) < ((m + 1).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hst.trans (by omega)))
  rw [div_le_div_iff₀ hpos1 hpos2]
  exact_mod_cast hnat

private lemma choose_ratio_mono_left {m n t s : ℕ} (hst : s ≤ t) (htm : t ≤ m) (hmn : m ≤ n) :
    (m.choose t : ℝ) / (m.choose s : ℝ) ≤ (n.choose t : ℝ) / (n.choose s : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    calc (m.choose t : ℝ) / (m.choose s : ℝ)
        ≤ ((m + d).choose t : ℝ) / ((m + d).choose s : ℝ) := ih (by omega)
      _ ≤ (((m + d) + 1).choose t : ℝ) / (((m + d) + 1).choose s : ℝ) :=
            choose_ratio_mono_step hst (by omega)

private lemma squarefree_prod_of_primes {S : Finset ℕ} (hprime : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine ha_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨q, hqs, ha_dvd_q⟩ := ha_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have haq : a = q := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime q hqs)).mp ha_dvd_q
      exact ha (haq ▸ hqs)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨ha_prime.squarefree, ih hs_prime⟩

private lemma mem_arithProgPrimeSet_coprime_and_log_le {A η : ℝ} (hA : 2 ≤ A)
    {ν z j₀ k₁ k₂ kᵢ : ℕ}
    (hν : 2 ≤ ν) (hz28 : 28 ≤ z) (hj₀_pos : 1 ≤ j₀)
    (hj₀_le : (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A))
    {Q₁ Q₂ Qᵢ : Finset ℕ} (hQ₁ : Q₁ ⊆ smoothPrimeSet z j₀) (hQ₂ : Q₂ ⊆ smoothPrimeSet z j₀)
    (hQᵢ : Qᵢ ⊆ smoothPrimeSet z j₀)
    (hk₁_pos : 1 ≤ k₁)
    (hk₁_ub : (k₁ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A))
    (hk₂_pos : 1 ≤ k₂)
    (hk₂_ub : (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A))
    (hkᵢ_pos : 1 ≤ kᵢ)
    (hkᵢ_ub : (kᵢ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A))
    (hq_lt_pow : 2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) <
      (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2)
    (hk_lt_q : 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) <
      ((z : ℝ) / 6) ^ Real.log (z : ℝ))
    (hlog_gap :
      Real.log (14 * (ν : ℝ) ^ 3) + 2 * A * Real.log (z : ℝ) +
        4 * A * Real.log (Real.log (z : ℝ)) + (z : ℝ) * Real.log 2 ≤
        η * (z : ℝ) * Real.log (Real.log (z : ℝ)))
    {p : ℕ} (hp : p ∈ arithProgPrimeSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) (∏ q ∈ Qᵢ, q) z kᵢ) :
    p.Prime ∧
      Nat.Coprime p ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k₁ * k₂ * ν) ∧
      Real.log (p : ℝ) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, _⟩ := log_bounds_of_ge_28 hz28
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  set Lᵢ := ∏ q ∈ Qᵢ, q
  have hLᵢ_pos : 0 < Lᵢ := smoothModulus_pos hQᵢ
  obtain ⟨hp_prime, _, d, hd_dvd, hd_card, hp_eq⟩ := (mem_arithProgPrimeSet_iff hLᵢ_pos.ne').mp hp
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hLᵢ_pos
  have hQᵢ_prime : ∀ r ∈ Qᵢ, r.Prime := fun r hr ↦ (mem_smoothPrimeSet_iff.mp (hQᵢ hr)).1
  have hpf_mem_Qᵢ : ∀ q ∈ d.primeFactors, q ∈ Qᵢ := by
    intro q hq_pf
    have hq_dvd_Lᵢ : q ∣ Lᵢ := (Nat.dvd_of_mem_primeFactors hq_pf).trans hd_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    obtain ⟨q', hq'Qᵢ, hq_dvd_q'⟩ := hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd_Lᵢ
    have hqq' : q = q' := (Nat.prime_dvd_prime_iff_eq hq_prime (hQᵢ_prime q' hq'Qᵢ)).mp hq_dvd_q'
    exact hqq' ▸ hq'Qᵢ
  have hLᵢ_sf : Squarefree Lᵢ := squarefree_prod_of_primes hQᵢ_prime
  have hd_sf : Squarefree d := hLᵢ_sf.squarefree_of_dvd hd_dvd
  have hd_eq_prod : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hd_sf
  have hd_lt_p : d < p := by
    have hd_le_prod : d ≤ d * kᵢ * ν := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * (kᵢ * ν) := Nat.mul_le_mul_left d (Nat.mul_pos hkᵢ_pos (by omega))
        _ = d * kᵢ * ν := by ring
    omega
  have hz6_ge1 : (1 : ℝ) ≤ ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by
    refine Real.one_le_rpow ?_ hlog_pos.le
    have : (28 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz28
    linarith
  have hp_gt_pow2 : (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2 < (p : ℝ) := by
    have hprod_ge : (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ z ≤ (d : ℝ) := by
      rw [← hd_eq_prod, Nat.cast_prod]
      calc (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ z
          = ∏ _q ∈ d.primeFactors, ((z : ℝ) / 6) ^ Real.log (z : ℝ) := by simp [hd_card]
        _ ≤ ∏ q ∈ d.primeFactors, (q : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦
                (mem_smoothPrimeSubset_bounds (by omega : 3 ≤ z) hj₀_pos hj₀_le hQᵢ
                  (hpf_mem_Qᵢ q hq)).1
    have hpow2_le_z :
        (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2 ≤ (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ z :=
      pow_le_pow_right₀ hz6_ge1 (by omega)
    have hd_lt_pR : (d : ℝ) < (p : ℝ) := by exact_mod_cast hd_lt_p
    exact (hpow2_le_z.trans hprod_ge).trans_lt hd_lt_pR
  have hp_gt_q_lb : ((z : ℝ) / 6) ^ Real.log (z : ℝ) < (p : ℝ) := by
    have h1 :
        ((z : ℝ) / 6) ^ Real.log (z : ℝ) ≤ (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2 := by
      nlinarith
    exact h1.trans_lt hp_gt_pow2
  have hcop_M : Nat.Coprime p (L₁ * L₂ * k₁ * k₂ * ν) := by
    refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hnot_dvd_prod : ∀ {Q : Finset ℕ}, Q ⊆ smoothPrimeSet z j₀ → ¬ p ∣ ∏ q ∈ Q, q := by
      intro Q hQ hp_dvd_Q
      obtain ⟨q, hqQ, hp_dvd_q⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_Q
      have hq_prime : q.Prime := (mem_smoothPrimeSet_iff.mp (hQ hqQ)).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hp_dvd_q
      have hq_ub := (mem_smoothPrimeSubset_bounds (by omega : 3 ≤ z) hj₀_pos hj₀_le hQ hqQ).2
      have hq_lt_p : (q : ℝ) < (p : ℝ) := (hq_ub.trans_lt hq_lt_pow).trans hp_gt_pow2
      rw [hpq] at hq_lt_p
      exact lt_irrefl _ hq_lt_p
    have hk₁_lt_p : k₁ < p := by
      exact_mod_cast (hk₁_ub.trans_lt hk_lt_q).trans hp_gt_q_lb
    have hk₂_lt_p : k₂ < p := by
      exact_mod_cast (hk₂_ub.trans_lt hk_lt_q).trans hp_gt_q_lb
    have hν_lt_p : ν < p := by
      have hν_le :
          (ν : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
        have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        have hz2A : (1 : ℝ) ≤ (z : ℝ) ^ (2 * A) := Real.one_le_rpow hz1 (by positivity)
        have hlog4A : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
          Real.one_le_rpow hlog_gt1.le (by positivity)
        have h1 : (1 : ℝ) ≤ (ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by linarith) hz2A) hlog4A
        calc (ν : ℝ) = 1 * (ν : ℝ) * 1 := by ring
          _ ≤ 7 * (ν : ℝ) * ((ν : ℝ) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) := by
                gcongr; norm_num
          _ = 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by ring
      exact_mod_cast (hν_le.trans_lt hk_lt_q).trans hp_gt_q_lb
    rcases hp_prime.dvd_mul.mp hdvd with h1 | hν_dvd
    · rcases hp_prime.dvd_mul.mp h1 with h2 | hk₂_dvd
      · rcases hp_prime.dvd_mul.mp h2 with h3 | hk₁_dvd
        · rcases hp_prime.dvd_mul.mp h3 with hL₁_dvd | hL₂_dvd
          · exact hnot_dvd_prod hQ₁ hL₁_dvd
          · exact hnot_dvd_prod hQ₂ hL₂_dvd
        · exact Nat.not_lt_of_ge (Nat.le_of_dvd hk₁_pos hk₁_dvd) hk₁_lt_p
      · exact Nat.not_lt_of_ge (Nat.le_of_dvd hk₂_pos hk₂_dvd) hk₂_lt_p
    · exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hν_dvd) hν_lt_p
  have hd_ub := dvd_smoothModulus_le (by omega : 3 ≤ z) hj₀_pos hj₀_le hQᵢ hd_dvd hd_card
  have hp_le_real :
      (p : ℝ) ≤
        14 * (ν : ℝ) ^ 3 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) *
          (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z := by
    have hd_mul_pos : 1 ≤ d * kᵢ * ν := Nat.mul_pos (Nat.mul_pos hd_pos hkᵢ_pos) (by omega)
    have hp_le_nat : p ≤ 2 * (d * kᵢ * ν) := by omega
    have hp_cast : (p : ℝ) ≤ 2 * ((d : ℝ) * (kᵢ : ℝ) * (ν : ℝ)) := by
      exact_mod_cast hp_le_nat
    calc (p : ℝ)
        ≤ 2 * ((d : ℝ) * (kᵢ : ℝ) * (ν : ℝ)) := hp_cast
      _ ≤ 2 * ((2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z *
            (7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) * (ν : ℝ)) := by
          gcongr
      _ = 14 * (ν : ℝ) ^ 3 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) *
            (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z := by ring
  have hlog_p :
      Real.log (p : ℝ) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    have hzr_pos : 0 < (z : ℝ) ^ Real.log (z : ℝ) := Real.rpow_pos_of_pos hz_pos _
    have hlog_base :
        Real.log (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) =
          Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hzr_pos.ne',
        Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
      ring
    have h1 :
        Real.log (p : ℝ) ≤
          Real.log (14 * (ν : ℝ) ^ 3) + 2 * A * Real.log (z : ℝ) +
            4 * A * Real.log (Real.log (z : ℝ)) +
            (z : ℝ) *
              (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
      calc Real.log (p : ℝ)
          ≤ Real.log (14 * (ν : ℝ) ^ 3 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) *
              (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) ^ z) :=
            Real.log_le_log hp_posR hp_le_real
        _ = Real.log (14 * (ν : ℝ) ^ 3) + 2 * A * Real.log (z : ℝ) +
              4 * A * Real.log (Real.log (z : ℝ)) +
              (z : ℝ) *
                (Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, hlog_base, Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
    linarith
  exact ⟨hp_prime, hcop_M, hlog_p⟩

private lemma log_target_le_log_binom_approx {z t s : ℕ} (hz28 : 28 ≤ z) {δ : ℝ} (hδ : 0 < δ)
    (ht_lo : z ^ z ≤ t) (ht_hi : t ≤ z ^ (2 * z))
    (hgap1 : (5 + δ / 2) * Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ))
    (h3_le_dll : (3 : ℝ) ≤ (δ / 2) * Real.log (Real.log (z : ℝ)))
    (hs_lt_exp : (s : ℝ) < Real.exp (z : ℝ)) :
    Real.log ((z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
      (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))))) ≤
    Real.log (((z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
      (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) / (t : ℝ)) ^ t /
      (2 * (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
      (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)))) ^ s) := by
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := by linarith
  have ht_pos_nat : 1 ≤ t := (Nat.one_le_pow z z (by omega)).trans ht_lo
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos_nat
  have ht_ge_pow : (z : ℝ) ^ z ≤ (t : ℝ) := by exact_mod_cast ht_lo
  have ht_le_pow2 : (t : ℝ) ≤ (z : ℝ) ^ (2 * z) := by exact_mod_cast ht_hi
  set V :=
    (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)))
  have hV_ge1 : (1 : ℝ) ≤ V := by
    refine Real.one_le_rpow hz1 ?_
    have hdiff : 0 ≤ Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ)) := by linarith
    calc (0 : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ))) :=
          mul_nonneg hz_pos.le hdiff
      _ = (z : ℝ) * Real.log (z : ℝ) -
            (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
  have hlog_V :
      Real.log V =
        ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) *
          Real.log (z : ℝ) := by
    dsimp [V]; rw [Real.log_rpow hz_pos]
  have hlog_V_nn : 0 ≤ Real.log V := Real.log_nonneg hV_ge1
  have hlog_V_le : Real.log V ≤ (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
    rw [hlog_V]
    have h1 :
        (z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) ≤
          (z : ℝ) * Real.log (z : ℝ) := by
      have : 0 ≤ (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by positivity
      linarith
    calc ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) *
            Real.log (z : ℝ)
        ≤ ((z : ℝ) * Real.log (z : ℝ)) * Real.log (z : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ = (z : ℝ) * (Real.log (z : ℝ)) ^ 2 := by ring
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_e).le
  have herr_s : (s : ℝ) * Real.log V + (s : ℝ) * Real.log 2 ≤ (t : ℝ) * (z : ℝ) := by
    have h1_le : (1 : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hz1 (one_le_pow₀ hlog_gt1.le)
    have ha : (s : ℝ) * Real.log V ≤ Real.exp (z : ℝ) * ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) :=
      mul_le_mul hs_lt_exp.le hlog_V_le hlog_V_nn (Real.exp_pos _).le
    have hb : (s : ℝ) * Real.log 2 ≤ Real.exp (z : ℝ) * ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) :=
      mul_le_mul hs_lt_exp.le (hlog2_le1.trans h1_le) (by positivity) (Real.exp_pos _).le
    calc (s : ℝ) * Real.log V + (s : ℝ) * Real.log 2
        ≤ (2 * Real.exp (z : ℝ)) * ((z : ℝ) * (Real.log (z : ℝ)) ^ 2) := by linarith
      _ ≤ ((z : ℝ) / 2) ^ z * ((z : ℝ) * (2 : ℝ) ^ z) :=
            mul_le_mul (two_mul_exp_le_half_pow_self hz28)
              (mul_le_mul_of_nonneg_left (log_sq_le_two_pow hz28) hz_pos.le)
              (by positivity) (by positivity)
      _ = (((z : ℝ) / 2) * (2 : ℝ)) ^ z * (z : ℝ) := by rw [mul_pow]; ring
      _ = (z : ℝ) ^ z * (z : ℝ) := by simp
      _ ≤ (t : ℝ) * (z : ℝ) := mul_le_mul_of_nonneg_right ht_ge_pow hz_pos.le
  have htz_pos : 0 < (t : ℝ) * (z : ℝ) := mul_pos ht_pos hz_pos
  have hgap_tot :
      (t : ℝ) * Real.log (t : ℝ) + (t : ℝ) * (z : ℝ) ≤
        (δ / 2) * ((t : ℝ) * (z : ℝ)) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by
    have hlog_t_le : Real.log (t : ℝ) ≤ 2 * (z : ℝ) * Real.log (z : ℝ) := by
      calc Real.log (t : ℝ) ≤ Real.log ((z : ℝ) ^ (2 * z)) := Real.log_le_log ht_pos ht_le_pow2
        _ = ((2 * z : ℕ) : ℝ) * Real.log (z : ℝ) := Real.log_pow (z : ℝ) (2 * z)
        _ = 2 * (z : ℝ) * Real.log (z : ℝ) := by push_cast; ring
    have ht_log_t : (t : ℝ) * Real.log (t : ℝ) ≤ 2 * ((t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) := by
      calc (t : ℝ) * Real.log (t : ℝ) ≤ (t : ℝ) * (2 * (z : ℝ) * Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_t_le ht_pos.le
        _ = 2 * ((t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) := by ring
    have h1b : (t : ℝ) * (z : ℝ) ≤ (t : ℝ) * (z : ℝ) * Real.log (z : ℝ) :=
      le_mul_of_one_le_right htz_pos.le hlog_gt1.le
    calc (t : ℝ) * Real.log (t : ℝ) + (t : ℝ) * (z : ℝ)
        ≤ 3 * ((t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) := by linarith
      _ ≤ ((δ / 2) * Real.log (Real.log (z : ℝ))) * ((t : ℝ) * (z : ℝ) * Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_right h3_le_dll (by positivity)
      _ = (δ / 2) * ((t : ℝ) * (z : ℝ)) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by ring
  have ht_logV :
      (t : ℝ) * Real.log V =
        (t : ℝ) * (z : ℝ) * (Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ))) *
          Real.log (z : ℝ) := by
    rw [hlog_V]; ring
  change Real.log ((z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
    (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))))) ≤
    Real.log ((V / (t : ℝ)) ^ t / (2 * V) ^ s)
  rw [Real.log_rpow hz_pos, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)]
  have hsplit :
      (t : ℝ) * (Real.log V - Real.log (t : ℝ)) - (s : ℝ) * (Real.log 2 + Real.log V) =
        (t : ℝ) * Real.log V - ((s : ℝ) * Real.log V + (s : ℝ) * Real.log 2) -
          (t : ℝ) * Real.log (t : ℝ) := by ring
  rw [hsplit, ht_logV]
  have hrhs_expand :
      (t : ℝ) * (z : ℝ) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))) *
        Real.log (z : ℝ) =
      (t : ℝ) * (z : ℝ) * (Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ))) *
        Real.log (z : ℝ) -
      (δ / 2) * ((t : ℝ) * (z : ℝ)) * Real.log (Real.log (z : ℝ)) * Real.log (z : ℝ) := by ring
  linarith

private lemma eventually_carmichaelFactorSet_thresholds {A : ℝ} (hA : 2 ≤ A) {ν : ℕ} (hν : 2 ≤ ν)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ z : ℕ in Filter.atTop,
      28 ≤ z ∧
      (5 + δ / 2) * Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) ∧
      Real.log (14 * (ν : ℝ) ^ 3) + 2 * A * Real.log (z : ℝ) +
        4 * A * Real.log (Real.log (z : ℝ)) + (z : ℝ) * Real.log 2 ≤
        η * (z : ℝ) * Real.log (Real.log (z : ℝ)) ∧
      7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) <
        ((z : ℝ) / 6) ^ Real.log (z : ℝ) ∧
      2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) <
        (((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2 ∧
      (3 : ℝ) ≤ (δ / 2) * Real.log (Real.log (z : ℝ)) := by
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := h1.comp tendsto_natCast_atTop_atTop
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_atTop := Real.tendsto_log_atTop.comp hlog_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    h2.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (5 + δ / 2))),
    hlog_atTop.eventually
      (Filter.eventually_ge_atTop (Real.log (14 * (ν : ℝ) ^ 3))),
    h3.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < (η / 2) / (6 * A + 1))),
    hllog_atTop.eventually (Filter.eventually_ge_atTop (2 * Real.log 2 / η)),
    hlog_atTop.eventually
      (Filter.eventually_ge_atTop (Real.log 6 + 6 * A + Real.log (7 * (ν : ℝ) ^ 2 + 1) + 1)),
    hlog_atTop.eventually
      (Filter.eventually_ge_atTop (2 * Real.log 6 + Real.log 2 + 2 * A + 1)),
    hllog_atTop.eventually (Filter.eventually_ge_atTop (6 / δ))] with
    z hz28 hrat1 hlog14 hrat2 hllog_eta hlog6 hlog_q hllog_bound
  dsimp only [Function.comp_apply] at hrat1 hlog14 hrat2 hllog_eta hlog6 hlog_q hllog_bound
  obtain ⟨hz_pos, _, _, hlog_gt1, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hA_nn : 0 ≤ A := by linarith
  refine ⟨hz28, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul := (div_lt_iff₀ hlog_pos).mp hrat1
    have hmul' := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 5 + δ / 2)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (5 + δ / 2 : ℝ) ≠ 0)] at hmul'
    linarith
  · have hmul := (div_lt_iff₀ hz_pos).mp hrat2
    have hmul' := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 6 * A + 1)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (6 * A + 1 : ℝ) ≠ 0)] at hmul'
    have hlog14_le : Real.log (14 * (ν : ℝ) ^ 3) ≤ 1 * Real.log (z : ℝ) := by linarith
    have h4A_le : 4 * A * Real.log (Real.log (z : ℝ)) ≤ 4 * A * Real.log (z : ℝ) :=
      mul_le_mul_of_nonneg_left hll_le_log (by positivity)
    have h1' :
        Real.log (14 * (ν : ℝ) ^ 3) + 2 * A * Real.log (z : ℝ) +
          4 * A * Real.log (Real.log (z : ℝ)) ≤ (6 * A + 1) * Real.log (z : ℝ) := by
      linarith
    have h2' :
        (6 * A + 1) * Real.log (z : ℝ) ≤
          (η / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
      calc (6 * A + 1) * Real.log (z : ℝ)
          ≤ ((η / 2) * (z : ℝ)) * 1 := by linarith
        _ ≤ ((η / 2) * (z : ℝ)) * Real.log (Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hll_ge1 (by positivity)
    have h3' :
        (z : ℝ) * Real.log 2 ≤ (η / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by
      have hlog2_le : Real.log 2 ≤ (η / 2) * Real.log (Real.log (z : ℝ)) := by
        linarith [(div_le_iff₀ hη).mp hllog_eta]
      calc (z : ℝ) * Real.log 2 ≤ (z : ℝ) * ((η / 2) * Real.log (Real.log (z : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog2_le hz_pos.le
        _ = (η / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
    linarith
  · have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    have hlog4A : (Real.log (z : ℝ)) ^ (4 * A) ≤ (z : ℝ) ^ (4 * A) :=
      Real.rpow_le_rpow hlog_pos.le hlog_le_z (by positivity)
    have hprod_eq : (z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A) = (z : ℝ) ^ (6 * A) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hlhs_le :
        7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ≤
          (7 * (ν : ℝ) ^ 2 + 1) * (z : ℝ) ^ (6 * A) := by
      calc 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)
          ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (z : ℝ) ^ (4 * A) :=
              mul_le_mul_of_nonneg_left hlog4A (by positivity)
        _ = 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (6 * A) := by rw [← hprod_eq]; ring
        _ ≤ (7 * (ν : ℝ) ^ 2 + 1) * (z : ℝ) ^ (6 * A) := by
              have : (0 : ℝ) ≤ (z : ℝ) ^ (6 * A) := by positivity
              linarith
    have hlog_cmp :
        Real.log ((7 * (ν : ℝ) ^ 2 + 1) * (z : ℝ) ^ (6 * A)) <
          Real.log (((z : ℝ) / 6) ^ Real.log (z : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hz_pos,
        Real.log_rpow (by positivity), Real.log_div hz_pos.ne' (by norm_num)]
      have hlogC1_nn : 0 ≤ Real.log (7 * (ν : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
      have hC_le :
          Real.log (7 * (ν : ℝ) ^ 2 + 1) ≤
            Real.log (7 * (ν : ℝ) ^ 2 + 1) * Real.log (z : ℝ) :=
        le_mul_of_one_le_right hlogC1_nn hlog_gt1.le
      have hsub_ge :
          6 * A + Real.log (7 * (ν : ℝ) ^ 2 + 1) + 1 ≤ Real.log (z : ℝ) - Real.log 6 := by
        linarith
      have hmul_ge :
          (6 * A + Real.log (7 * (ν : ℝ) ^ 2 + 1) + 1) * Real.log (z : ℝ) ≤
            Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6) := by
        rw [mul_comm (Real.log (z : ℝ))]
        exact mul_le_mul_of_nonneg_right hsub_ge hlog_pos.le
      have hrhs_eq :
          Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6) =
            (Real.log (z : ℝ)) ^ 2 - Real.log 6 * Real.log (z : ℝ) := by ring
      rw [hrhs_eq] at hmul_ge ⊢
      linarith
    exact hlhs_le.trans_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_cmp)
  · have hlog_cmp :
        Real.log (2 * (z : ℝ) ^ Real.log (z : ℝ) * (Real.log (z : ℝ)) ^ (2 * A)) <
          Real.log ((((z : ℝ) / 6) ^ Real.log (z : ℝ)) ^ 2) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hz_pos, Real.log_rpow hlog_pos,
        Real.log_pow, Real.log_rpow (by positivity), Real.log_div hz_pos.ne' (by norm_num)]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log 2 * Real.log (z : ℝ) :=
        le_mul_of_one_le_right hlog2_nn hlog_gt1.le
      have h2A_le : 2 * A * Real.log (Real.log (z : ℝ)) ≤ 2 * A * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_left hll_le_log (by positivity)
      have hsub_ge :
          Real.log 2 + 2 * A + 1 ≤ Real.log (z : ℝ) - 2 * Real.log 6 := by linarith
      have hmul_ge :
          (Real.log 2 + 2 * A + 1) * Real.log (z : ℝ) ≤
            (Real.log (z : ℝ) - 2 * Real.log 6) * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_right hsub_ge hlog_pos.le
      have hrhs_eq :
          ((2 : ℕ) : ℝ) * (Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 6)) =
            Real.log (z : ℝ) * Real.log (z : ℝ) +
              (Real.log (z : ℝ) - 2 * Real.log 6) * Real.log (z : ℝ) := by
        push_cast; ring
      have hlhs_eq :
          (Real.log 2 + 2 * A + 1) * Real.log (z : ℝ) =
            Real.log 2 * Real.log (z : ℝ) + 2 * A * Real.log (z : ℝ) + Real.log (z : ℝ) := by ring
      rw [hrhs_eq]
      rw [hlhs_eq] at hmul_ge
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_cmp
  · have h1 : (6 : ℝ) ≤ δ * Real.log (Real.log (z : ℝ)) := by
      linarith [(div_le_iff₀ hδ).mp hllog_bound]
    linarith

/-- Subsequence-counting lower bound for the Carmichael factor set $F_i(z, Y)$ with arbitrary
subsequence length $t \in [z^z, z^{2z}]$ and arbitrary upper-scale error $\eta > 0$:
for $A \ge 2$, $\nu \ge 2$, $\delta > 0$, $\eta > 0$, and all sufficiently large $z$, if
$|\mathcal{P}_{k_i}^{(i)}| \ge z^{z \log z - (2 + \delta / 2) z \log \log z}$ and
$Y \ge \lfloor \exp\bigl(t (z (\log z)^2 + (2A + \eta) z \log \log z)\bigr) \rfloor$, then
\[
  |F_i(z, Y)| \ge z^{t z (\log z - (2 + \delta)\log \log z)}.
\] -/
theorem card_carmichaelFactorSet_lower_bound_of_subseq_len {A : ℝ} (hA : 2 ≤ A) {ν : ℕ}
    (hν : 2 ≤ ν) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k₁ k₂ kᵢ t Y : ℕ} {Q₁ Q₂ Qᵢ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Disjoint Q₁ Q₂ → Q₁.card = smoothBaseCard z → Q₂.card = smoothBaseCard z →
      Qᵢ ⊆ smoothPrimeSet z j₀ →
      1 ≤ k₁ → (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) →
      1 ≤ k₂ → (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      1 ≤ kᵢ → (kᵢ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        ((arithProgPrimeSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) (∏ q ∈ Qᵢ, q) z kᵢ).card : ℝ) →
      z ^ z ≤ t → t ≤ z ^ (2 * z) →
      ⌊Real.exp ((t : ℝ) *
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ))))⌋₊ ≤ Y →
      (z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
          (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) k₁ k₂
          (∏ q ∈ Qᵢ, q) z kᵢ Y).card : ℝ) := by
  obtain ⟨Z_s, hZ_s⟩ := davenportConstant_units_full_modulus_lt_exp hA hν
  obtain ⟨Z_th, hZ_th⟩ := Filter.eventually_atTop.mp
    (eventually_carmichaelFactorSet_thresholds hA hν hδ hη)
  have hν_pos : 0 < ν := by omega
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  refine ⟨max Z_s Z_th, fun z hz {j₀ k₁ k₂ kᵢ t Y Q₁ Q₂ Qᵢ} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj
      hQ₁_card hQ₂_card hQᵢ hk₁_pos hk₁_ub hk₂_pos hk₂_ub hkᵢ_pos hkᵢ_ub hPi_card ht_lo ht_hi
      hY_ge ↦ ?_⟩
  have hz_s : Z_s ≤ z := (le_max_left _ _).trans hz
  obtain ⟨hz28, hgap1, hlog_gap, hk_lt_q, hq_lt_pow, h3_le_dll⟩ :=
    hZ_th z ((le_max_right _ _).trans hz)
  obtain ⟨hz_pos, hz1, _, hlog_gt1, hlog_pos, hll_ge1⟩ := log_bounds_of_ge_28 hz28
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := by linarith
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  set Lᵢ := ∏ q ∈ Qᵢ, q
  set Pᵢ := arithProgPrimeSet ν L₁ L₂ Lᵢ z kᵢ
  set M := L₁ * L₂ * k₁ * k₂ * ν
  have hk₁_ub2 :
      (k₁ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
    have h1 : (z : ℝ) ^ A ≤ (z : ℝ) ^ (2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have h2 : (Real.log (z : ℝ)) ^ (2 * A) ≤ (Real.log (z : ℝ)) ^ (4 * A) :=
      Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
    have hν_le_sq : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    calc (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := hk₁_ub
      _ ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
          gcongr; norm_num
  have hp_props : ∀ p ∈ Pᵢ, p.Prime ∧ Nat.Coprime p M ∧
      Real.log (p : ℝ) ≤
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ)) :=
    fun p hp ↦ mem_arithProgPrimeSet_coprime_and_log_le hA hν hz28 hj₀_pos hj₀_le
      hQ₁ hQ₂ hQᵢ hk₁_pos hk₁_ub2 hk₂_pos hk₂_ub hkᵢ_pos hkᵢ_ub hq_lt_pow hk_lt_q hlog_gap hp
  set G := (ZMod M)ˣ
  set s := CommGroup.davenportConstant G
  have hs_lt_exp : (s : ℝ) < Real.exp (z : ℝ) :=
    hZ_s z hz_s hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub
  have ht_pos : 1 ≤ t := (Nat.one_le_pow z z (by omega)).trans ht_lo
  have h2exp_le_t : (2 : ℝ) * Real.exp (z : ℝ) ≤ (t : ℝ) := by
    have hzz_le_t : (z : ℝ) ^ z ≤ (t : ℝ) := by exact_mod_cast ht_lo
    exact (two_mul_exp_le_pow_self hz28).trans hzz_le_t
  have h2s_lt_t : 2 * s < t := by
    have : (2 * s : ℝ) < (t : ℝ) := by linarith [hs_lt_exp, h2exp_le_t]
    exact_mod_cast this
  set V :=
    (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)))
  have hV_ge1 : (1 : ℝ) ≤ V := by
    refine Real.one_le_rpow hz1 ?_
    have hdiff : 0 ≤ Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ)) := by linarith
    calc (0 : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ))) :=
          mul_nonneg hz_pos.le hdiff
      _ = (z : ℝ) * Real.log (z : ℝ) -
            (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ)) := by ring
  have ht_lt_V : (t : ℝ) < V := by
    have hlog_t_le : Real.log (t : ℝ) ≤ 2 * (z : ℝ) * Real.log (z : ℝ) := by
      have ht_le_pow2 : (t : ℝ) ≤ (z : ℝ) ^ (2 * z) := by exact_mod_cast ht_hi
      calc Real.log (t : ℝ) ≤ Real.log ((z : ℝ) ^ (2 * z)) :=
            Real.log_le_log (by positivity) ht_le_pow2
        _ = ((2 * z : ℕ) : ℝ) * Real.log (z : ℝ) := Real.log_pow (z : ℝ) (2 * z)
        _ = 2 * (z : ℝ) * Real.log (z : ℝ) := by push_cast; ring
    have hlog_V :
        Real.log V =
          ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) *
            Real.log (z : ℝ) := by
      dsimp [V]; rw [Real.log_rpow hz_pos]
    have hlog_cmp : Real.log (t : ℝ) < Real.log V := by
      rw [hlog_V]
      calc Real.log (t : ℝ) ≤ 2 * (z : ℝ) * Real.log (z : ℝ) := hlog_t_le
        _ = ((z : ℝ) * Real.log (z : ℝ)) * 2 := by ring
        _ < ((z : ℝ) * Real.log (z : ℝ)) *
              (Real.log (z : ℝ) - (2 + δ / 2) * Real.log (Real.log (z : ℝ))) :=
            mul_lt_mul_of_pos_left (by linarith) (mul_pos hz_pos hlog_pos)
        _ = ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) *
              Real.log (z : ℝ) := by ring
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_cmp
  have ht_le_Pi : t ≤ Pᵢ.card := by
    have : (t : ℝ) ≤ (Pᵢ.card : ℝ) := ht_lt_V.le.trans hPi_card
    exact_mod_cast this
  have hs_le_t : s ≤ t := by omega
  let e : Fin Pᵢ.card ≃ Pᵢ := (Finset.equivFin Pᵢ).symm
  let g : Fin Pᵢ.card → G := fun j ↦ ZMod.unitOfCoprime (e j).1 (hp_props (e j).1 (e j).2).2.1
  let φ : Finset (Fin Pᵢ.card) → ℕ := fun I ↦ ∏ j ∈ I, (e j).1
  let 𝒵 := CommGroup.oneProdSubseqFinsets g t s
  have hemb_inj : Function.Injective (fun j : Fin Pᵢ.card ↦ (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hval_prod : ∀ J : Finset (Fin Pᵢ.card),
      (∏ j ∈ J, ((g j : G) : ZMod M)) = (((∏ j ∈ J, g j : G) : ZMod M)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]
  have hmaps :
      Set.MapsTo φ 𝒵 (carmichaelFactorSet ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y) := by
    intro I hI
    obtain ⟨hI_gt, hI_le, hI_prod⟩ := CommGroup.mem_oneProdSubseqFinsets_iff.mp hI
    let S : Finset ℕ := I.image (fun j ↦ (e j).1)
    have hS_sub : S ⊆ Pᵢ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact (e j).2
    have hS_card : S.card = I.card := Finset.card_image_of_injective I hemb_inj
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hprod_eq : ∏ p ∈ S, p = φ I := Finset.prod_image (fun j₁ _ j₂ _ h ↦ hemb_inj h)
    have hmod_one : (∏ p ∈ S, p) ≡ 1 [MOD M] := by
      rw [hprod_eq]
      have hcast_eq : ((φ I : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
        dsimp [φ]
        rw [Nat.cast_prod]
        have hterm : ∀ j ∈ I, (((e j).1 : ℕ) : ZMod M) = ((g j : G) : ZMod M) := by
          intro j _
          exact (ZMod.coe_unitOfCoprime (e j).1 (hp_props (e j).1 (e j).2).2.1).symm
        rw [Finset.prod_congr rfl hterm, hval_prod I, hI_prod]
        simp
      exact (ZMod.natCast_eq_natCast_iff (φ I) 1 M).mp hcast_eq
    have hprod_le_Y : (∏ p ∈ S, p) ≤ Y := by
      have hprod_pos : 1 ≤ ∏ p ∈ S, p :=
        Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
          (hp_props p (hS_sub hp)).1.ne_zero)
      have hprod_posR : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := Nat.cast_pos.mpr hprod_pos
      set M_z :=
        (z : ℝ) * (Real.log (z : ℝ)) ^ 2 + (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ))
      have hlog_prod_le : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (t : ℝ) * M_z := by
        rw [Nat.cast_prod, Real.log_prod fun p hp ↦
          (Nat.cast_pos.mpr (hp_props p (hS_sub hp)).1.pos).ne']
        have hsum_le : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * M_z := by
          calc ∑ p ∈ S, Real.log (p : ℝ)
              ≤ ∑ _p ∈ S, M_z := Finset.sum_le_sum fun p hp ↦ (hp_props p (hS_sub hp)).2.2
            _ = (S.card : ℝ) * M_z := by simp
        have hScard_le : (S.card : ℝ) ≤ (t : ℝ) := by
          have : S.card ≤ t := by omega
          exact_mod_cast this
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hScard_le (by positivity))
      have hreal_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.exp ((t : ℝ) * M_z) :=
        (Real.log_le_iff_le_exp hprod_posR).mp hlog_prod_le
      exact (Nat.le_floor hreal_le).trans hY_ge
    exact mem_carmichaelFactorSet_iff.mpr ⟨S, hS_sub, hS_ne, hprod_le_Y, hmod_one, hprod_eq⟩
  have hinj : Set.InjOn φ 𝒵 := by
    intro I₁ _ I₂ _ heq
    dsimp [φ] at heq
    have h1 : (∏ j ∈ I₁, (e j).1) = ∏ p ∈ I₁.image (fun j ↦ (e j).1), p :=
      (Finset.prod_image (f := fun p : ℕ ↦ p) (g := fun j : Fin Pᵢ.card ↦ (e j).1)
        (fun j₁ _ j₂ _ h ↦ hemb_inj h)).symm
    have h2 : (∏ j ∈ I₂, (e j).1) = ∏ p ∈ I₂.image (fun j ↦ (e j).1), p :=
      (Finset.prod_image (f := fun p : ℕ ↦ p) (g := fun j : Fin Pᵢ.card ↦ (e j).1)
        (fun j₁ _ j₂ _ h ↦ hemb_inj h)).symm
    rw [h1, h2] at heq
    have hp₁ : ∀ p ∈ I₁.image (fun j ↦ (e j).1), p.Prime := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact (hp_props (e j).1 (e j).2).1
    have hp₂ : ∀ p ∈ I₂.image (fun j ↦ (e j).1), p.Prime := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact (hp_props (e j).1 (e j).2).1
    have himg_eq : I₁.image (fun j ↦ (e j).1) = I₂.image (fun j ↦ (e j).1) := by
      rw [← Nat.primeFactors_prod hp₁, ← Nat.primeFactors_prod hp₂, heq]
    exact Finset.image_injective hemb_inj himg_eq
  have hcard_ge_Z :
      (𝒵.card : ℝ) ≤ ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn φ hmaps hinj
  have hveb_bound :
      ((Pᵢ.card.choose t : ℝ) / (Pᵢ.card.choose s : ℝ)) ≤ (𝒵.card : ℝ) :=
    CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets g hs_le_t ht_le_Pi
  set N₀ := ⌈V⌉₊
  have hV_le_N₀ : V ≤ (N₀ : ℝ) := Nat.le_ceil V
  have hN₀_le_Pi : N₀ ≤ Pᵢ.card := Nat.ceil_le.mpr hPi_card
  have ht_le_N₀ : t ≤ N₀ := by
    have : (t : ℝ) ≤ (N₀ : ℝ) := ht_lt_V.le.trans hV_le_N₀
    exact_mod_cast this
  have hN₀_le_2V : (N₀ : ℝ) ≤ 2 * V := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ V)
    linarith
  have hratio_ge :
      (V / (t : ℝ)) ^ t / (2 * V) ^ s ≤ (N₀.choose t : ℝ) / (N₀.choose s : ℝ) := by
    have hnum : (V / (t : ℝ)) ^ t ≤ (N₀.choose t : ℝ) :=
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hV_le_N₀ (by positivity)) t).trans
        (div_pow_le_choose ht_pos ht_le_N₀)
    have hden : (N₀.choose s : ℝ) ≤ (2 * V) ^ s := by
      have h1 : (N₀.choose s : ℝ) ≤ (N₀ : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow N₀ s
      exact h1.trans (pow_le_pow_left₀ (by positivity) hN₀_le_2V s)
    exact div_le_div₀ (by positivity) hnum
      (Nat.cast_pos.mpr (Nat.choose_pos (hs_le_t.trans ht_le_N₀))) hden
  have hlog_final :=
    log_target_le_log_binom_approx hz28 hδ ht_lo ht_hi hgap1 h3_le_dll hs_lt_exp
  have htarget_le_ratio :
      (z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
        (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
      (V / (t : ℝ)) ^ t / (2 * V) ^ s :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_final
  calc (z : ℝ) ^ ((t : ℝ) * (z : ℝ) *
        (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ))))
      ≤ (V / (t : ℝ)) ^ t / (2 * V) ^ s := htarget_le_ratio
    _ ≤ (N₀.choose t : ℝ) / (N₀.choose s : ℝ) := hratio_ge
    _ ≤ (Pᵢ.card.choose t : ℝ) / (Pᵢ.card.choose s : ℝ) :=
          choose_ratio_mono_left hs_le_t ht_le_N₀ hN₀_le_Pi
    _ ≤ (𝒵.card : ℝ) := hveb_bound
    _ ≤ ((carmichaelFactorSet ν L₁ L₂ k₁ k₂ Lᵢ z kᵢ Y).card : ℝ) := hcard_ge_Z

/-- For $A \ge 2$, $\nu \ge 2$, any $\delta > 0$, any $\eta > 0$, and all sufficiently large $z$,
if $|\mathcal{P}_{k_i}^{(i)}| \ge z^{z \log z - (2 + \delta / 2) z \log \log z}$ and
$Y \ge \lfloor \sqrt{\mathrm{targetBoundX}(A + \eta / 2, z)} \rfloor$, then
\[
  |F_i(z, Y)| \ge z^{z^{z+1}(\log z - (2 + \delta)\log \log z)}.
\] -/
theorem card_carmichaelFactorSet_lower_bound {A : ℝ} (hA : 2 ≤ A) {ν : ℕ} (hν : 2 ≤ ν)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k₁ k₂ kᵢ Y : ℕ} {Q₁ Q₂ Qᵢ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Disjoint Q₁ Q₂ → Q₁.card = smoothBaseCard z → Q₂.card = smoothBaseCard z →
      Qᵢ ⊆ smoothPrimeSet z j₀ →
      1 ≤ k₁ → (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) →
      1 ≤ k₂ → (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      1 ≤ kᵢ → (kᵢ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) - (2 + δ / 2) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
        ((arithProgPrimeSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) (∏ q ∈ Qᵢ, q) z kᵢ).card : ℝ) →
      ⌊(targetBoundX (A + η / 2) z).sqrt⌋₊ ≤ Y →
      (z : ℝ) ^ ((z : ℝ) ^ (z + 1) * (Real.log (z : ℝ) - (2 + δ) * Real.log (Real.log (z : ℝ)))) ≤
        ((carmichaelFactorSet ν (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) k₁ k₂
          (∏ q ∈ Qᵢ, q) z kᵢ Y).card : ℝ) := by
  obtain ⟨Z₀, hZ₀⟩ := card_carmichaelFactorSet_lower_bound_of_subseq_len hA hν hδ hη
  refine ⟨max Z₀ 28, fun z hz {j₀ k₁ k₂ kᵢ Y Q₁ Q₂ Qᵢ} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj
      hQ₁_card hQ₂_card hQᵢ hk₁_pos hk₁_ub hk₂_pos hk₂_ub hkᵢ_pos hkᵢ_ub hPi_card hY_ge ↦ ?_⟩
  have hz28 : 28 ≤ z := (le_max_right _ _).trans hz
  obtain ⟨hz_pos, _, _, _, hlog_pos, _⟩ := log_bounds_of_ge_28 hz28
  have hX_pos : 0 < targetBoundX (A + η / 2) z := by
    rw [targetBoundX_def]; exact Real.rpow_pos_of_pos hz_pos _
  have hsqrt_eq :
      (targetBoundX (A + η / 2) z).sqrt =
        Real.exp (((z ^ z : ℕ) : ℝ) *
          ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
            (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ)))) := by
    refine (Real.log_injOn_pos (Real.sqrt_pos.mpr hX_pos) (Real.exp_pos _)) ?_
    rw [Real.log_sqrt hX_pos.le, Real.log_exp, targetBoundX_def, Real.log_rpow hz_pos,
      Nat.cast_pow, pow_succ]
    field_simp [hlog_pos.ne']
  have hY_exp :
      ⌊Real.exp (((z ^ z : ℕ) : ℝ) *
        ((z : ℝ) * (Real.log (z : ℝ)) ^ 2 +
          (2 * A + η) * (z : ℝ) * Real.log (Real.log (z : ℝ))))⌋₊ ≤ Y := by
    rwa [← hsqrt_eq]
  have ht_hi : z ^ z ≤ z ^ (2 * z) := Nat.pow_le_pow_right (by omega) (by omega)
  have hres := hZ₀ z ((le_max_left _ _).trans hz) hj₀_pos hj₀_le hQ₁ hQ₂ hdisj
    hQ₁_card hQ₂_card hQᵢ hk₁_pos hk₁_ub hk₂_pos hk₂_ub hkᵢ_pos hkᵢ_ub hPi_card
    le_rfl ht_hi hY_exp
  simpa only [Nat.cast_pow, ← pow_succ] using hres

end Papers.arxiv_2409_16397
