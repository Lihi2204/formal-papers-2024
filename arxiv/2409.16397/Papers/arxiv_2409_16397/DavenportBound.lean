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

public import PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas
public import Papers.arxiv_2409_16397.Defs

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2409_16397.SmoothConstruction

/-!
# Davenport Constant Bound for $(\mathbb{Z}/(L_1 L_2 k_1 k_2)\mathbb{Z})^\times$
(Lemma `\ref{sbounds}`)

This module formalizes Lemma `\ref{sbounds}` of Thomas Wright, *Carmichael numbers and least
common multiples of $p-1$* (`arXiv:2409.16397v2`, Section 7, lines 325--335):

- `davenportConstant_units_modulus_lt_exp`: for sufficiently large $z$,
  $D\bigl((\mathbb{Z}/(L_1 L_2 k_1 k_2)\mathbb{Z})^\times\bigr) < e^z$, combining
  `ZMod.units_davenportConstant_le` (Theorem `\ref{veb}`), Lemma `\ref{lambdaL}`, and
  eq. `(\ref{logL})`.
- `davenportConstant_units_full_modulus_lt_exp`: the corresponding bound for the full congruence
  modulus $M = L_1 L_2 k_1 k_2 \nu$ used in Lemma `\ref{ni}` (line 367).

## Main declarations

- `Papers.arxiv_2409_16397.davenportConstant_units_modulus_lt_exp`
- `Papers.arxiv_2409_16397.davenportConstant_units_full_modulus_lt_exp`

## Source correspondence

- `main.tex`, Section 7 (lines 325--335, Lemma `\ref{sbounds}`):
  `davenportConstant_units_modulus_lt_exp`, `davenportConstant_units_full_modulus_lt_exp`.

## Formalization Notes

None.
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

private lemma factorization_prod_primes_le_one {S : Finset ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs_prime q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_prime.ne_zero hs_ne,
      Finsupp.add_apply, ha_prime.factorization, Finsupp.single_apply]
    split_ifs with hpa
    · subst hpa
      have hnot_dvd : ¬ a ∣ ∏ q ∈ s, q := fun hdvd ↦ by
        obtain ⟨q, hqs, ha_dvd_q⟩ := ha_prime.prime.dvd_finsetProd_iff _ |>.mp hdvd
        have haq : a = q := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime q hqs)).mp ha_dvd_q
        exact ha (haq ▸ hqs)
      have hzero : (∏ q ∈ s, q).factorization a = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnot_dvd
      omega
    · have := ih hs_prime
      omega

private lemma carmichael_mul_dvd_lcm_of_factorization_le_one {L k : ℕ} (hL : L ≠ 0) (hk : k ≠ 0)
    (hL_sf : ∀ p, L.factorization p ≤ 1) :
    ArithmeticFunction.carmichael (L * k) ∣
      ArithmeticFunction.carmichael L * Nat.lcm (ArithmeticFunction.carmichael k) k := by
  have hLk : L * k ≠ 0 := mul_ne_zero hL hk
  rw [ArithmeticFunction.carmichael_dvd_iff_forall_prime_pow hLk]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e₁ := L.factorization p
  set e₂ := k.factorization p
  have he_eq : (L * k).factorization p = e₁ + e₂ := by
    rw [Nat.factorization_mul hL hk, Finsupp.add_apply]
  have he_pos : 1 ≤ (L * k).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime hLk (Nat.dvd_of_mem_primeFactors hp)
  have he₁_le : e₁ ≤ 1 := hL_sf p
  rw [he_eq] at he_pos ⊢
  rcases Nat.eq_zero_or_pos e₁ with he₁0 | he₁_pos
  · rw [he₁0, zero_add] at he_pos ⊢
    have hp_dvd_k : p ∣ k := by
      simpa only [pow_one] using (hp_prime.pow_dvd_iff_le_factorization hk).mpr he_pos
    have hp_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_k, hk⟩
    have h1 := (ArithmeticFunction.carmichael_dvd_iff_forall_prime_pow hk).mp (dvd_refl _) p hp_k
    exact h1.trans ((Nat.dvd_lcm_left _ k).trans (dvd_mul_left _ _))
  · have he₁_eq : e₁ = 1 := by omega
    rw [he₁_eq]
    have hp_dvd_L : p ∣ L := by
      simpa only [pow_one] using (hp_prime.pow_dvd_iff_le_factorization hL).mpr he₁_pos
    have hp_L : p ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_L, hL⟩
    have hd_L : ArithmeticFunction.carmichael (p ^ 1) ∣ ArithmeticFunction.carmichael L := by
      have htmp :=
        (ArithmeticFunction.carmichael_dvd_iff_forall_prime_pow hL).mp (dvd_refl _) p hp_L
      rwa [show L.factorization p = 1 from he₁_eq] at htmp
    rcases Nat.eq_zero_or_pos e₂ with he₂0 | he₂_pos
    · rw [he₂0, add_zero]
      exact hd_L.trans (dvd_mul_right _ _)
    · have hp_pow_k : p ^ e₂ ∣ k := (hp_prime.pow_dvd_iff_le_factorization hk).mpr (le_refl e₂)
      rw [ArithmeticFunction.carmichael_prime_pow_eq hp_prime (by omega : 1 ≤ 1 + e₂)]
      split_ifs with h2
      · obtain ⟨rfl, _⟩ := h2
        have heq : 1 + e₂ - 2 = e₂ - 1 := by omega
        rw [heq]
        have hdvd_e₂ : 2 ^ (e₂ - 1) ∣ 2 ^ e₂ := pow_dvd_pow 2 (by omega)
        exact ((hdvd_e₂.trans hp_pow_k).trans (Nat.dvd_lcm_right _ k)).trans (dvd_mul_left _ _)
      · have heq : 1 + e₂ - 1 = e₂ := by omega
        rw [heq, mul_comm]
        have hlam_p : p - 1 = ArithmeticFunction.carmichael (p ^ 1) := by
          rw [ArithmeticFunction.carmichael_prime_pow_eq hp_prime (le_refl 1)]
          simp
        rw [hlam_p]
        exact mul_dvd_mul hd_L (hp_pow_k.trans (Nat.dvd_lcm_right _ k))

private lemma eventually_poly_log_le_exp_frac {A : ℝ} (hA : 2 ≤ A) {C c : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) :
    ∀ᶠ z : ℕ in Filter.atTop,
      C * (z : ℝ) ^ (6 * A) * (Real.log (z : ℝ)) ^ (12 * A) ≤ Real.exp (c * (z : ℝ)) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : 0 < c / (18 * A + 1) := by positivity
  filter_upwards [Filter.eventually_ge_atTop 28,
    hlog_atTop.eventually (Filter.eventually_ge_atTop (Real.log C)),
    h2.eventually (eventually_lt_nhds hpos)] with z hz28 hlogC hrat
  dsimp only [Function.comp_apply] at hlogC hrat
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_ge_e : Real.exp 1 ≤ Real.log (z : ℝ) :=
    (Real.le_log_iff_exp_le hz_pos).mpr (exp_exp_one_le_of_le hz28)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hll_le_log : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hA_nn : 0 ≤ A := by linarith
  have hlog_mul_lt : (18 * A + 1) * Real.log (z : ℝ) ≤ c * (z : ℝ) := by
    have hmul := (div_lt_iff₀ hz_pos).mp hrat
    have hmul' := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 18 * A + 1)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (18 * A + 1 : ℝ) ≠ 0)] at hmul'
    linarith
  have hlog_lhs :
      Real.log (C * (z : ℝ) ^ (6 * A) * (Real.log (z : ℝ)) ^ (12 * A)) ≤ c * (z : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hz_pos, Real.log_rpow hlog_pos]
    have h1 : Real.log C + 6 * A * Real.log (z : ℝ) + 12 * A * Real.log (Real.log (z : ℝ)) ≤
        (18 * A + 1) * Real.log (z : ℝ) := by nlinarith
    linarith
  exact (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs

private lemma eventually_z_rpow_log_lt_exp_frac {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z : ℕ in Filter.atTop,
      4 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) < Real.exp (c * (z : ℝ)) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul, add_zero] at h1
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 28,
    h2.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < c / 3))] with z hz28 hrat
  dsimp only [Function.comp_apply] at hrat
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_ge_e : Real.exp 1 ≤ Real.log (z : ℝ) :=
    (Real.le_log_iff_exp_le hz_pos).mpr (exp_exp_one_le_of_le hz28)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (z : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hlog4_lt : Real.log 4 < (3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 := by
    have h4_lt : (4 : ℝ) < Real.exp ((3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2) := by
      have hsq : (2 : ℝ) < (3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2 := by nlinarith
      have hexp2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
      calc (4 : ℝ) < (Real.exp 1) ^ 2 := hexp2
        _ = Real.exp 2 := by simp
        _ ≤ Real.exp ((3 / 2 : ℝ) * (Real.log (z : ℝ)) ^ 2) := Real.exp_le_exp.mpr hsq.le
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4_lt
  have hsq_lt_cz : 3 * (Real.log (z : ℝ)) ^ 2 < c * (z : ℝ) := by
    have hmul := (div_lt_iff₀ hz_pos).mp hrat
    have hmul' := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 3)
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hmul'
    linarith
  have hlog_lhs :
      Real.log (4 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ))) < c * (z : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hz_pos]
    nlinarith
  exact (Real.log_lt_iff_lt_exp (by positivity)).mp hlog_lhs

private lemma units_davenportConstant_lt_exp_of_bounds {A : ℝ} (hA : 2 ≤ A)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Disjoint Q₁ Q₂ → Q₁.card = smoothBaseCard z → Q₂.card = smoothBaseCard z →
      1 ≤ k → (k : ℝ) ≤ C * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) →
      (CommGroup.davenportConstant
        (ZMod ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k))ˣ : ℝ) < Real.exp (z : ℝ) := by
  obtain ⟨Z_lam, hZ_lam⟩ := carmichael_smoothModulus_mul_le hA
  obtain ⟨Z_log, hZ_log⟩ := log_smoothModulus_le hA
  have hCsq : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hev : ∀ᶠ z : ℕ in Filter.atTop,
      max Z_lam Z_log ≤ z ∧ 28 ≤ z ∧
      C ^ 2 * (z : ℝ) ^ (6 * A) * (Real.log (z : ℝ)) ^ (12 * A) ≤
        Real.exp ((1 / 30 : ℝ) * (z : ℝ)) ∧
      4 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) < Real.exp ((1 / 6 : ℝ) * (z : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max Z_lam Z_log),
      Filter.eventually_ge_atTop 28,
      eventually_poly_log_le_exp_frac hA hCsq (by norm_num : (0 : ℝ) < 1 / 30),
      eventually_z_rpow_log_lt_exp_frac (by norm_num : (0 : ℝ) < 1 / 6)] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Z₀, fun z hz {j₀ k Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card
      hk_pos hk_ub ↦ ?_⟩
  obtain ⟨hz_max, hz28, hpoly_exp, hlog_exp⟩ := hZ₀ z hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_ge_e : Real.exp 1 ≤ Real.log (z : ℝ) :=
    (Real.le_log_iff_exp_le hz_pos).mpr (exp_exp_one_le_of_le hz28)
  have hlog_gt1 : (1 : ℝ) < Real.log (z : ℝ) := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  set L₁ := ∏ q ∈ Q₁, q
  set L₂ := ∏ q ∈ Q₂, q
  set M := L₁ * L₂ * k
  have hL₁_pos : 0 < L₁ := smoothModulus_pos hQ₁
  have hL₂_pos : 0 < L₂ := smoothModulus_pos hQ₂
  have hL12_pos : 0 < L₁ * L₂ := Nat.mul_pos hL₁_pos hL₂_pos
  have hM_pos : 0 < M := Nat.mul_pos hL12_pos hk_pos
  have hM_nz : NeZero M := ⟨hM_pos.ne'⟩
  have hL12_sf : ∀ p, (L₁ * L₂).factorization p ≤ 1 := by
    intro p
    have hprod_eq : L₁ * L₂ = ∏ q ∈ Q₁ ∪ Q₂, q := (Finset.prod_union hdisj).symm
    rw [hprod_eq]
    refine factorization_prod_primes_le_one (fun q hq ↦ ?_) p
    exact (mem_smoothPrimeSet_iff.mp ((Finset.union_subset hQ₁ hQ₂) hq)).1
  have hlam_L12 := hZ_lam z ((le_max_left _ _).trans hz_max) hj₀_pos hj₀_le hQ₁ hQ₂ hdisj
  have hlog_L1 := hZ_log z ((le_max_right _ _).trans hz_max) hj₀_pos hj₀_le hQ₁ hQ₁_card
  have hlog_L2 := hZ_log z ((le_max_right _ _).trans hz_max) hj₀_pos hj₀_le hQ₂ hQ₂_card
  have hksq_le_exp : (k : ℝ) ^ 2 ≤ Real.exp ((1 / 30 : ℝ) * (z : ℝ)) := by
    have hz_sq : ((z : ℝ) ^ (3 * A)) ^ 2 = (z : ℝ) ^ (6 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; congr 1; ring
    have hlog_sq : ((Real.log (z : ℝ)) ^ (6 * A)) ^ 2 = (Real.log (z : ℝ)) ^ (12 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; ring
    calc (k : ℝ) ^ 2
        ≤ (C * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk_ub 2
      _ = C ^ 2 * ((z : ℝ) ^ (3 * A)) ^ 2 * ((Real.log (z : ℝ)) ^ (6 * A)) ^ 2 := by ring
      _ = C ^ 2 * (z : ℝ) ^ (6 * A) * (Real.log (z : ℝ)) ^ (12 * A) := by rw [hz_sq, hlog_sq]
      _ ≤ Real.exp ((1 / 30 : ℝ) * (z : ℝ)) := hpoly_exp
  have hlam_M_le : (ArithmeticFunction.carmichael M : ℝ) ≤ Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := by
    have hdvd :=
      carmichael_mul_dvd_lcm_of_factorization_le_one hL12_pos.ne' (by omega : k ≠ 0) hL12_sf
    have hlcm_pos : 0 < Nat.lcm (ArithmeticFunction.carmichael k) k :=
      Nat.lcm_pos (ArithmeticFunction.carmichael_pos (by omega : k ≠ 0)) hk_pos
    have hpos :
        0 < ArithmeticFunction.carmichael (L₁ * L₂) * Nat.lcm (ArithmeticFunction.carmichael k) k :=
      Nat.mul_pos (ArithmeticFunction.carmichael_pos hL12_pos.ne') hlcm_pos
    have hnat1 :
        ArithmeticFunction.carmichael M ≤
          ArithmeticFunction.carmichael (L₁ * L₂) * Nat.lcm (ArithmeticFunction.carmichael k) k :=
      Nat.le_of_dvd hpos hdvd
    have hlcm_le : Nat.lcm (ArithmeticFunction.carmichael k) k ≤ k ^ 2 := by
      have hk_lam : ArithmeticFunction.carmichael k ≤ k :=
        (ArithmeticFunction.carmichael_le_totient k).trans (Nat.totient_le k)
      calc Nat.lcm (ArithmeticFunction.carmichael k) k
          ≤ ArithmeticFunction.carmichael k * k :=
            Nat.lcm_le_mul (ArithmeticFunction.carmichael_pos (by omega : k ≠ 0)) hk_pos
        _ ≤ k * k := Nat.mul_le_mul_right k hk_lam
        _ = k ^ 2 := (sq k).symm
    have hnat2 :
        ArithmeticFunction.carmichael M ≤ ArithmeticFunction.carmichael (L₁ * L₂) * k ^ 2 :=
      hnat1.trans (Nat.mul_le_mul_left _ hlcm_le)
    have hcast :
        (ArithmeticFunction.carmichael M : ℝ) ≤
          (ArithmeticFunction.carmichael (L₁ * L₂) : ℝ) * (k : ℝ) ^ 2 := by
      exact_mod_cast hnat2
    calc (ArithmeticFunction.carmichael M : ℝ)
        ≤ (ArithmeticFunction.carmichael (L₁ * L₂) : ℝ) * (k : ℝ) ^ 2 := hcast
      _ ≤ Real.exp ((4 / 5 : ℝ) * (z : ℝ)) * Real.exp ((1 / 30 : ℝ) * (z : ℝ)) :=
            mul_le_mul hlam_L12 hksq_le_exp (by positivity) (by positivity)
      _ = Real.exp ((5 / 6 : ℝ) * (z : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
  have hlog_M_le : 1 + Real.log (M : ℝ) < Real.exp ((1 / 6 : ℝ) * (z : ℝ)) := by
    have hk_le_ksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
    have hlog_k : Real.log (k : ℝ) ≤ (1 / 30 : ℝ) * (z : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (hk_le_ksq.trans hksq_le_exp)
    have h1_le_zrpow : (1 : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) :=
      Real.one_le_rpow hz1 (by positivity)
    have hz_le_zrpow : (z : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
      have hexp_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log (z : ℝ) := by linarith
      calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hz1 hexp_ge1
    have hlogM_eq :
        Real.log (M : ℝ) = Real.log (L₁ : ℝ) + Real.log (L₂ : ℝ) + Real.log (k : ℝ) := by
      have hM_cast : (M : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) * (k : ℝ) := by dsimp [M]; push_cast; ring
      rw [hM_cast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hsum_le : 1 + Real.log (M : ℝ) ≤ 4 * (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
      rw [hlogM_eq]; linarith
    exact hsum_le.trans_lt hlog_exp
  have hlam_pos_nat : 0 < ArithmeticFunction.carmichael M :=
    ArithmeticFunction.carmichael_pos hM_pos.ne'
  have hlam_pos : (0 : ℝ) < (ArithmeticFunction.carmichael M : ℝ) := by exact_mod_cast hlam_pos_nat
  have hratio_le :
      (Nat.totient M : ℝ) / (ArithmeticFunction.carmichael M : ℝ) ≤ (M : ℝ) := by
    have hlam_ge1 : (1 : ℝ) ≤ (ArithmeticFunction.carmichael M : ℝ) := by
      exact_mod_cast hlam_pos_nat
    have hphi_le : (Nat.totient M : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
    exact (div_le_iff₀ hlam_pos).mpr (by nlinarith)
  have hratio_pos : 0 < (Nat.totient M : ℝ) / (ArithmeticFunction.carmichael M : ℝ) := by
    have hphi_pos : 0 < Nat.totient M := Nat.totient_pos.mpr hM_pos
    positivity
  have hlog_step :
      1 + Real.log ((Nat.totient M : ℝ) / (ArithmeticFunction.carmichael M : ℝ)) ≤
        1 + Real.log (M : ℝ) := by
    linarith [Real.log_le_log hratio_pos hratio_le]
  calc (CommGroup.davenportConstant (ZMod M)ˣ : ℝ)
      ≤ (ArithmeticFunction.carmichael M : ℝ) *
          (1 + Real.log ((Nat.totient M : ℝ) / (ArithmeticFunction.carmichael M : ℝ))) :=
            @ZMod.units_davenportConstant_le M hM_nz
    _ ≤ (ArithmeticFunction.carmichael M : ℝ) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_step hlam_pos.le
    _ < (ArithmeticFunction.carmichael M : ℝ) * Real.exp ((1 / 6 : ℝ) * (z : ℝ)) :=
          mul_lt_mul_of_pos_left hlog_M_le hlam_pos
    _ ≤ Real.exp ((5 / 6 : ℝ) * (z : ℝ)) * Real.exp ((1 / 6 : ℝ) * (z : ℝ)) :=
          mul_le_mul_of_nonneg_right hlam_M_le (by positivity)
    _ = Real.exp (z : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring

/-- For $A \ge 2$, $\nu \ge 2$, and all sufficiently large $z$, given disjoint smooth-prime
subsets $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$ of cardinality
$\mathrm{smoothBaseCard}(z)$ and multipliers $k_1 \le 3 \nu z^A (\log z)^{2A}$,
$k_2 \le 7 \nu^2 z^{2A} (\log z)^{4A}$, the Davenport constant of
$(\mathbb{Z}/(L_1 L_2 k_1 k_2)\mathbb{Z})^\times$ satisfies
\[
  D\bigl((\mathbb{Z}/(L_1 L_2 k_1 k_2)\mathbb{Z})^\times\bigr) < e^z.
\] -/
theorem davenportConstant_units_modulus_lt_exp {A : ℝ} (hA : 2 ≤ A) {ν : ℕ} (hν : 2 ≤ ν) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k₁ k₂ : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Disjoint Q₁ Q₂ → Q₁.card = smoothBaseCard z → Q₂.card = smoothBaseCard z →
      1 ≤ k₁ → (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) →
      1 ≤ k₂ → (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      (CommGroup.davenportConstant
        (ZMod ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k₁ * k₂))ˣ : ℝ) < Real.exp (z : ℝ) := by
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hC : (1 : ℝ) ≤ 21 * (ν : ℝ) ^ 3 := by
    calc (1 : ℝ) ≤ 21 * (2 : ℝ) ^ 3 := by norm_num
      _ ≤ 21 * (ν : ℝ) ^ 3 := by gcongr
  obtain ⟨Z₀, hZ₀⟩ := units_davenportConstant_lt_exp_of_bounds hA hC
  refine ⟨max Z₀ 2, fun z hz {j₀ k₁ k₂ Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub ↦ ?_⟩
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hk12_ub :
      ((k₁ * k₂ : ℕ) : ℝ) ≤
        21 * (ν : ℝ) ^ 3 * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
    push_cast
    have hz_prod : (z : ℝ) ^ A * (z : ℝ) ^ (2 * A) = (z : ℝ) ^ (3 * A) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hlog_prod :
        (Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) =
          (Real.log (z : ℝ)) ^ (6 * A) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    calc (k₁ : ℝ) * (k₂ : ℝ)
        ≤ (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
            (7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) :=
          mul_le_mul hk₁_ub hk₂_ub (by positivity) (by positivity)
      _ = 21 * (ν : ℝ) ^ 3 * ((z : ℝ) ^ A * (z : ℝ) ^ (2 * A)) *
            ((Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) := by ring
      _ = 21 * (ν : ℝ) ^ 3 * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
          rw [hz_prod, hlog_prod]
  rw [show ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k₁ * k₂) =
      (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * (k₁ * k₂) by ring]
  exact hZ₀ z ((le_max_left _ _).trans hz) hj₀_pos hj₀_le hQ₁ hQ₂
    hdisj hQ₁_card hQ₂_card (Nat.mul_pos hk₁_pos hk₂_pos) hk12_ub

/-- Davenport constant upper bound $D\bigl((\mathbb{Z}/M\mathbb{Z})^\times\bigr) < e^z$ for the
full congruence modulus $M = L_1 L_2 k_1 k_2 \nu$. -/
theorem davenportConstant_units_full_modulus_lt_exp {A : ℝ} (hA : 2 ≤ A) {ν : ℕ} (hν : 2 ≤ ν) :
    ∃ Z₀ : ℕ, ∀ z : ℕ, Z₀ ≤ z → ∀ {j₀ k₁ k₂ : ℕ} {Q₁ Q₂ : Finset ℕ},
      1 ≤ j₀ → (j₀ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) →
      Q₁ ⊆ smoothPrimeSet z j₀ → Q₂ ⊆ smoothPrimeSet z j₀ →
      Disjoint Q₁ Q₂ → Q₁.card = smoothBaseCard z → Q₂.card = smoothBaseCard z →
      1 ≤ k₁ → (k₁ : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) →
      1 ≤ k₂ → (k₂ : ℝ) ≤ 7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) →
      (CommGroup.davenportConstant
        (ZMod ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k₁ * k₂ * ν))ˣ : ℝ) < Real.exp (z : ℝ) := by
  have hνR : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hC : (1 : ℝ) ≤ 21 * (ν : ℝ) ^ 4 := by
    calc (1 : ℝ) ≤ 21 * (2 : ℝ) ^ 4 := by norm_num
      _ ≤ 21 * (ν : ℝ) ^ 4 := by gcongr
  obtain ⟨Z₀, hZ₀⟩ := units_davenportConstant_lt_exp_of_bounds hA hC
  refine ⟨max Z₀ 2, fun z hz {j₀ k₁ k₂ Q₁ Q₂} hj₀_pos hj₀_le hQ₁ hQ₂ hdisj hQ₁_card hQ₂_card
      hk₁_pos hk₁_ub hk₂_pos hk₂_ub ↦ ?_⟩
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hk12ν_ub :
      ((k₁ * k₂ * ν : ℕ) : ℝ) ≤
        21 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
    push_cast
    have hz_prod : (z : ℝ) ^ A * (z : ℝ) ^ (2 * A) = (z : ℝ) ^ (3 * A) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hlog_prod :
        (Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) =
          (Real.log (z : ℝ)) ^ (6 * A) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    calc (k₁ : ℝ) * (k₂ : ℝ) * (ν : ℝ)
        ≤ (3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)) *
            (7 * (ν : ℝ) ^ 2 * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) * (ν : ℝ) := by
          gcongr
      _ = 21 * (ν : ℝ) ^ 4 * ((z : ℝ) ^ A * (z : ℝ) ^ (2 * A)) *
            ((Real.log (z : ℝ)) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)) := by ring
      _ = 21 * (ν : ℝ) ^ 4 * (z : ℝ) ^ (3 * A) * (Real.log (z : ℝ)) ^ (6 * A) := by
          rw [hz_prod, hlog_prod]
  rw [show ((∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * k₁ * k₂ * ν) =
      (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) * (k₁ * k₂ * ν) by ring]
  exact hZ₀ z ((le_max_left _ _).trans hz) hj₀_pos hj₀_le hQ₁ hQ₂
    hdisj hQ₁_card hQ₂_card (Nat.mul_pos (Nat.mul_pos hk₁_pos hk₂_pos) (by omega)) hk12ν_ub

end Papers.arxiv_2409_16397
