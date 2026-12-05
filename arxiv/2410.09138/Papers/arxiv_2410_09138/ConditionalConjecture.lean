module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of an Erd\H{o}s'
   problem on least common multiples", arXiv:2410.09138 (v1), https://arxiv.org/abs/2410.09138.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09138.IntroExamples
public import Papers.arxiv_2410_09138.MainTheorem
public import Papers.arxiv_2410_09138.ValuationIdentity

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Reduction from the Sieve-Style CRT Question to Conjecture 2

This module formalizes Subsection 2.1 (`\label{subsec:reduction_to_sieveQ}`, lines 246–284) of
Stijn Cambie, *"Resolution of an Erd\H{o}s' problem on least common multiples"*,
`arXiv:2410.09138v1`, proving that a positive answer to Question 3 (`SieveStyleCrtDensityQuestion`)
implies Conjecture 2 (`StrongerConsecutiveLcmConjecture`).

## Main declarations

- `Papers.arxiv_2410_09138.strongerConsecutiveLcmConjecture_of_sieveStyleCrtDensityQuestion`:
  conditional implication `SieveStyleCrtDensityQuestion → StrongerConsecutiveLcmConjecture`
  (`\label{subsec:reduction_to_sieveQ}`, lines 253–284).

## Source correspondence

- `main.tex` (`\label{subsec:reduction_to_sieveQ}`,
  lines 253–284): `strongerConsecutiveLcmConjecture_of_sieveStyleCrtDensityQuestion`.
-/

@[expose] public section

namespace Papers.arxiv_2410_09138

open Filter Finset
open scoped Topology

/-! ### Dyadic Residue Averaging over $k \in [K, 2K)$ (`main.tex`, lines 256–259) -/

private lemma card_dyadic_bad_mod_le {K p u : ℕ} (hp : 0 < p) (hu : u ≤ p) :
    ((Finset.Ico K (2 * K)).filter (fun k ↦ p - u < k % p ∨ k % p < u)).card ≤
      (2 * K / p + 1) * (2 * u) := by
  let R : Finset ℕ := Finset.range u ∪ Finset.Ioo (p - u) p
  let f : ℕ → ℕ × ℕ := fun k ↦ (k / p, k % p)
  have hinj : Set.InjOn f ((Finset.Ico K (2 * K)).filter (fun k ↦ p - u < k % p ∨ k % p < u)) := by
    intro a _ b _ hab
    simp only [f, Prod.mk.injEq] at hab
    have ha := Nat.div_add_mod a p
    have hb := Nat.div_add_mod b p
    rw [hab.1, hab.2] at ha
    omega
  have himg : ((Finset.Ico K (2 * K)).filter (fun k ↦ p - u < k % p ∨ k % p < u)).image f ⊆
      Finset.range (2 * K / p + 1) ×ˢ R := by
    intro qr hqr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hqr
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    rw [Finset.mem_product, Finset.mem_range]
    dsimp only [f]
    refine ⟨?_, ?_⟩
    · have hdiv : k / p ≤ 2 * K / p := Nat.div_le_div_right hk.1.2.le
      omega
    · dsimp only [R]
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]
      rcases hk.2 with hhi | hlo
      · exact Or.inr ⟨hhi, Nat.mod_lt k hp⟩
      · exact Or.inl hlo
  have hR_card : R.card ≤ 2 * u := by
    dsimp only [R]
    calc (Finset.range u ∪ Finset.Ioo (p - u) p).card
        ≤ (Finset.range u).card + (Finset.Ioo (p - u) p).card := Finset.card_union_le _ _
      _ = u + (p - (p - u) - 1) := by rw [Finset.card_range, Nat.card_Ioo]
      _ ≤ 2 * u := by omega
  calc ((Finset.Ico K (2 * K)).filter (fun k ↦ p - u < k % p ∨ k % p < u)).card
      = (((Finset.Ico K (2 * K)).filter (fun k ↦ p - u < k % p ∨ k % p < u)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 * K / p + 1) ×ˢ R).card := Finset.card_le_card himg
    _ = (2 * K / p + 1) * R.card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ (2 * K / p + 1) * (2 * u) := Nat.mul_le_mul_left _ hR_card

private lemma card_dyadic_bad_mod_real_le {K p : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp_prime : p.Prime) (hp_lo : K.sqrt < p) (hp_hi : p ≤ 2 * K) :
    (((Finset.Ico K (2 * K)).filter
        (fun k ↦ p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊)).card : ℝ) ≤
      16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp_prime.pos
  have hexp_pos : 0 < 1 - δ := by linarith
  have hp_rpow_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ (1 - δ) :=
    Real.one_le_rpow hp_ge_one hexp_pos.le
  have hp_rpow_le_p : (p : ℝ) ^ (1 - δ) ≤ (p : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge_one (by linarith)
  let u : ℕ := ⌈(p : ℝ) ^ (1 - δ)⌉₊
  have hu_le_p : u ≤ p := Nat.ceil_le.mpr hp_rpow_le_p
  have hu_real_le : (u : ℝ) ≤ 2 * (p : ℝ) ^ (1 - δ) := by
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ (p : ℝ) ^ (1 - δ))
    linarith
  have hK_pos : 0 < K := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hdiv_real : ((2 * K / p + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) / (p : ℝ) := by
    have hcast : ((2 * K / p : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hp_le_2K : (p : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hp_hi
    have hone_le : (1 : ℝ) ≤ 2 * (K : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_2K
    have h4eq : 4 * (K : ℝ) / (p : ℝ) = 2 * (K : ℝ) / (p : ℝ) + 2 * (K : ℝ) / (p : ℝ) := by ring
    push_cast at hcast ⊢
    linarith
  have hnat := card_dyadic_bad_mod_le (K := K) hp_prime.pos hu_le_p
  have hcast_nat :
      (((Finset.Ico K (2 * K)).filter
          (fun k ↦ p - u < k % p ∨ k % p < u)).card : ℝ) ≤
        ((2 * K / p + 1 : ℕ) : ℝ) * (2 * (u : ℝ)) := by
    exact_mod_cast hnat
  have hK_le_p2 : (K : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
    have hlt : K < p ^ 2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hp_lo
    have hle : (K : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    simpa [Real.rpow_two] using hle
  have hK_sqrt_le_p : (K : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) := by
    calc (K : ℝ) ^ (1 / 2 : ℝ)
        ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hK_real_pos.le hK_le_p2 (by norm_num)
      _ = (p : ℝ) ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hp_pos.le 2 (1 / 2)).symm
      _ = (p : ℝ) := by norm_num
  have hp_neg_delta : (p : ℝ) ^ (-δ) ≤ (K : ℝ) ^ (-δ / 2) := by
    calc (p : ℝ) ^ (-δ)
        ≤ ((K : ℝ) ^ (1 / 2 : ℝ)) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hK_real_pos _) hK_sqrt_le_p
            (by linarith)
      _ = (K : ℝ) ^ ((1 / 2 : ℝ) * (-δ)) :=
          (Real.rpow_mul hK_real_pos.le (1 / 2) (-δ)).symm
      _ = (K : ℝ) ^ (-δ / 2) := by ring_nf
  have hrpow_div : (p : ℝ) ^ (1 - δ) / (p : ℝ) = (p : ℝ) ^ (-δ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (p : ℝ)]
    rw [← Real.rpow_sub hp_pos]
    ring_nf
  calc (((Finset.Ico K (2 * K)).filter
          (fun k ↦ p - u < k % p ∨ k % p < u)).card : ℝ)
      ≤ ((2 * K / p + 1 : ℕ) : ℝ) * (2 * (u : ℝ)) := hcast_nat
    _ ≤ (4 * (K : ℝ) / (p : ℝ)) * (2 * (2 * (p : ℝ) ^ (1 - δ))) :=
        mul_le_mul hdiv_real (by linarith) (by positivity) (by positivity)
    _ = 16 * (K : ℝ) * ((p : ℝ) ^ (1 - δ) / (p : ℝ)) := by ring
    _ = 16 * (K : ℝ) * (p : ℝ) ^ (-δ) := by rw [hrpow_div]
    _ ≤ 16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2) :=
        mul_le_mul_of_nonneg_left hp_neg_delta (by positivity)

private lemma eventually_exists_good_dyadic_k {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1) :
    ∀ᶠ K : ℕ in atTop, ∃ k ∈ Finset.Ico K (2 * K),
      (((midPrimes k).filter (fun p : ℕ ↦
          p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊)).card : ℝ) ≤
        ε * ((midPrimes k).card : ℝ) := by
  have hP_all_bound :
      ∀ᶠ K : ℕ in atTop,
        (((Finset.Ioc K.sqrt (2 * K)).filter Nat.Prime).card : ℝ) ≤
          3 * ((K : ℝ) / Real.log (K : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4,
      (tendsto_primeCounting_floor_mul_div (by norm_num : (0 : ℝ) < 2)).eventually
        (eventually_lt_nhds (by norm_num : (2 : ℝ) < 3))] with K hK hPNT
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hdiv_pos : 0 < (K : ℝ) / Real.log (K : ℝ) := div_pos hK_pos hlog_pos
    have hsub : (Finset.Ioc K.sqrt (2 * K)).filter Nat.Prime ⊆
        (Finset.Ioc 0 (2 * K)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
    have hfloor2 : ⌊(2 : ℝ) * (K : ℝ)⌋₊ = 2 * K := by
      exact_mod_cast Nat.floor_natCast (2 * K)
    have hcard_eq :
        (((Finset.Ioc 0 (2 * K)).filter Nat.Prime).card : ℝ) = (Nat.primeCounting (2 * K) : ℝ) := by
      have h0 := Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub 0 (Nat.cast_nonneg (2 * K))
      simp only [Nat.floor_zero, zero_add, Nat.floor_natCast, Nat.primeCounting_zero,
        Nat.cast_zero, sub_zero] at h0
      exact h0
    rw [hfloor2] at hPNT
    have hlt := (div_lt_iff₀ hdiv_pos).mp hPNT
    have hcast : (((Finset.Ioc K.sqrt (2 * K)).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Ioc 0 (2 * K)).filter Nat.Prime).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  have hP_min_bound :
      ∀ᶠ K : ℕ in atTop,
        (1 / 8 : ℝ) * ((K : ℝ) / Real.log (K : ℝ)) ≤
          (((Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ (K - 1)).filter Nat.Prime).card : ℝ) := by
    filter_upwards [eventually_ge_atTop 16,
      (tendsto_card_primes_Ioc_mul_div (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4)).eventually
        (eventually_gt_nhds (by norm_num : (1 / 8 : ℝ) < 3 / 4 - 1 / 2))] with K hK hPNT
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hdiv_pos : 0 < (K : ℝ) / Real.log (K : ℝ) := div_pos hK_pos hlog_pos
    have hfloor_le : ⌊(3 / 4 : ℝ) * (K : ℝ)⌋₊ ≤ K - 1 := by
      by_contra hlt
      push Not at hlt
      have h1 : (K : ℝ) ≤ (3 / 4 : ℝ) * (K : ℝ) :=
        (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * (K : ℝ))).mp (by omega)
      have hK16 : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hsub : (Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * (K : ℝ)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ (K - 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfloor_le)
    have hgt := (lt_div_iff₀ hdiv_pos).mp hPNT
    have hcast :
        (((Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * (K : ℝ)⌋₊).filter Nat.Prime).card :
          ℝ) ≤ (((Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ (K - 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hK_decay :
      ∀ᶠ K : ℕ in atTop, 48 * (K : ℝ) ^ (-δ / 2) ≤ ε * (1 / 8 : ℝ) := by
    have htend : Tendsto (fun K : ℕ ↦ 48 * (K : ℝ) ^ (-(δ / 2))) atTop (𝓝 (48 * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < δ / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 48
    rw [mul_zero] at htend
    have hpos : (0 : ℝ) < ε * (1 / 8 : ℝ) := mul_pos (hδ0.trans hδε) (by norm_num)
    refine (htend.eventually (eventually_lt_nhds hpos)).mono fun K h ↦ ?_
    have heq : (K : ℝ) ^ (-δ / 2) = (K : ℝ) ^ (-(δ / 2)) := by ring_nf
    rw [heq]
    exact h.le
  filter_upwards [eventually_ge_atTop 16, hP_all_bound, hP_min_bound, hK_decay] with
    K hK hP_all hP_min hdecay
  let P_all : Finset ℕ := (Finset.Ioc K.sqrt (2 * K)).filter Nat.Prime
  let P_min : Finset ℕ := (Finset.Ioc ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ (K - 1)).filter Nat.Prime
  let bad : ℕ → ℕ → Prop :=
    fun p k ↦ p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊
  have hmid_sub_all : ∀ k ∈ Finset.Ico K (2 * K), midPrimes k ⊆ P_all := by
    intro k hk p hp
    rw [Finset.mem_Ico] at hk
    rw [mem_midPrimes] at hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨(Nat.sqrt_le_sqrt hk.1).trans_lt hp.1, by omega⟩, hp.2.2⟩
  have hmin_sub_mid : ∀ k ∈ Finset.Ico K (2 * K), P_min ⊆ midPrimes k := by
    intro k hk p hp
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [mem_midPrimes]
    have hK_half_le : K / 2 ≤ ⌊(1 / 2 : ℝ) * (K : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have hdiv : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := Nat.cast_div_le
      linarith
    have hsqrt_lt_half : k.sqrt < K / 2 := by
      rw [Nat.sqrt_lt]
      have hhalf : 8 ≤ K / 2 := by omega
      have hK2 : K ≤ 2 * (K / 2) + 1 := by omega
      have hk_hi : k < 2 * K := hk.2
      nlinarith
    have hp_hi := hp.1.2
    have hk_lo := hk.1
    exact ⟨hsqrt_lt_half.trans (hK_half_le.trans_lt hp.1.1), by omega, hp.2⟩
  by_contra hno
  push Not at hno
  have hsum_lower :
      (K : ℝ) * (ε * (P_min.card : ℝ)) <
        ∑ k ∈ Finset.Ico K (2 * K), (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ico K (2 * K),
        ε * (P_min.card : ℝ) < (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ) := by
      intro k hk
      have hcard_min : (P_min.card : ℝ) ≤ ((midPrimes k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hmin_sub_mid k hk)
      calc ε * (P_min.card : ℝ)
          ≤ ε * ((midPrimes k).card : ℝ) := mul_le_mul_of_nonneg_left hcard_min (by linarith)
        _ < (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ) := hno k hk
    have hne : (Finset.Ico K (2 * K)).Nonempty := ⟨K, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hterm
    rw [Finset.sum_const, Nat.card_Ico] at hlt
    have hsubK : 2 * K - K = K := by omega
    rw [hsubK, nsmul_eq_mul] at hlt
    exact hlt
  have hdouble :
      ∑ k ∈ Finset.Ico K (2 * K), ((midPrimes k).filter (fun p ↦ bad p k)).card ≤
        ∑ p ∈ P_all, ((Finset.Ico K (2 * K)).filter (fun k ↦ bad p k)).card := by
    have hrewrite :
        ∑ k ∈ Finset.Ico K (2 * K), ((midPrimes k).filter (fun p ↦ bad p k)).card =
          ∑ k ∈ Finset.Ico K (2 * K),
            ∑ p ∈ P_all, if p ∈ midPrimes k then (if bad p k then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.card_filter]
      have hsub := Finset.sum_subset (hmid_sub_all k hk)
        (f := fun p ↦ if p ∈ midPrimes k then (if bad p k then 1 else 0) else 0)
        (fun p _ hp_not ↦ by simp [hp_not])
      rw [← hsub]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp [hp]
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs <;> omega
  have hsum_upper :
      (∑ k ∈ Finset.Ico K (2 * K), (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ)) ≤
        (P_all.card : ℝ) * (16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2)) := by
    have hcast :
        (∑ k ∈ Finset.Ico K (2 * K), (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ)) ≤
          ∑ p ∈ P_all, (((Finset.Ico K (2 * K)).filter (fun k ↦ bad p k)).card : ℝ) := by
      exact_mod_cast hdouble
    calc (∑ k ∈ Finset.Ico K (2 * K), (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ))
        ≤ ∑ p ∈ P_all, (((Finset.Ico K (2 * K)).filter (fun k ↦ bad p k)).card : ℝ) := hcast
      _ ≤ ∑ _ ∈ P_all, 16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact card_dyadic_bad_mod_real_le hδ0 (by linarith) hp.2 hp.1.1 hp.1.2
      _ = (P_all.card : ℝ) * (16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hdiv_pos : 0 < (K : ℝ) / Real.log (K : ℝ) := div_pos hK_pos hlog_pos
  have hchain : (K : ℝ) * (ε * ((1 / 8 : ℝ) * ((K : ℝ) / Real.log (K : ℝ)))) <
      (3 * ((K : ℝ) / Real.log (K : ℝ))) * (16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2)) := by
    calc (K : ℝ) * (ε * ((1 / 8 : ℝ) * ((K : ℝ) / Real.log (K : ℝ))))
        ≤ (K : ℝ) * (ε * (P_min.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_min (by linarith)) hK_pos.le
      _ < ∑ k ∈ Finset.Ico K (2 * K), (((midPrimes k).filter (fun p ↦ bad p k)).card : ℝ) :=
          hsum_lower
      _ ≤ (P_all.card : ℝ) * (16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2)) := hsum_upper
      _ ≤ (3 * ((K : ℝ) / Real.log (K : ℝ))) * (16 * (K : ℝ) * (K : ℝ) ^ (-δ / 2)) :=
          mul_le_mul_of_nonneg_right hP_all (by positivity)
  have hscale_pos : 0 < (K : ℝ) * ((K : ℝ) / Real.log (K : ℝ)) := mul_pos hK_pos hdiv_pos
  have hcontra : ε * (1 / 8 : ℝ) < 48 * (K : ℝ) ^ (-δ / 2) := by
    nlinarith
  linarith

/-! ### Growth Bounds on $M_0 = \prod_{\sqrt{k} < p < k} p$ and
$m(k) = \prod_{p \le \sqrt{k}} p^{\lfloor \log_p k \rfloor}$ -/

private lemma k_pow_card_midPrimes_le_sq {k : ℕ} :
    (k : ℝ) ^ ((midPrimes k).card : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 : ℝ) := by
  have hnat : k ^ (midPrimes k).card ≤ (midPrimeProd k) ^ 2 := by
    calc k ^ (midPrimes k).card
        = ∏ _ ∈ midPrimes k, k := (Finset.prod_const k).symm
      _ ≤ ∏ p ∈ midPrimes k, p ^ 2 := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          rw [mem_midPrimes] at hp
          have hlt : k < p ^ 2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hp.1
          exact hlt.le
      _ = (∏ p ∈ midPrimes k, p) ^ 2 := by rw [Finset.prod_pow]
      _ = (midPrimeProd k) ^ 2 := rfl
  have hcast : ((k ^ (midPrimes k).card : ℕ) : ℝ) ≤ (((midPrimeProd k) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simpa [Real.rpow_natCast] using hcast

private lemma smallPrimePowProd_le_rpow {k : ℕ} (hk : 1 ≤ k) :
    (smallPrimePowProd k : ℝ) ≤ (k : ℝ) ^ ((k.sqrt : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hcard : (Nat.primesLE k.sqrt).card ≤ k.sqrt := by
    calc (Nat.primesLE k.sqrt).card
        ≤ (Finset.Icc 1 k.sqrt).card := by
          refine Finset.card_le_card fun p hp ↦ ?_
          have hmem := Nat.mem_primesLE.mp hp
          exact Finset.mem_Icc.mpr ⟨hmem.2.pos, hmem.1⟩
      _ = k.sqrt := by rw [Nat.card_Icc]; omega
  have hprod_le : smallPrimePowProd k ≤ k ^ k.sqrt := by
    calc smallPrimePowProd k
        = ∏ p ∈ Nat.primesLE k.sqrt, p ^ p.log k := rfl
      _ ≤ ∏ _ ∈ Nat.primesLE k.sqrt, k := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          exact Nat.pow_log_le_self p (by omega)
      _ = k ^ (Nat.primesLE k.sqrt).card := by rw [Finset.prod_const]
      _ ≤ k ^ k.sqrt := Nat.pow_le_pow_right hk hcard
  have hcast : (smallPrimePowProd k : ℝ) ≤ ((k ^ k.sqrt : ℕ) : ℝ) := by exact_mod_cast hprod_le
  simpa [Real.rpow_natCast] using hcast

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ)
      = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_le

private lemma log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma log_le_four_rpow_fourth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma log_le_two_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma eventually_midPrimeProd_growth {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      4 ≤ k ∧ C ≤ k ∧
      (smallPrimePowProd k : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε ∧
      10 ≤ (midPrimeProd k : ℝ) ^ ε ∧
      2 * (k : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε) ∧
      3 * (k : ℝ) * (midPrimeProd k : ℝ) ^ (-ε) ≤ Real.log 2 := by
  have hcard_lower :
      ∀ᶠ k : ℕ in atTop,
        (1 / 8 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) ≤ ((midPrimes k).card : ℝ) := by
    filter_upwards [eventually_ge_atTop 16,
      (tendsto_card_primes_Ioc_mul_div (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4)).eventually
        (eventually_gt_nhds (by norm_num : (1 / 8 : ℝ) < 3 / 4 - 1 / 2))] with k hk hPNT
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hdiv_pos : 0 < (k : ℝ) / Real.log (k : ℝ) := div_pos hk_pos hlog_pos
    have hfloor_le : ⌊(3 / 4 : ℝ) * (k : ℝ)⌋₊ ≤ k - 1 := by
      by_contra hlt
      push Not at hlt
      have h1 : (k : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) :=
        (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ))).mp (by omega)
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsub :
        (Finset.Ioc ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * (k : ℝ)⌋₊).filter Nat.Prime ⊆
          midPrimes k := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      rw [mem_midPrimes]
      have hk_half_le : k / 2 ≤ ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity)]
        have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
        linarith
      have hsqrt_lt_half : k.sqrt < k / 2 := by
        rw [Nat.sqrt_lt]
        have hhalf : 8 ≤ k / 2 := by omega
        have hk2 : k ≤ 2 * (k / 2) + 1 := by omega
        nlinarith
      have hp_hi := hp.1.2
      exact ⟨hsqrt_lt_half.trans (hk_half_le.trans_lt hp.1.1),
        by have := hp_hi.trans hfloor_le; omega, hp.2⟩
    have hgt := (lt_div_iff₀ hdiv_pos).mp hPNT
    have hcast :
        (((Finset.Ioc ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * (k : ℝ)⌋₊).filter Nat.Prime).card :
          ℝ) ≤ ((midPrimes k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hlog_poly :
      ∀ᶠ k : ℕ in atTop,
        (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤
          ε * (1 / 8 : ℝ) * Real.log 2 * (k : ℝ) := by
    have htend :
        Tendsto (fun k : ℕ ↦ 64 * (k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 (64 * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 64
    rw [mul_zero] at htend
    have hconst_pos : 0 < ε * (1 / 8 : ℝ) * Real.log 2 :=
      mul_pos (mul_pos hε (by norm_num)) (Real.log_pos (by norm_num))
    filter_upwards [eventually_ge_atTop 4,
      htend.eventually (eventually_lt_nhds hconst_pos)] with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := log_le_eight_rpow_eighth hk_pos
      calc (Real.log (k : ℝ)) ^ 2
          ≤ (8 * (k : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn h1 2
        _ = 64 * ((k : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 64 * (k : ℝ) ^ ((1 / 8 : ℝ) * (2 : ℝ)) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hk_pos.le]
        _ = 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by norm_num
    calc (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2
        ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (64 * (k : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 64 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 64 * (k : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) := by rw [← Real.rpow_add hk_pos]
      _ = (64 * (k : ℝ) ^ (-(1 / 4 : ℝ))) * (k : ℝ) := by
          conv_rhs => arg 2; rw [← Real.rpow_one (k : ℝ)]
          rw [mul_assoc, ← Real.rpow_add hk_pos]
          ring_nf
      _ ≤ (ε * (1 / 8 : ℝ) * Real.log 2) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hlt.le hk_pos.le
  have hlog_linear :
      ∀ᶠ k : ℕ in atTop,
        Real.log (10 : ℝ) + Real.log (3 * (k : ℝ) / Real.log 2 + 1) ≤
          ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
    have htend :
        Tendsto (fun k : ℕ ↦ 32 * (k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 (32 * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 32
    rw [mul_zero] at htend
    have hconst_pos : 0 < ε * (1 / 8 : ℝ) * Real.log 2 :=
      mul_pos (mul_pos hε (by norm_num)) (Real.log_pos (by norm_num))
    filter_upwards [eventually_ge_atTop 16,
      htend.eventually (eventually_lt_nhds hconst_pos)] with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have h3k_le_7k : 3 * (k : ℝ) / Real.log 2 + 1 ≤ 7 * (k : ℝ) := by
      have hdiv : 3 * (k : ℝ) / Real.log 2 ≤ 3 * (k : ℝ) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) one_half_le_log_two
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_sum : Real.log (10 : ℝ) + Real.log (3 * (k : ℝ) / Real.log 2 + 1) ≤
        16 * (k : ℝ) ^ (1 / 4 : ℝ) := by
      have hlog_le : Real.log (3 * (k : ℝ) / Real.log 2 + 1) ≤ Real.log (7 * (k : ℝ)) :=
        Real.log_le_log (by positivity) h3k_le_7k
      calc Real.log (10 : ℝ) + Real.log (3 * (k : ℝ) / Real.log 2 + 1)
          ≤ Real.log (10 : ℝ) + Real.log (7 * (k : ℝ)) := by linarith
        _ = Real.log (10 * (7 * (k : ℝ))) := (Real.log_mul (by norm_num) (by positivity)).symm
        _ = Real.log (70 * (k : ℝ)) := by ring_nf
        _ ≤ 4 * (70 * (k : ℝ)) ^ (1 / 4 : ℝ) := log_le_four_rpow_fourth (by positivity)
        _ ≤ 4 * (256 * (k : ℝ)) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by norm_num)
        _ = 4 * ((4 : ℝ) ^ (4 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) := by norm_num
        _ = 4 * (((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hk_pos.le]
        _ = 16 * (k : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            ring_nf
    have hdiv_ge : (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) := by
      have h1 : (k : ℝ) / (2 * (k : ℝ) ^ (1 / 2 : ℝ)) ≤ (k : ℝ) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le hlogk_pos (log_le_two_rpow_half hk_pos)
      have h2 : (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) / (2 * (k : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        calc (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * (2 * (k : ℝ) ^ (1 / 2 : ℝ))
            = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by ring
          _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      linarith
    calc Real.log (10 : ℝ) + Real.log (3 * (k : ℝ) / Real.log 2 + 1)
        ≤ 16 * (k : ℝ) ^ (1 / 4 : ℝ) := hlog_sum
      _ = (32 * (k : ℝ) ^ (-(1 / 4 : ℝ))) * ((1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
          have : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          nlinarith
      _ ≤ (ε * (1 / 8 : ℝ) * Real.log 2) * ((k : ℝ) / Real.log (k : ℝ)) :=
          mul_le_mul hlt.le hdiv_ge (by positivity) hconst_pos.le
  filter_upwards [eventually_ge_atTop (max 16 C), hcard_lower, hlog_poly, hlog_linear] with
    k hk hcard hpoly hlin
  have hk16 : 16 ≤ k := (le_max_left 16 C).trans hk
  have hCk : C ≤ k := (le_max_right 16 C).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0_ge_pow : (2 : ℝ) ^ ((midPrimes k).card : ℝ) ≤ (midPrimeProd k : ℝ) := by
    have hnat : 2 ^ (midPrimes k).card ≤ midPrimeProd k := by
      calc 2 ^ (midPrimes k).card
          = ∏ _ ∈ midPrimes k, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ midPrimes k, p := by
            refine Finset.prod_le_prod fun p hp ↦ ?_
            exact (mem_midPrimes.mp hp).2.2.two_le
        _ = midPrimeProd k := rfl
    have hcast : ((2 ^ (midPrimes k).card : ℕ) : ℝ) ≤ (midPrimeProd k : ℝ) := by
      exact_mod_cast hnat
    simpa [Real.rpow_natCast] using hcast
  have hM0_eps_ge :
      Real.exp (ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ))) ≤
        (midPrimeProd k : ℝ) ^ ε := by
    have h2_rpow : (2 : ℝ) ^ (ε * ((midPrimes k).card : ℝ)) ≤ (midPrimeProd k : ℝ) ^ ε := by
      calc (2 : ℝ) ^ (ε * ((midPrimes k).card : ℝ))
          = ((2 : ℝ) ^ ((midPrimes k).card : ℝ)) ^ ε := by
            rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ ≤ (midPrimeProd k : ℝ) ^ ε :=
            Real.rpow_le_rpow (by positivity) hM0_ge_pow hε.le
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2_rpow
    refine (Real.exp_le_exp.mpr ?_).trans h2_rpow
    have hmul : ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ)) =
        Real.log 2 * (ε * ((1 / 8 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)))) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hε.le) hlog2_pos.le
  have h10_bound : 10 ≤ (midPrimeProd k : ℝ) ^ ε := by
    have hlog10_le : Real.log 10 ≤ ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
      have harg : 0 ≤ 3 * (k : ℝ) / Real.log 2 := by positivity
      have hnonneg : 0 ≤ Real.log (3 * (k : ℝ) / Real.log 2 + 1) :=
        Real.log_nonneg (by linarith)
      linarith
    calc (10 : ℝ)
        = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ))) :=
          Real.exp_le_exp.mpr hlog10_le
      _ ≤ (midPrimeProd k : ℝ) ^ ε := hM0_eps_ge
  have h3k_eps_bound : 3 * (k : ℝ) / Real.log 2 + 1 ≤ (midPrimeProd k : ℝ) ^ ε := by
    have hnonneg : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    calc 3 * (k : ℝ) / Real.log 2 + 1
        = Real.exp (Real.log (3 * (k : ℝ) / Real.log 2 + 1)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ (midPrimeProd k : ℝ) ^ ε := hM0_eps_ge
  refine ⟨by omega, hCk, ?_, h10_bound, ?_, ?_⟩
  · -- smallPrimePowProd k ≤ (midPrimeProd k) ^ ε
    have hsqrt_le : (k.sqrt : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (k.sqrt : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) := by
        have hnat : k.sqrt ^ 2 ≤ k := by rw [pow_two]; exact Nat.sqrt_le k
        have hcast : ((k.sqrt ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
        simpa [Real.rpow_two] using hcast
      calc (k.sqrt : ℝ)
          = ((k.sqrt : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    have hlog_bound : (k.sqrt : ℝ) * Real.log (k : ℝ) ≤
        ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
      calc ((k.sqrt : ℝ) * Real.log (k : ℝ)) * Real.log (k : ℝ)
          = (k.sqrt : ℝ) * (Real.log (k : ℝ)) ^ 2 := by ring
        _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
        _ ≤ ε * (1 / 8 : ℝ) * Real.log 2 * (k : ℝ) := hpoly
    calc (smallPrimePowProd k : ℝ)
        ≤ (k : ℝ) ^ (k.sqrt : ℝ) := smallPrimePowProd_le_rpow (by omega)
      _ = Real.exp (Real.log (k : ℝ) * (k.sqrt : ℝ)) := Real.rpow_def_of_pos hk_pos _
      _ ≤ Real.exp (ε * (1 / 8 : ℝ) * Real.log 2 * ((k : ℝ) / Real.log (k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log (k : ℝ)) (k.sqrt : ℝ)])
      _ ≤ (midPrimeProd k : ℝ) ^ ε := hM0_eps_ge
  · -- 2 * k ≤ (midPrimeProd k) ^ (2 * ε)
    have h2k_le : 2 * (k : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε := by
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hdiv : 2 * (k : ℝ) ≤ 3 * (k : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        nlinarith [hk_pos]
      linarith
    have hM0_pos : (0 : ℝ) < (midPrimeProd k : ℝ) := Nat.cast_pos.mpr (midPrimeProd_pos k)
    have h1_le_eps : (1 : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε := by linarith [h10_bound]
    calc 2 * (k : ℝ)
        ≤ (midPrimeProd k : ℝ) ^ ε := h2k_le
      _ ≤ (midPrimeProd k : ℝ) ^ ε * (midPrimeProd k : ℝ) ^ ε :=
          le_mul_of_one_le_right (by positivity) h1_le_eps
      _ = (midPrimeProd k : ℝ) ^ (2 * ε) := by
          rw [← Real.rpow_add hM0_pos]; ring_nf
  · -- 3 * k * (midPrimeProd k) ^ (-ε) ≤ Real.log 2
    have hM0_pos : (0 : ℝ) < (midPrimeProd k : ℝ) := Nat.cast_pos.mpr (midPrimeProd_pos k)
    have h3k_le : 3 * (k : ℝ) ≤ Real.log 2 * (midPrimeProd k : ℝ) ^ ε := by
      have hdiv := (div_le_iff₀ hlog2_pos).mp (by linarith : 3 * (k : ℝ) / Real.log 2 ≤
        (midPrimeProd k : ℝ) ^ ε)
      rw [mul_comm ((midPrimeProd k : ℝ) ^ ε) (Real.log 2)] at hdiv
      exact hdiv
    rw [Real.rpow_neg hM0_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hM0_pos _)]
    linarith

/-! ### Conditional Implication: Question 3 $\Rightarrow$ Conjecture 2 -/

private lemma consecLcm_lt_of_sieve_ineq {k C x y : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hexp_gap : 1 - 5 * ε = 3 * (C : ℝ) * ε + ε)
    (hCk : C ≤ k)
    (hx_gt_M0 : (midPrimeProd k : ℝ) ^ (2 * ε) < (x : ℝ))
    (hx_le_M0 : (x : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε) + (midPrimeProd k : ℝ) ^ ε + 3)
    (hy_lo : x + ⌈(midPrimeProd k : ℝ) ^ ε⌉₊ < y)
    (hy_hi : y ≤ x + 2 * ⌈(midPrimeProd k : ℝ) ^ ε⌉₊)
    (hm_le_M0 : (smallPrimePowProd k : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε)
    (h10_le_M0 : 10 ≤ (midPrimeProd k : ℝ) ^ ε)
    (h2k_le_M0 : 2 * (k : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε))
    (h3k_le_log2 : 3 * (k : ℝ) * (midPrimeProd k : ℝ) ^ (-ε) ≤ Real.log 2)
    {G B : Finset ℕ} (hpart : G ∪ B = midPrimes k) (hdisj : Disjoint G B)
    (hpB_le : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε))
    (hval :
      (∏ p ∈ G, p) * consecLcm y (k + C) * (∏ i ∈ Finset.range k, (x + i)) ≤
        smallPrimePowProd k * (∏ p ∈ B, p) * consecLcm x k *
          (∏ i ∈ Finset.range (k + C), (y + i))) :
    x + k < y ∧ consecLcm y (k + C) < consecLcm x k := by
  let M₀ : ℝ := (midPrimeProd k : ℝ)
  let L : ℕ := ⌈M₀ ^ ε⌉₊
  have hM0_pos : 0 < M₀ := Nat.cast_pos.mpr (midPrimeProd_pos k)
  have hM0_eps_pos : 0 < M₀ ^ ε := Real.rpow_pos_of_pos hM0_pos _
  have hM0_ge_one : 1 ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ M₀ ^ ε := by linarith [h10_le_M0]
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_one hM0_pos.le hlt hε0
    linarith
  have hM0_eps_le_2eps : M₀ ^ ε ≤ M₀ ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hM0_ge_one (by linarith)
  have hL_le : (L : ℝ) ≤ M₀ ^ ε + 1 := (Nat.ceil_lt_add_one hM0_eps_pos.le).le
  have hL_ge : M₀ ^ ε ≤ (L : ℝ) := Nat.le_ceil _
  have hy_sub_x_le : (y : ℝ) - (x : ℝ) ≤ 3 * M₀ ^ ε := by
    have h1 : (y : ℝ) ≤ (x : ℝ) + 2 * (L : ℝ) := by exact_mod_cast hy_hi
    linarith [h10_le_M0]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    linarith [hx_gt_M0, Real.rpow_pos_of_pos hM0_pos (2 * ε)]
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have hxy_nat : x ≤ y := by omega
    have hxy : (x : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hxy_nat
    linarith
  have hy_div_x_pow_le_two : ((y : ℝ) / (x : ℝ)) ^ k ≤ 2 := by
    have hratio : (y : ℝ) / (x : ℝ) ≤ 1 + 3 * M₀ ^ (-ε) := by
      have h1 : (y : ℝ) / (x : ℝ) = 1 + ((y : ℝ) - (x : ℝ)) / (x : ℝ) := by
        field_simp [hx_pos.ne']
        ring
      have hdiv : ((y : ℝ) - (x : ℝ)) / (x : ℝ) ≤ (3 * M₀ ^ ε) / (M₀ ^ (2 * ε)) :=
        div_le_div₀ (by positivity) hy_sub_x_le (Real.rpow_pos_of_pos hM0_pos _) hx_gt_M0.le
      have hrpow_simpl : (3 * M₀ ^ ε) / (M₀ ^ (2 * ε)) = 3 * M₀ ^ (-ε) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hM0_pos.le, mul_assoc, ← Real.rpow_add hM0_pos]
        ring_nf
      linarith
    have hexp1 : (y : ℝ) / (x : ℝ) ≤ Real.exp (3 * M₀ ^ (-ε)) :=
      hratio.trans (by linarith [Real.add_one_le_exp (3 * M₀ ^ (-ε))])
    calc ((y : ℝ) / (x : ℝ)) ^ k
        ≤ (Real.exp (3 * M₀ ^ (-ε))) ^ k := pow_le_pow_left₀ (by positivity) hexp1 k
      _ = Real.exp ((k : ℝ) * (3 * M₀ ^ (-ε))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [h3k_le_log2])
      _ = 2 := Real.exp_log (by norm_num)
  have hy_plus_pow_le : ((y : ℝ) + (k : ℝ) + (C : ℝ)) ^ C ≤ M₀ ^ (3 * (C : ℝ) * ε) := by
    have hsum_le : (y : ℝ) + (k : ℝ) + (C : ℝ) ≤ 10 * M₀ ^ (2 * ε) := by
      have hCk_r : (C : ℝ) ≤ (k : ℝ) := by exact_mod_cast hCk
      have hy_le : (y : ℝ) ≤ (x : ℝ) + 3 * M₀ ^ ε := by linarith [hy_sub_x_le]
      linarith [h10_le_M0, h2k_le_M0, hx_le_M0]
    have h10_M0_le : 10 * M₀ ^ (2 * ε) ≤ M₀ ^ (3 * ε) := by
      calc 10 * M₀ ^ (2 * ε)
          ≤ M₀ ^ ε * M₀ ^ (2 * ε) := mul_le_mul_of_nonneg_right h10_le_M0 (by positivity)
        _ = M₀ ^ (3 * ε) := by rw [← Real.rpow_add hM0_pos]; ring_nf
    calc ((y : ℝ) + (k : ℝ) + (C : ℝ)) ^ C
        ≤ (M₀ ^ (3 * ε)) ^ C := pow_le_pow_left₀ (by positivity) (hsum_le.trans h10_M0_le) C
      _ = (M₀ ^ (3 * ε)) ^ (C : ℝ) := (Real.rpow_natCast _ C).symm
      _ = M₀ ^ (3 * (C : ℝ) * ε) := by rw [← Real.rpow_mul hM0_pos.le]; ring_nf
  have hprod_ratio :
      ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) ≤
        2 * M₀ ^ (3 * (C : ℝ) * ε) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := by
    have hsplit :
        (∏ i ∈ Finset.range (k + C), (y + i)) =
          (∏ i ∈ Finset.range k, (y + i)) * (∏ j ∈ Finset.range C, (y + k + j)) := by
      rw [Finset.prod_range_add]
      refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
      ring
    have htail_le :
        ((∏ j ∈ Finset.range C, (y + k + j) : ℕ) : ℝ) ≤ ((y : ℝ) + (k : ℝ) + (C : ℝ)) ^ C := by
      have hnat : ∏ j ∈ Finset.range C, (y + k + j) ≤ (y + k + C) ^ C := by
        calc ∏ j ∈ Finset.range C, (y + k + j)
            ≤ ∏ _ ∈ Finset.range C, (y + k + C) := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              omega
          _ = (y + k + C) ^ C := by rw [Finset.prod_const, Finset.card_range]
      have hcast : ((∏ j ∈ Finset.range C, (y + k + j) : ℕ) : ℝ) ≤ (((y + k + C) ^ C : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    have hhead_le :
        ((∏ i ∈ Finset.range k, (y + i) : ℕ) : ℝ) ≤
          ((y : ℝ) / (x : ℝ)) ^ k * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := by
      have hnat_head :
          x ^ k * (∏ i ∈ Finset.range k, (y + i)) ≤
            y ^ k * (∏ i ∈ Finset.range k, (x + i)) := by
        calc x ^ k * (∏ i ∈ Finset.range k, (y + i))
            = (∏ _ ∈ Finset.range k, x) * (∏ i ∈ Finset.range k, (y + i)) := by
                rw [Finset.prod_const, Finset.card_range]
          _ = ∏ i ∈ Finset.range k, x * (y + i) := (Finset.prod_mul_distrib).symm
          _ ≤ ∏ i ∈ Finset.range k, y * (x + i) := by
                refine Finset.prod_le_prod fun i _ ↦ ?_
                have hxy : x ≤ y := by omega
                nlinarith
          _ = (∏ _ ∈ Finset.range k, y) * (∏ i ∈ Finset.range k, (x + i)) :=
                Finset.prod_mul_distrib
          _ = y ^ k * (∏ i ∈ Finset.range k, (x + i)) := by
                rw [Finset.prod_const, Finset.card_range]
      have hcast_head :
          (x : ℝ) ^ k * ((∏ i ∈ Finset.range k, (y + i) : ℕ) : ℝ) ≤
            (y : ℝ) ^ k * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := by
        exact_mod_cast hnat_head
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hx_pos k)]
      linarith
    rw [hsplit, Nat.cast_mul]
    have hpx_nn : (0 : ℝ) ≤ ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((∏ i ∈ Finset.range k, (y + i) : ℕ) : ℝ) * ((∏ j ∈ Finset.range C, (y + k + j) : ℕ) : ℝ)
        ≤ (((y : ℝ) / (x : ℝ)) ^ k * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) *
            ((y : ℝ) + (k : ℝ) + (C : ℝ)) ^ C :=
          mul_le_mul hhead_le htail_le (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) * M₀ ^ (3 * (C : ℝ) * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hy_div_x_pow_le_two hpx_nn)
            hy_plus_pow_le (by positivity) (by positivity)
      _ = 2 * M₀ ^ (3 * (C : ℝ) * ε) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := by ring
  have hM0_factor : ((∏ p ∈ G, p : ℕ) : ℝ) * ((∏ p ∈ B, p : ℕ) : ℝ) = M₀ := by
    have hnat : (∏ p ∈ G, p) * (∏ p ∈ B, p) = midPrimeProd k := by
      rw [← Finset.prod_union hdisj, hpart]
      rfl
    change ((∏ p ∈ G, p : ℕ) : ℝ) * ((∏ p ∈ B, p : ℕ) : ℝ) = (midPrimeProd k : ℝ)
    exact_mod_cast hnat
  have hpB_pos : (0 : ℝ) < ((∏ p ∈ B, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦
      (mem_midPrimes.mp (hpart ▸ Finset.mem_union_right _ hp)).2.2.pos)
  have hGB_ineq :
      M₀ ^ (1 - 5 * ε) * (((∏ p ∈ B, p : ℕ) : ℝ) * (smallPrimePowProd k : ℝ)) ≤
        ((∏ p ∈ G, p : ℕ) : ℝ) := by
    have hG_eq : ((∏ p ∈ G, p : ℕ) : ℝ) = M₀ / ((∏ p ∈ B, p : ℕ) : ℝ) := by
      rw [eq_div_iff hpB_pos.ne', hM0_factor]
    rw [hG_eq]
    calc M₀ ^ (1 - 5 * ε) * (((∏ p ∈ B, p : ℕ) : ℝ) * (smallPrimePowProd k : ℝ))
        ≤ M₀ ^ (1 - 5 * ε) * (M₀ ^ (2 * ε) * M₀ ^ ε) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpB_le hm_le_M0 (Nat.cast_nonneg _) (by positivity))
            (by positivity)
      _ = M₀ ^ (1 - 2 * ε) := by
          rw [← Real.rpow_add hM0_pos, ← Real.rpow_add hM0_pos]
          ring_nf
      _ = M₀ / M₀ ^ (2 * ε) := by
          conv_rhs => arg 1; rw [← Real.rpow_one M₀]
          rw [← Real.rpow_sub hM0_pos]
      _ ≤ M₀ / ((∏ p ∈ B, p : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hM0_pos.le hpB_pos hpB_le
  have hval_real :
      ((∏ p ∈ G, p : ℕ) : ℝ) * (consecLcm y (k + C) : ℝ) *
        ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) ≤
      (smallPrimePowProd k : ℝ) * ((∏ p ∈ B, p : ℕ) : ℝ) * (consecLcm x k : ℝ) *
        ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) := by
    have hcast :
        (((∏ p ∈ G, p) * consecLcm y (k + C) * (∏ i ∈ Finset.range k, (x + i)) : ℕ) : ℝ) ≤
          ((smallPrimePowProd k * (∏ p ∈ B, p) * consecLcm x k *
            (∏ i ∈ Finset.range (k + C), (y + i)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hval
    simpa [Nat.cast_mul] using hcast
  have hx_pos_nat : 0 < x := by exact_mod_cast hx_pos
  have hy_pos_nat : 0 < y := by exact_mod_cast hy_pos
  have hpx_pos : (0 : ℝ) < ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ by omega)
  have hpy_pos : (0 : ℝ) < ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ by omega)
  have hly_pos : (0 : ℝ) < (consecLcm y (k + C) : ℝ) :=
    Nat.cast_pos.mpr (consecLcm_pos (by omega))
  have hstrict_coeff : 2 * M₀ ^ (3 * (C : ℝ) * ε) < M₀ ^ (1 - 5 * ε) := by
    rw [hexp_gap, Real.rpow_add hM0_pos, mul_comm (M₀ ^ (3 * (C : ℝ) * ε)) (M₀ ^ ε)]
    exact mul_lt_mul_of_pos_right (by linarith [h10_le_M0])
      (Real.rpow_pos_of_pos hM0_pos _)
  have hfinal :
      (consecLcm y (k + C) : ℝ) * ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) <
        (consecLcm x k : ℝ) * ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) := by
    calc (consecLcm y (k + C) : ℝ) * ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ)
        ≤ (consecLcm y (k + C) : ℝ) *
            (2 * M₀ ^ (3 * (C : ℝ) * ε) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ratio hly_pos.le
      _ < (consecLcm y (k + C) : ℝ) *
            (M₀ ^ (1 - 5 * ε) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hstrict_coeff hpx_pos) hly_pos
      _ = (M₀ ^ (1 - 5 * ε)) * (consecLcm y (k + C) : ℝ) *
            ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) := by ring
      _ ≤ (consecLcm x k : ℝ) * ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ) := by
          have h1 :
              (M₀ ^ (1 - 5 * ε) * (((∏ p ∈ B, p : ℕ) : ℝ) * (smallPrimePowProd k : ℝ))) *
                ((consecLcm y (k + C) : ℝ) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) ≤
              ((∏ p ∈ G, p : ℕ) : ℝ) *
                ((consecLcm y (k + C) : ℝ) * ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hGB_ineq (by positivity)
          have h2 :
              ((∏ p ∈ G, p : ℕ) : ℝ) * (consecLcm y (k + C) : ℝ) *
                ((∏ i ∈ Finset.range k, (x + i) : ℕ) : ℝ) ≤
              (((∏ p ∈ B, p : ℕ) : ℝ) * (smallPrimePowProd k : ℝ)) *
                ((consecLcm x k : ℝ) * ((∏ i ∈ Finset.range (k + C), (y + i) : ℕ) : ℝ)) := by
            linarith [hval_real]
          have hm_pos : (0 : ℝ) < (smallPrimePowProd k : ℝ) :=
            Nat.cast_pos.mpr (smallPrimePowProd_pos k)
          have hB_m_pos : 0 < ((∏ p ∈ B, p : ℕ) : ℝ) * (smallPrimePowProd k : ℝ) :=
            mul_pos hpB_pos hm_pos
          nlinarith
  have hly_lt_lx : (consecLcm y (k + C) : ℝ) < (consecLcm x k : ℝ) :=
    lt_of_mul_lt_mul_right hfinal hpy_pos.le
  have hly_lt_lx_nat : consecLcm y (k + C) < consecLcm x k := by exact_mod_cast hly_lt_lx
  have hxk_lt_y : x + k < y := by
    have h3k_le_M0 : 3 * (k : ℝ) ≤ M₀ ^ ε := by
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h1 : 3 * (k : ℝ) ≤ Real.log 2 * M₀ ^ ε := by
        have h := (mul_inv_le_iff₀ hM0_eps_pos).mp
          (by rw [← Real.rpow_neg hM0_pos.le]; exact h3k_le_log2 :
            3 * (k : ℝ) * (M₀ ^ ε)⁻¹ ≤ Real.log 2)
        linarith
      have h2 : Real.log 2 * M₀ ^ ε ≤ 1 * M₀ ^ ε :=
        mul_le_mul_of_nonneg_right hlog2_le_one hM0_eps_pos.le
      linarith
    have hk_lt_L : k < L := by
      have hk_nn_r : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_r : (k : ℝ) < (L : ℝ) := by linarith [h3k_le_M0, hL_ge, hk_nn_r, hM0_eps_pos]
      exact_mod_cast hk_r
    have hy_lo' : x + L < y := hy_lo
    exact (Nat.add_lt_add_left hk_lt_L x).trans hy_lo'
  exact ⟨hxk_lt_y, hly_lt_lx_nat⟩

/-- Subsection 2.1 (`\label{subsec:reduction_to_sieveQ}`, lines 246–284): a positive answer to
Question 3 (`SieveStyleCrtDensityQuestion`) implies Conjecture 2
(`StrongerConsecutiveLcmConjecture`). -/
theorem strongerConsecutiveLcmConjecture_of_sieveStyleCrtDensityQuestion
    (hQ : SieveStyleCrtDensityQuestion) :
    StrongerConsecutiveLcmConjecture := by
  intro C hC
  let ε : ℝ := 1 / (3 * (C : ℝ) + 6)
  have hC_pos : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 9 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨δ, hδ0, hδε, K₀, hK₀⟩ := hQ ε hε0
  have h_all :
      ∀ᶠ K : ℕ in atTop,
        K₀ ≤ K ∧
        (∀ p : ℕ, K.sqrt < p → p.Prime → C + 1 ≤ ⌈(p : ℝ) ^ (1 - δ)⌉₊) ∧
        (∃ k ∈ Finset.Ico K (2 * K),
          (((midPrimes k).filter (fun p : ℕ ↦
              p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊)).card : ℝ) ≤
            ε * ((midPrimes k).card : ℝ)) ∧
        (∀ k ∈ Finset.Ico K (2 * K),
          4 ≤ k ∧ C ≤ k ∧
          (smallPrimePowProd k : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε ∧
          10 ≤ (midPrimeProd k : ℝ) ^ ε ∧
          2 * (k : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε) ∧
          3 * (k : ℝ) * (midPrimeProd k : ℝ) ^ (-ε) ≤ Real.log 2) := by
    have hceil_large :
        ∀ᶠ K : ℕ in atTop,
          ∀ p : ℕ, K.sqrt < p → p.Prime → C + 1 ≤ ⌈(p : ℝ) ^ (1 - δ)⌉₊ := by
      have hexp_pos : 0 < 1 - δ := by linarith
      have htend :
          Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - δ)) atTop atTop :=
        (tendsto_rpow_atTop hexp_pos).comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 4,
        htend.eventually (eventually_gt_atTop ((C + 1 : ℕ) : ℝ))] with K hK hgt p hp_lo hp_prime
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hK_lt_p2 : K < p ^ 2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hp_lo
      have hK_sqrt_le_p : (K : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) := by
        have h1 : (K : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
          have hcast : (K : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hK_lt_p2.le
          simpa [Real.rpow_two] using hcast
        calc (K : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hK_pos.le h1 (by norm_num)
          _ = (p : ℝ) ^ ((2 : ℝ) * (1 / 2 : ℝ)) :=
              (Real.rpow_mul hp_pos.le 2 (1 / 2)).symm
          _ = (p : ℝ) := by norm_num
      have hp_rpow : ((C + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 - δ) :=
        hgt.le.trans (Real.rpow_le_rpow (by positivity) hK_sqrt_le_p hexp_pos.le)
      have hceil_r : ((C + 1 : ℕ) : ℝ) ≤ (⌈(p : ℝ) ^ (1 - δ)⌉₊ : ℝ) :=
        hp_rpow.trans (Nat.le_ceil _)
      exact_mod_cast hceil_r
    have hdyadic_growth :
        ∀ᶠ K : ℕ in atTop,
          ∀ k ∈ Finset.Ico K (2 * K),
            4 ≤ k ∧ C ≤ k ∧
            (smallPrimePowProd k : ℝ) ≤ (midPrimeProd k : ℝ) ^ ε ∧
            10 ≤ (midPrimeProd k : ℝ) ^ ε ∧
            2 * (k : ℝ) ≤ (midPrimeProd k : ℝ) ^ (2 * ε) ∧
            3 * (k : ℝ) * (midPrimeProd k : ℝ) ^ (-ε) ≤ Real.log 2 := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_midPrimeProd_growth hε0 C)
      rw [eventually_atTop]
      exact ⟨N, fun K hK k hk ↦ hN k (hK.trans (Finset.mem_Ico.mp hk).1)⟩
    filter_upwards [eventually_ge_atTop K₀, hceil_large,
      eventually_exists_good_dyadic_k hδ0 hδε (by linarith), hdyadic_growth] with
      K hK₀' hceil hgood hgrow
    exact ⟨hK₀', hceil, hgood, hgrow⟩
  obtain ⟨K, hK₀_le, hceil_p, ⟨k, hk_Ico, hbad_frac⟩, hgrow_all⟩ := h_all.exists
  rw [Finset.mem_Ico] at hk_Ico
  obtain ⟨hk4, hCk, hm_le_M0, h10_le_M0, h2k_le_M0, h3k_le_log2⟩ :=
    hgrow_all k (Finset.mem_Ico.mpr hk_Ico)
  let M₀ : ℝ := (midPrimeProd k : ℝ)
  have hM0_pos : 0 < M₀ := Nat.cast_pos.mpr (midPrimeProd_pos k)
  let B : Finset ℕ := (midPrimes k).filter
    (fun p : ℕ ↦ p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊)
  let G : Finset ℕ := midPrimes k \ B
  have hpart : G ∪ B = midPrimes k := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  have hdisj : Disjoint G B := Finset.sdiff_disjoint
  have hpB_le : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ M₀ ^ (2 * ε) := by
    have hprod_le_k : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ (k : ℝ) ^ (B.card : ℝ) := by
      have hnat : ∏ p ∈ B, p ≤ k ^ B.card := by
        calc ∏ p ∈ B, p
            ≤ ∏ _ ∈ B, k := by
              refine Finset.prod_le_prod fun p hp ↦ ?_
              have hmem := mem_midPrimes.mp ((Finset.filter_subset _ _) hp)
              exact hmem.2.1.le
          _ = k ^ B.card := by rw [Finset.prod_const]
      have hcast : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ ((k ^ B.card : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Real.rpow_natCast] using hcast
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
    calc ((∏ p ∈ B, p : ℕ) : ℝ)
        ≤ (k : ℝ) ^ (B.card : ℝ) := hprod_le_k
      _ ≤ (k : ℝ) ^ (ε * ((midPrimes k).card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge_one hbad_frac
      _ = ((k : ℝ) ^ ((midPrimes k).card : ℝ)) ^ ε := by
          rw [mul_comm, Real.rpow_mul (by positivity)]
      _ ≤ (M₀ ^ (2 : ℝ)) ^ ε :=
          Real.rpow_le_rpow (by positivity) k_pow_card_midPrimes_le_sq hε0.le
      _ = M₀ ^ (2 * ε) := by
          rw [← Real.rpow_mul hM0_pos.le]
  let L : ℕ := ⌈M₀ ^ ε⌉₊
  let X₀ : ℕ := ⌈M₀ ^ (2 * ε)⌉₊ + 1
  obtain ⟨zx, hzx_mem, hzx_sieve⟩ := hK₀ k (hK₀_le.trans hk_Ico.1) (X₀ : ℤ)
  rw [Finset.mem_Ico] at hzx_mem
  have hzx_nn : 0 ≤ zx := by
    have h0 : (0 : ℤ) ≤ (X₀ : ℤ) := Int.natCast_nonneg _
    linarith [hzx_mem.1]
  let x : ℕ := zx.toNat
  have hx_eq : (x : ℤ) = zx := Int.toNat_of_nonneg hzx_nn
  rw [← hx_eq] at hzx_mem hzx_sieve
  have hx_lo : X₀ ≤ x := Int.ofNat_le.mp hzx_mem.1
  have hx_hi : x < X₀ + L := Int.ofNat_lt.mp hzx_mem.2
  have hx_sieve : ∀ p ∈ midPrimes k, x % p ∈ sieveInterval p δ := by
    intro p hp
    have h := hzx_sieve p hp
    dsimp only [Int.natMod] at h
    rw [← Int.natCast_emod, Int.toNat_natCast] at h
    exact h
  obtain ⟨zy, hzy_mem, hzy_sieve⟩ :=
    hK₀ k (hK₀_le.trans hk_Ico.1) (-((x + 2 * L : ℕ) : ℤ))
  rw [Finset.mem_Ico] at hzy_mem
  have hzy_neg_pos : 1 ≤ (-zy).toNat := by
    have h1 : ((x + L : ℕ) : ℤ) < -zy := by
      have hL_eq : (⌈M₀ ^ ε⌉₊ : ℤ) = (L : ℤ) := rfl
      push_cast at hzy_mem ⊢
      linarith [hzy_mem.2]
    have h2 : (1 : ℤ) ≤ -zy := by
      have : (1 : ℤ) ≤ ((x + L : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ x + L)
      linarith
    exact Int.le_toNat (by omega) |>.mpr h2
  let y : ℕ := (-zy).toNat
  have hy_eq : (y : ℤ) = -zy := Int.toNat_of_nonneg (by omega)
  have hzy_eq : zy = -(y : ℤ) := by linarith
  rw [hzy_eq] at hzy_mem hzy_sieve
  have hy_lo : x + L < y := by
    have h1 : ((x + L : ℕ) : ℤ) < (y : ℤ) := by
      have hL_eq : (⌈M₀ ^ ε⌉₊ : ℤ) = (L : ℤ) := rfl
      push_cast at hzy_mem ⊢
      linarith [hzy_mem.2]
    exact Int.ofNat_lt.mp h1
  have hy_hi : y ≤ x + 2 * L := by
    have h1 : (y : ℤ) ≤ ((x + 2 * L : ℕ) : ℤ) := by
      push_cast at hzy_mem ⊢
      linarith [hzy_mem.1]
    exact Int.ofNat_le.mp h1
  have hG_cond : ∀ p ∈ G, 1 ≤ x % p ∧ x % p ≤ p - k % p ∧ p - (k + C - 1) % p ≤ y % p := by
    intro p hpG
    have hp_mid : p ∈ midPrimes k := (Finset.mem_sdiff.mp hpG).1
    have hp_not_B : p ∉ B := (Finset.mem_sdiff.mp hpG).2
    have hp_info := mem_midPrimes.mp hp_mid
    have hp_prime : p.Prime := hp_info.2.2
    have hnot_bad : ¬(p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ < k % p ∨ k % p < ⌈(p : ℝ) ^ (1 - δ)⌉₊) := by
      intro hbad
      exact hp_not_B (Finset.mem_filter.mpr ⟨hp_mid, hbad⟩)
    push Not at hnot_bad
    have hu_ge : C + 1 ≤ ⌈(p : ℝ) ^ (1 - δ)⌉₊ :=
      hceil_p p ((Nat.sqrt_le_sqrt hk_Ico.1).trans_lt hp_info.1) hp_prime
    have hu_lt_p : ⌈(p : ℝ) ^ (1 - δ)⌉₊ < p :=
      hnot_bad.2.trans_lt (Nat.mod_lt k hp_prime.pos)
    have hx_mem := mem_sieveInterval.mp (hx_sieve p hp_mid)
    have hy_mem := mem_sieveInterval.mp (hzy_sieve p hp_mid)
    have hy_neg_mod : (-(y : ℤ)).natMod p = p - y % p := by
      have heq_mod : ((-(y : ℤ)).natMod p : ℤ) ≡ -(y : ℤ) [ZMOD (p : ℤ)] := by
        dsimp only [Int.natMod]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp_prime.ne_zero))]
        exact Int.mod_modEq _ _
      have hmod1 : ((y % p : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := by
        push_cast
        exact Int.mod_modEq (y : ℤ) (p : ℤ)
      have hsum := heq_mod.add hmod1
      rw [neg_add_cancel] at hsum
      have hsum_dvd : (p : ℤ) ∣ (((-(y : ℤ)).natMod p + y % p : ℕ) : ℤ) := by
        push_cast
        exact Int.modEq_zero_iff_dvd.mp hsum
      obtain ⟨q, hq⟩ := Int.ofNat_dvd.mp hsum_dvd
      have h1 : (-(y : ℤ)).natMod p < p := hy_mem.2.trans_lt hu_lt_p
      have h2 : y % p < p := Nat.mod_lt y hp_prime.pos
      have hq1 : q = 1 := by
        by_contra hne1
        rcases eq_or_ne q 0 with rfl | hq0
        · simp only [mul_zero, Nat.add_eq_zero_iff] at hq
          have := hq.1
          omega
        · have hq_ge2 : 2 ≤ q := by omega
          have hp_pos_nat : 0 < p := hp_prime.pos
          have hy_pos_nat : 1 ≤ (-(y : ℤ)).natMod p := hy_mem.1
          nlinarith
      rw [hq1, mul_one] at hq
      omega
    have hy_ge_u : p - ⌈(p : ℝ) ^ (1 - δ)⌉₊ ≤ y % p := by
      have : y % p ≤ p := (Nat.mod_lt y hp_prime.pos).le
      omega
    have hno_wrap : k % p + (C - 1) < p := by omega
    have hmod_add : (k + C - 1) % p = k % p + (C - 1) := by
      have hrew : k + C - 1 = k + (C - 1) := by omega
      rw [hrew, Nat.add_mod, Nat.mod_eq_of_lt (by omega : C - 1 < p), Nat.mod_eq_of_lt hno_wrap]
    refine ⟨hx_mem.1, ?_, ?_⟩
    · have := hx_mem.2
      have := hnot_bad.1
      omega
    · rw [hmod_add]
      omega
  have hval := prod_consecLcm_sieve_ineq hC hCk (by omega : 0 < x) (by omega : 0 < y)
    hpart hdisj hG_cond
  have hx_gt_M0 : M₀ ^ (2 * ε) < (x : ℝ) := by
    have h1 : M₀ ^ (2 * ε) < (X₀ : ℝ) := by
      have : M₀ ^ (2 * ε) ≤ (⌈M₀ ^ (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [X₀]
      linarith
    have h2 : (X₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_lo
    linarith
  have hx_le_M0 : (x : ℝ) ≤ M₀ ^ (2 * ε) + M₀ ^ ε + 3 := by
    have h1 : (x : ℝ) ≤ (X₀ + L : ℝ) := by exact_mod_cast hx_hi.le
    have h2 : (⌈M₀ ^ (2 * ε)⌉₊ : ℝ) ≤ M₀ ^ (2 * ε) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hM0_pos _).le).le
    have h3 : (L : ℝ) ≤ M₀ ^ ε + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hM0_pos _).le).le
    push_cast [X₀] at h1
    linarith
  have hexp_gap : 1 - 5 * ε = 3 * (C : ℝ) * ε + ε := by
    dsimp only [ε]
    field_simp [show (3 * (C : ℝ) + 6 : ℝ) ≠ 0 by linarith]
    ring
  obtain ⟨hxk_lt_y, hly_lt_lx_nat⟩ :=
    consecLcm_lt_of_sieve_ineq hε0 hexp_gap hCk hx_gt_M0 hx_le_M0 hy_lo hy_hi
      hm_le_M0 h10_le_M0 h2k_le_M0 h3k_le_log2 hpart hdisj hpB_le hval
  exact ⟨k, x, y, by omega, by omega, by omega, hxk_lt_y, hly_lt_lx_nat⟩

end Papers.arxiv_2410_09138
