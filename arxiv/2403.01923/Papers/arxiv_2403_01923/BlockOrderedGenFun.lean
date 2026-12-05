module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01923.MultiBlockPartitions
public import Papers.arxiv_2403_01923.Partitions

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Papers.arxiv_2403_01923.DistinctSolutions

/-!
# Generating Functions and Discrete Fourier Bridges for Block-Ordered Congruences (Section 5)

This module develops the formal power series and restricted-partition discrete Fourier identities
underlying Theorem 3 of `arXiv:2403.01923v1` under standard Lean axioms:

1. Connects antitone tuple exponential sums over `Fin n` to `restrictedPartCount` on `{1, ..., n}`
   (`Finset.Icc 1 n`) and bivariate coefficient extraction (`coeff_Icc_one_prod_inv_one_sub`).
2. Evaluates the single-block antitone exponential sum in closed form via the cyclotomic product
   identity `prod_one_sub_expChar_X` (`sum_antitone_expChar_eq_coeff_powerSeries`).
3. Links the equal-coefficient discrete Fourier transform of `blockOrderedSolutionCount` directly to
   the multi-block formal infinite product `multiBlockPartGenSeries`
   (`sum_blockOrderedSolutionCount_const_dft_eq_coeff_multiBlock`).

## Main declarations

* `Papers.«arxiv-2403.01923».sum_antitone_expChar_eq_coeff_powerSeries`: closed-form evaluation of
  the block antitone exponential sum via formal power series inversion and `prod_one_sub_expChar_X`.
* `Papers.«arxiv-2403.01923».sum_blockOrderedSolutionCount_const_dft_eq_coeff_multiBlock`:
  evaluation of the equal-coefficient discrete Fourier transform of `blockOrderedSolutionCount` via
  `multiBlockPartGenSeries`.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset

/-! ### Power Series Generating Function and Partition Bridge -/

private lemma powerSeries_inv_one_sub_C_mul_X (α : ℂ) :
    (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ)⁻¹ =
      PowerSeries.mk fun r ↦ α ^ r := by
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    simp
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst]
  ext m
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff m
      ((PowerSeries.mk fun r ↦ α ^ r) * (PowerSeries.C α * PowerSeries.X)) =
      if m = 0 then 0 else α ^ m := by
    rw [show (PowerSeries.mk fun r ↦ α ^ r) * (PowerSeries.C α * PowerSeries.X) =
        PowerSeries.C α * ((PowerSeries.X : PowerSeries ℂ) ^ 1 * PowerSeries.mk fun r ↦ α ^ r)
        by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      simp only [ite_eq_left hm1, ite_eq_right hm0, PowerSeries.coeff_mk]
      conv_rhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  rw [hmul]
  split_ifs with hm0
  · subst hm0; simp
  · simp

private lemma powerSeries_inv_one_sub_X_pow {q : ℕ} (hq : 0 < q) :
    (1 - (PowerSeries.X : PowerSeries ℂ) ^ q)⁻¹ =
      PowerSeries.mk fun m ↦ if q ∣ m then (1 : ℂ) else 0 := by
  have hconst : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℂ) ^ q) ≠ 0 := by
    simp [hq.ne']
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst]
  ext m
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  have hmul : PowerSeries.coeff m
      ((PowerSeries.mk fun r ↦ if q ∣ r then (1 : ℂ) else 0) *
        (PowerSeries.X : PowerSeries ℂ) ^ q) =
      if q ≤ m then (if q ∣ (m - q) then (1 : ℂ) else 0) else 0 := by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hqm : q ≤ m
    · simp [hqm]
    · simp [hqm]
  rw [hmul]
  by_cases hqm : q ≤ m
  · rw [ite_eq_left hqm]
    have hdvd_iff : q ∣ m - q ↔ q ∣ m :=
      ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by
        calc m = m - q + q := (Nat.sub_add_cancel hqm).symm
          _ = q * t + q := by rw [ht]
          _ = q * (t + 1) := by ring⟩,
       fun ⟨t, ht⟩ ↦ ⟨t - 1, by
        have ht1 : 1 ≤ t := by nlinarith
        calc m - q = q * t - q * 1 := by rw [ht, mul_one]
          _ = q * (t - 1) := (Nat.mul_sub_left_distrib q t 1).symm⟩⟩
    have hm0 : m ≠ 0 := by omega
    simp only [ite_eq_right hm0, hdvd_iff, sub_self]
  · rw [ite_eq_right hqm, sub_zero]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hndvd : ¬ q ∣ m := fun h ↦ hqm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
      rw [ite_eq_right hm0, ite_eq_right hndvd]

private lemma coeff_pow_inv_one_sub_X_pow {q d k : ℕ} (hq : 0 < q) (hd : 0 < d) :
    PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℂ) ^ q)⁻¹ ^ d) =
      if q ∣ k then
        ((d : ℂ) / ((d + k / q : ℕ) : ℂ)) * (Nat.choose (d + k / q) (k / q) : ℂ)
      else 0 := by
  have hpow : ((1 - (PowerSeries.X : PowerSeries ℂ) ^ q)⁻¹ ^ d) =
      ∏ _i : Fin d, (1 - (PowerSeries.X : PowerSeries ℂ) ^ q)⁻¹ := by
    simp
  rw [hpow, PowerSeries.coeff_prod, powerSeries_inv_one_sub_X_pow hq]
  simp_rw [PowerSeries.coeff_mk]
  have hterm : ∀ u ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
      (∏ i ∈ (Finset.univ : Finset (Fin d)), if q ∣ u i then (1 : ℂ) else 0) =
        if ∀ i : Fin d, q ∣ u i then (1 : ℂ) else 0 := fun u _ ↦ by
    split_ifs with hall
    · exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  rw [Finset.sum_congr rfl hterm]
  by_cases hqk : q ∣ k
  · rw [ite_eq_left hqk]
    set r := k / q
    have hrq : q * r = k := Nat.mul_div_cancel' hqk
    let S := ((Finset.univ : Finset (Fin d)).finsuppAntidiag k).filter
      (fun u ↦ ∀ i : Fin d, q ∣ u i)
    have hfilt_sum : ∑ u ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        (if ∀ i : Fin d, q ∣ u i then (1 : ℂ) else 0) = (S.card : ℂ) := by
      rw [← Finset.sum_filter]
      simp [S]
    rw [hfilt_sum]
    have hcard_S : S.card = Nat.choose (d + r - 1) r := by
      have hchoose_card : #((Finset.univ : Finset (Fin d)).finsuppAntidiag r) =
          Nat.choose (d + r - 1) r := by
        rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
      rw [← hchoose_card]
      refine Finset.card_nbij'
        (fun u ↦ u.mapRange (· / q) (Nat.zero_div q))
        (fun v ↦ v.mapRange (q * ·) (mul_zero q)) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_finsuppAntidiag,
          Finset.subset_univ, and_true] at hu ⊢
        have hsum_div : (∑ i : Fin d, (u.mapRange (· / q) (Nat.zero_div q)) i) * q = k := by
          simp only [Finsupp.mapRange_apply, Finset.sum_mul]
          calc ∑ i : Fin d, u i / q * q = ∑ i : Fin d, u i :=
                Finset.sum_congr rfl fun i _ ↦ Nat.div_mul_cancel (hu.2 i)
            _ = k := hu.1
        rw [← hrq, mul_comm q r] at hsum_div
        exact Nat.eq_of_mul_eq_mul_right hq hsum_div
      · intro v hv
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_finsuppAntidiag,
          Finset.subset_univ, and_true] at hv ⊢
        refine ⟨?_, fun i ↦ ?_⟩
        · calc ∑ i : Fin d, (v.mapRange (q * ·) (mul_zero q)) i
              = ∑ i : Fin d, q * v i := Finset.sum_congr rfl fun i _ ↦ Finsupp.mapRange_apply ..
            _ = q * ∑ i : Fin d, v i := (Finset.mul_sum _ _ _).symm
            _ = k := by rw [hv, hrq]
        · simp only [Finsupp.mapRange_apply]; exact dvd_mul_right q (v i)
      · intro u hu
        simp only [S, Finset.mem_coe, Finset.mem_filter] at hu
        ext i
        simp only [Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (hu.2 i)
      · intro v _
        ext i
        simp only [Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel_left (v i) hq
    rw [hcard_S]
    have hdr_pos : 0 < d + r := Nat.add_pos_left hd r
    have hchoose : Nat.choose (d + r - 1) r * (d + r) = Nat.choose (d + r) r * d := by
      have h := Nat.choose_mul_succ_eq (d + r - 1) r
      have h1 : d + r - 1 + 1 = d + r := Nat.sub_add_cancel hdr_pos
      have h2 : d + r - r = d := Nat.add_sub_cancel d r
      rwa [h1, h2] at h
    have hchooseC : (Nat.choose (d + r - 1) r : ℂ) * ((d + r : ℕ) : ℂ) =
        (Nat.choose (d + r) r : ℂ) * (d : ℂ) := by
      exact_mod_cast hchoose
    have hdr_ne : ((d + r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdr_pos.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hdr_ne, mul_comm (d : ℂ)]
    exact hchooseC
  · rw [ite_eq_right hqk]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at hu
    refine ite_eq_right fun hall ↦ hqk ?_
    rw [← hu.1]
    exact Finset.dvd_sum fun i _ ↦ hall i

private lemma card_finsuppAntidiag_Icc_filter_sum_eq_restrictedPartCount (n k c : ℕ) :
    #{l ∈ (Finset.Icc 1 n).finsuppAntidiag k | ∑ j ∈ Finset.Icc 1 n, j * l j = c} =
      restrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k c := by
  classical
  rw [restrictedPartCount_def, ← Fintype.card_coe, Nat.card_eq_fintype_card]
  let e : ↥({l ∈ (Finset.Icc 1 n).finsuppAntidiag k | ∑ j ∈ Finset.Icc 1 n, j * l j = c}) ≃
      {p : Nat.Partition c //
        p.parts.card = k ∧ ∀ x ∈ p.parts, x ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ)} :=
    { toFun := fun l ↦
        let hl := Finset.mem_filter.mp l.2
        have hmem := Finset.mem_finsuppAntidiag.mp hl.1
        ⟨⟨∑ j ∈ Finset.Icc 1 n, Multiset.replicate (l.1 j) j, by
          intro x hx
          rcases Multiset.mem_sum.mp hx with ⟨j, hj, hxj⟩
          rw [Multiset.mem_replicate] at hxj
          exact hxj.2 ▸ (Finset.mem_Icc.mp hj).1, by
          simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
          simpa only [mul_comm] using hl.2⟩, by
          simp only [Multiset.card_sum, Multiset.card_replicate, hmem.1, true_and]
          intro x hx
          rcases Multiset.mem_sum.mp hx with ⟨j, hj, hxj⟩
          rw [Multiset.mem_replicate] at hxj
          exact hxj.2 ▸ Finset.mem_coe.mpr hj⟩
      invFun := fun p ↦
        ⟨Finsupp.onFinset (Finset.Icc 1 n) (fun j ↦ p.1.parts.count j) (fun j hj ↦ by
          by_contra hjn
          have h0 : p.1.parts.count j = 0 := Multiset.count_eq_zero.mpr fun hmem ↦
            hjn (Finset.mem_coe.mp (p.2.2 j hmem))
          exact hj h0), by
          have hp := p.2
          have hsub : p.1.parts.toFinset ⊆ Finset.Icc 1 n := fun x hx ↦
            Finset.mem_coe.mp (hp.2 x (Multiset.mem_toFinset.mp hx))
          have hcard : ∑ j ∈ Finset.Icc 1 n, p.1.parts.count j = k := by
            calc ∑ j ∈ Finset.Icc 1 n, p.1.parts.count j
                = ∑ x ∈ p.1.parts.toFinset, p.1.parts.count x := by
                  symm
                  exact Finset.sum_subset hsub fun x _ hnx ↦
                    Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnx)
              _ = p.1.parts.card := Multiset.toFinset_sum_count_eq p.1.parts
              _ = k := hp.1
          have hsum_parts : ∑ j ∈ Finset.Icc 1 n, j * p.1.parts.count j = c := by
            calc ∑ j ∈ Finset.Icc 1 n, j * p.1.parts.count j
                = ∑ j ∈ Finset.Icc 1 n, p.1.parts.count j * j :=
                  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
              _ = ∑ x ∈ p.1.parts.toFinset, p.1.parts.count x * x := by
                  symm
                  exact Finset.sum_subset hsub fun x _ hnx ↦ by
                    rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnx), zero_mul]
              _ = p.1.parts.sum := by
                  simpa only [smul_eq_mul] using (Finset.sum_multiset_count p.1.parts).symm
              _ = c := p.1.parts_sum
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp [Finsupp.onFinset_apply, hcard]
          · exact Finsupp.support_onFinset_subset
          · simp only [Finsupp.onFinset_apply]; exact hsum_parts⟩
      left_inv := fun l ↦ Subtype.ext <| Finsupp.ext fun j ↦ by
        have hmem := Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp l.2).1
        dsimp only
        rw [Finsupp.onFinset_apply, Multiset.count_sum']
        by_cases hj : j ∈ Finset.Icc 1 n
        · rw [Finset.sum_eq_single j]
          · simp
          · intro r _ hr; rw [Multiset.count_replicate, ite_eq_right hr]
          · intro h; exact absurd hj h
        · have hj0 : l.1 j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hj (hmem.2 h)
          rw [hj0]
          exact Finset.sum_eq_zero fun r hr ↦ by
            rw [Multiset.count_replicate, ite_eq_right fun (h : r = j) ↦ hj (h ▸ hr)]
      right_inv := fun p ↦ Subtype.ext <| Nat.Partition.ext <| Multiset.ext.mpr fun x ↦ by
        dsimp only
        rw [Multiset.count_sum']
        simp_rw [Finsupp.onFinset_apply, Multiset.count_replicate]
        by_cases hx : x ∈ p.1.parts
        · have hmem := Finset.mem_coe.mp (p.2.2 x hx)
          rw [Finset.sum_eq_single x]
          · simp
          · intro j _ hj; rw [ite_eq_right hj]
          · intro h; exact absurd hmem h
        · rw [Multiset.count_eq_zero.mpr hx]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with h
          · subst h; exact Multiset.count_eq_zero.mpr hx
          · rfl }
  exact Fintype.card_congr e

private lemma list_ofFn_getElem_map {α β : Type*} (L : List α) {k : ℕ} (hk : L.length = k)
    (f : α → β) :
    (List.ofFn fun j : Fin k ↦ f (L[j.1]'(by rw [hk]; exact j.2))) = L.map f := by
  refine List.ext_getElem (by simp [hk]) fun i hi1 hi2 ↦ by simp

private lemma card_antitone_fin_sum_fromFin_eq_restrictedPartCount {n : ℕ} (hn : 0 < n)
    (k c : ℕ) :
    #{x : Fin k → Fin n |
        Antitone x ∧ ∑ j : Fin k, (if (x j).val = 0 then n else (x j).val) = c} =
      restrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k c := by
  classical
  rw [restrictedPartCount_def, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  let fromFin : Fin n → ℕ := fun z ↦ if z.val = 0 then n else z.val
  let toFin : ℕ → Fin n := fun v ↦ ⟨v % n, Nat.mod_lt v hn⟩
  have hfrom_mem : ∀ z : Fin n, fromFin z ∈ Finset.Icc 1 n := fun z ↦ by
    dsimp only [fromFin]
    split_ifs with hz
    · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, z.isLt.le⟩
  have hto_from : ∀ z : Fin n, toFin (fromFin z) = z := fun z ↦ Fin.ext <| by
    dsimp only [toFin, fromFin]
    split_ifs with hz
    · simp [hz]
    · exact Nat.mod_eq_of_lt z.isLt
  have hfrom_to : ∀ v ∈ Finset.Icc 1 n, fromFin (toFin v) = v := fun v hv ↦ by
    rw [Finset.mem_Icc] at hv
    dsimp only [fromFin, toFin]
    by_cases hvn : v = n
    · subst hvn; simp
    · have hvlt : v < n := by omega
      simp [Nat.mod_eq_of_lt hvlt, show v ≠ 0 by omega]
  let e : {x : Fin k → Fin n // Antitone x ∧ ∑ j : Fin k, fromFin (x j) = c} ≃
      {p : Nat.Partition c //
        p.parts.card = k ∧ ∀ v ∈ p.parts, v ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ)} :=
    { toFun := fun x ↦
        ⟨⟨Multiset.ofList (List.ofFn fun j : Fin k ↦ fromFin (x.1 j)), by
          intro v hv
          rw [Multiset.mem_coe, List.mem_ofFn] at hv
          rcases hv with ⟨j, rfl⟩
          exact (Finset.mem_Icc.mp (hfrom_mem (x.1 j))).1, by
          simp only [Multiset.sum_coe, List.sum_ofFn, x.2.2]⟩, by
          simp only [Multiset.coe_card, List.length_ofFn, true_and]
          intro v hv
          rw [Multiset.mem_coe, List.mem_ofFn] at hv
          rcases hv with ⟨j, rfl⟩
          exact Finset.mem_coe.mpr (hfrom_mem (x.1 j))⟩
      invFun := fun p ↦
        let M : Multiset (Fin n) := p.1.parts.map toFin
        let L : List (Fin n) := M.sort (· ≥ ·)
        have hL_len : L.length = k := by
          rw [Multiset.length_sort, Multiset.card_map, p.2.1]
        ⟨fun j ↦ L[j.1]'(by rw [hL_len]; exact j.2), by
          refine ⟨fun j₁ j₂ hj ↦ ?_, ?_⟩
          · rw [← Fin.val_fin_le]
            dsimp only
            have hsort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort M (· ≥ ·)
            rcases eq_or_lt_of_le hj with hjeq | hjlt
            · subst hjeq; exact le_rfl
            · have hge : L[j₁.1]'(by rw [hL_len]; exact j₁.2) ≥
                  L[j₂.1]'(by rw [hL_len]; exact j₂.2) :=
                List.pairwise_iff_getElem.mp hsort j₁.1 j₂.1 (by omega) (by omega) hjlt
              exact hge
          · have hfn : (List.ofFn fun j : Fin k ↦ fromFin (L[j.1]'(by rw [hL_len]; exact j.2))) =
                L.map fromFin := list_ofFn_getElem_map L hL_len fromFin
            calc ∑ j : Fin k, fromFin (L[j.1]'(by rw [hL_len]; exact j.2))
                = (List.ofFn fun j : Fin k ↦
                    fromFin (L[j.1]'(by rw [hL_len]; exact j.2))).sum := List.sum_ofFn.symm
              _ = (L.map fromFin).sum := by rw [hfn]
              _ = ((Multiset.ofList L).map fromFin).sum := by
                  rw [← Multiset.sum_coe, Multiset.map_coe]
              _ = (M.map fromFin).sum := by rw [Multiset.sort_eq]
              _ = (p.1.parts.map (fromFin ∘ toFin)).sum := by rw [Multiset.map_map]
              _ = p.1.parts.sum := by
                  congr 1
                  calc p.1.parts.map (fromFin ∘ toFin)
                      = p.1.parts.map id := Multiset.map_congr rfl fun v hv ↦
                          hfrom_to v (Finset.mem_coe.mp (p.2.2 v hv))
                    _ = p.1.parts := Multiset.map_id _
              _ = c := p.1.parts_sum⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ Fin.ext <| by
        let L0 : List (Fin n) := List.ofFn x.1
        have hM_eq : (Multiset.ofList (List.ofFn fun i : Fin k ↦ fromFin (x.1 i))).map toFin =
            Multiset.ofList L0 := by
          rw [Multiset.map_coe]
          congr 1
          refine List.ext_getElem (by simp [L0]) fun i hi1 hi2 ↦ by
            simp [L0, hto_from]
        have hpair : L0.Pairwise (· ≥ ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [L0, List.getElem_ofFn]
          exact x.2.1 (show (⟨a, by simpa [L0] using ha⟩ : Fin k) ≤
            ⟨b, by simpa [L0] using hb⟩ from hab.le)
        have hsort_eq : (Multiset.ofList L0).sort (· ≥ ·) = L0 := by
          rw [Multiset.coe_sort]
          exact List.mergeSort_eq_self _ hpair
        dsimp only
        have helem : (((Multiset.ofList (List.ofFn fun i : Fin k ↦ fromFin (x.1 i))).map
              toFin).sort (· ≥ ·))[j.1]'(by simp [j.2]) = L0[j.1]'(by simp [L0]) := by
          congr 2
          rw [hM_eq, hsort_eq]
        rw [helem]
        simp [L0]
      right_inv := fun p ↦ Subtype.ext <| Nat.Partition.ext <| by
        dsimp only
        let M : Multiset (Fin n) := p.1.parts.map toFin
        let L : List (Fin n) := M.sort (· ≥ ·)
        have hL_len : L.length = k := by rw [Multiset.length_sort, Multiset.card_map, p.2.1]
        have hfn : (List.ofFn fun j : Fin k ↦ fromFin (L[j.1]'(by rw [hL_len]; exact j.2))) =
            L.map fromFin := list_ofFn_getElem_map L hL_len fromFin
        change Multiset.ofList (List.ofFn _) = p.1.parts
        rw [hfn, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
        calc p.1.parts.map (fromFin ∘ toFin)
            = p.1.parts.map id := Multiset.map_congr rfl fun v hv ↦
                hfrom_to v (Finset.mem_coe.mp (p.2.2 v hv))
          _ = p.1.parts := Multiset.map_id _ }
  exact Fintype.card_congr e

private lemma sum_antitone_expChar_eq_sum_restrictedPartCount {n : ℕ} (hn : 0 < n) (k : ℕ)
    (a m : ℤ) :
    (∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Antitone,
        ∏ j : Fin k, expChar ((a * (x j).val * m : ℝ) / n)) =
      ∑ c ∈ Finset.range (k * n + 1),
        (restrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k c : ℂ) *
          (expChar ((a * m : ℝ) / n)) ^ c := by
  classical
  let fromFin : Fin n → ℕ := fun z ↦ if z.val = 0 then n else z.val
  let ζ : ℂ := expChar ((a * m : ℝ) / n)
  have hζ_from : ∀ z : Fin n, expChar ((a * (z.val : ℝ) * m : ℝ) / n) = ζ ^ (fromFin z) :=
    fun z ↦ by
    dsimp only [fromFin, ζ]
    split_ifs with hz
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [hz, Nat.cast_zero, mul_zero, zero_mul, zero_div, expChar_zero, expChar_def,
        ← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (((a * m : ℝ) / n : ℝ) : ℂ)) =
          ((a * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    · rw [expChar_def, expChar_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hprod_sum :
      (∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Antitone,
        ∏ j : Fin k, expChar ((a * (x j).val * m : ℝ) / n)) =
      ∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Antitone,
        ζ ^ (∑ j : Fin k, fromFin (x j)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hζ_from, Finset.prod_pow_eq_pow_sum]
  rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : Fin k → Fin n ↦ ∑ j : Fin k, fromFin (x j))
    (t := Finset.range (k * n + 1)) (fun x _ ↦ Finset.mem_range.mpr <| by
      have hle : ∑ j : Fin k, fromFin (x j) ≤ ∑ _j : Fin k, n :=
        Finset.sum_le_sum fun j _ ↦ by dsimp only [fromFin]; split_ifs <;> omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcongr : (∑ x ∈ ((Finset.univ : Finset (Fin k → Fin n)).filter Antitone).filter
        (fun x ↦ ∑ j : Fin k, fromFin (x j) = c), ζ ^ (∑ j : Fin k, fromFin (x j))) =
      ∑ _x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter
        (fun x ↦ Antitone x ∧ ∑ j : Fin k, fromFin (x j) = c), ζ ^ c := by
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul,
    card_antitone_fin_sum_fromFin_eq_restrictedPartCount hn]

/-- Closed-form evaluation of the single-block antitone exponential sum via formal power series
inversion (`coeff_Icc_one_prod_inv_one_sub`) and the cyclotomic product identity
(`prod_one_sub_expChar_X`). -/
theorem sum_antitone_expChar_eq_coeff_powerSeries {n : ℕ} (hn : 0 < n) (k : ℕ)
    (a m : ℤ) :
    (∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Antitone,
        ∏ j : Fin k, expChar ((a * (x j).val * m : ℝ) / n)) =
      let d := Int.gcd (a * m) n
      if (n / d) ∣ k then
        ((d : ℂ) / ((d + k * d / n : ℕ) : ℂ)) * (Nat.choose (d + k * d / n) (k * d / n) : ℂ)
      else 0 := by
  classical
  set d := Int.gcd (a * m) n
  have hd_dvd_n : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n hn
  set q := n / d
  have hdq : d * q = n := Nat.mul_div_cancel' hd_dvd_n
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdq ▸ hn.ne'))
  let ζ : ℂ := expChar ((a * m : ℝ) / n)
  have hlhs_part :
      (∑ x ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Antitone,
        ∏ j : Fin k, expChar ((a * (x j).val * m : ℝ) / n)) =
      ∑ c ∈ Finset.range (k * n + 1),
        ((MvPowerSeries.coeff (bivarMonom k c)
          (∏ j ∈ Finset.Icc 1 n,
            MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ)) 1) : ℤ) :
          ℂ) * ζ ^ c := by
    rw [sum_antitone_expChar_eq_sum_restrictedPartCount hn]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcoeff := congrArg (Int.cast (R := ℂ)) (coeff_Icc_one_prod_inv_one_sub n k c)
    simpa only [Int.cast_natCast] using congrArg (· * ζ ^ c) hcoeff.symm
  have hrhs_part :
      PowerSeries.coeff k
        (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)⁻¹) =
      ∑ c ∈ Finset.range (k * n + 1),
        ((MvPowerSeries.coeff (bivarMonom k c)
          (∏ j ∈ Finset.Icc 1 n,
            MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ)) 1) : ℤ) :
          ℂ) * ζ ^ c := by
    rw [PowerSeries.coeff_prod]
    have hterm : ∀ l ∈ (Finset.Icc 1 n).finsuppAntidiag k,
        (∏ j ∈ Finset.Icc 1 n,
          PowerSeries.coeff (l j)
            (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)⁻¹) =
        ζ ^ (∑ j ∈ Finset.Icc 1 n, j * l j) := fun l _ ↦ by
      simp_rw [powerSeries_inv_one_sub_C_mul_X, PowerSeries.coeff_mk, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
      (g := fun l : ℕ →₀ ℕ ↦ ∑ j ∈ Finset.Icc 1 n, j * l j)
      (t := Finset.range (k * n + 1)) (fun l hl ↦ Finset.mem_range.mpr <| by
        rw [Finset.mem_finsuppAntidiag] at hl
        have hle : ∑ j ∈ Finset.Icc 1 n, j * l j ≤ ∑ j ∈ Finset.Icc 1 n, n * l j :=
          Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).2
        rw [← Finset.mul_sum, hl.1, mul_comm] at hle
        omega)]
    symm
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : (∑ l ∈ ((Finset.Icc 1 n).finsuppAntidiag k).filter
          (fun l ↦ ∑ j ∈ Finset.Icc 1 n, j * l j = c),
          ζ ^ (∑ j ∈ Finset.Icc 1 n, j * l j)) =
        ∑ _l ∈ ((Finset.Icc 1 n).finsuppAntidiag k).filter
          (fun l ↦ ∑ j ∈ Finset.Icc 1 n, j * l j = c), ζ ^ c := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [(Finset.mem_filter.mp hl).2]
    have hcoeff := congrArg (Int.cast (R := ℂ)) (coeff_Icc_one_prod_inv_one_sub n k c)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_finsuppAntidiag_Icc_filter_sum_eq_restrictedPartCount]
    simpa only [Int.cast_natCast] using congrArg (· * ζ ^ c) hcoeff
  have hps_prod :
      (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)) =
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ q) ^ d := by
    have hpoly := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (prod_one_sub_expChar_X hn a m)
    have hbij : (∏ j ∈ Finset.Icc 1 n,
          (1 - Polynomial.C (ζ ^ j) * Polynomial.X : Polynomial ℂ)) =
        ∏ j ∈ Finset.Icc (1 : ℤ) n,
          (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) := by
      refine Finset.prod_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega⟩
      · intro j _; exact Int.toNat_natCast j
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Int.toNat_of_nonneg (by omega)
      · intro j _
        dsimp only [ζ]
        rw [expChar_def, expChar_def, ← Complex.exp_nat_mul]
        congr 4; push_cast; ring
    rw [← hbij] at hpoly
    simpa only [map_prod, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hpoly
  have hps_inv :
      (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)⁻¹) =
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ q)⁻¹ ^ d := by
    rw [PowerSeries.inv_pow, ← hps_prod]
    have hconst : PowerSeries.constantCoeff
        (∏ j ∈ Finset.Icc 1 n,
          (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)) ≠ 0 := by
      simp
    symm
    rw [PowerSeries.inv_eq_iff_mul_eq_one hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact PowerSeries.inv_mul_cancel _ (by simp)
  rw [hlhs_part, ← hrhs_part, hps_inv, coeff_pow_inv_one_sub_X_pow hq_pos hd_pos]
  by_cases hqk : q ∣ k
  · have hdiv_eq : k / q = k * d / n := by
      obtain ⟨r, rfl⟩ := hqk
      have hmul : (q * r) * d = r * n := by
        calc (q * r) * d = r * (d * q) := by ring
          _ = r * n := by rw [hdq]
      rw [Nat.mul_div_cancel_left r hq_pos, hmul, Nat.mul_div_cancel r hn]
    rw [ite_eq_left hqk, ite_eq_left hqk, hdiv_eq]
  · rw [ite_eq_right hqk, ite_eq_right hqk]

/-- **Multi-block generating function evaluation for the block-ordered DFT** (Section 5): for
$n > 0$, block sizes $k_0, \dots, k_{t-1} \in \mathbb{N}$, and coefficient $a \in \mathbb{Z}$,
the discrete Fourier transform of `blockOrderedSolutionCount n ks (fun _ ↦ a)` equals the evaluated
multi-block generating coefficient sum from `MultiBlockPartitions` over $\{1, \dots, n\}$. -/
theorem sum_blockOrderedSolutionCount_const_dft_eq_coeff_multiBlock {n t : ℕ} (hn : 0 < n)
    (ks : Fin t → ℕ) (a m : ℤ) :
    have : NeZero n := ⟨hn.ne'⟩
    ∑ b : ZMod n,
        (blockOrderedSolutionCount n ks (fun _ ↦ a) (b.val : ℤ) : ℂ) *
          ZMod.stdAddChar (b * (m : ZMod n)) =
      ∑ c ∈ Finset.range ((∑ i : Fin t, ks i * n) + 1),
        ((MvPowerSeries.coeff (blockMonom ks c)
          (multiBlockPartGenSeries (fun _ : Fin t ↦ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ))) :
          ℤ) : ℂ) * (expChar ((a * m : ℝ) / n)) ^ c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let A : Set ℕ := ((Finset.Icc 1 n : Finset ℕ) : Set ℕ)
  have hA : ∀ i : Fin t, ∀ x ∈ A, 0 < x := fun _ x hx ↦
    (Finset.mem_Icc.mp (Finset.mem_coe.mp hx)).1
  let ζ : ℂ := expChar ((a * m : ℝ) / n)
  dsimp only
  rw [sum_blockOrderedSolutionCount_mul_stdAddChar]
  have hprod :
      (∏ i : Fin t,
        ∑ x ∈ (Finset.univ : Finset (Fin (ks i) → Fin n)).filter Antitone,
          ∏ j : Fin (ks i), expChar ((a * (x j).val * m : ℝ) / n)) =
      ∑ cs ∈ Fintype.piFinset (fun i : Fin t ↦ Finset.range (ks i * n + 1)),
        (∏ i : Fin t, (restrictedPartCount A (ks i) (cs i) : ℂ)) * ζ ^ (∑ i : Fin t, cs i) := by
    have hfac : ∀ i : Fin t,
        (∑ x ∈ (Finset.univ : Finset (Fin (ks i) → Fin n)).filter Antitone,
          ∏ j : Fin (ks i), expChar ((a * (x j).val * m : ℝ) / n)) =
        ∑ c ∈ Finset.range (ks i * n + 1), (restrictedPartCount A (ks i) c : ℂ) * ζ ^ c :=
      fun i ↦ sum_antitone_expChar_eq_sum_restrictedPartCount hn (ks i) a m
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun cs _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to
    (g := fun cs : Fin t → ℕ ↦ ∑ i : Fin t, cs i)
    (t := Finset.range ((∑ i : Fin t, ks i * n) + 1)) (fun cs hcs ↦ Finset.mem_range.mpr <| by
      have hle : ∑ i : Fin t, cs i ≤ ∑ i : Fin t, ks i * n :=
        Finset.sum_le_sum fun i _ ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hcs i))
      omega)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcongr :
      (∑ cs ∈ (Fintype.piFinset (fun i : Fin t ↦ Finset.range (ks i * n + 1))).filter
          (fun cs ↦ ∑ i : Fin t, cs i = c),
          (∏ i : Fin t, (restrictedPartCount A (ks i) (cs i) : ℂ)) * ζ ^ (∑ i : Fin t, cs i)) =
      ((∑ bs ∈ (Finset.univ : Finset (Fin t)).finsuppAntidiag c,
          ∏ i : Fin t, restrictedPartCount A (ks i) (bs i) : ℕ) : ℂ) * ζ ^ c := by
    have hsum_eq :
        (∑ cs ∈ (Fintype.piFinset (fun i : Fin t ↦ Finset.range (ks i * n + 1))).filter
            (fun cs ↦ ∑ i : Fin t, cs i = c),
            (∏ i : Fin t, (restrictedPartCount A (ks i) (cs i) : ℂ)) * ζ ^ (∑ i : Fin t, cs i)) =
        (∑ cs ∈ (Fintype.piFinset (fun i : Fin t ↦ Finset.range (ks i * n + 1))).filter
            (fun cs ↦ ∑ i : Fin t, cs i = c),
            (∏ i : Fin t, (restrictedPartCount A (ks i) (cs i) : ℂ))) * ζ ^ c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun cs hcs ↦ ?_
      rw [(Finset.mem_filter.mp hcs).2]
    rw [hsum_eq]
    congr 1
    have hfilt_zero :
        (∑ bs ∈ (Finset.univ : Finset (Fin t)).finsuppAntidiag c,
          ∏ i : Fin t, restrictedPartCount A (ks i) (bs i)) =
        ∑ bs ∈ ((Finset.univ : Finset (Fin t)).finsuppAntidiag c).filter
            (fun bs ↦ ∀ i : Fin t, bs i < ks i * n + 1),
          ∏ i : Fin t, restrictedPartCount A (ks i) (bs i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun bs _ ↦ ?_
      by_cases hbs : ∀ i : Fin t, bs i < ks i * n + 1
      · rw [ite_eq_left hbs]
      · rw [ite_eq_right hbs]
        push Not at hbs
        obtain ⟨i₀, hi₀⟩ := hbs
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [restrictedPartCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun p ↦ ?_⟩
        have hle : p.1.parts.sum ≤ ks i₀ * n := by
          have hsum_le : ∀ m : Multiset ℕ, (∀ v ∈ m, v ∈ A) → m.sum ≤ m.card * n := by
            intro m hm
            induction m using Multiset.induction_on with
            | empty => simp
            | cons v m ih =>
              simp only [Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]
              have hv :=
                (Finset.mem_Icc.mp (Finset.mem_coe.mp (hm v (Multiset.mem_cons_self _ _)))).2
              have hm' := ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
              omega
          have h1 := hsum_le p.1.parts p.2.2
          rwa [p.2.1] at h1
        rw [p.1.parts_sum] at hle
        omega
    rw [hfilt_zero, Nat.cast_sum]
    push_cast
    refine Finset.sum_nbij' (fun cs ↦ Finsupp.equivFunOnFinite.symm cs) (fun bs i ↦ bs i)
      ?_ ?_ ?_ ?_ ?_
    · intro cs hcs
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hcs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨by simpa using hcs.2, Finset.subset_univ _⟩,
        fun i ↦ ?_⟩
      simpa using Finset.mem_range.mp (hcs.1 i)
    · intro bs hbs
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hbs
      rw [Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hbs.2 i), hbs.1.1⟩
    · intro _ _; ext i; simp
    · intro _ _; ext i; simp
    · intro _ _; simp
  rw [hcongr, coeff_multiBlockPartGenSeries hA ks c, Int.cast_natCast]
  congr 2
  let B := {f : Fin t → ℕ // ∑ i : Fin t, f i = c}
  let e_antidiag : ↥((Finset.univ : Finset (Fin t)).finsuppAntidiag c) ≃ B :=
    { toFun := fun bs ↦ ⟨fun i ↦ bs.1 i, (Finset.mem_finsuppAntidiag.mp bs.2).1⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm f.1,
        Finset.mem_finsuppAntidiag.mpr ⟨by simpa using f.2, Finset.subset_univ _⟩⟩
      left_inv := fun bs ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
      right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by simp }
  let : Fintype B := Fintype.ofEquiv _ e_antidiag
  let e_part :
      {p : (i : Fin t) → Σ s : ℕ, Nat.Partition s //
        (∀ i, (p i).2.parts.card = ks i ∧ ∀ x ∈ (p i).2.parts, x ∈ A) ∧ ∑ i, (p i).1 = c} ≃
      Σ bs : B, (i : Fin t) →
        {q : Nat.Partition (bs.1 i) // q.parts.card = ks i ∧ ∀ x ∈ q.parts, x ∈ A} :=
    { toFun := fun p ↦ ⟨⟨fun i ↦ (p.1 i).1, p.2.2⟩, fun i ↦ ⟨(p.1 i).2, p.2.1 i⟩⟩
      invFun := fun ⟨bs, f⟩ ↦ ⟨fun i ↦ ⟨bs.1 i, (f i).1⟩, fun i ↦ (f i).2, bs.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [multiBlockPartCount_def, Nat.card_congr e_part, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hpi : ∀ bs : B,
      Fintype.card ((i : Fin t) →
        {q : Nat.Partition (bs.1 i) // q.parts.card = ks i ∧ ∀ x ∈ q.parts, x ∈ A}) =
        ∏ i : Fin t, restrictedPartCount A (ks i) (bs.1 i) := fun bs ↦ by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, restrictedPartCount_def]
  simp_rw [hpi]
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin t)).finsuppAntidiag c)
    (fun bs ↦ ∏ i : Fin t, restrictedPartCount A (ks i) (bs i))]
  exact Fintype.sum_equiv e_antidiag _ _ fun _ ↦ rfl

end Papers.arxiv_2403_01923
