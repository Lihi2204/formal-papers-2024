module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_15540.CtqwGap

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic CTQW Eigenstates and Appendix B Note (`arXiv:2403.15540`)

This module formalizes Appendix B (Eqs. B6–B10) at the optimal CTQW parameter `α*(n)`, proving:
- Sharp `O(2^{-n/2})` eigenstate overlap asymptotics for `⟨+^n | ψ_±⟩` and `⟨0^n | ψ_±⟩`.
- The Formalization Note disproof `eqB7_overlap_error_not_isBigO_two_pow_neg` showing
  `|⟨+^n | ψ_+⟩| - 1/√2` is `Θ(2^{-n/2})` rather than `O(2^{-n})`.

## Main definitions

- `normCorrPlus`, `normCorrMinus`: exact normalization corrections `C_±(n)` for `|ψ_±⟩`.

## Main results

- `inner_plusState_ctqwEigenstatePlus_asymptotic`,
  `inner_plusState_ctqwEigenstateMinus_asymptotic`: sharp `1/√2 + O(2^{-n/2})` overlaps.
- `inner_ket_zero_ctqwEigenstatePlus_bound`, `inner_ket_zero_ctqwEigenstateMinus_bound`:
  sharp `O(2^{-n/2})` bounds for `⟨0^n | ψ_±⟩` around `± (1/√2)(S_1 / √S_2)`.
- `eqB7_overlap_error_not_isBigO_two_pow_neg`: disproof of `O(2^{-n})` eigenstate overlap error.
-/

public section

namespace Papers.arxiv_2403_15540

open Finset Filter Asymptotics

/-! ### Exact norm-squared identities and eigenstate overlap asymptotics (Appendix B) -/

/-- Upper eigenstate normalization correction `C_+(n)`. -/
noncomputable def normCorrPlus (n : ℕ) : ℝ :=
  (deltaPlus n / secRemPlus n (deltaPlus n)) *
    ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2)

/-- Lower eigenstate normalization correction `C_-(n)`. -/
noncomputable def normCorrMinus (n : ℕ) : ℝ :=
  (deltaMinus n / secRemMinus n (deltaMinus n)) *
    ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ^ 2)

private lemma secRemPlus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < secRemPlus n (deltaPlus n) := by
  rw [← inv_sq_deltaPlus_eq hn]
  exact div_pos (binomProb_pos (Nat.zero_le n)) (sq_pos_of_pos (deltaPlus_pos hn))

private lemma secRemMinus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < secRemMinus n (deltaMinus n) := by
  rw [← inv_sq_deltaMinus_eq hn]
  exact div_pos (binomProb_pos (Nat.zero_le n)) (sq_pos_of_pos (deltaMinus_mem hn).1)

private lemma secularNormSq_plus_eq {n : ℕ} (hn : 1 ≤ n) :
    secularNormSq n (secularRoot n (alphaStar n) 0) =
      (2 - normCorrPlus n) * (binomProb n 0 / deltaPlus n ^ 2) := by
  have hsr : secularRoot n (alphaStar n) 0 = (n : ℝ) + deltaPlus n := by rw [deltaPlus_eq]; ring
  have hdp := deltaPlus_pos hn
  have hsec := secRemPlus_pos hn
  rw [hsr, secularNormSq_eq,
    sum_fin_split_zero (fun k ↦
      binomProb n k / (((n : ℝ) + deltaPlus n) - ((n : ℝ) - 2 * (k : ℝ))) ^ 2)]
  have h0 : ((n : ℝ) + deltaPlus n) - ((n : ℝ) - 2 * ((0 : ℕ) : ℝ)) = deltaPlus n := by simp
  rw [h0]
  have htail :
      ∑ k ∈ Finset.Icc 1 n,
          binomProb n k / (((n : ℝ) + deltaPlus n) - ((n : ℝ) - 2 * (k : ℝ))) ^ 2 =
        secRemPlus n (deltaPlus n) -
          deltaPlus n * ∑ k ∈ Finset.Icc 1 n,
            binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2) := by
    rw [secRemPlus_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : ((n : ℝ) + deltaPlus n) - ((n : ℝ) - 2 * (k : ℝ)) = 2 * (k : ℝ) + deltaPlus n := by
      ring
    rw [hden]
    have h2k : 2 * (k : ℝ) + deltaPlus n ≠ 0 := by positivity
    field_simp [hkpos.ne', h2k]
    ring
  rw [htail, ← inv_sq_deltaPlus_eq hn, normCorrPlus, ← inv_sq_deltaPlus_eq hn]
  have hp0 : binomProb n 0 ≠ 0 := (binomProb_pos (Nat.zero_le n)).ne'
  field_simp [hp0, hdp.ne']
  ring

private lemma secularNormSq_minus_eq {n : ℕ} (hn : 1 ≤ n) :
    secularNormSq n (secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩) =
      (2 + normCorrMinus n) * (binomProb n 0 / deltaMinus n ^ 2) := by
  have hsr : secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩ = (n : ℝ) - deltaMinus n := by
    rw [deltaMinus_eq]; ring
  rcases deltaMinus_mem hn with ⟨hdm0, hdm2⟩
  have hsec := secRemMinus_pos hn
  rw [hsr, secularNormSq_eq,
    sum_fin_split_zero (fun k ↦
      binomProb n k / (((n : ℝ) - deltaMinus n) - ((n : ℝ) - 2 * (k : ℝ))) ^ 2)]
  have h0 : (((n : ℝ) - deltaMinus n) - ((n : ℝ) - 2 * ((0 : ℕ) : ℝ))) ^ 2 = deltaMinus n ^ 2 := by
    simp
  rw [h0]
  have htail :
      ∑ k ∈ Finset.Icc 1 n,
          binomProb n k / (((n : ℝ) - deltaMinus n) - ((n : ℝ) - 2 * (k : ℝ))) ^ 2 =
        secRemMinus n (deltaMinus n) +
          deltaMinus n * ∑ k ∈ Finset.Icc 1 n,
            binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ^ 2) := by
    rw [secRemMinus_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : ((n : ℝ) - deltaMinus n) - ((n : ℝ) - 2 * (k : ℝ)) =
      2 * (k : ℝ) - deltaMinus n := by
      ring
    rw [hden]
    have h2k : 2 * (k : ℝ) - deltaMinus n ≠ 0 := by linarith
    field_simp [show (k : ℝ) ≠ 0 by linarith, h2k]
    ring
  rw [htail, ← inv_sq_deltaMinus_eq hn, normCorrMinus, ← inv_sq_deltaMinus_eq hn]
  have hp0 : binomProb n 0 ≠ 0 := (binomProb_pos (Nat.zero_le n)).ne'
  field_simp [hp0, hdm0.ne']
  ring

private lemma invMoment_three_div_two_le {n : ℕ} (hn : 600 ≤ n) :
    invMoment n 3 / invMoment n 2 ≤ 512 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS2_lo : 2 / (n : ℝ) ^ 2 ≤ invMoment n 2 := by
    have h := invMoment_two_ge hn1
    have hpow : (6 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h16n : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h16n
      linarith
    have hdiv : 12 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (n : ℝ)]
    linarith [show 4 / (n : ℝ) ^ 2 - 2 / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2 by ring]
  calc
    invMoment n 3 / invMoment n 2
        ≤ (1024 / (n : ℝ) ^ 3) / (2 / (n : ℝ) ^ 2) :=
          (div_le_div_of_nonneg_right (invMoment_three_le hn1) hS2.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hS2_lo)
    _ = 512 / (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring

lemma normCorrPlus_bounds {n : ℕ} (hn : 600 ≤ n) :
    (1 / 60 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤ normCorrPlus n ∧
      normCorrPlus n ≤ 1600 / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdp := deltaPlus_pos hn1
  have hxi := ctqwXi_pos hn1
  have hxi8 := ctqwXi_le_eighth hn16
  have hdp_lo := xi_lt_deltaPlus hn1
  have hdp_hi := deltaPlus_lt_two_xi hn16
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS3 : 0 < invMoment n 3 := invMoment_pos (p := 3) hn1
  have hsec_lo : invMoment n 2 / 6 ≤ secRemPlus n (deltaPlus n) := by
    rw [secRemPlus_eq, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ≤ 6 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 6 = binomProb n k / (6 * (k : ℝ) ^ 2) := by ring
    linarith
  have hsec_hi : secRemPlus n (deltaPlus n) ≤ invMoment n 2 / 4 := by
    rw [secRemPlus_eq, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 4 * (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  have hsum_lo : invMoment n 3 / 18 ≤
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2) := by
    rw [invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : 2 * (k : ℝ) + deltaPlus n ≤ 3 * (k : ℝ) := by linarith
    have hsq : (2 * (k : ℝ) + deltaPlus n) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
    have hden : 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2 ≤ 18 * (k : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      linarith [show 2 * (k : ℝ) * (9 * (k : ℝ) ^ 2) = 18 * (k : ℝ) ^ 3 by ring]
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 3 / 18 = binomProb n k / (18 * (k : ℝ) ^ 3) := by ring
    linarith
  have hsum_hi :
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2) ≤
        invMoment n 3 / 8 := by
    rw [invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsq : 4 * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) + deltaPlus n) ^ 2 := by nlinarith
    have hden : 8 * (k : ℝ) ^ 3 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      linarith [show 2 * (k : ℝ) * (4 * (k : ℝ) ^ 2) = 8 * (k : ℝ) ^ 3 by ring]
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 3 / 8 = binomProb n k / (8 * (k : ℝ) ^ 3) := by ring
    linarith
  have hS2_hi : invMoment n 2 ≤ 5 / (n : ℝ) ^ 2 := by
    have h := invMoment_two_le hn1
    have h560 : 560 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (show (560 : ℝ) ≤ (n : ℝ) by linarith) (sq_nonneg (n : ℝ))
      linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
    linarith [show 4 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 = 5 / (n : ℝ) ^ 2 by ring]
  constructor
  · have hxi_lo : (4 / 5 : ℝ) * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤ ctqwXi n := by
      rw [ctqwXi_eq]
      have hsq5 : Real.sqrt (invMoment n 2) ≤ (5 / 2 : ℝ) / (n : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have : ((5 / 2 : ℝ) / (n : ℝ)) ^ 2 = (25 / 4 : ℝ) / (n : ℝ) ^ 2 := by ring
        have hle : 5 / (n : ℝ) ^ 2 ≤ (25 / 4 : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
        linarith
      have hden : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2) ≤
          Real.sqrt ((2 : ℝ) ^ n) * ((5 / 2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq5 (Real.sqrt_nonneg _)
      calc
        (4 / 5 : ℝ) * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)
            = 2 / (Real.sqrt ((2 : ℝ) ^ n) * ((5 / 2 : ℝ) / (n : ℝ))) := by
              field_simp [show (n : ℝ) ≠ 0 by linarith,
                show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
              ring
        _ ≤ 2 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (invMoment n 2)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have hS3_lo := invMoment_three_ge hn1
    have hrat_lo : 1 / (10 * (n : ℝ)) ≤ invMoment n 3 / invMoment n 2 := by
      calc
        1 / (10 * (n : ℝ)) = (1 / (2 * (n : ℝ) ^ 3)) / (5 / (n : ℝ) ^ 2) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
        _ ≤ invMoment n 3 / invMoment n 2 :=
              (div_le_div_of_nonneg_right hS3_lo (by positivity)).trans
                (div_le_div_of_nonneg_left hS3.le hS2 hS2_hi)
    rw [normCorrPlus]
    have hfac_lo : ctqwXi n / (invMoment n 2 / 4) ≤ deltaPlus n / secRemPlus n (deltaPlus n) :=
      (div_le_div_of_nonneg_right hdp_lo.le (by positivity)).trans
        (div_le_div_of_nonneg_left hdp.le (secRemPlus_pos hn1) hsec_hi)
    have hmul := mul_le_mul hfac_lo hsum_lo (by positivity)
      (div_nonneg hdp.le (secRemPlus_pos hn1).le)
    have hsim : ctqwXi n / (invMoment n 2 / 4) * (invMoment n 3 / 18) =
        (2 / 9 : ℝ) * (invMoment n 3 / invMoment n 2) * ctqwXi n := by
      field_simp [hS2.ne']; ring
    have hprod : (2 / 9 : ℝ) * (1 / (10 * (n : ℝ))) *
        ((4 / 5 : ℝ) * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) ≤
        (2 / 9 : ℝ) * (invMoment n 3 / invMoment n 2) * ctqwXi n := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_lo (by norm_num)) hxi_lo
        (by positivity) (by positivity)
    have hconst : (1 / 60 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤
        (2 / 9 : ℝ) * (1 / (10 * (n : ℝ))) *
          ((4 / 5 : ℝ) * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) := by
      have hrew : (2 / 9 : ℝ) * (1 / (10 * (n : ℝ))) *
          ((4 / 5 : ℝ) * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
          (4 / 225 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
        field_simp [show (n : ℝ) ≠ 0 by linarith, show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith
  · rw [normCorrPlus]
    have hfac_hi : deltaPlus n / secRemPlus n (deltaPlus n) ≤
        (2 * ctqwXi n) / (invMoment n 2 / 6) :=
      (div_le_div_of_nonneg_right hdp_hi.le (secRemPlus_pos hn1).le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsec_lo)
    have hmul := mul_le_mul hfac_hi hsum_hi
      (Finset.sum_nonneg fun k hk ↦ div_nonneg (binomProb_nonneg n k) (by positivity))
      (by positivity)
    have hsim : (2 * ctqwXi n) / (invMoment n 2 / 6) * (invMoment n 3 / 8) =
        (3 / 2 : ℝ) * (invMoment n 3 / invMoment n 2) * ctqwXi n := by
      field_simp [hS2.ne']; ring
    have hrat_hi : invMoment n 3 / invMoment n 2 ≤ 512 / (n : ℝ) :=
      invMoment_three_div_two_le hn
    have hprod : (3 / 2 : ℝ) * (invMoment n 3 / invMoment n 2) * ctqwXi n ≤
        (3 / 2 : ℝ) * (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrat_hi (by norm_num)) (ctqwXi_le hn16)
        hxi.le (by positivity)
    have hconst : (3 / 2 : ℝ) * (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
        1536 / Real.sqrt ((2 : ℝ) ^ n) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith, show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
      ring
    have h1600 : 1536 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / Real.sqrt ((2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith

lemma normCorrMinus_bounds {n : ℕ} (hn : 600 ≤ n) :
    0 ≤ normCorrMinus n ∧ normCorrMinus n ≤ 4200 / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases deltaMinus_mem hn1 with ⟨hdm0, _⟩
  have hxi := ctqwXi_pos hn1
  have hxi8 := ctqwXi_le_eighth hn16
  have hdm_hi := deltaMinus_lt_xi hn1
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hsec_lo : invMoment n 2 / 4 ≤ secRemMinus n (deltaMinus n) := by
    rw [secRemMinus_eq, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden_pos : 0 < 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) := by nlinarith
    have hden : 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) hden_pos hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  have hsum_hi :
      ∑ k ∈ Finset.Icc 1 n, binomProb n k / (2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ^ 2) ≤
        invMoment n 3 / 2 := by
    rw [invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : (k : ℝ) ≤ 2 * (k : ℝ) - deltaMinus n := by linarith
    have hsq : (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) - deltaMinus n) ^ 2 := by nlinarith
    have hden : 2 * (k : ℝ) ^ 3 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      linarith [show 2 * (k : ℝ) * (k : ℝ) ^ 2 = 2 * (k : ℝ) ^ 3 by ring]
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
    have heq : binomProb n k / (k : ℝ) ^ 3 / 2 = binomProb n k / (2 * (k : ℝ) ^ 3) := by ring
    linarith
  constructor
  · rw [normCorrMinus]
    refine mul_nonneg (div_nonneg hdm0.le (secRemMinus_pos hn1).le)
      (Finset.sum_nonneg fun k hk ↦ ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2k : 0 < 2 * (k : ℝ) - deltaMinus n := by linarith
    exact div_nonneg (binomProb_nonneg n k) (by positivity)
  · rw [normCorrMinus]
    have hfac_hi : deltaMinus n / secRemMinus n (deltaMinus n) ≤
        ctqwXi n / (invMoment n 2 / 4) :=
      (div_le_div_of_nonneg_right hdm_hi.le (secRemMinus_pos hn1).le).trans
        (div_le_div_of_nonneg_left hxi.le (by positivity) hsec_lo)
    have hmul := mul_le_mul hfac_hi hsum_hi
      (Finset.sum_nonneg fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have h2k : 0 < 2 * (k : ℝ) - deltaMinus n := by linarith
        exact div_nonneg (binomProb_nonneg n k) (by positivity))
      (by positivity)
    have hsim : ctqwXi n / (invMoment n 2 / 4) * (invMoment n 3 / 2) =
        2 * (invMoment n 3 / invMoment n 2) * ctqwXi n := by
      field_simp [hS2.ne']; ring
    have hrat_hi : invMoment n 3 / invMoment n 2 ≤ 512 / (n : ℝ) :=
      invMoment_three_div_two_le hn
    have hprod : 2 * (invMoment n 3 / invMoment n 2) * ctqwXi n ≤
        2 * (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrat_hi (by norm_num)) (ctqwXi_le hn16)
        hxi.le (by positivity)
    have hconst : 2 * (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
        2048 / Real.sqrt ((2 : ℝ) ^ n) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith, show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
      ring
    have h4200 : 2048 / Real.sqrt ((2 : ℝ) ^ n) ≤ 4200 / Real.sqrt ((2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith

lemma inner_plusState_ctqwEigenstatePlus_eq {n : ℕ} (hn : 600 ≤ n) :
    inner ℂ (plusState n) (ctqwEigenstatePlus n) =
      ((1 / Real.sqrt (2 - normCorrPlus n) : ℝ) : ℂ) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hdp := deltaPlus_pos hn1
  have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
  have hCp := normCorrPlus_bounds hn
  have hCp1 : normCorrPlus n < 1 := by
    have hsq := sq_le_sqrt_two_pow hn16
    have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have hlt1 : 1600 / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  rw [ctqwEigenstatePlus_eq, inner_plusState_ctqwEigenstate, secularNormSq_plus_eq hn1,
    eigenSign_eq]
  congr 1
  have hsign : (if (0 : Fin (n + 1)).val = 1 then (-1 : ℝ) else 1) = 1 := by simp
  have hrew : secularRoot n (alphaStar n) 0 - (n : ℝ) = deltaPlus n := (deltaPlus_eq n).symm
  rw [hsign, one_mul, hrew, Real.sqrt_mul (by linarith), Real.sqrt_div hp0.le, Real.sqrt_sq hdp.le]
  have hp0s : Real.sqrt (binomProb n 0) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have h2c : Real.sqrt (2 - normCorrPlus n) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hdp.ne', hp0s, h2c]

lemma inner_plusState_ctqwEigenstateMinus_eq {n : ℕ} (hn : 600 ≤ n) :
    inner ℂ (plusState n) (ctqwEigenstateMinus n) =
      ((1 / Real.sqrt (2 + normCorrMinus n) : ℝ) : ℂ) := by
  have hn1 : 1 ≤ n := by omega
  rcases deltaMinus_mem hn1 with ⟨hdm0, _⟩
  have hp0 : 0 < binomProb n 0 := binomProb_pos (Nat.zero_le n)
  have hCm := normCorrMinus_bounds hn
  rw [ctqwEigenstateMinus_eq, inner_plusState_ctqwEigenstate, secularNormSq_minus_eq hn1,
    eigenSign_eq]
  congr 1
  have hval1 : (⟨min 1 n, by omega⟩ : Fin (n + 1)).val = 1 := by simp; omega
  have hsign : (if (⟨min 1 n, by omega⟩ : Fin (n + 1)).val = 1 then (-1 : ℝ) else 1) = -1 := by
    rw [hval1]; norm_num
  have hrew : secularRoot n (alphaStar n) ⟨min 1 n, by omega⟩ - (n : ℝ) = -deltaMinus n := by
    rw [deltaMinus_eq]; ring
  rw [hsign, hrew, Real.sqrt_mul (by linarith), Real.sqrt_div hp0.le, Real.sqrt_sq hdm0.le]
  have hp0s : Real.sqrt (binomProb n 0) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have h2c : Real.sqrt (2 + normCorrMinus n) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hdm0.ne', hp0s, h2c]

/-- Sharp `O(2^{-n/2})` eigenstate overlap `⟨+^n | ψ_+⟩ = 1 / √2 + O(2^{-n/2})`. -/
theorem inner_plusState_ctqwEigenstatePlus_asymptotic :
    (fun n : ℕ ↦ inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ))
      =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) ^ n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1600, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCp := normCorrPlus_bounds hn
  have hCp1 : normCorrPlus n ≤ 1 := by
    have hsq := sq_le_sqrt_two_pow hn16
    have h1 : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have h2 : 1600 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hCp_nn : 0 ≤ normCorrPlus n :=
    (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
  rw [inner_plusState_ctqwEigenstatePlus_eq hn, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hR : ‖1 / Real.sqrt ((2 : ℝ) ^ n)‖ = 1 / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hR]
  have hdiff_nn : 0 ≤ 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 := by
    have hle : Real.sqrt (2 - normCorrPlus n) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv := div_le_div_of_nonneg_left zero_le_one
      (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 2 - normCorrPlus n)) hle
    linarith
  have hdiff_le : 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 ≤ normCorrPlus n := by
    have hprod : (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
        (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2) =
        normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
      calc
        (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
            (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2)
            = (1 / Real.sqrt (2 - normCorrPlus n)) ^ 2 - (1 / Real.sqrt 2) ^ 2 := by ring
        _ = 1 / (2 - normCorrPlus n) - 1 / 2 := by
              rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_pow, one_pow,
                Real.sq_sqrt (by norm_num)]
        _ = normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
              field_simp [show (2 : ℝ) - normCorrPlus n ≠ 0 by linarith]; ring
    have hsum_ge : (1 : ℝ) ≤ 1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2 := by
      have h1 : Real.sqrt (2 - normCorrPlus n) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h3 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt (2 - normCorrPlus n) :=
        div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) h1
      have h4 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h2
      linarith
    have hrhs : normCorrPlus n / (2 * (2 - normCorrPlus n)) ≤ normCorrPlus n :=
      div_le_self hCp_nn (by linarith)
    nlinarith
  rw [abs_of_nonneg hdiff_nn]
  linarith [show 1600 * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 1600 / Real.sqrt ((2 : ℝ) ^ n) by ring]

/-- Sharp `O(2^{-n/2})` eigenstate overlap `⟨+^n | ψ_-⟩ = 1 / √2 + O(2^{-n/2})`. -/
theorem inner_plusState_ctqwEigenstateMinus_asymptotic :
    (fun n : ℕ ↦ inner ℂ (plusState n) (ctqwEigenstateMinus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ))
      =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) ^ n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4200, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
  have hCm := normCorrMinus_bounds hn
  rw [inner_plusState_ctqwEigenstateMinus_eq hn, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hR : ‖1 / Real.sqrt ((2 : ℝ) ^ n)‖ = 1 / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hR]
  have hdiff_nn : 0 ≤ 1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n) := by
    have hle : Real.sqrt 2 ≤ Real.sqrt (2 + normCorrMinus n) :=
      Real.sqrt_le_sqrt (by linarith [hCm.1])
    have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hle
    linarith
  have hdiff_le : 1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n) ≤ normCorrMinus n := by
    have hprod : (1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n)) *
        (1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n)) =
        normCorrMinus n / (2 * (2 + normCorrMinus n)) := by
      calc
        (1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n)) *
            (1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n))
            = (1 / Real.sqrt 2) ^ 2 - (1 / Real.sqrt (2 + normCorrMinus n)) ^ 2 := by ring
        _ = 1 / 2 - 1 / (2 + normCorrMinus n) := by
              rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow,
                Real.sq_sqrt (by linarith [hCm.1])]
        _ = normCorrMinus n / (2 * (2 + normCorrMinus n)) := by
              field_simp [show (2 : ℝ) + normCorrMinus n ≠ 0 by linarith [hCm.1]]; ring
    have hsum_ge : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n) := by
      have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h4 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h2
      have hnn : 0 ≤ 1 / Real.sqrt (2 + normCorrMinus n) := by positivity
      linarith
    have hrhs : normCorrMinus n / (2 * (2 + normCorrMinus n)) ≤ normCorrMinus n / 4 :=
      div_le_div_of_nonneg_left hCm.1 (by norm_num) (by linarith [hCm.1])
    nlinarith
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  linarith [show 4200 * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 4200 / Real.sqrt ((2 : ℝ) ^ n) by ring]

lemma inner_ket_zero_ctqwEigenstatePlus_bound {n : ℕ} (hn : 600 ≤ n) :
    ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
      (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)‖ ≤
      4000 / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS1 : 0 < invMoment n 1 := invMoment_pos (p := 1) hn1
  have hdp := deltaPlus_pos hn1
  have hCp := normCorrPlus_bounds hn
  have hCp1 : normCorrPlus n ≤ 1 / 2 := by
    have hsq := sq_le_sqrt_two_pow hn16
    have h1 : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have h2 : 1600 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hCp_nn : 0 ≤ normCorrPlus n :=
    (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
  rw [ctqwEigenstatePlus_eq, inner_ket_zero_ctqwEigenstate n (alphaStar_pos hn1) 0,
    secularNormSq_plus_eq hn1, inv_sq_deltaPlus_eq hn1, alphaStar_eq_half_invMoment_one,
    eigenSign_eq]
  have hsign : (if (0 : Fin (n + 1)).val = 1 then (-1 : ℝ) else 1) = 1 := by simp
  rw [hsign, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Compare (2 - normCorrPlus n) * secRemPlus n (deltaPlus n) to invMoment n 2 / 2:
  set A : ℝ := (2 - normCorrPlus n) * secRemPlus n (deltaPlus n)
  set B : ℝ := invMoment n 2 / 2
  have hsec_err : |secRemPlus n (deltaPlus n) - invMoment n 2 / 4| ≤
      (invMoment n 3 / 4) * ctqwXi n := by
    have h1 := (secRemPlus_err_le n hdp.le).1
    have hdp_hi := deltaPlus_lt_two_xi hn16
    have hS3 : 0 < invMoment n 3 := invMoment_pos (p := 3) hn1
    have hsec_le : secRemPlus n (deltaPlus n) ≤ invMoment n 2 / 4 := by
      rw [secRemPlus_eq, invMoment_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hden : 4 * (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
      have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
      linarith
    rw [abs_le]
    constructor <;> nlinarith
  have hAB_err : |A - B| ≤ B * (2000 / Real.sqrt ((2 : ℝ) ^ n)) := by
    have hsplit : A - B = 2 * (secRemPlus n (deltaPlus n) - invMoment n 2 / 4) -
        normCorrPlus n * secRemPlus n (deltaPlus n) := by simp only [A, B]; ring
    have hrat_hi : invMoment n 3 / invMoment n 2 ≤ 512 / (n : ℝ) :=
      invMoment_three_div_two_le hn
    have hsec_le : secRemPlus n (deltaPlus n) ≤ invMoment n 2 / 4 := by
      rw [abs_le] at hsec_err
      rw [secRemPlus_eq, invMoment_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hden : 4 * (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + deltaPlus n) := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) (by positivity) hden
      have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
      linarith
    have hpart1 : 2 * |secRemPlus n (deltaPlus n) - invMoment n 2 / 4| ≤
        B * (1024 / Real.sqrt ((2 : ℝ) ^ n)) := by
      have h1 : 2 * |secRemPlus n (deltaPlus n) - invMoment n 2 / 4| ≤
          B * ((invMoment n 3 / invMoment n 2) * ctqwXi n) := by
        have hrew : B * ((invMoment n 3 / invMoment n 2) * ctqwXi n) =
            (invMoment n 3 / 2) * ctqwXi n := by
          simp only [B]; field_simp [hS2.ne']
        linarith
      have h2 : (invMoment n 3 / invMoment n 2) * ctqwXi n ≤ 1024 / Real.sqrt ((2 : ℝ) ^ n) := by
        have hmul := mul_le_mul hrat_hi (ctqwXi_le hn16) (ctqwXi_pos hn1).le (by positivity)
        have hsim : (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
            1024 / Real.sqrt ((2 : ℝ) ^ n) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith, show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
          norm_num
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hpart2 : |normCorrPlus n * secRemPlus n (deltaPlus n)| ≤
        B * (800 / Real.sqrt ((2 : ℝ) ^ n)) := by
      rw [abs_of_nonneg (mul_nonneg hCp_nn (secRemPlus_pos hn1).le)]
      have h1 : normCorrPlus n * secRemPlus n (deltaPlus n) ≤
          (1600 / Real.sqrt ((2 : ℝ) ^ n)) * (B / 2) := by
        have : secRemPlus n (deltaPlus n) ≤ B / 2 := by simp only [B]; linarith
        exact mul_le_mul hCp.2 this (secRemPlus_pos hn1).le (by positivity)
      linarith [show (1600 / Real.sqrt ((2 : ℝ) ^ n)) * (B / 2) =
          B * (800 / Real.sqrt ((2 : ℝ) ^ n)) by ring]
    rw [hsplit]
    calc
      |2 * (secRemPlus n (deltaPlus n) - invMoment n 2 / 4) -
          normCorrPlus n * secRemPlus n (deltaPlus n)|
          ≤ |2 * (secRemPlus n (deltaPlus n) - invMoment n 2 / 4)| +
            |normCorrPlus n * secRemPlus n (deltaPlus n)| := abs_sub _ _
      _ = 2 * |secRemPlus n (deltaPlus n) - invMoment n 2 / 4| +
            |normCorrPlus n * secRemPlus n (deltaPlus n)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ B * (1024 / Real.sqrt ((2 : ℝ) ^ n)) + B * (800 / Real.sqrt ((2 : ℝ) ^ n)) :=
            add_le_add hpart1 hpart2
      _ ≤ B * (2000 / Real.sqrt ((2 : ℝ) ^ n)) := by
            have : (0 : ℝ) ≤ B / Real.sqrt ((2 : ℝ) ^ n) := by positivity
            linarith [show B * (1024 / Real.sqrt ((2 : ℝ) ^ n)) +
              B * (800 / Real.sqrt ((2 : ℝ) ^ n)) =
                1824 * (B / Real.sqrt ((2 : ℝ) ^ n)) by ring,
              show B * (2000 / Real.sqrt ((2 : ℝ) ^ n)) =
                2000 * (B / Real.sqrt ((2 : ℝ) ^ n)) by ring]
  have hBpos : 0 < B := by simp only [B]; linarith
  have hA_lo : B / 2 ≤ A := by
    have hsq := sq_le_sqrt_two_pow hn16
    have h1 : 2000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 2000 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have h2 : 2000 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [abs_le] at hAB_err
    nlinarith
  have hApos : 0 < A := by linarith
  have hrew : (1 / 2 : ℝ) * invMoment n 1 / Real.sqrt A -
      1 / Real.sqrt 2 * (invMoment n 1 / Real.sqrt (invMoment n 2)) =
      ((1 / 2 : ℝ) * invMoment n 1 / Real.sqrt B) * (Real.sqrt B / Real.sqrt A - 1) := by
    have hsqB : Real.sqrt B = Real.sqrt (invMoment n 2) / Real.sqrt 2 := by
      simp only [B, Real.sqrt_div hS2.le]
    rw [hsqB]
    have h1 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
    have h2 : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr hS2).ne'
    have h3 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity)]
  have hpref : (1 / 2 : ℝ) * invMoment n 1 / Real.sqrt B ≤ 1 := by
    have hsqB : Real.sqrt B = Real.sqrt (invMoment n 2) / Real.sqrt 2 := by
      simp only [B, Real.sqrt_div hS2.le]
    rw [hsqB]
    have hrat := invMoment_one_div_sqrt_invMoment_two_le_one hn1
    have h1 : (1 / 2 : ℝ) * invMoment n 1 / (Real.sqrt (invMoment n 2) / Real.sqrt 2) =
        (Real.sqrt 2 / 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) := by
      have h2 : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr hS2).ne'
      field_simp [h2]
    rw [h1]
    have hsq2 : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    nlinarith [show 0 ≤ invMoment n 1 / Real.sqrt (invMoment n 2) by positivity]
  have hratio_err : |Real.sqrt B / Real.sqrt A - 1| ≤ 4000 / Real.sqrt ((2 : ℝ) ^ n) := by
    have hdiff : Real.sqrt B / Real.sqrt A - 1 =
        (B - A) / (Real.sqrt A * (Real.sqrt B + Real.sqrt A)) := by
      have h1 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
      have h2 : Real.sqrt B + Real.sqrt A ≠ 0 := by positivity
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hApos.le
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      field_simp [h1, h2]
      nlinarith
    have hden_pos : 0 < Real.sqrt A * (Real.sqrt B + Real.sqrt A) :=
      mul_pos (Real.sqrt_pos.mpr hApos)
        (add_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos))
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos hden_pos]
    have hden_ge : B / 2 ≤ Real.sqrt A * (Real.sqrt B + Real.sqrt A) := by
      have : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
    calc
      |A - B| / (Real.sqrt A * (Real.sqrt B + Real.sqrt A))
          ≤ (B * (2000 / Real.sqrt ((2 : ℝ) ^ n))) / (B / 2) :=
            (div_le_div_of_nonneg_right hAB_err (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = 4000 / Real.sqrt ((2 : ℝ) ^ n) := by
            field_simp [hBpos.ne', show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]; ring
  exact (mul_le_mul hpref hratio_err (abs_nonneg _) zero_le_one).trans (by linarith)

lemma inner_ket_zero_ctqwEigenstateMinus_bound {n : ℕ} (hn : 600 ≤ n) :
    ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) +
      (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)‖ ≤
      10000 / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS2 : 0 < invMoment n 2 := invMoment_pos (p := 2) hn1
  have hS1 : 0 < invMoment n 1 := invMoment_pos (p := 1) hn1
  rcases deltaMinus_mem hn1 with ⟨hdm0, _⟩
  have hCm := normCorrMinus_bounds hn
  rw [ctqwEigenstateMinus_eq, inner_ket_zero_ctqwEigenstate n (alphaStar_pos hn1) _,
    secularNormSq_minus_eq hn1, inv_sq_deltaMinus_eq hn1, alphaStar_eq_half_invMoment_one,
    eigenSign_eq]
  have hval1 : (⟨min 1 n, by omega⟩ : Fin (n + 1)).val = 1 := by simp; omega
  have hsign : (if (⟨min 1 n, by omega⟩ : Fin (n + 1)).val = 1 then (-1 : ℝ) else 1) = -1 := by
    rw [hval1]; norm_num
  rw [hsign, neg_one_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  set A : ℝ := (2 + normCorrMinus n) * secRemMinus n (deltaMinus n)
  set B : ℝ := invMoment n 2 / 2
  have hBpos : 0 < B := by simp only [B]; linarith
  have hsec_lo : invMoment n 2 / 4 ≤ secRemMinus n (deltaMinus n) := by
    rw [secRemMinus_eq, invMoment_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden_pos : 0 < 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) := by nlinarith
    have hden : 2 * (k : ℝ) * (2 * (k : ℝ) - deltaMinus n) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (binomProb_nonneg n k) hden_pos hden
    have heq : binomProb n k / (k : ℝ) ^ 2 / 4 = binomProb n k / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  have hA_ge_B : B ≤ A := by
    have : 2 * (invMoment n 2 / 4) ≤ (2 + normCorrMinus n) * secRemMinus n (deltaMinus n) :=
      mul_le_mul (by linarith [hCm.1]) hsec_lo (by positivity) (by linarith [hCm.1])
    simp only [A, B]; linarith
  have hApos : 0 < A := by linarith
  have hsec_err : secRemMinus n (deltaMinus n) - invMoment n 2 / 4 ≤
      (invMoment n 3 / 4) * ctqwXi n := by
    have hdm_hi := deltaMinus_lt_xi hn1
    have hxi8 := ctqwXi_le_eighth hn16
    have h2 := (secRemMinus_err_le n hdm0.le (by linarith)).2
    have hS3 : 0 ≤ invMoment n 3 := (invMoment_pos (p := 3) hn1).le
    have hdm_sq : deltaMinus n ^ 2 ≤ deltaMinus n := by nlinarith
    nlinarith
  have hAB_err : A - B ≤ B * (5000 / Real.sqrt ((2 : ℝ) ^ n)) := by
    have hrat_hi : invMoment n 3 / invMoment n 2 ≤ 512 / (n : ℝ) :=
      invMoment_three_div_two_le hn
    have hsec_hi : secRemMinus n (deltaMinus n) ≤ B := by
      have h1 : (invMoment n 3 / 4) * ctqwXi n ≤ invMoment n 2 / 4 := by
        have hxi_nn := (ctqwXi_pos hn1).le
        have hxi8 := ctqwXi_le_eighth hn16
        have hrat1 : invMoment n 3 / invMoment n 2 ≤ 1 := by
          have : 512 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        have hS3_le : invMoment n 3 ≤ invMoment n 2 := by
          rwa [div_le_one hS2] at hrat1
        have hS3_nn := (invMoment_pos (p := 3) hn1).le
        nlinarith
      simp only [B]; linarith
    have hsplit : A - B = 2 * (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) +
        normCorrMinus n * secRemMinus n (deltaMinus n) := by simp only [A, B]; ring
    have hpart1 : 2 * (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) ≤
        B * (1024 / Real.sqrt ((2 : ℝ) ^ n)) := by
      have h1 : 2 * (secRemMinus n (deltaMinus n) - invMoment n 2 / 4) ≤
          B * ((invMoment n 3 / invMoment n 2) * ctqwXi n) := by
        have hrew : B * ((invMoment n 3 / invMoment n 2) * ctqwXi n) =
            (invMoment n 3 / 2) * ctqwXi n := by
          simp only [B]; field_simp [hS2.ne']
        linarith
      have h2 : (invMoment n 3 / invMoment n 2) * ctqwXi n ≤ 1024 / Real.sqrt ((2 : ℝ) ^ n) := by
        have hmul := mul_le_mul hrat_hi (ctqwXi_le hn16) (ctqwXi_pos hn1).le (by positivity)
        have hsim : (512 / (n : ℝ)) * (2 * (n : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
            1024 / Real.sqrt ((2 : ℝ) ^ n) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith, show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
          norm_num
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hBpos.le)
    have hpart2 : normCorrMinus n * secRemMinus n (deltaMinus n) ≤
        B * (4200 / Real.sqrt ((2 : ℝ) ^ n)) := by
      have hmul := mul_le_mul hCm.2 hsec_hi (secRemMinus_pos hn1).le (by positivity)
      linarith [show (4200 / Real.sqrt ((2 : ℝ) ^ n)) * B =
          B * (4200 / Real.sqrt ((2 : ℝ) ^ n)) by ring]
    rw [hsplit]
    -- Wait: 1024 + 4200 = 5224, tighten using normCorrMinus * (B/2) or raise constant!
    -- Even better: secRemMinus ≤ 3/4 * B, so 4200 * 3/4 = 3150, 1024 + 3150 = 4174 ≤ 5000!
    have hsec_hi' : secRemMinus n (deltaMinus n) ≤ (3 / 4 : ℝ) * B := by
      have hxi_nn := (ctqwXi_pos hn1).le
      have hxi8 := ctqwXi_le_eighth hn16
      have hrat1 : invMoment n 3 / invMoment n 2 ≤ 1 := by
        have : 512 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hS3_le : invMoment n 3 ≤ invMoment n 2 := (div_le_one hS2).mp hrat1
      have hS3_nn := (invMoment_pos (p := 3) hn1).le
      simp only [B]; nlinarith
    have hpart2' : normCorrMinus n * secRemMinus n (deltaMinus n) ≤
        B * (3150 / Real.sqrt ((2 : ℝ) ^ n)) := by
      have hmul := mul_le_mul hCm.2 hsec_hi' (secRemMinus_pos hn1).le (by positivity)
      linarith [show (4200 / Real.sqrt ((2 : ℝ) ^ n)) * ((3 / 4 : ℝ) * B) =
          B * (3150 / Real.sqrt ((2 : ℝ) ^ n)) by ring]
    have hnn : (0 : ℝ) ≤ B / Real.sqrt ((2 : ℝ) ^ n) := by positivity
    linarith [show B * (1024 / Real.sqrt ((2 : ℝ) ^ n)) + B * (3150 / Real.sqrt ((2 : ℝ) ^ n)) =
        4174 * (B / Real.sqrt ((2 : ℝ) ^ n)) by ring,
      show B * (5000 / Real.sqrt ((2 : ℝ) ^ n)) =
        5000 * (B / Real.sqrt ((2 : ℝ) ^ n)) by ring]
  have hrew : -((1 / 2 : ℝ) * invMoment n 1) / Real.sqrt A +
      1 / Real.sqrt 2 * (invMoment n 1 / Real.sqrt (invMoment n 2)) =
      ((1 / 2 : ℝ) * invMoment n 1 / Real.sqrt B) * (1 - Real.sqrt B / Real.sqrt A) := by
    have hsqB : Real.sqrt B = Real.sqrt (invMoment n 2) / Real.sqrt 2 := by
      simp only [B, Real.sqrt_div hS2.le]
    rw [hsqB]
    have h1 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
    have h2 : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr hS2).ne'
    have h3 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity)]
  have hpref : (1 / 2 : ℝ) * invMoment n 1 / Real.sqrt B ≤ 1 := by
    have hsqB : Real.sqrt B = Real.sqrt (invMoment n 2) / Real.sqrt 2 := by
      simp only [B, Real.sqrt_div hS2.le]
    rw [hsqB]
    have hrat := invMoment_one_div_sqrt_invMoment_two_le_one hn1
    have h1 : (1 / 2 : ℝ) * invMoment n 1 / (Real.sqrt (invMoment n 2) / Real.sqrt 2) =
        (Real.sqrt 2 / 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) := by
      have h2 : Real.sqrt (invMoment n 2) ≠ 0 := (Real.sqrt_pos.mpr hS2).ne'
      field_simp [h2]
    rw [h1]
    have hsq2 : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    nlinarith [show 0 ≤ invMoment n 1 / Real.sqrt (invMoment n 2) by positivity]
  have hratio_err : |1 - Real.sqrt B / Real.sqrt A| ≤ 10000 / Real.sqrt ((2 : ℝ) ^ n) := by
    have hdiff : 1 - Real.sqrt B / Real.sqrt A =
        (A - B) / (Real.sqrt A * (Real.sqrt A + Real.sqrt B)) := by
      have h1 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
      have h2 : Real.sqrt A + Real.sqrt B ≠ 0 := by positivity
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hApos.le
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      field_simp [h1, h2]
      nlinarith
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    have hden_ge : B ≤ Real.sqrt A * (Real.sqrt A + Real.sqrt B) := by
      have : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
    calc
      (A - B) / (Real.sqrt A * (Real.sqrt A + Real.sqrt B))
          ≤ (B * (5000 / Real.sqrt ((2 : ℝ) ^ n))) / B :=
            (div_le_div_of_nonneg_right hAB_err (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) hBpos hden_ge)
      _ = 5000 / Real.sqrt ((2 : ℝ) ^ n) := by
            field_simp [hBpos.ne', show Real.sqrt ((2 : ℝ) ^ n) ≠ 0 by positivity]
      _ ≤ 10000 / Real.sqrt ((2 : ℝ) ^ n) :=
            div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  exact (mul_le_mul hpref hratio_err (abs_nonneg _) zero_le_one).trans (by linarith)


/-- Formalization Note disproof (Appendix B, Eqs. B7 & B9, `main.tex:635,643`):
`|⟨+^n | ψ_+⟩| - 1 / √2` is NOT `O(2^{-n})` (it is `Θ(2^{-n/2})`). -/
theorem eqB7_overlap_error_not_isBigO_two_pow_neg :
    ¬ ((fun n : ℕ ↦ ‖inner ℂ (plusState n) (ctqwEigenstatePlus n)‖ - 1 / Real.sqrt 2) =O[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N0, hN0⟩
  let n : ℕ := max (max N0 600) (Nat.ceil (480 * max C 0) + 1)
  have hn600 : 600 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnBig : Nat.ceil (480 * max C 0) + 1 ≤ n := le_max_right _ _
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hCp := normCorrPlus_bounds hn600
  have hCp_nn : 0 ≤ normCorrPlus n :=
    (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
  have hCp1 : normCorrPlus n ≤ 1 := by
    have h1 : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
    have h2 : 1600 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hlo : (1 / 480 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤
      ‖inner ℂ (plusState n) (ctqwEigenstatePlus n)‖ - 1 / Real.sqrt 2 := by
    rw [inner_plusState_ctqwEigenstatePlus_eq hn600, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith)))]
    have hprod : (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
        (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2) =
        normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
      calc
        (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
            (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2)
            = (1 / Real.sqrt (2 - normCorrPlus n)) ^ 2 - (1 / Real.sqrt 2) ^ 2 := by ring
        _ = 1 / (2 - normCorrPlus n) - 1 / 2 := by
              rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_pow, one_pow,
                Real.sq_sqrt (by norm_num)]
        _ = normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
              field_simp [show (2 : ℝ) - normCorrPlus n ≠ 0 by linarith]; ring
    have hsum_le : 1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2 ≤ 2 := by
      have h1 : 1 / Real.sqrt (2 - normCorrPlus n) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
        exact Real.one_le_sqrt.mpr (by linarith)
      have h2 : 1 / Real.sqrt 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have hrhs_ge : normCorrPlus n / 4 ≤ normCorrPlus n / (2 * (2 - normCorrPlus n)) :=
      div_le_div_of_nonneg_left hCp_nn (by linarith) (by linarith)
    have hdiff_nn : 0 ≤ 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 := by
      have hle : Real.sqrt (2 - normCorrPlus n) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hle]
    have hge8 : normCorrPlus n / 8 ≤ 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 := by
      nlinarith
    linarith [hCp.1,
      show (1 / 60 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) / 8 =
        (1 / 480 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) by ring]
  have hup := hN0 n hnN0
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hR : ‖(2 : ℝ) ^ (-(n : ℤ))‖ = 1 / (2 : ℝ) ^ n := by
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg, zpow_natCast, one_div]
  rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤
    (1 / 480) / Real.sqrt ((2 : ℝ) ^ n)).trans hlo),
    hR] at hup
  have hcontra : Real.sqrt ((2 : ℝ) ^ n) ≤ 480 * max C 0 := by
    have h1 : (1 / 480 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) ≤ max C 0 * (1 / (2 : ℝ) ^ n) :=
      hlo.trans (hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt h2n.le
    have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 480 * (2 : ℝ) ^ n by positivity)
    have hL : (1 / 480 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) * (480 * (2 : ℝ) ^ n) =
        Real.sqrt ((2 : ℝ) ^ n) := by
      field_simp [(Real.sqrt_pos.mpr h2n).ne', h2n.ne']
      nlinarith
    have hR' : max C 0 * (1 / (2 : ℝ) ^ n) * (480 * (2 : ℝ) ^ n) = 480 * max C 0 := by
      field_simp [h2n.ne']
    linarith
  have hbig : 480 * max C 0 < Real.sqrt ((2 : ℝ) ^ n) := by
    have h1 : 480 * max C 0 + 1 ≤ (n : ℝ) := by
      have : (Nat.ceil (480 * max C 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnBig
      linarith [Nat.le_ceil (480 * max C 0)]
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  linarith

end Papers.arxiv_2403_15540
