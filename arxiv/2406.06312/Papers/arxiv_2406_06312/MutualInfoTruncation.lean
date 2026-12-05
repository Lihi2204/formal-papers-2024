module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MutualInfoCoupling

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Three-Counter Truncation Bound (`L786`) for Mutual Information Estimation

Formalization of the simultaneous non-saturation probability `miTruncProbLt`, the conditioned
truncated counter expectation `miTruncDiffExpect`, and the 3-counter truncation error bound
`lem_mor_bias_mi` (`EntropyPaper.tex`, line 786).

## Main declarations

- `miTruncProbLt`, `miTruncProbLt_ge_one_sub`, `miTruncProbLt_ge_five_eighths`.
- `miTruncDiffExpect`, `lem_mor_bias_mi`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Simultaneous Non-Saturation Probability and Truncation Bound -/

section TruncationBound

/-- Simultaneous non-saturation probability
`Pr(C_{N_X}^∞ < 2M ∧ C_{N_Y}^∞ < 2M ∧ C_{N_{XY}}^∞ < 2M)`. -/
def miTruncProbLt {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) : ℝ :=
  ∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
    (miInfEpochDist M p (kx, ky, kxy)).toReal

lemma miTruncProbLt_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) :
    miTruncProbLt M p =
      ∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
        (miInfEpochDist M p (kx, ky, kxy)).toReal := by
  rfl

/-- Conditioned expectation `E[C_{N_X}^∞ + C_{N_Y}^∞ - C_{N_{XY}}^∞ | max < 2M]`. -/
def miTruncDiffExpect {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) : ℝ :=
  (∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
    ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal) /
    miTruncProbLt M p

lemma miTruncDiffExpect_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) :
    miTruncDiffExpect M p =
      (∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
        ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal) /
        miTruncProbLt M p := by
  rfl

private lemma pmf_summable_toReal' {α : Type*} (q : PMF α) :
    Summable fun a ↦ (q a).toReal :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

private lemma pmf_tsum_toReal_one {α : Type*} (q : PMF α) :
    ∑' a : α, (q a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a ↦ PMF.apply_ne_top q a), q.tsum_coe, ENNReal.toReal_one]

private lemma tsum_cube_complement_eq {f : ℕ × ℕ × ℕ → ℝ} (hf : Summable f) (L : ℕ) :
    (∑' k : ℕ × ℕ × ℕ, f k) =
      (∑ kx ∈ Finset.range L, ∑ ky ∈ Finset.range L, ∑ kxy ∈ Finset.range L, f (kx, ky, kxy)) +
        ∑' k : ℕ × ℕ × ℕ, if L ≤ k.1 ∨ L ≤ k.2.1 ∨ L ≤ k.2.2 then f k else 0 := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range L).product ((Finset.range L).product (Finset.range L))
  have hs_iff : ∀ k : ℕ × ℕ × ℕ, k ∉ S ↔ (L ≤ k.1 ∨ L ≤ k.2.1 ∨ L ≤ k.2.2) := fun k ↦ by
    simp only [S, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, not_and_or,
      not_lt]
  have h1 : ∑ k ∈ S, f k =
      ∑ kx ∈ Finset.range L, ∑ ky ∈ Finset.range L, ∑ kxy ∈ Finset.range L, f (kx, ky, kxy) := by
    simp only [S, Finset.product_eq_sprod, Finset.sum_product]
  have h2 := hf.sum_add_tsum_compl (s := S)
  have hcompl : (∑' x : ↥(S : Set (ℕ × ℕ × ℕ))ᶜ, f x) =
      ∑' k : ℕ × ℕ × ℕ, if L ≤ k.1 ∨ L ≤ k.2.1 ∨ L ≤ k.2.2 then f k else 0 := by
    rw [tsum_subtype (S : Set (ℕ × ℕ × ℕ))ᶜ f]
    refine tsum_congr fun k ↦ ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_compl_iff, Finset.mem_coe, hs_iff]
  linarith

private lemma tsum_map_weight_ind_ge {α : Type*} (q : PMF α) (g : α → ℕ) (L : ℕ)
    (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hsumm : Summable fun m : ℕ ↦ w m * (q.map g m).toReal)
    (hs_a : Summable fun a : α ↦ w (g a) * (q a).toReal) :
    (∑' a : α, if L ≤ g a then w (g a) * (q a).toReal else 0) =
      ∑' m : ℕ, if L ≤ m then w m * (q.map g m).toReal else 0 := by
  have hna : ∀ a, 0 ≤ if L ≤ g a then w (g a) * (q a).toReal else 0 := fun _ ↦ by
    split_ifs <;> [exact mul_nonneg (hw _) ENNReal.toReal_nonneg; exact le_rfl]
  have hnm : ∀ m, 0 ≤ if L ≤ m then w m * (q.map g m).toReal else 0 := fun _ ↦ by
    split_ifs <;> [exact mul_nonneg (hw _) ENNReal.toReal_nonneg; exact le_rfl]
  have h1 : Summable fun a : α ↦ if L ≤ g a then w (g a) * (q a).toReal else 0 :=
    hs_a.of_nonneg_of_le hna fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw _) ENNReal.toReal_nonneg]
  have h2 : Summable fun m : ℕ ↦ if L ≤ m then w m * (q.map g m).toReal else 0 :=
    hsumm.of_nonneg_of_le hnm fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw _) ENNReal.toReal_nonneg]
  have henn : (∑' a : α, ENNReal.ofReal (if L ≤ g a then w (g a) * (q a).toReal else 0)) =
      ∑' m : ℕ, ENNReal.ofReal (if L ≤ m then w m * (q.map g m).toReal else 0) := by
    have hL : (∑' a : α, ENNReal.ofReal (if L ≤ g a then w (g a) * (q a).toReal else 0)) =
        ∑' a : α, if L ≤ g a then ENNReal.ofReal (w (g a)) * q a else 0 :=
      tsum_congr fun a ↦ by
        split_ifs
        · rw [ENNReal.ofReal_mul (hw _), ENNReal.ofReal_toReal (PMF.apply_ne_top q a)]
        · simp
    have hR : (∑' m : ℕ, ENNReal.ofReal (if L ≤ m then w m * (q.map g m).toReal else 0)) =
        ∑' m : ℕ, if L ≤ m then ENNReal.ofReal (w m) * q.map g m else 0 :=
      tsum_congr fun m ↦ by
        split_ifs
        · rw [ENNReal.ofReal_mul (hw _), ENNReal.ofReal_toReal (PMF.apply_ne_top _ m)]
        · simp
    rw [hL, hR]
    simp_rw [PMF.map_apply]
    trans ∑' m : ℕ, ∑' a : α, if L ≤ m ∧ m = g a then ENNReal.ofReal (w m) * q a else 0
    · rw [tsum_comm]
      refine tsum_congr fun a ↦ ?_
      by_cases hga : L ≤ g a
      · simp only [hga, ↓reduceIte]
        rw [tsum_eq_single (g a) (fun m hm ↦ by simp [hm])]
        simp [hga]
      · simp only [hga, ↓reduceIte]
        exact (tsum_eq_zero_iff.mpr fun m ↦ by
          by_cases hmg : m = g a
          · subst hmg; simp [hga]
          · simp [hmg]).symm
    · refine tsum_congr fun m ↦ ?_
      split_ifs with hm
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun a ↦ ?_
        simp only [hm, true_and]
        split_ifs <;> simp_all
      · simp [hm]
  have hto := congrArg ENNReal.toReal henn
  rw [← ENNReal.ofReal_tsum_of_nonneg hna h1, ← ENNReal.ofReal_tsum_of_nonneg hnm h2,
    ENNReal.toReal_ofReal (tsum_nonneg hna), ENNReal.toReal_ofReal (tsum_nonneg hnm)] at hto
  exact hto

private lemma tsum_map_ind_ge {α : Type*} (q : PMF α) (g : α → ℕ) (L : ℕ) :
    (∑' a : α, if L ≤ g a then (q a).toReal else 0) =
      ∑' m : ℕ, if L ≤ m then (q.map g m).toReal else 0 := by
  simpa using tsum_map_weight_ind_ge q g L (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by simpa using pmf_summable_toReal' (q.map g)) (by simpa using pmf_summable_toReal' q)

private lemma tsum_map_mul_ind_ge {α : Type*} (q : PMF α) (g : α → ℕ) (L : ℕ)
    (hsumm : Summable fun m : ℕ ↦ (m : ℝ) * (q.map g m).toReal) :
    (∑' a : α, if L ≤ g a then (g a : ℝ) * (q a).toReal else 0) =
      ∑' m : ℕ, if L ≤ m then (m : ℝ) * (q.map g m).toReal else 0 :=
  tsum_map_weight_ind_ge q g L (fun m ↦ (m : ℝ)) (fun m ↦ Nat.cast_nonneg m) hsumm
    (tsum_map_nat_mul_eq q g hsumm).1

private lemma infCounterEpochDist_tail_prob_rpow_le {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    (∑' k : ℕ, if 2 * clockStates K c ≤ k then (infCounterEpochDist (clockStates K c) p k).toReal
      else 0) ≤ (2 : ℝ) ^ (-((clockStates K c - 1 : ℕ) : ℤ)) ∧
      (2 : ℝ) ^ (-((clockStates K c - 1 : ℕ) : ℤ)) ≤ (K : ℝ) ^ (-c) := by
  set M := clockStates K c
  have hM2 : 2 ≤ M := clockStates_ge_two hK (by linarith)
  have htail := infCounterEpochDist_tail_prob_le hM2 (by omega : 1 ≤ 2 * M) p
  rw [clockTimeMean_eq (by omega : 1 ≤ M)] at htail
  have hpow : ((2 : ℝ) ^ M - 2) * (2 : ℝ) ^ (-((2 * M - 1 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have h1 : (2 : ℝ) ^ M - 2 ≤ (2 : ℝ) ^ M := by linarith
    have h2 : (2 : ℝ) ^ (2 * M - 1) = (2 : ℝ) ^ M * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_add]; congr 1; omega
    calc ((2 : ℝ) ^ M - 2) * ((2 : ℝ) ^ (2 * M - 1))⁻¹
        ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (2 * M - 1))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 : ℝ) ^ (M - 1))⁻¹ := by
          rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h2M1_ge : (K : ℝ) ^ c ≤ (2 : ℝ) ^ (M - 1) := by
    have h2M_ge : 2 * (K : ℝ) ^ c ≤ (2 : ℝ) ^ M := two_pow_clockStates_ge
    have h2 : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M)]
    linarith
  have hK_le : (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) ≤ (K : ℝ) ^ (-c) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg hK_pos.le]
    exact inv_anti₀ (by positivity) h2M1_ge
  exact ⟨htail.trans hpow, hK_le⟩

private lemma one_sub_miTruncProbLt_le {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y)) :
    1 - miTruncProbLt M p ≤
      (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M (p.map Prod.fst) k).toReal else 0) +
      (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M (p.map Prod.snd) k).toReal else 0) +
      (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) := by
  have hsum_one := pmf_tsum_toReal_one (miInfEpochDist M p)
  have hsplit := tsum_cube_complement_eq (pmf_summable_toReal' (miInfEpochDist M p)) (2 * M)
  rw [hsum_one, ← miTruncProbLt_def] at hsplit
  have hsumm_ind : ∀ g : ℕ × ℕ × ℕ → ℕ,
      Summable fun k : ℕ × ℕ × ℕ ↦ if 2 * M ≤ g k then (miInfEpochDist M p k).toReal else 0 :=
    fun g ↦ (pmf_summable_toReal' (miInfEpochDist M p)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hsumm_Pge : Summable fun k : ℕ × ℕ × ℕ ↦
      if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then (miInfEpochDist M p k).toReal
      else 0 :=
    (pmf_summable_toReal' (miInfEpochDist M p)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hPge_le : (∑' k : ℕ × ℕ × ℕ,
      if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then (miInfEpochDist M p k).toReal
      else 0) ≤
      (∑' k : ℕ × ℕ × ℕ, if 2 * M ≤ k.1 then (miInfEpochDist M p k).toReal else 0) +
      (∑' k : ℕ × ℕ × ℕ, if 2 * M ≤ k.2.1 then (miInfEpochDist M p k).toReal else 0) +
      (∑' k : ℕ × ℕ × ℕ, if 2 * M ≤ k.2.2 then (miInfEpochDist M p k).toReal else 0) := by
    rw [← (hsumm_ind (fun k ↦ k.1)).tsum_add (hsumm_ind (fun k ↦ k.2.1)),
      ← ((hsumm_ind (fun k ↦ k.1)).add (hsumm_ind (fun k ↦ k.2.1))).tsum_add
        (hsumm_ind (fun k ↦ k.2.2))]
    refine hsumm_Pge.tsum_le_tsum (fun k ↦ ?_)
      (((hsumm_ind (fun k ↦ k.1)).add (hsumm_ind (fun k ↦ k.2.1))).add
        (hsumm_ind (fun k ↦ k.2.2)))
    have hnn : 0 ≤ (miInfEpochDist M p k).toReal := ENNReal.toReal_nonneg
    by_cases h1 : 2 * M ≤ k.1 <;> by_cases h2 : 2 * M ≤ k.2.1 <;>
      by_cases h3 : 2 * M ≤ k.2.2 <;> simp [h1, h2, h3]
  rw [tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.1) (2 * M), miInfEpochDist_fst hM p,
    tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.1) (2 * M), miInfEpochDist_snd hM p,
    tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.2) (2 * M), miInfEpochDist_thd hM p]
    at hPge_le
  linarith

lemma miTruncProbLt_ge_one_sub {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c)
    (p : PMF (Fin n × Fin m)) :
    1 - 3 * ((n * m : ℕ) : ℝ) ^ (-c) ≤ miTruncProbLt (clockStates (n * m) c) p ∧
      miTruncProbLt (clockStates (n * m) c) p ≤ 1 := by
  set M := clockStates (n * m) c
  have hM4 : 4 ≤ M := four_le_clockStates_prod hn hm hc
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hsub := one_sub_miTruncProbLt_le (by omega : 2 ≤ M) p
  have ht1 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.fst)
  have ht2 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.snd)
  have ht3 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc p
  have hsplit := tsum_cube_complement_eq (pmf_summable_toReal' (miInfEpochDist M p)) (2 * M)
  rw [pmf_tsum_toReal_one, ← miTruncProbLt_def] at hsplit
  have hnn : 0 ≤ ∑' k : ℕ × ℕ × ℕ,
      if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then (miInfEpochDist M p k).toReal
      else 0 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  exact ⟨by linarith [ht1.1.trans ht1.2, ht2.1.trans ht2.2, ht3.1.trans ht3.2], by linarith⟩

lemma miTruncProbLt_ge_five_eighths {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c)
    (p : PMF (Fin n × Fin m)) :
    (5 / 8 : ℝ) ≤ miTruncProbLt (clockStates (n * m) c) p := by
  set M := clockStates (n * m) c
  have hM4 : 4 ≤ M := four_le_clockStates_prod hn hm hc
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hpow : (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) ≤ 1 / 8 := by
    rw [zpow_neg, zpow_natCast]
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (M - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 8) h8
  have hsub := one_sub_miTruncProbLt_le (by omega : 2 ≤ M) p
  have ht1 := (infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.fst)).1
  have ht2 := (infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.snd)).1
  have ht3 := (infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc p).1
  linarith

private lemma tail_moment_le_two_mul_add_one {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    (∑' k : ℕ, if 2 * clockStates K c ≤ k then
      (k : ℝ) * (infCounterEpochDist (clockStates K c) p k).toReal else 0) ≤
      (2 * (clockStates K c : ℝ) + 1) * (K : ℝ) ^ (-c) := by
  set M := clockStates K c
  have hM2 : 2 ≤ M := clockStates_ge_two hK (by linarith)
  have hM1 : 1 ≤ M := by omega
  have hprob := infCounterEpochDist_tail_prob_rpow_le hK hc p
  have hsumm_k := infCounterExpect_summable hM2 p
  have hsumm_pmf := pmf_summable_toReal' (infCounterEpochDist M p)
  have htail_eq :
      (∑' k : ℕ, if 2 * M ≤ k then (k : ℝ) * (infCounterEpochDist M p k).toReal else 0) =
      2 * (M : ℝ) * (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) +
        ∑' k : ℕ, if 2 * M + 1 ≤ k then
          ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0 := by
    have hs1 : Summable fun k : ℕ ↦
        if 2 * M ≤ k then 2 * (M : ℝ) * (infCounterEpochDist M p k).toReal else 0 :=
      (hsumm_pmf.mul_left (2 * (M : ℝ))).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hs2 : Summable fun k : ℕ ↦
        if 2 * M + 1 ≤ k then ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0 :=
      hsumm_k.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k (2 * M))
            ENNReal.toReal_nonneg
        · positivity
    rw [← tsum_mul_left]
    have hm_eq : (∑' k : ℕ, 2 * (M : ℝ) *
        if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) =
        ∑' k : ℕ, if 2 * M ≤ k then 2 * (M : ℝ) * (infCounterEpochDist M p k).toReal else 0 :=
      tsum_congr fun k ↦ by split_ifs <;> ring
    rw [hm_eq, ← hs1.tsum_add hs2]
    refine tsum_congr fun k ↦ ?_
    by_cases hk1 : 2 * M ≤ k
    · by_cases hk2 : 2 * M + 1 ≤ k
      · simp only [hk1, hk2, ↓reduceIte]
        have hcast : ((k - 2 * M : ℕ) : ℝ) = (k : ℝ) - 2 * (M : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]; ring
      · have hkeq : k = 2 * M := by omega
        subst hkeq; simp
    · have hk2 : ¬ (2 * M + 1 ≤ k) := by omega
      simp [hk1, hk2]
  have henn_extra :
      (∑' k : ℕ, ENNReal.ofReal (if 2 * M + 1 ≤ k then
        ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0)) =
      ∑' j : ℕ, ENNReal.ofReal
        (∑' k : ℕ, if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0) := by
    have hL : (∑' k : ℕ, ENNReal.ofReal (if 2 * M + 1 ≤ k then
        ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0)) =
        ∑' k : ℕ, if 2 * M + 1 ≤ k then
          ((k - 2 * M : ℕ) : ℝ≥0∞) * infCounterEpochDist M p k else 0 :=
      tsum_congr fun k ↦ by
        split_ifs
        · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
        · simp
    have hR : (∑' j : ℕ, ENNReal.ofReal
        (∑' k : ℕ, if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0)) =
        ∑' j : ℕ, ∑' k : ℕ, if 2 * M + 1 + j ≤ k then infCounterEpochDist M p k else 0 := by
      refine tsum_congr fun j ↦ ?_
      have hsub : Summable fun k : ℕ ↦
          if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0 :=
        hsumm_pmf.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsub]
      exact tsum_congr fun k ↦ by
        split_ifs <;> [exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ k); simp]
    rw [hL, hR, tsum_comm]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 * M + 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hfin : (∑' j : ℕ, if 2 * M + 1 + j ≤ k then infCounterEpochDist M p k else 0) =
          ∑ j ∈ Finset.range (k - 2 * M), infCounterEpochDist M p k := by
        rw [tsum_eq_sum (s := Finset.range (k - 2 * M)) (fun j hj ↦ by
          rw [Finset.mem_range, not_lt] at hj; simp [show ¬ (2 * M + 1 + j ≤ k) by omega])]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; simp [show 2 * M + 1 + j ≤ k by omega]
      rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · simp only [hk, ↓reduceIte]
      symm
      exact tsum_eq_zero_iff.mpr fun j ↦ by simp [show ¬ (2 * M + 1 + j ≤ k) by omega]
  have hsum_j : ∀ j : ℕ,
      (∑' k : ℕ, if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0) ≤
        ((2 : ℝ) ^ M * (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ))) * (1 / 2 : ℝ) ^ j := by
    intro j
    have ht := infCounterEpochDist_tail_prob_le hM2 (by omega : 1 ≤ 2 * M + 1 + j) p
    rw [clockTimeMean_eq hM1] at ht
    refine ht.trans ?_
    have hmean_le : (2 : ℝ) ^ M - 2 ≤ (2 : ℝ) ^ M := by linarith
    have hpow : (2 : ℝ) ^ (-((2 * M + 1 + j - 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ j := by
      rw [show 2 * M + 1 + j - 1 = 2 * M + j by omega, zpow_neg, zpow_natCast, pow_add,
        mul_inv, zpow_neg, zpow_natCast, one_div_pow, one_div]
    rw [hpow]
    calc ((2 : ℝ) ^ M - 2) * ((2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ j)
        ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hmean_le (by positivity)
      _ = _ := by ring
  have hsumm_extra_k : Summable fun k : ℕ ↦
      if 2 * M + 1 ≤ k then ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0 :=
    hsumm_k.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
      split_ifs <;> [exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k (2 * M))
        ENNReal.toReal_nonneg; positivity]
  have hsumm_j_rhs : Summable fun j : ℕ ↦
      ((2 : ℝ) ^ M * (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ))) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hsumm_j_lhs : Summable fun j : ℕ ↦
      ∑' k : ℕ, if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0 :=
    hsumm_j_rhs.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) hsum_j
  have hext_eq :
      (∑' k : ℕ, if 2 * M + 1 ≤ k then
        ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0) =
      ∑' j : ℕ, ∑' k : ℕ, if 2 * M + 1 + j ≤ k then (infCounterEpochDist M p k).toReal else 0 := by
    have hto := congrArg ENNReal.toReal henn_extra
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsumm_extra_k,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) hsumm_j_lhs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by split_ifs <;> positivity),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity)]
      at hto
    exact hto
  have hext_le :
      (∑' k : ℕ, if 2 * M + 1 ≤ k then
        ((k - 2 * M : ℕ) : ℝ) * (infCounterEpochDist M p k).toReal else 0) ≤
      (K : ℝ) ^ (-c) := by
    rw [hext_eq]
    refine (hsumm_j_lhs.tsum_le_tsum hsum_j hsumm_j_rhs).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    have hval : ((2 : ℝ) ^ M * (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ))) * (1 - 1 / 2 : ℝ)⁻¹ =
        (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) := by
      have hpow2 : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ M := by
        rw [← pow_add]; congr 1; omega
      have hpow1 : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hM1]
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, hpow2]
      norm_num
      field_simp [show (2 : ℝ) ^ M ≠ 0 by positivity, show (2 : ℝ) ^ (M - 1) ≠ 0 by positivity]
      linarith
    rw [hval]
    exact hprob.2
  have hprob_le : (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) ≤
      (K : ℝ) ^ (-c) := hprob.1.trans hprob.2
  rw [htail_eq]
  have h1 : 2 * (M : ℝ) * (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) ≤
      2 * (M : ℝ) * (K : ℝ) ^ (-c) :=
    mul_le_mul_of_nonneg_left hprob_le (by positivity)
  linarith

private lemma infCounterExpect_le_log_add_three {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    infCounterExpect (clockStates K c) p ≤ c * Real.logb 2 K + 3 := by
  let _ : Fintype X := Fintype.ofFinite X
  set M := clockStates K c
  have hM2 : 2 ≤ M := clockStates_ge_two hK (by linarith)
  have hlogM := clockTimeLogMean_le hM2
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 K + 2 := clockStates_le_logb_add_two hK (by linarith)
  have hsumm_x : Summable fun m : ℕ ↦ Real.logb 2 (m : ℝ) * (clockTimeDist M m).toReal :=
    clockTimeLogMean_summable (by omega)
  have hsumm_p := pmf_summable_toReal' (clockTimeDist M)
  have hsum_p1 : ∑' m : ℕ, (clockTimeDist M m).toReal = 1 := pmf_tsum_toReal_one (clockTimeDist M)
  have hts_enn : (∑' k : ℕ, (k : ℝ≥0∞) * infCounterEpochDist M p k) ≤
      ENNReal.ofReal (clockTimeLogMean M + 1) := by
    rw [tsum_k_mul_infCounterEpochDist_enn hM2 p]
    have hfl_le : ∀ (m j : ℕ), 1 ≤ m → j < m →
        flajoletMean (j + 1) ≤ Real.logb 2 (m : ℝ) + 1 := fun m j hm1 hj ↦ by
      have hfl := flajoletMean_le_logb_succ (j + 1)
      have hjm : ((j + 1 : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        have hjm1 : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hjm
      rw [Real.logb_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
        Real.logb_self_eq_one one_lt_two] at hlog
      linarith
    have hinner_x : ∀ x : X,
        (∑' m : ℕ, clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal
          ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
          ENNReal.ofReal (flajoletMean (j + 1))) ≤
          ENNReal.ofReal (clockTimeLogMean M + 1) := fun x ↦ by
      have htm : ∀ m : ℕ, clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal
          ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
          ENNReal.ofReal (flajoletMean (j + 1)) ≤
          clockTimeDist M m * ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) := fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (flajoletMean (j + 1))
              ≤ ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) :=
                Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                  (ENNReal.ofReal_le_ofReal (hfl_le m j hm1 (Finset.mem_range.mp hj))) zero_le
            _ = ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) := by
                rw [← Finset.sum_mul, sum_windowCount_enn_eq_one hm1, one_mul]
      refine (tsum_le_tsum htm).trans_eq ?_
      have hhs : HasSum (fun m : ℕ ↦ (Real.logb 2 (m : ℝ) + 1) * (clockTimeDist M m).toReal)
          (clockTimeLogMean M + 1) := by
        have hadd := hsumm_x.hasSum.add hsumm_p.hasSum
        rw [← clockTimeLogMean_def, hsum_p1] at hadd
        exact hadd.congr_fun fun m ↦ by ring
      have heq_of : (∑' m : ℕ, clockTimeDist M m * ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1)) =
          ∑' m : ℕ, ENNReal.ofReal ((Real.logb 2 (m : ℝ) + 1) * (clockTimeDist M m).toReal) :=
        tsum_congr fun m ↦ by
          have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := by
            rcases m with _ | m
            · simp
            · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.succ_pos m))
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal (PMF.apply_ne_top _ m),
            mul_comm]
      have hnn_term : ∀ m : ℕ, 0 ≤ (Real.logb 2 (m : ℝ) + 1) * (clockTimeDist M m).toReal :=
        fun m ↦ by
          rcases m with _ | m
          · simp
          · exact mul_nonneg
              (by linarith [Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.succ_pos m))])
              ENNReal.toReal_nonneg
      rw [heq_of, ← ENNReal.ofReal_tsum_of_nonneg hnn_term hhs.summable, hhs.tsum_eq]
    calc ∑ x : X, p x * _ ≤ ∑ x : X, p x * ENNReal.ofReal (clockTimeLogMean M + 1) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner_x x) zero_le
      _ = ENNReal.ofReal (clockTimeLogMean M + 1) := by
          rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional X),
            PMF.tsum_coe, one_mul]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hts_enn
  rw [ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
    (PMF.apply_ne_top _ k)), ENNReal.toReal_ofReal
    (by linarith [clockTimeLogMean_nonneg (M := M)])] at hto
  rw [infCounterExpect_def]
  have h1' : (∑' k : ℕ, (k : ℝ) * (infCounterEpochDist M p k).toReal) ≤ clockTimeLogMean M + 1 :=
    le_trans (le_of_eq (tsum_congr fun k ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])) hto
  linarith

/-- **3-counter truncation bound** (`EntropyPaper.tex`, line 786):
for `2 ≤ n`, `2 ≤ m`, `1 < c`, and `M = clockStates (n * m) c`,
`|E[C_{N_X}^∞ + C_{N_Y}^∞ - C_{N_{XY}}^∞] - E[C_{N_X}^∞ + C_{N_Y}^∞ - C_{N_{XY}}^∞ | max < 2M]| ≤
(nm)^{-c} · 300 (c log₂(nm) + 2) / (1 - 0.5 (nm)^{-c})²`. -/
theorem lem_mor_bias_mi {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c)
    (p : PMF (Fin n × Fin m)) :
    |miInfDiffExpect (clockStates (n * m) c) p -
      miTruncDiffExpect (clockStates (n * m) c) p| ≤
      ((n * m : ℕ) : ℝ) ^ (-c) *
        (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2) := by
  set M := clockStates (n * m) c
  have hM4 : 4 ≤ M := four_le_clockStates_prod hn hm hc
  have hM2 : 2 ≤ M := by omega
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hc0 : 0 < c := by linarith
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2 :=
    clockStates_le_logb_add_two (by omega) hc0
  have hlog_ge2 : 2 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) := by
    conv_lhs =>
      rw [show (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    calc (2 : ℝ) ^ (2 : ℕ) = ((4 : ℕ) : ℝ) := by norm_num
      _ ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm4
  have hclog_ge4 : 4 ≤ c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2 := by nlinarith
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have hKc_gt4 : (4 : ℝ) < ((n * m : ℕ) : ℝ) ^ c := by
    have h1 : (1 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n * m)
    calc (4 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm4
      _ = ((n * m : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < ((n * m : ℕ) : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt h1 hc
  have hnegc_pos : 0 < ((n * m : ℕ) : ℝ) ^ (-c) := Real.rpow_pos_of_pos hnm_pos _
  have hnegc_lt : ((n * m : ℕ) : ℝ) ^ (-c) < 1 / 4 := by
    rw [Real.rpow_neg hnm_pos.le]; simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 4) hKc_gt4
  have ⟨hq_ge, hq_le1⟩ := miTruncProbLt_ge_one_sub hn hm hc p
  have hq58 : (5 / 8 : ℝ) ≤ miTruncProbLt M p := miTruncProbLt_ge_five_eighths hn hm hc p
  have hq_pos : 0 < miTruncProbLt M p := by linarith
  have hcoord := miInfEpochDist_coord_summable hM2 p
  have hsumm_diff : Summable fun k : ℕ × ℕ × ℕ ↦
      ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal :=
    ((hcoord.1.add hcoord.2.1).sub hcoord.2.2).congr fun _ ↦ by ring
  have hsplit := tsum_cube_complement_eq hsumm_diff (2 * M)
  rw [← miInfDiffExpect_def] at hsplit
  set S_tr : ℝ := ∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M),
    ∑ kxy ∈ Finset.range (2 * M),
      ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal
  set Tail : ℝ := ∑' k : ℕ × ℕ × ℕ,
    if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then
      ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal
    else 0
  have htr_eq : miTruncDiffExpect M p = S_tr / miTruncProbLt M p := by rw [miTruncDiffExpect_def]
  have hdiff_id : miInfDiffExpect M p - miTruncDiffExpect M p =
      Tail - ((1 - miTruncProbLt M p) / miTruncProbLt M p) * S_tr := by
    rw [htr_eq]
    have hsplit' : miInfDiffExpect M p = S_tr + Tail := hsplit
    rw [hsplit']; field_simp [hq_pos.ne']; ring
  have hS_abs : |S_tr| ≤ 3 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 3) := by
    have hsum_abs : |S_tr| ≤ ∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M),
        ∑ kxy ∈ Finset.range (2 * M),
          ((kx : ℝ) + (ky : ℝ) + (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kx _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ky _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kxy _ ↦ ?_)))
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) ENNReal.toReal_nonneg
    have hsumm_sum : Summable fun k : ℕ × ℕ × ℕ ↦
        ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal :=
      ((hcoord.1.add hcoord.2.1).add hcoord.2.2).congr fun _ ↦ by ring
    have hsub_tsum :
        (∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
          ((kx : ℝ) + (ky : ℝ) + (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal) ≤
        ∑' k : ℕ × ℕ × ℕ,
          ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal := by
      have hs := tsum_cube_complement_eq hsumm_sum (2 * M)
      have hnn : 0 ≤ ∑' k : ℕ × ℕ × ℕ,
          if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then
            ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal else 0 :=
        tsum_nonneg fun _ ↦ by split_ifs <;> positivity
      linarith
    have htsum_eq : (∑' k : ℕ × ℕ × ℕ,
        ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal) =
        infCounterExpect M (p.map Prod.fst) + infCounterExpect M (p.map Prod.snd) +
          infCounterExpect M p := by
      have hx := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.1)
        ((miInfEpochDist_fst hM2 p).symm ▸ infCounterExpect_summable hM2 (p.map Prod.fst))
      have hy := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.1)
        ((miInfEpochDist_snd hM2 p).symm ▸ infCounterExpect_summable hM2 (p.map Prod.snd))
      have hz := tsum_map_nat_mul_eq (miInfEpochDist M p) (fun k ↦ k.2.2)
        ((miInfEpochDist_thd hM2 p).symm ▸ infCounterExpect_summable hM2 p)
      have hrw : (fun k : ℕ × ℕ × ℕ ↦
          ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal) =
          fun k ↦ (k.1 : ℝ) * (miInfEpochDist M p k).toReal +
            (k.2.1 : ℝ) * (miInfEpochDist M p k).toReal +
            (k.2.2 : ℝ) * (miInfEpochDist M p k).toReal := funext fun _ ↦ by ring
      rw [hrw, (hx.1.add hy.1).tsum_add hz.1, hx.1.tsum_add hy.1, hx.2, hy.2, hz.2,
        miInfEpochDist_fst hM2 p, miInfEpochDist_snd hM2 p, miInfEpochDist_thd hM2 p,
        infCounterExpect_def, infCounterExpect_def, infCounterExpect_def]
    have he1 := infCounterExpect_le_log_add_three (by omega : 2 ≤ n * m) hc (p.map Prod.fst)
    have he2 := infCounterExpect_le_log_add_three (by omega : 2 ≤ n * m) hc (p.map Prod.snd)
    have he3 := infCounterExpect_le_log_add_three (by omega : 2 ≤ n * m) hc p
    linarith
  have hterm1_abs : |((1 - miTruncProbLt M p) / miTruncProbLt M p) * S_tr| ≤
      18 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) * ((n * m : ℕ) : ℝ) ^ (-c) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) hq_pos.le)]
    have hfrac : (1 - miTruncProbLt M p) / miTruncProbLt M p ≤
        (24 / 5 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c) := by
      have hnum : 1 - miTruncProbLt M p ≤ 3 * ((n * m : ℕ) : ℝ) ^ (-c) := by linarith
      calc (1 - miTruncProbLt M p) / miTruncProbLt M p
          ≤ (3 * ((n * m : ℕ) : ℝ) ^ (-c)) / (5 / 8 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hq58
        _ = (24 / 5 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c) := by ring
    have hS54 : |S_tr| ≤ (15 / 4 : ℝ) * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) := by linarith
    calc ((1 - miTruncProbLt M p) / miTruncProbLt M p) * |S_tr|
        ≤ ((24 / 5 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) *
            ((15 / 4 : ℝ) * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2)) :=
          mul_le_mul hfrac hS54 (abs_nonneg _) (by positivity)
      _ = 18 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) * ((n * m : ℕ) : ℝ) ^ (-c) := by ring
  have hTail_abs : |Tail| ≤
      19 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) * ((n * m : ℕ) : ℝ) ^ (-c) := by
    have hsumm_sum' : Summable fun k : ℕ × ℕ × ℕ ↦
        ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal :=
      ((hcoord.1.add hcoord.2.1).add hcoord.2.2).congr fun _ ↦ by ring
    have hsumm_norm : Summable fun k : ℕ × ℕ × ℕ ↦
        if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then
          ‖((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal‖
        else 0 :=
      hsumm_sum'.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
            ENNReal.toReal_nonneg
        · positivity
    have hsumm_tail_raw : Summable fun k : ℕ × ℕ × ℕ ↦
        if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then
          ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal else 0 := by
      refine hsumm_norm.of_norm_bounded_eventually (Eventually.of_forall fun k ↦ ?_)
      split_ifs <;> [exact le_rfl; simp]
    have hnorm_le := norm_tsum_le_tsum_norm hsumm_tail_raw.norm
    rw [Real.norm_eq_abs] at hnorm_le
    have hpt_bd : ∀ k : ℕ × ℕ × ℕ,
        ‖if 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2 then
          ((k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal else 0‖ ≤
        (if 2 * M ≤ k.1 then (k.1 : ℝ) * (miInfEpochDist M p k).toReal else 0) +
          (if 2 * M ≤ k.2.1 then (k.2.1 : ℝ) * (miInfEpochDist M p k).toReal else 0) +
          (if 2 * M ≤ k.2.2 then (k.2.2 : ℝ) * (miInfEpochDist M p k).toReal else 0) +
          4 * (M : ℝ) *
            ((if 2 * M ≤ k.1 then (miInfEpochDist M p k).toReal else 0) +
             (if 2 * M ≤ k.2.1 then (miInfEpochDist M p k).toReal else 0) +
             (if 2 * M ≤ k.2.2 then (miInfEpochDist M p k).toReal else 0)) := fun k ↦ by
      by_cases hk : 2 * M ≤ k.1 ∨ 2 * M ≤ k.2.1 ∨ 2 * M ≤ k.2.2
      · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have habs : |(k.1 : ℝ) + (k.2.1 : ℝ) - (k.2.2 : ℝ)| ≤
            (k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
        refine (mul_le_mul_of_nonneg_right habs ENNReal.toReal_nonneg).trans ?_
        have hnat : k.1 + k.2.1 + k.2.2 ≤
            (if 2 * M ≤ k.1 then k.1 else 0) + (if 2 * M ≤ k.2.1 then k.2.1 else 0) +
              (if 2 * M ≤ k.2.2 then k.2.2 else 0) +
              4 * M * ((if 2 * M ≤ k.1 then 1 else 0) + (if 2 * M ≤ k.2.1 then 1 else 0) +
                (if 2 * M ≤ k.2.2 then 1 else 0)) := by
          rcases hk with h | h | h <;> by_cases h1 : 2 * M ≤ k.1 <;>
            by_cases h2 : 2 * M ≤ k.2.1 <;> by_cases h3 : 2 * M ≤ k.2.2 <;>
            simp [h1, h2, h3] <;> omega
        have hreal : (k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ) ≤
            (if 2 * M ≤ k.1 then (k.1 : ℝ) else 0) +
              (if 2 * M ≤ k.2.1 then (k.2.1 : ℝ) else 0) +
              (if 2 * M ≤ k.2.2 then (k.2.2 : ℝ) else 0) +
              4 * (M : ℝ) * ((if 2 * M ≤ k.1 then (1 : ℝ) else 0) +
                (if 2 * M ≤ k.2.1 then (1 : ℝ) else 0) +
                (if 2 * M ≤ k.2.2 then (1 : ℝ) else 0)) := by exact_mod_cast hnat
        calc ((k.1 : ℝ) + (k.2.1 : ℝ) + (k.2.2 : ℝ)) * (miInfEpochDist M p k).toReal
            ≤ _ * (miInfEpochDist M p k).toReal :=
              mul_le_mul_of_nonneg_right hreal ENNReal.toReal_nonneg
          _ = _ := by
              by_cases h1 : 2 * M ≤ k.1 <;> by_cases h2 : 2 * M ≤ k.2.1 <;>
                by_cases h3 : 2 * M ≤ k.2.2 <;> simp [h1, h2, h3] <;> ring
      · simp only [hk, ↓reduceIte, norm_zero]
        have hnn : 0 ≤ (miInfEpochDist M p k).toReal := ENNReal.toReal_nonneg
        split_ifs <;> positivity
    have hs_m : ∀ (f : ℕ × ℕ × ℕ → ℕ), Summable (fun k : ℕ × ℕ × ℕ ↦ (f k : ℝ) *
        (miInfEpochDist M p k).toReal) →
        Summable fun k : ℕ × ℕ × ℕ ↦ if 2 * M ≤ f k then (f k : ℝ) *
          (miInfEpochDist M p k).toReal else 0 := fun f hf ↦
      hf.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hs_i : ∀ (f : ℕ × ℕ × ℕ → ℕ),
        Summable fun k : ℕ × ℕ × ℕ ↦ if 2 * M ≤ f k then (miInfEpochDist M p k).toReal else 0 :=
      fun f ↦ (pmf_summable_toReal' (miInfEpochDist M p)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    have hsA := ((hs_m (fun k ↦ k.1) hcoord.1).add (hs_m (fun k ↦ k.2.1) hcoord.2.1)).add
      (hs_m (fun k ↦ k.2.2) hcoord.2.2)
    have hsB := (((hs_i (fun k ↦ k.1)).add (hs_i (fun k ↦ k.2.1))).add
      (hs_i (fun k ↦ k.2.2))).mul_left (4 * (M : ℝ))
    have hts := (hsumm_tail_raw.norm.tsum_le_tsum hpt_bd (hsA.add hsB)).trans_eq (by
      rw [hsA.tsum_add hsB, tsum_mul_left,
        ((hs_m _ hcoord.1).add (hs_m _ hcoord.2.1)).tsum_add (hs_m _ hcoord.2.2),
        (hs_m _ hcoord.1).tsum_add (hs_m _ hcoord.2.1),
        ((hs_i _).add (hs_i _)).tsum_add (hs_i _),
        (hs_i _).tsum_add (hs_i _)])
    have he1 := tsum_map_mul_ind_ge (miInfEpochDist M p) (fun k ↦ k.1) (2 * M)
      ((miInfEpochDist_fst hM2 p).symm ▸ infCounterExpect_summable hM2 (p.map Prod.fst))
    have he2 := tsum_map_mul_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.1) (2 * M)
      ((miInfEpochDist_snd hM2 p).symm ▸ infCounterExpect_summable hM2 (p.map Prod.snd))
    have he3 := tsum_map_mul_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.2) (2 * M)
      ((miInfEpochDist_thd hM2 p).symm ▸ infCounterExpect_summable hM2 p)
    rw [miInfEpochDist_fst hM2 p] at he1; rw [miInfEpochDist_snd hM2 p] at he2
    rw [miInfEpochDist_thd hM2 p] at he3
    have hi1 := tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.1) (2 * M)
    have hi2 := tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.1) (2 * M)
    have hi3 := tsum_map_ind_ge (miInfEpochDist M p) (fun k ↦ k.2.2) (2 * M)
    rw [miInfEpochDist_fst hM2 p] at hi1; rw [miInfEpochDist_snd hM2 p] at hi2
    rw [miInfEpochDist_thd hM2 p] at hi3
    have hm1 := tail_moment_le_two_mul_add_one (by omega : 2 ≤ n * m) hc (p.map Prod.fst)
    have hm2 := tail_moment_le_two_mul_add_one (by omega : 2 ≤ n * m) hc (p.map Prod.snd)
    have hm3 := tail_moment_le_two_mul_add_one (by omega : 2 ≤ n * m) hc p
    have hp1 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.fst)
    have hp2 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc (p.map Prod.snd)
    have hp3 := infCounterEpochDist_tail_prob_rpow_le (by omega : 2 ≤ n * m) hc p
    have hsum_le : |Tail| ≤ (18 * (M : ℝ) + 3) * ((n * m : ℕ) : ℝ) ^ (-c) := by
      have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
      have hB_sum :
          (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M (p.map Prod.fst) k).toReal else 0) +
          (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M (p.map Prod.snd) k).toReal else 0) +
          (∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) ≤
          3 * ((n * m : ℕ) : ℝ) ^ (-c) := by
        linarith [hp1.1.trans hp1.2, hp2.1.trans hp2.2, hp3.1.trans hp3.2]
      have hB := mul_le_mul_of_nonneg_left hB_sum (by positivity : 0 ≤ 4 * (M : ℝ))
      calc |Tail| ≤ _ := hnorm_le
        _ ≤ _ := hts
        _ = _ := by rw [he1, he2, he3, hi1, hi2, hi3]
        _ ≤ 3 * ((2 * (M : ℝ) + 1) * ((n * m : ℕ) : ℝ) ^ (-c)) +
              4 * (M : ℝ) * (3 * ((n * m : ℕ) : ℝ) ^ (-c)) := by linarith
        _ = (18 * (M : ℝ) + 3) * ((n * m : ℕ) : ℝ) ^ (-c) := by ring
    have hM_sub : 18 * (M : ℝ) + 3 ≤ 19 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) := by linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hM_sub hnegc_pos.le)
  have h1 : 0 < 1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c) := by linarith
  have h2 : 1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c) ≤ 1 := by linarith
  have hden_le : (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2 ≤ 1 := by nlinarith
  have hden_pos : 0 < (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2 := by positivity
  have htot : |miInfDiffExpect M p - miTruncDiffExpect M p| ≤
      ((n * m : ℕ) : ℝ) ^ (-c) * (37 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2)) := by
    rw [hdiff_id]; exact (abs_sub _ _).trans (by linarith)
  refine htot.trans ?_
  calc ((n * m : ℕ) : ℝ) ^ (-c) * (37 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2))
      ≤ ((n * m : ℕ) : ℝ) ^ (-c) * (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2)) := by
        gcongr; norm_num
    _ ≤ ((n * m : ℕ) : ℝ) ^ (-c) * (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2) := by
        gcongr; exact le_div_self (by positivity) hden_pos hden_le

end TruncationBound

end Papers.arxiv_2406_06312

end
