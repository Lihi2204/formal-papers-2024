module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Bisimulation
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.Learning

import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.IID.CollisionCount
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White Noise Testing for Pauli Channels (Section 3.2)

This module formalizes Section 3.2 of Trinh and Yu (`arXiv:2403.09033`):

- `l2CollisionTester` and `isLpUniformityTester_l2CollisionTester`: the `ℓ₂` collision-count
  uniformity tester using `O(max(1 / (√k ε²), 1 / ε))` samples;
- `maxFreqTester` and `isLpUniformityTester_maxFreqTester_top`: the maximum-frequency `ℓ_∞`
  uniformity tester achieving the sharp repaired bounds `O(log k / (k ε²))` for `ε ≤ 4/k` and
  `O(log k / ε)` for `ε > 4/k` (combining with `l2CollisionTester` for `O(1/ε)` when `ε > 1/√k`);
- Minimax lower bounds across all regimes:
  - Paninski hypercube lower bound `Ω(k^{(4-3p)/(2p)} ε⁻²)` (`1 ≤ p ≤ 2`, `ε < k^{-(p-1)/p}`);
  - Permutation-symmetry birthday lower bound `Ω_p(ε^{-p/(2(p-1))})`
    (`1 < p ≤ 2`, `ε ≥ k^{-(p-1)/p}`);
  - Single-spike `χ²` lower bound `Ω(log k / (k ε²))` and TV subadditivity lower bound `Ω(1 / ε)`
    (`2 < p ≤ ∞`);
- **Disproofs of the `p = ∞` sufficiency rows in Tables 1 & 2** (`main.tex:281-283, 549-551`):
  `disproof_classical_top_sufficiency_regime1`, `disproof_classical_top_sufficiency_regime2`,
  `disproof_pauli_top_sufficiency_regime1`, and `disproof_pauli_top_sufficiency_regime2`, proved
  via a truncated second-moment bound on the single-spike mixture;
- **Lemma 5** (`lemma_uniformity_testing_classical_*`, Table 2 with repaired `1/√k` boundary for
  `2 < p < ∞`) and **Corollary 2** (`corollary_testing_white_noise_*`, Table 1).
-/

open scoped BigOperators ENNReal
open Cslib.Probability.PMF Cslib.DistributionTesting

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: `ℓ₂` collision-count uniformity tester -/

/-- Collision-count uniformity tester tuned for `ℓ₂` distance threshold `ε₂`: accepts iff
`collisionCount x ≤ N.choose 2 * (1 / |α| + ε₂² / 2)`. -/
noncomputable def l2CollisionTester {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (ε₂ : ℝ) : (Fin N → α) → PMF Bool :=
  fun x => PMF.pure (decide ((collisionCount x : ℝ) ≤
    (N.choose 2 : ℝ) * ((Fintype.card α : ℝ)⁻¹ + ε₂ ^ 2 / 2)))

private lemma collisionProbability_eq_inv_add_lpDist_two_sq {α : Type*} [Fintype α] [Nonempty α]
    (P : PMF α) :
    collisionProbability P = (Fintype.card α : ℝ)⁻¹ + lpDist 2 P (uniformOfFintype α) ^ 2 := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [lpDist_two_sq, collisionProbability_eq_sum]
  have hu : ∀ a : α, (uniformOfFintype α a).toReal = (Fintype.card α : ℝ)⁻¹ := fun a => by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hu]
  have hexp : ∀ a : α, ((P a).toReal - (Fintype.card α : ℝ)⁻¹) ^ 2 =
      (P a).toReal ^ 2 - 2 * (Fintype.card α : ℝ)⁻¹ * (P a).toReal +
        ((Fintype.card α : ℝ)⁻¹) ^ 2 := fun _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

private lemma sum_cube_sub_sq_le_l2 {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) :
    let D := lpDist 2 P (uniformOfFintype α) ^ 2
    ∑ a : α, (P a).toReal ^ 3 - collisionProbability P ^ 2 ≤
      D * (Fintype.card α : ℝ)⁻¹ + Real.sqrt D * D := by
  intro D
  set k : ℝ := (Fintype.card α : ℝ)
  have hk0 : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let d : α → ℝ := fun a => (P a).toReal - k⁻¹
  have hd : ∀ a : α, (P a).toReal = k⁻¹ + d a := fun a => by simp only [d]; ring
  have hsum : ∑ a : α, d a = 0 := by
    have h := sum_toReal P
    simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0
    linarith
  have hD_eq : D = ∑ a : α, d a ^ 2 := by
    simp only [D, lpDist_two_sq, d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hs : collisionProbability P = k⁻¹ + D := collisionProbability_eq_inv_add_lpDist_two_sq P
  have ht : ∑ a : α, (P a).toReal ^ 3 = k⁻¹ * k⁻¹ + 3 * k⁻¹ * D + ∑ a : α, d a ^ 3 := by
    have h (a : α) : (P a).toReal ^ 3 =
        k⁻¹ * (k⁻¹ * k⁻¹) + 3 * (k⁻¹ * k⁻¹) * d a + 3 * k⁻¹ * d a ^ 2 + d a ^ 3 := by
      rw [hd]; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum, mul_zero, add_zero, ← hD_eq]
    have hkk : k * (k⁻¹ * (k⁻¹ * k⁻¹)) = k⁻¹ * k⁻¹ := by field_simp
    linarith
  have hcube : ∑ a : α, d a ^ 3 ≤ Real.sqrt D * D := by
    calc ∑ a : α, d a ^ 3 ≤ ∑ a : α, Real.sqrt D * d a ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : |d a| ≤ Real.sqrt D := Real.abs_le_sqrt (by
            rw [hD_eq]
            exact Finset.single_le_sum (fun b _ => sq_nonneg (d b)) (Finset.mem_univ a))
          have h2 : d a ≤ Real.sqrt D := (le_abs_self (d a)).trans h1
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (d a))
          linarith
      _ = Real.sqrt D * D := by rw [← Finset.mul_sum, hD_eq]
  rw [hs, ht]
  have hsq : 0 ≤ D ^ 2 := sq_nonneg D
  linarith

private lemma l2Collision_alt_arith {k K M r : ℝ} (hk1 : 1 ≤ k) (hK0 : 0 < K) (hM0 : 0 < M)
    (hr0 : 0 < r) (hK2_le : K ^ 2 ≤ 2 * M) (hA : 200 / Real.sqrt k ≤ K * r ^ 2)
    (hB : 200 ≤ K * r) :
    3 * (M * (k⁻¹ + r ^ 2) + 2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3)) ≤ (M * r ^ 2 / 2) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hsqk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hT1 : 12 * k⁻¹ ≤ (1 / 8 : ℝ) * (K ^ 2 * r ^ 4) := by
    have hsq := sq_le_sq' (by linarith [div_pos (by norm_num : (0 : ℝ) < 200) hsqk0]) hA
    rw [div_pow, Real.sq_sqrt hk0.le, mul_pow, div_eq_mul_inv] at hsq
    have : (200 : ℝ) ^ 2 * k⁻¹ ≤ K ^ 2 * r ^ 4 := by
      simpa [show (r ^ 2) ^ 2 = r ^ 4 by ring] using hsq
    linarith [inv_pos.mpr hk0]
  have hT2 : 12 * r ^ 2 ≤ (1 / 8 : ℝ) * (K ^ 2 * r ^ 4) := by
    have hsq : (40000 : ℝ) ≤ K ^ 2 * r ^ 2 := by nlinarith only [hB]
    nlinarith only [hsq, sq_nonneg r]
  have hT3 : 24 * K * r ^ 2 * k⁻¹ ≤ (1 / 8 : ℝ) * (K ^ 2 * r ^ 4) := by
    have hAk : 200 * k⁻¹ ≤ K * r ^ 2 := by
      have h1 : Real.sqrt k ≤ k := by
        calc Real.sqrt k ≤ Real.sqrt (k ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hk1])
          _ = k := Real.sqrt_sq hk0.le
      have hinv : k⁻¹ ≤ (Real.sqrt k)⁻¹ := inv_anti₀ hsqk0 h1
      calc 200 * k⁻¹ ≤ 200 * (Real.sqrt k)⁻¹ := by gcongr
        _ = 200 / Real.sqrt k := by rw [div_eq_mul_inv]
        _ ≤ K * r ^ 2 := hA
    have hmul := mul_le_mul_of_nonneg_right hAk (by positivity : 0 ≤ K * r ^ 2)
    nlinarith only [hmul, show K * r ^ 2 * (K * r ^ 2) = K ^ 2 * r ^ 4 by ring]
  have hT4 : 24 * K * r ^ 3 ≤ (1 / 8 : ℝ) * (K ^ 2 * r ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ K * r ^ 3)
    have hnn : 0 ≤ K * r ^ 3 := by positivity
    linarith only [hmul, hnn, show K * r * (K * r ^ 3) = K ^ 2 * r ^ 4 by ring,
      show 24 * K * r ^ 3 = 24 * (K * r ^ 3) by ring]
  have h4sum : 12 * (k⁻¹ + r ^ 2) + 24 * K * (r ^ 2 * k⁻¹ + r ^ 3) ≤
      (1 / 2 : ℝ) * (K ^ 2 * r ^ 4) := by linarith only [hT1, hT2, hT3, hT4]
  have hmul := mul_le_mul_of_nonneg_left h4sum (show 0 ≤ M / 4 by positivity)
  have h1 : K ^ 2 * (M * r ^ 4) ≤ 2 * M * (M * r ^ 4) :=
    mul_le_mul_of_nonneg_right hK2_le (by positivity)
  linarith only [hmul, h1,
    show 3 * (M * (k⁻¹ + r ^ 2) + 2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3)) =
      (M / 4) * (12 * (k⁻¹ + r ^ 2) + 24 * K * (r ^ 2 * k⁻¹ + r ^ 3)) by ring,
    show (M / 4) * ((1 / 2 : ℝ) * (K ^ 2 * r ^ 4)) = (1 / 8 : ℝ) * (K ^ 2 * (M * r ^ 4)) by ring,
    show (M * r ^ 2 / 2) ^ 2 = (1 / 8 : ℝ) * (2 * M * (M * r ^ 4)) by ring]

/-- The `ℓ₂` collision-count tester distinguishes `U_α` from `{P : ‖P - U_α‖₂ > ε₂}` using
`N ≥ max(200 / (√|α| ε₂²), 200 / ε₂) + 1` samples (and `N ≥ 2`). -/
theorem isLpUniformityTester_l2CollisionTester {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {N : ℕ} {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hN2 : 2 ≤ N)
    (hN_a : 200 / (Real.sqrt (Fintype.card α) * ε₂ ^ 2) ≤ (N : ℝ) - 1)
    (hN_b : 200 / ε₂ ≤ (N : ℝ) - 1) :
    IsLpUniformityTester (l2CollisionTester (α := α) N ε₂) 2 ε₂ := by
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk1 : 1 ≤ k := Nat.one_le_cast.mpr Fintype.card_pos
  have hk0 : 0 < k := by linarith
  have hsqk_ge1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk1
  have hsqk0 : 0 < Real.sqrt k := by linarith
  set K : ℝ := (N : ℝ) - 1
  have hK1 : 1 ≤ K := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hK0 : 0 < K := by linarith
  set M : ℝ := (N.choose 2 : ℝ) with hM_def
  have hMK : M = (K + 1) * K / 2 := by
    simp only [M, K, Nat.cast_choose_two]; ring
  have hM0 : 0 < M := by rw [hMK]; positivity
  have hK2_le : K ^ 2 ≤ 2 * M := by rw [hMK]; nlinarith
  have hN_triple : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) ≤ 2 * M * K := by
    have h1 : (N : ℝ) * ((N : ℝ) - 1) = 2 * M := by rw [hMK]; simp only [K]; ring
    rw [h1]
    have : (N : ℝ) - 2 ≤ K := by simp only [K]; linarith
    nlinarith
  rw [isLpUniformityTester_iff]
  constructor
  · -- Null hypothesis: `P = U_α`.
    have hacc : ((iid (uniformOfFintype α) N).bind (l2CollisionTester N ε₂) true).toReal =
        1 - ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
          (if !decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) then 1 else 0) := by
      rw [← acceptProb_eq]
      exact acceptProb_pure_eq_one_sub _ _
    rw [hacc]
    suffices htail : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
        (if !decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) then 1 else 0) ≤ 1 / 3 by
      linarith
    have hcheb := sum_mul_ite_le_sum_mul_sq_div (iid (uniformOfFintype α) N)
      (fun x => (collisionCount x : ℝ)) (M * k⁻¹) (c := M * ε₂ ^ 2 / 2) (by positivity)
      (fun x => (!decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2))) = true) (fun x hx => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hx
        exact le_abs.mpr (.inl (by linarith)))
    have hcheb' : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
        (if !decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) then 1 else 0) ≤
        (∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
          ((collisionCount x : ℝ) - M * k⁻¹) ^ 2) / (M * ε₂ ^ 2 / 2) ^ 2 := by
      simpa using hcheb
    refine hcheb'.trans ?_
    have hvar := sum_iid_mul_collisionCount_sub_sq (uniformOfFintype α) N
    have hcp : collisionProbability (uniformOfFintype α) = k⁻¹ := collisionProbability_uniform
    have hcube : ∑ a : α, (uniformOfFintype α a).toReal ^ 3 = k⁻¹ ^ 2 := by
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk_def]
      field_simp
    rw [← hM_def, hcp, hcube, sub_self, mul_zero, add_zero] at hvar
    rw [hvar, div_le_iff₀ (by positivity)]
    have hvar_le : M * (k⁻¹ - k⁻¹ ^ 2) ≤ M * k⁻¹ := by nlinarith [sq_nonneg k⁻¹]
    have hKa : 200 / Real.sqrt k ≤ K * ε₂ ^ 2 := by
      have h1 : 200 ≤ K * (Real.sqrt k * ε₂ ^ 2) :=
        (div_le_iff₀ (mul_pos hsqk0 (sq_pos_of_pos hε₂))).mp hN_a
      rw [div_le_iff₀ hsqk0]; linarith
    have hK2ε4 : 40000 / k ≤ K ^ 2 * ε₂ ^ 4 := by
      have hsq := sq_le_sq' (by linarith [div_pos (by norm_num : (0 : ℝ) < 200) hsqk0]) hKa
      rw [div_pow, Real.sq_sqrt hk0.le, mul_pow] at hsq
      linarith [show (200 : ℝ) ^ 2 = 40000 by norm_num, show (ε₂ ^ 2) ^ 2 = ε₂ ^ 4 by ring]
    have h12 : 12 / k ≤ M * ε₂ ^ 4 := by
      have h1 : K ^ 2 * ε₂ ^ 4 ≤ 2 * M * ε₂ ^ 4 :=
        mul_le_mul_of_nonneg_right hK2_le (by positivity)
      have h2 : 24 / k ≤ 40000 / k := by gcongr; norm_num
      have h3 : 2 * (12 / k) = 24 / k := by ring
      linarith
    have hfin : 3 * (M * k⁻¹) ≤ (M * ε₂ ^ 2 / 2) ^ 2 := by
      rw [show (M * ε₂ ^ 2 / 2) ^ 2 = M * (M * ε₂ ^ 4) / 4 by ring,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have : 12 * k⁻¹ ≤ M * ε₂ ^ 4 := by simpa [div_eq_mul_inv] using h12
      nlinarith
    linarith
  · -- Alternative hypothesis: `ε₂ < lpDist 2 P U_α`.
    intro P hP
    set r : ℝ := lpDist 2 P (uniformOfFintype α)
    have hr_gt : ε₂ < r := hP
    have hr0 : 0 < r := hε₂.trans hr_gt
    set D : ℝ := r ^ 2
    have hD_gt : ε₂ ^ 2 < D := by nlinarith
    have hcp : collisionProbability P = k⁻¹ + D := collisionProbability_eq_inv_add_lpDist_two_sq P
    have hacc : ((iid P N).bind (l2CollisionTester N ε₂) true).toReal =
        ∑ x : Fin N → α, (iid P N x).toReal *
          (if decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) then 1 else 0) := by
      rw [← acceptProb_eq]
      exact acceptProb_pure _ _
    rw [hacc]
    have hcheb := sum_mul_ite_le_sum_mul_sq_div (iid P N)
      (fun x => (collisionCount x : ℝ)) (M * (k⁻¹ + D)) (c := M * r ^ 2 / 2) (by positivity)
      (fun x => decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) = true) (fun x hx => by
        have hle : (collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2) := of_decide_eq_true hx
        exact le_abs.mpr (.inr (by nlinarith)))
    have hcheb' : ∑ x : Fin N → α, (iid P N x).toReal *
        (if decide ((collisionCount x : ℝ) ≤ M * (k⁻¹ + ε₂ ^ 2 / 2)) then 1 else 0) ≤
        (∑ x : Fin N → α, (iid P N x).toReal *
          ((collisionCount x : ℝ) - M * (k⁻¹ + D)) ^ 2) / (M * r ^ 2 / 2) ^ 2 := by
      simpa using hcheb
    refine hcheb'.trans ?_
    have hvar := sum_iid_mul_collisionCount_sub_sq P N
    rw [← hM_def, hcp] at hvar
    rw [hvar, div_le_iff₀ (by positivity)]
    have hcube := sum_cube_sub_sq_le_l2 P
    have hsqrtD : Real.sqrt D = r := Real.sqrt_sq hr0.le
    have hcube' : ∑ a : α, (P a).toReal ^ 3 - (k⁻¹ + D) ^ 2 ≤ D * k⁻¹ + r * D := by
      dsimp only at hcube
      rwa [hcp, ← hk_def, show lpDist 2 P (uniformOfFintype α) ^ 2 = D from rfl, hsqrtD] at hcube
    have hnn3 : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      nlinarith
    have hcube_nn : 0 ≤ D * k⁻¹ + r * D := by positivity
    have hvar_le :
        M * (k⁻¹ + D - (k⁻¹ + D) ^ 2) +
          (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
            (∑ a : α, (P a).toReal ^ 3 - (k⁻¹ + D) ^ 2) ≤
        M * (k⁻¹ + r ^ 2) + 2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3) := by
      have h1 : M * (k⁻¹ + D - (k⁻¹ + D) ^ 2) ≤ M * (k⁻¹ + r ^ 2) := by
        have hD_eq : D = r ^ 2 := rfl
        rw [hD_eq]
        exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (k⁻¹ + r ^ 2)]) hM0.le
      have h2 : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
          (∑ a : α, (P a).toReal ^ 3 - (k⁻¹ + D) ^ 2) ≤
          2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3) := by
        have hsub : ∑ a : α, (P a).toReal ^ 3 - (k⁻¹ + D) ^ 2 ≤ r ^ 2 * k⁻¹ + r ^ 3 := by
          linarith only [hcube', show r * D = r ^ 3 by simp only [D]; ring,
            show D * k⁻¹ = r ^ 2 * k⁻¹ from rfl]
        calc (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
              (∑ a : α, (P a).toReal ^ 3 - (k⁻¹ + D) ^ 2)
            ≤ (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (r ^ 2 * k⁻¹ + r ^ 3) :=
              mul_le_mul_of_nonneg_left hsub hnn3
          _ ≤ 2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3) :=
              mul_le_mul_of_nonneg_right hN_triple (by positivity)
      exact add_le_add h1 h2
    -- Check the 4-term arithmetic inequality `12/k + 12 r² + 24 K r²/k + 24 K r³ ≤ K² r⁴ / 2`.
    clear hacc hcheb hcheb' hvar hcube hcube' hnn3 hcube_nn hcp hD_gt
    have hA : 200 / Real.sqrt k ≤ K * r ^ 2 := by
      have h1 : 200 / Real.sqrt k ≤ K * ε₂ ^ 2 := by
        rw [div_le_iff₀ hsqk0]
        have h' := (div_le_iff₀ (mul_pos hsqk0 (sq_pos_of_pos hε₂))).mp hN_a
        linarith
      have h2 : K * ε₂ ^ 2 ≤ K * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hε₂, hr_gt]) hK0.le
      exact h1.trans h2
    have hB : 200 ≤ K * r := by
      have h1 : 200 ≤ K * ε₂ := (div_le_iff₀ hε₂).mp hN_b
      have h2 : K * ε₂ ≤ K * r := mul_le_mul_of_nonneg_left hr_gt.le hK0.le
      exact h1.trans h2
    have hfin : 3 * (M * (k⁻¹ + r ^ 2) + 2 * M * K * (r ^ 2 * k⁻¹ + r ^ 3)) ≤
        (M * r ^ 2 / 2) ^ 2 :=
      l2Collision_alt_arith hk1 hK0 hM0 hr0 hK2_le hA hB
    linarith only [hvar_le, hfin]

/-! ### Part 2: Maximum-frequency `ℓ_∞` tester (sharp repaired sufficiency for `p = ∞`) -/

/-- Maximum-frequency `ℓ_∞` uniformity tester: accepts iff every empirical coordinate frequency
`X_a / N` lies within `ε / 2` of `1 / |α|`. -/
noncomputable def maxFreqTester {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (ε : ℝ) : (Fin N → α) → PMF Bool :=
  fun x => PMF.pure (decide (∀ a : α,
    |(occurrenceCount x a : ℝ) / (N : ℝ) - (Fintype.card α : ℝ)⁻¹| ≤ ε / 2))

private lemma sum_iid_mul_exp_occurrenceCount {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a : α) (t : ℝ) :
    ∀ N : ℕ, ∑ x : Fin N → α, (iid P N x).toReal * Real.exp (t * (occurrenceCount x a : ℝ)) =
      (1 + (P a).toReal * (Real.exp t - 1)) ^ N
  | 0 => by
    simp only [pow_zero]
    rw [Finset.univ_unique, Finset.sum_singleton]
    have h0 : (occurrenceCount (default : Fin 0 → α) a : ℝ) = 0 := by
      rw [occurrenceCount_eq_sum]; simp
    simp [h0, iid_apply]
  | N + 1 => by
    rw [sum_iid_succ_mul]
    have hstep : ∀ b : α,
        ∑ x : Fin N → α, (iid P N x).toReal *
          Real.exp (t * (occurrenceCount (Fin.cons b x) a : ℝ)) =
        Real.exp (t * if b = a then 1 else 0) * (1 + (P a).toReal * (Real.exp t - 1)) ^ N := by
      intro b
      have hrw : ∀ x : Fin N → α,
          Real.exp (t * (occurrenceCount (Fin.cons b x) a : ℝ)) =
            Real.exp (t * if b = a then 1 else 0) * Real.exp (t * (occurrenceCount x a : ℝ)) := by
        intro x
        rw [occurrenceCount_cons, mul_add, Real.exp_add]
      simp_rw [hrw]
      have hpull : (∑ x : Fin N → α, (iid P N x).toReal *
          (Real.exp (t * if b = a then 1 else 0) * Real.exp (t * (occurrenceCount x a : ℝ)))) =
          Real.exp (t * if b = a then 1 else 0) *
            ∑ x : Fin N → α, (iid P N x).toReal * Real.exp (t * (occurrenceCount x a : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hpull, sum_iid_mul_exp_occurrenceCount P a t N]
    simp_rw [hstep, ← mul_assoc, ← Finset.sum_mul]
    rw [pow_succ']
    congr 1
    have hterm : ∀ b : α, (P b).toReal * Real.exp (t * if b = a then 1 else 0) =
        (P b).toReal + (if b = a then (P a).toReal * (Real.exp t - 1) else 0) := fun b => by
      by_cases hba : b = a
      · subst hba; simp; ring
      · simp [hba]
    simp only [hterm, Finset.sum_add_distrib, sum_toReal, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

private lemma exp_sub_one_le_add_sq {t : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    Real.exp t - 1 ≤ t + t ^ 2 := by
  have habs : |t| ≤ 1 := abs_le.mpr ⟨ht_lo, ht_hi⟩
  have h := Real.exp_bound (x := t) (n := 2) habs (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ)) = 1 + t := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, abs_le] at h
  have hrem : |t| ^ 2 * ((2 + 1 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ t ^ 2 := by
    rw [sq_abs]
    have : (2 + 1 : ℝ) / ((Nat.factorial 2 : ℝ) * 2) = 3 / 4 := by norm_num [Nat.factorial]
    rw [this]; nlinarith [sq_nonneg t]
  linarith [h.2]

private lemma occurrenceCount_chernoff_tail {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a : α) (N : ℕ) {t s : ℝ} (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1)
    (A : (Fin N → α) → Prop) [DecidablePred A]
    (hA : ∀ x, A x → s ≤ t * (occurrenceCount x a : ℝ)) :
    ∑ x : Fin N → α, (iid P N x).toReal * (if A x then 1 else 0) ≤
      Real.exp (-s + (N : ℝ) * (P a).toReal * (t + t ^ 2)) := by
  have hmarkov : ∀ x : Fin N → α,
      (if A x then (1 : ℝ) else 0) ≤ Real.exp (t * (occurrenceCount x a : ℝ) - s) := fun x => by
    split_ifs with hx
    · exact Real.one_le_exp (by linarith [hA x hx])
    · exact (Real.exp_pos _).le
  calc ∑ x : Fin N → α, (iid P N x).toReal * (if A x then 1 else 0)
      ≤ ∑ x : Fin N → α, (iid P N x).toReal * Real.exp (t * (occurrenceCount x a : ℝ) - s) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmarkov x) ENNReal.toReal_nonneg
    _ = Real.exp (-s) * ∑ x : Fin N → α,
          (iid P N x).toReal * Real.exp (t * (occurrenceCount x a : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ = Real.exp (-s) * (1 + (P a).toReal * (Real.exp t - 1)) ^ N := by
        rw [sum_iid_mul_exp_occurrenceCount]
    _ ≤ Real.exp (-s) * (Real.exp ((P a).toReal * (t + t ^ 2))) ^ N := by
        have hnn : 0 ≤ 1 + (P a).toReal * (Real.exp t - 1) := by
          have h1 : (P a).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one P a)
          have h0 : 0 ≤ (P a).toReal := ENNReal.toReal_nonneg
          nlinarith [Real.exp_pos t]
        have hle : 1 + (P a).toReal * (Real.exp t - 1) ≤ Real.exp ((P a).toReal * (t + t ^ 2)) := by
          have h1 : 1 + (P a).toReal * (Real.exp t - 1) ≤ 1 + (P a).toReal * (t + t ^ 2) := by
            gcongr; exact exp_sub_one_le_add_sq ht_lo ht_hi
          linarith [Real.add_one_le_exp ((P a).toReal * (t + t ^ 2))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle N) (Real.exp_pos _).le
    _ = Real.exp (-s + (N : ℝ) * (P a).toReal * (t + t ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Sharp repaired `p = ∞` sufficiency via `maxFreqTester`:
- for `ε ≤ 4 / |α|`, `N ≥ 48 * log(6 * |α|) / (|α| * ε²)` suffices;
- for `ε > 4 / |α|`, `N ≥ 24 * log(6 * |α|) / ε` suffices. -/
theorem isLpUniformityTester_maxFreqTester_top {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN_bound :
      (ε ≤ 4 / (Fintype.card α : ℝ) ∧
        48 * Real.log (6 * (Fintype.card α : ℝ)) / ((Fintype.card α : ℝ) * ε ^ 2) ≤ N) ∨
      (4 / (Fintype.card α : ℝ) < ε ∧
        24 * Real.log (6 * (Fintype.card α : ℝ)) / ε ≤ N)) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    IsLpUniformityTester (maxFreqTester (α := α) N ε) ⊤ ε := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk0 : 0 < k := by linarith
  have hlog2 : (2 : ℝ) ≤ Real.log (6 * k) := by
    have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpos : (0 : ℝ) < 1 - 1 / 4 := by norm_num
      have hle : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at hle
      have hinv := (le_inv_comm₀ hpos (Real.exp_pos _)).mp hle
      linarith [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
    have h1 : Real.exp 2 ≤ 6 * k := by
      have h8 : Real.exp 2 = (Real.exp (1 / 4 : ℝ)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 8 ≤ (4 / 3 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hq 8
      rw [h8]; linarith [show (4 / 3 : ℝ) ^ 8 ≤ 12 by norm_num]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  have hN_pos_real : (0 : ℝ) < N := by
    rcases hN_bound with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_of_lt_of_le (by positivity) h
  have hN_ge_inv : (ε ≤ 4 / k → 96 / (k * ε ^ 2) ≤ N) ∧ (4 / k < ε → 48 / ε ≤ N) := by
    constructor
    · intro hle
      rcases hN_bound with ⟨_, h⟩ | ⟨hgt, _⟩
      · calc 96 / (k * ε ^ 2) = 48 * 2 / (k * ε ^ 2) := by ring
          _ ≤ 48 * Real.log (6 * k) / (k * ε ^ 2) := by gcongr
          _ ≤ N := h
      · exact (not_lt.mpr hle hgt).elim
    · intro hgt
      rcases hN_bound with ⟨hle, _⟩ | ⟨_, h⟩
      · exact (not_lt.mpr hle hgt).elim
      · calc 48 / ε = 24 * 2 / ε := by ring
          _ ≤ 24 * Real.log (6 * k) / ε := by gcongr
          _ ≤ N := h
  rw [isLpUniformityTester_iff]
  constructor
  · -- Null hypothesis: union bound over `a : α` using Chernoff.
    have hacc : ((iid (uniformOfFintype α) N).bind (maxFreqTester N ε) true).toReal =
        1 - ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
          (if !decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2)
            then 1 else 0) := by
      rw [← acceptProb_eq]; exact acceptProb_pure_eq_one_sub _ _
    rw [hacc]
    suffices htail : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
        (if !decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2)
          then 1 else 0) ≤ 1 / 3 by linarith
    have hunion : ∀ x : Fin N → α,
        (if !decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2)
          then (1 : ℝ) else 0) ≤
        ∑ a : α, ((if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then 1 else 0) +
          (if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0)) := fun x => by
      split_ifs with hx
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_le] at hx
        obtain ⟨a₀, ha₀⟩ := hx
        have h1 : (1 : ℝ) ≤
            (if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a₀ : ℝ) then 1 else 0) +
            (if (occurrenceCount x a₀ : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0) := by
          rcases lt_abs.mp ha₀ with hpos | hneg
          · have hgt : (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a₀ : ℝ) := by
              have : k⁻¹ + ε / 2 < (occurrenceCount x a₀ : ℝ) / (N : ℝ) := by linarith
              rwa [lt_div_iff₀ hN_pos_real, mul_comm] at this
            simp only [hgt, ↓reduceIte]; split_ifs <;> norm_num
          · have hlt : (occurrenceCount x a₀ : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) := by
              have : (occurrenceCount x a₀ : ℝ) / (N : ℝ) < k⁻¹ - ε / 2 := by linarith
              rwa [div_lt_iff₀ hN_pos_real, mul_comm] at this
            simp only [hlt, ↓reduceIte]; split_ifs <;> norm_num
        exact h1.trans (Finset.single_le_sum
          (f := fun a : α =>
            (if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then (1 : ℝ) else 0) +
              if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0)
          (fun a _ => by positivity) (Finset.mem_univ a₀))
      · exact Finset.sum_nonneg fun a _ => by positivity
    calc ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
            (if !decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2)
              then 1 else 0)
        ≤ ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
            ∑ a : α, ((if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then 1 else 0) +
              (if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hunion x) ENNReal.toReal_nonneg
      _ = ∑ a : α, ((∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
              (if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then 1 else 0)) +
            (∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
              (if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ _a : α, (1 / (3 * k) : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hu : (uniformOfFintype α a).toReal = k⁻¹ := by
            rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          rcases hN_bound with ⟨hε_le, hN_ge⟩ | ⟨hε_gt, hN_ge⟩
          · -- Small `ε ≤ 4 / k`: take `t = ± k ε / 4 ∈ [-1, 1]`.
            set t : ℝ := k * ε / 4
            have ht0 : 0 < t := by positivity
            have ht1 : t ≤ 1 := by
              have : k * ε ≤ 4 := by linarith [(le_div_iff₀ hk0).mp hε_le]
              simp only [t]; linarith
            have hexp_le : Real.exp (-(N : ℝ) * k * ε ^ 2 / 16) ≤ 1 / (6 * k) := by
              have h1 : Real.log (6 * k) ≤ (N : ℝ) * k * ε ^ 2 / 16 := by
                have := (div_le_iff₀ (by positivity : 0 < k * ε ^ 2)).mp hN_ge
                linarith
              calc Real.exp (-(N : ℝ) * k * ε ^ 2 / 16)
                  ≤ Real.exp (-Real.log (6 * k)) := Real.exp_le_exp.mpr (by linarith)
                _ = 1 / (6 * k) := by
                    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
            have hup : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
                (if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then 1 else 0) ≤
                1 / (6 * k) := by
              refine (occurrenceCount_chernoff_tail (uniformOfFintype α) a N
                (by linarith) ht1 _ (s := t * ((N : ℝ) * (k⁻¹ + ε / 2)))
                (fun x hx => mul_le_mul_of_nonneg_left hx.le ht0.le)).trans ?_
              rw [hu]
              have halg : -(t * ((N : ℝ) * (k⁻¹ + ε / 2))) + (N : ℝ) * k⁻¹ * (t + t ^ 2) =
                  -(N : ℝ) * k * ε ^ 2 / 16 := by simp only [t]; field_simp; ring
              rw [halg]; exact hexp_le
            have hlo : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
                (if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0) ≤
                1 / (6 * k) := by
              refine (occurrenceCount_chernoff_tail (uniformOfFintype α) a N (t := -t)
                (by linarith) (by linarith) _ (s := (-t) * ((N : ℝ) * (k⁻¹ - ε / 2)))
                (fun x hx => by nlinarith)).trans ?_
              rw [hu]
              have halg : -(-t * ((N : ℝ) * (k⁻¹ - ε / 2))) + (N : ℝ) * k⁻¹ * (-t + (-t) ^ 2) =
                  -(N : ℝ) * k * ε ^ 2 / 16 := by simp only [t]; field_simp; ring
              rw [halg]; exact hexp_le
            have hsum6 : 1 / (6 * k) + 1 / (6 * k) = 1 / (3 * k) := by ring
            linarith
          · -- Large `ε > 4 / k`: lower tail is 0 (`k⁻¹ - ε / 2 < 0`), upper tail uses `t = 1`.
            have hlo0 : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
                (if (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              have hneg : (N : ℝ) * (k⁻¹ - ε / 2) < 0 := by
                have h4 : 4 < k * ε := by linarith [(div_lt_iff₀ hk0).mp hε_gt]
                have hinv : k⁻¹ < ε / 2 := by rw [inv_lt_iff_one_lt_mul₀ hk0]; linarith
                nlinarith
              have hnot : ¬ (occurrenceCount x a : ℝ) < (N : ℝ) * (k⁻¹ - ε / 2) :=
                not_lt.mpr (hneg.le.trans (Nat.cast_nonneg _))
              simp [hnot]
            have hup : ∑ x : Fin N → α, (iid (uniformOfFintype α) N x).toReal *
                (if (N : ℝ) * (k⁻¹ + ε / 2) < (occurrenceCount x a : ℝ) then 1 else 0) ≤
                1 / (6 * k) := by
              refine (occurrenceCount_chernoff_tail (uniformOfFintype α) a N
                (by norm_num : (-1 : ℝ) ≤ 1) le_rfl _ (s := 1 * ((N : ℝ) * (k⁻¹ + ε / 2)))
                (fun x hx => by linarith)).trans ?_
              rw [hu]
              have h4 : 4 < k * ε := by linarith [(div_lt_iff₀ hk0).mp hε_gt]
              have hinv_le : k⁻¹ < ε / 4 := by
                rw [inv_lt_iff_one_lt_mul₀ hk0]; linarith
              have hexp_le : -(1 * ((N : ℝ) * (k⁻¹ + ε / 2))) + (N : ℝ) * k⁻¹ * (1 + 1 ^ 2) ≤
                  -Real.log (6 * k) := by
                have h1 : 24 * Real.log (6 * k) ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN_ge
                nlinarith
              calc Real.exp (-(1 * ((N : ℝ) * (k⁻¹ + ε / 2))) + (N : ℝ) * k⁻¹ * (1 + 1 ^ 2))
                  ≤ Real.exp (-Real.log (6 * k)) := Real.exp_le_exp.mpr hexp_le
                _ = 1 / (6 * k) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
            have hle3 : 1 / (6 * k) ≤ 1 / (3 * k) := by gcongr; norm_num
            linarith
      _ = 1 / 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk_def]; field_simp
  · -- Alternative hypothesis: single-coordinate Chebyshev on witness `a₀` with `|P(a₀) - 1/k| > ε`.
    intro P hP
    rw [lpDist_top_eq] at hP
    have ⟨a₀, ha₀⟩ : ∃ a₀ : α, ε < |(P a₀).toReal - k⁻¹| := by
      by_contra hnot
      push Not at hnot
      have hle : (⨆ i : α, |(P i).toReal - (uniformOfFintype α i).toReal|) ≤ ε := by
        refine ciSup_le fun i => ?_
        rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hk_def]
        exact hnot i
      linarith
    have hacc : ((iid P N).bind (maxFreqTester N ε) true).toReal =
        ∑ x : Fin N → α, (iid P N x).toReal *
          (if decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2)
            then 1 else 0) := by
      rw [← acceptProb_eq]; exact acceptProb_pure _ _
    rw [hacc]
    set q : ℝ := (P a₀).toReal
    set Δ : ℝ := |q - k⁻¹|
    have hΔ_gt : ε < Δ := ha₀
    have hΔ0 : 0 < Δ := hε.trans hΔ_gt
    have hcheb := sum_mul_ite_le_sum_mul_sq_div (iid P N)
      (fun x => (occurrenceCount x a₀ : ℝ) / (N : ℝ)) q (c := Δ / 2) (by positivity)
      (fun x => decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2) = true)
      (fun x hx => by
        have hall := of_decide_eq_true hx a₀
        have htri : Δ ≤ |(occurrenceCount x a₀ : ℝ) / (N : ℝ) - k⁻¹| +
            |(occurrenceCount x a₀ : ℝ) / (N : ℝ) - q| := by
          have h1 := abs_sub_le q ((occurrenceCount x a₀ : ℝ) / (N : ℝ)) k⁻¹
          rw [abs_sub_comm q ((occurrenceCount x a₀ : ℝ) / (N : ℝ))] at h1
          linarith
        linarith)
    have hcheb' : ∑ x : Fin N → α, (iid P N x).toReal *
        (if decide (∀ a : α, |(occurrenceCount x a : ℝ) / (N : ℝ) - k⁻¹| ≤ ε / 2) then 1 else 0) ≤
        (∑ x : Fin N → α, (iid P N x).toReal *
          ((occurrenceCount x a₀ : ℝ) / (N : ℝ) - q) ^ 2) / (Δ / 2) ^ 2 := by
      simpa using hcheb
    refine hcheb'.trans ?_
    -- Variance of `X_{a₀} / N` is `q (1 - q) / N ≤ q / N`.
    have hvar : ∑ x : Fin N → α,
        (iid P N x).toReal * ((occurrenceCount x a₀ : ℝ) / (N : ℝ) - q) ^ 2 =
        q * (1 - q) / (N : ℝ) := by
      have hexp : ∀ x : Fin N → α,
          (iid P N x).toReal * ((occurrenceCount x a₀ : ℝ) / (N : ℝ) - q) ^ 2 =
          ((iid P N x).toReal * ((occurrenceCount x a₀ : ℝ) * (occurrenceCount x a₀ : ℝ))) /
              (N : ℝ) ^ 2 -
            (2 * q / (N : ℝ)) * ((iid P N x).toReal * (occurrenceCount x a₀ : ℝ)) +
            q ^ 2 * (iid P N x).toReal := fun x => by field_simp; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum]
      rw [sum_iid_mul_occurrenceCount_mul_occurrenceCount P a₀ a₀ N,
        sum_iid_mul_occurrenceCount P a₀ N, sum_toReal]
      simp only [↓reduceIte]
      have hN0 : (N : ℝ) ≠ 0 := hN_pos_real.ne'
      field_simp; ring
    rw [hvar, div_le_iff₀ (by positivity)]
    have hq_le : q ≤ k⁻¹ + Δ := by
      have : q - k⁻¹ ≤ Δ := le_abs_self _
      linarith
    have hvar_le : q * (1 - q) / (N : ℝ) ≤ (k⁻¹ + Δ) / (N : ℝ) := by
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have : q * (1 - q) ≤ k⁻¹ + Δ := by nlinarith
      exact div_le_div_of_nonneg_right this hN_pos_real.le
    suffices hfin : (k⁻¹ + Δ) / (N : ℝ) ≤ (1 / 12 : ℝ) * Δ ^ 2 by
      linarith [show 1 / 3 * (Δ / 2) ^ 2 = (1 / 12 : ℝ) * Δ ^ 2 by ring]
    rw [div_le_iff₀ hN_pos_real]
    by_cases hε_gt : 4 / k < ε
    · have hN48 : 48 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp (hN_ge_inv.2 hε_gt)
      have hk_inv : k⁻¹ < ε / 4 := by
        have h4 : 4 < k * ε := by linarith [(div_lt_iff₀ hk0).mp hε_gt]
        rw [inv_lt_iff_one_lt_mul₀ hk0]; linarith
      have hsum_le : k⁻¹ + Δ ≤ (5 / 4 : ℝ) * Δ := by linarith
      have hNΔ : 48 ≤ (N : ℝ) * Δ := by nlinarith
      nlinarith
    · push Not at hε_gt
      have hN96 : 96 ≤ (N : ℝ) * (k * ε ^ 2) := (div_le_iff₀ (by positivity)).mp (hN_ge_inv.1 hε_gt)
      have hke : k * ε ≤ 4 := by linarith [(le_div_iff₀ hk0).mp hε_gt]
      have hN24 : 24 ≤ (N : ℝ) * ε := by
        have hfac : (N : ℝ) * (k * ε ^ 2) = ((N : ℝ) * ε) * (k * ε) := by ring
        have hle4 : ((N : ℝ) * ε) * (k * ε) ≤ ((N : ℝ) * ε) * 4 :=
          mul_le_mul_of_nonneg_left hke (by positivity)
        linarith
      have h1 : 96 * k⁻¹ ≤ (N : ℝ) * ε ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hk0]; linarith
      have hεΔ2 : (N : ℝ) * ε ^ 2 ≤ (N : ℝ) * Δ ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hN_pos_real.le
      have h1' : k⁻¹ ≤ (1 / 96 : ℝ) * ((N : ℝ) * Δ ^ 2) := by linarith
      have h2' : Δ ≤ (1 / 24 : ℝ) * ((N : ℝ) * Δ ^ 2) := by nlinarith
      linarith

/-! ### Part 3: Lower bounds for `1 ≤ p ≤ 2` (Paninski + permutation birthday) -/

/-- For any `ℓ_p` uniformity tester `T` and mixture `μ.bind (fun i => iid (P i) N)` over
distributions `P i` with `lpDist p (P i) U_α > ε`, `1/3 ≤ dist (iid U_α N) (mixture)`. -/
theorem one_third_le_dist_of_isLpUniformityTester {α ι : Type*} [Fintype α] [Nonempty α]
    [Finite ι] {N : ℕ} {T : (Fin N → α) → PMF Bool} {p : ℝ≥0∞} {ε : ℝ}
    (hT : IsLpUniformityTester T p ε) (μ : PMF ι) (P : ι → PMF α)
    (hfar : ∀ i, ε < lpDist p (P i) (uniformOfFintype α)) :
    (1 / 3 : ℝ) ≤ dist (iid (uniformOfFintype α) N) (μ.bind fun i => iid (P i) N) := by
  let _ := Fintype.ofFinite ι
  rw [isLpUniformityTester_iff] at hT
  have h1 : (2 / 3 : ℝ) ≤ ((iid (uniformOfFintype α) N).bind T true).toReal := hT.1
  have h2 : (((μ.bind fun i => iid (P i) N).bind T) true).toReal ≤ 1 / 3 := by
    rw [PMF.bind_bind]
    have hsum : ((μ.bind fun i => (iid (P i) N).bind T) true).toReal =
        ∑ i : ι, (μ i).toReal * (((iid (P i) N).bind T) true).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top i) (PMF.apply_ne_top _ _)]
      exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
    rw [hsum]
    calc ∑ i : ι, (μ i).toReal * (((iid (P i) N).bind T) true).toReal
        ≤ ∑ i : ι, (μ i).toReal * (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hT.2 (P i) (hfar i)) ENNReal.toReal_nonneg
      _ = 1 / 3 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hdiff : |((iid (uniformOfFintype α) N).bind T true).toReal -
      (((μ.bind fun i => iid (P i) N).bind T) true).toReal| ≤
      dist (iid (uniformOfFintype α) N) (μ.bind fun i => iid (P i) N) := by
    have hdpi : dist ((iid (uniformOfFintype α) N).bind T)
        ((μ.bind fun i => iid (P i) N).bind T) ≤
        dist (iid (uniformOfFintype α) N) (μ.bind fun i => iid (P i) N) :=
      dist_bind_le _ _ T
    refine le_trans ?_ hdpi
    rw [dist_eq, Fintype.sum_bool]
    have hfalse : ∀ q : PMF Bool, (q false).toReal = 1 - (q true).toReal := fun q => by
      have h := sum_toReal q
      rw [Fintype.sum_bool] at h; linarith
    rw [hfalse, hfalse]
    have heq : |(1 - ((iid (uniformOfFintype α) N).bind T true).toReal) -
        (1 - (((μ.bind fun i => iid (P i) N).bind T) true).toReal)| =
        |((iid (uniformOfFintype α) N).bind T true).toReal -
          (((μ.bind fun i => iid (P i) N).bind T) true).toReal| := by
      rw [show (1 - ((iid (uniformOfFintype α) N).bind T true).toReal) -
          (1 - (((μ.bind fun i => iid (P i) N).bind T) true).toReal) =
          -(((iid (uniformOfFintype α) N).bind T true).toReal -
            (((μ.bind fun i => iid (P i) N).bind T) true).toReal) by ring, abs_neg]
    rw [heq]; linarith
  have hge : 1 / 3 ≤ ((iid (uniformOfFintype α) N).bind T true).toReal -
      (((μ.bind fun i => iid (P i) N).bind T) true).toReal := by linarith
  exact hge.trans ((le_abs_self _).trans hdiff)

/-- **Permutation-symmetry birthday lower bound**: for any `s ≤ |α| / 2` with `0 < s`,
if `ε < (1 / 2) * s^{-(p-1)/p}` (`1 ≤ p`), then any `ℓ_p` uniformity tester requires
`N ≥ √(s / 3)` samples (`(1 / 3) * s ≤ N²`). -/
private lemma birthday_uniformity_lower_bound {α : Type*} [Fintype α] [Nonempty α]
    {s : ℕ} (hs_pos : 0 < s) (h2s : 2 * s ≤ Fintype.card α)
    {p ε : ℝ} (hp1 : 1 ≤ p) (hsep : ε < (1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p))
    {N : ℕ} {T : (Fin N → α) → PMF Bool}
    (hT : IsLpUniformityTester T (ENNReal.ofReal p) ε) :
    (1 / 3 : ℝ) * (s : ℝ) ≤ (N : ℝ) ^ 2 := by
  classical
  have hp_pos : 0 < p := by linarith
  have hs_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hk_r : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h2sr : 2 * (s : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast h2s
  -- Base uniform distribution `P₀` on `s` elements inside `α`.
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  let emb : Fin s ↪ α := (Fin.castLEEmb (by omega : s ≤ Fintype.card α)).trans
    (Fintype.equivFin α).symm.toEmbedding
  let P₀ : PMF α := (uniformOfFintype (Fin s)).map emb
  have hP₀_apply : ∀ a : α, (P₀ a).toReal = if a ∈ Set.range emb then (s : ℝ)⁻¹ else 0 :=
    fun a => by
    simp only [P₀, PMF.map_apply, tsum_fintype]
    by_cases ha : a ∈ Set.range emb
    · obtain ⟨j, rfl⟩ := ha
      rw [Finset.sum_eq_single j]
      · simp [uniformOfFintype_apply]
      · intro i _ hij; simp [show emb j ≠ emb i from fun h => hij (emb.injective h).symm]
      · simp
    · simp only [ha, ↓reduceIte]
      have h0 : ∑ i : Fin s, (if a = emb i then uniformOfFintype (Fin s) i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [show a ≠ emb i from fun h => ha ⟨i, h.symm⟩]
      rw [h0, ENNReal.toReal_zero]
  let P : Equiv.Perm α → PMF α := fun π => P₀.map π
  have hP_far : ∀ π : Equiv.Perm α, ε < lpDist (ENNReal.ofReal p) (P π) (uniformOfFintype α) := by
    intro π
    refine hsep.trans_le ?_
    rw [lpDist_ofReal_eq hp_pos.le]
    have hsum_ge : ((1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p)) ^ p ≤
        ∑ a : α, |(P π a).toReal - (uniformOfFintype α a).toReal| ^ p := by
      have hsub : ∀ j : Fin s,
          (1 / (2 * (s : ℝ))) ^ p ≤
            |(P π (π (emb j))).toReal - (uniformOfFintype α (π (emb j))).toReal| ^ p := fun j => by
        have hmap : P π (π (emb j)) = P₀ (emb j) := by
          simp only [P, PMF.map_apply, tsum_fintype]
          rw [Finset.sum_eq_single (emb j)]
          · simp
          · intro b _ hb; simp [show π (emb j) ≠ π b from fun h => hb (π.injective h).symm]
          · simp
        rw [hmap, hP₀_apply]
        simp only [Set.mem_range.mpr ⟨j, rfl⟩, ↓reduceIte, uniformOfFintype_apply,
          ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        have hdiff : 1 / (2 * (s : ℝ)) ≤ |(s : ℝ)⁻¹ - (Fintype.card α : ℝ)⁻¹| := by
          have hinv : (Fintype.card α : ℝ)⁻¹ ≤ (2 * (s : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) h2sr
          have hpos_diff : 1 / (2 * (s : ℝ)) ≤ (s : ℝ)⁻¹ - (Fintype.card α : ℝ)⁻¹ := by
            have : (s : ℝ)⁻¹ - (2 * (s : ℝ))⁻¹ = 1 / (2 * (s : ℝ)) := by field_simp; ring
            linarith
          exact hpos_diff.trans (le_abs_self _)
        exact Real.rpow_le_rpow (by positivity) hdiff hp_pos.le
      calc ((1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p)) ^ p
          = (s : ℝ) * (1 / (2 * (s : ℝ))) ^ p := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hs_r.le,
              div_mul_cancel₀ _ hp_pos.ne', one_div, Real.inv_rpow (by norm_num),
              one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hs_r.le,
              mul_inv, Real.rpow_neg hs_r.le, Real.rpow_sub hs_r, Real.rpow_one]
            field_simp
        _ = ∑ _j : Fin s, (1 / (2 * (s : ℝ))) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin s,
              |(P π (π (emb j))).toReal - (uniformOfFintype α (π (emb j))).toReal| ^ p :=
            Finset.sum_le_sum fun j _ => hsub j
        _ = ∑ a ∈ Finset.univ.map (emb.trans π.toEmbedding),
              |(P π a).toReal - (uniformOfFintype α a).toReal| ^ p :=
            (Finset.sum_map Finset.univ (emb.trans π.toEmbedding)
              fun a => |(P π a).toReal - (uniformOfFintype α a).toReal| ^ p).symm
        _ ≤ ∑ a : α, |(P π a).toReal - (uniformOfFintype α a).toReal| ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p)
        = (((1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p)) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ a : α, |(P π a).toReal - (uniformOfFintype α a).toReal| ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hsum_ge (by positivity)
  let M : PMF (Fin N → α) := (uniformOfFintype (Equiv.Perm α)).bind fun π => iid (P π) N
  have htv_ge : (1 / 3 : ℝ) ≤ dist (iid (uniformOfFintype α) N) M :=
    one_third_le_dist_of_isLpUniformityTester hT (uniformOfFintype (Equiv.Perm α)) P hP_far
  -- Permutation invariance of `M`: `M (σ ∘ x) = M x` for all `σ : Equiv.Perm α`.
  have hM_perm : ∀ (σ : Equiv.Perm α) (x : Fin N → α), M (σ ∘ x) = M x := fun σ x => by
    simp only [M, PMF.bind_apply, tsum_fintype]
    refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_).symm
    simp only [uniformOfFintype_apply]
    congr 1
    simp only [iid_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [P, Function.comp_apply, PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hiff : x j = π b ↔ σ (x j) = (Equiv.mulLeft σ π) b := by
      change x j = π b ↔ σ (x j) = (σ * π) b
      simp [Equiv.Perm.mul_apply]
    simp only [hiff]
  -- Any two injective tuples `x, y : Fin N → α` are related by a permutation, so `M x = M y`.
  have hM_const_inj : ∀ x y : Fin N → α, Function.Injective x → Function.Injective y →
      M x = M y := fun x y hx hy => by
    let Sx : Finset α := Finset.univ.image x
    let Sy : Finset α := Finset.univ.image y
    have hcard_eq : Sx.card = Sy.card := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_image_of_injective _ hy]
    let e_in : {a // a ∈ Sx} ≃ {a // a ∈ Sy} :=
      { toFun := fun a =>
          let i := Classical.choose (Finset.mem_image.mp a.2)
          ⟨y i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        invFun := fun b =>
          let i := Classical.choose (Finset.mem_image.mp b.2)
          ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        left_inv := fun a => by
          apply Subtype.ext
          set i := Classical.choose (Finset.mem_image.mp a.2)
          have hi : x i = a.1 := (Classical.choose_spec (Finset.mem_image.mp a.2)).2
          have hmemy : y i ∈ Sy := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hj : y (Classical.choose (Finset.mem_image.mp hmemy)) = y i :=
            (Classical.choose_spec (Finset.mem_image.mp hmemy)).2
          dsimp only
          rw [hy hj, hi]
        right_inv := fun b => by
          apply Subtype.ext
          set i := Classical.choose (Finset.mem_image.mp b.2)
          have hi : y i = b.1 := (Classical.choose_spec (Finset.mem_image.mp b.2)).2
          have hmemx : x i ∈ Sx := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hj : x (Classical.choose (Finset.mem_image.mp hmemx)) = x i :=
            (Classical.choose_spec (Finset.mem_image.mp hmemx)).2
          dsimp only
          rw [hx hj, hi] }
    let e_out : {a // a ∉ Sx} ≃ {a // a ∉ Sy} :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_eq])
    let σ : Equiv.Perm α :=
      (Equiv.sumCompl (· ∈ Sx)).symm.trans ((Equiv.sumCongr e_in e_out).trans
        (Equiv.sumCompl (· ∈ Sy)))
    have hσx : σ ∘ x = y := by
      ext i
      simp only [Function.comp_apply, σ, Equiv.trans_apply]
      have hmem : x i ∈ Sx := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [Equiv.sumCompl_symm_apply_of_pos hmem, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      dsimp only [e_in]
      have hi := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      exact congrArg y (hx hi)
    rw [← hσx, hM_perm]
  -- Non-injective mass under `M` and `iid U N` is bounded by `N.choose 2 / s` and `N.choose 2 / k`.
  have hM_noninj :
      ∑ x ∈ Finset.univ.filter (fun x : Fin N → α => ¬ Function.Injective x), (M x).toReal ≤
        (N.choose 2 : ℝ) * (s : ℝ)⁻¹ := by
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : Fin N → α => ¬ Function.Injective x), (M x).toReal =
        (M.toOuterMeasure {x | ¬ Function.Injective x}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
        by_cases hx : ¬ Function.Injective x
        · rw [Set.indicator_of_mem hx]; exact M.apply_ne_top x
        · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ¬ Function.Injective x
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    rw [hsum_eq, bind_toOuterMeasure_toReal]
    calc ∑ π : Equiv.Perm α, (uniformOfFintype (Equiv.Perm α) π).toReal *
            ((iid (P π) N).toOuterMeasure {x | ¬ Function.Injective x}).toReal
        ≤ ∑ π : Equiv.Perm α, (uniformOfFintype (Equiv.Perm α) π).toReal *
            ((N.choose 2 : ℝ) * (s : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine iid_not_injective_le_of_mass_le (P π) N fun a => ?_
          have hmap : P π a = P₀ (π.symm a) := by
            simp only [P, PMF.map_apply, tsum_fintype]
            rw [Finset.sum_eq_single (π.symm a)]
            · simp
            · intro b _ hb
              have hne : a ≠ π b :=
                fun h => hb (by rw [h, Equiv.symm_apply_apply] : π.symm a = b).symm
              simp [hne]
            · simp
          rw [hmap, hP₀_apply]; split_ifs
          · exact le_rfl
          · positivity
      _ = (N.choose 2 : ℝ) * (s : ℝ)⁻¹ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hU_noninj :
      ∑ x ∈ Finset.univ.filter (fun x : Fin N → α => ¬ Function.Injective x),
          (iid (uniformOfFintype α) N x).toReal ≤
        (N.choose 2 : ℝ) * (s : ℝ)⁻¹ := by
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : Fin N → α => ¬ Function.Injective x),
            (iid (uniformOfFintype α) N x).toReal =
        ((iid (uniformOfFintype α) N).toOuterMeasure {x | ¬ Function.Injective x}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
        by_cases hx : ¬ Function.Injective x
        · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ x
        · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ¬ Function.Injective x
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    rw [hsum_eq]
    refine iid_not_injective_le_of_mass_le (uniformOfFintype α) N fun a => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_anti₀ hs_r (by linarith)
  -- Bound `dist (iid U N) M ≤ (3 / 2) * (N.choose 2 / s)` by splitting `univ` into `Inj` and
  -- `Injᶜ`.
  have htv_le : dist (iid (uniformOfFintype α) N) M ≤
    (3 / 2 : ℝ) * ((N.choose 2 : ℝ) * (s : ℝ)⁻¹) := by
    set S_inj := Finset.univ.filter (fun x : Fin N → α => Function.Injective x)
    set S_non := Finset.univ.filter (fun x : Fin N → α => ¬ Function.Injective x)
    rw [dist_eq]
    have hsplit : ∑ x : Fin N → α, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal| =
        (∑ x ∈ S_inj, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal|) +
        (∑ x ∈ S_non, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal|) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have hnon_le : ∑ x ∈ S_non, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal| ≤
        2 * ((N.choose 2 : ℝ) * (s : ℝ)⁻¹) := by
      calc ∑ x ∈ S_non, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal|
          ≤ ∑ x ∈ S_non, ((iid (uniformOfFintype α) N x).toReal + (M x).toReal) :=
            Finset.sum_le_sum fun x _ => by
              have h1 : 0 ≤ (iid (uniformOfFintype α) N x).toReal := ENNReal.toReal_nonneg
              have h2 : 0 ≤ (M x).toReal := ENNReal.toReal_nonneg
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
        _ = (∑ x ∈ S_non, (iid (uniformOfFintype α) N x).toReal) + (∑ x ∈ S_non, (M x).toReal) :=
            Finset.sum_add_distrib
        _ ≤ 2 * ((N.choose 2 : ℝ) * (s : ℝ)⁻¹) := by linarith
    have hinj_le : ∑ x ∈ S_inj, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal| ≤
        (N.choose 2 : ℝ) * (s : ℝ)⁻¹ := by
      by_cases hne : S_inj.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀_inj : Function.Injective x₀ := (Finset.mem_filter.mp hx₀).2
        have hconst : ∀ x ∈ S_inj,
            (iid (uniformOfFintype α) N x).toReal - (M x).toReal =
            (iid (uniformOfFintype α) N x₀).toReal - (M x₀).toReal := fun x hx => by
          have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
          rw [hM_const_inj x x₀ hx_inj hx₀_inj]
          congr 2
          simp [iid_apply, uniformOfFintype_apply]
        have heq_abs : ∑ x ∈ S_inj, |(iid (uniformOfFintype α) N x).toReal - (M x).toReal| =
            |∑ x ∈ S_inj, ((iid (uniformOfFintype α) N x).toReal - (M x).toReal)| := by
          rw [Finset.sum_congr rfl fun x hx => congrArg abs (hconst x hx),
            Finset.sum_congr rfl fun x hx => hconst x hx, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S_inj.card)]
        rw [heq_abs, Finset.sum_sub_distrib]
        have hU_tot : (∑ x ∈ S_inj, (iid (uniformOfFintype α) N x).toReal) +
            (∑ x ∈ S_non, (iid (uniformOfFintype α) N x).toReal) = 1 := by
          rw [Finset.sum_filter_add_sum_filter_not]; exact sum_toReal _
        have hM_tot : (∑ x ∈ S_inj, (M x).toReal) + (∑ x ∈ S_non, (M x).toReal) = 1 := by
          rw [Finset.sum_filter_add_sum_filter_not]; exact sum_toReal _
        have hdiff_eq : (∑ x ∈ S_inj, (iid (uniformOfFintype α) N x).toReal) -
            (∑ x ∈ S_inj, (M x).toReal) =
            (∑ x ∈ S_non, (M x).toReal) - (∑ x ∈ S_non, (iid (uniformOfFintype α) N x).toReal) := by
          linarith
        rw [hdiff_eq]
        have hnnU : 0 ≤ ∑ x ∈ S_non, (iid (uniformOfFintype α) N x).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hnnM : 0 ≤ ∑ x ∈ S_non, (M x).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    linarith
  have hch_le : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h1 : (1 / 3 : ℝ) ≤ (3 / 4 : ℝ) * ((N : ℝ) ^ 2 * (s : ℝ)⁻¹) := by
    calc (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) * ((N.choose 2 : ℝ) * (s : ℝ)⁻¹) := htv_ge.trans htv_le
      _ ≤ (3 / 2 : ℝ) * (((N : ℝ) ^ 2 / 2) * (s : ℝ)⁻¹) := by gcongr
      _ = (3 / 4 : ℝ) * ((N : ℝ) ^ 2 * (s : ℝ)⁻¹) := by ring
  have h2 : (4 / 9 : ℝ) * (s : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 hs_r.le
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hs_r.ne', mul_one] at this
    linarith
  linarith

/-! ### Part 4: Lemma 5 & Corollary 2 for `1 ≤ p ≤ 2` (`main.tex:271-273, 539-541`) -/

private lemma lpDist_one_le_card_rpow_mul_lpDist {α : Type*} [Fintype α]
    {p : ℝ} (hp1 : 1 ≤ p) (P Q : PMF α) :
    lpDist 1 P Q ≤ (Fintype.card α : ℝ) ^ ((p - 1) / p) * lpDist (ENNReal.ofReal p) P Q := by
  have hp0 : 0 < p := by linarith
  by_cases h1 : p = 1
  · subst h1; simp [show ENNReal.ofReal 1 = 1 by norm_num]
  have hp1' : 1 < p := lt_of_le_of_ne hp1 (Ne.symm h1)
  have hpm1 : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1', ?_⟩
    simp only [q]; field_simp; ring
  have hhol := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset α)
    (fun a => |(P a).toReal - (Q a).toReal|) (fun _ => (1 : ℝ)) hpq
  simp only [mul_one, abs_abs, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← lpDist_one_eq, ← lpDist_ofReal_eq hp0.le] at hhol
  rw [one_div, show q⁻¹ = (p - 1) / p by simp only [q]; field_simp, mul_comm] at hhol
  exact hhol

/-- **Lemma 5 (`1 ≤ p ≤ 2`, Table 2 rows 1–2, `main.tex:539-541`)**:
- Regime 1 (`ε ≥ k^{-(p-1)/p}`): `Θ_p(ε^{-p/(2(p-1))})` samples are necessary and sufficient;
- Regime 2 (`ε < k^{-(p-1)/p}`): `Θ(k^{(4-3p)/(2p)} ε⁻²)` samples are necessary and sufficient. -/
theorem lemma_uniformity_testing_classical_le_two {α : Type*} [Fintype α]
    [Nonempty α] (heven : Even (Fintype.card α)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    -- Upper bound, Regime 1 (`ε ≥ k^{-(p-1)/p}`)
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → (Fintype.card α : ℝ) ^ (-(p - 1) / p) ≤ ε →
      ∀ {N : ℕ}, 2 ≤ N → 200 * (4 / ε) ^ (p / (2 * (p - 1))) + 1 ≤ N →
        ∃ T : (Fin N → α) → PMF Bool, IsLpUniformityTester T (ENNReal.ofReal p) ε) ∧
    -- Upper bound, Regime 2 (`ε < k^{-(p-1)/p}`)
    (∀ {ε : ℝ}, 0 < ε → ε < (Fintype.card α : ℝ) ^ (-(p - 1) / p) →
      ∀ {N : ℕ}, 2 ≤ N →
        200 * (Fintype.card α : ℝ) ^ ((4 - 3 * p) / (2 * p)) * ε ^ (-2 : ℝ) + 1 ≤ N →
        ∃ T : (Fin N → α) → PMF Bool, IsLpUniformityTester T (ENNReal.ofReal p) ε) ∧
    -- Lower bound, Regime 1 (`ε ≥ k^{-(p-1)/p}`, `ε ≤ 1/6`)
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 6 → (Fintype.card α : ℝ) ^ (-(p - 1) / p) ≤ ε →
      ∀ {N : ℕ} {T : (Fin N → α) → PMF Bool}, IsLpUniformityTester T (ENNReal.ofReal p) ε →
        (1 / 6 : ℝ) * (1 / (3 * ε)) ^ (p / (p - 1)) ≤ (N : ℝ) ^ 2) ∧
    -- Lower bound, Regime 2 (`ε ≤ (2/3) * k^{-(p-1)/p}`)
    (∀ {ε : ℝ}, 0 < ε → ε ≤ (2 / 3 : ℝ) * (Fintype.card α : ℝ) ^ (-(p - 1) / p) →
      ∀ {N : ℕ} {T : (Fin N → α) → PMF Bool}, IsLpUniformityTester T (ENNReal.ofReal p) ε →
        (2 / 9 : ℝ) * (Fintype.card α : ℝ) ^ ((4 - 3 * p) / (2 * p)) * ε ^ (-2 : ℝ) ≤ N) := by
  classical
  have hp_pos : 0 < p := by linarith
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk_pos : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ge2 : 2 ≤ Fintype.card α := by
    obtain ⟨m, hm⟩ := heven
    have hpos := Fintype.card_pos (α := α)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Upper bound Regime 1
    intro ε hε0 hε1 hreg N hN2 hN_bound
    have hp1' : 1 < p := by
      by_contra hle
      have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
      subst hpeq; simp only [sub_self, neg_zero, zero_div, Real.rpow_zero] at hreg; linarith
    have hpm1 : 0 < p - 1 := by linarith
    set ε₂ : ℝ := (ε / 2) ^ (p / (2 * (p - 1)))
    have hε₂_pos : 0 < ε₂ := by positivity
    have h2_le_4 : (2 / ε) ^ (p / (2 * (p - 1))) ≤ (4 / ε) ^ (p / (2 * (p - 1))) :=
      Real.rpow_le_rpow (by positivity) (by gcongr; norm_num) (by positivity)
    have hN_b : 200 / ε₂ ≤ (N : ℝ) - 1 := by
      have hinv : ε₂⁻¹ = (2 / ε) ^ (p / (2 * (p - 1))) := by
        simp only [ε₂, ← Real.inv_rpow (by positivity : 0 ≤ ε / 2), inv_div]
      rw [div_eq_mul_inv, hinv]; linarith
    have hN_a : 200 / (Real.sqrt k * ε₂ ^ 2) ≤ (N : ℝ) - 1 := by
      have hprod : 1 ≤ Real.sqrt k * ε₂ * (2 : ℝ) ^ (p / (2 * (p - 1))) := by
        have h1 : k ^ (-(1 / 2 : ℝ)) ≤ ε ^ (p / (2 * (p - 1))) := by
          calc k ^ (-(1 / 2 : ℝ))
              = (k ^ (-(p - 1) / p)) ^ (p / (2 * (p - 1))) := by
                rw [← Real.rpow_mul hk_pos.le]; congr 1; field_simp
            _ ≤ ε ^ (p / (2 * (p - 1))) :=
                Real.rpow_le_rpow (by positivity) hreg (by positivity)
        have h2 : ε ^ (p / (2 * (p - 1))) = ε₂ * (2 : ℝ) ^ (p / (2 * (p - 1))) := by
          simp only [ε₂, ← Real.mul_rpow (by positivity : 0 ≤ ε / 2) (by norm_num : (0 : ℝ) ≤ 2),
            div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [h2, Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow] at h1
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg k)
        rwa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne', ← mul_assoc] at this
      have hcheck : 200 / (Real.sqrt k * ε₂ ^ 2) ≤ 200 * (4 / ε) ^ (p / (2 * (p - 1))) := by
        have h4eq : (4 / ε) ^ (p / (2 * (p - 1))) =
            (2 : ℝ) ^ (p / (2 * (p - 1))) * ε₂⁻¹ := by
          simp only [ε₂, ← Real.inv_rpow (by positivity : 0 ≤ ε / 2), inv_div,
            ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 2 / ε)]
          congr 1; ring
        rw [h4eq, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 200 by norm_num)
        have : 200 * ((2 : ℝ) ^ (p / (2 * (p - 1))) * ε₂⁻¹) * (Real.sqrt k * ε₂ ^ 2) =
            200 * (Real.sqrt k * ε₂ * (2 : ℝ) ^ (p / (2 * (p - 1)))) := by
          field_simp [hε₂_pos.ne']
        linarith
      linarith
    have htest := isLpUniformityTester_l2CollisionTester (α := α) hε₂_pos hN2 hN_a hN_b
    refine ⟨l2CollisionTester N ε₂, ?_⟩
    rw [isLpUniformityTester_iff] at htest ⊢
    refine ⟨htest.1, fun P hP => htest.2 P ?_⟩
    have hint := lpDist_rpow_le_two_rpow_mul_lpDist_two_sq hp1' hp2 P (uniformOfFintype α)
    have h1 : ε ^ (p / (p - 1)) < (1 / 4 : ℝ) * (2 : ℝ) ^ (p / (p - 1)) *
        lpDist 2 P (uniformOfFintype α) ^ 2 :=
      lt_of_lt_of_le (Real.rpow_lt_rpow hε0.le hP (by positivity)) hint
    have h2 : ε₂ ^ 2 < lpDist 2 P (uniformOfFintype α) ^ 2 := by
      have hsq : ε₂ ^ 2 = (ε / 2) ^ (p / (p - 1)) := by
        simp only [ε₂, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ ε / 2)]
        congr 1; push_cast; field_simp
      rw [hsq, Real.div_rpow hε0.le (by norm_num : (0 : ℝ) ≤ 2)]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (p / (p - 1)) := by positivity
      rw [div_lt_iff₀ h2p]
      nlinarith
    nlinarith [lpDist_nonneg 2 P (uniformOfFintype α)]
  · -- Upper bound Regime 2
    intro ε hε0 hreg N hN2 hN_bound
    set ε₂ : ℝ := ε * k ^ (-(2 - p) / (2 * p))
    have hε₂_pos : 0 < ε₂ := by positivity
    have hN_a : 200 / (Real.sqrt k * ε₂ ^ 2) ≤ (N : ℝ) - 1 := by
      have hk2sq : (k ^ (-(2 - p) / (2 * p))) ^ 2 = k ^ (-(2 - p) / p) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hk_pos.le]; congr 1; ring
      have heq : 200 / (Real.sqrt k * ε₂ ^ 2) =
          200 * k ^ ((4 - 3 * p) / (2 * p)) * ε ^ (-2 : ℝ) := by
        simp only [ε₂]
        rw [mul_pow, hk2sq, Real.sqrt_eq_rpow, Real.rpow_neg hε0.le, Real.rpow_two,
          mul_comm (ε ^ 2), ← mul_assoc, ← Real.rpow_add hk_pos]
        have hexp : (1 : ℝ) / 2 + -(2 - p) / p = -((4 - 3 * p) / (2 * p)) := by field_simp; ring
        rw [hexp, Real.rpow_neg hk_pos.le]
        field_simp [hε0.ne', (Real.rpow_pos_of_pos hk_pos _).ne']
      rw [heq]; linarith
    have hN_b : 200 / ε₂ ≤ (N : ℝ) - 1 := by
      have hle : 200 / ε₂ ≤ 200 / (Real.sqrt k * ε₂ ^ 2) := by
        rw [div_le_div_iff₀ hε₂_pos (by positivity)]
        have h1 : Real.sqrt k * ε₂ ≤ 1 := by
          simp only [ε₂, Real.sqrt_eq_rpow]
          have hpow : k ^ ((1 : ℝ) / 2) * k ^ (-(2 - p) / (2 * p)) = k ^ ((p - 1) / p) := by
            rw [← Real.rpow_add hk_pos]; congr 1; field_simp; ring
          calc k ^ ((1 : ℝ) / 2) * (ε * k ^ (-(2 - p) / (2 * p)))
              = ε * (k ^ ((1 : ℝ) / 2) * k ^ (-(2 - p) / (2 * p))) := by ring
            _ = ε * k ^ ((p - 1) / p) := by rw [hpow]
            _ ≤ k ^ (-(p - 1) / p) * k ^ ((p - 1) / p) :=
                mul_le_mul_of_nonneg_right hreg.le (by positivity)
            _ = 1 := by
                rw [← Real.rpow_add hk_pos, show -(p - 1) / p + (p - 1) / p = 0 by ring,
                  Real.rpow_zero]
        nlinarith
      exact hle.trans hN_a
    have htest := isLpUniformityTester_l2CollisionTester (α := α) hε₂_pos hN2 hN_a hN_b
    refine ⟨l2CollisionTester N ε₂, ?_⟩
    rw [isLpUniformityTester_iff] at htest ⊢
    refine ⟨htest.1, fun P hP => htest.2 P ?_⟩
    have hhol := lpDist_le_card_rpow_mul_lpDist_two hp1 hp2 P (uniformOfFintype α)
    have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hP hhol)
      (Real.rpow_pos_of_pos hk_pos (-(2 - p) / (2 * p)))
    have hcan : k ^ ((2 - p) / (2 * p)) * lpDist 2 P (uniformOfFintype α) *
        k ^ (-(2 - p) / (2 * p)) = lpDist 2 P (uniformOfFintype α) := by
      rw [mul_right_comm, ← Real.rpow_add hk_pos,
        show (2 - p) / (2 * p) + -(2 - p) / (2 * p) = 0 by ring, Real.rpow_zero, one_mul]
    linarith
  · -- Lower bound Regime 1 via birthday lower bound.
    intro ε hε0 hε_hi hreg N T hT
    have hp1' : 1 < p := by
      by_contra hle
      have hpeq : p = 1 := le_antisymm (not_lt.mp hle) hp1
      subst hpeq; simp only [sub_self, neg_zero, zero_div, Real.rpow_zero] at hreg; linarith
    have hpm1 : 0 < p - 1 := by linarith
    set X : ℝ := (1 / (3 * ε)) ^ (p / (p - 1))
    have hX_ge2 : 2 ≤ X := by
      have h1 : (2 : ℝ) ≤ 1 / (3 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hexp : 1 ≤ p / (p - 1) := by rw [one_le_div hpm1]; linarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (p / (p - 1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ ≤ X := Real.rpow_le_rpow (by norm_num) h1 (by positivity)
    have hX_le_half : 2 * X ≤ k := by
      have h1 : 1 / (3 * ε) ≤ (1 / 3 : ℝ) * k ^ ((p - 1) / p) := by
        have hinv : ε⁻¹ ≤ k ^ ((p - 1) / p) := by
          have hneg : k ^ (-(p - 1) / p) = (k ^ ((p - 1) / p))⁻¹ := by
            rw [← Real.rpow_neg hk_pos.le]; congr 1; ring
          rw [hneg] at hreg
          exact (inv_le_comm₀ (by positivity) hε0).mp hreg
        calc 1 / (3 * ε) = (1 / 3 : ℝ) * ε⁻¹ := by field_simp
          _ ≤ (1 / 3 : ℝ) * k ^ ((p - 1) / p) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      have hX_le : X ≤ (1 / 3 : ℝ) ^ (p / (p - 1)) * k := by
        calc X ≤ ((1 / 3 : ℝ) * k ^ ((p - 1) / p)) ^ (p / (p - 1)) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ = (1 / 3 : ℝ) ^ (p / (p - 1)) * (k ^ ((p - 1) / p)) ^ (p / (p - 1)) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (1 / 3 : ℝ) ^ (p / (p - 1)) * k := by
              rw [← Real.rpow_mul hk_pos.le,
                show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
      have hthird : (1 / 3 : ℝ) ^ (p / (p - 1)) ≤ 1 / 3 := by
        have hexp : 1 ≤ p / (p - 1) := by rw [one_le_div hpm1]; linarith
        calc (1 / 3 : ℝ) ^ (p / (p - 1))
            ≤ (1 / 3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
          _ = 1 / 3 := Real.rpow_one _
      nlinarith
    set s : ℕ := Nat.floor X
    have hs_pos : 0 < s := Nat.floor_pos.mpr (by linarith)
    have hs_le_X : (s : ℝ) ≤ X := Nat.floor_le (by linarith)
    have h2s : 2 * s ≤ Fintype.card α := by
      have hle_r : ((2 * s : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := by push_cast; linarith
      exact_mod_cast hle_r
    have hX_div2 : X / 2 ≤ (s : ℝ) := by
      have hlt := Nat.lt_floor_add_one X
      have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
      linarith
    have hsep : ε < (1 / 2 : ℝ) * (s : ℝ) ^ (-(p - 1) / p) := by
      have h1 : (s : ℝ) ^ ((p - 1) / p) ≤ 1 / (3 * ε) := by
        calc (s : ℝ) ^ ((p - 1) / p)
            ≤ X ^ ((p - 1) / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hs_le_X (by positivity)
          _ = 1 / (3 * ε) := by
              rw [show X ^ ((p - 1) / p) = ((1 / (3 * ε)) ^ (p / (p - 1))) ^ ((p - 1) / p) from rfl,
                ← Real.rpow_mul (by positivity),
                show p / (p - 1) * ((p - 1) / p) = 1 by field_simp, Real.rpow_one]
      have h2 : 3 * ε ≤ (s : ℝ) ^ (-(p - 1) / p) := by
        have hneg : (s : ℝ) ^ (-(p - 1) / p) = ((s : ℝ) ^ ((p - 1) / p))⁻¹ := by
          rw [← Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; ring
        rw [hneg, le_inv_comm₀ (by positivity) (by positivity)]
        simpa [one_div] using h1
      linarith
    have hlb := birthday_uniformity_lower_bound hs_pos h2s hp1 hsep hT
    linarith
  · -- Lower bound Regime 2 via `Cslib.DistributionTesting.dist_paninskiMixture_sq_le`.
    intro ε hε0 hreg N T hT
    obtain ⟨m, hm⟩ := heven
    have hm_pos : 0 < m := by omega
    have : NeZero m := ⟨hm_pos.ne'⟩
    have h2m : 2 * m = Fintype.card α := by omega
    have hcard_prod_eq : Fintype.card (Fin m × Bool) = Fintype.card α := by
      simp [Fintype.card_prod]; omega
    let e : (Fin m × Bool) ≃ α :=
      (Fintype.equivFin (Fin m × Bool)).trans
        ((finCongr hcard_prod_eq).trans (Fintype.equivFin α).symm)
    set η : ℝ := 3 / 2 * ε * k ^ ((p - 1) / p)
    have hη_pos : 0 < η := by positivity
    have hη_le1 : |η| ≤ 1 := by
      rw [abs_of_pos hη_pos]
      have hprod : ε * k ^ ((p - 1) / p) ≤ 2 / 3 := by
        have h1 := mul_le_mul_of_nonneg_right hreg (by positivity : 0 ≤ k ^ ((p - 1) / p))
        rw [mul_assoc, ← Real.rpow_add hk_pos,
          show -(p - 1) / p + (p - 1) / p = 0 by ring, Real.rpow_zero, mul_one] at h1
        exact h1
      simp only [η]; linarith
    let P : (Fin m → Bool) → PMF α := fun σ => (paninski hη_le1 σ).map e
    have hfar : ∀ σ : Fin m → Bool, ε < lpDist (ENNReal.ofReal p) (P σ) (uniformOfFintype α) := by
      intro σ
      have hhol := lpDist_one_le_card_rpow_mul_lpDist hp1 (P σ) (uniformOfFintype α)
      have h1_eq : lpDist 1 (P σ) (uniformOfFintype α) = η := by
        rw [lpDist_one_eq_two_mul_dist]
        have hdist_eq : dist (P σ) (uniformOfFintype α) =
            dist (paninski hη_le1 σ) (uniformOfFintype (Fin m × Bool)) := by
          rw [dist_eq, dist_eq]
          congr 1
          refine Fintype.sum_equiv e.symm _ _ fun a => ?_
          have hmap : P σ a = paninski hη_le1 σ (e.symm a) := by
            simp only [P, PMF.map_apply, tsum_fintype]
            rw [Finset.sum_eq_single (e.symm a)]
            · simp
            · intro y _ hy
              have hne : a ≠ e y :=
                fun h => hy (by rw [h, Equiv.symm_apply_apply] : e.symm a = y).symm
              simp [hne]
            · simp
          rw [hmap, uniformOfFintype_apply, uniformOfFintype_apply, hcard_prod_eq]
        rw [hdist_eq, dist_paninski_uniform, abs_of_pos hη_pos]
        ring
      rw [h1_eq, ← hk_def] at hhol
      have hkp : (0 : ℝ) < k ^ ((p - 1) / p) := by positivity
      have hge : 3 / 2 * ε ≤ lpDist (ENNReal.ofReal p) (P σ) (uniformOfFintype α) :=
        le_of_mul_le_mul_right (by simp only [η] at hhol; linarith) hkp
      linarith
    have htv_ge := one_third_le_dist_of_isLpUniformityTester hT
      (uniformOfFintype (Fin m → Bool)) P hfar
    -- Relate the mixture on `α` to `paninskiMixture m hη_le1 N` via the bijection `e`.
    have htv_eq : dist (iid (uniformOfFintype α) N)
        ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid (P σ) N) ≤
        dist (iid (uniformOfFintype (Fin m × Bool)) N) (paninskiMixture m hη_le1 N) := by
      let eN : (Fin N → Fin m × Bool) ≃ (Fin N → α) := Equiv.piCongrRight fun _ => e
      have hU : iid (uniformOfFintype α) N = (iid (uniformOfFintype (Fin m × Bool)) N).map eN := by
        ext x
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eN.symm x)]
        · simp [iid_apply, uniformOfFintype_apply, hcard_prod_eq]
        · intro y _ hy
          have hne : x ≠ eN y :=
            fun h => hy (by rw [h, Equiv.symm_apply_apply] : eN.symm x = y).symm
          simp [hne]
        · simp
      have hM : ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid (P σ) N) =
          (paninskiMixture m hη_le1 N).map eN := by
        ext x
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eN.symm x)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte]
          apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          rw [paninskiMixture_apply_toReal, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum fun σ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast,
            show (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m by simp]
          congr 1
          rw [iid_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hmap : P σ (x r) = paninski hη_le1 σ (e.symm (x r)) := by
            simp only [P, PMF.map_apply, tsum_fintype]
            rw [Finset.sum_eq_single (e.symm (x r))]
            · simp
            · intro y _ hy
              have hne : x r ≠ e y := fun h =>
                hy (by rw [h, Equiv.symm_apply_apply] : e.symm (x r) = y).symm
              simp [hne]
            · simp
          rw [hmap, paninski_apply_toReal]; rfl
        · intro y _ hy
          have hne : x ≠ eN y :=
            fun h => hy (by rw [h, Equiv.symm_apply_apply] : eN.symm x = y).symm
          simp [hne]
        · simp
      rw [hU, hM]
      exact dist_map_le _ _ eN
    have hpan := dist_paninskiMixture_sq_le (m := m) hη_le1 N
    have h2mr : (2 * (m : ℝ)) = k := by rw [hk_def, ← h2m]; push_cast; ring
    rw [h2mr] at hpan
    have hexp_ge : 13 / 9 ≤ Real.exp ((N : ℝ) ^ 2 * η ^ 4 / k) := by
      have h1 : (1 / 3 : ℝ) ≤ dist (iid (uniformOfFintype (Fin m × Bool)) N)
          (paninskiMixture m hη_le1 N) := htv_ge.trans htv_eq
      nlinarith
    have hquarter : (1 / 4 : ℝ) ≤ (N : ℝ) ^ 2 * η ^ 4 / k := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ 13 / 9 := by
        have hpos : (0 : ℝ) < 1 - 1 / 4 := by norm_num
        have hle : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        rw [Real.exp_neg] at hle
        have hinv := (le_inv_comm₀ hpos (Real.exp_pos _)).mp hle
        linarith [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
      exact Real.exp_le_exp.mp (h1.trans hexp_ge)
    have hNsq : (1 / 4 : ℝ) * k / η ^ 4 ≤ (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (le_div_iff₀ hk_pos).mp hquarter
      linarith
    have hNge : (1 / 2 : ℝ) * Real.sqrt k / η ^ 2 ≤ N := by
      have h1 : ((1 / 2 : ℝ) * Real.sqrt k / η ^ 2) ^ 2 = (1 / 4 : ℝ) * k / η ^ 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      nlinarith [sq_nonneg ((N : ℝ) - (1 / 2 : ℝ) * Real.sqrt k / η ^ 2)]
    have hrhs : (2 / 9 : ℝ) * k ^ ((4 - 3 * p) / (2 * p)) * ε ^ (-2 : ℝ) =
        (1 / 2 : ℝ) * Real.sqrt k / η ^ 2 := by
      simp only [η]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (k ^ ((p - 1) / p)) 2, ← Real.rpow_mul hk_pos.le,
        Real.sqrt_eq_rpow, Real.rpow_neg hε0.le, Real.rpow_two]
      have hdiv : k ^ ((1 : ℝ) / 2) / k ^ ((p - 1) / p * ((2 : ℕ) : ℝ)) =
          k ^ ((4 - 3 * p) / (2 * p)) := by
        rw [← Real.rpow_sub hk_pos]; congr 1; push_cast; field_simp; ring
      rw [← hdiv]; field_simp [hε0.ne', (Real.rpow_pos_of_pos hk_pos _).ne']; ring
    linarith

/-- **Corollary 2 (`1 ≤ p ≤ 2`, Table 1 rows 1–2, `main.tex:271-273`)**:
Tight query complexity bounds for testing whether an `n`-qubit Pauli channel (`n ≥ 1`) is white
noise in `ℓ_p` distance for `1 ≤ p ≤ 2`. -/
theorem corollary_testing_white_noise_le_two {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → (2 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) ≤ ε →
      ∀ {M : ℕ}, 2 ≤ M → 200 * (4 / ε) ^ (p / (2 * (p - 1))) + 1 ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool,
          IsPauliWhiteNoiseTester alg (ENNReal.ofReal p) ε) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < (2 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) →
      ∀ {M : ℕ}, 2 ≤ M → 200 * (2 : ℝ) ^ ((n : ℝ) * (4 - 3 * p) / p) * ε ^ (-2 : ℝ) + 1 ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool,
          IsPauliWhiteNoiseTester alg (ENNReal.ofReal p) ε) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 6 → (2 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) ≤ ε →
      ∀ {M : ℕ} {alg : AdaptiveQuantumAlgorithm n M Bool},
        IsPauliWhiteNoiseTester alg (ENNReal.ofReal p) ε →
        (1 / 6 : ℝ) * (1 / (3 * ε)) ^ (p / (p - 1)) ≤ (M : ℝ) ^ 2) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) →
      ∀ {M : ℕ} {alg : AdaptiveQuantumAlgorithm n M Bool},
        IsPauliWhiteNoiseTester alg (ENNReal.ofReal p) ε →
        (2 / 9 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (4 - 3 * p) / p) * ε ^ (-2 : ℝ) ≤ M) := by
  have heven : Even (Fintype.card (Fin n → Fin 4)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h1 : 4 ^ n = 4 * 4 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    exact ⟨2 * 4 ^ (n - 1), by omega⟩
  have hcard4 : (Fintype.card (Fin n → Fin 4) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hthresh : (Fintype.card (Fin n → Fin 4) : ℝ) ^ (-(p - 1) / p) =
      (2 : ℝ) ^ (-(2 * (n : ℝ) * (p - 1) / p)) := by
    rw [hcard4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hexp2 : (Fintype.card (Fin n → Fin 4) : ℝ) ^ ((4 - 3 * p) / (2 * p)) =
      (2 : ℝ) ^ ((n : ℝ) * (4 - 3 * p) / p) := by
    rw [hcard4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; field_simp
  have hcl := lemma_uniformity_testing_classical_le_two (α := Fin n → Fin 4) heven hp1 hp2
  rw [hthresh, hexp2] at hcl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε0 hε1 hreg M hM2 hM
    exact (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester (ENNReal.ofReal p) ε).mpr
      (hcl.1 hε0 hε1 hreg hM2 hM)
  · intro ε hε0 hreg M hM2 hM
    exact (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester (ENNReal.ofReal p) ε).mpr
      (hcl.2.1 hε0 hreg hM2 hM)
  · intro ε hε0 hε_hi hreg M alg hT
    obtain ⟨T, hCT⟩ :=
      (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester (ENNReal.ofReal p) ε).mp ⟨alg, hT⟩
    exact hcl.2.2.1 hε0 hε_hi hreg hCT
  · intro ε hε0 hreg M alg hT
    obtain ⟨T, hCT⟩ :=
      (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester (ENNReal.ofReal p) ε).mp ⟨alg, hT⟩
    exact hcl.2.2.2 hε0 hreg hCT

end

end Papers.arxiv_2403_09033
