module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.SmoothBoostingConc
public import Papers.arxiv_2409_11597.SmoothBoostingLower
public import Papers.arxiv_2409_11597.SmoothBoostingUpper

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Boosting Main Theorems (Sections 8.4, 8.5, Theorem 8.1, and Theorem 1.2)

Formalization of Sections 8.4–8.5 and the main smooth-boosting sample-complexity theorems of
`arXiv:2409.11597` (`BoostingProofs.tex`, `intro.tex`):
* `claim_ev_sign_fctn` (`claim:ev-sign-fctn`): continuous `intervalIntegral` expectation of
  `sign(y ≥ τ)` over `[-a, a]`, plus the exact discrete integer-grid identity `ev_sign_int_grid`.
* `lem_weakly_correlated_h_exists` (`lem:weakly-correlated-h-exists-if-f-low-bias`): existence
  of a threshold hypothesis `h* ∈ weakLearnerCandidates S u` with advantage `Ω(1 / (u κ³))`.
* `lemma_finite_class_unif_convergence` (`lemma:finite-class-unif-convergence`),
  `corollary_weak_learner_unif_convergence` (`corollary:weak-learner-unif-convergence`), and
  `corollary_erm_learner_is_close` (`corollary:erm-learner-is-close`).
* `figWeakLearner`: the exact Figure 1 (`fig:weak-learner`) `2m`-sample smooth weak learner.
* `lem_boosting_upper` (`lem:boosting-upper`), `thm_boosting_formal` (`thm:boosting-formal`),
  and `thm_smooth_intro` (`thm:smooth intro`).

## Main definitions

* `figWeakLearner`

## Main results

* `claim_ev_sign_fctn`, `ev_sign_int_grid`
* `lem_weakly_correlated_h_exists`
* `lemma_finite_class_unif_convergence`, `corollary_weak_learner_unif_convergence`,
  `corollary_erm_learner_is_close`
* `lem_boosting_upper`, `thm_boosting_formal`, `thm_smooth_intro`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF MeasureTheory
open scoped BigOperators ENNReal

/-! ### Section 8.4: Existence of a weakly correlated threshold hypothesis -/

/-- **Claim 8.11 (`claim:ev-sign-fctn`)**: for `a > 0` and any `y : ℝ`,
`(1 / (2 * a)) * ∫ τ in (-a)..a, signReal (y - τ)` equals `-1` if `y < -a`, `y / a` if
`y ∈ [-a, a]`, and `1` if `y > a`. -/
theorem claim_ev_sign_fctn {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (1 / (2 * a)) * (∫ τ in (-a)..a, signReal (y - τ)) =
      if y < -a then -1 else if y ≤ a then y / a else 1 := by
  have ha_le : -a ≤ a := by linarith
  by_cases hlo : y < -a
  · simp only [hlo, ↓reduceIte]
    have hcongr : ∫ τ in (-a)..a, signReal (y - τ) = ∫ _τ in (-a)..a, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ha_le] at hτ
      have hneg : ¬ (0 ≤ y - τ) := by linarith [hτ.1]
      simp only [signReal_eq_ite, hneg, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  · simp only [hlo, ↓reduceIte]
    by_cases hmid : y ≤ a
    · simp only [hmid, ↓reduceIte]
      have h1 : IntervalIntegrable (fun τ => signReal (y - τ)) volume (-a) y := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun τ hτ => ?_
        rw [Set.uIoc_of_le (not_lt.mp hlo)] at hτ
        have hpos : 0 ≤ y - τ := by linarith [hτ.2]
        simp only [signReal_eq_ite, hpos, ↓reduceIte]
      have h2 : IntervalIntegrable (fun τ => signReal (y - τ)) volume y a := by
        refine (intervalIntegrable_const (c := (-1 : ℝ))).congr fun τ hτ => ?_
        rw [Set.uIoc_of_le hmid] at hτ
        have hneg : ¬ (0 ≤ y - τ) := by linarith [hτ.1]
        simp only [signReal_eq_ite, hneg, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hi1 : ∫ τ in (-a)..y, signReal (y - τ) = y + a := by
        have hc : ∫ τ in (-a)..y, signReal (y - τ) = ∫ _τ in (-a)..y, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with τ hτ
          rw [Set.uIoc_of_le (not_lt.mp hlo)] at hτ
          have hpos : 0 ≤ y - τ := by linarith [hτ.2]
          simp only [signReal_eq_ite, hpos, ↓reduceIte]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      have hi2 : ∫ τ in y..a, signReal (y - τ) = y - a := by
        have hc : ∫ τ in y..a, signReal (y - τ) = ∫ _τ in y..a, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with τ hτ
          rw [Set.uIoc_of_le hmid] at hτ
          have hneg : ¬ (0 ≤ y - τ) := by linarith [hτ.1]
          simp only [signReal_eq_ite, hneg, ↓reduceIte]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hi1, hi2]
      field_simp; ring
    · simp only [hmid, ↓reduceIte]
      have hcongr : ∫ τ in (-a)..a, signReal (y - τ) = ∫ _τ in (-a)..a, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le ha_le] at hτ
        have hpos : 0 ≤ y - τ := by linarith [hτ.2]
        simp only [signReal_eq_ite, hpos, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring

/-- Exact discrete integer-grid version of `claim:ev-sign-fctn`: for any integer `y : ℤ` and
`u : ℕ` (`1 ≤ u`), averaging `signReal (y - τ)` over the `2 * u` integers
`τ ∈ {-u + 1, ..., u}` gives `-1` if `y < -u`, `y / u` if `y ∈ [-u, u]`, and `1` if `y > u`. -/
theorem ev_sign_int_grid {u : ℕ} (hu : 1 ≤ u) (y : ℤ) :
    (1 / (2 * (u : ℝ))) *
      (∑ τ ∈ Finset.Icc (-(u : ℤ) + 1) (u : ℤ), signReal ((y : ℝ) - (τ : ℝ))) =
      if (y : ℝ) < -(u : ℝ) then -1 else if (y : ℝ) ≤ (u : ℝ) then (y : ℝ) / (u : ℝ) else 1 := by
  have huR : (0 : ℝ) < (u : ℝ) := by positivity
  let S : Finset ℤ := Finset.Icc (-(u : ℤ) + 1) (u : ℤ)
  have hScard : (S.card : ℝ) = 2 * (u : ℝ) := by
    have : S.card = 2 * u := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    exact_mod_cast this
  by_cases hlo : (y : ℝ) < -(u : ℝ)
  · simp only [hlo, ↓reduceIte]
    have hloZ : y < -(u : ℤ) := by exact_mod_cast hlo
    have hsum : ∑ τ ∈ S, signReal ((y : ℝ) - (τ : ℝ)) = -(2 * (u : ℝ)) := by
      have hpt : ∀ τ ∈ S, signReal ((y : ℝ) - (τ : ℝ)) = -1 := fun τ hτ => by
        have h1 := (Finset.mem_Icc.mp hτ).1
        have hlt : (y : ℝ) < (τ : ℝ) := by exact_mod_cast (show y < τ by omega)
        have hneg : ¬ (0 ≤ (y : ℝ) - (τ : ℝ)) := by linarith
        simp only [signReal_eq_ite, hneg, ↓reduceIte]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hScard]; ring
    rw [hsum]; field_simp
  · simp only [hlo, ↓reduceIte]
    by_cases hmid : (y : ℝ) ≤ (u : ℝ)
    · simp only [hmid, ↓reduceIte]
      have hloZ : -(u : ℤ) ≤ y := by exact_mod_cast (not_lt.mp hlo)
      have hhiZ : y ≤ (u : ℤ) := by exact_mod_cast hmid
      let S1 : Finset ℤ := Finset.Icc (-(u : ℤ) + 1) y
      let S2 : Finset ℤ := Finset.Icc (y + 1) (u : ℤ)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun τ h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      have hunion : S1 ∪ S2 = S := by
        ext τ; simp only [S1, S2, S, Finset.mem_union, Finset.mem_Icc]; omega
      have hsum : ∑ τ ∈ S, signReal ((y : ℝ) - (τ : ℝ)) = 2 * (y : ℝ) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hs1 : ∑ τ ∈ S1, signReal ((y : ℝ) - (τ : ℝ)) = (S1.card : ℝ) := by
          have hpt : ∀ τ ∈ S1, signReal ((y : ℝ) - (τ : ℝ)) = 1 := fun τ hτ => by
            have hle : (τ : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hτ).2
            have hpos : 0 ≤ (y : ℝ) - (τ : ℝ) := by linarith
            simp only [signReal_eq_ite, hpos, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hs2 : ∑ τ ∈ S2, signReal ((y : ℝ) - (τ : ℝ)) = -(S2.card : ℝ) := by
          have hpt : ∀ τ ∈ S2, signReal ((y : ℝ) - (τ : ℝ)) = -1 := fun τ hτ => by
            have hlt : (y : ℝ) < (τ : ℝ) := by
              exact_mod_cast (show y < τ by have := (Finset.mem_Icc.mp hτ).1; omega)
            have hneg : ¬ (0 ≤ (y : ℝ) - (τ : ℝ)) := by linarith
            simp only [signReal_eq_ite, hneg, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
        have hc1 : (S1.card : ℝ) = (y : ℝ) + (u : ℝ) := by
          have hZ : (S1.card : ℤ) = y + (u : ℤ) := by
            dsimp [S1]; rw [Int.card_Icc]; omega
          exact_mod_cast hZ
        have hc2 : (S2.card : ℝ) = (u : ℝ) - (y : ℝ) := by
          have hZ : (S2.card : ℤ) = (u : ℤ) - y := by
            dsimp [S2]; rw [Int.card_Icc]; omega
          exact_mod_cast hZ
        rw [hs1, hs2, hc1, hc2]; ring
      rw [hsum]; field_simp
    · simp only [hmid, ↓reduceIte]
      have hhiZ : (u : ℤ) < y := by exact_mod_cast (not_le.mp hmid)
      have hsum : ∑ τ ∈ S, signReal ((y : ℝ) - (τ : ℝ)) = 2 * (u : ℝ) := by
        have hpt : ∀ τ ∈ S, signReal ((y : ℝ) - (τ : ℝ)) = 1 := fun τ hτ => by
          have hle : (τ : ℝ) ≤ (y : ℝ) := by
            exact_mod_cast (show τ ≤ y by have := (Finset.mem_Icc.mp hτ).2; omega)
          have hpos : 0 ≤ (y : ℝ) - (τ : ℝ) := by linarith
          simp only [signReal_eq_ite, hpos, ↓reduceIte]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hScard, mul_one]
      rw [hsum]; field_simp

/-- **Lemma 8.12 (`lem:weakly-correlated-h-exists-if-f-low-bias`)**:
if `𝔼_D[F(X) G_S(X)] ≥ 1 / (256 κ³)` and `Pr_D[|G_S(X)| ≤ u] ≥ 1 - 1 / k²` (with `1 ≤ u ≤ k`
and `2048 κ³ ≤ k`), then there exists a threshold hypothesis `h* ∈ weakLearnerCandidates S u`
achieving `𝔼_D[F(X) h*(X)] ≥ 1 / (512 u κ³)`. -/
theorem lem_weakly_correlated_h_exists {k n m u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (huk : u ≤ k)
    {κ : ℝ} (hκ : 0 < κ) (hkκ : 2048 * κ ^ 3 ≤ (k : ℝ))
    (D : PMF (BitString (k * n))) (F : BooleanFunction (k * n))
    (S : Fin m → BitString (k * n) × Bool)
    (hcorr : 1 / (256 * κ ^ 3) ≤ pmfExpect D (fun X => signVal (F X) * sumEst S X))
    (hconc : 1 - 1 / (k : ℝ) ^ 2 ≤ pmfProb D (fun X => |sumEst S X| ≤ (u : ℝ))) :
    ∃ h ∈ weakLearnerCandidates S u, 1 / (512 * (u : ℝ) * κ ^ 3) ≤ advantage D F h := by
  let T : Finset ℤ := Finset.Icc (-(u : ℤ) + 1) (u : ℤ)
  have hT_ne : T.Nonempty := ⟨(u : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hT_card : (T.card : ℝ) = 2 * (u : ℝ) := by
    have : T.card = 2 * u := by dsimp [T]; rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  -- Average `advantage D F (thresholdHyp S (τ : ℝ))` over `τ ∈ T`.
  have havg_eq :
      (1 / (2 * (u : ℝ))) * ∑ τ ∈ T, advantage D F (thresholdHyp S (τ : ℝ)) =
        pmfExpect D (fun X =>
          signVal (F X) *
            (if sumEst S X < -(u : ℝ) then -1
             else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ)
             else 1)) := by
    simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hpull :
        (1 / (2 * (u : ℝ))) * ∑ τ ∈ T,
          (D X).toReal * (signVal (thresholdHyp S (τ : ℝ) X) * signVal (F X)) =
          (D X).toReal * (signVal (F X) * ((1 / (2 * (u : ℝ))) * ∑ τ ∈ T,
            signVal (thresholdHyp S (τ : ℝ) X))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hpull]
    congr 2
    simp_rw [signVal_thresholdHyp]
    obtain ⟨z, hz⟩ := exists_int_sumEst S X
    rw [hz]
    exact ev_sign_int_grid hu z
  -- Bound the tail `|sumEst S X| > u` using `hconc`.
  have htail_prob : pmfProb D (fun X => (u : ℝ) < |sumEst S X|) ≤ 1 / (k : ℝ) ^ 2 := by
    have hcomp : pmfProb D (fun X => |sumEst S X| ≤ (u : ℝ)) +
        pmfProb D (fun X => (u : ℝ) < |sumEst S X|) = 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      have hpt (X : BitString (k * n)) :
          (D X).toReal * (if |sumEst S X| ≤ (u : ℝ) then (1 : ℝ) else 0) +
            (D X).toReal * (if (u : ℝ) < |sumEst S X| then 1 else 0) = (D X).toReal := by
        by_cases hx : |sumEst S X| ≤ (u : ℝ)
        · simp [hx, not_lt.mpr hx]
        · simp [hx, not_le.mp hx]
      simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]
    linarith
  -- Pointwise comparison between the clipped function `φ(G)` and `G / u`.
  have havg_lb : 1 / (512 * (u : ℝ) * κ ^ 3) ≤
      (1 / (2 * (u : ℝ))) * ∑ τ ∈ T, advantage D F (thresholdHyp S (τ : ℝ)) := by
    rw [havg_eq]
    have hdiff :
        pmfExpect D (fun X => signVal (F X) * (sumEst S X / (u : ℝ))) -
          pmfExpect D (fun X =>
            signVal (F X) *
              (if sumEst S X < -(u : ℝ) then -1
               else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ)
               else 1)) ≤
        ((k : ℝ) / (u : ℝ) + 1) * pmfProb D (fun X => (u : ℝ) < |sumEst S X|) := by
      simp only [pmfExpect_eq_sum, pmfProb_eq_sum]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun X _ => ?_
      rw [← mul_sub, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hx : |sumEst S X| ≤ (u : ℝ)
      · have ⟨h1, h2⟩ := abs_le.mp hx
        have hnlt : ¬ sumEst S X < -(u : ℝ) := not_lt.mpr h1
        simp only [hnlt, h2, not_lt.mpr hx, ↓reduceIte, sub_self, mul_zero, le_refl]
      · have hgt : (u : ℝ) < |sumEst S X| := not_le.mp hx
        simp only [hgt, ↓reduceIte, mul_one]
        have hF1 : |signVal (F X)| = 1 := abs_signVal (F X)
        have hG : |sumEst S X / (u : ℝ)| ≤ (k : ℝ) / (u : ℝ) := by
          rw [abs_div, abs_of_pos hu_pos]
          exact div_le_div_of_nonneg_right (abs_sumEst_le S X) hu_pos.le
        have hphi : |if sumEst S X < -(u : ℝ) then (-1 : ℝ)
            else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ) else 1| ≤ 1 := by
          split_ifs with h1 h2
          · norm_num
          · rw [abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
            exact abs_le.mpr ⟨not_lt.mp h1, h2⟩
          · norm_num
        have habs :
            signVal (F X) * (sumEst S X / (u : ℝ)) -
              signVal (F X) * (if sumEst S X < -(u : ℝ) then -1
                else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ) else 1) ≤
            |signVal (F X) * (sumEst S X / (u : ℝ))| +
              |signVal (F X) * (if sumEst S X < -(u : ℝ) then -1
                else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ) else 1)| := by
          have := abs_sub (signVal (F X) * (sumEst S X / (u : ℝ)))
            (signVal (F X) * (if sumEst S X < -(u : ℝ) then -1
              else if sumEst S X ≤ (u : ℝ) then sumEst S X / (u : ℝ) else 1))
          exact (le_abs_self _).trans this
        rw [abs_mul, abs_mul, hF1, one_mul, one_mul] at habs
        linarith
    have hmain : pmfExpect D (fun X => signVal (F X) * (sumEst S X / (u : ℝ))) =
        pmfExpect D (fun X => signVal (F X) * sumEst S X) / (u : ℝ) := by
      simp only [pmfExpect_eq_sum]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun X _ => by ring
    have hcorr_u : 1 / (256 * (u : ℝ) * κ ^ 3) ≤
        pmfExpect D (fun X => signVal (F X) * sumEst S X) / (u : ℝ) := by
      have := div_le_div_of_nonneg_right hcorr hu_pos.le
      refine le_trans ?_ this
      rw [div_div, mul_comm (256 * κ ^ 3) (u : ℝ)]
      ring_nf; exact le_rfl
    have herr_le : ((k : ℝ) / (u : ℝ) + 1) * pmfProb D (fun X => (u : ℝ) < |sumEst S X|) ≤
        1 / (512 * (u : ℝ) * κ ^ 3) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hukR : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast huk
      have h1 : (k : ℝ) / (u : ℝ) + 1 ≤ 2 * (k : ℝ) / (u : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) / (u : ℝ) := (one_le_div hu_pos).mpr hukR
        have : 2 * (k : ℝ) / (u : ℝ) = (k : ℝ) / (u : ℝ) + (k : ℝ) / (u : ℝ) := by ring
        linarith
      have h2 : ((k : ℝ) / (u : ℝ) + 1) * pmfProb D (fun X => (u : ℝ) < |sumEst S X|) ≤
          (2 * (k : ℝ) / (u : ℝ)) * (1 / (k : ℝ) ^ 2) :=
        mul_le_mul h1 htail_prob (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) (by positivity)
      have h3 : (2 * (k : ℝ) / (u : ℝ)) * (1 / (k : ℝ) ^ 2) = 2 / ((u : ℝ) * (k : ℝ)) := by
        field_simp
      have h4 : 2 / ((u : ℝ) * (k : ℝ)) ≤ 1 / (512 * (u : ℝ) * κ ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hhalf : 1 / (256 * (u : ℝ) * κ ^ 3) = 2 * (1 / (512 * (u : ℝ) * κ ^ 3)) := by ring
    linarith
  -- Pigeonhole over `τ ∈ T`: some `τ₀ ∈ T` attains at least the average.
  have hex_tau : ∃ τ ∈ T, 1 / (512 * (u : ℝ) * κ ^ 3) ≤ advantage D F (thresholdHyp S (τ : ℝ)) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ τ ∈ T, advantage D F (thresholdHyp S (τ : ℝ)) <
        ∑ _τ ∈ T, (1 / (512 * (u : ℝ) * κ ^ 3)) :=
      Finset.sum_lt_sum_of_nonempty hT_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, hT_card] at hsum_lt
    have hlt := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < 1 / (2 * (u : ℝ)) by positivity)
    have hR : (1 / (2 * (u : ℝ))) * (2 * (u : ℝ) * (1 / (512 * (u : ℝ) * κ ^ 3))) =
        1 / (512 * (u : ℝ) * κ ^ 3) := by
      field_simp
    linarith
  obtain ⟨τ₀, hτ₀, hadv⟩ := hex_tau
  refine ⟨thresholdHyp S (τ₀ : ℝ), ?_, hadv⟩
  simp only [weakLearnerCandidates_eq]
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨τ₀, ?_, rfl⟩)
  rw [Finset.mem_Icc] at hτ₀ ⊢
  omega

/-! ### Section 8.5: Uniform convergence, ERM, and Figure 1 weak learner -/

/-- **Lemma 8.13 (`lemma:finite-class-unif-convergence`)**: for any finite hypothesis class `H`,
distribution `D` on `α`, target `F : α → Bool`, `m ≥ 1`, `ε ≥ 0`, `δ > 0` with
`log (2 |H| / δ) ≤ 2 m ε²`, the empirical loss on `m` i.i.d. samples from `D` is uniformly within
`ε` of `distPMF D F h` for all `h ∈ H` with probability at least `1 - δ`. -/
theorem lemma_finite_class_unif_convergence {α : Type*} [Fintype α] [DecidableEq α]
    (D : PMF α) (F : α → Bool) (H : Finset (α → Bool)) {m : ℕ} (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hlog : Real.log (2 * (H.card : ℝ) / δ) ≤ 2 * (m : ℝ) * ε ^ 2) :
    1 - δ ≤ pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
      (fun S => ∀ h ∈ H, |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε) := by
  classical
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  -- Single-hypothesis Hoeffding bound via `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
  have hsingle (h : α → Bool) :
      (Dm.toOuterMeasure {S | ε ≤
        |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h|}).toReal ≤
        2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
    let score : Fin m → α → ℝ := fun _ x => if h x ≠ F x then 1 else 0
    have hscore : ∀ (j : Fin m) (x : α), x ∈ D.support → score j x ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ x _ => by dsimp [score]; split_ifs <;> norm_num
    have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
      (fun _ : Fin m => D) score hscore hε
    simp only [Fintype.card_fin] at hhoeff
    have hset :
        {S : Fin m → α | ε ≤ |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h|} =
        {S : Fin m → α | (m : ℝ) * ε ≤
          |∑ j : Fin m, score j (S j) - ∑ j : Fin m, ∑ x : α, (D x).toReal * score j x|} := by
      ext S
      simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ j : Fin m, score j (S j) =
          ((Finset.univ.filter fun j : Fin m => h (S j) ≠ F (S j)).card : ℝ) := by
        dsimp [score]; rw [Finset.sum_boole]
      have hmean_eq : ∑ _j : Fin m, ∑ x : α, (D x).toReal * score _j x =
          (m : ℝ) * distPMF D F h := by
        have h1 : ∑ x : α, (D x).toReal * (if h x ≠ F x then (1 : ℝ) else 0) = distPMF D F h := by
          simp only [distPMF_eq_pmfProb, pmfProb_eq_sum]
        simp_rw [score, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_eq, hmean_eq, empiricalLoss_eq_ite]
      simp only [hm0, ↓reduceIte]
      rw [← mul_le_mul_iff_right₀ hmR]
      nth_rw 2 [← abs_of_pos hmR]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hmR.ne']
    rw [hset]
    exact hhoeff
  -- Union bound over `h ∈ H`.
  have hbad :
      (Dm.toOuterMeasure {S | ¬ ∀ h ∈ H,
        |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε}).toReal ≤ δ := by
    have hsub :
        {S : Fin m → α | ¬ ∀ h ∈ H,
          |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε} ⊆
        ⋃ h ∈ H, {S | ε ≤ |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h|} := by
      intro S hS
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hS
      obtain ⟨h, hh, hlt⟩ := hS
      exact Set.mem_biUnion hh hlt.le
    have hunion :
        (Dm.toOuterMeasure {S | ¬ ∀ h ∈ H,
          |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε}).toReal ≤
        ∑ h ∈ H, (Dm.toOuterMeasure
          {S | ε ≤ |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h|}).toReal := by
      have h1 := (Dm.toOuterMeasure.mono hsub).trans (MeasureTheory.measure_biUnion_finset_le
        (μ := Dm.toOuterMeasure) H _)
      have hfin : (∑ h ∈ H, Dm.toOuterMeasure
          {S | ε ≤ |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h|}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun h _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.toReal_sum (fun h _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono hfin h1
    refine hunion.trans ((Finset.sum_le_sum fun h _ => hsingle h).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]; exact hδ.le
    · have h2H : (0 : ℝ) < 2 * (H.card : ℝ) := by positivity
      rw [Real.log_div h2H.ne' hδ.ne'] at hlog
      calc (H.card : ℝ) * (2 * Real.exp (-2 * (m : ℝ) * ε ^ 2))
          = Real.exp (Real.log (2 * (H.card : ℝ)) - 2 * (m : ℝ) * ε ^ 2) := by
            rw [Real.exp_sub, Real.exp_log h2H, div_eq_mul_inv, ← Real.exp_neg]
            ring_nf
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := Real.exp_log hδ
  -- Convert `toOuterMeasure` of complement back to `pmfProb`.
  have hcomp :
      pmfProb Dm (fun S => ∀ h ∈ H, |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤
        ε) +
        (Dm.toOuterMeasure {S | ¬ ∀ h ∈ H,
          |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε}).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [pmfProb_eq_sum]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun S _ => ?_).trans (Cslib.Probability.PMF.sum_toReal Dm)
    by_cases hP : ∀ h ∈ H, |empiricalLoss (fun j => (S j, F (S j))) h - distPMF D F h| ≤ ε
    · rw [Set.mem_ofPred_eq, ite_eq_left hP, ite_eq_right (not_not.mpr hP)]; ring
    · rw [Set.mem_ofPred_eq, ite_eq_right hP, ite_eq_left hP]; ring
  linarith

/-- The **Figure 1 (`fig:weak-learner`) weak learning algorithm**: given `2 * m` labeled examples
`(S_train, S_val)` and threshold cutoff `u : ℕ`, computes `weakLearnerCandidates S_train u` and
returns an empirical-loss minimizer on `S_val`. -/
noncomputable def figWeakLearner {k n m : ℕ} (u : ℕ)
    (S : Fin (m + m) → BitString (k * n) × Bool) : BooleanFunction (k * n) :=
  let S_train : Fin m → BitString (k * n) × Bool := fun j => S (Fin.castAdd m j)
  let S_val : Fin m → BitString (k * n) × Bool := fun j => S (Fin.natAdd m j)
  let H := weakLearnerCandidates S_train u
  have hne : H.Nonempty := ⟨fun _ => false, Finset.mem_union_right _ (by simp)⟩
  Classical.choose (Finset.exists_min_image H (empiricalLoss S_val) hne)

/-- `figWeakLearner` always outputs a member of `weakLearnerCandidates` that minimizes empirical
loss on the validation set. -/
theorem figWeakLearner_spec {k n m : ℕ} (u : ℕ) (S : Fin (m + m) → BitString (k * n) × Bool) :
    let S_train : Fin m → BitString (k * n) × Bool := fun j => S (Fin.castAdd m j)
    let S_val : Fin m → BitString (k * n) × Bool := fun j => S (Fin.natAdd m j)
    figWeakLearner u S ∈ weakLearnerCandidates S_train u ∧
      ∀ h ∈ weakLearnerCandidates S_train u,
        empiricalLoss S_val (figWeakLearner u S) ≤ empiricalLoss S_val h := by
  classical
  intro S_train S_val
  let H := weakLearnerCandidates S_train u
  have hne : H.Nonempty := ⟨fun _ => false, Finset.mem_union_right _ (by simp)⟩
  exact Classical.choose_spec (Finset.exists_min_image H (empiricalLoss S_val) hne)

/-- Upper bound on the cardinality of `weakLearnerCandidates S u`: at most `2 * u + 3`. -/
theorem card_weakLearnerCandidates_le {k n m : ℕ} (S : Fin m → BitString (k * n) × Bool) (u : ℕ) :
    (weakLearnerCandidates S u).card ≤ 2 * u + 3 := by
  simp only [weakLearnerCandidates_eq]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.Icc (-(u : ℤ)) (u : ℤ)).image (fun τ : ℤ => thresholdHyp S (τ : ℝ))).card ≤
      2 * u + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have h2 : ({(fun _ : BitString (k * n) => false), (fun _ : BitString (k * n) => true)} :
      Finset (BitString (k * n) → Bool)).card ≤ 2 := Finset.card_le_two
  omega

/-- **Corollary 8.14 (`corollary:weak-learner-unif-convergence`)**: uniform convergence of the
validation set for `weakLearnerCandidates S_train u`. -/
theorem corollary_weak_learner_unif_convergence {k n m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (D : PMF (BitString (k * n))) (F : BooleanFunction (k * n))
    (S_train : Fin m → BitString (k * n) × Bool) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hlog : Real.log (2 * ((2 * u + 3 : ℕ) : ℝ) / δ) ≤ 2 * (m : ℝ) * ε ^ 2) :
    1 - δ ≤ pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
      (fun S_val => ∀ h ∈ weakLearnerCandidates S_train u,
        |empiricalLoss (fun j => (S_val j, F (S_val j))) h - distPMF D F h| ≤ ε) := by
  refine lemma_finite_class_unif_convergence D F (weakLearnerCandidates S_train u) hm hε hδ ?_
  refine le_trans ?_ hlog
  rcases Nat.eq_zero_or_pos (weakLearnerCandidates S_train u).card with h0 | hpos
  · -- Impossible since `fun _ => false ∈ weakLearnerCandidates`, so `card ≥ 1`.
    have : 0 < (weakLearnerCandidates S_train u).card :=
      Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_union_right _ (by simp)⟩
    omega
  · refine Real.log_le_log (by positivity) ?_
    have hcard : ((weakLearnerCandidates S_train u).card : ℝ) ≤ ((2 * u + 3 : ℕ) : ℝ) := by
      exact_mod_cast card_weakLearnerCandidates_le S_train u
    gcongr

/-- **Corollary 8.15 (`corollary:erm-learner-is-close`)**: given `S_train`, with probability at
least `1 - δ` over the validation sample `S_val`, the ERM hypothesis returned by `figWeakLearner`
has true loss within `2 * ε` of the best hypothesis in `weakLearnerCandidates S_train u`. -/
theorem corollary_erm_learner_is_close {k n m : ℕ} (hm : 1 ≤ m) (u : ℕ)
    (D : PMF (BitString (k * n))) (F : BooleanFunction (k * n))
    (S_train : Fin m → BitString (k * n) × Bool) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hlog : Real.log (2 * ((2 * u + 3 : ℕ) : ℝ) / δ) ≤ 2 * (m : ℝ) * ε ^ 2) :
    1 - δ ≤ pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
      (fun S_val =>
        let S_full : Fin (m + m) → BitString (k * n) × Bool :=
          Fin.addCases S_train (fun j => (S_val j, F (S_val j)))
        ∀ h ∈ weakLearnerCandidates S_train u,
          distPMF D F (figWeakLearner u S_full) ≤ distPMF D F h + 2 * ε) := by
  have hunif := corollary_weak_learner_unif_convergence hm u D F S_train hε hδ hlog
  refine hunif.trans ?_
  simp only [pmfProb_eq_sum]
  refine Finset.sum_le_sum fun S_val _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    intro h hh
    set S_full : Fin (m + m) → BitString (k * n) × Bool :=
      Fin.addCases S_train (fun j => (S_val j, F (S_val j)))
    have hS1 : (fun j : Fin m => S_full (Fin.castAdd m j)) = S_train :=
      funext fun j => Fin.addCases_left j
    have hS2 : (fun j : Fin m => S_full (Fin.natAdd m j)) = fun j => (S_val j, F (S_val j)) :=
      funext fun j => Fin.addCases_right j
    have ⟨hmem, hmin⟩ := figWeakLearner_spec u S_full
    rw [hS1] at hmem hmin
    rw [hS2] at hmin
    have hb1 := (abs_le.mp (h1 (figWeakLearner u S_full) hmem)).1
    have hb2 := (abs_le.mp (h1 h hh)).2
    have hle := hmin h hh
    linarith
  · norm_num
  · exact le_rfl

/-! ### Lemma 8.1 (`lem:boosting-upper`), Theorem 8.1 (`thm:boosting-formal`), and Theorem 1.2 -/

/-- Helper: product PMF on `Fin (m + m)` splits into independent `S₁, S₂ : Fin m → α`. -/
private theorem pmfProb_pi_add {α : Type*} [Fintype α] (D : PMF α) (m : ℕ)
    (P : (Fin (m + m) → α) → Prop) [DecidablePred P] :
    pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin (m + m) => D)) P =
      ∑ S₁ : Fin m → α, (Cslib.Probability.PMF.pi (fun _ : Fin m => D) S₁).toReal *
        pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin m => D))
          (fun S₂ => P (Fin.addCases S₁ S₂)) := by
  classical
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  set Dmm := Cslib.Probability.PMF.pi (fun _ : Fin (m + m) => D)
  let e : (Fin (m + m) → α) ≃ (Fin m → α) × (Fin m → α) :=
    { toFun := fun S => (fun j => S (Fin.castAdd m j), fun j => S (Fin.natAdd m j))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun S => funext fun j =>
        Fin.addCases (fun j₁ => Fin.addCases_left j₁) (fun j₂ => Fin.addCases_right j₂) j
      right_inv := fun ⟨S₁, S₂⟩ =>
        Prod.ext (funext fun j => by dsimp only; exact Fin.addCases_left j)
          (funext fun j => by dsimp only; exact Fin.addCases_right j) }
  have hDmm_eq (S : Fin (m + m) → α) :
      (Dmm S).toReal = (Dm (e S).1).toReal * (Dm (e S).2).toReal := by
    simp only [Dmm, Dm, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_add, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    rfl
  simp only [pmfProb_eq_sum]
  rw [Fintype.sum_equiv e (fun S => (Dmm S).toReal * (if P S then (1 : ℝ) else 0))
    (fun p => (Dm p.1).toReal * (Dm p.2).toReal * (if P (Fin.addCases p.1 p.2) then 1 else 0))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ _ => by ring
  · intro S
    rw [hDmm_eq S, show Fin.addCases (e S).1 (e S).2 = S from e.left_inv S]

/-- Helper: pairing `Fin.addCases S₁ S₂` with a function `f` commutes with `Fin.addCases`. -/
private theorem fin_addCases_pair {α β : Type*} {m : ℕ} (f : α → β) (S₁ S₂ : Fin m → α) :
    (fun j : Fin (m + m) => (Fin.addCases S₁ S₂ j, f (Fin.addCases S₁ S₂ j))) =
      Fin.addCases (fun j => (S₁ j, f (S₁ j))) (fun j => (S₂ j, f (S₂ j))) := by
  funext j
  exact Fin.addCases
    (fun j₁ => by rw [Fin.addCases_left, Fin.addCases_left])
    (fun j₂ => by rw [Fin.addCases_right, Fin.addCases_right]) j

/-- Helper for `lem_boosting_upper`: the training sample fails to contain a good candidate with
probability at most `δ / 2`. -/
private theorem lem_boosting_upper_train_bad {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) {κ δ : ℝ}
    (hκ1 : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkκ : 40000 * κ ^ 3 ≤ (k : ℝ))
    (hnsize : 10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ) ≤ (2 : ℝ) ^ n)
    (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D)
    (f : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i))
    {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k)
    (hu_def : u = ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊)
    (hκk : κ ≤ (k : ℝ)) (h2κ : 2 * κ ≤ Real.sqrt ((k : ℝ) + 1)) :
    let m := 2 ^ n
    let GoodTrain : Set (Fin m → BitString (k * n)) :=
      {S₁ | ∃ h ∈ weakLearnerCandidates (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) u,
        distPMF D (liftedFun (majFun k) f) h ≤ 1 / 2 - 1 / (1024 * (u : ℝ) * κ ^ 3)}
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => D)).toOuterMeasure GoodTrainᶜ).toReal ≤ δ / 2 := by
  intro m GoodTrain
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log k := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_of_lt_of_le he h3))
  by_cases hbias : |pmfExpect D (fun X => signVal (liftedFun (majFun k) f X))| ≤ 1 / Real.sqrt k
  · -- Low-bias case: combine `lem_weak_correlation`, `lem_g_concentrates`, and
    -- `lem_weakly_correlated_h_exists`.
    have hsub :
        GoodTrainᶜ ⊆
          {S₁ | pmfExpect D (fun X => signVal (liftedFun (majFun k) f X) *
            sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X) < 1 / (256 * κ ^ 3)} ∪
          {S₁ | pmfProb D (fun X => |sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X| ≤
            (u : ℝ)) <
            1 - 1 / (k : ℝ) ^ 2} := by
      intro S₁ hS₁
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, GoodTrain] at hS₁ ⊢
      by_contra hboth
      push Not at hboth
      obtain ⟨h1, h2⟩ := hboth
      obtain ⟨hstar, hmem, hadv⟩ := lem_weakly_correlated_h_exists (by omega) hu1 huk hκ0
        (by linarith) D (liftedFun (majFun k) f) _ h1 h2
      apply hS₁
      refine ⟨hstar, hmem, ?_⟩
      have hagr := agreement_eq_half_mul_one_add_advantage D (liftedFun (majFun k) f) hstar
      have hsum := agreement_add_distPMF D (liftedFun (majFun k) f) hstar
      have hhalf : (1 / (512 * (u : ℝ) * κ ^ 3)) / 2 = 1 / (1024 * (u : ℝ) * κ ^ 3) := by ring
      linarith
    have hwc := lem_weak_correlation (by omega) hn f hf D hD (Or.inr h2κ)
    have hgc := lem_g_concentrates hk (liftedFun (majFun k) f) D hD hκk hbias
    rw [← hu_def] at hgc
    have hunion :
        (Dm.toOuterMeasure GoodTrainᶜ).toReal ≤
          Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8)) +
            2 * Real.exp (-(m : ℝ) / ((k : ℝ) * κ)) := by
      have hm1 := Dm.toOuterMeasure.mono hsub
      have hm2 := MeasureTheory.measure_union_le (μ := Dm.toOuterMeasure)
        {S₁ | pmfExpect D (fun X => signVal (liftedFun (majFun k) f X) *
            sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X) < 1 / (256 * κ ^ 3)}
        {S₁ | pmfProb D (fun X => |sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X| ≤
          (u : ℝ)) <
            1 - 1 / (k : ℝ) ^ 2}
      have hf1 := Cslib.Probability.PMF.toOuterMeasure_ne_top Dm
        {S₁ | pmfExpect D (fun X => signVal (liftedFun (majFun k) f X) *
            sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X) < 1 / (256 * κ ^ 3)}
      have hf2 := Cslib.Probability.PMF.toOuterMeasure_ne_top Dm
        {S₁ | pmfProb D (fun X => |sumEst (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) X| ≤
          (u : ℝ)) <
            1 - 1 / (k : ℝ) ^ 2}
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (hm1.trans hm2)
      rw [ENNReal.toReal_add hf1 hf2] at hle
      exact hle.trans (add_le_add hwc hgc)
    -- Bound `3 * exp(-m / (524288 * k² * κ⁸)) ≤ δ / 2`.
    have hexp2 : Real.exp (-(m : ℝ) / ((k : ℝ) * κ)) ≤
        Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden : (k : ℝ) * κ ≤ 524288 * (k : ℝ) ^ 2 * κ ^ 8 := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hκ8 : κ ≤ κ ^ 8 := by
          have : 1 ≤ κ ^ 7 := one_le_pow₀ hκ1
          nlinarith
        nlinarith
      have hdiv := div_le_div_of_nonneg_left hm_pos.le (by positivity) hden
      rw [neg_div, neg_div]
      linarith
    have h3exp : 3 * Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8)) ≤ δ / 2 := by
      have h6 : 6 / δ ≤ 12 * (k : ℝ) / δ := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        gcongr; linarith
      have hlog6 : Real.log (6 / δ) ≤ Real.log (12 * (k : ℝ) / δ) :=
        Real.log_le_log (by positivity) h6
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog_nn : 0 ≤ Real.log (12 * (k : ℝ) / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      have hm_ge : 524288 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (6 / δ) ≤ (m : ℝ) := by
        rw [hm_eq]
        refine le_trans ?_ hnsize
        have h1 : 524288 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (6 / δ) ≤
            524288 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog6 (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hκ0.le 8]) hlog_nn)
      have hexp_le : Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8)) ≤ δ / 6 := by
        have hdiv : Real.log (6 / δ) ≤ (m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc Real.exp (-(m : ℝ) / (524288 * (k : ℝ) ^ 2 * κ ^ 8))
            ≤ Real.exp (-Real.log (6 / δ)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
          _ = (6 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / 6 := by field_simp
      linarith
    linarith
  · -- High-bias case: one of the two constant hypotheses in `weakLearnerCandidates`
    -- already has advantage `> 1 / √k ≥ 1 / (512 * u * κ³)`, so `GoodTrain = Set.univ`!
    have hgt := not_le.mp hbias
    have hgood_all : ∀ S₁ : Fin m → BitString (k * n), S₁ ∈ GoodTrain := fun S₁ => by
      have hadv_const : 1 / Real.sqrt k ≤
          max (advantage D (liftedFun (majFun k) f) (fun _ => false))
              (advantage D (liftedFun (majFun k) f) (fun _ => true)) := by
        have hfalse : advantage D (liftedFun (majFun k) f) (fun _ => false) =
            pmfExpect D (fun X => signVal (liftedFun (majFun k) f X)) := by
          simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]; simp [signVal_false]
        have htrue : advantage D (liftedFun (majFun k) f) (fun _ => true) =
            -pmfExpect D (fun X => signVal (liftedFun (majFun k) f X)) := by
          simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun X _ => by simp [signVal_true]
        rw [hfalse, htrue, ← abs_eq_max_neg]
        exact hgt.le
      have hge : 1 / (512 * (u : ℝ) * κ ^ 3) ≤ 1 / Real.sqrt k := by
        refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos) ?_
        have h2 : (1 : ℝ) ≤ κ ^ 3 := one_le_pow₀ hκ1
        have h3 : Real.sqrt k ≤ 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) := by
          have hkk : (k : ℝ) ≤ (k : ℝ) * κ := le_mul_of_one_le_right hk_pos.le hκ1
          have hkklog : (k : ℝ) * κ ≤ (k : ℝ) * κ * Real.log k :=
            le_mul_of_one_le_right (mul_nonneg hk_pos.le hκ0.le) hlog1
          have hsq : Real.sqrt k ≤ Real.sqrt ((k : ℝ) * κ * Real.log k) :=
            Real.sqrt_le_sqrt (hkk.trans hkklog)
          exact hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))
        have hu_ge : Real.sqrt k ≤ (u : ℝ) := by
          rw [hu_def]
          exact h3.trans (Nat.le_ceil _)
        calc Real.sqrt k ≤ (u : ℝ) := hu_ge
          _ ≤ (u : ℝ) * (512 * κ ^ 3) :=
            le_mul_of_one_le_right hu_pos.le (by linarith only [h2])
          _ = 512 * (u : ℝ) * κ ^ 3 := by ring
      have hhalf : (1 / (512 * (u : ℝ) * κ ^ 3)) / 2 = 1 / (1024 * (u : ℝ) * κ ^ 3) := by ring
      rcases le_max_iff.mp (hge.trans hadv_const) with hf_adv | ht_adv
      · refine ⟨fun _ => false,
          Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
        have h1 := agreement_eq_half_mul_one_add_advantage D (liftedFun (majFun k) f)
          (fun _ => false)
        have h2 := agreement_add_distPMF D (liftedFun (majFun k) f) (fun _ => false)
        linarith only [hf_adv, h1, h2, hhalf]
      · refine ⟨fun _ => true,
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        have h1 := agreement_eq_half_mul_one_add_advantage D (liftedFun (majFun k) f)
          (fun _ => true)
        have h2 := agreement_add_distPMF D (liftedFun (majFun k) f) (fun _ => true)
        linarith only [ht_adv, h1, h2, hhalf]
    have hempty : GoodTrainᶜ = ∅ := Set.eq_empty_of_forall_notMem fun S₁ hS₁ => hS₁ (hgood_all S₁)
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    positivity

/-- **Lemma 8.1 (`lem:boosting-upper`)**: for `m = 2^n`, `k ≥ 3`, `κ ≥ 1`, `40000 * κ³ ≤ k`,
`δ ∈ (0, 1]`, and `n` satisfying `10^7 * k² * κ⁸ * log (12 * k / δ) ≤ 2^n`, the deterministic
`2 * m`-sample Figure 1 weak learner `figWeakLearner u` achieves advantage
`γ = 1 / (2048 * u * κ³) = Ω(1 / (√(k log k) κ^{7/2}))` (agreement `≥ 1 / 2 + γ`) on
`Lift_n(Maj_k)` over EVERY `κ`-smooth distribution `D` with success probability at least `1 - δ`. -/
theorem lem_boosting_upper {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) {κ δ : ℝ}
    (hκ1 : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkκ : 40000 * κ ^ 3 ≤ (k : ℝ))
    (hnsize : 10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ) ≤ (2 : ℝ) ^ n) :
    let m := 2 ^ n
    let u : ℕ := ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊
    let γ : ℝ := 1 / (2048 * (u : ℝ) * κ ^ 3)
    IsDetSmoothWeakLearner (liftedClass (n := n) (majFun k)) κ (m + m) γ δ
      (figWeakLearner (n := n) u) := by
  classical
  intro m u γ D hD F hF
  obtain ⟨f, hf, rfl⟩ := hF
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : 1 ≤ m := Nat.one_le_pow n 2 (by norm_num)
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
  have hlog1 : (1 : ℝ) ≤ Real.log k := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_of_lt_of_le he h3))
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) := by
      have : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * κ * Real.log k) := by
        rw [← Real.sqrt_one]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hkk : (1 : ℝ) ≤ (k : ℝ) * κ := by nlinarith
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (10 * Real.sqrt ((k : ℝ) * κ * Real.log k))
      rw [show ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊ = u from rfl, h0, Nat.cast_zero] at this
      linarith)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  -- Show `u ≤ k` from `40000 * κ³ ≤ k`.
  have huk : u ≤ k := by
    have hsqrt_k : 200 * κ ≤ Real.sqrt k := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 200 * κ)]
      refine Real.sqrt_le_sqrt ?_
      have : (200 * κ) ^ 2 = 40000 * κ ^ 2 := by ring
      rw [this]
      have : κ ^ 2 ≤ κ ^ 3 := by nlinarith
      linarith
    have hlog_le : Real.log k ≤ 2 * Real.sqrt k := by
      have h1 : Real.log (Real.sqrt k) ≤ Real.sqrt k - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)
      have h2 : Real.log k = 2 * Real.log (Real.sqrt k) := by
        rw [Real.log_sqrt hk_pos.le]; ring
      linarith
    have h10 : 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) ≤ (k : ℝ) := by
      have hsq : (10 * Real.sqrt ((k : ℝ) * κ * Real.log k)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : 100 * ((k : ℝ) * κ * Real.log k) ≤ 100 * ((k : ℝ) * κ * (2 * Real.sqrt k)) := by
          gcongr
        have : 100 * ((k : ℝ) * κ * (2 * Real.sqrt k)) = (k : ℝ) * (200 * κ * Real.sqrt k) := by
          ring
        have : 200 * κ * Real.sqrt k ≤ Real.sqrt k * Real.sqrt k :=
          mul_le_mul_of_nonneg_right hsqrt_k (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hk_pos.le] at this
        nlinarith
      nlinarith [Real.sqrt_nonneg ((k : ℝ) * κ * Real.log k)]
    exact Nat.ceil_le.mpr h10
  have hκk : κ ≤ (k : ℝ) := by
    have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
    have : κ ≤ κ ^ 3 := by nlinarith
    linarith
  have h2κ : 2 * κ ≤ Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * κ)]
    refine Real.sqrt_le_sqrt ?_
    have : (2 * κ) ^ 2 = 4 * κ ^ 2 := by ring
    have : κ ^ 2 ≤ κ ^ 3 := by nlinarith
    linarith
  -- Validation-set uniform-convergence threshold `ε = 1 / (4096 * u * κ³)`.
  set ε : ℝ := 1 / (4096 * (u : ℝ) * κ ^ 3)
  have hε0 : 0 ≤ ε := by positivity
  have hlog_val : Real.log (2 * ((2 * u + 3 : ℕ) : ℝ) / (δ / 2)) ≤ 2 * (m : ℝ) * ε ^ 2 := by
    have h12 : 2 * ((2 * u + 3 : ℕ) : ℝ) / (δ / 2) ≤ 12 * (k : ℝ) / δ := by
      have huR : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast huk
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hnum : 4 * ((2 * u + 3 : ℕ) : ℝ) ≤ 12 * (k : ℝ) := by push_cast; linarith
      have hEq : 2 * ((2 * u + 3 : ℕ) : ℝ) / (δ / 2) = 4 * ((2 * u + 3 : ℕ) : ℝ) / δ := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_right hnum hδ0.le
    have hl1 : Real.log (2 * ((2 * u + 3 : ℕ) : ℝ) / (δ / 2)) ≤ Real.log (12 * (k : ℝ) / δ) :=
      Real.log_le_log (by positivity) h12
    have h2 : 10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ) ≤ (m : ℝ) := by
      rwa [hm_eq]
    have huR : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast huk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_nn : 0 ≤ Real.log (12 * (k : ℝ) / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have h3 : Real.log (12 * (k : ℝ) / δ) ≤ 2 * (m : ℝ) * ε ^ 2 := by
      have hdenom : 8388608 * (u : ℝ) ^ 2 * κ ^ 6 ≤ 10000000 * (k : ℝ) ^ 2 * κ ^ 8 := by
        have hu2 : (u : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) huR 2
        have hκ6 : κ ^ 6 ≤ κ ^ 8 := by
          have : 1 ≤ κ ^ 2 := by nlinarith
          nlinarith [pow_nonneg hκ0.le 6]
        nlinarith [pow_nonneg hκ0.le 6]
      have hmul : 8388608 * (u : ℝ) ^ 2 * κ ^ 6 * Real.log (12 * (k : ℝ) / δ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right hdenom hlog_nn).trans h2
      have hε2 : 2 * (m : ℝ) * ε ^ 2 = (m : ℝ) / (8388608 * (u : ℝ) ^ 2 * κ ^ 6) := by
        dsimp [ε]; field_simp; ring
      rw [hε2, le_div_iff₀ (by positivity), mul_comm]
      exact hmul
    exact hl1.trans h3
  -- Define the good training-sample event `GoodTrain`: some `h* ∈ H` has `dist ≤ 1/2 - 1/(1024 u
  -- κ³)`.
  let GoodTrain : Set (Fin m → BitString (k * n)) :=
    {S₁ | ∃ h ∈ weakLearnerCandidates (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) u,
      distPMF D (liftedFun (majFun k) f) h ≤ 1 / 2 - 1 / (1024 * (u : ℝ) * κ ^ 3)}
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  -- Show `Pr[¬ GoodTrain] ≤ δ / 2`.
  have htrain_bad : (Dm.toOuterMeasure GoodTrainᶜ).toReal ≤ δ / 2 :=
    lem_boosting_upper_train_bad hk hn hκ1 hδ0 hδ1 hkκ hnsize D hD f hf hu1 huk rfl hκk h2κ
  -- Now split `PMF.pi (Fin (m + m) ↦ D)` into `S_train` and `S_val` and apply
  -- `corollary_erm_learner_is_close`!
  set Dmm := Cslib.Probability.PMF.pi (fun _ : Fin (m + m) => D)
  have hsplit_prob :
      pmfProb Dmm (fun S => distPMF D (liftedFun (majFun k) f)
          (figWeakLearner u (fun j => (S j, liftedFun (majFun k) f (S j)))) ≤ 1 / 2 - γ) =
      ∑ S₁ : Fin m → BitString (k * n), (Dm S₁).toReal *
        pmfProb Dm (fun S₂ =>
          let S_full := Fin.addCases (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j)))
            (fun j => (S₂ j, liftedFun (majFun k) f (S₂ j)))
          distPMF D (liftedFun (majFun k) f) (figWeakLearner u S_full) ≤ 1 / 2 - γ) := by
    rw [pmfProb_pi_add D m]
    simp_rw [fin_addCases_pair]
    rfl
  -- For every `S₁ ∈ GoodTrain`, the inner validation probability is at least `1 - δ / 2`.
  have hgood_inner (S₁ : Fin m → BitString (k * n)) (hS₁ : S₁ ∈ GoodTrain) :
      1 - δ / 2 ≤ pmfProb Dm (fun S₂ =>
        let S_full := Fin.addCases (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j)))
          (fun j => (S₂ j, liftedFun (majFun k) f (S₂ j)))
        distPMF D (liftedFun (majFun k) f) (figWeakLearner u S_full) ≤ 1 / 2 - γ) := by
    obtain ⟨hstar, hmem, hdist⟩ := hS₁
    have herm := corollary_erm_learner_is_close hm1 u D (liftedFun (majFun k) f)
      (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j))) hε0 (by positivity : 0 < δ / 2) hlog_val
    refine herm.trans ?_
    simp only [pmfProb_eq_sum]
    refine Finset.sum_le_sum fun S₂ _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hle := h1 hstar hmem
      have h2ε : 2 * ε = 1 / (2048 * (u : ℝ) * κ ^ 3) := by dsimp [ε]; ring
      have hhalf : 1 / (1024 * (u : ℝ) * κ ^ 3) = 2 * (1 / (2048 * (u : ℝ) * κ ^ 3)) := by ring
      dsimp [γ]
      linarith
    · norm_num
    · exact le_rfl
  -- Combine `Pr[GoodTrain] ≥ 1 - δ / 2` and inner `≥ 1 - δ / 2` to get `≥ 1 - δ`!
  have hgood_prob : 1 - δ / 2 ≤ ∑ S₁ : Fin m → BitString (k * n),
      (Dm S₁).toReal * (if S₁ ∈ GoodTrain then (1 : ℝ) else 0) := by
    have hcomp :
        (∑ S₁ : Fin m →
          BitString (k * n), (Dm S₁).toReal * (if S₁ ∈ GoodTrain then (1 : ℝ) else 0)) +
          (Dm.toOuterMeasure GoodTrainᶜ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun S₁ _ => ?_).trans (Cslib.Probability.PMF.sum_toReal Dm)
      by_cases hG : S₁ ∈ GoodTrain
      · rw [ite_eq_left hG, ite_eq_right (Set.notMem_compl_iff.mpr hG)]; ring
      · rw [ite_eq_right hG, ite_eq_left (Set.mem_compl hG)]; ring
    linarith
  have hfinal : 1 - δ ≤ pmfProb Dmm (fun S => distPMF D (liftedFun (majFun k) f)
      (figWeakLearner u (fun j => (S j, liftedFun (majFun k) f (S j)))) ≤ 1 / 2 - γ) := by
    rw [hsplit_prob]
    have hstep :
        (1 - δ / 2) * (∑ S₁ : Fin m → BitString (k * n),
            (Dm S₁).toReal * (if S₁ ∈ GoodTrain then (1 : ℝ) else 0)) ≤
          ∑ S₁ : Fin m → BitString (k * n), (Dm S₁).toReal *
            pmfProb Dm (fun S₂ =>
              let S_full := Fin.addCases (fun j => (S₁ j, liftedFun (majFun k) f (S₁ j)))
                (fun j => (S₂ j, liftedFun (majFun k) f (S₂ j)))
              distPMF D (liftedFun (majFun k) f) (figWeakLearner u S_full) ≤ 1 / 2 - γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S₁ _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hS₁
      · rw [mul_one]; exact hgood_inner S₁ hS₁
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    have hmul_lb : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith [sq_nonneg δ]
    have hpos_d : 0 ≤ 1 - δ / 2 := by linarith
    have hmul2 : (1 - δ / 2) * (1 - δ / 2) ≤
        (1 - δ / 2) * (∑ S₁ : Fin m → BitString (k * n),
            (Dm S₁).toReal * (if S₁ ∈ GoodTrain then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_left hgood_prob hpos_d
    linarith
  -- Unfold `IsDetSmoothWeakLearner` (`PMF.pure ()`).
  simpa [isDetSmoothWeakLearner_iff, isSmoothWeakLearner_iff, isDistWeakLearner_iff,
    isDistPACLearner_iff] using hfinal

/-- **Theorem 8.1 (`thm:boosting-formal`)**: combined smooth-boosting upper and lower bounds for
`C = Lift_n(Maj_k)`. For every `κ ≥ 1`, `δ ∈ (0, 1]`, `k ≥ max 200 ⌈40000 κ³⌉₊`, and `n ≥ 9`
satisfying `10^7 * k² * κ⁸ * log (12 k / δ) ≤ 2^n`:
1. The deterministic `2 * 2^n`-sample Figure 1 weak learner `κ`-smoothly weak-learns `C` to
   advantage `1 / (2048 * u * κ³) = Ω(1 / (√(k log k) κ^{7/2}))` with confidence `1 - δ`.
2. Any randomized PAC learner for `C` over the uniform distribution to accuracy `0.99` and
   confidence `0.01` requires at least `k * 2^n / 300` samples. -/
theorem thm_boosting_formal {k n : ℕ} (hk : 200 ≤ k) (hn : 9 ≤ n) {κ δ : ℝ}
    (hκ1 : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkκ : 40000 * κ ^ 3 ≤ (k : ℝ))
    (hnsize : 10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ) ≤ (2 : ℝ) ^ n) :
    let m := 2 ^ n
    let u : ℕ := ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊
    let γ : ℝ := 1 / (2048 * (u : ℝ) * κ ^ 3)
    IsDetSmoothWeakLearner (liftedClass (n := n) (majFun k)) κ (m + m) γ δ
      (figWeakLearner (n := n) u) ∧
    (∀ {Ω : Type*} [Fintype Ω] (Q : PMF Ω) {m_strong : ℕ}
      (A : Ω → (Fin m_strong → BitString (k * n) × Bool) → BooleanFunction (k * n)),
      IsDistPACLearner (PMF.uniformOfFintype (BitString (k * n))) Q
        (liftedClass (majFun k)) m_strong (1 / 100) (99 / 100) A →
      (k : ℝ) * (m : ℝ) / 300 ≤ (m_strong : ℝ)) := by
  intro m u γ
  refine ⟨lem_boosting_upper (by omega) (by omega) hκ1 hδ0 hδ1 hkκ hnsize,
    fun Q m_strong A hA => ?_⟩
  have h := lem_boosting_lower Q hk hn A hA
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
  rwa [hm_eq]

/-- **Theorem 1.2 (`thm:smooth intro`)**: sample complexity of smooth boosting.
For every smoothness parameter `κ ≥ 1`, failure probability `δ ∈ (0, 1]`, and sufficiently small
advantage `γ` (`0 < γ ≤ 1 / (10^9 * κ^7)`), and all sufficiently large weak-learner sample sizes
`m_weak = 2 * 2^n`, there exists a concept class `C` on `BitString N` such that:
1. A deterministic `m_weak`-sample `κ`-smooth `γ`-weak learner exists for `C` (confidence `1 - δ`);
2. Any randomized strong learner for `C` over the uniform distribution (accuracy `0.99`, confidence
   `0.01`) requires at least `c * m_weak / (γ² * κ^7 * log(1 / γ))` samples (where `c > 0` is an
   absolute constant). -/
theorem thm_smooth_intro {κ δ γ : ℝ} (hκ1 : 1 ≤ κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγhi : γ ≤ 1 / (1000000000 * κ ^ 7)) :
    ∃ (k : ℕ) (n₀ : ℕ),
      1 ≤ k ∧
      ∀ n : ℕ, n₀ ≤ n →
        let m_weak := 2 ^ n + 2 ^ n
        let C := liftedClass (majFun k)
        (∃ A : (Fin m_weak → BitString (k * n) × Bool) → BooleanFunction (k * n),
          IsDetSmoothWeakLearner C κ m_weak γ δ A) ∧
        (∀ {Ω : Type*} [Fintype Ω] (Q : PMF Ω) {m_strong : ℕ}
          (A : Ω → (Fin m_strong → BitString (k * n) × Bool) → BooleanFunction (k * n)),
          IsDistPACLearner (PMF.uniformOfFintype (BitString (k * n))) Q
            C m_strong (1 / 100) (99 / 100) A →
          (m_weak : ℝ) / (20000000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ)) ≤ (m_strong : ℝ)) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set T : ℝ := 1 / (25000 * κ ^ (7 / 2 : ℝ) * γ)
  have hκ72_pos : 0 < κ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have hκ72_le : κ ^ (7 / 2 : ℝ) ≤ κ ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hκ1 (show (7 / 2 : ℝ) ≤ (7 : ℕ) by norm_num)
    simpa [Real.rpow_natCast] using this
  have hT_ge : 40000 ≤ T := by
    dsimp [T]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 40000 * (25000 * κ ^ (7 / 2 : ℝ) * γ) = 1000000000 * κ ^ (7 / 2 : ℝ) * γ := by ring
    rw [h1]
    have h2 : 1000000000 * κ ^ (7 / 2 : ℝ) * γ ≤ 1000000000 * κ ^ 7 * γ := by nlinarith
    have h3 : 1000000000 * κ ^ 7 * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγhi (show 0 ≤ 1000000000 * κ ^ 7 by positivity)
      refine this.trans_eq ?_
      field_simp
    linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    have he : Real.exp 1 < 40000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_of_lt_of_le he hT_ge))
  have hT_κ : 40000 * κ ^ 3 ≤ T := by
    dsimp [T]
    rw [le_div_iff₀ (by positivity)]
    have hκ65 : κ ^ 3 * κ ^ (7 / 2 : ℝ) ≤ κ ^ 7 := by
      rw [← Real.rpow_natCast κ 3, ← Real.rpow_add hκ0]
      have := Real.rpow_le_rpow_of_exponent_le hκ1 (show (3 : ℝ) + 7 / 2 ≤ (7 : ℕ) by norm_num)
      simpa [Real.rpow_natCast] using this
    have h1 : 40000 * κ ^ 3 * (25000 * κ ^ (7 / 2 : ℝ) * γ) =
        1000000000 * (κ ^ 3 * κ ^ (7 / 2 : ℝ)) * γ := by ring
    rw [h1]
    have h2 : 1000000000 * (κ ^ 3 * κ ^ (7 / 2 : ℝ)) * γ ≤ 1000000000 * κ ^ 7 * γ := by
      nlinarith
    have h3 : 1000000000 * κ ^ 7 * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγhi (show 0 ≤ 1000000000 * κ ^ 7 by positivity)
      refine this.trans_eq ?_
      field_simp
    linarith
  have hT_over_log : 200 ≤ T / (4 * Real.log T) := by
    have hlog40k : Real.log 40000 ≤ 11 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he11 : (40000 : ℝ) ≤ Real.exp 11 := by
        calc (40000 : ℝ) ≤ (2.7 : ℝ) ^ 11 := by norm_num
          _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he1 11
          _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact he11
    have hlog_sub : Real.log T ≤ 11 * (T / 40000) := by
      have hdiv : Real.log T = Real.log 40000 + Real.log (T / 40000) := by
        rw [Real.log_div hT_pos.ne' (by norm_num)]; ring
      have hlx : Real.log (T / 40000) ≤ T / 40000 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hx1 : 1 ≤ T / 40000 := (one_le_div (by norm_num)).mpr hT_ge
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  set k : ℕ := ⌊T ^ 2 / (4 * Real.log T)⌋₊
  have hhalf : T ^ 2 / (8 * Real.log T) = T ^ 2 / (4 * Real.log T) / 2 := by ring
  have h200T : 200 * T ≤ T ^ 2 / (4 * Real.log T) := by
    have := mul_le_mul_of_nonneg_right hT_over_log hT_pos.le
    exact this.trans_eq (by ring)
  have hk_ge_real : T ^ 2 / (8 * Real.log T) ≤ (k : ℝ) := by
    have h1 : T ^ 2 / (4 * Real.log T) - 1 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one (T ^ 2 / (4 * Real.log T))
      linarith
    linarith
  have hk_le_real : (k : ℝ) ≤ T ^ 2 / (4 * Real.log T) := Nat.floor_le (by positivity)
  have hk200 : 200 ≤ k := by
    have h1 : (200 : ℝ) ≤ T ^ 2 / (8 * Real.log T) := by linarith
    exact_mod_cast (h1.trans hk_ge_real)
  have hkκ : 40000 * κ ^ 3 ≤ (k : ℝ) := by
    have h1 : 100 * T ≤ T ^ 2 / (8 * Real.log T) := by linarith
    have h2 : 40000 * κ ^ 3 ≤ 100 * T := by linarith
    exact h2.trans (h1.trans hk_ge_real)
  -- Now set `n₀ := max 9 ⌈Real.log (10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ)) /
  -- Real.log 2⌉₊ + 1`.
  let B : ℝ := 10000000 * (k : ℝ) ^ 2 * κ ^ 8 * Real.log (12 * (k : ℝ) / δ)
  let n₀ : ℕ := max 9 (⌈Real.log B / Real.log 2⌉₊ + 1)
  refine ⟨k, n₀, by omega, fun n hn => ?_⟩
  have hn9 : 9 ≤ n := (le_max_left 9 _).trans hn
  have hnsize : B ≤ (2 : ℝ) ^ n := by
    by_cases hB : B ≤ 1
    · exact hB.trans (one_le_pow₀ (by norm_num))
    · have hBpos : 0 < B := lt_trans zero_lt_one (not_le.mp hB)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn_ge : Real.log B / Real.log 2 ≤ (n : ℝ) := by
        have h1 : (⌈Real.log B / Real.log 2⌉₊ : ℝ) ≤ (n : ℝ) := by
          have : ⌈Real.log B / Real.log 2⌉₊ ≤ n :=
            le_trans (Nat.le_succ _) ((le_max_right 9 _).trans hn)
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hlogB : Real.log B ≤ (n : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hn_ge
      calc B = Real.exp (Real.log B) := (Real.exp_log hBpos).symm
        _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlogB
        _ = (2 : ℝ) ^ n := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hmain := thm_boosting_formal hk200 hn9 hκ1 hδ0 hδ1 hkκ hnsize
  -- Show achieved advantage `γ_ach = 1 / (2048 * u * κ³) ≥ γ`!
  set u : ℕ := ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊
  have hγ_le : γ ≤ 1 / (2048 * (u : ℝ) * κ ^ 3) := by
    have hu_le : (u : ℝ) ≤ 11 * Real.sqrt ((k : ℝ) * κ * Real.log k) := by
      have h1 : (u : ℝ) < 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * κ * Real.log k) := by
        rw [← Real.sqrt_one]
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
        have hlog1 : (1 : ℝ) ≤ Real.log k := by
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_of_lt_of_le he hk3))
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by linarith
        exact Real.sqrt_le_sqrt
          (le_trans (le_trans h1k (le_mul_of_one_le_right (by linarith) hκ1))
            (le_mul_of_one_le_right (mul_nonneg (by linarith) hκ0.le) hlog1))
      linarith
    have hu_pos : (0 : ℝ) < (u : ℝ) := by
      have hceil : 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) ≤ (u : ℝ) := Nat.le_ceil _
      have h2 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * κ * Real.log k) := by
        rw [← Real.sqrt_one]
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
        have hlog1 : (1 : ℝ) ≤ Real.log k := by
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_of_lt_of_le he hk3))
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by linarith
        exact Real.sqrt_le_sqrt
          (le_trans (le_trans h1k (le_mul_of_one_le_right (by linarith) hκ1))
            (le_mul_of_one_le_right (mul_nonneg (by linarith) hκ0.le) hlog1))
      linarith
    have hk_logk : (k : ℝ) * Real.log k ≤ T ^ 2 := by
      have hlogk : Real.log k ≤ 2 * Real.sqrt (Real.log T ^ 2) := by
        -- Simpler: `k ≤ T² / (4 log T) ≤ T²` (since `4 log T ≥ 4 ≥ 1`), so `log k ≤ log (T²) = 2
        -- log T`!
        have hk_le_T2 : (k : ℝ) ≤ T ^ 2 := by
          have : T ^ 2 / (4 * Real.log T) ≤ T ^ 2 :=
            div_le_self (sq_nonneg T) (by linarith)
          exact hk_le_real.trans this
        have h1 : Real.log k ≤ Real.log (T ^ 2) :=
          Real.log_le_log (by positivity) hk_le_T2
        rw [Real.log_pow] at h1
        push_cast at h1
        rw [Real.sqrt_sq (by linarith)]
        linarith
      have hlogk' : Real.log k ≤ 2 * Real.log T := by
        rw [Real.sqrt_sq (by linarith)] at hlogk; linarith
      calc (k : ℝ) * Real.log k
          ≤ (T ^ 2 / (4 * Real.log T)) * (2 * Real.log T) :=
            mul_le_mul hk_le_real hlogk' (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
              exact this)) (by positivity)
        _ = T ^ 2 / 2 := by field_simp; ring
        _ ≤ T ^ 2 := by linarith [sq_nonneg T]
    have hsqrt_le : Real.sqrt ((k : ℝ) * κ * Real.log k) ≤ Real.sqrt κ * T := by
      have h1 : (k : ℝ) * κ * Real.log k ≤ κ * T ^ 2 := by nlinarith
      calc Real.sqrt ((k : ℝ) * κ * Real.log k)
          ≤ Real.sqrt (κ * T ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt κ * T := by rw [Real.sqrt_mul hκ0.le, Real.sqrt_sq hT_pos.le]
    have hu_bound : 2048 * (u : ℝ) * κ ^ 3 ≤ 1 / γ := by
      have hκ_prod : Real.sqrt κ * κ ^ 3 = κ ^ (7 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hκ0]
        norm_num
      have h2048 : 2048 * (11 * (Real.sqrt κ * T)) * κ ^ 3 = (22528 / 25000 : ℝ) * (1 / γ) := by
        dsimp [T]
        calc 2048 * (11 * (Real.sqrt κ * (1 / (25000 * κ ^ (7 / 2 : ℝ) * γ)))) * κ ^ 3
            = 22528 * (Real.sqrt κ * κ ^ 3) / (25000 * κ ^ (7 / 2 : ℝ) * γ) := by ring
          _ = 22528 * κ ^ (7 / 2 : ℝ) / (25000 * κ ^ (7 / 2 : ℝ) * γ) := by rw [hκ_prod]
          _ = (22528 / 25000 : ℝ) * (1 / γ) := by field_simp
      have hmul : 2048 * (u : ℝ) * κ ^ 3 ≤ 2048 * (11 * (Real.sqrt κ * T)) * κ ^ 3 := by
        have : (u : ℝ) ≤ 11 * (Real.sqrt κ * T) := hu_le.trans (by linarith)
        nlinarith [pow_nonneg hκ0.le 3]
      linarith [show (0 : ℝ) < 1 / γ by positivity]
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hu_bound hγ0.le
    rw [mul_one_div_cancel hγ0.ne'] at this
    linarith
  refine ⟨⟨figWeakLearner u, fun D hD F hF => ?_⟩, fun Q m_strong A hA => ?_⟩
  · -- Monotonicity in `γ`: `γ ≤ γ_ach` implies `1/2 - γ_ach ≤ 1/2 - γ`.
    have hweak := hmain.1 D hD F hF
    refine hweak.trans ?_
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_smul, pmfProb_eq_sum]
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; linarith
    · norm_num
    · exact le_rfl
  · -- Lower bound on `m_strong` in terms of `m_weak / (κ^7 * γ^2 * log(1 / γ))`.
    have hlo := hmain.2 Q A hA
    -- `k ≥ T^2 / (8 * log T)` and `log T ≤ log (1 / γ)` (since `T ≤ 1 / γ`).
    have hT_le_invγ : T ≤ 1 / γ := by
      dsimp [T]
      exact one_div_le_one_div_of_le hγ0 (by
        have : 1 ≤ 25000 * κ ^ (7 / 2 : ℝ) := by
          have : 1 ≤ κ ^ (7 / 2 : ℝ) := Real.one_le_rpow hκ1 (by norm_num)
          linarith
        nlinarith)
    have hlogT_le_logγ : Real.log T ≤ Real.log (1 / γ) :=
      Real.log_le_log hT_pos hT_le_invγ
    have hT2_eq : T ^ 2 = 1 / (625000000 * κ ^ 7 * γ ^ 2) := by
      dsimp [T]
      rw [div_pow, one_pow, mul_pow, mul_pow, ← Real.rpow_natCast (κ ^ _),
        ← Real.rpow_mul hκ0.le]
      norm_num
    have hlogγ_pos : 0 < Real.log (1 / γ) := lt_of_lt_of_le (by linarith) hlogT_le_logγ
    have hk_lb : 1 / (5000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ)) ≤ (k : ℝ) := by
      have h1 : T ^ 2 / (8 * Real.log (1 / γ)) ≤ T ^ 2 / (8 * Real.log T) :=
        div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) (by linarith)
      refine (le_trans ?_ (h1.trans hk_ge_real))
      rw [hT2_eq, div_div]
      refine le_of_eq ?_
      ring
    have hm_weak_eq : ((2 ^ n + 2 ^ n : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    rw [hm_weak_eq]
    have hprod :
        2 * ((2 ^ n : ℕ) : ℝ) / (20000000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ)) ≤
          (k : ℝ) * ((2 ^ n : ℕ) : ℝ) / 300 := by
      have h2n_nn : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
      have hcoef : 2 / (20000000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ)) ≤ (k : ℝ) / 300 := by
        calc 2 / (20000000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ))
            ≤ (1 / (5000000000 * κ ^ 7 * γ ^ 2 * Real.log (1 / γ))) / 300 := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have hpos : 0 < κ ^ 7 * γ ^ 2 * Real.log (1 / γ) := by positivity
              nlinarith
          _ ≤ (k : ℝ) / 300 := div_le_div_of_nonneg_right hk_lb (by norm_num)
      have := mul_le_mul_of_nonneg_right hcoef h2n_nn
      exact (le_of_eq (by ring)).trans (this.trans_eq (by ring))
    exact hprod.trans hlo

end Papers.arxiv_2409_11597
