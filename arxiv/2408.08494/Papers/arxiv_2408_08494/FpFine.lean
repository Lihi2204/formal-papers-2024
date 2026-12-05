module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.FpFineCore
public import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2408_08494.OSNAPMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fine Linear `(1 ± η)`-`F_p` Estimator Guarantees (`p > 2`, `arXiv:2408.08494`, §4.1)

Completes the probabilistic analysis of the finite-seed linear turnstile `(1 ± η)`-`F_p` (`p > 2`)
estimator defined in `FpFineCore.lean`, proving the single-trial failure bound (`≤ 1 / 4`) and
the `R_fp`-trial median amplification guarantee (`≤ δ`).

## Main results

- `Papers.arxiv_2408_08494.fpTrial_fail_le`: single-trial failure probability is at most `1 / 4`.
- `Papers.arxiv_2408_08494.fpSketch_guarantee`: `R_fp`-trial median achieves
  `(1 - η) * ‖y‖_p^p ≤ out ≤ (1 + η) * ‖y‖_p^p` with failure probability at most `δ`.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-! ### Factored Light-Row and Deterministic Combination Lemmas -/

private lemma fpFine_param_pos {n b : ℕ} {p η : ℝ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hp : 2 < p) (hη1 : η ≤ 1 / 2) :
    0 < p ∧ 0 < p - 2 ∧ (0 : ℝ) < n ∧ (0 : ℝ) < b ∧ η ≤ 1 :=
  ⟨by linarith, by linarith, Nat.cast_pos.mpr hn, Nat.cast_pos.mpr hb, by linarith⟩

/-- Step 6a: Light first-order linear noise `Z_L1` exceeds `(η / 10) * F` w.p. `≤ 1 / 40`. -/
private lemma fpFine_lightRow_L1_bad_le {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p η Ftilde : ℝ} (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    {y z : Fin n → ℝ} (hF_pos : 0 < lpNormPow p y)
    (hFtilde_lo : lpNormPow p y / 8 ≤ Ftilde) (hFtilde_hi : Ftilde ≤ 40 * lpNormPow p y)
    (hτ2_ge : (1 / 9000000 : ℝ) * η ^ (4 / p) * lpNorm p y ^ 2 ≤
      ((fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)) ^ 2)
    (Hhat : Finset (Fin n))
    (hz_norm : lpNormPow 2 z ≤
      40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * lpNorm p y ^ 2)
    (hAct_card : ((Hhatᶜ.filter fun i : Fin n ↦
      (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p) / 2 ≤ |z i|).card : ℝ) ≤
      40 * (2 : ℝ) ^ p * lpNormPow p y / (fpThreshConst p * η ^ 2 * Ftilde)) :
    let T := fpThreshConst p * η ^ 2 * Ftilde
    let τ := T ^ (1 / p)
    let cL : Fin n → ℝ := fun i ↦
      if i ∈ Hhatᶜ then (T / rampConst p) * (rampPhiDeriv (z i / τ) / τ) else 0
    ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun sLRow : Fin n → Fin b × Bool ↦
        (η / 10) * lpNormPow p y <
          |∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i)|)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 40 := by
  classical
  intro T τ cL
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  obtain ⟨hp0, hpm2, hn_pos, hb_pos, hη_le1⟩ := fpFine_param_pos hn hb hp hη1
  let F := lpNormPow p y
  let Y := lpNorm p y
  have hFtilde_pos : 0 < Ftilde := by linarith
  have hT_pos : 0 < T := mul_pos (mul_pos (fpThreshConst_pos p) (sq_pos_of_pos hη0)) hFtilde_pos
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hcp_bounds := rampConst_bounds hp
  have hcp_pos : 0 < rampConst p := lt_of_lt_of_le (by positivity) hcp_bounds.1
  have h2_2p_eq : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hp_div_ge1 : (1 : ℝ) ≤ p / (p - 2) := by rw [one_le_div hpm2]; linarith
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / p) := by
    refine Real.one_le_rpow (by exact_mod_cast hn) ?_
    have : 2 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hη_neg2 : (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
      η ^ (-(2 : ℝ)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
    refine le_trans ?_ hb_ge
    rw [fpFineBucketMin_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_optimal_exponent hp hη0 hη_le1).1 (by positivity))
      (by positivity)
  let A_act := Hhatᶜ.filter fun i : Fin n ↦ τ / 2 ≤ |z i|
  let BadL1 := Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < |∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i)|
  change ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ) ≤ 1 / 40
  have hcard_row : (Fintype.card (Fin n → Fin b × Bool) : ℝ) = (b : ℝ) ^ n * (2 : ℝ) ^ n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_pow]
  have hsum_z2 : ∑ j : Fin n, z j ^ 2 ≤ 40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
    have h2 : ∑ j : Fin n, z j ^ 2 = lpNormPow 2 z := by
      rw [lpNormPow_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rwa [h2]
  have hvar := single_row_linear_noise_sq_avg hb cL z
  have hcL_supp : ∀ i : Fin n, i ∉ A_act → cL i = 0 := by
    intro i hi
    by_cases hH : i ∈ Hhatᶜ
    · have hlt : |z i| < τ / 2 := not_le.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨hH, h⟩)
      have hlt1 : |z i / τ| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ_pos, div_le_one hτ_pos]; linarith only [hlt, hτ_pos]
      simp only [cL, hH, ↓reduceIte, rampPhiDeriv_eq_zero_of_abs_le_one hlt1, zero_div, mul_zero]
    · simp only [cL, hH, ↓reduceIte]
  have hcL_le : ∀ i : Fin n, |cL i| ≤ if i ∈ A_act then (2 * T) / (rampConst p * τ) else 0 := by
    intro i
    by_cases hi : i ∈ A_act
    · have hH : i ∈ Hhatᶜ := (Finset.mem_filter.mp hi).1
      simp only [cL, hH, hi, ↓reduceIte, abs_mul, abs_div, abs_of_pos hT_pos, abs_of_pos hcp_pos,
        abs_of_pos hτ_pos]
      have hd := abs_rampPhiDeriv_le (z i / τ)
      calc T / rampConst p * (|rampPhiDeriv (z i / τ)| / τ)
          ≤ T / rampConst p * (2 / τ) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith only [hd]) hτ_pos.le) (by positivity)
        _ = 2 * T / (rampConst p * τ) := by ring
    · simp [hcL_supp i hi, hi]
  have hsum_cL2 : ∑ i : Fin n, cL i ^ 2 ≤
      160 * (2 : ℝ) ^ p * T / (rampConst p ^ 2 * τ ^ 2) * F := by
    calc ∑ i : Fin n, cL i ^ 2
        = ∑ i ∈ A_act, cL i ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          rw [hcL_supp i hi, zero_pow (by norm_num)]
      _ ≤ ∑ _i ∈ A_act, (2 * T / (rampConst p * τ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← sq_abs]
          have h1 := hcL_le i; simp only [hi, ↓reduceIte] at h1
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ((A_act.card : ℝ)) * (4 * T ^ 2 / (rampConst p ^ 2 * τ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (40 * (2 : ℝ) ^ p * F / T) * (4 * T ^ 2 / (rampConst p ^ 2 * τ ^ 2)) :=
          mul_le_mul_of_nonneg_right hAct_card (by positivity)
      _ = 160 * (2 : ℝ) ^ p * T / (rampConst p ^ 2 * τ ^ 2) * F := by
          field_simp [hT_pos.ne', hcp_pos.ne', hτ_pos.ne']; ring
  have hsum_cLz : ∑ i : Fin n, |cL i * z i| ≤ 160 * (2 : ℝ) ^ (2 * p) * F := by
    have hterm : ∀ i : Fin n, |cL i * z i| ≤ if i ∈ A_act then 4 * T / rampConst p else 0 := by
      intro i
      by_cases hi : i ∈ A_act
      · by_cases h2 : 2 * τ ≤ |z i|
        · have hge2 : 2 ≤ |z i / τ| := by
            rw [abs_div, abs_of_pos hτ_pos, le_div_iff₀ hτ_pos]; linarith only [h2]
          have hH : i ∈ Hhatᶜ := (Finset.mem_filter.mp hi).1
          simp only [cL, hH, hi, ↓reduceIte, rampPhiDeriv_eq_zero_of_two_le_abs hge2, zero_div,
            mul_zero, zero_mul, abs_zero]
          positivity
        · push Not at h2
          simp only [hi, ↓reduceIte, abs_mul]
          have h1 := hcL_le i; simp only [hi, ↓reduceIte] at h1
          calc |cL i| * |z i| ≤ (2 * T / (rampConst p * τ)) * (2 * τ) :=
                mul_le_mul h1 h2.le (abs_nonneg _) (by positivity)
            _ = 4 * T / rampConst p := by field_simp [hτ_pos.ne', hcp_pos.ne']; ring
      · simp [hcL_supp i hi, hi]
    calc ∑ i : Fin n, |cL i * z i|
        ≤ ∑ i : Fin n, if i ∈ A_act then 4 * T / rampConst p else 0 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (A_act.card : ℝ) * (4 * T / rampConst p) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact congrArg (fun s : Finset (Fin n) ↦ (s.card : ℝ))
            (show (Finset.univ.filter (· ∈ A_act)) = A_act by ext; simp)
      _ ≤ (40 * (2 : ℝ) ^ p * F / T) * (4 * T / rampConst p) :=
          mul_le_mul_of_nonneg_right hAct_card (by positivity)
      _ = 160 * (2 : ℝ) ^ p * F / rampConst p := by field_simp [hT_pos.ne', hcp_pos.ne']; ring
      _ ≤ 160 * (2 : ℝ) ^ p * F / (2 : ℝ) ^ (-p) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcp_bounds.1
      _ = 160 * (2 : ℝ) ^ (2 * p) * F := by
          rw [Real.rpow_neg (by norm_num), div_inv_eq_mul, h2_2p_eq]; ring
  have hvar_le : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ∑ row : Fin n → Fin b × Bool, (∑ i : Fin n, cL i * (countSketchRowEst row z i - z i)) ^ 2 ≤
      (1 / 40) * ((η / 10) * F) ^ 2 := by
    rw [hcard_row]
    refine hvar.trans ?_
    rw [inv_mul_le_iff₀ hb_pos]
    have hT_ub : T ≤ (1 / 5000 : ℝ) * (2 : ℝ) ^ (-p) * η ^ 2 * F := by
      dsimp only [T]; rw [fpThreshConst_eq]
      have h1 := mul_le_mul_of_nonneg_left hFtilde_hi
        (show 0 ≤ 1 / (200000 * (2 : ℝ) ^ p) * η ^ 2 by positivity)
      refine h1.trans_eq ?_
      rw [Real.rpow_neg (by norm_num)]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']; ring
    have hterm1 : (∑ j : Fin n, z j ^ 2) * (∑ i : Fin n, cL i ^ 2) ≤
        (10 : ℝ) ^ 10 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
          η ^ (2 - 4 / p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      have hY_div_τ : Y ^ 2 / τ ^ 2 ≤ 9000000 * η ^ (-(4 / p)) := by
        rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
        have hmul := mul_le_mul_of_nonneg_left hτ2_ge
          (show 0 ≤ 9000000 * η ^ (-(4 / p)) by positivity)
        have hcancel : η ^ (-(4 / p)) * η ^ (4 / p) = 1 := by
          rw [← Real.rpow_add hη0]; simp
        have heq : 9000000 * η ^ (-(4 / p)) * ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) =
          Y ^ 2 := by
          calc _ = (η ^ (-(4 / p)) * η ^ (4 / p)) * Y ^ 2 := by ring
            _ = Y ^ 2 := by rw [hcancel, one_mul]
        linarith only [hmul, heq]
      have hcp2 : (rampConst p ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * p) := by
        have h1 : ((2 : ℝ) ^ (-p)) ^ 2 ≤ rampConst p ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcp_bounds.1 2
        have h2 := inv_anti₀ (by positivity) h1
        refine h2.trans_eq ?_
        rw [Real.rpow_neg (by norm_num), inv_pow, inv_inv, h2_2p_eq, sq]
      calc (∑ j : Fin n, z j ^ 2) * (∑ i : Fin n, cL i ^ 2)
          ≤ (40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2) *
              (160 * (2 : ℝ) ^ p * T / (rampConst p ^ 2 * τ ^ 2) * F) :=
            mul_le_mul hsum_z2 hsum_cL2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = 6400 * (2 : ℝ) ^ p * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) *
              (Y ^ 2 / τ ^ 2) * (rampConst p ^ 2)⁻¹ * T * F := by ring
        _ ≤ 6400 * (2 : ℝ) ^ p * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) *
              (9000000 * η ^ (-(4 / p))) * (2 : ℝ) ^ (2 * p) *
              ((1 / 5000 : ℝ) * (2 : ℝ) ^ (-p) * η ^ 2 * F) * F := by
            refine mul_le_mul_of_nonneg_right ?_ hF_pos.le
            refine mul_le_mul ?_ hT_ub hT_pos.le (by positivity)
            refine mul_le_mul ?_ hcp2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hY_div_τ (by positivity)
        _ = 11520000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
              η ^ (2 - 4 / p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
            have h2p_cancel : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
              rw [← Real.rpow_add (by norm_num)]; simp
            have hη_exp : η ^ (-(4 / p)) * η ^ 2 = η ^ (2 - 4 / p) := by
              rw [show η ^ 2 = η ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hη0]; congr 1; ring
            calc _ = 11520000 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) * (2 : ℝ) ^ (2 * p) *
                  (p / (p - 2)) * (η ^ (-(4 / p)) * η ^ 2) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
                  ring
              _ = _ := by rw [h2p_cancel, mul_one, hη_exp]
        _ ≤ (10 : ℝ) ^ 10 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
              η ^ (2 - 4 / p) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
            have hnn : 0 ≤ (2 : ℝ) ^ (2 * p) * (p / (p - 2)) * η ^ (2 - 4 / p) *
                (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by positivity
            nlinarith only [hnn]
    have hterm2 : (∑ i : Fin n, |cL i * z i|) ^ 2 ≤ 25600 * (2 : ℝ) ^ (4 * p) * F ^ 2 := by
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_cLz 2
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, show ((2 : ℝ) ^ (2 * p)) ^ 2 = (2 : ℝ) ^ (4 * p) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring]
      ring
    have hη_sub_le1 : η ^ (2 - 4 / p) ≤ 1 := by
      refine Real.rpow_le_one hη0.le hη_le1 ?_
      have : 4 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
      linarith
    have htot_le : (∑ j : Fin n, z j ^ 2) * (∑ i : Fin n, cL i ^ 2) +
        (∑ i : Fin n, |cL i * z i|) ^ 2 ≤
        2 * (10 : ℝ) ^ 10 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
          (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      have h1 : (10 : ℝ) ^ 10 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) * η ^ (2 - 4 / p) *
          (n : ℝ) ^ (1 - 2 / p) * F ^ 2 ≤
          (10 : ℝ) ^ 10 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
        have h2le : (2 : ℝ) ^ (2 * p) ≤ (2 : ℝ) ^ (4 * p) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have ha := mul_le_mul_of_nonneg_right h2le (show 0 ≤ (p / (p - 2)) by positivity)
        have hb1 := mul_le_mul ha hη_sub_le1 (Real.rpow_nonneg hη0.le _) (by positivity)
        have hc := mul_le_mul_of_nonneg_right hb1
          (show 0 ≤ (n : ℝ) ^ (1 - 2 / p) * F ^ 2 by positivity)
        nlinarith only [hc]
      have h2 : 25600 * (2 : ℝ) ^ (4 * p) * F ^ 2 ≤
          (10 : ℝ) ^ 10 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
        have hprod : (1 : ℝ) ≤ (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) := by
          nlinarith only [hp_div_ge1, hn_pow_ge1]
        have hc := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * p))) (sq_nonneg F)
        rw [mul_one, ← mul_assoc] at hc
        have hnn : 0 ≤ (2 : ℝ) ^ (4 * p) * F ^ 2 := by positivity
        linarith only [hc, hnn]
      linarith only [hterm1, hterm2, h1, h2]
    refine htot_le.trans ?_
    have hb_big : 8 * (10 : ℝ) ^ 13 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
        η ^ (-(2 : ℝ)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
      refine le_trans ?_ hη_neg2
      have hp2 : (4 : ℝ) ≤ p ^ 2 := by nlinarith only [hp]
      have hcoeff : 8 * (10 : ℝ) ^ 13 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) ≤
          (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
        have hnn : 0 ≤ (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by positivity
        nlinarith only [hp2, hnn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hη0.le _))
        (Real.rpow_nonneg hn_pos.le _)
    have hη2_eq : η ^ (-(2 : ℝ)) * η ^ 2 = 1 := by
      rw [show η ^ 2 = η ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hη0]; simp
    have hmul := mul_le_mul_of_nonneg_right hb_big
      (show 0 ≤ (1 / 40 : ℝ) * ((η / 10) * F) ^ 2 by positivity)
    have heq : 8 * (10 : ℝ) ^ 13 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) * η ^ (-(2 : ℝ)) *
        (n : ℝ) ^ (1 - 2 / p) * ((1 / 40 : ℝ) * ((η / 10) * F) ^ 2) =
        2 * (10 : ℝ) ^ 10 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
          (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by
      calc _ = 2 * (10 : ℝ) ^ 10 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
            (η ^ (-(2 : ℝ)) * η ^ 2) * (n : ℝ) ^ (1 - 2 / p) * F ^ 2 := by ring
        _ = _ := by rw [hη2_eq, mul_one]
    linarith only [hmul, heq]
  have hmarkov : ((η / 10) * F) ^ 2 *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ)) ≤
      ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
        ∑ row : Fin n → Fin b × Bool,
          (∑ i : Fin n, cL i * (countSketchRowEst row z i - z i)) ^ 2 := by
    rw [show ((η / 10) * F) ^ 2 *
        (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ)) =
        ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * ∑ _r ∈ BadL1, ((η / 10) * F) ^ 2 by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ _r ∈ BadL1, ((η / 10) * F) ^ 2
        ≤ ∑ r ∈ BadL1, (∑ i : Fin n, cL i * (countSketchRowEst r z i - z i)) ^ 2 := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          conv_rhs => rw [← sq_abs]
          exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hr).2.le 2
      _ ≤ ∑ r : Fin n → Fin b × Bool,
            (∑ i : Fin n, cL i * (countSketchRowEst r z i - z i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have h40 : ((η / 10) * F) ^ 2 *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ)) ≤
      ((η / 10) * F) ^ 2 * (1 / 40) := by
    linarith only [hmarkov.trans hvar_le]
  exact le_of_mul_le_mul_left h40 (by positivity)

/-- Step 6b: Light second-order Taylor remainder `Z_L2` exceeds `(η / 10) * F` w.p. `≤ 1 / 40`. -/
private lemma fpFine_lightRow_L2_bad_le {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p η Ftilde : ℝ} (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    {y z : Fin n → ℝ} (hF_pos : 0 < lpNormPow p y)
    (hFtilde_lo : lpNormPow p y / 8 ≤ Ftilde)
    (hτ2_ge : (1 / 9000000 : ℝ) * η ^ (4 / p) * lpNorm p y ^ 2 ≤
      ((fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)) ^ 2)
    (A_act : Finset (Fin n))
    (hz_norm : lpNormPow 2 z ≤
      40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * lpNorm p y ^ 2)
    (hAct_card : (A_act.card : ℝ) ≤
      40 * (2 : ℝ) ^ p * lpNormPow p y / (fpThreshConst p * η ^ 2 * Ftilde)) :
    let T := fpThreshConst p * η ^ 2 * Ftilde
    let τ := T ^ (1 / p)
    ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun sLRow : Fin n → Fin b × Bool ↦
        (η / 10) * lpNormPow p y <
          (6 * T / (rampConst p * τ ^ 2)) *
            ∑ i ∈ A_act, (countSketchRowEst sLRow z i - z i) ^ 2)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 40 := by
  classical
  intro T τ
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  obtain ⟨hp0, hpm2, hn_pos, hb_pos, hη_le1⟩ := fpFine_param_pos hn hb hp hη1
  let F := lpNormPow p y
  let Y := lpNorm p y
  have hFtilde_pos : 0 < Ftilde := by linarith
  have hT_pos : 0 < T := mul_pos (mul_pos (fpThreshConst_pos p) (sq_pos_of_pos hη0)) hFtilde_pos
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hcp_bounds := rampConst_bounds hp
  have hcp_pos : 0 < rampConst p := lt_of_lt_of_le (by positivity) hcp_bounds.1
  have h2_2p_eq : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hη_neg14 : (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
      η ^ (-(1 + 4 / p)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
    refine le_trans ?_ hb_ge
    rw [fpFineBucketMin_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_optimal_exponent hp hη0 hη_le1).2 (by positivity))
      (by positivity)
  let BadL2 := Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < (6 * T / (rampConst p * τ ^ 2)) *
      ∑ i ∈ A_act, (countSketchRowEst sLRow z i - z i) ^ 2
  change ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ) ≤ 1 / 40
  have hcard_row : (Fintype.card (Fin n → Fin b × Bool) : ℝ) = (b : ℝ) ^ n * (2 : ℝ) ^ n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_pow]
  have hsum_z2 : ∑ j : Fin n, z j ^ 2 ≤ 40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
    have h2 : ∑ j : Fin n, z j ^ 2 = lpNormPow 2 z := by
      rw [lpNormPow_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rwa [h2]
  have havg : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ∑ row : Fin n → Fin b × Bool, (6 * T / (rampConst p * τ ^ 2)) *
        ∑ i ∈ A_act, (countSketchRowEst row z i - z i) ^ 2 ≤
      (1 / 40) * ((η / 10) * F) := by
    rw [hcard_row, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (6 * T / (rampConst p * τ ^ 2)),
      mul_assoc, Finset.sum_comm, Finset.mul_sum]
    have hcoord : ∀ i ∈ A_act,
        ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
          ∑ row : Fin n → Fin b × Bool, (countSketchRowEst row z i - z i) ^ 2 ≤
        (2 / (b : ℝ)) * (40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2) := fun i _ ↦
      (single_row_coord_sq_avg hb z i).trans (mul_le_mul_of_nonneg_left hsum_z2 (by positivity))
    calc (6 * T / (rampConst p * τ ^ 2)) * ∑ i ∈ A_act,
            ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
              ∑ row : Fin n → Fin b × Bool, (countSketchRowEst row z i - z i) ^ 2
        ≤ (6 * T / (rampConst p * τ ^ 2)) * ∑ _i ∈ A_act,
            (2 / (b : ℝ)) * (40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcoord) (by positivity)
      _ = (6 * T / (rampConst p * τ ^ 2)) * (A_act.card : ℝ) *
            (80 / (b : ℝ) * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (6 * T / (rampConst p * τ ^ 2)) * (40 * (2 : ℝ) ^ p * F / T) *
            (80 / (b : ℝ) * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAct_card (by positivity)) (by positivity)
      _ = 19200 * (2 : ℝ) ^ p * (rampConst p)⁻¹ * (p / (p - 2)) *
            (n : ℝ) ^ (1 - 2 / p) * (Y ^ 2 / τ ^ 2) * (b : ℝ)⁻¹ * F := by
          field_simp [hT_pos.ne', hcp_pos.ne', hτ_pos.ne', hb_pos.ne']; ring
      _ ≤ (1 / 40) * ((η / 10) * F) := by
          have hcp_inv : (rampConst p)⁻¹ ≤ (2 : ℝ) ^ p := by
            have h1 := inv_anti₀ (by positivity) hcp_bounds.1
            rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv] at h1
          have hY_div_τ : Y ^ 2 / τ ^ 2 ≤ 9000000 * η ^ (-(4 / p)) := by
            rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
            have hmul := mul_le_mul_of_nonneg_left hτ2_ge
              (show 0 ≤ 9000000 * η ^ (-(4 / p)) by positivity)
            have hcancel : η ^ (-(4 / p)) * η ^ (4 / p) = 1 := by
              rw [← Real.rpow_add hη0]; simp
            have heq : 9000000 * η ^ (-(4 / p)) *
                ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) = Y ^ 2 := by
              calc _ = (η ^ (-(4 / p)) * η ^ (4 / p)) * Y ^ 2 := by ring
                _ = Y ^ 2 := by rw [hcancel, one_mul]
            linarith only [hmul, heq]
          have hstep : 19200 * (2 : ℝ) ^ p * (rampConst p)⁻¹ * (p / (p - 2)) *
              (n : ℝ) ^ (1 - 2 / p) * (Y ^ 2 / τ ^ 2) ≤
              19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) := by
            have h1 := mul_le_mul hcp_inv hY_div_τ (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1
              (show 0 ≤ 19200 * (2 : ℝ) ^ p * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) by positivity)
            calc 19200 * (2 : ℝ) ^ p * (rampConst p)⁻¹ * (p / (p - 2)) *
                  (n : ℝ) ^ (1 - 2 / p) * (Y ^ 2 / τ ^ 2)
                = 19200 * (2 : ℝ) ^ p * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) *
                    ((rampConst p)⁻¹ * (Y ^ 2 / τ ^ 2)) := by ring
              _ ≤ 19200 * (2 : ℝ) ^ p * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) *
                    ((2 : ℝ) ^ p * (9000000 * η ^ (-(4 / p)))) := h2
              _ = 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                    η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) := by rw [h2_2p_eq]; ring
          have hbound : 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
              η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) * (b : ℝ)⁻¹ ≤ η / 400 := by
            rw [mul_inv_le_iff₀ hb_pos]
            have hb_big : 400 * 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                η ^ (-(1 + 4 / p)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
              refine le_trans ?_ hη_neg14
              have hp2 : (4 : ℝ) ≤ p ^ 2 := by nlinarith only [hp]
              have h2le : (2 : ℝ) ^ (2 * p) ≤ (2 : ℝ) ^ (4 * p) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              have hcoeff : 400 * 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) ≤
                  (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
                have h1 := mul_le_mul_of_nonneg_right h2le (show 0 ≤ p / (p - 2) by positivity)
                have hnn : 0 ≤ (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by positivity
                nlinarith only [hp2, h1, hnn]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hη0.le _))
                (Real.rpow_nonneg hn_pos.le _)
            have hη_exp : η ^ (-(1 + 4 / p)) * η = η ^ (-(4 / p)) := by
              calc η ^ (-(1 + 4 / p)) * η = η ^ (-(1 + 4 / p)) * η ^ (1 : ℝ) := by
                    rw [Real.rpow_one]
                _ = η ^ (-(1 + 4 / p) + 1) := (Real.rpow_add hη0 _ _).symm
                _ = η ^ (-(4 / p)) := by congr 1; ring
            have hmul := mul_le_mul_of_nonneg_right hb_big (show 0 ≤ η / 400 by positivity)
            have heq : 400 * 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                η ^ (-(1 + 4 / p)) * (n : ℝ) ^ (1 - 2 / p) * (η / 400) =
                19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                  η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) := by
              calc _ = 19200 * 9000000 * (2 : ℝ) ^ (2 * p) * (p / (p - 2)) *
                    (η ^ (-(1 + 4 / p)) * η) * (n : ℝ) ^ (1 - 2 / p) := by ring
                _ = _ := by rw [hη_exp]
            linarith only [hmul, heq]
          have hstep2 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ (b : ℝ)⁻¹)
          have hstep3 := mul_le_mul_of_nonneg_right (hstep2.trans hbound) hF_pos.le
          linarith only [hstep3]
  have hmarkov : ((η / 10) * F) *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ)) ≤
      ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
        ∑ row : Fin n → Fin b × Bool, (6 * T / (rampConst p * τ ^ 2)) *
          ∑ i ∈ A_act, (countSketchRowEst row z i - z i) ^ 2 := by
    rw [show ((η / 10) * F) *
        (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ)) =
        ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * ∑ _r ∈ BadL2, ((η / 10) * F) by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ _r ∈ BadL2, ((η / 10) * F)
        ≤ ∑ r ∈ BadL2, (6 * T / (rampConst p * τ ^ 2)) *
            ∑ i ∈ A_act, (countSketchRowEst r z i - z i) ^ 2 :=
          Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ r : Fin n → Fin b × Bool, (6 * T / (rampConst p * τ ^ 2)) *
            ∑ i ∈ A_act, (countSketchRowEst r z i - z i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
  have h40 : ((η / 10) * F) *
      (((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ)) ≤
      ((η / 10) * F) * (1 / 40) := by linarith only [hmarkov.trans havg]
  exact le_of_mul_le_mul_left h40 (by positivity)

/-- Step 6c: Deterministic error assembly showing that whenever all good events hold,
`fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ∈ [(1 - η) * F, (1 + η) * F]`. -/
private lemma fpFine_good_trial_ok {n ℓ₀ b₀ ℓ b : ℕ} (hn : 1 ≤ n) {p η : ℝ}
    (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (y : Fin n → ℝ) (hF_pos : 0 < lpNormPow p y)
    (seed : FpTrialSeed ℓ₀ b₀ ℓ b n)
    (hFtilde_lo : lpNormPow p y / 8 ≤
      coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y))
    (hFtilde_hi : coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y) ≤
      40 * lpNormPow p y)
    (hHeavyTaylor :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let τ := (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      |∑ i ∈ Hhat, (|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) -
        ∑ i ∈ Hhat, |y i| ^ p| ≤ (η / 10) * lpNormPow p y)
    (hLight_le :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let τ := (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      ∀ i ∉ Hhat, |y i| ≤ τ)
    (hZH_le :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let τ := (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      |∑ i : Fin n, (if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0) *
        (countSketchRowEst seed.hRow y i - y i)| ≤ (η / 10) * lpNormPow p y)
    (hVar_ok :
      let M := 2 * n
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let T := fpThreshConst p * η ^ 2 * Ftilde
      let τ := T ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      let g_ramp : Fin n → Fin M → ℝ := fun i j ↦
        (T / rampConst p) * rampPhi (|y i| / (τ * (gridPt M j) ^ (1 / p)))
      let μ_ramp : Fin n → ℝ := fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g_ramp i j
      |∑ i ∈ Hhatᶜ, (g_ramp i (seed.grid i) - μ_ramp i)| ≤ (η / 10) * lpNormPow p y)
    (hztilde_err :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let τ := (fpThreshConst p * η ^ 2 * Ftilde) ^ (1 / p)
      let z := gridScaleVec p seed.grid y
      ∀ i : Fin n, |countSketchVecEst seed.lMed z i - z i| ≤ τ / 10)
    (hL1 :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let T := fpThreshConst p * η ^ 2 * Ftilde
      let τ := T ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      let z := gridScaleVec p seed.grid y
      |∑ i : Fin n, (if i ∈ Hhatᶜ then (T / rampConst p) * (rampPhiDeriv (z i / τ) / τ) else 0) *
        (countSketchRowEst seed.lRow z i - z i)| ≤ (η / 10) * lpNormPow p y)
    (hL2 :
      let Ftilde := coarseFpDecode p seed.coarse (coarseFpMatrix p seed.coarse *ᵥ y)
      let T := fpThreshConst p * η ^ 2 * Ftilde
      let τ := T ^ (1 / p)
      let ytilde := countSketchVecEst seed.hMed y
      let Hhat := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
      let z := gridScaleVec p seed.grid y
      let A_act := Hhatᶜ.filter fun i : Fin n ↦ τ / 2 ≤ |z i|
      (6 * T / (rampConst p * τ ^ 2)) *
        ∑ i ∈ A_act, (countSketchRowEst seed.lRow z i - z i) ^ 2 ≤ (η / 10) * lpNormPow p y) :
    (1 - η) * lpNormPow p y ≤ fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ∧
      fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ≤ (1 + η) * lpNormPow p y := by
  rcases seed with ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
  dsimp only at hFtilde_lo hFtilde_hi hHeavyTaylor hLight_le hZH_le hVar_ok hztilde_err hL1 hL2
  have hp0 : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := 2 * n
  have hM : 1 ≤ M := by dsimp [M]; omega
  let F := lpNormPow p y
  let Ftilde := coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y)
  have hFtilde_pos : 0 < Ftilde := by linarith
  let T := fpThreshConst p * η ^ 2 * Ftilde
  have hT_pos : 0 < T := mul_pos (mul_pos (fpThreshConst_pos p) (sq_pos_of_pos hη0)) hFtilde_pos
  let τ := T ^ (1 / p)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hτp : τ ^ p = T := by
    dsimp [τ]; rw [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcp_bounds := rampConst_bounds hp
  have hcp_pos : 0 < rampConst p := lt_of_lt_of_le (by positivity) hcp_bounds.1
  let ytilde := countSketchVecEst sHMed y
  let Hhat : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
  let z := gridScaleVec p u y
  let ztilde := countSketchVecEst sLMed z
  let A_act : Finset (Fin n) := Hhatᶜ.filter fun i : Fin n ↦ τ / 2 ≤ |z i|
  let Sact : Finset (Fin n) := Hhatᶜ.filter fun i : Fin n ↦ (3 / 4 : ℝ) * τ ≤ |ztilde i|
  let g_ramp : Fin n → Fin M → ℝ := fun i j ↦
    (T / rampConst p) * rampPhi (|y i| / (τ * (gridPt M j) ^ (1 / p)))
  let μ_ramp : Fin n → ℝ := fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g_ramp i j
  let cH : Fin n → ℝ := fun i ↦ if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0
  let cL : Fin n → ℝ := fun i ↦
    if i ∈ Hhatᶜ then (T / rampConst p) * (rampPhiDeriv (z i / τ) / τ) else 0
  have hSact_sub : Sact ⊆ A_act := by
    intro i hi
    have h1 := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
    have h3 := abs_sub_abs_le_abs_sub (ztilde i) (z i)
    linarith only [h1.2, hztilde_err i, h3, hτ_pos]
  have hge_τ_in_Sact : ∀ i ∈ Hhatᶜ, τ ≤ |z i| → i ∈ Sact := by
    intro i hi hzi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    have h3 := abs_sub_abs_le_abs_sub (z i) (ztilde i)
    rw [abs_sub_comm] at h3
    linarith only [hzi, hztilde_err i, h3, hτ_pos]
  have hdec_eq : fpTrialDecode p η ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
        (fpTrialMatrix p ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩ *ᵥ y) =
      (∑ i ∈ Hhat, (|ytilde i| ^ p +
          p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i))) +
      (T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) := by
    rw [fpTrialDecode_mulVec_of_pos ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩ y hFtilde_pos]
    dsimp only
    congr 1
    · rw [← Finset.sum_filter]
    · congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr
        (by ext i; simp [Sact, Hhat, τ, T, Ftilde, ytilde, z, ztilde, one_div]) fun i _ ↦ rfl
  have hFH_err : |∑ i ∈ Hhat, (|ytilde i| ^ p +
        p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i)) -
      ∑ i ∈ Hhat, |y i| ^ p| ≤ (2 * η / 10) * F := by
    have hsplit : ∑ i ∈ Hhat, (|ytilde i| ^ p +
          p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i)) -
        ∑ i ∈ Hhat, |y i| ^ p =
        (∑ i ∈ Hhat, (|ytilde i| ^ p +
            p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i)) - ∑ i ∈ Hhat, |y i| ^ p) +
        ∑ i : Fin n, cH i * (countSketchRowEst sHRow y i - y i) := by
      have hcH_sum : ∑ i : Fin n, cH i * (countSketchRowEst sHRow y i - y i) =
          ∑ i ∈ Hhat, p * |ytilde i| ^ (p - 2) * ytilde i *
            (countSketchRowEst sHRow y i - y i) := by
        rw [← Finset.sum_subset (Finset.subset_univ Hhat)
          (fun i _ hi ↦ by simp [cH, hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [cH, hi]
      have hstep : ∑ i ∈ Hhat, p * |ytilde i| ^ (p - 2) * ytilde i *
            (countSketchRowEst sHRow y i - y i) =
          ∑ i ∈ Hhat, ((|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i *
            (countSketchRowEst sHRow y i - ytilde i)) -
            (|ytilde i| ^ p + p * |ytilde i| ^ (p - 2) * ytilde i * (y i - ytilde i))) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcH_sum, hstep, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hHeavyTaylor, hZH_le])
  have hFL_err : |(T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
      ∑ i ∈ Hhatᶜ, |y i| ^ p| ≤ (4 * η / 10) * F := by
    have hTaylorL : |(T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
        (∑ i ∈ Hhatᶜ, g_ramp i (u i) +
          ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i))| ≤ (η / 10) * F := by
      have hg_eq : ∑ i ∈ Hhatᶜ, g_ramp i (u i) =
          (T / rampConst p) * ∑ i ∈ Sact, rampPhi (z i / τ) := by
        have h1 : ∀ i ∈ Hhatᶜ, g_ramp i (u i) = (T / rampConst p) * rampPhi (z i / τ) := by
          intro i _
          have hg := gridPt_pos hM (u i)
          have hr_abs : rampPhi |z i / τ| = rampPhi (z i / τ) :=
            le_antisymm (rampPhi_mono_abs (by rw [abs_abs])) (rampPhi_mono_abs (by rw [abs_abs]))
          rw [← hr_abs]
          dsimp only [g_ramp, z]; rw [gridScaleVec_apply]
          congr 2
          rw [abs_div, abs_of_pos hτ_pos, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hg _), Real.rpow_neg hg.le, ← div_eq_mul_inv,
            div_div, mul_comm (gridPt M (u i) ^ (1 / p)) τ]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnotS ↦ ?_
        have hlt : |z i| < τ := by
          by_contra hge; push Not at hge
          exact hnotS (hge_τ_in_Sact i hi hge)
        refine rampPhi_eq_zero_of_abs_le_one ?_
        rw [abs_div, abs_of_pos hτ_pos, div_le_one hτ_pos]; exact hlt.le
      have hcL_eq : ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i) =
          (T / rampConst p) * ∑ i ∈ Sact,
            rampPhiDeriv (z i / τ) * ((countSketchRowEst sLRow z i - z i) / τ) := by
        have h1 : ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i) =
            ∑ i ∈ Hhatᶜ, (T / rampConst p) *
              (rampPhiDeriv (z i / τ) * ((countSketchRowEst sLRow z i - z i) / τ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ Hhatᶜ)
            (fun i _ hi ↦ by simp only [cL, hi, ↓reduceIte, zero_mul])]
          exact Finset.sum_congr rfl fun i hi ↦ by simp only [cL, hi, ↓reduceIte]; ring
        rw [h1, ← Finset.mul_sum]
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnotS ↦ ?_
        have hlt : |z i| < τ := by
          by_contra hge; push Not at hge
          exact hnotS (hge_τ_in_Sact i hi hge)
        have hle1 : |z i / τ| ≤ 1 := by
          rw [abs_div, abs_of_pos hτ_pos, div_le_one hτ_pos]; exact hlt.le
        rw [rampPhiDeriv_eq_zero_of_abs_le_one hle1, zero_mul]
      rw [hg_eq, hcL_eq, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      have hterm : ∀ i ∈ Sact,
          |rampPhi (countSketchRowEst sLRow z i / τ) -
            (rampPhi (z i / τ) +
              rampPhiDeriv (z i / τ) * ((countSketchRowEst sLRow z i - z i) / τ))| ≤
          6 * ((countSketchRowEst sLRow z i - z i) / τ) ^ 2 := by
        intro i _
        have harg : countSketchRowEst sLRow z i / τ =
            z i / τ + (countSketchRowEst sLRow z i - z i) / τ := by ring
        rw [harg, ← sub_sub]
        exact abs_rampPhi_add_sub_le _ _
      calc (T / rampConst p) * ∑ i ∈ Sact, _
          ≤ (T / rampConst p) * ∑ i ∈ Sact,
              6 * ((countSketchRowEst sLRow z i - z i) / τ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (6 * T / (rampConst p * τ ^ 2)) *
              ∑ i ∈ Sact, (countSketchRowEst sLRow z i - z i) ^ 2 := by
            simp_rw [div_pow, show ∀ a : ℝ, 6 * (a / τ ^ 2) = (6 / τ ^ 2) * a by intro a; ring,
              ← Finset.mul_sum]; ring
        _ ≤ (6 * T / (rampConst p * τ ^ 2)) *
              ∑ i ∈ A_act, (countSketchRowEst sLRow z i - z i) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hSact_sub fun _ _ _ ↦ sq_nonneg _)
              (by positivity)
        _ ≤ (η / 10) * F := hL2
    have hBiasL : |∑ i ∈ Hhatᶜ, μ_ramp i - ∑ i ∈ Hhatᶜ, |y i| ^ p| ≤ (η / 10) * F := by
      have hlo : ∑ i ∈ Hhatᶜ, |y i| ^ p - (n : ℝ) * (T / rampConst p) * (M : ℝ)⁻¹ ≤
          ∑ i ∈ Hhatᶜ, μ_ramp i := by
        have hcoord : ∀ i ∈ Hhatᶜ, |y i| ^ p - (T / rampConst p) * (M : ℝ)⁻¹ ≤ μ_ramp i := by
          intro i hi
          have hgr := (gridAvg_rampPhi_bounds hM hp (abs_nonneg (y i)) hτ_pos
            (hLight_le i (Finset.mem_compl.mp hi))).1
          have hmul := mul_le_mul_of_nonneg_left hgr (show 0 ≤ T / rampConst p by positivity)
          have hlhs : T / rampConst p * ((|y i| / τ) ^ p * rampConst p - (M : ℝ)⁻¹) =
              |y i| ^ p - (T / rampConst p) * (M : ℝ)⁻¹ := by
            rw [Real.div_rpow (abs_nonneg _) hτ_pos.le, hτp]
            field_simp [hT_pos.ne', hcp_pos.ne']
          have hrhs : T / rampConst p * ((M : ℝ)⁻¹ * ∑ j : Fin M,
              rampPhi (|y i| / (τ * gridPt M j ^ (1 / p)))) = μ_ramp i := by
            dsimp [μ_ramp, g_ramp]; rw [← Finset.mul_sum]; ring
          linarith only [hmul, hlhs, hrhs]
        have hsum := Finset.sum_le_sum hcoord
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard_le : (Hhatᶜ.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ Hhatᶜ).trans_eq (Fintype.card_fin n)
        have hsub_le := mul_le_mul_of_nonneg_right hcard_le
          (show 0 ≤ T / rampConst p * (M : ℝ)⁻¹ by positivity)
        linarith only [hsum, hsub_le]
      have hhi : ∑ i ∈ Hhatᶜ, μ_ramp i ≤ ∑ i ∈ Hhatᶜ, |y i| ^ p := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hgr := (gridAvg_rampPhi_bounds hM hp (abs_nonneg (y i)) hτ_pos
          (hLight_le i (Finset.mem_compl.mp hi))).2
        have hmul := mul_le_mul_of_nonneg_left hgr (show 0 ≤ T / rampConst p by positivity)
        have hlhs : T / rampConst p * ((M : ℝ)⁻¹ * ∑ j : Fin M,
            rampPhi (|y i| / (τ * gridPt M j ^ (1 / p)))) = μ_ramp i := by
          dsimp [μ_ramp, g_ramp]; rw [← Finset.mul_sum]; ring
        have hrhs : T / rampConst p * ((|y i| / τ) ^ p * rampConst p) = |y i| ^ p := by
          rw [Real.div_rpow (abs_nonneg _) hτ_pos.le, hτp]
          field_simp [hT_pos.ne', hcp_pos.ne']
        linarith only [hmul, hlhs, hrhs]
      have hbias_small : (n : ℝ) * (T / rampConst p) * (M : ℝ)⁻¹ ≤ (η / 10) * F := by
        have hT_ub : T / rampConst p ≤ (1 / 5000 : ℝ) * η ^ 2 * F := by
          dsimp only [T]; rw [fpThreshConst_eq]
          have h1 := mul_le_mul_of_nonneg_left hFtilde_hi
            (show 0 ≤ 1 / (200000 * (2 : ℝ) ^ p) * η ^ 2 by positivity)
          have h2 := div_le_div₀ (by positivity) h1 (by positivity) hcp_bounds.1
          refine h2.trans_eq ?_
          rw [Real.rpow_neg (by norm_num), div_inv_eq_mul]
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']; ring
        have hM2n : (n : ℝ) * (M : ℝ)⁻¹ = 1 / 2 := by
          dsimp [M]; push_cast; field_simp [hn_pos.ne']
        have hmul : (n : ℝ) * (T / rampConst p) * (M : ℝ)⁻¹ ≤
            (1 / 2) * ((1 / 5000 : ℝ) * η ^ 2 * F) := by
          rw [show (n : ℝ) * (T / rampConst p) * (M : ℝ)⁻¹ =
              ((n : ℝ) * (M : ℝ)⁻¹) * (T / rampConst p) by ring, hM2n]
          exact mul_le_mul_of_nonneg_left hT_ub (by norm_num)
        have hη2_le : η ^ 2 ≤ η := by nlinarith only [hη0, hη1]
        nlinarith only [hmul, hη2_le, hF_pos]
      rw [abs_le]; constructor <;> linarith only [hlo, hhi, hbias_small]
    have hdecomp : (T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
        ∑ i ∈ Hhatᶜ, |y i| ^ p =
        ((T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
          (∑ i ∈ Hhatᶜ, g_ramp i (u i) +
            ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i))) +
        ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i) +
        ∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i) +
        (∑ i ∈ Hhatᶜ, μ_ramp i - ∑ i ∈ Hhatᶜ, |y i| ^ p) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    set a1 := (T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
      (∑ i ∈ Hhatᶜ, g_ramp i (u i) +
        ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i))
    set a2 := ∑ i : Fin n, cL i * (countSketchRowEst sLRow z i - z i)
    set a3 := ∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)
    set a4 := ∑ i ∈ Hhatᶜ, μ_ramp i - ∑ i ∈ Hhatᶜ, |y i| ^ p
    have htri1 := abs_add_le (a1 + a2 + a3) a4
    have htri2 := abs_add_le (a1 + a2) a3
    have htri3 := abs_add_le a1 a2
    linarith only [htri1, htri2, htri3, hTaylorL, hL1, hVar_ok, hBiasL]
  rw [hdec_eq]
  have hF_split : ∑ i ∈ Hhat, |y i| ^ p + ∑ i ∈ Hhatᶜ, |y i| ^ p = F :=
    Finset.sum_add_sum_compl Hhat (fun i ↦ |y i| ^ p)
  have htot : |((∑ i ∈ Hhat, (|ytilde i| ^ p +
        p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i))) +
      (T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ)) - F| ≤
      η * F := by
    rw [show ((∑ i ∈ Hhat, (|ytilde i| ^ p +
          p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i))) +
        (T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ)) - F =
        ((∑ i ∈ Hhat, (|ytilde i| ^ p +
          p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i))) -
          ∑ i ∈ Hhat, |y i| ^ p) +
        ((T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
          ∑ i ∈ Hhatᶜ, |y i| ^ p) by linarith only [hF_split]]
    have htri := abs_add_le
      ((∑ i ∈ Hhat, (|ytilde i| ^ p +
          p * |ytilde i| ^ (p - 2) * ytilde i * (countSketchRowEst sHRow y i - ytilde i))) -
        ∑ i ∈ Hhat, |y i| ^ p)
      ((T / rampConst p) * ∑ i ∈ Sact, rampPhi (countSketchRowEst sLRow z i / τ) -
        ∑ i ∈ Hhatᶜ, |y i| ^ p)
    have hηF_nn : 0 ≤ η * F := by positivity
    linarith only [htri, hFH_err, hFL_err, hηF_nn]
  rw [abs_le] at htot
  constructor <;> linarith only [htot.1, htot.2]

/-! ### Single-Trial Failure Bound (`≤ 1 / 4`) -/

/-- Single-trial fine `(1 ± η)`-`F_p` failure probability is at most `1 / 4`. -/
theorem fpTrial_fail_le {n ℓ₀ b₀ ℓ b : ℕ} (hn : 1 ≤ n) (hb₀ : 1 ≤ b₀) (hb : 1 ≤ b)
    {p η : ℝ} (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hb₀_ge : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b₀ : ℝ))
    (hℓ₀_ge : 16 * Real.log (20 * (n : ℝ)) ≤ (ℓ₀ : ℝ))
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    (hℓ_ge : 16 * Real.log (40 * (n : ℝ)) ≤ (ℓ : ℝ))
    (y : Fin n → ℝ) :
    ((Fintype.card (FpTrialSeed ℓ₀ b₀ ℓ b n) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun seed : FpTrialSeed ℓ₀ b₀ ℓ b n ↦
        ¬ ((1 - η) * lpNormPow p y ≤ fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ∧
           fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ≤ (1 + η) * lpNormPow p y))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 4 := by
  classical
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  obtain ⟨hp0, hpm2, hn_pos, hb_pos, hη_le1⟩ := fpFine_param_pos hn hb hp hη1
  let F := lpNormPow p y
  by_cases hF0 : F = 0
  · have hy0 : y = 0 := by
      funext i
      have hsum0 : ∑ j : Fin n, |y j| ^ p = 0 := hF0
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Real.rpow_nonneg (abs_nonneg (y j)) p).mp hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hi0)
    have hemp : (Finset.univ.filter fun seed : FpTrialSeed ℓ₀ b₀ ℓ b n ↦
        ¬ ((1 - η) * F ≤ fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ∧
           fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ≤ (1 + η) * F)) = ∅ := by
      ext ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not, hF0, mul_zero, hy0, Matrix.mulVec_zero]
      have hdec0 : fpTrialDecode p η ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩ 0 = 0 := by
        refine fpTrialDecode_zero_of_coarse_zero ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩ ?_
        have hℓ0_pos : 0 < ℓ₀ := by
          have hlog : 1 ≤ Real.log (20 * (n : ℝ)) := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log (20 * (n : ℝ)) :=
                Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
          have : (1 : ℝ) ≤ ℓ₀ := by linarith
          exact_mod_cast this
        have : Nonempty (Fin ℓ₀) := ⟨⟨0, hℓ0_pos⟩⟩
        have hn0 : 0 < n := by omega
        have htr : ∀ r : Fin 48,
            coarseTrialDecode p (sCoarse r) (fun _ ↦ 0) = 0 := fun r ↦ by
          rw [coarseTrialDecode_eq]
          simp only [hn0, ↓reduceDIte]
          have hz : ∀ i : Fin n,
              |countSketchDecodeVec (sCoarse r).2 (fun _ ↦ 0) i| = 0 := fun i ↦ by
            simp only [countSketchDecodeVec_apply, mul_zero]
            rw [Cslib.median_const 0, abs_zero]
          have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
              (fun i : Fin n ↦ |countSketchDecodeVec (sCoarse r).2 (fun _ ↦ 0) i|) = 0 := by
            apply le_antisymm
            · exact Finset.sup'_le _ _ fun i _ ↦ (hz i).le
            · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (hz ⟨0, hn⟩).ge
          rw [hsup, Real.zero_rpow hp0.ne']
        rw [coarseFpDecode_eq]
        have hfun : (fun r : Fin 48 ↦
            coarseTrialDecode p (sCoarse r) (fun q ↦ (0 : Fin _ → ℝ) (finProdFinEquiv (r, q)))) =
            fun _ ↦ (0 : ℝ) := funext fun r ↦ htr r
        rw [hfun]
        exact Cslib.median_const 0
      rw [hdec0]; exact ⟨le_rfl, le_rfl⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; norm_num
  have hF_pos : 0 < F := lt_of_le_of_ne (lpNormPow_nonneg p y) (Ne.symm hF0)
  let Y := lpNorm p y
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hF_pos _
  have hp_div_ge1 : (1 : ℝ) ≤ p / (p - 2) := by rw [one_le_div hpm2]; linarith
  have hη_neg14 : (10 : ℝ) ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) *
      η ^ (-(1 + 4 / p)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
    refine le_trans ?_ hb_ge
    rw [fpFineBucketMin_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_neg_le_optimal_exponent hp hη0 hη_le1).2 (by positivity))
      (by positivity)
  have hy2_le : lpNormPow 2 y ≤ (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 :=
    lpNormPow_two_le_card_rpow hp y
  -- Step 1: peel `sCoarse` (`prob ≤ 1 / 20`).
  let BadCoarse := Finset.univ.filter fun sCoarse : Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n ↦
    ¬ (F / 8 ≤ coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y) ∧
       coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y) ≤ 40 * F)
  have hBadCoarse : ((Fintype.card (Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n) : ℝ))⁻¹ *
      (BadCoarse.card : ℝ) ≤ 1 / 20 := by
    have h := coarseFp_guarantee (R₀ := 48) hn hb₀ hp (δ := 1 / 20) (by norm_num) hb₀_ge hℓ₀_ge (by
      have hlog20 : Real.log (1 / (1 / 20 : ℝ)) ≤ 3 := by
        rw [show (1 / (1 / 20 : ℝ)) = 20 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
        have he3 : (20 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
            pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h2
          norm_num at h2; linarith
        exact he3
      norm_num; linarith) y
    rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h
    exact h
  -- Transfer `FpTrialSeed` to its 6-tuple via `FpTrialSeed.equivTuple`.
  let eSeed := FpTrialSeed.equivTuple ℓ₀ b₀ ℓ b n
  have hcard_eq : Fintype.card (FpTrialSeed ℓ₀ b₀ ℓ b n) =
      Fintype.card ((Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n) ×
        CountSketchSeed ℓ b n × (Fin n → Fin b × Bool) × (Fin n → Fin (2 * n)) ×
        CountSketchSeed ℓ b n × (Fin n → Fin b × Bool)) :=
    Fintype.card_congr eSeed
  have hfilt_eq : (Finset.univ.filter fun seed : FpTrialSeed ℓ₀ b₀ ℓ b n ↦
        ¬ ((1 - η) * F ≤ fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ∧
           fpTrialDecode p η seed (fpTrialMatrix p seed *ᵥ y) ≤ (1 + η) * F)).card =
      (Finset.univ.filter fun t : (Fin 48 → CoarseTrialSeed (2 * n) ℓ₀ b₀ n) ×
          CountSketchSeed ℓ b n × (Fin n → Fin b × Bool) × (Fin n → Fin (2 * n)) ×
          CountSketchSeed ℓ b n × (Fin n → Fin b × Bool) ↦
        ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (t.1, t.2))
              (fpTrialMatrix p (eSeed.symm (t.1, t.2)) *ᵥ y) ∧
           fpTrialDecode p η (eSeed.symm (t.1, t.2))
              (fpTrialMatrix p (eSeed.symm (t.1, t.2)) *ᵥ y) ≤
             (1 + η) * F)).card := by
    refine Finset.card_bij (fun s _ ↦ eSeed s) ?_ ?_ ?_
    · intro s hs; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp hs).2
    · intro s1 _ s2 _ h; exact eSeed.injective h
    · intro t ht; refine ⟨eSeed.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ht).2⟩, eSeed.apply_symm_apply t⟩
  rw [hcard_eq, hfilt_eq]
  refine (card_prod_filter_le (pB := 1 / 5)
    (P := fun sCoarse rest ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, rest)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, rest)) *ᵥ y) ≤ (1 + η) * F))
    BadCoarse hBadCoarse ?_ (by norm_num)).trans (show (1 / 20 : ℝ) + 1 / 5 ≤ 1 / 4 by norm_num)
  intro sCoarse hsCoarse
  have hFtilde_bounds : F / 8 ≤ coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y) ∧
      coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y) ≤ 40 * F := by
    by_contra hnot; exact hsCoarse (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  let Ftilde := coarseFpDecode p sCoarse (coarseFpMatrix p sCoarse *ᵥ y)
  have hFtilde_pos : 0 < Ftilde := by linarith [hFtilde_bounds.1, hF_pos]
  let T := fpThreshConst p * η ^ 2 * Ftilde
  have hT_pos : 0 < T := mul_pos (mul_pos (fpThreshConst_pos p) (sq_pos_of_pos hη0)) hFtilde_pos
  let τ := T ^ (1 / p)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hτ2_ge : (1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2 ≤ τ ^ 2 := by
    have hτ_ge : (1 / 3000 : ℝ) * η ^ (2 / p) * Y ≤ τ := by
      have hT_ge : (1 / (1600000 * (2 : ℝ) ^ p)) * η ^ 2 * F ≤ T := by
        dsimp only [T]; rw [fpThreshConst_eq]
        have h1 := mul_le_mul_of_nonneg_left hFtilde_bounds.1
          (show 0 ≤ (1 / (200000 * (2 : ℝ) ^ p)) * η ^ 2 by positivity)
        linarith only [h1, show (1 / (200000 * (2 : ℝ) ^ p)) * η ^ 2 * (F / 8) =
          (1 / (1600000 * (2 : ℝ) ^ p)) * η ^ 2 * F by ring]
      have hpow := Real.rpow_le_rpow (by positivity) hT_ge (show 0 ≤ 1 / p by positivity)
      have hη_pow : (η ^ 2) ^ (1 / p) = η ^ (2 / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; congr 1; push_cast; ring
      have hc_pow : (1 / 3000 : ℝ) ≤ (1 / (1600000 * (2 : ℝ) ^ p)) ^ (1 / p) := by
        rw [show (1 : ℝ) / (1600000 * (2 : ℝ) ^ p) = (1600000 : ℝ)⁻¹ * ((2 : ℝ) ^ p)⁻¹ by
            rw [one_div, mul_inv],
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
        have h1 : (1600000 : ℝ) ^ (1 / p) ≤ (1600000 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (one_div_le_one_div_of_le (by norm_num) hp.le)
        have h2 : (1600000 : ℝ) ^ (1 / 2 : ℝ) ≤ 1500 := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : (Real.sqrt 1600000) ^ 2 ≤ (1500 : ℝ) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 1600000]
        have h3 : (1 / 1500 : ℝ) ≤ ((1600000 : ℝ) ^ (1 / p))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (h1.trans h2)
        linarith only [h3]
      have hmul : (1 / 3000 : ℝ) * η ^ (2 / p) * Y ≤
          ((1 / (1600000 * (2 : ℝ) ^ p)) * η ^ 2 * F) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hF_pos.le, Real.mul_rpow (by positivity) (by positivity),
          hη_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg hη0.le _)) hY_pos.le
      exact hmul.trans hpow
    have hsq := mul_self_le_mul_self (by positivity) hτ_ge
    have hη4 : η ^ (2 / p) * η ^ (2 / p) = η ^ (4 / p) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    calc (1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2
        = ((1 / 3000 : ℝ) * η ^ (2 / p) * Y) * ((1 / 3000 : ℝ) * η ^ (2 / p) * Y) := by
          rw [← hη4]; ring
      _ ≤ τ * τ := hsq
      _ = τ ^ 2 := (sq τ).symm
  -- Step 2: peel `sHMed` (`prob ≤ 1 / 40`).
  let δ_y := Real.sqrt 8 * lpNorm 2 (tailVec 0 y) / Real.sqrt (b : ℝ)
  have hδy_sq : δ_y ^ 2 = 8 * lpNormPow 2 y / (b : ℝ) := by
    have htail0 : lpNormPow 2 (tailVec 0 y) = lpNormPow 2 y := by
      rw [lpNormPow_tailVec_eq_sum_compl (by norm_num) 0 y]
      have hI0 : topKSet 0 y = ∅ :=
        Finset.card_eq_zero.mp (by simpa using (topKSet_spec 0 y).1)
      simp [hI0, lpNormPow_eq_sum]
    have hlp2 : lpNorm 2 (tailVec 0 y) ^ 2 = lpNormPow 2 y := by
      have h := lpNorm_rpow (p := 2) (by norm_num) (tailVec 0 y)
      rw [htail0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact h
    dsimp [δ_y]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hlp2, Real.sq_sqrt hb_pos.le]
  have hδy_le_τ10 : δ_y ≤ τ / 10 := by
    have hsq : δ_y ^ 2 ≤ (τ / 10) ^ 2 := by
      rw [hδy_sq, div_pow, div_le_div_iff₀ hb_pos (by norm_num)]
      have hη4_le : η ^ (-(4 / p)) ≤ η ^ (-(1 + 4 / p)) :=
        Real.rpow_le_rpow_of_exponent_ge hη0 hη_le1 (by linarith)
      have hb_big : 800 * 9000000 * η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
        refine le_trans ?_ hη_neg14
        have hp2 : (4 : ℝ) ≤ p ^ 2 := by nlinarith only [hp]
        have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * p) := Real.one_le_rpow (by norm_num) (by positivity)
        have h1p : (1 : ℝ) ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) := by nlinarith only [hp2, h24]
        have hprod : (1 : ℝ) ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
          nlinarith only [h1p, hp_div_ge1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by nlinarith only [hprod]) hη4_le (Real.rpow_nonneg hη0.le _)
            (by positivity))
          (by positivity)
      have hη_cancel : η ^ (-(4 / p)) * η ^ (4 / p) = 1 := by rw [← Real.rpow_add hη0]; simp
      have h1 : 8 * lpNormPow 2 y * 10 ^ 2 ≤ 800 * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
        linarith only [hy2_le]
      have h2 : 800 * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 ≤
          (b : ℝ) * ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hb_big
          (show 0 ≤ (1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2 by positivity)
        have heq : 800 * 9000000 * η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) *
            ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) = 800 * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
          calc _ = 800 * (η ^ (-(4 / p)) * η ^ (4 / p)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by ring
            _ = _ := by rw [hη_cancel, mul_one]
        linarith only [hmul, heq]
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hτ2_ge hb_pos.le).trans_eq
        (mul_comm _ _)))
    have hδy_nn : 0 ≤ δ_y :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg _ _)) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hδy_nn, hτ_pos]
  let BadHMed := Finset.univ.filter fun sHMed : CountSketchSeed ℓ b n ↦
    ¬ (∀ i : Fin n, |countSketchVecEst sHMed y i - y i| ≤ δ_y)
  have hBadHMed : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (BadHMed.card : ℝ) ≤ 1 / 40 := by
    have hcs := countSketch_tail_guarantee (n := n) (k := 0) (b := b) (ℓ := ℓ) hb (by omega)
      (δ := 1 / 40) (by norm_num) (by
        rw [show (n : ℝ) / (1 / 40 : ℝ) = 40 * (n : ℝ) by ring]; exact hℓ_ge) y
    have hcompl : (Finset.univ.filter fun sHMed : CountSketchSeed ℓ b n ↦
        ∀ i : Fin n, |countSketchVecEst sHMed y i - y i| ≤ δ_y).card + BadHMed.card =
        Fintype.card (CountSketchSeed ℓ b n) := by
      have : BadHMed = (Finset.univ.filter fun sHMed : CountSketchSeed ℓ b n ↦
          ∀ i : Fin n, |countSketchVecEst sHMed y i - y i| ≤ δ_y)ᶜ := by ext ω; simp [BadHMed]
      rw [this, Finset.card_add_card_compl]
    have hcard_pos : (0 : ℝ) < Fintype.card (CountSketchSeed ℓ b n) := by
      have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
      exact_mod_cast Fintype.card_pos (α := CountSketchSeed ℓ b n)
    have hsum1 : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ *
          ((Finset.univ.filter fun sHMed : CountSketchSeed ℓ b n ↦
            ∀ i : Fin n, |countSketchVecEst sHMed y i - y i| ≤ δ_y).card : ℝ) +
        ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (BadHMed.card : ℝ) = 1 := by
      rw [← mul_add, ← Nat.cast_add, hcompl]; exact inv_mul_cancel₀ hcard_pos.ne'
    rw [countSketchProb_eq] at hcs
    change 1 - 1 / 40 ≤ ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * _ at hcs
    linarith only [hsum1, hcs]
  refine (card_prod_filter_le (pB := 7 / 40)
    (P := fun sHMed rest ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, rest)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, rest)) *ᵥ y) ≤ (1 + η) * F))
    BadHMed hBadHMed ?_ (by norm_num)).trans (show (1 / 40 : ℝ) + 7 / 40 ≤ 1 / 5 by norm_num)
  intro sHMed hsHMed
  have hytilde_err : ∀ i : Fin n, |countSketchVecEst sHMed y i - y i| ≤ δ_y := by
    by_contra hnot; exact hsHMed (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  let ytilde := countSketchVecEst sHMed y
  let Hhat : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ τ / 2 ≤ |ytilde i|
  have hHeavy_ge : ∀ i ∈ Hhat, τ / 4 ≤ |y i| ∧ |ytilde i| ≤ 2 * |y i| := by
    intro i hi
    have h1 : τ / 2 ≤ |ytilde i| := (Finset.mem_filter.mp hi).2
    have h2 : |ytilde i - y i| ≤ τ / 10 := (hytilde_err i).trans hδy_le_τ10
    have h3 := abs_sub_abs_le_abs_sub (ytilde i) (y i)
    have h4 := abs_sub_abs_le_abs_sub (y i) (ytilde i)
    rw [abs_sub_comm] at h4
    constructor <;> linarith only [h1, h2, h3, h4, hτ_pos]
  have hLight_le : ∀ i ∉ Hhat, |y i| ≤ τ := by
    intro i hi
    have h1 : |ytilde i| < τ / 2 :=
      not_le.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h2 : |ytilde i - y i| ≤ τ / 10 := (hytilde_err i).trans hδy_le_τ10
    have h3 := abs_sub_abs_le_abs_sub (y i) (ytilde i)
    rw [abs_sub_comm] at h3
    linarith only [h1, h2, h3, hτ_pos]
  have hHeavyTaylor := fpFine_heavy_taylor_le hn hb hp hη0 hη1 hτ_pos hb_ge hF_pos hτ2_ge hδy_sq
    hytilde_err hHeavy_ge
  -- Step 3: peel `sHRow` (`prob ≤ 1 / 40`).
  let BadHRow := Finset.univ.filter fun sHRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < |∑ i : Fin n, (if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0) *
      (countSketchRowEst sHRow y i - y i)|
  have hBadHRow : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadHRow.card : ℝ) ≤ 1 / 40 := by
    have h := fpFine_heavyRow_bad_le hn hb hp hη0 hη1 hb_ge hF_pos (fun i hi ↦ (hHeavy_ge i hi).2)
    rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h
    exact h
  refine (card_prod_filter_le (pB := 3 / 20)
    (P := fun sHRow rest ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, rest)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, rest)) *ᵥ y) ≤ (1 + η) * F))
    BadHRow hBadHRow ?_ (by norm_num)).trans (show (1 / 40 : ℝ) + 3 / 20 ≤ 7 / 40 by norm_num)
  intro sHRow hsHRow
  have hZH_le : |∑ i : Fin n, (if i ∈ Hhat then p * |ytilde i| ^ (p - 2) * ytilde i else 0) *
      (countSketchRowEst sHRow y i - y i)| ≤ (η / 10) * F := by
    by_contra hgt; push Not at hgt
    exact hsHRow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  -- Step 4: peel `u` (`prob ≤ 3 / 40`).
  let M : ℕ := 2 * n
  let g_ramp : Fin n → Fin M → ℝ := fun i j ↦
    (T / rampConst p) * rampPhi (|y i| / (τ * (gridPt M j) ^ (1 / p)))
  let μ_ramp : Fin n → ℝ := fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g_ramp i j
  let A_of : (Fin n → Fin M) → Finset (Fin n) := fun u ↦
    Hhatᶜ.filter fun i : Fin n ↦ τ / 2 ≤ |gridScaleVec p u y i|
  let BadUNorm := Finset.univ.filter fun u : Fin n → Fin M ↦
    40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 < lpNormPow 2 (gridScaleVec p u y)
  let BadUAct := Finset.univ.filter fun u : Fin n → Fin M ↦
    40 * (2 : ℝ) ^ p * F / T < ((A_of u).card : ℝ)
  let BadUVar := Finset.univ.filter fun u : Fin n → Fin M ↦
    (η / 10) * F < |∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)|
  let BadU := BadUNorm ∪ BadUAct ∪ BadUVar
  have hBadU : ((Fintype.card (Fin n → Fin M) : ℝ))⁻¹ * (BadU.card : ℝ) ≤ 3 / 40 := by
    have h := fpFine_lightGrid_bad_le hn hp hη0 hF_pos hFtilde_bounds.1 hFtilde_bounds.2
      Hhat hLight_le
    convert h using 3
  refine (card_prod_filter_le (pB := 3 / 40)
    (P := fun u rest ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, rest)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, rest))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, rest)) *ᵥ y) ≤ (1 + η) * F))
    BadU hBadU ?_ (by norm_num)).trans (show (3 / 40 : ℝ) + 3 / 40 ≤ 3 / 20 by norm_num)
  intro u hu
  have hz_norm : lpNormPow 2 (gridScaleVec p u y) ≤
      40 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
    by_contra hgt; push Not at hgt
    exact hu (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)))
  have hAct_card : ((A_of u).card : ℝ) ≤ 40 * (2 : ℝ) ^ p * F / T := by
    by_contra hgt; push Not at hgt
    exact hu (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)))
  have hVar_ok : |∑ i ∈ Hhatᶜ, (g_ramp i (u i) - μ_ramp i)| ≤ (η / 10) * F := by
    by_contra hgt; push Not at hgt
    exact hu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
  let z := gridScaleVec p u y
  -- Step 5: peel `sLMed` (`prob ≤ 1 / 40`).
  let δ_z := Real.sqrt 8 * lpNorm 2 (tailVec 0 z) / Real.sqrt (b : ℝ)
  have hδz_le_τ10 : δ_z ≤ τ / 10 := by
    have htail0_z : lpNormPow 2 (tailVec 0 z) = lpNormPow 2 z := by
      rw [lpNormPow_tailVec_eq_sum_compl (by norm_num) 0 z]
      have hI0 : topKSet 0 z = ∅ :=
        Finset.card_eq_zero.mp (by simpa using (topKSet_spec 0 z).1)
      simp [hI0, lpNormPow_eq_sum]
    have hδz_sq : δ_z ^ 2 = 8 * lpNormPow 2 z / (b : ℝ) := by
      have hlp2 : lpNorm 2 (tailVec 0 z) ^ 2 = lpNormPow 2 z := by
        have h := lpNorm_rpow (p := 2) (by norm_num) (tailVec 0 z)
        rw [htail0_z, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        exact h
      dsimp [δ_z]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hlp2, Real.sq_sqrt hb_pos.le]
    have hsq : δ_z ^ 2 ≤ (τ / 10) ^ 2 := by
      rw [hδz_sq, div_pow, div_le_div_iff₀ hb_pos (by norm_num)]
      have hη4_le : η ^ (-(4 / p)) ≤ η ^ (-(1 + 4 / p)) :=
        Real.rpow_le_rpow_of_exponent_ge hη0 hη_le1 (by linarith)
      have hb_big : 32000 * 9000000 * (p / (p - 2)) * η ^ (-(4 / p)) *
          (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ) := by
        refine le_trans ?_ hη_neg14
        have hp2 : (4 : ℝ) ≤ p ^ 2 := by nlinarith only [hp]
        have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * p) := Real.one_le_rpow (by norm_num) (by positivity)
        have h1 : (1 : ℝ) ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) := by nlinarith only [hp2, h24]
        have h2 : p / (p - 2) ≤ p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
          simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ p / (p - 2) by positivity)
        have h3 : 32000 * 9000000 * (p / (p - 2)) ≤
            10 ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
          have hmul : (10 : ℝ) ^ 16 * (p / (p - 2)) ≤
              10 ^ 16 * p ^ 2 * (2 : ℝ) ^ (4 * p) * (p / (p - 2)) := by
            have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 ^ 16 by norm_num)
            linarith only [this]
          linarith only [hmul, hp_div_ge1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h3 hη4_le (Real.rpow_nonneg hη0.le _) (by positivity))
          (by positivity)
      have hη_cancel : η ^ (-(4 / p)) * η ^ (4 / p) = 1 := by rw [← Real.rpow_add hη0]; simp
      have h1 : 8 * lpNormPow 2 z * 10 ^ 2 ≤
          32000 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by linarith only [hz_norm]
      have h2 : 32000 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 ≤
          (b : ℝ) * ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hb_big
          (show 0 ≤ (1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2 by positivity)
        have heq : 32000 * 9000000 * (p / (p - 2)) * η ^ (-(4 / p)) * (n : ℝ) ^ (1 - 2 / p) *
            ((1 / 9000000 : ℝ) * η ^ (4 / p) * Y ^ 2) =
            32000 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
          calc _ = 32000 * (p / (p - 2)) * (η ^ (-(4 / p)) * η ^ (4 / p)) *
                (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by ring
            _ = _ := by rw [hη_cancel, mul_one]
        linarith only [hmul, heq]
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hτ2_ge hb_pos.le).trans_eq
        (mul_comm _ _)))
    have hδz_nn : 0 ≤ δ_z :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg _ _)) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hδz_nn, hτ_pos]
  let BadLMed := Finset.univ.filter fun sLMed : CountSketchSeed ℓ b n ↦
    ¬ (∀ i : Fin n, |countSketchVecEst sLMed z i - z i| ≤ δ_z)
  have hBadLMed : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (BadLMed.card : ℝ) ≤ 1 / 40 := by
    have hcs := countSketch_tail_guarantee (n := n) (k := 0) (b := b) (ℓ := ℓ) hb (by omega)
      (δ := 1 / 40) (by norm_num) (by
        rw [show (n : ℝ) / (1 / 40 : ℝ) = 40 * (n : ℝ) by ring]; exact hℓ_ge) z
    have hcompl : (Finset.univ.filter fun sLMed : CountSketchSeed ℓ b n ↦
        ∀ i : Fin n, |countSketchVecEst sLMed z i - z i| ≤ δ_z).card + BadLMed.card =
        Fintype.card (CountSketchSeed ℓ b n) := by
      have : BadLMed = (Finset.univ.filter fun sLMed : CountSketchSeed ℓ b n ↦
          ∀ i : Fin n, |countSketchVecEst sLMed z i - z i| ≤ δ_z)ᶜ := by ext ω; simp [BadLMed]
      rw [this, Finset.card_add_card_compl]
    have hcard_pos : (0 : ℝ) < Fintype.card (CountSketchSeed ℓ b n) := by
      have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
      exact_mod_cast Fintype.card_pos (α := CountSketchSeed ℓ b n)
    have hsum1 : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ *
          ((Finset.univ.filter fun sLMed : CountSketchSeed ℓ b n ↦
            ∀ i : Fin n, |countSketchVecEst sLMed z i - z i| ≤ δ_z).card : ℝ) +
        ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (BadLMed.card : ℝ) = 1 := by
      rw [← mul_add, ← Nat.cast_add, hcompl]; exact inv_mul_cancel₀ hcard_pos.ne'
    rw [countSketchProb_eq] at hcs
    change 1 - 1 / 40 ≤ ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * _ at hcs
    linarith only [hsum1, hcs]
  refine (card_prod_filter_le (pB := 1 / 20)
    (P := fun sLMed sLRow ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ≤
              (1 + η) * F))
    BadLMed hBadLMed ?_ (by norm_num)).trans (show (1 / 40 : ℝ) + 1 / 20 ≤ 3 / 40 by norm_num)
  intro sLMed hsLMed
  have hztilde_err : ∀ i : Fin n, |countSketchVecEst sLMed z i - z i| ≤ τ / 10 := fun i ↦ by
    have h : ∀ j : Fin n, |countSketchVecEst sLMed z j - z j| ≤ δ_z := by
      by_contra hnot; exact hsLMed (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    exact (h i).trans hδz_le_τ10
  -- Step 6: bound `sLRow` (`prob ≤ 1 / 40 + 1 / 40 = 1 / 20`).
  let BadL1 := Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < |∑ i : Fin n,
      (if i ∈ Hhatᶜ then (T / rampConst p) * (rampPhiDeriv (z i / τ) / τ) else 0) *
        (countSketchRowEst sLRow z i - z i)|
  let BadL2 := Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
    (η / 10) * F < (6 * T / (rampConst p * τ ^ 2)) *
      ∑ i ∈ A_of u, (countSketchRowEst sLRow z i - z i) ^ 2
  have hBadL1 : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ) ≤ 1 / 40 := by
    have h := fpFine_lightRow_L1_bad_le hn hb hp hη0 hη1 hb_ge hF_pos hFtilde_bounds.1
      hFtilde_bounds.2 hτ2_ge Hhat hz_norm hAct_card
    dsimp only at h
    rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h
    exact h
  have hBadL2 : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ) ≤ 1 / 40 := by
    have h := fpFine_lightRow_L2_bad_le hn hb hp hη0 hη1 hb_ge hF_pos hFtilde_bounds.1 hτ2_ge
      (A_of u) hz_norm hAct_card
    dsimp only at h
    rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h
    exact h
  have hsub : (Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ≤
              (1 + η) * F)) ⊆
      BadL1 ∪ BadL2 := by
    intro sLRow hmem
    by_contra hnot
    have hL1 : |∑ i : Fin n,
        (if i ∈ Hhatᶜ then (T / rampConst p) * (rampPhiDeriv (z i / τ) / τ) else 0) *
          (countSketchRowEst sLRow z i - z i)| ≤ (η / 10) * F := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    have hL2 : (6 * T / (rampConst p * τ ^ 2)) *
        ∑ i ∈ A_of u, (countSketchRowEst sLRow z i - z i) ^ 2 ≤ (η / 10) * F := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    exact (Finset.mem_filter.mp hmem).2
      (fpFine_good_trial_ok hn hp hη0 hη1 y hF_pos ⟨sCoarse, sHMed, sHRow, u, sLMed, sLRow⟩
        hFtilde_bounds.1 hFtilde_bounds.2 hHeavyTaylor hLight_le hZH_le hVar_ok
        hztilde_err hL1 hL2)
  have hcard_u : ((Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ∧
         fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
            (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ≤
              (1 + η) * F)).card :
      ℝ) ≤ (BadL1.card : ℝ) + (BadL2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le BadL1 BadL2)
  have hfinal : ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ *
      ((Finset.univ.filter fun sLRow : Fin n → Fin b × Bool ↦
        ¬ ((1 - η) * F ≤ fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
              (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ∧
           fpTrialDecode p η (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow))
              (fpTrialMatrix p (eSeed.symm (sCoarse, sHMed, sHRow, u, sLMed, sLRow)) *ᵥ y) ≤
                (1 + η) * F)).card : ℝ) ≤ 1 / 20 := by
    calc ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * _
        ≤ ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * ((BadL1.card : ℝ) + (BadL2.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_u (by positivity)
      _ = ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL1.card : ℝ) +
            ((Fintype.card (Fin n → Fin b × Bool) : ℝ))⁻¹ * (BadL2.card : ℝ) := mul_add _ _ _
      _ ≤ 1 / 40 + 1 / 40 := add_le_add hBadL1 hBadL2
      _ = 1 / 20 := by norm_num
  exact hfinal

/-! ### Multi-Trial Median Fine `(1 ± η)`-`F_p` Guarantee (`≤ δ`) -/

/-- Median of `R_fp ≥ 16 * log (1 / δ)` independent fine `F_p` trials achieves a
`(1 ± η)`-approximation to `‖y‖_p^p` with failure probability at most `δ`. -/
theorem fpSketch_guarantee {n R_fp ℓ₀ b₀ ℓ b : ℕ} (hn : 1 ≤ n) (hb₀ : 1 ≤ b₀) (hb : 1 ≤ b)
    {p η δ : ℝ} (hp : 2 < p) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ)
    (hb₀_ge : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b₀ : ℝ))
    (hℓ₀_ge : 16 * Real.log (20 * (n : ℝ)) ≤ (ℓ₀ : ℝ))
    (hb_ge : fpFineBucketMin p η n ≤ (b : ℝ))
    (hℓ_ge : 16 * Real.log (40 * (n : ℝ)) ≤ (ℓ : ℝ))
    (hR_ge : 16 * Real.log (1 / δ) ≤ (R_fp : ℝ))
    (y : Fin n → ℝ) :
    ((Fintype.card (Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ b n) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun seeds : Fin R_fp → FpTrialSeed ℓ₀ b₀ ℓ b n ↦
        ¬ ((1 - η) * lpNormPow p y ≤ fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ∧
           fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ≤ (1 + η) * lpNormPow p y))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ δ := by
  classical
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  have hM : 1 ≤ 2 * n := by omega
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin b₀) := ⟨⟨0, hb₀⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let S := FpTrialSeed ℓ₀ b₀ ℓ b n
  have : Nonempty S := ⟨(FpTrialSeed.equivTuple ℓ₀ b₀ ℓ b n).symm (Classical.arbitrary _)⟩
  let F := lpNormPow p y
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  let p₀ : S → ℝ := fun _ ↦ ((Fintype.card S : ℝ))⁻¹
  have hp₀_nn : ∀ s, 0 ≤ p₀ s := fun _ ↦ by positivity
  have hp₀_sum : ∑ s : S, p₀ s = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ hS_pos.ne'
  let f : Fin R_fp → S → ℝ := fun _ s ↦
    if ¬ ((1 - η) * F ≤ fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ∧
          fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ≤ (1 + η) * F) then 1 else 0
  have hf0 : ∀ r s, 0 ≤ f r s := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf1 : ∀ r s, f r s ≤ 1 := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hμ : ∑ r : Fin R_fp, ∑ s : S, p₀ s * f r s ≤ (R_fp : ℝ) / 4 := by
    have h1 : ∀ r : Fin R_fp, ∑ s : S, p₀ s * f r s ≤ 1 / 4 := by
      intro r
      have hsum : ∑ s : S, p₀ s * f r s =
          ((Fintype.card S : ℝ))⁻¹ *
            ((Finset.univ.filter fun s : S ↦
              ¬ ((1 - η) * F ≤ fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ∧
                 fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ≤ (1 + η) * F)).card : ℝ) := by
        have hpt : ∀ s : S, p₀ s * f r s =
            if ¬ ((1 - η) * F ≤ fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ∧
                  fpTrialDecode p η s (fpTrialMatrix p s *ᵥ y) ≤ (1 + η) * F) then
              p₀ s else 0 := fun s ↦ by dsimp [f]; split_ifs <;> ring
        simp_rw [hpt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum]
      have h := fpTrial_fail_le hn hb₀ hb hp hη0 hη1 hb₀_ge hℓ₀_ge hb_ge hℓ_ge y
      rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h
      exact h
    calc ∑ r : Fin R_fp, ∑ s : S, p₀ s * f r s
        ≤ ∑ _r : Fin R_fp, (1 / 4 : ℝ) := Finset.sum_le_sum fun r _ ↦ h1 r
      _ = (R_fp : ℝ) / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
  have hch := fin_chernoff_bounded_sum (m := R_fp) (Ω := fun _ ↦ S)
    (fun _ ↦ p₀) (fun _ ↦ hp₀_nn) (fun _ ↦ hp₀_sum) f hf0 hf1 hμ
    (show (0 : ℝ) < 1 / 2 by norm_num) (t := (R_fp : ℝ) / 2)
  have hinterval : ∀ v : ℝ, ((1 - η) * F ≤ v ∧ v ≤ (1 + η) * F) ↔ |v - F| ≤ η * F := fun v ↦ by
    rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : (Finset.univ.filter fun seeds : Fin R_fp → S ↦
        ¬ ((1 - η) * F ≤ fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ∧
           fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ≤ (1 + η) * F)) ⊆
      (Finset.univ.filter fun seeds : Fin R_fp → S ↦
        (R_fp : ℝ) / 2 ≤ ∑ r : Fin R_fp, f r (seeds r)) := by
    intro seeds hseeds
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfail := (Finset.mem_filter.mp hseeds).2
    rw [fpSketchDecode_mulVec] at hfail
    let Pbad : Fin R_fp → Prop := fun r ↦
      ¬ ((1 - η) * F ≤ fpTrialDecode p η (seeds r) (fpTrialMatrix p (seeds r) *ᵥ y) ∧
         fpTrialDecode p η (seeds r) (fpTrialMatrix p (seeds r) *ᵥ y) ≤ (1 + η) * F)
    have hbad_ge : R_fp ≤ 2 * (Finset.univ.filter Pbad).card := by
      by_contra hlt
      have hlt' : 2 * (Finset.univ.filter Pbad).card < R_fp := lt_of_not_ge hlt
      have hgood_gt : Fintype.card (Fin R_fp) < 2 * (Finset.univ.filter fun r : Fin R_fp ↦
          |fpTrialDecode p η (seeds r) (fpTrialMatrix p (seeds r) *ᵥ y) - F| ≤ η * F).card := by
        have hcompl : (Finset.univ.filter fun r : Fin R_fp ↦
            |fpTrialDecode p η (seeds r) (fpTrialMatrix p (seeds r) *ᵥ y) - F| ≤ η * F) =
            (Finset.univ.filter Pbad)ᶜ := by
          ext r; simp [Pbad, hinterval]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
        have hle : (Finset.univ.filter Pbad).card ≤ R_fp := by
          calc _ ≤ (Finset.univ : Finset (Fin R_fp)).card := Finset.card_le_univ _
            _ = R_fp := Fintype.card_fin R_fp
        omega
      have hmed := Cslib.abs_median_sub_le hgood_gt
      exact hfail ((hinterval _).mpr hmed)
    have hsum_eq : ∑ r : Fin R_fp, f r (seeds r) = ((Finset.univ.filter Pbad).card : ℝ) := by
      simp only [f, Pbad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hbad_r : (R_fp : ℝ) ≤ 2 * ((Finset.univ.filter Pbad).card : ℝ) := by exact_mod_cast hbad_ge
    linarith
  have hprod_eq : ∀ seeds : Fin R_fp → S,
      (∏ r : Fin R_fp, p₀ (seeds r)) = ((Fintype.card (Fin R_fp → S) : ℝ))⁻¹ := by
    intro seeds
    simp only [p₀, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, inv_pow]
  have hprob_le : ((Fintype.card (Fin R_fp → S) : ℝ))⁻¹ *
        ((Finset.univ.filter fun seeds : Fin R_fp → S ↦
          ¬ ((1 - η) * F ≤ fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ∧
             fpSketchDecode p η seeds (fpSketchMatrix p seeds *ᵥ y) ≤ (1 + η) * F)).card : ℝ) ≤
      ∑ seeds ∈ (Finset.univ.filter fun seeds : Fin R_fp → S ↦
        (R_fp : ℝ) / 2 ≤ ∑ r : Fin R_fp, f r (seeds r)), ∏ r : Fin R_fp, p₀ (seeds r) := by
    simp_rw [hprod_eq, Finset.sum_const, nsmul_eq_mul, mul_comm _ (((Fintype.card _ : ℝ))⁻¹)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  refine hprob_le.trans (hch.trans ?_)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_le : Real.exp (-(1 / 2 * ((R_fp : ℝ) / 2)) +
      (Real.exp (1 / 2) - 1) * ((R_fp : ℝ) / 4)) ≤ Real.exp (-(R_fp : ℝ) / 16) := by
    refine Real.exp_le_exp.mpr ?_
    have hR_nn : (0 : ℝ) ≤ R_fp := Nat.cast_nonneg R_fp
    nlinarith only [hexp_half, hR_nn]
  refine hlog_le.trans ?_
  calc Real.exp (-(R_fp : ℝ) / 16)
      ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith only [hR_ge])
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end

end Papers.arxiv_2408_08494
