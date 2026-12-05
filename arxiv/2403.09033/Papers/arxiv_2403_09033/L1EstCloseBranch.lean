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

public import Papers.arxiv_2403_09033.L1EstBiasAux
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Close Branch Bias Bounds for Smooth-Ramp `ℓ₁` Estimation

This module completes Section 3.4 of Trinh and Yu (`arXiv:2403.09033`, Lemma 7, `main.tex:655-663`):

- **Per-symbol bias analysis** (`abs_l1SplitSym_bias_le`): establishes the uniform bias bound for
  the smooth 3-branch estimator `l1SplitSym` across all `ε ∈ (0, 1)`, combining 2D Chebyshev
  estimation in the light regime, 1D paired U-statistic estimation with scale-invariant
  Cauchy–Schwarz truncation tails in the heavy-close regime, and plug-in estimation in the
  heavy-far regime;
- **Sublinear `ℓ₁` upper bound** (`lemma7_l1_upper`): for `k ≥ 2 ^ 3200`, `α = 1 / 8`,
  `γ = 2 ^ 60`, and every `ε ∈ (0, 1)`, `l1DistanceEstimator k N` with
  `N = ⌈(γ / ε²) * (k / log k)⌉` achieves `|E(x, y) - ‖P₁ - P₂‖₁| < ε` with failure probability
  `≤ exp (-k ^ α)`;
- **Combined Lemma 7** (`lemma7_l1_estimation`): packages `lemma7_l1_upper` and `lemma7_l1_lower`.
-/

open scoped BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

theorem l1_close_branch_bias_good {k M L r₁ s₁ : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (P Q : PMF (Fin k)) (a : Fin k)
    (hpq_ge : b / 128 ≤ (P a).toReal + (Q a).toReal)
    (hS_lo : ((P a).toReal + (Q a).toReal) / 8 ≤ l1EffSum M b r₁ s₁)
    (hdiff_le : |(P a).toReal - (Q a).toReal| ≤ l1Width M b (Real.log (k : ℝ)) r₁ s₁ / 2) :
    abs ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateClose M b (Real.log (k : ℝ)) r₁ s₁ (pairedPosCount x₂ y₂ a)
          (pairedNegCount x₂ y₂ a) *
            l1PolyClose M L (l1Width M b (Real.log (k : ℝ)) r₁ s₁)
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
          (1 - l1GateClose M b (Real.log (k : ℝ)) r₁ s₁
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
      |(P a).toReal - (Q a).toReal|) ≤
      l1Width M b (Real.log (k : ℝ)) r₁ s₁ / (3 * (L : ℝ)) +
        10 * l1Width M b (Real.log (k : ℝ)) r₁ s₁ * (k : ℝ) ^ (-20 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  set p := (P a).toReal
  set q := (Q a).toReal
  have hpq_pos : 0 < p + q := by linarith
  set logk := Real.log (k : ℝ)
  set S := l1EffSum M b r₁ s₁
  set W := l1Width M b logk r₁ s₁
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS_lo
  have hWpos : 0 < W := by rw [show W = l1Width M b logk r₁ s₁ from rfl, l1Width_eq]; positivity
  have hWsq : W ^ 2 = (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) := by
    dsimp only [W]; rw [l1Width_eq, mul_pow, Real.sq_sqrt (by positivity)]
  -- Step 1: Unbiased expectation of `l1PolyClose` = `W * (absPoly L).eval ((p - q) / W)`.
  have hE_poly : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) =
      W * (absPoly L).eval ((p - q) / W) := by
    simp_rw [l1PolyClose_eq]
    have hpull : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (W * ∑ r ∈ Finset.range (2 * L + 1),
            ((absPoly L).coeff r / W ^ r) *
              pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) =
        W * ∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) *
          ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) := fun _ _ => by
      rw [← mul_assoc, mul_comm _ W, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    trans ∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) *
        ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)
    · trans ∑ x₂ : Fin M → Fin k, ∑ r ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
          ((absPoly L).coeff r / W ^ r) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => (Finset.mul_sum _ _ _).symm
    · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (absPoly_natDegree_le L))]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [sum_paired_iid_mul_pairedSymmEst P Q a (by omega), div_pow]
      field_simp [hWpos.ne']; ring
  -- Step 2: 1D Chebyshev approximation error `|W * absPoly((p-q)/W) - |p - q|| ≤ W / (3 L)`.
  have happrox : abs (W * (absPoly L).eval ((p - q) / W) - |p - q|) ≤ W / (3 * (L : ℝ)) := by
    have hu : |(p - q) / W| ≤ 1 := by
      rw [abs_div, abs_of_pos hWpos, div_le_one hWpos]; linarith
    have hpq_eq : |p - q| = W * |(p - q) / W| := by
      rw [abs_div, abs_of_pos hWpos]; field_simp [hWpos.ne']
    rw [hpq_eq, ← mul_sub, abs_mul, abs_of_pos hWpos, abs_sub_comm]
    have h1d := abs_abs_sub_absPoly_le L hu
    have hcoef : 2 / (Real.pi * (2 * (L : ℝ) + 1)) ≤ 1 / (3 * (L : ℝ)) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc W * abs (|(p - q) / W| - (absPoly L).eval ((p - q) / W))
        ≤ W * (1 / (3 * (L : ℝ))) := mul_le_mul_of_nonneg_left (h1d.trans hcoef) hWpos.le
      _ = W / (3 * (L : ℝ)) := by ring
  -- Step 3: Gate-failure probability `P₂(gC < 1) ≤ 5 * k^(-48)`.
  have hW_lo : 720 * Real.sqrt ((p + q) * logk / (M : ℝ)) ≤ W := by
    have hsq : (720 * Real.sqrt ((p + q) * logk / (M : ℝ))) ^ 2 ≤ W ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hWsq]
      have h1 : (720 : ℝ) ^ 2 * ((p + q) * logk / (M : ℝ)) ≤
          (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) := by
        have hpos : 0 ≤ (p + q) * logk / (M : ℝ) := by positivity
        rw [show (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) =
            ((2048 : ℝ) ^ 2 / 8) * ((p + q) * logk / (M : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) hpos
      have h2 : (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) ≤
          (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) := by gcongr
      linarith only [h1, h2]
    nlinarith only [hsq, Real.sqrt_nonneg ((p + q) * logk / (M : ℝ)), hWpos]
  have hgate_prob : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) ^ 2 ≤
      5 * (k : ℝ) ^ (-48 : ℤ) := by
    set δ : ℝ := 44 * Real.sqrt ((p + q) * logk / (M : ℝ))
    have hδ : 0 < δ := by positivity
    have hδ_le_W : δ ≤ (3 / 2 : ℝ) * W := by linarith
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) ^ 2 ≤
        (if δ ≤ |(((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) - (p - q)|
          then (1 : ℝ) else 0) +
        (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₂ a : ℝ) + (occurrenceCount y₂ a : ℝ)
          then (1 : ℝ) else 0) := fun x₂ y₂ => by
      have h1 := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
        (M : ℝ)) / (4 * W))
      have h2 := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) /
        (M : ℝ)) / (128 * S))
      have hg_bd : 0 ≤
        l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) ∧
          l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) ≤ 1 := by
        rw [l1GateClose_eq]; exact ⟨mul_nonneg h1.1 h2.1,
          (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hg_sq_le : (1 - l1GateClose M b logk r₁ s₁
          (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 1 - l1GateClose M b logk r₁ s₁
            (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by linarith only [hg_bd.2]
        have h1' : 1 - l1GateClose M b logk r₁ s₁
            (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) ≤ 1 := by linarith only [hg_bd.1]
        rw [sq]
        exact (mul_le_mul h1' h1' h0 zero_le_one).trans_eq (one_mul 1)
      by_cases hc1 : δ ≤
        |(((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) - (p - q)|
      · simp only [hc1, ↓reduceIte]; split_ifs <;> linarith only [hg_sq_le]
      · by_cases hc2 : 8 * (M : ℝ) * (p + q) ≤
        (occurrenceCount x₂ a : ℝ) + (occurrenceCount y₂ a : ℝ)
        · simp only [hc1, hc2, ↓reduceIte]; linarith only [hg_sq_le]
        · have hc1' := not_le.mp hc1; have hc2' := not_le.mp hc2
          have hd_ok : (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) /
              (4 * W) ≤ 1 / 2 := by
            rw [pairedPosCount_sub_pairedNegCount, div_le_iff₀ (by positivity)]
            have htri := abs_add_le
              ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) - (p - q))
              (p - q)
            rw [sub_add_cancel, abs_div, abs_of_pos hMpos] at htri
            linarith only [htri, hc1', hdiff_le, hδ_le_W]
          have hs_ok : (((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) / (M : ℝ)) /
              (128 * S) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity), div_le_iff₀ hMpos]
            have hle : (pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ) ≤
                (occurrenceCount x₂ a : ℝ) + (occurrenceCount y₂ a : ℝ) := by
              exact_mod_cast pairedPosCount_add_pairedNegCount_le x₂ y₂ a
            have hmul := mul_le_mul_of_nonneg_left hS_lo (by positivity : 0 ≤ 64 * (M : ℝ))
            linarith only [hle, hc2', hmul]
          have hg1 : l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) =
            1 := by
            rw [l1GateClose_eq, l1Ramp_eq_one hd_ok, l1Ramp_eq_one hs_ok, mul_one]
          rw [hg1, sub_self, zero_pow two_ne_zero]; positivity
    refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
      mul_le_mul_of_nonneg_left (hpt x₂ y₂)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
    have hdist : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((if δ ≤ |(((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              (p - q)| then (1 : ℝ) else 0) +
           (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₂ a : ℝ) + (occurrenceCount y₂ a : ℝ)
            then (1 : ℝ) else 0)) =
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (if δ ≤ |(((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              (p - q)| then (1 : ℝ) else 0) +
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₂ a : ℝ) + (occurrenceCount y₂ a : ℝ)
            then (1 : ℝ) else 0) := fun _ _ => mul_add _ _ _
    simp_rw [hdist, Finset.sum_add_distrib]
    have hMpq : (2 : ℝ) ^ (14 : ℕ) * logk ≤ (M : ℝ) * (p + q) := by
      have := mul_le_mul_of_nonneg_left hpq_ge hMpos.le
      calc (2 : ℝ) ^ (14 : ℕ) * logk = ((M : ℝ) * b) / 128 := by rw [hMb]; norm_num; ring
        _ = (M : ℝ) * (b / 128) := by ring
        _ ≤ (M : ℝ) * (p + q) := this
    have hδ_le_pq : δ / 2 ≤ (1 / 4 : ℝ) * (p + q) := by
      have hsq : (δ / 2) ^ 2 ≤ ((1 / 4 : ℝ) * (p + q)) ^ 2 := by
        dsimp only [δ]
        rw [show 44 * Real.sqrt ((p + q) * logk / (M : ℝ)) / 2 =
            22 * Real.sqrt ((p + q) * logk / (M : ℝ)) by ring, mul_pow,
          Real.sq_sqrt (by positivity)]
        have hdiv : logk / (M : ℝ) ≤ (p + q) / (2 : ℝ) ^ (14 : ℕ) := by
          rw [div_le_div_iff₀ hMpos (by positivity)]; linarith
        calc (22 : ℝ) ^ 2 * ((p + q) * logk / (M : ℝ))
            = (22 : ℝ) ^ 2 * (p + q) * (logk / (M : ℝ)) := by ring
          _ ≤ (22 : ℝ) ^ 2 * (p + q) * ((p + q) / (2 : ℝ) ^ (14 : ℕ)) := by gcongr
          _ ≤ ((1 / 4 : ℝ) * (p + q)) ^ 2 := by
              rw [show (22 : ℝ) ^ 2 * (p + q) * ((p + q) / (2 : ℝ) ^ (14 : ℕ)) =
                ((22 : ℝ) ^ 2 / (2 : ℝ) ^ (14 : ℕ)) * (p + q) ^ 2 by ring,
                show ((1 / 4 : ℝ) * (p + q)) ^ 2 = (1 / 16 : ℝ) * (p + q) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      nlinarith only [hsq, hδ, hpq_pos]
    have hb1 : 4 * Real.exp (-(M : ℝ) * (δ / 2) ^ 2 / (8 * (p + q + δ / 2))) ≤
        4 * (k : ℝ) ^ (-48 : ℤ) := by
      refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans
        (exp_neg_mul_log_le_zpow hk (n := 48) le_rfl)) (by norm_num)
      simp only [neg_mul, neg_div, neg_le_neg_iff]
      have hnum : (M : ℝ) * (δ / 2) ^ 2 = 484 * ((p + q) * logk) := by
        dsimp only [δ]
        rw [show 44 * Real.sqrt ((p + q) * logk / (M : ℝ)) / 2 =
            22 * Real.sqrt ((p + q) * logk / (M : ℝ)) by ring, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hMpos.ne']; ring
      rw [hnum, le_div_iff₀ (by positivity)]
      have hsum_le : p + q + δ / 2 ≤ (5 / 4 : ℝ) * (p + q) := by linarith only [hδ_le_pq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 48 * logk * 8)
      linarith only [hmul, mul_pos hpq_pos hlog_pos]
    have hb2 : 2 * Real.exp (-(M : ℝ) * (p + q) / 3) ≤ (k : ℝ) ^ (-48 : ℤ) := by
      have h1 : Real.exp (-(M : ℝ) * (p + q) / 3) ≤ (k : ℝ) ^ (-100 : ℤ) := by
        refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_mul_log_le_zpow hk (n := 100) le_rfl)
        linarith only [hMpq, hlog_pos]
      have h2 : 2 * (k : ℝ) ^ (-100 : ℤ) ≤ (k : ℝ) ^ (-48 : ℤ) := by
        have h2k : (2 : ℝ) ≤ (k : ℝ) ^ (52 : ℤ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          calc (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℕ) := by simpa using this
            _ ≤ (k : ℝ) ^ (52 : ℕ) := pow_le_pow_right₀ hk_ge1 (by omega)
            _ = (k : ℝ) ^ (52 : ℤ) := by norm_cast
        have hprod : (k : ℝ) ^ (52 : ℤ) * (k : ℝ) ^ (-100 : ℤ) = (k : ℝ) ^ (-48 : ℤ) := by
          rw [← zpow_add₀ hk_pos.ne']; norm_num
        have hmul := mul_le_mul_of_nonneg_right h2k (zpow_nonneg hk_pos.le (-100 : ℤ))
        linarith only [hmul, hprod]
      linarith only [h1, h2]
    linarith only [hb1, hb2, paired_bernstein_diff_tail_le (M := M) (by omega) P Q a hδ,
      paired_bernstein_sum_upper_le (M := M) P Q a hpq_pos]
  -- Step 4: Scale-invariant Cauchy–Schwarz bound on `(1 - gC) * |l1PolyClose|`.
  have hpoly_tail : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          |l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)|) ≤
      6 * W * (k : ℝ) ^ (-20 : ℤ) := by
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          |l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)| ≤
        W * ∑ r ∈ Finset.range (2 * L + 1), (|(absPoly L).coeff r| / W ^ r) *
          |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
            pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)| := fun x₂ y₂ => by
      have h1 := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
        (M : ℝ)) / (4 * W))
      have h2 := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) /
        (M : ℝ)) / (128 * S))
      have hg_nn : 0 ≤ 1 - l1GateClose M b logk r₁ s₁
          (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by
        rw [l1GateClose_eq]; linarith [(mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)]
      rw [l1PolyClose_eq, abs_mul, abs_of_pos hWpos, ← mul_assoc, mul_comm _ W, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hWpos.le
      calc (1 - l1GateClose M b logk r₁ s₁ _ _) * |∑ r ∈ Finset.range (2 * L + 1), _|
          ≤ (1 - l1GateClose M b logk r₁ s₁ _ _) * ∑ r ∈ Finset.range (2 * L + 1),
              |((absPoly L).coeff r / W ^ r) * pairedSymmEst M r _ _| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hg_nn
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hWpos r), abs_of_nonneg hg_nn]; ring
    refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
      mul_le_mul_of_nonneg_left (hpt x₂ y₂)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
    have hswap : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (W * ∑ r ∈ Finset.range (2 * L + 1), (|(absPoly L).coeff r| / W ^ r) *
            |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)|) =
        W * ∑ r ∈ Finset.range (2 * L + 1), (|(absPoly L).coeff r| / W ^ r) *
          ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
            |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)| := by
      have hpull : ∀ x₂ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (W * ∑ r ∈ Finset.range (2 * L + 1), (|(absPoly L).coeff r| / W ^ r) *
              |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
                pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)|) =
          W * ∑ r ∈ Finset.range (2 * L + 1), (|(absPoly L).coeff r| / W ^ r) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
                pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)|) :=
                  fun _ _ => by
        rw [← mul_assoc, mul_comm _ W, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      trans ∑ x₂ : Fin M → Fin k, ∑ r ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
          (|(absPoly L).coeff r| / W ^ r) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)|)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hterm : ∀ r ∈ Finset.range (2 * L + 1),
        (|(absPoly L).coeff r| / W ^ r) *
          ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
            |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)| ≤
        Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * (|(absPoly L).coeff r| * (1 : ℝ) ^ r) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hcs := paired_cauchy_schwarz (M := M) P Q
        (fun x₂ y₂ => 1 -
          l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))
        (fun x₂ y₂ => pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))
      have hmom := sum_paired_iid_mul_pairedSymmEst_sq_le P Q a (by omega) (by omega : 2 * r ≤ M)
      have hbase_le : (p - q) ^ 2 + 2 * (r : ℝ) * (p + q) / (M : ℝ) ≤ W ^ 2 := by
        have h1 : (p - q) ^ 2 ≤ W ^ 2 / 4 := by
          have := pow_le_pow_left₀ (abs_nonneg (p - q)) hdiff_le 2
          rw [sq_abs] at this; linarith
        have h2 : 2 * (r : ℝ) * (p + q) / (M : ℝ) ≤ W ^ 2 / 4 := by
          have hrL : (r : ℝ) ≤ logk / 400 := by
            have : (r : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * L)
            linarith
          have hpqS : p + q ≤ 8 * S := by linarith
          calc 2 * (r : ℝ) * (p + q) / (M : ℝ)
              ≤ 2 * (logk / 400) * (8 * S) / (M : ℝ) := by gcongr
            _ = (1 / 25 : ℝ) * (S * logk / (M : ℝ)) := by ring
            _ ≤ ((2048 : ℝ) ^ 2 / 4) * (S * logk / (M : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = W ^ 2 / 4 := by rw [hWsq]; ring
        linarith only [h1, h2, sq_nonneg W]
      have hmom_W : Real.sqrt (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (pairedSymmEst M r (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) ^ 2) ≤ W ^ r := by
        calc Real.sqrt _ ≤ Real.sqrt (((p - q) ^ 2 + 2 * (r : ℝ) * (p + q) / (M : ℝ)) ^ r) :=
              Real.sqrt_le_sqrt hmom
          _ ≤ Real.sqrt ((W ^ 2) ^ r) :=
              Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hbase_le r)
          _ = Real.sqrt ((W ^ r) ^ 2) := by rw [← pow_mul, mul_comm 2 r, pow_mul]
          _ = W ^ r := Real.sqrt_sq (pow_nonneg hWpos.le r)
      calc (|(absPoly L).coeff r| / W ^ r) * _
          ≤ (|(absPoly L).coeff r| / W ^ r) * (Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * W ^ r) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hgate_prob) hmom_W
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
        _ = Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * (|(absPoly L).coeff r| * (1 : ℝ) ^ r) := by
            rw [one_pow, mul_one]; field_simp [(pow_pos hWpos r).ne']
    have hpn : polyNorm (absPoly L) 1 ≤ 2 * (k : ℝ) ^ (3 / 100 : ℝ) := by
      have h3 : (3 : ℝ) ^ (2 * L) ≤ (k : ℝ) ^ (3 / 100 : ℝ) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3e : (3 : ℝ) ≤ Real.exp 7 := by
          calc (3 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 7
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        calc (3 : ℝ) ^ (2 * L) ≤ (Real.exp 7) ^ (2 * L) :=
          pow_le_pow_left₀ (by norm_num) h3e (2 * L)
          _ = Real.exp (((2 * L : ℕ) : ℝ) * 7) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((3 / 100 : ℝ) * logk) := by
              apply Real.exp_le_exp.mpr; push_cast; linarith
          _ = (k : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      have h0 := polyNorm_absPoly_le L (R := 1) (by norm_num)
      rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have hsqrt5 : Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) ≤ 3 * (k : ℝ) ^ (-24 : ℤ) := by
      have hsq : 5 * (k : ℝ) ^ (-48 : ℤ) ≤ (3 * (k : ℝ) ^ (-24 : ℤ)) ^ 2 := by
        rw [mul_pow, ← zpow_natCast ((k : ℝ) ^ (-24 : ℤ)) 2, ← zpow_mul]
        norm_num; linarith only [inv_nonneg.mpr (pow_nonneg hk_pos.le 48)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hpow_le : (k : ℝ) ^ (-24 : ℤ) * (k : ℝ) ^ (3 / 100 : ℝ) ≤ (k : ℝ) ^ (-20 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hk_pos]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    calc W * ∑ r ∈ Finset.range (2 * L + 1), _
        ≤ W * ∑ r ∈ Finset.range (2 * L + 1),
            Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * (|(absPoly L).coeff r| * (1 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hWpos.le
      _ = W * (Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * polyNorm (absPoly L) 1) := by
          rw [← Finset.mul_sum, polyNorm_eq_sum_of_natDegree_le (absPoly_natDegree_le L) 1]
      _ ≤ W * ((3 * (k : ℝ) ^ (-24 : ℤ)) * (2 * (k : ℝ) ^ (3 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrt5 hpn (polyNorm_nonneg _ (by norm_num))
            (by positivity)) hWpos.le
      _ = 6 * W * ((k : ℝ) ^ (-24 : ℤ) * (k : ℝ) ^ (3 / 100 : ℝ)) := by ring
      _ ≤ 6 * W * (k : ℝ) ^ (-20 : ℤ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  -- Step 5: Empirical tail `(1 - gC) * emp ≤ 3 * W * k^(-20)` via Cauchy–Schwarz.
  have hemp_tail : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) ≤
      3 * W * (k : ℝ) ^ (-20 : ℤ) := by
    have habs : ∀ x₂ y₂ : Fin M → Fin k,
        (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) =
        |(1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ))| := fun x₂ y₂ => by
      have h1 := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
        (M : ℝ)) / (4 * W))
      have h2 := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) /
        (M : ℝ)) / (128 * S))
      have hg_nn : 0 ≤ 1 - l1GateClose M b logk r₁ s₁
          (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by
        rw [l1GateClose_eq]; linarith [(mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)]
      rw [pairedPosCount_sub_pairedNegCount, abs_mul, abs_of_nonneg hg_nn, abs_div,
        abs_of_pos hMpos]
    simp_rw [habs]
    refine (paired_cauchy_schwarz P Q _ _).trans ?_
    have hsq_emp : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤ W ^ 2 := by
      have htot : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal = 1 := by
        simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
      have h2sq : ∀ x₂ y₂ : Fin M → Fin k,
          (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤
          2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) - (p -
            q)) ^ 2 +
            2 * (p - q) ^ 2 := fun x₂ y₂ => by
        have hsq := sq_nonneg ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) /
          (M : ℝ)) - 2 * (p - q))
        linarith [show (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 +
            ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              2 * (p - q)) ^ 2 =
            2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              (p - q)) ^ 2 + 2 * (p - q) ^ 2 by ring]
      have hstep : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤
          2 * ((p + q) / (M : ℝ)) + 2 * (p - q) ^ 2 := by
        refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
          mul_le_mul_of_nonneg_left (h2sq x₂ y₂)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
        have hrew2 : ∀ x₂ y₂ : Fin M → Fin k,
            (iid P M x₂).toReal * (iid Q M y₂).toReal *
              (2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
                (p - q)) ^ 2 + 2 * (p - q) ^ 2) =
            2 * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
                (p - q)) ^ 2) +
            2 * ((iid P M x₂).toReal * (iid Q M y₂).toReal * (p - q) ^ 2) := fun _ _ => by ring
        simp_rw [hrew2, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hconst : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
            (iid P M x₂).toReal * (iid Q M y₂).toReal * (p - q) ^ 2 = (p - q) ^ 2 := by
          simp_rw [← Finset.sum_mul, htot, one_mul]
        rw [hconst]
        linarith only [sum_paired_iid_emp_var_le (M := M) (by omega) P Q a]
      refine hstep.trans ?_
      have h1 : 2 * (p - q) ^ 2 ≤ W ^ 2 / 2 := by
        have := pow_le_pow_left₀ (abs_nonneg (p - q)) hdiff_le 2
        rw [sq_abs] at this; linarith only [this]
      have h2 : 2 * ((p + q) / (M : ℝ)) ≤ W ^ 2 / 2 := by
        rw [hWsq]
        have hpqS : p + q ≤ 8 * S := by linarith only [hS_lo]
        have h16 : 2 * ((p + q) / (M : ℝ)) ≤ 16 * S / (M : ℝ) := by
          have := div_le_div_of_nonneg_right hpqS hMpos.le
          linarith only [this, show 16 * S / (M : ℝ) = 2 * (8 * S / (M : ℝ)) by ring]
        have hlog1 : 1 ≤ logk := by linarith only [hlog]
        calc 2 * ((p + q) / (M : ℝ)) ≤ 16 * (S / (M : ℝ)) := by
              linarith only [h16, show 16 * S / (M : ℝ) = 16 * (S / (M : ℝ)) by ring]
          _ ≤ 16 * (S / (M : ℝ)) * logk := le_mul_of_one_le_right (by positivity) hlog1
          _ ≤ ((2048 : ℝ) ^ 2 / 2) * (S * logk / (M : ℝ)) := by
              rw [show 16 * (S / (M : ℝ)) * logk = 16 * (S * logk / (M : ℝ)) by ring]
              gcongr; norm_num
          _ = (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) / 2 := by ring
      linarith only [h1, h2]
    have hsqrt5 : Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) ≤ 3 * (k : ℝ) ^ (-20 : ℤ) := by
      have hsq : 5 * (k : ℝ) ^ (-48 : ℤ) ≤ (3 * (k : ℝ) ^ (-20 : ℤ)) ^ 2 := by
        rw [mul_pow, ← zpow_natCast ((k : ℝ) ^ (-20 : ℤ)) 2, ← zpow_mul]
        have hle : (k : ℝ) ^ (-48 : ℤ) ≤ (k : ℝ) ^ (-40 : ℤ) :=
          zpow_le_zpow_right₀ hk_ge1 (by omega)
        norm_num at hle ⊢; linarith only [hle, inv_nonneg.mpr (pow_nonneg hk_pos.le 48)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt _ * Real.sqrt _
        ≤ Real.sqrt (5 * (k : ℝ) ^ (-48 : ℤ)) * Real.sqrt (W ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hgate_prob) (Real.sqrt_le_sqrt hsq_emp)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ (3 * (k : ℝ) ^ (-20 : ℤ)) * W := by rw [Real.sqrt_sq hWpos.le]; gcongr
      _ = 3 * W * (k : ℝ) ^ (-20 : ℤ) := by ring
  -- Combine exact expectation + approximation + truncation tails.
  have hsplit_eq : (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
              l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
            (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
        |p - q| =
      (W * (absPoly L).eval ((p - q) / W) - |p - q|) -
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
            l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))) +
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) := by
    rw [← hE_poly]
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
              l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
            (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) =
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
            l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) -
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) +
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hsplit_eq]
  have h1 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))| ≤
      6 * W * (k : ℝ) ^ (-20 : ℤ) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₂ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₂ _ => ?_))).trans hpoly_tail
    have ha := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
      (M : ℝ)) / (4 * W))
    have hb' := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) /
      (M : ℝ)) / (128 * S))
    have hg_nn : 0 ≤ 1 - l1GateClose M b logk r₁ s₁
        (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by
      rw [l1GateClose_eq]; linarith [(mul_le_mul ha.2 hb'.2 hb'.1 zero_le_one).trans_eq (one_mul 1)]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hg_nn]
  have h2 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
      3 * W * (k : ℝ) ^ (-20 : ℤ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun x₂ _ => Finset.sum_nonneg fun y₂ _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (mul_nonneg (by
        rw [l1GateClose_eq]
        have ha := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
          (M : ℝ)) / (4 * W))
        have hb' := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) /
          (M : ℝ)) / (128 * S))
        linarith [(mul_le_mul ha.2 hb'.2 hb'.1 zero_le_one).trans_eq (one_mul 1)])
          (by positivity)))]
    exact hemp_tail
  have hnn : 0 ≤ W * (k : ℝ) ^ (-20 : ℤ) := by positivity
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (by linarith only [happrox, h1, h2, hnn])

theorem l1_close_branch_bias_any {k M L r₁ s₁ : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hb_hi : b ≤ 1 / 16) (hr₁ : r₁ ≤ M) (hs₁ : s₁ ≤ M)
    (P Q : PMF (Fin k)) (a : Fin k) :
    abs ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateClose M b (Real.log (k : ℝ)) r₁ s₁ (pairedPosCount x₂ y₂ a)
          (pairedNegCount x₂ y₂ a) *
            l1PolyClose M L (l1Width M b (Real.log (k : ℝ)) r₁ s₁)
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
          (1 - l1GateClose M b (Real.log (k : ℝ)) r₁ s₁
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
      |(P a).toReal - (Q a).toReal|) ≤
      20000 * Real.sqrt (Real.log (k : ℝ) / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_pow_le : (k : ℝ) ^ (3 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  set logk := Real.log (k : ℝ)
  set S := l1EffSum M b r₁ s₁
  set W := l1Width M b logk r₁ s₁
  have hSpos : 0 < S := by
    dsimp only [S]; rw [l1EffSum_eq]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hS_le2 : S ≤ 2 := by
    dsimp only [S]; rw [l1EffSum_eq]
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ hMpos]
    have h1 : (r₁ : ℝ) ≤ M := by exact_mod_cast hr₁
    have h2 : (s₁ : ℝ) ≤ M := by exact_mod_cast hs₁
    linarith
  have hWpos : 0 < W := by dsimp only [W]; rw [l1Width_eq]; positivity
  have hW_le : W ≤ 3000 * Real.sqrt (logk / (M : ℝ)) := by
    dsimp only [W]; rw [l1Width_eq]
    calc 2048 * Real.sqrt (S * logk / (M : ℝ))
        ≤ 2048 * Real.sqrt (2 * (logk / (M : ℝ))) := by
          gcongr; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hS_le2 (by positivity)
      _ = (2048 * Real.sqrt 2) * Real.sqrt (logk / (M : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 3000 * Real.sqrt (logk / (M : ℝ)) := by
          have hsq2 : Real.sqrt 2 ≤ 29 / 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          exact mul_le_mul_of_nonneg_right (by linarith only [hsq2])
            (Real.sqrt_nonneg (logk / (M : ℝ)))
  have hsplit : (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
              l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
            (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
        |(P a).toReal - (Q a).toReal| =
      (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
          (l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) -
            |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) +
      ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) -
        |(P a).toReal - (Q a).toReal|) := by
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
              l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
            (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) =
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
            (l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) -
              |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) +
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have h1 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
          (l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) -
            |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
      6 * W * (k : ℝ) ^ (1 / 25 : ℝ) := by
    have htot : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal = 1 := by
      simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
    have hpt1 : ∀ x₂ y₂ : Fin M → Fin k,
        |(iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
            (l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) -
              |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
        (iid P M x₂).toReal * (iid Q M y₂).toReal * (6 * W * (k : ℝ) ^ (1 / 25 : ℝ)) := by
      intro x₂ y₂
      rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      by_cases hg : l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) = 0
      · rw [hg, zero_mul, abs_zero]; positivity
      · have hd : |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| ≤
        4 * (M : ℝ) * W := by
          have hlt : (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) /
              (4 * W) < 1 := by
            by_contra hge; push Not at hge; dsimp only [W] at hge
            exact hg (by rw [l1GateClose_eq, l1Ramp_eq_zero hge, zero_mul])
          linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hlt)]
        have hs : (pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ) ≤
          128 * (M : ℝ) * S := by
          have hlt : (((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) / (M : ℝ)) /
              (128 * S) < 1 := by
            by_contra hge; push Not at hge; dsimp only [S] at hge
            exact hg (by rw [l1GateClose_eq, l1Ramp_eq_zero hge, mul_zero])
          linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hlt)]
        have hWsq : W ^ 2 = (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) := by
          dsimp only [W]; rw [l1Width_eq, mul_pow, Real.sq_sqrt (by positivity)]
        have hsum_cond : ((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) *
            (2 * (L : ℝ)) ≤ 25 * (M : ℝ) ^ 2 * W ^ 2 := by
          have ha1 : ((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) * (2 * (L : ℝ)) ≤
              (128 * (M : ℝ) * S) * (logk / 400) := by gcongr; linarith
          have ha2 : (M : ℝ) ^ 2 * W ^ 2 = (2048 : ℝ) ^ 2 * ((M : ℝ) * S * logk) := by
            rw [hWsq]; field_simp [hMpos.ne']
          have hnn : 0 ≤ (M : ℝ) * S * logk := by positivity
          calc ((pairedPosCount x₂ y₂ a : ℝ) + (pairedNegCount x₂ y₂ a : ℝ)) * (2 * (L : ℝ))
              ≤ (128 / 400 : ℝ) * ((M : ℝ) * S * logk) := by linarith only [ha1]
            _ ≤ 25 * ((2048 : ℝ) ^ 2 * ((M : ℝ) * S * logk)) := by
                have hle : (128 / 400 : ℝ) ≤ 25 * (2048 : ℝ) ^ 2 := by norm_num
                have := mul_le_mul_of_nonneg_right hle hnn; linarith only [this]
            _ = 25 * (M : ℝ) ^ 2 * W ^ 2 := by rw [← ha2]; ring
        have hpC := abs_l1PolyClose_le hk hM h4L hL hWpos
          (by linarith only [hd, mul_pos hMpos hWpos]) hsum_cond
        have hemp : |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ) ≤
          4 * W := by
          rw [div_le_iff₀ hMpos]; linarith
        have hg_bd : |l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a)
          (pairedNegCount x₂ y₂ a)| ≤ 1 := by
          rw [l1GateClose_eq]
          have ha := l1Ramp_bounds ((|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
            (M : ℝ)) / (4 * W))
          have hb' := l1Ramp_bounds ((((pairedPosCount x₂ y₂ a : ℝ) +
            (pairedNegCount x₂ y₂ a : ℝ)) /
            (M : ℝ)) / (128 * S))
          rw [abs_of_nonneg (mul_nonneg ha.1 hb'.1)]
          exact (mul_le_mul ha.2 hb'.2 hb'.1 zero_le_one).trans_eq (one_mul 1)
        rw [abs_mul]
        calc |l1GateClose M b logk r₁ s₁ _ _| * |l1PolyClose M L W _ _ - _|
            ≤ 1 * (|l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)| +
                |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) := by
              refine mul_le_mul hg_bd ?_ (abs_nonneg _) (by norm_num)
              have hnn : 0 ≤ |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
                  (M : ℝ) := div_nonneg (abs_nonneg _) hMpos.le
              have := abs_sub (l1PolyClose M L W (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a))
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))
              rwa [abs_of_nonneg hnn] at this
          _ ≤ 2 * W * (k : ℝ) ^ (1 / 25 : ℝ) + 4 * W * (k : ℝ) ^ (1 / 25 : ℝ) := by
              rw [one_mul]
              exact add_le_add (hpC.trans (mul_le_mul_of_nonneg_left hk_pow_le (by positivity)))
                (hemp.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * W) hk1_le))
          _ = 6 * W * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x₂ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₂ _ => hpt1 x₂ y₂)).trans_eq ?_)
    simp_rw [← Finset.sum_mul, htot, one_mul]
  have h2 := abs_sum_paired_iid_emp_sub_le (M := M) (by omega) P Q a
  have h2_le : Real.sqrt (((P a).toReal + (Q a).toReal) / (M : ℝ)) ≤
      Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by
    have hp1 : (P a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
    have hq1 : (Q a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one Q a)
    calc Real.sqrt (((P a).toReal + (Q a).toReal) / (M : ℝ))
        ≤ Real.sqrt (logk / (M : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hp1, hq1,
            hlog]) hMpos.le)
      _ ≤ Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hk1_le
  have h1_le : 6 * W * (k : ℝ) ^ (1 / 25 : ℝ) ≤
      18000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hW_le (by norm_num : (0 : ℝ) ≤ 6)
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ))
    linarith only [this]
  have hnn : 0 ≤ Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by positivity
  exact (abs_add_le _ _).trans (by linarith only [h1, h1_le, h2, h2_le, hnn])


end

end Papers.arxiv_2403_09033
