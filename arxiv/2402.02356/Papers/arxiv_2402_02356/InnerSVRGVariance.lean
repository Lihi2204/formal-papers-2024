/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.InnerSVRGConsensus
public import Papers.arxiv_2402_02356.InnerSVRGMeasures
public import Papers.arxiv_2402_02356.InnerSVRGTrace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space

/-!
# SVRG Inner-Loop Descent, Variance Bound, and Potential Constant `innerJ` (`arXiv:2402.02356v1`)

Proves the pointwise and expected inner-loop one-step descent lemmas (`inner_lemma_2_pointwise`,
`inner_lemma_2`), the variance-reduction estimate `variance_lemma`, and defines the inner-loop
consensus weighting constant `innerJ`.

## Main declarations

* `inner_lemma_2_pointwise`, `inner_lemma_2`: one-step composite suboptimality bound valid for
  all `σ_f ≥ 0, σ_ψ ≥ 0` (`σ_f + σ_ψ > 0`) under `η ≤ 1 / (4 * P.L)` without dividing by `σ_f`.
* `variance_lemma`: `𝔼[‖s̄^t - ∇f(w̄^t)‖²]` bounded with `P.ℓ₂²` off consensus and `P.ℓ₁ * P.ℓ₂`
  on average-iterate displacement `w̄^t - w̄^0`.
* `innerJ`, `innerJ_def`, `innerJ_pos`: non-singular inner-loop consensus weight `J`.

## Source correspondence

* `appendix.tex:348-421`: `inner_lemma_2`.
* `appendix.tex:423-456`: `variance_lemma`.
* `appendix.tex:459`: `innerJ`.

## Formalization Notes

* `appendix.tex:353, 400`: the source divides by `σ_f`, which fails when `σ_f = 0, σ_ψ > 0`.
  Splitting `w̄^t - u = (w̄^t - w̄^{t+1}) + (w̄^{t+1} - u)` and shifting half of
  `(σ_f / 2) ‖w̄^t - u‖²` to `w̄^{t+1}` under `η ≤ 1 / (4 * P.L)` yields `(totalStrong P)⁻¹`
  cleanly for all `σ_f ≥ 0`.
* `appendix.tex:425, 444`: replaces invalid off-consensus `ℓ₁ ℓ₂` by `P.ℓ₂²`, retaining
  `3 * P.ℓ₁ * P.ℓ₂ / b` on `‖w̄^t - w̄^0‖²`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section DescentAndVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma inner_le_half_mul_add_div {a : ℝ} (ha : 0 < a) (x y : H) :
    ⟪x, y⟫ ≤ a / 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 / (2 * a) := by
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsq : 0 ≤ (Real.sqrt a * ‖x‖ - (Real.sqrt a)⁻¹ * ‖y‖) ^ 2 := sq_nonneg _
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsi : (Real.sqrt a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, hsa]
  have hmul : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne'
  rw [sub_sq, mul_pow, mul_pow, hsa, hsi] at hsq
  have hmid : 2 * (Real.sqrt a * ‖x‖) * ((Real.sqrt a)⁻¹ * ‖y‖) = 2 * (‖x‖ * ‖y‖) := by
    calc 2 * (Real.sqrt a * ‖x‖) * ((Real.sqrt a)⁻¹ * ‖y‖)
        = 2 * (Real.sqrt a * (Real.sqrt a)⁻¹) * (‖x‖ * ‖y‖) := by ring
      _ = 2 * (‖x‖ * ‖y‖) := by rw [hmul, mul_one]
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ a * ‖x‖ ^ 2 + a⁻¹ * ‖y‖ ^ 2 := by linarith
  have hdiv : a⁻¹ * ‖y‖ ^ 2 = 2 * (‖y‖ ^ 2 / (2 * a)) := by
    field_simp [ha.ne']
  linarith

private lemma norm_inv_card_smul_sum_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (f : Fin k → E) :
    ‖(k : ℝ)⁻¹ • ∑ i : Fin k, f i‖ ^ 2 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖f i‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow]
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ ‖f i‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have h1 := mul_le_mul_of_nonneg_left (hnorm.trans hcs) (sq_nonneg ((k : ℝ)⁻¹))
  refine h1.trans_eq ?_
  field_simp [hk_pos.ne']

private lemma norm_add_two_sq_v {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_three_sq_v {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- Pointwise inner-loop step bound (`appendix.tex:361-420`, repaired for `σ_f = 0` and
off-consensus `P.ℓ₂²`) for any step vectors `w, s` and comparator `u : H`. -/
theorem inner_lemma_2_pointwise [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) (w s : PiLp 2 fun _ : Fin m ↦ H) (u : H) :
    let wTilde : PiLp 2 fun _ : Fin m ↦ H := aggProx P.ψ η hη.le (w - η • s)
    let wNext : PiLp 2 fun _ : Fin m ↦ H := fastMix P.W P.hW_gm.isHermitian wTilde M
    let wBar : H := TauCeti.finiteMean ℝ w
    let sBar : H := TauCeti.finiteMean ℝ s
    let wBarNext : H := TauCeti.finiteMean ℝ wNext
    compObj P wBarNext - compObj P u ≤
      ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i) - sBar, wBar - u⟫ +
        4 * η * ‖sBar - globalGrad P wBar‖ ^ 2 +
        ‖u - wBar‖ ^ 2 / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * ‖u - wBarNext‖ ^ 2 +
        ((4 * η + 1 / 2) / m) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 +
        ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
          ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
  intro wTilde wNext wBar sBar wBarNext
  have := P.hW_gm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have h1 : wBarNext = u := Subsingleton.elim _ _
    have h2 : wBar = u := Subsingleton.elim _ _
    rw [h1, h2]
    simp only [sub_self, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, mul_zero, sub_zero, zero_add]
    positivity
  · have hσL : P.σf ≤ P.L := P.hf_strong.le_of_hasLipschitzGrad P.hf_smooth
    have hL_pos : 0 < P.L := P.hL_pos
    have hLη : P.L ≤ 1 / (4 * η) := by
      have h1 : η * (4 * P.L) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * P.L)).mp hηL
      rw [le_div_iff₀ (by positivity : 0 < 4 * η)]
      linarith
    have hsmooth := (globalSmooth_hasLipschitzGrad P).apply_le_add_inner_add_div_norm_sq
      wBar wBarNext
    have hstrong := P.hf_strong.add_inner_add_half_le_of_hasFDerivAt
      ((globalSmooth_hasLipschitzGrad P).hasFDerivAt wBar) u
    change globalSmooth P wBar + ⟪globalGrad P wBar, u - wBar⟫ + P.σf / 2 * ‖u - wBar‖ ^ 2 ≤
      globalSmooth P u at hstrong
    have hmean_next : wBarNext = TauCeti.finiteMean ℝ wTilde :=
      finiteMean_fastMix P.hW_gm.isHermitian wTilde M
    have hψ_jensen : P.ψ wBarNext ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, P.ψ (wTilde i) := by
      have hsum1 : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hm_pos.ne']
      have hmap : P.ψ (∑ i : Fin m, (m : ℝ)⁻¹ • wTilde i) ≤
          ∑ i : Fin m, (m : ℝ)⁻¹ • P.ψ (wTilde i) :=
        (ψ_convex P).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hsum1
          (fun _ _ ↦ mem_univ _)
      have hpt : ∑ i : Fin m, (m : ℝ)⁻¹ • wTilde i = wBarNext := by
        have hfm := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) wTilde
        rw [Fintype.card_fin] at hfm
        rw [← Finset.smul_sum, ← hfm, hmean_next]
      rw [hpt] at hmap
      simp_rw [smul_eq_mul, ← Finset.mul_sum] at hmap
      exact hmap
    have hgrad_avg : ⟪globalGrad P wBar, wBar - u⟫ =
        (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪globalGrad P wBar, w i - u⟫ := by
      have hdiff : wBar - u = (m : ℝ)⁻¹ • ∑ i : Fin m, (w i - u) := by
        have hfm := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) w
        rw [Fintype.card_fin] at hfm
        dsimp only [wBar]
        rw [hfm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      rw [hdiff, real_inner_smul_right, inner_sum]
    have hmd_sum : (m : ℝ)⁻¹ * ∑ i : Fin m, (⟪s i, w i - u⟫ + P.ψ (wTilde i) - P.ψ u) ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          (⟪s i, w i - wTilde i⟫ + ‖u - w i‖ ^ 2 / (2 * η) -
            (1 + P.σψ * η) * ‖u - wTilde i‖ ^ 2 / (2 * η) - ‖w i - wTilde i‖ ^ 2 / (2 * η)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm_pos.le)
      exact (mirror_desc P.hψ_strong P.hψ_cont hη P.hσψ_nonneg (s i) (w i) u).1
    have hcomb1 : compObj P wBarNext - compObj P u ≤
        ⟪globalGrad P wBar - sBar, wBar - u⟫ +
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ +
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i - globalGrad P wBar, w i - wTilde i⟫ +
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - w i‖ ^ 2 / (2 * η) -
          (1 + P.σψ * η) / (2 * η) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - wTilde i‖ ^ 2) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (2 * η) -
          P.σf / 2 * ‖wBar - u‖ ^ 2 +
          P.L / 2 * ‖wBarNext - wBar‖ ^ 2 := by
      have hgrad_split : ⟪globalGrad P wBar, wBar - u⟫ =
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i, w i - u⟫ +
            ⟪globalGrad P wBar - sBar, wBar - u⟫ +
            (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ := by
        have hsum_id : ∑ i : Fin m, ⟪globalGrad P wBar, w i - u⟫ =
            ∑ i : Fin m, ⟪s i, w i - u⟫ + ∑ i : Fin m, ⟪globalGrad P wBar - sBar, w i - u⟫ +
              ∑ i : Fin m, ⟪sBar - s i, w i - u⟫ := by
          simp only [← Finset.sum_add_distrib, ← inner_add_left]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; abel
        have hbar_id : (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪globalGrad P wBar - sBar, w i - u⟫ =
            ⟪globalGrad P wBar - sBar, wBar - u⟫ := by
          have hdiff : wBar - u = (m : ℝ)⁻¹ • ∑ i : Fin m, (w i - u) := by
            have hfm := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) w
            rw [Fintype.card_fin] at hfm
            dsimp only [wBar]
            rw [hfm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
          rw [hdiff, real_inner_smul_right, inner_sum]
        have horth : ∑ i : Fin m, ⟪sBar - s i, w i - u⟫ =
            ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ := by
          have h0 : ∑ i : Fin m, ⟪sBar - s i, wBar - u⟫ = 0 := by
            have hs0 : ∑ i : Fin m, (sBar - s i) = 0 := by
              have h := TauCeti.sum_sub_finiteMean (R := ℝ) s
              dsimp only [sBar]
              rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
              simpa [neg_sub] using h
            rw [← sum_inner, hs0, inner_zero_left]
          calc ∑ i : Fin m, ⟪sBar - s i, w i - u⟫
              = ∑ i : Fin m, ⟪sBar - s i, (w i - wBar) + (wBar - u)⟫ :=
                Finset.sum_congr rfl fun i _ ↦ by congr 1; abel
            _ = ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ +
                  ∑ i : Fin m, ⟪sBar - s i, wBar - u⟫ := by
                simp only [inner_add_right, Finset.sum_add_distrib]
            _ = ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ := by rw [h0, add_zero]
        rw [hgrad_avg, hsum_id, mul_add, mul_add, hbar_id, horth]
      have hnext_inner : (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i, w i - wTilde i⟫ +
            ⟪globalGrad P wBar, wBarNext - wBar⟫ =
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i - globalGrad P wBar, w i - wTilde i⟫ := by
        have hwb : wBarNext - wBar = (m : ℝ)⁻¹ • ∑ i : Fin m, (wTilde i - w i) := by
          have hfm1 := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) wTilde
          have hfm2 := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) w
          rw [Fintype.card_fin] at hfm1 hfm2
          dsimp only [wBar]
          rw [hmean_next, hfm1, hfm2, ← smul_sub, ← Finset.sum_sub_distrib]
        rw [hwb, real_inner_smul_right, inner_sum]
        have hneg : ∑ i : Fin m, ⟪globalGrad P wBar, wTilde i - w i⟫ =
            -∑ i : Fin m, ⟪globalGrad P wBar, w i - wTilde i⟫ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← inner_neg_right, neg_sub]
        rw [hneg, mul_neg, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sub_left]
      have hψ_diff : P.ψ wBarNext - P.ψ u ≤
          (m : ℝ)⁻¹ * ∑ i : Fin m, (P.ψ (wTilde i) - P.ψ u) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        have hc : (m : ℝ)⁻¹ * ((m : ℝ) * P.ψ u) = P.ψ u := by field_simp [hm_pos.ne']
        linarith [hψ_jensen, hc]
      have hu_rew : ⟪globalGrad P wBar, u - wBar⟫ = -⟪globalGrad P wBar, wBar - u⟫ := by
        rw [← inner_neg_right, neg_sub]
      have hnorm_rev_u : ‖wBar - u‖ = ‖u - wBar‖ := norm_sub_rev wBar u
      have hmd_rew : (m : ℝ)⁻¹ * ∑ i : Fin m, (⟪s i, w i - u⟫ + P.ψ (wTilde i) - P.ψ u) =
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i, w i - u⟫ +
            (m : ℝ)⁻¹ * ∑ i : Fin m, (P.ψ (wTilde i) - P.ψ u) := by
        simp only [sub_eq_add_neg, add_assoc, Finset.sum_add_distrib, mul_add]
      have hrhs_rew : (m : ℝ)⁻¹ * ∑ i : Fin m,
            (⟪s i, w i - wTilde i⟫ + ‖u - w i‖ ^ 2 / (2 * η) -
              (1 + P.σψ * η) * ‖u - wTilde i‖ ^ 2 / (2 * η) - ‖w i - wTilde i‖ ^ 2 / (2 * η)) =
          (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i, w i - wTilde i⟫ +
            (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - w i‖ ^ 2 / (2 * η) -
            (1 + P.σψ * η) / (2 * η) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - wTilde i‖ ^ 2) -
            (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (2 * η) := by
        have hs : ∑ i : Fin m, (1 + P.σψ * η) * ‖u - wTilde i‖ ^ 2 / (2 * η) =
            ((1 + P.σψ * η) / (2 * η)) * ∑ i : Fin m, ‖u - wTilde i‖ ^ 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          ring
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
        ring
      rw [compObj_def, compObj_def, hnorm_rev_u]
      rw [hu_rew] at hstrong
      rw [hmd_rew, hrhs_rew] at hmd_sum
      linarith [hsmooth, hstrong, hψ_diff, hgrad_split, hmd_sum, hnext_inner]
    have hu_w_id : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - w i‖ ^ 2 =
        ‖u - wBar‖ ^ 2 + (m : ℝ)⁻¹ * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
      have hpt : ∀ i : Fin m, ‖u - w i‖ ^ 2 =
          ‖u - wBar‖ ^ 2 + 2 * ⟪u - wBar, wBar - w i⟫ + ‖w i - wBar‖ ^ 2 := fun i ↦ by
        have hid : u - w i = (u - wBar) + (wBar - w i) := by abel
        rw [hid, norm_add_sq_real, norm_sub_rev wBar (w i)]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hzero : ∑ i : Fin m, ⟪u - wBar, wBar - w i⟫ = 0 := by
        have hs0 : ∑ i : Fin m, (wBar - w i) = 0 := by
          have h := TauCeti.sum_sub_finiteMean (R := ℝ) w
          dsimp only [wBar]
          rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
          simpa [neg_sub] using h
        rw [← inner_sum, hs0, inner_zero_right]
      have hvec : ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 =
          ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hzero, mul_zero, add_zero, mul_add, hvec]
      congr 1
      field_simp [hm_pos.ne']
    have hu_next_le : ‖u - wBarNext‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - wTilde i‖ ^ 2 := by
      have hid : u - wBarNext = (m : ℝ)⁻¹ • ∑ i : Fin m, (u - wTilde i) := by
        rw [hmean_next, TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      rw [hid]
      exact norm_inv_card_smul_sum_sq_le P.hm _
    have hnext_diff_le : ‖wBarNext - wBar‖ ^ 2 ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 := by
      have hid : wBarNext - wBar = (m : ℝ)⁻¹ • ∑ i : Fin m, (wTilde i - w i) := by
        have hfm1 := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) wTilde
        have hfm2 := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) w
        rw [Fintype.card_fin] at hfm1 hfm2
        dsimp only [wBar]
        rw [hmean_next, hfm1, hfm2, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hid]
      simpa [norm_sub_rev] using norm_inv_card_smul_sum_sq_le P.hm (fun i ↦ wTilde i - w i)
    set eDet : H := globalGrad P wBar - (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i)
    have heDet_sq : ‖eDet‖ ^ 2 ≤ (P.ℓ₂ ^ 2 / m) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 :=
      decentral_grad_sq P w
    have hsplit_e : ⟪globalGrad P wBar - sBar, wBar - u⟫ =
        ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i) - sBar, wBar - u⟫ +
          ⟪eDet, wBar - wBarNext⟫ + ⟪eDet, wBarNext - u⟫ := by
      have hid1 : globalGrad P wBar - sBar =
          ((m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w i) - sBar) + eDet := by
        dsimp only [eDet]; abel
      rw [hid1, inner_add_left]
      have hid2 : wBar - u = (wBar - wBarNext) + (wBarNext - u) := by abel
      conv_lhs => arg 2; rw [hid2, inner_add_right]
      ring
    have he1 : ⟪eDet, wBar - wBarNext⟫ ≤
        2 * η * ‖eDet‖ ^ 2 + ‖wBarNext - wBar‖ ^ 2 / (8 * η) := by
      have h := inner_le_half_mul_add_div (by positivity : 0 < 4 * η) eDet (wBar - wBarNext)
      rw [norm_sub_rev wBar wBarNext] at h
      refine h.trans_eq ?_
      ring
    have he2 : ⟪eDet, wBarNext - u⟫ ≤
        (2 / totalStrong P) * ‖eDet‖ ^ 2 + (totalStrong P / 8) * ‖u - wBarNext‖ ^ 2 := by
      have h := inner_le_half_mul_add_div (by positivity : 0 < 4 / totalStrong P) eDet
        (wBarNext - u)
      rw [norm_sub_rev wBarNext u] at h
      have hc1 : (4 / totalStrong P) / 2 = 2 / totalStrong P := by ring
      have hc2 : ‖u - wBarNext‖ ^ 2 / (2 * (4 / totalStrong P)) =
          (totalStrong P / 8) * ‖u - wBarNext‖ ^ 2 := by
        field_simp [hσ_pos.ne']
        ring
      rw [hc1, hc2] at h
      exact h
    have hσf_shift : -(P.σf / 2) * ‖wBar - u‖ ^ 2 ≤
        -(P.σf / 4) * ‖u - wBarNext‖ ^ 2 + (P.σf / 2) * ‖wBarNext - wBar‖ ^ 2 := by
      have htri : ‖u - wBarNext‖ ^ 2 ≤ 2 * ‖wBar - u‖ ^ 2 + 2 * ‖wBarNext - wBar‖ ^ 2 := by
        have hid : u - wBarNext = (u - wBar) + (wBar - wBarNext) := by abel
        rw [hid]
        simpa [norm_sub_rev u wBar, norm_sub_rev wBar wBarNext] using
          norm_add_two_sq_v (u - wBar) (wBar - wBarNext)
      have hmul := mul_le_mul_of_nonneg_left htri
        (div_nonneg P.hσf_nonneg (by norm_num : (0 : ℝ) ≤ 4))
      linarith
    have hcross_s : (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ ≤
        (1 / (2 * m)) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 +
          (1 / (2 * m)) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
      have hpt : ∑ i : Fin m, ⟪sBar - s i, w i - wBar⟫ ≤
          (1 / 2 : ℝ) * ∑ i : Fin m, ‖s i - sBar‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := inner_le_half_mul_add_div one_pos (sBar - s i) (w i - wBar)
        rw [norm_sub_rev sBar (s i)] at h
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hm_pos.le)
      have hsvec : ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 =
          ∑ i : Fin m, ‖s i - sBar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      have hwvec : ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 =
          ∑ i : Fin m, ‖w i - wBar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hsvec, hwvec]
      refine hm1.trans_eq ?_
      ring
    have hgrad_err : (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪s i - globalGrad P wBar, w i - wTilde i⟫ ≤
        (4 * η / m) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 +
          4 * η * ‖sBar - globalGrad P wBar‖ ^ 2 +
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (8 * η) := by
      have hpt : ∑ i : Fin m, ⟪s i - globalGrad P wBar, w i - wTilde i⟫ ≤
          2 * η * ∑ i : Fin m, ‖s i - globalGrad P wBar‖ ^ 2 +
            ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (8 * η) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := inner_le_half_mul_add_div (by positivity : 0 < 4 * η)
          (s i - globalGrad P wBar) (w i - wTilde i)
        rw [show (4 * η) / 2 = 2 * η by ring, show 2 * (4 * η) = 8 * η by ring] at h
        exact h
      have hs_split : ∑ i : Fin m, ‖s i - globalGrad P wBar‖ ^ 2 ≤
          2 * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 +
            2 * m * ‖sBar - globalGrad P wBar‖ ^ 2 := by
        have hvec : ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 =
            ∑ i : Fin m, ‖s i - sBar‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
        have hsum2 : ∑ i : Fin m, ‖s i - globalGrad P wBar‖ ^ 2 ≤
            ∑ i : Fin m, (2 * ‖s i - sBar‖ ^ 2 + 2 * ‖sBar - globalGrad P wBar‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hid : s i - globalGrad P wBar = (s i - sBar) + (sBar - globalGrad P wBar) := by abel
          rw [hid]
          exact norm_add_two_sq_v (s i - sBar) (sBar - globalGrad P wBar)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← hvec] at hsum2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hm_pos.le)
      have hs2 := mul_le_mul_of_nonneg_left hs_split (by positivity : 0 ≤ (m : ℝ)⁻¹ * (2 * η))
      have hcomb : (m : ℝ)⁻¹ * (2 * η * ∑ i : Fin m, ‖s i - globalGrad P wBar‖ ^ 2 +
            ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (8 * η)) =
          ((m : ℝ)⁻¹ * (2 * η)) * ∑ i : Fin m, ‖s i - globalGrad P wBar‖ ^ 2 +
            (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (8 * η) := by ring
      rw [hcomb] at hmul
      refine (hmul.trans (add_le_add hs2 le_rfl)).trans_eq ?_
      field_simp [hm_pos.ne']
      ring
    have hL_abs : (P.L / 2) * ‖wBarNext - wBar‖ ^ 2 + (P.σf / 2) * ‖wBarNext - wBar‖ ^ 2 +
          ‖wBarNext - wBar‖ ^ 2 / (8 * η) ≤
        (3 / (8 * η)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2) := by
      have hcoef : P.L / 2 + P.σf / 2 + 1 / (8 * η) ≤ 3 / (8 * η) := by
        have hc1 : P.L / 2 + P.σf / 2 ≤ P.L := by linarith
        have hc2 : P.L ≤ 2 / (8 * η) := by
          refine hLη.trans_eq ?_
          field_simp [hη.ne']
          ring
        linarith [show 2 / (8 * η) + 1 / (8 * η) = 3 / (8 * η) by ring]
      have hm1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖wBarNext - wBar‖)
      have hmain := hm1.trans (mul_le_mul_of_nonneg_left hnext_diff_le (by positivity))
      refine hmain.trans_eq' ?_
      ring
    have hcancel_wt : (3 / (8 * η)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2) +
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (8 * η) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖w i - wTilde i‖ ^ 2 / (2 * η) = 0 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
      ring
    have hstrong_next :
        -((1 + P.σψ * η) / (2 * η) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - wTilde i‖ ^ 2)) ≤
        -((1 + P.σψ * η) / (2 * η) * ‖u - wBarNext‖ ^ 2) := by
      have hσψ : 0 ≤ P.σψ := P.hσψ_nonneg
      refine neg_le_neg (mul_le_mul_of_nonneg_left hu_next_le (by positivity))
    have hstrong_comb : -((1 + P.σψ * η) / (2 * η) * ‖u - wBarNext‖ ^ 2) -
          (P.σf / 4) * ‖u - wBarNext‖ ^ 2 + (totalStrong P / 8) * ‖u - wBarNext‖ ^ 2 =
        -(1 / (2 * η) + P.σf / 8 + (P.σψ * 3 / 8)) * ‖u - wBarNext‖ ^ 2 := by
      rw [totalStrong_def]
      field_simp [hη.ne']
      ring
    have hstrong_final : -(1 / (2 * η) + P.σf / 8 + (P.σψ * 3 / 8)) * ‖u - wBarNext‖ ^ 2 ≤
        -(1 / (2 * η) + totalStrong P / 8) * ‖u - wBarNext‖ ^ 2 := by
      rw [totalStrong_def]
      have hcoef : P.σf / 8 + P.σψ / 8 ≤ P.σf / 8 + P.σψ * 3 / 8 := by linarith [P.hσψ_nonneg]
      have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖u - wBarNext‖)
      linarith
    have h_u_w_div : ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u - w i‖ ^ 2 / (2 * η)) =
        ‖u - wBar‖ ^ 2 / (2 * η) +
          1 / (2 * m * η) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hu2 := congrArg (· * (2 * η)⁻¹) hu_w_id
      rw [← mul_assoc, hu2]
      field_simp [hm_pos.ne', hη.ne']
    have he_det_comb : 2 * η * ‖eDet‖ ^ 2 + (2 / totalStrong P) * ‖eDet‖ ^ 2 ≤
        ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m) *
          ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left heDet_sq (by positivity : 0 ≤ 2 * η + 2 / totalStrong P)
      refine (hm.trans_eq (by ring)).trans_eq' (by ring)
    have hs_coeff : (4 * η / m) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 +
          (1 / (2 * m)) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 =
        ((4 * η + 1 / 2) / m) * ‖s - WithLp.toLp 2 (fun _ : Fin m ↦ sBar)‖ ^ 2 := by ring
    have hw_coeff : ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m) *
            ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 +
          (1 / (2 * m * η)) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 +
          (1 / (2 * m)) * ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 =
        ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
          ‖w - WithLp.toLp 2 (fun _ : Fin m ↦ wBar)‖ ^ 2 := by
      rw [← add_mul, ← add_mul]
      congr 1
      field_simp [hm_pos.ne', hη.ne']
      ring
    linarith [hcomb1, h_u_w_div, hsplit_e, he1, he2, hσf_shift, hcross_s, hgrad_err, hL_abs,
      hcancel_wt, hstrong_next, hstrong_comb, hstrong_final, he_det_comb, hs_coeff, hw_coeff]

/-- **Expected one-step descent (`appendix.tex:348`, `inner_lemma_2`)**, repaired for `σ_f = 0`
under `η ≤ 1 / (4 * P.L)` and off-consensus `P.ℓ₂²`. -/
theorem inner_lemma_2 [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    (u : H) (t : ℕ) :
    let w := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ)
    let s := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ)
    let wBar := fun k ξ ↦ TauCeti.finiteMean ℝ (w ξ k)
    let sBar := fun ξ ↦ TauCeti.finiteMean ℝ (s ξ t)
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        (compObj P (wBar (t + 1) ξ) - compObj P u) ∂unifTapeMeasure (t + 1) m b n ≤
      4 * η * ∫ ξ, ‖sBar ξ - globalGrad P (wBar t ξ)‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        (∫ ξ, ‖u - wBar t ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) *
          ∫ ξ, ‖u - wBar (t + 1) ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        ((4 * η + 1 / 2) / m) *
          ∫ ξ, ‖s ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar ξ)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
        ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
          ∫ ξ, ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n := by
  intro w s wBar sBar
  have := P.hW_gm
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hpt : ∀ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      compObj P (wBar (t + 1) ξ) - compObj P u ≤
        ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w ξ t i) - sBar ξ, wBar t ξ - u⟫ +
          4 * η * ‖sBar ξ - globalGrad P (wBar t ξ)‖ ^ 2 +
          ‖u - wBar t ξ‖ ^ 2 / (2 * η) -
          (1 / (2 * η) + totalStrong P / 8) * ‖u - wBar (t + 1) ξ‖ ^ 2 +
          ((4 * η + 1 / 2) / m) * ‖s ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar ξ)‖ ^ 2 +
          ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
            ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2 := fun ξ ↦ by
    simpa [w, s, wBar, sBar, innerW_succ] using
      inner_lemma_2_pointwise P hη hηL M (w ξ t) (s ξ t) u
  have hint := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
    Integrable.of_finite Integrable.of_finite hpt
  have hzero : ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w ξ t i) - sBar ξ, wBar t ξ - u⟫
      ∂unifTapeMeasure (t + 1) m b n = 0 := by
    cases t with
    | zero =>
      refine integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hs0 : sBar ξ = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i) := by
        dsimp only [sBar, s]
        rw [innerS_zero, finiteMean_fastMix P.hW_gm.isHermitian sInit M, hmean_s, hmean_mu]
      have hw0 : w ξ 0 = w0 := innerW_zero ..
      rw [hs0, hw0, sub_self, inner_zero_left]
      rfl
    | succ k =>
      have := isProbabilityMeasure_unifTapeMeasure (k + 1) m b P.hn
      have := isProbabilityMeasure_unifBatchMeasure m b P.hn
      rw [integral_unifTapeMeasure_succ (k + 1) m b P.hn]
      refine integral_eq_zero_of_ae (ae_of_all _ fun ξ₀ ↦ ?_)
      dsimp only
      have hw_indep : ∀ B : Fin m → Fin b → Fin n,
          w (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) (k + 1) =
            innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1) := fun B ↦
        (innerState_padTape_snoc P η hη.le M b w0 sInit muVec ξ₀ B).1
      set w1 := innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1)
      set w1Bar := TauCeti.finiteMean ℝ w1
      have hterm_eq : ∀ B : Fin m → Fin b → Fin n,
          ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w (Fin.snoc ξ₀ B) (k + 1) i) -
              sBar (Fin.snoc ξ₀ B),
            wBar (k + 1) (Fin.snoc ξ₀ B) - u⟫ =
          ⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w1 i) - sBar (Fin.snoc ξ₀ B), w1Bar - u⟫ :=
        fun B ↦ by simp only [wBar, hw_indep B]; rfl
      simp_rw [hterm_eq]
      rw [integral_inner_left Integrable.of_finite (w1Bar - u),
        integral_sub (integrable_const _) Integrable.of_finite,
        integral_const, probReal_univ, one_smul]
      have hunb := unbiased_innerS_step P η hη.le M hb w0 sInit muVec hmean_s hmean_mu ξ₀
      dsimp only [sBar, s]
      rw [hunb, sub_self, inner_zero_left]
      rfl
  have hint_rhs :
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          (⟪(m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w ξ t i) - sBar ξ, wBar t ξ - u⟫ +
            4 * η * ‖sBar ξ - globalGrad P (wBar t ξ)‖ ^ 2 +
            ‖u - wBar t ξ‖ ^ 2 / (2 * η) -
            (1 / (2 * η) + totalStrong P / 8) * ‖u - wBar (t + 1) ξ‖ ^ 2 +
            ((4 * η + 1 / 2) / m) * ‖s ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar ξ)‖ ^ 2 +
            ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
              ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2)
          ∂unifTapeMeasure (t + 1) m b n =
        4 * η * ∫ ξ, ‖sBar ξ - globalGrad P (wBar t ξ)‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          (∫ ξ, ‖u - wBar t ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) / (2 * η) -
          (1 / (2 * η) + totalStrong P / 8) *
            ∫ ξ, ‖u - wBar (t + 1) ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          ((4 * η + 1 / 2) / m) *
            ∫ ξ, ‖s ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ sBar ξ)‖ ^ 2
              ∂unifTapeMeasure (t + 1) m b n +
          ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) *
            ∫ ξ, ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
              ∂unifTapeMeasure (t + 1) m b n := by
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      hzero, zero_add]
    simp_rw [integral_const_mul, integral_div]
  rw [hint_rhs] at hint
  exact hint

/-- **Variance Lemma (`appendix.tex:423`, `variance_lemma`)**:
`𝔼[‖s̄^t - ∇f(w̄^t)‖²] ≤ (3 ℓ₂² / (m b) + ℓ₂² / m) 𝔼[‖w^t - 1 w̄^t‖²] +
  (3 ℓ₁ ℓ₂ / b) 𝔼[‖w̄^t - w̄^0‖²] + (3 ℓ₂² / (m b)) ‖w0 - 1 w̄^0‖²`. -/
theorem variance_lemma [CompleteSpace H] (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M : ℕ)
    {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    (t : ℕ) :
    let w := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerW P η hη M b w0 sInit muVec (padTape P.hn ξ)
    let s := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerS P η hη M b w0 sInit muVec (padTape P.hn ξ)
    let wBar := fun k ξ ↦ TauCeti.finiteMean ℝ (w ξ k)
    let sBar := fun ξ ↦ TauCeti.finiteMean ℝ (s ξ t)
    let w0Bar := TauCeti.finiteMean ℝ w0
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖sBar ξ - globalGrad P (wBar t ξ)‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n ≤
      (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) *
          ∫ ξ, ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
        (3 * P.ℓ₁ * P.ℓ₂ / b) *
          ∫ ξ, ‖wBar t ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
  intro w s wBar sBar w0Bar
  have := P.hW_gm
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  cases t with
  | zero =>
    have hpt : ∀ ξ : Fin 1 → Fin m → Fin b → Fin n,
        ‖sBar ξ - globalGrad P (wBar 0 ξ)‖ ^ 2 ≤
          (P.ℓ₂ ^ 2 / m) * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := fun ξ ↦ by
      have hs0 : sBar ξ = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i) := by
        dsimp only [sBar, s]
        rw [innerS_zero, finiteMean_fastMix P.hW_gm.isHermitian sInit M, hmean_s, hmean_mu]
      have hw0 : wBar 0 ξ = w0Bar := by simp [wBar, w, innerW_zero, w0Bar]
      rw [hs0, hw0, norm_sub_rev]
      exact decentral_grad_sq P w0
    have hm := integral_mono (μ := unifTapeMeasure 1 m b n)
      Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const, probReal_univ, one_smul] at hm
    have hw_eq : ∫ ξ : Fin 1 → Fin m → Fin b → Fin n,
        ‖w ξ 0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar 0 ξ)‖ ^ 2 ∂unifTapeMeasure 1 m b n =
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
      simp_rw [show ∀ ξ : Fin 1 → Fin m → Fin b → Fin n, w ξ 0 = w0 from fun _ ↦ innerW_zero ..,
        show ∀ ξ : Fin 1 → Fin m → Fin b → Fin n, wBar 0 ξ = w0Bar from
          fun _ ↦ by simp [wBar, w, innerW_zero, w0Bar],
        integral_const, probReal_univ, one_smul]
    have hD0 : ∫ ξ : Fin 1 → Fin m → Fin b → Fin n,
        ‖wBar 0 ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure 1 m b n = 0 := by
      simp [wBar, w, innerW_zero, w0Bar]
    rw [hw_eq, hD0, mul_zero, add_zero]
    have hcoeff : P.ℓ₂ ^ 2 / m ≤ 3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m :=
      le_add_of_nonneg_of_le (by positivity) le_rfl
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (sq_nonneg ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖)
    have hnonneg : 0 ≤ (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by positivity
    linarith [hm, hmul, hnonneg]
  | succ k =>
    have := isProbabilityMeasure_unifTapeMeasure (k + 1) m b P.hn
    have := isProbabilityMeasure_unifBatchMeasure m b P.hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have h_m_ge_1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
    rw [integral_unifTapeMeasure_succ (k + 1) m b P.hn]
    have hinner : ∀ ξ₀ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ∫ B, ‖sBar (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) -
              globalGrad P (wBar (k + 1) (Fin.snoc ξ₀ B))‖ ^ 2 ∂unifBatchMeasure m b n ≤
          (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) *
              ‖innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1) -
                WithLp.toLp 2 (fun _ : Fin m ↦
                  TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
                    (padTape P.hn ξ₀) (k + 1)))‖ ^ 2 +
            (3 * P.ℓ₁ * P.ℓ₂ / b) *
              ‖TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
                (padTape P.hn ξ₀) (k + 1)) - w0Bar‖ ^ 2 +
            (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
              ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := fun ξ₀ ↦ by
      set w1 := innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1)
      set w1Bar := TauCeti.finiteMean ℝ w1
      set locMean := (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w1 i)
      set eDet := locMean - globalGrad P w1Bar
      have hw_indep : ∀ B : Fin m → Fin b → Fin n,
          w (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) (k + 1) = w1 := fun B ↦
        (innerState_padTape_snoc P η hη M b w0 sInit muVec ξ₀ B).1
      have hs_eq : ∀ B : Fin m → Fin b → Fin n,
          sBar (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) =
            TauCeti.finiteMean ℝ (innerGradEst P b muVec w0 w1 B) := fun B ↦ by
        dsimp only [sBar, s]
        rw [finiteMean_innerS_eq P η hη M b w0 sInit muVec hmean_s _ (k + 1), innerV_succ,
          padTape_snoc_last, (innerState_padTape_snoc P η hη M b w0 sInit muVec ξ₀ B).1]
      set X : (Fin m → Fin b → Fin n) → H :=
        fun B ↦ TauCeti.finiteMean ℝ (innerGradEst P b muVec w0 w1 B) - locMean
      have hX_mean0 : ∫ B, X B ∂unifBatchMeasure m b n = 0 := by
        dsimp only [X]
        rw [integral_sub Integrable.of_finite (integrable_const _),
          integral_const, probReal_univ, one_smul, unbiased_innerGradEst P hb, hmean_mu]
        abel
      have hnorm_orth : ∀ B : Fin m → Fin b → Fin n,
          ‖sBar (Fin.snoc ξ₀ B) - globalGrad P (wBar (k + 1) (Fin.snoc ξ₀ B))‖ ^ 2 =
            ‖X B‖ ^ 2 + 2 * ⟪X B, eDet⟫ + ‖eDet‖ ^ 2 := fun B ↦ by
        have hwb : wBar (k + 1) (Fin.snoc ξ₀ B) = w1Bar := by
          dsimp only [wBar]; rw [hw_indep B]
        rw [hs_eq B, hwb]
        have hid : TauCeti.finiteMean ℝ (innerGradEst P b muVec w0 w1 B) - globalGrad P w1Bar =
            X B + eDet := by dsimp only [X, eDet]; abel
        rw [hid, norm_add_sq_real]
      simp_rw [hnorm_orth]
      rw [integral_add Integrable.of_finite (integrable_const _),
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_inner_left Integrable.of_finite eDet, hX_mean0, inner_zero_left, mul_zero,
        add_zero, integral_const, probReal_univ, one_smul]
      set d : Fin m → Fin n → H := fun i j ↦
        (P.gComp i j (w1 i) - P.gComp i j (w0 i)) - (localGrad P i (w1 i) - localGrad P i (w0 i))
      have hd0 : ∀ i : Fin m, ∑ j : Fin n, d i j = 0 := fun i ↦ by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          localGrad_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne',
          one_smul, sub_self]
      have hX_rew : ∀ B : Fin m → Fin b → Fin n,
          X B = ((m : ℝ) * b)⁻¹ • ∑ i : Fin m, ∑ r : Fin b, d i (B i r) := fun B ↦ by
        dsimp only [X, locMean]
        rw [TauCeti.finiteMean_eq_inv_smul_sum]
        simp only [Fintype.card_fin, innerGradEst_apply, Finset.sum_add_distrib, smul_add]
        have hmu : (m : ℝ)⁻¹ • ∑ i : Fin m, muVec i =
            (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i) := by
          have hfm := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) muVec
          rw [Fintype.card_fin] at hfm
          rw [← hfm, hmean_mu]
        have hsum_d : ∑ i : Fin m, ∑ r : Fin b, d i (B i r) =
            ∑ i : Fin m, ∑ r : Fin b, (P.gComp i (B i r) (w1 i) - P.gComp i (B i r) (w0 i)) -
              (b : ℝ) • ∑ i : Fin m, (localGrad P i (w1 i) - localGrad P i (w0 i)) := by
          simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_sub]
        rw [hmu, hsum_d, smul_sub, ← Finset.smul_sum, smul_smul, smul_smul]
        have hmb_cancel : ((m : ℝ) * b)⁻¹ * b = (m : ℝ)⁻¹ := by field_simp [hm_pos.ne', hb_pos.ne']
        have hmb_split : ((m : ℝ) * b)⁻¹ = (m : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
          field_simp [hm_pos.ne', hb_pos.ne']
        rw [hmb_cancel, hmb_split, ← smul_smul, Finset.sum_sub_distrib, smul_sub]
        abel
      have hX_sq : ∫ B, ‖X B‖ ^ 2 ∂unifBatchMeasure m b n =
          ((m : ℝ) ^ 2 * b)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d i j‖ ^ 2 := by
        simp_rw [hX_rew]
        exact integral_unifBatchMeasure_sum_norm_sq_eq P.hm hb P.hn d hd0
      have hd_var : ∀ i : Fin m,
          ∑ j : Fin n, ‖d i j‖ ^ 2 ≤
            ∑ j : Fin n, ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 := fun i ↦ by
        set a : Fin n → H := fun j ↦ P.gComp i j (w1 i) - P.gComp i j (w0 i)
        set aBar : H := localGrad P i (w1 i) - localGrad P i (w0 i)
        have ha_sum : ∑ j : Fin n, a j = (n : ℝ) • aBar := by
          simp only [a, aBar, localGrad_def, Finset.sum_sub_distrib, ← smul_sub]
          rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
        have hexp : ∑ j : Fin n, ‖a j - aBar‖ ^ 2 =
            ∑ j : Fin n, ‖a j‖ ^ 2 - (n : ℝ) * ‖aBar‖ ^ 2 := by
          have hpt : ∀ j : Fin n, ‖a j - aBar‖ ^ 2 =
              ‖a j‖ ^ 2 - 2 * ⟪a j, aBar⟫ + ‖aBar‖ ^ 2 := fun j ↦ norm_sub_sq_real _ _
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner,
            ha_sum, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
        change ∑ j : Fin n, ‖a j - aBar‖ ^ 2 ≤ ∑ j : Fin n, ‖a j‖ ^ 2
        rw [hexp]
        linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖aBar‖)]
      have h_gdiff : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
          3 * P.ℓ₂ ^ 2 * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 +
            3 * P.ℓ₁ * P.ℓ₂ * m * ‖w1Bar - w0Bar‖ ^ 2 +
            3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
        have hpt : ∀ i : Fin m, ∀ j : Fin n,
            ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
              3 * ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 +
                3 * ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2 +
                3 * ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 := fun i j ↦ by
          have hid : P.gComp i j (w1 i) - P.gComp i j (w0 i) =
              (P.gComp i j (w1 i) - P.gComp i j w1Bar) +
                (P.gComp i j w1Bar - P.gComp i j w0Bar) +
                (P.gComp i j w0Bar - P.gComp i j (w0 i)) := by abel
          rw [hid]
          exact norm_add_three_sq_v _ _ _
        have hsum_ij : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
              ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
            3 * (∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
                ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2) +
              3 * m * ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
                ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2) +
              3 * (∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
                ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2) := by
          have hle := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt i j)
              (inv_nonneg.mpr hn_pos.le)
          refine hle.trans_eq ?_
          simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          field_simp [hm_pos.ne']
        have h1l : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
              ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 ≤
            P.ℓ₂ ^ 2 * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 := by
          have hL2 : ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 =
              ∑ i : Fin m, ‖w1 i - w1Bar‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
          rw [hL2, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hc : ∑ j : Fin n, ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 ≤
              ∑ _j : Fin n, (P.ℓ₂ * ‖w1 i - w1Bar‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              ((P.hcomp_smooth i j).norm_grad_sub_le P.hℓ₁_le_ℓ₂ (w1 i) w1Bar) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow] at hc
          refine (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
          field_simp [hn_pos.ne']
        have h0l : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
              ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 ≤
            P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
          have hL2 : ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 =
              ∑ i : Fin m, ‖w0 i - w0Bar‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
          rw [hL2, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hc : ∑ j : Fin n, ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 ≤
              ∑ _j : Fin n, (P.ℓ₂ * ‖w0 i - w0Bar‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_sub_rev (w0 i) w0Bar]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((P.hcomp_smooth i j).norm_grad_sub_le P.hℓ₁_le_ℓ₂ w0Bar (w0 i)) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow] at hc
          refine (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
          field_simp [hn_pos.ne']
        have havg := avg_sq_norm_compGrad_sub_le P w1Bar w0Bar
        have hm1 := mul_le_mul_of_nonneg_left h1l (by norm_num : (0 : ℝ) ≤ 3)
        have hm2 := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 3 * m)
        have hm3 := mul_le_mul_of_nonneg_left h0l (by norm_num : (0 : ℝ) ≤ 3)
        linarith [hsum_ij, hm1, hm2, hm3]
      have hX_le : ∫ B, ‖X B‖ ^ 2 ∂unifBatchMeasure m b n ≤
          (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 +
            (3 * P.ℓ₁ * P.ℓ₂ / b) * ‖w1Bar - w0Bar‖ ^ 2 +
            (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
        have hm1 : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d i j‖ ^ 2 ≤
            ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd_var i)
            (inv_nonneg.mpr hn_pos.le)
        have hmul := mul_le_mul_of_nonneg_left (hm1.trans h_gdiff)
          (inv_nonneg.mpr (by positivity : 0 ≤ (m : ℝ) ^ 2 * b))
        rw [← hX_sq] at hmul
        have hmb_inv : ((m : ℝ) ^ 2 * b)⁻¹ ≤ ((m : ℝ) * b)⁻¹ := by
          refine inv_anti₀ (mul_pos hm_pos hb_pos) ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith [h_m_ge_1]) hb_pos.le
        have hm_b_inv : ((m : ℝ) ^ 2 * b)⁻¹ * m ≤ (b : ℝ)⁻¹ := by
          have heq : ((m : ℝ) ^ 2 * b)⁻¹ * m = ((m : ℝ) * b)⁻¹ := by
            field_simp [hm_pos.ne', hb_pos.ne']
          rw [heq]
          exact inv_anti₀ hb_pos (by nlinarith [h_m_ge_1, hb_pos])
        have ht1 : ((m : ℝ) ^ 2 * b)⁻¹ *
              (3 * P.ℓ₂ ^ 2 * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2) ≤
            (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
              ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 := by
          have hc := mul_le_mul_of_nonneg_right hmb_inv
            (by positivity : 0 ≤ 3 * P.ℓ₂ ^ 2 * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2)
          refine hc.trans_eq' ?_ |>.trans_eq ?_ <;> ring
        have ht2 : ((m : ℝ) ^ 2 * b)⁻¹ * (3 * P.ℓ₁ * P.ℓ₂ * m * ‖w1Bar - w0Bar‖ ^ 2) ≤
            (3 * P.ℓ₁ * P.ℓ₂ / b) * ‖w1Bar - w0Bar‖ ^ 2 := by
          have hℓ₁ : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
          have hℓ₂ : 0 ≤ P.ℓ₂ := P.hℓ₂_pos.le
          have hc := mul_le_mul_of_nonneg_right hm_b_inv
            (by positivity : 0 ≤ 3 * P.ℓ₁ * P.ℓ₂ * ‖w1Bar - w0Bar‖ ^ 2)
          refine hc.trans_eq' ?_ |>.trans_eq ?_ <;> ring
        have ht3 : ((m : ℝ) ^ 2 * b)⁻¹ *
              (3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2) ≤
            (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
              ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
          have hc := mul_le_mul_of_nonneg_right hmb_inv
            (by positivity : 0 ≤ 3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2)
          refine hc.trans_eq' ?_ |>.trans_eq ?_ <;> ring
        linarith
      have he_le :
          ‖eDet‖ ^ 2 ≤ (P.ℓ₂ ^ 2 / m) * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 := by
        dsimp only [eDet, locMean]
        rw [norm_sub_rev]
        exact decentral_grad_sq P w1
      linarith
    have hm := integral_mono (μ := unifTapeMeasure (k + 1) m b n)
      Integrable.of_finite Integrable.of_finite hinner
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    have hcast_w : ∀ ξ : Fin (k + 2) → Fin m → Fin b → Fin n,
        w ξ (k + 1) =
          innerW P η hη M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) (k + 1) :=
      fun ξ ↦ (innerState_congr P η hη M b w0 sInit muVec (k + 1) fun a ha ↦ by
        rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt ha),
          padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) ha]
        rfl).1
    have hl1 :
        ∫ ξ₀ : Fin (k + 1) → Fin m → Fin b → Fin n,
            ‖innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1) -
              WithLp.toLp 2 (fun _ : Fin m ↦
                TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
                  (padTape P.hn ξ₀) (k + 1)))‖ ^ 2
            ∂unifTapeMeasure (k + 1) m b n =
          ∫ ξ : Fin (k + 2) → Fin m → Fin b → Fin n,
            ‖w ξ (k + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (k + 1) ξ)‖ ^ 2
            ∂unifTapeMeasure (k + 2) m b n := by
      have h := integral_unifTapeMeasure_castSucc (k + 1) m b P.hn
        (fun ξ₀ ↦ ‖innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (k + 1) -
          WithLp.toLp 2 (fun _ : Fin m ↦
            TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
              (padTape P.hn ξ₀) (k + 1)))‖ ^ 2)
      simp_rw [← hcast_w] at h
      exact h.symm
    have hl2 :
        ∫ ξ₀ : Fin (k + 1) → Fin m → Fin b → Fin n,
            ‖TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
              (padTape P.hn ξ₀) (k + 1)) - w0Bar‖ ^ 2
            ∂unifTapeMeasure (k + 1) m b n =
          ∫ ξ : Fin (k + 2) → Fin m → Fin b → Fin n,
            ‖wBar (k + 1) ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (k + 2) m b n := by
      have h := integral_unifTapeMeasure_castSucc (k + 1) m b P.hn
        (fun ξ₀ ↦ ‖TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
          (padTape P.hn ξ₀) (k + 1)) - w0Bar‖ ^ 2)
      simp_rw [← hcast_w] at h
      exact h.symm
    rwa [hl1, hl2] at hm

/-- Non-singular inner-loop consensus weighting constant `innerJ` (`appendix.tex:459`,
repaired with `P.ℓ₂²` and `(totalStrong P)⁻¹` in place of `σ_f⁻¹`). -/
def innerJ (P : ProblemSpec H m n) (b : ℕ) (η : ℝ) : ℝ :=
  (48 * η * P.ℓ₂ ^ 2) / ((m : ℝ) * b) +
    (4 * η * P.ℓ₂ ^ 2) / m +
    (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m +
    (1 + η) / (2 * m * η) +
    (4 * η + 1 / 2) / (m * η ^ 2)

/-- Defining formula for `innerJ`. -/
theorem innerJ_def (P : ProblemSpec H m n) (b : ℕ) (η : ℝ) :
    innerJ P b η =
      (48 * η * P.ℓ₂ ^ 2) / ((m : ℝ) * b) +
        (4 * η * P.ℓ₂ ^ 2) / m +
        (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m +
        (1 + η) / (2 * m * η) +
        (4 * η + 1 / 2) / (m * η ^ 2) := by rfl

/-- Positivity of `innerJ` whenever `0 < η`. -/
theorem innerJ_pos (P : ProblemSpec H m n) (b : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < innerJ P b η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  rw [innerJ_def]
  have h1 : 0 ≤ (48 * η * P.ℓ₂ ^ 2) / ((m : ℝ) * b) := by positivity
  have h2 : 0 ≤ (4 * η * P.ℓ₂ ^ 2) / m := by positivity
  have h3 : 0 ≤ (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m := by positivity
  have h4 : 0 < (1 + η) / (2 * m * η) := by positivity
  have h5 : 0 < (4 * η + 1 / 2) / (m * η ^ 2) := by positivity
  linarith

end DescentAndVariance

end Papers.arxiv_2402_02356

end
