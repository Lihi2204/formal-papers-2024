module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.MajorizationAndTrajectories
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Initial Theoretical Analysis and Iterate Bounds for `FADMM` (`arXiv:2411.07496`)

First-order optimality conditions for the smoothed `y`-subproblem, dual difference control, uniform
primal-dual iterate boundedness, two-sided bounds and positivity of the modified augmented
numerator `U` and multiplier sequences `(λ^t, α^t)`, curvature modulus scaling, and genuine-carrier
counterexamples for `ξ > 1` and `A = 0` in Ganzhao Yuan, *ADMM for Structured Fractional
Minimization* (`arXiv:2411.07496`).

## Main declarations

* `Papers.arxiv_2411_07496.lemma_zz`: first-order optimality and proximity bounds for `(y, z)`.
* `Papers.arxiv_2411_07496.lemma_bound_dual`: dual step difference control via primal steps.
* `Papers.arxiv_2411_07496.norm_z_le_dualBound`, `lemma_bounded_xyz`: uniform bounds on
  `(x^t, y^t, z^t)`.
* `Papers.arxiv_2411_07496.modAugNumReal_ge_vDown`, `modAugNumReal_le_vUpGen`,
  `lemma_positive_paper`, `modAugNumReal_pos`, `modAugLagD_pos`:
  two-sided bounds and strict positivity of `modAugNumReal` and `modAugLagD`.
* `Papers.arxiv_2411_07496.lamDown`, `lamUp`, `alphaDown`, `alphaUp`, `ellLow`, `ellUpD`,
  `ellUpQ`, `lemma_beta_beta_D`, `lemma_beta_beta_Q`:
  uniform multiplier bounds and linear scaling of `curvModulusD` and `curvModulusQ`.
* `Papers.arxiv_2411_07496.lemma_positive_vUpPaper_counterexample`,
  `lemma_beta_beta_zero_op_counterexample`:
  counterexamples documenting the `ξ ≤ 1` and `A ≠ 0` hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2411.07496`):
* `\label{lemma:zz}` (`main.tex:457, 1353-1375`): `lemma_zz`.
* `\label{lemma:bound:dual}` (`main.tex:463, 1378-1402`): `lemma_bound_dual`.
* `\label{lemma:bounded:xyz}` (`main.tex:469, 1404-1427`): `norm_z_le_dualBound`,
  `lemma_bounded_xyz`.
* `\label{lemma:positive}` and `main.tex:475, 486, 1430-1486`: `modAugNumReal_ge_vDown`,
  `modAugNumReal_le_vUpGen`, `lemma_positive_paper`, `modAugNumReal_pos`, `modAugLagD_pos`.
* `\label{lemma:beta:beta}` (`main.tex:491, 1488-1535`): `lemma_beta_beta_D`, `lemma_beta_beta_Q`.

## Formalization notes

* `\label{lemma:positive}` (`main.tex:476, 1450`) states the upper-bound constant `v̄ = 24 z̄²`
  using `β^t ≤ 2 β^{t-1}` (valid for `ξ ≤ 1`), whereas `\label{alg:main}` allows `ξ ∈ (0, ∞)`;
  refuted at `ξ = 100` by `lemma_positive_vUpPaper_counterexample` and repaired for all `ξ > 0` by
  `modAugNumReal_le_vUpGen`.
* `\label{lemma:beta:beta}`(c) (`main.tex:492, 1516`) asserts `∃ ℓ_ > 0, β^t ℓ_ ≤ ℓ(β^t)` without
  excluding `A = 0`; refuted at `A = 0` by `lemma_beta_beta_zero_op_counterexample` and proved for
  `A ≠ 0` (`ellLow A = ‖A‖ ^ 2 > 0`) in `lemma_beta_beta_D` and `lemma_beta_beta_Q`.
See `Papers/arxiv_2411_07496/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

private lemma continuous_of_lipschitz_ib {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

private lemma nesterovSmooth_zero_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ) (y : E) :
    Optimization.nesterovSmooth (0 : E → ℝ) μ y = 0 := by
  have h1 : Optimization.nesterovSmooth (0 : E → ℝ) μ y ≤ 0 :=
    Optimization.nesterovSmooth_le (convexOn_const 0 convex_univ) continuous_const hμ y
  have h2 : 0 - Optimization.nesterovSmooth (0 : E → ℝ) μ y ≤ (μ / 2) * 0 ^ 2 :=
    Optimization.sub_nesterovSmooth_le (h := (0 : E → ℝ)) (convexOn_const 0 convex_univ) le_rfl
      (fun _ _ ↦ by simp) hμ y
  linarith

private lemma schedule_ratio_sq_le {ξ p : ℝ} (hξ : 0 < ξ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} (ht : 2 ≤ t) :
    ((1 + ξ * (t : ℝ) ^ p) / (1 + ξ * ((t - 1 : ℕ) : ℝ) ^ p) - 1) ^ 2 ≤
      6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
  let u : ℝ := ((t - 1 : ℕ) : ℝ)
  have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (by omega : 1 ≤ t - 1)
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have htu : (t : ℝ) = u + 1 := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    push_cast; ring
  have hden : 0 < 1 + ξ * u ^ p := by positivity
  have hpow : (u + 1) ^ p ≤ u ^ p * (1 + 1 / u) := by
    have h1 : (u + 1) / u = 1 + 1 / u := by field_simp [hu.ne']
    have h2 := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ (u + 1) / u by rw [h1]; linarith [div_pos zero_lt_one hu]) hp.2.le
    rw [Real.rpow_one, Real.div_rpow (by linarith) hu.le] at h2
    simpa [h1] using ((div_le_iff₀ (Real.rpow_pos_of_pos hu p)).1 h2).trans_eq (mul_comm _ _)
  have hnn : 0 ≤ (1 + ξ * (u + 1) ^ p) / (1 + ξ * u ^ p) - 1 := by
    rw [div_sub_one hden.ne']
    refine div_nonneg ?_ hden.le
    have hle_u : u ^ p ≤ (u + 1) ^ p := Real.rpow_le_rpow hu.le (by linarith) hp.1.le
    linarith [mul_le_mul_of_nonneg_left hle_u hξ.le]
  have hrat : (1 + ξ * (u + 1) ^ p) / (1 + ξ * u ^ p) - 1 ≤ 1 / u := by
    rw [div_sub_one hden.ne']
    have hnum : 1 + ξ * (u + 1) ^ p - (1 + ξ * u ^ p) ≤ (ξ * u ^ p) / u := by
      calc 1 + ξ * (u + 1) ^ p - (1 + ξ * u ^ p) = ξ * ((u + 1) ^ p - u ^ p) := by ring
        _ ≤ ξ * (u ^ p * (1 + 1 / u) - u ^ p) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hpow _) hξ.le
        _ = (ξ * u ^ p) / u := by ring
    calc (1 + ξ * (u + 1) ^ p - (1 + ξ * u ^ p)) / (1 + ξ * u ^ p)
        ≤ ((ξ * u ^ p) / u) / (1 + ξ * u ^ p) := div_le_div_of_nonneg_right hnum hden.le
      _ = (ξ * u ^ p / (1 + ξ * u ^ p)) * (1 / u) := by ring
      _ ≤ 1 * (1 / u) := mul_le_mul_of_nonneg_right ((div_le_one hden).2 (by linarith))
          (by positivity)
      _ = 1 / u := one_mul _
  have hsq1 : ((1 + ξ * (t : ℝ) ^ p) / (1 + ξ * u ^ p) - 1) ^ 2 ≤ 1 / u ^ 2 := by
    rw [htu]
    exact (pow_le_pow_left₀ hnn hrat 2).trans_eq (by ring)
  have hsq2 : 1 / u ^ 2 ≤ 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.2 ht
    rw [show 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) = 6 / ((t : ℝ) * ((t : ℝ) + 1)) by field_simp; ring,
      htu, div_le_div_iff₀ (sq_pos_of_pos hu) (by positivity)]
    nlinarith
  exact hsq1.trans hsq2

/-! ### Dual Optimality, Dual Step Control, and Iterate Boundedness -/

section InitialAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- First-order optimality conditions and proximity bound for `(y^{t+1}, z^{t+1})`. -/
theorem lemma_zz {A : X →L[ℝ] Y} {h : Y → ℝ} (hconv_h : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    let b_t := yCenter A (x (t + 1)) (y t) (z t) β_t
    y (t + 1) = TauCeti.proximalMap (fun y' ↦ (Optimization.nesterovSmooth h μ_t y' : EReal))
      (β_t⁻¹).toNNReal b_t ∧
    y (t + 1) = (1 + β_t * μ_t)⁻¹ • (yProxCheck h b_t β_t μ_t + (β_t * μ_t) • b_t) ∧
    z (t + 1) = ∇ (Optimization.nesterovSmooth h μ_t) (y (t + 1)) ∧
    z (t + 1) ∈ realSubdiff h (yProxCheck h b_t β_t μ_t) ∧
    ‖y (t + 1) - yProxCheck h b_t β_t μ_t‖ ≤ μ_t * C_h := by
  intro β_t μ_t b_t
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hcont_h := continuous_of_lipschitz_ib hC hlip
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t; have hμ := smoothSeq_pos hsched hβ₀ t
  have hτ : 0 < (β_t⁻¹).toNNReal := Real.toNNReal_pos.2 (inv_pos.2 hβ)
  let φ : Y → EReal := fun y' ↦ (Optimization.nesterovSmooth h μ_t y' : EReal)
  have hconv_epi : Convex ℝ {q : Y × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
    have hs : {q : Y × ℝ | φ q.1 ≤ (q.2 : EReal)} =
        {q : Y × ℝ | q.1 ∈ Set.univ ∧ Optimization.nesterovSmooth h μ_t q.1 ≤ q.2} := by
      ext; simp [φ]
    rw [hs]
    exact convexOn_iff_convex_epigraph.1 (Optimization.convexOn_nesterovSmooth hconv_h hcont_h hμ)
  have hy_res : y (t + 1) ∈ TauCeti.moreauYosidaResolvent φ (β_t⁻¹).toNNReal b_t := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro y'
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, Real.coe_toNNReal β_t⁻¹ (inv_pos.2 hβ).le]
    have hdiv : ∀ u : Y, dist b_t u ^ 2 / (2 * β_t⁻¹) = (β_t / 2) * ‖u - b_t‖ ^ 2 := fun u ↦ by
      rw [dist_comm, dist_eq_norm]; field_simp [hβ.ne']
    rw [hdiv, hdiv]; exact hy_min t (Set.mem_univ y')
  have hy_eq : y (t + 1) = TauCeti.proximalMap φ (β_t⁻¹).toNNReal b_t :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _) hconv_epi
      (continuous_coe_real_ereal.comp
        (Optimization.differentiable_nesterovSmooth hconv_h hcont_h
          hμ).continuous).lowerSemicontinuous
      hτ).2 hy_res
  have hz_smul : z (t + 1) = β_t • (b_t - y (t + 1)) := by
    have hb : β_t • b_t = β_t • A (x (t + 1)) + z t := by
      dsimp only [b_t]; rw [yCenter_eq_add hβ.ne', smul_add, smul_inv_smul₀ hβ.ne']
    calc z (t + 1)
        = z t + β_t • (A (x (t + 1)) - y (t + 1)) := hz_upd t
      _ = β_t • A (x (t + 1)) + z t - β_t • y (t + 1) := by rw [smul_sub]; abel
      _ = β_t • b_t - β_t • y (t + 1) := by rw [← hb]
      _ = β_t • (b_t - y (t + 1)) := by rw [← smul_sub]
  have hg2 : HasGradientAt (fun y' ↦ (β_t / 2) * ‖y' - b_t‖ ^ 2)
      (β_t • (y (t + 1) - b_t)) (y (t + 1)) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasStrictFDerivAt_norm_sq (y (t + 1) - b_t)).hasFDerivAt.comp (y (t + 1))
      ((hasFDerivAt_id (y (t + 1))).sub_const b_t)).const_mul (β_t / 2)).congr_fderiv ?_
    ext dy
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hgrad0 : ∇ (Optimization.nesterovSmooth h μ_t) (y (t + 1)) +
      β_t • (y (t + 1) - b_t) = 0 := by
    have hloc : IsLocalMin (fun y' ↦ Optimization.nesterovSmooth h μ_t y' +
        (β_t / 2) * ‖y' - b_t‖ ^ 2) (y (t + 1)) :=
      Filter.Eventually.of_forall fun y' ↦ hy_min t (Set.mem_univ y')
    have hf0 := hloc.hasFDerivAt_eq_zero
      (((Optimization.differentiable_nesterovSmooth hconv_h hcont_h hμ
        (y (t + 1))).hasGradientAt.hasFDerivAt).add hg2.hasFDerivAt)
    rw [← map_add, ← map_zero (InnerProductSpace.toDual ℝ Y)] at hf0
    exact (InnerProductSpace.toDual ℝ Y).injective hf0
  refine ⟨hy_eq, ?_, ?_, ?_, ?_⟩
  · rw [hy_eq, yProxCheck_def]
    exact Optimization.proximalMap_nesterovSmooth_eq hconv_h hcont_h hβ hμ b_t
  · rw [hz_smul, show β_t • (b_t - y (t + 1)) = -(β_t • (y (t + 1) - b_t)) by
      rw [← smul_neg, neg_sub]]
    exact (eq_neg_of_add_eq_zero_left hgrad0).symm
  · rw [hz_smul, hy_eq, realSubdiff_eq_subdifferential_of_convexOn hconv_h, yProxCheck_def]
    exact Optimization.smul_sub_proximalMap_nesterovSmooth_mem_subdifferential
      hconv_h hcont_h hβ hμ b_t
  · rw [hy_eq, yProxCheck_def]
    exact Optimization.norm_proximalMap_nesterovSmooth_sub_le hconv_h hC hlip hβ hμ b_t

/-- Dual step difference bound valid for all `ξ > 0` and `t ≥ 1`. -/
theorem lemma_bound_dual {A : X →L[ℝ] Y} {h : Y → ℝ} (hconv_h : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) :
    ‖z (t + 1) - z t‖ ^ 2 ≤
      2 * (penaltySeq β₀ ξ p t) ^ 2 / χ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 +
        2 * C_h ^ 2 * (6 / (t : ℝ) - 6 / ((t : ℝ) + 1)) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hz_t := (lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd t).2.2.1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hz_k := (lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd k).2.2.1
  rcases eq_or_lt_of_le ht with hk0 | hk1
  · have hk : k = 0 := by omega
    subst hk
    have h1 := Optimization.norm_gradient_nesterovSmooth_le hconv_h hC hlip
      (smoothSeq_pos hsched hβ₀ 0) (y 1)
    have h2 := Optimization.norm_gradient_nesterovSmooth_le hconv_h hC hlip
      (smoothSeq_pos hsched hβ₀ 1) (y 2)
    rw [← hz_k] at h1; rw [← hz_t] at h2
    have hdiff : ‖z 2 - z 1‖ ≤ 2 * C_h := (norm_sub_le _ _).trans (by linarith)
    have hnn : 0 ≤ 2 * (penaltySeq β₀ ξ p 1) ^ 2 / χ ^ 2 * ‖y 2 - y 1‖ ^ 2 := by positivity
    change ‖z 2 - z 1‖ ^ 2 ≤ 2 * (penaltySeq β₀ ξ p 1) ^ 2 / χ ^ 2 * ‖y 2 - y 1‖ ^ 2 +
      2 * C_h ^ 2 * (6 / ((1 : ℕ) : ℝ) - 6 / (((1 : ℕ) : ℝ) + 1))
    rw [show 2 * C_h ^ 2 * (6 / ((1 : ℕ) : ℝ) - 6 / (((1 : ℕ) : ℝ) + 1)) = 6 * C_h ^ 2 by
      norm_num; ring]
    nlinarith [norm_nonneg (z 2 - z 1), sq_nonneg C_h]
  · set β_t := penaltySeq β₀ ξ p (k + 1)
    set μ_t := smoothSeq β₀ ξ p χ (k + 1); set μ_prev := smoothSeq β₀ ξ p χ k
    have hμ_t := smoothSeq_pos hsched hβ₀ (k + 1)
    let a : Y := ∇ (Optimization.nesterovSmooth h μ_t) (y (k + 2)) -
      ∇ (Optimization.nesterovSmooth h μ_t) (y (k + 1))
    let b : Y := ∇ (Optimization.nesterovSmooth h μ_t) (y (k + 1)) -
      ∇ (Optimization.nesterovSmooth h μ_prev) (y (k + 1))
    have htri : ‖z (k + 2) - z (k + 1)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [show z (k + 2) - z (k + 1) = a + b by rw [hz_t, hz_k]; dsimp [a, b]; abel]
      nlinarith [norm_add_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a,
        norm_nonneg b]
    have ha : ‖a‖ ≤ β_t / χ * ‖y (k + 2) - y (k + 1)‖ := by
      have hd := (Optimization.lipschitzWith_gradient_nesterovSmooth hconv_h
        (continuous_of_lipschitz_ib hC hlip) hμ_t).dist_le_mul (y (k + 2)) (y (k + 1))
      rw [Real.coe_toNNReal μ_t⁻¹ (inv_pos.2 hμ_t).le, dist_eq_norm, dist_eq_norm,
        show μ_t⁻¹ = β_t / χ by simp [μ_t, smoothSeq_def, β_t]] at hd
      exact hd
    have hb : ‖b‖ ≤ ((1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) - 1) * C_h := by
      have h1 := Optimization.norm_gradient_nesterovSmooth_sub_le hconv_h hC hlip hμ_t
        (smoothSeq_succ_le hsched hβ₀ k) (y (k + 1))
      rwa [show μ_prev / μ_t - 1 = (1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) - 1
        by dsimp [μ_prev, μ_t]; rw [smoothSeq_def, smoothSeq_def, penaltySeq_def, penaltySeq_def]
           field_simp [hχ.ne', hβ₀.ne']] at h1
    have hrat := schedule_ratio_sq_le hsc.1 hsc.2.2.1 (by omega : 2 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at hrat
    have ha_sq : 2 * ‖a‖ ^ 2 ≤ 2 * β_t ^ 2 / χ ^ 2 * ‖y (k + 2) - y (k + 1)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha 2) zero_le_two).trans_eq
        (by ring)
    have hb_sq : 2 * ‖b‖ ^ 2 ≤ 2 * C_h ^ 2 *
        (6 / ((k + 1 : ℕ) : ℝ) - 6 / (((k + 1 : ℕ) : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb 2) zero_le_two
      have h2 := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 2 * C_h ^ 2)
      calc 2 * ‖b‖ ^ 2
          ≤ 2 * (((1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) - 1) * C_h) ^ 2 := h1
        _ = 2 * C_h ^ 2 *
            ((1 + ξ * ((k + 1 : ℕ) : ℝ) ^ p) / (1 + ξ * (k : ℝ) ^ p) - 1) ^ 2 := by ring
        _ ≤ _ := h2
    linarith

/-- Uniform dual iterate norm bound `‖z^t‖ ≤ max(‖z^0‖, C_h)`. -/
theorem norm_z_le_dualBound {A : X →L[ℝ] Y} {h : Y → ℝ} (hconv_h : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    ‖z t‖ ≤ dualBound (z 0) C_h := by
  rw [dualBound_def]
  cases t with
  | zero => exact le_max_left _ _
  | succ k =>
    rw [(lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd k).2.2.1]
    exact (Optimization.norm_gradient_nesterovSmooth_le hconv_h hC hlip
      (smoothSeq_pos hsched hβ₀ k) (y (k + 1))).trans (le_max_right _ _)

/-- Uniform boundedness of primal and dual iterates `(x^t, y^t, z^t)`.
-/
theorem lemma_bounded_xyz {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {x_up C_h β₀ ξ θ p χ : ℝ}
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hx_dom : ∀ t : ℕ, x t ∈ effDom (fractionalObj f δ g A h d))
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    ‖x t‖ ≤ x_up ∧ ‖z t‖ ≤ dualBound (z 0) C_h ∧
      ‖y t‖ ≤ primalYBound A (y 0) β₀ (dualBound (z 0) C_h) x_up := by
  have hx_bd : ∀ k, ‖x k‖ ≤ x_up := fun k ↦ (isBoundedEffectiveDomain_iff.1 hdom).2 (x k) (hx_dom k)
  have hz_bd := norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd
  refine ⟨hx_bd t, hz_bd t, ?_⟩; rw [primalYBound_def]
  cases t with
  | zero => exact le_max_left _ _
  | succ k =>
    have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
    have hβ := penaltySeq_pos hβ₀ hsc.1.le p k
    have hy_eq : y (k + 1) = A (x (k + 1)) - (penaltySeq β₀ ξ p k)⁻¹ • (z (k + 1) - z k) := by
      have h1 := congrArg ((penaltySeq β₀ ξ p k)⁻¹ • ·)
        (show z (k + 1) - z k = penaltySeq β₀ ξ p k • (A (x (k + 1)) - y (k + 1)) by
          rw [hz_upd k]; abel)
      rw [inv_smul_smul₀ hβ.ne'] at h1; rw [h1]; abel
    rw [hy_eq]; refine ((norm_sub_le _ _).trans ?_).trans (le_max_right _ _)
    have h2 : ‖A (x (k + 1))‖ ≤ ‖A‖ * x_up :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx_bd (k + 1)) (norm_nonneg A))
    have h3 : ‖(penaltySeq β₀ ξ p k)⁻¹ • (z (k + 1) - z k)‖ ≤
        (2 / β₀) * dualBound (z 0) C_h := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hβ).le]
      calc (penaltySeq β₀ ξ p k)⁻¹ * ‖z (k + 1) - z k‖
          ≤ β₀⁻¹ * (2 * dualBound (z 0) C_h) := mul_le_mul
            (inv_anti₀ hβ₀ (penaltySeq_ge_initial hβ₀.le hsc.1.le p k))
            ((norm_sub_le _ _).trans (by linarith [hz_bd (k + 1), hz_bd k]))
            (norm_nonneg _) (inv_pos.2 hβ₀).le
        _ = (2 / β₀) * dualBound (z 0) C_h := by ring
    linarith

end InitialAnalysis

/-! ### Modified Augmented Numerator Bounds and Positivity -/

private lemma large_penalty_base_pos {β₀ χ z_up d_low F_low : ℝ}
    (hd : 0 < d_low) (hF : 0 < F_low) (hβ₀ : 0 < β₀)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ z_up) F_low d_low) :
    0 < F_low * d_low - vDown χ z_up / β₀ := by
  rw [isLargeInitialPenalty_def] at hpen; rw [sub_pos, div_lt_iff₀ hβ₀]
  nlinarith [(div_lt_iff₀ (mul_pos hF hd)).1 (by linarith : vDown χ z_up / (F_low * d_low) < β₀)]

section LemmaPositive

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Lower bound on `modAugNumReal` valid for all `t : ℕ` and `ξ > 0`. -/
theorem modAugNumReal_ge_vDown {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    F_low * d_low - vDown χ (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t ≤
      modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  set β_t := penaltySeq β₀ ξ p t; set μ_t := smoothSeq β₀ ξ p χ t; set z_up := dualBound (z 0) C_h
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t; have hμ := smoothSeq_pos hsched hβ₀ t
  obtain ⟨hd_low, hF_low, hx_props⟩ := hbd'
  obtain ⟨hx_dom, hd_ge, _, hF_ge, _⟩ := hx_props t
  rw [mem_effDom_fractionalObj_iff] at hx_dom
  have hnum_ge : F_low * d_low - h (A (x t)) ≤ f (x t) + (δ (x t)).toReal - g (x t) := by
    rw [toReal_fractionalObj (hδ_bot (x t)) hx_dom.1 hx_dom.2] at hF_ge
    have h1 := (le_div_iff₀ (lt_of_lt_of_le hd_low hd_ge)).1 hF_ge
    linarith [mul_le_mul_of_nonneg_left hd_ge hF_low.le]
  have hsm : h (y t) - Optimization.nesterovSmooth h μ_t (y t) ≤ (μ_t / 2) * C_h ^ 2 :=
    Optimization.sub_nesterovSmooth_le hconv_h hC hlip hμ (y t)
  have hC_le : C_h ≤ z_up := by
    rw [show z_up = max ‖z 0‖ C_h from dualBound_def _ _]; exact le_max_right _ _
  have hlip_h : -z_up * ‖A (x t) - y t‖ ≤ h (y t) - h (A (x t)) := by
    have h1 := (abs_le.1 (hlip (A (x t)) (y t))).2
    linarith [mul_le_mul_of_nonneg_right hC_le (norm_nonneg (A (x t) - y t))]
  have hinner : -z_up * ‖A (x t) - y t‖ ≤ ⟪A (x t) - y t, z t⟫_ℝ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (A (x t) - y t) (z t))).1
    have h2 := mul_le_mul_of_nonneg_right
      (norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd t) (norm_nonneg (A (x t) - y t))
    linarith [mul_comm ‖A (x t) - y t‖ ‖z t‖]
  have hμ_bd : (μ_t / 2) * C_h ^ 2 ≤ (1 / 2) * χ * z_up ^ 2 / β_t := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hC_le 2) (by positivity : 0 ≤ μ_t / 2)
    have h2 : (μ_t / 2) * z_up ^ 2 = (1 / 2) * χ * z_up ^ 2 / β_t := by
      dsimp [μ_t]; rw [smoothSeq_def]; ring
    linarith
  have hquad : -(8 * z_up ^ 2 / β_t) ≤
      -2 * z_up * ‖A (x t) - y t‖ + (β_t / 2) * ‖A (x t) - y t‖ ^ 2 := by
    have hid : -2 * z_up * ‖A (x t) - y t‖ + (β_t / 2) * ‖A (x t) - y t‖ ^ 2 =
        -(2 * z_up ^ 2 / β_t) + (β_t / 2) * (‖A (x t) - y t‖ - 2 * z_up / β_t) ^ 2 := by
      have hβ' : β_t ≠ 0 := hβ.ne'
      field_simp [hβ']; ring
    have h1 : 0 ≤ (β_t / 2) * (‖A (x t) - y t‖ - 2 * z_up / β_t) ^ 2 := by positivity
    have h2 : 0 ≤ 6 * z_up ^ 2 / β_t := by positivity
    have h8 : 8 * z_up ^ 2 / β_t = 2 * z_up ^ 2 / β_t + 6 * z_up ^ 2 / β_t := by ring
    linarith
  change F_low * d_low - vDown χ z_up / β_t ≤ modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t
  rw [modAugNumReal_def, lagSmooth_def, vDown_def]
  have hsplit : (8 * z_up ^ 2 + (1 / 2) * χ * z_up ^ 2) / β_t =
      8 * z_up ^ 2 / β_t + (1 / 2) * χ * z_up ^ 2 / β_t := by ring
  linarith

/-- General-`ξ` upper bound on `modAugNumReal` valid for all `ξ > 0`
and all `t ≥ 1`. -/
theorem modAugNumReal_le_vUpGen {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) :
    modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ≤
      F_up * d_up + vUpGen ξ (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  set β_t := penaltySeq β₀ ξ p (k + 1); set β_prev := penaltySeq β₀ ξ p k
  set μ_t := smoothSeq β₀ ξ p χ (k + 1)
  set z_up := dualBound (z 0) C_h
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p (k + 1); have hβp := penaltySeq_pos hβ₀ hsc.1.le p k
  obtain ⟨hd_low, hF_low, hx_props⟩ := hbd'
  obtain ⟨hx_dom, hd_ge, hd_le, hF_ge, hF_le⟩ := hx_props (k + 1)
  rw [mem_effDom_fractionalObj_iff] at hx_dom
  have hnum_le : f (x (k + 1)) + (δ (x (k + 1))).toReal - g (x (k + 1)) ≤
      F_up * d_up - h (A (x (k + 1))) := by
    rw [toReal_fractionalObj (hδ_bot _) hx_dom.1 hx_dom.2] at hF_ge hF_le
    have h1 := (div_le_iff₀ (lt_of_lt_of_le hd_low hd_ge)).1 hF_le
    have hF_up : 0 ≤ F_up := by
      linarith [mul_le_mul_of_nonneg_left hd_ge hF_low.le,
        (le_div_iff₀ (lt_of_lt_of_le hd_low hd_ge)).1 hF_ge]
    linarith [mul_le_mul_of_nonneg_left hd_le hF_up]
  have hsm : Optimization.nesterovSmooth h μ_t (y (k + 1)) ≤ h (y (k + 1)) :=
    Optimization.nesterovSmooth_le hconv_h (continuous_of_lipschitz_ib hC hlip)
      (smoothSeq_pos hsched hβ₀ (k + 1)) (y (k + 1))
  have hz_bd := norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd
  have hAx_eq : A (x (k + 1)) - y (k + 1) = β_prev⁻¹ • (z (k + 1) - z k) := by
    have h1 := congrArg (β_prev⁻¹ • ·)
      (show z (k + 1) - z k = β_prev • (A (x (k + 1)) - y (k + 1)) by rw [hz_upd k]; abel)
    rw [inv_smul_smul₀ hβp.ne'] at h1; exact h1.symm
  have hAx : ‖A (x (k + 1)) - y (k + 1)‖ ≤ 2 * (1 + ξ) * z_up / β_t := by
    rw [hAx_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hβp).le]
    have hinv : β_prev⁻¹ ≤ (1 + ξ) / β_t := by
      rw [inv_eq_one_div, div_le_div_iff₀ hβp hβ]
      linarith [penaltySeq_succ_le hβ₀.le hsc.1.le hsc.2.2.1 k]
    calc β_prev⁻¹ * ‖z (k + 1) - z k‖
        ≤ ((1 + ξ) / β_t) * (2 * z_up) := mul_le_mul hinv
          ((norm_sub_le _ _).trans (by linarith [hz_bd (k + 1), hz_bd k])) (norm_nonneg _)
          (by have := hsc.1; positivity)
      _ = 2 * (1 + ξ) * z_up / β_t := by ring
  have hzu_def : z_up = max ‖z 0‖ C_h := dualBound_def _ _
  have hC_le : C_h ≤ z_up := hzu_def ▸ le_max_right _ _
  have hzu_nn : 0 ≤ z_up := hzu_def ▸ (norm_nonneg _).trans (le_max_left _ _)
  have hinner : ⟪A (x (k + 1)) - y (k + 1), z (k + 1)⟫_ℝ ≤ 2 * (1 + ξ) * z_up ^ 2 / β_t :=
    (real_inner_le_norm _ _).trans ((mul_le_mul hAx (hz_bd (k + 1)) (norm_nonneg _)
      (by have := hsc.1; positivity)).trans_eq (by ring))
  have hdh : h (y (k + 1)) - h (A (x (k + 1))) ≤ 2 * (1 + ξ) * z_up ^ 2 / β_t := by
    have h1 := (abs_le.1 (hlip (y (k + 1)) (A (x (k + 1))))).2; rw [norm_sub_rev] at h1
    exact h1.trans ((mul_le_mul hC_le hAx (norm_nonneg _) hzu_nn).trans_eq (by ring))
  have hquad : (β_t / 2) * ‖A (x (k + 1)) - y (k + 1)‖ ^ 2 ≤ 2 * (1 + ξ) ^ 2 * z_up ^ 2 / β_t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAx 2)
      (by positivity : 0 ≤ β_t / 2)).trans_eq (by
        have hβ' : β_t ≠ 0 := hβ.ne'; field_simp [hβ'])
  change modAugNumReal f δ g A h (x (k + 1)) (y (k + 1)) (z (k + 1)) β_t μ_t ≤
    F_up * d_up + vUpGen ξ z_up / β_t
  rw [modAugNumReal_def, lagSmooth_def, vUpGen_def]
  have hsplit : (4 * (1 + ξ) + 2 * (1 + ξ) ^ 2) * z_up ^ 2 / β_t =
      2 * (1 + ξ) * z_up ^ 2 / β_t + 2 * (1 + ξ) * z_up ^ 2 / β_t +
        2 * (1 + ξ) ^ 2 * z_up ^ 2 / β_t := by ring
  linarith

/-- Two-sided bounds on `modAugNumReal` with constant `vUpPaper = 24 z̄²`
under `ξ ≤ 1`. -/
theorem lemma_positive_paper {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hξ1 : ξ ≤ 1) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) :
    F_low * d_low - vDown χ (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t ≤
      modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ∧
    modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ≤
      F_up * d_up + vUpPaper (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t := by
  refine ⟨modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd t, ?_⟩
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hupp := modAugNumReal_le_vUpGen hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd ht
  have hv : vUpGen ξ (dualBound (z 0) C_h) ≤ vUpPaper (dualBound (z 0) C_h) := by
    rw [vUpGen_def, vUpPaper_def]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hsc.1]) (sq_nonneg _)
  linarith [div_le_div_of_nonneg_right hv (penaltySeq_pos hβ₀ hsc.1.le p t).le]

/-- Strict positivity `0 < modAugNumReal` for all `t : ℕ` under `IsLargeInitialPenalty`
(`main.tex:486`). -/
theorem modAugNumReal_pos {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    0 < modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hv_nn : 0 ≤ vDown χ (dualBound (z 0) C_h) := by rw [vDown_def]; positivity
  linarith [modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd t,
    large_penalty_base_pos hbd'.1 hbd'.2.1 hβ₀ hpen,
    div_le_div_of_nonneg_left hv_nn hβ₀ (penaltySeq_ge_initial hβ₀.le hsc.1.le p t)]

/-- Strict positivity `0 < modAugLagD` for all `t : ℕ` under `IsLargeInitialPenalty`
(`main.tex:486`). -/
theorem modAugLagD_pos {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    0 < modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'; rw [modAugLagD_def]
  exact div_pos (modAugNumReal_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd hpen hy_min hz_upd t)
    (lt_of_lt_of_le hbd'.1 (hbd'.2.2 t).2.1)

end LemmaPositive

/-! ### Multiplier Bounds and Curvature Modulus Scaling -/

/-- Uniform positive lower bound `λ_` on the Dinkelbach multiplier `λ^t` (`main.tex:1505`). -/
def lamDown (β₀ χ z_up d_low d_up F_low : ℝ) : ℝ :=
  (F_low * d_low - vDown χ z_up / β₀) / d_up

theorem lamDown_def (β₀ χ z_up d_low d_up F_low : ℝ) :
    lamDown β₀ χ z_up d_low d_up F_low = (F_low * d_low - vDown χ z_up / β₀) / d_up := by rfl

/-- Uniform upper bound `λ̄` on the Dinkelbach multiplier `λ^t` (`main.tex:1505`). -/
def lamUp (β₀ ξ z_up d_low d_up F_up : ℝ) : ℝ :=
  (F_up * d_up + vUpGen ξ z_up / β₀) / d_low

theorem lamUp_def (β₀ ξ z_up d_low d_up F_up : ℝ) :
    lamUp β₀ ξ z_up d_low d_up F_up = (F_up * d_up + vUpGen ξ z_up / β₀) / d_low := by rfl

/-- Uniform positive lower bound `α_` on the quadratic-transform multiplier `α^t` (`main.tex:1511`).
-/
def alphaDown {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  Real.sqrt d_low / max (F_up * d_up + vUpGen ξ z_up / β₀)
    (F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y₀‖) + (β₀ / 2) * (‖A‖ * x_up + ‖y₀‖) ^ 2)

theorem alphaDown_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ z_up x_up d_low d_up F_up : ℝ) :
    alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up =
      Real.sqrt d_low / max (F_up * d_up + vUpGen ξ z_up / β₀)
        (F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y₀‖) +
          (β₀ / 2) * (‖A‖ * x_up + ‖y₀‖) ^ 2) := by rfl

/-- Uniform upper bound `ᾱ` on the quadratic-transform multiplier `α^t` (`main.tex:1511`). -/
def alphaUp (β₀ χ z_up d_low d_up F_low : ℝ) : ℝ :=
  Real.sqrt d_up / (F_low * d_low - vDown χ z_up / β₀)

theorem alphaUp_def (β₀ χ z_up d_low d_up F_low : ℝ) :
    alphaUp β₀ χ z_up d_low d_up F_low =
      Real.sqrt d_up / (F_low * d_low - vDown χ z_up / β₀) := by rfl

/-- Lower curvature-scaling factor `ℓ_ = ‖A‖²` in `\label{lemma:beta:beta}`(c) (`main.tex:1519`). -/
def ellLow {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) : ℝ := ‖A‖ ^ 2

theorem ellLow_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) : ellLow A = ‖A‖ ^ 2 := by rfl

/-- Upper curvature-scaling factor `ℓ̄` for `FADMM-D` in `\label{lemma:beta:beta}`(c)
(`main.tex:1519`). -/
def ellUpD {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L_f W_d β₀ ξ z_up d_low d_up F_up : ℝ) : ℝ :=
  L_f / β₀ + ‖A‖ ^ 2 + lamUp β₀ ξ z_up d_low d_up F_up * W_d / β₀

theorem ellUpD_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L_f W_d β₀ ξ z_up d_low d_up F_up : ℝ) :
    ellUpD A L_f W_d β₀ ξ z_up d_low d_up F_up =
      L_f / β₀ + ‖A‖ ^ 2 + lamUp β₀ ξ z_up d_low d_up F_up * W_d / β₀ := by rfl

/-- Upper curvature-scaling factor `ℓ̄` for `FADMM-Q` in `\label{lemma:beta:beta}`(c)
(`main.tex:1525`). -/
def ellUpQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (L_f W_d β₀ ξ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  L_f / β₀ + ‖A‖ ^ 2 + (2 / alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) * W_d / β₀

theorem ellUpQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (L_f W_d β₀ ξ z_up x_up d_low d_up F_up : ℝ) :
    ellUpQ A y₀ L_f W_d β₀ ξ z_up x_up d_low d_up F_up =
      L_f / β₀ + ‖A‖ ^ 2 + (2 / alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) * W_d / β₀ := by rfl

section LemmaBetaBeta

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Multiplier bounds and curvature scaling for `FADMM-D` (`\label{lemma:beta:beta}`(b, c)). -/
theorem lemma_beta_beta_D {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hL_f : 0 ≤ L_f) (hW_d : 0 ≤ W_d)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hA : A ≠ 0) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {t : ℕ} (ht : 1 ≤ t) :
    let z_up := dualBound (z 0) C_h
    0 < lamDown β₀ χ z_up d_low d_up F_low ∧
    lamDown β₀ χ z_up d_low d_up F_low ≤ lam t ∧ lam t ≤ lamUp β₀ ξ z_up d_low d_up F_up ∧
    0 < ellLow A ∧ 0 < ellUpD A L_f W_d β₀ ξ z_up d_low d_up F_up ∧
    penaltySeq β₀ ξ p t * ellLow A ≤ curvModulusD A L_f W_d (penaltySeq β₀ ξ p t) (lam t) ∧
    curvModulusD A L_f W_d (penaltySeq β₀ ξ p t) (lam t) ≤
      penaltySeq β₀ ξ p t * ellUpD A L_f W_d β₀ ξ z_up d_low d_up F_up := by
  intro z_up
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hbase := large_penalty_base_pos hbd'.1 hbd'.2.1 hβ₀ hpen
  have hd_t_ge := (hbd'.2.2 t).2.1; have hd_t_le := (hbd'.2.2 t).2.2.1
  have hd_t := lt_of_lt_of_le hbd'.1 hd_t_ge; have hd_up := lt_of_lt_of_le hd_t hd_t_le
  have hF_up := lt_of_lt_of_le hbd'.2.1 ((hbd'.2.2 t).2.2.2.1.trans (hbd'.2.2 t).2.2.2.2)
  have hβ_ge := penaltySeq_ge_initial hβ₀.le hsc.1.le p t
  have hvd_nn : 0 ≤ vDown χ z_up := by rw [vDown_def]; positivity
  have hvu_nn : 0 ≤ vUpGen ξ z_up := by rw [vUpGen_def]; have := hsc.1; positivity
  have hU_ge0 : F_low * d_low - vDown χ z_up / β₀ ≤
      modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
    linarith [modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd t,
      div_le_div_of_nonneg_left hvd_nn hβ₀ hβ_ge]
  have hU_le0 : modAugNumReal f δ g A h (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
      (smoothSeq β₀ ξ p χ t) ≤ F_up * d_up + vUpGen ξ z_up / β₀ := by
    linarith [modAugNumReal_le_vUpGen hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd ht,
      div_le_div_of_nonneg_left hvu_nn hβ₀ hβ_ge]
  have hlam_eq : lam t = modAugNumReal f δ g A h (x t) (y t) (z t)
      (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) / d (x t) := by
    rw [(htr t).1, modAugLagD_def]
  have hlD_pos : 0 < lamDown β₀ χ z_up d_low d_up F_low := by
    rw [lamDown_def]; exact div_pos hbase hd_up
  have hlam_ge : lamDown β₀ χ z_up d_low d_up F_low ≤ lam t := by
    rw [lamDown_def, hlam_eq]
    exact (div_le_div_of_nonneg_left hbase.le hd_t hd_t_le).trans
      (div_le_div_of_nonneg_right hU_ge0 hd_t.le)
  have hlam_le : lam t ≤ lamUp β₀ ξ z_up d_low d_up F_up := by
    rw [lamUp_def, hlam_eq]
    exact (div_le_div_of_nonneg_right hU_le0 hd_t.le).trans
      (div_le_div_of_nonneg_left (by positivity) hbd'.1 hd_t_ge)
  have hellL : 0 < ellLow A := by rw [ellLow_def]; exact sq_pos_of_pos (norm_pos_iff.2 hA)
  have hlU_nn : 0 ≤ lamUp β₀ ξ z_up d_low d_up F_up := (hlD_pos.le.trans hlam_ge).trans hlam_le
  refine ⟨hlD_pos, hlam_ge, hlam_le, hellL, ?_, ?_, ?_⟩
  · rw [ellUpD_def]; have : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hA); positivity
  · rw [ellLow_def, curvModulusD_def]; linarith [mul_nonneg (hlD_pos.le.trans hlam_ge) hW_d]
  · rw [curvModulusD_def, ellUpD_def]
    have hL : L_f ≤ penaltySeq β₀ ξ p t * (L_f / β₀) := by
      calc L_f = β₀ * (L_f / β₀) := by field_simp [hβ₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hβ_ge (div_nonneg hL_f hβ₀.le)
    have hW : lam t * W_d ≤ penaltySeq β₀ ξ p t * (lamUp β₀ ξ z_up d_low d_up F_up * W_d / β₀) := by
      calc lam t * W_d ≤ lamUp β₀ ξ z_up d_low d_up F_up * W_d :=
            mul_le_mul_of_nonneg_right hlam_le hW_d
        _ = β₀ * (lamUp β₀ ξ z_up d_low d_up F_up * W_d / β₀) := by field_simp [hβ₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hβ_ge (by positivity)
    linarith

/-- Multiplier bounds and curvature scaling for `FADMM-Q` (`\label{lemma:beta:beta}`(b, c)). -/
theorem lemma_beta_beta_Q {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hL_f : 0 ≤ L_f) (hW_d : 0 ≤ W_d)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hA : A ≠ 0) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {t : ℕ} (ht : 1 ≤ t) :
    let z_up := dualBound (z 0) C_h
    0 < alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ∧
    alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ≤ α t ∧
    α t ≤ alphaUp β₀ χ z_up d_low d_up F_low ∧
    0 < ellLow A ∧ 0 < ellUpQ A (y 0) L_f W_d β₀ ξ z_up x_up d_low d_up F_up ∧
    penaltySeq β₀ ξ p t * ellLow A ≤ curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α t) ∧
    curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α t) ≤
      penaltySeq β₀ ξ p t * ellUpQ A (y 0) L_f W_d β₀ ξ z_up x_up d_low d_up F_up ∧
    penaltySeq β₀ ξ p t * ellLow A ≤ curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α (t + 1)) ∧
    curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α (t + 1)) ≤
      penaltySeq β₀ ξ p t * ellUpQ A (y 0) L_f W_d β₀ ξ z_up x_up d_low d_up F_up := by
  intro z_up
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hbase := large_penalty_base_pos hbd'.1 hbd'.2.1 hβ₀ hpen
  have hd_up := lt_of_lt_of_le hbd'.1 ((hbd'.2.2 0).2.1.trans (hbd'.2.2 0).2.2.1)
  have hF_up := lt_of_lt_of_le hbd'.2.1 ((hbd'.2.2 0).2.2.2.1.trans (hbd'.2.2 0).2.2.2.2)
  have hU0_le : modAugNumReal f δ g A h (x 0) (y 0) (z 0)
      (penaltySeq β₀ ξ p 0) (smoothSeq β₀ ξ p χ 0) ≤
      F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y 0‖) + (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2 := by
    obtain ⟨hx0, hd0_ge, hd0_le, _, hF0_le⟩ := hbd'.2.2 0
    have hx0' := mem_effDom_fractionalObj_iff.1 hx0
    have hnum0 : f (x 0) + (δ (x 0)).toReal - g (x 0) ≤ F_up * d_up - h (A (x 0)) := by
      rw [toReal_fractionalObj (hδ_bot _) hx0'.1 hx0'.2] at hF0_le
      have h1 := (div_le_iff₀ (lt_of_lt_of_le hbd'.1 hd0_ge)).1 hF0_le
      linarith [mul_le_mul_of_nonneg_left hd0_le hF_up.le]
    have hsm0 := Optimization.nesterovSmooth_le hconv_h (continuous_of_lipschitz_ib hC hlip)
      (smoothSeq_pos hsched hβ₀ 0) (y 0)
    have hAx0 : ‖A (x 0) - y 0‖ ≤ ‖A‖ * x_up + ‖y 0‖ := by
      have hAx_le := (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((isBoundedEffectiveDomain_iff.1 hdom).2 (x 0) hx0)
          (norm_nonneg A))
      linarith [norm_sub_le (A (x 0)) (y 0)]
    have hzu_def : z_up = max ‖z 0‖ C_h := dualBound_def _ _
    have hzu_nn : 0 ≤ z_up := hzu_def ▸ (norm_nonneg _).trans (le_max_left _ _)
    have hlip0 : h (y 0) - h (A (x 0)) ≤ z_up * (‖A‖ * x_up + ‖y 0‖) := by
      have h1 := (abs_le.1 (hlip (y 0) (A (x 0)))).2; rw [norm_sub_rev] at h1
      exact h1.trans (mul_le_mul (hzu_def ▸ le_max_right _ _) hAx0 (norm_nonneg _) hzu_nn)
    have hin0 : ⟪A (x 0) - y 0, z 0⟫_ℝ ≤ z_up * (‖A‖ * x_up + ‖y 0‖) :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hAx0 (hzu_def ▸ le_max_left _ _) (norm_nonneg _)
        (add_nonneg (mul_nonneg (norm_nonneg A) (isBoundedEffectiveDomain_iff.1 hdom).1.le)
          (norm_nonneg (y 0)))).trans_eq (mul_comm _ _))
    have hq0 : (penaltySeq β₀ ξ p 0 / 2) * ‖A (x 0) - y 0‖ ^ 2 ≤
        (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2 := by
      rw [penaltySeq_zero hsc.2.2.1.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAx0 2) (by positivity)
    rw [modAugNumReal_def, lagSmooth_def]; linarith
  set M_u := max (F_up * d_up + vUpGen ξ z_up / β₀)
    (F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y 0‖) + (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2)
  have hvu_nn : 0 ≤ vUpGen ξ z_up := by rw [vUpGen_def]; have := hsc.1; positivity
  have hM_pos : 0 < M_u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have haD_pos : 0 < alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up := by
    rw [alphaDown_def]; exact div_pos (Real.sqrt_pos.2 hbd'.1) hM_pos
  have hα_all : ∀ s, 1 ≤ s → alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ≤ α s ∧
      α s ≤ alphaUp β₀ χ z_up d_low d_up F_low := by
    intro s hs; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hUk_pos := modAugNumReal_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd hpen hy_min hz_upd k
    have hvd_nn : 0 ≤ vDown χ z_up := by rw [vDown_def]; positivity
    have hUk_ge : F_low * d_low - vDown χ z_up / β₀ ≤
        modAugNumReal f δ g A h (x k) (y k) (z k) (penaltySeq β₀ ξ p k) (smoothSeq β₀ ξ p χ k) := by
      linarith [modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd k,
        div_le_div_of_nonneg_left hvd_nn hβ₀ (penaltySeq_ge_initial hβ₀.le hsc.1.le p k)]
    have hUk_le : modAugNumReal f δ g A h (x k) (y k) (z k)
        (penaltySeq β₀ ξ p k) (smoothSeq β₀ ξ p χ k) ≤ M_u := by
      cases k with
      | zero => exact hU0_le.trans (le_max_right _ _)
      | succ m =>
        have h1 := modAugNumReal_le_vUpGen hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd
          (by omega : 1 ≤ m + 1)
        have h2 := div_le_div_of_nonneg_left hvu_nn hβ₀
          (penaltySeq_ge_initial hβ₀.le hsc.1.le p (m + 1))
        exact (by linarith : _ ≤ F_up * d_up + vUpGen ξ z_up / β₀).trans (le_max_left _ _)
    rw [(htr k).1, alphaDown_def, alphaUp_def]
    exact ⟨(div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbd'.2.2 k).2.1) hM_pos.le).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hUk_pos hUk_le),
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbd'.2.2 k).2.2.1) hUk_pos.le).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hbase hUk_ge)⟩
  have hcurv : ∀ s, 1 ≤ s → penaltySeq β₀ ξ p t * ellLow A ≤
      curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α s) ∧
      curvModulusQ A L_f W_d (penaltySeq β₀ ξ p t) (α s) ≤
        penaltySeq β₀ ξ p t * ellUpQ A (y 0) L_f W_d β₀ ξ z_up x_up d_low d_up F_up := by
    intro s hs; have hs_bd := hα_all s hs; have hαs := lt_of_lt_of_le haD_pos hs_bd.1
    have hβ_ge := penaltySeq_ge_initial hβ₀.le hsc.1.le p t
    refine ⟨by rw [ellLow_def, curvModulusQ_def]; linarith [show 0 ≤ (2 / α s) * W_d by positivity],
      ?_⟩
    rw [curvModulusQ_def, ellUpQ_def]
    have hL : L_f ≤ penaltySeq β₀ ξ p t * (L_f / β₀) := by
      calc L_f = β₀ * (L_f / β₀) := by field_simp [hβ₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hβ_ge (div_nonneg hL_f hβ₀.le)
    have hW : (2 / α s) * W_d ≤ penaltySeq β₀ ξ p t *
        ((2 / alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up) * W_d / β₀) := by
      calc (2 / α s) * W_d
          ≤ (2 / alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up) * W_d :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by norm_num) haD_pos hs_bd.1) hW_d
        _ = β₀ * ((2 / alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up) * W_d / β₀) := by
            field_simp [hβ₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hβ_ge (by positivity)
    linarith
  have hellL : 0 < ellLow A := by rw [ellLow_def]; exact sq_pos_of_pos (norm_pos_iff.2 hA)
  have hellUQ : 0 < ellUpQ A (y 0) L_f W_d β₀ ξ z_up x_up d_low d_up F_up := by
    rw [ellUpQ_def]; have : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hA); positivity
  exact ⟨haD_pos, (hα_all t ht).1, (hα_all t ht).2, hellL, hellUQ,
    (hcurv t ht).1, (hcurv t ht).2, (hcurv (t + 1) (by omega)).1, (hcurv (t + 1) (by omega)).2⟩

end LemmaBetaBeta

/-! ### Counterexamples (`\label{lemma:positive}` and `\label{lemma:beta:beta}`) -/

private lemma counterexample_base_props
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    {L_f W_d : ℝ} (hL : 0 ≤ L_f) (hW : 0 ≤ W_d) :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → ℝ := fun _ ↦ 1
    let δ : E → EReal := VariationalAnalysis.charIndicator ({0} : Set E)
    let g : E → ℝ := 0; let h : E → ℝ := 0; let d : E → ℝ := fun _ ↦ 1
    IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 ∧
      IsLSmooth f L_f ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (0 : ℝ) * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧ IsDenomRegular d 0 W_d ∧
      IsBoundedTrajectoryObjective f δ g A h d (fun _ ↦ 0) 1 1 1 1 ∧
      (0 : E) ∈ realSubdiff g 0 ∧ (0 : E) ∈ realSubdiff d 0 := by
  intro E f δ g h d
  have hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 := by
    rw [isBoundedEffectiveDomain_iff]; refine ⟨by norm_num, fun u hu ↦ ?_⟩
    rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top] at hu
    have : u = 0 := by
      by_contra hne
      exact hu.1 (VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hne))
    subst this; norm_num
  have hf : IsLSmooth f L_f := isLSmooth_iff.2 ⟨hL, differentiable_const _, fun u v ↦ by
    dsimp only [f]
    rw [(hasGradientAt_const u (1 : ℝ)).gradient, (hasGradientAt_const v (1 : ℝ)).gradient,
      sub_self, norm_zero]
    exact mul_nonneg hL (norm_nonneg (u - v))⟩
  have hprox : HasExactProximalOperators δ h := by
    rw [hasExactProximalOperators_def]
    refine ⟨fun μ hμ y' ↦ ⟨y', fun u _ ↦ ?_⟩, fun μ _ x' ↦ ⟨0, fun u _ ↦ ?_⟩⟩
    · dsimp only [h]
      change (1 / (2 * μ)) * ‖y' - y'‖ ^ 2 + 0 ≤ (1 / (2 * μ)) * ‖u - y'‖ ^ 2 + 0
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_zero]
      exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hμ.le)) (sq_nonneg _)
    · by_cases hu : u = 0
      · subst hu; simp [δ]
      · change (((1 / (2 * μ)) * ‖(0 : E) - x'‖ ^ 2 : ℝ) : EReal) + δ 0 ≤
          (((1 / (2 * μ)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) + δ u
        dsimp only [δ]
        rw [VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hu),
          EReal.coe_add_top]
        exact le_top
  have hdw : NonsmoothOptimization.IsWeaklyConvex W_d d :=
    (convexOn_const (1 : ℝ) convex_univ).isWeaklyConvexOn hW
  have hd : IsDenomRegular d 0 W_d := by
    rw [isDenomRegular_def, isDenomRegularD_def]
    exact Or.inl ⟨le_rfl, hW, fun _ _ ↦ by simp [d], hdw⟩
  have hbd : IsBoundedTrajectoryObjective f δ g A h d (fun _ ↦ 0) 1 1 1 1 := by
    rw [isBoundedTrajectoryObjective_def]; refine ⟨by norm_num, by norm_num, fun _ ↦ ?_⟩
    have hm : (0 : E) ∈ effDom (fractionalObj f δ g A h d) := by
      rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top]; exact ⟨by simp [δ], by simp [d]⟩
    have hF : (fractionalObj f δ g A h d 0).toReal = 1 := by
      rw [toReal_fractionalObj (VariationalAnalysis.charIndicator_ne_bot _ _)
        (mem_effDom_fractionalObj_iff.1 hm).1 (by simp [d])]
      rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton (0 : E)),
        EReal.toReal_zero]
      simp [f, g, h, d]
    exact ⟨hm, by norm_num [d], by norm_num [d], by rw [hF], by rw [hF]⟩
  exact ⟨hdom, hf, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ,
    fun _ _ ↦ by simp [h], hprox, hd, hbd,
    (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 0 convex_univ)).2 (by simp),
    (mem_realSubdiff_iff_of_isWeaklyConvex hdw).2 fun u ↦ by
      dsimp only [d]; rw [inner_zero_left, add_zero]
      linarith [mul_nonneg (div_nonneg hW zero_le_two) (sq_nonneg ‖u - 0‖)]⟩

/-- Counterexample for `\label{lemma:positive}` (`main.tex:476, 1450`): on
`EuclideanSpace ℝ (Fin 1)` with `ξ = 100 > 1`, all standing assumptions hold yet at `t = 1` the
stated constant `v̄ = 24 z̄²` fails strictly (`1 + 24 / 2020 < 141 / 40`). -/
theorem lemma_positive_vUpPaper_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → ℝ := fun _ ↦ 1
    let δ : E → EReal := VariationalAnalysis.charIndicator ({0} : Set E)
    let g : E → ℝ := 0; let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let h : E → ℝ := 0; let d : E → ℝ := fun _ ↦ 1
    let ξ : ℝ := 100; let θ : ℝ := 2; let p : ℝ := 1 / 2; let χ : ℝ := 21; let β₀ : ℝ := 20
    let x : ℕ → E := fun _ ↦ 0; let z₀ : E := EuclideanSpace.single 0 1
    let y : ℕ → E := fun t ↦ if t = 1 then β₀⁻¹ • z₀ else 0
    let z : ℕ → E := fun t ↦ if t = 0 then z₀ else 0
    let lam : ℕ → ℝ := fun t ↦
      modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)
    IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 ∧
      IsLSmooth f 0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (0 : ℝ) * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧ IsDenomRegular d 0 0 ∧
      IsAdmissibleSchedule ξ θ p χ ∧
      IsFADMMDTrajectory f δ g A h d 0 0 β₀ ξ θ p χ x y z lam ∧
      IsBoundedTrajectoryObjective f δ g A h d x 1 1 1 1 ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 1 1 ∧
      1 * 1 + vUpPaper (dualBound (z 0) 0) / penaltySeq β₀ ξ p 1 <
        modAugNumReal f δ g A h (x 1) (y 1) (z 1) (penaltySeq β₀ ξ p 1) (smoothSeq β₀ ξ p χ 1) := by
  intro E f δ g A h d ξ θ p χ β₀ x z₀ y z lam
  obtain ⟨hdom, hf, hg, hh, hlip, hprox, hd, hbd, h0g, h0d⟩ :=
    counterexample_base_props A le_rfl le_rfl
  have hsched : IsAdmissibleSchedule ξ θ p χ := by
    rw [isAdmissibleSchedule_def]
    refine ⟨by norm_num [ξ], by norm_num [θ], ⟨by norm_num [p], by norm_num [p]⟩, ?_⟩
    have hsq : Real.sqrt (1 + ξ) < (21 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [ξ]
    calc 2 * Real.sqrt (1 + ξ) < 2 * (21 / 2 : ℝ) := by gcongr
      _ = χ := by norm_num [χ]
  have hz₀_norm : ‖z₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hzb : dualBound (z 0) 0 = 1 := by rw [dualBound_def]; simp [z, hz₀_norm]
  have hβ₀_pos : (0 : ℝ) < β₀ := by norm_num [β₀]
  have htraj : IsFADMMDTrajectory f δ g A h d 0 0 β₀ ξ θ p χ x y z lam := by
    rw [isFADMMDTrajectory_def]; intro t
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hμ := smoothSeq_pos hsched hβ₀_pos t
    refine ⟨rfl, ⟨0, h0g, 0, h0d, fun u _ ↦ ?_⟩, fun u _ ↦ ?_, ?_⟩
    · by_cases hu : u = 0
      · subst hu; simp [x, δ, majObjD_def]
      · change majObjD f δ g A d 0 0 θ (y t) (z t) _ _ (x t) 0 0 (x (t + 1)) ≤
          majObjD f δ g A d 0 0 θ (y t) (z t) _ _ (x t) 0 0 u
        simp only [majObjD_def]
        rw [show δ u = ⊤ from
          VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hu),
          EReal.top_add_coe]
        exact le_top
    · change Optimization.nesterovSmooth h _ (y (t + 1)) + _ ≤ Optimization.nesterovSmooth h _ u + _
      dsimp only [h]
      rw [nesterovSmooth_zero_eq_zero hμ, nesterovSmooth_zero_eq_zero hμ]
      have hy_eq : y (t + 1) = yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t) := by
        rw [yCenter_eq_add hβ.ne']
        cases t with
        | zero => simp [x, y, z, penaltySeq_zero (by norm_num [p] : (0 : ℝ) < p), A]
        | succ k => simp [x, y, z, A]
      rw [← hy_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
      exact mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
    · cases t with
      | zero =>
        simp [x, y, z, penaltySeq_zero (by norm_num [p] : (0 : ℝ) < p), A,
          smul_inv_smul₀ (by norm_num [β₀] : β₀ ≠ 0)]
      | succ k => simp [x, y, z, A]
  have hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 1 1 := by
    rw [isLargeInitialPenalty_def, hzb, vDown_def]; norm_num [β₀, χ]
  refine ⟨hdom, hf, hg, hh, hlip, hprox, hd, hsched, htraj, hbd, hpen, ?_⟩
  have hμ₁ := smoothSeq_pos hsched hβ₀_pos 1
  have hU₁ : modAugNumReal f δ g A h (x 1) (y 1) (z 1)
      (penaltySeq β₀ ξ p 1) (smoothSeq β₀ ξ p χ 1) = 141 / 40 := by
    rw [modAugNumReal_def, lagSmooth_def]
    dsimp only [h, x]
    rw [nesterovSmooth_zero_eq_zero hμ₁, penaltySeq_one,
      show δ 0 = 0 from VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton (0 : E)),
      EReal.toReal_zero]
    have hny : ‖A 0 - y 1‖ = 1 / 20 := by
      simp only [y, A, map_zero, zero_sub, ↓reduceIte,
        norm_neg, norm_smul, Real.norm_eq_abs, hz₀_norm, mul_one]; norm_num [β₀]
    simp only [f, g, z, one_ne_zero, ↓reduceIte, inner_zero_right, add_zero, hny]
    norm_num [β₀, ξ]
  rw [hU₁, hzb, vUpPaper_def, penaltySeq_one]; norm_num [β₀, ξ]

/-- Counterexample for `\label{lemma:beta:beta}`(c) (`main.tex:492, 1516`): when `A = 0`, all
standing assumptions hold yet `curvModulusD` stays constant (`= 2`) while `penaltySeq → ∞`. -/
theorem lemma_beta_beta_zero_op_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → ℝ := fun _ ↦ 1
    let δ : E → EReal := VariationalAnalysis.charIndicator ({0} : Set E)
    let g : E → ℝ := 0; let A : E →L[ℝ] E := 0; let h : E → ℝ := 0; let d : E → ℝ := fun _ ↦ 1
    let ξ : ℝ := 1; let θ : ℝ := 2; let p : ℝ := 1 / 2; let χ : ℝ := 3; let β₀ : ℝ := 1
    let x : ℕ → E := fun _ ↦ 0; let y : ℕ → E := fun _ ↦ 0; let z : ℕ → E := fun _ ↦ 0
    let lam : ℕ → ℝ := fun t ↦
      modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)
    IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 ∧
      IsLSmooth f 1 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (0 : ℝ) * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧ IsDenomRegular d 0 1 ∧
      IsAdmissibleSchedule ξ θ p χ ∧
      IsFADMMDTrajectory f δ g A h d 1 1 β₀ ξ θ p χ x y z lam ∧
      IsBoundedTrajectoryObjective f δ g A h d x 1 1 1 1 ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 1 1 ∧
      ¬ ∃ ell_low > 0, ∀ t ≥ 1,
        penaltySeq β₀ ξ p t * ell_low ≤ curvModulusD A 1 1 (penaltySeq β₀ ξ p t) (lam t) := by
  intro E f δ g A h d ξ θ p χ β₀ x y z lam
  obtain ⟨hdom, hf, hg, hh, hlip, hprox, hd, hbd, h0g, h0d⟩ :=
    counterexample_base_props A zero_le_one zero_le_one
  have hsched : IsAdmissibleSchedule ξ θ p χ := by
    rw [isAdmissibleSchedule_def]
    refine ⟨by norm_num [ξ], by norm_num [θ], ⟨by norm_num [p], by norm_num [p]⟩, ?_⟩
    have hsq : Real.sqrt (1 + ξ) < (3 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [ξ]
    calc 2 * Real.sqrt (1 + ξ) < 2 * (3 / 2 : ℝ) := by gcongr
      _ = χ := by norm_num [χ]
  have hβ₀_pos : (0 : ℝ) < β₀ := by norm_num [β₀]
  have htraj : IsFADMMDTrajectory f δ g A h d 1 1 β₀ ξ θ p χ x y z lam := by
    rw [isFADMMDTrajectory_def]; intro t
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hμ := smoothSeq_pos hsched hβ₀_pos t
    refine ⟨rfl, ⟨0, h0g, 0, h0d, fun u _ ↦ ?_⟩, fun u _ ↦ ?_, by simp [x, y, z, A]⟩
    · by_cases hu : u = 0
      · subst hu; simp [x, δ, majObjD_def]
      · change majObjD f δ g A d 1 1 θ (y t) (z t) _ _ (x t) 0 0 (x (t + 1)) ≤
          majObjD f δ g A d 1 1 θ (y t) (z t) _ _ (x t) 0 0 u
        simp only [majObjD_def]
        rw [show δ u = ⊤ from
          VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hu),
          EReal.top_add_coe]
        exact le_top
    · change Optimization.nesterovSmooth h _ (y (t + 1)) + _ ≤ Optimization.nesterovSmooth h _ u + _
      dsimp only [h]
      rw [nesterovSmooth_zero_eq_zero hμ, nesterovSmooth_zero_eq_zero hμ,
        show yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t) = 0 by
          simp [yCenter_def, lagSmoothGradY_def, x, y, z, A]]
      dsimp only [y]
      rw [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
      exact mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
  have hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 1 1 := by
    rw [isLargeInitialPenalty_def, dualBound_def, vDown_def]; norm_num [z, β₀, χ]
  refine ⟨hdom, hf, hg, hh, hlip, hprox, hd, hsched, htraj, hbd, hpen, ?_⟩
  rintro ⟨ell_low, hell, hfor⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ell_low)
  let t : ℕ := (N + 1) ^ 2
  have hle := hfor t (Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N))
  have hlam : lam t = 1 := by
    dsimp [lam]; rw [modAugLagD_def, modAugNumReal_def, lagSmooth_def]
    dsimp only [h, x]
    rw [nesterovSmooth_zero_eq_zero (smoothSeq_pos hsched hβ₀_pos t),
      show δ 0 = 0 from VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton (0 : E)),
      EReal.toReal_zero]
    simp [f, g, d, y, z, A]
  have hcurv : curvModulusD A 1 1 (penaltySeq β₀ ξ p t) (lam t) = 2 := by
    rw [curvModulusD_def, hlam]; norm_num [A]
  have hpow : (t : ℝ) ^ p = (N : ℝ) + 1 := by
    rw [show (t : ℝ) = ((N : ℝ) + 1) ^ (2 : ℕ) by dsimp [t]; push_cast; ring,
      ← Real.rpow_natCast, show p = (2 : ℝ)⁻¹ by norm_num [p],
      ← Real.rpow_mul (by positivity)]; norm_num
  have hβ : penaltySeq β₀ ξ p t = 1 + ((N : ℝ) + 1) := by
    rw [penaltySeq_def, hpow]; norm_num [β₀, ξ]
  rw [hcurv, hβ] at hle
  nlinarith [(div_lt_iff₀ hell).1 hN]

end Papers.arxiv_2411_07496

end
