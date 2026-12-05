module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.ContinuousLyapunovAlpha

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2412_09077.Auxiliary
import Papers.arxiv_2412_09077.ContinuousLittleOLinear

/-!
# Continuous-Time $o(1 / A_t)$ Convergence Rate for Sublinear $b_t$ and Concrete Witnesses

This module formalizes Theorem 3 and Examples 3–4 from Section 2 of Yuan–Zhang
(`arXiv:2412.09077v1`, lines 371–425), establishing $o(1 / (a_t b_t))$ objective-gap convergence
when $t / b_t \to \beta > 0$, together with the polynomial $o(1 / t^p)$ schedule, exponential
$o(\exp(-\lambda t))$ schedule, and a 2D non-scalar witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2412_09077.continuous_tendsto_zero_of_sublinear_b`: repaired Theorem 3 for
  sublinear `b_t` (`t / b_t → β > 0`).
* `Papers.arxiv_2412_09077.continuous_tendsto_zero_polynomial`,
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_exponential`,
  `Papers.arxiv_2412_09077.continuous_littleO_witness_diagPosDefOp2`: polynomial and exponential
  $o(1 / A_t)$ examples and 2D non-scalar witness.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 371–425, Theorem 3, polynomial &
  exponential $o(1 / A_t)$ examples):
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_of_sublinear_b`,
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_polynomial`,
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_exponential`,
  `Papers.arxiv_2412_09077.continuous_littleO_witness_diagPosDefOp2`.

## Formalization Notes

* Section 2, line 420: `\tilde{b}_t = d \tilde{b}_t = d p^{-1} t` is a typographical slip for
  `\tilde{b}_t = d b_t = d p^{-1} t`
  (`Papers.arxiv_2412_09077.continuous_tendsto_zero_polynomial`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section ContinuousLittleOSublinearB

private lemma choose_alpha_bounds {d : ℝ} (hd : d ∈ Ioo 0 1) (M : ℝ) :
    let α : ℝ := (1 - d) / (2 * (1 + max 0 M))
    0 < α ∧ α * (1 + max 0 M) ≤ 1 - d ∧ α < 1 := by
  intro α
  have h1d : 0 < 1 - d := sub_pos.2 hd.2
  have h1M : 0 < 1 + max 0 M := by linarith [le_max_left 0 M]
  have hα_pos : 0 < α := div_pos h1d (by positivity)
  have hα_le : α * (1 + max 0 M) ≤ 1 - d := by
    rw [show α * (1 + max 0 M) = (1 - d) / 2 by dsimp only [α]; field_simp [h1M.ne']]
    linarith
  have hα_lt1 : α < 1 := by
    have : α ≤ α * (1 + max 0 M) := le_mul_of_one_le_right hα_pos.le (by linarith [le_max_left 0 M])
    linarith [hd.1]
  exact ⟨hα_pos, hα_le, hα_lt1⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Repaired Theorem 3 (`Manuscript.tex` lines 371–415):** Under `0 ≤ A'_t ≤ d a_t`
(`d ∈ (0, 1)`), eventual bound `c'_t ≤ M a_t` on `[t₁, ∞)` (`t₁ > 0`), `c_t ≤ γ a_t` for
`t ≥ t₀`, and `t / b_t → β ∈ (0, ∞)`, we have `A_t (f(X_t) - f^*) → 0` as `t → ∞`. -/
theorem continuous_tendsto_zero_of_sublinear_b {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    {d : ℝ} (hd : d ∈ Ioo 0 1)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t)
    {t₁ M : ℝ} (ht₁ : 0 < t₁)
    (hc_diff : ∀ t ≥ t₁, DifferentiableAt ℝ c t)
    (hc_deriv_le : ∀ t ≥ t₁, deriv c t ≤ M * a t)
    {γ t₀ : ℝ} (hγ : 0 < γ)
    (hc_le : ∀ t ≥ t₀, c t ≤ γ * a t)
    {β : ℝ} (hβ : 0 < β)
    (hb_lim : Tendsto (fun t ↦ t / b t) atTop (𝓝 β)) :
    Tendsto (fun t ↦ (a t * b t) * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  set A : ℝ → ℝ := fun s ↦ a s * b s
  set E : ℝ → ℝ := continuousLyapunov L f A X Z xStar
  set G : ℝ → ℝ := continuousAuxG L f c X Z xStar
  have hA_le_a : ∀ t > 0, deriv A t ≤ a t := fun t ht ↦
    (hA_le t ht).trans (mul_le_of_le_one_left (hsol.a_pos ht).le hd.2.le)
  obtain ⟨_, E_inf, _, hE_lim⟩ :=
    antitoneOn_continuousLyapunov hf_conv hf_diff hsol hA_nonneg hA_le_a hxStar
  set α : ℝ := (1 - d) / (2 * (1 + max 0 M))
  have h1d : 0 < 1 - d := sub_pos.2 hd.2
  obtain ⟨hα_pos, hα_le, _⟩ := choose_alpha_bounds hd M
  obtain ⟨_, _, ⟨Eα_inf, _, hEα_lim⟩, hvel_int⟩ :=
    antitoneOn_continuousLyapunovAlpha hf_conv hf_diff hsol hd hA_le ht₁
      hc_diff hc_deriv_le hxStar hα_pos hα_le
  have hG_lim : Tendsto G atTop (𝓝 ((Eα_inf - E_inf) / α)) := by
    have h1 := (hEα_lim.sub hE_lim).div_const α
    refine h1.congr fun t ↦ ?_
    have hEα_eq : continuousLyapunovAlpha L f a b c X Z xStar α t - E t = α * G t := by
      rw [continuousLyapunovAlpha_def]; ring
    rw [hEα_eq, mul_div_cancel_left₀ _ hα_pos.ne']
  have hb_inv_lim : Tendsto (fun t ↦ b t / t) atTop (𝓝 β⁻¹) := by
    simpa [inv_div] using hb_lim.inv₀ hβ.ne'
  have hb_top : Tendsto b atTop atTop := by
    have hid : Tendsto (fun t : ℝ ↦ (b t / t) * t) atTop atTop :=
      hb_inv_lim.pos_mul_atTop (inv_pos.2 hβ) tendsto_id
    refine hid.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  have hc_gap_lim : Tendsto (fun t ↦ c t * (f (X t) - f xStar)) atTop (𝓝 0) := by
    set E₀ : ℝ := A 0 * (f x₀ - f xStar) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2
    have h0_lim : Tendsto (fun t ↦ γ * E₀ / b t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hb_top : Tendsto (fun t ↦ γ * E₀ / b t) atTop (𝓝 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (hsol.c_pos ht).le (sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar (X t)))
    · filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht)
      have ht_ge : t₀ ≤ t := (le_max_left t₀ 1).trans ht
      have hgap_nn : 0 ≤ f (X t) - f xStar :=
        sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar (X t))
      have hrate : A t * (f (X t) - f xStar) ≤ E₀ := by
        have h1 := le_continuousLyapunov L f A X Z xStar t
        have h2 := (antitoneOn_continuousLyapunov hf_conv hf_diff hsol hA_nonneg hA_le_a hxStar).1
          (mem_Ici.2 le_rfl) (mem_Ici.2 ht_pos.le) ht_pos.le
        rw [continuousLyapunov_zero L f A hsol.X_zero hsol.Z_zero xStar] at h2
        exact h1.trans h2
      have h1 : c t * (f (X t) - f xStar) ≤ γ * a t * (f (X t) - f xStar) :=
        mul_le_mul_of_nonneg_right (hc_le t ht_ge) hgap_nn
      have h2 : γ * a t * (f (X t) - f xStar) = (γ / b t) * (A t * (f (X t) - f xStar)) := by
        dsimp only [A]
        field_simp [(hsol.b_pos ht_pos).ne']
      calc c t * (f (X t) - f xStar) ≤ (γ / b t) * (A t * (f (X t) - f xStar)) := h1.trans_eq h2
        _ ≤ (γ / b t) * E₀ := mul_le_mul_of_nonneg_left hrate
            (div_nonneg hγ.le (hsol.b_pos ht_pos).le)
        _ = γ * E₀ / b t := by ring
  set G_inf : ℝ := (Eα_inf - E_inf) / α
  set q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * normL L (X t - xStar) ^ 2 -
    innerL L (X t - xStar) (Z t - xStar)
  have hq_lim : Tendsto q atTop (𝓝 G_inf) := by
    have h1 := hG_lim.sub hc_gap_lim
    rw [sub_zero] at h1
    refine h1.congr fun t ↦ ?_
    dsimp only [G, q]
    rw [continuousAuxG_def]
    ring
  have hint_inner :=
    (integrableOn_and_integral_inner_grad_le hf_conv hf_diff hsol hA_nonneg hA_le_a hxStar).1
  set Hfn : ℝ → ℝ := fun t ↦ A t * (f (X t) - realMinValue f) +
    (1 / 2 : ℝ) * normL L (Z t - X t) ^ 2
  have hH_eq : ∀ t : ℝ, Hfn t = E t + q t := fun t ↦ by
    have hnorm_zx : normL L (Z t - X t) ^ 2 = normL L (Z t - xStar) ^ 2 -
        2 * innerL L (X t - xStar) (Z t - xStar) + normL L (X t - xStar) ^ 2 := by
      have hsplit : Z t - X t = (Z t - xStar) - (X t - xStar) := by abel
      rw [hsplit, normL_sub_sq hL.isPositive,
        innerL_comm hL.isSymmetric (Z t - xStar) (X t - xStar)]
    dsimp only [Hfn, E, q]
    rw [continuousLyapunov_def, realMinValue_eq_apply hxStar, hnorm_zx]
    ring
  have hH_lim : Tendsto Hfn atTop (𝓝 (E_inf + G_inf)) :=
    (hE_lim.add hq_lim).congr' (Eventually.of_forall fun t ↦ (hH_eq t).symm)
  set T₀ : ℝ := max (max t₀ t₁) 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hint_norm :=
    (integrableOn_and_integral_normL_grad_sq_le hf_conv hf_diff ⟨xStar, hxStar⟩ hsol hA_nonneg
      hA_le_a).1
  have hH_meas : AEStronglyMeasurable (fun t ↦ Hfn t / t) (volume.restrict (Ioi T₀)) := by
    have hsub : Ioi T₀ ⊆ Ici 0 := Ioi_subset_Ici hT₀_pos.le
    have hnorm_cont : ContinuousOn (fun t ↦ normL L (Z t - X t) ^ 2) (Ioi T₀) := by
      refine ContinuousOn.congr ?_ (fun t _ ↦ normL_sq hL.isPositive (Z t - X t))
      have hZX := (hsol.continuousOn_Z.mono hsub).sub (hsol.continuousOn_X.mono hsub)
      exact (L.continuous.comp_continuousOn hZX).inner hZX
    have hH_cont : ContinuousOn Hfn (Ioi T₀) :=
      ((hsol.continuousOn_mul_ab.mono hsub).mul
        ((hf_diff.continuous.comp_continuousOn
          (hsol.continuousOn_X.mono hsub)).sub
          continuousOn_const)).add (continuousOn_const.mul hnorm_cont)
    exact (hH_cont.div continuousOn_id (fun t ht ↦ (lt_trans hT₀_pos ht).ne')).aestronglyMeasurable
      measurableSet_Ioi
  have hH_div_int : IntegrableOn (fun t ↦ Hfn t / t) (Ioi T₀) volume := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
      ((hb_inv_lim.eventually (Iic_mem_nhds (by linarith [inv_pos.2 hβ] : β⁻¹ < β⁻¹ + 1))).and
        (eventually_gt_atTop T₀))
    set T₁ : ℝ := max T₀ M₀
    have hT₀T₁ : T₀ ≤ T₁ := le_max_left _ _
    have hIoc_int : IntegrableOn (fun t ↦ Hfn t / t) (Ioc T₀ T₁) volume := by
      have hsub : Icc T₀ T₁ ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT₀_pos.le)
      have hnorm_cont : ContinuousOn (fun t ↦ normL L (Z t - X t) ^ 2) (Icc T₀ T₁) := by
        refine ContinuousOn.congr ?_ (fun t _ ↦ normL_sq hL.isPositive (Z t - X t))
        have hZX := (hsol.continuousOn_Z.mono hsub).sub (hsol.continuousOn_X.mono hsub)
        exact (L.continuous.comp_continuousOn hZX).inner hZX
      have hcont : ContinuousOn (fun t ↦ Hfn t / t) (Icc T₀ T₁) := by
        have hH_cont : ContinuousOn Hfn (Icc T₀ T₁) :=
          ((hsol.continuousOn_mul_ab.mono hsub).mul
            ((hf_diff.continuous.comp_continuousOn
              (hsol.continuousOn_X.mono hsub)).sub
              continuousOn_const)).add (continuousOn_const.mul hnorm_cont)
        exact hH_cont.div continuousOn_id fun t ht ↦ (hT₀_pos.trans_le ht.1).ne'
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi_int : IntegrableOn (fun t ↦ Hfn t / t) (Ioi T₁) volume := by
      set C_b : ℝ := β⁻¹ + 1
      have hCb_pos : 0 < C_b := by positivity
      have hdom_int : IntegrableOn
          (fun t ↦ (C_b / (1 - d)) * ((a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) +
            C_b * (b t * normL L (deriv X t) ^ 2) +
            γ * (a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2))
          (Ioi T₁) volume := by
        have hT₁_ge_0 : 0 ≤ T₁ := (hT₀_pos.le).trans hT₀T₁
        have hT₁_ge_t₁ : t₁ ≤ T₁ := ((le_max_right t₀ t₁).trans (le_max_left _ _)).trans hT₀T₁
        exact (((hint_inner.mono_set (Ioi_subset_Ioi hT₁_ge_0)).const_mul (C_b / (1 - d))).add
          ((hvel_int.mono_set (Ioi_subset_Ioi hT₁_ge_t₁)).const_mul C_b)).add
          ((hint_norm.mono_set (Ioi_subset_Ioi hT₁_ge_0)).const_mul γ)
      refine hdom_int.mono' (hH_meas.mono_set (Ioi_subset_Ioi hT₀T₁)) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht_ge_M₀ : M₀ ≤ t := (le_max_right T₀ M₀).trans (le_of_lt ht)
      have hb_div_le : b t / t ≤ C_b := (hM₀ t ht_ge_M₀).1
      have ht_gt_T₀ : T₀ < t := lt_of_le_of_lt hT₀T₁ ht
      have ht_pos : 0 < t := lt_trans hT₀_pos ht_gt_T₀
      have ht_ge_1 : 1 ≤ t := ((le_max_right (max t₀ t₁) 1).trans hT₀T₁).trans (le_of_lt ht)
      have ht_ge_t₀ : t₀ ≤ t := ((le_max_left t₀ t₁).trans (le_max_left _ _)).trans ht_gt_T₀.le
      have hH_nn : 0 ≤ Hfn t := add_nonneg
        (mul_nonneg (mul_nonneg (hsol.a_pos ht_pos).le (hsol.b_pos ht_pos).le)
          (sub_realMinValue_nonneg ⟨xStar, hxStar⟩ (X t)))
        (by positivity)
      rw [Real.norm_of_nonneg (div_nonneg hH_nn ht_pos.le)]
      have hgap_nn : 0 ≤ f (X t) - realMinValue f :=
        sub_realMinValue_nonneg ⟨xStar, hxStar⟩ (X t)
      have htan : f (X t) - realMinValue f ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
        have h1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
          (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
          (X t) (mem_univ _) xStar (mem_univ _)
        rw [realMinValue_eq_apply hxStar]
        rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at h1
        linarith
      have hsub_le : (1 - d) * a t ≤ a t - deriv A t := by linarith [hA_le t ht_pos]
      have hterm1 : A t * (f (X t) - realMinValue f) / t ≤
          (C_b / (1 - d)) * ((a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) := by
        have h1 : A t * (f (X t) - realMinValue f) / t =
            (b t / t) * a t * (f (X t) - realMinValue f) := by dsimp only [A]; ring
        have h2 : (b t / t) * a t * (f (X t) - realMinValue f) ≤
            C_b * a t * (f (X t) - realMinValue f) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hb_div_le (hsol.a_pos ht_pos).le) hgap_nn
        have h3 : C_b * a t * (f (X t) - realMinValue f) ≤
            (C_b / (1 - d)) * ((a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) := by
          have ha_le : a t ≤ (1 - d)⁻¹ * (a t - deriv A t) := by
            rw [← div_eq_inv_mul, le_div_iff₀ h1d]
            linarith
          calc C_b * a t * (f (X t) - realMinValue f)
              ≤ C_b * ((1 - d)⁻¹ * (a t - deriv A t)) * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
                mul_le_mul (mul_le_mul_of_nonneg_left ha_le hCb_pos.le) htan hgap_nn
                  (mul_nonneg hCb_pos.le (mul_nonneg (inv_nonneg.2 h1d.le)
                    (sub_nonneg.2 (hA_le_a t ht_pos))))
            _ = (C_b / (1 - d)) * ((a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) := by
                ring
        exact h1 ▸ h2.trans h3
      have hzx_eq : Z t - X t = b t • deriv X t + c t • posDefInv L hL (gradient f (X t)) := by
        rw [hsol.Z_eq_of_pos ht_pos]; abel
      have hpar := half_normL_add_sq_le hL.isPositive (b t • deriv X t)
        (c t • posDefInv L hL (gradient f (X t)))
      rw [← hzx_eq, normL_smul, normL_smul, abs_of_nonneg (hsol.b_pos ht_pos).le,
        abs_of_nonneg (hsol.c_pos ht_pos).le, mul_pow, mul_pow] at hpar
      have hterm2 : (1 / 2 : ℝ) * normL L (Z t - X t) ^ 2 / t ≤
          C_b * (b t * normL L (deriv X t) ^ 2) +
            γ * (a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) := by
        have hb2 : b t ^ 2 / t ≤ C_b * b t := by
          rw [show b t ^ 2 / t = (b t / t) * b t by ring]
          exact mul_le_mul_of_nonneg_right hb_div_le (hsol.b_pos ht_pos).le
        have hc2 : c t ^ 2 / t ≤ γ * (a t * c t) := by
          have h1 : c t ^ 2 / t ≤ c t ^ 2 := div_le_self (sq_nonneg _) ht_ge_1
          have h2 : c t ^ 2 ≤ (γ * a t) * c t := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hc_le t ht_ge_t₀) (hsol.c_pos ht_pos).le
          linarith
        calc (1 / 2 : ℝ) * normL L (Z t - X t) ^ 2 / t
            ≤ (b t ^ 2 * normL L (deriv X t) ^ 2 +
                c t ^ 2 * normL L (posDefInv L hL (gradient f (X t))) ^ 2) / t :=
              div_le_div_of_nonneg_right hpar ht_pos.le
          _ = (b t ^ 2 / t) * normL L (deriv X t) ^ 2 +
                (c t ^ 2 / t) * normL (posDefInv L hL) (gradient f (X t)) ^ 2 := by
              rw [normL_posDefInv_apply hL]; ring
          _ ≤ (C_b * b t) * normL L (deriv X t) ^ 2 +
                (γ * (a t * c t)) * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _))
                (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))
          _ = C_b * (b t * normL L (deriv X t) ^ 2) +
                γ * (a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) := by ring
      rw [show Hfn t / t = A t * (f (X t) - realMinValue f) / t +
          (1 / 2 : ℝ) * normL L (Z t - X t) ^ 2 / t by dsimp only [Hfn]; ring]
      linarith
    have hunion : Ioc T₀ T₁ ∪ Ioi T₁ = Ioi T₀ := Set.Ioc_union_Ioi_eq_Ioi hT₀T₁
    rw [← hunion]
    exact hIoc_int.union hIoi_int
  have hL_zero : E_inf + G_inf = 0 :=
    eq_zero_of_tendsto_of_integrableOn_div_id hH_lim hH_div_int
  rw [hL_zero] at hH_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (mul_nonneg (hsol.a_pos ht).le (hsol.b_pos ht).le)
      (sub_realMinValue_nonneg ⟨xStar, hxStar⟩ (X t))
  · exact Eventually.of_forall fun t ↦ by
      dsimp only [Hfn]
      linarith [sq_nonneg (normL L (Z t - X t))]

/-- **Example 3 (`Manuscript.tex` lines 419–421):** Polynomial $o(1 / t^p)$ convergence rate for
the rescaled schedule `a_t = d⁻¹ p t^{p-1}`, `b_t = d p⁻¹ t`, `c_t = a_t` with `1 ≤ p` and
`d ∈ (0, 1)`. -/
theorem continuous_tendsto_zero_polynomial {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {x₀ : H} {X Z : ℝ → H} {p d : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hp : 1 ≤ p) (hd : d ∈ Ioo 0 1)
    (hsol : IsSymplecticODESol L hL f
      (fun t ↦ d⁻¹ * polyODEA p t) (fun t ↦ d * polyODEB p t) (fun t ↦ d⁻¹ * polyODEC p t)
      x₀ X Z) :
    Tendsto (fun t ↦ t ^ p * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmul : ∀ t ≥ 0, (d⁻¹ * polyODEA p t) * (d * polyODEB p t) = t ^ p := fun t ht ↦ by
    rw [show (d⁻¹ * polyODEA p t) * (d * polyODEB p t) =
        (d⁻¹ * d) * (polyODEA p t * polyODEB p t) by ring,
      inv_mul_cancel₀ hd.1.ne', one_mul, polyODEA_mul_b_eq hp ht]
  have hderiv_mul : ∀ t > 0, deriv (fun s ↦ (d⁻¹ * polyODEA p s) * (d * polyODEB p s)) t =
      d * (d⁻¹ * polyODEA p t) := fun t ht ↦ by
    have hev : (fun s ↦ (d⁻¹ * polyODEA p s) * (d * polyODEB p s)) =ᶠ[𝓝 t]
        fun s ↦ polyODEA p s * polyODEB p s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hmul s hs.le, polyODEA_mul_b_eq hp hs.le]
    rw [hev.deriv_eq, deriv_polyODE_mul_eq hp ht]
    field_simp [hd.1.ne']
  have hc_eq : (fun s ↦ d⁻¹ * polyODEC p s) = fun s ↦ d⁻¹ * (p * s ^ (p - 1)) :=
    funext fun s ↦ by rw [polyODEC_def]
  have hc_diff : ∀ t ≥ (1 : ℝ), DifferentiableAt ℝ (fun s ↦ d⁻¹ * polyODEC p s) t := fun t ht ↦ by
    rw [hc_eq]
    have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (p - 1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))).differentiableAt
    exact ((hpow.const_mul p).const_mul d⁻¹)
  have hc_deriv_le : ∀ t ≥ (1 : ℝ),
      deriv (fun s ↦ d⁻¹ * polyODEC p s) t ≤ (p - 1) * (d⁻¹ * polyODEA p t) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ d⁻¹ * (p * s ^ (p - 1)))
        (d⁻¹ * (p * ((p - 1) * t ^ (p - 1 - 1)))) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul p).const_mul d⁻¹
    rw [hc_eq, hd1.deriv]
    have hle : t ^ (p - 1 - 1) ≤ t ^ (p - 1) := by
      rw [Real.rpow_sub_one ht_pos.ne' (p - 1)]
      exact div_le_self (Real.rpow_nonneg ht_pos.le _) ht
    have hmul_le := mul_le_mul_of_nonneg_left hle (mul_nonneg (inv_nonneg.2 hd.1.le)
      (mul_nonneg hp_pos.le (sub_nonneg.2 hp)))
    rw [polyODEA_def]
    linarith
  have hb_lim : Tendsto (fun t ↦ t / (d * polyODEB p t)) atTop (𝓝 (p / d)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [polyODEB_def]
    field_simp [hd.1.ne', hp_pos.ne', ht.ne']
  have hres := continuous_tendsto_zero_of_sublinear_b hf_conv hf_diff hΩ hsol hd
    (fun t ht ↦ by
      rw [hderiv_mul t ht]
      exact mul_nonneg hd.1.le (mul_nonneg (inv_nonneg.2 hd.1.le) (polyODEA_pos hp ht).le))
    (fun t ht ↦ (hderiv_mul t ht).le)
    (t₁ := 1) (M := p - 1) zero_lt_one hc_diff hc_deriv_le
    (γ := 1) (t₀ := 0) zero_lt_one (fun t _ ↦ by simp [polyODEA_def, polyODEC_def])
    (β := p / d) (div_pos hp_pos hd.1) hb_lim
  refine hres.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hmul t ht]

/-- **Example 4 (`Manuscript.tex` lines 423–425):** Exponential $o(\exp(-\lambda t))$ convergence
rate for `a_t = d⁻¹ λ exp(λ t)`, `b_t = d λ⁻¹`, `c_t = a_t` with `λ > 0` and `d ∈ (0, 1)`. -/
theorem continuous_tendsto_zero_exponential {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {x₀ : H} {X Z : ℝ → H} {lam d : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hlam : 0 < lam) (hd : d ∈ Ioo 0 1)
    (hsol : IsSymplecticODESol L hL f
      (fun t ↦ d⁻¹ * expODEA lam t) (fun t ↦ d * expODEB lam t) (fun t ↦ d⁻¹ * expODEC lam t)
      x₀ X Z) :
    Tendsto (fun t ↦ Real.exp (lam * t) * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  have hmul : ∀ t, (d⁻¹ * expODEA lam t) * (d * expODEB lam t) = Real.exp (lam * t) := fun t ↦ by
    rw [show (d⁻¹ * expODEA lam t) * (d * expODEB lam t) =
        (d⁻¹ * d) * (expODEA lam t * expODEB lam t) by ring,
      inv_mul_cancel₀ hd.1.ne', one_mul, expODEA_mul_b_eq hlam t]
  have hderiv_mul : ∀ t > 0, deriv (fun s ↦ (d⁻¹ * expODEA lam s) * (d * expODEB lam s)) t =
      d * (d⁻¹ * expODEA lam t) := fun t _ ↦ by
    have heq : (fun s ↦ (d⁻¹ * expODEA lam s) * (d * expODEB lam s)) =
        fun s ↦ expODEA lam s * expODEB lam s := funext fun s ↦ by
      rw [hmul s, expODEA_mul_b_eq hlam s]
    rw [heq, deriv_expODE_mul_eq hlam t]
    field_simp [hd.1.ne']
  have hres := continuous_tendsto_zero_of_linear_growth hf_conv hf_diff hΩ hsol hd
    (fun t _ ↦ by
      rw [hderiv_mul t ‹_›]
      exact mul_nonneg hd.1.le (mul_nonneg (inv_nonneg.2 hd.1.le) (expODEA_pos hlam t).le))
    (fun t ht ↦ (hderiv_mul t ht).le)
    (γ := lam * d⁻¹) (γ₁ := 1) (t₀ := 0) (mul_pos hlam (inv_pos.2 hd.1)) zero_lt_one le_rfl
    (fun t _ ↦ le_of_eq (by rw [hmul t, expODEA_def]; ring))
    (fun t _ ↦ by simp [expODEA_def, expODEC_def])
  exact hres.congr fun t ↦ by rw [hmul t]

omit [CompleteSpace H] in
/-- **2D non-scalar $o(1 / A_t)$ witness:** on `EuclideanSpace ℝ (Fin 2)` with `diagPosDefOp2`
(`diag(5, 2)`) and `f(x) = (1/2) ‖x‖_{diagPosDefOp2}²`, the explicit exponential trajectory
`continuous_ode_witness_diagPosDefOp2` satisfies `exp(t/2) * (f(X t) - realMinValue f) → 0` as
`t → ∞`. -/
theorem continuous_littleO_witness_diagPosDefOp2 :
    let hL : IsPosDefOp diagPosDefOp2 := isPosDefOp_diagPosDefOp2_and_nonscalar.1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * normL diagPosDefOp2 x ^ 2
    let a : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * (Real.exp (t / 2) - 1)) • x₀
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) := X
    ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (realMinimizerSet f).Nonempty ∧
      IsSymplecticODESol diagPosDefOp2 hL f a b c x₀ X Z ∧
      Tendsto (fun t ↦ (a t * b t) * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  intro hL f a b c x₀ X Z
  obtain ⟨hf_conv, hf_diff, hΩ, hsol, hAnn, _, _⟩ := continuous_ode_witness_diagPosDefOp2
  have hAle : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ (1 / 2 : ℝ) * a t := fun t _ ↦ by
    have heq : (fun s ↦ a s * b s) = fun s ↦ Real.exp (s / 2) := funext fun s ↦ by simp [a, b]
    have hd : HasDerivAt (fun s ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
      ((hasDerivAt_id t).div_const 2).exp
    rw [heq, hd.deriv]
    dsimp only [a]
    linarith
  exact ⟨hf_conv, hf_diff, hΩ, hsol,
    continuous_tendsto_zero_of_linear_growth hf_conv hf_diff hΩ hsol
      (d := 1 / 2) ⟨by norm_num, by norm_num⟩ hAnn hAle
      (γ := 1) (γ₁ := 1) (t₀ := 0) zero_lt_one zero_lt_one le_rfl
      (fun t _ ↦ by simp [a, b]) (fun t _ ↦ by simp [a])⟩

end ContinuousLittleOSublinearB

end Papers.arxiv_2412_09077
