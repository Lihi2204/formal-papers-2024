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

public import Papers.arxiv_2412_09077.ContinuousRate

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2412_09077.Auxiliary

/-!
# Continuous-Time $o(1 / A_t)$ Convergence Rate under Linear Growth of $a_t$

This module formalizes the repaired Theorem 2 from Section 2 of
Yuan–Zhang (`arXiv:2412.09077v1`, lines 283–313), proving $A_t (f(X_t) - f^*) \to 0$ as
$t \to \infty$ under `0 ≤ A'_t ≤ d a_t` (`d ∈ (0, 1)`), eventual linear growth `a_t ≥ γ A_t`, and
the repaired lower bound `c_t ≥ γ₁ a_t` (`γ₁ > 0`).

## Main declarations

* `continuous_tendsto_zero_of_linear_growth`: repaired Theorem 2, proving `A_t (f(X_t) - f^*) →
  0` under `A'_t ≤ d a_t`,
  `a_t ≥ γ A_t`, and `c_t ≥ γ₁ a_t`.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 283–313):
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_of_linear_growth` (for the counterexample when
  `c_t ≥ γ₁ a_t` is omitted, see `Papers.arxiv_2412_09077.ContinuousCounterexample`).

## Formalization Notes

* `\label{thm:oecontinuousrate}` (Section 2, lines 290–313): omits a lower bound `c_t ≥ γ₁ a_t`
  (`γ₁ > 0`); see `Papers.arxiv_2412_09077.ContinuousCounterexample` for the counterexample and
  `Papers.arxiv_2412_09077.continuous_tendsto_zero_of_linear_growth` for the repaired theorem.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section ContinuousLittleOLinearGrowth

private lemma inner_gradient_sub_minimizer_nonneg' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : ContDiff ℝ 1 f) {xStar : H} (hxStar : xStar ∈ realMinimizerSet f) (x : H) :
    0 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
    x (mem_univ _) xStar (mem_univ _)
  have hfx : 0 ≤ f x - f xStar := sub_nonneg.2 (mem_realMinimizerSet_iff.1 hxStar x)
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at htan
  linarith

private lemma tendsto_zero_of_hasDerivAt_integrableOn_Ioi_le_const {t₀ C : ℝ} {u u' : ℝ → ℝ}
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hu_nonneg : ∀ t > t₀, 0 ≤ u t)
    (hu_int : IntegrableOn u (Ioi t₀) volume)
    (hbound : ∀ t > t₀, u' t ≤ C) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  set K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hKδ_le : K * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * K) := min_le_right _ _
    calc K * δ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hle hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  have hstep : ∀ N : ℝ, ∃ t ≥ N, t > t₀ + 1 ∧ ε ≤ u t := fun N ↦ by
    obtain ⟨t, htN, hdt⟩ := hnot (max N (t₀ + 2))
    have ht_ge_N : N ≤ t := (le_max_left _ _).trans htN
    have ht_gt : t₀ + 1 < t := by linarith [(le_max_right N (t₀ + 2)).trans htN]
    have hnn := hu_nonneg t (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdt
    exact ⟨t, ht_ge_N, ht_gt, hdt⟩
  have hdrop : ∀ t > t₀ + 1, ε ≤ u t → ∀ s ∈ Icc (t - δ) t, ε / 2 ≤ u s := by
    intro t ht hεt s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · linarith
    · have hs_gt : t₀ < s := by linarith [hs.1, hδ_le_half]
      have hcont : ContinuousOn u (Icc s t) := fun r hr ↦
        (hu_deriv r (lt_of_lt_of_le hs_gt hr.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ r ∈ Ioo s t, HasDerivAt u (u' r) r := fun r hr ↦
        hu_deriv r (lt_trans hs_gt hr.1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u u' hst hcont hdiff
      have hξ_gt : t₀ < ξ := lt_trans hs_gt hξ.1
      have hts_pos : 0 < t - s := sub_pos.2 hst
      have hts_le_δ : t - s ≤ δ := by linarith [hs.1]
      have hu'_le_K : u' ξ ≤ K := (hbound ξ hξ_gt).trans (le_max_left C 1)
      have hsub : u t - u s = u' ξ * (t - s) := by
        rw [hslope, div_mul_cancel₀ _ hts_pos.ne']
      have hmvt : u t - u s ≤ K * δ := by
        calc u t - u s = u' ξ * (t - s) := hsub
          _ ≤ K * (t - s) := mul_le_mul_of_nonneg_right hu'_le_K hts_pos.le
          _ ≤ K * δ := mul_le_mul_of_nonneg_left hts_le_δ hK_pos.le
      linarith
  choose next hnext_ge hnext_gt hnext_u using hstep
  let seq : ℕ → ℝ := Nat.rec (next (t₀ + 2)) (fun _ prev ↦ next (prev + 1))
  have hseq_gt : ∀ k : ℕ, t₀ + 1 < seq k := fun k ↦ by
    cases k with
    | zero => exact hnext_gt (t₀ + 2)
    | succ k => exact hnext_gt (seq k + 1)
  have hseq_u : ∀ k : ℕ, ε ≤ u (seq k) := fun k ↦ by
    cases k with
    | zero => exact hnext_u (t₀ + 2)
    | succ k => exact hnext_u (seq k + 1)
  have hseq_step : ∀ k : ℕ, seq k + 1 ≤ seq (k + 1) := fun k ↦ hnext_ge (seq k + 1)
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (lt_add_one _) (hseq_step k)
  have hIcc_sub : ∀ k : ℕ, Icc (seq k - δ) (seq k) ⊆ Ioi t₀ := fun k s hs ↦ by
    have hgt : t₀ + 1 < seq k := hseq_gt k
    have hs1 : seq k - δ ≤ s := hs.1
    change t₀ < s
    linarith [hδ_le_half]
  have hdisj :
      Pairwise fun i j : ℕ ↦ Disjoint (Ioc (seq i - δ) (seq i)) (Ioc (seq j - δ) (seq j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    have hstep_ij : seq i + 1 ≤ seq j := by
      have : i + 1 ≤ j := hlt
      exact (hseq_step i).trans (hseq_mono.monotone this)
    rw [Set.disjoint_iff]
    intro s ⟨hs1, hs2⟩
    linarith [hs1.2, hs2.1, hδ_le_half]
  have hint_pos : ∀ k : ℕ, (ε / 2) * δ ≤ ∫ t in Ioc (seq k - δ) (seq k), u t := fun k ↦ by
    have hIoc_sub : Ioc (seq k - δ) (seq k) ⊆ Ioi t₀ := Ioc_subset_Icc_self.trans (hIcc_sub k)
    have hu_k : IntegrableOn u (Ioc (seq k - δ) (seq k)) volume := hu_int.mono_set hIoc_sub
    have hc_k : IntegrableOn (fun _ : ℝ ↦ ε / 2) (Ioc (seq k - δ) (seq k)) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hle := setIntegral_mono_on hc_k hu_k measurableSet_Ioc fun s hs ↦
      hdrop (seq k) (hseq_gt k) (hseq_u k) s (Ioc_subset_Icc_self hs)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle
    simpa [sub_sub_cancel, mul_comm] using hle
  have hsum_le : ∀ N : ℕ, (N : ℝ) * ((ε / 2) * δ) ≤ ∫ t in Ioi t₀, u t := fun N ↦ by
    have hfin : ∀ k ∈ Finset.range N, IntegrableOn u (Ioc (seq k - δ) (seq k)) volume :=
      fun k _ ↦ hu_int.mono_set (Ioc_subset_Icc_self.trans (hIcc_sub k))
    have hunion_sub : (⋃ k ∈ Finset.range N, Ioc (seq k - δ) (seq k)) ⊆ Ioi t₀ :=
      Set.iUnion₂_subset fun k _ ↦ Ioc_subset_Icc_self.trans (hIcc_sub k)
    have hsum_int :
        (∑ k ∈ Finset.range N, ∫ t in Ioc (seq k - δ) (seq k), u t) =
          ∫ t in ⋃ k ∈ Finset.range N, Ioc (seq k - δ) (seq k), u t := by
      symm
      exact integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
        (fun i _ j _ hij ↦ hdisj hij) hfin
    have hmono_int :
        (∫ t in ⋃ k ∈ Finset.range N, Ioc (seq k - δ) (seq k), u t) ≤ ∫ t in Ioi t₀, u t := by
      refine setIntegral_mono_set hu_int ?_ hunion_sub.eventuallySubset
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hu_nonneg t ht
    calc (N : ℝ) * ((ε / 2) * δ) = ∑ _ ∈ Finset.range N, (ε / 2) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in Ioc (seq k - δ) (seq k), u t :=
          Finset.sum_le_sum fun k _ ↦ hint_pos k
      _ = ∫ t in ⋃ k ∈ Finset.range N, Ioc (seq k - δ) (seq k), u t := hsum_int
      _ ≤ ∫ t in Ioi t₀, u t := hmono_int
  have hpos_step : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ t in Ioi t₀, u t) / ((ε / 2) * δ))
  have hlt := (div_lt_iff₀ hpos_step).1 hN
  linarith [hsum_le N]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Repaired Theorem 2:** If `(X, Z)` solves the continuous
symplectic ODE with `A_t = a_t b_t`, `0 ≤ A'_t ≤ d a_t` for some `d ∈ (0, 1)`, `a_t ≥ γ A_t` for
`t ≥ t₀`, and the repaired lower bound `c_t ≥ γ₁ a_t` (`γ₁ > 0`) for `t ≥ t₀`, then
`A_t (f(X_t) - f^*) → 0` as `t → ∞`. -/
theorem continuous_tendsto_zero_of_linear_growth {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    {d : ℝ} (hd : d ∈ Ioo 0 1)
    (hA_nonneg : ∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t)
    (hA_le : ∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ d * a t)
    {γ γ₁ t₀ : ℝ} (hγ : 0 < γ) (hγ₁ : 0 < γ₁) (ht₀ : 0 ≤ t₀)
    (ha_ge : ∀ t ≥ t₀, γ * (a t * b t) ≤ a t)
    (hc_ge : ∀ t ≥ t₀, γ₁ * a t ≤ c t) :
    Tendsto (fun t ↦ (a t * b t) * (f (X t) - realMinValue f)) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  set A : ℝ → ℝ := fun s ↦ a s * b s
  set u : ℝ → ℝ := fun t ↦ A t * (f (X t) - realMinValue f)
  set E : ℝ → ℝ := continuousLyapunov L f A X Z xStar
  set u' : ℝ → ℝ := fun t ↦
    deriv A t * (f (X t) - realMinValue f) + A t * ⟪gradient f (X t), deriv X t⟫_ℝ
  have hA_le_a : ∀ t > 0, deriv A t ≤ a t := fun t ht ↦
    (hA_le t ht).trans (mul_le_of_le_one_left (hsol.a_pos ht).le hd.2.le)
  have hE_anti := (antitoneOn_continuousLyapunov hf_conv hf_diff hsol hA_nonneg hA_le_a hxStar).1
  have hint_inner :=
    (integrableOn_and_integral_inner_grad_le hf_conv hf_diff hsol hA_nonneg hA_le_a hxStar).1
  have hu_cont : ContinuousOn u (Ioi t₀) :=
    (hsol.continuousOn_mul_ab.mono (fun _ ht ↦ ht₀.trans (le_of_lt ht))).mul
      ((hf_diff.continuous.comp_continuousOn
        (hsol.continuousOn_X.mono (fun _ ht ↦ ht₀.trans (le_of_lt ht)))).sub continuousOn_const)
  have hu_int : IntegrableOn u (Ioi t₀) volume := by
    have h1d : 0 < 1 - d := sub_pos.2 hd.2
    have hC_pos : 0 < (γ * (1 - d))⁻¹ := inv_pos.2 (mul_pos hγ h1d)
    refine (hint_inner.mono_set (Ioi_subset_Ioi ht₀)).const_mul ((γ * (1 - d))⁻¹) |>.mono'
      (hu_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht
    have hAt_nn : 0 ≤ A t := mul_nonneg (hsol.a_pos ht_pos).le (hsol.b_pos ht_pos).le
    have hgap_nn : 0 ≤ f (X t) - realMinValue f := sub_realMinValue_nonneg ⟨xStar, hxStar⟩ (X t)
    have htan : f (X t) - realMinValue f ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      have h1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
        (X t) (mem_univ _) xStar (mem_univ _)
      rw [realMinValue_eq_apply hxStar]
      rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at h1
      linarith
    have hsub_le : (1 - d) * a t ≤ a t - deriv A t := by linarith [hA_le t ht_pos]
    have ha_ge_t : γ * A t ≤ a t := ha_ge t ht.le
    have hmul1 : γ * (1 - d) * A t * (f (X t) - realMinValue f) ≤
        (1 - d) * a t * (f (X t) - realMinValue f) := by
      have := mul_le_mul_of_nonneg_right ha_ge_t h1d.le
      have := mul_le_mul_of_nonneg_right this hgap_nn
      linarith
    have hmul2 : (1 - d) * a t * (f (X t) - realMinValue f) ≤
        (a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      have hinner_nn := inner_gradient_sub_minimizer_nonneg' hf_conv hf_diff hxStar (X t)
      exact mul_le_mul hsub_le htan hgap_nn (sub_nonneg.2 (hA_le_a t ht_pos))
    have hu_nn : 0 ≤ u t := mul_nonneg hAt_nn hgap_nn
    rw [Real.norm_of_nonneg hu_nn]
    dsimp only [u]
    calc A t * (f (X t) - realMinValue f)
        = (γ * (1 - d))⁻¹ * (γ * (1 - d) * A t * (f (X t) - realMinValue f)) := by
          field_simp [hγ.ne', h1d.ne']
      _ ≤ (γ * (1 - d))⁻¹ * ((a t - deriv A t) * ⟪gradient f (X t), X t - xStar⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (hmul1.trans hmul2) hC_pos.le
  have hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht
    have hA_d := hsol.hasDerivAt_mul_ab ht_pos
    have hfX_fd : HasFDerivAt f (innerSL ℝ (gradient f (X t))) (X t) :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hf_diff.differentiable_one (X t)).hasGradientAt
    have hfX := (hfX_fd.comp_hasDerivAt t (hsol.hasDerivAt_X ht_pos)).sub_const (realMinValue f)
    have hmul := hA_d.mul hfX
    convert hmul using 1
    · rfl
    · rw [innerSL_apply_apply]; rfl
  have hu_nn : ∀ t > t₀, 0 ≤ u t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht
    exact mul_nonneg (mul_nonneg (hsol.a_pos ht_pos).le (hsol.b_pos ht_pos).le)
      (sub_realMinValue_nonneg ⟨xStar, hxStar⟩ (X t))
  have hbound : ∀ t > t₀, u' t ≤ E 0 / (2 * γ₁) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht
    have hbt_pos : 0 < b t := hsol.b_pos ht_pos
    have hat_pos : 0 < a t := hsol.a_pos ht_pos
    have hbx' : b t • deriv X t = Z t - X t - c t • posDefInv L hL (gradient f (X t)) := by
      have hz := hsol.Z_eq_of_pos ht_pos
      abel_nf at hz ⊢
      rw [hz]
      abel
    have hterm2 : A t * ⟪gradient f (X t), deriv X t⟫_ℝ =
        a t * ⟪gradient f (X t), Z t - xStar⟫_ℝ - a t * ⟪gradient f (X t), X t - xStar⟫_ℝ -
          a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 := by
      have h1 : A t * ⟪gradient f (X t), deriv X t⟫_ℝ =
          a t * ⟪gradient f (X t), b t • deriv X t⟫_ℝ := by
        rw [inner_smul_right]; dsimp only [A]; ring
      rw [h1, hbx', show Z t - X t - c t • posDefInv L hL (gradient f (X t)) =
          (Z t - xStar) - (X t - xStar) - c t • posDefInv L hL (gradient f (X t)) by abel,
        inner_sub_right, inner_sub_right, inner_smul_right]
      have hinv_sq : ⟪gradient f (X t), posDefInv L hL (gradient f (X t))⟫_ℝ =
          normL (posDefInv L hL) (gradient f (X t)) ^ 2 := by
        rw [real_inner_comm, normL_sq (isPosDefOp_posDefInv hL).isPositive]
      rw [hinv_sq]
      ring
    have htan : f (X t) - realMinValue f ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      have h1 := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ (hf_diff.differentiable_one z).hasGradientAt)).1 hf_conv
        (X t) (mem_univ _) xStar (mem_univ _)
      rw [realMinValue_eq_apply hxStar]
      rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at h1
      linarith
    have hfirst : (deriv A t - a t) * ⟪gradient f (X t), X t - xStar⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA_le_a t ht_pos))
        (inner_gradient_sub_minimizer_nonneg' hf_conv hf_diff hxStar (X t))
    have hcs := abs_inner_le_normL_posDefInv_mul_normL hL (gradient f (X t)) (Z t - xStar)
    have hinner_le : a t * ⟪gradient f (X t), Z t - xStar⟫_ℝ ≤
        a t * normL (posDefInv L hL) (gradient f (X t)) * normL L (Z t - xStar) := by
      have hle := (le_abs_self _).trans hcs
      nlinarith [hat_pos]
    have hquad : a t * normL (posDefInv L hL) (gradient f (X t)) * normL L (Z t - xStar) -
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 ≤
        normL L (Z t - xStar) ^ 2 / (4 * γ₁) := by
      have hca : γ₁ * a t ^ 2 ≤ a t * c t := by nlinarith [hc_ge t ht.le, hat_pos]
      have hsq : 0 ≤ (2 * γ₁ * a t * normL (posDefInv L hL) (gradient f (X t)) -
          normL L (Z t - xStar)) ^ 2 := sq_nonneg _
      have hmul_le : a t * normL (posDefInv L hL) (gradient f (X t)) * normL L (Z t - xStar) -
          γ₁ * a t ^ 2 * normL (posDefInv L hL) (gradient f (X t)) ^ 2 ≤
          normL L (Z t - xStar) ^ 2 / (4 * γ₁) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hsq]
      have hdiff_le : γ₁ * a t ^ 2 * normL (posDefInv L hL) (gradient f (X t)) ^ 2 ≤
          a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
        mul_le_mul_of_nonneg_right hca (sq_nonneg _)
      linarith
    have hZ_le_E : (1 / 2 : ℝ) * normL L (Z t - xStar) ^ 2 ≤ E 0 := by
      have h1 := half_normL_sub_sq_le_continuousLyapunov L (A := A) X Z
        (mul_nonneg (hsol.a_pos ht_pos).le (hsol.b_pos ht_pos).le)
        (isMinOn_univ_iff.2 (mem_realMinimizerSet_iff.1 hxStar))
      have h2 := hE_anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht_pos.le) ht_pos.le
      exact h1.trans h2
    have hZ_div : normL L (Z t - xStar) ^ 2 / (4 * γ₁) ≤ E 0 / (2 * γ₁) := by
      have : normL L (Z t - xStar) ^ 2 / (4 * γ₁) =
          ((1 / 2 : ℝ) * normL L (Z t - xStar) ^ 2) / (2 * γ₁) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hZ_le_E (by positivity)
    have hderiv_mul := mul_le_mul_of_nonneg_left htan (hA_nonneg t ht_pos)
    dsimp only [u']
    linarith
  exact tendsto_zero_of_hasDerivAt_integrableOn_Ioi_le_const hu_deriv hu_nn hu_int hbound

end ContinuousLittleOLinearGrowth

end Papers.arxiv_2412_09077
