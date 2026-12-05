module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yijie Wang, Grani A. Hanasusanto, and Chin Pang Ho, "Generalization Bounds for Contextual Stochastic
Optimization using Kernel Regression", arXiv:2407.10764 (snapshot dated 2024-07-15),
https://arxiv.org/abs/2407.10764. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_10764/README.md. -/

public import Papers.arxiv_2407_10764.Setup

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Finite-Sample Generalization Bound for Spherical Nadaraya--Watson Regression

Formalization of Proposition 1 of arXiv:2407.10764 (snapshot
dated 2024-07-15), deriving the high-probability finite-sample error bound for the spherical
Nadaraya--Watson conditional expected loss estimator at a fixed decision $\bm x$.

## Main declarations

- `Papers.arxiv_2407_10764.generalization_bound_fixed`: tail probability upper bound
  $\mathbb{P}(|\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})] -
  \hat{\mathbb{E}}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]| > L_\gamma h + \epsilon) \le
  2 \exp(-n c \underline{f} h^p \epsilon^2 / 2)$.
- `Papers.arxiv_2407_10764.generalization_bound_fixed_prob`: complementary confidence
  lower bound
  $1 - 2 \exp(-n c \underline{f} h^p \epsilon^2 / 2) \le
  \mathbb{P}(|\dots| \le L_\gamma h + \epsilon)$.

## Source correspondence

From `Manuscript.tex` (snapshot dated 2024-07-15):

- Proposition 1 (`\label{thm:navie_finite_bd}`, lines 268--396): `generalization_bound_fixed`,
  `generalization_bound_fixed_prob`.

## Formalization Notes

Proposition 1 requires the ball $\overline{B}(\bm\gamma, h)$ to lie almost everywhere in the
support of the covariate marginal density $f$ (`hf_ball`) so that $c \underline{f} h^p \le p_h$
holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_10764

section Helpers

private def piProdEquiv (n : ℕ) (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    (Fin n → α × β) ≃ᵐ (Fin n → α) × (Fin n → β) where
  toFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private noncomputable def prodPiKernel (n : ℕ) {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : Kernel α β) [IsMarkovKernel κ] : Kernel (Fin n → α) (Fin n → β) :=
  Kernel.mk
    (fun avec ↦ Measure.pi fun i ↦ κ (avec i))
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun (i : Fin n) (avec : Fin n → α) ↦ (⟨κ (avec i), inferInstance⟩ : ProbabilityMeasure β))
      fun i ↦ (κ.measurable.comp (measurable_pi_apply i)).subtype_mk)

private lemma prodPiKernel_apply (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (avec : Fin n → α) :
    prodPiKernel n κ avec = Measure.pi (fun i ↦ κ (avec i)) := rfl

private instance (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : IsMarkovKernel (prodPiKernel n κ) :=
  ⟨fun avec ↦ by rw [prodPiKernel_apply]; infer_instance⟩

private lemma map_pi_eq_pi_compProd (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ : Measure (α × β)) [IsProbabilityMeasure μ₀]
    (κ : Kernel α β) [IsMarkovKernel κ] (hκ : μ₀.fst ⊗ₘ κ = μ₀) :
    (Measure.pi fun _ : Fin n ↦ μ₀).map (piProdEquiv n α β) =
      (Measure.pi fun _ : Fin n ↦ μ₀.fst) ⊗ₘ prodPiKernel n κ := by
  let lhs := (Measure.pi fun _ : Fin n ↦ μ₀).map (piProdEquiv n α β)
  let rhs := (Measure.pi fun _ : Fin n ↦ μ₀.fst) ⊗ₘ prodPiKernel n κ
  change lhs = rhs
  refine Measure.ext_prod_pi fun S hS s hs ↦ ?_
  let B : Set (Fin n → β) := Set.univ.pi s
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ hs i
  let ν₁ : Measure (Fin n → α) := (lhs.restrict (Set.univ ×ˢ B)).fst
  let ν₂ : Measure (Fin n → α) := (rhs.restrict (Set.univ ×ˢ B)).fst
  have hν₁ : ∀ U, MeasurableSet U → ν₁ U = lhs (U ×ˢ B) := fun U hU ↦ by
    rw [Measure.fst_apply hU, Measure.restrict_apply (measurable_fst hU)]
    congr 1; ext ⟨a, b⟩; simp
  have hν₂ : ∀ U, MeasurableSet U → ν₂ U = rhs (U ×ˢ B) := fun U hU ↦ by
    rw [Measure.fst_apply hU, Measure.restrict_apply (measurable_fst hU)]
    congr 1; ext ⟨a, b⟩; simp
  have hfst_eq : ν₁ = ν₂ := by
    refine Measure.ext_pi fun T hT ↦ ?_
    have hT_meas : MeasurableSet (Set.univ.pi T) := MeasurableSet.univ_pi hT
    rw [hν₁ _ hT_meas, hν₂ _ hT_meas]
    have hlhs_val : lhs (Set.univ.pi T ×ˢ B) =
        ∏ i : Fin n, ∫⁻ a in T i, κ a (s i) ∂μ₀.fst := by
      rw [Measure.map_apply (piProdEquiv n α β).measurable (hT_meas.prod hB)]
      have hpre : piProdEquiv n α β ⁻¹' (Set.univ.pi T ×ˢ B) =
          Set.univ.pi fun i ↦ T i ×ˢ s i := by
        ext w
        simp [piProdEquiv, B, Set.mem_pi, Set.mem_prod, forall_and]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← hκ]
      rw [Measure.compProd_apply_prod (hT i) (hs i)]
    have hrhs_val : rhs (Set.univ.pi T ×ˢ B) =
        ∏ i : Fin n, ∫⁻ a in T i, κ a (s i) ∂μ₀.fst := by
      rw [Measure.compProd_apply_prod hT_meas hB]
      dsimp only [B]
      simp_rw [prodPiKernel_apply, Measure.pi_pi]
      rw [← lintegral_indicator hT_meas]
      have hfn : (Set.univ.pi T).indicator (fun avec : Fin n → α ↦ ∏ i, κ (avec i) (s i)) =
          fun avec ↦ ∏ i, (T i).indicator (fun a ↦ κ a (s i)) (avec i) := by
        ext avec
        by_cases hmem : avec ∈ Set.univ.pi T
        · rw [Set.indicator_of_mem hmem]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Set.indicator_of_mem (hmem i (Set.mem_univ i))]
        · rw [Set.indicator_of_notMem hmem]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hmem
          obtain ⟨i₀, hi₀⟩ := hmem
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hfn, TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦
        ((Kernel.measurable_coe κ (hs i)).indicator (hT i))]
      exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator (hT i) (fun a ↦ κ a (s i))
    exact hlhs_val.trans hrhs_val.symm
  have hres := congrArg (fun ν : Measure (Fin n → α) ↦ ν S) hfst_eq
  rwa [hν₁ S hS, hν₂ S hS] at hres

private lemma measurable_nwExpectedLoss {n d p q : ℕ} (h : ℝ)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (hℓ_meas : Measurable (ℓ x)) :
    Measurable (fun pq : (Fin n → EuclideanSpace ℝ (Fin p)) ×
        (Fin n → EuclideanSpace ℝ (Fin q)) ↦
      nwExpectedLoss h pq.1 pq.2 ℓ γ x) := by
  simp_rw [nwExpectedLoss_apply, ProbabilityTheory.nadarayaWatsonEstimator_eq_ite]
  have hK : ∀ i : Fin n, Measurable (fun γvec : Fin n → EuclideanSpace ℝ (Fin p) ↦
      sphericalKernel (dist γ (γvec i) / h)) := fun i ↦
    measurable_sphericalKernel.comp
      (((continuous_const.dist continuous_id).measurable.comp (measurable_pi_apply i)).div_const h)
  have hdenom : Measurable (fun γvec : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h γvec γ) := by
    simp_rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ hK i
  have hnum : Measurable (fun pq : (Fin n → EuclideanSpace ℝ (Fin p)) ×
      (Fin n → EuclideanSpace ℝ (Fin q)) ↦
      ∑ i : Fin n, sphericalKernel (dist γ (pq.1 i) / h) * ℓ x (pq.2 i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hK i).comp measurable_fst).mul (hℓ_meas.comp ((measurable_pi_apply i).comp measurable_snd))
  exact Measurable.ite ((hdenom.comp measurable_fst) (measurableSet_singleton 0))
    measurable_const (hnum.div (hdenom.comp measurable_fst))

private lemma cond_hoeffding_tail {n d p q : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    {h Lγ ε : ℝ} (hh : 0 < h) (hLγ : 0 ≤ Lγ) (hε₀ : 0 ≤ ε)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hℓ_meas : Measurable (ℓ x))
    (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    (hm_lip : ∀ γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    (γ : EuclideanSpace ℝ (Fin p)) (γvec : Fin n → EuclideanSpace ℝ (Fin p)) :
    (prodPiKernel n κ γvec).real
        {ξvec | Lγ * h + ε < |conditionalLoss κ ℓ x γ - nwExpectedLoss h γvec ξvec ℓ γ x|} ≤
      if (Finset.univ.filter fun i : Fin n ↦ dist γ (γvec i) ≤ h).card = 0 then 1
      else 2 * Real.exp (-2 * ε ^ 2 *
        ((Finset.univ.filter fun i : Fin n ↦ dist γ (γvec i) ≤ h).card : ℝ)) := by
  let S := Finset.univ.filter fun i : Fin n ↦ dist γ (γvec i) ≤ h
  split_ifs with hS
  · exact measureReal_le_one
  · rw [prodPiKernel_apply]
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    let Pξ : Measure (Fin n → EuclideanSpace ℝ (Fin q)) := Measure.pi fun i ↦ κ (γvec i)
    let m : Fin n → ℝ := fun i ↦ conditionalLoss κ ℓ x (γvec i)
    let Y : Fin n → (Fin n → EuclideanSpace ℝ (Fin q)) → ℝ :=
      fun i ξvec ↦ ℓ x (ξvec i) - m i
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
      (hℓ_meas.comp (measurable_pi_apply i)).sub_const _
    have hY_indep : iIndepFun Y Pξ :=
      (iIndepFun_pi (μ := fun i ↦ κ (γvec i)) (fun _ ↦ aemeasurable_id)).comp
        (fun i ξ ↦ ℓ x ξ - m i) fun i ↦ hℓ_meas.sub_const _
    have hY_neg_indep : iIndepFun (fun i ξvec ↦ -Y i ξvec) Pξ :=
      hY_indep.comp (fun _ u ↦ -u) fun _ ↦ measurable_neg
    have hY_int_zero : ∀ i, ∫ ξvec, Y i ξvec ∂Pξ = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun j ↦ κ (γvec j)) i
      have heq : ∫ ξvec, Y i ξvec ∂Pξ = ∫ ξ, (ℓ x ξ - m i) ∂(κ (γvec i)) :=
        hmp.hasLaw.integral_comp (hℓ_meas.sub_const _).aestronglyMeasurable
      rw [heq]
      have hint : Integrable (ℓ x) (κ (γvec i)) :=
        Integrable.of_mem_Icc 0 1 hℓ_meas.aemeasurable (ae_of_all _ hℓ_range)
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
        ← conditionalLoss_apply κ ℓ x (γvec i), sub_self]
    have hY_subG : ∀ i, HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0) ^ 2) Pξ := fun i ↦ by
      have hm_eq : ((‖(1 - m i) - (-m i)‖₊ / 2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) ^ 2 := by
        have hdiff : (1 - m i) - (-m i) = 1 := by ring
        rw [hdiff, nnNorm_one]
      rw [← hm_eq]
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i).aemeasurable ?_
        (hY_int_zero i)
      refine ae_of_all _ fun ξvec ↦ ?_
      have hr := hℓ_range (ξvec i)
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hY_neg_subG : ∀ i, HasSubgaussianMGF (fun ξvec ↦ -Y i ξvec) ((1 / 2 : ℝ≥0) ^ 2) Pξ :=
      fun i ↦ by
        have hm_eq : ((‖m i - (m i - 1)‖₊ / 2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) ^ 2 := by
          have hdiff : m i - (m i - 1) = 1 := by ring
          rw [hdiff, nnNorm_one]
        rw [← hm_eq]
        refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i).neg.aemeasurable ?_ ?_
        · refine ae_of_all _ fun ξvec ↦ ?_
          have hr := hℓ_range (ξvec i)
          exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
        · change ∫ ξvec, -(Y i ξvec) ∂Pξ = 0
          rw [integral_neg, hY_int_zero i, neg_zero]
    have hbias : |conditionalLoss κ ℓ x γ - conditionalExpectationSurrogate κ h γvec ℓ γ x| ≤
        Lγ * h :=
      abs_conditionalLoss_sub_surrogate_le_of_nonempty hh γvec hLγ hm_lip γ hne
    have hsub : {ξvec | Lγ * h + ε < |conditionalLoss κ ℓ x γ - nwExpectedLoss h γvec ξvec ℓ γ x|} ⊆
        {ξvec | ε * (S.card : ℝ) ≤ ∑ i ∈ S, Y i ξvec} ∪
          {ξvec | ε * (S.card : ℝ) ≤ ∑ i ∈ S, (-Y i ξvec)} := by
      intro ξvec hξvec
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hξvec ⊢
      have htri : |conditionalLoss κ ℓ x γ - nwExpectedLoss h γvec ξvec ℓ γ x| ≤
          |conditionalLoss κ ℓ x γ - conditionalExpectationSurrogate κ h γvec ℓ γ x| +
            |conditionalExpectationSurrogate κ h γvec ℓ γ x - nwExpectedLoss h γvec ξvec ℓ γ x| :=
        abs_sub_le _ _ _
      have hmad : ε < |conditionalExpectationSurrogate κ h γvec ℓ γ x -
          nwExpectedLoss h γvec ξvec ℓ γ x| := by linarith
      have hdiff : conditionalExpectationSurrogate κ h γvec ℓ γ x -
            nwExpectedLoss h γvec ξvec ℓ γ x =
          (-(∑ i ∈ S, Y i ξvec)) / (S.card : ℝ) := by
        rw [conditionalExpectationSurrogate_of_count_ne_zero κ hh γvec ℓ γ x hne,
          nwExpectedLoss_of_count_ne_zero hh ξvec ℓ x hne, ← sub_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Y, m]
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_pos hcard_pos, lt_div_iff₀ hcard_pos] at hmad
      rcases abs_cases (∑ i ∈ S, Y i ξvec) with ⟨habs, _⟩ | ⟨habs, _⟩
      · left; linarith
      · right; rw [Finset.sum_neg_distrib]; linarith
    have htail_pos : Pξ.real {ξvec | ε * (S.card : ℝ) ≤ ∑ i ∈ S, Y i ξvec} ≤
        Real.exp (-2 * ε ^ 2 * (S.card : ℝ)) := by
      have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s := S)
        (fun i _ ↦ hY_subG i) (ε := ε * (S.card : ℝ)) (mul_nonneg hε₀ (Nat.cast_nonneg S.card))
      refine hhoeff.trans_eq ?_
      congr 1
      have hsum : (2 * ∑ _ ∈ S, ((1 / 2 : ℝ) ^ 2)) = (S.card : ℝ) / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      push_cast
      rw [hsum]
      field_simp [hcard_pos.ne']
    have htail_neg : Pξ.real {ξvec | ε * (S.card : ℝ) ≤ ∑ i ∈ S, (-Y i ξvec)} ≤
        Real.exp (-2 * ε ^ 2 * (S.card : ℝ)) := by
      have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_neg_indep (s := S)
        (fun i _ ↦ hY_neg_subG i) (ε := ε * (S.card : ℝ)) (mul_nonneg hε₀ (Nat.cast_nonneg S.card))
      refine hhoeff.trans_eq ?_
      congr 1
      have hsum : (2 * ∑ _ ∈ S, ((1 / 2 : ℝ) ^ 2)) = (S.card : ℝ) / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      push_cast
      rw [hsum]
      field_simp [hcard_pos.ne']
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end Helpers

section GeneralizationBound

/-- Finite-sample generalization bound (tail form) at a fixed decision $\bm x$: under i.i.d.
sampling $(\tilde{\bm\gamma}^i, \tilde{\bm\xi}^i) \sim \mu_0$ with regular conditional kernel
$\kappa$ ($\mu_0.\mathrm{fst} \otimes_m \kappa = \mu_0$), $L_\gamma$-Lipschitz conditional
expectation, marginal covariate density bounded below by $\underline{f} > 0$ almost everywhere on
$\overline{B}(\bm\gamma, h)$, $\ell(\bm x, \cdot) \in [0, 1]$, and $\epsilon \in [0, 1]$,
$$\mathbb{P}\left(\left|\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})] -
\hat{\mathbb{E}}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]\right| > L_\gamma h + \epsilon\right)
\le 2\exp\left(-\frac{n c \underline{f} h^p \epsilon^2}{2}\right).$$ -/
theorem generalization_bound_fixed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d p q : ℕ} [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    (hf_ball : ∀ᵐ θ ∂volume.restrict (Metric.closedBall γ h), f θ ≠ 0)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hℓ_meas : Measurable (ℓ x)) (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
    (hm_lip : ∀ γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    P.real {ω | Lγ * h + ε <
        |conditionalLoss κ ℓ x γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} ≤
      2 * Real.exp (-(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * ε ^ 2 / 2) := by
  let E_bad : Set ((Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → EuclideanSpace ℝ (Fin q))) :=
    {pq | Lγ * h + ε < |conditionalLoss κ ℓ x γ - nwExpectedLoss h pq.1 pq.2 ℓ γ x|}
  have hE_meas : MeasurableSet E_bad :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        (measurable_const.sub (measurable_nwExpectedLoss h γ x hℓ_meas)))
  have hmap_pair : Measurable (fun ω ↦ (fun i ↦ γSamp i ω, fun i ↦ ξSamp i ω)) :=
    (measurable_pi_iff.mpr hγ_meas).prodMk (measurable_pi_iff.mpr hξ_meas)
  have hlaw_pi : HasLaw (fun ω ↦ (fun i ↦ γSamp i ω, fun i ↦ ξSamp i ω))
      ((Measure.pi fun _ : Fin n ↦ μ₀).map (piProdEquiv n _ _)) P := by
    refine ⟨hmap_pair.aemeasurable, ?_⟩
    have hpi := hindep.hasLaw_pi hlaw
    have hcomp : (fun ω ↦ (fun i ↦ γSamp i ω, fun i ↦ ξSamp i ω)) =
        (piProdEquiv n _ _) ∘ (fun ω i ↦ (γSamp i ω, ξSamp i ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (piProdEquiv n _ _).measurable.aemeasurable
      hpi.aemeasurable, hpi.map_eq]
  have hPre_eq : {ω | Lγ * h + ε < |conditionalLoss κ ℓ x γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} =
      (fun ω ↦ (fun i ↦ γSamp i ω, fun i ↦ ξSamp i ω)) ⁻¹' E_bad := rfl
  let μγ_pi : Measure (Fin n → EuclideanSpace ℝ (Fin p)) := Measure.pi fun _ ↦ μ₀.fst
  have hP_eq_int : P.real {ω | Lγ * h + ε < |conditionalLoss κ ℓ x γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} =
      ∫ γvec, (prodPiKernel n κ γvec).real (Prod.mk γvec ⁻¹' E_bad) ∂μγ_pi := by
    rw [hPre_eq, ← map_measureReal_apply hmap_pair hE_meas, hlaw_pi.map_eq,
      map_pi_eq_pi_compProd n μ₀ κ hκ, measureReal_def, Measure.compProd_apply hE_meas]
    have hmeas_sl : Measurable fun γvec ↦ prodPiKernel n κ γvec (Prod.mk γvec ⁻¹' E_bad) :=
      Kernel.measurable_kernel_prodMk_left hE_meas
    rw [← integral_toReal hmeas_sl.aemeasurable
      (ae_of_all _ fun γvec ↦ measure_lt_top _ _)]
    rfl
  let A : Fin n → Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    fun i ↦ (Function.eval i : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) ⁻¹'
      Metric.closedBall γ h
  have hB : MeasurableSet (Metric.closedBall γ h) := Metric.isClosed_closedBall.measurableSet
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hB.preimage (measurable_pi_apply i)
  have hA_indep : iIndepSet A μγ_pi := (iIndepSet_iff_meas_biInter hA_meas).mpr fun s ↦
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ₀.fst) (fun _ ↦ aemeasurable_id)).meas_biInter (S := s)
      fun _ _ ↦ ⟨Metric.closedBall γ h, hB, rfl⟩
  let p_h : ℝ := μ₀.fst.real (Metric.closedBall γ h)
  have hA_prob : ∀ i, μγ_pi.real (A i) = p_h := fun i ↦ by
    rw [← map_measureReal_apply (measurable_pi_apply i) hB,
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀.fst) i).map_eq]
  have hcard_eq : ∀ γvec : Fin n → EuclideanSpace ℝ (Fin p),
      (Finset.univ.filter fun i : Fin n ↦ dist γ (γvec i) ≤ h).card = eventCount A γvec := by
    intro γvec
    rw [eventCount_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : dist γ (γvec i) ≤ h
    · have hmem : γvec ∈ A i := by
        simpa [A, Metric.mem_closedBall, dist_comm] using hi
      simp [hi, hmem]
    · have hnmem : γvec ∉ A i := by
        simpa [A, Metric.mem_closedBall, dist_comm] using hi
      simp [hi, hnmem]
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2 * Real.exp (-2 * ε ^ 2 * (k : ℝ))
  have hpt : ∀ γvec : Fin n → EuclideanSpace ℝ (Fin p),
      (prodPiKernel n κ γvec).real (Prod.mk γvec ⁻¹' E_bad) ≤ g (eventCount A γvec) := by
    intro γvec
    dsimp only [g]
    rw [← hcard_eq γvec]
    exact cond_hoeffding_tail hh hLγ hε₀ hℓ_meas hℓ_range hm_lip γ γvec
  have hlaw_cnt := hasLaw_eventCount hA_indep hA_meas measureReal_nonneg measureReal_le_one hA_prob
  have hint_rhs : Integrable (fun γvec ↦ g (eventCount A γvec)) μγ_pi := by
    have hev : Measurable (eventCount A) := by
      simp only [eventCount_def]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hA_meas i)
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := g)).comp hev).aestronglyMeasurable 2
      (ae_of_all _ fun γvec ↦ ?_)
    dsimp only [g]
    split_ifs
    · norm_num
    · rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-2 * ε ^ 2 * (eventCount A γvec : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ε]) (Nat.cast_nonneg _))
      linarith
  have hint_lhs : Integrable (fun γvec ↦ (prodPiKernel n κ γvec).real (Prod.mk γvec ⁻¹' E_bad))
      μγ_pi := by
    refine Integrable.of_bound
      ((Kernel.measurable_kernel_prodMk_left hE_meas).ennreal_toReal.aestronglyMeasurable) 1
      (ae_of_all _ fun γvec ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hmono : P.real {ω | Lγ * h + ε < |conditionalLoss κ ℓ x γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} ≤
      ∫ γvec, g (eventCount A γvec) ∂μγ_pi :=
    hP_eq_int ▸ integral_mono hint_lhs hint_rhs hpt
  have hbin_eq : ∫ γvec, g (eventCount A γvec) ∂μγ_pi =
      2 * (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n - (1 - p_h) ^ n := by
    have hint_bin := hlaw_cnt.integral_comp
      (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := g)).aestronglyMeasurable
    change ∫ γvec, (g ∘ eventCount A) γvec ∂μγ_pi = _
    rw [hint_bin, integral_binomial]
    dsimp only
    simp only [Fintype.card_fin, smul_eq_mul]
    have hsplit : Finset.Iic n = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    have hfull : ∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * p_h ^ k * (1 - p_h) ^ (n - k)) *
          (2 * Real.exp (-2 * ε ^ 2 * (k : ℝ))) =
        2 * (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n := by
      have hpow := add_pow (p_h * Real.exp (-2 * ε ^ 2)) (1 - p_h) n
      rw [add_comm (1 - p_h) (p_h * Real.exp (-2 * ε ^ 2)), hpow, ← n.range_succ_eq_Iic,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hsplit, Finset.sum_insert (by simp)] at hfull ⊢
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero,
      Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, g, ↓reduceIte] at hfull ⊢
    have hsum_pos : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * p_h ^ k * (1 - p_h) ^ (n - k) * g k =
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * p_h ^ k * (1 - p_h) ^ (n - k) *
          (2 * Real.exp (-2 * ε ^ 2 * (k : ℝ))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [g, hk0]
    linarith
  have h1 : 2 * (1 - p_h + p_h * Real.exp (-2 * ε ^ 2)) ^ n - (1 - p_h) ^ n ≤
      2 * Real.exp (-(n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2))) :=
    two_mul_pow_sub_le_two_exp n measureReal_nonneg measureReal_le_one
  have h2 : 1 - Real.exp (-2 * ε ^ 2) ≥ ε ^ 2 / 2 := one_sub_exp_neg_two_mul_sq_ge hε₀ hε₁
  have h3 : unitBallVolumeConst p * fLower * h ^ p ≤ p_h :=
    measureReal_closedBall_ge_of_density_lower hf_dens hfLower_pos hf_lower γ hh.le hf_ball
  have hexp_le : -(n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2)) ≤
      -(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * ε ^ 2 / 2 := by
    have hmul : (n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * (ε ^ 2 / 2) ≤
        (n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2)) := by
      have hnp : (n : ℝ) * (unitBallVolumeConst p * fLower * h ^ p) ≤ (n : ℝ) * p_h :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      calc (n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * (ε ^ 2 / 2)
          = (n : ℝ) * (unitBallVolumeConst p * fLower * h ^ p) * (ε ^ 2 / 2) := by ring
        _ ≤ (n : ℝ) * p_h * (1 - Real.exp (-2 * ε ^ 2)) :=
          mul_le_mul hnp h2 (by positivity) (by positivity)
    linarith
  exact hmono.trans ((hbin_eq ▸ h1).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hexp_le) zero_le_two))

/-- Finite-sample generalization bound (confidence form) at a fixed decision $\bm x$: under the
same i.i.d. sampling, density, and Lipschitz regularity assumptions (with $P$ a probability
measure), with probability at least $1 - 2\exp(-n c \underline{f} h^p \epsilon^2 / 2)$, the
spherical Nadaraya--Watson estimator satisfies
$|\mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})] -
\hat{\mathbb{E}}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]| \le L_\gamma h + \epsilon$. -/
theorem generalization_bound_fixed_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    (hf_ball : ∀ᵐ θ ∂volume.restrict (Metric.closedBall γ h), f θ ≠ 0)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (x : EuclideanSpace ℝ (Fin d))
    (hℓ_meas : Measurable (ℓ x)) (hℓ_range : ∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
    (hm_lip : ∀ γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    1 - 2 * Real.exp (-(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * ε ^ 2 / 2) ≤
      P.real {ω | |conditionalLoss κ ℓ x γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤ Lγ * h + ε} := by
  let map_pair : Ω → (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → EuclideanSpace ℝ (Fin q)) :=
    fun ω ↦ (fun i ↦ γSamp i ω, fun i ↦ ξSamp i ω)
  have hmap_pair : Measurable map_pair :=
    (measurable_pi_iff.mpr hγ_meas).prodMk (measurable_pi_iff.mpr hξ_meas)
  let F : Set ((Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → EuclideanSpace ℝ (Fin q))) :=
    {pq | |conditionalLoss κ ℓ x γ - nwExpectedLoss h pq.1 pq.2 ℓ γ x| ≤ Lγ * h + ε}
  have hF_meas : MeasurableSet F :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.sub (measurable_nwExpectedLoss h γ x hℓ_meas))) measurable_const
  have hE_meas : MeasurableSet (map_pair ⁻¹' F) := hF_meas.preimage hmap_pair
  have hcompl : (map_pair ⁻¹' F)ᶜ = {ω | Lγ * h + ε < |conditionalLoss κ ℓ x γ -
      nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} := by
    ext ω; simp [F, map_pair, not_le]
  have htail := generalization_bound_fixed hκ hγ_meas hξ_meas hindep hlaw hh hf_dens
    hfLower_pos hf_lower hf_ball x hℓ_meas hℓ_range hLγ hm_lip hε₀ hε₁
  have hP_compl : P.real (map_pair ⁻¹' F)ᶜ = P.real {ω | Lγ * h + ε < |conditionalLoss κ ℓ x γ -
      nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x|} :=
    congrArg P.real hcompl
  rw [measureReal_compl hE_meas, probReal_univ] at hP_compl
  have h1 : 1 - 2 * Real.exp (-(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * ε ^ 2 / 2) ≤
      P.real (map_pair ⁻¹' F) := sub_le_comm.mp (hP_compl ▸ htail)
  exact h1.trans_eq (congrArg P.real (by ext ω; simp [F, map_pair]))

end GeneralizationBound

end Papers.arxiv_2407_10764
