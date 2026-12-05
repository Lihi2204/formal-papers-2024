module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Inv
public import Papers.arxiv_2402_03254.Defs
public import Papers.arxiv_2402_03254.EmpiricalL1

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Latent-Variable Complexity Generalization Bounds for Two-Step Representation Learning

Generalization guarantees in expectation and with high probability for two-step representation
learning (encoder $P_{U \mid X, W_e}$ composed with decoder $P_{\hat{Y} \mid U, W_d}$) in terms of
latent-variable minimum description length against Type-III symmetric conditional priors, proved in
standard Lean axioms on arbitrary feature, latent, and hypothesis measurable spaces without
topological or standard-Borel assumptions.

## Main declarations

* `Papers.arxiv_2402_03254.latentInducedLabelPrior`,
  `Papers.arxiv_2402_03254.IsTypeIIISymmetric.latentInducedLabelPrior`,
  `Papers.arxiv_2402_03254.integral_exp_latentInducedLabelPrior_le`,
  `Papers.arxiv_2402_03254.log_integral_exp_latentInducedLabelPrior_le`: induced conditional
  label prior $P_{\mathbf{Q}}$, preservation of Type-III symmetry across any decoder, and the
  matched-label Rademacher plus Devroye empirical-$L^1$ cumulant-generating bound.
* `Papers.arxiv_2402_03254.expectedLatentKL`,
  `Papers.arxiv_2402_03254.ofReal_mul_empiricalRisk_sub_sub_log_le_klDiv`,
  `Papers.arxiv_2402_03254.twoStepGenError_expectation_le`,
  `Papers.arxiv_2402_03254.representation_gen_bound_exp`,
  `Papers.arxiv_2402_03254.representation_gen_bound_exp_real`: expected latent Kullback–Leibler
  complexity, pointwise Donsker–Varadhan data-processing bound, and lossless and lossy
  in-expectation generalization bounds for representation learning.
* `Papers.arxiv_2402_03254.representation_tail_bound_part_i`,
  `Papers.arxiv_2402_03254.representation_tail_bound_part_i_real`,
  `Papers.arxiv_2402_03254.representation_tail_bound_part_ii`,
  `Papers.arxiv_2402_03254.representation_tail_bound_part_ii_real`: high-probability tail bounds
  on the empirical-risk gap and two-step generalization error in terms of latent complexity.

## Source correspondence

* `\label{sec:RepLearning}`, and `\label{pr:RepresentationExp}` in
  `main.tex`: `latentInducedLabelPrior`, `expectedLatentKL`,
  `log_integral_exp_latentInducedLabelPrior_le`, `twoStepGenError_expectation_le`,
  `representation_gen_bound_exp`, `representation_gen_bound_exp_real`.
* `\label{sec:tailLatent}`, and `\label{pr:RepresentationTail}` in
  `main.tex`: `representation_tail_bound_part_i`,
  `representation_tail_bound_part_i_real`, `representation_tail_bound_part_ii`,
  `representation_tail_bound_part_ii_real`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_03254

/-! ### 1. Induced Label Prior and Type-III Symmetrized MGF Bound -/

section TypeIIISymMGF
variable {X U We Wd : Type*} {n K : ℕ}
  [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd]

/-- Induced conditional label prior $P_{\mathbf{Q}}(\hat{Y}^{2n} \mid Y^{2n}, X^{2n}, W_e, W_d)$
obtained by composing a latent conditional prior `Q` with `decVecKernel dec`. -/
def latentInducedLabelPrior
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × (We × Wd))) (Fin (2 * n) → Fin K) where
  toFun p := (Q (p.1, (p.2.1, p.2.2.1))).bind (fun u2n ↦ decVecKernel dec (u2n, p.2.2.2))
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    let κ : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × (We × Wd))) (Fin (2 * n) → U) :=
      Q.comap (fun p ↦ (p.1, (p.2.1, p.2.2.1))) (by fun_prop)
    have : IsMarkovKernel κ := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    rw [show (fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × (We × Wd)) ↦
          ((Q (p.1, (p.2.1, p.2.2.1))).bind (fun u2n ↦ decVecKernel dec (u2n, p.2.2.2))) s) =
        fun p ↦ ∫⁻ u2n, decVecKernel dec (u2n, p.2.2.2) s ∂(κ p) by
      ext p
      have hm : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel dec (u2n, p.2.2.2)) :=
        (decVecKernel dec).measurable.comp (by fun_prop)
      rw [Measure.bind_apply hs hm.aemeasurable]; rfl]
    exact Measurable.lintegral_kernel_prod_right
      (((decVecKernel dec).measurable_coe hs).comp
        (measurable_snd.prodMk measurable_fst.snd.snd.snd))

@[simp, grind =] theorem latentInducedLabelPrior_apply
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) (wd : Wd) :
    latentInducedLabelPrior Q dec (y2n, (x2n, (we, wd))) =
      (Q (y2n, (x2n, we))).bind (fun u2n ↦ decVecKernel dec (u2n, wd)) := by rfl

instance (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    IsMarkovKernel (latentInducedLabelPrior Q dec) where
  isProbabilityMeasure p := by
    rcases p with ⟨y2n, x2n, we, wd⟩
    have hm : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel dec (u2n, wd)) :=
      (decVecKernel dec).measurable.comp (by fun_prop)
    exact isProbabilityMeasure_bind hm.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Pushing a Type-III symmetric latent prior `Q` through the symmetric coordinatewise product
decoder `decVecKernel dec` preserves Type-III symmetry. -/
theorem IsTypeIIISymmetric.latentInducedLabelPrior
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] :
    IsTypeIIISymmetric (Papers.arxiv_2402_03254.latentInducedLabelPrior Q dec) := by
  rw [isTypeIIISymmetric_def]
  intro σ y2n z hσ
  rcases z with ⟨x2n, we, wd⟩
  have hm : Measurable (fun u2n : Fin (2 * n) → U ↦ decVecKernel dec (u2n, wd)) :=
    (decVecKernel dec).measurable.comp (by fun_prop)
  rw [latentInducedLabelPrior_apply,
    Measure.map_bind hm.aemeasurable (measurable_permuteVec σ).aemeasurable,
    show (fun u2n : Fin (2 * n) → U ↦ (decVecKernel dec (u2n, wd)).map (permuteVec σ)) =
      fun u2n ↦ decVecKernel dec (permuteVec σ u2n, wd) from funext fun u2n ↦ by
        simp only [decVecKernel_apply]
        simpa only [permuteVec_def] using map_permuteVec_pi (fun i ↦ dec (u2n i, wd)) σ,
    ← Measure.bind_map (measurable_permuteVec σ).aemeasurable hm.aemeasurable,
    (isTypeIIISymmetric_def Q).mp hQ σ y2n (x2n, we) hσ]

private def liftPairPerm (f g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun := concatVec (fun i ↦ idx₁ n (f i)) (fun i ↦ idx₂ n (g i))
  invFun := concatVec (fun i ↦ idx₁ n (f.symm i)) (fun i ↦ idx₂ n (g.symm i))
  left_inv k := by rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  right_inv k := by rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

private def matchedSwapPerm (f g : Equiv.Perm (Fin n)) (T : ℕ) (j : Fin n → Bool) :
    Equiv.Perm (Fin (2 * n)) :=
  liftPairPerm f g * swapPerm (fun i ↦ j i && decide (i.1 < T)) * (liftPairPerm f g)⁻¹

private lemma matchedSwapPerm_idx₁_apply (f g : Equiv.Perm (Fin n)) (T : ℕ) (j : Fin n → Bool)
    (i : Fin n) : matchedSwapPerm f g T j (idx₁ n (f i)) =
      if (j i && decide (i.1 < T)) then idx₂ n (g i) else idx₁ n (f i) := by
  simp only [matchedSwapPerm, liftPairPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  change concatVec _ _ (swapPerm _ (concatVec _ _ (idx₁ n (f i)))) = _
  rw [concatVec_idx₁, f.symm_apply_apply, swapPerm_idx₁]; split_ifs <;> simp

private lemma matchedSwapPerm_idx₂_apply (f g : Equiv.Perm (Fin n)) (T : ℕ) (j : Fin n → Bool)
    (i : Fin n) : matchedSwapPerm f g T j (idx₂ n (g i)) =
      if (j i && decide (i.1 < T)) then idx₁ n (f i) else idx₂ n (g i) := by
  simp only [matchedSwapPerm, liftPairPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  change concatVec _ _ (swapPerm _ (concatVec _ _ (idx₂ n (g i)))) = _
  rw [concatVec_idx₂, g.symm_apply_apply, swapPerm_idx₂]; split_ifs <;> simp

private lemma matchedSwapPerm_preserves_labels {y y' : Fin n → Fin K}
    {f g : Equiv.Perm (Fin n)} {T : ℕ} (hmatch : ∀ i : Fin n, i.1 < T → y (f i) = y' (g i))
    (j : Fin n → Bool) (k : Fin (2 * n)) :
    concatVec y y' k = concatVec y y' (matchedSwapPerm f g T j k) := by
  rcases eq_idx₁_or_eq_idx₂ k with ⟨i', rfl⟩ | ⟨i', rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, f i = i' := ⟨f.symm i', f.apply_symm_apply i'⟩
    rw [matchedSwapPerm_idx₁_apply]; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp [hmatch i h.2]
    · rfl
  · obtain ⟨i, rfl⟩ : ∃ i, g i = i' := ⟨g.symm i', g.apply_symm_apply i'⟩
    rw [matchedSwapPerm_idx₂_apply]; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp [hmatch i h.2]
    · rfl

private lemma card_filter_not_lt_fin (T : ℕ) (hTn : T ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < T)).card = n - T := by
  have hlt : (Finset.univ.filter (fun i : Fin n ↦ i.1 < T)).card = T := by
    rw [← Fintype.card_coe]
    have hc : Fintype.card {i : Fin n // i.1 < T} = T := by
      refine Fintype.card_congr
        { toFun := fun i ↦ (⟨i.1.1, i.2⟩ : Fin T)
          invFun := fun r ↦ ⟨⟨r.1, r.2.trans_le hTn⟩, r.2⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl } |>.trans (Fintype.card_fin T)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hc
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < T)
  rw [hlt, Finset.card_univ, Fintype.card_fin] at hc; omega

/-- Pointwise conditional MGF bound under `latentInducedLabelPrior Q dec` for a Type-III symmetric
prior `Q`: for `0 < n` and `0 ≤ lam`, the exponential moment of the empirical loss difference at
fixed `(s, s', we, wd)` is at most `exp (lam ^ 2 / (2 * n) + (lam / 2) * empiricalLabelL1 y y')`. -/
theorem integral_exp_latentInducedLabelPrior_le
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (hn : 0 < n) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (s s' : Fin n → X × Fin K) (we : We) (wd : Wd) :
    (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
        ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
      ∂(latentInducedLabelPrior Q dec
        (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
          (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), (we, wd))))) ≤
      Real.exp (lam ^ 2 / (2 * (n : ℝ)) +
        (lam / 2) * empiricalLabelL1 (fun i ↦ (s i).2) (fun i ↦ (s' i).2)) := by
  let y : Fin n → Fin K := fun i ↦ (s i).2; let y' : Fin n → Fin K := fun i ↦ (s' i).2
  let x2n : Fin (2 * n) → X := concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1)
  let y2n : Fin (2 * n) → Fin K := concatVec y y'
  let ν : Measure (Fin (2 * n) → Fin K) := latentInducedLabelPrior Q dec (y2n, (x2n, (we, wd)))
  have hPQ : IsTypeIIISymmetric (latentInducedLabelPrior Q dec) := hQ.latentInducedLabelPrior dec
  obtain ⟨f, g, T, hTn, -, hnT_eq, hmatch⟩ := exists_label_matching_perms y y'
  let d : (Fin (2 * n) → Fin K) → Fin n → ℝ := fun yhat2n i ↦
    if i.1 < T then (if y (f i) ≠ yhat2n (idx₂ n (g i)) then (1 : ℝ) else 0) -
      (if y (f i) ≠ yhat2n (idx₁ n (f i)) then 1 else 0) else 0
  have hd_abs : ∀ yhat2n i, |d yhat2n i| ≤ 1 := fun _ _ ↦ by simp only [d]; split_ifs <;> norm_num
  have hpoint_split : ∀ yhat2n : Fin (2 * n) → Fin K,
      (lam / (n : ℝ)) * ∑ i : Fin n,
          ((if y' i ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
            (if y i ≠ yhat2n (idx₁ n i) then 1 else 0)) ≤
        (lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i +
          (lam / 2) * empiricalLabelL1 y y' := fun yhat2n ↦ by
    have hreidx : (∑ i : Fin n, ((if y' i ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if y i ≠ yhat2n (idx₁ n i) then 1 else 0))) =
        ∑ i : Fin n, ((if y' (g i) ≠ yhat2n (idx₂ n (g i)) then (1 : ℝ) else 0) -
          (if y (f i) ≠ yhat2n (idx₁ n (f i)) then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Equiv.sum_comp g (fun i ↦ if y' i ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0),
        ← Equiv.sum_comp f (fun i ↦ if y i ≠ yhat2n (idx₁ n i) then (1 : ℝ) else 0)]
    rw [hreidx, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < T)]
    have hfirst : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < T),
          ((if y' (g i) ≠ yhat2n (idx₂ n (g i)) then (1 : ℝ) else 0) -
            (if y (f i) ≠ yhat2n (idx₁ n (f i)) then 1 else 0))) = ∑ i : Fin n, d yhat2n i := by
      have hsum_d : (∑ i : Fin n, d yhat2n i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < T), d yhat2n i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < T) (d yhat2n)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < T), d yhat2n i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [d, (Finset.mem_filter.mp hi).2]
        rw [hz, add_zero]
      rw [hsum_d]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [d, (Finset.mem_filter.mp hi).2, (hmatch i).mp (Finset.mem_filter.mp hi).2]
    have hsecond : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < T),
          ((if y' (g i) ≠ yhat2n (idx₂ n (g i)) then (1 : ℝ) else 0) -
            (if y (f i) ≠ yhat2n (idx₁ n (f i)) then 1 else 0))) ≤ ((n - T : ℕ) : ℝ) := by
      calc (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < T),
              ((if y' (g i) ≠ yhat2n (idx₂ n (g i)) then (1 : ℝ) else 0) -
                (if y (f i) ≠ yhat2n (idx₁ n (f i)) then 1 else 0)))
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < T), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = ((n - T : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_not_lt_fin T hTn]
    rw [hfirst, mul_add]
    refine add_le_add (le_refl _) ?_
    refine (mul_le_mul_of_nonneg_left hsecond (div_nonneg hlam0 (Nat.cast_nonneg n))).trans_eq ?_
    rw [hnT_eq]; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp
  have hrad_inv : ∀ j : Fin n → Bool,
      (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i) ∂ν) =
        ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
          if j i then -d yhat2n i else d yhat2n i) ∂ν := fun j ↦ by
    let σ := matchedSwapPerm f g T j
    have hmap : ν.map (permuteVec σ) = ν :=
      (isTypeIIISymmetric_def _).mp hPQ σ y2n (x2n, (we, wd))
        (matchedSwapPerm_preserves_labels (fun i hi ↦ (hmatch i).mp hi) j)
    conv_lhs => rw [← hmap]
    rw [integral_map (measurable_permuteVec σ).aemeasurable
      Integrable.of_finite.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun yhat2n ↦ ?_)
    dsimp only; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < T <;> cases hj : j i <;>
      simp [d, hi, hj, σ, matchedSwapPerm_idx₁_apply, matchedSwapPerm_idx₂_apply]
  have hint_d : (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i) ∂ν) ≤
      Real.exp (lam ^ 2 / (2 * (n : ℝ))) := by
    have havg : (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i) ∂ν) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Bool,
          ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
            if j i then -d yhat2n i else d yhat2n i) ∂ν := by
      simp_rw [← hrad_inv]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, ← mul_assoc]
      push_cast; rw [inv_mul_cancel₀ (by positivity), one_mul]
    rw [havg, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, ← integral_const_mul]
    exact (integral_mono Integrable.of_finite (integrable_const _) fun yhat2n ↦
      rademacher_exp_sum_le hn (hd_abs yhat2n) lam).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  calc (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
          ((if y' i ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
            (if y i ≠ yhat2n (idx₁ n i) then 1 else 0))) ∂ν)
      ≤ ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i) *
          Real.exp ((lam / 2) * empiricalLabelL1 y y') ∂ν :=
        integral_mono Integrable.of_finite Integrable.of_finite fun yhat2n ↦
          (Real.exp_le_exp.mpr (hpoint_split yhat2n)).trans_eq (Real.exp_add _ _)
    _ = (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n, d yhat2n i) ∂ν) *
          Real.exp ((lam / 2) * empiricalLabelL1 y y') := integral_mul_const _ _
    _ ≤ Real.exp (lam ^ 2 / (2 * (n : ℝ))) * Real.exp ((lam / 2) * empiricalLabelL1 y y') :=
          mul_le_mul_of_nonneg_right hint_d (Real.exp_nonneg _)
    _ = Real.exp (lam ^ 2 / (2 * (n : ℝ)) + (lam / 2) * empiricalLabelL1 y y') :=
          (Real.exp_add _ _).symm

@[irreducible]
private def latentPriorPartitionFun
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ)
    (s' s : Fin n → X × Fin K) (we : We) (wd : Wd) : ℝ :=
  ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
      ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
        (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
    ∂(latentInducedLabelPrior Q dec
      (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
        (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), (we, wd))))

private lemma latentPriorPartitionFun_def
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ)
    (s' s : Fin n → X × Fin K) (we : We) (wd : Wd) :
    latentPriorPartitionFun Q dec lam s' s we wd =
      ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
          ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
            (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
        ∂(latentInducedLabelPrior Q dec
          (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
            (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), (we, wd)))) := by
  unfold latentPriorPartitionFun; rfl

@[fun_prop] private lemma measurable_latentPriorPartitionFun
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ) :
    Measurable fun p : (Fin n → X × Fin K) × (Fin n → X × Fin K) × We × Wd ↦
      latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have heq : (fun p : (Fin n → X × Fin K) × (Fin n → X × Fin K) × We × Wd ↦
      latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ ∑ yhat2n : Fin (2 * n) → Fin K,
        (latentInducedLabelPrior Q dec
          (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1),
              (p.2.2.1, p.2.2.2)))).real {yhat2n} *
          Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
            ((if (p.1 i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
              (if (p.2.1 i).2 ≠ yhat2n (idx₁ n i) then 1 else 0))) := by
    ext p; rw [latentPriorPartitionFun_def, integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [heq]; refine Finset.measurable_sum _ fun yhat2n _ ↦ ?_
  refine (ENNReal.measurable_toReal.comp
    (((latentInducedLabelPrior Q dec).measurable_coe (measurableSet_singleton yhat2n)).comp
      (by fun_prop))).mul ?_
  refine Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
    fun i _ ↦ ?_))
  exact ((measurable_of_countable fun y : Fin K ↦
      if y ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0).comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).sub
    ((measurable_of_countable fun y : Fin K ↦
      if y ≠ yhat2n (idx₁ n i) then (1 : ℝ) else 0).comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd.fst)))

omit [MeasurableSpace X] in
private lemma abs_scaled_loss_diff_le (lam : ℝ) (s' s : Fin n → X × Fin K)
    (yhat2n : Fin (2 * n) → Fin K) :
    |(lam / (n : ℝ)) * ∑ i : Fin n,
        ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0))| ≤ |lam| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum : |∑ i : Fin n, ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
        (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0))| ≤ (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
              (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0))|
          ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
    rw [abs_mul, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div,
      div_le_iff₀ hn_pos]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg lam)

private lemma exp_neg_abs_le_latentPriorPartitionFun
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ)
    (s' s : Fin n → X × Fin K) (we : We) (wd : Wd) :
    Real.exp (-|lam|) ≤ latentPriorPartitionFun Q dec lam s' s we wd := by
  rw [latentPriorPartitionFun_def]
  calc Real.exp (-|lam|) = ∫ _, Real.exp (-|lam|) ∂(latentInducedLabelPrior Q dec
      (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
        (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), (we, wd)))) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite fun yhat2n ↦
        Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_scaled_loss_diff_le lam s' s yhat2n))

private lemma latentPriorPartitionFun_le_exp_abs
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ)
    (s' s : Fin n → X × Fin K) (we : We) (wd : Wd) :
    latentPriorPartitionFun Q dec lam s' s we wd ≤ Real.exp |lam| := by
  rw [latentPriorPartitionFun_def]
  exact (integral_mono Integrable.of_finite (integrable_const _) fun yhat2n ↦
    Real.exp_le_exp.mpr (le_of_abs_le (abs_scaled_loss_diff_le lam s' s yhat2n))).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

private lemma map_labels_sampleMeasure (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] :
    (sampleMeasure μ n).map (fun s : Fin n → X × Fin K ↦ fun i ↦ (s i).2) =
      Measure.pi fun _ : Fin n ↦ labelMarginal μ := by
  rw [sampleMeasure_def, labelMarginal_def]
  exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ (z : X × Fin K) ↦ z.2)
    fun _ ↦ measurable_snd.aemeasurable

private lemma map_labels_ghostTrainModelMeasure {W : Type*} [MeasurableSpace W]
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg] :
    (ghostTrainModelMeasure μ alg).map
        (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
          ((fun i ↦ (p.2.1 i).2), (fun i ↦ (p.1 i).2))) =
      (Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
        (Measure.pi fun _ : Fin n ↦ labelMarginal μ) := by
  have hm_lbl : Measurable (fun s : Fin n → X × Fin K ↦ fun i ↦ (s i).2) := by fun_prop
  have h2 : (trainModelMeasure μ alg).map (fun sw : (Fin n → X × Fin K) × W ↦ fun i ↦ (sw.1 i).2) =
      Measure.pi fun _ : Fin n ↦ labelMarginal μ := by
    rw [show (fun sw : (Fin n → X × Fin K) × W ↦ fun i ↦ (sw.1 i).2) =
        (fun s : Fin n → X × Fin K ↦ fun i ↦ (s i).2) ∘ Prod.fst from rfl,
      ← Measure.map_map hm_lbl measurable_fst, trainModelMeasure_def, ← Measure.fst,
      Measure.fst_compProd, map_labels_sampleMeasure]
  let f1 : (Fin n → X × Fin K) → (Fin n → Fin K) := fun s' i ↦ (s' i).2
  let f2 : (Fin n → X × Fin K) × W → (Fin n → Fin K) := fun sw i ↦ (sw.1 i).2
  have hf1 : Measurable f1 := hm_lbl
  have hf2 : Measurable f2 := hm_lbl.comp measurable_fst
  have hcomp : (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
        ((fun i ↦ (p.2.1 i).2), (fun i ↦ (p.1 i).2))) =
      Prod.swap ∘ Prod.map f1 f2 := rfl
  rw [hcomp, ← Measure.map_map measurable_swap (hf1.prodMap hf2),
    ghostTrainModelMeasure_def,
    ← Measure.map_prod_map (sampleMeasure μ n) (trainModelMeasure μ alg) hf1 hf2,
    map_labels_sampleMeasure, h2, Measure.prod_swap]

private lemma integrable_latentPriorPartitionFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec] (lam : ℝ)
    {fs' fs : Ω → Fin n → X × Fin K} {fwe : Ω → We} {fwd : Ω → Wd}
    (hfs' : Measurable fs') (hfs : Measurable fs) (hfwe : Measurable fwe) (hfwd : Measurable fwd) :
    Integrable (fun ω ↦ latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)) P :=
  Integrable.of_bound
    (((measurable_latentPriorPartitionFun Q dec lam).comp
      (hfs'.prodMk (hfs.prodMk (hfwe.prodMk hfwd)))).aestronglyMeasurable)
    (Real.exp |lam|) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg ((Real.exp_pos _).trans_le
        (exp_neg_abs_le_latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))).le]
      exact latentPriorPartitionFun_le_exp_abs Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))

private lemma integral_latentPriorPartitionFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    {fs' fs : Ω → Fin n → X × Fin K} {fwe : Ω → We} {fwd : Ω → Wd}
    (hfs' : Measurable fs') (hfs : Measurable fs) (hfwe : Measurable fwe) (hfwd : Measurable fwd)
    (hlaw : P.map (fun ω ↦ ((fun i ↦ (fs ω i).2), (fun i ↦ (fs' ω i).2))) =
      (Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
        (Measure.pi fun _ : Fin n ↦ labelMarginal μ))
    (hn : 0 < n) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam / (n : ℝ) < 136 / 100) :
    (∫ ω, latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω) ∂P) ≤
      Real.exp (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2) := by
  have hint_Z := integrable_latentPriorPartitionFun Q dec lam hfs' hfs hfwe hfwd (P := P)
  have hm_yy' : Measurable (fun ω ↦ ((fun i ↦ (fs ω i).2), (fun i ↦ (fs' ω i).2))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp hfs)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp hfs'))
  have hint_rhs : Integrable (fun ω ↦
      Real.exp (lam ^ 2 / (2 * (n : ℝ))) *
        Real.exp ((lam / 2) * empiricalLabelL1 (fun i ↦ (fs ω i).2) (fun i ↦ (fs' ω i).2))) P :=
    Integrable.const_mul (Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_empiricalLabelL1.comp hm_yy'))).aestronglyMeasurable)
      (Real.exp |lam|) (Filter.Eventually.of_forall fun ω ↦ by
        change |Real.exp ((lam / 2) *
          empiricalLabelL1 (fun i ↦ (fs ω i).2) (fun i ↦ (fs' ω i).2))| ≤ Real.exp |lam|
        rw [Real.abs_exp]
        exact Real.exp_le_exp.mpr (by
          nlinarith [empiricalLabelL1_le_two (fun i ↦ (fs ω i).2) (fun i ↦ (fs' ω i).2),
            le_abs_self lam, hlam0]))) _
  have hmap_int : (∫ ω, Real.exp ((lam / 2) *
        empiricalLabelL1 (fun i ↦ (fs ω i).2) (fun i ↦ (fs' ω i).2)) ∂P) =
      ∫ yy', Real.exp ((lam / 2) * empiricalLabelL1 yy'.1 yy'.2)
        ∂((Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
          (Measure.pi fun _ : Fin n ↦ labelMarginal μ)) := by
    rw [← hlaw, integral_map hm_yy'.aemeasurable
      (Integrable.of_finite (f := fun yy' : (Fin n → Fin K) × (Fin n → Fin K) ↦
        Real.exp ((lam / 2) * empiricalLabelL1 yy'.1 yy'.2))).aestronglyMeasurable]
  calc (∫ ω, latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω) ∂P)
      ≤ ∫ ω, Real.exp (lam ^ 2 / (2 * (n : ℝ))) *
          Real.exp ((lam / 2) *
            empiricalLabelL1 (fun i ↦ (fs ω i).2) (fun i ↦ (fs' ω i).2)) ∂P :=
        integral_mono hint_Z hint_rhs fun ω ↦ by
          rw [latentPriorPartitionFun_def]
          exact (integral_exp_latentInducedLabelPrior_le hQ dec hn hlam0
            (fs ω) (fs' ω) (fwe ω) (fwd ω)).trans_eq (Real.exp_add _ _)
    _ = Real.exp (lam ^ 2 / (2 * (n : ℝ))) *
          ∫ yy', Real.exp ((lam / 2) * empiricalLabelL1 yy'.1 yy'.2)
            ∂((Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
              (Measure.pi fun _ : Fin n ↦ labelMarginal μ)) := by
        rw [integral_const_mul, hmap_int]
    _ ≤ Real.exp (lam ^ 2 / (2 * (n : ℝ))) *
          Real.exp (((K : ℝ) + 2) / 2 + 3 * lam ^ 2 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (integral_exp_half_mul_empiricalLabelL1_le hn (labelMarginal μ) hlam)
          (Real.exp_nonneg _)
    _ = Real.exp (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2) := by
        rw [← Real.exp_add]; congr 1
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp; ring

/-- Core Type-III symmetrized cumulant-generating bound: for `0 < n`, `0 ≤ lam`, and
`lam / n < 136 / 100`, the log-expected exponential moment of the empirical-risk difference under
`ghostTrainModelMeasure μ alg` and `latentInducedLabelPrior Q dec` is at most
`2 * lam ^ 2 / n + (K + 2) / 2`. -/
theorem log_integral_exp_latentInducedLabelPrior_le
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (hn : 0 < n) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam / (n : ℝ) < 136 / 100) :
    Real.log (∫ p, ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
        ((if (p.1 i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if (p.2.1 i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
      ∂(latentInducedLabelPrior Q dec
        (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2)))
      ∂(ghostTrainModelMeasure μ alg)) ≤
      2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2 := by
  let P := ghostTrainModelMeasure μ alg
  have hint_Z := integrable_latentPriorPartitionFun Q dec lam measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd (P := P)
  have hpos : 0 < ∫ p, latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2 ∂P :=
    (Real.exp_pos (-|lam|)).trans_le <|
      (by simp [P] : Real.exp (-|lam|) = ∫ _, Real.exp (-|lam|) ∂P).trans_le
        (integral_mono (integrable_const _) hint_Z fun p ↦
          exp_neg_abs_le_latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2)
  have heq_Z : (∫ p, ∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
        ((if (p.1 i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
          (if (p.2.1 i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
      ∂(latentInducedLabelPrior Q dec
        (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))) ∂P) =
      ∫ p, latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      (latentPriorPartitionFun_def Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2).symm)
  rw [heq_Z]
  exact (Real.log_le_iff_le_exp hpos).mpr
    (integral_latentPriorPartitionFun_le hQ dec μ measurable_fst measurable_snd.fst
      measurable_snd.snd.fst measurable_snd.snd.snd (map_labels_ghostTrainModelMeasure μ alg)
      hn hlam0 hlam)

end TypeIIISymMGF

/-! ### 2. Expected Latent KL and In-Expectation Generalization Bound -/

section RepresentationExp
variable {X U We Wd : Type*} {n K : ℕ}
  [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd]

/-- Expected latent Kullback–Leibler divergence
$\mathbb{E}_{S', (S, \hat{W}_e)}[D_{\mathrm{KL}}(P_{U \mid X, \hat{W}_e}^{\otimes 2n} \Vert
\mathbf{Q})]$ under `ghostTrainModelMeasure μ alghat`. -/
def expectedLatentKL (μ : Measure (X × Fin K))
    (alghat : Kernel (Fin n → X × Fin K) We)
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)) :
    ℝ≥0∞ :=
  ∫⁻ q, klDiv
    (encVecKernel enc (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))
    (Q (concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2),
      (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)))
    ∂(ghostTrainModelMeasure μ alghat)

theorem expectedLatentKL_def (μ : Measure (X × Fin K))
    (alghat : Kernel (Fin n → X × Fin K) We)
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)) :
    expectedLatentKL μ alghat enc Q =
      ∫⁻ q, klDiv
        (encVecKernel enc (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))
        (Q (concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2),
          (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)))
        ∂(ghostTrainModelMeasure μ alghat) := by rfl

/-- Pointwise Donsker–Varadhan and data-processing inequality bounding the scaled two-step
empirical-risk difference minus the induced-prior log-partition function by the latent relative
entropy `klDiv (encVecKernel enc ...) (Q ...)`. -/
theorem ofReal_mul_empiricalRisk_sub_sub_log_le_klDiv
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U))
    [IsMarkovKernel Q] (lam : ℝ) (s s' : Fin n → X × Fin K) (we : We) (wd : Wd) :
    ENNReal.ofReal
      (lam * (twoStepEmpiricalRisk enc dec s' (we, wd) -
          twoStepEmpiricalRisk enc dec s (we, wd)) -
        Real.log (∫ yhat2n, Real.exp ((lam / (n : ℝ)) * ∑ i : Fin n,
            ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
              (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0)))
          ∂(latentInducedLabelPrior Q dec
            (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
              (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), (we, wd)))))) ≤
      klDiv (encVecKernel enc (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))
        (Q (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
          (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))) := by
  let x2n := concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1)
  let y2n := concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2)
  let κd : Kernel (Fin (2 * n) → U) (Fin (2 * n) → Fin K) :=
    (decVecKernel dec).comap (fun u2n ↦ (u2n, wd)) (by fun_prop)
  have : IsMarkovKernel κd := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have hcomp₁ : κd ∘ₘ encVecKernel enc (x2n, we) =
      predVecKernel (twoStepPred enc dec) (x2n, (we, wd)) := by
    rw [predVecKernel_twoStepPred]; rfl
  have hcomp₂ : κd ∘ₘ Q (y2n, (x2n, we)) =
      latentInducedLabelPrior Q dec (y2n, (x2n, (we, wd))) := rfl
  let g : (Fin (2 * n) → Fin K) → ℝ := fun yhat2n ↦
    (lam / (n : ℝ)) * ∑ i : Fin n,
      ((if (s' i).2 ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
        (if (s i).2 ≠ yhat2n (idx₁ n i) then 1 else 0))
  have hg_int : ∫ yhat2n, g yhat2n ∂(predVecKernel (twoStepPred enc dec) (x2n, (we, wd))) =
      lam * (twoStepEmpiricalRisk enc dec s' (we, wd) -
        twoStepEmpiricalRisk enc dec s (we, wd)) := by
    rw [twoStepEmpiricalRisk_eq_empiricalRisk, twoStepEmpiricalRisk_eq_empiricalRisk,
      empiricalRisk_sub_eq_integral_predVecKernel (twoStepPred enc dec) s s' (we, wd),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [g]; ring)
  rw [← hg_int]
  refine (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := predVecKernel (twoStepPred enc dec) (x2n, (we, wd)))
    (ν := latentInducedLabelPrior Q dec (y2n, (x2n, (we, wd))))
    Integrable.of_finite Integrable.of_finite).trans ?_
  rw [← hcomp₁, ← hcomp₂]; exact InformationTheory.klDiv_comp_right_le _ _ κd

private lemma integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {c C : ℝ} (hc : 0 < c)
    (hZ_meas : Measurable Z) (hlow : ∀ ω, c ≤ Z ω) (hhigh : ∀ ω, Z ω ≤ C) :
    ∫ ω, Real.log (Z ω) ∂P ≤ Real.log (∫ ω, Z ω ∂P) := by
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable (max |c| |C|)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [le_max_left |c| |C|, neg_abs_le c, hlow ω],
        by linarith [le_max_right |c| |C|, le_abs_self C, hhigh ω]⟩)
  have hlog_int : Integrable (fun ω ↦ Real.log (Z ω)) P :=
    Integrable.of_bound hZ_meas.log.aestronglyMeasurable (max |Real.log c| |Real.log (max c C)|)
      (Filter.Eventually.of_forall fun ω ↦ by
        have hZpos : 0 < Z ω := hc.trans_le (hlow ω)
        have h1 := Real.log_le_log hc (hlow ω)
        have h2 := Real.log_le_log hZpos ((hhigh ω).trans (le_max_right c C))
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by
            have h := le_max_left |Real.log c| |Real.log (max c C)|
            linarith [neg_abs_le (Real.log c)],
          by
            have h := le_max_right |Real.log c| |Real.log (max c C)|
            linarith [le_abs_self (Real.log (max c C))]⟩)
  let M := ∫ ω, Z ω ∂P
  have hM_pos : 0 < M := hc.trans_le <|
    (by simp : c = ∫ _, c ∂P).trans_le (integral_mono (integrable_const c) hZ_int hlow)
  have hdiff : ∫ ω, (Real.log (Z ω) - Real.log M) ∂P ≤ 0 := by
    calc ∫ ω, (Real.log (Z ω) - Real.log M) ∂P
        ≤ ∫ ω, (Z ω / M - 1) ∂P := integral_mono (hlog_int.sub (integrable_const _))
          ((hZ_int.div_const M).sub (integrable_const 1)) fun ω ↦ by
            have hZpos : 0 < Z ω := hc.trans_le (hlow ω)
            rw [← Real.log_div hZpos.ne' hM_pos.ne']
            exact Real.log_le_sub_one_of_pos (div_pos hZpos hM_pos)
      _ = M / M - 1 := by
          rw [integral_sub (hZ_int.div_const M) (integrable_const 1), integral_div,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = 0 := by rw [div_self hM_pos.ne', sub_self]
  rw [integral_sub hlog_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hdiff
  linarith

private lemma ofReal_integral_le_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  have hmax : Integrable (fun ω ↦ max (f ω) 0) P := hf.pos_part
  refine (ENNReal.ofReal_le_ofReal
    (integral_mono hf hmax fun ω ↦ le_max_left _ _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hmax
    (Filter.Eventually.of_forall fun ω ↦ le_max_right _ _)]
  exact lintegral_congr fun ω ↦ by
    rcases le_total (f ω) 0 with hle | hge
    · simp [max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
    · simp [max_eq_left hge]

private lemma gen_bound_from_kl_and_mgf {G : ℝ} {B : ℝ≥0∞} (hn : 0 < n) (hG1 : G ≤ 1)
    (hvar : ∀ lam : ℝ, 0 < lam → lam / (n : ℝ) < 136 / 100 →
      ENNReal.ofReal (lam * G - (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2)) ≤ B) :
    (G : EReal) ≤
      (2 * (((2 * B + ENNReal.ofReal ((K : ℝ) + 2)) / ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) :
        ℝ≥0∞) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_ne B ⊤ with rfl | hB
  · rw [ENNReal.mul_top (by norm_num), top_add,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (by norm_num), EReal.coe_ennreal_top]
    exact le_top
  · let b : ℝ := B.toReal
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hnum_pos : 0 < 2 * b + ((K : ℝ) + 2) := by positivity
    have hrhs_eq : (2 * (((2 * B + ENNReal.ofReal ((K : ℝ) + 2)) /
          ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) =
        ENNReal.ofReal (2 * √((2 * b + ((K : ℝ) + 2)) / (n : ℝ))) := by
      rw [(ENNReal.ofReal_toReal hB).symm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_div_of_pos hn_pos,
        ENNReal.ofReal_rpow_of_pos (div_pos hnum_pos hn_pos),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs_eq, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    refine EReal.coe_le_coe_iff.mpr ?_
    let lam_star : ℝ := √((n : ℝ) * (2 * b + ((K : ℝ) + 2)) / 4)
    have hlam_pos : 0 < lam_star := Real.sqrt_pos.mpr (by positivity)
    have h4lam : 4 * (lam_star / (n : ℝ)) = 2 * √((2 * b + ((K : ℝ) + 2)) / (n : ℝ)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp; ring
    rcases le_or_gt (136 / 100 : ℝ) (lam_star / (n : ℝ)) with hbig | hsmall
    · exact hG1.trans (by linarith)
    · have hle := (ENNReal.ofReal_le_iff_le_toReal hB).mp (hvar lam_star hlam_pos hsmall)
      have hlam_sq : lam_star ^ 2 = (n : ℝ) * (2 * b + ((K : ℝ) + 2)) / 4 :=
        Real.sq_sqrt (by positivity)
      have h1 : lam_star * (4 * (lam_star / (n : ℝ))) = 4 * lam_star ^ 2 / (n : ℝ) := by ring
      have h2 : 2 * lam_star ^ 2 / (n : ℝ) = b + ((K : ℝ) + 2) / 2 := by
        rw [hlam_sq]; field_simp; ring
      have h3 : lam_star * G ≤ 2 * lam_star ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2 + b := by linarith
      have h4 : 2 * lam_star ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2 + b =
          lam_star * (4 * (lam_star / (n : ℝ))) := by
        calc 2 * lam_star ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2 + b
            = (b + ((K : ℝ) + 2) / 2) + ((K : ℝ) + 2) / 2 + b := by rw [h2]
          _ = 2 * (b + ((K : ℝ) + 2) / 2) := by ring
          _ = 4 * lam_star ^ 2 / (n : ℝ) := by rw [← h2]; ring
          _ = lam_star * (4 * (lam_star / (n : ℝ))) := h1.symm
      exact (le_of_mul_le_mul_left (h3.trans_eq h4) hlam_pos).trans_eq h4lam

omit [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] in
private lemma variational_step_abstract {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δ Z : Ω → ℝ} {lam G B : ℝ}
    (hΔ_int : Integrable Δ P) (hlogZ_int : Integrable (fun ω ↦ Real.log (Z ω)) P)
    (hG_eq : G = ∫ ω, Δ ω ∂P) (hjensen : ∫ ω, Real.log (Z ω) ∂P ≤ B) :
    ENNReal.ofReal (lam * G - B) ≤
      ∫⁻ ω, ENNReal.ofReal (lam * Δ ω - Real.log (Z ω)) ∂P := by
  have hlamΔ : Integrable (fun ω ↦ lam * Δ ω) P := hΔ_int.const_mul lam
  have hdiff_int : Integrable (fun ω ↦ lam * Δ ω - Real.log (Z ω)) P := hlamΔ.sub hlogZ_int
  have h_int_eq : ∫ ω, (lam * Δ ω - Real.log (Z ω)) ∂P = lam * G - ∫ ω, Real.log (Z ω) ∂P := by
    rw [integral_sub hlamΔ hlogZ_int, integral_const_mul, ← hG_eq]
  have hineq : lam * G - B ≤ ∫ ω, (lam * Δ ω - Real.log (Z ω)) ∂P := by
    rw [h_int_eq]; exact sub_le_sub_left hjensen _
  exact (ENNReal.ofReal_le_ofReal hineq).trans (ofReal_integral_le_lintegral_ofReal hdiff_int)

private lemma integral_log_latentPriorPartitionFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    {fs' fs : Ω → Fin n → X × Fin K} {fwe : Ω → We} {fwd : Ω → Wd}
    (hfs' : Measurable fs') (hfs : Measurable fs) (hfwe : Measurable fwe) (hfwd : Measurable fwd)
    (hlaw : P.map (fun ω ↦ ((fun i ↦ (fs ω i).2), (fun i ↦ (fs' ω i).2))) =
      (Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
        (Measure.pi fun _ : Fin n ↦ labelMarginal μ))
    (hn : 0 < n) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam / (n : ℝ) < 136 / 100) :
    ∫ ω, Real.log (latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)) ∂P ≤
      2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2 := by
  have hZ_meas : Measurable (fun ω ↦
      latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)) :=
    (measurable_latentPriorPartitionFun (n := n) Q dec lam).comp
      (hfs'.prodMk (hfs.prodMk (hfwe.prodMk hfwd)))
  have hZ_int : Integrable (fun ω ↦
      latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)) P :=
    integrable_latentPriorPartitionFun Q dec lam hfs' hfs hfwe hfwd (P := P)
  have hpos : 0 < ∫ ω, latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω) ∂P := by
    have hc : Real.exp (-|lam|) = ∫ _, Real.exp (-|lam|) ∂P := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact (Real.exp_pos (-|lam|)).trans_le (hc.trans_le
      (integral_mono (integrable_const _) hZ_int fun ω ↦
        exp_neg_abs_le_latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)))
  have h1 := integral_log_le_log_integral (P := P) (Real.exp_pos (-|lam|)) hZ_meas
    (fun ω ↦ exp_neg_abs_le_latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))
    (fun ω ↦ latentPriorPartitionFun_le_exp_abs Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))
  exact h1.trans ((Real.log_le_iff_le_exp hpos).mpr
    (integral_latentPriorPartitionFun_le (Q := Q) (fs' := fs') (fs := fs) (fwe := fwe)
      (fwd := fwd) hQ dec μ hfs' hfs hfwe hfwd hlaw hn hlam_pos.le hlam_lt))

private lemma variational_step_on_measure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    {fs' fs : Ω → Fin n → X × Fin K} {fwe : Ω → We} {fwd : Ω → Wd}
    (hfs' : Measurable fs') (hfs : Measurable fs) (hfwe : Measurable fwe) (hfwd : Measurable fwd)
    (hlaw : P.map (fun ω ↦ ((fun i ↦ (fs ω i).2), (fun i ↦ (fs' ω i).2))) =
      (Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
        (Measure.pi fun _ : Fin n ↦ labelMarginal μ))
    {G : ℝ} (hG_eq : G = ∫ ω, (twoStepEmpiricalRisk enc dec (fs' ω) (fwe ω, fwd ω) -
        twoStepEmpiricalRisk enc dec (fs ω) (fwe ω, fwd ω)) ∂P)
    (hn : 0 < n) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam / (n : ℝ) < 136 / 100) :
    ENNReal.ofReal (lam * G - (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2)) ≤
      ∫⁻ ω, ENNReal.ofReal
        (lam * (twoStepEmpiricalRisk enc dec (fs' ω) (fwe ω, fwd ω) -
            twoStepEmpiricalRisk enc dec (fs ω) (fwe ω, fwd ω)) -
          Real.log (latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))) ∂P := by
  have hΔ_int : Integrable (fun ω ↦ twoStepEmpiricalRisk enc dec (fs' ω) (fwe ω, fwd ω) -
      twoStepEmpiricalRisk enc dec (fs ω) (fwe ω, fwd ω)) P := by
    simp only [twoStepEmpiricalRisk_eq_empiricalRisk]
    exact (integrable_empiricalRisk (twoStepPred enc dec) hfs' (hfwe.prodMk hfwd) (P := P)).sub
      (integrable_empiricalRisk (twoStepPred enc dec) hfs (hfwe.prodMk hfwd) (P := P))
  have hZ_meas : Measurable (fun ω ↦
      latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)) :=
    (measurable_latentPriorPartitionFun (n := n) Q dec lam).comp
      (hfs'.prodMk (hfs.prodMk (hfwe.prodMk hfwd)))
  have hlogZ_int : Integrable (fun ω ↦
      Real.log (latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω))) P :=
    Integrable.of_bound hZ_meas.log.aestronglyMeasurable |lam|
      (Filter.Eventually.of_forall fun ω ↦ by
        have hlow := exp_neg_abs_le_latentPriorPartitionFun Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)
        have hhigh := latentPriorPartitionFun_le_exp_abs Q dec lam (fs' ω) (fs ω) (fwe ω) (fwd ω)
        have h1 := Real.log_le_log (Real.exp_pos _) hlow
        have h2 := Real.log_le_log ((Real.exp_pos _).trans_le hlow) hhigh
        rw [Real.log_exp] at h1 h2; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨h1, h2⟩)
  exact variational_step_abstract (lam := lam) hΔ_int hlogZ_int hG_eq
    (integral_log_latentPriorPartitionFun_le dec hQ μ hfs' hfs hfwe hfwd hlaw hn hlam_pos hlam_lt)

/-- Lossless (`ε = 0`) in-expectation generalization bound for two-step representation learning:
for any Type-III symmetric conditional prior `Q`, expected generalization error is at most
`2 * √((2 * E[D_KL(P_{U|X, W_e}^{⊗ 2n} ‖ Q)] + K + 2) / n)`. -/
theorem twoStepGenError_expectation_le
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q) (hn : 0 < n) :
    ((∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) ≤
      2 * (((2 * ∫⁻ p, klDiv
          (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
          (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))
          ∂(ghostTrainModelMeasure μ alg) + ENNReal.ofReal ((K : ℝ) + 2)) /
            ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) : ℝ≥0∞) := by
  have hG1 : ∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤ 1 := by
    have hi : Integrable (fun sw : (Fin n → X × Fin K) × (We × Wd) ↦
        twoStepGenError μ enc dec sw.1 sw.2) (trainModelMeasure μ alg) := by
      simpa only [twoStepGenError_eq_genError] using
        integrable_genError μ (twoStepPred enc dec) measurable_fst measurable_snd
          (P := trainModelMeasure μ alg)
    have h_int := integral_mono hi (integrable_const (1 : ℝ)) fun sw ↦ by
      rw [twoStepGenError_eq_genError]
      exact le_of_abs_le (abs_genError_le_one μ (twoStepPred enc dec) sw.1 sw.2)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int
    exact h_int
  have hcoe_eq : (2 : EReal) * (((2 * ∫⁻ p, klDiv
        (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
        (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))
        ∂(ghostTrainModelMeasure μ alg) + ENNReal.ofReal ((K : ℝ) + 2)) /
          ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) : ℝ≥0∞) =
      ((2 * (((2 * ∫⁻ p, klDiv
        (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
        (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))
        ∂(ghostTrainModelMeasure μ alg) + ENNReal.ofReal ((K : ℝ) + 2)) /
          ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) : EReal) := by
    rw [show (2 : EReal) = ((2 : ℝ≥0∞) : EReal) by rfl, EReal.coe_ennreal_mul]
  rw [hcoe_eq]
  refine gen_bound_from_kl_and_mgf (K := K) hn hG1 fun lam hlam_pos hlam_lt ↦ ?_
  have hG_eq : (∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg)) =
      ∫ ω, (twoStepEmpiricalRisk enc dec ω.1 (ω.2.2.1, ω.2.2.2) -
        twoStepEmpiricalRisk enc dec ω.2.1 (ω.2.2.1, ω.2.2.2)) ∂(ghostTrainModelMeasure μ alg) := by
    simpa only [twoStepGenError_eq_genError, twoStepEmpiricalRisk_eq_empiricalRisk] using
      integral_genError_eq_integral_empiricalRisk_sub μ alg (twoStepPred enc dec) hn
  refine (variational_step_on_measure enc dec hQ μ measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd (map_labels_ghostTrainModelMeasure μ alg)
    hG_eq hn hlam_pos hlam_lt).trans ?_
  exact lintegral_mono fun p ↦ by
    rw [latentPriorPartitionFun_def]
    exact ofReal_mul_empiricalRisk_sub_sub_log_le_klDiv enc dec Q lam p.2.1 p.1 p.2.2.1 p.2.2.2

private lemma twoStepGenError_compressed_expectation_le
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (alghat : Kernel (Fin n → X × Fin K) We) [IsMarkovKernel alghat]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q) (hn : 0 < n) :
    ((∫ p, twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2)
        ∂((trainModelMeasure μ alg) ⊗ₘ (alghat.comap Prod.fst measurable_fst)) : ℝ) : EReal) ≤
      (2 * (((2 * expectedLatentKL μ alghat enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
        ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) := by
  let fstProd : (Fin n → X × Fin K) × (We × Wd) → Fin n → X × Fin K := Prod.fst
  have hfst_m : Measurable fstProd := measurable_fst
  let κe : Kernel ((Fin n → X × Fin K) × (We × Wd)) We := alghat.comap fstProd hfst_m
  have hκe : IsMarkovKernel κe := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  let M_c : Measure (((Fin n → X × Fin K) × (We × Wd)) × We) := (trainModelMeasure μ alg) ⊗ₘ κe
  change ((∫ p, twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2) ∂M_c : ℝ) : EReal) ≤ _
  let κd : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × We)) Wd :=
    (alg.map Prod.snd).comap (fun q ↦ q.2.1) (by fun_prop)
  have : IsMarkovKernel (alg.map Prod.snd) := Kernel.IsMarkovKernel.map alg measurable_snd
  have : IsMarkovKernel κd := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  let P := (ghostTrainModelMeasure μ alghat) ⊗ₘ κd
  have hG1 : ∫ p, twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2) ∂M_c ≤ 1 := by
    have hi : Integrable (fun p : ((Fin n → X × Fin K) × (We × Wd)) × We ↦
        twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2)) M_c := by
      simpa only [twoStepGenError_eq_genError] using
        integrable_genError μ (twoStepPred enc dec) measurable_fst.fst
          (measurable_snd.prodMk measurable_fst.snd.snd) (P := M_c)
    have h_int := integral_mono hi (integrable_const (1 : ℝ)) fun p ↦ by
      rw [twoStepGenError_eq_genError]
      exact le_of_abs_le (abs_genError_le_one μ (twoStepPred enc dec) p.1.1 (p.2, p.1.2.2))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int
    exact h_int
  have hlaw_P : P.map (fun ω ↦ ((fun i ↦ (ω.1.2.1 i).2), (fun i ↦ (ω.1.1 i).2))) =
      (Measure.pi fun _ : Fin n ↦ labelMarginal μ).prod
        (Measure.pi fun _ : Fin n ↦ labelMarginal μ) := by
    have hm_q : Measurable (fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
        ((fun i ↦ (q.2.1 i).2), (fun i ↦ (q.1 i).2))) := by fun_prop
    rw [show (fun ω : ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × We)) × Wd ↦
          ((fun i ↦ (ω.1.2.1 i).2), (fun i ↦ (ω.1.1 i).2))) =
        (fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
          ((fun i ↦ (q.2.1 i).2), (fun i ↦ (q.1 i).2))) ∘ Prod.fst from rfl,
      ← Measure.map_map hm_q measurable_fst, ← Measure.fst,
      Measure.fst_compProd, map_labels_ghostTrainModelMeasure μ alghat]
  have hG_eq : ∫ p, twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2) ∂M_c =
      ∫ ω, (twoStepEmpiricalRisk enc dec ω.1.1 (ω.1.2.2, ω.2) -
        twoStepEmpiricalRisk enc dec ω.1.2.1 (ω.1.2.2, ω.2)) ∂P := by
    let Δ : ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × We)) × Wd → ℝ := fun ω ↦
      twoStepEmpiricalRisk enc dec ω.1.1 (ω.1.2.2, ω.2) -
        twoStepEmpiricalRisk enc dec ω.1.2.1 (ω.1.2.2, ω.2)
    have hi_Mc : Integrable (fun p : ((Fin n → X × Fin K) × (We × Wd)) × We ↦
        twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2)) M_c := by
      simpa only [twoStepGenError_eq_genError] using
        integrable_genError μ (twoStepPred enc dec) measurable_fst.fst
          (measurable_snd.prodMk measurable_fst.snd.snd) (P := M_c)
    have hΔ_int : Integrable Δ P := by
      have h1 := integrable_empiricalRisk (twoStepPred enc dec) measurable_fst.fst
        (measurable_fst.snd.snd.prodMk measurable_snd) (P := P)
      have h2 := integrable_empiricalRisk (twoStepPred enc dec) measurable_fst.snd.fst
        (measurable_fst.snd.snd.prodMk measurable_snd) (P := P)
      have hsub : Δ = (fun ω ↦ empiricalRisk (twoStepPred enc dec) ω.1.1 (ω.1.2.2, ω.2)) -
          (fun ω ↦ empiricalRisk (twoStepPred enc dec) ω.1.2.1 (ω.1.2.2, ω.2)) := by
        ext ω; simp [Δ, twoStepEmpiricalRisk_eq_empiricalRisk]
      exact hsub ▸ h1.sub h2
    have hΔ_bdd : ∀ (s s' : Fin n → X × Fin K) (we : We) (wd : Wd),
        ‖Δ ((s', (s, we)), wd)‖ ≤ (1 : ℝ) := fun s s' we wd ↦ by
      rw [Real.norm_eq_abs, abs_le]; simp only [Δ, twoStepEmpiricalRisk_eq_empiricalRisk]
      exact ⟨by linarith [empiricalRisk_nonneg (twoStepPred enc dec) s' (we, wd),
          empiricalRisk_le_one (twoStepPred enc dec) s (we, wd)],
        by linarith [empiricalRisk_le_one (twoStepPred enc dec) s' (we, wd),
          empiricalRisk_nonneg (twoStepPred enc dec) s (we, wd)]⟩
    have hΔm : Measurable Δ := by simp only [Δ, twoStepEmpiricalRisk_eq_empiricalRisk]; fun_prop
    have hm_in : Measurable (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
        ∫ wd, Δ (p, wd) ∂(κd p)) :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κd) hΔm.stronglyMeasurable).measurable
    have hΔ_inner : Integrable (fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
        ∫ wd, Δ (q, wd) ∂(κd q)) ((sampleMeasure μ n).prod (trainModelMeasure μ alghat)) :=
      Integrable.of_bound hm_in.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦
        (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun wd ↦
          hΔ_bdd q.2.1 q.1 q.2.2 wd)).trans_eq (by rw [probReal_univ, mul_one]))
    rw [Measure.integral_compProd hi_Mc, trainModelMeasure_def,
      Measure.integral_compProd (by simpa [trainModelMeasure_def] using hi_Mc.integral_compProd)]
    change _ = ∫ ω, Δ ω ∂P
    rw [Measure.integral_compProd hΔ_int, ghostTrainModelMeasure_def,
      integral_prod_symm _ hΔ_inner, trainModelMeasure_def,
      Measure.integral_compProd (f := fun s_we : (Fin n → X × Fin K) × We ↦
        ∫ s', ∫ wd, Δ ((s', s_we), wd) ∂(κd (s', s_we)) ∂(sampleMeasure μ n))
        (Integrable.of_bound ((hm_in.stronglyMeasurable.integral_prod_left'
          (μ := sampleMeasure μ n)).measurable).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun s_we ↦
            (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun s' ↦
              (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun wd ↦
                hΔ_bdd s_we.1 s' s_we.2 wd)).trans_eq (by rw [probReal_univ, mul_one]))).trans_eq
              (by rw [probReal_univ, mul_one])))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    have hi_prod : Integrable (fun p : (We × Wd) × We ↦
        twoStepGenError μ enc dec s (p.2, p.1.2)) ((alg s).prod (alghat s)) := by
      simpa only [twoStepGenError_eq_genError] using
        integrable_genError μ (twoStepPred enc dec) measurable_const
          (measurable_snd.prodMk measurable_fst.snd) (P := (alg s).prod (alghat s))
    dsimp only
    simp only [κe, fstProd, Kernel.comap_apply]
    rw [← integral_prod _ hi_prod, integral_prod_symm _ hi_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun we_hat ↦ ?_)
    have hm_wd : Integrable (fun wd : Wd ↦ twoStepGenError μ enc dec s (we_hat, wd))
        ((alg s).map Prod.snd) := by
      simpa only [twoStepGenError_eq_genError, id_eq] using
        integrable_genError μ (twoStepPred enc dec) measurable_const
          (measurable_const.prodMk measurable_id) (P := (alg s).map Prod.snd)
    have hmap_lhs : (∫ x : We × Wd, twoStepGenError μ enc dec s (we_hat, x.2) ∂(alg s)) =
        ∫ wd : Wd, twoStepGenError μ enc dec s (we_hat, wd) ∂((alg s).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable hm_wd.aestronglyMeasurable).symm
    change (∫ x : We × Wd, twoStepGenError μ enc dec s (we_hat, x.2) ∂(alg s)) = _
    rw [hmap_lhs, ← Kernel.map_apply alg measurable_snd]
    dsimp [κd, Δ]
    have hi_s'_wd : Integrable (fun p : (Fin n → X × Fin K) × Wd ↦
        twoStepEmpiricalRisk enc dec p.1 (we_hat, p.2) -
          twoStepEmpiricalRisk enc dec s (we_hat, p.2))
        ((sampleMeasure μ n).prod ((alg.map Prod.snd) s)) := by
      simp only [twoStepEmpiricalRisk_eq_empiricalRisk]
      exact (integrable_empiricalRisk (twoStepPred enc dec) measurable_fst
        (measurable_const.prodMk measurable_snd)).sub
        (integrable_empiricalRisk (twoStepPred enc dec) measurable_const
          (measurable_const.prodMk measurable_snd))
    rw [← integral_prod _ hi_s'_wd, integral_prod_symm _ hi_s'_wd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun wd ↦ ?_)
    have hs'_int : Integrable (fun s' : Fin n → X × Fin K ↦
        empiricalRisk (twoStepPred enc dec) s' (we_hat, wd)) (sampleMeasure μ n) :=
      integrable_empiricalRisk (twoStepPred enc dec) measurable_id measurable_const
    simp only [twoStepGenError_eq_genError, twoStepEmpiricalRisk_eq_empiricalRisk]
    rw [integral_sub hs'_int (integrable_const _),
      integral_empiricalRisk_eq_populationRisk μ (twoStepPred enc dec) hn (we_hat, wd),
      integral_const, probReal_univ, smul_eq_mul, one_mul, genError_def]
  refine gen_bound_from_kl_and_mgf (K := K) hn hG1 fun lam hlam_pos hlam_lt ↦ ?_
  refine (variational_step_on_measure enc dec hQ μ measurable_fst.fst measurable_fst.snd.fst
    measurable_fst.snd.snd measurable_snd hlaw_P hG_eq hn hlam_pos hlam_lt).trans ?_
  have hm_f : Measurable (fun ω : ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × We)) × Wd ↦
      ENNReal.ofReal (lam * (twoStepEmpiricalRisk enc dec ω.1.1 (ω.1.2.2, ω.2) -
          twoStepEmpiricalRisk enc dec ω.1.2.1 (ω.1.2.2, ω.2)) -
        Real.log (latentPriorPartitionFun Q dec lam ω.1.1 ω.1.2.1 ω.1.2.2 ω.2))) := by
    simp only [twoStepEmpiricalRisk_eq_empiricalRisk]
    refine ENNReal.measurable_ofReal.comp ((measurable_const.mul ?_).sub
      (((measurable_latentPriorPartitionFun (n := n) Q dec lam).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
          (measurable_fst.snd.snd.prodMk measurable_snd)))).log))
    exact ((measurable_empiricalRisk (twoStepPred enc dec)).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))).sub
      ((measurable_empiricalRisk (twoStepPred enc dec)).comp
        (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  rw [Measure.lintegral_compProd hm_f, expectedLatentKL_def]
  refine lintegral_mono fun q ↦ ?_
  have hwd : ∀ wd : Wd, ENNReal.ofReal
      (lam * (twoStepEmpiricalRisk enc dec q.1 (q.2.2, wd) -
          twoStepEmpiricalRisk enc dec q.2.1 (q.2.2, wd)) -
        Real.log (latentPriorPartitionFun Q dec lam q.1 q.2.1 q.2.2 wd)) ≤
      klDiv (encVecKernel enc (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))
        (Q (concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2),
          (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))) := fun wd ↦ by
    rw [latentPriorPartitionFun_def]
    exact ofReal_mul_empiricalRisk_sub_sub_log_le_klDiv enc dec Q lam q.2.1 q.1 q.2.2 wd
  exact (lintegral_mono hwd).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

private lemma ereal_coe_le_add_coe_of_sub_le {a ε : ℝ} {y : EReal}
    (h : ((a - ε : ℝ) : EReal) ≤ y) : (a : EReal) ≤ y + (ε : EReal) := by
  induction y using EReal.rec with
  | bot => exact ((lt_of_le_of_lt h (EReal.bot_lt_coe (a - ε))).false).elim
  | coe r => rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [EReal.coe_le_coe_iff.mp h]
  | top => rw [EReal.top_add_coe]; exact le_top

/-- In-expectation generalization bound for two-step representation learning: for any `ε : ℝ` and
any Type-III symmetric conditional prior `Q`, expected generalization error is bounded by `ε` plus
the infimum over compressed encoder kernels `alghat` with expected generalization distortion at most
`ε` of `2 * √((2 * expectedLatentKL μ alghat enc Q + K + 2) / n)`. -/
theorem representation_gen_bound_exp
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q) (hn : 0 < n) (ε : ℝ) :
    ((∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) ≤
      (⨅ (alghat : Kernel (Fin n → X × Fin K) We) (_ : IsMarkovKernel alghat)
        (_ : ∫ p, (twoStepGenError μ enc dec p.1.1 p.1.2 -
            twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2))
          ∂((trainModelMeasure μ alg) ⊗ₘ (alghat.comap Prod.fst measurable_fst)) ≤ ε),
        ((2 * (((2 * expectedLatentKL μ alghat enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
          ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) : EReal)) + (ε : EReal) := by
  refine ereal_coe_le_add_coe_of_sub_le
    (le_iInf fun alghat ↦ le_iInf fun _ ↦ le_iInf fun hdist ↦ ?_)
  let κe : Kernel ((Fin n → X × Fin K) × (We × Wd)) We := alghat.comap Prod.fst measurable_fst
  have hκe : IsMarkovKernel κe := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  let M_c : Measure (((Fin n → X × Fin K) × (We × Wd)) × We) := (trainModelMeasure μ alg) ⊗ₘ κe
  have hi1 : Integrable (fun p : ((Fin n → X × Fin K) × (We × Wd)) × We ↦
      twoStepGenError μ enc dec p.1.1 p.1.2) M_c := by
    simpa only [twoStepGenError_eq_genError] using
      integrable_genError μ (twoStepPred enc dec) measurable_fst.fst measurable_fst.snd (P := M_c)
  have hi2 : Integrable (fun p : ((Fin n → X × Fin K) × (We × Wd)) × We ↦
      twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2)) M_c := by
    simpa only [twoStepGenError_eq_genError] using
      integrable_genError μ (twoStepPred enc dec) measurable_fst.fst
        (measurable_snd.prodMk measurable_fst.snd.snd) (P := M_c)
  have hmarg : ∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) =
      ∫ p, twoStepGenError μ enc dec p.1.1 p.1.2 ∂M_c := by
    have hfst : M_c.map Prod.fst = trainModelMeasure μ alg := Measure.fst_compProd _ _
    rw [← hfst]
    have h_ae : AEStronglyMeasurable (fun sw : (Fin n → X × Fin K) × (We × Wd) ↦
        twoStepGenError μ enc dec sw.1 sw.2) (M_c.map Prod.fst) := by
      simpa only [twoStepGenError_eq_genError] using
        (integrable_genError μ (twoStepPred enc dec) measurable_fst measurable_snd
          (P := M_c.map Prod.fst)).aestronglyMeasurable
    exact integral_map measurable_fst.aemeasurable h_ae
  change ∫ p, (twoStepGenError μ enc dec p.1.1 p.1.2 -
      twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2)) ∂M_c ≤ ε at hdist
  rw [integral_sub hi1 hi2] at hdist
  change ((∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) - ε : ℝ) :
      EReal) ≤ _
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
    (twoStepGenError_compressed_expectation_le μ alg alghat enc dec hQ hn)

/-- Real-valued specialization of `representation_gen_bound_exp` for any compressed encoder kernel
`alghat` with finite expected latent Kullback–Leibler divergence. -/
theorem representation_gen_bound_exp_real
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (alghat : Kernel (Fin n → X × Fin K) We) [IsMarkovKernel alghat]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q) (hn : 0 < n) {ε : ℝ}
    (hdist : ∫ p, (twoStepGenError μ enc dec p.1.1 p.1.2 -
        twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2))
      ∂((trainModelMeasure μ alg) ⊗ₘ (alghat.comap Prod.fst measurable_fst)) ≤ ε)
    (hfin : expectedLatentKL μ alghat enc Q ≠ ⊤) :
    ∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      2 * √((2 * (expectedLatentKL μ alghat enc Q).toReal + ((K : ℝ) + 2)) / (n : ℝ)) + ε := by
  have hiInf : (⨅ (alghat' : Kernel (Fin n → X × Fin K) We) (_ : IsMarkovKernel alghat')
      (_ : ∫ p, (twoStepGenError μ enc dec p.1.1 p.1.2 -
          twoStepGenError μ enc dec p.1.1 (p.2, p.1.2.2))
        ∂((trainModelMeasure μ alg) ⊗ₘ (alghat'.comap Prod.fst measurable_fst)) ≤ ε),
      ((2 * (((2 * expectedLatentKL μ alghat' enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
        ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) : EReal)) ≤
      ((2 * (((2 * expectedLatentKL μ alghat enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
        ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) : EReal) :=
    iInf_le_of_le alghat (iInf_le_of_le inferInstance (iInf_le _ hdist))
  have hle := (representation_gen_bound_exp μ alg enc dec hQ hn ε).trans
    (add_le_add_left hiInf _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := (expectedLatentKL μ alghat enc Q).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hrhs_eq : (2 * (((2 * expectedLatentKL μ alghat enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
        ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ)) : ℝ≥0∞) =
      ENNReal.ofReal (2 * √((2 * b + ((K : ℝ) + 2)) / (n : ℝ))) := by
    rw [(ENNReal.ofReal_toReal hfin).symm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_div_of_pos hn_pos,
      ENNReal.ofReal_rpow_of_pos (div_pos (by positivity) hn_pos),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity)]
  rw [hrhs_eq, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_add] at hle
  exact EReal.coe_le_coe_iff.mp hle

end RepresentationExp

/-! ### 3. High-Probability Latent Tail Generalization Bounds -/

section RepresentationTail
variable {X U We Wd : Type*} {n K : ℕ}
  [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd]

private lemma coe_le_kl_ereal_rhs {a c d lam : ℝ} {D : ℝ≥0∞} (hlam : 0 < lam)
    (h : D ≠ ⊤ → a ≤ (D.toReal + c) / lam + d) :
    (a : EReal) ≤ ((D : EReal) + (c : EReal)) / (lam : EReal) + (d : EReal) := by
  rcases eq_or_ne D ⊤ with rfl | hD
  · rw [EReal.coe_ennreal_top, EReal.top_add_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hlam) (EReal.coe_ne_top lam),
      EReal.top_add_coe]
    exact le_top
  · rw [← ENNReal.ofReal_toReal hD, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (h hD)

private lemma exists_measurable_subset_tail_part_i
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × (We × Wd))),
      MeasurableSet E ∧
      (ghostTrainModelMeasure μ alg).real Eᶜ ≤ δ ∧
      E ⊆ {p | (twoStepEmpiricalRisk enc dec p.1 p.2.2 -
          twoStepEmpiricalRisk enc dec p.2.1 p.2.2 : EReal) ≤
        ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
            (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))) : EReal) +
          ((((K : ℝ) + 2) / 2 + Real.log (1 / δ) : ℝ) : EReal)) / (lam : EReal) +
          ((2 * lam / (n : ℝ) : ℝ) : EReal)} := by
  let P := ghostTrainModelMeasure μ alg
  rcases le_or_gt (136 / 100 : ℝ) (lam / (n : ℝ)) with hbig | hsmall
  · refine ⟨Set.univ, MeasurableSet.univ, by simp [hδ.le], fun p _ ↦
      coe_le_kl_ereal_rhs hlam fun _ ↦ ?_⟩
    let dkl := (klDiv (encVecKernel enc
        (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
      (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
        (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))).toReal
    have hdkl : 0 ≤ dkl := ENNReal.toReal_nonneg
    have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have h2 : 0 ≤ (dkl + (((K : ℝ) + 2) / 2 + Real.log (1 / δ))) / lam :=
      div_nonneg (add_nonneg hdkl (by positivity)) hlam.le
    have h3 : twoStepEmpiricalRisk enc dec p.1 p.2.2 -
        twoStepEmpiricalRisk enc dec p.2.1 p.2.2 ≤ 1 := by
      rw [twoStepEmpiricalRisk_eq_empiricalRisk, twoStepEmpiricalRisk_eq_empiricalRisk]
      linarith [empiricalRisk_le_one (twoStepPred enc dec) p.1 p.2.2,
        empiricalRisk_nonneg (twoStepPred enc dec) p.2.1 p.2.2]
    have h4 : 2 * lam / (n : ℝ) = 2 * (lam / (n : ℝ)) := by ring
    have h5 : (1 : ℝ) ≤ 2 * lam / (n : ℝ) := by linarith
    exact h3.trans (by linarith [h2, h5])
  · let M := Real.exp (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2)
    have hM_pos : 0 < M := Real.exp_pos _
    let Z : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × (We × Wd)) → ℝ := fun p ↦
      latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2
    have hZ_meas : Measurable Z := (measurable_latentPriorPartitionFun Q dec lam).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))
    have hZ_int := integrable_latentPriorPartitionFun Q dec lam measurable_fst measurable_snd.fst
      measurable_snd.snd.fst measurable_snd.snd.snd (P := P)
    let E := {p | Z p ≤ (1 / δ) * M}
    have hE_meas : MeasurableSet E := measurableSet_le hZ_meas measurable_const
    have hmarkov : P.real Eᶜ ≤ δ := by
      have hEZ_le : ∫ p, Z p ∂P ≤ M :=
        integral_latentPriorPartitionFun_le hQ dec μ measurable_fst measurable_snd.fst
          measurable_snd.snd.fst measurable_snd.snd.snd (map_labels_ghostTrainModelMeasure μ alg)
          hn hlam.le hsmall
      have hind : (M / δ) * P.real Eᶜ ≤ ∫ p, Z p ∂P := by
        calc (M / δ) * P.real Eᶜ
            = ∫ p, Eᶜ.indicator (fun _ ↦ M / δ) p ∂P := by
                rw [integral_indicator_const _ hE_meas.compl, smul_eq_mul, mul_comm]
          _ ≤ ∫ p, Z p ∂P := integral_mono ((integrable_const _).indicator hE_meas.compl) hZ_int
                fun p ↦ by
                  by_cases hp : p ∈ Eᶜ
                  · rw [Set.indicator_of_mem hp]
                    have hgt : (1 / δ) * M < Z p := not_le.mp hp
                    have h1 : (1 / δ) * M = M / δ := by ring
                    linarith
                  · rw [Set.indicator_of_notMem hp]
                    exact ((Real.exp_pos _).trans_le
                      (exp_neg_abs_le_latentPriorPartitionFun Q dec lam
                        p.1 p.2.1 p.2.2.1 p.2.2.2)).le
      have h2 : (M / δ) * δ = M := div_mul_cancel₀ M hδ.ne'
      exact le_of_mul_le_mul_left (by linarith) (div_pos hM_pos hδ)
    refine ⟨E, hE_meas, hmarkov, fun p hp ↦ coe_le_kl_ereal_rhs hlam fun hD ↦ ?_⟩
    have hdv := (ENNReal.ofReal_le_iff_le_toReal hD).mp
      (ofReal_mul_empiricalRisk_sub_sub_log_le_klDiv enc dec Q lam p.2.1 p.1 p.2.2.1 p.2.2.2)
    rw [← latentPriorPartitionFun_def] at hdv
    have hZ_pos : 0 < Z p := (Real.exp_pos _).trans_le
      (exp_neg_abs_le_latentPriorPartitionFun Q dec lam p.1 p.2.1 p.2.2.1 p.2.2.2)
    have hlog_le : Real.log (Z p) ≤
        Real.log (1 / δ) + (2 * lam ^ 2 / (n : ℝ) + ((K : ℝ) + 2) / 2) := by
      have h1 := Real.log_le_log hZ_pos hp
      rwa [Real.log_mul (one_div_pos.mpr hδ).ne' hM_pos.ne', Real.log_exp] at h1
    let dkl := (klDiv (encVecKernel enc
        (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
      (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
        (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))).toReal
    change lam * (twoStepEmpiricalRisk enc dec p.1 p.2.2 -
        twoStepEmpiricalRisk enc dec p.2.1 p.2.2) - Real.log (Z p) ≤ dkl at hdv
    have hrhs_mul : lam * ((dkl + (((K : ℝ) + 2) / 2 + Real.log (1 / δ))) / lam +
        2 * lam / (n : ℝ)) =
        dkl + (((K : ℝ) + 2) / 2 + Real.log (1 / δ)) + 2 * lam ^ 2 / (n : ℝ) := by
      field_simp
    change twoStepEmpiricalRisk enc dec p.1 p.2.2 -
        twoStepEmpiricalRisk enc dec p.2.1 p.2.2 ≤
      (dkl + (((K : ℝ) + 2) / 2 + Real.log (1 / δ))) / lam + 2 * lam / (n : ℝ)
    exact le_of_mul_le_mul_left (by linarith) hlam

/-- First latent-complexity tail bound: for `0 < n`, `0 < lam`, `0 < δ`, and any Type-III symmetric
conditional prior `Q`, with probability at least `1 - δ` over `(S', (S, W))` drawn from
`ghostTrainModelMeasure μ alg`, the empirical-risk difference `L̂(S', W) - L̂(S, W)` is bounded by
`(D_KL(P_{U|X, W_e}^{⊗ 2n} ‖ Q) + (K + 2) / 2 + log (1 / δ)) / lam + 2 * lam / n`. -/
theorem representation_tail_bound_part_i
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (twoStepEmpiricalRisk enc dec p.1 p.2.2 -
          twoStepEmpiricalRisk enc dec p.2.1 p.2.2 : EReal) ≤
        ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
            (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))) : EReal) +
          ((((K : ℝ) + 2) / 2 + Real.log (1 / δ) : ℝ) : EReal)) / (lam : EReal) +
          ((2 * lam / (n : ℝ) : ℝ) : EReal)} := by
  rcases le_or_gt 1 δ with hδ1 | hδ_lt1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · obtain ⟨E, hE_meas, hEc, hE_sub⟩ :=
      exists_measurable_subset_tail_part_i μ alg enc dec hQ hn hlam hδ hδ_lt1.le
    have hcompl := probReal_compl_eq_one_sub (μ := ghostTrainModelMeasure μ alg) hE_meas
    exact (by linarith : 1 - δ ≤ (ghostTrainModelMeasure μ alg).real E).trans
      (measureReal_mono hE_sub)

/-- Pure `ℝ` specialization of `representation_tail_bound_part_i` when pointwise latent relative
entropy is finite. -/
theorem representation_tail_bound_part_i_real
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hfin : ∀ (s s' : Fin n → X × Fin K) (we : We),
      klDiv (encVecKernel enc (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))
        (Q (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
          (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | twoStepEmpiricalRisk enc dec p.1 p.2.2 -
          twoStepEmpiricalRisk enc dec p.2.1 p.2.2 ≤
        ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
            (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))).toReal +
          (((K : ℝ) + 2) / 2 + Real.log (1 / δ))) / lam + 2 * lam / (n : ℝ)} := by
  refine (representation_tail_bound_part_i μ alg enc dec hQ hn hlam hδ).trans
    (measureReal_mono fun p hp ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hp ⊢
  rw [← ENNReal.ofReal_toReal (hfin p.2.1 p.1 p.2.2.1), EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add] at hp
  exact EReal.coe_le_coe_iff.mp hp

private lemma ghost_hoeffding_tail_le {W : Type*} [MeasurableSpace W]
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (ghostTrainModelMeasure μ alg).real
      {p | √(Real.log (2 / δ) / (n : ℝ)) <
        populationRisk μ pred p.2.2 - empiricalRisk pred p.1 p.2.2} ≤ δ / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (2 / δ) := (Real.log_pos one_lt_two).trans_le
    (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ).mpr (by linarith)))
  let t := √(Real.log (2 / δ) / (n : ℝ))
  have hpoint : ∀ w : W, (sampleMeasure μ n).real
      {s' | t < populationRisk μ pred w - empiricalRisk pred s' w} ≤ δ / 2 := fun w ↦ by
    let X_i : Fin n → (Fin n → X × Fin K) → ℝ :=
      fun i s' ↦ populationRisk μ pred w - predLoss pred (s' i) w
    have hindep : ProbabilityTheory.iIndepFun X_i (sampleMeasure μ n) := by
      rw [sampleMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi
        (X := fun _ (z : X × Fin K) ↦ populationRisk μ pred w - predLoss pred z w) fun _ ↦
        (measurable_const.sub
          ((measurable_predLoss pred).comp (measurable_id.prodMk measurable_const))).aemeasurable
    have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ProbabilityTheory.HasSubgaussianMGF (X_i i) (1 / 4 : ℝ≥0) (sampleMeasure μ n) := by
      intro i _
      have hm : Measurable (fun s' : Fin n → X × Fin K ↦ predLoss pred (s' i) w) :=
        (measurable_predLoss pred).comp
          ((measurable_pi_apply i : Measurable fun s' : Fin n → X × Fin K ↦ s' i).prodMk
            measurable_const)
      have hmean : ∫ s', predLoss pred (s' i) w ∂(sampleMeasure μ n) = populationRisk μ pred w := by
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
        have hm' := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ) (φ := Function.eval i)
          (f := fun z : X × Fin K ↦ predLoss pred z w) (measurable_pi_apply i).aemeasurable
          (Measurable.aestronglyMeasurable (by fun_prop))
        rw [hmp.map_eq] at hm'; rw [sampleMeasure_def, populationRisk_def]; exact hm'.symm
      have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (μ := sampleMeasure μ n) (a := 0) (b := 1) hm.aemeasurable
        (Filter.Eventually.of_forall fun s' ↦ ⟨predLoss_nonneg pred _ _, predLoss_le_one pred _ _⟩)
      rw [hmean] at h0
      have hneg := h0.neg
      rw [show X_i i = -(fun x ↦ predLoss pred (x i) w - populationRisk μ pred w) from
        funext fun s' ↦ by simp [X_i],
        show (1 / 4 : ℝ≥0) = (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 by norm_num]
      exact hneg
    have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
      (ε := (n : ℝ) * t) (mul_nonneg hn_pos.le (Real.sqrt_nonneg _))
    have hset_sub : {s' : Fin n → X × Fin K | t < populationRisk μ pred w - empiricalRisk pred s' w}
        ⊆ {s' | (n : ℝ) * t ≤ ∑ i : Fin n, X_i i s'} := fun s' hs' ↦ by
      have hsum : ∑ i : Fin n, X_i i s' =
          (n : ℝ) * (populationRisk μ pred w - empiricalRisk pred s' w) := by
        simp only [X_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, empiricalRisk_def]
        have : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      rw [Set.mem_ofPred_eq, hsum]
      exact mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hs').le hn_pos.le
    refine (measureReal_mono hset_sub).trans (hhoeff.trans ?_)
    have hexp_arg : -((n : ℝ) * t) ^ 2 / (2 * ↑(∑ i : Fin n, (1 / 4 : ℝ≥0))) =
        -2 * Real.log (2 / δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast]
      rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num, mul_pow,
        Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]
      field_simp; ring
    have h_lhs : Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ↑(∑ i : Fin n, (1 / 4 : ℝ≥0)))) =
        Real.exp (-2 * Real.log (2 / δ)) := congrArg Real.exp hexp_arg
    exact h_lhs.trans_le <|
      (Real.exp_le_exp.mpr (by linarith : -2 * Real.log (2 / δ) ≤ -Real.log (2 / δ))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div])
  let B := {p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) |
    t < populationRisk μ pred p.2.2 - empiricalRisk pred p.1 p.2.2}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
    (((measurable_populationRisk μ pred).comp measurable_snd.snd).sub
      ((measurable_empiricalRisk pred).comp (measurable_fst.prodMk measurable_snd.snd)))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ghostTrainModelMeasure_def, Measure.prod_apply_symm hB_meas]
  exact (lintegral_mono fun sw ↦
    ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure μ n) _) ▸
      ENNReal.ofReal_le_ofReal (hpoint sw.2)).trans_eq (by simp)

/-- Second latent-complexity tail bound: for `0 < n`, `0 < lam`, `0 < δ`, and any Type-III symmetric
conditional prior `Q`, with probability at least `1 - δ` over `(S', (S, W))` drawn from
`ghostTrainModelMeasure μ alg`, two-step generalization error `gen(S, W)` is bounded by
`(D_KL(P_{U|X, W_e}^{⊗ 2n} ‖ Q) + (K + 2) / 2 + log (2 / δ)) / lam + 2 * lam / n +
√(log (2 / δ) / n)`. -/
theorem representation_tail_bound_part_ii
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | (twoStepGenError μ enc dec p.2.1 p.2.2 : EReal) ≤
        ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
            (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))) : EReal) +
          ((((K : ℝ) + 2) / 2 + Real.log (2 / δ) : ℝ) : EReal)) / (lam : EReal) +
          ((2 * lam / (n : ℝ) + √(Real.log (2 / δ) / (n : ℝ)) : ℝ) : EReal)} := by
  rcases le_or_gt 1 δ with hδ1 | hδ_lt1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · let P := ghostTrainModelMeasure μ alg
    obtain ⟨E₁, hE₁_meas, hE₁c, hE₁_sub⟩ :=
      exists_measurable_subset_tail_part_i μ alg enc dec hQ hn hlam (half_pos hδ) (by linarith)
    let E₂ := {p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × (We × Wd)) |
      twoStepPopulationRisk μ enc dec p.2.2 - twoStepEmpiricalRisk enc dec p.1 p.2.2 ≤
        √(Real.log (2 / δ) / (n : ℝ))}
    have hE₂_meas : MeasurableSet E₂ := by
      rw [show E₂ = {p | populationRisk μ (twoStepPred enc dec) p.2.2 -
          empiricalRisk (twoStepPred enc dec) p.1 p.2.2 ≤ √(Real.log (2 / δ) / (n : ℝ))} by
        ext p; simp [E₂, Set.mem_ofPred_eq, twoStepPopulationRisk_eq_populationRisk,
          twoStepEmpiricalRisk_eq_empiricalRisk]]
      exact measurableSet_le
        (((measurable_populationRisk μ (twoStepPred enc dec)).comp measurable_snd.snd).sub
          ((measurable_empiricalRisk (twoStepPred enc dec)).comp
            (measurable_fst.prodMk measurable_snd.snd))) measurable_const
    have hE₂c : P.real E₂ᶜ ≤ δ / 2 := by
      have hsub : E₂ᶜ = {p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × (We × Wd)) |
          √(Real.log (2 / δ) / (n : ℝ)) <
            populationRisk μ (twoStepPred enc dec) p.2.2 -
              empiricalRisk (twoStepPred enc dec) p.1 p.2.2} := by
        ext p
        simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
          twoStepPopulationRisk_eq_populationRisk, twoStepEmpiricalRisk_eq_empiricalRisk]
      rw [hsub]
      exact ghost_hoeffding_tail_le μ alg (twoStepPred enc dec) hn hδ hδ_lt1.le
    have hinter_compl : P.real (E₁ ∩ E₂)ᶜ ≤ δ := by
      rw [Set.compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
    have hc := probReal_compl_eq_one_sub (μ := P) (hE₁_meas.inter hE₂_meas)
    refine (by linarith : 1 - δ ≤ P.real (E₁ ∩ E₂)).trans (measureReal_mono fun p ⟨hp₁, hp₂⟩ ↦ ?_)
    have hp₁' := hE₁_sub hp₁
    rw [show 1 / (δ / 2) = 2 / δ by ring] at hp₁'
    refine coe_le_kl_ereal_rhs hlam fun hD ↦ ?_
    change ((twoStepEmpiricalRisk enc dec p.1 p.2.2 -
        twoStepEmpiricalRisk enc dec p.2.1 p.2.2 : ℝ) : EReal) ≤
      ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
          (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
            (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))) : EReal) +
        ((((K : ℝ) + 2) / 2 + Real.log (2 / δ) : ℝ) : EReal)) / (lam : EReal) +
        ((2 * lam / (n : ℝ) : ℝ) : EReal) at hp₁'
    rw [← ENNReal.ofReal_toReal hD, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add] at hp₁'
    have hr1 := EReal.coe_le_coe_iff.mp hp₁'
    have hr2 : twoStepPopulationRisk μ enc dec p.2.2 - twoStepEmpiricalRisk enc dec p.1 p.2.2 ≤
        √(Real.log (2 / δ) / (n : ℝ)) := hp₂
    simp only [twoStepGenError_eq_genError, twoStepPopulationRisk_eq_populationRisk,
      twoStepEmpiricalRisk_eq_empiricalRisk, genError_def] at hr1 hr2 ⊢
    linarith

/-- Pure `ℝ` specialization of `representation_tail_bound_part_ii` under pointwise finite KL. -/
theorem representation_tail_bound_part_ii_real
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) (We × Wd)) [IsMarkovKernel alg]
    (enc : Kernel (X × We) U) [IsMarkovKernel enc]
    (dec : Kernel (U × Wd) (Fin K)) [IsMarkovKernel dec]
    {Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → U)}
    [IsMarkovKernel Q] (hQ : IsTypeIIISymmetric Q)
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hfin : ∀ (s s' : Fin n → X × Fin K) (we : We),
      klDiv (encVecKernel enc (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))
        (Q (concatVec (fun i ↦ (s i).2) (fun i ↦ (s' i).2),
          (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), we))) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | twoStepGenError μ enc dec p.2.1 p.2.2 ≤
        ((klDiv (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
            (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
              (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))).toReal +
          (((K : ℝ) + 2) / 2 + Real.log (2 / δ))) / lam +
          (2 * lam / (n : ℝ) + √(Real.log (2 / δ) / (n : ℝ)))} := by
  refine (representation_tail_bound_part_ii μ alg enc dec hQ hn hlam hδ).trans
    (measureReal_mono fun p hp ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hp ⊢
  rw [← ENNReal.ofReal_toReal (hfin p.2.1 p.1 p.2.2.1), EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add] at hp
  exact EReal.coe_le_coe_iff.mp hp
end RepresentationTail
end Papers.arxiv_2402_03254
