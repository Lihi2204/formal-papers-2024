module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_04236/README.md.
-/

public import Papers.arxiv_2403_04236.DensityEstimation
public import Papers.arxiv_2403_04236.DensityEstimationChi2
public import Papers.arxiv_2403_04236.StageTwoBounds
public import Papers.arxiv_2403_04236.ModelSelectionOracle

import Mathlib.Analysis.Convex.Combination
import PaperLib.Probability.EmpiricalProcess.Localization

/-!
# Three-Sample Model Selection Rates for Regularized DeepIV

Three-sample non-asymptotic $L^2(P_X)$ convergence rates for Best-ERM and Convex-ERM model
selection under conditional maximum likelihood estimation (MLE) and conditional $\chi^2$-MLE,
from Section 6 and Appendix B.2 of Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`).
Validation classes, automatic critical-radius estimates, and deterministic oracle decompositions
live in `Papers/arxiv_2403_04236/ModelSelectionOracle.lean`.

## Main declarations and source correspondence

Corresponds to `Sections/method.tex` (Section 6,
, ) and `Sections/appdx.tex`
(Appendix B.2 and Appendix F ):
- **Three-sample joint distribution & rate definitions**:
  - `threeSampleMeasure`, `mleSelectionConst`, `mleCandidateRate`, `chi2CandidateRate`.
- **Three-sample end-to-end model selection theorems ( & App. B.2)**:
  - `model_selection_bestERM_mle_rate`, `model_selection_convexERM_mle_rate`
    (Section 6, Theorem 6.1 for Best-ERM and Convex-ERM under conditional MLE).
  - `model_selection_bestERM_chi2MLE_rate`, `model_selection_convexERM_chi2MLE_rate`
    (Appendix B.2 for Best-ERM and Convex-ERM under conditional $\chi^2$-MLE).

## Formalization notes

Theorem 6.1 (, `Sections/method.tex:298-310`) and its proof in
Appendix F (`Sections/appdx.tex:299-336`) contain minor statement/proof discrepancies documented
in `Papers/arxiv_2403_04236/README.md`:
1. Under misspecified conditional MLE, `gDagger` requires a positive lower bound `C₀ ≤ gDagger`
   and `ℝ≥0∞`-valued conditional KL misspecification
   `condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G` with `0 ≤ ε_G`.
2. In Theorem 6.1, the validation critical radii scale with square roots (`√(log(M + 2) / n)` for
   Best-ERM and `√((M + 1) / n)` for Convex-ERM) rather than `log(M) / n` and `M / n`, and their
   prose attribution between Best-ERM and Convex-ERM is swapped on `Sections/method.tex:299`.
   The validation critical radius `δ_val` is parameterized above the automatic `√(log(M+2)/n)` /
   `√((M+1)/n)` threshold so `hnδ_val` imposes no unintended upper bound on `n`.
3. In Appendix F (`Sections/appdx.tex:329-330`), Young's inequality on `r_G * x ^ γ` uses
   conjugate exponents `(2 / γ, 2 / (2 - γ))`, producing exponent `1 / (2 - γ)` directly rather
   than the printed intermediate `1 / (1 - 2 γ)`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2403_04236

/-! ### 1. Three-Sample End-to-End Model Selection Rates -/

section EndToEndModelSelection

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private lemma prod_two_prob_ge {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {E₁ : Set Ω₁} {E₂ : Ω₁ → Set Ω₂} {G : Set (Ω₁ × Ω₂)} {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hE₁ : 1 - p₁ ≤ P₁.real E₁) (hE₂ : ∀ ω₁ ∈ E₁, 1 - p₂ ≤ P₂.real (E₂ ω₁))
    (hsub : ∀ ω₁ ∈ E₁, ∀ ω₂ ∈ E₂ ω₁, (ω₁, ω₂) ∈ G) : 1 - (p₁ + p₂) ≤ (P₁.prod P₂).real G := by
  have h1 := measureReal_prod_ge_of_slice P₁ P₂ (measurableSet_toMeasurable (P₁.prod P₂) G)
    hp₁ hp₂ hE₁ fun ω₁ hω₁ ↦ (hE₂ ω₁ hω₁).trans (measureReal_mono (h₂ := measure_ne_top _ _)
      fun ω₂ hω₂ ↦ subset_toMeasurable (P₁.prod P₂) G (hsub ω₁ hω₁ ω₂ hω₂))
  rwa [Measure.real, measure_toMeasurable, ← Measure.real] at h1

private lemma prod_three_stage_prob_ge {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (P₃ : Measure Ω₃) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure P₃] {E₁ : Set Ω₁} {E₂ : Ω₁ → Set Ω₂} {E₃ : Ω₁ → Ω₂ → Set Ω₃}
    {G : Set (Ω₁ × (Ω₂ × Ω₃))} {p₁ p₂ p₃ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hE₁ : 1 - p₁ ≤ P₁.real E₁) (hE₂ : ∀ ω₁ ∈ E₁, 1 - p₂ ≤ P₂.real (E₂ ω₁))
    (hE₃ : ∀ ω₁ ∈ E₁, ∀ ω₂ ∈ E₂ ω₁, 1 - p₃ ≤ P₃.real (E₃ ω₁ ω₂))
    (hsub : ∀ ω₁ ∈ E₁, ∀ ω₂ ∈ E₂ ω₁, ∀ ω₃ ∈ E₃ ω₁ ω₂, (ω₁, (ω₂, ω₃)) ∈ G) :
    1 - (p₁ + p₂ + p₃) ≤ (P₁.prod (P₂.prod P₃)).real G := by
  have h123 := prod_two_prob_ge P₁ (P₂.prod P₃) hp₁ (add_nonneg hp₂ hp₃) hE₁
    (fun ω₁ hω₁ ↦ prod_two_prob_ge P₂ P₃ hp₂ hp₃ (hE₂ ω₁ hω₁) (hE₃ ω₁ hω₁)
      (G := { q : Ω₂ × Ω₃ | q.1 ∈ E₂ ω₁ ∧ q.2 ∈ E₃ ω₁ q.1 }) fun _ h2 _ h3 ↦ ⟨h2, h3⟩)
    fun ω₁ h1 q hq ↦ hsub ω₁ h1 q.1 hq.1 q.2 hq.2
  linarith

private lemma measureReal_iInter_fin_ge_of_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : ℕ} {E : Fin M → Set Ω} {p : Fin M → ℝ}
    (hE : ∀ j, P.real (E j)ᶜ ≤ p j) : 1 - ∑ j : Fin M, p j ≤ P.real (⋂ j : Fin M, E j) := by
  have huniv : (Set.univ : Set Ω) ⊆ (⋂ j : Fin M, E j) ∪ ⋃ j : Fin M, (E j)ᶜ := fun ω _ ↦
    (Classical.em (ω ∈ ⋂ j : Fin M, E j)).imp_right fun h ↦ by
      simp only [mem_iInter, not_forall] at h; exact mem_iUnion.mpr h
  have := (probReal_univ (μ := P)).symm.le.trans
    ((measureReal_mono (h₂ := measure_ne_top P _) huniv).trans (measureReal_union_le (μ := P) _ _))
  have := (measureReal_iUnion_fintype_le (μ := P) (fun j ↦ (E j)ᶜ)).trans
    (Finset.sum_le_sum fun j _ ↦ hE j)
  linarith

private lemma isCriticalRadius_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (Q : Measure β) [IsProbabilityMeasure Q] {φ : Ω → β}
    (hmp : MeasurePreserving φ P Q) {n : ℕ} {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {B δ : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ y, |g y| ≤ B) (hcrit : IsCriticalRadius Q n 𝒢 δ) :
    IsCriticalRadius P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) δ := by
  refine ⟨hcrit.1, ?_⟩; let S : Set (β → ℝ) := { g ∈ symmStarHull 𝒢 | l2Norm Q g ≤ δ }
  have hl2 : ∀ g : β → ℝ, Measurable g → l2Norm P (g ∘ φ) = l2Norm Q g := fun g hg ↦ by
    rw [l2Norm_def, l2Norm_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable]; rfl
  have hsymm : symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) =
      (fun g : β → ℝ ↦ g ∘ φ) '' symmStarHull 𝒢 := by
    ext f; simp only [mem_symmStarHull_iff, mem_image]
    exact ⟨by rintro ⟨γ, hγ, _, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
              exact ⟨fun y ↦ γ * (g₁ y - g₂ y), ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩
              exact ⟨γ, hγ, g₁ ∘ φ, ⟨g₁, hg₁, rfl⟩, g₂ ∘ φ, ⟨g₂, hg₂, rfl⟩, rfl⟩⟩
  have hball : { f ∈ symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) | l2Norm P f ≤ δ } =
      (fun g : β → ℝ ↦ g ∘ φ) '' S := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨hf, hfl2⟩; rw [hsymm] at hf; obtain ⟨g, hg, rfl⟩ := hf
      exact ⟨g, ⟨hg, hl2 g (measurable_of_mem_symmStarHull hmeas hg) ▸ hfl2⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hgl2⟩, rfl⟩
      exact ⟨hsymm ▸ mem_image_of_mem _ hg,
        (hl2 g (measurable_of_mem_symmStarHull hmeas hg)).symm ▸ hgl2⟩
  obtain ⟨𝒟, hDs, hDc, hDl⟩ := hasCountablePointwiseDense_l2Ball_of_starShaped Q
    (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg) (hasCountablePointwiseDense_symmStarHull hsep)
    (fun _ hg ↦ measurable_of_mem_symmStarHull hmeas hg)
    (fun _ hg y ↦ abs_le_of_mem_symmStarHull hbdd hg y) hcrit.1
  have hrad_m : Measurable (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) := by
    rw [show (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) =
        absEmpiricalRademacherComplexity 𝒟 from funext fun y ↦
      absEmpiricalRademacherComplexity_eq_of_pointwiseDense hDs
        (fun g hg z ↦ abs_le_of_mem_symmStarHull hbdd hg.1 z) hDl y]
    exact measurable_absEmpiricalRademacherComplexity hDc
      (fun g hg ↦ measurable_of_mem_symmStarHull hmeas (hDs hg).1)
  have hmp_pi := measurePreserving_pi (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ Q) (fun _ ↦ hmp)
  rw [hball, absPopulationRademacherComplexity_def]
  simp_rw [show ∀ ω : Fin n → Ω,
      absEmpiricalRademacherComplexity ((fun g : β → ℝ ↦ g ∘ φ) '' S) ω =
    absEmpiricalRademacherComplexity S (fun i ↦ φ (ω i)) from fun ω ↦ by
      simp only [absEmpiricalRademacherComplexity_eq_absRademacherComplexity, Set.image_image]; rfl]
  rw [← integral_map hmp_pi.measurable.aemeasurable hrad_m.aestronglyMeasurable, hmp_pi.map_eq]
  exact hcrit.2

private lemma stageTwo_lip_localized_compl_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {φ : Ω → β} (hmp : MeasurePreserving φ P Q) {n : ℕ} (hn : 0 < n) {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {B L δ : ℝ} (hB : 0 < B) (hL : 0 < L) (hbdd : ∀ g ∈ 𝒢, ∀ y, |g y| ≤ B)
    {g₀ : β → ℝ} (hg₀ : g₀ ∈ 𝒢) {ℓ : Ω → ℝ → ℝ} (hℓ_m : ∀ u, Measurable (fun x ↦ ℓ x u))
    (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    (hℓf_m : ∀ g ∈ 𝒢, Measurable (fun x ↦ ℓ x (g (φ x))))
    (hcrit : IsCriticalRadius Q n 𝒢 δ) (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real
      { ω : Fin n → Ω | ∀ g ∈ 𝒢,
        |empiricalExpectation ω (fun x ↦ ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) -
          ∫ x, (ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) ∂P| ≤
          32 * L * (δ * l2Norm Q (fun y ↦ g y - g₀ y) + δ ^ 2) }ᶜ ≤
      2 * Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + B)))) := by
  let Pn := Measure.pi fun _ : Fin n ↦ P; let ℱ : Set (Ω → ℝ) := (fun g : β → ℝ ↦ g ∘ φ) '' 𝒢
  have hsepF : HasCountablePointwiseDense ℱ := by
    obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
    refine ⟨(fun g ↦ g ∘ φ) '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hul⟩ := hlim g hg
    exact ⟨fun k ↦ u k ∘ φ, fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ hul (φ ω)⟩
  have hmF : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).comp hmp.measurable
  have hbF : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B := by rintro _ ⟨g, hg, rfl⟩ x; exact hbdd g hg (φ x)
  have hl2 : ∀ g : β → ℝ, Measurable g → l2Norm P (g ∘ φ) = l2Norm Q g := fun g hg ↦ by
    rw [l2Norm_def, l2Norm_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable]; rfl
  let G : Set (Fin n → Ω) := { ω | ∀ g ∈ 𝒢,
    |empiricalExpectation ω (fun x ↦ ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) -
      ∫ x, (ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) ∂P| ≤
      32 * L * (δ * l2Norm Q (fun y ↦ g y - g₀ y) + δ ^ 2) }
  have hG_m : MeasurableSet G := by
    obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
    have heq : G = ⋂ g ∈ 𝒟, { ω : Fin n → Ω |
        |empiricalExpectation ω (fun x ↦ ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) -
          ∫ x, (ℓ x (g (φ x)) - ℓ x (g₀ (φ x))) ∂P| ≤
          32 * L * (δ * l2Norm Q (fun y ↦ g y - g₀ y) + δ ^ 2) } := by
      ext ω; simp only [G, mem_ofPred_eq, mem_iInter]
      refine ⟨fun hω g hg ↦ hω g (hsub hg), fun hω g hg ↦ ?_⟩
      obtain ⟨u, hu, hul⟩ := hlim g hg
      have hℓ_lim : ∀ x, Tendsto (fun k ↦ ℓ x (u k (φ x)) - ℓ x (g₀ (φ x))) atTop
          (𝓝 (ℓ x (g (φ x)) - ℓ x (g₀ (φ x)))) := fun x ↦ by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h0 : Tendsto (fun k ↦ L * |u k (φ x) - g (φ x)|) atTop (𝓝 0) := by
          simpa using ((hul (φ x)).sub (tendsto_const_nhds (x := g (φ x)))).abs.const_mul L
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]; exact hℓ_lip x _ _) h0
      have hemp_lim : Tendsto (fun k ↦ empiricalExpectation ω
            (fun x ↦ ℓ x (u k (φ x)) - ℓ x (g₀ (φ x)))) atTop
          (𝓝 (empiricalExpectation ω (fun x ↦ ℓ x (g (φ x)) - ℓ x (g₀ (φ x))))) := by
        simp_rw [empiricalExpectation_def]
        exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hℓ_lim (ω i))
      have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ L * (2 * B))
        (fun k ↦ ((hℓf_m _ (hsub (hu k))).sub (hℓf_m g₀ hg₀)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ae_of_all P fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hℓ_lip x _ _).trans (mul_le_mul_of_nonneg_left
            (by linarith [abs_sub (u k (φ x)) (g₀ (φ x)), hbdd _ (hsub (hu k)) (φ x),
              hbdd g₀ hg₀ (φ x)]) hL.le)) (ae_of_all P hℓ_lim)
      have hl2_lim : Tendsto (fun k ↦ l2Norm Q (fun y ↦ u k y - g₀ y)) atTop
          (𝓝 (l2Norm Q (fun y ↦ g y - g₀ y))) := Real.continuous_sqrt.continuousAt.tendsto.comp <|
        tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
          (fun k ↦ (((hmeas _ (hsub (hu k))).sub (hmeas g₀ hg₀)).pow_const 2).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ ae_of_all Q fun y ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by linarith [abs_sub (u k y) (g₀ y), hbdd _ (hsub (hu k)) y, hbdd g₀ hg₀ y]) 2)
          (ae_of_all Q fun y ↦ ((hul y).sub tendsto_const_nhds).pow 2)
      exact le_of_tendsto_of_tendsto (hemp_lim.sub hint_lim).abs
        (((hl2_lim.const_mul δ).add tendsto_const_nhds).const_mul (32 * L))
        (Eventually.of_forall fun k ↦ hω (u k) (hu k))
    rw [heq]; exact MeasurableSet.biInter hcnt fun g hg ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_empiricalExpectation
        ((hℓf_m g (hsub hg)).sub (hℓf_m g₀ hg₀))).sub measurable_const)) measurable_const
  have hconc := measureReal_iSup_lipschitz_localized_le P hn hsepF hmF hB hbF
    (mem_image_of_mem _ hg₀) hℓ_m hL hℓ_lip
    (isCriticalRadius_comp_mp P Q hmp hsep hmeas hbdd hcrit) hnδ
  have hG_ge : 1 - 2 * Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + B)))) ≤ Pn.real G := by
    rw [show -(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B) = -((n : ℝ) * δ ^ 2 / (40 * (1 + B))) by
      field_simp [(by positivity : (0 : ℝ) < 1 + B).ne']] at hconc
    refine hconc.trans (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω g hg ↦ ?_)
    have h1 := hω (g ∘ φ) (mem_image_of_mem _ hg)
    rwa [show g ∘ φ - g₀ ∘ φ = (fun y ↦ g y - g₀ y) ∘ φ from rfl,
      hl2 (fun y ↦ g y - g₀ y) ((hmeas g hg).sub (hmeas g₀ hg₀))] at h1
  rw [probReal_compl_eq_one_sub hG_m]; linarith

private lemma stageTwo_excess_risk_compl_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α δ_H : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n : ℕ} (hn : 0 < n) {ℋ : Set (𝒳 → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hRef : 𝒳 → ℝ} (hhRef : hRef ∈ ℋ)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_H)
    (hcrit_Z : IsCriticalRadius PZ n (condExpFn μX gHat '' ℋ) δ_H)
    (hnδ : 2 * Real.log (2 + C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2) :
    (Measure.pi fun _ : Fin n ↦ PXYZ).real
      { ω | ∀ hHat, IsEmpTikhonovMinimizer μX ω α gHat ℋ 0 hHat →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_H g₀ gHat hHat hRef }ᶜ ≤
      4 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))) := by
  let Pn := Measure.pi fun _ : Fin n ↦ PXYZ; let PX := marginalXMeasure μX PZ g₀
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hmpX : MeasurePreserving (Prod.fst : 𝒳 × ℝ × 𝒵 → 𝒳) PXYZ PX := ⟨measurable_fst, by
    ext s hs; dsimp only [PX]
    have hφ : Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply measurable_fst hs, marginalXMeasure_def,
      Measure.map_apply measurable_fst hs, ← hjoint, Measure.map_apply hφ (measurable_fst hs)]; rfl⟩
  have hmpZ : MeasurePreserving (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) PXYZ PZ :=
    ⟨measurable_snd.comp measurable_snd, map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint⟩
  let clip (B : ℝ) (hB : 0 ≤ B) (u : ℝ) : ℝ := Set.projIcc (-B) B (neg_le_self hB) u
  have hclip_m : ∀ {B} (hB : 0 ≤ B), Measurable (clip B hB) := fun _ ↦
    continuous_subtype_val.measurable.comp continuous_projIcc.measurable
  have hclip_b : ∀ {B} (hB : 0 ≤ B) u, |clip B hB u| ≤ B := fun {B} hB u ↦
    abs_le.mpr (Set.projIcc (-B) B (neg_le_self hB) u).2
  have hclip_eq : ∀ {B} (hB : 0 ≤ B) {u}, |u| ≤ B → clip B hB u = u := fun hB _ hu ↦
    congrArg Subtype.val (Set.projIcc_of_mem (neg_le_self hB) (abs_le.mp hu))
  have hclip_lip : ∀ {B} (hB : 0 ≤ B) u v, |clip B hB u - clip B hB v| ≤ |u - v| :=
    fun {B} hB u v ↦ by simpa [clip, Subtype.dist_eq, Real.dist_eq] using
      (LipschitzWith.projIcc (a := -B) (b := B) (neg_le_self hB)).dist_le_mul u v
  let ℓ_Z : (𝒳 × ℝ × 𝒵) → ℝ → ℝ := fun p u ↦ (clip C_Y hCY p.2.1 - clip C_H hCH.le u) ^ 2
  let ℓ_X : (𝒳 × ℝ × 𝒵) → ℝ → ℝ := fun _ u ↦ (clip C_H hCH.le u) ^ 2
  have hℓZ_lip : ∀ p u v, |ℓ_Z p u - ℓ_Z p v| ≤ (2 * (C_Y + C_H)) * |u - v| := fun p u v ↦ by
    dsimp only [ℓ_Z]
    rw [show (clip C_Y hCY p.2.1 - clip C_H hCH.le u) ^ 2 -
        (clip C_Y hCY p.2.1 - clip C_H hCH.le v) ^ 2 =
      (clip C_H hCH.le v - clip C_H hCH.le u) *
        (2 * clip C_Y hCY p.2.1 - clip C_H hCH.le u - clip C_H hCH.le v) by ring,
      abs_mul, abs_sub_comm, mul_comm (2 * (C_Y + C_H))]
    have := abs_le.mp (hclip_b hCY p.2.1); have := abs_le.mp (hclip_b hCH.le u)
    have := abs_le.mp (hclip_b hCH.le v)
    exact mul_le_mul (hclip_lip hCH.le u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (abs_nonneg _)
  have hℓX_lip : ∀ p u v, |ℓ_X p u - ℓ_X p v| ≤ (2 * C_H) * |u - v| := fun _ u v ↦ by
    dsimp only [ℓ_X]
    rw [show (clip C_H hCH.le u) ^ 2 - (clip C_H hCH.le v) ^ 2 =
      (clip C_H hCH.le u - clip C_H hCH.le v) * (clip C_H hCH.le u + clip C_H hCH.le v) by ring,
      abs_mul, mul_comm (2 * C_H)]
    have := abs_le.mp (hclip_b hCH.le u); have := abs_le.mp (hclip_b hCH.le v)
    exact mul_le_mul (hclip_lip hCH.le u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (abs_nonneg _)
  have hT_sep : HasCountablePointwiseDense (condExpFn μX gHat '' ℋ) := by
    obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
    refine ⟨condExpFn μX gHat '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨h, hh, rfl⟩; obtain ⟨u, hu, hul⟩ := hlim h hh
    refine ⟨fun k ↦ condExpFn μX gHat (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
    simp only [condExpFn_apply]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ C_H * gHat x z)
      (fun k ↦ ((hgHat.measurable.comp measurable_prodMk_right).mul
        (hmeas _ (hsub (hu k)))).aestronglyMeasurable) ((hgHat.integrable z).const_mul C_H)
      (fun k ↦ ae_of_all μX fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgHat.nonneg x z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbdd _ (hsub (hu k)) x) (hgHat.nonneg x z))
      (ae_of_all μX fun x ↦ tendsto_const_nhds.mul (hul x))
  have hT_m : ∀ f ∈ condExpFn μX gHat '' ℋ, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩; exact measurable_condExpFn μX hgHat (hmeas h hh)
  have hT_b : ∀ f ∈ condExpFn μX gHat '' ℋ, ∀ z, |f z| ≤ C_H := by
    rintro _ ⟨h, hh, rfl⟩ z; exact abs_condExpFn_le μX hgHat (hmeas h hh) (hbdd h hh) z
  have hBadZ := stageTwo_lip_localized_compl_le PXYZ PZ hmpZ hn hT_sep hT_m hCH
    (by positivity : 0 < 2 * (C_Y + C_H)) hT_b (mem_image_of_mem _ hhRef) (ℓ := ℓ_Z)
    (fun _ ↦ ((hclip_m hCY).comp (measurable_fst.comp measurable_snd) |>.sub
      measurable_const).pow_const 2) hℓZ_lip
    (fun f hf ↦ ((hclip_m hCY).comp (measurable_fst.comp measurable_snd) |>.sub
      ((hclip_m hCH.le).comp ((hT_m f hf).comp hmpZ.measurable))).pow_const 2) hcrit_Z hnδ
  have hBadX := stageTwo_lip_localized_compl_le PXYZ PX hmpX hn hsep hmeas hCH
    (by positivity : 0 < 2 * C_H) hbdd hhRef (ℓ := ℓ_X) (fun _ ↦ measurable_const) hℓX_lip
    (fun h hh ↦ ((hclip_m hCH.le).comp ((hmeas h hh).comp hmpX.measurable)).pow_const 2)
    hcrit_X hnδ
  let Bad_Y : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∃ i : Fin n, ¬|(ω i).2.1| ≤ C_Y }
  have hBadY : Pn.real Bad_Y = 0 := by
    have hae : ∀ᵐ ω ∂Pn, ∀ i : Fin n, |(ω i).2.1| ≤ C_Y := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ PXYZ) i).map_eq.symm ▸ hY_bdd)
    have hnull : Pn Bad_Y = 0 := by
      rw [show Bad_Y = { ω | ¬∀ i : Fin n, |(ω i).2.1| ≤ C_Y } by ext ω; simp [Bad_Y]]
      exact ae_iff.mp hae
    simp [measureReal_def, hnull]
  let Good_Z : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∀ g ∈ condExpFn μX gHat '' ℋ,
    |empiricalExpectation ω (fun x ↦ ℓ_Z x (g x.2.2) - ℓ_Z x (condExpFn μX gHat hRef x.2.2)) -
      ∫ x, (ℓ_Z x (g x.2.2) - ℓ_Z x (condExpFn μX gHat hRef x.2.2)) ∂PXYZ| ≤
      32 * (2 * (C_Y + C_H)) *
        (δ_H * l2Norm PZ (fun z ↦ g z - condExpFn μX gHat hRef z) + δ_H ^ 2) }
  let Good_X : Set (Fin n → 𝒳 × ℝ × 𝒵) := { ω | ∀ h ∈ ℋ,
    |empiricalExpectation ω (fun x ↦ ℓ_X x (h x.1) - ℓ_X x (hRef x.1)) -
      ∫ x, (ℓ_X x (h x.1) - ℓ_X x (hRef x.1)) ∂PXYZ| ≤
      32 * (2 * C_H) * (δ_H * l2Norm PX (fun x ↦ h x - hRef x) + δ_H ^ 2) }
  have hsub : { ω | ∀ hHat, IsEmpTikhonovMinimizer μX ω α gHat ℋ 0 hHat →
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_H g₀ gHat hHat hRef }ᶜ ⊆
      Bad_Y ∪ (Good_Zᶜ ∪ Good_Xᶜ) := by
    intro ω hω; by_contra hnot; simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨hωY, hωZ, hωX⟩ := hnot; refine hω fun hHat hmin ↦ ?_; have hhH := hmin.1
    have hdet := popTikhonovRisk_sub_le_emp_add_operator_err μX PZ hg₀ hgHat PXYZ hmpZ.map_eq
      hY_bdd hα ω (hmeas hHat hhH) (hmeas hRef hhRef) (hbdd hHat hhH) (hbdd hRef hhRef)
    have hemp : empTikhonovRisk μX ω α gHat 0 hHat - empTikhonovRisk μX ω α gHat 0 hRef ≤ 0 :=
      sub_nonpos.mpr (hmin.2 hRef hhRef)
    have hZb := hωZ (condExpFn μX gHat hHat) (mem_image_of_mem _ hhH); have hXb := hωX hHat hhH
    have hZ_pt : ∀ p : 𝒳 × ℝ × 𝒵, |p.2.1| ≤ C_Y →
        ℓ_Z p (condExpFn μX gHat hHat p.2.2) - ℓ_Z p (condExpFn μX gHat hRef p.2.2) =
          (p.2.1 - condExpFn μX gHat hHat p.2.2) ^ 2 -
            (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2 := fun p hp ↦ by
      dsimp only [ℓ_Z]; rw [hclip_eq hCY hp,
        hclip_eq hCH.le (abs_condExpFn_le μX hgHat (hmeas hHat hhH) (hbdd hHat hhH) _),
        hclip_eq hCH.le (abs_condExpFn_le μX hgHat (hmeas hRef hhRef) (hbdd hRef hhRef) _)]
    have hZ_emp : empiricalExpectation ω (fun x ↦
          ℓ_Z x (condExpFn μX gHat hHat x.2.2) - ℓ_Z x (condExpFn μX gHat hRef x.2.2)) =
        empiricalExpectation ω (fun p ↦ (p.2.1 - condExpFn μX gHat hHat p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX gHat hRef p.2.2) ^ 2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hZ_pt (ω i) (by by_contra h; exact hωY ⟨i, h⟩)
    have hZ_int := integral_congr_ae (hY_bdd.mono fun p hp ↦ hZ_pt p hp)
    have hZ_fn : (fun z ↦ condExpFn μX gHat hHat z - condExpFn μX gHat hRef z) =
        condExpFn μX gHat (fun x ↦ hHat x - hRef x) := funext fun z ↦
      (condExpFn_sub μX hgHat (hmeas hHat hhH) (hmeas hRef hhRef) (hbdd hHat hhH)
        (hbdd hRef hhRef) z).symm
    have hX_fn : (fun p : 𝒳 × ℝ × 𝒵 ↦ ℓ_X p (hHat p.1) - ℓ_X p (hRef p.1)) =
        fun p ↦ (hHat p.1) ^ 2 - (hRef p.1) ^ 2 := funext fun p ↦ by
      dsimp only [ℓ_X]
      rw [hclip_eq hCH.le (hbdd hHat hhH p.1), hclip_eq hCH.le (hbdd hRef hhRef p.1)]
    rw [hZ_emp, hZ_int, hZ_fn] at hZb; rw [hX_fn] at hXb
    have := mul_le_mul_of_nonneg_left hXb hα; rw [stageTwoExcessPred_iff]
    linarith [show 32 * (2 * (C_Y + C_H)) = 64 * (C_Y + C_H) by ring,
      show α * (32 * (2 * C_H) * (δ_H * l2Norm PX (fun x ↦ hHat x - hRef x) + δ_H ^ 2)) =
        64 * C_H * α * (δ_H * l2Norm PX (fun x ↦ hHat x - hRef x) + δ_H ^ 2) by ring]
  linarith [(measureReal_mono (h₂ := measure_ne_top Pn _) hsub).trans
      (measureReal_union_le (μ := Pn) Bad_Y (Good_Zᶜ ∪ Good_Xᶜ)),
    measureReal_union_le (μ := Pn) Good_Zᶜ Good_Xᶜ]

omit [MeasurableSpace 𝒵] in
private lemma isEmpTikhonovMinimizer_of_isBestERM (μX : Measure 𝒳) {n M : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (hCand : Fin M → 𝒳 → ℝ) {jHat : Fin M}
    (hbest : IsBestERM μX ω α gHat hCand jHat) :
    IsEmpTikhonovMinimizer μX ω α gHat (bestERMClass hCand) 0 (hCand jHat) :=
  ⟨mem_bestERMClass_iff.mpr ⟨jHat, rfl⟩, fun _ hj ↦ by
    obtain ⟨j, rfl⟩ := mem_bestERMClass_iff.mp hj; exact hbest j⟩

omit [MeasurableSpace 𝒵] in
private lemma isEmpTikhonovMinimizer_of_isConvexERM (μX : Measure 𝒳) {n M : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (hCand : Fin M → 𝒳 → ℝ)
    {θHat : Fin M → ℝ} (hconv : IsConvexERM μX ω α gHat hCand θHat) :
    IsEmpTikhonovMinimizer μX ω α gHat (convexERMClass hCand) 0 (convexComboFn hCand θHat) :=
  ⟨mem_convexERMClass_iff.mpr ⟨θHat, hconv.1, rfl⟩, fun _ hmem ↦ by
    obtain ⟨θ, hθ, rfl⟩ := mem_convexERMClass_iff.mp hmem; exact hconv.2 θ hθ⟩

private lemma max_sq_le_mul_add {C δ_G δ_H δ_val ε_G : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε_G)
    (hδG : 0 ≤ δ_G) (hδH : 0 ≤ δ_H) (hδV : 0 ≤ δ_val) :
    (max (max (Real.sqrt (C * (δ_G ^ 2 + ε_G))) δ_H) δ_val) ^ 2 ≤
      (1 + C) * ((max (max δ_G δ_H) δ_val) ^ 2 + ε_G) := by
  let δ := max (max δ_G δ_H) δ_val
  have h1 : C * (δ_G ^ 2 + ε_G) ≤ (1 + C) * (δ ^ 2 + ε_G) := by
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδG ((le_max_left δ_G δ_H).trans (le_max_left _ δ_val)) 2) hC
    linarith [sq_nonneg δ]
  have h23 : ∀ u : ℝ, u ^ 2 ≤ δ ^ 2 → u ^ 2 ≤ (1 + C) * (δ ^ 2 + ε_G) := fun u hu ↦ by
    have := mul_nonneg hC (add_nonneg (sq_nonneg δ) hε); linarith
  rcases le_total (max (Real.sqrt (C * (δ_G ^ 2 + ε_G))) δ_H) δ_val with hv | hv
  · rw [max_eq_right hv]; exact h23 δ_val (pow_le_pow_left₀ hδV (le_max_right _ δ_val) 2)
  · rw [max_eq_left hv]; rcases le_total (Real.sqrt (C * (δ_G ^ 2 + ε_G))) δ_H with hh | hh
    · rw [max_eq_right hh]
      exact h23 δ_H (pow_le_pow_left₀ hδH ((le_max_right δ_G δ_H).trans (le_max_left _ δ_val)) 2)
    · rw [max_eq_left hh, Real.sq_sqrt (by positivity)]; exact h1

private lemma mle_rate_scale_step {C_base C_mle α β ε_H δ_G δ_H δ_val ε_G x : ℝ}
    (hCb : 0 ≤ C_base) (hCm : 0 ≤ C_mle) (hα : 0 < α) (hε : 0 ≤ ε_G)
    (hδG : 0 ≤ δ_G) (hδH : 0 ≤ δ_H) (hδV : 0 ≤ δ_val)
    (hx : x ≤ C_base * ((max (max (Real.sqrt (C_mle * (δ_G ^ 2 + ε_G))) δ_H) δ_val) ^ 2 / α ^ 2 +
      α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α)) :
    let δ_j := max (max δ_G δ_H) δ_val
    x ≤ C_base * (1 + C_mle) *
      ((δ_j ^ 2 + ε_G) / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
  intro δ_j
  have hms := (div_le_div_of_nonneg_right (max_sq_le_mul_add hCm hε hδG hδH hδV) (sq_nonneg α))
    |>.trans_eq (mul_div_assoc (1 + C_mle) (δ_j ^ 2 + ε_G) (α ^ 2))
  have hextra : 0 ≤ C_mle * (α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) :=
    mul_nonneg hCm (add_nonneg (Real.rpow_nonneg hα.le _) (by positivity))
  have hsum : (max (max (Real.sqrt (C_mle * (δ_G ^ 2 + ε_G))) δ_H) δ_val) ^ 2 / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α ≤
      (1 + C_mle) * ((δ_j ^ 2 + ε_G) / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
    linarith
  exact hx.trans ((mul_le_mul_of_nonneg_left hsum hCb).trans_eq (by dsimp [δ_j]; ring))

private lemma chi2_rate_scale_step {W A B₀ B₁ C_chi α β γ ε_H δ_G δ_H δ_val ε_G x : ℝ}
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hCc : 0 ≤ C_chi)
    (hα : 0 < α) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε_G)
    (hδG : 0 ≤ δ_G) (hδH : 0 ≤ δ_H) (hδV : 0 ≤ δ_val)
    (hx : let r_G := Real.sqrt (C_chi * (δ_G ^ 2 + ε_G)); let δ_r := max (max r_G δ_H) δ_val
      x ≤ W * (A + (B₀ + B₁ * δ_r) ^ 2) * ((δ_r ^ 2 / α ^ 2) ^ (1 / (2 - γ)) +
        δ_r ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α)) :
    let δ_j := max (max δ_G δ_H) δ_val; let K_chi := 1 + C_chi
    x ≤ W * K_chi * (A + (B₀ + B₁ * Real.sqrt (K_chi * (δ_j ^ 2 + ε_G))) ^ 2) *
      (((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_j ^ 2 + ε_G) / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
  intro δ_j K_chi; have h2γ : 0 < 2 - γ := by linarith
  let r_G := Real.sqrt (C_chi * (δ_G ^ 2 + ε_G)); let δ_r := max (max r_G δ_H) δ_val
  have hK1 : 1 ≤ K_chi := by dsimp [K_chi]; linarith
  have hsq : δ_r ^ 2 ≤ K_chi * (δ_j ^ 2 + ε_G) := max_sq_le_mul_add hCc hε hδG hδH hδV
  have hδr_le : δ_r ≤ Real.sqrt (K_chi * (δ_j ^ 2 + ε_G)) :=
    (Real.sqrt_sq (le_trans hδV (le_max_right _ _))).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hcoef : A + (B₀ + B₁ * δ_r) ^ 2 ≤
      A + (B₀ + B₁ * Real.sqrt (K_chi * (δ_j ^ 2 + ε_G))) ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hδr_le hB₁) B₀) 2) A
  have hdiv_le : δ_r ^ 2 / α ^ 2 ≤ K_chi * ((δ_j ^ 2 + ε_G) / α ^ 2) :=
    (div_le_div_of_nonneg_right hsq (sq_nonneg α)).trans_eq (mul_div_assoc K_chi _ _)
  have hrpow_le : (δ_r ^ 2 / α ^ 2) ^ (1 / (2 - γ)) ≤
      K_chi * ((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) := by
    refine (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)).trans ?_
    rw [Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    conv_rhs => rw [← Real.rpow_one K_chi]
    exact Real.rpow_le_rpow_of_exponent_le hK1 ((div_le_one h2γ).mpr (by linarith))
  have hrest : α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α ≤
      K_chi * (α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hK1
      (add_nonneg (Real.rpow_nonneg hα.le _) (by positivity)))
  have hsum : (δ_r ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + δ_r ^ 2 / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α ≤
      K_chi * (((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_j ^ 2 + ε_G) / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
    have := mul_add K_chi (((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_j ^ 2 + ε_G) / α ^ 2)
      (α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α)
    have := mul_add K_chi (((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))) ((δ_j ^ 2 + ε_G) / α ^ 2)
    linarith
  refine hx.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hcoef hW) hsum
    (by positivity) (mul_nonneg hW (by positivity))).trans_eq (by dsimp [K_chi, δ_j]; ring))

private lemma nonneg_of_condDensity_ub (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {μX : Measure 𝒳} {g₀ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) : 0 ≤ C_G := by
  have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
    (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
  by_contra hlt; push Not at hlt; have hi := hg₀.integral_eq_one z₀
  rw [show (fun x ↦ g₀ x z₀) = 0 from funext fun x ↦
    le_antisymm ((hg₀_ub x z₀).trans hlt.le) (hg₀.nonneg x z₀)] at hi; simp at hi

private lemma forall_le_and_inf_le {M : ℕ} [Nonempty (Fin M)] {a : ℝ} {f : Fin M → ℝ}
    (hf : ∀ j : Fin M, a ≤ f j) :
    (∀ j : Fin M, a ≤ f j) ∧ a ≤ Finset.univ.inf' Finset.univ_nonempty f :=
  ⟨hf, Finset.le_inf' Finset.univ_nonempty f fun j _ ↦ hf j⟩

private def oracleCandidateIdx (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (α : ℝ) (g₀ : 𝒳 → 𝒵 → ℝ) {M : ℕ} (hM : 0 < M) (hCand : Fin M → 𝒳 → ℝ) : Fin M := by
  classical
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  exact (Finset.exists_min_image Finset.univ
    (fun j : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand j)) Finset.univ_nonempty).choose

private lemma oracleCandidateIdx_spec (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (α : ℝ) (g₀ : 𝒳 → 𝒵 → ℝ) {M : ℕ} (hM : 0 < M) (hCand : Fin M → 𝒳 → ℝ) (j : Fin M) :
    popTikhonovRisk μX PXYZ α g₀ 0 (hCand (oracleCandidateIdx μX PXYZ α g₀ hM hCand)) ≤
      popTikhonovRisk μX PXYZ α g₀ 0 (hCand j) := by
  classical
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  exact (Finset.exists_min_image Finset.univ
    (fun k : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand k))
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

private def stageTwoTrainGoodEvent (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (C_Y C_H α : ℝ) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    {n M : ℕ} (ℋ : Fin M → Set (𝒳 → ℝ)) (δ_H : Fin M → ℝ)
    (hDagger : Fin M → 𝒳 → ℝ) : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  ⋂ j : Fin M, { ω₂ | ∀ hHat, IsEmpTikhonovMinimizer μX ω₂ α gHat (ℋ j) 0 hHat →
    stageTwoExcessPred μX PZ PXYZ C_Y C_H α (δ_H j) g₀ gHat hHat (hDagger j) }

private def stageThreeValGoodEvent (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (C_Y C_H α δ_val : ℝ) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    {n : ℕ} (ℋ_val : Set (𝒳 → ℝ)) (hRef : 𝒳 → ℝ) : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  { ω₃ | ∀ hHat, IsEmpTikhonovMinimizer μX ω₃ α gHat ℋ_val 0 hHat →
    stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ gHat hHat hRef }

/-- Three-sample product probability measure `(P_{XZ}^n) ⊗ ((P_{XYZ}^n) ⊗ (P_{XYZ}^n))` for
independent density estimation (`ω₁`), candidate training (`ω₂`), and validation (`ω₃`). -/
abbrev threeSampleMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (n : ℕ) :
    Measure ((Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵))) :=
  (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
    ((Measure.pi fun _ : Fin n ↦ PXYZ).prod (Measure.pi fun _ : Fin n ↦ PXYZ))

section StageThreeCommon

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]

private lemma stageThreeBestVal_prob_ge {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {hCand : Fin M → 𝒳 → ℝ} (hm_cand : ∀ j, Measurable (hCand j))
    (hb_cand : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    1 - 4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ gHat (bestERMClass hCand)
          (hCand (oracleCandidateIdx μX PXYZ α g₀ hM hCand))) := by
  dsimp only [stageThreeValGoodEvent]; simp_rw [stageTwoExcessPred_iff]
  exact stageTwo_excess_risk_bound μX PZ hg₀ hgHat PXYZ hjoint hCY hCH hα hY_bdd hn
    (HasCountablePointwiseDense.of_countable (by
      rw [bestERMClass_def]; exact (Set.finite_range hCand).countable))
    (fun _ hh ↦ by obtain ⟨j, rfl⟩ := mem_bestERMClass_iff.mp hh; exact hm_cand j)
    (fun _ hh x ↦ by obtain ⟨j, rfl⟩ := mem_bestERMClass_iff.mp hh; exact hb_cand j x)
    (mem_bestERMClass_iff.mpr ⟨oracleCandidateIdx μX PXYZ α g₀ hM hCand, rfl⟩)
    (bestERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM hm_cand hCH hb_cand hδ_val)
    (bestERMClass_condExpFn_isCriticalRadius_of_le μX PZ hgHat hn hM hm_cand hCH hb_cand hδ_val)
    hnδ_val

private lemma stageThreeConvexVal_prob_ge {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {hCand : Fin M → 𝒳 → ℝ} (hm_cand : ∀ j, Measurable (hCand j))
    (hb_cand : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    1 - 4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ gHat (convexERMClass hCand)
          (hCand (oracleCandidateIdx μX PXYZ α g₀ hM hCand))) := by
  have hsep : HasCountablePointwiseDense (convexERMClass hCand) := by
    classical
    let s : Finset (𝒳 → ℝ) := Finset.univ.image hCand
    have hs : (s : Set (𝒳 → ℝ)) = Set.range hCand := by ext f; simp [s]
    rw [convexERMClass_eq_convexHull hM, ← hs]; exact hasCountablePointwiseDense_convexHull_finset s
  dsimp only [stageThreeValGoodEvent]; simp_rw [stageTwoExcessPred_iff]
  exact stageTwo_excess_risk_bound μX PZ hg₀ hgHat PXYZ hjoint hCY hCH hα hY_bdd hn
    hsep (fun _ hh ↦ by
      obtain ⟨θ, _, rfl⟩ := mem_convexERMClass_iff.mp hh
      exact Finset.measurable_sum _ fun j _ ↦ (hm_cand j).const_mul _)
    (fun _ hh x ↦ by
      obtain ⟨θ, hθ, rfl⟩ := mem_convexERMClass_iff.mp hh; exact abs_convexComboFn_le hb_cand hθ x)
    (hCand_mem_convexERMClass hCand (oracleCandidateIdx μX PXYZ α g₀ hM hCand))
    (convexERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM hm_cand hCH hb_cand hδ_val)
    (convexERMClass_condExpFn_isCriticalRadius_of_le μX PZ hgHat hn hM hm_cand hCH hb_cand hδ_val)
    hnδ_val

private lemma model_selection_three_stage_rate {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_Y C_H α p₁ δ_val : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (hp₁ : 0 ≤ p₁)
    {ℋ : Fin M → Set (𝒳 → ℝ)} {δ_H : Fin M → ℝ}
    (hsep_H : ∀ j, HasCountablePointwiseDense (ℋ j)) (hmeas_H : ∀ j, ∀ h ∈ ℋ j, Measurable h)
    (hbdd_H : ∀ j, ∀ h ∈ ℋ j, ∀ x, |h x| ≤ C_H) {hDagger : Fin M → 𝒳 → ℝ}
    (hhD_mem : ∀ j, hDagger j ∈ ℋ j)
    (hcrit_X : ∀ j, IsCriticalRadius (marginalXMeasure μX PZ g₀) n (ℋ j) (δ_H j))
    (hcrit_Z : ∀ j, ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ j) (δ_H j))
    (hnδ_H : ∀ j, 2 * Real.log (2 + C_H / δ_H j) ≤ (n : ℝ) * (δ_H j) ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ) (hgHat_mem : ∀ ω₁, gHat ω₁ ∈ 𝒢)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g)
    (hCand : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Fin M → 𝒳 → ℝ) {E₁ : Set (Fin n → 𝒳 × 𝒵)}
    (hstage1 : 1 - p₁ ≤ (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (hval_prob : ∀ ω₁ ω₂, 1 - 4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat ω₁) (ℋ_val ω₁ ω₂)
          (hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂))))) {B : Fin M → ℝ}
    (hdet : ∀ ω₁ ∈ E₁, ∀ ω₂ ∈ stageTwoTrainGoodEvent μX PZ PXYZ C_Y C_H α g₀ (gHat ω₁) ℋ δ_H
        hDagger, ∀ (ω₃ : Fin n → 𝒳 × ℝ × 𝒵),
      ω₃ ∈ stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat ω₁) (ℋ_val ω₁ ω₂)
        (hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂))) →
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
      IsEmpTikhonovMinimizer μX ω₃ α (gHat ω₁) (ℋ_val ω₁ ω₂) 0 hSel →
      ∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel -
        leastNormNPIV μX PZ g₀ hg₀ PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤ B j) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    1 - (p₁ + (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
          IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel -
            leastNormNPIV μX PZ g₀ hg₀ PXYZ
              (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤ B j) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel -
            leastNormNPIV μX PZ g₀ hg₀ PXYZ
              (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤
            Finset.univ.inf' Finset.univ_nonempty B } := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact prod_three_stage_prob_ge (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀)
    (Measure.pi fun _ : Fin n ↦ PXYZ) (Measure.pi fun _ : Fin n ↦ PXYZ)
    hp₁ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hstage1
    (fun ω₁ _ ↦ measureReal_iInter_fin_ge_of_compl (Measure.pi fun _ : Fin n ↦ PXYZ)
      fun j ↦ stageTwo_excess_risk_compl_le μX PZ hg₀ (h𝒢 _ (hgHat_mem ω₁)) PXYZ hjoint hCY hCH
        hα.le hY_bdd hn (hsep_H j) (hmeas_H j) (hbdd_H j) (hhD_mem j) (hcrit_X j)
        (hcrit_Z j _ (hgHat_mem ω₁)) (hnδ_H j))
    (fun ω₁ _ ω₂ _ ↦ hval_prob ω₁ ω₂)
    fun ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin ↦ forall_le_and_inf_le fun j ↦
      hdet ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin j

end StageThreeCommon

section MainModelSelectionRates

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
  {g₀ gDagger : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
  [IsProbabilityMeasure PXYZ]
  (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
  {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G C_Y C_H α β δ_G ε_G : ℝ}
  (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
  (hgD_mem : gDagger ∈ 𝒢) (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
  (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
    (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
  (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β)
  {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
  (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
    (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
  {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
  (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
  (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
  {ℋ : Fin M → Set (𝒳 → ℝ)} {δ_H ε_H : Fin M → ℝ}
  (hsep_H : ∀ j, HasCountablePointwiseDense (ℋ j)) (hmeas_H : ∀ j, ∀ h ∈ ℋ j, Measurable h)
  (hbdd_H : ∀ j, ∀ h ∈ ℋ j, ∀ x, |h x| ≤ C_H) {hDagger : Fin M → 𝒳 → ℝ}
  (hhD_mem : ∀ j, hDagger j ∈ ℋ j)
  (happrox : ∀ j, ‖toLpX μX PZ hg₀ (hmeas_H j _ (hhD_mem j)) (hbdd_H j _ (hhD_mem j)) -
    leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ≤ ε_H j)
  (hcrit_X : ∀ j, IsCriticalRadius (marginalXMeasure μX PZ g₀) n (ℋ j) (δ_H j))
  (hcrit_Z : ∀ j, ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ j) (δ_H j))
  (hnδ_H : ∀ j, 2 * Real.log (2 + C_H / δ_H j) ≤ (n : ℝ) * (δ_H j) ^ 2)
  (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
  (hCand : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Fin M → 𝒳 → ℝ)
  (hhCand_min : ∀ ω₁ ω₂ j, IsEmpTikhonovMinimizer μX ω₂ α (gHat ω₁) (ℋ j) 0 (hCand ω₁ ω₂ j))

/-- Oracle rate prefactor for conditional MLE model selection. -/
abbrev mleSelectionConst (C₀ C_G C_Y C_H w_norm : ℝ) : ℝ :=
  let C_mle := (1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16
  let K := Real.sqrt (C_G / C₀) + 1
  let C_op := (64 * (C_Y + 2 * C_H) * K) ^ 2 + 64 * (C_Y + 2 * C_H) +
    ((2 * C_Y + 8 * C_H) * K) ^ 2 + 1
  168 * C_op * (1 + w_norm ^ 2) * (1 + C_mle)

/-- Per-candidate oracle $L^2(P_X)$ squared-error rate bound under conditional MLE. -/
abbrev mleCandidateRate (C_ms δ_G δ_Hj δ_val ε_G α β ε_Hj : ℝ) : ℝ :=
  C_ms * (((max (max δ_G δ_Hj) δ_val) ^ 2 + ε_G) / α ^ 2 +
    α ^ (min (β + 1) 2 - 1) + ε_Hj ^ 2 / α)

/-- Per-candidate oracle $L^2(P_X)$ squared-error rate bound under conditional $\chi^2$-MLE. -/
abbrev chi2CandidateRate (μX_univ C_G C_Y C_H w_norm δ_G δ_Hj δ_val ε_G α β γ ε_Hj : ℝ) : ℝ :=
  let K_chi := 1 + μX_univ * (54 + 5184 * C_G)
  let A₁ := 64 * (C_Y + 2 * C_H); let A₃ := 2 * C_H
  let B₀ := 2 * C_Y + 4 * C_H; let B₁ := 64 * (C_Y + C_H) + 2 * C_H
  let δ_j := max (max δ_G δ_Hj) δ_val
  let C_op := A₁ ^ 2 + A₁ + A₃ ^ 2 + (B₀ + B₁ * Real.sqrt (K_chi * (δ_j ^ 2 + ε_G))) ^ 2 + 1
  1024 * K_chi * C_op * (1 + w_norm ^ 2) *
    (((δ_j ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_j ^ 2 + ε_G) / α ^ 2 +
      α ^ (min (β + 1) 2 - 1) + ε_Hj ^ 2 / α)

section MainMLERates

variable {C₀ : ℝ} (hC₀ : 0 < C₀) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
  (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
  (hnδ_G : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2)
  (hgHat_mle : ∀ ω₁, IsConditionalMLE ω₁ 𝒢 (gHat ω₁))

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle in
private lemma mle_rate_core (δ_val : ℝ) (hδv : 0 ≤ δ_val)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (hval_prob : ∀ ω₁ ω₂, 1 - 4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat ω₁) (ℋ_val ω₁ ω₂)
          (hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂))))) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let B : Fin M → ℝ := fun j ↦ mleCandidateRate (mleSelectionConst C₀ C_G C_Y C_H ‖w₀‖)
      δ_G (δ_H j) δ_val ε_G α β (ε_H j)
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    1 - (3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
          IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ B j) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty B } := by
  intro B h₀
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCG_nn := nonneg_of_condDensity_ub PZ hg₀ hg₀_ub
  let C_mle := (1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16
  have hCm_nn : 0 ≤ C_mle := by dsimp [C_mle]; positivity
  let E₁ : Set (Fin n → 𝒳 × 𝒵) :=
    { ω₁ | condSqHellinger μX PZ g₀ (gHat ω₁) ≤ (Real.sqrt (C_mle * (δ_G ^ 2 + ε_G))) ^ 2 }
  have hstage1 : 1 - 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ :=
    (mle_hellinger_convergence_misspecified μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub h𝒢 hgD_mem hgD_lb
      hεG hkl hsep_G hcrit_G hnδ_G).trans (measureReal_mono (h₂ := measure_ne_top _ _)
        fun ω₁ hω₁ ↦ (hω₁ (gHat ω₁) (hgHat_mle ω₁)).trans_eq
          (Real.sq_sqrt (show 0 ≤ C_mle * (δ_G ^ 2 + ε_G) by positivity)).symm)
  refine model_selection_three_stage_rate μX PZ hg₀ PXYZ hjoint hCY hCH hY_bdd hex hα hn hM
    (by positivity) hsep_H hmeas_H hbdd_H hhD_mem hcrit_X hcrit_Z hnδ_H gHat
    (fun ω₁ ↦ (hgHat_mle ω₁).1) (fun g hg ↦ (h𝒢 g hg).1) hCand hstage1
    ℋ_val hval_prob fun ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin j ↦ ?_
  let jStar := oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)
  exact mle_rate_scale_step (by positivity) hCm_nn hα hεG hcrit_G.1.le (hcrit_X j).1.le hδv
    (model_selection_oracle_decomp_mle μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint
      hCY hCH hY_bdd hex hα hα1 hβ hsrc (h𝒢 _ (hgHat_mle ω₁).1).2 (by positivity) hδv
      (fun k ↦ (hcrit_X k).1.le) (fun k ↦ hmeas_H k _ (hhCand_min ω₁ ω₂ k).1)
      (fun k x ↦ hbdd_H k _ (hhCand_min ω₁ ω₂ k).1 x) (fun k ↦ hmeas_H k _ (hhD_mem k))
      (fun k x ↦ hbdd_H k _ (hhD_mem k) x) (hmeas_H jStar _ (hhCand_min ω₁ ω₂ jStar).1)
      (hbdd_H jStar _ (hhCand_min ω₁ ω₂ jStar).1) hm_sel hb_sel happrox
      (oracleCandidateIdx_spec μX PXYZ α g₀ hM (hCand ω₁ ω₂))
      (fun k ↦ Set.mem_iInter.mp hω₂ k _ (hhCand_min ω₁ ω₂ k)) (hω₃ hSel hmin)
      hC₀ hCG_nn hg₀_lb hω₁ j)

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle in
/-- Non-asymptotic three-sample $L^2(P_X)$ oracle convergence rate for Best-ERM model selection
under misspecified conditional MLE: with Stage-1 density sample `ω₁`, Stage-2 training sample `ω₂`,
and Stage-3 validation sample `ω₃`, the selected candidate `hCand jHat` achieves the oracle balance
across all `j : Fin M` simultaneously for any validation critical radius
`δ_val ≥ 12 max 1 C_H √(log(M + 2) / n)`. -/
theorem model_selection_bestERM_mle_rate {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let C_ms := mleSelectionConst C₀ C_G C_Y C_H ‖w₀‖
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    1 - (3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ jHat : Fin M, IsBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) jHat →
          let hm_sel := hmeas_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
          let hb_sel := hbdd_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
              mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (mle_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex hα hα1 hβ hsrc
    hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z hnδ_H gHat hCand
    hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ bestERMClass (hCand ω₁ ω₂))
    fun ω₁ ω₂ ↦ stageThreeBestVal_prob_ge μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint
      hCY hCH hα.le hY_bdd hn hM (fun j ↦ hmeas_H j _ (hhCand_min ω₁ ω₂ j).1)
      (fun j x ↦ hbdd_H j _ (hhCand_min ω₁ ω₂ j).1 x) hδ_val hnδ_val).trans
    (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω jHat hjHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hjHat))

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle in
/-- Non-asymptotic three-sample $L^2(P_X)$ oracle convergence rate for Convex-ERM model selection
under misspecified conditional MLE: with Stage-1 density sample `ω₁`, Stage-2 training sample `ω₂`,
and Stage-3 validation sample `ω₃`, the convex combination `convexComboFn (hCand ω₁ ω₂) θHat`
achieves the oracle balance across all `j : Fin M` simultaneously for any validation critical
radius `δ_val ≥ 12 max 1 C_H √((M + 1) / n)`. -/
theorem model_selection_convexERM_mle_rate {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let C_ms := mleSelectionConst C₀ C_G C_Y C_H ‖w₀‖
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    1 - (3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ (θHat : Fin M → ℝ)
            (hθHat : IsConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) θHat),
          let hSel := convexComboFn (hCand ω.1 ω.2.1) θHat
          let hm_sel : Measurable hSel := Finset.measurable_sum Finset.univ fun j _ ↦
            (hmeas_H j _ (hhCand_min ω.1 ω.2.1 j).1).const_mul (θHat j)
          let hb_sel : ∀ x, |hSel x| ≤ C_H := fun x ↦
            abs_convexComboFn_le (fun j y ↦ hbdd_H j _ (hhCand_min ω.1 ω.2.1 j).1 y) hθHat.1 x
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
              mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (mle_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex hα hα1 hβ hsrc
    hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z hnδ_H gHat hCand
    hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ convexERMClass (hCand ω₁ ω₂))
    fun ω₁ ω₂ ↦ stageThreeConvexVal_prob_ge μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint
      hCY hCH hα.le hY_bdd hn hM (fun j ↦ hmeas_H j _ (hhCand_min ω₁ ω₂ j).1)
      (fun j x ↦ hbdd_H j _ (hhCand_min ω₁ ω₂ j).1 x) hδ_val hnδ_val).trans
    (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω θHat hθHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hθHat))

end MainMLERates

section MainChi2Rates

variable {γ : ℝ} (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G)
  (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁))

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 in
private lemma chi2_rate_core (δ_val : ℝ) (hδv : 0 ≤ δ_val)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (hval_prob : ∀ ω₁ ω₂, 1 - 4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (stageThreeValGoodEvent μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat ω₁) (ℋ_val ω₁ ω₂)
          (hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)))))
    (hsm_tr : ∀ ω₁ ω₂ k x, |hCand ω₁ ω₂ k x - hDagger k x| ≤
      (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ hCand ω₁ ω₂ k w - hDagger k w)) ^ γ)
    (hsm_va : ∀ ω₁ ω₂ hSel, hSel ∈ ℋ_val ω₁ ω₂ →
      let hRef := hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂))
      ∀ x, |hSel x - hRef x| ≤
        (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ hSel w - hRef w)) ^ γ) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let B : Fin M → ℝ := fun j ↦
      chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ (ε_H j)
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    1 - (2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
          IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ B j) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty B } := by
  intro B h₀
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCG_nn := nonneg_of_condDensity_ub PZ hg₀ hg₀_ub
  have hε_nn : 0 ≤ ε_G := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  let C_chi := μX.real univ * (54 + 5184 * C_G)
  have hCc_nn : 0 ≤ C_chi := by dsimp [C_chi]; positivity
  let E₁ : Set (Fin n → 𝒳 × 𝒵) :=
    { ω₁ | condL1DensitySq μX PZ g₀ (gHat ω₁) ≤ (Real.sqrt (C_chi * (δ_G ^ 2 + ε_G))) ^ 2 }
  have hstage1 : 1 - 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ :=
    (chi2MLE_l1_sq_convergence μX PZ hn hg₀ hg₀_ub h𝒢 hgD_mem hmiss hsep_G hcrit_G hcrit_sq).trans
      (measureReal_mono (h₂ := measure_ne_top _ _) fun ω₁ hω₁ ↦
        (hω₁ (gHat ω₁) (hgHat_chi2 ω₁)).trans_eq
          (Real.sq_sqrt (show 0 ≤ C_chi * (δ_G ^ 2 + ε_G) by positivity)).symm)
  refine model_selection_three_stage_rate μX PZ hg₀ PXYZ hjoint hCY hCH hY_bdd hex hα hn hM
    (by positivity) hsep_H hmeas_H hbdd_H hhD_mem hcrit_X hcrit_Z hnδ_H gHat
    (fun ω₁ ↦ (hgHat_chi2 ω₁).1) (fun g hg ↦ (h𝒢 g hg).1) hCand hstage1
    ℋ_val hval_prob fun ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin j ↦ ?_
  let jStar := oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)
  have hdec := model_selection_oracle_decomp_chi2 μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 PXYZ hjoint
    hCY hCH hY_bdd hex hα hα1 hβ hsrc (h𝒢 _ (hgHat_chi2 ω₁).1).2 (by positivity) hδv
    (fun k ↦ (hcrit_X k).1.le) (fun k ↦ hmeas_H k _ (hhCand_min ω₁ ω₂ k).1)
    (fun k x ↦ hbdd_H k _ (hhCand_min ω₁ ω₂ k).1 x) (fun k ↦ hmeas_H k _ (hhD_mem k))
    (fun k x ↦ hbdd_H k _ (hhD_mem k) x) (hmeas_H jStar _ (hhCand_min ω₁ ω₂ jStar).1)
    (hbdd_H jStar _ (hhCand_min ω₁ ω₂ jStar).1) hm_sel hb_sel happrox
    (oracleCandidateIdx_spec μX PXYZ α g₀ hM (hCand ω₁ ω₂))
    (fun k ↦ Set.mem_iInter.mp hω₂ k _ (hhCand_min ω₁ ω₂ k)) (hω₃ hSel hmin)
    hg₀_ub hγ0 hγ1 hω₁ (hsm_tr ω₁ ω₂) (hsm_va ω₁ ω₂ hSel hmin.1) j
  let A₁ := 64 * (C_Y + 2 * C_H); let A₃ := 2 * C_H
  let B₀ := 2 * C_Y + 4 * C_H; let B₁ := 64 * (C_Y + C_H) + 2 * C_H
  have hsc := chi2_rate_scale_step (W := 1024 * (1 + ‖w₀‖ ^ 2))
    (A := A₁ ^ 2 + A₁ + A₃ ^ 2 + 1) (B₀ := B₀) (B₁ := B₁) (C_chi := C_chi)
    (β := β) (ε_H := ε_H j)
    (by positivity) (by dsimp [A₁, A₃]; positivity) (by dsimp [B₀]; positivity)
    (by dsimp [B₁]; positivity) hCc_nn hα hγ1 hε_nn hcrit_G.1.le (hcrit_X j).1.le hδv
    (hdec.trans_eq (by
      dsimp only [A₁, A₃, B₀, B₁]
      congr 1; ring))
  refine hsc.trans_eq ?_
  dsimp only [B, chi2CandidateRate, C_chi, A₁, A₃, B₀, B₁]
  congr 1; ring

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 in
/-- Non-asymptotic three-sample $L^2(P_X)$ oracle convergence rate for Best-ERM model selection
under misspecified conditional $\chi^2$-MLE and `γ`-smoothness (`0 ≤ γ ≤ 1`) on `⋃ j, ℋ j`,
removing the positive lower-bound assumption on `g₀` and `gDagger`, for any validation critical
radius `δ_val ≥ 12 max 1 C_H √(log(M + 2) / n)`. -/
theorem model_selection_bestERM_chi2MLE_rate
    (hsm : IsGammaSmooth μX PZ g₀ (⋃ j : Fin M, ℋ j) γ) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    1 - (2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ jHat : Fin M, IsBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) jHat →
          let hm_sel := hmeas_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
          let hb_sel := hbdd_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
              (ε_H j)) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
              chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
                (ε_H j) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (chi2_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex hα hα1 hβ hsrc
    hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z hnδ_H gHat hCand
    hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ bestERMClass (hCand ω₁ ω₂))
    (fun ω₁ ω₂ ↦ stageThreeBestVal_prob_ge μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 PXYZ hjoint
      hCY hCH hα.le hY_bdd hn hM (fun j ↦ hmeas_H j _ (hhCand_min ω₁ ω₂ j).1)
      (fun j x ↦ hbdd_H j _ (hhCand_min ω₁ ω₂ j).1 x) hδ_val hnδ_val)
    (fun ω₁ ω₂ k x ↦ hsm _ (mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1) _
      (mem_iUnion_of_mem k (hhD_mem k)) x)
    fun ω₁ ω₂ hSel hmem x ↦ hsm _
      (by obtain ⟨k, rfl⟩ := mem_bestERMClass_iff.mp hmem
          exact mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1)
      _ (mem_iUnion_of_mem _ (hhCand_min ω₁ ω₂ _).1) x).trans
    (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω jHat hjHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hjHat))

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 in
/-- Non-asymptotic three-sample $L^2(P_X)$ oracle convergence rate for Convex-ERM model selection
under misspecified conditional $\chi^2$-MLE and `γ`-smoothness (`0 ≤ γ ≤ 1`) on
`convexHull ℝ (⋃ j, ℋ j)`, for any validation critical radius
`δ_val ≥ 12 max 1 C_H √((M + 1) / n)`. -/
theorem model_selection_convexERM_chi2MLE_rate
    (hsm : IsGammaSmooth μX PZ g₀ (convexHull ℝ (⋃ j : Fin M, ℋ j)) γ) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    1 - (2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
        (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ≤
      (threeSampleMeasure μX PZ g₀ PXYZ n).real
        { ω | ∀ (θHat : Fin M → ℝ)
            (hθHat : IsConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) θHat),
          let hSel := convexComboFn (hCand ω.1 ω.2.1) θHat
          let hm_sel : Measurable hSel := Finset.measurable_sum Finset.univ fun j _ ↦
            (hmeas_H j _ (hhCand_min ω.1 ω.2.1 j).1).const_mul (θHat j)
          let hb_sel : ∀ x, |hSel x| ≤ C_H := fun x ↦
            abs_convexComboFn_le (fun j y ↦ hbdd_H j _ (hhCand_min ω.1 ω.2.1 j).1 y) hθHat.1 x
          (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
              (ε_H j)) ∧
          ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
            Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
              chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
                (ε_H j) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hmem_hull : ∀ ω₁ ω₂ hSel, hSel ∈ convexERMClass (hCand ω₁ ω₂) →
      hSel ∈ convexHull ℝ (⋃ j : Fin M, ℋ j) := fun ω₁ ω₂ hSel hmem ↦ by
    rw [convexERMClass_eq_convexHull hM] at hmem
    refine convexHull_mono ?_ hmem
    rintro _ ⟨k, rfl⟩; exact mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1
  exact (chi2_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex hα hα1 hβ hsrc
    hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z hnδ_H gHat hCand
    hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ convexERMClass (hCand ω₁ ω₂))
    (fun ω₁ ω₂ ↦ stageThreeConvexVal_prob_ge μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 PXYZ hjoint
      hCY hCH hα.le hY_bdd hn hM (fun j ↦ hmeas_H j _ (hhCand_min ω₁ ω₂ j).1)
      (fun j x ↦ hbdd_H j _ (hhCand_min ω₁ ω₂ j).1 x) hδ_val hnδ_val)
    (fun ω₁ ω₂ k x ↦ hsm _ (subset_convexHull ℝ _ (mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1)) _
      (subset_convexHull ℝ _ (mem_iUnion_of_mem k (hhD_mem k))) x)
    fun ω₁ ω₂ hSel hmem x ↦ hsm _ (hmem_hull ω₁ ω₂ hSel hmem) _
      (subset_convexHull ℝ _ (mem_iUnion_of_mem _ (hhCand_min ω₁ ω₂ _).1)) x).trans
    (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω θHat hθHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hθHat))

end MainChi2Rates

end MainModelSelectionRates

end EndToEndModelSelection

end Papers.arxiv_2403_04236
