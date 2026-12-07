module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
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
from Section 8, Appendix B.2, and Appendix E of Li, Lan, Syrgkanis, Wang, and Uehara
(`arXiv:2403.04236v1`). Validation classes, automatic critical-radius estimates, and
deterministic oracle decompositions live in `Papers/arxiv_2403_04236/ModelSelectionOracle.lean`.

## Main declarations and source correspondence

Corresponds to `Sections/method.tex` (Section 8, Algorithm 2, Theorem 13) and
`Sections/appdx.tex` (Appendix B.2 and Appendix E):
- **Three-sample joint distribution & rate definitions**:
  - `threeSampleMeasure`, `mleSelectionConst`, `mleCandidateRate`, `chi2CandidateRate`.
- **Three-sample end-to-end model selection theorems (Theorem 13 & Appendix B.2)**:
  - `model_selection_bestERM_mle_rate`, `model_selection_convexERM_mle_rate`
    (Section 8, Theorem 13 for Best-ERM and Convex-ERM under conditional MLE).
  - `model_selection_bestERM_chi2MLE_rate`, `model_selection_convexERM_chi2MLE_rate`
    (Appendix B.2 for Best-ERM and Convex-ERM under conditional $\chi^2$-MLE).

## Formalization notes

Theorem 13 (`Sections/method.tex:298-310`) and its proof in Appendix E
(`Sections/appdx.tex:260-339`) contain minor statement/proof discrepancies documented in
`Papers/arxiv_2403_04236/README.md`:
1. Under misspecified conditional MLE, `gDagger` requires a positive lower bound `C₀ ≤ gDagger`
   and `ℝ≥0∞`-valued conditional KL misspecification
   `condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G` with `0 ≤ ε_G`.
2. In Theorem 13, the validation critical radii scale with square roots (`√(log(M + 2) / n)` for
   Best-ERM and `√((M + 1) / n)` for Convex-ERM) rather than `log(M) / n` and `M / n`, and their
   prose attribution between Best-ERM and Convex-ERM is swapped on `Sections/method.tex:299`.
   The validation critical radius `δ_val` is parameterized above the automatic `√(log(M+2)/n)` /
   `√((M+1)/n)` threshold so `hnδ_val` imposes no unintended upper bound on `n`.
3. In Appendix E (`Sections/appdx.tex:329-330`), Young's inequality on `r_G * x ^ γ` uses
   conjugate exponents `(2 / γ, 2 / (2 - γ))`, producing exponent `1 / (2 - γ)` directly rather
   than the printed intermediate `1 / (1 - 2 γ)`.
4. End-to-end three-sample theorems assume joint measurability of `gHat` and `hCand j`,
   establishing both `1 - tail ≤ P.real G` and `P.real Gᶜ ≤ tail` without outer-measure workarounds.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2403_04236

/-! ### 1. Three-Sample End-to-End Model Selection Rates -/

section EndToEndModelSelection

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private def clipMS (B u : ℝ) : ℝ := max (-B) (min B u)

private lemma abs_clipMS_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |clipMS B u| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clipMS_eq_self {B u : ℝ} (hu : |u| ≤ B) : clipMS B u = u := by
  have h := abs_le.mp hu; simp [clipMS, min_eq_right h.2, max_eq_right h.1]

private lemma abs_clipMS_sub_le (B u v : ℝ) : |clipMS B u - clipMS B v| ≤ |u - v| := by
  have hmin : ∀ a b : ℝ, |min B a - min B b| ≤ |a - b| := fun a b ↦
    have h1 : ∀ x y : ℝ, min B x - min B y ≤ |x - y| := fun x y ↦ by
      rcases le_total B y with h | h
      · rw [min_eq_left h]; linarith [min_le_left B x, abs_nonneg (x - y)]
      · rw [min_eq_right h]; linarith [min_le_right B x, le_abs_self (x - y)]
    abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  have hmax : ∀ a b : ℝ, |max (-B) a - max (-B) b| ≤ |a - b| := fun a b ↦
    have h1 : ∀ x y : ℝ, max (-B) x - max (-B) y ≤ |x - y| := fun x y ↦ by
      rcases le_total (-B) x with h | h
      · rw [max_eq_right h]; linarith [le_max_right (-B) y, le_abs_self (x - y)]
      · rw [max_eq_left h]; linarith [le_max_left (-B) y, abs_nonneg (x - y)]
    abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  exact (hmax _ _).trans (hmin u v)

private lemma map_projX_eq_ms (μX : Measure 𝒳) (PZ : Measure 𝒵)
    {g₀ : 𝒳 → 𝒵 → ℝ} (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀) :
    PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
  ext s hs
  have hφXZ : Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply measurable_fst hs, marginalXMeasure_def,
    Measure.map_apply measurable_fst hs, ← hjoint, Measure.map_apply hφXZ (measurable_fst hs)]; rfl

private lemma l2Norm_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure β} {φ : Ω → β} (hmp : MeasurePreserving φ P Q)
    {g : β → ℝ} (hg : Measurable g) : l2Norm P (g ∘ φ) = l2Norm Q g := by
  rw [l2Norm_def, l2Norm_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable]; rfl

private lemma hasCountablePointwiseDense_comp {Ω β : Type*} (φ : Ω → β) {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) :
    HasCountablePointwiseDense ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun g : β → ℝ ↦ g ∘ φ) '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hul⟩ := hlim g hg
  exact ⟨fun k ↦ u k ∘ φ, fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ hul (φ ω)⟩

private lemma hasCountablePointwiseDense_condExpFn_ms (μX : Measure 𝒳)
    {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) {ℋ : Set (𝒳 → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {C_H : ℝ} (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) :
    HasCountablePointwiseDense (condExpFn μX g '' ℋ) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  refine ⟨condExpFn μX g '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; obtain ⟨u, hu, hul⟩ := hlim h hh
  refine ⟨fun k ↦ condExpFn μX g (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
  simp only [condExpFn_apply]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ C_H * g x z)
    (fun k ↦ ((hg.measurable.comp measurable_prodMk_right).mul
      (hmeas _ (hsub (hu k)))).aestronglyMeasurable) ((hg.integrable z).const_mul C_H)
    (fun k ↦ ae_of_all μX fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbdd _ (hsub (hu k)) x) (hg.nonneg x z))
    (ae_of_all μX fun x ↦ tendsto_const_nhds.mul (hul x))

private lemma isCriticalRadius_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (Q : Measure β) [IsProbabilityMeasure Q] {φ : Ω → β}
    (hmp : MeasurePreserving φ P Q) {n : ℕ} {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {B δ : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ y, |g y| ≤ B) (hcrit : IsCriticalRadius Q n 𝒢 δ) :
    IsCriticalRadius P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) δ := by
  refine ⟨hcrit.1, ?_⟩; let S : Set (β → ℝ) := { g ∈ symmStarHull 𝒢 | l2Norm Q g ≤ δ }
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
      exact ⟨g, ⟨hg, (l2Norm_comp_mp hmp (measurable_of_mem_symmStarHull hmeas hg)) ▸ hfl2⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hgl2⟩, rfl⟩
      exact ⟨hsymm ▸ mem_image_of_mem _ hg,
        (l2Norm_comp_mp hmp (measurable_of_mem_symmStarHull hmeas hg)).symm ▸ hgl2⟩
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

private def stageThreeGoodZ (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ)) (C_Y C_H δ_val : ℝ) (hRef : 𝒳 → ℝ) {n : ℕ} :
    Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  { ω | ∀ f ∈ (fun h : 𝒳 → ℝ ↦ fun x : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX g h x.2.2) '' ℋ,
    |empiricalExpectation ω (fun x ↦ (clipMS C_Y x.2.1 - clipMS C_H (f x)) ^ 2 -
        (clipMS C_Y x.2.1 - clipMS C_H (condExpFn μX g hRef x.2.2)) ^ 2) -
      ∫ x, ((clipMS C_Y x.2.1 - clipMS C_H (f x)) ^ 2 -
        (clipMS C_Y x.2.1 - clipMS C_H (condExpFn μX g hRef x.2.2)) ^ 2) ∂PXYZ| ≤
      32 * (2 * (C_Y + C_H)) *
        (δ_val * l2Norm PXYZ (f - fun x ↦ condExpFn μX g hRef x.2.2) + δ_val ^ 2) }

private def stageThreeGoodX (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (ℋ : Set (𝒳 → ℝ))
    (C_H δ_val : ℝ) (hRef : 𝒳 → ℝ) {n : ℕ} : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  { ω | ∀ f ∈ (fun h : 𝒳 → ℝ ↦ fun x : 𝒳 × ℝ × 𝒵 ↦ h x.1) '' ℋ,
    |empiricalExpectation ω (fun x ↦ (clipMS C_H (f x)) ^ 2 - (clipMS C_H (hRef x.1)) ^ 2) -
      ∫ x, ((clipMS C_H (f x)) ^ 2 - (clipMS C_H (hRef x.1)) ^ 2) ∂PXYZ| ≤
      32 * (2 * C_H) * (δ_val * l2Norm PXYZ (f - fun x ↦ hRef x.1) + δ_val ^ 2) }

private def stageThreeGoodEvent (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ)) (C_Y C_H δ_val : ℝ) (hRef : 𝒳 → ℝ) {n : ℕ} :
    Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  { ω | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y } ∩
    (stageThreeGoodZ μX PXYZ g ℋ C_Y C_H δ_val hRef ∩ stageThreeGoodX PXYZ ℋ C_H δ_val hRef)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] in
private lemma stageThreeGoodZ_lip {C_Y C_H : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) :
    ∀ p : 𝒳 × ℝ × 𝒵, ∀ u v, |(clipMS C_Y p.2.1 - clipMS C_H u) ^ 2 -
      (clipMS C_Y p.2.1 - clipMS C_H v) ^ 2| ≤ (2 * (C_Y + C_H)) * |u - v| := fun p u v ↦ by
  rw [show (clipMS C_Y p.2.1 - clipMS C_H u) ^ 2 - (clipMS C_Y p.2.1 - clipMS C_H v) ^ 2 =
      (clipMS C_H v - clipMS C_H u) *
        (2 * clipMS C_Y p.2.1 - clipMS C_H u - clipMS C_H v) by ring,
    abs_mul, abs_sub_comm, mul_comm (2 * (C_Y + C_H))]
  have := abs_le.mp (abs_clipMS_le hCY p.2.1); have := abs_le.mp (abs_clipMS_le hCH.le u)
  have := abs_le.mp (abs_clipMS_le hCH.le v)
  exact mul_le_mul (abs_clipMS_sub_le C_H u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_nonneg _) (abs_nonneg _)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] in
private lemma stageThreeGoodX_lip {C_H : ℝ} (hCH : 0 < C_H) :
    ∀ _ : 𝒳 × ℝ × 𝒵, ∀ u v, |(clipMS C_H u) ^ 2 - (clipMS C_H v) ^ 2| ≤
      (2 * C_H) * |u - v| := fun _ u v ↦ by
  rw [show (clipMS C_H u) ^ 2 - (clipMS C_H v) ^ 2 =
      (clipMS C_H u - clipMS C_H v) * (clipMS C_H u + clipMS C_H v) by ring,
    abs_mul, mul_comm (2 * C_H)]
  have := abs_le.mp (abs_clipMS_le hCH.le u); have := abs_le.mp (abs_clipMS_le hCH.le v)
  exact mul_le_mul (abs_clipMS_sub_le C_H u v) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_nonneg _) (abs_nonneg _)

private lemma measurable_clipMS (B : ℝ) : Measurable (clipMS B) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

private lemma measurable_stageThreeZ_loss {C_Y C_H : ℝ} :
    Measurable (fun q : (𝒳 × ℝ × 𝒵) × ℝ ↦ (clipMS C_Y q.1.2.1 - clipMS C_H q.2) ^ 2) :=
  (((measurable_clipMS C_Y).comp ((measurable_fst.comp measurable_snd).comp measurable_fst)).sub
    ((measurable_clipMS C_H).comp measurable_snd)).pow_const 2

private lemma measurable_stageThreeX_loss {C_H : ℝ} :
    Measurable (fun q : (𝒳 × ℝ × 𝒵) × ℝ ↦ (clipMS C_H q.2) ^ 2) :=
  ((measurable_clipMS C_H).comp measurable_snd).pow_const 2

private lemma stageThree_joint_good_core {Θ ι : Type*} [MeasurableSpace Θ] [Countable ι]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (gHat : Θ → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_dens : ∀ θ, IsCondDensity μX (gHat θ)) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α δ_val : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n : ℕ} (hn : 0 < n) (ℋ_fn : Θ → Set (𝒳 → ℝ))
    (cand : Θ → ι → 𝒳 → ℝ) (hRef : Θ → 𝒳 → ℝ) (hcand_mem : ∀ θ i, cand θ i ∈ ℋ_fn θ)
    (hcand_dense : ∀ θ, ∀ h ∈ ℋ_fn θ,
      ∃ u : ℕ → ι, ∀ x, Tendsto (fun k ↦ cand θ (u k) x) atTop (𝓝 (h x)))
    (hcand_meas : ∀ i, Measurable (fun q : Θ × 𝒳 ↦ cand q.1 i q.2))
    (href_mem : ∀ θ, hRef θ ∈ ℋ_fn θ) (href_meas : Measurable (fun q : Θ × 𝒳 ↦ hRef q.1 q.2))
    (hH_meas : ∀ θ, ∀ h ∈ ℋ_fn θ, Measurable h)
    (hH_bdd : ∀ θ, ∀ h ∈ ℋ_fn θ, ∀ x, |h x| ≤ C_H)
    (hcrit_X : ∀ θ, IsCriticalRadius (marginalXMeasure μX PZ g₀) n (ℋ_fn θ) δ_val)
    (hcrit_Z : ∀ θ, IsCriticalRadius PZ n (condExpFn μX (gHat θ) '' ℋ_fn θ) δ_val)
    (hnδ : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    ∃ E₃ : Θ → Set (Fin n → 𝒳 × ℝ × 𝒵),
      MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 } ∧
      (∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ∧
      (∀ θ ω, ω ∈ E₃ θ → ∀ hSel, IsEmpTikhonovMinimizer μX ω α (gHat θ) (ℋ_fn θ) 0 hSel →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ) hSel (hRef θ)) := by
  let Pn := Measure.pi fun _ : Fin n ↦ PXYZ
  let φX : 𝒳 × ℝ × 𝒵 → 𝒳 := Prod.fst; let φZ : 𝒳 × ℝ × 𝒵 → 𝒵 := fun p ↦ p.2.2
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hmpX : MeasurePreserving φX PXYZ (marginalXMeasure μX PZ g₀) :=
    ⟨measurable_fst, map_projX_eq_ms μX PZ PXYZ hjoint⟩
  have hmpZ : MeasurePreserving φZ PXYZ PZ :=
    ⟨measurable_snd.comp measurable_snd, map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint⟩
  have hZ_m0 := measurableSet_joint_condExp_lipschitz_good μX PXYZ gHat hgHat_meas hgHat_dens
    ℋ_fn cand hRef hcand_mem hcand_dense hcand_meas href_mem href_meas hH_meas
    (by positivity) hH_bdd (ℓ := fun p u ↦ (clipMS C_Y p.2.1 - clipMS C_H u) ^ 2)
    measurable_stageThreeZ_loss (stageThreeGoodZ_lip hCY hCH) (δ := δ_val)
    (c := 32 * (2 * (C_Y + C_H))) (n := n)
  have hZ_m : MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ stageThreeGoodZ μX PXYZ (gHat p.1) (ℋ_fn p.1) C_Y C_H δ_val (hRef p.1) } := by
    simpa only [stageThreeGoodZ, mem_ofPred_eq] using hZ_m0
  have hX_m0 := measurableSet_joint_x_lipschitz_good PXYZ n ℋ_fn cand hRef hcand_mem hcand_dense
    hcand_meas href_mem href_meas hH_meas (by positivity) hH_bdd
    (ℓ := fun _ u ↦ (clipMS C_H u) ^ 2) measurable_stageThreeX_loss (stageThreeGoodX_lip hCH)
    (δ := δ_val) (c := 32 * (2 * C_H))
  have hX_m : MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ stageThreeGoodX PXYZ (ℋ_fn p.1) C_H δ_val (hRef p.1) } := by
    simpa only [stageThreeGoodX, mem_ofPred_eq] using hX_m0
  have hY_m : MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | ∀ i : Fin n, |(p.2 i).2.1| ≤ C_Y } := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_snd)))
      measurable_const
  have hE_eq : { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ stageThreeGoodEvent μX PXYZ (gHat p.1) (ℋ_fn p.1) C_Y C_H δ_val (hRef p.1) } =
      { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | ∀ i : Fin n, |(p.2 i).2.1| ≤ C_Y } ∩
      ({ p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
        p.2 ∈ stageThreeGoodZ μX PXYZ (gHat p.1) (ℋ_fn p.1) C_Y C_H δ_val (hRef p.1) } ∩
        { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
          p.2 ∈ stageThreeGoodX PXYZ (ℋ_fn p.1) C_H δ_val (hRef p.1) }) := by
    ext ⟨θ, ω⟩; simp only [stageThreeGoodEvent, mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun θ ↦ stageThreeGoodEvent μX PXYZ (gHat θ) (ℋ_fn θ) C_Y C_H δ_val (hRef θ),
    hE_eq ▸ hY_m.inter (hZ_m.inter hX_m), fun θ ↦ ?_, fun θ ω hω hSel hmin ↦ ?_⟩
  · have hsep_θ : HasCountablePointwiseDense (ℋ_fn θ) :=
      ⟨Set.range (cand θ), by rintro _ ⟨i, rfl⟩; exact hcand_mem θ i, Set.countable_range _,
        fun h hh ↦ let ⟨u, hu⟩ := hcand_dense θ h hh; ⟨fun k ↦ cand θ (u k),
          fun k ↦ Set.mem_range_self _, hu⟩⟩
    have hT_sep := hasCountablePointwiseDense_condExpFn_ms μX (hgHat_dens θ) hsep_θ (hH_meas θ)
      (hH_bdd θ)
    have hT_m : ∀ f ∈ condExpFn μX (gHat θ) '' ℋ_fn θ, Measurable f := by
      rintro _ ⟨h, hh, rfl⟩; exact measurable_condExpFn μX (hgHat_dens θ) (hH_meas θ h hh)
    have hT_b : ∀ f ∈ condExpFn μX (gHat θ) '' ℋ_fn θ, ∀ z, |f z| ≤ C_H := by
      rintro _ ⟨h, hh, rfl⟩ z; exact abs_condExpFn_le μX (hgHat_dens θ) (hH_meas θ h hh)
        (hH_bdd θ h hh) z
    have hGZ_m : MeasurableSet
        (stageThreeGoodZ μX PXYZ (gHat θ) (ℋ_fn θ) C_Y C_H δ_val (hRef θ) (n := n)) :=
      hZ_m.preimage ((measurable_const (a := θ)).prodMk measurable_id)
    have hGX_m : MeasurableSet (stageThreeGoodX PXYZ (ℋ_fn θ) C_H δ_val (hRef θ) (n := n)) :=
      hX_m.preimage ((measurable_const (a := θ)).prodMk measurable_id)
    have hconc_Z := measureReal_iSup_lipschitz_localized_le PXYZ hn
      (hasCountablePointwiseDense_comp φZ hT_sep)
      (by rintro _ ⟨f, hf, rfl⟩; exact (hT_m f hf).comp hmpZ.measurable)
      hCH (by rintro _ ⟨f, hf, rfl⟩ p; exact hT_b f hf (φZ p))
      (mem_image_of_mem _ (mem_image_of_mem _ (href_mem θ)))
      (ℓ := fun p u ↦ (clipMS C_Y p.2.1 - clipMS C_H u) ^ 2)
      (fun _ ↦ measurable_stageThreeZ_loss.comp (measurable_id.prodMk measurable_const))
      (by positivity : 0 < 2 * (C_Y + C_H)) (stageThreeGoodZ_lip hCY hCH)
      (isCriticalRadius_comp_mp PXYZ PZ hmpZ hT_sep hT_m hT_b (hcrit_Z θ)) hnδ
    have hconc_X := measureReal_iSup_lipschitz_localized_le PXYZ hn
      (hasCountablePointwiseDense_comp φX hsep_θ)
      (by rintro _ ⟨h, hh, rfl⟩; exact (hH_meas θ h hh).comp hmpX.measurable)
      hCH (by rintro _ ⟨h, hh, rfl⟩ p; exact hH_bdd θ h hh (φX p))
      (mem_image_of_mem _ (href_mem θ)) (ℓ := fun _ u ↦ (clipMS C_H u) ^ 2)
      (fun _ ↦ measurable_stageThreeX_loss.comp (measurable_id.prodMk measurable_const))
      (by positivity : 0 < 2 * C_H) (stageThreeGoodX_lip hCH)
      (isCriticalRadius_comp_mp PXYZ (marginalXMeasure μX PZ g₀) hmpX hsep_θ (hH_meas θ)
        (hH_bdd θ) (hcrit_X θ)) hnδ
    have hBadY_zero : Pn.real { ω : Fin n → 𝒳 × ℝ × 𝒵 | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y }ᶜ = 0 := by
      have hnull : Pn { ω : Fin n → 𝒳 × ℝ × 𝒵 | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y }ᶜ = 0 :=
        ae_iff.mp <| ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
          ((measurePreserving_eval (fun _ : Fin n ↦ PXYZ) i).map_eq.symm ▸ hY_bdd)
      simp [measureReal_def, hnull]
    have hexp_eq : -(1 / 40 : ℝ) * (n : ℝ) * δ_val ^ 2 / (1 + C_H) =
        -((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))) := by
      field_simp [(by positivity : (0 : ℝ) < 1 + C_H).ne']
    have hZ_c : Pn.real (stageThreeGoodZ μX PXYZ (gHat θ) (ℋ_fn θ) C_Y C_H δ_val
        (hRef θ))ᶜ ≤ 2 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) := by
      rw [probReal_compl_eq_one_sub hGZ_m]; exact sub_le_comm.mp (by
        simpa only [stageThreeGoodZ, Set.image_image, hexp_eq, φZ, Function.comp_def] using hconc_Z)
    have hX_c : Pn.real (stageThreeGoodX PXYZ (ℋ_fn θ) C_H δ_val (hRef θ))ᶜ ≤
        2 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))) := by
      rw [probReal_compl_eq_one_sub hGX_m]; exact sub_le_comm.mp (by
        simpa only [stageThreeGoodX, hexp_eq, φX, Function.comp_def] using hconc_X)
    have hU := measureReal_union_le (μ := Pn)
      (stageThreeGoodZ μX PXYZ (gHat θ) (ℋ_fn θ) C_Y C_H δ_val (hRef θ))ᶜ
      (stageThreeGoodX PXYZ (ℋ_fn θ) C_H δ_val (hRef θ))ᶜ
    simp only [stageThreeGoodEvent, compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  · rcases hω with ⟨hωY, hωZ, hωX⟩; have hhH := hmin.1
    have hdet := popTikhonovRisk_sub_le_emp_add_operator_err μX PZ hg₀ (hgHat_dens θ) PXYZ
      hmpZ.map_eq hY_bdd hα ω (hH_meas θ hSel hhH) (hH_meas θ (hRef θ) (href_mem θ))
      (hH_bdd θ hSel hhH) (hH_bdd θ (hRef θ) (href_mem θ))
    have hemp : empTikhonovRisk μX ω α (gHat θ) 0 hSel -
        empTikhonovRisk μX ω α (gHat θ) 0 (hRef θ) ≤ 0 :=
      sub_nonpos.mpr (hmin.2 (hRef θ) (href_mem θ))
    have hZb := hωZ _ ⟨hSel, hhH, rfl⟩; have hXb := hωX _ ⟨hSel, hhH, rfl⟩
    have hZ_pt : ∀ p : 𝒳 × ℝ × 𝒵, |p.2.1| ≤ C_Y →
        (clipMS C_Y p.2.1 - clipMS C_H (condExpFn μX (gHat θ) hSel p.2.2)) ^ 2 -
          (clipMS C_Y p.2.1 - clipMS C_H (condExpFn μX (gHat θ) (hRef θ) p.2.2)) ^ 2 =
          (p.2.1 - condExpFn μX (gHat θ) hSel p.2.2) ^ 2 -
            (p.2.1 - condExpFn μX (gHat θ) (hRef θ) p.2.2) ^ 2 := fun p hp ↦ by
      rw [clipMS_eq_self hp,
        clipMS_eq_self (abs_condExpFn_le μX (hgHat_dens θ) (hH_meas θ hSel hhH)
          (hH_bdd θ hSel hhH) _),
        clipMS_eq_self (abs_condExpFn_le μX (hgHat_dens θ) (hH_meas θ (hRef θ) (href_mem θ))
          (hH_bdd θ (hRef θ) (href_mem θ)) _)]
    have hZ_emp : empiricalExpectation ω (fun x ↦
          (clipMS C_Y x.2.1 - clipMS C_H (condExpFn μX (gHat θ) hSel x.2.2)) ^ 2 -
            (clipMS C_Y x.2.1 - clipMS C_H (condExpFn μX (gHat θ) (hRef θ) x.2.2)) ^ 2) =
        empiricalExpectation ω (fun p ↦ (p.2.1 - condExpFn μX (gHat θ) hSel p.2.2) ^ 2 -
          (p.2.1 - condExpFn μX (gHat θ) (hRef θ) p.2.2) ^ 2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hZ_pt (ω i) (hωY i)
    have hZ_int := integral_congr_ae (hY_bdd.mono fun p hp ↦ hZ_pt p hp)
    have hZ_l2 : l2Norm PXYZ ((fun p : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX (gHat θ) hSel p.2.2) -
          fun x ↦ condExpFn μX (gHat θ) (hRef θ) x.2.2) =
        l2Norm PZ (condExpFn μX (gHat θ) (fun x ↦ hSel x - hRef θ x)) := by
      rw [show ((fun p : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX (gHat θ) hSel p.2.2) -
            fun x ↦ condExpFn μX (gHat θ) (hRef θ) x.2.2) =
          (condExpFn μX (gHat θ) (fun x ↦ hSel x - hRef θ x)) ∘ φZ from funext fun p ↦
            (condExpFn_sub μX (hgHat_dens θ) (hH_meas θ hSel hhH)
              (hH_meas θ (hRef θ) (href_mem θ)) (hH_bdd θ hSel hhH)
              (hH_bdd θ (hRef θ) (href_mem θ)) p.2.2).symm]
      exact l2Norm_comp_mp hmpZ (measurable_condExpFn μX (hgHat_dens θ)
        ((hH_meas θ hSel hhH).sub (hH_meas θ (hRef θ) (href_mem θ))))
    have hX_fn : (fun p : 𝒳 × ℝ × 𝒵 ↦ (clipMS C_H (hSel p.1)) ^ 2 -
          (clipMS C_H (hRef θ p.1)) ^ 2) =
        fun p ↦ (hSel p.1) ^ 2 - (hRef θ p.1) ^ 2 := funext fun p ↦ by
      rw [clipMS_eq_self (hH_bdd θ hSel hhH p.1),
        clipMS_eq_self (hH_bdd θ (hRef θ) (href_mem θ) p.1)]
    have hX_l2 : l2Norm PXYZ ((fun p : 𝒳 × ℝ × 𝒵 ↦ hSel p.1) - fun x ↦ hRef θ x.1) =
        l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hSel x - hRef θ x) :=
      l2Norm_comp_mp hmpX ((hH_meas θ hSel hhH).sub (hH_meas θ (hRef θ) (href_mem θ)))
    rw [hZ_emp, hZ_int, hZ_l2] at hZb; rw [hX_fn, hX_l2] at hXb
    have := mul_le_mul_of_nonneg_left hXb hα; rw [stageTwoExcessPred_iff]
    linarith [show 32 * (2 * (C_Y + C_H)) = 64 * (C_Y + C_H) by ring,
      show α * (32 * (2 * C_H) *
          (δ_val * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hSel x - hRef θ x) + δ_val ^ 2)) =
        64 * C_H * α *
          (δ_val * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hSel x - hRef θ x) + δ_val ^ 2)
        by ring]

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
    (α : ℝ) (g₀ : 𝒳 → 𝒵 → ℝ) {M : ℕ} (hM : 0 < M) (hCand : Fin M → 𝒳 → ℝ) : Fin M :=
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let m := Finset.univ.inf' Finset.univ_nonempty
    fun j : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand j)
  (Finset.univ.filter fun j : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand j) = m).min' (by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand j)) Finset.univ_nonempty
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
      le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hj₀ k (Finset.mem_univ k))
        (Finset.inf'_le _ (Finset.mem_univ j₀))⟩⟩)

private lemma oracleCandidateIdx_spec (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (α : ℝ) (g₀ : 𝒳 → 𝒵 → ℝ) {M : ℕ} (hM : 0 < M) (hCand : Fin M → 𝒳 → ℝ) (j : Fin M) :
    popTikhonovRisk μX PXYZ α g₀ 0 (hCand (oracleCandidateIdx μX PXYZ α g₀ hM hCand)) ≤
      popTikhonovRisk μX PXYZ α g₀ 0 (hCand j) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦
    popTikhonovRisk μX PXYZ α g₀ 0 (hCand k) =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin M ↦
        popTikhonovRisk μX PXYZ α g₀ 0 (hCand k)) (by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin M ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand k)) Finset.univ_nonempty
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
      le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hj₀ k (Finset.mem_univ k))
        (Finset.inf'_le _ (Finset.mem_univ j₀))⟩⟩)
  change popTikhonovRisk μX PXYZ α g₀ 0 (hCand (Finset.min' _ _)) ≤ _
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.inf'_le _ (Finset.mem_univ j)

private lemma measurable_oracleCandidate_eval {Θ : Type*} [MeasurableSpace Θ]
    (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsFiniteMeasure μX] [IsProbabilityMeasure PXYZ]
    (α : ℝ) {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {M : ℕ} (hM : 0 < M)
    (hCand : Θ → Fin M → 𝒳 → ℝ) (hm : ∀ j, Measurable (fun q : Θ × 𝒳 ↦ hCand q.1 j q.2)) :
    Measurable (fun q : Θ × 𝒳 ↦
      hCand q.1 (oracleCandidateIdx μX PXYZ α g₀ hM (hCand q.1)) q.2) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let r : Fin M → Θ → ℝ := fun j θ ↦ popTikhonovRisk μX PXYZ α g₀ 0 (hCand θ j)
  have hr_m : ∀ j, Measurable (r j) := fun j ↦ by
    have hce := measurable_condExpFn_prod μX (g := fun _ ↦ g₀)
      (hg₀.measurable.comp measurable_snd) (h := fun θ ↦ hCand θ j) (hm j)
    have hint : Measurable (fun q : Θ × (𝒳 × ℝ × 𝒵) ↦
        (q.2.2.1 - condExpFn μX g₀ (hCand q.1 j) q.2.2.2) ^ 2 +
          α * (hCand q.1 j q.2.1 - 0) ^ 2) :=
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
        (hce.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp
          measurable_snd))))).pow_const 2).add (measurable_const.mul
        ((((hm j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
          measurable_const).pow_const 2))
    simpa only [r, popTikhonovRisk_def, Pi.zero_apply] using
      hint.stronglyMeasurable.integral_prod_right'.measurable
  let m : Θ → ℝ := fun θ ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ r j θ)
  have hm_m : Measurable m := measurable_of_Ici fun c ↦ by
    have heq : m ⁻¹' Set.Ici c = ⋂ j : Fin M, { θ | c ≤ r j θ } := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, mem_ofPred_eq, m]
      exact ⟨fun h j ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ j)),
        fun h ↦ Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ h j⟩
    rw [heq]; exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (hr_m j)
  have hidx_eq : ∀ (θ : Θ) (j : Fin M),
      oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ) = j ↔
        r j θ = m θ ∧ ∀ k : Fin M, k < j → r k θ ≠ m θ := fun θ j ↦ by
    dsimp only [oracleCandidateIdx, r, m]
    constructor
    · intro h
      have hmem := h ▸ Finset.min'_mem (Finset.univ.filter fun k : Fin M ↦ r k θ = m θ) _
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k hkj hk ↦ ?_⟩
      have hk_mem : k ∈ Finset.univ.filter fun i : Fin M ↦ r i θ = m θ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      exact (lt_irrefl k (hkj.trans_le (h ▸ Finset.min'_le _ k hk_mem))).elim
    · rintro ⟨hj, hlt⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) ?_
      refine Finset.le_min' _ _ _ fun k hk ↦ ?_
      by_contra! hkj; exact hlt k hkj (Finset.mem_filter.mp hk).2
  have hidx_m : ∀ j : Fin M, MeasurableSet { θ : Θ |
      oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ) = j } := fun j ↦ by
    have heq : { θ : Θ | oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ) = j } =
        { θ : Θ | r j θ = m θ } ∩ ⋂ k : Fin M, ⋂ (_ : k < j), { θ | r k θ = m θ }ᶜ := by
      ext θ; simp only [mem_ofPred_eq, hidx_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    rw [heq]
    exact (measurableSet_eq_fun (hr_m j) hm_m).inter (MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun (hr_m k) hm_m).compl)
  rw [show (fun q : Θ × 𝒳 ↦ hCand q.1 (oracleCandidateIdx μX PXYZ α g₀ hM (hCand q.1)) q.2) =
      fun q : Θ × 𝒳 ↦ ∑ j : Fin M,
        if oracleCandidateIdx μX PXYZ α g₀ hM (hCand q.1) = j then hCand q.1 j q.2 else 0 by
    ext q; simp]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite ((hidx_m j).preimage measurable_fst) (hm j) measurable_const

/-- Three-sample product probability measure `(P_{XZ}^n) ⊗ ((P_{XYZ}^n) ⊗ (P_{XYZ}^n))` for
independent density estimation (`ω₁`), candidate training (`ω₂`), and validation (`ω₃`). -/
abbrev threeSampleMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (n : ℕ) :
    Measure ((Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵))) :=
  (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
    ((Measure.pi fun _ : Fin n ↦ PXYZ).prod (Measure.pi fun _ : Fin n ↦ PXYZ))

private lemma measureReal_three_prod_subset_bounds {Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (P₃ : Measure Ω₃)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃]
    {E₁ : Set Ω₁} {E₂ : Ω₁ → Set Ω₂} {E₃ : (Ω₁ × Ω₂) → Set Ω₃}
    {G : Set (Ω₁ × Ω₂ × Ω₃)} {p₁ p₂ p₃ : ℝ}
    (hE₁_m : MeasurableSet E₁) (hE₁ : P₁.real E₁ᶜ ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hE₂_m : MeasurableSet { p : Ω₁ × Ω₂ | p.2 ∈ E₂ p.1 })
    (hE₂ : ∀ ω₁ ∈ E₁, P₂.real (E₂ ω₁)ᶜ ≤ p₂)
    (hE₃_m : MeasurableSet { p : (Ω₁ × Ω₂) × Ω₃ | p.2 ∈ E₃ p.1 })
    (hE₃ : ∀ ω₁ ∈ E₁, ∀ ω₂ ∈ E₂ ω₁, P₃.real (E₃ (ω₁, ω₂))ᶜ ≤ p₃)
    (hsub : { p : Ω₁ × Ω₂ × Ω₃ | p.1 ∈ E₁ ∧ p.2.1 ∈ E₂ p.1 ∧ p.2.2 ∈ E₃ (p.1, p.2.1) } ⊆ G) :
    1 - (p₁ + p₂ + p₃) ≤ (P₁.prod (P₂.prod P₃)).real G ∧
      (P₁.prod (P₂.prod P₃)).real Gᶜ ≤ p₁ + p₂ + p₃ := by
  let E₂₃ : Ω₁ → Set (Ω₂ × Ω₃) := fun ω₁ ↦ { q : Ω₂ × Ω₃ | q.1 ∈ E₂ ω₁ ∧ q.2 ∈ E₃ (ω₁, q.1) }
  have hE₂₃_m : MeasurableSet { p : Ω₁ × Ω₂ × Ω₃ | p.2 ∈ E₂₃ p.1 } := by
    have heq : { p : Ω₁ × Ω₂ × Ω₃ | p.2 ∈ E₂₃ p.1 } =
        ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ (p.1, p.2.1)) ⁻¹' { q : Ω₁ × Ω₂ | q.2 ∈ E₂ q.1 }) ∩
        ((fun p : Ω₁ × Ω₂ × Ω₃ ↦ ((p.1, p.2.1), p.2.2)) ⁻¹'
          { r : (Ω₁ × Ω₂) × Ω₃ | r.2 ∈ E₃ r.1 }) := by
      ext ⟨ω₁, ω₂, ω₃⟩; simp [E₂₃]
    rw [heq]
    exact (hE₂_m.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hE₃_m.preimage ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hE₂₃_c : ∀ ω₁ ∈ E₁, (P₂.prod P₃).real (E₂₃ ω₁)ᶜ ≤ p₂ + p₃ := fun ω₁ hω₁ ↦
    (measureReal_prod_good_event_compl_le P₂ P₃
      (hE₂_m.preimage ((measurable_const (a := ω₁)).prodMk measurable_id))
      (hE₂ ω₁ hω₁) hp₃
      (hE₃_m.preimage (((measurable_const (a := ω₁)).prodMk measurable_fst).prodMk measurable_snd))
      fun ω₂ hω₂ ↦ hE₃ ω₁ hω₁ ω₂ hω₂).2
  simpa only [add_assoc] using measureReal_prod_subset_bounds P₁ (P₂.prod P₃) hE₁_m hE₁
    (add_nonneg hp₂ hp₃) hE₂₃_m hE₂₃_c hsub

section StageThreeCommon

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]

private lemma stageThreeBest_joint_good_subset {Θ : Type*} [MeasurableSpace Θ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (gHat : Θ → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_dens : ∀ θ, IsCondDensity μX (gHat θ)) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hCand : Θ → Fin M → 𝒳 → ℝ)
    (hhCand_meas : ∀ j, Measurable (fun q : Θ × 𝒳 ↦ hCand q.1 j q.2))
    (hb_cand : ∀ θ j x, |hCand θ j x| ≤ C_H) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    ∃ E₃ : Θ → Set (Fin n → 𝒳 × ℝ × 𝒵),
      MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 } ∧
      (∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ∧
      (∀ θ ω, ω ∈ E₃ θ → ∀ hSel,
        IsEmpTikhonovMinimizer μX ω α (gHat θ) (bestERMClass (hCand θ)) 0 hSel →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ) hSel
          (hCand θ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ)))) :=
  stageThree_joint_good_core μX PZ hg₀ gHat hgHat_meas hgHat_dens PXYZ hjoint hCY hCH hα hY_bdd hn
    (fun θ ↦ bestERMClass (hCand θ)) hCand
    (fun θ ↦ hCand θ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ)))
    (fun _ j ↦ mem_bestERMClass_iff.mpr ⟨j, rfl⟩)
    (fun _ _ hh ↦ let ⟨j, hj⟩ := mem_bestERMClass_iff.mp hh
      ⟨fun _ ↦ j, fun _ ↦ hj ▸ tendsto_const_nhds⟩)
    hhCand_meas (fun _ ↦ mem_bestERMClass_iff.mpr ⟨_, rfl⟩)
    (measurable_oracleCandidate_eval μX PXYZ α hg₀ hM hCand hhCand_meas)
    (fun θ _ hh ↦ let ⟨j, hj⟩ := mem_bestERMClass_iff.mp hh
      hj ▸ (hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id))
    (fun θ _ hh x ↦ let ⟨j, hj⟩ := mem_bestERMClass_iff.mp hh; hj ▸ hb_cand θ j x)
    (fun θ ↦ bestERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM
      (fun j ↦ (hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id))
      hCH (hb_cand θ) hδ_val)
    (fun θ ↦ bestERMClass_condExpFn_isCriticalRadius_of_le μX PZ (hgHat_dens θ) hn hM
      (fun j ↦ (hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id))
      hCH (hb_cand θ) hδ_val)
    hnδ_val

private lemma stageThreeConvex_joint_good_subset {Θ : Type*} [MeasurableSpace Θ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (gHat : Θ → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_dens : ∀ θ, IsCondDensity μX (gHat θ)) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 ≤ α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hCand : Θ → Fin M → 𝒳 → ℝ)
    (hhCand_meas : ∀ j, Measurable (fun q : Θ × 𝒳 ↦ hCand q.1 j q.2))
    (hb_cand : ∀ θ j x, |hCand θ j x| ≤ C_H) {δ_val : ℝ}
    (hδ_val : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val)
    (hnδ_val : 2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2) :
    ∃ E₃ : Θ → Set (Fin n → 𝒳 × ℝ × 𝒵),
      MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 } ∧
      (∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
        4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))) ∧
      (∀ θ ω, ω ∈ E₃ θ → ∀ hSel,
        IsEmpTikhonovMinimizer μX ω α (gHat θ) (convexERMClass (hCand θ)) 0 hSel →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ) hSel
          (hCand θ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ)))) := by
  let ι := Σ N : ℕ, { q : Fin M → ℕ // ∑ j : Fin M, q j = N + 1 }
  let cand : Θ → ι → 𝒳 → ℝ := fun θ i x ↦
    ((i.1 : ℝ) + 1)⁻¹ * ∑ j : Fin M, (i.2.1 j : ℝ) * hCand θ j x
  have hcand_mem : ∀ θ (i : ι), cand θ i ∈ convexERMClass (hCand θ) := fun θ i ↦ by
    refine mem_convexERMClass_iff.mpr ⟨fun j ↦ (i.2.1 j : ℝ) / ((i.1 : ℝ) + 1),
      ⟨fun j ↦ by positivity, ?_⟩, funext fun x ↦ ?_⟩
    · rw [← Finset.sum_div, ← Nat.cast_sum, i.2.2, Nat.cast_add, Nat.cast_one,
        div_self (by positivity)]
    · simp only [convexComboFn_apply, cand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcand_dense : ∀ θ, ∀ h ∈ convexERMClass (hCand θ),
      ∃ u : ℕ → ι, ∀ x, Tendsto (fun k ↦ cand θ (u k) x) atTop (𝓝 (h x)) := by
    intro θ h hh; obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := mem_convexERMClass_iff.mp hh
    let j₀ : Fin M := ⟨0, hM⟩
    let q : ℕ → Fin M → ℕ := fun k j ↦
      if j = j₀ then (k + 1) - ∑ i ∈ Finset.univ.erase j₀, Nat.floor (((k : ℝ) + 1) * w i)
      else Nat.floor (((k : ℝ) + 1) * w j)
    have hsum_erase_le : ∀ k : ℕ,
        ∑ i ∈ Finset.univ.erase j₀, Nat.floor (((k : ℝ) + 1) * w i) ≤ k + 1 := fun k ↦ by
      have hr : (∑ i ∈ Finset.univ.erase j₀, (Nat.floor (((k : ℝ) + 1) * w i) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (by positivity) (hw0 i))).trans <| by
          rw [← Finset.mul_sum]; calc
            ((k : ℝ) + 1) * ∑ i ∈ Finset.univ.erase j₀, w i ≤
                ((k : ℝ) + 1) * ∑ i : Fin M, w i :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hw0 _)
                (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) := by rw [hw1, mul_one]; push_cast; ring
      exact_mod_cast (by simpa only [Nat.cast_sum] using hr :
        ((∑ i ∈ Finset.univ.erase j₀, Nat.floor (((k : ℝ) + 1) * w i) : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ))
    have hq_sum : ∀ k : ℕ, ∑ j : Fin M, q k j = k + 1 := fun k ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have he : ∑ i ∈ Finset.univ.erase j₀, q k i =
          ∑ i ∈ Finset.univ.erase j₀, Nat.floor (((k : ℝ) + 1) * w i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [q, Finset.ne_of_mem_erase hi]
      rw [he]; simp only [q, ↓reduceIte]; exact Nat.sub_add_cancel (hsum_erase_le k)
    refine ⟨fun k ↦ ⟨k, ⟨q k, hq_sum k⟩⟩, fun x ↦ ?_⟩
    have hfl_tend : ∀ j : Fin M, j ≠ j₀ → Tendsto (fun k : ℕ ↦
        (Nat.floor (((k : ℝ) + 1) * w j) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (w j)) := fun j _ ↦ by
      have hbd : ∀ k : ℕ, ‖(Nat.floor (((k : ℝ) + 1) * w j) : ℝ) / ((k : ℝ) + 1) - w j‖ ≤
          1 / ((k : ℝ) + 1) := fun k ↦ by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 := Nat.floor_le (mul_nonneg hk.le (hw0 j))
        have h2 := Nat.lt_floor_add_one (((k : ℝ) + 1) * w j)
        rw [Real.norm_eq_abs, abs_le]; constructor
        · have hd := div_le_div_of_nonneg_right
            (by linarith : ((k : ℝ) + 1) * w j - 1 ≤ (Nat.floor (((k : ℝ) + 1) * w j) : ℝ))
            hk.le
          rw [sub_div, mul_div_cancel_left₀ _ hk.ne'] at hd; linarith
        · have hd := div_le_div_of_nonneg_right
            (by linarith : (Nat.floor (((k : ℝ) + 1) * w j) : ℝ) ≤ ((k : ℝ) + 1) * w j + 1)
            hk.le
          rw [add_div, mul_div_cancel_left₀ _ hk.ne'] at hd; linarith
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hwt : ∀ j : Fin M, Tendsto (fun k : ℕ ↦ (q k j : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (w j)) :=
      fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          have hrem : ∀ k : ℕ, (q k j₀ : ℝ) / ((k : ℝ) + 1) =
              1 - ∑ i ∈ Finset.univ.erase j₀,
                (Nat.floor (((k : ℝ) + 1) * w i) : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
            have hle := hsum_erase_le k
            have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
            simp only [q, ↓reduceIte, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
              sub_div, div_self hk, Finset.sum_div]
          have hw_eq : 1 - ∑ i ∈ Finset.univ.erase j₀, w i = w j₀ := by
            linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)]
          simp_rw [hrem]
          exact hw_eq ▸ tendsto_const_nhds.sub (tendsto_finsetSum _ fun i hi ↦
            hfl_tend i (Finset.ne_of_mem_erase hi))
        · simpa only [q, hj, ↓reduceIte] using hfl_tend j hj
    have hcand_eq : ∀ k : ℕ, cand θ ⟨k, ⟨q k, hq_sum k⟩⟩ x =
        ∑ j : Fin M, ((q k j : ℝ) / ((k : ℝ) + 1)) * hCand θ j x := fun k ↦ by
      simp only [cand, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hcand_eq, convexComboFn_apply]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (hwt j).mul tendsto_const_nhds
  exact stageThree_joint_good_core μX PZ hg₀ gHat hgHat_meas hgHat_dens PXYZ hjoint hCY hCH hα
    hY_bdd hn (fun θ ↦ convexERMClass (hCand θ)) cand
    (fun θ ↦ hCand θ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ)))
    hcand_mem hcand_dense
    (fun i ↦ measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (hhCand_meas j)))
    (fun θ ↦ hCand_mem_convexERMClass (hCand θ) _)
    (measurable_oracleCandidate_eval μX PXYZ α hg₀ hM hCand hhCand_meas)
    (fun θ _ hh ↦ let ⟨w, _, hw⟩ := mem_convexERMClass_iff.mp hh
      hw ▸ Finset.measurable_sum Finset.univ fun j _ ↦
        ((hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id)).const_mul (w j))
    (fun θ _ hh x ↦ let ⟨w, hw, hw_eq⟩ := mem_convexERMClass_iff.mp hh
      hw_eq ▸ abs_convexComboFn_le (hb_cand θ) hw x)
    (fun θ ↦ convexERMClass_isCriticalRadius_of_le μX PZ hg₀ hn hM
      (fun j ↦ (hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id))
      hCH (hb_cand θ) hδ_val)
    (fun θ ↦ convexERMClass_condExpFn_isCriticalRadius_of_le μX PZ (hgHat_dens θ) hn hM
      (fun j ↦ (hhCand_meas j).comp ((measurable_const (a := θ)).prodMk measurable_id))
      hCH (hb_cand θ) hδ_val)
    hnδ_val

private lemma model_selection_three_stage_rate {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_Y C_H α p₁ δ_val : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {ℋ : Fin M → Set (𝒳 → ℝ)} {δ_H : Fin M → ℝ}
    (hsep_H : ∀ j, HasCountablePointwiseDense (ℋ j)) (hmeas_H : ∀ j, ∀ h ∈ ℋ j, Measurable h)
    (hbdd_H : ∀ j, ∀ h ∈ ℋ j, ∀ x, |h x| ≤ C_H) {hDagger : Fin M → 𝒳 → ℝ}
    (hhD_mem : ∀ j, hDagger j ∈ ℋ j)
    (hcrit_X : ∀ j, IsCriticalRadius (marginalXMeasure μX PZ g₀) n (ℋ j) (δ_H j))
    (hcrit_Z : ∀ j, ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ j) (δ_H j))
    (hnδ_H : ∀ j, 2 * Real.log (2 + C_H / δ_H j) ≤ (n : ℝ) * (δ_H j) ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mem : ∀ ω₁, gHat ω₁ ∈ 𝒢) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g)
    (hCand : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Fin M → 𝒳 → ℝ)
    {E₁ : Set (Fin n → 𝒳 × 𝒵)} (hE₁_m : MeasurableSet E₁)
    (hE₁_c : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ p₁)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (E₃ : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) → Set (Fin n → 𝒳 × ℝ × 𝒵))
    (hE₃_m : MeasurableSet { p : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) ×
      (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 })
    (hE₃_c : ∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))))
    (hE₃_det : ∀ θ ω₃, ω₃ ∈ E₃ θ → ∀ hSel,
      IsEmpTikhonovMinimizer μX ω₃ α (gHat θ.1) (ℋ_val θ.1 θ.2) 0 hSel →
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ.1) hSel
        (hCand θ.1 θ.2 (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ.1 θ.2))))
    {B : Fin M → ℝ}
    (hdet : ∀ ω₁ ∈ E₁, ∀ ω₂,
      (∀ k : Fin M, ∀ hHat, IsEmpTikhonovMinimizer μX ω₂ α (gHat ω₁) (ℋ k) 0 hHat →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α (δ_H k) g₀ (gHat ω₁) hHat (hDagger k)) →
      ∀ (ω₃ : Fin n → 𝒳 × ℝ × 𝒵),
      (∀ hSel, IsEmpTikhonovMinimizer μX ω₃ α (gHat ω₁) (ℋ_val ω₁ ω₂) 0 hSel →
        stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat ω₁) hSel
          (hCand ω₁ ω₂ (oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)))) →
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
      IsEmpTikhonovMinimizer μX ω₃ α (gHat ω₁) (ℋ_val ω₁ ω₂) 0 hSel →
      ∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel -
        leastNormNPIV μX PZ g₀ hg₀ PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤ B j) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let tail := p₁ + (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel -
          leastNormNPIV μX PZ g₀ hg₀ PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤ B j) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel -
          leastNormNPIV μX PZ g₀ hg₀ PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty B }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hE₂_all := fun j : Fin M ↦ stageTwo_joint_good_subset μX PZ hg₀ gHat hgHat_meas
    (fun ω₁ ↦ h𝒢 _ (hgHat_mem ω₁)) PXYZ hjoint hCY hCH hα.le hY_bdd hn (hsep_H j)
    (hmeas_H j) (hbdd_H j) (hhD_mem j) (hcrit_X j) (fun ω₁ ↦ hcrit_Z j _ (hgHat_mem ω₁))
    (hnδ_H j)
  let E₂_j : Fin M → (Fin n → 𝒳 × 𝒵) → Set (Fin n → 𝒳 × ℝ × 𝒵) := fun j ↦ (hE₂_all j).choose
  let E₂ : (Fin n → 𝒳 × 𝒵) → Set (Fin n → 𝒳 × ℝ × 𝒵) := fun ω₁ ↦ ⋂ j : Fin M, E₂_j j ω₁
  have hE₂_m : MeasurableSet { p : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₂ p.1 } := by
    have heq : { p : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₂ p.1 } =
        ⋂ j : Fin M, { p : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₂_j j p.1 } := by
      ext p; simp [E₂]
    rw [heq]; exact MeasurableSet.iInter fun j ↦ (hE₂_all j).choose_spec.1
  have hE₂_c : ∀ ω₁ ∈ E₁, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₂ ω₁)ᶜ ≤
      ∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H)))) := fun ω₁ _ ↦ by
    have heq : (E₂ ω₁)ᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin M)), (E₂_j j ω₁)ᶜ := by
      ext ω₂; simp [E₂]
    rw [heq]
    exact (measureReal_biUnion_finset_le Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦ (hE₂_all j).choose_spec.2.1 ω₁)
  refine measureReal_three_prod_subset_bounds
    (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀)
    (Measure.pi fun _ : Fin n ↦ PXYZ) (Measure.pi fun _ : Fin n ↦ PXYZ)
    hE₁_m hE₁_c (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    hE₂_m hE₂_c hE₃_m (fun ω₁ _ ω₂ _ ↦ hE₃_c (ω₁, ω₂)) ?_
  rintro ⟨ω₁, ω₂, ω₃⟩ ⟨hω₁, hω₂, hω₃⟩ hSel hm_sel hb_sel hmin
  refine forall_le_and_inf_le fun j ↦
    hdet ω₁ hω₁ ω₂ (fun k hHat hk ↦ ?_)
      ω₃ (fun hS hSm ↦ hE₃_det (ω₁, ω₂) ω₃ hω₃ hS hSm) hSel hm_sel hb_sel hmin j
  rw [stageTwoExcessPred_iff]
  exact (hE₂_all k).choose_spec.2.2 ω₁ ω₂ (mem_iInter.mp hω₂ k) hHat hk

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
  (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
  (hCand : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Fin M → 𝒳 → ℝ)
  (hhCand_meas : ∀ j, Measurable (fun p : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) × 𝒳 ↦
    hCand p.1.1 p.1.2 j p.2))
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
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G
  hgHat_mle in
private lemma mle_rate_core (δ_val : ℝ) (hδv : 0 ≤ δ_val)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (E₃ : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) → Set (Fin n → 𝒳 × ℝ × 𝒵))
    (hE₃_m : MeasurableSet { p : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) ×
      (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 })
    (hE₃_c : ∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))))
    (hE₃_det : ∀ θ ω₃, ω₃ ∈ E₃ θ → ∀ hSel,
      IsEmpTikhonovMinimizer μX ω₃ α (gHat θ.1) (ℋ_val θ.1 θ.2) 0 hSel →
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ.1) hSel
        (hCand θ.1 θ.2 (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ.1 θ.2)))) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let B : Fin M → ℝ := fun j ↦ mleCandidateRate (mleSelectionConst C₀ C_G C_Y C_H ‖w₀‖)
      δ_G (δ_H j) δ_val ε_G α β (ε_H j)
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let tail := 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ B j) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty B }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro B h₀ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCG_nn := nonneg_of_condDensity_ub PZ hg₀ hg₀_ub
  let C_mle := (1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16
  have hCm_nn : 0 ≤ C_mle := by dsimp [C_mle]; positivity
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := mle_misspecified_good_subset μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub
    h𝒢 hgD_mem hgD_lb hεG hkl hsep_G hcrit_G hnδ_G
  refine model_selection_three_stage_rate μX PZ hg₀ PXYZ hjoint hCY hCH hY_bdd hex hα hn hM
    hsep_H hmeas_H hbdd_H hhD_mem hcrit_X hcrit_Z hnδ_H gHat hgHat_meas
    (fun ω₁ ↦ (hgHat_mle ω₁).1) (fun g hg ↦ (h𝒢 g hg).1) hCand hE₁_m hE₁_c
    ℋ_val E₃ hE₃_m hE₃_c hE₃_det
    fun ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin j ↦ ?_
  let jStar := oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)
  have hhell : condSqHellinger μX PZ g₀ (gHat ω₁) ≤
      (Real.sqrt (C_mle * (δ_G ^ 2 + ε_G))) ^ 2 :=
    (hE₁_sub hω₁ (gHat ω₁) (hgHat_mle ω₁)).trans_eq (Real.sq_sqrt (by positivity)).symm
  exact mle_rate_scale_step (by positivity) hCm_nn hα hεG hcrit_G.1.le (hcrit_X j).1.le hδv
    (model_selection_oracle_decomp_mle μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint
      hCY hCH hY_bdd hex hα hα1 hβ hsrc (h𝒢 _ (hgHat_mle ω₁).1).2 (by positivity) hδv
      (fun k ↦ (hcrit_X k).1.le) (fun k ↦ hmeas_H k _ (hhCand_min ω₁ ω₂ k).1)
      (fun k x ↦ hbdd_H k _ (hhCand_min ω₁ ω₂ k).1 x) (fun k ↦ hmeas_H k _ (hhD_mem k))
      (fun k x ↦ hbdd_H k _ (hhD_mem k) x) (hmeas_H jStar _ (hhCand_min ω₁ ω₂ jStar).1)
      (hbdd_H jStar _ (hhCand_min ω₁ ω₂ jStar).1) hm_sel hb_sel happrox
      (oracleCandidateIdx_spec μX PXYZ α g₀ hM (hCand ω₁ ω₂))
      (fun k ↦ hω₂ k _ (hhCand_min ω₁ ω₂ k)) (hω₃ hSel hmin) hC₀ hCG_nn hg₀_lb hhell j)

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_meas hhCand_min hC₀ hg₀_lb hgD_lb
  hεG hkl hnδ_G hgHat_mle in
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
    let tail := 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ jHat : Fin M, IsBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) jHat →
        let hm_sel := hmeas_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
        let hb_sel := hbdd_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro h₀ C_ms _ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨E₃, hE₃_m, hE₃_c, hE₃_det⟩ := stageThreeBest_joint_good_subset
    (Θ := (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) μX PZ hg₀
    (fun θ ↦ gHat θ.1) (hgHat_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (fun θ ↦ (h𝒢 _ (hgHat_mle θ.1).1).1) PXYZ hjoint hCY hCH hα.le hY_bdd
    hn hM (fun θ ↦ hCand θ.1 θ.2) hhCand_meas (fun θ j x ↦ hbdd_H j _ (hhCand_min θ.1 θ.2 j).1 x)
    hδ_val hnδ_val
  obtain ⟨hge, hle⟩ := mle_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex
    hα hα1 hβ hsrc hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z
    hnδ_H gHat hgHat_meas hCand hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ bestERMClass (hCand ω₁ ω₂)) E₃ hE₃_m hE₃_c hE₃_det
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (bestERMClass (hCand ω.1 ω.2.1)) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) } ⊆ G :=
    fun ω hω jHat hjHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hjHat)
  exact ⟨hge.trans (measureReal_mono hsub),
    (measureReal_mono (compl_subset_compl.mpr hsub)).trans hle⟩

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_meas hhCand_min hC₀ hg₀_lb hgD_lb
  hεG hkl hnδ_G hgHat_mle in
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
    let tail := 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (θHat : Fin M → ℝ) (hθHat : IsConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) θHat),
        let hSel := convexComboFn (hCand ω.1 ω.2.1) θHat
        let hm_sel : Measurable hSel := Finset.measurable_sum Finset.univ fun j _ ↦
          (hmeas_H j _ (hhCand_min ω.1 ω.2.1 j).1).const_mul (θHat j)
        let hb_sel : ∀ x, |hSel x| ≤ C_H := fun x ↦
          abs_convexComboFn_le (fun j y ↦ hbdd_H j _ (hhCand_min ω.1 ω.2.1 j).1 y) hθHat.1 x
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro h₀ C_ms _ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨E₃, hE₃_m, hE₃_c, hE₃_det⟩ := stageThreeConvex_joint_good_subset
    (Θ := (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) μX PZ hg₀
    (fun θ ↦ gHat θ.1) (hgHat_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (fun θ ↦ (h𝒢 _ (hgHat_mle θ.1).1).1) PXYZ hjoint hCY hCH hα.le hY_bdd
    hn hM (fun θ ↦ hCand θ.1 θ.2) hhCand_meas (fun θ j x ↦ hbdd_H j _ (hhCand_min θ.1 θ.2 j).1 x)
    hδ_val hnδ_val
  obtain ⟨hge, hle⟩ := mle_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex
    hα hα1 hβ hsrc hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z
    hnδ_H gHat hgHat_meas hCand hhCand_min hC₀ hg₀_lb hgD_lb hεG hkl hnδ_G hgHat_mle δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ convexERMClass (hCand ω₁ ω₂)) E₃ hE₃_m hE₃_c hE₃_det
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (convexERMClass (hCand ω.1 ω.2.1)) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            mleCandidateRate C_ms δ_G (δ_H j) δ_val ε_G α β (ε_H j) } ⊆ G :=
    fun ω hω θHat hθHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hθHat)
  exact ⟨hge.trans (measureReal_mono hsub),
    (measureReal_mono (compl_subset_compl.mpr hsub)).trans hle⟩

end MainMLERates

section MainChi2Rates

variable {γ : ℝ} (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_G)
  (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁))

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_min hmiss hγ0 hγ1 hcrit_sq
  hgHat_chi2 in
private lemma chi2_rate_core (δ_val : ℝ) (hδv : 0 ≤ δ_val)
    (ℋ_val : (Fin n → 𝒳 × 𝒵) → (Fin n → 𝒳 × ℝ × 𝒵) → Set (𝒳 → ℝ))
    (E₃ : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) → Set (Fin n → 𝒳 × ℝ × 𝒵))
    (hE₃_m : MeasurableSet { p : ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) ×
      (Fin n → 𝒳 × ℝ × 𝒵) | p.2 ∈ E₃ p.1 })
    (hE₃_c : ∀ θ, (Measure.pi fun _ : Fin n ↦ PXYZ).real (E₃ θ)ᶜ ≤
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H)))))
    (hE₃_det : ∀ θ ω₃, ω₃ ∈ E₃ θ → ∀ hSel,
      IsEmpTikhonovMinimizer μX ω₃ α (gHat θ.1) (ℋ_val θ.1 θ.2) 0 hSel →
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ (gHat θ.1) hSel
        (hCand θ.1 θ.2 (oracleCandidateIdx μX PXYZ α g₀ hM (hCand θ.1 θ.2))))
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
    let tail := 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (ℋ_val ω.1 ω.2.1) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ B j) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty B }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro B h₀ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCG_nn := nonneg_of_condDensity_ub PZ hg₀ hg₀_ub
  have hε_nn : 0 ≤ ε_G := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  let C_chi := μX.real univ * (54 + 5184 * C_G)
  have hCc_nn : 0 ≤ C_chi := by dsimp [C_chi]; positivity
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := chi2MLE_l1_sq_good_subset μX PZ hn hg₀ hg₀_ub h𝒢
    hgD_mem hmiss hsep_G hcrit_G hcrit_sq
  refine model_selection_three_stage_rate μX PZ hg₀ PXYZ hjoint hCY hCH hY_bdd hex hα hn hM
    hsep_H hmeas_H hbdd_H hhD_mem hcrit_X hcrit_Z hnδ_H gHat hgHat_meas
    (fun ω₁ ↦ (hgHat_chi2 ω₁).1) (fun g hg ↦ (h𝒢 g hg).1) hCand hE₁_m hE₁_c
    ℋ_val E₃ hE₃_m hE₃_c hE₃_det
    fun ω₁ hω₁ ω₂ hω₂ ω₃ hω₃ hSel hm_sel hb_sel hmin j ↦ ?_
  let jStar := oracleCandidateIdx μX PXYZ α g₀ hM (hCand ω₁ ω₂)
  have hl1 : condL1DensitySq μX PZ g₀ (gHat ω₁) ≤ (Real.sqrt (C_chi * (δ_G ^ 2 + ε_G))) ^ 2 :=
    (hE₁_sub hω₁ (gHat ω₁) (hgHat_chi2 ω₁)).trans_eq (Real.sq_sqrt (by positivity)).symm
  have hdec := model_selection_oracle_decomp_chi2 μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 PXYZ hjoint
    hCY hCH hY_bdd hex hα hα1 hβ hsrc (h𝒢 _ (hgHat_chi2 ω₁).1).2 (by positivity) hδv
    (fun k ↦ (hcrit_X k).1.le) (fun k ↦ hmeas_H k _ (hhCand_min ω₁ ω₂ k).1)
    (fun k x ↦ hbdd_H k _ (hhCand_min ω₁ ω₂ k).1 x) (fun k ↦ hmeas_H k _ (hhD_mem k))
    (fun k x ↦ hbdd_H k _ (hhD_mem k) x) (hmeas_H jStar _ (hhCand_min ω₁ ω₂ jStar).1)
    (hbdd_H jStar _ (hhCand_min ω₁ ω₂ jStar).1) hm_sel hb_sel happrox
    (oracleCandidateIdx_spec μX PXYZ α g₀ hM (hCand ω₁ ω₂))
    (fun k ↦ hω₂ k _ (hhCand_min ω₁ ω₂ k)) (hω₃ hSel hmin)
    hg₀_ub hγ0 hγ1 hl1 (hsm_tr ω₁ ω₂) (hsm_va ω₁ ω₂ hSel hmin.1) j
  let A₁ := 64 * (C_Y + 2 * C_H); let A₃ := 2 * C_H
  let B₀ := 2 * C_Y + 4 * C_H; let B₁ := 64 * (C_Y + C_H) + 2 * C_H
  have hsc := chi2_rate_scale_step (W := 1024 * (1 + ‖w₀‖ ^ 2))
    (A := A₁ ^ 2 + A₁ + A₃ ^ 2 + 1) (B₀ := B₀) (B₁ := B₁) (C_chi := C_chi)
    (β := β) (ε_H := ε_H j)
    (by positivity) (by dsimp [A₁, A₃]; positivity) (by dsimp [B₀]; positivity)
    (by dsimp [B₁]; positivity) hCc_nn hα hγ1 hε_nn hcrit_G.1.le (hcrit_X j).1.le hδv
    (hdec.trans_eq (by dsimp only [A₁, A₃, B₀, B₁]; congr 1; ring))
  refine hsc.trans_eq ?_; dsimp only [B, chi2CandidateRate, C_chi, A₁, A₃, B₀, B₁]
  congr 1; ring

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_meas hhCand_min hmiss hγ0 hγ1 hcrit_sq
  hgHat_chi2 in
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
    let tail := 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ jHat : Fin M, IsBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) jHat →
        let hm_sel := hmeas_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
        let hb_sel := hbdd_H jHat _ (hhCand_min ω.1 ω.2.1 jHat).1
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
            (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
              (ε_H j) }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro h₀ _ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨E₃, hE₃_m, hE₃_c, hE₃_det⟩ := stageThreeBest_joint_good_subset
    (Θ := (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) μX PZ hg₀
    (fun θ ↦ gHat θ.1) (hgHat_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (fun θ ↦ (h𝒢 _ (hgHat_chi2 θ.1).1).1) PXYZ hjoint hCY hCH hα.le hY_bdd
    hn hM (fun θ ↦ hCand θ.1 θ.2) hhCand_meas (fun θ j x ↦ hbdd_H j _ (hhCand_min θ.1 θ.2 j).1 x)
    hδ_val hnδ_val
  obtain ⟨hge, hle⟩ := chi2_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex
    hα hα1 hβ hsrc hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z
    hnδ_H gHat hgHat_meas hCand hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ bestERMClass (hCand ω₁ ω₂)) E₃ hE₃_m hE₃_c hE₃_det
    (fun ω₁ ω₂ k x ↦ hsm _ (mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1) _
      (mem_iUnion_of_mem k (hhD_mem k)) x)
    fun ω₁ ω₂ hSel hmem x ↦ hsm _
      (by obtain ⟨k, rfl⟩ := mem_bestERMClass_iff.mp hmem
          exact mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1)
      _ (mem_iUnion_of_mem _ (hhCand_min ω₁ ω₂ _).1) x
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (bestERMClass (hCand ω.1 ω.2.1)) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
            (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
              (ε_H j) } ⊆ G :=
    fun ω hω jHat hjHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isBestERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hjHat)
  exact ⟨hge.trans (measureReal_mono hsub),
    (measureReal_mono (compl_subset_compl.mpr hsub)).trans hle⟩

include hg₀_ub h𝒢 hgD_mem hCH hα hα1 hβ hsrc hn hsep_G hcrit_G hsep_H hmeas_H hbdd_H
  hhD_mem happrox hcrit_X hcrit_Z hnδ_H hgHat_meas hhCand_meas hhCand_min hmiss hγ0 hγ1 hcrit_sq
  hgHat_chi2 in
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
    let tail := 2 * Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_G ^ 2) +
      (∑ j : Fin M, 4 * Real.exp (-((n : ℝ) * (δ_H j) ^ 2 / (40 * (1 + C_H))))) +
      4 * Real.exp (-((n : ℝ) * δ_val ^ 2 / (40 * (1 + C_H))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (θHat : Fin M → ℝ) (hθHat : IsConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) θHat),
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
              (ε_H j) }
    1 - tail ≤ (threeSampleMeasure μX PZ g₀ PXYZ n).real G ∧
      (threeSampleMeasure μX PZ g₀ PXYZ n).real Gᶜ ≤ tail := by
  intro h₀ _ tail G
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hmem_hull : ∀ ω₁ ω₂ hSel, hSel ∈ convexERMClass (hCand ω₁ ω₂) →
      hSel ∈ convexHull ℝ (⋃ j : Fin M, ℋ j) := fun ω₁ ω₂ hSel hmem ↦ by
    rw [convexERMClass_eq_convexHull hM] at hmem
    refine convexHull_mono ?_ hmem
    rintro _ ⟨k, rfl⟩; exact mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1
  obtain ⟨E₃, hE₃_m, hE₃_c, hE₃_det⟩ := stageThreeConvex_joint_good_subset
    (Θ := (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) μX PZ hg₀
    (fun θ ↦ gHat θ.1) (hgHat_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (fun θ ↦ (h𝒢 _ (hgHat_chi2 θ.1).1).1) PXYZ hjoint hCY hCH hα.le hY_bdd
    hn hM (fun θ ↦ hCand θ.1 θ.2) hhCand_meas (fun θ j x ↦ hbdd_H j _ (hhCand_min θ.1 θ.2 j).1 x)
    hδ_val hnδ_val
  obtain ⟨hge, hle⟩ := chi2_rate_core μX PZ hg₀ PXYZ hjoint hg₀_ub h𝒢 hgD_mem hCY hCH hY_bdd hex
    hα hα1 hβ hsrc hn hM hsep_G hcrit_G hsep_H hmeas_H hbdd_H hhD_mem happrox hcrit_X hcrit_Z
    hnδ_H gHat hgHat_meas hCand hhCand_min hmiss hγ0 hγ1 hcrit_sq hgHat_chi2 δ_val
    ((by positivity : 0 ≤ 12 * max 1 C_H * Real.sqrt _).trans hδ_val)
    (fun ω₁ ω₂ ↦ convexERMClass (hCand ω₁ ω₂)) E₃ hE₃_m hE₃_c hE₃_det
    (fun ω₁ ω₂ k x ↦ hsm _ (subset_convexHull ℝ _ (mem_iUnion_of_mem k (hhCand_min ω₁ ω₂ k).1)) _
      (subset_convexHull ℝ _ (mem_iUnion_of_mem k (hhD_mem k))) x)
    fun ω₁ ω₂ hSel hmem x ↦ hsm _ (hmem_hull ω₁ ω₂ hSel hmem) _
      (subset_convexHull ℝ _ (mem_iUnion_of_mem _ (hhCand_min ω₁ ω₂ _).1)) x
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × ((Fin n → 𝒳 × ℝ × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) |
      ∀ (hSel : 𝒳 → ℝ) (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H),
        IsEmpTikhonovMinimizer μX ω.2.2 α (gHat ω.1) (convexERMClass (hCand ω.1 ω.2.1)) 0 hSel →
        (∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
            (ε_H j)) ∧
        ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
            chi2CandidateRate (μX.real univ) C_G C_Y C_H ‖w₀‖ δ_G (δ_H j) δ_val ε_G α β γ
              (ε_H j) } ⊆ G :=
    fun ω hω θHat hθHat ↦ hω _ _ _
      (isEmpTikhonovMinimizer_of_isConvexERM μX ω.2.2 α (gHat ω.1) (hCand ω.1 ω.2.1) hθHat)
  exact ⟨hge.trans (measureReal_mono hsub),
    (measureReal_mono (compl_subset_compl.mpr hsub)).trans hle⟩

end MainChi2Rates

end MainModelSelectionRates

end EndToEndModelSelection

end Papers.arxiv_2403_04236
