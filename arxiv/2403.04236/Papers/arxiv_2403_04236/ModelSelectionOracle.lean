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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Validation Classes and Deterministic Oracle Decompositions for RDIV Model Selection

Validation-stage candidate classes, automatic validation critical-radius estimates, and
deterministic excess-risk-to-oracle-rate bridges for Best-ERM and Convex-ERM model selection under
conditional MLE and conditional $\chi^2$-MLE, from Section 8, Appendix B.2, and Appendix E of
Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`). Three-sample high-probability
end-to-end model selection theorems appear in `Papers/arxiv_2403_04236/ModelSelection.lean`.

## Main declarations and source correspondence

Corresponds to `Sections/method.tex` (Section 8, Algorithm 2, Theorem 13) and `Sections/appdx.tex`
(Appendix B.2 and Appendix E):
- **Validation-stage function classes & automatic critical radii**:
  - `bestERMClass`, `bestERMClass_def`, `mem_bestERMClass_iff`, `bestERMClass_isCriticalRadius`,
    `bestERMClass_condExpFn_isCriticalRadius`, `bestERMClass_isCriticalRadius_of_le`,
    `bestERMClass_condExpFn_isCriticalRadius_of_le`.
  - `convexERMClass`, `convexERMClass_def`, `mem_convexERMClass_iff`, `hCand_mem_convexERMClass`,
    `convexERMClass_eq_convexHull`, `convexERMClass_condExpFn_eq_convexHull`,
    `convexERMClass_isCriticalRadius`, `convexERMClass_condExpFn_isCriticalRadius`,
    `convexERMClass_isCriticalRadius_of_le`, `convexERMClass_condExpFn_isCriticalRadius_of_le`,
    `abs_convexComboFn_le`, `exists_validation_radius_log_bound`.
- **Deterministic excess-risk-to-oracle-rate bridges**:
  - `stageTwoExcessPred`
  - `model_selection_oracle_decomp_mle` (MLE excess-risk oracle decomposition avoiding the
    spurious $1 / \alpha$ factor on $\epsilon_{\mathcal{H}_j}^2$).
  - `model_selection_oracle_decomp_chi2` ($\chi^2$-MLE excess-risk oracle decomposition under
    $\gamma$-smoothness using conjugate exponents $(2 / \gamma, 2 / (2 - \gamma))$).

## Formalization notes

In Appendix E (`Sections/appdx.tex:329-330`), Young's inequality on $r_G x^\gamma$ uses
conjugate exponents $(2 / \gamma, 2 / (2 - \gamma))$, producing exponent $1 / (2 - \gamma)$
directly rather than the printed intermediate $1 / (1 - 2\gamma)$. See
`Papers/arxiv_2403_04236/README.md`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2403_04236

/-! ### 1. Validation-Stage Function Classes and Automatic Critical Radii -/

section ValidationClasses

variable {𝒳 𝒵 : Type*}

/-- Validation hypothesis class `{hCand j | j : Fin M}` for Best-ERM model selection. -/
def bestERMClass {M : ℕ} (hCand : Fin M → 𝒳 → ℝ) : Set (𝒳 → ℝ) := Set.range hCand

/-- Definitional formula for `bestERMClass`. -/
theorem bestERMClass_def {M : ℕ} (hCand : Fin M → 𝒳 → ℝ) :
    bestERMClass hCand = Set.range hCand := by rfl

/-- Membership characterization for `bestERMClass`. -/
@[grind =] theorem mem_bestERMClass_iff {M : ℕ} {hCand : Fin M → 𝒳 → ℝ} {h : 𝒳 → ℝ} :
    h ∈ bestERMClass hCand ↔ ∃ j : Fin M, hCand j = h := by rfl

/-- Validation hypothesis class `{convexComboFn hCand θ | IsSimplexWeights θ}` for Convex-ERM
model selection over simplex weights. -/
def convexERMClass {M : ℕ} (hCand : Fin M → 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  { f | ∃ θ : Fin M → ℝ, IsSimplexWeights θ ∧ convexComboFn hCand θ = f }

/-- Definitional formula for `convexERMClass`. -/
theorem convexERMClass_def {M : ℕ} (hCand : Fin M → 𝒳 → ℝ) :
    convexERMClass hCand =
      { f | ∃ θ : Fin M → ℝ, IsSimplexWeights θ ∧ convexComboFn hCand θ = f } := by rfl

/-- Membership characterization for `convexERMClass`. -/
@[grind =] theorem mem_convexERMClass_iff {M : ℕ} {hCand : Fin M → 𝒳 → ℝ} {f : 𝒳 → ℝ} :
    f ∈ convexERMClass hCand ↔
      ∃ θ : Fin M → ℝ, IsSimplexWeights θ ∧ convexComboFn hCand θ = f := by rfl

/-- Every individual candidate function belongs to `convexERMClass` via its basis simplex weight. -/
theorem hCand_mem_convexERMClass {M : ℕ} (hCand : Fin M → 𝒳 → ℝ) (j : Fin M) :
    hCand j ∈ convexERMClass hCand := by
  classical
  refine ⟨fun k ↦ if k = j then 1 else 0,
    ⟨fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩, funext fun x ↦ by
      simp [convexComboFn_apply]⟩

/-- Identification of `convexERMClass hCand` with the convex hull of `Set.range hCand` whenever
`0 < M`. -/
theorem convexERMClass_eq_convexHull {M : ℕ} (hM : 0 < M) (hCand : Fin M → 𝒳 → ℝ) :
    convexERMClass hCand = convexHull ℝ (Set.range hCand) := by
  classical
  let s : Finset (𝒳 → ℝ) := Finset.univ.image hCand
  have hs : (s : Set (𝒳 → ℝ)) = Set.range hCand := by ext f; simp [s]
  rw [← hs]; ext f; refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype θ hCand hθ0 hθ1
      (fun j ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem hCand (Finset.mem_univ j)))
      (funext fun x ↦ by simp [convexComboFn_apply])
  · obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hf
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    choose idx hidx using fun y (hy : y ∈ s) ↦ Finset.mem_image.mp hy
    refine ⟨fun j ↦ ∑ y ∈ s.attach, if idx y.1 y.2 = j then w y.1 else 0,
      ⟨fun j ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs; exacts [hw0 y.1 y.2, le_rfl],
        by rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
           exact (Finset.sum_attach s w).trans hw1⟩, funext fun x ↦ ?_⟩
    simp only [convexComboFn_apply, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => arg 2; ext y; rw [(hidx y.1 y.2).2]
    exact Finset.sum_attach s (fun y ↦ w y * y x)

/-- Pointwise bound for simplex convex combinations of uniformly bounded candidate functions. -/
theorem abs_convexComboFn_le {M : ℕ} {hCand : Fin M → 𝒳 → ℝ} {C_H : ℝ}
    (hb : ∀ j x, |hCand j x| ≤ C_H) {θ : Fin M → ℝ} (hθ : IsSimplexWeights θ) (x : 𝒳) :
    |convexComboFn hCand θ x| ≤ C_H := by
  rw [convexComboFn_apply]
  calc |∑ j : Fin M, θ j * hCand j x| ≤ ∑ j : Fin M, |θ j * hCand j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, θ j * C_H := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hθ.1 j)]; exact mul_le_mul_of_nonneg_left (hb j x) (hθ.1 j)
    _ = C_H := by rw [← Finset.sum_mul, hθ.2, one_mul]

section MeasurableValidation

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

private lemma isCriticalRadius_range_fin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {f : Fin M → α → ℝ}
    (hmeas : ∀ j, Measurable (f j)) {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |f j x| ≤ C_H)
    {δ : ℝ} (hδ : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ) :
    IsCriticalRadius μ n (Set.range f) δ := by
  classical
  have hfin := Set.finite_range f; have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hnc : (Set.range f).ncard ≤ M := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      show hfin.toFinset = Finset.univ.image f by ext y; simp]
    exact Finset.card_image_le.trans (by simp)
  have hrm : ∀ g ∈ Set.range f, Measurable g := by rintro _ ⟨j, rfl⟩; exact hmeas j
  have hrb : ∀ g ∈ Set.range f, ∀ x, |g x| ≤ C_H := by rintro _ ⟨j, rfl⟩ x; exact hbdd j x
  exact ProbabilityTheory.IsStarCriticalRadius.of_le (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg)
    (hasCountablePointwiseDense_symmStarHull (HasCountablePointwiseDense.of_countable
      hfin.countable)) (fun _ hg ↦ measurable_of_mem_symmStarHull hrm hg) (by positivity)
    (fun _ hg x ↦ abs_le_of_mem_symmStarHull hrb hg x)
    (ProbabilityTheory.exists_isCriticalRadius_finset_of_pos μ hn hfin (Set.range_nonempty f)
      hrm hCH hrb) ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hnc 2))
      (Nat.cast_nonneg n))) (by positivity)).trans hδ)

/-- Automatic marginal-`X` critical radius `12 max 1 C_H √(log(M + 2) / n)` for `bestERMClass`. -/
theorem bestERMClass_isCriticalRadius (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) :
    IsCriticalRadius (marginalXMeasure μX PZ g₀) n (bestERMClass hCand)
      (12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ))) := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  exact isCriticalRadius_range_fin (marginalXMeasure μX PZ g₀) hn hM hmeas hCH hbdd le_rfl

/-- Automatic instrument-`Z` critical radius `12 max 1 C_H √(log(M + 2) / n)` for the image of
`bestERMClass` under `condExpFn μX gHat` for any conditional density `gHat`. -/
theorem bestERMClass_condExpFn_isCriticalRadius (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [SigmaFinite μX] [IsProbabilityMeasure PZ] {gHat : 𝒳 → 𝒵 → ℝ} (hgHat : IsCondDensity μX gHat)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) :
    IsCriticalRadius PZ n (condExpFn μX gHat '' bestERMClass hCand)
      (12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ))) := by
  rw [show condExpFn μX gHat '' bestERMClass hCand =
      Set.range (fun j ↦ condExpFn μX gHat (hCand j)) from by
    rw [bestERMClass_def, ← Set.range_comp]; rfl]
  exact isCriticalRadius_range_fin PZ hn hM (fun j ↦ measurable_condExpFn μX hgHat (hmeas j)) hCH
    (fun j z ↦ abs_condExpFn_le μX hgHat (hmeas j) (hbdd j) z) le_rfl

/-- Monotonicity of the marginal-`X` critical radius for `bestERMClass` to any larger radius
`δ_val`. -/
theorem bestERMClass_isCriticalRadius_of_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val) :
    IsCriticalRadius (marginalXMeasure μX PZ g₀) n (bestERMClass hCand) δ_val := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  exact isCriticalRadius_range_fin (marginalXMeasure μX PZ g₀) hn hM hmeas hCH hbdd hδ

/-- Monotonicity of the instrument-`Z` critical radius for `condExpFn μX gHat '' bestERMClass`
to any larger radius `δ_val`. -/
theorem bestERMClass_condExpFn_isCriticalRadius_of_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [SigmaFinite μX] [IsProbabilityMeasure PZ] {gHat : 𝒳 → 𝒵 → ℝ} (hgHat : IsCondDensity μX gHat)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ : 12 * max 1 C_H * Real.sqrt (Real.log ((M : ℝ) + 2) / (n : ℝ)) ≤ δ_val) :
    IsCriticalRadius PZ n (condExpFn μX gHat '' bestERMClass hCand) δ_val := by
  rw [show condExpFn μX gHat '' bestERMClass hCand =
      Set.range (fun j ↦ condExpFn μX gHat (hCand j)) from by
    rw [bestERMClass_def, ← Set.range_comp]; rfl]
  exact isCriticalRadius_range_fin PZ hn hM (fun j ↦ measurable_condExpFn μX hgHat (hmeas j)) hCH
    (fun j z ↦ abs_condExpFn_le μX hgHat (hmeas j) (hbdd j) z) hδ

/-- Image of `convexERMClass hCand` under `condExpFn μX gHat` equals the convex hull of the
candidate conditional expectations. -/
theorem convexERMClass_condExpFn_eq_convexHull (μX : Measure 𝒳) {gHat : 𝒳 → 𝒵 → ℝ}
    (hgHat : IsCondDensity μX gHat) {M : ℕ} (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ}
    (hmeas : ∀ j, Measurable (hCand j)) {C_H : ℝ} (hbdd : ∀ j x, |hCand j x| ≤ C_H) :
    condExpFn μX gHat '' convexERMClass hCand =
      convexHull ℝ (Set.range (fun j ↦ condExpFn μX gHat (hCand j))) := by
  rw [← convexERMClass_eq_convexHull hM (fun j ↦ condExpFn μX gHat (hCand j))]
  ext u; simp only [mem_image, mem_convexERMClass_iff]
  have hfun : ∀ θ : Fin M → ℝ, convexComboFn hCand θ = fun x ↦ ∑ j, θ j * hCand j x :=
    fun θ ↦ funext (convexComboFn_apply hCand θ)
  exact ⟨by rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
            exact ⟨θ, hθ, funext fun z ↦ by
              rw [convexComboFn_apply, hfun θ]
              exact (condExpFn_sum_smul μX hgHat θ hCand hmeas hbdd z).symm⟩,
         by rintro ⟨θ, hθ, rfl⟩
            exact ⟨convexComboFn hCand θ, ⟨θ, hθ, rfl⟩, funext fun z ↦ by
              rw [convexComboFn_apply, hfun θ]
              exact condExpFn_sum_smul μX hgHat θ hCand hmeas hbdd z⟩⟩

private lemma isCriticalRadius_convexHull_range_fin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n M : ℕ} (hn : 0 < n) {f : Fin M → α → ℝ}
    (hmeas : ∀ j, Measurable (f j)) {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |f j x| ≤ C_H)
    {δ : ℝ} (hδ : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ) :
    IsCriticalRadius μ n (convexHull ℝ (Set.range f)) δ := by
  classical
  let s : Finset (α → ℝ) := Finset.univ.image f
  have hs : (s : Set (α → ℝ)) = Set.range f := by ext g; simp [s]
  have hs_m : ∀ g ∈ s, Measurable g := fun g hg ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; exact hmeas j
  have hs_b : ∀ g ∈ s, ∀ x, |g x| ≤ C_H := fun g hg x ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; exact hbdd j x
  have hcm : ∀ g ∈ convexHull ℝ (s : Set (α → ℝ)), Measurable g := fun g hg ↦ by
    obtain ⟨w, _, _, rfl⟩ := Finset.mem_convexHull'.mp hg
    rw [show (∑ y ∈ s, w y • y) = fun x ↦ ∑ y ∈ s, w y * y x by ext x; simp]
    exact Finset.measurable_sum s fun y hy ↦ (hs_m y hy).const_mul (w y)
  have hcb : ∀ g ∈ convexHull ℝ (s : Set (α → ℝ)), ∀ x, |g x| ≤ C_H := fun g hg x ↦ by
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc |∑ y ∈ s, w y * y x| ≤ ∑ y ∈ s, |w y * y x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ s, w y * C_H := Finset.sum_le_sum fun y hy ↦ by
          rw [abs_mul, abs_of_nonneg (hw0 y hy)]
          exact mul_le_mul_of_nonneg_left (hs_b y hy x) (hw0 y hy)
      _ = C_H := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [← hs]
  exact ProbabilityTheory.IsStarCriticalRadius.of_le (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg)
    (hasCountablePointwiseDense_symmStarHull (hasCountablePointwiseDense_convexHull_finset s))
    (fun _ hg ↦ measurable_of_mem_symmStarHull hcm hg) (by positivity)
    (fun _ hg x ↦ abs_le_of_mem_symmStarHull hcb hg x)
    (ProbabilityTheory.exists_isCriticalRadius_convexHull_finset_of_pos μ hn s hs_m hCH hs_b)
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
      (Nat.cast_nonneg n))) (by positivity)).trans hδ)

/-- Automatic marginal-`X` critical radius `12 max 1 C_H √((M + 1) / n)` for `convexERMClass`. -/
theorem convexERMClass_isCriticalRadius (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) :
    IsCriticalRadius (marginalXMeasure μX PZ g₀) n (convexERMClass hCand)
      (12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ))) := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  rw [convexERMClass_eq_convexHull hM]
  exact isCriticalRadius_convexHull_range_fin (marginalXMeasure μX PZ g₀) hn hmeas hCH hbdd le_rfl

/-- Automatic instrument-`Z` critical radius `12 max 1 C_H √((M + 1) / n)` for the image of
`convexERMClass` under `condExpFn μX gHat` for any conditional density `gHat`. -/
theorem convexERMClass_condExpFn_isCriticalRadius (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [SigmaFinite μX] [IsProbabilityMeasure PZ] {gHat : 𝒳 → 𝒵 → ℝ} (hgHat : IsCondDensity μX gHat)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) :
    IsCriticalRadius PZ n (condExpFn μX gHat '' convexERMClass hCand)
      (12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ))) := by
  rw [convexERMClass_condExpFn_eq_convexHull μX hgHat hM hmeas hbdd]
  exact isCriticalRadius_convexHull_range_fin PZ hn
    (fun j ↦ measurable_condExpFn μX hgHat (hmeas j)) hCH
    (fun j z ↦ abs_condExpFn_le μX hgHat (hmeas j) (hbdd j) z) le_rfl

/-- Monotonicity of the marginal-`X` critical radius for `convexERMClass` to any larger radius
`δ_val`. -/
theorem convexERMClass_isCriticalRadius_of_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val) :
    IsCriticalRadius (marginalXMeasure μX PZ g₀) n (convexERMClass hCand) δ_val := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  rw [convexERMClass_eq_convexHull hM]
  exact isCriticalRadius_convexHull_range_fin (marginalXMeasure μX PZ g₀) hn hmeas hCH hbdd hδ

/-- Monotonicity of the instrument-`Z` critical radius for `condExpFn μX gHat '' convexERMClass`
to any larger radius `δ_val`. -/
theorem convexERMClass_condExpFn_isCriticalRadius_of_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [SigmaFinite μX] [IsProbabilityMeasure PZ] {gHat : 𝒳 → 𝒵 → ℝ} (hgHat : IsCondDensity μX gHat)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {hCand : Fin M → 𝒳 → ℝ} (hmeas : ∀ j, Measurable (hCand j))
    {C_H : ℝ} (hCH : 0 < C_H) (hbdd : ∀ j x, |hCand j x| ≤ C_H) {δ_val : ℝ}
    (hδ : 12 * max 1 C_H * Real.sqrt (((M : ℝ) + 1) / (n : ℝ)) ≤ δ_val) :
    IsCriticalRadius PZ n (condExpFn μX gHat '' convexERMClass hCand) δ_val := by
  rw [convexERMClass_condExpFn_eq_convexHull μX hgHat hM hmeas hbdd]
  exact isCriticalRadius_convexHull_range_fin PZ hn
    (fun j ↦ measurable_condExpFn μX hgHat (hmeas j)) hCH
    (fun j z ↦ abs_condExpFn_le μX hgHat (hmeas j) (hbdd j) z) hδ

end MeasurableValidation

end ValidationClasses

/-- Existence of a validation radius `δ_val ≥ δ_aut` solving the logarithmic fixed-point
inequality `2 * log (2 + C_H / δ_val) ≤ n * δ_val ^ 2` with the explicit upper bound
`max δ_aut √(2 * log (2 + C_H * √n) / n)`. -/
theorem exists_validation_radius_log_bound {n : ℕ} (hn : 0 < n) {C_H δ_aut : ℝ}
    (hCH : 0 < C_H) (hδ_aut : 0 < δ_aut) :
    ∃ δ_val : ℝ, δ_aut ≤ δ_val ∧
      2 * Real.log (2 + C_H / δ_val) ≤ (n : ℝ) * δ_val ^ 2 ∧
      δ_val ≤ max δ_aut (Real.sqrt (2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) / (n : ℝ))) := by
  let δ_rad := Real.sqrt (2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) / (n : ℝ))
  let δ_val := max δ_aut δ_rad
  refine ⟨δ_val, le_max_left _ _, ?_, le_rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : 1 / 2 < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) hexp
    simpa [Real.log_exp] using this
  have hlog_ge : 1 ≤ 2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) := by
    have h2le : (2 : ℝ) ≤ 2 + C_H * Real.sqrt (n : ℝ) := le_add_of_nonneg_right (by positivity)
    have := Real.log_le_log (by norm_num) h2le
    linarith
  have hrad_ge : 1 / Real.sqrt (n : ℝ) ≤ δ_rad := by
    dsimp [δ_rad]
    rw [← Real.sqrt_one, ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_ge hn_pos.le)
  have hval_ge : 1 / Real.sqrt (n : ℝ) ≤ δ_val := hrad_ge.trans (le_max_right _ _)
  have hval_pos : 0 < δ_val := lt_of_lt_of_le hδ_aut (le_max_left _ _)
  have hinv_le : 1 / δ_val ≤ Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hval_pos]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)] at hval_ge
    linarith
  have hlog_mono : Real.log (2 + C_H / δ_val) ≤ Real.log (2 + C_H * Real.sqrt (n : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_eq_mul_one_div]
    gcongr
  have hrad_sq : 2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) = (n : ℝ) * δ_rad ^ 2 := by
    dsimp [δ_rad]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [mul_nonneg hCH.le (Real.sqrt_nonneg (n : ℝ))]))) hn_pos.le)]
    field_simp [hn_pos.ne']
  have hrad_le_val : δ_rad ^ 2 ≤ δ_val ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  calc
    2 * Real.log (2 + C_H / δ_val)
      ≤ 2 * Real.log (2 + C_H * Real.sqrt (n : ℝ)) := by linarith
    _ = (n : ℝ) * δ_rad ^ 2 := hrad_sq
    _ ≤ (n : ℝ) * δ_val ^ 2 := mul_le_mul_of_nonneg_left hrad_le_val hn_pos.le

/-! ### 2. Deterministic Excess-Risk-to-Oracle-Rate Bridges -/

section PureRealHelpers

private lemma rpow_min_le_sub_one {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    α ^ min β 2 ≤ α ^ (min (β + 1) 2 - 1) := by
  refine Real.rpow_le_rpow_of_exponent_ge hα hα1 ?_
  rcases le_total (β + 1) 2 with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
  · rw [min_eq_right h]; rcases le_total β 2 with h2 | h2
    · rw [min_eq_left h2]; linarith
    · rw [min_eq_right h2]; norm_num

private lemma add_rpow_le_of_le_one {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγp
  · simp
  · rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
      simp [Real.zero_rpow hγp.ne']
    · have hp : ∀ u, 0 ≤ u → u ≤ a + b → u * (a + b) ^ γ ≤ u ^ γ * (a + b) := fun u hu hub ↦ by
        rcases eq_or_lt_of_le hu with rfl | hup
        · rw [zero_mul, Real.zero_rpow hγp.ne', zero_mul]
        · have hr : u / (a + b) ≤ (u / (a + b)) ^ γ := by
            conv_lhs => rw [← Real.rpow_one (u / (a + b))]
            exact Real.rpow_le_rpow_of_exponent_ge (div_pos hup hpos)
              ((div_le_one hpos).mpr hub) hγ1
          rwa [Real.div_rpow hup.le hpos.le,
            div_le_div_iff₀ hpos (Real.rpow_pos_of_pos hpos γ)] at hr
      exact le_of_mul_le_mul_right (by
        linarith [hp a ha (le_add_of_nonneg_right hb), hp b hb (le_add_of_nonneg_left ha)]) hpos

private lemma young_rpow_gamma {α γ A y : ℝ} (hα : 0 < α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) (hy : 0 ≤ y) :
    A * y ^ γ ≤ (α / 8) * y ^ 2 + (8 / α) ^ (γ / (2 - γ)) * A ^ (2 / (2 - γ)) := by
  rcases hγ0.eq_or_lt with rfl | hγp
  · simp only [Real.rpow_zero, mul_one, zero_div, one_mul,
      show (2 : ℝ) / (2 - 0) = 1 by norm_num, Real.rpow_one]
    linarith [show 0 ≤ (α / 8) * y ^ 2 by positivity]
  · have h2γ : 0 < 2 - γ := by linarith
    let w₁ := γ / 2; let w₂ := (2 - γ) / 2
    let p₁ := (α / 4) * y ^ 2; let p₂ := (4 / α) ^ (γ / (2 - γ)) * A ^ (2 / (2 - γ))
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by dsimp [w₁]; positivity : 0 ≤ w₁)
      (by dsimp [w₂]; positivity : 0 ≤ w₂) (by dsimp [p₁]; positivity : 0 ≤ p₁)
      (by dsimp [p₂]; positivity : 0 ≤ p₂) (by dsimp [w₁, w₂]; ring)
    rw [show p₁ ^ w₁ = (α / 4) ^ (γ / 2) * y ^ γ from by
        dsimp [p₁, w₁]; rw [Real.mul_rpow (by positivity) (sq_nonneg y),
          ← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; congr 2; push_cast; ring,
      show p₂ ^ w₂ = (4 / α) ^ (γ / 2) * A from by
        dsimp [p₂, w₂]; rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hA,
          show (γ / (2 - γ)) * ((2 - γ) / 2) = γ / 2 by field_simp [h2γ.ne'],
          show (2 / (2 - γ)) * ((2 - γ) / 2) = 1 by field_simp [h2γ.ne'], Real.rpow_one],
      show (α / 4) ^ (γ / 2) * y ^ γ * ((4 / α) ^ (γ / 2) * A) =
          ((α / 4) * (4 / α)) ^ (γ / 2) * (A * y ^ γ) by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring,
      show (α / 4) * (4 / α) = 1 by field_simp [hα.ne'], Real.one_rpow, one_mul] at hgm
    have hw₁ : w₁ * p₁ ≤ (α / 8) * y ^ 2 :=
      (mul_le_mul_of_nonneg_right (by dsimp [w₁]; linarith : w₁ ≤ 1 / 2)
        (by dsimp [p₁]; positivity)).trans_eq (by dsimp [p₁]; ring)
    have hw₂ : w₂ * p₂ ≤ (8 / α) ^ (γ / (2 - γ)) * A ^ (2 / (2 - γ)) :=
      (mul_le_mul_of_nonneg_right (by dsimp [w₂]; linarith : w₂ ≤ 1)
        (by dsimp [p₂]; positivity)).trans ((one_mul p₂).symm ▸ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) hα.le) (by positivity))
          (by positivity))
    linarith

private lemma young_lin_eighth {α R y : ℝ} (hα : 0 < α) :
    R * y ≤ (α / 8) * y ^ 2 + 2 * R ^ 2 / α := by
  have h1 := div_le_div_of_nonneg_right (by linarith [sq_nonneg (α * y - 4 * R)] :
    8 * α * (R * y) ≤ α ^ 2 * y ^ 2 + 16 * R ^ 2) (by positivity : (0 : ℝ) ≤ 8 * α)
  rwa [show 8 * α * (R * y) / (8 * α) = R * y by field_simp [hα.ne'],
    show (α ^ 2 * y ^ 2 + 16 * R ^ 2) / (8 * α) = (α / 8) * y ^ 2 + 2 * R ^ 2 / α by
      field_simp [hα.ne']; ring] at h1

private lemma chi2_oracle_algebra
    {α β γ wsq ε_H δ_j r_G A₁ A₂ A₃ B₀ B₁ B₂ R_tr R_va P₃ x₀ xSel xRef xCand xDag : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hr : 0 ≤ r_G) (hr_le : r_G ≤ δ_j)
    (hw : 0 ≤ wsq) (hA₂ : 0 ≤ A₂) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hxSel : 0 ≤ xSel) (hxRef : 0 ≤ xRef) (hxCand : 0 ≤ xCand) (hxDag : 0 ≤ xDag)
    (hxDag_sq : α * xDag ^ 2 ≤ P₃) (hP₃_le : P₃ ≤ 4 * ε_H ^ 2 + 4 * wsq * α ^ min (β + 1) 2)
    (hRef_le : α * xRef ^ 2 ≤ R_tr + P₃) (hCand_le : α * xCand ^ 2 ≤ R_tr + P₃)
    (hSel_le : α * xSel ^ 2 ≤ R_va + R_tr + P₃)
    (hRtr : R_tr ≤ (A₁ * δ_j + A₃ * r_G) * (xCand + xDag) + A₂ * δ_j ^ 2 +
      (B₀ + B₁ * δ_j + B₂ * r_G) * r_G * (xCand ^ γ + xDag ^ γ))
    (hRva : R_va ≤ (A₁ * δ_j + A₃ * r_G) * (xSel + xRef) + A₂ * δ_j ^ 2 +
      (B₀ + B₁ * δ_j + B₂ * r_G) * r_G * (xSel ^ γ + xRef ^ γ))
    (hdecomp : x₀ ≤ 2 * xSel ^ 2 + 2 * wsq * α ^ min β 2) :
    let K_B := B₀ + (B₁ + B₂) * δ_j; let C_op := A₁ ^ 2 + A₂ + A₃ ^ 2 + K_B ^ 2 + 1
    x₀ ≤ 1024 * C_op * (1 + wsq) * ((δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + δ_j ^ 2 / α ^ 2 +
      α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
  intro K_B C_op; have h2γ : 0 < 2 - γ := by linarith
  have hδ : 0 ≤ δ_j := hr.trans hr_le
  let M := A₁ * δ_j + A₃ * r_G; let G := K_B * r_G
  let U := (8 / α) ^ (γ / (2 - γ)) * G ^ (2 / (2 - γ))
  have hKB_nn : 0 ≤ K_B := by dsimp [K_B]; linarith [mul_nonneg (add_nonneg hB₁ hB₂) hδ]
  have hG_nn : 0 ≤ G := mul_nonneg hKB_nn hr; have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hB_le : (B₀ + B₁ * δ_j + B₂ * r_G) * r_G ≤ G :=
    mul_le_mul_of_nonneg_right (by dsimp [K_B]; linarith [mul_le_mul_of_nonneg_left hr_le hB₂]) hr
  have hM_sq : 2 * M ^ 2 / α ≤ 4 * (A₁ ^ 2 + A₃ ^ 2) * (δ_j ^ 2 / α) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr_le 2) (by positivity : 0 ≤ 4 * A₃ ^ 2)
    exact (div_le_div_of_nonneg_right (show 2 * M ^ 2 ≤ 4 * (A₁ ^ 2 + A₃ ^ 2) * δ_j ^ 2 by
      dsimp [M]; nlinarith [sq_nonneg (A₁ * δ_j - A₃ * r_G)]) hα.le).trans_eq (by ring)
  have hα_δ : A₂ * δ_j ^ 2 ≤ A₂ * (δ_j ^ 2 / α) := by
    rw [← mul_div_assoc, le_div_iff₀ hα]
    linarith [mul_le_mul_of_nonneg_left hα1 (mul_nonneg hA₂ (sq_nonneg δ_j))]
  have hRtr_g : R_tr ≤ M * xCand + M * xDag + A₂ * δ_j ^ 2 + G * xCand ^ γ + G * xDag ^ γ := by
    have := mul_le_mul_of_nonneg_right hB_le
      (add_nonneg (Real.rpow_nonneg hxCand γ) (Real.rpow_nonneg hxDag γ))
    dsimp [M] at *; linarith
  have hRva_g : R_va ≤ M * xSel + M * xRef + A₂ * δ_j ^ 2 + G * xSel ^ γ + G * xRef ^ γ := by
    have := mul_le_mul_of_nonneg_right hB_le
      (add_nonneg (Real.rpow_nonneg hxSel γ) (Real.rpow_nonneg hxRef γ))
    dsimp [M] at *; linarith
  have hRtr_b : (3 / 4) * R_tr ≤ (1 / 2) * P₃ + (8 * (A₁ ^ 2 + A₃ ^ 2) + A₂) * (δ_j ^ 2 / α) +
      2 * U := by
    have := young_lin_eighth (R := M) (y := xCand) hα
    have := young_lin_eighth (R := M) (y := xDag) hα
    have := young_rpow_gamma hα hγ0 hγ1 hG_nn hxCand
    have := young_rpow_gamma hα hγ0 hγ1 hG_nn hxDag
    dsimp [U] at *; linarith
  have hhalf : (α / 2) * xSel ^ 2 ≤ 4 * P₃ +
      (28 * (A₁ ^ 2 + A₃ ^ 2) + 4 * A₂) * (δ_j ^ 2 / α) + 8 * U := by
    have : 0 ≤ P₃ := le_trans (by positivity) hxDag_sq
    have := young_lin_eighth (R := M) (y := xSel) hα
    have := young_lin_eighth (R := M) (y := xRef) hα
    have := young_rpow_gamma hα hγ0 hγ1 hG_nn hxSel
    have := young_rpow_gamma hα hγ0 hγ1 hG_nn hxRef
    have : 0 ≤ (A₁ ^ 2 + A₃ ^ 2) * (δ_j ^ 2 / α) := by positivity
    have : 0 ≤ A₂ * (δ_j ^ 2 / α) := mul_nonneg hA₂ (by positivity)
    have : 0 ≤ α * xSel ^ 2 := mul_nonneg hα.le (sq_nonneg xSel)
    dsimp [U] at *; linarith
  have hU_div : U / α ≤ 8 * (1 + K_B ^ 2) * (δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) := by
    have h8_pow : (8 : ℝ) ^ (γ / (2 - γ)) ≤ 8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_one h2γ).mpr (by linarith))).trans_eq (Real.rpow_one 8)
    have hKB_pow : K_B ^ (2 / (2 - γ)) ≤ 1 + K_B ^ 2 := by
      rcases le_total K_B 1 with h1 | h1
      · exact (Real.rpow_le_one hKB_nn h1 (by positivity)).trans (by linarith [sq_nonneg K_B])
      · have hle2 : 2 / (2 - γ) ≤ 2 := (div_le_iff₀ h2γ).mpr (by linarith)
        exact (Real.rpow_le_rpow_of_exponent_le h1 hle2).trans (by rw [Real.rpow_two]; linarith)
    have hU_eq : U / α = (8 : ℝ) ^ (γ / (2 - γ)) * K_B ^ (2 / (2 - γ)) *
        (r_G / α) ^ (2 / (2 - γ)) := by
      dsimp [U, G]
      rw [Real.div_rpow (by norm_num) hα.le, Real.mul_rpow hKB_nn hr, Real.div_rpow hr hα.le]
      have hα_p : α ^ (γ / (2 - γ)) * α = α ^ (2 / (2 - γ)) := by
        rw [← Real.rpow_add_one hα.ne']; congr 1; field_simp [h2γ.ne']; ring
      field_simp [hα.ne', (Real.rpow_pos_of_pos hα _).ne']; rw [← hα_p]; ring
    have hr_pow : (r_G / α) ^ (2 / (2 - γ)) ≤ (δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) := by
      rw [show (r_G / α) ^ (2 / (2 - γ)) = (r_G ^ 2 / α ^ 2) ^ (1 / (2 - γ)) by
        rw [← div_pow, ← Real.rpow_natCast (r_G / α) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hr_le 2) (sq_nonneg α)) (by positivity)
    rw [hU_eq]; exact mul_le_mul (mul_le_mul h8_pow hKB_pow (by positivity) (by norm_num))
      hr_pow (by positivity) (by positivity)
  have hmul : xSel ^ 2 ≤ 8 * (P₃ / α) + (56 * (A₁ ^ 2 + A₃ ^ 2) + 8 * A₂) * (δ_j ^ 2 / α ^ 2) +
      16 * (U / α) := by
    have h1 := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * α⁻¹)
    rw [show (2 * α⁻¹) * ((α / 2) * xSel ^ 2) = (α * α⁻¹) * xSel ^ 2 by ring,
      mul_inv_cancel₀ hα.ne', one_mul] at h1
    refine h1.trans_eq ?_; simp only [div_eq_mul_inv]; ring
  have hCop_ge1 : 1 ≤ C_op := by dsimp [C_op]; linarith [sq_nonneg A₁, sq_nonneg A₃, sq_nonneg K_B]
  have hxSel_sq : xSel ^ 2 ≤ 128 * C_op * (δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) +
      56 * C_op * (δ_j ^ 2 / α ^ 2) + 8 * (P₃ / α) := by
    have := mul_le_mul_of_nonneg_left hU_div (by norm_num : (0 : ℝ) ≤ 16)
    have := mul_le_mul_of_nonneg_right
      (by dsimp [C_op]; linarith [sq_nonneg A₁, sq_nonneg A₃] : 128 * (1 + K_B ^ 2) ≤ 128 * C_op)
      (Real.rpow_nonneg (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2) (1 / (2 - γ)))
    have := mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith [sq_nonneg K_B] :
      56 * (A₁ ^ 2 + A₃ ^ 2) + 8 * A₂ ≤ 56 * C_op) (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2)
    linarith
  have hP₃_div : P₃ / α ≤ 4 * (ε_H ^ 2 / α) + 4 * wsq * α ^ (min (β + 1) 2 - 1) :=
    (div_le_div_of_nonneg_right hP₃_le hα.le).trans_eq
      (by rw [Real.rpow_sub hα, Real.rpow_one]; ring)
  have := mul_le_mul_of_nonneg_left (rpow_min_le_sub_one (β := β) hα hα1) hw
  let C_ms := 1024 * C_op * (1 + wsq)
  have hC1 : C_op ≤ C_op * (1 + wsq) :=
    (mul_one C_op).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hW1 : wsq ≤ C_op * (1 + wsq) :=
    (one_mul wsq).symm.le.trans (mul_le_mul hCop_ge1 (by linarith) hw (by linarith))
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : 256 * C_op ≤ C_ms)
    (Real.rpow_nonneg (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2) (1 / (2 - γ)))
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : 112 * C_op ≤ C_ms)
    (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2)
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : (64 : ℝ) ≤ C_ms)
    (by positivity : 0 ≤ ε_H ^ 2 / α)
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : 66 * wsq ≤ C_ms)
    (Real.rpow_nonneg hα.le (min (β + 1) 2 - 1))
  exact (show x₀ ≤ C_ms * (δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + C_ms * (δ_j ^ 2 / α ^ 2) +
    C_ms * α ^ (min (β + 1) 2 - 1) + C_ms * (ε_H ^ 2 / α) by linarith).trans_eq
    (by dsimp [C_ms]; ring)

private lemma mle_oracle_algebra
    {α β wsq ε_H δ_j r_G A₁ A₂ A₃ R_tr R_va P₃ x₀ xSel xRef xCand xDag : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r_G) (hr_le : r_G ≤ δ_j) (hw : 0 ≤ wsq)
    (hA₂ : 0 ≤ A₂) (hxDag_sq : α * xDag ^ 2 ≤ P₃)
    (hP₃_le : P₃ ≤ 4 * ε_H ^ 2 + 4 * wsq * α ^ min (β + 1) 2)
    (hRef_le : α * xRef ^ 2 ≤ R_tr + P₃) (hCand_le : α * xCand ^ 2 ≤ R_tr + P₃)
    (hSel_le : α * xSel ^ 2 ≤ R_va + R_tr + P₃)
    (hRtr : R_tr ≤ (A₁ * δ_j + A₃ * r_G) * (xCand + xDag) + A₂ * δ_j ^ 2)
    (hRva : R_va ≤ (A₁ * δ_j + A₃ * r_G) * (xSel + xRef) + A₂ * δ_j ^ 2)
    (hdecomp : x₀ ≤ 2 * xSel ^ 2 + 2 * wsq * α ^ min β 2) :
    x₀ ≤ 168 * (A₁ ^ 2 + A₂ + A₃ ^ 2 + 1) * (1 + wsq) *
      (δ_j ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
  let M := A₁ * δ_j + A₃ * r_G; let C_op := A₁ ^ 2 + A₂ + A₃ ^ 2 + 1
  let C_ms := 168 * C_op * (1 + wsq)
  have hM_sq : 2 * M ^ 2 / α ≤ 4 * A₁ ^ 2 * (δ_j ^ 2 / α) + 4 * A₃ ^ 2 * (r_G ^ 2 / α) :=
    (div_le_div_of_nonneg_right (show 2 * M ^ 2 ≤ 4 * A₁ ^ 2 * δ_j ^ 2 + 4 * A₃ ^ 2 * r_G ^ 2 by
      dsimp [M]; nlinarith [sq_nonneg (A₁ * δ_j - A₃ * r_G)]) hα.le).trans_eq (by ring)
  have hα_δ : A₂ * δ_j ^ 2 ≤ A₂ * (δ_j ^ 2 / α) := by
    rw [← mul_div_assoc, le_div_iff₀ hα]
    linarith [mul_le_mul_of_nonneg_left hα1 (mul_nonneg hA₂ (sq_nonneg δ_j))]
  have hRtr_b : (7 / 8) * R_tr ≤ (1 / 4) * P₃ + (8 * A₁ ^ 2 + A₂) * (δ_j ^ 2 / α) +
      8 * A₃ ^ 2 * (r_G ^ 2 / α) := by
    have := young_lin_eighth (R := M) (y := xCand) hα
    have := young_lin_eighth (R := M) (y := xDag) hα
    have : R_tr ≤ M * xCand + M * xDag + A₂ * δ_j ^ 2 := by dsimp [M]; linarith
    linarith
  have hhalf : (α / 2) * xSel ^ 2 ≤ 4 * P₃ + (21 * A₁ ^ 2 + 3 * A₂) * (δ_j ^ 2 / α) +
      21 * A₃ ^ 2 * (r_G ^ 2 / α) := by
    have : 0 ≤ P₃ := le_trans (by positivity) hxDag_sq
    have := young_lin_eighth (R := M) (y := xSel) hα
    have := young_lin_eighth (R := M) (y := xRef) hα
    have : R_va ≤ M * xSel + M * xRef + A₂ * δ_j ^ 2 := by dsimp [M]; linarith
    have : 0 ≤ A₁ ^ 2 * (δ_j ^ 2 / α) := by positivity
    have : 0 ≤ A₂ * (δ_j ^ 2 / α) := mul_nonneg hA₂ (by positivity)
    have : 0 ≤ A₃ ^ 2 * (r_G ^ 2 / α) := by positivity
    have : 0 ≤ α * xSel ^ 2 := mul_nonneg hα.le (sq_nonneg xSel)
    linarith
  have hmul : xSel ^ 2 ≤ 8 * (P₃ / α) + (42 * A₁ ^ 2 + 6 * A₂) * (δ_j ^ 2 / α ^ 2) +
      42 * A₃ ^ 2 * (r_G ^ 2 / α ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * α⁻¹)
    rw [show (2 * α⁻¹) * ((α / 2) * xSel ^ 2) = (α * α⁻¹) * xSel ^ 2 by ring,
      mul_inv_cancel₀ hα.ne', one_mul] at h1
    refine h1.trans_eq ?_; simp only [div_eq_mul_inv]; ring
  have hCop_ge1 : 1 ≤ C_op := by dsimp [C_op]; linarith [sq_nonneg A₁, sq_nonneg A₃]
  have hxSel_sq : xSel ^ 2 ≤ 42 * C_op * (δ_j ^ 2 / α ^ 2) + 8 * (P₃ / α) := by
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hr_le 2)
      (sq_nonneg α)) (by positivity : 0 ≤ 42 * A₃ ^ 2)
    have := mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith [sq_nonneg A₁, sq_nonneg A₃] :
      (42 * A₁ ^ 2 + 6 * A₂) + 42 * A₃ ^ 2 ≤ 42 * C_op) (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2)
    linarith
  have hP₃_div : P₃ / α ≤ 4 * (ε_H ^ 2 / α) + 4 * wsq * α ^ (min (β + 1) 2 - 1) :=
    (div_le_div_of_nonneg_right hP₃_le hα.le).trans_eq
      (by rw [Real.rpow_sub hα, Real.rpow_one]; ring)
  have := mul_le_mul_of_nonneg_left (rpow_min_le_sub_one (β := β) hα hα1) hw
  have hC1 : C_op ≤ C_op * (1 + wsq) :=
    (mul_one C_op).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hW1 : wsq ≤ C_op * (1 + wsq) :=
    (one_mul wsq).symm.le.trans (mul_le_mul hCop_ge1 (by linarith) hw (by linarith))
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : 84 * C_op ≤ C_ms)
    (by positivity : 0 ≤ δ_j ^ 2 / α ^ 2)
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : (64 : ℝ) ≤ C_ms)
    (by positivity : 0 ≤ ε_H ^ 2 / α)
  have := mul_le_mul_of_nonneg_right (by dsimp [C_ms]; linarith : 66 * wsq ≤ C_ms)
    (Real.rpow_nonneg hα.le (min (β + 1) 2 - 1))
  exact (show x₀ ≤ C_ms * (δ_j ^ 2 / α ^ 2) + C_ms * α ^ (min (β + 1) 2 - 1) +
    C_ms * (ε_H ^ 2 / α) by linarith).trans_eq (by dsimp [C_ms, C_op]; ring)

end PureRealHelpers

section OracleDecompositions

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Stage-2 empirical Tikhonov excess-risk bound predicate used in model-selection oracle
reductions. -/
def stageTwoExcessPred (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (C_Y C_H α δ : ℝ) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    (hHat hRef : 𝒳 → ℝ) : Prop :=
  popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
    64 * (C_Y + C_H) * (δ * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ ^ 2) +
    64 * C_H * α * (δ * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ ^ 2) +
    (2 * C_Y + 4 * C_H) * ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
      condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
    2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
      l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z)

/-- Definitional formula for `stageTwoExcessPred`. -/
theorem stageTwoExcessPred_def (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (C_Y C_H α δ : ℝ) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    (hHat hRef : 𝒳 → ℝ) :
    stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat hHat hRef =
      (popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
        64 * (C_Y + C_H) *
          (δ * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ ^ 2) +
        64 * C_H * α *
          (δ * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ ^ 2) +
        (2 * C_Y + 4 * C_H) * ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
          condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
        2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
          l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z)) := by rfl

/-- Characterization lemma for `stageTwoExcessPred`. -/
@[grind =] theorem stageTwoExcessPred_iff (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (C_Y C_H α δ : ℝ) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    (hHat hRef : 𝒳 → ℝ) :
    stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat hHat hRef ↔
      popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
        64 * (C_Y + C_H) *
          (δ * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ ^ 2) +
        64 * C_H * α *
          (δ * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ ^ 2) +
        (2 * C_Y + 4 * C_H) * ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
          condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
        2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
          l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) := by rfl

private lemma stageTwo_excess_combine {μX : Measure 𝒳} {PZ : Measure 𝒵}
    {PXYZ : Measure (𝒳 × ℝ × 𝒵)} {C_Y C_H α δ y Z_ub L1_ub R2_ub : ℝ}
    {g₀ gHat : 𝒳 → 𝒵 → ℝ} {h₁ h₂ : 𝒳 → ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hδ : 0 ≤ δ)
    (hZ_nn : 0 ≤ Z_ub) (hstage : stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat h₁ h₂)
    (hl2_X : l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ h₁ x - h₂ x) = y)
    (hl2_Z : l2Norm PZ (condExpFn μX gHat (fun x ↦ h₁ x - h₂ x)) ≤ Z_ub)
    (hl1_op : ∫ z, |condExpFn μX gHat (fun x ↦ h₁ x - h₂ x) z -
      condExpFn μX g₀ (fun x ↦ h₁ x - h₂ x) z| ∂PZ ≤ L1_ub)
    (hl2_ref : l2Norm PZ (fun z ↦ condExpFn μX gHat h₂ z - condExpFn μX g₀ h₂ z) ≤ R2_ub) :
    popTikhonovRisk μX PXYZ α g₀ 0 h₁ - popTikhonovRisk μX PXYZ α g₀ 0 h₂ ≤
      64 * (C_Y + C_H) * (δ * Z_ub + δ ^ 2) + 64 * C_H * α * (δ * y + δ ^ 2) +
        (2 * C_Y + 4 * C_H) * L1_ub + 2 * Z_ub * R2_ub := by
  rw [stageTwoExcessPred_iff, hl2_X] at hstage
  have := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl2_Z hδ) (δ ^ 2))
    (by positivity : 0 ≤ 64 * (C_Y + C_H))
  have := mul_le_mul_of_nonneg_left hl1_op (by positivity : 0 ≤ 2 * C_Y + 4 * C_H)
  have := mul_le_mul hl2_Z hl2_ref (l2Norm_nonneg _ _) hZ_nn; linarith

private lemma l2Norm_sub_eq_norm_toLpX_sub (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f₁ f₂ : 𝒳 → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {C_H : ℝ} (hb₁ : ∀ x, |f₁ x| ≤ C_H) (hb₂ : ∀ x, |f₂ x| ≤ C_H) :
    l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ f₁ x - f₂ x) =
      ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ := by
  let φ : 𝒳 × 𝒵 → 𝒳 × ℝ × 𝒵 := fun p ↦ (p.1, (0 : ℝ), p.2)
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let PXYZ : Measure (𝒳 × ℝ × 𝒵) := (jointXZMeasure μX PZ g₀).map φ
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hPXYZ_prob : IsProbabilityMeasure PXYZ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hPXZ_prob
  have hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀ := by
    dsimp only [PXYZ]
    exact (Measure.map_map (by fun_prop) hφ).trans Measure.map_id
  have hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ (0 : ℝ) := by
    refine (ae_map_iff hφ.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
        measurable_const)).mpr ?_
    exact ae_of_all _ fun p ↦ by simp [φ]
  have hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
  have hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map le_rfl hY_bdd := by
    refine ⟨0, ?_⟩
    rw [map_zero]; symm
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_condExpY]
    exact integral_eq_zero_of_ae (hY_bdd.mono fun ω hω ↦ by simp [abs_nonpos_iff.mp hω])
  have h1 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd
    hex 1 hf₂ hf₁ hf₂ hb₂ hb₁ hb₂
  have h2 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd
    hex 2 hf₂ hf₁ hf₂ hb₂ hb₁ hb₂
  have h_rhs :
      (popTikhonovRisk μX PXYZ 2 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂) -
        (popTikhonovRisk μX PXYZ 1 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂) =
      ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ^ 2 := by
    rw [h1, h2]
    simp only [ContinuousLinearMap.tikhonovResidualObj_apply, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  have h_eq21 : popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂ = popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂ := by
    simp only [popTikhonovRisk_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  have hint : ∀ α : ℝ, Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦
      (ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + α * (f₁ ω.1 - f₂ ω.1) ^ 2) PXYZ := fun α ↦ by
    have hm1 : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) :=
      (measurable_fst.comp measurable_snd).sub
        ((measurable_condExpFn μX hg₀ hf₁).comp (measurable_snd.comp measurable_snd))
    have hm2 : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ f₁ ω.1 - f₂ ω.1) :=
      (hf₁.comp measurable_fst).sub (hf₂.comp measurable_fst)
    refine (integrable_const (C_H ^ 2 + |α| * (C_H + C_H) ^ 2)).mono'
      (((hm1.pow_const 2).add ((hm2.pow_const 2).const_mul α)).aestronglyMeasurable) ?_
    filter_upwards [hY_bdd] with ω hω
    have hY0 : ω.2.1 = 0 := abs_nonpos_iff.mp hω
    have hc1 := abs_condExpFn_le μX hg₀ hf₁ hb₁ ω.2.2
    have hsq1 : (ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 ≤ C_H ^ 2 := by
      rw [hY0, zero_sub, neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have hsq2 : (f₁ ω.1 - f₂ ω.1) ^ 2 ≤ (C_H + C_H) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_sub (f₁ ω.1) (f₂ ω.1), hb₁ ω.1, hb₂ ω.1]) 2
    rw [Real.norm_eq_abs]
    calc |(ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + α * (f₁ ω.1 - f₂ ω.1) ^ 2|
        ≤ |(ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2| + |α * (f₁ ω.1 - f₂ ω.1) ^ 2| := abs_add_le _ _
      _ = (ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + |α| * (f₁ ω.1 - f₂ ω.1) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg (f₁ ω.1 - f₂ ω.1))]
      _ ≤ C_H ^ 2 + |α| * (C_H + C_H) ^ 2 := add_le_add hsq1
          (mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _))
  have h_lhs :
      (popTikhonovRisk μX PXYZ 2 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂) -
        (popTikhonovRisk μX PXYZ 1 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂) =
      ∫ x, (f₁ x - f₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
    rw [h_eq21, show ∀ a b c : ℝ, (a - b) - (c - b) = a - c from fun _ _ _ ↦ by ring,
      popTikhonovRisk_def, popTikhonovRisk_def, ← integral_sub (hint 2) (hint 1)]
    have hsub_fn :
        (fun ω : 𝒳 × ℝ × 𝒵 ↦
          ((ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + 2 * (f₁ ω.1 - f₂ ω.1) ^ 2) -
          ((ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + 1 * (f₁ ω.1 - f₂ ω.1) ^ 2)) =
        fun ω ↦ (f₁ ω.1 - f₂ ω.1) ^ 2 := by ext ω; ring
    rw [hsub_fn]
    have hPX_map : PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
      dsimp only [PXYZ]
      rw [Measure.map_map measurable_fst hφ, marginalXMeasure_def]; rfl
    rw [← hPX_map]
    symm
    exact integral_map measurable_fst.aemeasurable
      (((hf₁.sub hf₂).pow_const 2).aestronglyMeasurable)
  rw [← sq_eq_sq₀ (l2Norm_nonneg _ _) (norm_nonneg _), l2Norm_sq, ← h_rhs, h_lhs]

private lemma popTikhonov_oracle_quad_bounds (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y C_H α β ε_H_j : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
      (leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    {hCand_j hDag_j hRef hSel : 𝒳 → ℝ} (hm_cand : Measurable hCand_j)
    (hb_cand : ∀ x, |hCand_j x| ≤ C_H) (hm_dag : Measurable hDag_j) (hb_dag : ∀ x, |hDag_j x| ≤ C_H)
    (hm_ref : Measurable hRef) (hb_ref : ∀ x, |hRef x| ≤ C_H)
    (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H)
    (happrox : ‖toLpX μX PZ hg₀ hm_dag hb_dag - leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ≤ ε_H_j)
    (href_le : popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤ popTikhonovRisk μX PXYZ α g₀ 0 hCand_j) :
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let hAlpha := ContinuousLinearMap.iteratedTikhonovSeq T α h₀ 1
    let R_tr := popTikhonovRisk μX PXYZ α g₀ 0 hCand_j - popTikhonovRisk μX PXYZ α g₀ 0 hDag_j
    let R_va := popTikhonovRisk μX PXYZ α g₀ 0 hSel - popTikhonovRisk μX PXYZ α g₀ 0 hRef
    let P₃ := ‖T (toLpX μX PZ hg₀ hm_dag hb_dag - hAlpha)‖ ^ 2 +
      α * ‖toLpX μX PZ hg₀ hm_dag hb_dag - hAlpha‖ ^ 2
    α * ‖toLpX μX PZ hg₀ hm_dag hb_dag - hAlpha‖ ^ 2 ≤ P₃ ∧
    P₃ ≤ 4 * ε_H_j ^ 2 + 4 * ‖w₀‖ ^ 2 * α ^ min (β + 1) 2 ∧
    α * ‖toLpX μX PZ hg₀ hm_ref hb_ref - hAlpha‖ ^ 2 ≤ R_tr + P₃ ∧
    α * ‖toLpX μX PZ hg₀ hm_cand hb_cand - hAlpha‖ ^ 2 ≤ R_tr + P₃ ∧
    α * ‖toLpX μX PZ hg₀ hm_sel hb_sel - hAlpha‖ ^ 2 ≤ R_va + R_tr + P₃ ∧
    ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤
      2 * ‖toLpX μX PZ hg₀ hm_sel hb_sel - hAlpha‖ ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
  intro T h₀ hAlpha R_tr R_va P₃
  have hb0 : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ C_H := fun _ ↦ by simp [hCH.le]
  have h0_eq : toLpX μX PZ hg₀ measurable_zero hb0 = 0 := by
    rw [← norm_le_zero_iff, ← sq_le_sq₀ (norm_nonneg _) le_rfl, norm_sq_toLpX]; simp
  have hAlpha_eq : ContinuousLinearMap.iteratedTikhonovOp T α h₀
      (toLpX μX PZ hg₀ measurable_zero hb0) = hAlpha := by rw [h0_eq]; rfl
  have hsc := fun {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C_H) ↦ by
    have h1 := popTikhonovRisk_sub_add_unconstrained_eq μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex hα
      measurable_zero hf hm_dag hb0 hb hb_dag
    dsimp only at h1; rwa [hAlpha_eq] at h1
  refine ⟨le_add_of_nonneg_left (sq_nonneg _),
    popTikhonovRisk_approx_sub_unconstrained_le μX PZ hg₀ hα hα1 hβ hsrc happrox,
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((hsc hm_ref hb_ref).le.trans (add_le_add_left (sub_le_sub_right href_le _) P₃)),
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hsc hm_cand hb_cand),
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((hsc hm_sel hb_sel).le.trans (add_le_add_left (by dsimp [R_va, R_tr]; linarith) P₃)),
    direct_unconstrained_bias_decomp μX PZ hg₀ hα hβ hsrc⟩

private lemma stageTwo_mle_step_excess (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {PXYZ : Measure (𝒳 × ℝ × 𝒵)}
    {C₀ C_G C_Y C_H α δ r_G : ℝ} (hC₀ : 0 < C₀) (hCG : 0 ≤ C_G) (hCY : 0 ≤ C_Y)
    (hCH : 0 < C_H) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hr : 0 ≤ r_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    (hhell : condSqHellinger μX PZ g₀ gHat ≤ r_G ^ 2)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hb₁ : ∀ x, |h₁ x| ≤ C_H) (hb₂ : ∀ x, |h₂ x| ≤ C_H)
    (hstage : stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat h₁ h₂) :
    let K := Real.sqrt (C_G / C₀) + 1
    let y := ‖toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂‖
    popTikhonovRisk μX PXYZ α g₀ 0 h₁ - popTikhonovRisk μX PXYZ α g₀ 0 h₂ ≤
      64 * (C_Y + 2 * C_H) * K * δ * y + 64 * (C_Y + 2 * C_H) * δ ^ 2 +
        (2 * C_Y + 8 * C_H) * K * r_G * y := by
  intro K y; let d : 𝒳 → ℝ := fun x ↦ h₁ x - h₂ x; have hd_m := hh₁.sub hh₂
  have hd_b : ∀ x, |d x| ≤ 2 * C_H := fun x ↦ by linarith [abs_sub (h₁ x) (h₂ x), hb₁ x, hb₂ x]
  have hy_nn : 0 ≤ y := norm_nonneg _
  have hl2_X := l2Norm_sub_eq_norm_toLpX_sub μX PZ hg₀ hh₁ hh₂ hb₁ hb₂
  have hsq : √(condSqHellinger μX PZ g₀ gHat) ≤ r_G :=
    (Real.sqrt_le_sqrt hhell).trans_eq (Real.sqrt_sq hr)
  have hl1_op : ∫ z, |condExpFn μX gHat d z - condExpFn μX g₀ d z| ∂PZ ≤ K * y * r_G := by
    have h1 := mle_operator_l1_error_of_hellinger μX PZ hg₀ hgHat hC₀ hg₀_lb hgHat_ub hd_m
      (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hd_m hd_b)
    change _ ≤ (Real.sqrt (C_G / C₀) + 1) * l2Norm (marginalXMeasure μX PZ g₀) d * _ at h1
    rw [hl2_X] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hl2_Z : l2Norm PZ (condExpFn μX gHat d) ≤ K * y := by
    have h1 := l2Norm_condExpFn_sub_le_sqrt_div μX PZ hg₀ hgHat hC₀ hCG hg₀_lb hgHat_ub hd_m hd_b
    change l2Norm PZ (condExpFn μX gHat d) ≤
      Real.sqrt (C_G / C₀) * l2Norm (marginalXMeasure μX PZ g₀) d at h1
    rw [hl2_X] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : √(C_G / C₀) ≤ K) hy_nn)
  have hl2_ref : l2Norm PZ (fun z ↦ condExpFn μX gHat h₂ z - condExpFn μX g₀ h₂ z) ≤
      2 * C_H * r_G :=
    (condSqHellinger_def μX PZ g₀ gHat ▸
      l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger μX PZ hg₀ hgHat hh₂ hCH.le hb₂).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hc := stageTwo_excess_combine hCY hCH hδ (by positivity) hstage hl2_X hl2_Z hl1_op hl2_ref
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (C_G / C₀)]
  have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hα1
    (by positivity : 0 ≤ 64 * C_H)).trans_eq (mul_one _)) (by positivity : 0 ≤ δ * y + δ ^ 2)
  have := mul_le_mul_of_nonneg_right ((mul_one (64 * C_H)).symm.le.trans
    (mul_le_mul_of_nonneg_left hK1 (by positivity))) (mul_nonneg hδ hy_nn)
  linarith

private lemma stageTwo_chi2_step_excess (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {PXYZ : Measure (𝒳 × ℝ × 𝒵)}
    {C_G C_Y C_H α γ δ r_G : ℝ} (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hr : 0 ≤ r_G)
    (hl1_dens : condL1DensitySq μX PZ g₀ gHat ≤ r_G ^ 2)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hb₁ : ∀ x, |h₁ x| ≤ C_H) (hb₂ : ∀ x, |h₂ x| ≤ C_H)
    (hsm : ∀ x, |h₁ x - h₂ x| ≤ (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ h₁ w - h₂ w)) ^ γ)
    (hstage : stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat h₁ h₂) :
    let y := ‖toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂‖
    popTikhonovRisk μX PXYZ α g₀ 0 h₁ - popTikhonovRisk μX PXYZ α g₀ 0 h₂ ≤
      64 * (C_Y + 2 * C_H) * δ * y + 64 * (C_Y + 2 * C_H) * δ ^ 2 + 2 * C_H * r_G * y +
        (2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) * δ + 2 * C_H * r_G) * r_G * y ^ γ := by
  intro y; let d : 𝒳 → ℝ := fun x ↦ h₁ x - h₂ x; have hd_m : Measurable d := hh₁.sub hh₂
  have hd_b : ∀ x, |d x| ≤ 2 * C_H := fun x ↦ by linarith [abs_sub (h₁ x) (h₂ x), hb₁ x, hb₂ x]
  have hy_nn : 0 ≤ y := norm_nonneg _; have hyγ_nn : 0 ≤ y ^ γ := Real.rpow_nonneg hy_nn γ
  have hl2_X := l2Norm_sub_eq_norm_toLpX_sub μX PZ hg₀ hh₁ hh₂ hb₁ hb₂
  have hl2_op : l2Norm PZ (fun z ↦ condExpFn μX gHat d z - condExpFn μX g₀ d z) ≤ r_G * y ^ γ := by
    have h1 := (chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ hgHat hg₀_ub hgHat_ub hd_m
      (fun x ↦ hl2_X ▸ hsm x)).1
    rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg hr hyγ_nn), l2Norm_sq]
    exact h1.trans ((mul_le_mul_of_nonneg_left hl1_dens (sq_nonneg _)).trans_eq (by ring))
  have hl1_op : ∫ z, |condExpFn μX gHat d z - condExpFn μX g₀ d z| ∂PZ ≤ r_G * y ^ γ := by
    have hmem : MemLp (fun z ↦ condExpFn μX gHat d z - condExpFn μX g₀ d z) 2 PZ :=
      MemLp.of_bound ((measurable_condExpFn μX hgHat hd_m).sub
        (measurable_condExpFn μX hg₀ hd_m)).aestronglyMeasurable (4 * C_H)
        (ae_of_all PZ fun z ↦ (Real.norm_eq_abs _).trans_le (by
          have h1 := abs_condExpFn_le μX hgHat hd_m hd_b z
          have h2 := abs_condExpFn_le μX hg₀ hd_m hd_b z
          have h3 := abs_sub (condExpFn μX gHat d z) (condExpFn μX g₀ d z)
          linarith))
    exact (integral_abs_le_l2Norm hmem).trans hl2_op
  have hl2_ref : l2Norm PZ (fun z ↦ condExpFn μX gHat h₂ z - condExpFn μX g₀ h₂ z) ≤ C_H * r_G := by
    have h1 := (chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ hgHat hg₀_ub hgHat_ub hh₂ hb₂).1
    rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), l2Norm_sq]
    exact h1.trans ((mul_le_mul_of_nonneg_left hl1_dens (sq_nonneg _)).trans_eq (by ring))
  have hl2_Z : l2Norm PZ (condExpFn μX gHat d) ≤ y + r_G * y ^ γ := by
    have h1 := l2Norm_condExpFn_sub_le_tri μX PZ hg₀ hgHat hd_m hd_b
    change l2Norm PZ (condExpFn μX gHat d) ≤
      l2Norm (marginalXMeasure μX PZ g₀) d + l2Norm PZ _ at h1
    rw [hl2_X] at h1; exact h1.trans (add_le_add_right hl2_op y)
  have hc := stageTwo_excess_combine hCY hCH hδ (add_nonneg hy_nn (mul_nonneg hr hyγ_nn))
    hstage hl2_X hl2_Z hl1_op hl2_ref
  have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hα1
    (by positivity : 0 ≤ 64 * C_H)).trans_eq (mul_one _)) (by positivity : 0 ≤ δ * y + δ ^ 2)
  linarith

section OracleDecompTheorems

variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
  {g₀ gHat : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
  (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
  (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
  {C_G C_Y C_H α β r_G δ_val : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H)
  (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
  (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
    (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
  (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
  (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
    (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
  (hgHat_ub : ∀ x z, gHat x z ≤ C_G) (hr : 0 ≤ r_G) (hδ_val : 0 ≤ δ_val) {M : ℕ}
  {δ_H ε_H : Fin M → ℝ} (hδ_H : ∀ j, 0 ≤ δ_H j) {hCand hDagger : Fin M → 𝒳 → ℝ}
  {hRef hSel : 𝒳 → ℝ} (hm_cand : ∀ j, Measurable (hCand j))
  (hb_cand : ∀ j x, |hCand j x| ≤ C_H) (hm_dag : ∀ j, Measurable (hDagger j))
  (hb_dag : ∀ j x, |hDagger j x| ≤ C_H) (hm_ref : Measurable hRef) (hb_ref : ∀ x, |hRef x| ≤ C_H)
  (hm_sel : Measurable hSel) (hb_sel : ∀ x, |hSel x| ≤ C_H)
  (happrox : ∀ j, ‖toLpX μX PZ hg₀ (hm_dag j) (hb_dag j) -
    leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex‖ ≤ ε_H j)
  (href_le : ∀ j : Fin M,
    popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤ popTikhonovRisk μX PXYZ α g₀ 0 (hCand j))
  (htrain : ∀ j : Fin M,
    stageTwoExcessPred μX PZ PXYZ C_Y C_H α (δ_H j) g₀ gHat (hCand j) (hDagger j))
  (hval : stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ_val g₀ gHat hSel hRef)

include hgHat hCH hα hα1 hβ hsrc hgHat_ub hr hδ_val hδ_H hm_cand hb_cand hm_dag hb_dag
  hm_ref hb_ref happrox href_le htrain hval in
/-- Deterministic excess-risk-to-oracle-rate bridge under conditional MLE: combining the Stage-1
Hellinger bound, the Stage-2 training excess-risk bounds across all `M` candidate classes, and the
Stage-3 validation excess-risk bound against an oracle candidate `hRef` yields the exact oracle
rate simultaneously for every `j : Fin M` without incurring an extra `1 / α` factor on
`ε_H j ^ 2`. -/
theorem model_selection_oracle_decomp_mle {C₀ : ℝ} (hC₀ : 0 < C₀) (hCG : 0 ≤ C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hhell : condSqHellinger μX PZ g₀ gHat ≤ r_G ^ 2) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let K := Real.sqrt (C_G / C₀) + 1
    let C_op := (64 * (C_Y + 2 * C_H) * K) ^ 2 + 64 * (C_Y + 2 * C_H) +
      ((2 * C_Y + 8 * C_H) * K) ^ 2 + 1
    let C_ms := 168 * C_op * (1 + ‖w₀‖ ^ 2)
    ∀ j : Fin M, ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ C_ms *
      ((max (max r_G (δ_H j)) δ_val) ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + (ε_H j) ^ 2 / α) := by
  intro h₀ K C_op C_ms j
  let hAlpha := ContinuousLinearMap.iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := popTikhonov_oracle_quad_bounds μX PZ hg₀ PXYZ hjoint
    hCY hCH hY_bdd hex hα hα1 hβ hsrc (hm_cand j) (hb_cand j) (hm_dag j) (hb_dag j)
    hm_ref hb_ref hm_sel hb_sel (happrox j) (href_le j)
  let δ_j := max (max r_G (δ_H j)) δ_val
  let A₁ := 64 * (C_Y + 2 * C_H) * K; let A₂ := 64 * (C_Y + 2 * C_H)
  let A₃ := (2 * C_Y + 8 * C_H) * K
  have hrG_le : r_G ≤ δ_j := (le_max_left r_G (δ_H j)).trans (le_max_left _ δ_val)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁, K]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hA₃ : 0 ≤ A₃ := by dsimp [A₃, K]; positivity
  have hstep : ∀ {f₁ f₂ : 𝒳 → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
      (hb₁ : ∀ x, |f₁ x| ≤ C_H) (hb₂ : ∀ x, |f₂ x| ≤ C_H) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ δ_j),
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat f₁ f₂ →
      popTikhonovRisk μX PXYZ α g₀ 0 f₁ - popTikhonovRisk μX PXYZ α g₀ 0 f₂ ≤
        (A₁ * δ_j + A₃ * r_G) *
          (‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖) +
        A₂ * δ_j ^ 2 := fun {f₁ f₂} hf₁ hf₂ hb₁ hb₂ {δ} hδ0 hδ_le hs ↦ by
    have := stageTwo_mle_step_excess μX PZ hg₀ hgHat hC₀ hCG hCY hCH hα1 hδ0 hr hg₀_lb
      hgHat_ub hhell hf₁ hf₂ hb₁ hb₂ hs
    have htri : ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ≤
        ‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖ := by
      rw [show toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂ =
        (toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha) - (toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha) by abel]
      exact norm_sub_le _ _
    have := mul_le_mul (mul_le_mul_of_nonneg_left hδ_le hA₁) htri (norm_nonneg _)
      (mul_nonneg hA₁ (hr.trans hrG_le))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδ_le 2) hA₂
    have := mul_le_mul_of_nonneg_left htri (mul_nonneg hA₃ hr)
    dsimp [A₁, A₂, A₃] at *; linarith
  exact mle_oracle_algebra hα hα1 hr hrG_le (sq_nonneg ‖w₀‖) hA₂ hq1 hq2 hq3 hq4 hq5
    (hstep (hm_cand j) (hm_dag j) (hb_cand j) (hb_dag j) (hδ_H j)
      ((le_max_right r_G (δ_H j)).trans (le_max_left _ δ_val)) (htrain j))
    (hstep hm_sel hm_ref hb_sel hb_ref hδ_val (le_max_right _ δ_val) hval) hq6

include hgHat hCH hα hα1 hβ hsrc hgHat_ub hr hδ_val hδ_H hm_cand hb_cand hm_dag hb_dag
  hm_ref hb_ref happrox href_le htrain hval in
/-- Deterministic excess-risk-to-oracle-rate bridge under conditional `χ²`-MLE and `γ`-smoothness
(`0 ≤ γ ≤ 1`): combining the Stage-1 conditional `L¹`-density bound, Stage-2 training excess-risk
bounds across all `M` candidate classes, and the Stage-3 validation excess-risk bound against an
oracle candidate `hRef` yields the oracle rate simultaneously for every `j : Fin M` with
conjugate exponent `1 / (2 - γ)`. -/
theorem model_selection_oracle_decomp_chi2 {γ : ℝ} (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hl1_dens : condL1DensitySq μX PZ g₀ gHat ≤ r_G ^ 2)
    (hsm_tr : ∀ j x, |hCand j x - hDagger j x| ≤
      (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ hCand j w - hDagger j w)) ^ γ)
    (hsm_va : ∀ x, |hSel x - hRef x| ≤
      (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ hSel w - hRef w)) ^ γ) :
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let A₁ := 64 * (C_Y + 2 * C_H); let A₃ := 2 * C_H
    let B₀ := 2 * C_Y + 4 * C_H; let B₁ := 64 * (C_Y + C_H) + 2 * C_H
    ∀ j : Fin M,
      let δ_j := max (max r_G (δ_H j)) δ_val
      let C_op := A₁ ^ 2 + A₁ + A₃ ^ 2 + (B₀ + B₁ * δ_j) ^ 2 + 1
      let C_ms := 1024 * C_op * (1 + ‖w₀‖ ^ 2)
      ‖toLpX μX PZ hg₀ hm_sel hb_sel - h₀‖ ^ 2 ≤ C_ms * ((δ_j ^ 2 / α ^ 2) ^ (1 / (2 - γ)) +
        δ_j ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + (ε_H j) ^ 2 / α) := by
  intro h₀ A₁ A₃ B₀ B₁ j δ_j C_op C_ms
  let hAlpha := ContinuousLinearMap.iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := popTikhonov_oracle_quad_bounds μX PZ hg₀ PXYZ hjoint
    hCY hCH hY_bdd hex hα hα1 hβ hsrc (hm_cand j) (hb_cand j) (hm_dag j) (hb_dag j)
    hm_ref hb_ref hm_sel hb_sel (happrox j) (href_le j)
  have hrG_le : r_G ≤ δ_j := (le_max_left r_G (δ_H j)).trans (le_max_left _ δ_val)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₃ : 0 ≤ A₃ := by dsimp [A₃]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  let B₁_a : ℝ := 64 * (C_Y + C_H); let B₂_a : ℝ := 2 * C_H
  have hB₁a : 0 ≤ B₁_a := by dsimp [B₁_a]; positivity
  have hB₂a : 0 ≤ B₂_a := by dsimp [B₂_a]; positivity
  have hstep : ∀ {f₁ f₂ : 𝒳 → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
      (hb₁ : ∀ x, |f₁ x| ≤ C_H) (hb₂ : ∀ x, |f₂ x| ≤ C_H) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ δ_j),
      (∀ x, |f₁ x - f₂ x| ≤ (l2Norm (marginalXMeasure μX PZ g₀) (fun w ↦ f₁ w - f₂ w)) ^ γ) →
      stageTwoExcessPred μX PZ PXYZ C_Y C_H α δ g₀ gHat f₁ f₂ →
      popTikhonovRisk μX PXYZ α g₀ 0 f₁ - popTikhonovRisk μX PXYZ α g₀ 0 f₂ ≤
        (A₁ * δ_j + A₃ * r_G) *
          (‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖) +
        A₁ * δ_j ^ 2 + (B₀ + B₁_a * δ_j + B₂_a * r_G) * r_G *
          (‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ ^ γ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖ ^ γ) :=
    fun {f₁ f₂} hf₁ hf₂ hb₁ hb₂ {δ} hδ0 hδ_le hsm hs ↦ by
      have := stageTwo_chi2_step_excess μX PZ hg₀ hgHat hg₀_ub hgHat_ub hCY hCH hα1 hδ0 hr
        hl1_dens hf₁ hf₂ hb₁ hb₂ hsm hs
      have htri : ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ≤
          ‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖ := by
        rw [show toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂ =
          (toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha) - (toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha) by abel]
        exact norm_sub_le _ _
      have hrp : ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ^ γ ≤
          ‖toLpX μX PZ hg₀ hf₁ hb₁ - hAlpha‖ ^ γ + ‖toLpX μX PZ hg₀ hf₂ hb₂ - hAlpha‖ ^ γ :=
        (Real.rpow_le_rpow (norm_nonneg _) htri hγ0).trans
          (add_rpow_le_of_le_one (norm_nonneg _) (norm_nonneg _) hγ0 hγ1)
      have := mul_le_mul (mul_le_mul_of_nonneg_left hδ_le hA₁) htri (norm_nonneg _)
        (mul_nonneg hA₁ (hr.trans hrG_le))
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδ_le 2) hA₁
      have := mul_le_mul_of_nonneg_left htri (mul_nonneg hA₃ hr)
      have := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hδ_le hB₁a) B₀) (B₂_a * r_G)) hr)
        hrp (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (by positivity) hr)
      dsimp [A₁, A₃, B₀, B₁_a, B₂_a] at *; linarith
  exact chi2_oracle_algebra hα hα1 hγ0 hγ1 hr hrG_le (sq_nonneg ‖w₀‖)
    hA₁ hB₀ hB₁a hB₂a (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hq1 hq2 hq3 hq4 hq5
    (hstep (hm_cand j) (hm_dag j) (hb_cand j) (hb_dag j) (hδ_H j)
      ((le_max_right r_G (δ_H j)).trans (le_max_left _ δ_val)) (hsm_tr j) (htrain j))
    (hstep hm_sel hm_ref hb_sel hb_ref hδ_val (le_max_right _ δ_val) hsm_va hval) hq6

end OracleDecompTheorems

end OracleDecompositions

end Papers.arxiv_2403_04236
