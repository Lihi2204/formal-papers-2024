module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Convex-Domain Poincaré Variance Inequality on Affine-Isometric Slices

Analytical slice-variance foundation supporting the Active Subspace Method (ASM) mean-squared error
bound in Section 2.1 of `arXiv:2403.15678v1` (following Henri Poincaré 1890 and Paul G.
Constantine, *Active Subspaces*, SIAM, 2015), formalized in Lean under standard Lean axioms:

1. **Uniform probability measure and affine-isometric slice geometry**:
   Under the continuous uniform probability measure `ProbabilityTheory.cond MeasureTheory.volume K`
   on a bounded set `K` of positive Lebesgue measure, affine-isometric slices `{z | x₀ + φ z ∈ X}`
   of a convex bounded domain `X` remain convex, measurable, and bounded with diameter at most
   `Metric.diam X`.
2. **Convex-domain Poincaré variance inequalities**:
   Every continuously differentiable function `g : EuclideanSpace ℝ (Fin m) → ℝ` on a convex,
   measurable, bounded domain `K` of positive Lebesgue measure satisfies
   `Var[g; volume[|K]] ≤ (2 ^ m / 2) * (Metric.diam K) ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂volume[|K]]`
   (and hence also with prefactor `2 ^ m`), together with a one-dimensional specialization on
   `Set.Icc a b` (`a < b`).

## Main declarations

* `ActiveSubspace.isProbabilityMeasure_cond_volume`, `ActiveSubspace.integral_cond_volume_eq`,
  `ActiveSubspace.variance_cond_volume_eq`.
* `ActiveSubspace.measurableSet_slice`, `ActiveSubspace.convex_slice_and_diam_le`.
* `ActiveSubspace.setIntegral_sq_sub_avg_convex_le`,
  `ActiveSubspace.variance_uniformOn_convex_le_sharp`,
  `ActiveSubspace.variance_uniformOn_convex_le`,
  `ActiveSubspace.variance_uniformOn_Icc_le`.

## Source correspondence

* Analytical Poincaré slice variance inequality supporting `\label{thm:errbound}`
  (`draft.tex:195-207` of `arXiv:2403.15678v1`; citing Paul G. Constantine, *Active Subspaces*,
  SIAM, 2015, Lemma 3.9 and Theorem 4.7).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise ProbabilityTheory

namespace Papers.arxiv_2403_15678

namespace ActiveSubspace

/-! ### Uniform probability measure and affine-isometric slice geometry -/

section UniformAndSlice

/-- Conditioning Lebesgue `volume` on a bounded set of positive volume yields a probability
measure. -/
theorem isProbabilityMeasure_cond_volume {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} (hK_bdd : Bornology.IsBounded K) (hK_pos : 0 < volume K) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite hK_pos.ne' hK_bdd.measure_lt_top.ne

/-- Integration against the conditioned Lebesgue probability measure `volume[|K]` equals the
normalized set integral `(volume.real K)⁻¹ • ∫ z in K, h z`. -/
theorem integral_cond_volume_eq {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (h : E → F) :
    ∫ z, h z ∂(ProbabilityTheory.cond volume K) = (volume.real K)⁻¹ • ∫ z in K, h z := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real]

private lemma memLp_restrict_of_continuous_isBounded {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} (hK_bdd : Bornology.IsBounded K) {f : E → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict K) := by
  have hc : IsCompact (closure K) := hK_bdd.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (closure K)) := ⟨by simp [hc.measure_lt_top]⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hcl : MemLp f p (volume.restrict (closure K)) :=
    MemLp.of_bound hf.aestronglyMeasurable C
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC)
  exact hcl.mono_measure (Measure.restrict_mono subset_closure le_rfl)

private lemma integrable_prod_restrict_of_continuous {α β : Type*}
    [PseudoMetricSpace α] [ProperSpace α] [MeasureSpace α] [BorelSpace α]
    [IsFiniteMeasureOnCompacts (volume : Measure α)]
    [PseudoMetricSpace β] [ProperSpace β] [MeasureSpace β] [BorelSpace β]
    [IsFiniteMeasureOnCompacts (volume : Measure β)]
    {s : Set α} {t : Set β} (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    {f : α × β → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict s).prod (volume.restrict t)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_isBounded (hs.prod ht) hf 1)

private lemma memLp_cond_of_continuous {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} (hK_bdd : Bornology.IsBounded K) {f : E → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (ProbabilityTheory.cond volume K) := by
  have h1 : MemLp f p (volume.restrict K) :=
    memLp_restrict_of_continuous_isBounded hK_bdd hf p
  by_cases h0 : (volume K)⁻¹ = ∞
  · have hv0 : volume K = 0 := ENNReal.inv_eq_top.mp h0
    have hcond0 : ProbabilityTheory.cond volume K = 0 := by
      simp [ProbabilityTheory.cond, hv0]
    rw [hcond0]
    exact memLp_measure_zero
  · exact h1.smul_measure h0

/-- For a continuously differentiable function `g` on `EuclideanSpace ℝ (Fin m)`, its variance
under `volume[|K]` equals the normalized set integral of squared deviations from its mean on `K`. -/
theorem variance_cond_volume_eq {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g) :
    ProbabilityTheory.variance g (ProbabilityTheory.cond volume K) =
      (volume.real K)⁻¹ *
        ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2 := by
  have hgm : AEMeasurable g (ProbabilityTheory.cond volume K) :=
    hg.continuous.measurable.aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hgm, integral_cond_volume_eq, integral_cond_volume_eq]
  simp only [smul_eq_mul]

/-- Preimage of a measurable set `X` under an affine-isometric embedding `z ↦ x₀ + φ z` is
measurable. -/
theorem measurableSet_slice {m D : ℕ} {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX_meas : MeasurableSet X) (x₀ : EuclideanSpace ℝ (Fin D))
    (φ : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin m) | x₀ + φ z ∈ X} :=
  (continuous_const.add φ.continuous).measurable hX_meas

/-- Given a convex bounded set `X` in `EuclideanSpace ℝ (Fin D)`, a base vector `x₀`, and a linear
isometry `φ`, the affine slice `{z | x₀ + φ z ∈ X}` is convex and bounded with diameter at most
`Metric.diam X`. -/
theorem convex_slice_and_diam_le {m D : ℕ} {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (x₀ : EuclideanSpace ℝ (Fin D))
    (φ : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin m) | x₀ + φ z ∈ X} ∧
      Bornology.IsBounded {z : EuclideanSpace ℝ (Fin m) | x₀ + φ z ∈ X} ∧
      Metric.diam {z : EuclideanSpace ℝ (Fin m) | x₀ + φ z ∈ X} ≤ Metric.diam X := by
  have hdist : ∀ z₁ z₂, dist z₁ z₂ = dist (x₀ + φ z₁) (x₀ + φ z₂) := by
    intro z₁ z₂
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub, φ.norm_map]
  refine ⟨?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    have hlin : x₀ + φ (a • z₁ + b • z₂) = a • (x₀ + φ z₁) + b • (x₀ + φ z₂) := by
      calc
        x₀ + φ (a • z₁ + b • z₂) = (a + b) • x₀ + (a • φ z₁ + b • φ z₂) := by
          rw [hab, one_smul, map_add, map_smul, map_smul]
        _ = a • (x₀ + φ z₁) + b • (x₀ + φ z₂) := by
          rw [add_smul, smul_add, smul_add]
          abel
    rw [hlin]
    exact hX_conv hz₁ hz₂ ha hb hab
  · rw [Metric.isBounded_iff] at hX_bdd ⊢
    obtain ⟨C, hC⟩ := hX_bdd
    refine ⟨C, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [hdist z₁ z₂]
    exact hC hz₁ hz₂
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [hdist z₁ z₂]
    exact Metric.dist_le_diam_of_mem hX_bdd hz₁ hz₂

end UniformAndSlice

/-! ### Henri Poincaré's convex-domain variance inequality -/

section Poincare

private lemma variance_eq_half_double_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ProbabilityTheory.variance g μ = (1 / 2 : ℝ) * ∫ z, ∫ z', (g z - g z') ^ 2 ∂μ ∂μ := by
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hg2 : Integrable (fun z ↦ (g z - μ[g]) ^ 2) μ := by
    have hsub : MemLp (fun z ↦ g z - μ[g]) 2 μ := hg.sub (memLp_const _)
    simpa [pow_two] using hsub.integrable_sq
  have h_inner : ∀ z, ∫ z', (g z - g z') ^ 2 ∂μ =
      (g z - μ[g]) ^ 2 + ProbabilityTheory.variance g μ := by
    intro z
    let c := g z - μ[g]
    have h_lin : Integrable (fun z' ↦ 2 * c * (g z' - μ[g])) μ :=
      (hg1.sub (integrable_const _)).const_mul (2 * c)
    have h_sub_int : Integrable (fun z' ↦ c ^ 2 - 2 * c * (g z' - μ[g])) μ :=
      (integrable_const (c ^ 2)).sub h_lin
    calc
      ∫ z', (g z - g z') ^ 2 ∂μ
        = ∫ z', ((c ^ 2 - 2 * c * (g z' - μ[g])) + (g z' - μ[g]) ^ 2) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
          dsimp only [c]
          ring
      _ = (∫ z', (c ^ 2 - 2 * c * (g z' - μ[g])) ∂μ) + ∫ z', (g z' - μ[g]) ^ 2 ∂μ :=
          integral_add h_sub_int hg2
      _ = (∫ _, c ^ 2 ∂μ) - (∫ z', 2 * c * (g z' - μ[g]) ∂μ) + ∫ z', (g z' - μ[g]) ^ 2 ∂μ := by
          rw [integral_sub (integrable_const (c ^ 2)) h_lin]
      _ = c ^ 2 + ProbabilityTheory.variance g μ := by
          rw [integral_const, integral_const_mul, integral_sub hg1 (integrable_const _),
            integral_const]
          simp [ProbabilityTheory.variance_eq_integral hg.aemeasurable]
  simp_rw [h_inner]
  rw [integral_add hg2 (integrable_const _), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul,
    ← ProbabilityTheory.variance_eq_integral hg.aemeasurable]
  ring

private lemma sq_intervalIntegral_zero_one_le {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..1, φ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (φ t) ^ 2 := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, φ t
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (φ t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (φ t - c) ^ 2) = fun t ↦ ((φ t) ^ 2 - 2 * c * φ t) + c ^ 2 := by
    ext t
    ring
  have hi1 : IntervalIntegrable (fun t ↦ (φ t) ^ 2) volume 0 1 :=
    (hφ.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t ↦ 2 * c * φ t) volume 0 1 :=
    (continuous_const.mul hφ).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 1 :=
    intervalIntegrable_const
  rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ t in (0 : ℝ)..1, φ t ^ 2) - 2 * c * c + c ^ 2 at hnonneg
  nlinarith

private lemma sq_sub_le_norm_sq_mul_intervalIntegral {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g)
    (z z' : EuclideanSpace ℝ (Fin m)) :
    (g z - g z') ^ 2 ≤
      ‖z - z'‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g ((1 - t) • z' + t • z)‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ (1 - t) • z' + t • z
  have hγ_cont : Continuous γ := by fun_prop
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (z - z')) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • z') ((-1 : ℝ) • z') t :=
      ((hasDerivAt_id t).const_sub 1).smul_const z'
    have h2 : HasDerivAt (fun s : ℝ ↦ s • z) ((1 : ℝ) • z) t :=
      (hasDerivAt_id t).smul_const z
    have hγ : HasDerivAt γ (z - z') t := by
      convert h1.add h2 using 1
      simp [sub_eq_add_neg, add_comm]
    exact (hg_diff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hcont_d : Continuous (fun t : ℝ ↦ fderiv ℝ g (γ t) (z - z')) :=
    (hfderiv_cont.comp hγ_cont).clm_apply continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ g (γ t) (z - z') = g z - g z' := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont_d.intervalIntegrable 0 1)
    simpa [γ] using h
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖fderiv ℝ g (γ t)‖) :=
    (hfderiv_cont.comp hγ_cont).norm
  have habs : |g z - g z'| ≤ ‖z - z'‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖ := by
    calc
      |g z - g z'| = ‖∫ t in (0 : ℝ)..1, fderiv ℝ g (γ t) (z - z')‖ := by
        rw [hftc, Real.norm_eq_abs]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t) (z - z')‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖ * ‖z - z'‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_d.norm.intervalIntegrable 0 1)
          ((hcont_norm.mul continuous_const).intervalIntegrable 0 1)
          fun t _ ↦ ContinuousLinearMap.le_opNorm _ _
      _ = ‖z - z'‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖ := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
  have hInt_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  calc
    (g z - g z') ^ 2 = |g z - g z'| ^ 2 := (sq_abs _).symm
    _ ≤ (‖z - z'‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ‖z - z'‖ ^ 2 * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖) ^ 2 := mul_pow _ _ 2
    _ ≤ ‖z - z'‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ g (γ t)‖ ^ 2 := by
      gcongr
      exact sq_intervalIntegral_zero_one_le hcont_norm

private lemma setIntegral_affine_convex_le {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_bdd : Bornology.IsBounded K)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF_cont : Continuous F) (hF_nonneg : ∀ u, 0 ≤ F u)
    (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 1 / 2 ≤ r)
    (hsub : ∀ x ∈ K, r • x + c ∈ K) :
    ∫ x in K, F (r • x + c) ≤ (2 : ℝ) ^ m * ∫ u in K, F u := by
  have hr_pos : 0 < r := by linarith
  have hstep1 : ∫ x in K, F (r • x + c) =
      (r ^ m)⁻¹ * ∫ y in r • K, F (y + c) := by
    have h := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ F (y + c)) K hr_pos
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using h
  have hstep2 : ∫ y in r • K, F (y + c) = ∫ u in (MeasurableEquiv.addRight c) '' (r • K), F u := by
    have hmp : MeasurePreserving (MeasurableEquiv.addRight c) volume volume :=
      measurePreserving_add_right volume c
    have heq : (MeasurableEquiv.addRight c) ⁻¹' ((MeasurableEquiv.addRight c) '' (r • K)) =
        r • K := (MeasurableEquiv.addRight c).toEquiv.preimage_image (r • K)
    calc
      ∫ y in r • K, F (y + c)
        = ∫ y in (MeasurableEquiv.addRight c) ⁻¹' ((MeasurableEquiv.addRight c) '' (r • K)),
            F (MeasurableEquiv.addRight c y) := by rw [heq]; rfl
      _ = ∫ u in (MeasurableEquiv.addRight c) '' (r • K), F u ∂(volume.map
            (MeasurableEquiv.addRight c)) := (setIntegral_map_equiv _ _ _).symm
      _ = ∫ u in (MeasurableEquiv.addRight c) '' (r • K), F u := by rw [hmp.map_eq]
  have himg_sub : (MeasurableEquiv.addRight c) '' (r • K) ⊆ K := by
    rintro u ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact hsub x hx
  have hF_int : IntegrableOn F K volume :=
    memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_isBounded hK_bdd hF_cont 1)
  have hstep3 : ∫ u in (MeasurableEquiv.addRight c) '' (r • K), F u ≤ ∫ u in K, F u :=
    setIntegral_mono_set hF_int (Filter.Eventually.of_forall hF_nonneg)
      (Filter.Eventually.of_forall fun u hu ↦ himg_sub hu)
  have hr_pow : ((2 : ℝ) ^ m)⁻¹ ≤ r ^ m := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) m
  have hinv_le : (r ^ m)⁻¹ ≤ (2 : ℝ) ^ m := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    exact (inv_le_comm₀ (pow_pos hr_pos m) h2pos).mpr (by simpa using hr_pow)
  have hInt_nonneg : 0 ≤ ∫ u in K, F u := setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall hF_nonneg)
  rw [hstep1, hstep2]
  calc
    (r ^ m)⁻¹ * ∫ u in (MeasurableEquiv.addRight c) '' (r • K), F u
      ≤ (r ^ m)⁻¹ * ∫ u in K, F u :=
        mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr (pow_nonneg hr_pos.le m))
    _ ≤ (2 : ℝ) ^ m * ∫ u in K, F u :=
        mul_le_mul_of_nonneg_right hinv_le hInt_nonneg

private lemma setIntegral_half_convex_le {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_bdd : Bornology.IsBounded K)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF_cont : Continuous F) (hF_nonneg : ∀ u, 0 ≤ F u)
    {a b : ℝ} (hab : a ≤ b) {r : ℝ → ℝ} (hr_cont : Continuous r)
    {c : ℝ → EuclideanSpace ℝ (Fin m)} (hc_cont : Continuous c)
    (hr_half : ∀ t ∈ Icc a b, 1 / 2 ≤ r t)
    (hsub : ∀ t ∈ Icc a b, ∀ x ∈ K, r t • x + c t ∈ K) :
    IntegrableOn (fun x ↦ ∫ t in a..b, F (r t • x + c t)) K volume ∧
      ∫ x in K, (∫ t in a..b, F (r t • x + c t)) ≤
        (b - a) * (2 : ℝ) ^ m * ∫ u in K, F u := by
  have hcont_tx : Continuous (Function.uncurry fun t x ↦ F (r t • x + c t)) :=
    hF_cont.comp (((hr_cont.comp continuous_fst).smul continuous_snd).add
      (hc_cont.comp continuous_fst))
  have hbdd_Ioc : Bornology.IsBounded (Ioc a b) := Metric.isBounded_Ioc a b
  have hbdd_uIoc : Bornology.IsBounded (uIoc a b) := by
    rw [uIoc_of_le hab]
    exact hbdd_Ioc
  have hprod_Ioc := integrable_prod_restrict_of_continuous hbdd_Ioc hK_bdd hcont_tx
  refine ⟨hprod_Ioc.integral_prod_right.congr (Filter.Eventually.of_forall fun x ↦
    (intervalIntegral.integral_of_le hab).symm), ?_⟩
  have hswap : ∫ x in K, (∫ t in a..b, F (r t • x + c t)) =
      ∫ t in a..b, ∫ x in K, F (r t • x + c t) :=
    (intervalIntegral_integral_swap
      (integrable_prod_restrict_of_continuous hbdd_uIoc hK_bdd hcont_tx)).symm
  rw [hswap]
  have hmono : ∫ t in a..b, ∫ x in K, F (r t • x + c t) ≤
      ∫ _ in a..b, ((2 : ℝ) ^ m * ∫ u in K, F u) := by
    refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun t ht ↦
      setIntegral_affine_convex_le hK_bdd hF_cont hF_nonneg (c t) (hr_half t ht) (hsub t ht)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hprod_Ioc.integral_prod_left
  have hconst : ∫ _ in a..b, ((2 : ℝ) ^ m * ∫ u in K, F u) =
      (b - a) * (2 : ℝ) ^ m * ∫ u in K, F u := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
  exact hmono.trans_eq hconst

private lemma integrable_prod_intervalIntegral {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_bdd : Bornology.IsBounded K)
    {H : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hH_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      H p.1 p.2.1 p.2.2))
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ∫ t in a..b, H t p.1 p.2) ((volume.restrict K).prod (volume.restrict K)) := by
  have h3 : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
      H q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc a b)).prod ((volume.restrict K).prod (volume.restrict K))) := by
    rw [Measure.prod_restrict K K, ← Measure.volume_eq_prod]
    exact integrable_prod_restrict_of_continuous (Metric.isBounded_Ioc a b)
      (hK_bdd.prod hK_bdd) hH_cont
  exact h3.integral_prod_right.congr (Filter.Eventually.of_forall fun p ↦
    (intervalIntegral.integral_of_le hab).symm)

/-- Lebesgue set-integral Poincaré inequality on a bounded convex measurable domain
`K ⊆ EuclideanSpace ℝ (Fin m)` of positive volume. -/
theorem setIntegral_sq_sub_avg_convex_le {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_conv : Convex ℝ K)
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K) (hK_pos : 0 < volume K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2 ≤
      (2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 * ∫ z in K, ‖fderiv ℝ g z‖ ^ 2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume K) :=
    isProbabilityMeasure_cond_volume hK_bdd hK_pos
  have hg_lp : MemLp g 2 (ProbabilityTheory.cond volume K) :=
    memLp_cond_of_continuous hK_bdd hg.continuous 2
  let F : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ‖fderiv ℝ g u‖ ^ 2
  have hF_cont : Continuous F := (hg.continuous_fderiv one_ne_zero).norm.pow 2
  have hF_nonneg : ∀ u, 0 ≤ F u := fun _ ↦ sq_nonneg _
  have hK_fin : volume K < ∞ := hK_bdd.measure_lt_top
  have hv_pos : 0 < volume.real K := ENNReal.toReal_pos hK_pos.ne' hK_fin.ne
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_fin]⟩
  let H : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun t z z' ↦ F ((1 - t) • z' + t • z)
  have hH_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      H p.1 p.2.1 p.2.2) := hF_cont.comp (by fun_prop)
  have hpt : ∀ z ∈ K, ∀ z' ∈ K, (g z - g z') ^ 2 ≤
      Metric.diam K ^ 2 * ((∫ t in (0 : ℝ)..(1 / 2), H t z z') +
        ∫ t in (1 / 2 : ℝ)..1, H t z z') := by
    intro z hz z' hz'
    have hdiam : ‖z - z'‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hK_bdd hz hz'
    have hInt_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, H t z z' :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hF_nonneg _
    have hsplit : ∫ t in (0 : ℝ)..1, H t z z' =
        (∫ t in (0 : ℝ)..(1 / 2), H t z z') + ∫ t in (1 / 2 : ℝ)..1, H t z z' := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (hF_cont.comp (by fun_prop)).intervalIntegrable 0 (1 / 2)
      · exact (hF_cont.comp (by fun_prop)).intervalIntegrable (1 / 2) 1
    calc
      (g z - g z') ^ 2 ≤ ‖z - z'‖ ^ 2 * ∫ t in (0 : ℝ)..1, H t z z' :=
        sq_sub_le_norm_sq_mul_intervalIntegral hg z z'
      _ ≤ Metric.diam K ^ 2 * ∫ t in (0 : ℝ)..1, H t z z' := by gcongr
      _ = Metric.diam K ^ 2 * ((∫ t in (0 : ℝ)..(1 / 2), H t z z') +
          ∫ t in (1 / 2 : ℝ)..1, H t z z') := by rw [hsplit]
  have h_half1 : ∀ z ∈ K,
      IntegrableOn (fun z' ↦ ∫ t in (0 : ℝ)..(1 / 2), H t z z') K volume ∧
      ∫ z' in K, (∫ t in (0 : ℝ)..(1 / 2), H t z z') ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u := by
    intro z hz
    simpa only [sub_zero] using setIntegral_half_convex_le hK_bdd hF_cont hF_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (r := fun t ↦ 1 - t) (by fun_prop)
      (c := fun t ↦ t • z) (by fun_prop) (fun t ht ↦ by linarith [ht.2])
      (fun t ht z' hz' ↦ hK_conv hz' hz (by linarith [ht.2]) ht.1 (by ring))
  have h_half2 : ∀ z' ∈ K,
      ∫ z in K, (∫ t in (1 / 2 : ℝ)..1, H t z z') ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u := by
    intro z' hz'
    have h := (setIntegral_half_convex_le hK_bdd hF_cont hF_nonneg
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (r := fun t ↦ t) continuous_id
      (c := fun t ↦ (1 - t) • z') (by fun_prop) (fun _ ht ↦ ht.1)
      (fun t ht z hz ↦ hK_conv hz hz' (by linarith [ht.1]) (by linarith [ht.2]) (by ring))).2
    have heq : (fun z ↦ ∫ t in (1 / 2 : ℝ)..1, H t z z') =
        fun z ↦ ∫ t in (1 / 2 : ℝ)..1, F (t • z + (1 - t) • z') := by
      ext z
      simp [H, add_comm]
    rw [heq]
    have hnum : (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u =
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u := by ring
    exact h.trans_eq hnum
  have hI1_int := integrable_prod_intervalIntegral hK_bdd hH_cont (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hI2_int := integrable_prod_intervalIntegral hK_bdd hH_cont (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hdiff_int := integrable_prod_restrict_of_continuous hK_bdd hK_bdd
    (((hg.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)).pow 2)
  have hdouble : ∫ z in K, ∫ z' in K, (g z - g z') ^ 2 ≤
      Metric.diam K ^ 2 * (volume.real K * ((2 : ℝ) ^ m * ∫ u in K, F u)) := by
    have houter1 : IntegrableOn (fun z ↦ ∫ z' in K, ∫ t in (0 : ℝ)..(1 / 2), H t z z') K volume :=
      hI1_int.integral_prod_left
    have houter2 : IntegrableOn (fun z ↦ ∫ z' in K, ∫ t in (1 / 2 : ℝ)..1, H t z z') K volume :=
      hI2_int.integral_prod_left
    have hle1 : ∫ z in K, ∫ z' in K, (g z - g z') ^ 2 ≤
        Metric.diam K ^ 2 * ((∫ z in K, ∫ z' in K, ∫ t in (0 : ℝ)..(1 / 2), H t z z') +
          ∫ z in K, ∫ z' in K, ∫ t in (1 / 2 : ℝ)..1, H t z z') := by
      rw [← integral_add houter1 houter2, ← integral_const_mul]
      refine setIntegral_mono_on hdiff_int.integral_prod_left
        ((houter1.add houter2).const_mul _) hK_meas fun z hz ↦ ?_
      have hI1_z := (h_half1 z hz).1
      have hI2_z : IntegrableOn (fun z' ↦ ∫ t in (1 / 2 : ℝ)..1, H t z z') K volume := by
        have hcont_tz' : Continuous (Function.uncurry fun t z' ↦ H t z z') :=
          hF_cont.comp (by fun_prop)
        exact (integrable_prod_restrict_of_continuous (Metric.isBounded_Ioc (1 / 2) 1) hK_bdd
          hcont_tz').integral_prod_right.congr (Filter.Eventually.of_forall fun z' ↦
            (intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).symm)
      rw [← integral_add hI1_z hI2_z, ← integral_const_mul]
      refine setIntegral_mono_on ?_ ((hI1_z.add hI2_z).const_mul _) hK_meas
        fun z' hz' ↦ hpt z hz z' hz'
      exact memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_isBounded hK_bdd
        ((continuous_const.sub hg.continuous).pow 2) 1)
    have hb1 : ∫ z in K, ∫ z' in K, (∫ t in (0 : ℝ)..(1 / 2), H t z z') ≤
        volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) := by
      calc
        ∫ z in K, ∫ z' in K, (∫ t in (0 : ℝ)..(1 / 2), H t z z')
          ≤ ∫ _ in K, ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) :=
            setIntegral_mono_on houter1 (integrableOn_const hK_fin.ne) hK_meas
              fun z hz ↦ (h_half1 z hz).2
        _ = volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) := by simp
    have hb2 : ∫ z in K, ∫ z' in K, (∫ t in (1 / 2 : ℝ)..1, H t z z') ≤
        volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) := by
      rw [integral_integral_swap hI2_int]
      calc
        ∫ z' in K, ∫ z in K, (∫ t in (1 / 2 : ℝ)..1, H t z z')
          ≤ ∫ _ in K, ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) :=
            setIntegral_mono_on hI2_int.swap.integral_prod_left
              (integrableOn_const hK_fin.ne) hK_meas h_half2
        _ = volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) := by simp
    calc
      ∫ z in K, ∫ z' in K, (g z - g z') ^ 2
        ≤ Metric.diam K ^ 2 * ((∫ z in K, ∫ z' in K, ∫ t in (0 : ℝ)..(1 / 2), H t z z') +
            ∫ z in K, ∫ z' in K, ∫ t in (1 / 2 : ℝ)..1, H t z z') := hle1
      _ ≤ Metric.diam K ^ 2 *
          (volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u) +
            volume.real K * ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ∫ u in K, F u)) := by gcongr
      _ = Metric.diam K ^ 2 * (volume.real K * ((2 : ℝ) ^ m * ∫ u in K, F u)) := by ring
  have hvar_eq1 := variance_cond_volume_eq K hg
  have hvar_eq2 : ProbabilityTheory.variance g (ProbabilityTheory.cond volume K) =
      (1 / 2 : ℝ) * ((volume.real K)⁻¹ * ((volume.real K)⁻¹ *
        ∫ z in K, ∫ z' in K, (g z - g z') ^ 2)) := by
    rw [variance_eq_half_double_integral hg_lp, integral_cond_volume_eq]
    simp_rw [integral_cond_volume_eq, smul_eq_mul]
    rw [integral_const_mul]
  have hv_ne : volume.real K ≠ 0 := hv_pos.ne'
  have hlhs_eq : ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2 =
      (1 / 2 : ℝ) * (volume.real K)⁻¹ * ∫ z in K, ∫ z' in K, (g z - g z') ^ 2 := by
    have h1 := hvar_eq1.symm.trans hvar_eq2
    calc
      ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2
        = volume.real K * ((volume.real K)⁻¹ *
            ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]
      _ = volume.real K * ((1 / 2 : ℝ) * ((volume.real K)⁻¹ * ((volume.real K)⁻¹ *
            ∫ z in K, ∫ z' in K, (g z - g z') ^ 2))) := by rw [h1]
      _ = (1 / 2 : ℝ) * (volume.real K * (volume.real K)⁻¹) * (volume.real K)⁻¹ *
            ∫ z in K, ∫ z' in K, (g z - g z') ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (volume.real K)⁻¹ * ∫ z in K, ∫ z' in K, (g z - g z') ^ 2 := by
          rw [mul_inv_cancel₀ hv_ne, mul_one]
  rw [hlhs_eq]
  calc
    (1 / 2 : ℝ) * (volume.real K)⁻¹ * ∫ z in K, ∫ z' in K, (g z - g z') ^ 2
      ≤ (1 / 2 : ℝ) * (volume.real K)⁻¹ *
          (Metric.diam K ^ 2 * (volume.real K * ((2 : ℝ) ^ m * ∫ u in K, F u))) := by gcongr
    _ = (2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 * ((volume.real K * (volume.real K)⁻¹) *
          ∫ u in K, F u) := by ring
    _ = (2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 * ∫ u in K, F u := by
        rw [mul_inv_cancel₀ hv_ne, one_mul]

/-- Sharp convex-domain Poincaré variance inequality on `EuclideanSpace ℝ (Fin m)` under the
uniform probability measure `ProbabilityTheory.cond MeasureTheory.volume K`:
`Var[g; volume[|K]] ≤ (2 ^ m / 2) * (Metric.diam K) ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂volume[|K]]`. -/
theorem variance_uniformOn_convex_le_sharp {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_conv : Convex ℝ K)
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K) (hK_pos : 0 < volume K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g) :
    ProbabilityTheory.variance g (ProbabilityTheory.cond volume K) ≤
      (2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 *
        ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂(ProbabilityTheory.cond volume K) := by
  rw [variance_cond_volume_eq K hg, integral_cond_volume_eq, smul_eq_mul]
  have h := setIntegral_sq_sub_avg_convex_le hK_conv hK_meas hK_bdd hK_pos hg
  have hv_nonneg : 0 ≤ (volume.real K)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  calc
    (volume.real K)⁻¹ * ∫ z in K, (g z - (volume.real K)⁻¹ * ∫ z' in K, g z') ^ 2
      ≤ (volume.real K)⁻¹ *
          ((2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 * ∫ z in K, ‖fderiv ℝ g z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h hv_nonneg
    _ = (2 : ℝ) ^ m / 2 * Metric.diam K ^ 2 *
          ((volume.real K)⁻¹ * ∫ z in K, ‖fderiv ℝ g z‖ ^ 2) := by ring

/-- Convex-domain Poincaré variance inequality on `EuclideanSpace ℝ (Fin m)` under the uniform
probability measure `ProbabilityTheory.cond MeasureTheory.volume K`:
`Var[g; volume[|K]] ≤ 2 ^ m * (Metric.diam K) ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂volume[|K]]`. -/
theorem variance_uniformOn_convex_le {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_conv : Convex ℝ K)
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K) (hK_pos : 0 < volume K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g) :
    ProbabilityTheory.variance g (ProbabilityTheory.cond volume K) ≤
      (2 : ℝ) ^ m * Metric.diam K ^ 2 *
        ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂(ProbabilityTheory.cond volume K) := by
  refine (variance_uniformOn_convex_le_sharp hK_conv hK_meas hK_bdd hK_pos hg).trans ?_
  have hInt : 0 ≤ ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂(ProbabilityTheory.cond volume K) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : (2 : ℝ) ^ m / 2 ≤ (2 : ℝ) ^ m := half_le_self (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hInt

private lemma sq_sub_le_sub_mul_intervalIntegral_Icc {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u ≤ v) :
    (g v - g u) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv g t) ^ 2 := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hd_cont : Continuous (deriv g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (sub_nonneg.mpr hab)
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  · have hvu_pos : 0 < v - u := sub_pos.mpr huv_lt
    have hftc : ∫ t in u..v, deriv g t = g v - g u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hgd t).hasDerivAt) (hd_cont.intervalIntegrable u v)
    let c : ℝ := (g v - g u) / (v - u)
    have hnonneg : 0 ≤ ∫ t in u..v, (deriv g t - c) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (deriv g t - c) ^ 2) =
        fun t ↦ ((deriv g t) ^ 2 - 2 * c * deriv g t) + c ^ 2 := by
      ext t
      ring
    have hi1 : IntervalIntegrable (fun t ↦ (deriv g t) ^ 2) volume u v :=
      (hd_cont.pow 2).intervalIntegrable u v
    have hi2 : IntervalIntegrable (fun t ↦ 2 * c * deriv g t) volume u v :=
      (continuous_const.mul hd_cont).intervalIntegrable u v
    rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hftc] at hnonneg
    simp only [smul_eq_mul] at hnonneg
    have hcs : (g v - g u) ^ 2 ≤ (v - u) * ∫ t in u..v, (deriv g t) ^ 2 := by
      have hc_eq : (v - u) * c = g v - g u := mul_div_cancel₀ _ hvu_pos.ne'
      have hmul : 0 ≤ (v - u) * ((∫ t in u..v, (deriv g t) ^ 2) -
          2 * c * (g v - g u) + (v - u) * c ^ 2) :=
        mul_nonneg hvu_pos.le hnonneg
      nlinarith
    have hmono : ∫ t in u..v, (deriv g t) ^ 2 ≤ ∫ t in a..b, (deriv g t) ^ 2 :=
      intervalIntegral.integral_mono_interval hu.1 huv hv.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hd_cont.pow 2).intervalIntegrable a b)
    have hInt_nonneg : 0 ≤ ∫ t in a..b, (deriv g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    calc
      (g v - g u) ^ 2 ≤ (v - u) * ∫ t in u..v, (deriv g t) ^ 2 := hcs
      _ ≤ (v - u) * ∫ t in a..b, (deriv g t) ^ 2 :=
        mul_le_mul_of_nonneg_left hmono hvu_pos.le
      _ ≤ (b - a) * ∫ t in a..b, (deriv g t) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hu.1, hv.2]) hInt_nonneg

/-- One-dimensional Poincaré variance inequality on a closed interval `Set.Icc a b` (`a < b`) under
the uniform probability measure `ProbabilityTheory.cond MeasureTheory.volume (Set.Icc a b)`. -/
theorem variance_uniformOn_Icc_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ProbabilityTheory.variance g (ProbabilityTheory.cond volume (Icc a b)) ≤
      (b - a) ^ 2 * ∫ x, (deriv g x) ^ 2 ∂(ProbabilityTheory.cond volume (Icc a b)) := by
  let μ := ProbabilityTheory.cond volume (Icc a b)
  have hb_bdd : Bornology.IsBounded (Icc a b) := Metric.isBounded_Icc a b
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [hvol]
    exact ENNReal.ofReal_pos.mpr hba_pos
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_volume hb_bdd hvol_pos
  have hg_lp : MemLp g 2 μ := memLp_cond_of_continuous hb_bdd hg.continuous 2
  rw [variance_eq_half_double_integral hg_lp]
  let M : ℝ := (b - a) * ∫ t in a..b, (deriv g t) ^ 2
  have hpt : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (g x - g y) ^ 2 ≤ M := by
    intro x hx y hy
    rcases le_total y x with hyx | hxy
    · exact sq_sub_le_sub_mul_intervalIntegral_Icc hab.le hg hy hx hyx
    · rw [← neg_sub, even_two.neg_pow]
      exact sq_sub_le_sub_mul_intervalIntegral_Icc hab.le hg hx hy hxy
  have hae_mem : ∀ᵐ x ∂μ, x ∈ Icc a b :=
    ProbabilityTheory.ae_cond_mem measurableSet_Icc
  have hinner_le : ∀ᵐ x ∂μ, ∫ y, (g x - g y) ^ 2 ∂μ ≤ M := by
    filter_upwards [hae_mem] with x hx
    have hint : Integrable (fun y ↦ (g x - g y) ^ 2) μ := by
      have hcont : Continuous (fun y ↦ (g x - g y) ^ 2) :=
        (continuous_const.sub hg.continuous).pow 2
      exact memLp_one_iff_integrable.mp (memLp_cond_of_continuous hb_bdd hcont 1)
    calc
      ∫ y, (g x - g y) ^ 2 ∂μ ≤ ∫ _, M ∂μ := by
        refine integral_mono_ae hint (integrable_const M) ?_
        filter_upwards [hae_mem] with y hy using hpt x hx y hy
      _ = M := by simp
  have houter_int : Integrable (fun x ↦ ∫ y, (g x - g y) ^ 2 ∂μ) μ := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (g p.1 - g p.2) ^ 2) (μ.prod μ) := by
      have hsub1 : MemLp (fun p : ℝ × ℝ ↦ g p.1) 2 (μ.prod μ) :=
        hg_lp.comp_fst μ
      have hsub2 : MemLp (fun p : ℝ × ℝ ↦ g p.2) 2 (μ.prod μ) :=
        hg_lp.comp_snd μ
      simpa [pow_two] using (hsub1.sub hsub2).integrable_sq
    exact hprod_int.integral_prod_left
  have hdouble : ∫ x, ∫ y, (g x - g y) ^ 2 ∂μ ∂μ ≤ M := by
    calc
      ∫ x, ∫ y, (g x - g y) ^ 2 ∂μ ∂μ ≤ ∫ _, M ∂μ :=
        integral_mono_ae houter_int (integrable_const M) hinner_le
      _ = M := by simp
  have hInt_eq : ∫ t in a..b, (deriv g t) ^ 2 =
      (b - a) * ∫ x, (deriv g x) ^ 2 ∂μ := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      integral_cond_volume_eq, Measure.real, hvol, ENNReal.toReal_ofReal hba_pos.le,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hba_pos.ne', one_mul]
  have hInt_nonneg : 0 ≤ ∫ x, (deriv g x) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc
    (1 / 2 : ℝ) * ∫ z, ∫ z', (g z - g z') ^ 2 ∂μ ∂μ
      ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = (1 / 2 : ℝ) * (b - a) ^ 2 * ∫ x, (deriv g x) ^ 2 ∂μ := by
        dsimp only [M]
        rw [hInt_eq]
        ring
    _ ≤ (b - a) ^ 2 * ∫ x, (deriv g x) ^ 2 ∂μ := by
        nlinarith [sq_nonneg (b - a)]

end Poincare
end ActiveSubspace

end Papers.arxiv_2403_15678

end
