module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.XRay

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hausdorff Continuity, Topology, and Convexity Stability of Radial Mean Bodies

This module establishes pointwise continuity of $\|\cdot\|_{R_p K}$ in the Hausdorff metric,
full-space continuity, compactness and connectedness of $R_p K$, equivalence of norm and body
convexity, and stability of convexity under Hausdorff limits.

## Main declarations

- **Hausdorff continuity**: `Papers.arxiv_2412_01475.tendsto_radialMeanNorm_of_hausdorff`.
- **Continuity, topology, and convexity stability**:
  `Papers.arxiv_2412_01475.continuous_radialMeanNorm`,
  `Papers.arxiv_2412_01475.isClosed_radialMeanBody`,
  `Papers.arxiv_2412_01475.isCompact_radialMeanBody`,
  `Papers.arxiv_2412_01475.isConnected_radialMeanBody`,
  `Papers.arxiv_2412_01475.mem_interior_radialMeanBody_of_lt_one`,
  `Papers.arxiv_2412_01475.convexOn_radialMeanNorm_iff_convex_radialMeanBody`,
  `Papers.arxiv_2412_01475.convexOn_radialMeanNorm_of_tendsto`,
  `Papers.arxiv_2412_01475.convex_radialMeanBody_of_tendsto`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_preliminaries}`, Lemma `\label{lem_approximation}`:
  `Papers.arxiv_2412_01475.tendsto_radialMeanNorm_of_hausdorff`.
- Section `\label{sec_cones}`, topological and approximation steps of Theorem `\label{thm_main}`:
  `Papers.arxiv_2412_01475.continuous_radialMeanNorm`,
  `Papers.arxiv_2412_01475.isClosed_radialMeanBody`,
  `Papers.arxiv_2412_01475.isCompact_radialMeanBody`,
  `Papers.arxiv_2412_01475.isConnected_radialMeanBody`,
  `Papers.arxiv_2412_01475.mem_interior_radialMeanBody_of_lt_one`,
  `Papers.arxiv_2412_01475.convexOn_radialMeanNorm_iff_convex_radialMeanBody`,
  `Papers.arxiv_2412_01475.convexOn_radialMeanNorm_of_tendsto`,
  `Papers.arxiv_2412_01475.convex_radialMeanBody_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

section ContinuityHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_inv_smul_self {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_smul_inv_smul_self {v : E} (hv : v ≠ 0) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

private lemma abs_mul_log_le {R u : ℝ} (hR : 1 ≤ R) (hu0 : 0 ≤ u) (huR : u ≤ 2 * R) :
    |u * Real.log u| ≤ 1 + 2 * R * |Real.log (2 * R)| := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp only [zero_mul, abs_zero]; positivity
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [abs_mul, abs_of_pos hu_pos, abs_of_nonpos (Real.log_nonpos hu_pos.le hu1)]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hinv
      have hprod := mul_le_mul_of_nonneg_left hinv hu_pos.le
      rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hprod
      linarith [show (0 : ℝ) ≤ 2 * R * |Real.log (2 * R)| by positivity]
    · rw [abs_mul, abs_of_pos hu_pos, abs_of_nonneg (Real.log_nonneg hu1.le)]
      linarith [mul_le_mul huR ((Real.log_le_log hu_pos huR).trans (le_abs_self _))
        (Real.log_nonneg hu1.le) (by linarith)]


end ContinuityHelpers

/-! ### Lemma 2: Hausdorff approximation continuity -/

section HausdorffHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma infDist_le_dist_toConvexBody {A B : Set E} (hA : IsConvexBody A)
    (hB : IsConvexBody B) {z : E} (hz : z ∈ A) :
    infDist z B ≤ dist hA.toConvexBody hB.toConvexBody := by
  rw [← ConvexBody.hausdorffDist_coe]
  exact infDist_le_hausdorffDist_of_mem (s := (hA.toConvexBody : Set E))
    (t := (hB.toConvexBody : Set E)) hz ConvexBody.hausdorffEDist_ne_top

private lemma abs_supportFun_sub_le_dist_mul_norm (K L : ConvexBody E) (f : StrongDual ℝ E) :
    |K.supportFun f - L.supportFun f| ≤ dist K L * ‖f‖ := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set g : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hg_mem : g ∈ closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hf_pos.ne']
    have hbdd : BddAbove ((fun φ : StrongDual ℝ E ↦ |K.supportFun φ - L.supportFun φ|) ''
        closedBall 0 1) := by
      refine ⟨sSup ((‖·‖) '' (K : Set E)) + sSup ((‖·‖) '' (L : Set E)), ?_⟩
      rintro _ ⟨φ, hφ, rfl⟩
      have hle : ∀ A : ConvexBody E, |A.supportFun φ| ≤ sSup ((‖·‖) '' (A : Set E)) := fun A ↦ by
        have := A.abs_supportFun_sub_le φ 0
        rw [ConvexBody.supportFun_zero_right, sub_zero, sub_zero] at this
        exact this.trans (mul_le_of_le_one_right A.sSup_norm_image_nonneg
          (mem_closedBall_zero_iff.mp hφ))
      exact (abs_sub _ _).trans (add_le_add (hle K) (hle L))
    have hdist_g : |K.supportFun g - L.supportFun g| ≤ dist K L :=
      ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub K L ▸ le_csSup hbdd ⟨g, hg_mem, rfl⟩
    conv_lhs => rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']]
    rw [K.supportFun_smul_of_nonneg g hf_pos.le, L.supportFun_smul_of_nonneg g hf_pos.le,
      ← mul_sub, abs_mul, abs_of_pos hf_pos, mul_comm (dist K L)]
    exact mul_le_mul_of_nonneg_left hdist_g hf_pos.le

private lemma closedBall_subset_of_dist_le [FiniteDimensional ℝ E] {K L : ConvexBody E}
    {p₀ : E} {r δ : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ) (hball : closedBall p₀ δ ⊆ (K : Set E))
    (hdist : dist L K ≤ δ - r) : closedBall p₀ r ⊆ (L : Set E) := by
  have hball' : ConvexBody.closedBall p₀ _ (hr.trans hrδ) ≤ K := by
    change (ConvexBody.closedBall p₀ _ (hr.trans hrδ) : Set E) ⊆ (K : Set E)
    rwa [ConvexBody.coe_closedBall]
  have hsub : ConvexBody.closedBall p₀ _ hr ≤ L := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    have hle_K := ConvexBody.le_iff_forall_supportFun_le.mp hball' f
    rw [ConvexBody.supportFun_closedBall] at hle_K ⊢
    have hKL : K.supportFun f - L.supportFun f ≤ (δ - r) * ‖f‖ :=
      (le_abs_self _).trans ((abs_supportFun_sub_le_dist_mul_norm K L f).trans (by
        rw [dist_comm]; exact mul_le_mul_of_nonneg_right hdist (norm_nonneg f)))
    linarith
  change (ConvexBody.closedBall p₀ _ hr : Set E) ⊆ (L : Set E) at hsub
  rwa [ConvexBody.coe_closedBall] at hsub

private lemma exists_uniform_closedBall_of_tendsto {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody)) :
    ∃ R : ℝ, 1 ≤ R ∧ K ⊆ closedBall (0 : E) R ∧ ∀ m, Kseq m ⊆ closedBall (0 : E) R := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  choose rf hrf using fun m : Fin N ↦ (hKseq m.1).isBounded.subset_closedBall (0 : E)
  have hfold_le : ∀ (s : Finset (Fin N)) (m : Fin N), m ∈ s → rf m ≤ s.fold max 0 rf := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _ hm; cases hm
    | @insert a s ha ih =>
      intro m hm; rw [Finset.fold_insert ha]
      exact (Finset.mem_insert.mp hm).elim (fun h ↦ h ▸ le_max_left _ _)
        fun hs ↦ (ih m hs).trans (le_max_right _ _)
  set R : ℝ := max (max (max R₀ 0 + 1) ((Finset.univ : Finset (Fin N)).fold max 0 rf)) 1
  have hR0_le : max R₀ 0 + 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R, le_max_right _ _,
    hR₀.trans (closedBall_subset_closedBall (by linarith [le_max_left R₀ 0])), fun m z hz ↦ ?_⟩
  by_cases hm : m < N
  · exact closedBall_subset_closedBall ((hfold_le Finset.univ ⟨m, hm⟩ (Finset.mem_univ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))) (hrf ⟨m, hm⟩ hz)
  · push Not at hm
    obtain ⟨w, hw, hzw⟩ := hK.isCompact.exists_infDist_eq_dist hK.nonempty z
    have hzw_lt := (hzw ▸ infDist_le_dist_toConvexBody (hKseq m) hK hz).trans_lt (hN m hm)
    have hw_le : ‖w‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hw)
    rw [mem_closedBall_zero_iff]
    have htri : ‖z‖ ≤ ‖w‖ + dist z w := by
      simpa [dist_eq_norm, add_sub_cancel] using norm_add_le w (z - w)
    linarith [le_max_left R₀ 0]

private lemma reflection_orth_unit_apply {w : E} (hw : ‖w‖ = 1) (z : E) :
    (ℝ ∙ w)ᗮ.reflection z = z - (2 * ⟪w, z⟫) • w := by
  have horth_mem : z - ⟪w, z⟫ • w ∈ (ℝ ∙ w)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self]
  have horth_proj : (ℝ ∙ w)ᗮ.starProjection z = z - ⟪w, z⟫ • w := by
    conv_lhs => rw [show z = (z - ⟪w, z⟫ • w) + ⟪w, z⟫ • w from (sub_add_cancel z _).symm]
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr horth_mem,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  rw [Submodule.reflection_apply, horth_proj, two_smul, sub_add_sub_comm]; module

private lemma exists_rotation_close_to_id {u₀ u : E} (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1)
    (hsum : u + u₀ ≠ 0) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T u₀ = u ∧
      ∀ z : E, ‖T.symm z - z‖ ≤ 4 * ‖‖u + u₀‖⁻¹ • (u + u₀) - u₀‖ * ‖z‖ := by
  have hns : 0 < ‖u + u₀‖ := norm_pos_iff.mpr hsum
  have he_unit : ‖‖u + u₀‖⁻¹ • (u + u₀)‖ = 1 := norm_inv_smul_self hsum
  let R₀ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u₀)ᗮ.reflection
  let R₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (‖u + u₀‖⁻¹ • (u + u₀)))ᗮ.reflection
  refine ⟨R₀.trans R₁, ?_, fun z ↦ ?_⟩
  · change R₁ (R₀ u₀) = u
    rw [show R₀ u₀ = -u₀ by
        dsimp only [R₀]; rw [reflection_orth_unit_apply hu₀, real_inner_self_eq_norm_sq, hu₀]
        norm_num; module]
    dsimp only [R₁]; rw [reflection_orth_unit_apply he_unit]
    have hsq : ‖u + u₀‖ ^ 2 = 2 * (1 + ⟪u, u₀⟫) := by rw [norm_add_sq_real, hu, hu₀]; ring
    have hinner : ⟪‖u + u₀‖⁻¹ • (u + u₀), -u₀⟫ = -‖u + u₀‖⁻¹ * (1 + ⟪u, u₀⟫) := by
      rw [real_inner_smul_left, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq, hu₀,
        one_pow]; ring
    have hcoeff : 2 * ⟪‖u + u₀‖⁻¹ • (u + u₀), -u₀⟫ * ‖u + u₀‖⁻¹ = -1 := by
      rw [hinner, show 2 * (-‖u + u₀‖⁻¹ * (1 + ⟪u, u₀⟫)) * ‖u + u₀‖⁻¹ =
          -(2 * (1 + ⟪u, u₀⟫)) / ‖u + u₀‖ ^ 2 by field_simp [hns.ne'],
        ← hsq, neg_div, div_self (pow_ne_zero 2 hns.ne')]
    rw [smul_smul, hcoeff, neg_one_smul]; abel
  · rw [show ‖(R₀.trans R₁).symm z - z‖ = ‖(R₀.trans R₁) z - z‖ by
        calc ‖(R₀.trans R₁).symm z - z‖ = ‖(R₀.trans R₁) ((R₀.trans R₁).symm z - z)‖ :=
              ((R₀.trans R₁).norm_map _).symm
          _ = ‖z - (R₀.trans R₁) z‖ := by rw [map_sub, (R₀.trans R₁).apply_symm_apply]
          _ = ‖(R₀.trans R₁) z - z‖ := norm_sub_rev z _]
    set w : E := R₀ z
    have hw_norm : ‖w‖ = ‖z‖ := R₀.norm_map z
    rw [show (R₀.trans R₁) z - z = R₁ w - R₀ w by
        change R₁ (R₀ z) - z = R₁ w - R₀ w
        rw [show R₀ w = z from Submodule.reflection_reflection (ℝ ∙ u₀)ᗮ z]]
    dsimp only [R₁, R₀]; rw [reflection_orth_unit_apply he_unit, reflection_orth_unit_apply hu₀]
    generalize ‖u + u₀‖⁻¹ • (u + u₀) = e at he_unit ⊢
    rw [show (w - (2 * ⟪e, w⟫) • e) - (w - (2 * ⟪u₀, w⟫) • u₀) =
        (2 : ℝ) • (⟪u₀ - e, w⟫ • u₀ + ⟪e, w⟫ • (u₀ - e)) by rw [inner_sub_left]; module,
      norm_smul, Real.norm_of_nonneg zero_le_two]
    have h1 : ‖⟪u₀ - e, w⟫ • u₀‖ ≤ ‖e - u₀‖ * ‖z‖ := by
      rw [norm_smul, hu₀, mul_one, Real.norm_eq_abs, ← hw_norm, norm_sub_rev]
      exact abs_real_inner_le_norm (u₀ - e) w
    have h2 : ‖⟪e, w⟫ • (u₀ - e)‖ ≤ ‖e - u₀‖ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e w) (norm_nonneg _)).trans_eq
        (by rw [he_unit, one_mul, hw_norm, mul_comm])
    linarith [norm_add_le (⟪u₀ - e, w⟫ • u₀) (⟪e, w⟫ • (u₀ - e))]

end HausdorffHelpers

section HausdorffContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_volumeReal_of_hausdorff {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody)) :
    Tendsto (fun m ↦ volume.real (Kseq m)) atTop (𝓝 (volume.real K)) := by
  obtain ⟨R, _, _, hKseqR⟩ := exists_uniform_closedBall_of_tendsto hK hKseq htend
  let bound : E → ℝ := (closedBall (0 : E) R).indicator fun _ ↦ 1
  have hdom := tendsto_integral_of_dominated_convergence bound
    (F := fun m ↦ (Kseq m).indicator fun _ : E ↦ (1 : ℝ))
    (f := K.indicator fun _ : E ↦ (1 : ℝ))
    (fun m ↦ aestronglyMeasurable_const.indicator (hKseq m).measurableSet)
    ((integrableOn_const (isCompact_closedBall (0 : E) R).measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet)
    (fun m ↦ .of_forall fun z ↦ by
      dsimp only [bound]
      by_cases hz : z ∈ Kseq m
      · rw [indicator_of_mem hz, indicator_of_mem (hKseqR m hz), norm_one]
      · rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    (mem_of_superset (compl_mem_ae_iff.mpr (hK.convex.addHaar_frontier volume)) fun z hzF ↦ by
      change Tendsto (fun m ↦ (Kseq m).indicator (fun _ ↦ (1 : ℝ)) z) atTop
        (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) z))
      by_cases hzK : z ∈ K
      · have hz_int : z ∈ interior K := by_contra fun hni ↦ hzF ⟨subset_closure hzK, hni⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htend δ hδ_pos)] with m hm
        have hz_mem : z ∈ Kseq m := closedBall_subset_of_dist_le le_rfl hδ_pos.le hδ_sub
          (by linarith) (mem_closedBall_self le_rfl)
        simp [hzK, hz_mem]
      · have hinf_pos := (hK.isClosed.notMem_iff_infDist_pos hK.nonempty).mp hzK
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htend (infDist z K) hinf_pos)]
          with m hm
        have hz_not : z ∉ Kseq m := fun hz_mem ↦
          not_lt_of_ge (infDist_le_dist_toConvexBody (hKseq m) hK hz_mem) hm
        simp [hzK, hz_not])
  have hvol_eq : ∀ (S : Set E), MeasurableSet S →
      ∫ z : E, S.indicator (fun _ ↦ (1 : ℝ)) z = volume.real S := fun S hS ↦ by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
  simpa only [hvol_eq (Kseq _) (hKseq _).measurableSet, hvol_eq K hK.measurableSet] using hdom

omit [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_radialFunAt_of_hausdorff {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody))
    {p₀ : E} (hp₀ : p₀ ∈ interior K) {u : E} (hu : ‖u‖ = 1) :
    Tendsto (fun m ↦ radialFunAt (Kseq m) p₀ u) atTop (𝓝 (radialFunAt K p₀ u)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  set r : ℝ := radialFunAt K p₀ u
  have hr_pos : 0 < r := radialFunAt_pos_of_mem_interior hK.isCompact hp₀ hu0
  have hp₀_ev : ∀ᶠ m in atTop, p₀ ∈ Kseq m := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    filter_upwards [eventually_ge_atTop N] with m hm
    exact closedBall_subset_of_dist_le le_rfl hδ_pos.le hδ_sub (by linarith [hN m hm])
      (mem_closedBall_self le_rfl)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q : E := p₀ + (r + ε / 2) • u
  have hq_not : q ∉ K := fun hqK ↦ by
    have := (add_smul_mem_iff_le_radialFunAt hK.isCompact hK.convex (interior_subset hp₀) hu0
      (by linarith : 0 ≤ r + ε / 2)).mp hqK
    linarith
  have hupper : ∀ᶠ m in atTop, radialFunAt (Kseq m) p₀ u < r + ε / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (infDist q K)
      ((hK.isClosed.notMem_iff_infDist_pos hK.nonempty).mp hq_not)
    filter_upwards [hp₀_ev, eventually_ge_atTop N] with m hp₀m hm
    by_contra hge; push Not at hge
    exact not_lt_of_ge (infDist_le_dist_toConvexBody (hKseq m) hK
      ((add_smul_mem_iff_le_radialFunAt (hKseq m).isCompact (hKseq m).convex hp₀m hu0
        (by linarith : 0 ≤ r + ε / 2)).mpr hge)) (hN m hm)
  have hlower : ∀ᶠ m in atTop, r - ε / 2 ≤ radialFunAt (Kseq m) p₀ u := by
    by_cases hεr : r ≤ ε / 2
    · exact Eventually.of_forall fun m ↦ by linarith [radialFunAt_nonneg (Kseq m) p₀ u]
    · push Not at hεr
      set t : ℝ := 1 - (ε / 2) / r
      have ht0 : 0 < t := by have := (div_lt_one hr_pos).mpr hεr; linarith
      have h1mt : 0 < 1 - t := by have := div_pos (half_pos hε) hr_pos; linarith
      have htr : t * r = r - ε / 2 := by dsimp only [t]; field_simp [hr_pos.ne']
      let w : E := p₀ + (r - ε / 2) • u
      have hw_ball : closedBall w ((1 - t) * δ) ⊆ K := by
        intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
        let a : E := p₀ + (1 - t)⁻¹ • (z - w)
        have ha_mem : a ∈ K := hδ_sub (by
          rw [mem_closedBall, dist_eq_norm]
          simp only [a, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr h1mt.le)]
          exact (inv_mul_le_iff₀ h1mt).mpr hz)
        have hcomb : (1 - t) • a + t • (p₀ + r • u) = z := by
          dsimp only [a, w]
          rw [smul_add, smul_smul, mul_inv_cancel₀ h1mt.ne', one_smul, smul_add, smul_smul, htr]
          have h1 : (1 - t) • p₀ + t • p₀ = p₀ := by rw [← add_smul, sub_add_cancel, one_smul]
          calc (1 - t) • p₀ + (z - (p₀ + (r - ε / 2) • u)) + (t • p₀ + (r - ε / 2) • u)
              = ((1 - t) • p₀ + t • p₀) + (z - (p₀ + (r - ε / 2) • u)) + (r - ε / 2) • u := by
                abel
            _ = z := by rw [h1]; abel
        exact hcomb ▸ hK.convex ha_mem (radialFunAt_smul_mem hK.isCompact (interior_subset hp₀) hu0)
          h1mt.le ht0.le (sub_add_cancel 1 t)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((1 - t) * δ) (mul_pos h1mt hδ_pos)
      filter_upwards [hp₀_ev, eventually_ge_atTop N] with m hp₀m hm
      have hw_mem : w ∈ Kseq m := closedBall_subset_of_dist_le le_rfl (mul_pos h1mt hδ_pos).le
        hw_ball (by linarith [hN m hm]) (mem_closedBall_self le_rfl)
      exact (add_smul_mem_iff_le_radialFunAt (hKseq m).isCompact (hKseq m).convex hp₀m hu0
        (by linarith)).mp hw_mem
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper.and hlower)
  refine ⟨N, fun m hm ↦ ?_⟩
  rcases hN m hm with ⟨hu_m, hl_m⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma ae_tendsto_xrayLength_of_hausdorff {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody))
    {x : E} (hx : ‖x‖ = 1) :
    ∀ᵐ y : (ℝ ∙ x)ᗮ ∂volume,
      Tendsto (fun m ↦ xrayLength (Kseq m) x (y : E)) atTop (𝓝 (xrayLength K x (y : E))) := by
  let P : Set (ℝ ∙ x)ᗮ := projShadow K x
  have hP_cpt : IsCompact P := isCompact_projShadow hK.isCompact x
  have hP_ne : P.Nonempty :=
    let ⟨z, hz⟩ := hK.nonempty
    ⟨⟨(ℝ ∙ x)ᗮ.starProjection z, Submodule.starProjection_apply_mem _ z⟩,
      mem_projShadow_iff.mpr ⟨z, hz, rfl⟩⟩
  have hfront : volume (frontier P) = 0 := (convex_projShadow hK.convex x).addHaar_frontier volume
  refine mem_of_superset (compl_mem_ae_iff.mpr hfront) fun y hyF ↦ ?_
  change Tendsto (fun m ↦ xrayLength (Kseq m) x (y : E)) atTop (𝓝 (xrayLength K x (y : E)))
  by_cases hyP : y ∈ P
  · have hy_int : y ∈ interior P := by_contra fun hni ↦ hyF ⟨subset_closure hyP, hni⟩
    obtain ⟨t₀, ht₀⟩ := mem_projShadow_iff_exists_line.mp
      (interior_projShadow_subset_projShadow_interior hK x hy_int)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ht₀)
    have hsum := (tendsto_radialFunAt_of_hausdorff hK hKseq htend ht₀ hx).add
      (tendsto_radialFunAt_of_hausdorff hK hKseq htend ht₀ (by rwa [norm_neg]))
    rw [← xrayLength_eq_radialFunAt_add_neg hK.isCompact hK.convex hx (interior_subset ht₀),
      xrayLength_add_smul] at hsum
    refine hsum.congr' ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    filter_upwards [eventually_ge_atTop N] with m hm
    have hp₀m : (y : E) + t₀ • x ∈ Kseq m := closedBall_subset_of_dist_le le_rfl hδ_pos.le hδ_sub
      (by linarith [hN m hm]) (mem_closedBall_self le_rfl)
    rw [← xrayLength_eq_radialFunAt_add_neg (hKseq m).isCompact (hKseq m).convex hx hp₀m,
      xrayLength_add_smul]
  · have hinf_pos := (hP_cpt.isClosed.notMem_iff_infDist_pos hP_ne).mp hyP
    rw [xrayLength_eq_zero_of_notMem_projShadow hyP]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (infDist y P) hinf_pos
    filter_upwards [eventually_ge_atTop N] with m hm
    have hy_not_m : y ∉ projShadow (Kseq m) x := by
      rw [mem_projShadow_iff]
      rintro ⟨z, hzm, hzy⟩
      obtain ⟨w, hwK, hzw⟩ := hK.isCompact.exists_infDist_eq_dist hK.nonempty z
      have hzw_lt : dist z w < infDist y P :=
        (hzw ▸ infDist_le_dist_toConvexBody (hKseq m) hK hzm).trans_lt (hN m hm)
      let pw : (ℝ ∙ x)ᗮ :=
        ⟨(ℝ ∙ x)ᗮ.starProjection w, Submodule.starProjection_apply_mem _ w⟩
      have hdist_pw : dist y pw ≤ dist z w := by
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        change ‖(y : E) - (ℝ ∙ x)ᗮ.starProjection w‖ ≤ ‖z - w‖
        rw [← hzy, ← map_sub]
        exact (ℝ ∙ x)ᗮ.norm_starProjection_apply_le (z - w)
      exact not_lt_of_ge (infDist_le_dist_of_mem (s := P) (y := pw) ⟨w, hwK, rfl⟩)
        (hdist_pw.trans_lt hzw_lt)
    exact (xrayLength_eq_zero_of_notMem_projShadow hy_not_m).symm

/-- **Hausdorff approximation continuity**: if a sequence of full-dimensional convex bodies
`Kseq m` converges to a full-dimensional convex body `K` in the Hausdorff metric on `ConvexBody E`,
then for every $p > -1$ and every $x \in E$, $\|x\|_{R_p K_m} \to \|x\|_{R_p K}$. -/
theorem tendsto_radialMeanNorm_of_hausdorff {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody))
    {p : ℝ} (hp : -1 < p) (x : E) :
    Tendsto (fun m ↦ radialMeanNorm (Kseq m) p x) atTop (𝓝 (radialMeanNorm K p x)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_inv_smul_self hx0
  simp_rw [radialMeanNorm_eq_norm_mul_unit (hKseq _) hp hx0,
    radialMeanNorm_eq_norm_mul_unit hK hp hx0]
  refine Tendsto.const_mul ‖x‖ ?_
  change Tendsto (fun m ↦ radialMeanNorm (Kseq m) p u) atTop (𝓝 (radialMeanNorm K p u))
  obtain ⟨R, hR1, _, hKseqR⟩ := exists_uniform_closedBall_of_tendsto hK hKseq htend
  have hvol_lim := tendsto_volumeReal_of_hausdorff hK hKseq htend
  have hae_X := ae_tendsto_xrayLength_of_hausdorff hK hKseq htend hu
  have hball_fin : volume (closedBall (0 : (ℝ ∙ u)ᗮ) R) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hdom_comp : ∀ {φ : ℝ → ℝ} {C : ℝ}, Continuous φ → φ 0 = 0 →
      (∀ t, 0 ≤ t → t ≤ 2 * R → ‖φ t‖ ≤ C) →
      Tendsto (fun m ↦ ∫ y : (ℝ ∙ u)ᗮ, φ (xrayLength (Kseq m) u (y : E))) atTop
        (𝓝 (∫ y : (ℝ ∙ u)ᗮ, φ (xrayLength K u (y : E)))) := by
    intro φ C hφ hφ0 hC
    exact tendsto_integral_of_dominated_convergence
      ((closedBall (0 : (ℝ ∙ u)ᗮ) R).indicator fun _ ↦ C)
      (F := fun m (y : (ℝ ∙ u)ᗮ) ↦ φ (xrayLength (Kseq m) u (y : E)))
      (f := fun y : (ℝ ∙ u)ᗮ ↦ φ (xrayLength K u (y : E)))
      (fun m ↦ (hφ.measurable.comp_aemeasurable
        (aemeasurable_xrayLength (hKseq m).isCompact hu)).aestronglyMeasurable)
      ((integrableOn_const hball_fin).integrable_indicator isClosed_closedBall.measurableSet)
      (fun m ↦ .of_forall fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : (ℝ ∙ u)ᗮ) R
        · rw [indicator_of_mem hy]
          exact hC _ (xrayLength_nonneg _ _ _)
            (xrayLength_le_two_mul_of_subset_closedBall (by linarith) (hKseqR m) u (y : E))
        · rw [indicator_of_notMem hy,
            xrayLength_eq_zero_of_notMem_projShadow (fun h ↦
              hy (projShadow_subset_closedBall_of_subset_closedBall (hKseqR m) u h)),
            hφ0, norm_zero])
      (hae_X.mono fun y hy ↦ hφ.continuousAt.tendsto.comp hy)
  by_cases hp0 : p = 0
  · subst hp0
    simp_rw [radialMeanNorm_zero_param_eq_xray_integral (hKseq _) hu,
      radialMeanNorm_zero_param_eq_xray_integral hK hu]
    have hint_lim := hdom_comp Real.continuous_mul_log (zero_mul _) fun t ht0 htR ↦
      Real.norm_eq_abs _ ▸ abs_mul_log_le hR1 ht0 htR
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ((hvol_lim.inv₀ hK.volumeReal_pos.ne').mul hint_lim))
  · simp_rw [radialMeanNorm_eq_xray_integral (hKseq _) hp hp0 hu,
      radialMeanNorm_eq_xray_integral hK hp hp0 hu]
    have hint_lim := hdom_comp (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + p))
      (Real.zero_rpow (by linarith)) fun t ht0 htR ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
        exact Real.rpow_le_rpow ht0 htR (by linarith)
    have hden_pos : 0 < (p + 1) * volume.real K := mul_pos (by linarith) hK.volumeReal_pos
    have hbase_pos : 0 < ((p + 1) * volume.real K)⁻¹ *
        ∫ y : (ℝ ∙ u)ᗮ, (xrayLength K u (y : E)) ^ (1 + p) :=
      mul_pos (inv_pos.mpr hden_pos) (integral_xrayLength_rpow_pos hK hp hu)
    exact (Real.continuousAt_rpow_const _ (-p⁻¹) (Or.inl hbase_pos.ne')).tendsto.comp
      (((tendsto_const_nhds.mul hvol_lim).inv₀ hden_pos.ne').mul hint_lim)

end HausdorffContinuity

/-! ### Continuity, topological properties, and convexity stability of $R_p K$ -/

section ContinuityAndTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma continuousOn_sphere_radialMeanNorm {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) :
    ContinuousOn (radialMeanNorm K p) (sphere (0 : E) 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro useq u₀ hlim_sub
  have hlim : Tendsto (fun m ↦ (useq m : E)) atTop (𝓝 (u₀ : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim_sub
  have hu₀_norm : ‖(u₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have hu_norm : ∀ m, ‖(useq m : E)‖ = 1 := fun m ↦ mem_sphere_zero_iff_norm.mp (useq m).2
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 0
  have hKR' : K ⊆ closedBall (0 : E) R' := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hsum_lim : Tendsto (fun m ↦ (useq m : E) + (u₀ : E)) atTop (𝓝 ((2 : ℝ) • (u₀ : E))) := by
    simpa [two_smul] using hlim.add tendsto_const_nhds
  have hnorm_sum_lim : Tendsto (fun m ↦ ‖(useq m : E) + (u₀ : E)‖) atTop (𝓝 2) := by
    have h2 : ‖(2 : ℝ) • (u₀ : E)‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, hu₀_norm, mul_one]
    simpa [h2] using hsum_lim.norm
  have hsum_ne_ev : ∀ᶠ m in atTop, (useq m : E) + (u₀ : E) ≠ 0 := by
    filter_upwards [hnorm_sum_lim.eventually (Ioi_mem_nhds zero_lt_two)] with m hm h0
    simp [h0] at hm
  have hunit_lim : Tendsto
      (fun m ↦ ‖(useq m : E) + (u₀ : E)‖⁻¹ • ((useq m : E) + (u₀ : E))) atTop (𝓝 (u₀ : E)) := by
    simpa [smul_smul] using (hnorm_sum_lim.inv₀ two_ne_zero).smul hsum_lim
  classical
  let T : ℕ → E ≃ₗᵢ[ℝ] E := fun m ↦
    if h : (useq m : E) + (u₀ : E) ≠ 0 then
      (exists_rotation_close_to_id hu₀_norm (hu_norm m) h).choose
    else 1
  have hT_spec : ∀ m, (h : (useq m : E) + (u₀ : E) ≠ 0) →
      T m (u₀ : E) = (useq m : E) ∧
        ∀ z : E, ‖(T m).symm z - z‖ ≤
          4 * ‖‖(useq m : E) + (u₀ : E)‖⁻¹ • ((useq m : E) + (u₀ : E)) - (u₀ : E)‖ * ‖z‖ := by
    intro m h
    rw [show T m = (exists_rotation_close_to_id hu₀_norm (hu_norm m) h).choose from
      dite_eq_left_of_eq_true (eq_true h)]
    exact (exists_rotation_close_to_id hu₀_norm (hu_norm m) h).choose_spec
  let Kseq : ℕ → Set E := fun m ↦ (T m).symm '' K
  have hKseq : ∀ m, IsConvexBody (Kseq m) := fun m ↦
    hK.image_affineEquiv (T m).symm.toLinearEquiv.toAffineEquiv
  have hKseq_tend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h0 : Tendsto
        (fun m ↦ ‖‖(useq m : E) + (u₀ : E)‖⁻¹ • ((useq m : E) + (u₀ : E)) - (u₀ : E)‖)
        atTop (𝓝 0) := by
      simpa [sub_self] using (hunit_lim.sub (tendsto_const_nhds (x := (u₀ : E)))).norm
    have hbound_lim : Tendsto
        (fun m ↦ 4 * ‖‖(useq m : E) + (u₀ : E)‖⁻¹ • ((useq m : E) + (u₀ : E)) - (u₀ : E)‖ * R')
        atTop (𝓝 0) := by simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    filter_upwards [hsum_ne_ev, hbound_lim.eventually (Iio_mem_nhds hε)] with m hm hlt
    refine lt_of_le_of_lt ?_ hlt
    rw [← ConvexBody.hausdorffDist_coe]
    refine hausdorffDist_le_of_mem_dist (by positivity)
      (fun _ ⟨z, hz, hze⟩ ↦ hze ▸ ⟨z, hz, (dist_eq_norm _ _).trans_le (((hT_spec m hm).2 z).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hKR' hz)) (by positivity)))⟩)
      fun z hz ↦ ⟨(T m).symm z, ⟨z, hz, rfl⟩, by
        rw [dist_comm, dist_eq_norm]
        exact ((hT_spec m hm).2 z).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hKR' hz)) (by positivity))⟩
  refine (tendsto_radialMeanNorm_of_hausdorff hK hKseq hKseq_tend hp (u₀ : E)).congr' ?_
  filter_upwards [hsum_ne_ev] with m hm
  have heq := radialMeanNorm_image_linearIsometryEquiv K p (T m).symm (useq m : E)
  rw [← (hT_spec m hm).1, (T m).symm_apply_apply, (hT_spec m hm).1] at heq
  exact heq

/-- Continuity of the radial mean functional $\|\cdot\|_{R_p K}$ on the entire space $E$ for every
full-dimensional convex body $K \subseteq E$ and parameter $p > -1$. -/
theorem continuous_radialMeanNorm {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) :
    Continuous (radialMeanNorm K p) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact continuous_of_discreteTopology
  · have hcont_sph := continuousOn_sphere_radialMeanNorm hK hp
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      ⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hv₀)⟩ hcont_sph
    set M : ℝ := radialMeanNorm K p u_max
    have hM_pos : 0 < M := radialMeanNorm_pos hK hp
      (fun h ↦ by simpa [h] using mem_sphere_zero_iff_norm.mp hu_max_mem)
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv; rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun w hw ↦ ?_⟩
      rw [dist_zero_right] at hw
      rw [radialMeanNorm_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (radialMeanNorm_nonneg K p w)]
      by_cases hw0 : w = 0
      · simpa [hw0] using hε
      · rw [radialMeanNorm_eq_norm_mul_unit hK hp hw0]
        calc ‖w‖ * radialMeanNorm K p (‖w‖⁻¹ • w) ≤ ‖w‖ * M :=
              mul_le_mul_of_nonneg_left
                (hu_max (mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hw0))) (norm_nonneg w)
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hw hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    · have hcont_ne : ContinuousOn (fun w : E ↦ ‖w‖ * radialMeanNorm K p (‖w‖⁻¹ • w)) ({0}ᶜ) :=
        continuous_norm.continuousOn.mul (hcont_sph.comp
          ((continuous_norm.continuousOn.inv₀ fun _ hw ↦ norm_ne_zero_iff.mpr hw).smul
            continuousOn_id)
          fun _ hw ↦ mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hw))
      refine (hcont_ne.continuousAt (isOpen_ne.mem_nhds hv)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact (radialMeanNorm_eq_norm_mul_unit hK hp hw).symm

/-- For every full-dimensional convex body $K \subseteq E$ and parameter $p > -1$, the radial mean
body $R_p K = \{x \mid \|x\|_{R_p K} \le 1\}$ is closed. -/
theorem isClosed_radialMeanBody {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) :
    IsClosed (radialMeanBody K p) :=
  isClosed_le (continuous_radialMeanNorm hK hp) continuous_const

/-- For every full-dimensional convex body $K \subseteq E$ and parameter $p > -1$, the radial mean
body $R_p K$ is compact. -/
theorem isCompact_radialMeanBody {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) :
    IsCompact (radialMeanBody K p) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact (Set.subsingleton_of_subsingleton (s := radialMeanBody K p)).isCompact
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    obtain ⟨u_min, hu_min_mem, hu_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hv₀)⟩
      (continuous_radialMeanNorm hK hp).continuousOn
    set m : ℝ := radialMeanNorm K p u_min
    have hm_pos : 0 < m := radialMeanNorm_pos hK hp
      (fun h ↦ by simpa [h] using mem_sphere_zero_iff_norm.mp hu_min_mem)
    refine (isCompact_closedBall (0 : E) m⁻¹).of_isClosed_subset (isClosed_radialMeanBody hK hp)
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_cases hx0 : x = 0
    · simp [hx0, inv_nonneg.mpr hm_pos.le]
    · have hle : ‖x‖ * m ≤ 1 := calc
        ‖x‖ * m ≤ ‖x‖ * radialMeanNorm K p (‖x‖⁻¹ • x) :=
          mul_le_mul_of_nonneg_left
            (hu_min (mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hx0))) (norm_nonneg x)
        _ = radialMeanNorm K p x := (radialMeanNorm_eq_norm_mul_unit hK hp hx0).symm
        _ ≤ 1 := mem_radialMeanBody.mp hx
      rw [← one_div, le_div_iff₀ hm_pos]; exact hle

/-- For every full-dimensional convex body $K \subseteq E$ and parameter $p > -1$, the radial mean
body $R_p K$ is connected. -/
theorem isConnected_radialMeanBody {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) :
    IsConnected (radialMeanBody K p) := by
  have hstar := starConvex_radialMeanBody hK hp
  exact (show IsPathConnected (radialMeanBody K p) from
    ⟨0, zero_mem_radialMeanBody K p, fun x hx ↦ ⟨{
      toFun := fun t ↦ t.1 • x
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }, fun t ↦ hstar.smul_mem hx t.2.1 t.2.2⟩⟩).isConnected

/-- Every point $x \in E$ with $\|x\|_{R_p K} < 1$ lies in the interior of $R_p K$. -/
theorem mem_interior_radialMeanBody_of_lt_one {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) {x : E} (hx : radialMeanNorm K p x < 1) :
    x ∈ interior (radialMeanBody K p) :=
  mem_interior.mpr ⟨{z : E | radialMeanNorm K p z < 1},
    fun _ hz ↦ mem_radialMeanBody.mpr (le_of_lt hz),
    isOpen_lt (continuous_radialMeanNorm hK hp) continuous_const, hx⟩

/-- For a full-dimensional convex body $K \subseteq E$ and $p > -1$, convexity of the functional
$\|\cdot\|_{R_p K}$ on $E$ is equivalent to convexity of its unit sublevel set $R_p K$. -/
theorem convexOn_radialMeanNorm_iff_convex_radialMeanBody {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) :
    ConvexOn ℝ univ (radialMeanNorm K p) ↔ Convex ℝ (radialMeanBody K p) := by
  constructor
  · intro hconv x hx y hy a b ha hb hab
    rw [mem_radialMeanBody] at hx hy ⊢
    calc radialMeanNorm K p (a • x + b • y)
        ≤ a * radialMeanNorm K p x + b * radialMeanNorm K p y :=
          hconv.2 (mem_univ x) (mem_univ y) ha hb hab
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  · intro hconv
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hhom := isHomogeneousOfDegree_one_radialMeanNorm hK hp
    rcases eq_or_lt_of_le (mul_nonneg ha (radialMeanNorm_nonneg K p x)) with hax | hax
    · rcases mul_eq_zero.mp hax.symm with rfl | hfx
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      · obtain rfl : x = 0 := by_contra fun hne ↦ (radialMeanNorm_pos hK hp hne).ne' hfx
        rw [smul_zero, zero_add, hfx, mul_zero, zero_add, hhom.smul b y, Real.rpow_one,
          abs_of_nonneg hb]
    · rcases eq_or_lt_of_le (mul_nonneg hb (radialMeanNorm_nonneg K p y)) with hby | hby
      · rcases mul_eq_zero.mp hby.symm with rfl | hfy
        · have ha1 : a = 1 := by linarith
          subst ha1; simp
        · obtain rfl : y = 0 := by_contra fun hne ↦ (radialMeanNorm_pos hK hp hne).ne' hfy
          rw [smul_zero, add_zero, hfy, mul_zero, add_zero, hhom.smul a x, Real.rpow_one,
            abs_of_nonneg ha]
      · set α : ℝ := radialMeanNorm K p x
        set β : ℝ := radialMeanNorm K p y
        have hα : 0 < α := (radialMeanNorm_nonneg K p x).lt_of_ne' fun h ↦ by simp [α, h] at hax
        have hβ : 0 < β := (radialMeanNorm_nonneg K p y).lt_of_ne' fun h ↦ by simp [β, h] at hby
        set S : ℝ := a * α + b * β
        have hS : 0 < S := add_pos hax hby
        have hunit : ∀ {z : E} {c : ℝ}, c = radialMeanNorm K p z → 0 < c →
            c⁻¹ • z ∈ radialMeanBody K p := fun {z c} hc hc0 ↦ by
          rw [mem_radialMeanBody, hhom.smul_of_pos (inv_pos.mpr hc0), Real.rpow_one, ← hc,
            inv_mul_cancel₀ hc0.ne']
        have hmem := hconv (hunit rfl hα) (hunit rfl hβ)
          (div_nonneg hax.le hS.le) (div_nonneg hby.le hS.le) (by rw [← add_div, div_self hS.ne'])
        have hcomb : (a * α / S) • (α⁻¹ • x) + (b * β / S) • (β⁻¹ • y) =
            S⁻¹ • (a • x + b • y) := by
          rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
          congr 1 <;> congr 1
          · field_simp [hα.ne', hS.ne']
          · field_simp [hβ.ne', hS.ne']
        rwa [hcomb, mem_radialMeanBody, hhom.smul_of_pos (inv_pos.mpr hS), Real.rpow_one,
          inv_mul_le_iff₀ hS, mul_one] at hmem

/-- Stability of convexity of $\|\cdot\|_{R_p K}$ under Hausdorff limits of convex bodies. -/
theorem convexOn_radialMeanNorm_of_tendsto {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody))
    {p : ℝ} (hp : -1 < p) (hconv : ∀ m, ConvexOn ℝ univ (radialMeanNorm (Kseq m) p)) :
    ConvexOn ℝ univ (radialMeanNorm K p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto
    (tendsto_radialMeanNorm_of_hausdorff hK hKseq htend hp (a • x + b • y))
    (((tendsto_const_nhds (x := a)).mul
        (tendsto_radialMeanNorm_of_hausdorff hK hKseq htend hp x)).add
      ((tendsto_const_nhds (x := b)).mul
        (tendsto_radialMeanNorm_of_hausdorff hK hKseq htend hp y)))
    (.of_forall fun m ↦ by
      simpa only [smul_eq_mul] using (hconv m).2 (mem_univ x) (mem_univ y) ha hb hab)

/-- Stability of convexity of $R_p K$ under Hausdorff limits of convex bodies whose radial mean
functionals are convex. -/
theorem convex_radialMeanBody_of_tendsto {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} (hKseq : ∀ m, IsConvexBody (Kseq m))
    (htend : Tendsto (fun m ↦ (hKseq m).toConvexBody) atTop (𝓝 hK.toConvexBody))
    {p : ℝ} (hp : -1 < p) (hconv : ∀ m, ConvexOn ℝ univ (radialMeanNorm (Kseq m) p)) :
    Convex ℝ (radialMeanBody K p) :=
  (convexOn_radialMeanNorm_iff_convex_radialMeanBody hK hp).mp
    (convexOn_radialMeanNorm_of_tendsto hK hKseq htend hp hconv)

end ContinuityAndTopology


end Papers.arxiv_2412_01475
