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

public import Papers.arxiv_2412_01475.Defs

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Gardner–Zhang X-Ray Integral Formula and Structural Properties of Radial Mean Bodies

This module establishes the Gardner–Zhang X-ray integral representation of the radial mean
functional $\|\cdot\|_{R_p K}$ for all parameters $p > -1$, its planar specialization along
clockwise-rotated orthogonal slices, orthogonal equivariance, homogeneity, positivity, and
star-convexity of $R_p K$.

## Main declarations

- **Orthogonal-projection helpers**: `Papers.arxiv_2412_01475.projShadow`,
  `Papers.arxiv_2412_01475.projShadow_def`, `Papers.arxiv_2412_01475.mem_projShadow_iff`,
  `Papers.arxiv_2412_01475.mem_projShadow_iff_exists_line`,
  `Papers.arxiv_2412_01475.convex_projShadow`, `Papers.arxiv_2412_01475.isCompact_projShadow`,
  `Papers.arxiv_2412_01475.projShadow_subset_closedBall_of_subset_closedBall`,
  `Papers.arxiv_2412_01475.xrayLength_eq_zero_of_notMem_projShadow`,
  `Papers.arxiv_2412_01475.interior_projShadow_subset_projShadow_interior`,
  `Papers.arxiv_2412_01475.aemeasurable_xrayLength`,
  `Papers.arxiv_2412_01475.integral_xrayLength_rpow_pos`,
  `Papers.arxiv_2412_01475.radialMeanNorm_eq_norm_mul_unit`.
- **Gardner–Zhang X-ray formula**: `Papers.arxiv_2412_01475.radialMeanNorm_eq_xray_integral`
  (for $p > -1$, $p \ne 0$), `Papers.arxiv_2412_01475.radialMeanNorm_zero_param_eq_xray_integral`
  (for $p = 0$), `Papers.arxiv_2412_01475.radialMeanNorm_eq_xray_integral_planar` (planar
  specialization in $\mathbb{R}^2$), and
  `Papers.arxiv_2412_01475.erratum_prop_GZXray_counterexample` (explicit disproof on $[-1, 1]^2$
  of the literal numerator factor in Eq. (2) of the source preprint).
- **Symmetry, homogeneity, positivity, and star-convexity**:
  `Papers.arxiv_2412_01475.radialMeanNorm_image_linearIsometryEquiv`,
  `Papers.arxiv_2412_01475.radialMeanNorm_zero_param_smul_pos`,
  `Papers.arxiv_2412_01475.radialMeanNorm_neg`,
  `Papers.arxiv_2412_01475.isHomogeneousOfDegree_one_radialMeanNorm`,
  `Papers.arxiv_2412_01475.radialMeanNorm_pos`,
  `Papers.arxiv_2412_01475.starConvex_radialMeanBody`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_preliminaries}`, Proposition `\label{prop_GZXray}`, equation
  `\label{eq_norm_Xrays}`: `Papers.arxiv_2412_01475.radialMeanNorm_eq_xray_integral`,
  `Papers.arxiv_2412_01475.radialMeanNorm_zero_param_eq_xray_integral`,
  `Papers.arxiv_2412_01475.radialMeanNorm_eq_xray_integral_planar`,
  `Papers.arxiv_2412_01475.erratum_prop_GZXray_counterexample`.

## Formalization Notes

In `paper.tex` (Proposition `\label{prop_GZXray}`, equation
`\label{eq_norm_Xrays}`), the X-ray formula is printed with $(p + 1) |K|_n$ in the numerator
rather than the denominator, i.e., as $((p + 1) |K|_n \int_{\langle x \rangle^\perp}
X_x K(y)^{1+p}\,dy)^{-1/p}$ instead of $(((p + 1) |K|_n)^{-1} \int_{\langle x \rangle^\perp}
X_x K(y)^{1+p}\,dy)^{-1/p}$ (and the $-1/p$ exponent requires $p \ne 0$, with $p = 0$ given
by the corresponding exponential-logarithmic integral). Here
`Papers.arxiv_2412_01475.radialMeanNorm_eq_xray_integral` and
`Papers.arxiv_2412_01475.radialMeanNorm_zero_param_eq_xray_integral` formalize the repaired
Gardner–Zhang identities for all $p > -1$, and
`Papers.arxiv_2412_01475.erratum_prop_GZXray_counterexample` shows that the literal printed
numerator formula disagrees with $\|e_0\|_{R_{-1/2}([-1, 1]^2)}$ on the unit square $[-1, 1]^2$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

section SliceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_inv_smul_self {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_smul_inv_smul_self {v : E} (hv : v ≠ 0) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Orthogonal projection of `S` onto `(ℝ ∙ u)ᗮ` as a subset of `(ℝ ∙ u)ᗮ`. -/
noncomputable def projShadow (S : Set E) (u : E) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' S)

/-- Definitional unfolding of `projShadow`. -/
theorem projShadow_def (S : Set E) (u : E) :
    projShadow S u = Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' S) := rfl

/-- Pointwise membership characterization of `projShadow`. -/
theorem mem_projShadow_iff {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ projShadow S u ↔ ∃ z ∈ S, (ℝ ∙ u)ᗮ.starProjection z = (y : E) := Iff.rfl

/-- A point in `(ℝ ∙ u)ᗮ` belongs to `projShadow S u` iff the line `y + ℝ • u` meets `S`. -/
theorem mem_projShadow_iff_exists_line {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ projShadow S u ↔ ∃ t : ℝ, (y : E) + t • u ∈ S := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal z
    rw [Submodule.orthogonal_orthogonal, hzy] at hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨t, by rwa [show (y : E) + t • u = z by rw [ht]; abel]⟩
  · rintro ⟨t, ht⟩
    refine ⟨(y : E) + t • u, ht, ?_⟩
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]

private lemma projShadow_eq_image_proj (S : Set E) (u : E) :
    projShadow S u = (fun z : E ↦ (⟨(ℝ ∙ u)ᗮ.starProjection z,
      Submodule.starProjection_apply_mem _ z⟩ : (ℝ ∙ u)ᗮ)) '' S := by
  ext y
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, Subtype.ext hzy⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, congrArg Subtype.val hzy⟩⟩

/-- Orthogonal projection preserves convexity. -/
theorem convex_projShadow {S : Set E} (hS : Convex ℝ S) (u : E) :
    Convex ℝ (projShadow S u) :=
  projShadow_eq_image_proj S u ▸ hS.linear_image
    (((ℝ ∙ u)ᗮ.starProjection.toLinearMap).codRestrict _ (Submodule.starProjection_apply_mem _))

/-- Orthogonal projection preserves compactness. -/
theorem isCompact_projShadow {S : Set E} (hS : IsCompact S) (u : E) :
    IsCompact (projShadow S u) :=
  projShadow_eq_image_proj S u ▸ hS.image ((ℝ ∙ u)ᗮ.starProjection.continuous.subtype_mk _)

/-- Orthogonal projection preserves enclosure in origin-centered closed balls. -/
theorem projShadow_subset_closedBall_of_subset_closedBall {S : Set E} {R : ℝ}
    (hS : S ⊆ closedBall (0 : E) R) (u : E) :
    projShadow S u ⊆ closedBall (0 : (ℝ ∙ u)ᗮ) R := by
  rintro y ⟨z, hz, hzy⟩; rw [mem_closedBall_zero_iff]; change ‖(y : E)‖ ≤ R; rw [← hzy]
  exact ((ℝ ∙ u)ᗮ.norm_starProjection_apply_le z).trans (mem_closedBall_zero_iff.mp (hS hz))

/-- X-ray length vanishes outside the orthogonal projection `projShadow S u`. -/
theorem xrayLength_eq_zero_of_notMem_projShadow {S : Set E} {u : E} {y : (ℝ ∙ u)ᗮ}
    (hy : y ∉ projShadow S u) : xrayLength S u (y : E) = 0 :=
  xrayLength_eq_zero_of_disjoint fun t ht ↦ hy (mem_projShadow_iff_exists_line.mpr ⟨t, ht⟩)

private lemma isCompact_lineSection {S : Set E} (hS : IsCompact S) {x : E} (hx : ‖x‖ = 1)
    (y : (ℝ ∙ x)ᗮ) : IsCompact {t : ℝ | (y : E) + t • x ∈ S} :=
  (Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hx, mul_one,
      Real.norm_eq_abs, Real.dist_eq]).isClosedEmbedding.isCompact_preimage hS

private lemma convex_lineSection {S : Set E} (hS : Convex ℝ S) (x : E) (y : (ℝ ∙ x)ᗮ) :
    Convex ℝ {t : ℝ | (y : E) + t • x ∈ S} := fun s hs t ht a b ha hb hab ↦ by
  change (y : E) + (a * s + b * t) • x ∈ S
  have hcomb : (y : E) + (a * s + b * t) • x =
      a • ((y : E) + s • x) + b • ((y : E) + t • x) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    have h1 : a • (y : E) + b • (y : E) = (y : E) := by rw [← add_smul, hab, one_smul]
    calc (y : E) + ((a * s) • x + (b * t) • x)
        = (a • (y : E) + b • (y : E)) + ((a * s) • x + (b * t) • x) := by rw [h1]
      _ = a • (y : E) + (a * s) • x + (b • (y : E) + (b * t) • x) := by abel
  rw [hcomb]; exact hS hs ht ha hb hab

private lemma exists_Icc_of_isCompact_convex {I : Set ℝ} (hIc : IsCompact I) (hIv : Convex ℝ I)
    (hIne : I.Nonempty) : ∃ a b : ℝ, a ≤ b ∧ I = Icc a b := by
  obtain ⟨a, ha, hamin⟩ := hIc.exists_isLeast hIne
  obtain ⟨b, hb, hbmax⟩ := hIc.exists_isGreatest hIne
  exact ⟨a, b, hamin hb, Subset.antisymm (fun _ hz ↦ ⟨hamin hz, hbmax hz⟩)
    ((hIv.isConnected hIne).Icc_subset ha hb)⟩

private lemma radialFunAt_eq_sub_of_lineSection_eq_Icc {K : Set E} {x : E} {y : (ℝ ∙ x)ᗮ}
    {a b : ℝ} (hsec : {t : ℝ | (y : E) + t • x ∈ K} = Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    radialFunAt K ((y : E) + t • x) x = b - t := by
  rw [radialFunAt_eq_sSup]
  have hset : {c : ℝ | 0 ≤ c ∧ ((y : E) + t • x) + c • x ∈ K} = Icc 0 (b - t) := by
    ext c
    have hpt : ((y : E) + t • x) + c • x = (y : E) + (t + c) • x := by rw [add_smul, add_assoc]
    have hmem : (y : E) + (t + c) • x ∈ K ↔ a ≤ t + c ∧ t + c ≤ b := by
      simpa only [mem_ofPred_eq, Set.mem_Icc] using Set.ext_iff.mp hsec (t + c)
    simp only [mem_ofPred_eq, hpt, hmem, Set.mem_Icc]
    exact ⟨fun ⟨hc, _, hle⟩ ↦ ⟨hc, by linarith⟩,
      fun ⟨hc, hle⟩ ↦ ⟨hc, by linarith [ht.1], by linarith⟩⟩
  rw [hset, csSup_Icc (sub_nonneg.mpr ht.2)]

private lemma xrayLength_eq_sub_of_lineSection_eq_Icc {K : Set E} {x : E} (hx : ‖x‖ = 1)
    {y : (ℝ ∙ x)ᗮ} {a b : ℝ} (hab : a ≤ b) (hsec : {t : ℝ | (y : E) + t • x ∈ K} = Icc a b) :
    xrayLength K x (y : E) = b - a := by
  rw [xrayLength_unit K hx (y : E), hsec, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Every point in the interior of `projShadow K u` lifts to an interior point of `K`. -/
theorem interior_projShadow_subset_projShadow_interior [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) (u : E) :
    interior (projShadow K u) ⊆ projShadow (interior K) u := by
  let L : E →L[ℝ] (ℝ ∙ u)ᗮ :=
    ((ℝ ∙ u)ᗮ.starProjection).codRestrict (ℝ ∙ u)ᗮ (Submodule.starProjection_apply_mem _)
  have hA_open : IsOpen (L '' interior K) := L.toLinearMap.isOpenMap_of_finiteDimensional
    (fun y ↦ ⟨(y : E), Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.2)⟩)
    _ isOpen_interior
  have hA_conv : Convex ℝ (L '' interior K) := hK.convex.interior.linear_image L.toLinearMap
  have hA_ne : (interior (L '' interior K)).Nonempty :=
    hA_open.interior_eq.symm ▸ hK.nonempty_interior.image L
  have hsub_cl : L '' K ⊆ closure (L '' interior K) :=
    (image_mono (hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior ▸
      subset_closure)).trans (image_closure_subset_closure_image L.continuous)
  rw [projShadow_eq_image_proj K u, projShadow_eq_image_proj (interior K) u]
  exact (interior_mono hsub_cl).trans
    ((hA_conv.interior_closure_eq_interior_of_nonempty_interior hA_ne).trans hA_open.interior_eq).le

private lemma measurable_indicator_radialFunAt [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) {x : E} (hx : x ≠ 0) :
    Measurable (K.indicator (fun z ↦ radialFunAt K z x)) := by
  refine measurable_of_Ici fun c ↦ ?_
  rcases le_or_gt c 0 with hc | hc
  · have huniv : (K.indicator (fun z ↦ radialFunAt K z x)) ⁻¹' Ici c = univ := by
      ext z; simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hc.trans (indicator_nonneg (fun w _ ↦ radialFunAt_nonneg K w x) z)
    rw [huniv]; exact MeasurableSet.univ
  · have hpre : (K.indicator (fun z ↦ radialFunAt K z x)) ⁻¹' Ici c =
        K ∩ (fun z ↦ z + c • x) ⁻¹' K := by
      ext z; simp only [mem_preimage, mem_Ici, mem_inter_iff]
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, add_smul_mem_iff_le_radialFunAt hKc hK hz hx hc.le]
        exact ⟨fun h ↦ ⟨hz, h⟩, And.right⟩
      · rw [indicator_of_notMem hz]
        exact ⟨fun h ↦ (not_le_of_gt hc h).elim, fun h ↦ (hz h.1).elim⟩
    rw [hpre]
    exact (hKc.isClosed.inter
      (hKc.isClosed.preimage (continuous_id.add continuous_const))).measurableSet

private lemma measurable_indicator_comp_radialFunAt [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) {x : E} (hx : x ≠ 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (K.indicator (fun z ↦ φ (radialFunAt K z x))) := by
  have hcomp : K.indicator (fun z ↦ φ (radialFunAt K z x)) =
      K.indicator (fun z ↦ φ (K.indicator (fun w ↦ radialFunAt K w x) z)) := by
    ext z; by_cases hz : z ∈ K <;> simp [hz]
  rw [hcomp]
  exact (hφ.comp (measurable_indicator_radialFunAt hKc hK hx)).indicator hKc.isClosed.measurableSet

private lemma abs_log_le_two_mul_rpow_add {R u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ 2 * R) :
    |Real.log u| ≤ 2 * u ^ (-1 / 2 : ℝ) + |Real.log (2 * R)| := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp [Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hu1)]
      have hlog_s := Real.log_rpow hu_pos (-1 / 2 : ℝ)
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (-1 / 2 : ℝ))
      linarith [abs_nonneg (Real.log (2 * R))]
    · rw [abs_of_nonneg (Real.log_nonneg hu1.le)]
      linarith [(Real.log_le_log hu_pos huR).trans (le_abs_self _),
        show (0 : ℝ) ≤ 2 * u ^ (-1 / 2 : ℝ) by positivity]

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

private lemma integral_Icc_sub_rpow {a b p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    ∫ t in Icc a b, (b - t) ^ p = (b - a) ^ (1 + p) / (p + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) b, sub_self,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero, add_comm p 1]

private lemma integrableOn_Icc_sub_rpow {a b p : ℝ} (hab : a ≤ b) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ (b - t) ^ p) (Icc a b) volume := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ p) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' hp (a := b - a) (b := 0)).comp_sub_left b
    simpa [sub_sub_cancel, sub_zero] using h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_Icc_log_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Icc a b, Real.log (b - t) = (b - a) * Real.log (b - a) - (b - a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left Real.log b, sub_self, integral_log]
  ring

private lemma radialFunAt_le_two_mul_of_subset_closedBall {K : Set E} (hKc : IsCompact K)
    {R : ℝ} (hK : K ⊆ closedBall (0 : E) R) {x : E} (hx : ‖x‖ = 1)
    {z : E} (hz : z ∈ K) : radialFunAt K z x ≤ 2 * R := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hK hz)
  have hzr_le : ‖z + radialFunAt K z x • x‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hK (radialFunAt_smul_mem hKc hz hx0))
  have hnorm : ‖radialFunAt K z x • x‖ = radialFunAt K z x := by
    rw [norm_smul, Real.norm_of_nonneg (radialFunAt_nonneg K z x), hx, mul_one]
  have htri : ‖radialFunAt K z x • x‖ ≤ ‖z + radialFunAt K z x • x‖ + ‖z‖ := by
    calc ‖radialFunAt K z x • x‖ = ‖(z + radialFunAt K z x • x) - z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖z + radialFunAt K z x • x‖ + ‖z‖ := norm_sub_le _ _
  linarith

private lemma lintegral_lineSection_rpow {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K)
    {x : E} (hx : ‖x‖ = 1) {p : ℝ} (hp : -1 < p) (y : (ℝ ∙ x)ᗮ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (K.indicator (fun z ↦ (radialFunAt K z x) ^ p) ((y : E) + t • x)) =
      ENNReal.ofReal ((xrayLength K x (y : E)) ^ (1 + p) / (p + 1)) := by
  rcases ({t : ℝ | (y : E) + t • x ∈ K}).eq_empty_or_nonempty with hS | hSne
  · have hzero : ∀ t : ℝ, (y : E) + t • x ∉ K := fun t ht ↦ by
      have : t ∈ (∅ : Set ℝ) := hS ▸ ht; exact this
    simp_rw [indicator_of_notMem (hzero _)]
    rw [xrayLength_eq_zero_of_disjoint hzero, Real.zero_rpow (by linarith), zero_div,
      ENNReal.ofReal_zero, lintegral_zero]
  · obtain ⟨a, b, hab, hSab⟩ := exists_Icc_of_isCompact_convex
      (isCompact_lineSection hKc hx y) (convex_lineSection hK x y) hSne
    have hfun : (fun t : ℝ ↦
        ENNReal.ofReal (K.indicator (fun z ↦ (radialFunAt K z x) ^ p) ((y : E) + t • x))) =
        (Icc a b).indicator (fun t : ℝ ↦ ENNReal.ofReal ((b - t) ^ p)) := by
      funext t
      by_cases ht : t ∈ Icc a b
      · have hmem : (y : E) + t • x ∈ K := hSab.ge ht
        rw [indicator_of_mem hmem, indicator_of_mem ht,
          radialFunAt_eq_sub_of_lineSection_eq_Icc hSab ht]
      · have hnot : (y : E) + t • x ∉ K := fun h ↦ ht (hSab.subset h)
        rw [indicator_of_notMem hnot, indicator_of_notMem ht, ENNReal.ofReal_zero]
    rw [hfun, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_sub_rpow hab hp)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
          Real.rpow_nonneg (sub_nonneg.mpr ht.2) p),
      integral_Icc_sub_rpow hab hp, xrayLength_eq_sub_of_lineSection_eq_Icc hx hab hSab]

section MeasureSlices

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The X-ray length function `y ↦ xrayLength K x y` is `a.e.` measurable on `(ℝ ∙ x)ᗮ`. -/
theorem aemeasurable_xrayLength {K : Set E} (hKc : IsCompact K) {x : E} (hx : ‖x‖ = 1) :
    AEMeasurable (fun y : (ℝ ∙ x)ᗮ ↦ xrayLength K x (y : E)) volume := by
  have hmeas := TauCeti.aemeasurable_volume_lineSection x hx
    hKc.isClosed.measurableSet.nullMeasurableSet
  exact (ENNReal.measurable_toReal.comp_aemeasurable hmeas).congr (.of_forall fun y ↦ by
    simp [xrayLength_unit K hx (y : E), measureReal_def])

private lemma volumeReal_eq_integral_xrayLength {K : Set E} (hKc : IsCompact K)
    {x : E} (hx : ‖x‖ = 1) :
    Integrable (fun y : (ℝ ∙ x)ᗮ ↦ xrayLength K x (y : E)) volume ∧
      volume.real K = ∫ y : (ℝ ∙ x)ᗮ, xrayLength K x (y : E) := by
  have hmeas := TauCeti.aemeasurable_volume_lineSection x hx
    hKc.isClosed.measurableSet.nullMeasurableSet
  have hvol := TauCeti.volume_eq_lintegral_volume_lineSection x hx
    hKc.isClosed.measurableSet.nullMeasurableSet
  have hlt : ∫⁻ y : (ℝ ∙ x)ᗮ, volume {t : ℝ | (y : E) + t • x ∈ K} ≠ ∞ :=
    hvol ▸ hKc.measure_lt_top.ne
  have heq : (fun y : (ℝ ∙ x)ᗮ ↦ (volume {t : ℝ | (y : E) + t • x ∈ K}).toReal) =
      fun y : (ℝ ∙ x)ᗮ ↦ xrayLength K x (y : E) :=
    funext fun y ↦ by simp [xrayLength_unit K hx (y : E), measureReal_def]
  exact ⟨heq ▸ integrable_toReal_of_lintegral_ne_top hmeas hlt, by
    rw [measureReal_def, hvol, ← integral_toReal hmeas (ae_lt_top' hmeas hlt), heq]⟩

private lemma integrable_xrayLength_rpow {K : Set E} (hKc : IsCompact K)
    {x : E} (hx : ‖x‖ = 1) {p : ℝ} (hp : -1 < p) :
    Integrable (fun y : (ℝ ∙ x)ᗮ ↦ (xrayLength K x (y : E)) ^ (1 + p)) volume := by
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hKR : K ⊆ closedBall (0 : E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hP_cpt := isCompact_projShadow hKc x
  refine ((integrableOn_const hP_cpt.measure_lt_top.ne).integrable_indicator
    hP_cpt.isClosed.measurableSet (f := fun _ : (ℝ ∙ x)ᗮ ↦ (2 * R) ^ (1 + p))).mono'
    (((Real.continuous_rpow_const (by linarith : 0 ≤ 1 + p)).measurable.comp_aemeasurable
      (aemeasurable_xrayLength hKc hx)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (xrayLength_nonneg K x (y : E)) _)]
  by_cases hy : y ∈ projShadow K x
  · rw [indicator_of_mem hy]
    exact Real.rpow_le_rpow (xrayLength_nonneg K x (y : E))
      (xrayLength_le_two_mul_of_subset_closedBall (by positivity) hKR x (y : E)) (by linarith)
  · rw [indicator_of_notMem hy, xrayLength_eq_zero_of_notMem_projShadow hy,
      Real.zero_rpow (by linarith)]

private lemma integrable_xrayLength_mul_log {K : Set E} (hKc : IsCompact K)
    {x : E} (hx : ‖x‖ = 1) :
    Integrable (fun y : (ℝ ∙ x)ᗮ ↦ xrayLength K x (y : E) * Real.log (xrayLength K x (y : E)))
      volume := by
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hKR : K ⊆ closedBall (0 : E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hP_cpt := isCompact_projShadow hKc x
  refine ((integrableOn_const hP_cpt.measure_lt_top.ne).integrable_indicator
    hP_cpt.isClosed.measurableSet (f := fun _ : (ℝ ∙ x)ᗮ ↦ 1 + 2 * R * |Real.log (2 * R)|)).mono'
    ((Real.continuous_mul_log.measurable.comp_aemeasurable
      (aemeasurable_xrayLength hKc hx)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ projShadow K x
  · rw [indicator_of_mem hy]
    exact abs_mul_log_le (le_max_right R₀ 1) (xrayLength_nonneg K x (y : E))
      (xrayLength_le_two_mul_of_subset_closedBall (by positivity) hKR x (y : E))
  · rw [indicator_of_notMem hy, xrayLength_eq_zero_of_notMem_projShadow hy, zero_mul, abs_zero]

private lemma integrableOn_and_setIntegral_radialFunAt_rpow {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) {x : E} (hx : ‖x‖ = 1) :
    IntegrableOn (fun z ↦ (radialFunAt K z x) ^ p) K volume ∧
      ∫ z in K, (radialFunAt K z x) ^ p =
        (p + 1)⁻¹ * ∫ y : (ℝ ∙ x)ᗮ, (xrayLength K x (y : E)) ^ (1 + p) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  let g : E → ℝ := K.indicator fun z ↦ (radialFunAt K z x) ^ p
  have hg_meas : Measurable g :=
    measurable_indicator_comp_radialFunAt hK.isCompact hK.convex hx0 (measurable_id.pow_const p)
  have hg_nonneg : ∀ z : E, 0 ≤ g z := fun z ↦
    indicator_nonneg (fun w _ ↦ Real.rpow_nonneg (radialFunAt_nonneg K w x) p) z
  let h : (ℝ ∙ x)ᗮ → ℝ := fun y ↦ (xrayLength K x (y : E)) ^ (1 + p) / (p + 1)
  have hh_int : Integrable h volume :=
    (integrable_xrayLength_rpow hK.isCompact hx hp).div_const (p + 1)
  have hh_nonneg : ∀ y : (ℝ ∙ x)ᗮ, 0 ≤ h y := fun y ↦
    div_nonneg (Real.rpow_nonneg (xrayLength_nonneg K x (y : E)) _) (by linarith)
  have hlint : ∫⁻ z : E, ENNReal.ofReal (g z) = ENNReal.ofReal (∫ y : (ℝ ∙ x)ᗮ, h y) := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line x hx
      (show AEMeasurable (fun z : E ↦ ENNReal.ofReal (g z)) volume from
        (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable)]
    simp_rw [g, lintegral_lineSection_rpow hK.isCompact hK.convex hx hp]
    exact (ofReal_integral_eq_lintegral_ofReal hh_int (.of_forall hh_nonneg)).symm
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun z : E ↦ ‖g z‖ₑ) = fun z : E ↦ ENNReal.ofReal (g z) from
      funext fun z ↦ Real.eNorm_eq_ofReal (hg_nonneg z), hlint]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨(integrable_indicator_iff hK.measurableSet).mp hg_int, ?_⟩
  have hint_eq : ∫ z : E, g z = ∫ y : (ℝ ∙ x)ᗮ, h y :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nonneg) (integral_nonneg hh_nonneg)).mp
      (by rw [ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg), hlint])
  rw [← integral_indicator hK.measurableSet]
  change ∫ z : E, g z = _
  rw [hint_eq]; simp only [h]; rw [integral_div, div_eq_inv_mul]

private lemma integrableOn_and_setIntegral_log_radialFunAt {K : Set E} (hK : IsConvexBody K)
    {x : E} (hx : ‖x‖ = 1) :
    IntegrableOn (fun z ↦ Real.log (radialFunAt K z x)) K volume ∧
      ∫ z in K, Real.log (radialFunAt K z x) =
        (∫ y : (ℝ ∙ x)ᗮ, xrayLength K x (y : E) * Real.log (xrayLength K x (y : E))) -
          volume.real K := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hKR : K ⊆ closedBall (0 : E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hrpow_int : Integrable (K.indicator fun z ↦ (radialFunAt K z x) ^ (-1 / 2 : ℝ)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_and_setIntegral_radialFunAt_rpow hK (by norm_num : (-1 : ℝ) < -1 / 2) hx).1
  let f : E → ℝ := K.indicator fun z ↦ Real.log (radialFunAt K z x)
  have hf_int : Integrable f volume := by
    refine ((hrpow_int.const_mul 2).add
      ((integrableOn_const hK.volume_ne_top).integrable_indicator hK.measurableSet
        (f := fun _ : E ↦ |Real.log (2 * R)|))).mono'
      (measurable_indicator_comp_radialFunAt hK.isCompact hK.convex hx0
        Real.measurable_log).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    dsimp only [f]; rw [Real.norm_eq_abs]
    by_cases hz : z ∈ K
    · simp only [Pi.add_apply, indicator_of_mem hz]
      exact abs_log_le_two_mul_rpow_add (radialFunAt_nonneg K z x)
        (radialFunAt_le_two_mul_of_subset_closedBall hK.isCompact hKR hx hz)
    · simp [hz]
  have hf_prod_int :=
    (TauCeti.measurePreserving_orthogonalLineEquiv x hx).integrable_comp_of_integrable hf_int
  have hline : ∀ y : (ℝ ∙ x)ᗮ, ∫ t : ℝ, f ((y : E) + t • x) =
      xrayLength K x (y : E) * Real.log (xrayLength K x (y : E)) - xrayLength K x (y : E) := by
    intro y
    rcases ({t : ℝ | (y : E) + t • x ∈ K}).eq_empty_or_nonempty with hS | hSne
    · have hzero : ∀ t : ℝ, (y : E) + t • x ∉ K := fun t ht ↦ by
        have : t ∈ (∅ : Set ℝ) := hS ▸ ht; exact this
      simp_rw [f, indicator_of_notMem (hzero _)]
      rw [integral_zero, xrayLength_eq_zero_of_disjoint hzero]; simp
    · obtain ⟨a, b, hab, hSab⟩ := exists_Icc_of_isCompact_convex
        (isCompact_lineSection hK.isCompact hx y) (convex_lineSection hK.convex x y) hSne
      have hfun : (fun t : ℝ ↦ f ((y : E) + t • x)) =
          (Icc a b).indicator (fun t : ℝ ↦ Real.log (b - t)) := by
        funext t
        by_cases ht : t ∈ Icc a b
        · have hmem : (y : E) + t • x ∈ K := hSab.ge ht
          simp only [f, indicator_of_mem hmem, indicator_of_mem ht,
            radialFunAt_eq_sub_of_lineSection_eq_Icc hSab ht]
        · have hnot : (y : E) + t • x ∉ K := fun h ↦ ht (hSab.subset h)
          simp only [f, indicator_of_notMem hnot, indicator_of_notMem ht]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_log_sub hab,
        xrayLength_eq_sub_of_lineSection_eq_Icc hx hab hSab]
  refine ⟨(integrable_indicator_iff hK.measurableSet).mp hf_int, ?_⟩
  rw [← integral_indicator hK.measurableSet]
  change ∫ z : E, f z = _
  rw [← (TauCeti.measurePreserving_orthogonalLineEquiv x hx).integral_comp'
    (f := (TauCeti.orthogonalLineEquiv x hx).toHomeomorph.toMeasurableEquiv) f]
  change ∫ q : (ℝ ∙ x)ᗮ × ℝ, (f ∘ TauCeti.orthogonalLineEquiv x hx) q ∂(volume.prod volume) = _
  rw [integral_prod _ hf_prod_int]
  simp only [Function.comp_apply, TauCeti.orthogonalLineEquiv_apply, hline]
  obtain ⟨hX_int, hvol⟩ := volumeReal_eq_integral_xrayLength hK.isCompact hx
  rw [integral_sub (integrable_xrayLength_mul_log hK.isCompact hx) hX_int, ← hvol]

/-- Strict positivity of `∫ y, X_x K(y)^(1 + p)` for `p > -1` and unit direction `x`. -/
theorem integral_xrayLength_rpow_pos {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) {x : E} (hx : ‖x‖ = 1) :
    0 < ∫ y : (ℝ ∙ x)ᗮ, (xrayLength K x (y : E)) ^ (1 + p) := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let y₀ : (ℝ ∙ x)ᗮ := ⟨(ℝ ∙ x)ᗮ.starProjection p₀, Submodule.starProjection_apply_mem _ p₀⟩
  let t₀ : ℝ := ⟪x, p₀⟫
  have hp₀_decomp : (y₀ : E) + t₀ • x = p₀ := by
    have hsub := (ℝ ∙ x)ᗮ.sub_starProjection_mem_orthogonal p₀
    rw [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    have hc_eq : c = t₀ := by
      have h1 : ⟪x, p₀ - (y₀ : E)⟫ = c := by
        rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₀.2,
        sub_zero] at h1
      exact h1.symm
    rw [← hc_eq, hc]; abel
  let B : Set (ℝ ∙ x)ᗮ := ball y₀ (r / 2)
  have hB_fin : (volume : Measure (ℝ ∙ x)ᗮ) B ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall y₀ (r / 2)).measure_lt_top).ne
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨y₀, mem_ball_self (half_pos hr_pos)⟩).ne'
      hB_fin
  have hX_ge : ∀ y ∈ B, r ≤ xrayLength K x (y : E) := by
    intro y hy
    have hy_norm : ‖(y : E) - (y₀ : E)‖ < r / 2 := by
      simpa [B, Metric.mem_ball, dist_eq_norm] using hy
    have hsub_sec : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ {t : ℝ | (y : E) + t • x ∈ K} := by
      intro t ht
      refine hr_sub ?_
      rw [Metric.mem_closedBall, dist_eq_norm, ← hp₀_decomp,
        show ((y : E) + t • x) - ((y₀ : E) + t₀ • x) =
            (((y - y₀ : (ℝ ∙ x)ᗮ) : E) + (t - t₀) • x) by
          simp only [Submodule.coe_sub, sub_smul]; abel]
      have hsq := TauCeti.norm_add_smul_sq x hx (y - y₀) (t - t₀)
      have ht_sq : (t - t₀) ^ 2 ≤ (r / 2) ^ 2 :=
        sq_abs (t - t₀) ▸ sq_le_sq' (by linarith [abs_nonneg (t - t₀)])
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hy_sq : ‖(y - y₀ : (ℝ ∙ x)ᗮ)‖ ^ 2 ≤ (r / 2) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (y - y₀)])
          (show ‖(y : E) - (y₀ : E)‖ ≤ r / 2 from hy_norm.le)
      nlinarith [norm_nonneg (((y - y₀ : (ℝ ∙ x)ᗮ) : E) + (t - t₀) • x)]
    rw [xrayLength_unit K hx (y : E)]
    have hsec_fin : (volume : Measure ℝ) {t : ℝ | (y : E) + t • x ∈ K} ≠ ∞ :=
      (isCompact_lineSection hK.isCompact hx y).measure_lt_top.ne
    have hmono := measureReal_mono hsub_sec hsec_fin
    rw [measureReal_def, Real.volume_Icc, show (t₀ + r / 2) - (t₀ - r / 2) = r by ring,
      ENNReal.toReal_ofReal hr_pos.le] at hmono
    exact hmono
  have hlow_int : Integrable (B.indicator fun _ ↦ r ^ (1 + p)) volume :=
    (integrableOn_const hB_fin).integrable_indicator isOpen_ball.measurableSet
  have hlow_pos : 0 < ∫ y : (ℝ ∙ x)ᗮ, B.indicator (fun _ ↦ r ^ (1 + p)) y := by
    rw [integral_indicator_const _ isOpen_ball.measurableSet, smul_eq_mul]
    exact mul_pos hB_pos (Real.rpow_pos_of_pos hr_pos _)
  refine hlow_pos.trans_le (integral_mono hlow_int (integrable_xrayLength_rpow hK.isCompact hx hp)
    fun y ↦ ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]; exact Real.rpow_le_rpow hr_pos.le (hX_ge y hy) (by linarith)
  · rw [indicator_of_notMem hy]; exact Real.rpow_nonneg (xrayLength_nonneg K x (y : E)) _

end MeasureSlices

end SliceHelpers

/-! ### Proposition 1: Gardner–Zhang X-ray integral representation -/

section GZXray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gardner–Zhang X-ray formula (`p ≠ 0`)**: for a full-dimensional convex body $K \subseteq E$,
parameter $p > -1$ with $p \ne 0$, and unit direction $x \in E$ (`‖x‖ = 1`),
$$\|x\|_{R_p K} = \left( ((p + 1) |K|_n)^{-1} \int_{\langle x \rangle^\perp}
X_x K(y)^{1 + p} \, dy \right)^{-1 / p}.$$ -/
theorem radialMeanNorm_eq_xray_integral {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) (hp0 : p ≠ 0) {x : E} (hx : ‖x‖ = 1) :
    radialMeanNorm K p x =
      (((p + 1) * volume.real K)⁻¹ *
        ∫ y : (ℝ ∙ x)ᗮ, (xrayLength K x (y : E)) ^ (1 + p)) ^ (-p⁻¹) := by
  rw [radialMeanNorm_of_ne_zero K hp0 (fun h ↦ by simp [h] at hx),
    (integrableOn_and_setIntegral_radialFunAt_rpow hK hp hx).2]
  congr 1; rw [mul_inv]; ring

/-- **Gardner–Zhang X-ray formula (`p = 0`)**: for a full-dimensional convex body $K \subseteq E$
and unit direction $x \in E$ (`‖x‖ = 1`),
$$\|x\|_{R_0 K} = \exp \left( 1 - |K|_n^{-1} \int_{\langle x \rangle^\perp}
X_x K(y) \log(X_x K(y)) \, dy \right).$$ -/
theorem radialMeanNorm_zero_param_eq_xray_integral {K : Set E} (hK : IsConvexBody K)
    {x : E} (hx : ‖x‖ = 1) :
    radialMeanNorm K 0 x =
      Real.exp (1 - (volume.real K)⁻¹ *
        ∫ y : (ℝ ∙ x)ᗮ, xrayLength K x (y : E) * Real.log (xrayLength K x (y : E))) := by
  rw [radialMeanNorm_zero_param K (fun h ↦ by simp [h] at hx),
    (integrableOn_and_setIntegral_log_radialFunAt hK hx).2]
  congr 1
  rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, inv_mul_cancel₀ hK.volumeReal_pos.ne']
  ring

private noncomputable def orthLinePlanarEquiv (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] (ℝ ∙ x)ᗮ where
  toFun t := ⟨t • rotRight x, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
    rw [real_inner_smul_left, inner_rotRight_self, mul_zero])⟩
  map_add' s t := Subtype.ext (add_smul s t (rotRight x))
  map_smul' c t := Subtype.ext (mul_smul c t (rotRight x))
  invFun y := ⟪(y : EuclideanSpace ℝ (Fin 2)), rotRight x⟫
  left_inv t := by
    change ⟪t • rotRight x, rotRight x⟫ = t
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rotRight, hx, one_pow, mul_one]
  right_inv y := by
    apply Subtype.ext
    have hdot : x 0 * y.1 0 + x 1 * y.1 1 = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    have hnorm : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hinner : ⟪(y : EuclideanSpace ℝ (Fin 2)), rotRight x⟫ =
        y.1 0 * x 1 - y.1 1 * x 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, rotRight_apply_zero, rotRight_apply_one]; ring
    ext i; fin_cases i
    · change ⟪(y : EuclideanSpace ℝ (Fin 2)), rotRight x⟫ * rotRight x 0 = y.1 0
      rw [hinner, rotRight_apply_zero]; linear_combination y.1 0 * hnorm - x 0 * hdot
    · change ⟪(y : EuclideanSpace ℝ (Fin 2)), rotRight x⟫ * rotRight x 1 = y.1 1
      rw [hinner, rotRight_apply_one]; linear_combination y.1 1 * hnorm - x 1 * hdot
  norm_map' t := by
    change ‖t • rotRight x‖ = ‖t‖; rw [norm_smul, norm_rotRight, hx, mul_one]

/-- **Planar Gardner–Zhang X-ray formula**: for a planar full-dimensional convex body
$K \subseteq \mathbb{R}^2$, parameter $p > -1$ with $p \ne 0$, and unit vector $x \in \mathbb{R}^2$
(`‖x‖ = 1`),
$$\|x\|_{R_p K} = \left( ((p + 1) |K|_2)^{-1} \int_{-\infty}^{\infty}
X_x K(t \cdot R x)^{1 + p} \, dt \right)^{-1 / p}.$$ -/
theorem radialMeanNorm_eq_xray_integral_planar {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) (hp0 : p ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    radialMeanNorm K p x =
      (((p + 1) * volume.real K)⁻¹ *
        ∫ t : ℝ, (xrayLength K x (t • rotRight x)) ^ (1 + p)) ^ (-p⁻¹) := by
  rw [radialMeanNorm_eq_xray_integral hK hp hp0 hx]
  congr 2
  rw [← (orthLinePlanarEquiv x hx).measurePreserving.integral_comp'
    (f := (orthLinePlanarEquiv x hx).toHomeomorph.toMeasurableEquiv)
    (fun y : (ℝ ∙ x)ᗮ ↦ (xrayLength K x (y : EuclideanSpace ℝ (Fin 2))) ^ (1 + p))]
  rfl

/-- **Verified counterexample to the literal numerator factor in source Eq. (2)**: on the symmetric
unit square $K = [-1, 1]^2 \subseteq \mathbb{R}^2$ (`IsConvexBody (symmUnitCube 2)`) with
$p = -1/2 \in (-1, 0)$ and unit vector $e_0 = (1, 0)$, the true value is
$\|e_0\|_{R_{-1/2} K} = 2$, whereas placing $(p + 1) |K|_2$ in the numerator instead of the
denominator yields $32 \ne 2$. -/
theorem erratum_prop_GZXray_counterexample :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := symmUnitCube 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p : ℝ := -1 / 2
    IsConvexBody K ∧ -1 < p ∧ p < 0 ∧ ‖e₀‖ = 1 ∧
      radialMeanNorm K p e₀ ≠
        (((p + 1) * volume.real K) *
          ∫ y : (ℝ ∙ e₀)ᗮ,
            (xrayLength K e₀ (y : EuclideanSpace ℝ (Fin 2))) ^ (1 + p)) ^ (-p⁻¹) := by
  intro K e₀ p
  have hK : IsConvexBody K := isConvexBody_symmUnitCube 2
  have hp1 : -1 < p := by norm_num [p]
  have hp2 : p < 0 := by norm_num [p]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  refine ⟨hK, hp1, hp2, he₀, ?_⟩
  have hvol : volume.real K = 4 := by
    change volume.real (symmUnitCube 2) = 4; rw [volumeReal_symmUnitCube]; norm_num
  have hX : ∀ t : ℝ, xrayLength K e₀ (t • rotRight e₀) =
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) t := by
    intro t
    rw [xrayLength_unit K he₀]
    have hset : {s : ℝ | t • rotRight e₀ + s • e₀ ∈ K} =
        if t ∈ Icc (-1 : ℝ) 1 then Icc (-1 : ℝ) 1 else ∅ := by
      ext s; simp only [K, mem_ofPred_eq, mem_symmUnitCube_iff]
      have h0 : (t • rotRight e₀ + s • e₀) 0 = s := by simp [e₀, rotRight_apply_zero]
      have h1 : (t • rotRight e₀ + s • e₀) 1 = -t := by simp [e₀, rotRight_apply_one]
      have hiff : (∀ i : Fin 2, |(t • rotRight e₀ + s • e₀) i| ≤ 1) ↔ |s| ≤ 1 ∧ |t| ≤ 1 :=
        ⟨fun h ↦ ⟨by simpa [h0] using h 0, by simpa [h1, abs_neg] using h 1⟩, fun ⟨hs, ht⟩ i ↦ by
          fin_cases i
          · simpa [h0] using hs
          · simpa [h1, abs_neg] using ht⟩
      rw [hiff, abs_le, abs_le]; by_cases ht : -1 ≤ t ∧ t ≤ 1 <;> simp [ht]
    rw [hset]
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp only [ht, ite_true, indicator_of_mem ht, measureReal_def, Real.volume_Icc]; norm_num
    · simp only [ht, ite_false, indicator_of_notMem ht, measureReal_empty]
  have hint : ∫ y : (ℝ ∙ e₀)ᗮ,
      (xrayLength K e₀ (y : EuclideanSpace ℝ (Fin 2))) ^ (1 + p) =
        2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← (orthLinePlanarEquiv e₀ he₀).measurePreserving.integral_comp'
      (f := (orthLinePlanarEquiv e₀ he₀).toHomeomorph.toMeasurableEquiv)
      (fun y : (ℝ ∙ e₀)ᗮ ↦ (xrayLength K e₀ (y : EuclideanSpace ℝ (Fin 2))) ^ (1 + p))]
    change ∫ t : ℝ, (xrayLength K e₀ (t • rotRight e₀)) ^ (1 + p) = _
    have hfun : (fun t : ℝ ↦ (xrayLength K e₀ (t • rotRight e₀)) ^ (1 + p)) =
        (Icc (-1 : ℝ) 1).indicator fun _ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      funext t; rw [hX t]
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem ht, indicator_of_mem ht]; norm_num [p]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, Real.zero_rpow (by norm_num [p])]
    rw [hfun, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, measureReal_def,
      Real.volume_Icc]; norm_num
  rw [radialMeanNorm_eq_xray_integral hK hp1 (by norm_num [p]) he₀, hint, hvol,
    show (p + 1) * (4 : ℝ) = 2 by norm_num [p], show -p⁻¹ = (2 : ℝ) by norm_num [p]]
  have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlhs : ((2 : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) = 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, hsq]
  have hrhs : ((2 : ℝ) * (2 * (2 : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) = 32 := by
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
      Real.mul_rpow (by norm_num) (by positivity), hsq]; norm_num
  rw [hlhs, hrhs]; norm_num

end GZXray

/-! ### Orthogonal equivariance, homogeneity, positivity, and star-convexity -/

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equivariance of `radialMeanNorm` under linear isometric equivalences:
$\|e v\|_{R_p(e K)} = \|v\|_{R_p K}$. -/
theorem radialMeanNorm_image_linearIsometryEquiv (K : Set E) (p : ℝ)
    (e : E ≃ₗᵢ[ℝ] E) (v : E) :
    radialMeanNorm (e '' K) p (e v) = radialMeanNorm K p v := by
  have hvol : volume.real (e '' K) = volume.real K := by
    have hpre : e.symm.toMeasurableEquiv ⁻¹' K = e '' K := by
      ext z; simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, mem_image]
      exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
        fun ⟨w, hw, h⟩ ↦ by rwa [← h, e.symm_apply_apply]⟩
    rw [← hpre, measureReal_def, measureReal_def,
      e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv)]
  have hrad : ∀ z : E, radialFunAt (e '' K) (e z) (e v) = radialFunAt K z v := fun z ↦ by
    rw [radialFunAt_eq_sSup, radialFunAt_eq_sSup]
    congr 1; ext c; simp only [mem_ofPred_eq, mem_image]
    refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw, hwEq⟩ ↦ ?_, fun h ↦
      ⟨z + c • v, h, by rw [map_add, map_smul]⟩⟩
    rwa [← (e.injective (by rw [hwEq, map_add, map_smul]) : w = z + c • v)]
  rw [radialMeanNorm_def, radialMeanNorm_def, e.norm_map, hvol]
  split_ifs
  · rfl
  · rw [e.measurePreserving.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    simp_rw [hrad]
  · rw [e.measurePreserving.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    simp_rw [hrad]

/-- Positive $1$-homogeneity of `radialMeanNorm` at parameter $p = 0$ for a full-dimensional
convex body $K \subseteq E$: $\|t v\|_{R_0 K} = t \|v\|_{R_0 K}$ for all $t > 0$. -/
theorem radialMeanNorm_zero_param_smul_pos {K : Set E} (hK : IsConvexBody K)
    {t : ℝ} (ht : 0 < t) (v : E) :
    radialMeanNorm K 0 (t • v) = t * radialMeanNorm K 0 v := by
  have hunit : ∀ {u : E} (_ : ‖u‖ = 1) {c : ℝ} (_ : 0 < c),
      radialMeanNorm K 0 (c • u) = c * radialMeanNorm K 0 u := by
    intro u hu c hc
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    rw [radialMeanNorm_zero_param K (smul_ne_zero hc.ne' hu0), radialMeanNorm_zero_param K hu0]
    have hae : ∀ᵐ z ∂(volume.restrict K),
        Real.log (radialFunAt K z (c • u)) = -Real.log c + Real.log (radialFunAt K z u) := by
      filter_upwards [ae_restrict_mem hK.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (hK.convex.addHaar_frontier volume))]
        with z hzK hzF
      have hz_int : z ∈ interior K := by_contra fun hni ↦ hzF ⟨subset_closure hzK, hni⟩
      have hrad_pos := radialFunAt_pos_of_mem_interior hK.isCompact hz_int hu0
      rw [radialFunAt_smul_pos K z hc u, Real.log_mul (inv_ne_zero hc.ne') hrad_pos.ne',
        Real.log_inv]
    rw [integral_congr_ae hae,
      integral_add (integrableOn_const hK.volume_ne_top)
        (integrableOn_and_setIntegral_log_radialFunAt hK hu).1,
      setIntegral_const, smul_eq_mul, mul_add,
      show -(volume.real K)⁻¹ * (volume.real K * -Real.log c) = Real.log c by
        field_simp [hK.volumeReal_pos.ne'],
      Real.exp_add, Real.exp_log hc]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc radialMeanNorm K 0 (t • v)
        = radialMeanNorm K 0 ((t * ‖v‖) • (‖v‖⁻¹ • v)) := by
          rw [mul_smul, norm_smul_inv_smul_self hv]
      _ = (t * ‖v‖) * radialMeanNorm K 0 (‖v‖⁻¹ • v) :=
          hunit (norm_inv_smul_self hv) (mul_pos ht hnv)
      _ = t * (‖v‖ * radialMeanNorm K 0 (‖v‖⁻¹ • v)) := mul_assoc t ‖v‖ _
      _ = t * radialMeanNorm K 0 v := by
          rw [← hunit (norm_inv_smul_self hv) hnv, norm_smul_inv_smul_self hv]

/-- Evenness of `radialMeanNorm`: for a full-dimensional convex body $K \subseteq E$ and
$p > -1$, $\|-v\|_{R_p K} = \|v\|_{R_p K}$ for all $v \in E$. -/
theorem radialMeanNorm_neg {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) (v : E) :
    radialMeanNorm K p (-v) = radialMeanNorm K p v := by
  have hunit : ∀ {u : E} (_ : ‖u‖ = 1), radialMeanNorm K p (-u) = radialMeanNorm K p u := by
    intro u hu
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    have horth : (ℝ ∙ (-u))ᗮ = (ℝ ∙ u)ᗮ := congrArg Submodule.orthogonal (by
      rw [← neg_one_smul ℝ u]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) u)
    let e : (ℝ ∙ (-u))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
    by_cases hp0 : p = 0
    · subst hp0
      have hint : ∫ y : (ℝ ∙ (-u))ᗮ,
          xrayLength K (-u) (y : E) * Real.log (xrayLength K (-u) (y : E)) =
          ∫ y : (ℝ ∙ u)ᗮ, xrayLength K u (y : E) * Real.log (xrayLength K u (y : E)) := by
        rw [← e.measurePreserving.integral_comp' (f := e.toHomeomorph.toMeasurableEquiv)
          (fun y : (ℝ ∙ u)ᗮ ↦ xrayLength K u (y : E) * Real.log (xrayLength K u (y : E)))]
        exact integral_congr_ae (.of_forall fun y ↦ by
          change xrayLength K (-u) (y : E) * Real.log (xrayLength K (-u) (y : E)) =
            xrayLength K u (y : E) * Real.log (xrayLength K u (y : E))
          rw [xrayLength_neg_dir])
      rw [radialMeanNorm_zero_param_eq_xray_integral hK hnu,
        radialMeanNorm_zero_param_eq_xray_integral hK hu, hint]
    · have hint : ∫ y : (ℝ ∙ (-u))ᗮ, (xrayLength K (-u) (y : E)) ^ (1 + p) =
          ∫ y : (ℝ ∙ u)ᗮ, (xrayLength K u (y : E)) ^ (1 + p) := by
        rw [← e.measurePreserving.integral_comp' (f := e.toHomeomorph.toMeasurableEquiv)
          (fun y : (ℝ ∙ u)ᗮ ↦ (xrayLength K u (y : E)) ^ (1 + p))]
        exact integral_congr_ae (.of_forall fun y ↦ by
          change (xrayLength K (-u) (y : E)) ^ (1 + p) = (xrayLength K u (y : E)) ^ (1 + p)
          rw [xrayLength_neg_dir])
      rw [radialMeanNorm_eq_xray_integral hK hp hp0 hnu,
        radialMeanNorm_eq_xray_integral hK hp hp0 hu, hint]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnv_eq : ‖v‖ • (-(‖v‖⁻¹ • v)) = -v := by rw [smul_neg, norm_smul_inv_smul_self hv]
    by_cases hp0 : p = 0
    · subst hp0
      rw [← hnv_eq, radialMeanNorm_zero_param_smul_pos hK hnv _, hunit (norm_inv_smul_self hv),
        ← radialMeanNorm_zero_param_smul_pos hK hnv _, norm_smul_inv_smul_self hv]
    · rw [← hnv_eq, radialMeanNorm_smul_pos K hp0 hnv _, hunit (norm_inv_smul_self hv),
        ← radialMeanNorm_smul_pos K hp0 hnv _, norm_smul_inv_smul_self hv]

/-- For every full-dimensional convex body $K \subseteq E$ and parameter $p > -1$, the radial mean
functional $\|\cdot\|_{R_p K}$ is homogeneous of degree $1$. -/
theorem isHomogeneousOfDegree_one_radialMeanNorm {K : Set E} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) : IsHomogeneousOfDegree 1 (radialMeanNorm K p) := by
  refine ⟨radialMeanNorm_nonneg K p, fun t v ↦ ?_⟩
  rw [Real.rpow_one]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, show t • v = (-t) • (-v) by rw [neg_smul, smul_neg, neg_neg]]
    by_cases hp0 : p = 0
    · subst hp0
      rw [radialMeanNorm_zero_param_smul_pos hK (neg_pos.mpr ht) (-v), radialMeanNorm_neg hK hp v]
    · rw [radialMeanNorm_smul_pos K hp0 (neg_pos.mpr ht) (-v), radialMeanNorm_neg hK hp v]
  · simp
  · rw [abs_of_pos ht]
    by_cases hp0 : p = 0
    · subst hp0; exact radialMeanNorm_zero_param_smul_pos hK ht v
    · exact radialMeanNorm_smul_pos K hp0 ht v

/-- Factorization `‖v‖_{R_p K} = ‖v‖ * ‖‖v‖⁻¹ • v‖_{R_p K}` for `v ≠ 0` and `p > -1`. -/
theorem radialMeanNorm_eq_norm_mul_unit {K : Set E} (hK : IsConvexBody K) {p : ℝ}
    (hp : -1 < p) {v : E} (hv : v ≠ 0) :
    radialMeanNorm K p v = ‖v‖ * radialMeanNorm K p (‖v‖⁻¹ • v) := by
  have h := (isHomogeneousOfDegree_one_radialMeanNorm hK hp).smul_of_pos (norm_pos_iff.mpr hv)
    (‖v‖⁻¹ • v)
  rwa [Real.rpow_one, norm_smul_inv_smul_self hv] at h

/-- Strict positivity of `radialMeanNorm` away from the origin: for a full-dimensional convex
body $K \subseteq E$, $p > -1$, and $v \ne 0$, we have $\|v\|_{R_p K} > 0$. -/
theorem radialMeanNorm_pos {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p)
    {v : E} (hv : v ≠ 0) : 0 < radialMeanNorm K p v := by
  rw [radialMeanNorm_eq_norm_mul_unit hK hp hv]
  refine mul_pos (norm_pos_iff.mpr hv) ?_
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_inv_smul_self hv
  by_cases hp0 : p = 0
  · subst hp0; rw [radialMeanNorm_zero_param_eq_xray_integral hK hu]; exact Real.exp_pos _
  · rw [radialMeanNorm_eq_xray_integral hK hp hp0 hu]
    exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr (mul_pos (by linarith) hK.volumeReal_pos))
      (integral_xrayLength_rpow_pos hK hp hu)) _

/-- For every full-dimensional convex body $K \subseteq E$ and parameter $p > -1$, the radial mean
body $R_p K$ is star-convex with respect to the origin. -/
theorem starConvex_radialMeanBody {K : Set E} (hK : IsConvexBody K) {p : ℝ} (hp : -1 < p) :
    StarConvex ℝ (0 : E) (radialMeanBody K p) := by
  intro x hx a b ha hb hab
  rw [smul_zero, zero_add, mem_radialMeanBody,
    (isHomogeneousOfDegree_one_radialMeanNorm hK hp).smul b x, Real.rpow_one, abs_of_nonneg hb]
  exact (mul_le_mul (by linarith) (mem_radialMeanBody.mp hx)
    (radialMeanNorm_nonneg K p x) zero_le_one).trans_eq (one_mul 1)

end BasicProperties

end Papers.arxiv_2412_01475
