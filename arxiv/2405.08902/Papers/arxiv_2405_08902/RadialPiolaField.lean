module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.AngularAndJacobianLagrangians

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Radial Piola Vector Field and Planar Rectangle Divergence Identity

This helper module constructs the $C^1$ radial vector field $V(w) = P(|w|^2) w$ without origin
singularity associated to a continuous radial weight $N \in C([R_1, R_2])$ and establishes the
classical Piola divergence identity on periodic strip rectangles for $C^2$ planar maps in
David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v1`, Section 3).

## Main declarations

* `Papers.arxiv_2405_08902.exists_radial_piola_vectorField`:
  produces a globally Lipschitz $C^1$ vector field $V : \mathbb{C} \to \mathbb{C}$ with bounded
  planar divergence such that $V(w) = 0$ on $|w| = R_1$,
  $V(w) = R_2^{-2} (\int_{R_1}^{R_2} s\,N(s)\,ds)\,w$ on $|w| = R_2$, and
  $\mathrm{div} V(w) = N(|w|)$ for $R_1 \le |w| \le R_2$.
* `Papers.arxiv_2405_08902.smooth_piola_rectangle_integral`:
  establishes the Piola divergence identity on $(a_1, b_1) \times (0, 2\pi)$ for $C^2$ maps
  $u : \mathbb{C} \to \mathbb{C}$ that are $2\pi i$-periodic on $[a_1, b_1]$.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Smooth Radial Potential and Vector Field Without Origin Singularity -/

section RadialPotentialVectorField

private def radialCoeffExt {R₁ R₂ : ℝ} (hR : R₁ < R₂) (N : ℝ → ℝ) (s : ℝ) : ℝ :=
  N (Set.projIcc R₁ R₂ hR.le s)

private lemma continuous_radialCoeffExt {R₁ R₂ : ℝ} (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) : Continuous (radialCoeffExt hR N) :=
  hN.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
    (Set.projIcc R₁ R₂ hR.le s).2

private lemma radialCoeffExt_eq_of_mem {R₁ R₂ : ℝ} (hR : R₁ < R₂) (N : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc R₁ R₂) : radialCoeffExt hR N s = N s := by
  simp [radialCoeffExt, projIcc_of_mem hR.le hs]

private lemma exists_bound_radialCoeffExt {R₁ R₂ : ℝ} (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) :
    ∃ M, 0 ≤ M ∧ ∀ s : ℝ, |radialCoeffExt hR N s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hN
  refine ⟨max M 0, le_max_right M 0, fun s ↦ ?_⟩
  exact (hM _ (Set.projIcc R₁ R₂ hR.le s).2).trans (le_max_left M 0)

private def radialPrim (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ) (q : ℝ) : ℝ :=
  if R₁ ^ 2 ≤ q then
    q⁻¹ * ∫ v in (R₁ ^ 2)..q, (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)
  else
    (N R₁ / (2 * R₁ ^ 2)) * (q - R₁ ^ 2)

private def radialPrimDeriv (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ) (q : ℝ) : ℝ :=
  if R₁ ^ 2 ≤ q then
    ((1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt q) * q -
      ∫ v in (R₁ ^ 2)..q, (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)) / (q ^ 2)
  else
    N R₁ / (2 * R₁ ^ 2)

private lemma hasDerivAt_radialPrim (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) (q : ℝ) :
    HasDerivAt (radialPrim R₁ R₂ hR N) (radialPrimDeriv R₁ R₂ hR N q) q := by
  let g : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_radialCoeffExt hR hN).comp Real.continuous_sqrt)
  let F : ℝ → ℝ := fun y ↦ ∫ v in (R₁ ^ 2)..y, g v
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (g y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (R₁ ^ 2) y)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hg_cont.continuousAt
  have hR₁_sq_pos : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁
  have hR₁_eq : g (R₁ ^ 2) = (1 / 2 : ℝ) * N R₁ := by
    dsimp [g]
    rw [Real.sqrt_sq hR₁.le, radialCoeffExt_eq_of_mem hR N ⟨le_rfl, hR.le⟩]
  rcases lt_trichotomy q (R₁ ^ 2) with hlt | rfl | hgt
  · have hP_eq : radialPrim R₁ R₂ hR N =ᶠ[𝓝 q]
        fun y ↦ (N R₁ / (2 * R₁ ^ 2)) * (y - R₁ ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [radialPrim, not_le.mpr hy]
    have hd : HasDerivAt (fun y : ℝ ↦ (N R₁ / (2 * R₁ ^ 2)) * (y - R₁ ^ 2))
        (N R₁ / (2 * R₁ ^ 2)) q := by
      simpa using ((hasDerivAt_id q).sub_const (R₁ ^ 2)).const_mul (N R₁ / (2 * R₁ ^ 2))
    have hP'_eq : radialPrimDeriv R₁ R₂ hR N q = N R₁ / (2 * R₁ ^ 2) := by
      simp [radialPrimDeriv, not_le.mpr hlt]
    rw [hP'_eq]
    exact hd.congr_of_eventuallyEq hP_eq
  · have hval_eq : radialPrimDeriv R₁ R₂ hR N (R₁ ^ 2) = N R₁ / (2 * R₁ ^ 2) := by
      simp only [radialPrimDeriv, le_refl, ↓reduceIte, intervalIntegral.integral_same, sub_zero]
      change (g (R₁ ^ 2) * R₁ ^ 2) / (R₁ ^ 2) ^ 2 = N R₁ / (2 * R₁ ^ 2)
      rw [hR₁_eq]
      field_simp [hR₁.ne']
    rw [hval_eq]
    have hd_left : HasDerivWithinAt (radialPrim R₁ R₂ hR N)
        (N R₁ / (2 * R₁ ^ 2)) (Iic (R₁ ^ 2)) (R₁ ^ 2) := by
      have hd0 : HasDerivWithinAt (fun y : ℝ ↦ (N R₁ / (2 * R₁ ^ 2)) * (y - R₁ ^ 2))
          (N R₁ / (2 * R₁ ^ 2)) (Iic (R₁ ^ 2)) (R₁ ^ 2) :=
        (((hasDerivAt_id (R₁ ^ 2)).sub_const (R₁ ^ 2)).const_mul
          (N R₁ / (2 * R₁ ^ 2))).hasDerivWithinAt.congr_deriv (by simp)
      refine hd0.congr (fun y (hy : y ≤ R₁ ^ 2) ↦ ?_) (by simp [radialPrim])
      rcases lt_or_eq_of_le hy with hylt | rfl
      · simp [radialPrim, not_le.mpr hylt]
      · simp [radialPrim]
    have hd_right : HasDerivWithinAt (radialPrim R₁ R₂ hR N)
        (N R₁ / (2 * R₁ ^ 2)) (Ici (R₁ ^ 2)) (R₁ ^ 2) := by
      have hquot : HasDerivAt (fun y : ℝ ↦ F y / y)
          ((g (R₁ ^ 2) * R₁ ^ 2 - F (R₁ ^ 2) * 1) / (R₁ ^ 2) ^ 2) (R₁ ^ 2) :=
        (hF_deriv (R₁ ^ 2)).div (hasDerivAt_id (R₁ ^ 2)) hR₁_sq_pos.ne'
      have hquot_val : (g (R₁ ^ 2) * R₁ ^ 2 - F (R₁ ^ 2) * 1) / (R₁ ^ 2) ^ 2 =
          N R₁ / (2 * R₁ ^ 2) := by
        have hF0 : F (R₁ ^ 2) = 0 := intervalIntegral.integral_same
        rw [hR₁_eq, hF0]
        field_simp [hR₁.ne']
        ring
      rw [hquot_val] at hquot
      refine hquot.hasDerivWithinAt.congr (fun y (hy : R₁ ^ 2 ≤ y) ↦ ?_) ?_
      · simp [radialPrim, hy, F, g, div_eq_inv_mul]
      · simp [radialPrim, F, g]
    exact (hd_left.union hd_right).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · have hq_ne : q ≠ 0 := (lt_trans hR₁_sq_pos hgt).ne'
    have hP_eq : radialPrim R₁ R₂ hR N =ᶠ[𝓝 q] fun y ↦ F y / y := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [radialPrim, hy.le, F, g, div_eq_inv_mul]
    have hquot : HasDerivAt (fun y : ℝ ↦ F y / y) ((g q * q - F q * 1) / q ^ 2) q :=
      (hF_deriv q).div (hasDerivAt_id q) hq_ne
    have hP'_eq : radialPrimDeriv R₁ R₂ hR N q = (g q * q - F q * 1) / q ^ 2 := by
      simp [radialPrimDeriv, hgt.le, F, g]
    rw [hP'_eq]
    exact hquot.congr_of_eventuallyEq hP_eq

private lemma continuous_radialPrimDeriv {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) : Continuous (radialPrimDeriv R₁ R₂ hR N) := by
  let g : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_radialCoeffExt hR hN).comp Real.continuous_sqrt)
  let F : ℝ → ℝ := fun y ↦ ∫ v in (R₁ ^ 2)..y, g v
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) (R₁ ^ 2)
  have hR₁_sq_pos : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁
  have hR₁_eq : g (R₁ ^ 2) = (1 / 2 : ℝ) * N R₁ := by
    dsimp [g]
    rw [Real.sqrt_sq hR₁.le, radialCoeffExt_eq_of_mem hR N ⟨le_rfl, hR.le⟩]
  have hcont_right : ContinuousOn (fun q : ℝ ↦ (g q * q - F q) / q ^ 2) (Ici (R₁ ^ 2)) :=
    ((hg_cont.mul continuous_id).sub hF_cont).continuousOn.div
      (continuous_id.pow 2).continuousOn fun q hq ↦
        pow_ne_zero 2 (lt_of_lt_of_le hR₁_sq_pos hq).ne'
  rw [← continuousOn_univ, ← Iic_union_Ici (a := R₁ ^ 2)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine (continuousOn_const (c := N R₁ / (2 * R₁ ^ 2))).congr
      fun q (hq : q ≤ R₁ ^ 2) ↦ ?_
    rcases lt_or_eq_of_le hq with hlt | rfl
    · simp [radialPrimDeriv, not_le.mpr hlt]
    · simp only [radialPrimDeriv, le_refl, ↓reduceIte, intervalIntegral.integral_same, sub_zero]
      change (g (R₁ ^ 2) * R₁ ^ 2) / (R₁ ^ 2) ^ 2 = N R₁ / (2 * R₁ ^ 2)
      rw [hR₁_eq]
      field_simp [hR₁.ne']
  · exact hcont_right.congr fun q (hq : R₁ ^ 2 ≤ q) ↦ by simp [radialPrimDeriv, hq, F, g]

private lemma contDiff_radialPrim {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) : ContDiff ℝ 1 (radialPrim R₁ R₂ hR N) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun q ↦ (hasDerivAt_radialPrim R₁ R₂ hR₁ hR hN q).differentiableAt, ?_⟩
  have hderiv_eq : deriv (radialPrim R₁ R₂ hR N) = radialPrimDeriv R₁ R₂ hR N :=
    funext fun q ↦ (hasDerivAt_radialPrim R₁ R₂ hR₁ hR hN q).deriv
  rw [hderiv_eq]
  exact continuous_radialPrimDeriv hR₁ hR hN

private lemma radialPrim_sq_inner (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ) :
    radialPrim R₁ R₂ hR N (R₁ ^ 2) = 0 := by
  simp [radialPrim]

private lemma radialPrim_sq_outer {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) :
    radialPrim R₁ R₂ hR N (R₂ ^ 2) = (R₂ ^ 2)⁻¹ * ∫ s in R₁..R₂, s * N s := by
  have hle : R₁ ^ 2 ≤ R₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hR₁, abs_of_pos (lt_trans hR₁ hR)]; exact hR.le)
  simp only [radialPrim, hle, ↓reduceIte]
  congr 1
  let g : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_radialCoeffExt hR hN).comp Real.continuous_sqrt)
  have hcov := intervalIntegral.integral_comp_mul_deriv (a := R₁) (b := R₂)
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    (continuous_const.mul continuous_id).continuousOn hg_cont
  rw [← hcov]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hR.le] at hs
  have hs0 : 0 ≤ s := le_trans hR₁.le hs.1
  dsimp only [Function.comp_apply, g]
  rw [Real.sqrt_sq hs0, radialCoeffExt_eq_of_mem hR N hs]
  ring

private lemma two_mul_radialPrim_add_two_mul_sq_mul_deriv {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (N : ℝ → ℝ) {q : ℝ} (hq : R₁ ^ 2 ≤ q) :
    2 * radialPrim R₁ R₂ hR N q + 2 * q * radialPrimDeriv R₁ R₂ hR N q =
      radialCoeffExt hR N (Real.sqrt q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hR₁) hq
  simp only [radialPrim, radialPrimDeriv, hq, ↓reduceIte]
  field_simp [hq_pos.ne']
  ring

private def radialVectorField (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ) (w : ℂ) : ℂ :=
  ((radialPrim R₁ R₂ hR N (‖w‖ ^ 2) : ℝ) : ℂ) * w

private lemma contDiff_radialVectorField {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) : ContDiff ℝ 1 (radialVectorField R₁ R₂ hR N) := by
  have hP : ContDiff ℝ 1 (fun w : ℂ ↦ radialPrim R₁ R₂ hR N (‖w‖ ^ 2)) :=
    (contDiff_radialPrim hR₁ hR hN).comp (contDiff_norm_sq ℝ)
  exact (Complex.ofRealCLM.contDiff.comp hP).mul contDiff_id

private lemma fderiv_radialVectorField_apply {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {N : ℝ → ℝ} (hN : ContinuousOn N (Icc R₁ R₂)) (w v : ℂ) :
    fderiv ℝ (radialVectorField R₁ R₂ hR N) w v =
      ((radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) * (2 * ⟪w, v⟫_ℝ) : ℝ) : ℂ) * w +
        ((radialPrim R₁ R₂ hR N (‖w‖ ^ 2) : ℝ) : ℂ) * v := by
  have hnsq : HasFDerivAt (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hP := (hasDerivAt_radialPrim R₁ R₂ hR₁ hR hN (‖w‖ ^ 2)).comp_hasFDerivAt w hnsq
  have hPc := Complex.ofRealCLM.hasFDerivAt.comp w hP
  have hV := hPc.mul (hasFDerivAt_id w)
  have hfd : fderiv ℝ (radialVectorField R₁ R₂ hR N) w =
      ((⇑ofRealCLM ∘ radialPrim R₁ R₂ hR N ∘ fun ζ : ℂ ↦ ‖ζ‖ ^ 2) w •
        ContinuousLinearMap.id ℝ ℂ +
        id w • ofRealCLM ∘SL
          (radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) • 2 • innerSL ℝ w)) := hV.fderiv
  rw [hfd]
  simp only [Function.comp_apply, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [add_comm]
  ring

private lemma div_radialVectorField_eq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) (w : ℂ) :
    (fderiv ℝ (radialVectorField R₁ R₂ hR N) w 1).re +
      (fderiv ℝ (radialVectorField R₁ R₂ hR N) w I).im =
      2 * radialPrim R₁ R₂ hR N (‖w‖ ^ 2) +
        2 * ‖w‖ ^ 2 * radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) := by
  rw [fderiv_radialVectorField_apply hR₁ hR hN w 1, fderiv_radialVectorField_apply hR₁ hR hN w I]
  have hw1 : ⟪w, (1 : ℂ)⟫_ℝ = w.re := by simp [Complex.inner]
  have hwI : ⟪w, I⟫_ℝ = w.im := by simp [Complex.inner]
  have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [hw1, hwI, hnsq]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im]
  ring

private lemma div_radialVectorField_of_ge {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) {w : ℂ} (hw : R₁ ≤ ‖w‖) :
    (fderiv ℝ (radialVectorField R₁ R₂ hR N) w 1).re +
      (fderiv ℝ (radialVectorField R₁ R₂ hR N) w I).im =
      radialCoeffExt hR N ‖w‖ := by
  have hsq : R₁ ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hR₁, abs_of_nonneg (norm_nonneg w)]; exact hw)
  rw [div_radialVectorField_eq hR₁ hR hN w,
    two_mul_radialPrim_add_two_mul_sq_mul_deriv hR₁ hR N hsq, Real.sqrt_sq (norm_nonneg w)]

private lemma exists_bound_div_radialVectorField {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {N : ℝ → ℝ} (hN : ContinuousOn N (Icc R₁ R₂)) :
    ∃ M, 0 ≤ M ∧ ∀ w : ℂ,
      |(fderiv ℝ (radialVectorField R₁ R₂ hR N) w 1).re +
        (fderiv ℝ (radialVectorField R₁ R₂ hR N) w I).im| ≤ M := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_radialCoeffExt hR hN
  refine ⟨max M₀ (2 * |N R₁|), le_max_of_le_left hM₀_nn, fun w ↦ ?_⟩
  by_cases hw : R₁ ≤ ‖w‖
  · rw [div_radialVectorField_of_ge hR₁ hR hN hw]
    exact (hM₀ ‖w‖).trans (le_max_left M₀ _)
  · push Not at hw
    have hlt : ‖w‖ ^ 2 < R₁ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg w), abs_of_pos hR₁]; exact hw)
    rw [div_radialVectorField_eq hR₁ hR hN w]
    simp only [radialPrim, radialPrimDeriv, not_le.mpr hlt, ↓reduceIte]
    have h1 : 2 * (N R₁ / (2 * R₁ ^ 2) * (‖w‖ ^ 2 - R₁ ^ 2)) +
        2 * ‖w‖ ^ 2 * (N R₁ / (2 * R₁ ^ 2)) = N R₁ * (2 * ‖w‖ ^ 2 / R₁ ^ 2 - 1) := by
      field_simp [hR₁.ne']
      ring
    rw [h1, abs_mul]
    have h2 : |2 * ‖w‖ ^ 2 / R₁ ^ 2 - 1| ≤ 2 := by
      have hnonneg : 0 ≤ 2 * ‖w‖ ^ 2 / R₁ ^ 2 := by positivity
      have hle2 : 2 * ‖w‖ ^ 2 / R₁ ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR₁)]
        linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    exact ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (mul_comm _ _)).trans
      (le_max_right M₀ _)

private lemma exists_lipschitz_radialVectorField {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {N : ℝ → ℝ} (hN : ContinuousOn N (Icc R₁ R₂)) :
    ∃ C : ℝ≥0, LipschitzWith C (radialVectorField R₁ R₂ hR N) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_radialCoeffExt hR hN
  let V := radialVectorField R₁ R₂ hR N
  have hV_cd : ContDiff ℝ 1 V := contDiff_radialVectorField hR₁ hR hN
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hV_cd.continuous_fderiv one_ne_zero).continuousOn
  set C : ℝ := max C₀ ((5 / 2 : ℝ) * M₀)
  have hC_nn : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnNorm_fderiv_le (hV_cd.differentiable one_ne_zero) fun w ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC_nn]
  by_cases hw : ‖w‖ ≤ R₁
  · exact (hC₀ w (mem_closedBall_zero_iff.mpr hw)).trans (le_max_left C₀ _)
  · push Not at hw
    have hsq : R₁ ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hR₁, abs_of_nonneg (norm_nonneg w)]; exact hw.le)
    have hw_pos : 0 < ‖w‖ := lt_trans hR₁ hw
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    have hP_abs : |radialPrim R₁ R₂ hR N (‖w‖ ^ 2)| ≤ (1 / 2 : ℝ) * M₀ := by
      simp only [radialPrim, hsq, ↓reduceIte, abs_mul, abs_inv,
        abs_of_pos hw_sq_pos]
      rw [inv_mul_le_iff₀ hw_sq_pos]
      have hlen : |‖w‖ ^ 2 - R₁ ^ 2| ≤ ‖w‖ ^ 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
        linarith [sq_nonneg R₁]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2 : ℝ) * M₀)
        (f := fun v ↦ (1 / 2 : ℝ) * radialCoeffExt hR N (Real.sqrt v)) fun v _ ↦ ?_).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (hM₀ _) (by positivity)
      · calc ((1 / 2 : ℝ) * M₀) * |‖w‖ ^ 2 - R₁ ^ 2|
            ≤ ((1 / 2 : ℝ) * M₀) * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = ‖w‖ ^ 2 * ((1 / 2 : ℝ) * M₀) := mul_comm _ _
    have hP'_abs : 2 * ‖w‖ ^ 2 * |radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2)| ≤ 2 * M₀ := by
      have hid := two_mul_radialPrim_add_two_mul_sq_mul_deriv hR₁ hR N hsq
      have heq : 2 * ‖w‖ ^ 2 * radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) =
          radialCoeffExt hR N (Real.sqrt (‖w‖ ^ 2)) - 2 * radialPrim R₁ R₂ hR N (‖w‖ ^ 2) := by
        linarith
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖w‖ ^ 2), ← abs_mul, heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [hM₀ (Real.sqrt (‖w‖ ^ 2)), hP_abs]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      (le_max_right C₀ _)
    rw [fderiv_radialVectorField_apply hR₁ hR hN w v]
    calc ‖((radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) * (2 * ⟪w, v⟫_ℝ) : ℝ) : ℂ) * w +
            ((radialPrim R₁ R₂ hR N (‖w‖ ^ 2) : ℝ) : ℂ) * v‖
        ≤ ‖((radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2) * (2 * ⟪w, v⟫_ℝ) : ℝ) : ℂ) * w‖ +
            ‖((radialPrim R₁ R₂ hR N (‖w‖ ^ 2) : ℝ) : ℂ) * v‖ := norm_add_le _ _
      _ ≤ (2 * ‖w‖ ^ 2 * |radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2)|) * ‖v‖ +
            |radialPrim R₁ R₂ hR N (‖w‖ ^ 2)| * ‖v‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_mul 2 ⟪w, v⟫_ℝ,
              abs_of_pos (by positivity : (0 : ℝ) < 2)]
            calc |radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2)| * (2 * |⟪w, v⟫_ℝ|) * ‖w‖
                ≤ |radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2)| * (2 * (‖w‖ * ‖v‖)) * ‖w‖ := by
                  gcongr
                  exact abs_real_inner_le_norm w v
              _ = (2 * ‖w‖ ^ 2 * |radialPrimDeriv R₁ R₂ hR N (‖w‖ ^ 2)|) * ‖v‖ := by ring
          · rw [norm_mul, norm_real, Real.norm_eq_abs]
      _ ≤ (2 * M₀) * ‖v‖ + ((1 / 2 : ℝ) * M₀) * ‖v‖ := by
          gcongr
      _ = ((5 / 2 : ℝ) * M₀) * ‖v‖ := by ring

private lemma radialVectorField_zero (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ) :
    radialVectorField R₁ R₂ hR N 0 = 0 := by
  simp [radialVectorField]

private lemma radialVectorField_eq_zero_of_norm_eq_inner (R₁ R₂ : ℝ) (hR : R₁ < R₂) (N : ℝ → ℝ)
    {w : ℂ} (hw : ‖w‖ = R₁) :
    radialVectorField R₁ R₂ hR N w = 0 := by
  simp [radialVectorField, hw, radialPrim_sq_inner]

private lemma radialVectorField_eq_of_norm_eq_outer {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {N : ℝ → ℝ} (hN : ContinuousOn N (Icc R₁ R₂)) {w : ℂ} (hw : ‖w‖ = R₂) :
    radialVectorField R₁ R₂ hR N w =
      (((R₂ ^ 2)⁻¹ * ∫ s in R₁..R₂, s * N s : ℝ) : ℂ) * w := by
  simp [radialVectorField, hw, radialPrim_sq_outer hR₁ hR hN]

/-- Existence of a globally Lipschitz $C^1$ radial vector field $V : \mathbb{C} \to \mathbb{C}$
without origin singularity whose planar divergence equals $N(|w|)$ on $[R_1, R_2]$ and whose
boundary values on $|w| = R_1$ and $|w| = R_2$ match the radial potential
$P(r^2) = r^{-2} \int_{R_1}^r s\,N(s)\,ds$. -/
theorem exists_radial_piola_vectorField {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) :
    ∃ V : ℂ → ℂ, ContDiff ℝ 1 V ∧
      (∃ M_div, 0 ≤ M_div ∧ ∀ w : ℂ, |(fderiv ℝ V w 1).re + (fderiv ℝ V w I).im| ≤ M_div) ∧
      (∃ C_V : ℝ≥0, LipschitzWith C_V V) ∧
      V 0 = 0 ∧
      (∀ w : ℂ, ‖w‖ = R₁ → V w = 0) ∧
      (∀ w : ℂ, ‖w‖ = R₂ → V w = (((R₂ ^ 2)⁻¹ * ∫ s in R₁..R₂, s * N s : ℝ) : ℂ) * w) ∧
      (∀ w : ℂ, w ∈ closedAnnulus R₁ R₂ →
        (fderiv ℝ V w 1).re + (fderiv ℝ V w I).im = N ‖w‖) := by
  refine ⟨radialVectorField R₁ R₂ hR N, contDiff_radialVectorField hR₁ hR hN,
    exists_bound_div_radialVectorField hR₁ hR hN, exists_lipschitz_radialVectorField hR₁ hR hN,
    radialVectorField_zero R₁ R₂ hR N,
    fun w hw ↦ radialVectorField_eq_zero_of_norm_eq_inner R₁ R₂ hR N hw,
    fun w hw ↦ radialVectorField_eq_of_norm_eq_outer hR₁ hR hN hw,
    fun w hw ↦ ?_⟩
  rw [mem_closedAnnulus] at hw
  rw [div_radialVectorField_of_ge hR₁ hR hN hw.1, radialCoeffExt_eq_of_mem hR N hw]

end RadialPotentialVectorField

/-! ### 2. Smooth Piola Divergence Identity on Periodic Strip Rectangles -/

section SmoothPiolaIdentity

lemma clm_det_planar (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private lemma piola_alg_identity (L : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    (b * starRingEnd ℂ (L a)).im - (a * starRingEnd ℂ (L b)).im =
      ((L 1).re + (L I).im) * (a.re * b.im - b.re * a.im) := by
  have ha : L a = a.re • L 1 + a.im • L I := by
    have h1 : (a.re : ℂ) = a.re • (1 : ℂ) := by simp [real_smul]
    have h2 : (a.im : ℂ) * I = a.im • I := rfl
    conv_lhs => rw [← re_add_im a, h1, h2]
    rw [map_add, map_smul, map_smul]
  have hb : L b = b.re • L 1 + b.im • L I := by
    have h1 : (b.re : ℂ) = b.re • (1 : ℂ) := by simp [real_smul]
    have h2 : (b.im : ℂ) * I = b.im • I := rfl
    conv_lhs => rw [← re_add_im b, h1, h2]
    rw [map_add, map_smul, map_smul]
  rw [ha, hb]
  simp only [mul_im, map_add, add_re, add_im, smul_re, smul_im, conj_re, conj_im]
  ring

private lemma hasDerivAt_piola_x {u V : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (hV : ContDiff ℝ 1 V)
    (x τ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (fderiv ℝ u ((s : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((s : ℂ) + (τ : ℂ) * I)))).im)
      ((fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (τ : ℂ) * I) 1 I *
          starRingEnd ℂ (V (u ((x : ℂ) + (τ : ℂ) * I))) +
        fderiv ℝ u ((x : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ
            (fderiv ℝ V (u ((x : ℂ) + (τ : ℂ) * I))
              ((fderiv ℝ u ((x : ℂ) + (τ : ℂ) * I)) 1))).im) x := by
  let w : ℂ := (x : ℂ) + (τ : ℂ) * I
  have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (τ : ℂ) * I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((τ : ℂ) * I)
  have hDu_diff : DifferentiableAt ℝ (fderiv ℝ u) w :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero w)
  have hDuI : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u ((s : ℂ) + (τ : ℂ) * I) I)
      (fderiv ℝ (fderiv ℝ u) w 1 I) x := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp w
      hDu_diff.hasFDerivAt).comp_hasDerivAt x hγ
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using h1
  have hu_diff : DifferentiableAt ℝ u w := (hu.differentiable two_ne_zero w)
  have hVu_diff : DifferentiableAt ℝ (V ∘ u) w :=
    (hV.differentiable one_ne_zero (u w)).comp w hu_diff
  have hVu : HasDerivAt (fun s : ℝ ↦ V (u ((s : ℂ) + (τ : ℂ) * I)))
      (fderiv ℝ V (u w) ((fderiv ℝ u w) 1)) x := by
    have h1 := hVu_diff.hasFDerivAt.comp_hasDerivAt x hγ
    rw [fderiv_comp w (hV.differentiable one_ne_zero (u w)) hu_diff] at h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using h1
  have hconj : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (V (u ((s : ℂ) + (τ : ℂ) * I))))
      (starRingEnd ℂ (fderiv ℝ V (u w) ((fderiv ℝ u w) 1))) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hVu
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hDuI.mul hconj)

private lemma hasDerivAt_piola_tau {u V : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (hV : ContDiff ℝ 1 V)
    (x τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        ((fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)) 1 *
          starRingEnd ℂ (V (u ((x : ℂ) + (t : ℂ) * I)))).im)
      ((fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (τ : ℂ) * I) I 1 *
          starRingEnd ℂ (V (u ((x : ℂ) + (τ : ℂ) * I))) +
        (fderiv ℝ u ((x : ℂ) + (τ : ℂ) * I)) 1 *
          starRingEnd ℂ
            (fderiv ℝ V (u ((x : ℂ) + (τ : ℂ) * I))
              (fderiv ℝ u ((x : ℂ) + (τ : ℂ) * I) I))).im) τ := by
  let w : ℂ := (x : ℂ) + (τ : ℂ) * I
  have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I τ := by
    simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const I).const_add (x : ℂ)
  have hDu_diff : DifferentiableAt ℝ (fderiv ℝ u) w :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero w)
  have hDu1 : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)) 1)
      (fderiv ℝ (fderiv ℝ u) w I 1) τ := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ 1).hasFDerivAt.comp w
      hDu_diff.hasFDerivAt).comp_hasDerivAt τ hγ
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using h1
  have hu_diff : DifferentiableAt ℝ u w := (hu.differentiable two_ne_zero w)
  have hVu_diff : DifferentiableAt ℝ (V ∘ u) w :=
    (hV.differentiable one_ne_zero (u w)).comp w hu_diff
  have hVu : HasDerivAt (fun t : ℝ ↦ V (u ((x : ℂ) + (t : ℂ) * I)))
      (fderiv ℝ V (u w) (fderiv ℝ u w I)) τ := by
    have h1 := hVu_diff.hasFDerivAt.comp_hasDerivAt τ hγ
    rw [fderiv_comp w (hV.differentiable one_ne_zero (u w)) hu_diff] at h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using h1
  have hconj : HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (V (u ((x : ℂ) + (t : ℂ) * I))))
      (starRingEnd ℂ (fderiv ℝ V (u w) (fderiv ℝ u w I))) τ :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hVu
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hDu1.mul hconj)

/-- Classical Piola divergence identity on a periodic strip rectangle `(a₁, b₁) × (0, 2π)` for
$C^2$ maps $u : \mathbb{C} \to \mathbb{C}$ satisfying $u(x + 2\pi i) = u(x)$ and
$\partial_x u(x + 2\pi i) = \partial_x u(x)$ for all $x \in [a_1, b_1]$. -/
theorem smooth_piola_rectangle_integral {u V : ℂ → ℂ} (hu : ContDiff ℝ 2 u)
    (hV : ContDiff ℝ 1 V) {a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hper : ∀ x ∈ Icc a₁ b₁,
      u ((x : ℂ) + (2 * Real.pi : ℂ) * I) = u (x : ℂ) ∧
        (fderiv ℝ u ((x : ℂ) + (2 * Real.pi : ℂ) * I)) 1 = (fderiv ℝ u (x : ℂ)) 1) :
    ∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi),
        ((fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I)) 1).re +
          (fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I)) I).im) *
          (fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)).det =
      (∫ τ in Ioo 0 (2 * Real.pi),
        (fderiv ℝ u ((b₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((b₁ : ℂ) + (τ : ℂ) * I)))).im) -
      (∫ τ in Ioo 0 (2 * Real.pi),
        (fderiv ℝ u ((a₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((a₁ : ℂ) + (τ : ℂ) * I)))).im) := by
  let Fx : ℝ × ℝ → ℝ := fun p ↦
    (fderiv ℝ (fderiv ℝ u) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 I *
        starRingEnd ℂ (V (u ((p.1 : ℂ) + (p.2 : ℂ) * I))) +
      fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I *
        starRingEnd ℂ
          (fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I))
            ((fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)) 1))).im
  let Fτ : ℝ × ℝ → ℝ := fun p ↦
    (fderiv ℝ (fderiv ℝ u) ((p.1 : ℂ) + (p.2 : ℂ) * I) I 1 *
        starRingEnd ℂ (V (u ((p.1 : ℂ) + (p.2 : ℂ) * I))) +
      (fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)) 1 *
        starRingEnd ℂ
          (fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I))
            (fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I))).im
  have hpoint : ∀ p : ℝ × ℝ,
      ((fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I)) 1).re +
        (fderiv ℝ V (u ((p.1 : ℂ) + (p.2 : ℂ) * I)) I).im) *
        (fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)).det = Fx p - Fτ p := by
    intro ⟨x, τ⟩
    let w : ℂ := (x : ℂ) + (τ : ℂ) * I
    have hsymm : fderiv ℝ (fderiv ℝ u) w 1 I = fderiv ℝ (fderiv ℝ u) w I 1 :=
      (ContDiffAt.isSymmSndFDerivAt (hu.contDiffAt) (by simp)) 1 I
    dsimp only [Fx, Fτ]
    change _ * (fderiv ℝ u w).det = _
    rw [clm_det_planar, ← piola_alg_identity (fderiv ℝ V (u w)) ((fderiv ℝ u w) 1) (fderiv ℝ u w I),
      hsymm]
    simp only [add_im]
    ring
  have hcoord_cont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I := by fun_prop
  have hu_cont : Continuous u := hu.continuous
  have hV_cont : Continuous V := hV.continuous
  have hDu_cont : Continuous (fderiv ℝ u) := (hu.fderiv_right (m := 1) le_rfl).continuous
  have hD2u_cont : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
  have hDV_cont : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  have hFx_cont : Continuous Fx := by
    refine continuous_im.comp (Continuous.add ?_ ?_)
    · exact (((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) 1).continuous.comp
          (hD2u_cont.comp hcoord_cont)))).mul
        (continuous_star.comp (hV_cont.comp (hu_cont.comp hcoord_cont)))
    · refine ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp (hDu_cont.comp hcoord_cont)).mul
        (continuous_star.comp ?_)
      exact isBoundedBilinearMap_apply.continuous.comp
        ((hDV_cont.comp (hu_cont.comp hcoord_cont)).prodMk
          ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp (hDu_cont.comp hcoord_cont)))
  have hFτ_cont : Continuous Fτ := by
    refine continuous_im.comp (Continuous.add ?_ ?_)
    · exact (((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) I).continuous.comp
          (hD2u_cont.comp hcoord_cont)))).mul
        (continuous_star.comp (hV_cont.comp (hu_cont.comp hcoord_cont)))
    · refine ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp (hDu_cont.comp hcoord_cont)).mul
        (continuous_star.comp ?_)
      exact isBoundedBilinearMap_apply.continuous.comp
        ((hDV_cont.comp (hu_cont.comp hcoord_cont)).prodMk
          ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp (hDu_cont.comp hcoord_cont)))
  let μx : Measure ℝ := volume.restrict (Ioo a₁ b₁)
  let μτ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μx :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hFx_int : Integrable Fx (μx.prod μτ) := by
    rw [Measure.prod_restrict]
    exact (hFx_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hFτ_int : Integrable Fτ (μx.prod μτ) := by
    rw [Measure.prod_restrict]
    exact (hFτ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_Fx : ∫ p, Fx p ∂(μx.prod μτ) =
      (∫ τ in Ioo 0 (2 * Real.pi),
        (fderiv ℝ u ((b₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((b₁ : ℂ) + (τ : ℂ) * I)))).im) -
      (∫ τ in Ioo 0 (2 * Real.pi),
        (fderiv ℝ u ((a₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((a₁ : ℂ) + (τ : ℂ) * I)))).im) := by
    rw [MeasureTheory.integral_prod_symm _ hFx_int]
    have hinner : ∀ τ : ℝ, (∫ x in Ioo a₁ b₁, Fx (x, τ)) =
        (fderiv ℝ u ((b₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((b₁ : ℂ) + (τ : ℂ) * I)))).im -
        (fderiv ℝ u ((a₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((a₁ : ℂ) + (τ : ℂ) * I)))).im := fun τ ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_piola_x hu hV x τ)
        ((hFx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a₁ b₁)
    change ∫ τ in Ioo 0 (2 * Real.pi), ∫ x in Ioo a₁ b₁, Fx (x, τ) = _
    simp_rw [hinner]
    have hb_cont : Continuous fun τ : ℝ ↦
        (fderiv ℝ u ((b₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((b₁ : ℂ) + (τ : ℂ) * I)))).im :=
      continuous_im.comp (((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
        (hDu_cont.comp (by fun_prop))).mul
        (continuous_star.comp (hV_cont.comp (hu_cont.comp (by fun_prop)))))
    have ha_cont : Continuous fun τ : ℝ ↦
        (fderiv ℝ u ((a₁ : ℂ) + (τ : ℂ) * I) I *
          starRingEnd ℂ (V (u ((a₁ : ℂ) + (τ : ℂ) * I)))).im :=
      continuous_im.comp (((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
        (hDu_cont.comp (by fun_prop))).mul
        (continuous_star.comp (hV_cont.comp (hu_cont.comp (by fun_prop)))))
    exact integral_sub (hb_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ha_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hint_Fτ : ∫ p, Fτ p ∂(μx.prod μτ) = 0 := by
    rw [MeasureTheory.integral_prod _ hFτ_int]
    have hinner : ∀ x ∈ Ioo a₁ b₁, (∫ τ in Ioo 0 (2 * Real.pi), Fτ (x, τ)) = 0 := fun x hx ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ hasDerivAt_piola_tau hu hV x τ)
          ((hFτ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      obtain ⟨hu_per, hDu_per⟩ := hper x (Ioo_subset_Icc_self hx)
      push_cast at hu_per hDu_per ⊢
      simp only [zero_mul, add_zero]
      rw [hu_per, hDu_per, sub_self]
    change ∫ x in Ioo a₁ b₁, ∫ τ in Ioo 0 (2 * Real.pi), Fτ (x, τ) = 0
    exact setIntegral_eq_zero_of_forall_eq_zero hinner
  simp_rw [hpoint]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change ∫ p, (Fx p - Fτ p) ∂(μx.prod μτ) = _
  rw [integral_sub hFx_int hFτ_int, hint_Fx, hint_Fτ, sub_zero]

end SmoothPiolaIdentity

end Papers.arxiv_2405_08902

end
