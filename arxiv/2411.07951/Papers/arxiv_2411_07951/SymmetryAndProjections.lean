module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.Defs

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Symmetries, Projections, and Kernel Norms in Dimension 3

Weak PDE identities and equivariance for scaled bubbles and kernel modes, dihedral-Kelvin
invariance of `X_k` and `(-Δ)⁻¹`, weak maximum principle for positive-part systems, exact norm
of `Z^{(0)}`, and asymptotic norm and orthogonal projection of `Z_{k,t}` onto `X_k` in
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.inner_Z0_D1p0`, `inner_bubbleD1p0`, `inner_Z0BubbleD1p0`,
  `d1p0Comp_U_D1p0`, `d1p0Comp_bubbleD1p0`, `d1p0Comp_Z0BubbleD1p0`, `kelvinTransform_bubble_eq`,
  `kelvin_bubbleD1p0`, `kelvinTransform_Z0Bubble_sub`:
  weak identities, orthogonal equivariance, and Kelvin transform formulas for bubbles and modes.
* `rot_two_pi_div_xi`, `reflX2_xi`, `reflX3_xi`, `xi_dist_ge`, `xi_dist_pos`, `UtjD1p0_rot`,
  `VD1p0_mem_Xk`, `U_D1p0_mem_Xk`, `U_D1p0_mem_tildeXk`, `mem_Xk_iff_embVal_ae`,
  `rieszInv_mem_Xk_of_symm`, `rieszInv_sys2_mem_Xk`, `rieszInv_sys2PosPart_mem_Xk`,
  `rieszInv_linearized_mem_Xk`, `isWeakSys2_of_posPart`:
  polygon vertex symmetries, `X_k` invariance of `(-Δ)⁻¹`, and weak positivity.
* `norm_sq_Z0_D1p0`, `norm_sq_ZktD1p0_sub_le`, `starProjection_Xk_ZktD1p0_eq`,
  `norm_starProjection_Xk_ZktD1p0_sub_le`, `norm_sq_starProjection_Xk_ZktD1p0_ge`:
  exact `‖Z^{(0)}‖²`, uniform `O(δ_β)` asymptotic for `‖Z_{k,t}‖²`, and `P_{X_k}(Z_{k,t})`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Section 2 (`\eqref{E.system2eq+}`, `\eqref{E.invarianceEven}`–`\eqref{E.Xk}`):
    `VD1p0_mem_Xk`, `U_D1p0_mem_Xk`, `rieszInv_mem_Xk_of_symm`, `isWeakSys2_of_posPart`.
  * Proposition `\ref{P.linear}` Step 2 & `\eqref{E.Kk}` (repaired):
    `norm_sq_Z0_D1p0`, `norm_sq_ZktD1p0_sub_le`, `starProjection_Xk_ZktD1p0_eq`,
    `norm_starProjection_Xk_ZktD1p0_sub_le`, `norm_sq_starProjection_Xk_ZktD1p0_ge`.
  * Section `\ref{S.generalcase}` (`\eqref{E.sim}`, `\tilde{X}_k`): `U_D1p0_mem_tildeXk`.

## Formalization Notes

See `Papers/arxiv_2411_07951/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2411_07951/Errata.lean` for `\eqref{E.Kk}` (repaired via
`starProjection_Xk_ZktD1p0_eq` and `norm_starProjection_Xk_ZktD1p0_sub_le`, since `Z_{k,t}` is
not Kelvin-invariant).
-/

public section

noncomputable section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Bubble and Kernel Mode Equivariance and Inner Products -/

private lemma ae_vol_of_top_sp {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma rpow_neg_natCast {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma lie_map_add (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (x y : DotH1) : L (x + y) = L x + L y :=
  map_add L.toLinearMap x y

private lemma lie_map_half_smul (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (x : DotH1) :
    L ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • L x :=
  map_smul L.toLinearMap (1 / 2 : ℝ) x

private lemma lie_map_sum {ι : Type*} (s : Finset ι) (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (f : ι → DotH1) :
    L (∑ j ∈ s, f j) = ∑ j ∈ s, L (f j) :=
  map_sum L.toLinearMap f s

private lemma embVal_d1p0Comp_ae (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    embVal (Sobolev.d1p0CompLinearIsometryEquiv T u) =ᵐ[volume] fun x ↦ embVal u (T x) := by
  simpa only [embVal_def, emb6_def] using
    Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T u

private lemma embVal_kelvin_ae (u : DotH1) :
    embVal (Sobolev.kelvinD1p0Equiv 3 (by omega) u) =ᵐ[volume] kelvinTransform (embVal u) := by
  simpa only [embVal_def, emb6_def] using
    Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae 3 (by omega) inv_sobolevConjugate_three u

private lemma kelvinTransform_three_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    kelvinTransform f x = ‖x‖⁻¹ * f (inversion 0 1 x) := by
  rw [kelvinTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin, smul_eq_mul,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma kelvinDualTransform_three_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Sobolev.kelvinDualTransform f x = (‖x‖⁻¹) ^ 5 * f (inversion 0 1 x) := by
  rw [Sobolev.kelvinDualTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin,
    show -((3 : ℕ) : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num,
    rpow_neg_natCast (norm_pos_iff.mpr hx), inv_pow]

private lemma embVal_translate_ae (c : EuclideanSpace ℝ (Fin 3)) (w : DotH1) :
    embVal (TauCeti.D1p0.translate volume 2 c w) =ᵐ[volume] fun x ↦ embVal w (x + c) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  rw [embVal_def, emb6_def,
    TauCeti.D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top inv_sobolevConjugate_three,
    ← emb6_def]
  exact (ae_vol_of_top_sp (Measure.coeFn_translateLp c (emb6 w))).mono fun _ hx ↦ by
    simpa only [Function.comp_apply, ← embVal_apply] using hx

private lemma embVal_dilate_ae {delta : ℝ} (hd : 0 < delta) (w : DotH1) :
    embVal (TauCeti.D1p0.dilate volume 2 delta hd w) =ᵐ[volume]
      fun x ↦ delta ^ (-(1 / 2 : ℝ)) * embVal w (delta⁻¹ • x) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  have hexp : -(↑(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) /
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)).toReal) = -(1 / 2 : ℝ) := by
    rw [finrank_euclideanSpace_fin, Sobolev.sobolevConjugate_three_two,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [embVal_def, emb6_def,
    TauCeti.D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top inv_sobolevConjugate_three hd,
    ← emb6_def]
  refine (ae_vol_of_top_sp (Measure.coeFn_dilateLp hd (emb6 w))).mono fun x hx ↦ ?_
  rw [hx, hexp]; beta_reduce; rw [smul_eq_mul, ← embVal_def]

private lemma inner_lie_left (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (x y : DotH1) :
    ⟪L x, y⟫_ℝ = ⟪x, L.symm y⟫_ℝ := by
  simpa only [L.apply_symm_apply] using L.inner_map_map x (L.symm y)

private lemma inner_translate_dilate_eq {w : DotH1} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : ∀ v : DotH1, ⟪w, v⟫_ℝ = ∫ y : EuclideanSpace ℝ (Fin 3), f y * embVal v y)
    {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) (v : DotH1) :
    ⟪TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd w), v⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (delta ^ (-(5 / 2 : ℝ)) * f (delta⁻¹ • (x - xi))) * embVal v x := by
  let v' : DotH1 := TauCeti.D1p0.dilate volume 2 delta⁻¹ (inv_pos.mpr hd)
    (TauCeti.D1p0.translate volume 2 xi v)
  have h_in : ⟪TauCeti.D1p0.translate volume 2 (-xi) (TauCeti.D1p0.dilate volume 2 delta hd w),
      v⟫_ℝ = ⟪w, v'⟫_ℝ := by
    rw [inner_lie_left, inner_lie_left, TauCeti.D1p0.translate_symm, TauCeti.D1p0.dilate_symm,
      neg_neg]
  have hemb_v' : embVal v' =ᵐ[volume]
      fun y ↦ delta ^ (1 / 2 : ℝ) * embVal v (xi + delta • y) := by
    filter_upwards [embVal_dilate_ae (inv_pos.mpr hd) (TauCeti.D1p0.translate volume 2 xi v),
      (Measure.quasiMeasurePreserving_smul volume hd.ne').ae_eq_comp
        (embVal_translate_ae xi v)] with y hy1 hy2
    simp only [Function.comp_apply, inv_inv] at hy1 hy2
    rw [hy1, hy2, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg, add_comm (delta • y) xi]
  have hch_lhs : ∫ x : EuclideanSpace ℝ (Fin 3),
      delta ^ (-(5 / 2 : ℝ)) * f (delta⁻¹ • (x - xi)) * embVal v x =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        delta ^ (-(5 / 2 : ℝ)) * f (delta⁻¹ • (x - xi)) *
          embVal v (xi + delta • (delta⁻¹ • (x - xi))) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_inv_smul₀ hd.ne', add_sub_cancel])
  rw [h_in, hw v', hch_lhs,
    TauCeti.integral_comp_inv_smul_sub hd xi
      (fun z ↦ delta ^ (-(5 / 2 : ℝ)) * f z * embVal v (xi + delta • z)),
    ← integral_const_mul]
  refine integral_congr_ae (hemb_v'.mono fun y hy ↦ ?_)
  dsimp only; rw [hy]
  have hexp : delta ^ (3 : ℝ) * delta ^ (-(5 / 2 : ℝ)) = delta ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  linear_combination (f y * embVal v (xi + delta • y)) * hexp.symm

/-- Weak linearized Yamabe equation for `Z0_D1p0`: `⟪Z0_D1p0, v⟫ = 5 ∫ U⁴ Z0 embVal v`. -/
theorem inner_Z0_D1p0 (v : DotH1) :
    ⟪Z0_D1p0, v⟫_ℝ = 5 * ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * Z0 x * embVal v x := by
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := Sobolev.sobolevConjugate_three_two
  have hint : ∫ y : EuclideanSpace ℝ (Fin 3),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate 3 2 - 2) *
        TauCeti.talentiDilMode 2 y *
        (TauCeti.D1p0.sobolevEmbeddingL
          (Sobolev.sobolevConjugate_two_inv_add_finrank_inv (by omega)) v :
          EuclideanSpace ℝ (Fin 3) → ℝ) y =
      -(S ^ (5 / 2 : ℝ)) * ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * Z0 x * embVal v x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hemb : (TauCeti.D1p0.sobolevEmbeddingL
        (Sobolev.sobolevConjugate_two_inv_add_finrank_inv (by omega)) v :
        EuclideanSpace ℝ (Fin 3) → ℝ) x = embVal v x := by rw [embVal_def, emb6_def]
    have hS4 : (S ^ (-(1 / 2 : ℝ))) ^ 4 = S ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hS.le]; norm_num
    have hS5 : S ^ (5 / 2 : ℝ) * (S ^ (-2 : ℝ) * S ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [← Real.rpow_add hS, ← Real.rpow_add hS]; norm_num
    rw [hemb, show TauCeti.sobolevConjugate 3 2 - 2 = ((4 : ℕ) : ℝ) by rw [hsc]; norm_num,
      Real.rpow_natCast, U_eq_sharpSobolevConst_mul_talentiProfile, Z0_eq_talentiDilMode,
      mul_pow, hS4]
    calc TauCeti.talentiProfile 2 x ^ 4 * TauCeti.talentiDilMode 2 x * embVal v x
        = (S ^ (5 / 2 : ℝ) * (S ^ (-2 : ℝ) * S ^ (-(1 / 2 : ℝ)))) *
            (TauCeti.talentiProfile 2 x ^ 4 * TauCeti.talentiDilMode 2 x * embVal v x) := by
          rw [hS5, one_mul]
      _ = _ := by ring
  have hS0 : S ^ (-(1 / 2 : ℝ)) * S ^ (-2 : ℝ) * S ^ (5 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hS, ← Real.rpow_add hS]; norm_num
  rw [Z0_D1p0_def, real_inner_smul_left, Sobolev.talentiDilModeD1p0_linearized_eq 3 (by omega) v,
    show TauCeti.sobolevConjugate 3 2 - 1 = 5 by rw [hsc]; norm_num, hint]
  linear_combination (5 * ∫ x, U x ^ 4 * Z0 x * embVal v x) * hS0

/-- Weak Yamabe PDE for `bubbleD1p0 delta xi` (`0 < delta`):
`⟪bubbleD1p0 delta xi, v⟫ = ∫ (bubble delta xi)⁵ embVal v`. -/
theorem inner_bubbleD1p0 {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3))
    (v : DotH1) :
    ⟪bubbleD1p0 delta xi, v⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin 3), bubble delta xi x ^ 5 * embVal v x := by
  rw [bubbleD1p0_of_pos hd, inner_translate_dilate_eq inner_U_D1p0 hd xi v]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [bubble_def, mul_pow, ← Real.rpow_natCast (delta ^ (-(1 / 2 : ℝ))) 5,
    ← Real.rpow_mul hd.le]; norm_num

/-- Weak linearized Yamabe PDE for `Z0BubbleD1p0 delta xi` (`0 < delta`):
`⟪Z0BubbleD1p0 delta xi, v⟫ = 5 ∫ (bubble delta xi)⁴ Z0Bubble delta xi embVal v`. -/
theorem inner_Z0BubbleD1p0 {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3))
    (v : DotH1) :
    ⟪Z0BubbleD1p0 delta xi, v⟫_ℝ =
      5 * ∫ x : EuclideanSpace ℝ (Fin 3),
        bubble delta xi x ^ 4 * Z0Bubble delta xi x * embVal v x := by
  have hw : ∀ w : DotH1, ⟪Z0_D1p0, w⟫_ℝ =
      ∫ y : EuclideanSpace ℝ (Fin 3), (5 * U y ^ 4 * Z0 y) * embVal w y := fun w ↦ by
    rw [inner_Z0_D1p0 w, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  rw [Z0BubbleD1p0_of_pos hd, inner_translate_dilate_eq hw hd xi v, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h5 : delta ^ (-(5 / 2 : ℝ)) =
      delta ^ (-(1 / 2 : ℝ) * (4 : ℕ)) * delta ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hd]; norm_num
  rw [bubble_def, Z0Bubble_def, mul_pow, ← Real.rpow_natCast (delta ^ (-(1 / 2 : ℝ))) 4,
    ← Real.rpow_mul hd.le, h5]; ring

private lemma d1p0Comp_eq_of_ae (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {u w : DotH1} {fu fw : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : embVal u =ᵐ[volume] fu) (hw : embVal w =ᵐ[volume] fw)
    (hpt : ∀ x, fu (T x) = fw x) :
    Sobolev.d1p0CompLinearIsometryEquiv T u = w := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_d1p0Comp_ae T u,
    T.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu, hw] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2; rw [hx1, hx2, hx3, hpt]

/-- Orthogonal precomposition on `U_D1p0`: `U_D1p0 ∘ T = U_D1p0` for any `T : ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
theorem d1p0Comp_U_D1p0 (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Sobolev.d1p0CompLinearIsometryEquiv T U_D1p0 = U_D1p0 :=
  d1p0Comp_eq_of_ae T embVal_U_D1p0_ae embVal_U_D1p0_ae fun x ↦ by
    rw [U_def, U_def, T.norm_map]

/-- Orthogonal precomposition shifts centers of `bubbleD1p0`: `(bubbleD1p0 δ ξ) ∘ T =
bubbleD1p0 δ (T⁻¹ ξ)`. -/
theorem d1p0Comp_bubbleD1p0 (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    Sobolev.d1p0CompLinearIsometryEquiv T (bubbleD1p0 delta xi) =
      bubbleD1p0 delta (T.symm xi) :=
  d1p0Comp_eq_of_ae T (embVal_bubbleD1p0_ae hd xi) (embVal_bubbleD1p0_ae hd (T.symm xi)) fun x ↦ by
    rw [bubble_eq_sqrt_div hd, bubble_eq_sqrt_div hd,
      show ‖T x - xi‖ = ‖x - T.symm xi‖ by
        rw [← T.norm_map (x - T.symm xi), T.map_sub, T.apply_symm_apply]]

/-- Orthogonal precomposition shifts centers of `Z0BubbleD1p0`: `(Z0BubbleD1p0 δ ξ) ∘ T =
Z0BubbleD1p0 δ (T⁻¹ ξ)`. -/
theorem d1p0Comp_Z0BubbleD1p0 (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {delta : ℝ} (hd : 0 < delta) (xi : EuclideanSpace ℝ (Fin 3)) :
    Sobolev.d1p0CompLinearIsometryEquiv T (Z0BubbleD1p0 delta xi) =
      Z0BubbleD1p0 delta (T.symm xi) :=
  d1p0Comp_eq_of_ae T (embVal_Z0BubbleD1p0_ae hd xi) (embVal_Z0BubbleD1p0_ae hd (T.symm xi))
    fun x ↦ by
      rw [Z0Bubble_eq_sqrt_div hd, Z0Bubble_eq_sqrt_div hd,
        show ‖T x - xi‖ = ‖x - T.symm xi‖ by
          rw [← T.norm_map (x - T.symm xi), T.map_sub, T.apply_symm_apply]]

private lemma delta_sq_add_norm_inversion_sub_sq {delta : ℝ}
    {xi x : EuclideanSpace ℝ (Fin 3)} (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) (hx : x ≠ 0) :
    delta ^ 2 + ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x - xi‖ ^ 2 =
      (delta ^ 2 + ‖x - xi‖ ^ 2) / ‖x‖ ^ 2 := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hι : inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
    simp [inversion, dist_zero_right, inv_pow]
  rw [hι, norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖)), real_inner_smul_left,
    show ((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2 = (‖x‖ ^ 2)⁻¹ by field_simp [hx0]]
  field_simp [hx0]; linear_combination (‖x‖ ^ 2 - 1) * hnorm

/-- Pointwise Kelvin invariance of `bubble delta xi` when `delta ^ 2 + ‖xi‖ ^ 2 = 1`. -/
theorem kelvinTransform_bubble_eq {delta : ℝ} (hd : 0 < delta)
    {xi x : EuclideanSpace ℝ (Fin 3)} (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) (hx : x ≠ 0) :
    kelvinTransform (bubble delta xi) x = bubble delta xi x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hden : 0 < delta ^ 2 + ‖x - xi‖ ^ 2 := by positivity
  rw [kelvinTransform_three_of_ne_zero hx, bubble_eq_sqrt_div hd, bubble_eq_sqrt_div hd,
    delta_sq_add_norm_inversion_sub_sq hnorm hx, Real.div_rpow hden.le (sq_nonneg ‖x‖),
    show (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖x‖⁻¹ by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one],
    div_inv_eq_mul]
  field_simp [hxpos.ne']

/-- Kelvin invariance of `bubbleD1p0 delta xi` in `\dot{H}^1(ℝ³)` when `delta^2 + ‖xi‖^2 = 1`. -/
theorem kelvin_bubbleD1p0 {delta : ℝ} (hd : 0 < delta) {xi : EuclideanSpace ℝ (Fin 3)}
    (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) :
    Sobolev.kelvinD1p0Equiv 3 (by omega) (bubbleD1p0 delta xi) = bubbleD1p0 delta xi := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_kelvin_ae (bubbleD1p0 delta xi),
    Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_bubbleD1p0_ae hd xi) (μ := volume),
    embVal_bubbleD1p0_ae hd xi,
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with
    x hx1 hx2 hx3 hx0
  rw [hx1, hx2, hx3, kelvinTransform_bubble_eq hd hnorm hx0]

/-- Exact Kelvin transform difference formula for `Z0Bubble`:
`kelvinTransform (Z0Bubble δ ξ) x - Z0Bubble δ ξ x =
  3^{1/4} δ^{5/2} (1 - ‖x‖²) / (δ² + ‖x - ξ‖²)^{3/2}`. -/
theorem kelvinTransform_Z0Bubble_sub {delta : ℝ} (hd : 0 < delta)
    {xi x : EuclideanSpace ℝ (Fin 3)} (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) (hx : x ≠ 0) :
    kelvinTransform (Z0Bubble delta xi) x - Z0Bubble delta xi x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * delta ^ (5 / 2 : ℝ) * (1 - ‖x‖ ^ 2) /
        (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (3 / 2 : ℝ) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hden : 0 < delta ^ 2 + ‖x - xi‖ ^ 2 := by positivity
  have hden_ne : (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hden _).ne'
  have hinv_diff : ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x - xi‖ ^ 2 - delta ^ 2 =
      (delta ^ 2 + ‖x - xi‖ ^ 2) / ‖x‖ ^ 2 - 2 * delta ^ 2 := by
    linarith [delta_sq_add_norm_inversion_sub_sq hnorm hx]
  have hpow_den : (delta ^ 2 + ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x - xi‖ ^ 2) ^
      (3 / 2 : ℝ) = (delta ^ 2 + ‖x - xi‖ ^ 2) ^ (3 / 2 : ℝ) / ‖x‖ ^ 3 := by
    rw [delta_sq_add_norm_inversion_sub_sq hnorm hx, Real.div_rpow hden.le (sq_nonneg ‖x‖),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hds : Real.sqrt delta * delta ^ 2 = delta ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast delta 2, ← Real.rpow_add hd]; norm_num
  rw [kelvinTransform_three_of_ne_zero hx, Z0Bubble_eq_sqrt_div hd, Z0Bubble_eq_sqrt_div hd,
    hinv_diff, hpow_den, ← hds]
  field_simp [hxpos.ne', hden_ne]; ring

/-! ### 2. Polygon Symmetries of `V`, `Z_{k,t}`, and `X_k` -/

/-- Rotation by `2π / k` shifts polygon center `ξ_{t,j}` to `ξ_{t,j+1}`. -/
theorem rot_two_pi_div_xi (k : ℕ) [NeZero k] (t β : ℝ) (j : Fin k) :
    rot (2 * Real.pi / (k : ℝ)) (xi k t β j) = xi k t β (j + 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hang : 2 * Real.pi / (k : ℝ) + 2 * Real.pi * (j : ℕ) / (k : ℝ) =
      2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (k : ℝ) := by ring
  have hval : ((j + 1 : Fin k) : ℕ) = ((j : ℕ) + 1) % k := by simp [Fin.val_add, Nat.add_mod_mod]
  have hmod : Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (k : ℝ)) =
      Real.cos (2 * Real.pi * (((j + 1 : Fin k) : ℕ) : ℝ) / (k : ℝ)) ∧
      Real.sin (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (k : ℝ)) =
      Real.sin (2 * Real.pi * (((j + 1 : Fin k) : ℕ) : ℝ) / (k : ℝ)) := by
    rcases lt_or_ge ((j : ℕ) + 1) k with hlt | hge
    · rw [hval, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]; exact ⟨rfl, rfl⟩
    · have heq : (j : ℕ) + 1 = k := by omega
      have harg1 : 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (k : ℝ) = 2 * Real.pi := by
        rw [show ((j : ℕ) : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, heq]; field_simp [hk_ne]
      rw [hval, heq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, harg1,
        Real.cos_two_pi, Real.cos_zero, Real.sin_two_pi, Real.sin_zero]; exact ⟨rfl, rfl⟩
  ext i; fin_cases i <;> dsimp
  · simp only [rot_apply_zero, xi_apply_zero, xi_apply_one]
    rw [show Real.cos (2 * Real.pi / k) * (_ * Real.cos _) -
        Real.sin (2 * Real.pi / k) * (_ * Real.sin _) =
        Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
          (Real.cos (2 * Real.pi / k) * Real.cos (2 * Real.pi * (j : ℕ) / k) -
            Real.sin (2 * Real.pi / k) * Real.sin (2 * Real.pi * (j : ℕ) / k)) by ring,
      ← Real.cos_add, hang, hmod.1]
  · simp only [rot_apply_one, xi_apply_zero, xi_apply_one]
    rw [show Real.sin (2 * Real.pi / k) * (_ * Real.cos _) +
        Real.cos (2 * Real.pi / k) * (_ * Real.sin _) =
        Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
          (Real.sin (2 * Real.pi / k) * Real.cos (2 * Real.pi * (j : ℕ) / k) +
            Real.cos (2 * Real.pi / k) * Real.sin (2 * Real.pi * (j : ℕ) / k)) by ring,
      ← Real.sin_add, hang, hmod.2]
  · simp

/-- Reflection `reflX2` sends polygon center `ξ_{t,j}` to `ξ_{t,-j}`. -/
theorem reflX2_xi (k : ℕ) (t β : ℝ) (j : Fin k) :
    reflX2 (xi k t β j) = xi k t β (-j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j
  have : NeZero k := ⟨hk.ne'⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hneg : Real.cos (2 * Real.pi * ((-j : Fin k) : ℕ) / (k : ℝ)) =
      Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ)) ∧
      Real.sin (2 * Real.pi * ((-j : Fin k) : ℕ) / (k : ℝ)) =
      -Real.sin (2 * Real.pi * (j : ℕ) / (k : ℝ)) := by
    by_cases hj : j = 0
    · subst hj; simp
    · have hj_pos : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.mpr hj
      have hval : ((-j : Fin k) : ℕ) = k - (j : ℕ) := by simp only [Fin.val_neg, hj, ↓reduceIte]
      rw [hval, Nat.cast_sub j.isLt.le,
        show 2 * Real.pi * ((k : ℝ) - (j : ℕ)) / (k : ℝ) =
          2 * Real.pi - 2 * Real.pi * (j : ℕ) / (k : ℝ) by field_simp [hk_ne],
        Real.cos_two_pi_sub, Real.sin_two_pi_sub]; exact ⟨rfl, rfl⟩
  ext i; fin_cases i <;> dsimp <;> simp [hneg.1, hneg.2]

/-- Reflection `reflX3` fixes polygon center `ξ_{t,j}`. -/
theorem reflX3_xi (k : ℕ) (t β : ℝ) (j : Fin k) :
    reflX3 (xi k t β j) = xi k t β j := by
  ext i; fin_cases i <;> simp

/-- Explicit distance lower bound `4 * √(1 - t² δ_β²) / k ≤ ‖ξ_{t,j} - ξ_{t,i}‖` for `j ≠ i`. -/
theorem xi_dist_ge {k : ℕ} {t β : ℝ} (_htδ : t ^ 2 * deltaBeta β ^ 2 ≤ 1)
    {j i : Fin k} (hji : j ≠ i) :
    4 * Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) / (k : ℝ) ≤ ‖xi k t β j - xi k t β i‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set R : ℝ := Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)
  set aj : ℝ := 2 * Real.pi * (j : ℕ) / (k : ℝ)
  set ai : ℝ := 2 * Real.pi * (i : ℕ) / (k : ℝ)
  have hnorm_eq : ‖xi k t β j - xi k t β i‖ = 2 * R * |Real.sin ((aj - ai) / 2)| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, xi_apply_zero, xi_apply_one, xi_apply_two, Real.norm_eq_abs,
      sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h1 : (Real.cos aj - Real.cos ai) ^ 2 + (Real.sin aj - Real.sin ai) ^ 2 =
        2 - 2 * Real.cos (aj - ai) := by
      rw [Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq aj + Real.cos_sq_add_sin_sq ai
    have h2 : 2 - 2 * Real.cos (aj - ai) = 4 * Real.sin ((aj - ai) / 2) ^ 2 := by
      have hcos := Real.cos_two_mul ((aj - ai) / 2)
      rw [show 2 * ((aj - ai) / 2) = aj - ai by ring] at hcos
      linarith [Real.sin_sq_add_cos_sq ((aj - ai) / 2)]
    calc (R * Real.cos aj - R * Real.cos ai) ^ 2 + (R * Real.sin aj - R * Real.sin ai) ^ 2
        = R ^ 2 * ((Real.cos aj - Real.cos ai) ^ 2 + (Real.sin aj - Real.sin ai) ^ 2) := by ring
      _ = 4 * R ^ 2 * Real.sin ((aj - ai) / 2) ^ 2 := by rw [h1, h2]; ring
      _ = (2 * R * |Real.sin ((aj - ai) / 2)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  let d : ℕ := if (i : ℕ) ≤ (j : ℕ) then (j : ℕ) - (i : ℕ) else (i : ℕ) - (j : ℕ)
  have hd_pos : 1 ≤ d := by have := Fin.val_ne_of_ne hji; dsimp [d]; split_ifs <;> omega
  have hd_lt : d < k := by have := j.isLt; have := i.isLt; dsimp [d]; split_ifs <;> omega
  have hsin_eq : |Real.sin ((aj - ai) / 2)| = Real.sin (Real.pi * (d : ℝ) / (k : ℝ)) := by
    have hcases : |Real.sin ((aj - ai) / 2)| = |Real.sin (Real.pi * (d : ℝ) / (k : ℝ))| := by
      rcases le_total (i : ℕ) (j : ℕ) with hle | hge
      · rw [show (aj - ai) / 2 = Real.pi * (d : ℝ) / (k : ℝ) by
          dsimp only [aj, ai, d]; simp only [hle, ↓reduceIte, Nat.cast_sub hle]; ring]
      · rw [show (aj - ai) / 2 = -(Real.pi * (d : ℝ) / (k : ℝ)) by
          have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
          dsimp only [aj, ai, d]; simp only [hnot, ↓reduceIte, Nat.cast_sub hge]; ring,
          Real.sin_neg, abs_neg]
    exact hcases.trans (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hk0).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_lt.le) pi_pos.le))))
  let m : ℕ := min d (k - d)
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_le : 2 * m ≤ k := by dsimp [m]; omega
  set θ : ℝ := Real.pi * (m : ℝ) / (k : ℝ)
  have hsin_symm : Real.sin (Real.pi * (d : ℝ) / (k : ℝ)) = Real.sin θ := by
    rcases le_total d (k - d) with hle | hge
    · dsimp only [θ]; rw [show m = d from min_eq_left hle]
    · have hm_eq : (m : ℝ) = (k : ℝ) - (d : ℝ) := by
        rw [show m = k - d from min_eq_right hge, Nat.cast_sub hd_lt.le]
      rw [show Real.pi * (d : ℝ) / (k : ℝ) = Real.pi - θ by
        dsimp only [θ]; rw [hm_eq]; field_simp [hk0.ne']; ring, Real.sin_pi_sub]
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ hk0 two_pos]
    have : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le
    nlinarith [Real.pi_pos]
  have hsin_lb : 2 / (k : ℝ) ≤ Real.sin θ := by
    have h2div : 2 / Real.pi * θ = 2 * (m : ℝ) / (k : ℝ) := by
      dsimp only [θ]; field_simp [Real.pi_pos.ne', hk0.ne']
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    exact le_trans (by gcongr; linarith) (h2div ▸ Real.mul_le_sin (by positivity) hθ_le)
  rw [hnorm_eq, hsin_eq, hsin_symm]
  calc 4 * R / (k : ℝ) = 2 * R * (2 / (k : ℝ)) := by ring
    _ ≤ 2 * R * Real.sin θ := mul_le_mul_of_nonneg_left hsin_lb (by positivity)

/-- Distinct polygon centers are strictly separated (`0 < ‖ξ_{t,j} - ξ_{t,i}‖`) when
`t² δ_β² < 1`. -/
theorem xi_dist_pos {k : ℕ} {t β : ℝ} (htδ : t ^ 2 * deltaBeta β ^ 2 < 1)
    {j i : Fin k} (hji : j ≠ i) : 0 < ‖xi k t β j - xi k t β i‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hR : 0 < Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr htδ)
  exact lt_of_lt_of_le (by positivity) (xi_dist_ge htδ.le hji)

/-- Explicit uniform polygon separation `2 √3 / k ≤ ‖ξ_{t,j} - ξ_{t,i}‖` for
`|t * δ_β| ≤ 1 / 2`. -/
theorem xi_dist_ge_two_sqrt_three_div {k : ℕ} {t β : ℝ} (htδ : |t * deltaBeta β| ≤ 1 / 2)
    {j i : Fin k} (hji : j ≠ i) :
    2 * Real.sqrt 3 / (k : ℝ) ≤ ‖xi k t β j - xi k t β i‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htδ 2; rw [sq_abs, mul_pow] at h1; linarith
  have hR : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := by
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  calc 2 * Real.sqrt 3 / (k : ℝ) = 4 * (Real.sqrt 3 / 2) / (k : ℝ) := by ring
    _ ≤ 4 * Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) / (k : ℝ) := by gcongr
    _ ≤ ‖xi k t β j - xi k t β i‖ := xi_dist_ge (by linarith) hji

private lemma rot_neg_two_pi_div_xi (k : ℕ) [NeZero k] (t β : ℝ) (j : Fin k) :
    rot (-(2 * Real.pi / (k : ℝ))) (xi k t β j) = xi k t β (j - 1) := by
  have h := congrArg (rot (-(2 * Real.pi / (k : ℝ)))) (rot_two_pi_div_xi k t β (j - 1))
  rw [rot_add, neg_add_cancel, rot_zero] at h
  simpa only [LinearIsometryEquiv.coe_refl, id_eq, sub_add_cancel] using h.symm

/-- Planar rotation `rot (2π / k)` permutes vertex bubbles `UtjD1p0 k t β j`. -/
theorem UtjD1p0_rot {k : ℕ} [NeZero k] {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) :
    Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) (UtjD1p0 k t β j) =
      UtjD1p0 k t β (j - 1) := by
  have hrot := rot_neg_two_pi_div_xi k t β j
  rw [UtjD1p0_def, UtjD1p0_def, d1p0Comp_bubbleD1p0 _ (mul_pos ht (deltaBeta_pos hβ)), rot_symm]
  exact congrArg (bubbleD1p0 _) hrot

private lemma sum_univ_equiv {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : α ≃ α) (g : α → M) : (∑ j : α, g (e j)) = ∑ j : α, g j :=
  Fintype.sum_equiv e (fun j ↦ g (e j)) g (fun _ ↦ rfl)

private lemma poly_sum_d1p0Comp_symm (k : ℕ) [NeZero k] (u : DotH1)
    (g : Fin k → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hu : embVal u =ᵐ[volume] fun x ↦ ∑ j : Fin k, g j x)
    (h2 : ∀ j x, g j (reflX2 x) = g (-j) x) (h3 : ∀ j x, g j (reflX3 x) = g j x)
    (hr : ∀ j x, g j (rot (2 * Real.pi / k) x) = g (j - 1) x) :
    Sobolev.d1p0CompLinearIsometryEquiv reflX2 u = u ∧
    Sobolev.d1p0CompLinearIsometryEquiv reflX3 u = u ∧
    Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k)) u = u := by
  obtain ⟨s, hs⟩ : ∃ s : Fin k, ∀ j : Fin k, j - 1 = j - s :=
    ⟨⟨1 % k, Nat.mod_lt 1 (Nat.pos_of_ne_zero (NeZero.ne k))⟩,
      fun j ↦ Fin.ext (by simp [Fin.val_sub])⟩
  let eSub : Fin k ≃ Fin k :=
    { toFun := fun j ↦ j - s, invFun := fun j ↦ j + s,
      left_inv := fun j ↦ sub_add_cancel j s, right_inv := fun j ↦ add_sub_cancel_right j s }
  refine ⟨d1p0Comp_eq_of_ae _ hu hu fun x ↦ ?_, d1p0Comp_eq_of_ae _ hu hu fun x ↦ ?_,
    d1p0Comp_eq_of_ae _ hu hu fun x ↦ ?_⟩
  · exact (Finset.sum_congr rfl fun j _ ↦ h2 j x).trans
      (sum_univ_equiv (Equiv.neg (Fin k)) (fun j ↦ g j x))
  · exact Finset.sum_congr rfl fun j _ ↦ h3 j x
  · exact (Finset.sum_congr rfl fun j _ ↦ (hr j x).trans (congrFun (congrArg g (hs j)) x)).trans
      (sum_univ_equiv eSub (fun j ↦ g j x))

/-- The multi-bubble ansatz `VD1p0 k t β` belongs to `Xk k` whenever `2 ≤ k`, `0 < t`,
`β < -√2`, and `t * δ_β ≤ 1`. -/
theorem VD1p0_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) : VD1p0 k t β ∈ Xk k := by
  have : NeZero k := ⟨by omega⟩
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hsq : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ htd.le htδ 2; linarith [mul_pow t (deltaBeta β) 2]
  have hnorm_j (j : Fin k) : (t * deltaBeta β) ^ 2 + ‖xi k t β j‖ ^ 2 = 1 := by
    rw [norm_sq_xi hsq j, mul_pow]; ring
  have hUtj_isom (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
      Utj k t β j (T x) = bubble (t * deltaBeta β) (T.symm (xi k t β j)) x := by
    rw [Utj_def, bubble_eq_sqrt_div htd, bubble_eq_sqrt_div htd,
      show ‖T x - xi k t β j‖ = ‖x - T.symm (xi k t β j)‖ by
        rw [← T.norm_map (x - T.symm (xi k t β j)), T.map_sub, T.apply_symm_apply]]
  obtain ⟨h1, h2, h3⟩ := poly_sum_d1p0Comp_symm k (VD1p0 k t β) (Utj k t β)
    ((embVal_VD1p0_ae (k := k) ht hβ).mono fun x hx ↦ hx.trans (V_def k t β x))
    (fun j y ↦ by rw [hUtj_isom, reflX2_symm, reflX2_xi, Utj_def])
    (fun j y ↦ by rw [hUtj_isom, reflX3_symm, reflX3_xi, Utj_def])
    (fun j y ↦ by rw [hUtj_isom, rot_symm, rot_neg_two_pi_div_xi, Utj_def])
  have hVK : Sobolev.kelvinD1p0Equiv 3 (by omega) (VD1p0 k t β) = VD1p0 k t β := by
    apply eq_of_embVal_ae_eq
    filter_upwards [embVal_kelvin_ae (VD1p0 k t β),
      Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_VD1p0_ae ht hβ) (μ := volume),
      embVal_VD1p0_ae ht hβ,
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with
      x hx1 hx2 hx3 hx0
    rw [hx1, hx2, hx3, kelvinTransform_three_of_ne_zero hx0, V_def, V_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Utj_def, Utj_def, ← kelvinTransform_three_of_ne_zero hx0,
      kelvinTransform_bubble_eq htd (hnorm_j j) hx0]
  exact mem_Xk_iff.mpr ⟨h1, h2, h3, hVK⟩

/-- The standard Yamabe bubble `U_D1p0` belongs to `Xk k` for every `k`. -/
theorem U_D1p0_mem_Xk (k : ℕ) : U_D1p0 ∈ Xk k := by
  have hK : Sobolev.kelvinD1p0Equiv 3 (by omega) U_D1p0 = U_D1p0 := by
    apply eq_of_embVal_ae_eq
    filter_upwards [embVal_kelvin_ae U_D1p0,
      Sobolev.kelvinTransform_ae_eq_of_ae_eq embVal_U_D1p0_ae (μ := volume), embVal_U_D1p0_ae,
      compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with
      x hx1 hx2 hx3 hx0
    rw [hx1, hx2, hx3]
    have hkt := Sobolev.kelvinTransform_one_add_norm_sq_rpow_of_ne_zero (x := x) hx0
    rw [finrank_euclideanSpace_fin, show ((2 : ℝ) - (3 : ℕ)) / 2 = -(1 / 2 : ℝ) by norm_num] at hkt
    rw [show U = (3 : ℝ) ^ (1 / 4 : ℝ) •
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) from funext U_def,
      kelvinTransform_smul, Pi.smul_apply, smul_eq_mul, hkt]; rfl
  exact mem_Xk_iff.mpr ⟨d1p0Comp_U_D1p0 _, d1p0Comp_U_D1p0 _, d1p0Comp_U_D1p0 _, hK⟩

/-- The standard Yamabe bubble `U_D1p0` belongs to `tildeXk m k` for all `m, k`. -/
theorem U_D1p0_mem_tildeXk (m k : ℕ) : U_D1p0 ∈ tildeXk m k :=
  mem_tildeXk_iff.mpr ⟨U_D1p0_mem_Xk k, fun _ ↦ d1p0Comp_U_D1p0 _⟩

/-- Membership `φ ∈ Xk k` characterized a.e. via `embVal φ`. -/
theorem mem_Xk_iff_embVal_ae {k : ℕ} {φ : DotH1} :
    φ ∈ Xk k ↔
      ((fun x ↦ embVal φ (reflX2 x)) =ᵐ[volume] embVal φ) ∧
      ((fun x ↦ embVal φ (reflX3 x)) =ᵐ[volume] embVal φ) ∧
      ((fun x ↦ embVal φ (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] embVal φ) ∧
      (kelvinTransform (embVal φ) =ᵐ[volume] embVal φ) := by
  have hisom (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
      Sobolev.d1p0CompLinearIsometryEquiv T φ = φ ↔
        (fun x ↦ embVal φ (T x)) =ᵐ[volume] embVal φ :=
    ⟨fun h ↦ by have he := embVal_d1p0Comp_ae T φ; rw [h] at he; exact he.symm,
      fun h ↦ eq_of_embVal_ae_eq ((embVal_d1p0Comp_ae T φ).trans h)⟩
  have hkel : Sobolev.kelvinD1p0Equiv 3 (by omega) φ = φ ↔
      kelvinTransform (embVal φ) =ᵐ[volume] embVal φ :=
    ⟨fun h ↦ by have he := embVal_kelvin_ae φ; rw [h] at he; exact he.symm,
      fun h ↦ eq_of_embVal_ae_eq ((embVal_kelvin_ae φ).trans h)⟩
  rw [mem_Xk_iff]
  exact and_congr (hisom reflX2) (and_congr (hisom reflX3)
    (and_congr (hisom (rot (2 * Real.pi / (k : ℝ)))) hkel))

/-- The Riesz inverse `(-Δ)⁻¹` preserves `X_k` for right-hand sides invariant under the
reflection/rotation symmetries and `kelvinDualTransform`. -/
theorem rieszInv_mem_Xk_of_symm {k : ℕ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume)
    (h1 : (fun x ↦ f (reflX2 x)) =ᵐ[volume] f)
    (h2 : (fun x ↦ f (reflX3 x)) =ᵐ[volume] f)
    (h3 : (fun x ↦ f (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] f)
    (hK : Sobolev.kelvinDualTransform f =ᵐ[volume] f) :
    rieszInv (hf.toLp f) ∈ Xk k := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hisom (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hT : (fun x ↦ f (T x)) =ᵐ[volume] f) :
      Sobolev.d1p0CompLinearIsometryEquiv T (rieszInv (hf.toLp f)) = rieszInv (hf.toLp f) := by
    have hfg : (hf.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume]
        fun x ↦ (hf.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ) (T x) := by
      filter_upwards [hf.coeFn_toLp,
        T.measurePreserving.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp, hT] with
        x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx2; rw [hx1, hx2, hx3]
    rw [rieszInv_def]
    exact (Sobolev.d1p0CompLinearIsometryEquiv_rieszInverseLaplacian (n := 3) (by omega)
      T hfg).symm
  have hkel := Sobolev.kelvinD1p0Equiv_fixed_of_weak_eq 3 (by omega) inv_sobolevConjugate_three
    (fun v ↦ by rw [← emb6_def, ← embVal_def]; exact inner_rieszInv_toLp hf v) hK
  exact mem_Xk_iff.mpr ⟨hisom _ h1, hisom _ h2, hisom _ h3, hkel⟩

private lemma kelvinDual_c_pow_mul_ae (c : ℝ) (a b : ℕ) (hab : a + b = 5)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfK : kelvinTransform f =ᵐ[volume] f) (hgK : kelvinTransform g =ᵐ[volume] g) :
    Sobolev.kelvinDualTransform (fun x ↦ c * f x ^ a * g x ^ b) =ᵐ[volume]
      fun x ↦ c * f x ^ a * g x ^ b := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
    hfK, hgK] with x hx0 hfx hgx
  rw [kelvinDualTransform_three_of_ne_zero hx0,
    show (‖x‖⁻¹) ^ 5 * (c * f (inversion 0 1 x) ^ a * g (inversion 0 1 x) ^ b) =
      c * kelvinTransform f x ^ a * kelvinTransform g x ^ b by
      rw [kelvinTransform_three_of_ne_zero hx0 f, kelvinTransform_three_of_ne_zero hx0 g,
        ← hab, pow_add]; ring,
    hfx, hgx]

private lemma posPart_symm_of_symm {k : ℕ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h1 : (fun x ↦ f (reflX2 x)) =ᵐ[volume] f)
    (h2 : (fun x ↦ f (reflX3 x)) =ᵐ[volume] f)
    (h3 : (fun x ↦ f (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] f)
    (hK : kelvinTransform f =ᵐ[volume] f) :
    ((fun x ↦ max (f (reflX2 x)) 0) =ᵐ[volume] (fun x ↦ max (f x) 0)) ∧
    ((fun x ↦ max (f (reflX3 x)) 0) =ᵐ[volume] (fun x ↦ max (f x) 0)) ∧
    ((fun x ↦ max (f (rot (2 * Real.pi / (k : ℝ)) x)) 0) =ᵐ[volume]
      (fun x ↦ max (f x) 0)) ∧
    (kelvinTransform (fun x ↦ max (f x) 0) =ᵐ[volume] (fun x ↦ max (f x) 0)) := by
  refine ⟨h1.mono fun x hx ↦ congrArg (max · 0) hx, h2.mono fun x hx ↦ congrArg (max · 0) hx,
    h3.mono fun x hx ↦ congrArg (max · 0) hx, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))), hK] with
    x hx0 hxK
  rw [kelvinTransform_three_of_ne_zero hx0,
    mul_max_of_nonneg (f (inversion 0 1 x)) 0 (inv_nonneg.mpr (norm_nonneg x)), mul_zero,
    ← hxK, kelvinTransform_three_of_ne_zero hx0]

/-- Membership in `L^{6/5}(ℝ³)` for `a f⁵ + b f² g³` when `f, g ∈ L⁶(ℝ³)`. -/
theorem memLp_comb5_of_memLp_six (a b : ℝ) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 6 volume) (hg : MemLp g 6 volume) :
    MemLp (fun x ↦ a * f x ^ 5 + b * f x ^ 2 * g x ^ 3) (Sobolev.sobolevDualExp 3) volume :=
  (((memLp_dual_of_five_memLp_six hf hf hf hf hf).const_mul a).add
    ((memLp_dual_of_five_memLp_six hf hf hg hg hg).const_mul b)).ae_eq
    (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)

private lemma rieszInv_comb5_mem_Xk {k : ℕ} (b : ℝ) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp (fun x ↦ f x ^ 5 + b * f x ^ 2 * g x ^ 3) (Sobolev.sobolevDualExp 3) volume)
    (hf1 : (fun x ↦ f (reflX2 x)) =ᵐ[volume] f)
    (hf2 : (fun x ↦ f (reflX3 x)) =ᵐ[volume] f)
    (hf3 : (fun x ↦ f (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] f)
    (hfK : kelvinTransform f =ᵐ[volume] f)
    (hg1 : (fun x ↦ g (reflX2 x)) =ᵐ[volume] g)
    (hg2 : (fun x ↦ g (reflX3 x)) =ᵐ[volume] g)
    (hg3 : (fun x ↦ g (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] g)
    (hgK : kelvinTransform g =ᵐ[volume] g) :
    rieszInv (hf.toLp (fun x ↦ f x ^ 5 + b * f x ^ 2 * g x ^ 3)) ∈ Xk k := by
  have hsym (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hTf : (fun x ↦ f (T x)) =ᵐ[volume] f) (hTg : (fun x ↦ g (T x)) =ᵐ[volume] g) :
      (fun x ↦ f (T x) ^ 5 + b * f (T x) ^ 2 * g (T x) ^ 3) =ᵐ[volume]
        fun x ↦ f x ^ 5 + b * f x ^ 2 * g x ^ 3 := by
    filter_upwards [hTf, hTg] with x hfx hgx; rw [hfx, hgx]
  have h5 := kelvinDual_c_pow_mul_ae 1 5 0 rfl hfK hfK
  have hb23 := kelvinDual_c_pow_mul_ae b 2 3 rfl hfK hgK
  have hK : Sobolev.kelvinDualTransform (fun x ↦ f x ^ 5 + b * f x ^ 2 * g x ^ 3) =ᵐ[volume]
      fun x ↦ f x ^ 5 + b * f x ^ 2 * g x ^ 3 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
      h5, hb23] with x hx0 hx5 hx23
    simp only [one_mul, pow_zero, mul_one] at hx5
    rw [Sobolev.kelvinDualTransform_of_ne_zero _ hx0, mul_add,
      ← Sobolev.kelvinDualTransform_of_ne_zero (fun y ↦ f y ^ 5) hx0, hx5,
      ← Sobolev.kelvinDualTransform_of_ne_zero (fun y ↦ b * f y ^ 2 * g y ^ 3) hx0, hx23]
  exact rieszInv_mem_Xk_of_symm hf (hsym _ hf1 hg1) (hsym _ hf2 hg2) (hsym _ hf3 hg3) hK

/-- If `u, v ∈ Xk k`, the `(-Δ)⁻¹` image of the nonlinear RHS `u⁵ + β u² v³` lies in `Xk k`. -/
theorem rieszInv_sys2_mem_Xk {k : ℕ} (β : ℝ) {u v : DotH1} (hu : u ∈ Xk k) (hv : v ∈ Xk k)
    (hf : MemLp (fun x ↦ embVal u x ^ 5 + β * embVal u x ^ 2 * embVal v x ^ 3)
      (Sobolev.sobolevDualExp 3) volume :=
      (memLp_comb5_of_memLp_six 1 β (memLp_embVal u) (memLp_embVal v)).ae_eq
        (ae_of_all _ fun _ ↦ by ring)) :
    rieszInv (hf.toLp (fun x ↦ embVal u x ^ 5 + β * embVal u x ^ 2 * embVal v x ^ 3)) ∈ Xk k := by
  obtain ⟨hu1, hu2, hu3, huK⟩ := mem_Xk_iff_embVal_ae.mp hu
  obtain ⟨hv1, hv2, hv3, hvK⟩ := mem_Xk_iff_embVal_ae.mp hv
  exact rieszInv_comb5_mem_Xk β hf hu1 hu2 hu3 huK hv1 hv2 hv3 hvK

/-- If `u, v ∈ Xk k`, the `(-Δ)⁻¹` image of the truncated RHS `u₊⁵ + β u₊² v₊³` lies in `Xk k`. -/
theorem rieszInv_sys2PosPart_mem_Xk {k : ℕ} (β : ℝ) {u v : DotH1} (hu : u ∈ Xk k) (hv : v ∈ Xk k)
    (hf : MemLp (fun x ↦ max (embVal u x) 0 ^ 5 +
      β * max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3) (Sobolev.sobolevDualExp 3) volume :=
      (memLp_comb5_of_memLp_six 1 β (memLp_posPart_six (memLp_embVal u))
        (memLp_posPart_six (memLp_embVal v))).ae_eq (ae_of_all _ fun _ ↦ by ring)) :
    rieszInv (hf.toLp (fun x ↦ max (embVal u x) 0 ^ 5 +
      β * max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3)) ∈ Xk k := by
  obtain ⟨hu1, hu2, hu3, huK⟩ := mem_Xk_iff_embVal_ae.mp hu
  obtain ⟨hv1, hv2, hv3, hvK⟩ := mem_Xk_iff_embVal_ae.mp hv
  obtain ⟨pu1, pu2, pu3, puK⟩ := posPart_symm_of_symm hu1 hu2 hu3 huK
  obtain ⟨pv1, pv2, pv3, pvK⟩ := posPart_symm_of_symm hv1 hv2 hv3 hvK
  exact rieszInv_comb5_mem_Xk β hf pu1 pu2 pu3 puK pv1 pv2 pv3 pvK

/-- If `w, φ ∈ Xk k`, the linearized `(-Δ)⁻¹(5 w⁴ φ)` operator preserves `Xk k`. -/
theorem rieszInv_linearized_mem_Xk {k : ℕ} {w φ : DotH1} (hw : w ∈ Xk k) (hφ : φ ∈ Xk k)
    (hf : MemLp (fun x ↦ 5 * embVal w x ^ 4 * embVal φ x) (Sobolev.sobolevDualExp 3) volume :=
      ((memLp_dual_of_five_memLp_six (memLp_embVal w) (memLp_embVal w) (memLp_embVal w)
        (memLp_embVal w) (memLp_embVal φ)).const_mul 5).ae_eq
        (ae_of_all _ fun _ ↦ by ring)) :
    rieszInv (hf.toLp (fun x ↦ 5 * embVal w x ^ 4 * embVal φ x)) ∈ Xk k := by
  obtain ⟨hw1, hw2, hw3, hwK⟩ := mem_Xk_iff_embVal_ae.mp hw
  obtain ⟨hφ1, hφ2, hφ3, hφK⟩ := mem_Xk_iff_embVal_ae.mp hφ
  have hsym (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hTw : (fun x ↦ embVal w (T x)) =ᵐ[volume] embVal w)
      (hTφ : (fun x ↦ embVal φ (T x)) =ᵐ[volume] embVal φ) :
      (fun x ↦ 5 * embVal w (T x) ^ 4 * embVal φ (T x)) =ᵐ[volume]
        fun x ↦ 5 * embVal w x ^ 4 * embVal φ x := by
    filter_upwards [hTw, hTφ] with x hwx hφx; rw [hwx, hφx]
  have hK := (kelvinDual_c_pow_mul_ae 5 4 1 rfl hwK hφK).mono fun x hx ↦ by
    simpa only [pow_one] using hx
  exact rieszInv_mem_Xk_of_symm hf (hsym _ hw1 hφ1) (hsym _ hw2 hφ2) (hsym _ hw3 hφ3) hK

/-- Weak solutions `(u, v)` of the truncated positive-part system `\eqref{E.system2eq+}` with
`u ≠ 0` and `v ≠ 0` are nonnegative and solve the untruncated 2-component system
`\eqref{E.system2eq}` (Section 2, L647). -/
theorem isWeakSys2_of_posPart {β : ℝ} {u v : DotH1} (h : IsWeakSys2PosPart β u v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) : IsWeakSys2 β u v := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [isWeakSys2PosPart_def] at h; rw [isWeakSys2_def]
  let fu : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    max (embVal u x) 0 ^ 5 + β * max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3
  let fv : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    max (embVal v x) 0 ^ 5 + β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2
  have hfu : MemLp fu (Sobolev.sobolevDualExp 3) volume :=
    (memLp_comb5_of_memLp_six 1 β (memLp_posPart_six (memLp_embVal u))
      (memLp_posPart_six (memLp_embVal v))).ae_eq (ae_of_all _ fun _ ↦ by simp only [fu]; ring)
  have hfv : MemLp fv (Sobolev.sobolevDualExp 3) volume :=
    (memLp_comb5_of_memLp_six 1 β (memLp_posPart_six (memLp_embVal v))
      (memLp_posPart_six (memLp_embVal u))).ae_eq (ae_of_all _ fun _ ↦ by simp only [fv]; ring)
  have hsign (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : MemLp f (Sobolev.sobolevDualExp 3) volume)
      (a : DotH1) (hzero : ∀ x, embVal a x ≤ 0 → f x = 0) :
      ∀ᵐ x ∂volume, 0 ≤ (hf.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        max (-(TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three a :
          EuclideanSpace ℝ (Fin 3) → ℝ) x) 0 := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, ← emb6_def, ← embVal_def]
    rcases le_or_gt (embVal a x) 0 with hle | hgt
    · rw [hzero x hle, zero_mul]
    · rw [max_eq_right (by linarith : -embVal a x ≤ 0), mul_zero]
  have hunn : ∀ᵐ x ∂volume, 0 ≤ embVal u x := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg (n := 3) (by omega)
        (by rw [← rieszInv_def]; exact (eq_rieszInv_toLp_iff hfu).mpr h.1)
        (hsign fu hfu u fun x hle ↦ by dsimp only [fu]; rw [max_eq_right hle]; norm_num)
  have hvnn : ∀ᵐ x ∂volume, 0 ≤ embVal v x := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg (n := 3) (by omega)
        (by rw [← rieszInv_def]; exact (eq_rieszInv_toLp_iff hfv).mpr h.2)
        (hsign fv hfv v fun x hle ↦ by dsimp only [fv]; rw [max_eq_right hle]; norm_num)
  refine ⟨hunn, hu0, hvnn, hv0, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [h.1 w]
    exact integral_congr_ae (hunn.mp (hvnn.mono fun x hvx hux ↦ by
      simp only [max_eq_left hux, max_eq_left hvx]))
  · rw [h.2 w]
    exact integral_congr_ae (hunn.mp (hvnn.mono fun x hvx hux ↦ by
      simp only [max_eq_left hux, max_eq_left hvx]))

/-! ### 3. Exact `‖Z^{(0)}‖²`, `‖Z_{k,t}‖²` Asymptotic, and `P_{X_k}(Z_{k,t})` -/

private lemma roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 2]
  have hpow : Real.pi ^ (1 / 2 + 1 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [add_comm, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, hpow]
  field_simp [Real.sqrt_pos.mpr Real.pi_pos]; ring

private lemma integral_one_add_norm_sq_neg {τ : ℝ} (hτ : 3 / 2 < τ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (1 + ‖x‖ ^ 2) ^ (-τ) =
      2 * Real.pi * ProbabilityTheory.beta (3 / 2) (τ - 3 / 2) := by
  have h := TauCeti.integral_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2) (τ := τ)
    (by omega) two_pos (by norm_num) (by norm_num; linarith)
  simp only [Real.rpow_zero, one_mul, Real.rpow_two] at h
  rw [h, show ((3 : ℕ) : ℝ) + 0 = 3 by norm_num, roundSphereVolume_two]; ring

private lemma integrable_one_add_norm_sq_neg {τ : ℝ} (hτ : 3 / 2 < τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 2) ^ (-τ)) := by
  have h := TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2) (τ := τ)
    (by omega) two_pos (by norm_num) (by norm_num; linarith)
  simpa only [Real.rpow_zero, one_mul, Real.rpow_two] using h

private lemma rpow_quart_four : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma rpow_quart_sq : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num

private lemma rpow_neg_half_four {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 4 = (x ^ 2)⁻¹ := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx.le,
    show -(1 / 2 : ℝ) * (4 : ℕ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_natCast hx]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
    show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma integral_one_add_norm_sq_neg_three :
    ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-3 : ℝ) = Real.pi ^ 2 / 4 := by
  rw [integral_one_add_norm_sq_neg (by norm_num),
    show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num, ProbabilityTheory.beta_three_halves_three_halves]
  ring

/-- Exact squared norm `‖Z0_D1p0‖² = 15 √3 π² / 64`. -/
theorem norm_sq_Z0_D1p0 : ‖Z0_D1p0‖ ^ 2 = 15 * Real.sqrt 3 * Real.pi ^ 2 / 64 := by
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * Z0 x * embVal Z0_D1p0 x =
      ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * Z0 x ^ 2 :=
    integral_congr_ae (embVal_Z0_D1p0_ae.mono fun x hx ↦ by dsimp only; rw [hx, sq, mul_assoc])
  rw [← real_inner_self_eq_norm_sq, inner_Z0_D1p0, hint_eq, ← integral_const_mul]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      5 * (U x ^ 4 * Z0 x ^ 2) = (15 * Real.sqrt 3 / 4) *
        ((1 + ‖x‖ ^ 2) ^ (-3 : ℝ) - 4 * (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) +
          4 * (1 + ‖x‖ ^ 2) ^ (-5 : ℝ)) := fun x ↦ by
    have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [U_def, Z0_def, mul_pow, div_pow, mul_pow, mul_pow, rpow_quart_four, rpow_quart_sq,
      rpow_neg_half_four hb, rpow_three_halves_sq hb,
      show (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ by
        simpa only [Nat.cast_ofNat] using rpow_neg_natCast hb 3,
      show (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ by
        simpa only [Nat.cast_ofNat] using rpow_neg_natCast hb 4,
      show (1 + ‖x‖ ^ 2) ^ (-5 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 5)⁻¹ by
        simpa only [Nat.cast_ofNat] using rpow_neg_natCast hb 5]
    field_simp [hb.ne']; ring
  simp_rw [hpt, integral_const_mul]
  have hi3 := integrable_one_add_norm_sq_neg (τ := 3) (by norm_num)
  have hi4 := integrable_one_add_norm_sq_neg (τ := 4) (by norm_num)
  have hi5 := integrable_one_add_norm_sq_neg (τ := 5) (by norm_num)
  have hb4 : ProbabilityTheory.beta (3 / 2) ((4 : ℝ) - 3 / 2) = Real.pi / 16 := by
    rw [show (4 : ℝ) - 3 / 2 = 3 / 2 + 1 by norm_num, ProbabilityTheory.beta_comm,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
      ProbabilityTheory.beta_three_halves_three_halves]; ring
  have hb5 : ProbabilityTheory.beta (3 / 2) ((5 : ℝ) - 3 / 2) = 5 * Real.pi / 128 := by
    rw [show (5 : ℝ) - 3 / 2 = (3 / 2 + 1) + 1 by norm_num, ProbabilityTheory.beta_comm,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num), ProbabilityTheory.beta_comm,
      ← show (4 : ℝ) - 3 / 2 = 3 / 2 + 1 by norm_num, hb4]; ring
  rw [integral_add (f := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) - 4 * (1 + ‖x‖ ^ 2) ^ (-4 : ℝ))
      (g := fun x ↦ 4 * (1 + ‖x‖ ^ 2) ^ (-5 : ℝ)) (hi3.sub (hi4.const_mul 4)) (hi5.const_mul 4),
    integral_sub hi3 (hi4.const_mul 4), integral_const_mul, integral_const_mul,
    integral_one_add_norm_sq_neg_three, integral_one_add_norm_sq_neg (by norm_num),
    integral_one_add_norm_sq_neg (by norm_num), hb4, hb5]
  ring

private lemma integrable_U_pow_five :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ U y ^ 5) := by
  have h := TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := 3) (θ := 0) (q := 2)
    (τ := 5 / 2) (by omega) two_pos (by norm_num) (by norm_num)
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ U y ^ 5) =
      fun y ↦ (3 : ℝ) ^ (5 / 4 : ℝ) * (‖y‖ ^ (0 : ℝ) * (1 + ‖y‖ ^ (2 : ℝ)) ^ (-(5 / 2 : ℝ))) := by
    ext y; rw [U_def, mul_pow, Real.rpow_zero, one_mul, Real.rpow_two,
      ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [heq]; exact h.const_mul _

private lemma integrable_bubble_pow_five {delta : ℝ} (hd : 0 < delta)
    (xi : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ bubble delta xi x ^ 5) := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      bubble delta xi x ^ 5 = delta ^ (-(5 / 2 : ℝ)) * U (delta⁻¹ • (x - xi)) ^ 5 := fun x ↦ by
    rw [bubble_def, mul_pow, ← Real.rpow_natCast (delta ^ (-(1 / 2 : ℝ))) 5,
      ← Real.rpow_mul hd.le]; norm_num
  simp_rw [hpt]
  exact ((measurePreserving_sub_right volume xi).integrable_comp_emb
    (measurableEmbedding_subRight xi) |>.mpr
    (integrable_U_pow_five.comp_smul (inv_ne_zero hd.ne'))).const_mul _

private lemma integral_bubble_pow_five {delta : ℝ} (hd : 0 < delta)
    (xi : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), bubble delta xi x ^ 5 =
      Real.sqrt delta * ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      bubble delta xi x ^ 5 = delta ^ (-(5 / 2 : ℝ)) * U (delta⁻¹ • (x - xi)) ^ 5 := fun x ↦ by
    rw [bubble_def, mul_pow, ← Real.rpow_natCast (delta ^ (-(1 / 2 : ℝ))) 5,
      ← Real.rpow_mul hd.le]; norm_num
  simp_rw [hpt, integral_const_mul, TauCeti.integral_comp_inv_smul_sub hd xi (fun y ↦ U y ^ 5)]
  have hexp : delta ^ (-(5 / 2 : ℝ)) * delta ^ (3 : ℝ) = Real.sqrt delta := by
    rw [← Real.rpow_add hd, Real.sqrt_eq_rpow]; norm_num
  rw [← mul_assoc]; exact congrArg (· * ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5) hexp

private lemma integrable_bubble_five_mul_bubble {delta : ℝ} (hd : 0 < delta)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x ↦ bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x) := by
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have h5 : MemLp (fun x ↦ bubble delta ξ₁ x ^ 5) (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six (memLp_bubble hd ξ₁) (memLp_bubble hd ξ₁)
      (memLp_bubble hd ξ₁) (memLp_bubble hd ξ₁) (memLp_bubble hd ξ₁)).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have h1 : MemLp (bubble delta ξ₂) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact memLp_bubble hd ξ₂
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 h5 h1)

private lemma integral_bubble_five_mul_bubble_le {delta r₀ : ℝ} (hd : 0 < delta)
    (hd2 : delta ≤ 1 / 2) (hr₀ : 0 < r₀) {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}
    (hsep : 2 * r₀ ≤ ‖ξ₁ - ξ₂‖) :
    ∫ x : EuclideanSpace ℝ (Fin 3), bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
      ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) +
        (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5) * delta := by
  have hbub_le_r (ξ x : EuclideanSpace ℝ (Fin 3)) (hx : r₀ ≤ ‖x - ξ‖) :
      bubble delta ξ x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta := by
    rw [bubble_eq_sqrt_div hd, Real.rpow_neg (by positivity)]
    have hrpow : r₀ ≤ (delta ^ 2 + ‖x - ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hr₀.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg delta])
    have hinv := inv_anti₀ hr₀ hrpow
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt delta *
          ((delta ^ 2 + ‖x - ξ‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹
        ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt delta * r₀⁻¹ := by gcongr
      _ = _ := by ring
  rw [← integral_add_compl (s := ball ξ₂ r₀)
    (f := fun x ↦ bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x) (μ := volume)
    measurableSet_ball (integrable_bubble_five_mul_bubble hd ξ₁ ξ₂)]
  have hvol : volume.real (ball ξ₂ r₀) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) := by
    have hpre : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ξ₂) ⁻¹'
        ball (0 : EuclideanSpace ℝ (Fin 3)) r₀ = ball ξ₂ r₀ := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre, measureReal_def, measureReal_def,
      (measurePreserving_sub_right volume ξ₂).measure_preimage measurableSet_ball.nullMeasurableSet]
  have h_in : ∫ x in ball ξ₂ r₀, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
      (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) * delta := by
    have hpt_in : ∀ x ∈ ball ξ₂ r₀, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
        (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * delta ^ 2 := fun x hx ↦ by
      have hx2 : ‖x - ξ₂‖ < r₀ := Metric.mem_ball.mp hx
      have hx1 : r₀ ≤ ‖x - ξ₁‖ := by
        have htr : ‖ξ₁ - ξ₂‖ ≤ ‖x - ξ₂‖ + ‖x - ξ₁‖ := by
          simpa only [sub_sub_sub_cancel_left] using norm_sub_le (x - ξ₂) (x - ξ₁)
        linarith
      have h1 := pow_le_pow_left₀ (bubble_nonneg hd.le _ _) (hbub_le_r ξ₁ x hx1) 5
      have h2 : bubble delta ξ₂ x ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * delta ^ (-(1 / 2 : ℝ)) := by
        rw [bubble_def]
        exact (mul_le_mul_of_nonneg_left (U_le _) (Real.rpow_nonneg hd.le _)).trans_eq
          (mul_comm _ _)
      have h3pow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 5 * (3 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        norm_num
      have hdpow : Real.sqrt delta ^ 5 * delta ^ (-(1 / 2 : ℝ)) = delta ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hd.le, ← Real.rpow_add hd,
          show (1 / 2 : ℝ) * (5 : ℕ) + -(1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      calc bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x
          ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta) ^ 5 *
              ((3 : ℝ) ^ (1 / 4 : ℝ) * delta ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul h1 h2 (bubble_nonneg hd.le _ _) (by positivity)
        _ = (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * delta ^ 2 := by
            rw [mul_pow, div_pow, ← h3pow, ← hdpow]; ring
    have hmono : ∫ x in ball ξ₂ r₀, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
        ∫ _ in ball ξ₂ r₀, (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * delta ^ 2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        mul_nonneg (pow_nonneg (bubble_nonneg hd.le _ _) 5) (bubble_nonneg hd.le _ _))
        (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
      change ∀ᵐ x ∂volume.restrict (ball ξ₂ r₀), _
      rw [ae_restrict_iff' measurableSet_ball]; exact ae_of_all _ hpt_in
    rw [setIntegral_const, smul_eq_mul, hvol] at hmono
    have hd_sq : delta ^ 2 ≤ delta := by nlinarith
    calc ∫ x in ball ξ₂ r₀, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x
        ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) *
            ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * delta ^ 2) := hmono
      _ ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀) *
            ((3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 5 * delta) := by gcongr
      _ = _ := by ring
  have h_out : ∫ x in (ball ξ₂ r₀)ᶜ, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5) * delta := by
    have hi1 := integrable_bubble_pow_five hd ξ₁
    have hmono1 : ∫ x in (ball ξ₂ r₀)ᶜ, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
        ∫ x in (ball ξ₂ r₀)ᶜ,
          ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta) * bubble delta ξ₁ x ^ 5 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        mul_nonneg (pow_nonneg (bubble_nonneg hd.le _ _) 5) (bubble_nonneg hd.le _ _))
        (hi1.const_mul _).integrableOn ?_
      change ∀ᵐ x ∂volume.restrict (ball ξ₂ r₀)ᶜ, _
      rw [ae_restrict_iff' measurableSet_ball.compl]
      refine ae_of_all _ fun x hx ↦ ?_
      have hx_ge : r₀ ≤ ‖x - ξ₂‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hx
      calc bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x
          ≤ bubble delta ξ₁ x ^ 5 * ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta) :=
            mul_le_mul_of_nonneg_left (hbub_le_r ξ₂ x hx_ge)
              (pow_nonneg (bubble_nonneg hd.le _ _) 5)
        _ = _ := mul_comm _ _
    have hmono2 := setIntegral_le_integral (s := (ball ξ₂ r₀)ᶜ) hi1
      (ae_of_all _ fun _ ↦ pow_nonneg (bubble_nonneg hd.le _ _) 5)
    rw [integral_const_mul] at hmono1
    calc ∫ x in (ball ξ₂ r₀)ᶜ, bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x
        ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta) *
            ∫ x in (ball ξ₂ r₀)ᶜ, bubble delta ξ₁ x ^ 5 := hmono1
      _ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt delta) *
            ∫ x : EuclideanSpace ℝ (Fin 3), bubble delta ξ₁ x ^ 5 := by gcongr
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5) * delta := by
          rw [integral_bubble_pow_five hd ξ₁, ← mul_assoc,
            mul_assoc ((3 : ℝ) ^ (1 / 4 : ℝ) / r₀), Real.mul_self_sqrt hd.le]; ring
  linarith

private lemma abs_sum_offDiag_le (k : ℕ) (a : Fin k → Fin k → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hoff : ∀ j i : Fin k, j ≠ i → |a j i| ≤ B) :
    |(∑ j : Fin k, ∑ i : Fin k, a j i) - ∑ j : Fin k, a j j| ≤ (k : ℝ) ^ 2 * B := by
  have hrew : (∑ j : Fin k, ∑ i : Fin k, a j i) - ∑ j : Fin k, a j j =
      ∑ j : Fin k, ∑ i : Fin k, (if j = i then 0 else a j i) := by
    have hdiag (j : Fin k) : a j j = ∑ i : Fin k, if j = i then a j i else 0 := by
      simp_rw [eq_comm (a := j), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => rhs; arg 2; ext j; rw [hdiag j]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hrew]
  calc |∑ j : Fin k, ∑ i : Fin k, (if j = i then 0 else a j i)|
      ≤ ∑ j : Fin k, ∑ i : Fin k, |if j = i then 0 else a j i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin k, ∑ _i : Fin k, B :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hji
          · simp [hB]
          · exact hoff j i hji
    _ = (k : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform `O(δ_β)` asymptotic expansion for `‖Z_{k,t}‖²` on `t ∈ Icc a b`. -/
theorem norm_sq_ZktD1p0_sub_le {k : ℕ} (_hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → b * deltaBeta β ≤ 1 / 2 →
      ∀ t ∈ Icc a b,
        |‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64)| ≤
          C * deltaBeta β := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨r₀, hr₀, hr₀_eq⟩ : ∃ r₀ > 0, r₀ = Real.sqrt 3 / (k : ℝ) := ⟨_, by positivity, rfl⟩
  obtain ⟨C_off, hC_off_nn, hC_off_bound⟩ : ∃ C_off ≥ 0,
      ∀ {delta : ℝ} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3)}, 0 < delta → delta ≤ 1 / 2 →
        2 * r₀ ≤ ‖ξ₁ - ξ₂‖ →
        ∫ x : EuclideanSpace ℝ (Fin 3), bubble delta ξ₁ x ^ 5 * bubble delta ξ₂ x ≤
          C_off * delta := by
    have hU5 : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 5 :=
      integral_nonneg fun y ↦ pow_nonneg (U_nonneg y) 5
    exact ⟨_, by positivity, fun hd hd2 hsep ↦ integral_bubble_five_mul_bubble_le hd hd2 hr₀ hsep⟩
  refine ⟨(k : ℝ) ^ 2 * (5 / 4 : ℝ) * C_off * b + 1, by positivity,
    fun {β} hβ hbδ t ht ↦ ?_⟩
  have htd_pos : 0 < t * deltaBeta β := mul_pos (ha.trans_le ht.1) (deltaBeta_pos hβ)
  have htd_le : t * deltaBeta β ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le).trans hbδ
  have hdiag : ∀ j : Fin k, ⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β j⟫_ℝ =
      15 * Real.sqrt 3 * Real.pi ^ 2 / 64 := fun j ↦ by
    rw [real_inner_self_eq_norm_sq, Z0tjD1p0_def, norm_Z0BubbleD1p0 htd_pos, norm_sq_Z0_D1p0]
  have hoff : ∀ j i : Fin k, j ≠ i →
      |⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β i⟫_ℝ| ≤ (5 / 4 : ℝ) * C_off * b * deltaBeta β := by
    intro j i hji
    rw [Z0tjD1p0_def, inner_Z0BubbleD1p0 htd_pos]
    have hint_eq : ∫ x : EuclideanSpace ℝ (Fin 3),
        bubble (t * deltaBeta β) (xi k t β j) x ^ 4 *
          Z0Bubble (t * deltaBeta β) (xi k t β j) x * embVal (Z0tjD1p0 k t β i) x =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          Utj k t β j x ^ 4 * Z0tj k t β j x * Z0tj k t β i x :=
      integral_congr_ae ((embVal_Z0BubbleD1p0_ae htd_pos (xi k t β i)).mono fun x hx ↦ by
        dsimp only; rw [Z0tjD1p0_def, hx, ← Utj_def, ← Z0tj_def, ← Z0tj_def])
    rw [hint_eq]
    have hpt : ∀ x, |Utj k t β j x ^ 4 * Z0tj k t β j x * Z0tj k t β i x| ≤
        (1 / 4 : ℝ) * (Utj k t β j x ^ 5 * Utj k t β i x) := fun x ↦ by
      have hb_nn := bubble_nonneg htd_pos.le
      rw [abs_mul, abs_mul, Utj_def, Utj_def, Z0tj_def, Z0tj_def,
        abs_of_nonneg (pow_nonneg (hb_nn _ _) 4)]
      have hz1 := abs_Z0Bubble_le_half_bubble htd_pos.le (xi k t β j) x
      have hz2 := abs_Z0Bubble_le_half_bubble htd_pos.le (xi k t β i) x
      calc bubble (t * deltaBeta β) (xi k t β j) x ^ 4 *
              |Z0Bubble (t * deltaBeta β) (xi k t β j) x| *
              |Z0Bubble (t * deltaBeta β) (xi k t β i) x|
          ≤ bubble (t * deltaBeta β) (xi k t β j) x ^ 4 *
              ((1 / 2 : ℝ) * bubble (t * deltaBeta β) (xi k t β j) x) *
              ((1 / 2 : ℝ) * bubble (t * deltaBeta β) (xi k t β i) x) := by
            have hb4 : 0 ≤ bubble (t * deltaBeta β) (xi k t β j) x ^ 4 :=
              pow_nonneg (hb_nn _ _) 4
            have h12 : 0 ≤ bubble (t * deltaBeta β) (xi k t β j) x ^ 4 *
                ((1 / 2 : ℝ) * bubble (t * deltaBeta β) (xi k t β j) x) :=
              mul_nonneg hb4 (mul_nonneg (by norm_num) (hb_nn _ _))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hz1 hb4) hz2 (abs_nonneg _) h12
        _ = (1 / 4 : ℝ) * (bubble (t * deltaBeta β) (xi k t β j) x ^ 5 *
              bubble (t * deltaBeta β) (xi k t β i) x) := by ring
    have hint_ub : ∫ x, (1 / 4 : ℝ) * (Utj k t β j x ^ 5 * Utj k t β i x) ≤
        (1 / 4 : ℝ) * (C_off * (b * deltaBeta β)) := by
      simp_rw [Utj_def, integral_const_mul]
      have hsep := xi_dist_ge_two_sqrt_three_div (k := k) (t := t) (β := β)
        (by rw [abs_of_pos htd_pos]; exact htd_le) hji
      have hsep' : 2 * r₀ ≤ ‖xi k t β j - xi k t β i‖ := by
        calc 2 * r₀ = 2 * Real.sqrt 3 / (k : ℝ) := by rw [hr₀_eq]; ring
          _ ≤ ‖xi k t β j - xi k t β i‖ := hsep
      have hint_utj := hC_off_bound htd_pos htd_le hsep'
      have hb_t : t * deltaBeta β ≤ b * deltaBeta β :=
        mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le
      calc (1 / 4 : ℝ) * ∫ x, bubble (t * deltaBeta β) (xi k t β j) x ^ 5 *
              bubble (t * deltaBeta β) (xi k t β i) x
          ≤ (1 / 4 : ℝ) * (C_off * (t * deltaBeta β)) := by gcongr
        _ ≤ (1 / 4 : ℝ) * (C_off * (b * deltaBeta β)) := by gcongr
    have hint_int : Integrable
        (fun x ↦ (1 / 4 : ℝ) * (Utj k t β j x ^ 5 * Utj k t β i x)) volume := by
      simp_rw [Utj_def]
      exact (integrable_bubble_five_mul_bubble htd_pos (xi k t β j) (xi k t β i)).const_mul
        (1 / 4 : ℝ)
    have hint_abs : |∫ x, Utj k t β j x ^ 4 * Z0tj k t β j x * Z0tj k t β i x| ≤
        ∫ x, (1 / 4 : ℝ) * (Utj k t β j x ^ 5 * Utj k t β i x) :=
      abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_int (ae_of_all _ hpt))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith
  have hnorm_eq : ‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) =
      (∑ j : Fin k, ∑ i : Fin k, ⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β i⟫_ℝ) -
        ∑ j : Fin k, ⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ZktD1p0_def, sum_inner]
    simp_rw [inner_sum, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnorm_eq]
  have hB_nn : 0 ≤ (5 / 4 : ℝ) * C_off * b * deltaBeta β :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_off_nn) hb.le) (deltaBeta_pos hβ).le
  calc |(∑ j : Fin k, ∑ i : Fin k, ⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β i⟫_ℝ) -
          ∑ j : Fin k, ⟪Z0tjD1p0 k t β j, Z0tjD1p0 k t β j⟫_ℝ|
      ≤ (k : ℝ) ^ 2 * ((5 / 4 : ℝ) * C_off * b * deltaBeta β) :=
        abs_sum_offDiag_le k _ _ hB_nn hoff
    _ ≤ ((k : ℝ) ^ 2 * (5 / 4 : ℝ) * C_off * b + 1) * deltaBeta β := by
        linarith [deltaBeta_pos hβ]

private lemma kelvinD1p0Equiv_d1p0Comp (hn : 2 < 3)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (u : DotH1) :
    Sobolev.kelvinD1p0Equiv 3 hn (Sobolev.d1p0CompLinearIsometryEquiv T u) =
      Sobolev.d1p0CompLinearIsometryEquiv T (Sobolev.kelvinD1p0Equiv 3 hn u) := by
  apply eq_of_embVal_ae_eq
  have h1 : embVal (Sobolev.kelvinD1p0Equiv 3 hn
      (Sobolev.d1p0CompLinearIsometryEquiv T u)) =ᵐ[volume]
      kelvinTransform (embVal (Sobolev.d1p0CompLinearIsometryEquiv T u)) := by
    simpa only [embVal_def, emb6_def] using Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae
      3 hn inv_sobolevConjugate_three _
  have h3 : embVal (Sobolev.d1p0CompLinearIsometryEquiv T
      (Sobolev.kelvinD1p0Equiv 3 hn u)) =ᵐ[volume]
      fun x ↦ embVal (Sobolev.kelvinD1p0Equiv 3 hn u) (T x) :=
    embVal_d1p0Comp_ae T _
  have h4 : embVal (Sobolev.kelvinD1p0Equiv 3 hn u) =ᵐ[volume]
      kelvinTransform (embVal u) := by
    simpa only [embVal_def, emb6_def] using Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae
      3 hn inv_sobolevConjugate_three u
  filter_upwards [h1,
    Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_d1p0Comp_ae T u) (μ := volume),
    h3, T.measurePreserving.quasiMeasurePreserving.ae_eq_comp h4] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx4
  rw [hx1, hx2, hx3, hx4, ← Function.comp_def (embVal u) T,
    kelvinTransform_comp_linearIsometryEquiv]; rfl

private lemma d1p0Comp_half_add_eq (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {z w : DotH1} (hz : Sobolev.d1p0CompLinearIsometryEquiv T z = z)
    (hw : Sobolev.d1p0CompLinearIsometryEquiv T w = w) :
    Sobolev.d1p0CompLinearIsometryEquiv T ((1 / 2 : ℝ) • (z + w)) = (1 / 2 : ℝ) • (z + w) := by
  let L := Sobolev.d1p0CompLinearIsometryEquiv T
  change L ((1 / 2 : ℝ) • (z + w)) = (1 / 2 : ℝ) • (z + w)
  rw [lie_map_half_smul L, lie_map_add L, hz, hw]

private lemma starProjection_Xk_of_symm (k : ℕ) (z : DotH1)
    (h1 : Sobolev.d1p0CompLinearIsometryEquiv reflX2 z = z)
    (h2 : Sobolev.d1p0CompLinearIsometryEquiv reflX3 z = z)
    (h3 : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k)) z = z)
    (K : DotH1 ≃ₗᵢ[ℝ] DotH1) (hK_eq : K = Sobolev.kelvinD1p0Equiv 3 (by omega))
    (hK_inv : ∀ u, K (K u) = u)
    (hK_comm : ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      K (Sobolev.d1p0CompLinearIsometryEquiv T z) =
        Sobolev.d1p0CompLinearIsometryEquiv T (K z)) :
    (Xk k).starProjection z = (1 / 2 : ℝ) • (z + K z) := by
  have hKz : ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      Sobolev.d1p0CompLinearIsometryEquiv T z = z →
      Sobolev.d1p0CompLinearIsometryEquiv T (K z) = K z := fun T hT ↦ by
    rw [← hK_comm, hT]
  let K₀ := Sobolev.kelvinD1p0Equiv 3 (by omega)
  have h4 : K₀ ((1 / 2 : ℝ) • (z + K z)) = (1 / 2 : ℝ) • (z + K z) := by
    cases hK_eq; rw [lie_map_half_smul K₀, lie_map_add K₀, hK_inv z, add_comm]
  have hp_mem : (1 / 2 : ℝ) • (z + K z) ∈ Xk k :=
    mem_Xk_iff.mpr ⟨d1p0Comp_half_add_eq _ h1 (hKz _ h1), d1p0Comp_half_add_eq _ h2 (hKz _ h2),
      d1p0Comp_half_add_eq _ h3 (hKz _ h3), h4⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw ↦ ?_
  have hKw : K w = w := by cases hK_eq; exact (mem_Xk_iff.mp hw).2.2.2
  have hsub : z - (1 / 2 : ℝ) • (z + K z) = (1 / 2 : ℝ) • (z - K z) := by
    rw [smul_add, smul_sub]; module
  have hKzw : ⟪K z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
    calc ⟪K z, w⟫_ℝ = ⟪K z, K w⟫_ℝ := by rw [hKw]
      _ = ⟪z, w⟫_ℝ := K.inner_map_map z w
  rw [hsub, real_inner_smul_left, inner_sub_left, hKzw, sub_self, mul_zero]

/-- Exact formula for the orthogonal projection of `Z_{k,t}` onto `X_k`:
`P_{X_k}(Z_{k,t}) = (1 / 2) • (Z_{k,t} + K[Z_{k,t}])`. -/
theorem starProjection_Xk_ZktD1p0_eq (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    (Xk k).starProjection (ZktD1p0 k t β) =
      (1 / 2 : ℝ) • (ZktD1p0 k t β + Sobolev.kelvinD1p0Equiv 3 (by omega) (ZktD1p0 k t β)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ZktD1p0_def]
  have : NeZero k := ⟨hk.ne'⟩
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hZ0_isom (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
      Z0tj k t β j (T x) = Z0Bubble (t * deltaBeta β) (T.symm (xi k t β j)) x := by
    rw [Z0tj_def, Z0Bubble_eq_sqrt_div htd, Z0Bubble_eq_sqrt_div htd,
      show ‖T x - xi k t β j‖ = ‖x - T.symm (xi k t β j)‖ by
        rw [← T.norm_map (x - T.symm (xi k t β j)), T.map_sub, T.apply_symm_apply]]
  obtain ⟨h1, h2, h3⟩ := poly_sum_d1p0Comp_symm k (ZktD1p0 k t β) (Z0tj k t β)
    ((embVal_ZktD1p0_ae (k := k) ht hβ).mono fun x hx ↦ hx.trans (Zkt_def k t β x))
    (fun j y ↦ by rw [hZ0_isom, reflX2_symm, reflX2_xi, Z0tj_def])
    (fun j y ↦ by rw [hZ0_isom, reflX3_symm, reflX3_xi, Z0tj_def])
    (fun j y ↦ by rw [hZ0_isom, rot_symm, rot_neg_two_pi_div_xi, Z0tj_def])
  exact starProjection_Xk_of_symm k (ZktD1p0 k t β) h1 h2 h3
    (Sobolev.kelvinD1p0Equiv 3 (by omega)) rfl
    (Sobolev.kelvinD1p0Equiv_involutive 3 (by omega))
    (fun T ↦ kelvinD1p0Equiv_d1p0Comp (by omega) T _)

private lemma inner_kelvin_Z0Bubble_sub {delta : ℝ} (hd : 0 < delta)
    {xi : EuclideanSpace ℝ (Fin 3)} (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) (w : DotH1) :
    ⟪Sobolev.kelvinD1p0Equiv 3 (by omega) (Z0BubbleD1p0 delta xi) -
        Z0BubbleD1p0 delta xi, w⟫_ℝ =
      5 * ∫ x : EuclideanSpace ℝ (Fin 3),
        bubble delta xi x ^ 4 *
          (kelvinTransform (Z0Bubble delta xi) x - Z0Bubble delta xi x) * embVal w x := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ bubble delta xi x ^ 4 * Z0Bubble delta xi x
  have hg_mem : MemLp g (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six (memLp_bubble hd xi) (memLp_bubble hd xi)
      (memLp_bubble hd xi) (memLp_bubble hd xi) (memLp_Z0Bubble hd xi)).ae_eq
      (ae_of_all _ fun _ ↦ by simp only [g]; ring)
  have hKw_ae := embVal_kelvin_ae w
  have hi1' : Integrable (fun x ↦ g x * kelvinTransform (embVal w) x) volume :=
    (integrable_mul_embVal hg_mem (Sobolev.kelvinD1p0Equiv 3 (by omega) w)).congr
      (hKw_ae.mono fun x hx ↦ congrArg (g x * ·) hx)
  have hiK : Integrable (fun y ↦ Sobolev.kelvinDualTransform g y * embVal w y) volume :=
    (Sobolev.integrable_mul_kelvinTransform_iff g (embVal w)).mp hi1'
  have hne0 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), y ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
  rw [inner_sub_left, Sobolev.inner_kelvinD1p0Equiv_left 3 (by omega) (Z0BubbleD1p0 delta xi) w,
    inner_Z0BubbleD1p0 hd xi, inner_Z0BubbleD1p0 hd xi,
    integral_congr_ae (hKw_ae.mono fun x hx ↦ congrArg (g x * ·) hx),
    Sobolev.integral_mul_kelvinTransform, ← mul_sub,
    ← integral_sub hiK (integrable_mul_embVal hg_mem w)]
  refine congrArg (5 * ·) (integral_congr_ae (hne0.mono fun y hy0 ↦ ?_))
  have hgK : Sobolev.kelvinDualTransform g y =
      bubble delta xi y ^ 4 * kelvinTransform (Z0Bubble delta xi) y := by
    rw [kelvinDualTransform_three_of_ne_zero hy0]
    dsimp only [g]
    rw [show (‖y‖⁻¹) ^ 5 * (bubble delta xi (inversion 0 1 y) ^ 4 *
          Z0Bubble delta xi (inversion 0 1 y)) =
        kelvinTransform (bubble delta xi) y ^ 4 * kelvinTransform (Z0Bubble delta xi) y by
        rw [kelvinTransform_three_of_ne_zero hy0 (bubble delta xi),
          kelvinTransform_three_of_ne_zero hy0 (Z0Bubble delta xi)]; ring,
      kelvinTransform_bubble_eq hd hnorm hy0]
  dsimp only; rw [hgK]; dsimp only [g]; ring

private lemma norm_kelvin_Z0BubbleD1p0_sub_le {delta : ℝ} (hd : 0 < delta)
    {xi : EuclideanSpace ℝ (Fin 3)} (hnorm : delta ^ 2 + ‖xi‖ ^ 2 = 1) :
    ‖Sobolev.kelvinD1p0Equiv 3 (by omega) (Z0BubbleD1p0 delta xi) - Z0BubbleD1p0 delta xi‖ ≤
      Real.sqrt (15 * Real.sqrt 3 * Real.pi ^ 2) * delta := by
  let v : DotH1 :=
    Sobolev.kelvinD1p0Equiv 3 (by omega) (Z0BubbleD1p0 delta xi) - Z0BubbleD1p0 delta xi
  have hv_ae : embVal v =ᵐ[volume]
      fun y ↦ kelvinTransform (Z0Bubble delta xi) y - Z0Bubble delta xi y := by
    filter_upwards [embVal_sub_ae _ _, embVal_kelvin_ae (Z0BubbleD1p0 delta xi),
      Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_Z0BubbleD1p0_ae hd xi) (μ := volume),
      embVal_Z0BubbleD1p0_ae hd xi] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, hy3, hy4]
  have hnorm_sq : ‖v‖ ^ 2 = 5 * ∫ x : EuclideanSpace ℝ (Fin 3),
      bubble delta xi x ^ 4 *
        (kelvinTransform (Z0Bubble delta xi) x - Z0Bubble delta xi x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_kelvin_Z0Bubble_sub hd hnorm v]
    exact congrArg (5 * ·) (integral_congr_ae (hv_ae.mono fun x hx ↦ by
      dsimp only; rw [hx, sq, mul_assoc]))
  have hne0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
  have hpt_eq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      5 * (bubble delta xi x ^ 4 *
        (kelvinTransform (Z0Bubble delta xi) x - Z0Bubble delta xi x) ^ 2) =
      15 * Real.sqrt 3 * delta ^ 7 * (1 - ‖x‖ ^ 2) ^ 2 / (delta ^ 2 + ‖x - xi‖ ^ 2) ^ 5 := by
    refine hne0.mono fun x hx0 ↦ ?_
    have hden : 0 < delta ^ 2 + ‖x - xi‖ ^ 2 := by positivity
    rw [bubble_eq_sqrt_div hd, kelvinTransform_Z0Bubble_sub hd hnorm hx0, mul_pow, mul_pow, div_pow,
      mul_pow, mul_pow, rpow_quart_four, rpow_quart_sq, rpow_neg_half_four hden,
      rpow_three_halves_sq hden,
      show Real.sqrt delta ^ 4 = delta ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hd.le],
      show (delta ^ (5 / 2 : ℝ)) ^ 2 = delta ^ 5 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.le,
          show (5 / 2 : ℝ) * (2 : ℕ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    field_simp [hden.ne']; ring
  have hch_lhs : ∫ x : EuclideanSpace ℝ (Fin 3),
      15 * Real.sqrt 3 * delta ^ 7 * (1 - ‖x‖ ^ 2) ^ 2 / (delta ^ 2 + ‖x - xi‖ ^ 2) ^ 5 =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        15 * Real.sqrt 3 * delta ^ 7 * (1 - ‖xi + delta • (delta⁻¹ • (x - xi))‖ ^ 2) ^ 2 /
          (delta ^ 2 + ‖(xi + delta • (delta⁻¹ • (x - xi))) - xi‖ ^ 2) ^ 5 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_inv_smul₀ hd.ne', add_sub_cancel])
  change ‖v‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hnorm_sq, ← integral_const_mul,
    integral_congr_ae hpt_eq, hch_lhs,
    TauCeti.integral_comp_inv_smul_sub hd xi (fun z ↦ 15 * Real.sqrt 3 * delta ^ 7 *
      (1 - ‖xi + delta • z‖ ^ 2) ^ 2 / (delta ^ 2 + ‖(xi + delta • z) - xi‖ ^ 2) ^ 5),
    Real.rpow_natCast]
  have hδ1 : delta ≤ 1 := (sq_le_sq₀ hd.le zero_le_one).mp (by linarith [sq_nonneg ‖xi‖])
  have hξ1 : ‖xi‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith [sq_nonneg delta])
  have hcov_pt : ∀ y : EuclideanSpace ℝ (Fin 3),
      delta ^ 3 * (15 * Real.sqrt 3 * delta ^ 7 * (1 - ‖xi + delta • y‖ ^ 2) ^ 2 /
        (delta ^ 2 + ‖(xi + delta • y) - xi‖ ^ 2) ^ 5) ≤
      (60 * Real.sqrt 3 * delta ^ 2) * (1 + ‖y‖ ^ 2) ^ (-3 : ℝ) := fun y ↦ by
    have hnorm_d : delta ^ 2 + ‖(xi + delta • y) - xi‖ ^ 2 = delta ^ 2 * (1 + ‖y‖ ^ 2) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow]; ring
    have h1y : |1 - ‖xi + delta • y‖ ^ 2| ≤ 2 * delta * (1 + ‖y‖ ^ 2) := by
      have hsq : 1 - ‖xi + delta • y‖ ^ 2 = delta ^ 2 * (1 - ‖y‖ ^ 2) - 2 * delta * ⟪xi, y⟫_ℝ := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hd, real_inner_smul_right]
        linear_combination -hnorm
      rw [hsq]
      calc |delta ^ 2 * (1 - ‖y‖ ^ 2) - 2 * delta * ⟪xi, y⟫_ℝ|
          ≤ |delta ^ 2 * (1 - ‖y‖ ^ 2)| + |2 * delta * ⟪xi, y⟫_ℝ| := abs_sub _ _
        _ ≤ delta * (1 + ‖y‖ ^ 2) + 2 * delta * ‖y‖ := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg delta), abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd]
            have hcs : |⟪xi, y⟫_ℝ| ≤ ‖y‖ :=
              (abs_real_inner_le_norm xi y).trans (mul_le_of_le_one_left (norm_nonneg y) hξ1)
            have hd2 : delta ^ 2 ≤ delta := by nlinarith
            have h1yn : |1 - ‖y‖ ^ 2| ≤ 1 + ‖y‖ ^ 2 :=
              abs_le.mpr ⟨by linarith [sq_nonneg ‖y‖], by linarith [sq_nonneg ‖y‖]⟩
            gcongr
        _ ≤ 2 * delta * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have hsq_num : (1 - ‖xi + delta • y‖ ^ 2) ^ 2 ≤ 4 * delta ^ 2 * (1 + ‖y‖ ^ 2) ^ 2 := by
      calc (1 - ‖xi + delta • y‖ ^ 2) ^ 2 = |1 - ‖xi + delta • y‖ ^ 2| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * delta * (1 + ‖y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1y 2
        _ = 4 * delta ^ 2 * (1 + ‖y‖ ^ 2) ^ 2 := by ring
    have hb : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [hnorm_d, mul_pow, show (delta ^ 2) ^ 5 = delta ^ 10 by ring,
      show (1 + ‖y‖ ^ 2) ^ (-3 : ℝ) = ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ by
        simpa only [Nat.cast_ofNat] using rpow_neg_natCast hb 3]
    calc delta ^ 3 * (15 * Real.sqrt 3 * delta ^ 7 * (1 - ‖xi + delta • y‖ ^ 2) ^ 2 /
          (delta ^ 10 * (1 + ‖y‖ ^ 2) ^ 5))
        ≤ delta ^ 3 * (15 * Real.sqrt 3 * delta ^ 7 * (4 * delta ^ 2 * (1 + ‖y‖ ^ 2) ^ 2) /
            (delta ^ 10 * (1 + ‖y‖ ^ 2) ^ 5)) := by gcongr
      _ = 60 * Real.sqrt 3 * delta ^ 2 * ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by
          field_simp [hd.ne', hb.ne']; ring
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    ((integrable_one_add_norm_sq_neg (τ := 3) (by norm_num)).const_mul _)
    (ae_of_all _ hcov_pt)
  rw [integral_const_mul, integral_const_mul, integral_one_add_norm_sq_neg_three] at hmono
  refine hmono.trans_eq ?_; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Uniform `O(δ_β)` bound on `‖P_{X_k}(Z_{k,t}) - Z_{k,t}‖` for `t ∈ Icc a b`. -/
theorem norm_starProjection_Xk_ZktD1p0_sub_le {k : ℕ} (_hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → b * deltaBeta β ≤ 1 / 2 →
      ∀ t ∈ Icc a b,
        ‖(Xk k).starProjection (ZktD1p0 k t β) - ZktD1p0 k t β‖ ≤ C * deltaBeta β := by
  have hb : 0 < b := ha.trans_le hab
  let C₀ := Real.sqrt (15 * Real.sqrt 3 * Real.pi ^ 2)
  refine ⟨(k : ℝ) * b * C₀ / 2 + 1, by positivity, fun {β} hβ hbδ t ht ↦ ?_⟩
  have htpos : 0 < t := ha.trans_le ht.1
  have htd_pos : 0 < t * deltaBeta β := mul_pos htpos (deltaBeta_pos hβ)
  have htd_le : t * deltaBeta β ≤ 1 :=
    ((mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le).trans hbδ).trans (by norm_num)
  have hsq : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ htd_pos.le htd_le 2; linarith [mul_pow t (deltaBeta β) 2]
  have hnorm_j (j : Fin k) : (t * deltaBeta β) ^ 2 + ‖xi k t β j‖ ^ 2 = 1 := by
    rw [norm_sq_xi hsq j, mul_pow]; ring
  rw [starProjection_Xk_ZktD1p0_eq k htpos hβ]
  have halg : ∀ u w : DotH1, (1 / 2 : ℝ) • (u + w) - u = (1 / 2 : ℝ) • (w - u) := fun u w ↦ by
    rw [smul_add, smul_sub]; module
  rw [halg, norm_smul, Real.norm_of_nonneg (by norm_num), ZktD1p0_def, lie_map_sum,
    ← Finset.sum_sub_distrib]
  have hsum_le : ‖∑ j : Fin k, (Sobolev.kelvinD1p0Equiv 3 (by omega) (Z0tjD1p0 k t β j) -
      Z0tjD1p0 k t β j)‖ ≤ ∑ _j : Fin k, C₀ * (t * deltaBeta β) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [Z0tjD1p0_def]; exact norm_kelvin_Z0BubbleD1p0_sub_le htd_pos (hnorm_j j))
  have ht_le : t ≤ b := ht.2
  have h1 : (k : ℝ) * t * C₀ / 2 ≤ (k : ℝ) * b * C₀ / 2 := by gcongr
  have hd_pos : 0 < deltaBeta β := deltaBeta_pos hβ
  calc (1 / 2 : ℝ) * ‖∑ j : Fin k, (Sobolev.kelvinD1p0Equiv 3 (by omega) (Z0tjD1p0 k t β j) -
        Z0tjD1p0 k t β j)‖
      ≤ (1 / 2 : ℝ) * ∑ _j : Fin k, C₀ * (t * deltaBeta β) := by gcongr
    _ = (k : ℝ) * t * C₀ / 2 * deltaBeta β := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ((k : ℝ) * b * C₀ / 2 + 1) * deltaBeta β := by nlinarith

/-- Uniform lower bound `‖P_{X_k}(Z_{k,t})‖² ≥ k * 15 √3 π² / 128` for `β ≤ βstar` and
`t ∈ Icc a b`. -/
theorem norm_sq_starProjection_Xk_ZktD1p0_ge {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ βstar < -Real.sqrt 2, ∀ {β : ℝ}, β ≤ βstar → ∀ t ∈ Icc a b,
      (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2 / 128 ≤
        ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C₁, hC₁, hZ⟩ := norm_sq_ZktD1p0_sub_le hk ha hab
  obtain ⟨C₂, hC₂, hP⟩ := norm_starProjection_Xk_ZktD1p0_sub_le hk ha hab
  let M : ℝ := (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2
  let ε₀ : ℝ := min (1 / (2 * b)) (min (M / (256 * C₁)) (Real.sqrt (M / (256 * C₂ ^ 2))))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) ε₀ hε₀)
  refine ⟨min B (-Real.sqrt 2 - 1), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    fun {β} hβ t ht ↦ ?_⟩
  have hβ2 : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ.trans (min_le_right _ _)) (by linarith)
  have hδ_lt : deltaBeta β < ε₀ := by
    have := hB β (hβ.trans (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ2)] at this
  have hbδ : b * deltaBeta β ≤ 1 / 2 := by
    calc b * deltaBeta β ≤ b * (1 / (2 * b)) :=
          mul_le_mul_of_nonneg_left (hδ_lt.le.trans (min_le_left _ _)) hb.le
      _ = 1 / 2 := by field_simp [hb.ne']
  have hC₁_le : C₁ * deltaBeta β ≤ M / 256 := by
    calc C₁ * deltaBeta β ≤ C₁ * (M / (256 * C₁)) :=
          mul_le_mul_of_nonneg_left (hδ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
            hC₁.le
      _ = M / 256 := by field_simp [hC₁.ne']
  have hC₂_le : (C₂ * deltaBeta β) ^ 2 ≤ M / 256 := by
    have hsq := pow_le_pow_left₀ (deltaBeta_pos hβ2).le
      (hδ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    calc (C₂ * deltaBeta β) ^ 2 = C₂ ^ 2 * deltaBeta β ^ 2 := by ring
      _ ≤ C₂ ^ 2 * (M / (256 * C₂ ^ 2)) := by gcongr
      _ = M / 256 := by field_simp [hC₂.ne']
  have hZ_ge : M / 64 - C₁ * deltaBeta β ≤ ‖ZktD1p0 k t β‖ ^ 2 := by
    have h := abs_le.mp (hZ hβ2 hbδ t ht); dsimp only [M]; linarith [h.1]
  have hP_le : ‖(Xk k).starProjection (ZktD1p0 k t β) - ZktD1p0 k t β‖ ^ 2 ≤
      (C₂ * deltaBeta β) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hP hβ2 hbδ t ht) 2
  have hpyth : ‖ZktD1p0 k t β‖ ^ 2 =
      ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 +
        ‖(Xk k).starProjection (ZktD1p0 k t β) - ZktD1p0 k t β‖ ^ 2 := by
    set p := (Xk k).starProjection (ZktD1p0 k t β)
    have horth := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β) p
      (Submodule.starProjection_apply_mem (Xk k) _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at horth
    have hsub := norm_sub_sq_real (ZktD1p0 k t β) p
    have hneg : ZktD1p0 k t β - p = -(p - ZktD1p0 k t β) := by abel
    rw [hneg, norm_neg, real_inner_comm] at hsub
    linarith
  have hM_def : M = (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2 := rfl
  rw [← hM_def]; linarith

end Papers.arxiv_2411_07951
