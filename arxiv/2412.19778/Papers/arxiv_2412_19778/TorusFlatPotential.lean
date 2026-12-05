module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Flat Kähler Potential on the Fermat Complex Torus

Formalization of the incomplete-Beta local Kähler potential on the Fermat complex torus
`Z₁³ + Z₂³ + Z₃³ = 0` from Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations to
Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v1`,
`body.tex` §5, `\label{prop:flat_kahler_torus}`):

## Source correspondence (`arXiv:2412.19778v1`)

- Section 5, Proposition 5.1 (`\label{prop:flat_kahler_torus}`, `body.tex:498-509`).

## Formalization notes

In `body.tex:506`, the local flat Kähler potential on the Fermat complex torus omits the
`1 / 9 = |-1 / 3|²` Jacobian prefactor arising from differentiating `Beta(-x³; 1/3, 1/3)`;
`torusFlatPotential` includes `1 / 9`, and `flat_kahler_torus_unscaled_wirtDel` exhibits the
factor-of-9 scaling of the unscaled expression.

## Main declarations

- `wirtDel_wirtDelBar_normSq_of_hasDerivAt`, `wirtDelBar_wirtDel_normSq_of_hasDerivAt`:
  Wirtinger Laplacian of `‖F(z)‖²` for holomorphic `F`.
- `torusIncompleteBeta`, `hasDerivAt_torusIncompleteBeta`: analytic continuation and complex
  differentiability of `Beta(w; 1/3, 1/3)` on `{w : ℂ | 0 < w.re ∧ w.re < 1}`.
- `torusHolomorphicTopForm`, `torusFlatPotential`, `flat_kahler_torus_potential`,
  `flat_kahler_torus_unscaled_wirtDel`: verification that `K_♭(x) = (1 / 9) ‖Beta(-x³; 1/3, 1/3)‖²`
  satisfies `∂_x ∂_{x̄} K_♭ = ‖Ω(x)‖²` on `Metric.ball (-2^{-1/3}) (1 / 8)`, while the unscaled
  formula `‖Beta(-x³; 1/3, 1/3)‖²` yields `9 ‖Ω(x)‖²`.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Interval Manifold Matrix Topology

namespace Papers.arxiv_2412_19778


section FlatKahlerTorus

private lemma hasFDerivAt_comp_proj0_real {g : ℂ → ℂ} {w : Fin 1 → ℂ}
    (hg : DifferentiableAt ℂ g (w 0)) :
    HasFDerivAt (fun u : Fin 1 → ℂ ↦ g (u 0))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv g (w 0))).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) w :=
  (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp w
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt

private lemma hasFDerivAt_conj_comp_proj0_real {g : ℂ → ℂ} {w : Fin 1 → ℂ}
    (hg : DifferentiableAt ℂ g (w 0)) :
    HasFDerivAt (fun u : Fin 1 → ℂ ↦ starRingEnd ℂ (g (u 0)))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ (deriv g (w 0))).restrictScalars ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0))) w :=
  Complex.conjCLE.hasFDerivAt.comp w (hasFDerivAt_comp_proj0_real hg)

private lemma wirtDel_comp_zero {g : ℂ → ℂ} {w : Fin 1 → ℂ} (hg : DifferentiableAt ℂ g (w 0)) :
    TauCeti.wirtDel (fun u : Fin 1 → ℂ ↦ g (u 0)) w 0 = deriv g (w 0) := by
  rw [TauCeti.wirtDel_def, (hasFDerivAt_comp_proj0_real hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, ↓reduceIte, smul_eq_mul, one_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma wirtDelBar_comp_zero {g : ℂ → ℂ} {w : Fin 1 → ℂ} (hg : DifferentiableAt ℂ g (w 0)) :
    TauCeti.wirtDelBar (fun u : Fin 1 → ℂ ↦ g (u 0)) w 0 = 0 := by
  rw [TauCeti.wirtDelBar_def, (hasFDerivAt_comp_proj0_real hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, ↓reduceIte, smul_eq_mul, one_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma wirtDel_conj_comp_zero {g : ℂ → ℂ} {w : Fin 1 → ℂ}
    (hg : DifferentiableAt ℂ g (w 0)) :
    TauCeti.wirtDel (fun u : Fin 1 → ℂ ↦ starRingEnd ℂ (g (u 0))) w 0 = 0 := by
  rw [TauCeti.wirtDel_def, (hasFDerivAt_conj_comp_proj0_real hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, ↓reduceIte,
    smul_eq_mul, one_mul, map_mul, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma wirtDelBar_conj_comp_zero {g : ℂ → ℂ} {w : Fin 1 → ℂ}
    (hg : DifferentiableAt ℂ g (w 0)) :
    TauCeti.wirtDelBar (fun u : Fin 1 → ℂ ↦ starRingEnd ℂ (g (u 0))) w 0 =
      starRingEnd ℂ (deriv g (w 0)) := by
  rw [TauCeti.wirtDelBar_def, (hasFDerivAt_conj_comp_proj0_real hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, ↓reduceIte,
    smul_eq_mul, one_mul, map_mul, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- For a function `F : ℂ → ℂ` holomorphic on a neighborhood of `x` with `HasDerivAt F Ω_val x`,
the mixed Wirtinger derivative `∂_x ∂_{x̄} ‖F(x)‖²` equals `‖Ω_val‖²`. -/
theorem wirtDel_wirtDelBar_normSq_of_hasDerivAt {F : ℂ → ℂ} {Ω_val x : ℂ}
    (hF : ∀ᶠ z in nhds x, DifferentiableAt ℂ F z) (hderiv : HasDerivAt F Ω_val x) :
    TauCeti.wirtDel (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (‖F (u 0)‖ ^ 2 : ℂ)) w 0)
        (fun _ ↦ x) 0 =
      (‖Ω_val‖ ^ 2 : ℂ) := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hF
  have hdF_at : DifferentiableAt ℂ (deriv F) x :=
    (DifferentiableOn.deriv (fun z hz ↦ (hU_sub z hz).differentiableWithinAt)
      hU_open x hxU).differentiableAt (hU_open.mem_nhds hxU)
  have hF_at : DifferentiableAt ℂ F x := hU_sub x hxU
  have hev :
      (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (‖F (u 0)‖ ^ 2 : ℂ)) w 0) =ᶠ[
        nhds (fun _ : Fin 1 ↦ x)]
        fun w : Fin 1 → ℂ ↦ F (w 0) * starRingEnd ℂ (deriv F (w 0)) := by
    have hmem : {w : Fin 1 → ℂ | w 0 ∈ U} ∈ nhds (fun _ : Fin 1 ↦ x) :=
      ContinuousAt.preimage_mem_nhds (continuous_apply 0).continuousAt (hU_open.mem_nhds hxU)
    filter_upwards [hmem] with w hw
    have hwF : DifferentiableAt ℂ F (w 0) := hU_sub (w 0) hw
    have heq : (fun u : Fin 1 → ℂ ↦ (‖F (u 0)‖ ^ 2 : ℂ)) =
        fun u ↦ F (u 0) * starRingEnd ℂ (F (u 0)) := by
      ext u; rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [heq, TauCeti.wirtDelBar_mul (hasFDerivAt_comp_proj0_real hwF).differentiableAt
      (hasFDerivAt_conj_comp_proj0_real hwF).differentiableAt 0,
      wirtDelBar_comp_zero hwF, wirtDelBar_conj_comp_zero hwF, zero_mul, zero_add]
  rw [TauCeti.wirtDel_congr_of_eventuallyEq hev 0,
    TauCeti.wirtDel_mul (hasFDerivAt_comp_proj0_real hF_at).differentiableAt
      (hasFDerivAt_conj_comp_proj0_real hdF_at).differentiableAt 0,
    wirtDel_comp_zero hF_at, wirtDel_conj_comp_zero hdF_at, mul_zero, add_zero, hderiv.deriv,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Commuted Wirtinger derivative identity `∂_{x̄} ∂_x ‖F(x)‖² = ‖Ω_val‖²` for `F` holomorphic
on a neighborhood of `x` with `HasDerivAt F Ω_val x`. -/
theorem wirtDelBar_wirtDel_normSq_of_hasDerivAt {F : ℂ → ℂ} {Ω_val x : ℂ}
    (hF : ∀ᶠ z in nhds x, DifferentiableAt ℂ F z) (hderiv : HasDerivAt F Ω_val x) :
    TauCeti.wirtDelBar (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDel (fun u ↦ (‖F (u 0)‖ ^ 2 : ℂ)) w 0)
        (fun _ ↦ x) 0 =
      (‖Ω_val‖ ^ 2 : ℂ) := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hF
  have hdF_at : DifferentiableAt ℂ (deriv F) x :=
    (DifferentiableOn.deriv (fun z hz ↦ (hU_sub z hz).differentiableWithinAt)
      hU_open x hxU).differentiableAt (hU_open.mem_nhds hxU)
  have hF_at : DifferentiableAt ℂ F x := hU_sub x hxU
  have hev :
      (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDel (fun u ↦ (‖F (u 0)‖ ^ 2 : ℂ)) w 0) =ᶠ[
        nhds (fun _ : Fin 1 ↦ x)]
        fun w : Fin 1 → ℂ ↦ deriv F (w 0) * starRingEnd ℂ (F (w 0)) := by
    have hmem : {w : Fin 1 → ℂ | w 0 ∈ U} ∈ nhds (fun _ : Fin 1 ↦ x) :=
      ContinuousAt.preimage_mem_nhds (continuous_apply 0).continuousAt (hU_open.mem_nhds hxU)
    filter_upwards [hmem] with w hw
    have hwF : DifferentiableAt ℂ F (w 0) := hU_sub (w 0) hw
    have heq : (fun u : Fin 1 → ℂ ↦ (‖F (u 0)‖ ^ 2 : ℂ)) =
        fun u ↦ F (u 0) * starRingEnd ℂ (F (u 0)) := by
      ext u; rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [heq, TauCeti.wirtDel_mul (hasFDerivAt_comp_proj0_real hwF).differentiableAt
      (hasFDerivAt_conj_comp_proj0_real hwF).differentiableAt 0,
      wirtDel_comp_zero hwF, wirtDel_conj_comp_zero hwF, mul_zero, add_zero]
  rw [TauCeti.wirtDelBar_congr_of_eventuallyEq hev 0,
    TauCeti.wirtDelBar_mul (hasFDerivAt_comp_proj0_real hdF_at).differentiableAt
      (hasFDerivAt_conj_comp_proj0_real hF_at).differentiableAt 0,
    wirtDelBar_comp_zero hdF_at, wirtDelBar_conj_comp_zero hF_at, zero_mul, zero_add, hderiv.deriv,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Line-segment parametrization of the incomplete Beta integral
`Beta(w; 1/3, 1/3) = ∫_0^w ζ^{-2/3} (1 - ζ)^{-2/3} dζ`:
`∫_0^1 w (t w)^{-2/3} (1 - t w)^{-2/3} dt`. -/
def torusIncompleteBeta (w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, w * ((t : ℂ) * w) ^ (-(2 / 3 : ℂ)) * (1 - (t : ℂ) * w) ^ (-(2 / 3 : ℂ))

/-- Definitional unfolding of `torusIncompleteBeta`. -/
theorem torusIncompleteBeta_def (w : ℂ) :
    torusIncompleteBeta w =
      ∫ t in (0 : ℝ)..1,
        w * ((t : ℂ) * w) ^ (-(2 / 3 : ℂ)) * (1 - (t : ℂ) * w) ^ (-(2 / 3 : ℂ)) := rfl

private lemma hasDerivAt_cpow_const_of_slit {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {f : 𝕜 → ℂ} {f' : ℂ} {t : 𝕜} {c : ℂ}
    (hf : HasDerivAt f f' t) (h0 : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun x ↦ f x ^ c) (c * f t ^ (c - 1) * f') t :=
  (Complex.hasStrictDerivAt_cpow_const h0).hasDerivAt.comp t hf

private lemma aestronglyMeasurable_uIoc_of_continuousOn_Ioo {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioo 0 1)) :
    AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hf.aestronglyMeasurable measurableSet_Ioo

/-- Complex differentiability of `torusIncompleteBeta` on the vertical strip
`{w : ℂ | 0 < w.re ∧ w.re < 1}`: `(d/dw) Beta(w; 1/3, 1/3) = w^{-2/3} (1 - w)^{-2/3}`. -/
theorem hasDerivAt_torusIncompleteBeta {w₀ : ℂ} (hw₀ : 0 < w₀.re ∧ w₀.re < 1) :
    HasDerivAt torusIncompleteBeta
      (w₀ ^ (-(2 / 3 : ℂ)) * (1 - w₀) ^ (-(2 / 3 : ℂ))) w₀ := by
  let p : ℂ := -(2 / 3 : ℂ)
  let δ : ℝ := min (w₀.re / 2) ((1 - w₀.re) / 2)
  have hδ : 0 < δ := lt_min (half_pos hw₀.1) (half_pos (sub_pos.mpr hw₀.2))
  let s : Set ℂ := Metric.ball w₀ δ
  have hs : s ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
  have hw_bounds : ∀ w ∈ s, w₀.re / 2 < w.re ∧ (1 - w₀.re) / 2 < 1 - w.re ∧
      w₀.re / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ ‖w₀‖ + δ := by
    intro w hw
    have hdist : ‖w - w₀‖ < δ := by simpa [s, dist_eq_norm] using hw
    have hre_abs : |w.re - w₀.re| < δ :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - w₀)) hdist
    have h1 : w₀.re / 2 < w.re := by
      linarith [(abs_lt.mp hre_abs).1, min_le_left (w₀.re / 2) ((1 - w₀.re) / 2)]
    have h2 : (1 - w₀.re) / 2 < 1 - w.re := by
      linarith [(abs_lt.mp hre_abs).2, min_le_right (w₀.re / 2) ((1 - w₀.re) / 2)]
    have h3 : w₀.re / 2 ≤ ‖w‖ :=
      le_trans h1.le (le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w))
    have h4 : ‖w‖ ≤ ‖w₀‖ + δ := by
      calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by ring_nf
        _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + δ := add_le_add_right hdist.le ‖w₀‖
    exact ⟨h1, h2, h3, h4⟩
  let a₀ : ℝ := w₀.re / 2
  let b₀ : ℝ := (1 - w₀.re) / 2
  have ha₀ : 0 < a₀ := half_pos hw₀.1
  have hb₀ : 0 < b₀ := half_pos (sub_pos.mpr hw₀.2)
  have ha₀_pow_nn : 0 ≤ a₀ ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg ha₀.le _
  have hb₀_pow_nn : 0 ≤ b₀ ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hb₀.le _
  have hb₀_pow5_nn : 0 ≤ b₀ ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg hb₀.le _
  have hb_norm_ge : ∀ w ∈ s, ∀ t : ℝ, t ≤ 1 → b₀ ≤ ‖1 - (t : ℂ) * w‖ := by
    intro w hw t ht
    have hw_pos : 0 < w.re := lt_trans ha₀ (hw_bounds w hw).1
    have htw_le : t * w.re ≤ w.re := mul_le_of_le_one_left hw_pos.le ht
    have hre1 : b₀ ≤ (1 - (t : ℂ) * w).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, b₀]
      linarith [(hw_bounds w hw).2.1]
    exact le_trans hre1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have htw_slit : ∀ w ∈ s, ∀ t : ℝ, 0 < t → (t : ℂ) * w ∈ Complex.slitPlane := by
    intro w hw t ht
    rw [Complex.mem_slitPlane_iff]
    left
    simpa [Complex.mul_re] using mul_pos ht (lt_trans ha₀ (hw_bounds w hw).1)
  have h1tw_slit : ∀ w ∈ s, ∀ t : ℝ, t ≤ 1 → 1 - (t : ℂ) * w ∈ Complex.slitPlane := by
    intro w hw t ht
    rw [Complex.mem_slitPlane_iff]
    left
    have hre1 : b₀ ≤ (1 - (t : ℂ) * w).re := by
      have hw_pos : 0 < w.re := lt_trans ha₀ (hw_bounds w hw).1
      have htw_le : t * w.re ≤ w.re := mul_le_of_le_one_left hw_pos.le ht
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, b₀]
      linarith [(hw_bounds w hw).2.1]
    exact lt_of_lt_of_le hb₀ hre1
  let F : ℂ → ℝ → ℂ := fun w t ↦
    w * ((t : ℂ) * w) ^ p * (1 - (t : ℂ) * w) ^ p
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    ((1 / 3 : ℂ) * ((t : ℂ) * w) ^ p) * (1 - (t : ℂ) * w) ^ p +
      (w * ((t : ℂ) * w) ^ p) * (p * (1 - (t : ℂ) * w) ^ (p - 1) * (-(t : ℂ)))
  have hF_cont : ∀ w ∈ s, ContinuousOn (F w) (Set.Ioo 0 1) := by
    intro w hw
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (Set.Ioo 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact (continuousOn_const.mul (h1.cpow_const fun t ht ↦ htw_slit w hw t ht.1)).mul
      ((continuousOn_const.sub h1).cpow_const fun t ht ↦ h1tw_slit w hw t ht.2.le)
  have hF'_cont : ∀ w ∈ s, ContinuousOn (F' w) (Set.Ioo 0 1) := by
    intro w hw
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (Set.Ioo 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have h2 : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) * w) ^ p) (Set.Ioo 0 1) :=
      h1.cpow_const fun t ht ↦ htw_slit w hw t ht.1
    exact ((continuousOn_const.mul h2).mul
        ((continuousOn_const.sub h1).cpow_const fun t ht ↦ h1tw_slit w hw t ht.2.le)).add
      ((continuousOn_const.mul h2).mul
        ((continuousOn_const.mul
            ((continuousOn_const.sub h1).cpow_const fun t ht ↦ h1tw_slit w hw t ht.2.le)).mul
          Complex.continuous_ofReal.neg.continuousOn))
  have hw₀_mem : w₀ ∈ s := Metric.mem_ball_self hδ
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hs] with w hw
    exact aestronglyMeasurable_uIoc_of_continuousOn_Ioo (hF_cont w hw)
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ι (0 : ℝ) 1)) :=
    aestronglyMeasurable_uIoc_of_continuousOn_Ioo (hF'_cont w₀ hw₀_mem)
  have hp_real : p = ((-(2 / 3 : ℝ) : ℝ) : ℂ) := by norm_num [p]
  have hp1_real : p - 1 = ((-(5 / 3 : ℝ) : ℝ) : ℂ) := by norm_num [p]
  have hcpow_tw : ∀ w ∈ s, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖((t : ℂ) * w) ^ p‖ ≤ a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ)) := by
    intro w hw t ht
    rw [hp_real, Complex.norm_cpow_real, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le, Real.mul_rpow ht.1.le (norm_nonneg w), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha₀ (hw_bounds w hw).2.2.1 (by norm_num))
      (Real.rpow_nonneg ht.1.le _)
  have hcpow_1tw : ∀ w ∈ s, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - (t : ℂ) * w) ^ p‖ ≤ b₀ ^ (-(2 / 3 : ℝ)) := by
    intro w hw t ht
    rw [hp_real, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hb₀ (hb_norm_ge w hw t ht.2) (by norm_num)
  have hcpow_1tw5 : ∀ w ∈ s, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - (t : ℂ) * w) ^ (p - 1)‖ ≤ b₀ ^ (-(5 / 3 : ℝ)) := by
    intro w hw t ht
    rw [hp1_real, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hb₀ (hb_norm_ge w hw t ht.2) (by norm_num)
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 / 3))
  have hF_int : IntervalIntegrable (F w₀) volume 0 1 := by
    refine (hint_rpow.const_mul (‖w₀‖ * a₀ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ)))).mono_fun'
      (aestronglyMeasurable_uIoc_of_continuousOn_Ioo (hF_cont w₀ hw₀_mem))
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    dsimp only [F]
    rw [norm_mul, norm_mul]
    have ht_nn : 0 ≤ a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ)) :=
      mul_nonneg ha₀_pow_nn (Real.rpow_nonneg ht.1.le _)
    calc ‖w₀‖ * ‖((t : ℂ) * w₀) ^ p‖ * ‖(1 - (t : ℂ) * w₀) ^ p‖
        ≤ ‖w₀‖ * (a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ))) * b₀ ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hcpow_tw w₀ hw₀_mem t ht) (norm_nonneg w₀))
            (hcpow_1tw w₀ hw₀_mem t ht) (norm_nonneg _) (mul_nonneg (norm_nonneg w₀) ht_nn)
      _ = ‖w₀‖ * a₀ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ)) := by ring
  let C : ℝ :=
    (1 / 3 : ℝ) * a₀ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ)) +
      (‖w₀‖ + δ) * a₀ ^ (-(2 / 3 : ℝ)) * ((2 / 3 : ℝ) * b₀ ^ (-(5 / 3 : ℝ)))
  have h_bound :
      ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w t‖ ≤ C * t ^ (-(2 / 3 : ℝ)) := by
    refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hp_norm : ‖p‖ = 2 / 3 := by
      have : p = ((-2 / 3 : ℝ) : ℂ) := by norm_num [p]
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
    have hthird_norm : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
      have : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hnegt_norm : ‖-(t : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have ht_nn : 0 ≤ a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ)) :=
      mul_nonneg ha₀_pow_nn (Real.rpow_nonneg ht.1.le _)
    have h1 : ‖((1 / 3 : ℂ) * ((t : ℂ) * w) ^ p) * (1 - (t : ℂ) * w) ^ p‖ ≤
        (1 / 3 : ℝ) * (a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ))) * b₀ ^ (-(2 / 3 : ℝ)) := by
      rw [norm_mul, norm_mul, hthird_norm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hcpow_tw w hw t ht) (by norm_num))
        (hcpow_1tw w hw t ht) (norm_nonneg _) (by positivity)
    have h2 : ‖(w * ((t : ℂ) * w) ^ p) * (p * (1 - (t : ℂ) * w) ^ (p - 1) * (-(t : ℂ)))‖ ≤
        (‖w₀‖ + δ) * (a₀ ^ (-(2 / 3 : ℝ)) * t ^ (-(2 / 3 : ℝ))) *
          ((2 / 3 : ℝ) * b₀ ^ (-(5 / 3 : ℝ)) * 1) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hp_norm]
      exact mul_le_mul
        (mul_le_mul (hw_bounds w hw).2.2.2 (hcpow_tw w hw t ht) (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hcpow_1tw5 w hw t ht) (by norm_num))
          hnegt_norm (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    calc ‖F' w t‖
        ≤ ‖((1 / 3 : ℂ) * ((t : ℂ) * w) ^ p) * (1 - (t : ℂ) * w) ^ p‖ +
            ‖(w * ((t : ℂ) * w) ^ p) * (p * (1 - (t : ℂ) * w) ^ (p - 1) * (-(t : ℂ)))‖ :=
          norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = C * t ^ (-(2 / 3 : ℝ)) := by dsimp only [C]; ring
  have h_diff :
      ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, HasDerivAt (fun w ↦ F w t) (F' w t) w := by
    refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htw_ne : (t : ℂ) * w ≠ 0 := by
      have hre : 0 < ((t : ℂ) * w).re := by
        simpa [Complex.mul_re] using mul_pos ht.1 (lt_trans ha₀ (hw_bounds w hw).1)
      intro h0; simp [h0] at hre
    have hw_id : HasDerivAt (fun u : ℂ ↦ u) 1 w := hasDerivAt_id w
    have htw : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
      simpa using hw_id.const_mul (t : ℂ)
    have hcp1 := hasDerivAt_cpow_const_of_slit (c := p) htw (htw_slit w hw t ht.1)
    have h12 : HasDerivAt (fun u : ℂ ↦ u * ((t : ℂ) * u) ^ p)
        ((1 / 3 : ℂ) * ((t : ℂ) * w) ^ p) w := by
      refine (hw_id.mul hcp1).congr_deriv ?_
      have hpow : ((t : ℂ) * w) ^ (p - 1) * ((t : ℂ) * w) = ((t : ℂ) * w) ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Complex.cpow_add _ _ htw_ne, Complex.cpow_one]
      calc 1 * ((t : ℂ) * w) ^ p + w * (p * ((t : ℂ) * w) ^ (p - 1) * (t : ℂ))
          = ((t : ℂ) * w) ^ p + p * (((t : ℂ) * w) ^ (p - 1) * ((t : ℂ) * w)) := by ring
        _ = ((t : ℂ) * w) ^ p + p * ((t : ℂ) * w) ^ p := by rw [hpow]
        _ = (1 / 3 : ℂ) * ((t : ℂ) * w) ^ p := by norm_num [p]; ring
    have h1tw : HasDerivAt (fun u : ℂ ↦ 1 - (t : ℂ) * u) (-(t : ℂ)) w :=
      ((hasDerivAt_const w (1 : ℂ)).fun_sub htw).congr_deriv (by ring)
    exact h12.mul (hasDerivAt_cpow_const_of_slit (c := p) h1tw (h1tw_slit w hw t ht.2))
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound (hint_rpow.const_mul C) h_diff
  let G : ℝ → ℂ := fun t ↦ (t : ℂ) * ((t : ℂ) * w₀) ^ p * (1 - (t : ℂ) * w₀) ^ p
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (F' w₀ t) t := by
    intro t ht
    have htw_ne : (t : ℂ) * w₀ ≠ 0 := by
      have hre : 0 < ((t : ℂ) * w₀).re := by
        simpa [Complex.mul_re] using mul_pos ht.1 hw₀.1
      intro h0; simp [h0] at hre
    have ht_id : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).congr_deriv (by simp)
    have htw : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * w₀) w₀ t :=
      (ht_id.mul_const w₀).congr_deriv (by ring)
    have hcp1 := hasDerivAt_cpow_const_of_slit (c := p) htw (htw_slit w₀ hw₀_mem t ht.1)
    have h12 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ((u : ℂ) * w₀) ^ p)
        ((1 / 3 : ℂ) * ((t : ℂ) * w₀) ^ p) t := by
      refine (ht_id.mul hcp1).congr_deriv ?_
      have hpow : ((t : ℂ) * w₀) ^ (p - 1) * ((t : ℂ) * w₀) = ((t : ℂ) * w₀) ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Complex.cpow_add _ _ htw_ne, Complex.cpow_one]
      calc 1 * ((t : ℂ) * w₀) ^ p + (t : ℂ) * (p * ((t : ℂ) * w₀) ^ (p - 1) * w₀)
          = ((t : ℂ) * w₀) ^ p + p * (((t : ℂ) * w₀) ^ (p - 1) * ((t : ℂ) * w₀)) := by ring
        _ = ((t : ℂ) * w₀) ^ p + p * ((t : ℂ) * w₀) ^ p := by rw [hpow]
        _ = (1 / 3 : ℂ) * ((t : ℂ) * w₀) ^ p := by norm_num [p]; ring
    have h1tw : HasDerivAt (fun u : ℝ ↦ 1 - (u : ℂ) * w₀) (-w₀) t :=
      ((hasDerivAt_const t (1 : ℂ)).fun_sub htw).congr_deriv (by ring)
    exact (h12.mul (hasDerivAt_cpow_const_of_slit (c := p) h1tw
      (h1tw_slit w₀ hw₀_mem t ht.2.le))).congr_deriv (by dsimp only [F']; ring)
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖G t‖ ≤ (‖w₀‖ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ))) * t ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hp_real,
        Complex.norm_cpow_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Real.mul_rpow ht.1.le (norm_nonneg w₀)]
      have h1tw_norm :
          ‖(1 - (t : ℂ) * w₀) ^ ((-(2 / 3 : ℝ) : ℝ) : ℂ)‖ ≤ b₀ ^ (-(2 / 3 : ℝ)) := by
        rw [Complex.norm_cpow_real]
        exact Real.rpow_le_rpow_of_nonpos hb₀ (hb_norm_ge w₀ hw₀_mem t ht.2.le) (by norm_num)
      have ht_pow : t * t ^ (-(2 / 3 : ℝ)) = t ^ (1 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]
        norm_num
      have hnn : 0 ≤ t * (t ^ (-(2 / 3 : ℝ)) * ‖w₀‖ ^ (-(2 / 3 : ℝ))) :=
        mul_nonneg ht.1.le
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (norm_nonneg _) _))
      calc t * (t ^ (-(2 / 3 : ℝ)) * ‖w₀‖ ^ (-(2 / 3 : ℝ))) *
            ‖(1 - (t : ℂ) * w₀) ^ ((-(2 / 3 : ℝ) : ℝ) : ℂ)‖
          ≤ t * (t ^ (-(2 / 3 : ℝ)) * ‖w₀‖ ^ (-(2 / 3 : ℝ))) * b₀ ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1tw_norm hnn
        _ = (‖w₀‖ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ))) * (t * t ^ (-(2 / 3 : ℝ))) := by ring
        _ = (‖w₀‖ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ))) * t ^ (1 / 3 : ℝ) := by rw [ht_pow]
    have hlim : Tendsto
        (fun t : ℝ ↦ (‖w₀‖ ^ (-(2 / 3 : ℝ)) * b₀ ^ (-(2 / 3 : ℝ))) * t ^ (1 / 3 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hrp : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))
      simpa using (tendsto_const_nhds.mul (hrp.tendsto.mono_left nhdsWithin_le_nhds))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev hlim
  have hG_one : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := by
    have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * w₀) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have htw1 : ((1 : ℝ) : ℂ) * w₀ ∈ Complex.slitPlane := by
      simpa using htw_slit w₀ hw₀_mem 1 zero_lt_one
    have h1tw1 : (1 : ℂ) - ((1 : ℝ) : ℂ) * w₀ ∈ Complex.slitPlane := by
      simpa using h1tw_slit w₀ hw₀_mem 1 le_rfl
    have hcp1_cont : ContinuousAt (fun z : ℂ ↦ z ^ p) (((1 : ℝ) : ℂ) * w₀) :=
      (Complex.hasStrictDerivAt_cpow_const htw1).hasDerivAt.continuousAt
    have hcp2_cont : ContinuousAt (fun z : ℂ ↦ z ^ p) ((1 : ℂ) - ((1 : ℝ) : ℂ) * w₀) :=
      (Complex.hasStrictDerivAt_cpow_const h1tw1).hasDerivAt.continuousAt
    have hcont : ContinuousAt G 1 := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ ((t : ℂ) * w₀) ^ p) 1 :=
        hcp1_cont.comp (f := fun t : ℝ ↦ (t : ℂ) * w₀) h1
      have hc2 : ContinuousAt (fun t : ℝ ↦ (1 - (t : ℂ) * w₀) ^ p) 1 :=
        hcp2_cont.comp (f := fun t : ℝ ↦ (1 : ℂ) - (t : ℂ) * w₀) (continuousAt_const.sub h1)
      exact ((Complex.continuous_ofReal.continuousAt).mul hc1).mul hc2
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hG_deriv hparam.1 hG_zero hG_one
  have hderiv_eq : (∫ t in (0 : ℝ)..1, F' w₀ t) =
      w₀ ^ (-(2 / 3 : ℂ)) * (1 - w₀) ^ (-(2 / 3 : ℂ)) := by
    rw [hint_eq, sub_zero]
    simp [G, p]
  have hres := hparam.2
  rw [hderiv_eq] at hres
  exact hres

/-- Holomorphic top-form coefficient `Ω(x) = e^{-2πi/3} (1 + x³)^{-2/3}` on the affine chart
`x = Z₂ / Z₁` of the Fermat complex torus `Z₁³ + Z₂³ + Z₃³ = 0`. -/
def torusHolomorphicTopForm (x : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / 3)) * (1 + x ^ 3) ^ (-(2 / 3 : ℂ))

/-- Definitional unfolding of `torusHolomorphicTopForm`. -/
theorem torusHolomorphicTopForm_def (x : ℂ) :
    torusHolomorphicTopForm x =
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) * (1 + x ^ 3) ^ (-(2 / 3 : ℂ)) := rfl

/-- Local flat Kähler potential `K_♭(x) = (1 / 9) ‖Beta(-x³; 1/3, 1/3)‖²` on the Fermat complex
torus, including the `1 / 9 = |-1/3|²` Jacobian prefactor. -/
def torusFlatPotential (x : ℂ) : ℝ :=
  (1 / 9 : ℝ) * ‖torusIncompleteBeta (-x ^ 3)‖ ^ 2

/-- Definitional unfolding of `torusFlatPotential`. -/
theorem torusFlatPotential_def (x : ℂ) :
    torusFlatPotential x = (1 / 9 : ℝ) * ‖torusIncompleteBeta (-x ^ 3)‖ ^ 2 := rfl

private lemma hasDerivAt_torus_antideriv_of_mem {x : ℂ}
    (hx_re : 0 < (-x ^ 3).re ∧ (-x ^ 3).re < 1)
    (hx_arg : -Real.pi < 3 * (-x).arg ∧ 3 * (-x).arg ≤ Real.pi) :
    HasDerivAt
      (fun u : ℂ ↦
        -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
          torusIncompleteBeta (-u ^ 3))
      (torusHolomorphicTopForm x) x := by
  have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx_re
  have hcube : HasDerivAt (fun u : ℂ ↦ -u ^ 3) (-(3 * x ^ 2)) x :=
    ((hasDerivAt_pow 3 x).fun_neg).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun u : ℂ ↦ torusIncompleteBeta (-u ^ 3))
      ((-x ^ 3) ^ (-(2 / 3 : ℂ)) * (1 - (-x ^ 3)) ^ (-(2 / 3 : ℂ)) * (-(3 * x ^ 2))) x :=
    HasDerivAt.comp x (hasDerivAt_torusIncompleteBeta hx_re) hcube
  have hcpow_cube : (-x ^ 3) ^ (-(2 / 3 : ℂ)) = (x ^ 2)⁻¹ := by
    have h3 : (-x) ^ (3 : ℕ) = -x ^ 3 := by ring
    have hmul : (3 : ℕ) * (-(2 / 3 : ℂ)) = ((-2 : ℤ) : ℂ) := by norm_num
    rw [← h3, ← Complex.cpow_nat_mul' hx_arg.1 hx_arg.2, hmul, Complex.cpow_intCast,
      _root_.zpow_neg, zpow_ofNat]
    ring
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  refine (hcomp.const_mul
    (-(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)))).congr_deriv ?_
  rw [hcpow_cube, torusHolomorphicTopForm_def, show 1 - (-x ^ 3) = 1 + x ^ 3 by ring]
  calc -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
        ((x ^ 2)⁻¹ * (1 + x ^ 3) ^ (-(2 / 3 : ℂ)) * (-(3 * x ^ 2)))
      = Complex.exp (-(2 * Real.pi * Complex.I / 3)) * (1 + x ^ 3) ^ (-(2 / 3 : ℂ)) *
          (x ^ 2 * (x ^ 2)⁻¹) := by ring
    _ = Complex.exp (-(2 * Real.pi * Complex.I / 3)) * (1 + x ^ 3) ^ (-(2 / 3 : ℂ)) := by
        rw [mul_inv_cancel₀ hx2_ne, mul_one]

private lemma torus_antideriv_eventually_differentiableAt {x : ℂ}
    (hx_re : 0 < (-x ^ 3).re ∧ (-x ^ 3).re < 1)
    (hx_arg : -Real.pi < 3 * (-x).arg ∧ 3 * (-x).arg < Real.pi) :
    ∀ᶠ z in nhds x, DifferentiableAt ℂ
      (fun u : ℂ ↦
        -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
          torusIncompleteBeta (-u ^ 3)) z := by
  have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx_re
  have hnegx_slit : -x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (-x).im = 0
    · left
      have harg_lt : (-x).arg < Real.pi := by linarith [Real.pi_pos, hx_arg.2]
      have hre_nonneg : 0 ≤ (-x).re := by
        rcases Complex.arg_lt_pi_iff.mp harg_lt with h1 | h2
        · exact h1
        · exact absurd him h2
      exact lt_of_le_of_ne hre_nonneg fun h0 ↦
        neg_ne_zero.mpr hx_ne (Complex.ext h0.symm him)
    · exact Or.inr him
  have hcont_re : Continuous (fun u : ℂ ↦ (-u ^ 3).re) :=
    Complex.continuous_re.comp (continuous_id.pow 3).neg
  have hcont_arg : ContinuousAt (fun u : ℂ ↦ 3 * (-u).arg) x :=
    continuousAt_const.mul
      ((Complex.continuousAt_arg hnegx_slit).comp continuous_neg.continuousAt)
  have h1 : ∀ᶠ z in nhds x, 0 < (-z ^ 3).re :=
    hcont_re.continuousAt.eventually (Ioi_mem_nhds hx_re.1)
  have h2 : ∀ᶠ z in nhds x, (-z ^ 3).re < 1 :=
    hcont_re.continuousAt.eventually (Iio_mem_nhds hx_re.2)
  have h3 : ∀ᶠ z in nhds x, -Real.pi < 3 * (-z).arg :=
    hcont_arg.eventually (Ioi_mem_nhds hx_arg.1)
  have h4 : ∀ᶠ z in nhds x, 3 * (-z).arg < Real.pi :=
    hcont_arg.eventually (Iio_mem_nhds hx_arg.2)
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  exact (hasDerivAt_torus_antideriv_of_mem ⟨hz1, hz2⟩ ⟨hz3, hz4.le⟩).differentiableAt

private lemma normSq_prefactor_mul (b : ℂ) :
    ((1 / 9 : ℝ) * ‖b‖ ^ 2 : ℝ) =
      (‖-(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) * b‖ ^ 2 : ℂ) := by
  have hexp_norm : ‖Complex.exp (-(2 * Real.pi * Complex.I / 3))‖ = 1 := by
    have heq : -(2 * Real.pi * Complex.I / 3) = ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hthird_norm : ‖-(1 / 3 : ℂ)‖ = 1 / 3 := by
    have : -(1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
  have hreal :
      (1 / 9 : ℝ) * ‖b‖ ^ 2 =
        ‖-(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) * b‖ ^ 2 := by
    rw [norm_mul, norm_mul, hthird_norm, hexp_norm, mul_one, mul_pow]
    norm_num
  rw [hreal, Complex.ofReal_pow]

/-- **Flat Kähler Potential on the Complex Torus** (general principal-branch domain): on
`{x : ℂ | 0 < (-x³).re ∧ (-x³).re < 1 ∧ -π < 3 arg(-x) < π}`,
`-(1/3) e^{-2πi/3} Beta(-x³; 1/3, 1/3)` is a holomorphic primitive of `Ω(x)`, and
`∂_x ∂_{x̄} K_♭(x) = ‖Ω(x)‖²`. -/
theorem flat_kahler_torus_potential_of_mem_domain {x : ℂ}
    (hx_re : 0 < (-x ^ 3).re ∧ (-x ^ 3).re < 1)
    (hx_arg : -Real.pi < 3 * (-x).arg ∧ 3 * (-x).arg < Real.pi) :
    HasDerivAt
        (fun u : ℂ ↦
          -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
            torusIncompleteBeta (-u ^ 3))
        (torusHolomorphicTopForm x) x ∧
      TauCeti.wirtDel
          (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (torusFlatPotential (u 0) : ℂ)) w 0)
          (fun _ ↦ x) 0 =
        (‖torusHolomorphicTopForm x‖ ^ 2 : ℂ) := by
  let F : ℂ → ℂ := fun u ↦
    -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) * torusIncompleteBeta (-u ^ 3)
  have hderiv : HasDerivAt F (torusHolomorphicTopForm x) x :=
    hasDerivAt_torus_antideriv_of_mem hx_re ⟨hx_arg.1, hx_arg.2.le⟩
  have hF_nhds : ∀ᶠ z in nhds x, DifferentiableAt ℂ F z :=
    torus_antideriv_eventually_differentiableAt hx_re hx_arg
  have hnorm_eq : (fun u : Fin 1 → ℂ ↦ (torusFlatPotential (u 0) : ℂ)) =
      fun u : Fin 1 → ℂ ↦ (‖F (u 0)‖ ^ 2 : ℂ) :=
    funext fun u ↦ by
      rw [torusFlatPotential_def, normSq_prefactor_mul (torusIncompleteBeta (-u 0 ^ 3))]
  refine ⟨hderiv, ?_⟩
  rw [hnorm_eq]
  exact wirtDel_wirtDelBar_normSq_of_hasDerivAt (F := F) hF_nhds hderiv

private lemma mem_torus_domain_of_mem_ball {x : ℂ}
    (hx : x ∈ Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8)) :
    (0 < (-x ^ 3).re ∧ (-x ^ 3).re < 1) ∧ (-Real.pi < 3 * (-x).arg ∧ 3 * (-x).arg < Real.pi) := by
  let r₀ : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos two_pos _
  have hr₀_cube : r₀ ^ 3 = 1 / 2 := by
    dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have hr₀_gt : 3 / 4 < r₀ := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ hr₀_pos.le hle 3
    have hval : (3 / 4 : ℝ) ^ 3 = 27 / 64 := by norm_num
    linarith
  have hr₀_lt : r₀ < 4 / 5 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3
    have hval : (4 / 5 : ℝ) ^ 3 = 64 / 125 := by norm_num
    linarith
  let d : ℂ := x + (r₀ : ℂ)
  have hd_norm : ‖d‖ < 1 / 8 := by
    have hdist : dist x ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) < 1 / 8 := hx
    have hcenter : ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = -(r₀ : ℂ) := by simp [r₀]
    rw [hcenter, dist_eq_norm, sub_neg_eq_add] at hdist
    exact hdist
  have hnegx : -x = (r₀ : ℂ) - d := by dsimp only [d]; ring
  have hcube_diff : -x ^ 3 - (1 / 2 : ℂ) =
      -3 * (r₀ : ℂ) ^ 2 * d + 3 * (r₀ : ℂ) * d ^ 2 - d ^ 3 := by
    have hrC : ((r₀ : ℂ)) ^ 3 = (1 / 2 : ℂ) := by rw [← Complex.ofReal_pow, hr₀_cube]; norm_num
    calc -x ^ 3 - (1 / 2 : ℂ) = (-x) ^ 3 - ((r₀ : ℂ)) ^ 3 := by rw [hrC]; ring
      _ = ((r₀ : ℂ) - d) ^ 3 - ((r₀ : ℂ)) ^ 3 := by rw [hnegx]
      _ = -3 * (r₀ : ℂ) ^ 2 * d + 3 * (r₀ : ℂ) * d ^ 2 - d ^ 3 := by ring
  have hcube_norm : ‖-x ^ 3 - (1 / 2 : ℂ)‖ < 1 / 2 := by
    have hr_norm : ‖(r₀ : ℂ)‖ = r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    have h3_norm : ‖(-3 : ℂ)‖ = 3 := by
      have : (-3 : ℂ) = ((-3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
    have h3_norm' : ‖(3 : ℂ)‖ = 3 := by
      have : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have htri : ‖-x ^ 3 - (1 / 2 : ℂ)‖ ≤ 3 * r₀ ^ 2 * ‖d‖ + 3 * r₀ * ‖d‖ ^ 2 + ‖d‖ ^ 3 := by
      rw [hcube_diff]
      have ht1 := norm_sub_le (-3 * (r₀ : ℂ) ^ 2 * d + 3 * (r₀ : ℂ) * d ^ 2) (d ^ 3)
      have ht2 := norm_add_le (-3 * (r₀ : ℂ) ^ 2 * d) (3 * (r₀ : ℂ) * d ^ 2)
      simp only [norm_mul, norm_pow, h3_norm, h3_norm', hr_norm] at ht1 ht2
      linarith
    have hr2 : r₀ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hr₀_pos.le hr₀_lt.le 2
    have hd2 : ‖d‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_norm.le 2
    have hd3 : ‖d‖ ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg d) hd_norm.le 3
    have h1 : 3 * r₀ ^ 2 * ‖d‖ ≤ 3 * (4 / 5 : ℝ) ^ 2 * (1 / 8 : ℝ) :=
      mul_le_mul (by linarith) hd_norm.le (norm_nonneg d) (by norm_num)
    have h2 : 3 * r₀ * ‖d‖ ^ 2 ≤ 3 * (4 / 5 : ℝ) * (1 / 8 : ℝ) ^ 2 :=
      mul_le_mul (by linarith) hd2 (sq_nonneg ‖d‖) (by norm_num)
    linarith [htri, h1, h2, hd3,
      show 3 * (4 / 5 : ℝ) ^ 2 * (1 / 8 : ℝ) + 3 * (4 / 5 : ℝ) * (1 / 8 : ℝ) ^ 2 +
        (1 / 8 : ℝ) ^ 3 < 1 / 2 by norm_num]
  have hx_re : 0 < (-x ^ 3).re ∧ (-x ^ 3).re < 1 := by
    have habs : |(-x ^ 3).re - 1 / 2| < 1 / 2 := by
      have hre : (-x ^ 3 - (1 / 2 : ℂ)).re = (-x ^ 3).re - 1 / 2 := by norm_num
      exact lt_of_le_of_lt (hre ▸ Complex.abs_re_le_norm _) hcube_norm
    constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  have hx_arg : -Real.pi < 3 * (-x).arg ∧ 3 * (-x).arg < Real.pi := by
    have hd_re : |d.re| < 1 / 8 := lt_of_le_of_lt (Complex.abs_re_le_norm d) hd_norm
    have hd_im : |d.im| < 1 / 8 := lt_of_le_of_lt (Complex.abs_im_le_norm d) hd_norm
    have hy_re : 5 / 8 < (-x).re := by
      rw [hnegx]; simp only [Complex.sub_re, Complex.ofReal_re]; linarith [(abs_lt.mp hd_re).2]
    have hy_norm : 5 / 8 < ‖-x‖ :=
      lt_of_lt_of_le hy_re (le_trans (le_abs_self (-x).re) (Complex.abs_re_le_norm (-x)))
    have hy_im_le : (-x).im ≤ 1 / 8 := by
      rw [hnegx]; simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
      linarith [(abs_lt.mp hd_im).1]
    have hy_neg_im_le : -(-x).im ≤ 1 / 8 := by
      rw [hnegx]; simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
      linarith [(abs_lt.mp hd_im).2]
    have hdiv_le : (-x).im / ‖-x‖ ≤ 1 / 2 :=
      le_trans (div_le_div₀ (by norm_num) hy_im_le (by norm_num) hy_norm.le) (by norm_num)
    have hdiv_ge : -(1 / 2 : ℝ) ≤ (-x).im / ‖-x‖ := by
      have hneg : -((-x).im / ‖-x‖) ≤ 1 / 2 := by
        rw [← neg_div]
        exact le_trans (div_le_div₀ (by norm_num) hy_neg_im_le (by norm_num) hy_norm.le)
          (by norm_num)
      linarith
    have harg_eq : (-x).arg = Real.arcsin ((-x).im / ‖-x‖) :=
      Complex.arg_of_re_nonneg (by linarith)
    have harg_le : (-x).arg ≤ Real.pi / 6 := by
      rw [harg_eq,
        Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sin_pi_div_six]
      exact hdiv_le
    have harg_ge : -(Real.pi / 6) ≤ (-x).arg := by
      rw [harg_eq,
        Real.le_arcsin_iff_sin_le' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sin_neg, Real.sin_pi_div_six]
      exact hdiv_ge
    constructor <;> linarith [Real.pi_pos]
  exact ⟨hx_re, hx_arg⟩

/-- **Flat Kähler Potential on the Complex Torus**: on
`Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8)`,
`-(1/3) e^{-2πi/3} Beta(-x³; 1/3, 1/3)` has complex derivative `Ω(x) = e^{-2πi/3} (1 + x³)^{-2/3}`,
and the local flat Kähler potential `K_♭(x) = (1 / 9) ‖Beta(-x³; 1/3, 1/3)‖²` satisfies
`∂_x ∂_{x̄} K_♭(x) = ‖Ω(x)‖²`. -/
theorem flat_kahler_torus_potential {x : ℂ}
    (hx : x ∈ Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8)) :
    HasDerivAt
        (fun u : ℂ ↦
          -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
            torusIncompleteBeta (-u ^ 3))
        (torusHolomorphicTopForm x) x ∧
      TauCeti.wirtDel
          (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (torusFlatPotential (u 0) : ℂ)) w 0)
          (fun _ ↦ x) 0 =
        (‖torusHolomorphicTopForm x‖ ^ 2 : ℂ) := by
  obtain ⟨hx_re, hx_arg⟩ := mem_torus_domain_of_mem_ball hx
  exact flat_kahler_torus_potential_of_mem_domain hx_re hx_arg

/-- Unscaled incomplete-Beta Wirtinger derivative identity on
`Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8)`: without the `1 / 9 = |-1 / 3|²`
prefactor, `∂_x ∂_{x̄} ‖Beta(-x³; 1/3, 1/3)‖² = 9 ‖Ω(x)‖²`. -/
theorem flat_kahler_torus_unscaled_wirtDel {x : ℂ}
    (hx : x ∈ Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8)) :
    TauCeti.wirtDel
        (fun w : Fin 1 → ℂ ↦
          TauCeti.wirtDelBar (fun u ↦ (‖torusIncompleteBeta (-u 0 ^ 3)‖ ^ 2 : ℂ)) w 0)
        (fun _ ↦ x) 0 =
      (9 * ‖torusHolomorphicTopForm x‖ ^ 2 : ℂ) := by
  obtain ⟨hx_re, hx_arg⟩ := mem_torus_domain_of_mem_ball hx
  have h1 := (flat_kahler_torus_potential hx).2
  have hscale :
      (fun u : Fin 1 → ℂ ↦ (‖torusIncompleteBeta (-u 0 ^ 3)‖ ^ 2 : ℂ)) =
        fun u : Fin 1 → ℂ ↦ (9 : ℂ) • (torusFlatPotential (u 0) : ℂ) := by
    ext u
    simp only [torusFlatPotential_def, smul_eq_mul, Complex.ofReal_mul]
    push_cast
    ring
  have hbar_ev :
      (fun w : Fin 1 → ℂ ↦
        TauCeti.wirtDelBar (fun u ↦ (‖torusIncompleteBeta (-u 0 ^ 3)‖ ^ 2 : ℂ)) w 0) =ᶠ[
        nhds (fun _ : Fin 1 ↦ x)]
        fun w : Fin 1 → ℂ ↦
          (9 : ℂ) • TauCeti.wirtDelBar (fun u ↦ (torusFlatPotential (u 0) : ℂ)) w 0 := by
    have hcont_re : Continuous (fun u : ℂ ↦ (-u ^ 3).re) :=
      Complex.continuous_re.comp (continuous_id.pow 3).neg
    have h1_ev : ∀ᶠ z in nhds x, 0 < (-z ^ 3).re :=
      hcont_re.continuousAt.eventually (Ioi_mem_nhds hx_re.1)
    have h2_ev : ∀ᶠ z in nhds x, (-z ^ 3).re < 1 :=
      hcont_re.continuousAt.eventually (Iio_mem_nhds hx_re.2)
    have h12 : {z : ℂ | 0 < (-z ^ 3).re ∧ (-z ^ 3).re < 1} ∈ nhds ((fun _ : Fin 1 ↦ x) 0) :=
      h1_ev.and h2_ev
    have hmem : (fun w : Fin 1 → ℂ ↦ w 0) ⁻¹' {z : ℂ | 0 < (-z ^ 3).re ∧ (-z ^ 3).re < 1} ∈
        nhds (fun _ : Fin 1 ↦ x) :=
      (continuous_apply 0).continuousAt.preimage_mem_nhds h12
    filter_upwards [hmem] with w hw
    have hd : DifferentiableAt ℂ (fun u : ℂ ↦ torusIncompleteBeta (-u ^ 3)) (w 0) := by
      have hcube : HasDerivAt (fun u : ℂ ↦ -u ^ 3) (-(3 * w 0 ^ 2)) (w 0) :=
        ((hasDerivAt_pow 3 (w 0)).fun_neg).congr_deriv (by ring)
      exact (HasDerivAt.comp (w 0)
        (hasDerivAt_torusIncompleteBeta (w₀ := -w 0 ^ 3) hw) hcube).differentiableAt
    have hdiff_beta :
        DifferentiableAt ℝ (fun u : Fin 1 → ℂ ↦ torusIncompleteBeta (-u 0 ^ 3)) w :=
      (hasFDerivAt_comp_proj0_real hd).differentiableAt
    have hdiff_norm :
        DifferentiableAt ℝ (fun u : Fin 1 → ℂ ↦ (torusFlatPotential (u 0) : ℂ)) w := by
      have heq_f : (fun u : Fin 1 → ℂ ↦ (torusFlatPotential (u 0) : ℂ)) =
          fun u ↦ ((1 / 9 : ℝ) : ℂ) *
            (torusIncompleteBeta (-u 0 ^ 3) * starRingEnd ℂ (torusIncompleteBeta (-u 0 ^ 3))) := by
        ext u
        simp only [torusFlatPotential_def, Complex.ofReal_mul,
          ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [heq_f]
      exact (differentiableAt_const _).mul
        (hdiff_beta.mul (hasFDerivAt_conj_comp_proj0_real hd).differentiableAt)
    rw [hscale, TauCeti.wirtDelBar_const_smul (9 : ℂ) hdiff_norm 0]
  have hdiff_bar :
      DifferentiableAt ℝ
        (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (torusFlatPotential (u 0) : ℂ)) w 0)
        (fun _ ↦ x) := by
    let F : ℂ → ℂ := fun u ↦
      -(1 / 3 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / 3)) * torusIncompleteBeta (-u ^ 3)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
      eventually_nhds_iff.mp (torus_antideriv_eventually_differentiableAt hx_re hx_arg)
    have hdF_at : DifferentiableAt ℂ (deriv F) x :=
      (DifferentiableOn.deriv (fun z hz ↦ (hU_sub z hz).differentiableWithinAt)
        hU_open x hxU).differentiableAt (hU_open.mem_nhds hxU)
    have hF_at : DifferentiableAt ℂ F x := hU_sub x hxU
    have hev :
        (fun w : Fin 1 → ℂ ↦ TauCeti.wirtDelBar (fun u ↦ (torusFlatPotential (u 0) : ℂ)) w 0) =ᶠ[
          nhds (fun _ : Fin 1 ↦ x)]
          fun w : Fin 1 → ℂ ↦ F (w 0) * starRingEnd ℂ (deriv F (w 0)) := by
      have hmem : {w : Fin 1 → ℂ | w 0 ∈ U} ∈ nhds (fun _ : Fin 1 ↦ x) :=
        ContinuousAt.preimage_mem_nhds (continuous_apply 0).continuousAt (hU_open.mem_nhds hxU)
      filter_upwards [hmem] with w hw
      have hwF : DifferentiableAt ℂ F (w 0) := hU_sub (w 0) hw
      have heq_f : (fun u : Fin 1 → ℂ ↦ (torusFlatPotential (u 0) : ℂ)) =
          fun u ↦ F (u 0) * starRingEnd ℂ (F (u 0)) := by
        ext u
        rw [torusFlatPotential_def, normSq_prefactor_mul (torusIncompleteBeta (-u 0 ^ 3)),
          ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [heq_f, TauCeti.wirtDelBar_mul (hasFDerivAt_comp_proj0_real hwF).differentiableAt
        (hasFDerivAt_conj_comp_proj0_real hwF).differentiableAt 0,
        wirtDelBar_comp_zero hwF, wirtDelBar_conj_comp_zero hwF, zero_mul, zero_add]
    exact DifferentiableAt.congr_of_eventuallyEq
      ((hasFDerivAt_comp_proj0_real hF_at).differentiableAt.mul
        (hasFDerivAt_conj_comp_proj0_real hdF_at).differentiableAt) hev
  rw [TauCeti.wirtDel_congr_of_eventuallyEq hbar_ev 0,
    TauCeti.wirtDel_const_smul (9 : ℂ) hdiff_bar 0, h1, smul_eq_mul]

/-- Explicit counterexample showing that at `x₀ = -2^{-1/3}` on the Fermat torus chart, the
unscaled potential `‖Beta(-x³; 1/3, 1/3)‖²` does not satisfy `∂_x ∂_{x̄} K = ‖Ω(x₀)‖²`
(it yields `9 ‖Ω(x₀)‖² ≠ ‖Ω(x₀)‖²` since `Ω(x₀) ≠ 0`). -/
theorem not_flat_kahler_torus_unscaled :
    let x₀ : ℂ := ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
    TauCeti.wirtDel
        (fun w : Fin 1 → ℂ ↦
          TauCeti.wirtDelBar (fun u ↦ (‖torusIncompleteBeta (-u 0 ^ 3)‖ ^ 2 : ℂ)) w 0)
        (fun _ ↦ x₀) 0 ≠
      (‖torusHolomorphicTopForm x₀‖ ^ 2 : ℂ) := by
  intro x₀ h
  have hx₀ : x₀ ∈ Metric.ball ((-(2 : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) (1 / 8) :=
    Metric.mem_ball_self (by norm_num)
  rw [flat_kahler_torus_unscaled_wirtDel hx₀] at h
  have h1x : 1 + x₀ ^ 3 = (1 / 2 : ℂ) := by
    have hr : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hcube : x₀ ^ 3 = (-(1 / 2 : ℝ) : ℂ) := by
      dsimp only [x₀]
      rw [Complex.ofReal_neg, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_mul, one_mul]
      norm_cast
      rw [hr]
    rw [hcube]
    norm_num
  have hΩ_ne : torusHolomorphicTopForm x₀ ≠ 0 := by
    rw [torusHolomorphicTopForm_def, h1x]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, _⟩
    norm_num at h0
  have hnorm_pos : 0 < ‖torusHolomorphicTopForm x₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hΩ_ne)
  have hreal : 9 * ‖torusHolomorphicTopForm x₀‖ ^ 2 = ‖torusHolomorphicTopForm x₀‖ ^ 2 := by
    have hcast : ((9 * ‖torusHolomorphicTopForm x₀‖ ^ 2 : ℝ) : ℂ) =
        ((‖torusHolomorphicTopForm x₀‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h
    exact Complex.ofReal_injective hcast
  linarith

end FlatKahlerTorus

end Papers.arxiv_2412_19778
