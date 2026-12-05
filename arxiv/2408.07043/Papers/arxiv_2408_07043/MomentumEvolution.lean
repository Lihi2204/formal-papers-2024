/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
public import Papers.arxiv_2408_07043.Symmetries

import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Momentum Operator, `L^p` Estimates, and Weak Momentum Evolution for the `b`-Family

This file develops the `H²(ℝ)` momentum `h2Momentum v = v - v''` for the `b`-family of peakon
equations:

1. Definition `h2Momentum` in `L²(ℝ)`, linearity, continuity, and exact Helmholtz inversion
   `u = G * m`, `u' = G' * m`.
2. The full `L¹ → L^p` (`1 ≤ p ≤ ∞`) estimates `\eqref{p-estimate}` of `preprint.tex`
   (`‖u‖_p ≤ ‖m‖₁`, `‖u'‖_p ≤ ‖m‖₁`), pointwise `L^∞` bounds `|u|, |u'| ≤ (1/2) ‖m‖₁`, and
   sign/slope domination (`m ≥ 0 ⟹ u ≥ 0` and `|u'| ≤ u` a.e.).
3. Symmetric `(1 - ∂ₓ²)` integration by parts and the weak momentum evolution identity (in both
   non-conservative and divergence forms) for `H²(ℝ)`-valued weak solutions of `\eqref{bfam}`.
4. `C¹`-regularity and Morrey `C^{0,1/2}` estimates for `H²(ℝ)` representatives and `reflectH2`
   momentum symmetry.

## Main declarations

* `Papers.«arxiv-2408.07043».h2Momentum`, `Papers.«arxiv-2408.07043».h2Momentum_def`,
  `Papers.«arxiv-2408.07043».h2Momentum_ae`, `Papers.«arxiv-2408.07043».continuous_h2Momentum`
* `Papers.«arxiv-2408.07043».h2ValueL_eq_helmholtzConv1DL_h2Momentum`,
  `Papers.«arxiv-2408.07043».h2DerivL_eq_helmholtzDerivConv1DL_h2Momentum`,
  `Papers.«arxiv-2408.07043».helmholtzConv1D_h2Momentum_ae`,
  `Papers.«arxiv-2408.07043».helmholtzDerivConv1D_h2Momentum_ae`
* `Papers.«arxiv-2408.07043».eLpNorm_h2ValueL_le_eLpNorm_h2Momentum`,
  `Papers.«arxiv-2408.07043».eLpNorm_h2DerivL_le_eLpNorm_h2Momentum`,
  `Papers.«arxiv-2408.07043».integrable_h2ValueL_of_integrable_h2Momentum`,
  `Papers.«arxiv-2408.07043».integrable_h2DerivL_of_integrable_h2Momentum`,
  `Papers.«arxiv-2408.07043».integral_abs_h2ValueL_le_integral_abs_h2Momentum`,
  `Papers.«arxiv-2408.07043».integral_abs_h2DerivL_le_integral_abs_h2Momentum`,
  `Papers.«arxiv-2408.07043».abs_h2ValueL_ae_le_half_integral_abs_h2Momentum`,
  `Papers.«arxiv-2408.07043».abs_h2DerivL_ae_le_half_integral_abs_h2Momentum`,
  `Papers.«arxiv-2408.07043».h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg`,
  `Papers.«arxiv-2408.07043».abs_h2DerivL_ae_le_h2ValueL_of_h2Momentum_ae_nonneg`
* `Papers.«arxiv-2408.07043».inner_h2ValueL_h2Momentum`,
  `Papers.«arxiv-2408.07043».integral_h2ValueL_mul_h2Momentum_comm`,
  `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum`,
  `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum_div`

## Source correspondence

* `preprint.tex`: `\eqref{p-estimate}` (lines 311–314),
  `\eqref{cons-bfam}` (line 236), and weak momentum pairing.

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instMomEvFactOneLeTwoCast : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

/-! ### Momentum operator `m = u - u''` and Helmholtz resolvent inversion -/

/-- The momentum `m = u - u''` in `L²(ℝ)` associated with an element `v ∈ H²(ℝ)`. -/
def h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  h2ValueL v - h2SecondDerivL v

/-- Definitional formula for `Papers.«arxiv-2408.07043».h2Momentum`. -/
theorem h2Momentum_def (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2Momentum v = h2ValueL v - h2SecondDerivL v := by
  unfold h2Momentum; rfl

/-- Almost-everywhere pointwise formula `(h2Momentum v)(x) = v(x) - v''(x)`. -/
theorem h2Momentum_ae (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2Momentum v : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2ValueL v x - h2SecondDerivL v x := by
  rw [h2Momentum_def]
  exact Lp.coeFn_sub (h2ValueL v) (h2SecondDerivL v)

@[simp, grind =] theorem h2Momentum_zero : h2Momentum 0 = 0 := by
  rw [h2Momentum_def, map_zero, map_zero, sub_self]

@[grind =] theorem h2Momentum_add (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2Momentum (u + v) = h2Momentum u + h2Momentum v := by
  simp only [h2Momentum_def, map_add]; abel

@[grind =] theorem h2Momentum_neg (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2Momentum (-v) = -h2Momentum v := by
  simp only [h2Momentum_def, map_neg]; abel

@[grind =] theorem h2Momentum_sub (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2Momentum (u - v) = h2Momentum u - h2Momentum v := by
  simp only [h2Momentum_def, map_sub]; abel

@[grind =] theorem h2Momentum_smul (c : ℝ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2Momentum (c • v) = c • h2Momentum v := by
  simp only [h2Momentum_def, map_smul, smul_sub]

/-- Continuity of the momentum map `v ↦ h2Momentum v` from `H²(ℝ)` to `L²(ℝ)`. -/
theorem continuous_h2Momentum : Continuous h2Momentum := by
  have heq : h2Momentum = fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      h2ValueL v - h2SecondDerivL v := funext h2Momentum_def
  rw [heq]
  exact h2ValueL.continuous.sub h2SecondDerivL.continuous

/-- Exact operator-level Helmholtz inversion `v = G * h2Momentum v` in `L²(ℝ)`. -/
theorem h2ValueL_eq_helmholtzConv1DL_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ValueL v = helmholtzConv1DL 2 (h2Momentum v) := by
  rw [h2Momentum_def, helmholtzConv1DL_h2_sub_secondDeriv]

/-- Exact operator-level Helmholtz derivative inversion `v' = G' * h2Momentum v` in `L²(ℝ)`. -/
theorem h2DerivL_eq_helmholtzDerivConv1DL_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivL v = helmholtzDerivConv1DL 2 (h2Momentum v) := by
  rw [h2Momentum_def, helmholtzDerivConv1DL_h2_sub_secondDeriv]

/-- Almost-everywhere inversion `G * (h2Momentum v) = v`. -/
theorem helmholtzConv1D_h2Momentum_ae (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzConv1D (h2Momentum v : ℝ → ℝ) =ᵐ[volume] (h2ValueL v : ℝ → ℝ) := by
  filter_upwards [coeFn_helmholtzConv1DL 2 (h2Momentum v)] with x hx
  rw [← hx, ← h2ValueL_eq_helmholtzConv1DL_h2Momentum v]

/-- Almost-everywhere derivative inversion `G' * (h2Momentum v) = v'`. -/
theorem helmholtzDerivConv1D_h2Momentum_ae (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzDerivConv1D (h2Momentum v : ℝ → ℝ) =ᵐ[volume] (h2DerivL v : ℝ → ℝ) := by
  filter_upwards [coeFn_helmholtzDerivConv1DL 2 (h2Momentum v)] with x hx
  rw [← hx, ← h2DerivL_eq_helmholtzDerivConv1DL_h2Momentum v]

/-- Almost-everywhere reflection formula for `h2Momentum`:
`(h2Momentum (reflectH2 v))(x) = -(h2Momentum v)(-x)`. -/
theorem h2Momentum_reflectH2_ae (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2Momentum (reflectH2 v) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h2Momentum v (-x)) := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (h2Momentum_ae v)
  filter_upwards [h2Momentum_ae (reflectH2 v), h2ValueL_reflectH2_ae v,
    h2SecondDerivL_reflectH2_ae v, hneg] with x hm hv hs hm_neg
  rw [hm, hv, hs, hm_neg]
  ring

/-! ### `L^p` estimates `\eqref{p-estimate}` for `1 ≤ p ≤ ∞` -/

private lemma eLpNorm_one_eq_ofReal_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x : ℝ, |f x|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  exact (ofReal_integral_eq_lintegral_ofReal hf.abs (.of_forall fun _ ↦ abs_nonneg _)).symm

/-- Young's `L^p` estimate `\eqref{p-estimate}` for `u`:
`‖h2ValueL v‖_{L^p} ≤ ‖h2Momentum v‖_{L¹}` for all `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_h2ValueL_le_eLpNorm_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (h2ValueL v : ℝ → ℝ) p volume ≤ eLpNorm (h2Momentum v : ℝ → ℝ) 1 volume := by
  rw [eLpNorm_congr_ae (helmholtzConv1D_h2Momentum_ae v).symm]
  exact eLpNorm_helmholtzConv1D_le_of_integrable hm.aestronglyMeasurable hp

/-- Young's `L^p` estimate `\eqref{p-estimate}` for `u'`:
`‖h2DerivL v‖_{L^p} ≤ ‖h2Momentum v‖_{L¹}` for all `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_h2DerivL_le_eLpNorm_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (h2DerivL v : ℝ → ℝ) p volume ≤ eLpNorm (h2Momentum v : ℝ → ℝ) 1 volume := by
  rw [eLpNorm_congr_ae (helmholtzDerivConv1D_h2Momentum_ae v).symm]
  exact eLpNorm_helmholtzDerivConv1D_le_of_integrable hm.aestronglyMeasurable hp

/-- If `h2Momentum v ∈ L¹(ℝ)`, then `h2ValueL v ∈ L¹(ℝ)`. -/
theorem integrable_h2ValueL_of_integrable_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    Integrable (h2ValueL v : ℝ → ℝ) volume := by
  rw [← memLp_one_iff_integrable, memLp_iff]
  refine (eLpNorm_h2ValueL_le_eLpNorm_h2Momentum v hm le_rfl).trans_lt ?_
  exact (memLp_one_iff_integrable.mpr hm).eLpNorm_lt_top

/-- If `h2Momentum v ∈ L¹(ℝ)`, then `h2DerivL v ∈ L¹(ℝ)`. -/
theorem integrable_h2DerivL_of_integrable_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    Integrable (h2DerivL v : ℝ → ℝ) volume := by
  rw [← memLp_one_iff_integrable, memLp_iff]
  refine (eLpNorm_h2DerivL_le_eLpNorm_h2Momentum v hm le_rfl).trans_lt ?_
  exact (memLp_one_iff_integrable.mpr hm).eLpNorm_lt_top

/-- Explicit `L¹` bound `∫ |u| ≤ ∫ |m|`. -/
theorem integral_abs_h2ValueL_le_integral_abs_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    ∫ x : ℝ, |h2ValueL v x| ≤ ∫ x : ℝ, |h2Momentum v x| := by
  have hv := integrable_h2ValueL_of_integrable_h2Momentum v hm
  have he := eLpNorm_h2ValueL_le_eLpNorm_h2Momentum v hm le_rfl
  rw [eLpNorm_one_eq_ofReal_integral_abs hv, eLpNorm_one_eq_ofReal_integral_abs hm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp he

/-- Explicit `L¹` bound `∫ |u'| ≤ ∫ |m|`. -/
theorem integral_abs_h2DerivL_le_integral_abs_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    ∫ x : ℝ, |h2DerivL v x| ≤ ∫ x : ℝ, |h2Momentum v x| := by
  have hd := integrable_h2DerivL_of_integrable_h2Momentum v hm
  have he := eLpNorm_h2DerivL_le_eLpNorm_h2Momentum v hm le_rfl
  rw [eLpNorm_one_eq_ofReal_integral_abs hd, eLpNorm_one_eq_ofReal_integral_abs hm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp he

/-- Pointwise a.e. bound `|v(x)| ≤ (1 / 2) ∫ |m|` when `m ∈ L¹(ℝ)`. -/
theorem abs_h2ValueL_ae_le_half_integral_abs_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    ∀ᵐ x ∂volume, |h2ValueL v x| ≤ (1 / 2 : ℝ) * ∫ y : ℝ, |h2Momentum v y| := by
  filter_upwards [helmholtzConv1D_h2Momentum_ae v] with x hx
  rw [← hx]
  exact helmholtzConv1D_le_half_integral_abs hm x

/-- Pointwise a.e. bound `|v'(x)| ≤ (1 / 2) ∫ |m|` when `m ∈ L¹(ℝ)`. -/
theorem abs_h2DerivL_ae_le_half_integral_abs_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    ∀ᵐ x ∂volume, |h2DerivL v x| ≤ (1 / 2 : ℝ) * ∫ y : ℝ, |h2Momentum v y| := by
  filter_upwards [helmholtzDerivConv1D_h2Momentum_ae v] with x hx
  have h1 := abs_helmholtzDerivConv1D_le x (integrable_helmholtzKernel1D_mul_of_integrable hm.abs x)
  have h2 := helmholtzConv1D_le_half_integral_abs hm.abs x
  have heq : ∫ y : ℝ, |(|h2Momentum v y|)| = ∫ y : ℝ, |h2Momentum v y| := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact abs_abs _
  rw [← hx]
  exact h1.trans ((le_abs_self _).trans (h2.trans_eq (by rw [heq])))

/-- Nonnegativity preservation under Helmholtz inversion: `m ≥ 0` a.e. implies `v ≥ 0` a.e. -/
theorem h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg {v : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hm : 0 ≤ᵐ[volume] (h2Momentum v : ℝ → ℝ)) :
    0 ≤ᵐ[volume] (h2ValueL v : ℝ → ℝ) := by
  filter_upwards [helmholtzConv1D_h2Momentum_ae v] with x hx
  rw [← hx]
  exact helmholtzConv1D_nonneg hm x

/-- Pointwise a.e. slope domination `|v'(x)| ≤ v(x)` when `m ≥ 0` a.e. -/
theorem abs_h2DerivL_ae_le_h2ValueL_of_h2Momentum_ae_nonneg {v : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hm : 0 ≤ᵐ[volume] (h2Momentum v : ℝ → ℝ)) :
    ∀ᵐ x ∂volume, |h2DerivL v x| ≤ h2ValueL v x := by
  have habs_ae : (fun y : ℝ ↦ |h2Momentum v y|) =ᵐ[volume] (h2Momentum v : ℝ → ℝ) := by
    filter_upwards [hm] with y hy
    exact abs_of_nonneg hy
  filter_upwards [helmholtzDerivConv1D_h2Momentum_ae v,
    helmholtzConv1D_h2Momentum_ae v] with x hd hv
  have hk : Integrable (fun y ↦ helmholtzKernel1D (x - y) * |h2Momentum v y|) volume :=
    integrable_helmholtzKernel1D_mul_of_memLp (Lp.memLp (h2Momentum v)).norm x
  have h1 := abs_helmholtzDerivConv1D_le x hk
  rw [helmholtzConv1D_congr_ae habs_ae x, hv] at h1
  rwa [← hd]

/-- Nonpositivity preservation under Helmholtz inversion: `m ≤ 0` a.e. implies `v ≤ 0` a.e. -/
theorem h2ValueL_ae_nonpos_of_h2Momentum_ae_nonpos {v : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hm : (h2Momentum v : ℝ → ℝ) ≤ᵐ[volume] 0) :
    (h2ValueL v : ℝ → ℝ) ≤ᵐ[volume] 0 := by
  have hm_neg : 0 ≤ᵐ[volume] (h2Momentum (-v) : ℝ → ℝ) := by
    filter_upwards [hm, (h2Momentum_neg v ▸ Lp.coeFn_neg (h2Momentum v))] with x hx hn
    change 0 ≤ h2Momentum (-v) x
    rw [hn, Pi.neg_apply]
    exact neg_nonneg.mpr hx
  have hv_neg := h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg hm_neg
  filter_upwards [hv_neg, (map_neg h2ValueL v ▸ Lp.coeFn_neg (h2ValueL v))] with x hx hn
  change h2ValueL v x ≤ 0
  have hxn : -(h2ValueL v x) = h2ValueL (-v) x := by
    rw [hn]; rfl
  linarith [show (0 : ℝ) ≤ h2ValueL (-v) x from hx]

/-- Pointwise a.e. slope domination `|v'(x)| ≤ -v(x)` when `m ≤ 0` a.e. -/
theorem abs_h2DerivL_ae_le_neg_h2ValueL_of_h2Momentum_ae_nonpos
    {v : Wkp (volume : Measure ℝ) ⊤ 2 2} (hm : (h2Momentum v : ℝ → ℝ) ≤ᵐ[volume] 0) :
    ∀ᵐ x ∂volume, |h2DerivL v x| ≤ -h2ValueL v x := by
  have hm_neg : 0 ≤ᵐ[volume] (h2Momentum (-v) : ℝ → ℝ) := by
    filter_upwards [hm, (h2Momentum_neg v ▸ Lp.coeFn_neg (h2Momentum v))] with x hx hn
    change 0 ≤ h2Momentum (-v) x
    rw [hn, Pi.neg_apply]
    exact neg_nonneg.mpr hx
  have hle := abs_h2DerivL_ae_le_h2ValueL_of_h2Momentum_ae_nonneg hm_neg
  filter_upwards [hle, (map_neg h2DerivL v ▸ Lp.coeFn_neg (h2DerivL v)),
    (map_neg h2ValueL v ▸ Lp.coeFn_neg (h2ValueL v))] with x hx hd hv
  have hdn : -(h2DerivL v x) = h2DerivL (-v) x := by rw [hd]; rfl
  have hvn : -(h2ValueL v x) = h2ValueL (-v) x := by rw [hv]; rfl
  have hle' : |h2DerivL (-v) x| ≤ h2ValueL (-v) x := hx
  rwa [← hdn, abs_neg, ← hvn] at hle'

/-- Global `H¹(ℝ)` norm bound `‖h2ToH1L v‖ ≤ √2 * ∫ |m|` when `m ∈ L¹(ℝ)`. -/
theorem norm_h2ToH1L_le_of_integrable_h2Momentum (v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (hm : Integrable (h2Momentum v : ℝ → ℝ) volume) :
    ‖h2ToH1L v‖ ≤ Real.sqrt 2 * ∫ x : ℝ, |h2Momentum v x| := by
  have hm1 : eLpNorm (h2Momentum v : ℝ → ℝ) 1 volume =
      ENNReal.ofReal (∫ x : ℝ, |h2Momentum v x|) := eLpNorm_one_eq_ofReal_integral_abs hm
  have hv2 : ‖h2ValueL v‖ ≤ ∫ x : ℝ, |h2Momentum v x| := by
    have he := eLpNorm_h2ValueL_le_eLpNorm_h2Momentum v hm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hm1, ← Lp.eNorm_def] at he
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne he
    rwa [toReal_eNorm, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at htr
  have hd2 : ‖h2DerivL v‖ ≤ ∫ x : ℝ, |h2Momentum v x| := by
    have he := eLpNorm_h2DerivL_le_eLpNorm_h2Momentum v hm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hm1, ← Lp.eNorm_def] at he
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne he
    rwa [toReal_eNorm, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at htr
  have hint_nn : 0 ≤ ∫ x : ℝ, |h2Momentum v x| :=
    integral_nonneg (μ := volume) fun x : ℝ ↦ abs_nonneg (h2Momentum v x)
  have hsq : ‖h2ToH1L v‖ ^ 2 ≤ (Real.sqrt 2 * ∫ x : ℝ, |h2Momentum v x|) ^ 2 := by
    rw [norm_sq_h1_eq, ← h2ValueL_apply, ← h2DerivL_apply, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg (h2ValueL v), norm_nonneg (h2DerivL v), hint_nn]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Symmetric `(1 - ∂ₓ²)` integration by parts and weak momentum evolution -/

/-- Symmetric `(1 - ∂ₓ²)` integration by parts in `L²(ℝ)`:
`⟪Φ, v - v''⟫ = ⟪Φ - Φ'', v⟫` for all `Φ, v ∈ H²(ℝ)`. -/
theorem inner_h2ValueL_h2Momentum (Φ v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    inner ℝ (h2ValueL Φ) (h2Momentum v) = inner ℝ (h2Momentum Φ) (h2ValueL v) := by
  have h1 : inner ℝ (h2SecondDerivL v) (h2ValueL Φ) = -inner ℝ (h2DerivL v) (h2DerivL Φ) := by
    rw [h2ValueL_apply, inner_h2SecondDerivL_eq_neg_inner v (h2ToH1L Φ), ← h2DerivL_apply]
  have h2 : inner ℝ (h2SecondDerivL Φ) (h2ValueL v) = -inner ℝ (h2DerivL Φ) (h2DerivL v) := by
    rw [h2ValueL_apply, inner_h2SecondDerivL_eq_neg_inner Φ (h2ToH1L v), ← h2DerivL_apply]
  have hsymm : inner ℝ (h2ValueL Φ) (h2SecondDerivL v) =
      inner ℝ (h2SecondDerivL Φ) (h2ValueL v) := by
    rw [real_inner_comm (h2SecondDerivL v) (h2ValueL Φ), h1, h2, real_inner_comm]
  rw [h2Momentum_def, h2Momentum_def, inner_sub_right, inner_sub_left,
    real_inner_comm (h2ValueL v) (h2ValueL Φ), hsymm]

/-- Integral form of symmetric `(1 - ∂ₓ²)` integration by parts:
`∫ x, Φ(x) * m(v)(x) = ∫ x, m(Φ)(x) * v(x)`. -/
theorem integral_h2ValueL_mul_h2Momentum_comm (Φ v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∫ x : ℝ, h2ValueL Φ x * h2Momentum v x = ∫ x : ℝ, h2Momentum Φ x * h2ValueL v x := by
  have h := inner_h2ValueL_h2Momentum Φ v
  rw [L2.inner_def, L2.inner_def] at h
  have h1 : ∫ x : ℝ, inner ℝ (h2ValueL Φ x) (h2Momentum v x) =
      ∫ x : ℝ, h2ValueL Φ x * h2Momentum v x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have h2 : ∫ x : ℝ, inner ℝ (h2Momentum Φ x) (h2ValueL v x) =
      ∫ x : ℝ, h2Momentum Φ x * h2ValueL v x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  rwa [h1, h2] at h

private def h1Prod (a b : W1p (volume : Measure ℝ) ⊤ 2) : W1p (volume : Measure ℝ) ⊤ 2 :=
  W1p.mul (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two
    (a : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
    (b : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))

private lemma h1ValueL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1ValueL a x * h1ValueL b x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.value_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hv : h1ValueL (h1Prod a b) x =
      W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x :=
    coeFn_h1ValueL _ x
  rw [hv, hm, ← ha, ← hb]
  exact congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1ValueL b x).symm

private lemma h1DerivL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1DerivL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1ValueL a x * h1DerivL b x + h1ValueL b x * h1DerivL a x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.gradient_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hg : h1DerivL (h1Prod a b) x =
      W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x := coeFn_h1DerivL _ x
  rw [hg, hm, ← ha, ← hb]
  simp only [smul_eq_mul]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1DerivL b x).symm)
    (congrArg₂ (· * ·) (coeFn_h1ValueL b x).symm (coeFn_h1DerivL a x).symm)

private lemma inner_h2Momentum_helmholtzDeriv_eq (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    {D_b : Lp ℝ 2 (volume : Measure ℝ)} {w : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hw_sub : h2ValueL w - h2SecondDerivL w = D_b) :
    -inner ℝ (h2Momentum Φ) (h2DerivL w) = inner ℝ (h2DerivL Φ) D_b := by
  have h1 : inner ℝ (h2ValueL Φ) (h2DerivL w) = -inner ℝ (h2DerivL Φ) (h2ValueL w) := by
    rw [h2ValueL_apply Φ, h2DerivL_apply w, real_inner_comm (h1DerivL (h2ToH1L w)),
      inner_h1DerivL_eq_neg_inner (h2ToH1L w) (h2ToH1L Φ), neg_eq_iff_eq_neg, neg_neg,
      real_inner_comm, ← h2DerivL_apply Φ, ← h2ValueL_apply w]
  have h2 : inner ℝ (h2SecondDerivL Φ) (h2DerivL w) = -inner ℝ (h2DerivL Φ) (h2SecondDerivL w) := by
    have h := inner_h2SecondDerivL_eq_neg_inner Φ (h2DerivToH1L w)
    rwa [h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L] at h
  rw [h2Momentum_def, inner_sub_left, neg_sub, h1, h2, ← hw_sub, inner_sub_right]
  ring

private lemma inner_h2Momentum_prod_eq (Φ v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    -inner ℝ (h2Momentum Φ) (h1ValueL (h1Prod (h2ToH1L v) (h2DerivToH1L v))) =
      inner ℝ (h2DerivL Φ) ((1 / 2 : ℝ) • h1ValueL (h1Prod (h2ToH1L v) (h2ToH1L v)) -
        h1DerivL (h1Prod (h2ToH1L v) (h2DerivToH1L v))) := by
  let uv := h1Prod (h2ToH1L v) (h2DerivToH1L v)
  let uu := h1Prod (h2ToH1L v) (h2ToH1L v)
  have hpieceA : -inner ℝ (h2Momentum Φ) (h1ValueL uv) =
      -inner ℝ (h2ValueL Φ) (h1ValueL uv) - inner ℝ (h2DerivL Φ) (h1DerivL uv) := by
    rw [h2Momentum_def, inner_sub_left, inner_h2SecondDerivL_eq_neg_inner Φ uv]
    ring
  have huu_ibp : -inner ℝ (h2ValueL Φ) (h1ValueL uv) =
      (1 / 2 : ℝ) * inner ℝ (h2DerivL Φ) (h1ValueL uu) := by
    have hder_uu : h1DerivL uu = (2 : ℝ) • h1ValueL uv := by
      apply Lp.ext
      filter_upwards [h1DerivL_h1Prod_ae (h2ToH1L v) (h2ToH1L v),
        Lp.coeFn_smul (2 : ℝ) (h1ValueL uv),
        h1ValueL_h1Prod_ae (h2ToH1L v) (h2DerivToH1L v)] with x hd hs hv'
      rw [hd, hs, Pi.smul_apply, smul_eq_mul, hv', h1ValueL_h2DerivToH1L, ← h2DerivL_apply v]
      ring
    have hibp := inner_h1DerivL_eq_neg_inner (h2ToH1L Φ) uu
    rw [← h2DerivL_apply Φ, ← h2ValueL_apply Φ, hder_uu, inner_smul_right] at hibp
    linarith
  rw [hpieceA, huu_ibp]
  let L := innerSL ℝ (h2DerivL Φ)
  change (1 / 2 : ℝ) * L (h1ValueL uu) - L (h1DerivL uv) =
    L ((1 / 2 : ℝ) • h1ValueL uu - h1DerivL uv)
  rw [L.map_sub, L.map_smul, smul_eq_mul]

/-- Divergence-form pairing identity between `h2Momentum Φ` and `bFamilyFluxDeriv b (h2ToH1L v)`. -/
theorem inner_h2Momentum_bFamilyFluxDeriv_eq_div (b : ℝ)
    (Φ v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    -inner ℝ (h2Momentum Φ) (bFamilyFluxDeriv b (h2ToH1L v)) =
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x * h2Momentum v x +
        ((b - 1) / 2) * ((h2ValueL v x) ^ 2 - (h2DerivL v x) ^ 2)) := by
  let D_b : Lp ℝ 2 (volume : Measure ℝ) :=
    (b / 2 : ℝ) • lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v) +
      ((3 - b) / 2 : ℝ) • lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL v)
  have hD_ae : (D_b : ℝ → ℝ) =ᵐ[volume] fun x ↦
      (b / 2) * (h2ValueL v x) ^ 2 + ((3 - b) / 2) * (h2DerivL v x) ^ 2 := by
    filter_upwards [Lp.coeFn_add ((b / 2 : ℝ) • lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v))
        (((3 - b) / 2 : ℝ) • lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL v)),
      Lp.coeFn_smul (b / 2 : ℝ) (lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v)),
      Lp.coeFn_smul ((3 - b) / 2 : ℝ) (lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL v)),
      lpInftyMulL2_ae (h2ToLInftyL v) (h2ValueL v),
      lpInftyMulL2_ae (h2DerivToLInftyL v) (h2DerivL v),
      h2ToLInftyL_ae_eq v, h2DerivToLInftyL_ae_eq v] with
      x ha hs1 hs2 hm1 hm2 hv hd
    dsimp only [D_b]
    rw [ha, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul,
      hm1, hm2, hv, hd, sq, sq]
  obtain ⟨w, hw_sub, _, hw_der⟩ := exists_h2_sub_secondDeriv_eq D_b
  let uv : W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h2ToH1L v) (h2DerivToH1L v)
  let uu : W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h2ToH1L v) (h2ToH1L v)
  have hflux_eq : bFamilyFluxDeriv b (h2ToH1L v) = h1ValueL uv + h2DerivL w := by
    apply Lp.ext
    have hD_bfam : (D_b : ℝ → ℝ) =ᵐ[volume] bFamilyDensity b (h2ToH1L v) := by
      filter_upwards [hD_ae] with x hDx
      rw [hDx, bFamilyDensity_def]
      simp only [h2ValueL_apply v, h2DerivL_apply v]
    have hpot_ae : (h2DerivL w : ℝ → ℝ) =ᵐ[volume] bFamilyDerivPotential b (h2ToH1L v) := by
      filter_upwards [coeFn_helmholtzDerivConv1DL 2 D_b] with x hx
      rw [hw_der, hx, bFamilyDerivPotential_def]
      exact helmholtzDerivConv1D_congr_ae hD_bfam x
    have huv_ae : (h1ValueL uv : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2ValueL v x * h2DerivL v x := by
      filter_upwards [h1ValueL_h1Prod_ae (h2ToH1L v) (h2DerivToH1L v)] with x hx
      rw [hx, ← h2ValueL_apply v, h1ValueL_h2DerivToH1L]
    filter_upwards [bFamilyFluxDeriv_ae b (h2ToH1L v), Lp.coeFn_add (h1ValueL uv) (h2DerivL w),
      huv_ae, hpot_ae] with x hf ha huv hp
    rw [hf, ha, Pi.add_apply, huv, hp, h2ValueL_apply v, h2DerivL_apply v]
  rw [hflux_eq, inner_add_right, neg_add, inner_h2Momentum_prod_eq Φ v,
    inner_h2Momentum_helmholtzDeriv_eq Φ hw_sub]
  have hcomb : inner ℝ (h2DerivL Φ) ((1 / 2 : ℝ) • h1ValueL uu - h1DerivL uv) +
        inner ℝ (h2DerivL Φ) D_b =
      inner ℝ (h2DerivL Φ) ((1 / 2 : ℝ) • h1ValueL uu - h1DerivL uv + D_b) :=
    ((innerSL ℝ (h2DerivL Φ)).map_add ((1 / 2 : ℝ) • h1ValueL uu - h1DerivL uv) D_b).symm
  rw [hcomb, L2.inner_def]
  have huu_ae : (h1ValueL uu : ℝ → ℝ) =ᵐ[volume] fun x ↦ (h2ValueL v x) ^ 2 := by
    filter_upwards [h1ValueL_h1Prod_ae (h2ToH1L v) (h2ToH1L v)] with x hx
    dsimp only [uu]; rw [hx, ← h2ValueL_apply v, sq]
  have huv'_ae : (h1DerivL uv : ℝ → ℝ) =ᵐ[volume] fun x ↦
      (h2DerivL v x) ^ 2 + h2ValueL v x * h2SecondDerivL v x := by
    filter_upwards [h1DerivL_h1Prod_ae (h2ToH1L v) (h2DerivToH1L v)] with x hx
    dsimp only [uv]
    rw [hx, h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L, ← h2ValueL_apply v, ← h2DerivL_apply v]
    ring
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • h1ValueL uu - h1DerivL uv) D_b,
    Lp.coeFn_sub ((1 / 2 : ℝ) • h1ValueL uu) (h1DerivL uv),
    Lp.coeFn_smul (1 / 2 : ℝ) (h1ValueL uu), hD_ae, huu_ae, huv'_ae, h2Momentum_ae v] with
    x ha hs hsm hD huu' huv' hm
  simp only [RCLike.inner_apply, conj_trivial]
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hD, huu', huv', hm]
  ring

/-- Weak convective pairing identity between `h2Momentum Φ` and `bFamilyFluxDeriv b (h2ToH1L v)`. -/
theorem inner_h2Momentum_bFamilyFluxDeriv_eq (b : ℝ) (Φ v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    -inner ℝ (h2Momentum Φ) (bFamilyFluxDeriv b (h2ToH1L v)) =
      (∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x * h2Momentum v x)) -
        (b - 1) * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2Momentum v x) := by
  rw [inner_h2Momentum_bFamilyFluxDeriv_eq_div b Φ v]
  let uu : W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h2ToH1L v) (h2ToH1L v)
  let dd : W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h2DerivToH1L v) (h2DerivToH1L v)
  have huu_ibp : inner ℝ (h2ValueL Φ) (h1DerivL uu) = -inner ℝ (h2DerivL Φ) (h1ValueL uu) := by
    rw [h2ValueL_apply Φ, h2DerivL_apply Φ, real_inner_comm (h1DerivL uu),
      inner_h1DerivL_eq_neg_inner uu (h2ToH1L Φ), real_inner_comm]
  have hdd_ibp : inner ℝ (h2ValueL Φ) (h1DerivL dd) = -inner ℝ (h2DerivL Φ) (h1ValueL dd) := by
    rw [h2ValueL_apply Φ, h2DerivL_apply Φ, real_inner_comm (h1DerivL dd),
      inner_h1DerivL_eq_neg_inner dd (h2ToH1L Φ), real_inner_comm]
  have huu_eq : inner ℝ (h2ValueL Φ) (h1DerivL uu) =
      2 * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2ValueL v x) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1DerivL_h1Prod_ae (h2ToH1L v) (h2ToH1L v)] with x hx
    dsimp only [uu]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, ← h2ValueL_apply v, ← h2DerivL_apply v]
    ring
  have hdd_eq : inner ℝ (h2ValueL Φ) (h1DerivL dd) =
      2 * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2SecondDerivL v x) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1DerivL_h1Prod_ae (h2DerivToH1L v) (h2DerivToH1L v)] with x hx
    dsimp only [dd]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L]
    ring
  have huu_r : inner ℝ (h2DerivL Φ) (h1ValueL uu) =
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueL_h1Prod_ae (h2ToH1L v) (h2ToH1L v)] with x hx
    dsimp only [uu]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, ← h2ValueL_apply v]
    ring
  have hdd_r : inner ℝ (h2DerivL Φ) (h1ValueL dd) =
      ∫ x : ℝ, h2DerivL Φ x * (h2DerivL v x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueL_h1Prod_ae (h2DerivToH1L v) (h2DerivToH1L v)] with x hx
    dsimp only [dd]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, h1ValueL_h2DerivToH1L]
    ring
  have hi_vm : Integrable (fun x : ℝ ↦ h2DerivL Φ x * (h2ValueL v x * h2Momentum v x)) volume :=
    (Lp.memLp (h2DerivL Φ)).integrable_mul
      ((Lp.memLp (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))).ae_eq
        ((lpInftyMulL2_ae (h2ToLInftyL v) (h2Momentum v)).trans
          ((h2ToLInftyL_ae_eq v).mul .rfl)))
  have hi_v2 : Integrable (fun x : ℝ ↦ h2DerivL Φ x * (h2ValueL v x) ^ 2) volume :=
    ((Lp.memLp (h2DerivL Φ)).integrable_mul (Lp.memLp (h1ValueL uu))).congr
      ((h1ValueL_h1Prod_ae (h2ToH1L v) (h2ToH1L v)).mono fun x hx ↦ by
        dsimp only [Pi.mul_apply, uu]; rw [hx, ← h2ValueL_apply v, sq])
  have hi_d2 : Integrable (fun x : ℝ ↦ h2DerivL Φ x * (h2DerivL v x) ^ 2) volume :=
    ((Lp.memLp (h2DerivL Φ)).integrable_mul (Lp.memLp (h1ValueL dd))).congr
      ((h1ValueL_h1Prod_ae (h2DerivToH1L v) (h2DerivToH1L v)).mono fun x hx ↦ by
        dsimp only [Pi.mul_apply, dd]; rw [hx, h1ValueL_h2DerivToH1L, sq])
  have hi_dv : Integrable (fun x : ℝ ↦ h2ValueL Φ x * (h2DerivL v x * h2ValueL v x)) volume :=
    (Lp.memLp (h2ValueL Φ)).integrable_mul
      ((Lp.memLp (lpInftyMulL2 (h2DerivToLInftyL v) (h2ValueL v))).ae_eq
        ((lpInftyMulL2_ae (h2DerivToLInftyL v) (h2ValueL v)).trans
          ((h2DerivToLInftyL_ae_eq v).mul .rfl)))
  have hi_ds :
      Integrable (fun x : ℝ ↦ h2ValueL Φ x * (h2DerivL v x * h2SecondDerivL v x)) volume :=
    (Lp.memLp (h2ValueL Φ)).integrable_mul
      ((Lp.memLp (lpInftyMulL2 (h2DerivToLInftyL v) (h2SecondDerivL v))).ae_eq
        ((lpInftyMulL2_ae (h2DerivToLInftyL v) (h2SecondDerivL v)).trans
          ((h2DerivToLInftyL_ae_eq v).mul .rfl)))
  have hm_split : ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2Momentum v x) =
      (∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2ValueL v x)) -
        ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2SecondDerivL v x) := by
    rw [← integral_sub hi_dv hi_ds]
    refine integral_congr_ae ((h2Momentum_ae v).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; ring
  have hdiv_split :
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x * h2Momentum v x +
        ((b - 1) / 2) * ((h2ValueL v x) ^ 2 - (h2DerivL v x) ^ 2)) =
      (∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x * h2Momentum v x)) +
        ((b - 1) / 2) * ((∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x) ^ 2) -
          ∫ x : ℝ, h2DerivL Φ x * (h2DerivL v x) ^ 2) := by
    have hr1 : Integrable (fun x : ℝ ↦
        ((b - 1) / 2) * (h2DerivL Φ x * (h2ValueL v x) ^ 2 -
          h2DerivL Φ x * (h2DerivL v x) ^ 2)) volume := (hi_v2.sub hi_d2).const_mul _
    rw [← integral_sub hi_v2 hi_d2, ← integral_const_mul, ← integral_add hi_vm hr1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hsub_uu : ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2ValueL v x) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, h2DerivL Φ x * (h2ValueL v x) ^ 2 := by linarith
  have hsub_dd : ∫ x : ℝ, h2ValueL Φ x * (h2DerivL v x * h2SecondDerivL v x) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, h2DerivL Φ x * (h2DerivL v x) ^ 2 := by linarith
  rw [hdiv_split, hm_split, hsub_uu, hsub_dd]
  ring

/-- Weak momentum evolution equation for `H²(ℝ)` solutions of the `b`-family equation:
`d/dt ∫ Φ m(t) = ∫ Φ' u(t) m(t) - (b - 1) ∫ Φ u'(t) m(t)` for every `Φ ∈ H²(ℝ)` and `t ≥ 0`. -/
theorem hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u s) x)
      ((∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u t) x * h2Momentum (u t) x)) -
        (b - 1) * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL (u t) x * h2Momentum (u t) x))
      (Ici 0) t := by
  have hsol := ((isWeakBFamilySolution_iff_hasDerivWithinAt_l2 b _).mp hw).2 t ht
  have hval : (fun s : ℝ ↦ h2ValueL (u s)) = fun s ↦ h1ValueL (h2ToH1L (u s)) :=
    funext fun s ↦ h2ValueL_apply (u s)
  rw [← hval] at hsol
  have hpair := hasDerivWithinAt_integral_l2_pairing
    (hasDerivWithinAt_const t (Ici (0 : ℝ)) (h2Momentum Φ)) hsol
  have hcongr : (fun s : ℝ ↦ ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u s) x) =
      fun s ↦ ∫ x : ℝ, h2Momentum Φ x * h2ValueL (u s) x :=
    funext fun s ↦ integral_h2ValueL_mul_h2Momentum_comm Φ (u s)
  have hderiv_eq : ∫ x : ℝ, (0 : Lp ℝ 2 volume) x * h2ValueL (u t) x +
        h2Momentum Φ x * (-bFamilyFluxDeriv b (h2ToH1L (u t))) x =
      (∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u t) x * h2Momentum (u t) x)) -
        (b - 1) * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL (u t) x * h2Momentum (u t) x) := by
    have h0 : (fun x : ℝ ↦ (0 : Lp ℝ 2 volume) x * h2ValueL (u t) x +
          h2Momentum Φ x * (-bFamilyFluxDeriv b (h2ToH1L (u t))) x) =ᵐ[volume]
        fun x ↦ -(h2Momentum Φ x * bFamilyFluxDeriv b (h2ToH1L (u t)) x) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 volume,
        Lp.coeFn_neg (bFamilyFluxDeriv b (h2ToH1L (u t)))] with x hz hn
      rw [hz, Pi.zero_apply, zero_mul, zero_add, hn, Pi.neg_apply, mul_neg]
    rw [integral_congr_ae h0, integral_neg]
    have hin : ∫ x : ℝ, h2Momentum Φ x * bFamilyFluxDeriv b (h2ToH1L (u t)) x =
        inner ℝ (h2Momentum Φ) (bFamilyFluxDeriv b (h2ToH1L (u t))) := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [hin]
    exact inner_h2Momentum_bFamilyFluxDeriv_eq b Φ (u t)
  rw [hcongr, ← hderiv_eq]
  exact hpair

/-- Divergence-form weak momentum evolution equation for `H²(ℝ)` solutions of the `b`-family:
`d/dt ∫ Φ m(t) = ∫ Φ' (u m + ((b - 1)/2) (u² - (u')²))`. -/
theorem hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum_div {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u s) x)
      (∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)))
      (Ici 0) t := by
  have hd := hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum hw Φ ht
  have heq : ((∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u t) x * h2Momentum (u t) x)) -
        (b - 1) * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL (u t) x * h2Momentum (u t) x)) =
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) := by
    have hin1 := inner_h2Momentum_bFamilyFluxDeriv_eq b Φ (u t)
    have hin2 := inner_h2Momentum_bFamilyFluxDeriv_eq_div b Φ (u t)
    exact hin1.symm.trans hin2
  rwa [heq] at hd

private lemma continuousOn_divMomentumPairing {b : ℝ} {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : ContinuousOn u (Ici 0)) (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ContinuousOn (fun r : ℝ ↦
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))) (Ici 0) := by
  let g : Wkp (volume : Measure ℝ) ⊤ 2 2 → Lp ℝ 2 (volume : Measure ℝ) := fun v ↦
    lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v - h2SecondDerivL v) +
      ((b - 1) / 2 : ℝ) • (lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v) -
        lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL v))
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Continuous.add ?_ (Continuous.const_smul (Continuous.sub ?_ ?_) ((b - 1) / 2 : ℝ))
    · exact lpInftyMulL2.continuous₂.comp
        (h2ToLInftyL.continuous.prodMk (h2ValueL.continuous.sub h2SecondDerivL.continuous))
    · exact lpInftyMulL2.continuous₂.comp (h2ToLInftyL.continuous.prodMk h2ValueL.continuous)
    · exact lpInftyMulL2.continuous₂.comp
        (h2DerivToLInftyL.continuous.prodMk h2DerivL.continuous)
  have heq : (fun r : ℝ ↦
      ∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))) =
      fun r : ℝ ↦ inner ℝ (h2DerivL Φ) (g (u r)) := by
    ext r
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (lpInftyMulL2 (h2ToLInftyL (u r))
          (h2ValueL (u r) - h2SecondDerivL (u r)))
        (((b - 1) / 2 : ℝ) • (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)) -
          lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r)))),
      Lp.coeFn_smul ((b - 1) / 2 : ℝ) (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)) -
        lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r))),
      Lp.coeFn_sub (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)))
        (lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r))),
      lpInftyMulL2_ae (h2ToLInftyL (u r)) (h2ValueL (u r) - h2SecondDerivL (u r)),
      lpInftyMulL2_ae (h2ToLInftyL (u r)) (h2ValueL (u r)),
      lpInftyMulL2_ae (h2DerivToLInftyL (u r)) (h2DerivL (u r)),
      h2ToLInftyL_ae_eq (u r), h2DerivToLInftyL_ae_eq (u r),
      h2Momentum_ae (u r), Lp.coeFn_sub (h2ValueL (u r)) (h2SecondDerivL (u r))] with
      x ha hs hsub hm1 hm2 hm3 hv hd hmom hs2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hm1, hm2, hm3,
      hv, hd, hs2, Pi.sub_apply, hmom]
    ring
  rw [heq]
  exact ((innerSL ℝ (h2DerivL Φ)).continuous.comp hg_cont).comp_continuousOn hu

/-- Integral form of the divergence-form weak momentum evolution on `[a, c] ⊆ [0, ∞)`. -/
theorem integral_h2ValueL_mul_h2Momentum_sub_eq_div {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∫ x : ℝ, h2ValueL Φ x * h2Momentum (u c) x) -
        (∫ x : ℝ, h2ValueL Φ x * h2Momentum (u a) x) =
      ∫ r in a..c, ∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)) := by
  let F : ℝ → ℝ := fun r ↦ ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u r) x
  let G : ℝ → ℝ := fun r ↦ ∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u r) x * h2Momentum (u r) x +
    ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_divMomentumPairing hu Φ
  have hF_cont : ContinuousOn F (Ici 0) := by
    have heq : F = fun r ↦ inner ℝ (h2ValueL Φ) (h2Momentum (u r)) := by
      ext r; rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [heq]
    exact ((innerSL ℝ (h2ValueL Φ)).continuous.comp continuous_h2Momentum).comp_continuousOn hu
  rcases le_total a c with hac | hca
  · have hsub : Icc a c ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
    have hG_ii : IntervalIntegrable G volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac]
      exact (hG_cont.mono hsub).integrableOn_Icc
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hac
      (hF_cont.mono hsub) ?_ hG_ii).symm
    intro r hr
    exact (hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum_div hw Φ
      (ha.trans hr.1.le)).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (ha.trans hr.1.le)))
  · have hsub : Icc c a ⊆ Ici 0 := fun _ hx ↦ hc.trans hx.1
    have hG_ii : IntervalIntegrable G volume c a := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hca]
      exact (hG_cont.mono hsub).integrableOn_Icc
    rw [intervalIntegral.integral_symm]
    have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hca
      (hF_cont.mono hsub) ?_ hG_ii
    · linarith
    · intro r hr
      exact (hasDerivWithinAt_integral_h2ValueL_mul_h2Momentum_div hw Φ
        (hc.trans hr.1.le)).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr (hc.trans hr.1.le)))

/-- Integral form of the weak momentum evolution identity on `[a, c] ⊆ [0, ∞)`. -/
theorem integral_h2ValueL_mul_h2Momentum_sub_eq {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (Φ : Wkp (volume : Measure ℝ) ⊤ 2 2) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∫ x : ℝ, h2ValueL Φ x * h2Momentum (u c) x) -
        (∫ x : ℝ, h2ValueL Φ x * h2Momentum (u a) x) =
      ∫ r in a..c, ((∫ x : ℝ, h2DerivL Φ x * (h2ValueL (u r) x * h2Momentum (u r) x)) -
        (b - 1) * ∫ x : ℝ, h2ValueL Φ x * (h2DerivL (u r) x * h2Momentum (u r) x)) := by
  rw [integral_h2ValueL_mul_h2Momentum_sub_eq_div hu hw Φ ha hc]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  exact (inner_h2Momentum_bFamilyFluxDeriv_eq_div b Φ (u r)).symm.trans
    (inner_h2Momentum_bFamilyFluxDeriv_eq b Φ (u r))

/-! ### `C¹` and Morrey `C^{0,1/2}` regularity of `H²(ℝ)` canonical representatives -/

/-- The canonical Morrey representative of `h2ToH1L v` is everywhere differentiable with
classical derivative equal to the canonical Morrey representative of `h2DerivToH1L v`. -/
theorem hasDerivAt_morreyRepresentative_h2ToH1L (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    HasDerivAt
      (W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v)
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))
      (W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v)
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x) x := by
  change HasDerivAt (W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two)
    (W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two x) x
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hu_cont : Continuous uRep :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  have hv_cont : Continuous vRep :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hw := (hasWeakLineDerivOn_h1ValueL (h2ToH1L v)).mono
    (Ω' := ⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩) (fun _ _ ↦ trivial)
  have hae : (h1ValueL (h2ToH1L v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x - 1) (x + 1))] uRep := by
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two
    refine (h1.mono fun y hy ↦ ?_).filter_mono (ae_mono Measure.restrict_le_self)
    change (W1p.value (h2ToH1L v) : ℝ → ℝ) y = uRep y at hy
    rwa [← coeFn_h1ValueL (h2ToH1L v) y] at hy
  have hwd : HasWeakLineDerivOn volume ⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩
      (h1ValueL (h2ToH1L v)) vRep 1 := by
    refine hw.congr_ae_deriv ?_
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2DerivToH1L v) finrank_real_lt_two
    refine (h1.mono fun y hy ↦ ?_).filter_mono (ae_mono Measure.restrict_le_self)
    change (W1p.value (h2DerivToH1L v) : ℝ → ℝ) y = vRep y at hy
    rw [← coeFn_h1ValueL (h2DerivToH1L v) y, h1ValueL_h2DerivToH1L, h2DerivL_apply] at hy
    exact hy
  have hint : IntegrableOn vRep (Ioo (x - 1) (x + 1)) :=
    (hv_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hprim : ∀ y ∈ Ioo (x - 1) (x + 1), uRep y = uRep (x - 1) + ∫ r in (x - 1)..y, vRep r := by
    intro y hy
    have hsub := hwd.integral_eq_sub hint hu_cont.continuousOn hae
      (mem_Icc.mpr ⟨le_rfl, by linarith⟩) (Ioo_subset_Icc_self hy)
    linarith
  have hd : HasDerivAt (fun y ↦ uRep (x - 1) + ∫ r in (x - 1)..y, vRep r) (vRep x) x :=
    ((hv_cont.integral_hasStrictDerivAt (x - 1) x).hasDerivAt).const_add _
  exact hd.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
    fun y hy ↦ hprim y hy)

/-- Uniform Morrey `C^{0,1/2}` estimate for `u'` of an `H²(ℝ)` element: there exists `C ≥ 0`
such that `|u'(x) - u'(y)| ≤ C * ‖u''‖_{L²} * |x - y| ^ (1 / 2)` everywhere on `ℝ`. -/
theorem exists_const_morreyRepresentative_h2DerivToH1L_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x y : ℝ),
      |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v)
            (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x -
          W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v)
            (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) y| ≤
        C * ‖h2SecondDerivL v‖ * |x - y| ^ (1 / 2 : ℝ) := by
  let C₀ : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ ℝ + 1) /
      (Module.finrank ℝ ℝ * (volume : Measure ℝ).real (Metric.ball 0 1)) *
    (Module.finrank ℝ ℝ * (volume : Measure ℝ).real (Metric.ball 0 1) * ((2 : ℝ≥0) - 1) /
      ((2 : ℝ≥0) - Module.finrank ℝ ℝ)) ^ (1 - 1 / ((2 : ℝ≥0) : ℝ)) *
      2 ^ (1 - Module.finrank ℝ ℝ / ((2 : ℝ≥0) : ℝ)))
  refine ⟨C₀, C₀.coe_nonneg, fun v x y ↦ ?_⟩
  change |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two x -
      W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two y| ≤ _
  have hh := W1p.holderWith_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    (h2DerivToH1L v) finrank_real_lt_two
  have hed := hh.edist_le x y
  have hgrad : ‖W1p.gradient (h2DerivToH1L v)‖₊ = ‖h2SecondDerivL v‖₊ := by
    have hn : ‖W1p.gradient (h2DerivToH1L v)‖ = ‖h2SecondDerivL v‖ := by
      rw [← norm_h1DerivL, h1DerivL_h2DerivToH1L]
    ext; simpa only [coe_nnNorm] using hn
  have hexp : ((1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0) : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by
    norm_num
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs,
    Real.eNorm_eq_ofReal_abs] at hed
  change ENNReal.ofReal
      |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two x -
        W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two y| ≤
    ((C₀ * ‖W1p.gradient (h2DerivToH1L v)‖₊ : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal |x - y| ^ ((1 - (Module.finrank ℝ ℝ : ℝ≥0) / (2 : ℝ≥0) : ℝ≥0) : ℝ) at hed
  rw [hexp] at hed
  have hC_eq : ((C₀ * ‖W1p.gradient (h2DerivToH1L v)‖₊ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((C₀ : ℝ) * ‖h2SecondDerivL v‖) := by
    rw [hgrad, ENNReal.coe_mul, ENNReal.ofReal_mul C₀.coe_nonneg, ofReal_norm,
      ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hC_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

/-- Taylor remainder bound for `H²(ℝ)` representatives:
`|u(x) - u(y) - u'(x) * (x - y)| ≤ C * ‖u''‖_{L²} * |x - y| ^ (3 / 2)` everywhere on `ℝ`. -/
theorem exists_const_morreyRepresentative_h2ToH1L_taylor_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x y : ℝ),
      |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v)
            (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x -
          W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v)
            (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) y -
          W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v)
            (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x * (x - y)| ≤
        C * ‖h2SecondDerivL v‖ * |x - y| ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_morreyRepresentative_h2DerivToH1L_sub_le
  refine ⟨C, hC0, fun v x y ↦ ?_⟩
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hv_cont : Continuous vRep :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hftc : uRep x - uRep y = ∫ r in y..x, vRep r := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_morreyRepresentative_h2ToH1L v r) (hv_cont.intervalIntegrable y x)
  have hsub : uRep x - uRep y - vRep x * (x - y) = ∫ r in y..x, (vRep r - vRep x) := by
    rw [hftc, intervalIntegral.integral_sub (hv_cont.intervalIntegrable y x)
      (intervalIntegrable_const), intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  change |uRep x - uRep y - vRep x * (x - y)| ≤ _
  rw [hsub]
  have hbound : ∀ r ∈ uIcc y x,
      |vRep r - vRep x| ≤ C * ‖h2SecondDerivL v‖ * |x - y| ^ (1 / 2 : ℝ) :=
    fun r hr ↦ by
    have hrx : |r - x| ≤ |x - y| := by
      rcases le_total y x with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hr.2)]
        linarith [hr.1]
      · rw [uIcc_of_ge hle, mem_Icc] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2]
    calc |vRep r - vRep x| ≤ C * ‖h2SecondDerivL v‖ * |r - x| ^ (1 / 2 : ℝ) := hC v r x
      _ ≤ C * ‖h2SecondDerivL v‖ * |x - y| ^ (1 / 2 : ℝ) := by
          gcongr
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦ vRep r - vRep x)
    (a := y) (b := x) (C := C * ‖h2SecondDerivL v‖ * |x - y| ^ (1 / 2 : ℝ)) fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using hbound r (uIoc_subset_uIcc hr)
  rw [Real.norm_eq_abs] at hint
  calc |∫ r in y..x, (vRep r - vRep x)|
      ≤ C * ‖h2SecondDerivL v‖ * |x - y| ^ (1 / 2 : ℝ) * |x - y| := hint
    _ = C * ‖h2SecondDerivL v‖ * (|x - y| ^ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = C * ‖h2SecondDerivL v‖ * |x - y| ^ (3 / 2 : ℝ) := by
        rcases eq_or_ne |x - y| 0 with h0 | hne
        · simp [h0]
        · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) hne.symm)]
          norm_num

private lemma abs_continuous_le_of_ae_eq_lInfty {f : ℝ → ℝ} (hf : Continuous f)
    {g : Lp ℝ ⊤ (volume : Measure ℝ)} (hae : f =ᵐ[volume] (g : ℝ → ℝ)) (x : ℝ) :
    |f x| ≤ ‖g‖ := by
  have hle_ae : ∀ᵐ y ∂volume, f y ≤ ‖g‖ ∧ -‖g‖ ≤ f y := by
    have hbd := ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := volume)
    filter_upwards [hae, hbd] with y hy hyb
    have hy' : ENNReal.ofReal |f y| ≤ ‖g‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      simpa only [hy, Real.eNorm_eq_ofReal_abs] using hyb
    have htr := ENNReal.toReal_mono eNorm_ne_top hy'
    rw [ENNReal.toReal_ofReal (abs_nonneg _), toReal_eNorm] at htr
    exact abs_le.mp htr |>.symm
  have hclosed_le : ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q →
      (∀ᵐ y ∂volume, p y ≤ q y) → ∀ y : ℝ, p y ≤ q y := fun {p q} hp hq hpq y ↦ by
    have hset : {z : ℝ | p z ≤ q z} = univ :=
      (isClosed_le hp hq).closure_eq.symm.trans (Measure.dense_of_ae (μ := volume) hpq).closure_eq
    have hy : y ∈ ({z : ℝ | p z ≤ q z} : Set ℝ) := hset ▸ trivial
    exact hy
  exact abs_le.mpr
    ⟨hclosed_le continuous_const hf (hle_ae.mono fun _ h ↦ h.2) x,
     hclosed_le hf continuous_const (hle_ae.mono fun _ h ↦ h.1) x⟩

/-- Uniform `L^∞` bound on the canonical Morrey representative of `h2ToH1L v`. -/
theorem abs_morreyRepresentative_h2ToH1L_le (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v)
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x| ≤
      ‖h2ToLInftyL v‖ := by
  change |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two x| ≤ _
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  have hu_cont : Continuous uRep :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  have hae : uRep =ᵐ[volume] (h2ToLInftyL v : ℝ → ℝ) := by
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two
    have h2 : (h2ValueL v : ℝ → ℝ) =ᵐ[volume] uRep := by
      refine h1.mono fun y hy ↦ ?_
      change (W1p.value (h2ToH1L v) : ℝ → ℝ) y = uRep y at hy
      rwa [← coeFn_h1ValueL (h2ToH1L v) y, ← h2ValueL_apply v] at hy
    exact h2.symm.trans (h2ToLInftyL_ae_eq v).symm
  exact abs_continuous_le_of_ae_eq_lInfty hu_cont hae x

/-- Uniform `L^∞` bound on the canonical Morrey representative of `h2DerivToH1L v`. -/
theorem abs_morreyRepresentative_h2DerivToH1L_le (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v)
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) x| ≤
      ‖h2DerivToLInftyL v‖ := by
  change |W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two x| ≤ _
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hv_cont : Continuous vRep :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hae : vRep =ᵐ[volume] (h2DerivToLInftyL v : ℝ → ℝ) := by
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2DerivToH1L v) finrank_real_lt_two
    have h2 : (h2DerivL v : ℝ → ℝ) =ᵐ[volume] vRep := by
      refine h1.mono fun y hy ↦ ?_
      change (W1p.value (h2DerivToH1L v) : ℝ → ℝ) y = vRep y at hy
      rwa [← coeFn_h1ValueL (h2DerivToH1L v) y, h1ValueL_h2DerivToH1L] at hy
    exact h2.symm.trans (h2DerivToLInftyL_ae_eq v).symm
  exact abs_continuous_le_of_ae_eq_lInfty hv_cont hae x

end Papers.arxiv_2408_07043
