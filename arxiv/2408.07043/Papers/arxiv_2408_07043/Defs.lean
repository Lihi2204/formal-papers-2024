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

public import PaperLib.Analysis.PDE.RealLineHelmholtz.Basic
public import PaperLib.Analysis.PDE.RealLineHelmholtz.Weights
public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Definitions, Flux Operators, Integration by Parts, and Weak Formulation for the `b`-Family

This file defines the canonical set-restricted `L¹`, `L²`, `H¹`, and `W^{1,p}` norms on subsets of
`ℝ`, the nonlocal `b`-family density, Helmholtz potential, flux, and weak flux derivative on
`H¹(ℝ)` (with continuity into `L²(ℝ)` and `L¹(ℝ)`), weak and bounded-weight integration-by-parts
identities, and the 2D spacetime distributional weak solution predicate `IsWeakBFamilySolution`
(with Camassa–Holm `b = 2` and Degasperis–Procesi `b = 3` specializations `IsWeakCHSolution` and
`IsWeakDPSolution`).

## Main declarations

* `Papers.«arxiv-2408.07043».l1SetNorm`, `Papers.«arxiv-2408.07043».l2SetNormSq`,
  `Papers.«arxiv-2408.07043».l2SetNorm`, `Papers.«arxiv-2408.07043».h1SetNormSq`,
  `Papers.«arxiv-2408.07043».h1SetNorm`, `Papers.«arxiv-2408.07043».w1pSetELpNorm`,
  `Papers.«arxiv-2408.07043».w1pSetNorm`
* `Papers.«arxiv-2408.07043».bFamilyDensity`, `Papers.«arxiv-2408.07043».bFamilyPotential`,
  `Papers.«arxiv-2408.07043».bFamilyDerivPotential`, `Papers.«arxiv-2408.07043».bFamilyFlux`,
  `Papers.«arxiv-2408.07043».bFamilyFluxDeriv`, `Papers.«arxiv-2408.07043».bFamilyFluxDerivL1`,
  `Papers.«arxiv-2408.07043».h1ValueL1`
* `Papers.«arxiv-2408.07043».integral_deriv_mul_bFamilyFlux`,
  `Papers.«arxiv-2408.07043».integral_h1DerivL_mul_bFamilyFlux`,
  `Papers.«arxiv-2408.07043».integral_mul_bFamilyFluxDeriv_of_hasDerivAt`
* `Papers.«arxiv-2408.07043».IsWeakBFamilySolution`,
  `Papers.«arxiv-2408.07043».IsWeakCHSolution`,
  `Papers.«arxiv-2408.07043».IsConservativeCHSolution`,
  `Papers.«arxiv-2408.07043».IsWeakDPSolution`

## Source correspondence

* `preprint.tex`: `\eqref{CH}`, `\eqref{DP}`, `\eqref{bfam}`, and
  `\eqref{Ib}`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Set-restricted norms on `ℝ` -/

/-- The `L¹(S)` norm `∫ x in S, |f x|` of a function `f : ℝ → ℝ`. -/
def l1SetNorm (S : Set ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in S, |f x|

/-- Definitional formula for `Papers.«arxiv-2408.07043».l1SetNorm`. -/
theorem l1SetNorm_def (S : Set ℝ) (f : ℝ → ℝ) : l1SetNorm S f = ∫ x in S, |f x| := by
  unfold l1SetNorm; rfl

theorem l1SetNorm_nonneg (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ l1SetNorm S f :=
  setIntegral_nonneg_of_ae (.of_forall fun _ ↦ abs_nonneg _)

theorem l1SetNorm_le_integral_abs {S : Set ℝ} {f : ℝ → ℝ} (hf : Integrable f volume) :
    l1SetNorm S f ≤ ∫ x : ℝ, |f x| := by
  rw [l1SetNorm_def]
  exact setIntegral_le_integral hf.abs (.of_forall fun _ ↦ abs_nonneg _)

theorem l1SetNorm_le_mul_integral_of_weight {S : Set ℝ} (hS : MeasurableSet S)
    {f w : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_nn : 0 ≤ᵐ[volume] f) (hf : Integrable f volume)
    (hw_nn : ∀ x : ℝ, 0 ≤ w x) (hw_ge : ∀ x ∈ S, δ ≤ w x)
    (hwf : Integrable (fun x : ℝ ↦ w x * f x) volume) :
    l1SetNorm S f ≤ δ⁻¹ * ∫ x : ℝ, w x * f x := by
  rw [l1SetNorm_def]
  have hle_S : ∫ x in S, |f x| ≤ ∫ x in S, δ⁻¹ * (w x * f x) := by
    refine setIntegral_mono_ae_restrict hf.abs.integrableOn (hwf.integrableOn.const_mul δ⁻¹) ?_
    filter_upwards [ae_restrict_of_ae hf_nn, ae_restrict_mem hS] with x hx_nn hxS
    rw [abs_of_nonneg hx_nn]
    calc f x = δ⁻¹ * (δ * f x) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (w x * f x) := by gcongr; exact hw_ge x hxS
  have hnonneg : 0 ≤ᵐ[volume] fun x ↦ δ⁻¹ * (w x * f x) := by
    filter_upwards [hf_nn] with y hy
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg (hw_nn y) hy)
  calc ∫ x in S, |f x| ≤ ∫ x in S, δ⁻¹ * (w x * f x) := hle_S
    _ ≤ ∫ x : ℝ, δ⁻¹ * (w x * f x) := setIntegral_le_integral (hwf.const_mul δ⁻¹) hnonneg
    _ = δ⁻¹ * ∫ x : ℝ, w x * f x := integral_const_mul _ _

/-- The squared `L²(S)` norm `∫ x in S, (f x) ^ 2` of an element `f ∈ L²(ℝ)`. -/
def l2SetNormSq (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ := ∫ x in S, (f x) ^ 2

/-- Definitional formula for `Papers.«arxiv-2408.07043».l2SetNormSq`. -/
theorem l2SetNormSq_def (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    l2SetNormSq S f = ∫ x in S, (f x) ^ 2 := by
  unfold l2SetNormSq; rfl

theorem l2SetNormSq_nonneg (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ l2SetNormSq S f :=
  setIntegral_nonneg_of_ae (.of_forall fun _ ↦ sq_nonneg _)

/-- The `L²(S)` norm `√(∫ x in S, (f x) ^ 2)` of an element `f ∈ L²(ℝ)`. -/
def l2SetNorm (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (l2SetNormSq S f)

/-- Definitional formula for `Papers.«arxiv-2408.07043».l2SetNorm`. -/
theorem l2SetNorm_def (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    l2SetNorm S f = Real.sqrt (l2SetNormSq S f) := by
  unfold l2SetNorm; rfl

theorem l2SetNorm_nonneg (S : Set ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : 0 ≤ l2SetNorm S f :=
  Real.sqrt_nonneg _

/-- The squared `H¹(S)` norm `∫ x in S, (u x) ^ 2 + (u' x) ^ 2` for `u ∈ H¹(ℝ)`. -/
def h1SetNormSq (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : ℝ :=
  ∫ x in S, (h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2

/-- Definitional formula for `Papers.«arxiv-2408.07043».h1SetNormSq`. -/
theorem h1SetNormSq_def (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1SetNormSq S u = ∫ x in S, (h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2 := by
  unfold h1SetNormSq; rfl

theorem h1SetNormSq_nonneg (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    0 ≤ h1SetNormSq S u :=
  setIntegral_nonneg_of_ae (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The `H¹(S)` norm `√(∫ x in S, (u x) ^ 2 + (u' x) ^ 2)` for `u ∈ H¹(ℝ)`. -/
def h1SetNorm (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : ℝ :=
  Real.sqrt (h1SetNormSq S u)

/-- Definitional formula for `Papers.«arxiv-2408.07043».h1SetNorm`. -/
theorem h1SetNorm_def (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1SetNorm S u = Real.sqrt (h1SetNormSq S u) := by
  unfold h1SetNorm; rfl

theorem h1SetNorm_nonneg (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : 0 ≤ h1SetNorm S u :=
  Real.sqrt_nonneg _

theorem integrable_lp_two_sq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) volume :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem integrable_h1ValueL_sq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ (h1ValueL u x) ^ 2) volume :=
  integrable_lp_two_sq (h1ValueL u)

theorem integrable_h1DerivL_sq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ (h1DerivL u x) ^ 2) volume :=
  integrable_lp_two_sq (h1DerivL u)

theorem l2SetNormSq_le_mul_integral_of_weight {S : Set ℝ} (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) {w : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw_nn : ∀ x : ℝ, 0 ≤ w x) (hw_ge : ∀ x ∈ S, δ ≤ w x)
    (hwf : Integrable (fun x : ℝ ↦ w x * (f x) ^ 2) volume) :
    l2SetNormSq S f ≤ δ⁻¹ * ∫ x : ℝ, w x * (f x) ^ 2 := by
  rw [l2SetNormSq_def]
  have hle_S : ∫ x in S, (f x) ^ 2 ≤ ∫ x in S, δ⁻¹ * (w x * (f x) ^ 2) := by
    refine setIntegral_mono_ae_restrict (integrable_lp_two_sq f).integrableOn
      (hwf.integrableOn.const_mul δ⁻¹) ?_
    filter_upwards [ae_restrict_mem hS] with x hxS
    calc (f x) ^ 2 = δ⁻¹ * (δ * (f x) ^ 2) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (w x * (f x) ^ 2) := by gcongr; exact hw_ge x hxS
  calc ∫ x in S, (f x) ^ 2 ≤ ∫ x in S, δ⁻¹ * (w x * (f x) ^ 2) := hle_S
    _ ≤ ∫ x : ℝ, δ⁻¹ * (w x * (f x) ^ 2) :=
      setIntegral_le_integral (hwf.const_mul δ⁻¹)
        (.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg (hw_nn x) (sq_nonneg _)))
    _ = δ⁻¹ * ∫ x : ℝ, w x * (f x) ^ 2 := integral_const_mul _ _

theorem h1SetNormSq_le_mul_integral_of_weight {S : Set ℝ} (hS : MeasurableSet S)
    (u : W1p (volume : Measure ℝ) ⊤ 2) {w : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw_nn : ∀ x : ℝ, 0 ≤ w x) (hw_ge : ∀ x ∈ S, δ ≤ w x)
    (hwu : Integrable (fun x : ℝ ↦ w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) volume) :
    h1SetNormSq S u ≤
      δ⁻¹ * ∫ x : ℝ, w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2) := by
  rw [h1SetNormSq_def]
  have hu := (integrable_h1ValueL_sq u).add (integrable_h1DerivL_sq u)
  have hle_S : ∫ x in S, (h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2 ≤
      ∫ x in S, δ⁻¹ * (w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) := by
    refine setIntegral_mono_ae_restrict hu.integrableOn (hwu.integrableOn.const_mul δ⁻¹) ?_
    filter_upwards [ae_restrict_mem hS] with x hxS
    calc (h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2
        = δ⁻¹ * (δ * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) := by
          gcongr; exact hw_ge x hxS
  calc ∫ x in S, (h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2
      ≤ ∫ x in S, δ⁻¹ * (w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) := hle_S
    _ ≤ ∫ x : ℝ, δ⁻¹ * (w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2)) :=
        setIntegral_le_integral (hwu.const_mul δ⁻¹) (.of_forall fun x ↦
          mul_nonneg (inv_nonneg.mpr hδ.le)
            (mul_nonneg (hw_nn x) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    _ = δ⁻¹ * ∫ x : ℝ, w x * ((h1ValueL u x) ^ 2 + (h1DerivL u x) ^ 2) := integral_const_mul _ _

/-- Extended `W^{1,p}(S)` seminorm `‖u‖_{L^p(S)} + ‖u'‖_{L^p(S)}` in `ℝ≥0∞`. -/
def w1pSetELpNorm (p : ℝ≥0∞) (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : ℝ≥0∞ :=
  eLpNorm (h1ValueL u) p (volume.restrict S) + eLpNorm (h1DerivL u) p (volume.restrict S)

/-- Definitional formula for `Papers.«arxiv-2408.07043».w1pSetELpNorm`. -/
theorem w1pSetELpNorm_def (p : ℝ≥0∞) (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    w1pSetELpNorm p S u =
      eLpNorm (h1ValueL u) p (volume.restrict S) + eLpNorm (h1DerivL u) p (volume.restrict S) := by
  unfold w1pSetELpNorm; rfl

/-- Real-valued `W^{1,p}(S)` norm `‖u‖_{L^p(S)} + ‖u'‖_{L^p(S)}`. -/
def w1pSetNorm (p : ℝ≥0∞) (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) : ℝ :=
  (eLpNorm (h1ValueL u) p (volume.restrict S)).toReal +
    (eLpNorm (h1DerivL u) p (volume.restrict S)).toReal

/-- Definitional formula for `Papers.«arxiv-2408.07043».w1pSetNorm`. -/
theorem w1pSetNorm_def (p : ℝ≥0∞) (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    w1pSetNorm p S u =
      (eLpNorm (h1ValueL u) p (volume.restrict S)).toReal +
        (eLpNorm (h1DerivL u) p (volume.restrict S)).toReal := by
  unfold w1pSetNorm; rfl

theorem w1pSetNorm_nonneg (p : ℝ≥0∞) (S : Set ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    0 ≤ w1pSetNorm p S u :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem w1pSetNorm_eq_toReal {p : ℝ≥0∞} {S : Set ℝ} {u : W1p (volume : Measure ℝ) ⊤ 2}
    (h1 : eLpNorm (h1ValueL u) p (volume.restrict S) ≠ ⊤)
    (h2 : eLpNorm (h1DerivL u) p (volume.restrict S) ≠ ⊤) :
    w1pSetNorm p S u = (w1pSetELpNorm p S u).toReal := by
  rw [w1pSetNorm_def, w1pSetELpNorm_def, ENNReal.toReal_add h1 h2]

theorem tendsto_w1pSetNorm_zero_of_tendsto_eLpNorm {f : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    {S : ℝ → Set ℝ} {p : ℝ≥0∞}
    (hlim : Tendsto (fun t ↦ w1pSetELpNorm p (S t) (f t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ w1pSetNorm p (S t) (f t)) atTop (𝓝 0) := by
  have hev : (fun t ↦ w1pSetNorm p (S t) (f t)) =ᶠ[atTop]
      fun t ↦ (w1pSetELpNorm p (S t) (f t)).toReal := by
    filter_upwards [hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with t ht
    have hlt : w1pSetELpNorm p (S t) (f t) < ⊤ := ht.trans ENNReal.one_lt_top
    rw [w1pSetELpNorm_def, ENNReal.add_lt_top] at hlt
    exact w1pSetNorm_eq_toReal hlt.1.ne hlt.2.ne
  have htr : Tendsto (fun t ↦ (w1pSetELpNorm p (S t) (f t)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim
  exact htr.congr' hev.symm

/-! ### Nonlocal `b`-family density, potential, flux, and derivative -/

/-- Nonlocal energy density `(b / 2) u² + ((3 - b) / 2) (u')²` for the `b`-family. -/
def bFamilyDensity (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  (b / 2) * (h1ValueL v x) ^ 2 + ((3 - b) / 2) * (h1DerivL v x) ^ 2

/-- Definitional formula for `Papers.«arxiv-2408.07043».bFamilyDensity`. -/
theorem bFamilyDensity_def (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    bFamilyDensity b v x = (b / 2) * (h1ValueL v x) ^ 2 + ((3 - b) / 2) * (h1DerivL v x) ^ 2 := by
  unfold bFamilyDensity; rfl

theorem bFamilyDensity_nonneg {b : ℝ} (hb0 : 0 ≤ b) (hb3 : b ≤ 3)
    (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    0 ≤ bFamilyDensity b v x := by
  rw [bFamilyDensity_def]
  have h1 : 0 ≤ b / 2 := by linarith
  have h2 : 0 ≤ (3 - b) / 2 := by linarith
  positivity

theorem bFamilyDensity_ge_min_mul (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    min (b / 2) ((3 - b) / 2) * ((h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2) ≤
      bFamilyDensity b v x := by
  rw [bFamilyDensity_def, mul_add]
  have h1 : min (b / 2) ((3 - b) / 2) * (h1ValueL v x) ^ 2 ≤ (b / 2) * (h1ValueL v x) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (b / 2) ((3 - b) / 2) * (h1DerivL v x) ^ 2 ≤
      ((3 - b) / 2) * (h1DerivL v x) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

theorem integrable_bFamilyDensity (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (bFamilyDensity b v) volume :=
  ((integrable_h1ValueL_sq v).const_mul (b / 2)).add
    ((integrable_h1DerivL_sq v).const_mul ((3 - b) / 2))

private lemma inner_abs_lp_mul_le (a b : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, |a x| * |b x| ≤ ‖a‖ * ‖b‖ := by
  let a' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp a).norm.toLp fun x ↦ ‖a x‖
  let b' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp b).norm.toLp fun x ↦ ‖b x‖
  have ha_eq : ‖a'‖ = ‖a‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ (a x : ℝ)) (Lp.aestronglyMeasurable a)]
  have hb_eq : ‖b'‖ = ‖b‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ (b x : ℝ)) (Lp.aestronglyMeasurable b)]
  have heq : inner ℝ a' b' = ∫ x : ℝ, |a x| * |b x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x ha hb
    rw [ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← heq, ← ha_eq, ← hb_eq]
  exact real_inner_le_norm a' b'

private lemma integral_sq_sub_le (a c : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, |a x ^ 2 - c x ^ 2| ≤ (‖a‖ + ‖c‖) * ‖a - c‖ := by
  have hint : Integrable (fun x : ℝ ↦ |(a - c) x| * |(a + c) x|) volume :=
    (Lp.memLp (a - c)).norm.integrable_mul (Lp.memLp (a + c)).norm
  have hle : ∫ x : ℝ, |a x ^ 2 - c x ^ 2| ≤ ∫ x : ℝ, |(a - c) x| * |(a + c) x| := by
    refine integral_mono_ae ((integrable_lp_two_sq a).sub (integrable_lp_two_sq c)).abs hint ?_
    filter_upwards [Lp.coeFn_sub a c, Lp.coeFn_add a c] with x hs ha
    rw [hs, ha, Pi.sub_apply, Pi.add_apply, ← abs_mul,
      show (a x - c x) * (a x + c x) = a x ^ 2 - c x ^ 2 by ring]
  refine hle.trans ((inner_abs_lp_mul_le (a - c) (a + c)).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_add_le a c) (norm_nonneg (a - c))

theorem integral_norm_bFamilyDensity_sub_le (b : ℝ) (v₁ v₂ : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |bFamilyDensity b v₁ x - bFamilyDensity b v₂ x| ≤
      (|b / 2| + |(3 - b) / 2|) * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
  have hv_int : Integrable (fun x : ℝ ↦ |(h1ValueL v₁ x) ^ 2 - (h1ValueL v₂ x) ^ 2|) volume :=
    ((integrable_h1ValueL_sq v₁).sub (integrable_h1ValueL_sq v₂)).abs
  have hd_int : Integrable (fun x : ℝ ↦ |(h1DerivL v₁ x) ^ 2 - (h1DerivL v₂ x) ^ 2|) volume :=
    ((integrable_h1DerivL_sq v₁).sub (integrable_h1DerivL_sq v₂)).abs
  have hcs_v : ∫ x : ℝ, |(h1ValueL v₁ x) ^ 2 - (h1ValueL v₂ x) ^ 2| ≤
      (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
    refine (integral_sq_sub_le (h1ValueL v₁) (h1ValueL v₂)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (add_le_add (norm_h1ValueL_le v₁) (norm_h1ValueL_le v₂)) (norm_h1ValueL_le _)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs_d : ∫ x : ℝ, |(h1DerivL v₁ x) ^ 2 - (h1DerivL v₂ x) ^ 2| ≤
      (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
    refine (integral_sq_sub_le (h1DerivL v₁) (h1DerivL v₂)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (add_le_add (norm_h1DerivL_le v₁) (norm_h1DerivL_le v₂)) (norm_h1DerivL_le _)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 : ∫ x : ℝ, |bFamilyDensity b v₁ x - bFamilyDensity b v₂ x| ≤
      |b / 2| * (∫ x : ℝ, |(h1ValueL v₁ x) ^ 2 - (h1ValueL v₂ x) ^ 2|) +
        |(3 - b) / 2| * (∫ x : ℝ, |(h1DerivL v₁ x) ^ 2 - (h1DerivL v₂ x) ^ 2|) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hv_int.const_mul _) (hd_int.const_mul _)]
    refine integral_mono ((integrable_bFamilyDensity b v₁).sub
      (integrable_bFamilyDensity b v₂)).abs ((hv_int.const_mul _).add (hd_int.const_mul _)) ?_
    intro x
    have heq1 : bFamilyDensity b v₁ x - bFamilyDensity b v₂ x =
        (b / 2) * ((h1ValueL v₁ x) ^ 2 - (h1ValueL v₂ x) ^ 2) +
          ((3 - b) / 2) * ((h1DerivL v₁ x) ^ 2 - (h1DerivL v₂ x) ^ 2) := by
      rw [bFamilyDensity_def, bFamilyDensity_def]; ring
    dsimp only
    rw [heq1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  calc ∫ x : ℝ, |bFamilyDensity b v₁ x - bFamilyDensity b v₂ x|
      ≤ |b / 2| * (∫ x : ℝ, |(h1ValueL v₁ x) ^ 2 - (h1ValueL v₂ x) ^ 2|) +
          |(3 - b) / 2| * (∫ x : ℝ, |(h1DerivL v₁ x) ^ 2 - (h1DerivL v₂ x) ^ 2|) := h1
    _ ≤ |b / 2| * ((‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖) + |(3 - b) / 2| * ((‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hcs_v (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hcs_d (abs_nonneg _))
    _ = (|b / 2| + |(3 - b) / 2|) * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by ring

/-- Nonlocal potential `G * ((b/2) u² + ((3-b)/2) (u')²)`. -/
def bFamilyPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  helmholtzConv1D (bFamilyDensity b v) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».bFamilyPotential`. -/
theorem bFamilyPotential_def (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    bFamilyPotential b v x = helmholtzConv1D (bFamilyDensity b v) x := by
  unfold bFamilyPotential; rfl

/-- Spatial derivative `G' * ((b/2) u² + ((3-b)/2) (u')²)` of the nonlocal potential. -/
def bFamilyDerivPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  helmholtzDerivConv1D (bFamilyDensity b v) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».bFamilyDerivPotential`. -/
theorem bFamilyDerivPotential_def (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    bFamilyDerivPotential b v x = helmholtzDerivConv1D (bFamilyDensity b v) x := by
  unfold bFamilyDerivPotential; rfl

/-- Full nonlocal `b`-family flux `(1/2) u² + G((b/2) u² + ((3-b)/2) (u')²)`. -/
def bFamilyFlux (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 + bFamilyPotential b v x

/-- Definitional formula for `Papers.«arxiv-2408.07043».bFamilyFlux`. -/
theorem bFamilyFlux_def (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    bFamilyFlux b v x = (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 + bFamilyPotential b v x := by
  unfold bFamilyFlux; rfl

theorem integrable_bFamilyPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (bFamilyPotential b v) volume :=
  memLp_one_iff_integrable.mp
    (memLp_helmholtzConv1D_of_integrable (integrable_bFamilyDensity b v) le_rfl)

theorem integrable_bFamilyDerivPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (bFamilyDerivPotential b v) volume :=
  memLp_one_iff_integrable.mp
    (memLp_helmholtzDerivConv1D_of_integrable (integrable_bFamilyDensity b v) le_rfl)

theorem memLp_two_bFamilyDerivPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (bFamilyDerivPotential b v) 2 volume :=
  memLp_helmholtzDerivConv1D_of_integrable (integrable_bFamilyDensity b v) (by norm_num)

theorem integrable_bFamilyFlux (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (bFamilyFlux b v) volume := by
  have hfn : bFamilyFlux b v =
      fun x ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 + bFamilyPotential b v x :=
    funext (bFamilyFlux_def b v)
  rw [hfn]
  exact ((integrable_h1ValueL_sq v).const_mul (1 / 2 : ℝ)).add (integrable_bFamilyPotential b v)

theorem memLp_top_bFamilyPotential (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (bFamilyPotential b v) ⊤ volume :=
  memLp_helmholtzConv1D_of_integrable (integrable_bFamilyDensity b v) le_top

theorem memLp_top_bFamilyFlux (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (bFamilyFlux b v) ⊤ volume := by
  have h1 : MemLp (fun x ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2) ⊤ volume := by
    have hmul := (Lp.memLp (lpInftyMulInfty (h1ToLInftyL v) (h1ToLInftyL v))).const_mul (1 / 2 : ℝ)
    refine hmul.ae_eq ?_
    filter_upwards [lpInftyMulInfty_ae (h1ToLInftyL v) (h1ToLInftyL v),
      h1ToLInftyL_ae_eq v] with x hx hv
    simp only [hx, hv, sq]
  have hfn : bFamilyFlux b v =
      fun x ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 + bFamilyPotential b v x :=
    funext (bFamilyFlux_def b v)
  rw [hfn]
  exact h1.add (memLp_top_bFamilyPotential b v)

theorem memLp_two_bFamilyFlux (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (bFamilyFlux b v) 2 volume := by
  have h1 := integrable_bFamilyFlux b v
  have htop := memLp_top_bFamilyFlux b v
  set C : ℝ := (eLpNorm (bFamilyFlux b v) ⊤ volume).toReal
  have hC_ae : ∀ᵐ x ∂volume, |bFamilyFlux b v x| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := bFamilyFlux b v) (μ := volume)] with x hx
    have hx' : ENNReal.ofReal |bFamilyFlux b v x| ≤ eLpNorm (bFamilyFlux b v) ⊤ volume := by
      simpa only [Real.eNorm_eq_ofReal_abs, eLpNorm_exponent_top h1.aestronglyMeasurable] using hx
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), C] using ENNReal.toReal_mono htop.ne hx'
  rw [memLp_two_iff_integrable_sq h1.aestronglyMeasurable]
  refine (h1.abs.const_mul C).mono' (h1.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hC_ae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (bFamilyFlux b v x), sq]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma hasWeakLineDerivOn_half_sq (v : W1p (volume : Measure ℝ) ⊤ 2) :
    HasWeakLineDerivOn volume ⊤ (fun x : ℝ ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2)
      (fun x : ℝ ↦ h1ValueL v x * h1DerivL v x) 1 := by
  let v2 := W1p.mul (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))
    (v : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
    (v : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
  have hw : HasWeakLineDerivOn volume ⊤ (fun x : ℝ ↦ (1 / 2 : ℝ) * W1p.value v2 x)
      (fun x : ℝ ↦ (1 / 2 : ℝ) * W1p.gradient v2 x) 1 := by
    have hbase := ((W1p.hasWeakFDerivOn v2).hasWeakLineDerivOn 1).const_smul (1 / 2 : ℝ)
    refine hbase.congr_ae_deriv (.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      one_mul]
  have hv_ae : (fun x : ℝ ↦ (1 / 2 : ℝ) * W1p.value v2 x) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 := by
    filter_upwards [(W1p.value_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) v v).filter_mono
        (ae_mono Measure.restrict_le_self),
      (W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))).filter_mono
        (ae_mono Measure.restrict_le_self)] with x hm hm2
    rw [hm, ← hm2, coeFn_h1ValueL, sq]
    rfl
  have hd_ae : (fun x : ℝ ↦ (1 / 2 : ℝ) * W1p.gradient v2 x) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
      fun x : ℝ ↦ h1ValueL v x * h1DerivL v x := by
    filter_upwards [(W1p.gradient_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) v v).filter_mono
        (ae_mono Measure.restrict_le_self),
      (W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) v
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))).filter_mono
        (ae_mono Measure.restrict_le_self)] with x hm hm2
    rw [hm, ← hm2, coeFn_h1ValueL, coeFn_h1DerivL]
    simp only [smul_eq_mul, ← two_mul]
    rw [← mul_assoc]
    norm_num
    rfl
  exact (hw.congr_ae hv_ae).congr_ae_deriv hd_ae

/-- Weak spatial derivative `u u' + G'((b/2) u² + ((3-b)/2) (u')²)` of `bFamilyFlux b v`
in `L²(ℝ)`. -/
def bFamilyFluxDeriv (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  lpInftyMulL2 (h1ToLInftyL v) (h1DerivL v) +
    (memLp_two_bFamilyDerivPotential b v).toLp (bFamilyDerivPotential b v)

/-- Definitional formula for `Papers.«arxiv-2408.07043».bFamilyFluxDeriv`. -/
theorem bFamilyFluxDeriv_def (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    bFamilyFluxDeriv b v = lpInftyMulL2 (h1ToLInftyL v) (h1DerivL v) +
      (memLp_two_bFamilyDerivPotential b v).toLp (bFamilyDerivPotential b v) := by
  unfold bFamilyFluxDeriv; rfl

theorem bFamilyFluxDeriv_ae (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    (bFamilyFluxDeriv b v : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1ValueL v x * h1DerivL v x + bFamilyDerivPotential b v x := by
  rw [bFamilyFluxDeriv_def]
  filter_upwards [Lp.coeFn_add (lpInftyMulL2 (h1ToLInftyL v) (h1DerivL v))
      ((memLp_two_bFamilyDerivPotential b v).toLp (bFamilyDerivPotential b v)),
    lpInftyMulL2_ae (h1ToLInftyL v) (h1DerivL v),
    h1ToLInftyL_ae_eq v,
    (memLp_two_bFamilyDerivPotential b v).coeFn_toLp] with x ha hm hv hd
  rw [ha, Pi.add_apply, hm, hv, hd]

theorem integrable_bFamilyFluxDeriv (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (bFamilyFluxDeriv b v : ℝ → ℝ) volume := by
  have h1 : Integrable (fun x : ℝ ↦ h1ValueL v x * h1DerivL v x) volume :=
    (Lp.memLp (h1ValueL v)).integrable_mul (Lp.memLp (h1DerivL v))
  exact (h1.add (integrable_bFamilyDerivPotential b v)).congr (bFamilyFluxDeriv_ae b v).symm

/-- The weak flux derivative viewed in `L¹(ℝ)`. -/
def bFamilyFluxDerivL1 (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_bFamilyFluxDeriv b v)).toLp
    (bFamilyFluxDeriv b v : ℝ → ℝ)

theorem bFamilyFluxDerivL1_ae (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    (bFamilyFluxDerivL1 b v : ℝ → ℝ) =ᵐ[volume] (bFamilyFluxDeriv b v : ℝ → ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_bFamilyFluxDeriv b v)).coeFn_toLp

/-- Canonical `L¹(ℝ)` embedding of `h1ValueL v` when `Integrable (h1ValueL v : ℝ → ℝ) volume`. -/
def h1ValueL1 (v : W1p (volume : Measure ℝ) ⊤ 2)
    (hv : Integrable (h1ValueL v : ℝ → ℝ) volume) : Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr hv).toLp (h1ValueL v : ℝ → ℝ)

theorem h1ValueL1_ae (v : W1p (volume : Measure ℝ) ⊤ 2)
    (hv : Integrable (h1ValueL v : ℝ → ℝ) volume) :
    (h1ValueL1 v hv : ℝ → ℝ) =ᵐ[volume] (h1ValueL v : ℝ → ℝ) :=
  (memLp_one_iff_integrable.mpr hv).coeFn_toLp

private lemma norm_bFamilyDerivPotential_sub_le (b : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (w v : W1p (volume : Measure ℝ) ⊤ 2) :
    (eLpNorm (fun x ↦ bFamilyDerivPotential b w x - bFamilyDerivPotential b v x) p volume).toReal ≤
      (|b / 2| + |(3 - b) / 2|) * (‖w‖ + ‖v‖) * ‖w - v‖ := by
  have hdiff_eq : (fun x ↦ bFamilyDerivPotential b w x - bFamilyDerivPotential b v x) =
      helmholtzDerivConv1D (fun y ↦ bFamilyDensity b w y - bFamilyDensity b v y) := by
    ext x
    simp_rw [bFamilyDerivPotential_def, helmholtzDerivConv1D_def]
    rw [← integral_sub
      (integrable_helmholtzDerivKernel1D_mul_of_integrable (integrable_bFamilyDensity b w) x)
      (integrable_helmholtzDerivKernel1D_mul_of_integrable (integrable_bFamilyDensity b v) x)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; ring
  have h1_int : Integrable (fun y ↦ bFamilyDensity b w y - bFamilyDensity b v y) volume :=
    (integrable_bFamilyDensity b w).sub (integrable_bFamilyDensity b v)
  have heLp : eLpNorm (fun x ↦ bFamilyDerivPotential b w x - bFamilyDerivPotential b v x) p volume ≤
      eLpNorm (fun y ↦ bFamilyDensity b w y - bFamilyDensity b v y) 1 volume := by
    rw [hdiff_eq]
    exact eLpNorm_helmholtzDerivConv1D_le_of_integrable h1_int.aestronglyMeasurable hp1
  calc (eLpNorm (fun x ↦ bFamilyDerivPotential b w x - bFamilyDerivPotential b v x) p volume).toReal
      ≤ (eLpNorm (fun y ↦ bFamilyDensity b w y - bFamilyDensity b v y) 1 volume).toReal :=
        ENNReal.toReal_mono (memLp_one_iff_integrable.mpr h1_int).eLpNorm_ne_top heLp
    _ = ∫ y : ℝ, |bFamilyDensity b w y - bFamilyDensity b v y| := by
        rw [eLpNorm_one_eq_lintegral_eNorm h1_int.aestronglyMeasurable]
        simp_rw [Real.eNorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal h1_int.abs (.of_forall fun _ ↦ abs_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    _ ≤ (|b / 2| + |(3 - b) / 2|) * (‖w‖ + ‖v‖) * ‖w - v‖ :=
        integral_norm_bFamilyDensity_sub_le b w v

private lemma exists_delta_of_continuous_norm_lip (C : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : W1p (volume : Measure ℝ) ⊤ 2, dist w v < δ →
      C * (‖w‖ + ‖v‖) * ‖w - v‖ < ε := by
  have hcont : Continuous fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
      C * (‖w‖ + ‖v‖) * ‖w - v‖ := by fun_prop
  have hct : ContinuousAt (fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
      C * (‖w‖ + ‖v‖) * ‖w - v‖) v := hcont.continuousAt
  rw [Metric.continuousAt_iff] at hct
  obtain ⟨δ, hδ, h⟩ := hct ε hε
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have h0 : C * (‖v‖ + ‖v‖) * ‖v - v‖ = 0 := by simp
  have hlt := h hw
  rw [h0, Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

theorem continuous_bFamilyFluxDeriv (b : ℝ) : Continuous (bFamilyFluxDeriv b) := by
  have heq : bFamilyFluxDeriv b = fun v ↦
      lpInftyMulL2 (h1ToLInftyL v) (h1DerivL v) +
        (memLp_two_bFamilyDerivPotential b v).toLp (bFamilyDerivPotential b v) :=
    funext (bFamilyFluxDeriv_def b)
  rw [heq]
  refine Continuous.add ?_ ?_
  · exact (lpInftyMulL2.continuous₂).comp (h1ToLInftyL.continuous.prodMk h1DerivL.continuous)
  · rw [Metric.continuous_iff]
    intro v ε hε
    obtain ⟨δ, hδ, hlip⟩ := exists_delta_of_continuous_norm_lip (|b / 2| + |(3 - b) / 2|) v hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [dist_eq_norm, ← (memLp_two_bFamilyDerivPotential b w).toLp_sub
      (memLp_two_bFamilyDerivPotential b v), Lp.norm_toLp]
    exact (norm_bFamilyDerivPotential_sub_le b (by norm_num) w v).trans_lt (hlip w hw)

theorem continuous_bFamilyFluxDerivL1 (b : ℝ) : Continuous (bFamilyFluxDerivL1 b) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  obtain ⟨δ, hδ, hlip⟩ := exists_delta_of_continuous_norm_lip (1 + (|b / 2| + |(3 - b) / 2|)) v hε
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  rw [dist_eq_norm, bFamilyFluxDerivL1, bFamilyFluxDerivL1,
    ← (memLp_one_iff_integrable.mpr (integrable_bFamilyFluxDeriv b w)).toLp_sub
      (memLp_one_iff_integrable.mpr (integrable_bFamilyFluxDeriv b v)),
    Lp.norm_toLp]
  have hint_sub : Integrable (fun x : ℝ ↦ bFamilyFluxDeriv b w x - bFamilyFluxDeriv b v x) volume :=
    (integrable_bFamilyFluxDeriv b w).sub (integrable_bFamilyFluxDeriv b v)
  have hsub_eq : (↑(bFamilyFluxDeriv b w) - ↑(bFamilyFluxDeriv b v) : ℝ → ℝ) =
      fun x : ℝ ↦ bFamilyFluxDeriv b w x - bFamilyFluxDeriv b v x := rfl
  rw [hsub_eq, eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub.abs (.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hterm1_int : Integrable (fun x : ℝ ↦
      |h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x|) volume :=
    (((Lp.memLp (h1ValueL w)).integrable_mul (Lp.memLp (h1DerivL w))).sub
      ((Lp.memLp (h1ValueL v)).integrable_mul (Lp.memLp (h1DerivL v)))).abs
  have hterm2_int : Integrable (fun x : ℝ ↦
      |bFamilyDerivPotential b w x - bFamilyDerivPotential b v x|) volume :=
    ((integrable_bFamilyDerivPotential b w).sub (integrable_bFamilyDerivPotential b v)).abs
  have hsplit : ∫ x : ℝ, |bFamilyFluxDeriv b w x - bFamilyFluxDeriv b v x| ≤
      (∫ x : ℝ, |h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x|) +
        ∫ x : ℝ, |bFamilyDerivPotential b w x - bFamilyDerivPotential b v x| := by
    rw [← integral_add hterm1_int hterm2_int]
    refine integral_mono_ae hint_sub.abs (hterm1_int.add hterm2_int) ?_
    filter_upwards [bFamilyFluxDeriv_ae b w, bFamilyFluxDeriv_ae b v] with x hw_ae hv_ae
    rw [hw_ae, hv_ae]
    simpa [add_sub_add_comm] using abs_add_le
      (h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x)
      (bFamilyDerivPotential b w x - bFamilyDerivPotential b v x)
  have hia : Integrable (fun x ↦ |(h1ValueL w - h1ValueL v) x| * |h1DerivL w x|) volume :=
    (Lp.memLp (h1ValueL w - h1ValueL v)).norm.integrable_mul (Lp.memLp (h1DerivL w)).norm
  have hib : Integrable (fun x ↦ |h1ValueL v x| * |(h1DerivL w - h1DerivL v) x|) volume :=
    (Lp.memLp (h1ValueL v)).norm.integrable_mul (Lp.memLp (h1DerivL w - h1DerivL v)).norm
  have h1a : ∫ x : ℝ, |(h1ValueL w - h1ValueL v) x| * |h1DerivL w x| ≤ ‖w - v‖ * ‖w‖ := by
    refine (inner_abs_lp_mul_le (h1ValueL w - h1ValueL v) (h1DerivL w)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (norm_h1ValueL_le _) (norm_h1DerivL_le _) (norm_nonneg _) (norm_nonneg _)
  have h1b : ∫ x : ℝ, |h1ValueL v x| * |(h1DerivL w - h1DerivL v) x| ≤ ‖v‖ * ‖w - v‖ := by
    refine (inner_abs_lp_mul_le (h1ValueL v) (h1DerivL w - h1DerivL v)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (norm_h1ValueL_le _) (norm_h1DerivL_le _) (norm_nonneg _) (norm_nonneg _)
  have h1_le : ∫ x : ℝ, |h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x| ≤
      (‖w‖ + ‖v‖) * ‖w - v‖ := by
    calc ∫ x : ℝ, |h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x|
        ≤ ∫ x : ℝ, (|(h1ValueL w - h1ValueL v) x| * |h1DerivL w x| +
            |h1ValueL v x| * |(h1DerivL w - h1DerivL v) x|) := by
          refine integral_mono_ae hterm1_int (hia.add hib) ?_
          filter_upwards [Lp.coeFn_sub (h1ValueL w) (h1ValueL v),
            Lp.coeFn_sub (h1DerivL w) (h1DerivL v)] with x hs1 hs2
          rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply]
          have heq' : h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x =
              (h1ValueL w x - h1ValueL v x) * h1DerivL w x +
                h1ValueL v x * (h1DerivL w x - h1DerivL v x) := by ring
          rw [heq']
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ = (∫ x : ℝ, |(h1ValueL w - h1ValueL v) x| * |h1DerivL w x|) +
            ∫ x : ℝ, |h1ValueL v x| * |(h1DerivL w - h1DerivL v) x| := integral_add hia hib
      _ ≤ ‖w - v‖ * ‖w‖ + ‖v‖ * ‖w - v‖ := add_le_add h1a h1b
      _ = (‖w‖ + ‖v‖) * ‖w - v‖ := by ring
  have h2_le : ∫ x : ℝ, |bFamilyDerivPotential b w x - bFamilyDerivPotential b v x| ≤
      (|b / 2| + |(3 - b) / 2|) * (‖w‖ + ‖v‖) * ‖w - v‖ := by
    have h2_eq : ∫ x : ℝ, |bFamilyDerivPotential b w x - bFamilyDerivPotential b v x| =
        (eLpNorm (fun x ↦ bFamilyDerivPotential b w x -
          bFamilyDerivPotential b v x) 1 volume).toReal := by
      have hm : AEStronglyMeasurable
          (fun x ↦ bFamilyDerivPotential b w x - bFamilyDerivPotential b v x) volume :=
        ((integrable_bFamilyDerivPotential b w).sub
          (integrable_bFamilyDerivPotential b v)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hterm2_int (.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    rw [h2_eq]
    exact norm_bFamilyDerivPotential_sub_le b le_rfl w v
  calc ∫ x : ℝ, |bFamilyFluxDeriv b w x - bFamilyFluxDeriv b v x|
      ≤ (∫ x : ℝ, |h1ValueL w x * h1DerivL w x - h1ValueL v x * h1DerivL v x|) +
          ∫ x : ℝ, |bFamilyDerivPotential b w x - bFamilyDerivPotential b v x| := hsplit
    _ ≤ (‖w‖ + ‖v‖) * ‖w - v‖ + (|b / 2| + |(3 - b) / 2|) * (‖w‖ + ‖v‖) * ‖w - v‖ :=
        add_le_add h1_le h2_le
    _ = (1 + (|b / 2| + |(3 - b) / 2|)) * (‖w‖ + ‖v‖) * ‖w - v‖ := by ring
    _ < ε := hlip w hw

theorem integral_deriv_mul_bFamilyFlux (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * bFamilyFlux b v x =
      -∫ x : ℝ, (φ : ℝ → ℝ) x * bFamilyFluxDeriv b v x := by
  have h1 : ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * ((1 / 2 : ℝ) * (h1ValueL v x) ^ 2) =
      -∫ x : ℝ, (φ : ℝ → ℝ) x * (h1ValueL v x * h1DerivL v x) := by
    have hw := (hasWeakLineDerivOn_half_sq v).integral_lineDeriv_smul_eq_neg_integral_smul φ
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans (hw.trans ?_)
    · rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
        smul_eq_mul]
    · simp only [smul_eq_mul]
  have h2 : ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * bFamilyPotential b v x =
      -∫ x : ℝ, (φ : ℝ → ℝ) x * bFamilyDerivPotential b v x := by
    have hweak :
        HasWeakLineDerivOn volume ⊤ (bFamilyPotential b v) (bFamilyDerivPotential b v) 1 := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        ((integrable_bFamilyPotential b v).locallyIntegrable.locallyIntegrableOn _)
        ((integrable_bFamilyDerivPotential b v).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ ?_
      have hd := hasDerivAt_helmholtzConv1D_of_memLp
        (memLp_one_iff_integrable.mpr (integrable_bFamilyDensity b v)) x
      rw [show bFamilyPotential b v = helmholtzConv1D (bFamilyDensity b v) from
        funext (bFamilyPotential_def b v), bFamilyDerivPotential_def]
      simpa using hd.hasFDerivAt.hasLineDerivAt 1
    have hw := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans (hw.trans ?_)
    · rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
        smul_eq_mul]
    · simp only [smul_eq_mul]
  obtain ⟨C₁, hC₁⟩ := (φ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
    φ.hasCompactSupport.deriv
  obtain ⟨C₂, hC₂⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hi_l1 : Integrable (fun x ↦ deriv (φ : ℝ → ℝ) x * ((1 / 2 : ℝ) * (h1ValueL v x) ^ 2))
      volume :=
    ((integrable_h1ValueL_sq v).const_mul (1 / 2 : ℝ)).bdd_mul
      (φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable (.of_forall hC₁)
  have hi_l2 : Integrable (fun x ↦ deriv (φ : ℝ → ℝ) x * bFamilyPotential b v x) volume :=
    (integrable_bFamilyPotential b v).bdd_mul
      (φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable (.of_forall hC₁)
  have hi_r1 : Integrable (fun x ↦ (φ : ℝ → ℝ) x * (h1ValueL v x * h1DerivL v x)) volume :=
    ((Lp.memLp (h1ValueL v)).integrable_mul (Lp.memLp (h1DerivL v))).bdd_mul
      φ.contDiff.continuous.aestronglyMeasurable (.of_forall hC₂)
  have hi_r2 : Integrable (fun x ↦ (φ : ℝ → ℝ) x * bFamilyDerivPotential b v x) volume :=
    (integrable_bFamilyDerivPotential b v).bdd_mul
      φ.contDiff.continuous.aestronglyMeasurable (.of_forall hC₂)
  have hflux_ae : (fun x ↦ deriv (φ : ℝ → ℝ) x * bFamilyFlux b v x) =
      fun x ↦ deriv (φ : ℝ → ℝ) x * ((1 / 2 : ℝ) * (h1ValueL v x) ^ 2) +
        deriv (φ : ℝ → ℝ) x * bFamilyPotential b v x := by
    ext x; rw [bFamilyFlux_def]; ring
  have hderiv_ae : (fun x ↦ (φ : ℝ → ℝ) x * bFamilyFluxDeriv b v x) =ᵐ[volume]
      fun x ↦ (φ : ℝ → ℝ) x * (h1ValueL v x * h1DerivL v x) +
        (φ : ℝ → ℝ) x * bFamilyDerivPotential b v x := by
    filter_upwards [bFamilyFluxDeriv_ae b v] with x hx
    rw [hx]; ring
  rw [hflux_ae, integral_add hi_l1 hi_l2, h1, h2, integral_congr_ae hderiv_ae,
    integral_add hi_r1 hi_r2]
  ring

theorem integral_h1DerivL_mul_bFamilyFlux (b : ℝ) (v w : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, h1DerivL w x * bFamilyFlux b v x =
      -∫ x : ℝ, h1ValueL w x * bFamilyFluxDeriv b v x := by
  let f2 : Lp ℝ 2 (volume : Measure ℝ) := (memLp_two_bFamilyFlux b v).toLp (bFamilyFlux b v)
  have hlhs : Continuous fun z : W1p (volume : Measure ℝ) ⊤ 2 ↦
      ∫ x : ℝ, h1DerivL z x * bFamilyFlux b v x := by
    have heq : (fun z : W1p (volume : Measure ℝ) ⊤ 2 ↦ ∫ x : ℝ, h1DerivL z x * bFamilyFlux b v x) =
        fun z ↦ inner ℝ f2 (h1DerivL z) := by
      ext z
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_bFamilyFlux b v).coeFn_toLp] with x hx
      rw [hx]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]
    exact (innerSL ℝ f2).continuous.comp h1DerivL.continuous
  have hrhs : Continuous fun z : W1p (volume : Measure ℝ) ⊤ 2 ↦
      -∫ x : ℝ, h1ValueL z x * bFamilyFluxDeriv b v x := by
    have heq : (fun z : W1p (volume : Measure ℝ) ⊤ 2 ↦
          -∫ x : ℝ, h1ValueL z x * bFamilyFluxDeriv b v x) =
        fun z ↦ -inner ℝ (bFamilyFluxDeriv b v) (h1ValueL z) := by
      ext z
      rw [L2.inner_def]
      congr 1
    rw [heq]
    exact ((innerSL ℝ (bFamilyFluxDeriv b v)).continuous.comp h1ValueL.continuous).neg
  have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top
  refine congrFun (hlhs.ext_on hd hrhs ?_) w
  rintro _ ⟨φ, rfl⟩
  dsimp only
  have hval : (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
    (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono fun x hx ↦ by
      rw [coeFn_h1ValueL, hx]
  have hder : (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume]
      deriv (φ : ℝ → ℝ) :=
    (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono fun x hx ↦ by
      rw [coeFn_h1DerivL, hx, gradient_eq_deriv']
  have h1 : ∫ x : ℝ, h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x * bFamilyFlux b v x =
      ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * bFamilyFlux b v x :=
    integral_congr_ae (hder.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x : ℝ, h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x * bFamilyFluxDeriv b v x =
      ∫ x : ℝ, (φ : ℝ → ℝ) x * bFamilyFluxDeriv b v x :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2, integral_deriv_mul_bFamilyFlux b v φ]

/-- Integration by parts against any `C¹` bounded weight `η` with bounded derivative `η'`. -/
theorem integral_mul_bFamilyFluxDeriv_of_hasDerivAt (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2)
    {η η' : ℝ → ℝ} (hd : ∀ x, HasDerivAt η (η' x) x) (hη'c : Continuous η')
    {M M' : ℝ} (hη_bd : ∀ x, |η x| ≤ M) (hη'_bd : ∀ x, |η' x| ≤ M') :
    ∫ x : ℝ, η x * bFamilyFluxDeriv b v x = -∫ x : ℝ, η' x * bFamilyFlux b v x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχcd1 : ContDiff ℝ 1 χ := χ.contDiff
  have hχ'c : Continuous (deriv χ) := hχcd1.continuous_deriv (le_refl 1)
  obtain ⟨B₁, hB₁⟩ := hχ'c.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  let w (n : ℕ) (x : ℝ) : ℝ := χ (x / ((n : ℝ) + 1)) * η x
  let w' (n : ℕ) (x : ℝ) : ℝ :=
    ((n : ℝ) + 1)⁻¹ * deriv χ (x / ((n : ℝ) + 1)) * η x + χ (x / ((n : ℝ) + 1)) * η' x
  have hw_deriv : ∀ n x, HasDerivAt (w n) (w' n x) x := fun n x ↦ by
    have hχd : HasDerivAt (fun y : ℝ ↦ χ (y / ((n : ℝ) + 1)))
        (((n : ℝ) + 1)⁻¹ * deriv χ (x / ((n : ℝ) + 1))) x := by
      have hsc : HasDerivAt (fun y : ℝ ↦ y / ((n : ℝ) + 1)) ((n : ℝ) + 1)⁻¹ x := by
        simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const ((n : ℝ) + 1)⁻¹
      simpa only [Function.comp_def, mul_comm] using
        ((hχcd1.differentiable one_ne_zero _).hasDerivAt).comp x hsc
    exact hχd.mul (hd x)
  have hw_cont : ∀ n, Continuous (w n) := fun n ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hw_deriv n x).continuousAt
  have hw'_cont : ∀ n, Continuous (w' n) := fun n ↦
    ((continuous_const.mul (hχ'c.comp (continuous_id.div_const _))).mul
      (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt)).add
      ((χ.continuous.comp (continuous_id.div_const _)).mul hη'c)
  have hw_cpt : ∀ n, HasCompactSupport (w n) := fun n ↦ by
    have hsc : HasCompactSupport (fun x : ℝ ↦ χ (x / ((n : ℝ) + 1))) := by
      have hn : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      simpa [div_eq_mul_inv, mul_comm] using χ.hasCompactSupport.comp_smul hn
    exact hsc.mul_right
  have hw'_cpt : ∀ n, HasCompactSupport (w' n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (hw_cpt n).isCompact (fun x hx ↦
      tsupport_deriv_subset (subset_tsupport (deriv (w n)) (by
        rw [Function.mem_support, (hw_deriv n x).deriv]
        exact hx)))
  have hw_h1 (n : ℕ) : ∃ wn : W1p (volume : Measure ℝ) ⊤ 2,
      (h1ValueL wn : ℝ → ℝ) =ᵐ[volume] w n ∧ (h1DerivL wn : ℝ → ℝ) =ᵐ[volume] w' n := by
    have hm0 : MemLp (w n) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      rw [restrict_top_volume_eq]
      exact (hw_cont n).memLp_of_hasCompactSupport (hw_cpt n)
    have hinner_c : Continuous fun x : ℝ ↦ innerSL ℝ (w' n x) :=
      (innerSL ℝ (E := ℝ)).continuous.comp (hw'_cont n)
    have hinner_cpt : HasCompactSupport fun x : ℝ ↦ innerSL ℝ (w' n x) :=
      (hw'_cpt n).comp_left (map_zero _)
    have hm1 : MemLp (fun x ↦ innerSL ℝ (w' n x)) 2
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      rw [restrict_top_volume_eq]
      exact hinner_c.memLp_of_hasCompactSupport hinner_cpt
    have hfd_eq : fderiv ℝ (w n) = fun x ↦ innerSL ℝ (w' n x) := by
      funext x
      refine ContinuousLinearMap.ext fun y ↦ ?_
      rw [(hw_deriv n x).hasFDerivAt.fderiv]
      simp [innerSL_apply_apply]
    have hweak : HasWeakFDerivOn volume ⊤ (w n) (fun x ↦ innerSL ℝ (w' n x)) := by
      rw [← hfd_eq]
      refine hasWeakFDerivOn_of_differentiableOn ?_ (fun x _ ↦ (hw_deriv n x).differentiableAt)
      rw [hfd_eq]
      exact hinner_c.locallyIntegrable.locallyIntegrableOn _
    obtain ⟨wn, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hm0 hm1 hweak
    refine ⟨wn, ?_, ?_⟩
    · filter_upwards [hval.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
      rwa [coeFn_h1ValueL]
    · filter_upwards [hgrad.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
      rw [coeFn_h1DerivL, hx]
      exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply (w' n x)
  choose wn hwn_val hwn_der using hw_h1
  have hid (n : ℕ) :
      ∫ x : ℝ, w n x * bFamilyFluxDeriv b v x = -∫ x : ℝ, w' n x * bFamilyFlux b v x := by
    have h1 := integral_h1DerivL_mul_bFamilyFlux b v (wn n)
    have h2 :
        ∫ x : ℝ, h1DerivL (wn n) x * bFamilyFlux b v x = ∫ x : ℝ, w' n x * bFamilyFlux b v x :=
      integral_congr_ae ((hwn_der n).mono fun x hx ↦ by dsimp only; rw [hx])
    have h3 : ∫ x : ℝ, h1ValueL (wn n) x * bFamilyFluxDeriv b v x =
        ∫ x : ℝ, w n x * bFamilyFluxDeriv b v x :=
      integral_congr_ae ((hwn_val n).mono fun x hx ↦ by dsimp only; rw [hx])
    linarith
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hlim_l : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, w n x * bFamilyFluxDeriv b v x) atTop
      (𝓝 (∫ x : ℝ, η x * bFamilyFluxDeriv b v x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ max M 0 * |bFamilyFluxDeriv b v x|) ?_
      ((integrable_bFamilyFluxDeriv b v).abs.const_mul _) ?_ ?_
    · exact fun n ↦ ((hw_cont n).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (bFamilyFluxDeriv b v)))
    · refine fun n ↦ .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [w]
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      calc χ (x / ((n : ℝ) + 1)) * |η x| ≤ 1 * max M 0 :=
            mul_le_mul χ.le_one ((hη_bd x).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · refine .of_forall fun x ↦ ?_
      have ht : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      have hχ1 : Tendsto (fun n : ℕ ↦ χ (x / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, hχ0] using (χ.continuous.tendsto 0).comp ht
      simpa only [w, one_mul] using hχ1.mul_const (η x * bFamilyFluxDeriv b v x) |>.congr
        fun n ↦ by ring
  have hlim_r : Tendsto (fun n : ℕ ↦ -∫ x : ℝ, w' n x * bFamilyFlux b v x) atTop
      (𝓝 (-∫ x : ℝ, η' x * bFamilyFlux b v x)) := by
    refine Tendsto.neg ?_
    set B := max B₁ 0 * max M 0 + max M' 0
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ B * |bFamilyFlux b v x|) ?_ ((integrable_bFamilyFlux b v).abs.const_mul B) ?_ ?_
    · exact fun n ↦ ((hw'_cont n).aestronglyMeasurable.mul
        (integrable_bFamilyFlux b v).aestronglyMeasurable)
    · refine fun n ↦ .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [w']
      have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
        calc ((n : ℝ) + 1)⁻¹ * |deriv χ (x / ((n : ℝ) + 1))| * |η x|
            ≤ 1 * max B₁ 0 * max M 0 := by
              gcongr
              · exact (hB₁ _).trans (le_max_left _ _)
              · exact (hη_bd x).trans (le_max_left _ _)
          _ = max B₁ 0 * max M 0 := by ring
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        calc χ (x / ((n : ℝ) + 1)) * |η' x| ≤ 1 * max M' 0 :=
              mul_le_mul χ.le_one ((hη'_bd x).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
          _ = max M' 0 := one_mul _
    · refine .of_forall fun x ↦ ?_
      have ht : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      have hχ1 : Tendsto (fun n : ℕ ↦ χ (x / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, hχ0] using (χ.continuous.tendsto 0).comp ht
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hχ'0 : Tendsto (fun n : ℕ ↦ deriv χ (x / ((n : ℝ) + 1))) atTop (𝓝 (deriv χ 0)) :=
        (hχ'c.tendsto 0).comp ht
      have hw'lim : Tendsto (fun n : ℕ ↦ w' n x) atTop (𝓝 (η' x)) := by
        simpa only [w', zero_mul, one_mul, zero_add] using
          ((hinv.mul hχ'0).mul_const (η x)).add (hχ1.mul_const (η' x))
      exact hw'lim.mul_const (bFamilyFlux b v x)
  exact tendsto_nhds_unique (hlim_l.congr (fun n ↦ (hid n))) hlim_r

/-! ### Weak `b`-family solution predicates -/

/-- Spacetime distributional weak solution of the nonlocal `b`-family equation `\eqref{bfam}`:
`u ∈ C([0, ∞); H¹(ℝ))` and `∫_0^∞ ∫_ℝ (η_t u + η_x F_b(u)) dx dt = 0` for all
`η ∈ C_c^∞((0, ∞) × ℝ)`. -/
def IsWeakBFamilySolution (b : ℝ) (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  ContinuousOn u (Ici 0) ∧
  ∀ η : 𝓓(⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩, ℝ),
    ∫ t : ℝ, ∫ x : ℝ,
      deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x +
      deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x = 0

/-- Definitional characterization of `Papers.«arxiv-2408.07043».IsWeakBFamilySolution`. -/
theorem isWeakBFamilySolution_def (b : ℝ) (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsWeakBFamilySolution b u ↔
      ContinuousOn u (Ici 0) ∧
      ∀ η : 𝓓(⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩, ℝ),
        ∫ t : ℝ, ∫ x : ℝ,
          deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x +
          deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x = 0 :=
  Iff.rfl

/-- Weak global `H¹(ℝ)` solution of the Camassa–Holm equation `\eqref{CH}` (`b = 2`). -/
def IsWeakCHSolution (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  IsWeakBFamilySolution 2 u

/-- Equivalence `IsWeakCHSolution u ↔ IsWeakBFamilySolution 2 u`. -/
@[simp, grind =] theorem isWeakCHSolution_iff (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsWeakCHSolution u ↔ IsWeakBFamilySolution 2 u :=
  Iff.rfl

/-- Conservative weak `H¹(ℝ)` solution of `\eqref{CH}`: a weak CH solution satisfying the
distributional local `H¹` energy conservation law
`∂_t (u² + (u')²) + ∂_x (u (u')² + 2 u G(u² + (1/2) (u')²)) = 0` on `(0, ∞) × ℝ`. -/
def IsConservativeCHSolution (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  IsWeakCHSolution u ∧
  ∀ η : 𝓓(⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩, ℝ),
    ∫ t : ℝ, ∫ x : ℝ,
      deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) +
      deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
        (h1ValueL (u t) x * (h1DerivL (u t) x) ^ 2 +
          2 * h1ValueL (u t) x * bFamilyPotential 2 (u t) x) = 0

/-- Equivalence characterizing `Papers.«arxiv-2408.07043».IsConservativeCHSolution`. -/
@[simp, grind =] theorem isConservativeCHSolution_iff (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsConservativeCHSolution u ↔
      IsWeakCHSolution u ∧
      ∀ η : 𝓓(⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩, ℝ),
        ∫ t : ℝ, ∫ x : ℝ,
          deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) +
          deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
            (h1ValueL (u t) x * (h1DerivL (u t) x) ^ 2 +
              2 * h1ValueL (u t) x * bFamilyPotential 2 (u t) x) = 0 :=
  Iff.rfl

/-- Weak global `H¹(ℝ)` solution of the Degasperis–Procesi equation `\eqref{DP}` (`b = 3`). -/
def IsWeakDPSolution (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  IsWeakBFamilySolution 3 u

/-- Equivalence `IsWeakDPSolution u ↔ IsWeakBFamilySolution 3 u`. -/
@[simp, grind =] theorem isWeakDPSolution_iff (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsWeakDPSolution u ↔ IsWeakBFamilySolution 3 u :=
  Iff.rfl

end Papers.arxiv_2408_07043
