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

public import Papers.arxiv_2408_07043.LocalWeakDecay

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Conservation Laws and Weak Spatial Energy Pairing for Camassa–Holm (`\eqref{conserved}`)

This file proves:

1. Conservation of the first integral `I(u) = ∫ u(t, x) dx` (`\eqref{conserved}`) for `L¹`-valued
   weak `b`-family solutions (`integral_h1ValueL_eq_of_isWeakBFamilySolution`).
2. Weak spatial pairing identities and global `H¹(ℝ)` energy conservation
   `‖u(t)‖_{H¹} = ‖u(0)‖_{H¹}` (`\eqref{conserved}`) for conservative weak Camassa–Holm solutions
   (`integral_mul_chEnergyDensity_sub_eq_of_isConservativeCHSolution`,
   `norm_eq_of_isConservativeCHSolution`).

Local `H¹(ℝ)` energy decay on `Λ_{1/2}(t)` (`Theorem \ref{Decay}`) is proved in
`Papers.arxiv-2408.07043.ConservativeCHEnergyDecay`.

## Main declarations

* `Papers.«arxiv-2408.07043».integral_bFamilyFluxDeriv_eq_zero`,
  `Papers.«arxiv-2408.07043».integral_h1ValueL_eq_of_isWeakBFamilySolution`
* `Papers.«arxiv-2408.07043».chEnergyDensity`, `Papers.«arxiv-2408.07043».chEnergyFlux`,
  `Papers.«arxiv-2408.07043».integrable_chEnergyDensity`,
  `Papers.«arxiv-2408.07043».integral_chEnergyDensity`,
  `Papers.«arxiv-2408.07043».integrable_chEnergyFlux`,
  `Papers.«arxiv-2408.07043».integral_abs_chEnergyFlux_le`,
  `Papers.«arxiv-2408.07043».integral_mul_chEnergyDensity_sub_eq_of_isConservativeCHSolution`,
  `Papers.«arxiv-2408.07043».norm_eq_of_isConservativeCHSolution`

## Source correspondence

* `preprint.tex`: `\eqref{conserved}` (lines 123–125),
  `\cite{BC2007}` (line 129), and `Theorem \ref{Decay}` / `\cite{ACKM2019}` (lines 150–166).
-/

public section

noncomputable section

open ContinuousLinearMap Filter LineDeriv MeasureTheory RealLineHelmholtz Set TauCeti
  TopologicalSpace
open scoped Convolution Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Conservation of mass `I(u) = ∫ u(t, x) dx` (`\eqref{conserved}`) -/

/-- The weak `b`-family flux derivative has zero whole-line integral:
`∫ x, (u u' + G'((b/2) u² + ((3-b)/2) (u')²)) dx = 0`. -/
theorem integral_bFamilyFluxDeriv_eq_zero (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, bFamilyFluxDeriv b v x = 0 := by
  have h := integral_mul_bFamilyFluxDeriv_of_hasDerivAt b v (η := fun _ ↦ (1 : ℝ))
    (η' := fun _ ↦ (0 : ℝ)) (fun x ↦ hasDerivAt_const x (1 : ℝ)) continuous_const
    (M := 1) (M' := 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  simpa only [one_mul, zero_mul, integral_zero, neg_zero] using h

/-- Conservation of `I(u) = ∫ u(t, x) dx` (`\eqref{conserved}`) for `L¹`-valued weak `b`-family
solutions: `∫ x, u(t, x) dx = ∫ x, u(0, x) dx` for all `t ≥ 0`. -/
theorem integral_h1ValueL_eq_of_isWeakBFamilySolution {b : ℝ}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, h1ValueL (u t) x = ∫ x : ℝ, h1ValueL (u 0) x := by
  let f : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun s ↦
    if hs : 0 ≤ s then h1ValueL1 (u s) (hu1 s hs) else 0
  have hf_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (-bFamilyFluxDerivL1 b (u s)) (Ici 0) s :=
    hasDerivWithinAt_l1_of_isWeakBFamilySolution hw hu1
  let Llin : Lp ℝ 1 (volume : Measure ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ x : ℝ, g x
      map_add' := fun g₁ g₂ ↦ by
        have hg₁ := memLp_one_iff_integrable.mp (Lp.memLp g₁)
        have hg₂ := memLp_one_iff_integrable.mp (Lp.memLp g₂)
        rw [← integral_add hg₁ hg₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        rw [hx, Pi.add_apply]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul] }
  let L : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] ℝ :=
    Llin.mkContinuous 1 fun g ↦ by
      change |∫ x : ℝ, g x| ≤ 1 * ‖g‖
      have hg := memLp_one_iff_integrable.mp (Lp.memLp g)
      have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun x : ℝ ↦ g x)
      simp only [Real.norm_eq_abs] at h0
      rw [one_mul, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact h0
  have hL_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ L (f r)) 0 (Ici 0) s := fun s hs ↦ by
    have h0 : L (-bFamilyFluxDerivL1 b (u s)) = 0 := by
      have hneg_apply : L (-bFamilyFluxDerivL1 b (u s)) = -L (bFamilyFluxDerivL1 b (u s)) :=
        map_neg L _
      have hL_val : L (bFamilyFluxDerivL1 b (u s)) =
          ∫ x : ℝ, (bFamilyFluxDerivL1 b (u s) : ℝ → ℝ) x := rfl
      have heq : ∫ x : ℝ, (bFamilyFluxDerivL1 b (u s) : ℝ → ℝ) x =
          ∫ x : ℝ, bFamilyFluxDeriv b (u s) x :=
        integral_congr_ae (bFamilyFluxDerivL1_ae b (u s))
      rw [hneg_apply, hL_val, heq, integral_bFamilyFluxDeriv_eq_zero, neg_zero]
    suffices h1 : HasDerivWithinAt (fun r ↦ L (f r)) (L (-bFamilyFluxDerivL1 b (u s))) (Ici 0) s by
      rwa [h0] at h1
    exact (ContinuousLinearMap.hasFDerivAt L (x := f s)).comp_hasDerivWithinAt
      (s := Ici (0 : ℝ)) s (hf_d s hs)
  have hL_cont : ContinuousOn (fun r ↦ L (f r)) (Ici 0) :=
    fun r hr ↦ (hL_deriv r hr).continuousWithinAt
  have hmono_le : MonotoneOn (fun r ↦ L (f r)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hL_cont
      (fun r hr ↦ (hL_deriv r (interior_subset hr)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  have hmono_ge : AntitoneOn (fun r ↦ L (f r)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hL_cont
      (fun r hr ↦ (hL_deriv r (interior_subset hr)).mono interior_subset)
      (fun _ _ ↦ le_rfl)
  have hconst : L (f t) = L (f 0) :=
    le_antisymm (hmono_ge (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
      (hmono_le (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  have hLt : L (f t) = ∫ x : ℝ, h1ValueL (u t) x := by
    dsimp only [L, Llin, f]; rw [dite_eq_left ht]
    exact integral_congr_ae (h1ValueL1_ae (u t) (hu1 t ht))
  have hL0 : L (f 0) = ∫ x : ℝ, h1ValueL (u 0) x := by
    dsimp only [L, Llin, f]; rw [dite_eq_left le_rfl]
    exact integral_congr_ae (h1ValueL1_ae (u 0) (hu1 0 le_rfl))
  rw [← hLt, ← hL0, hconst]

/-! ### Local `H¹(ℝ)` energy density, flux, and weak evolution for conservative CH -/

private lemma norm_lp_two_sq_eq_integral (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  have h0 : inner ℝ g g = ∫ x : ℝ, (g x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rwa [real_inner_self_eq_norm_sq] at h0

/-- Local `H¹(ℝ)` energy density `u² + (u')²` for the Camassa–Holm equation. -/
def chEnergyDensity (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  (h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2

/-- Definitional formula for `Papers.«arxiv-2408.07043».chEnergyDensity`. -/
theorem chEnergyDensity_def (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    chEnergyDensity v x = (h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2 := by
  unfold chEnergyDensity; rfl

/-- Local `H¹(ℝ)` energy flux `u (u')² + 2 u G(u² + (1/2) (u')²)` for `\eqref{CH}`. -/
def chEnergyFlux (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) : ℝ :=
  h1ValueL v x * (h1DerivL v x) ^ 2 + 2 * h1ValueL v x * bFamilyPotential 2 v x

/-- Definitional formula for `Papers.«arxiv-2408.07043».chEnergyFlux`. -/
theorem chEnergyFlux_def (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    chEnergyFlux v x =
      h1ValueL v x * (h1DerivL v x) ^ 2 + 2 * h1ValueL v x * bFamilyPotential 2 v x := by
  unfold chEnergyFlux; rfl

theorem chEnergyDensity_nonneg (v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    0 ≤ chEnergyDensity v x := by
  rw [chEnergyDensity_def]; positivity

theorem integrable_chEnergyDensity (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (chEnergyDensity v) volume :=
  (integrable_h1ValueL_sq v).add (integrable_h1DerivL_sq v)

theorem integral_chEnergyDensity (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, chEnergyDensity v x = ‖v‖ ^ 2 := by
  have hfn : chEnergyDensity v = fun x ↦ (h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2 :=
    funext (chEnergyDensity_def v)
  rw [hfn, integral_add (integrable_h1ValueL_sq v) (integrable_h1DerivL_sq v),
    ← norm_lp_two_sq_eq_integral, ← norm_lp_two_sq_eq_integral, norm_sq_h1_eq]

private lemma abs_h1ValueL_ae_le_opNorm_mul (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x ∂volume, |h1ValueL v x| ≤ ‖h1ToLInftyL‖ * ‖v‖ := by
  have hfin : eLpNorm (h1ToLInftyL v) ⊤ volume ≠ ⊤ := (Lp.memLp _).ne
  filter_upwards [ae_le_eLpNormEssSup (f := (h1ToLInftyL v : ℝ → ℝ)) (μ := volume),
    h1ToLInftyL_ae_eq v] with x hx hv
  have hx' : ENNReal.ofReal |h1ToLInftyL v x| ≤ eLpNorm (h1ToLInftyL v) ⊤ volume := by
    simpa only [Real.eNorm_eq_ofReal_abs,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] using hx
  have htr : |h1ToLInftyL v x| ≤ ‖h1ToLInftyL v‖ := by
    rw [Lp.norm_def]
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hfin hx'
  rw [← hv]
  exact htr.trans (h1ToLInftyL.le_opNorm v)

private lemma integral_abs_bFamilyPotential_two_le (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |bFamilyPotential 2 v x| ≤ ‖v‖ ^ 2 := by
  have hnn : ∀ x : ℝ, 0 ≤ bFamilyPotential 2 v x := fun x ↦ by
    rw [bFamilyPotential_def]
    exact helmholtzConv1D_nonneg
      (.of_forall (bFamilyDensity_nonneg (by norm_num) (by norm_num) v)) x
  have hden_int : Integrable (bFamilyDensity 2 v) volume := integrable_bFamilyDensity 2 v
  have hp2 : bFamilyPotential 2 v = helmholtzConv1D (bFamilyDensity 2 v) :=
    funext (bFamilyPotential_def 2 v)
  calc ∫ x : ℝ, |bFamilyPotential 2 v x|
      = ∫ x : ℝ, bFamilyPotential 2 v x :=
        integral_congr_ae (.of_forall fun x ↦ abs_of_nonneg (hnn x))
    _ = ∫ x : ℝ, bFamilyDensity 2 v x := by rw [hp2]; exact integral_helmholtzConv1D hden_int
    _ ≤ ∫ x : ℝ, chEnergyDensity v x := by
        refine integral_mono hden_int (integrable_chEnergyDensity v) fun x ↦ ?_
        rw [bFamilyDensity_def, chEnergyDensity_def]
        nlinarith [sq_nonneg (h1DerivL v x)]
    _ = ‖v‖ ^ 2 := integral_chEnergyDensity v

theorem integrable_chEnergyFlux (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (chEnergyFlux v) volume := by
  let M : ℝ := ‖h1ToLInftyL‖ * ‖v‖
  have hM_ae := abs_h1ValueL_ae_le_opNorm_mul v
  have h1 : Integrable (fun x : ℝ ↦ h1ValueL v x * (h1DerivL v x) ^ 2) volume := by
    refine ((integrable_h1DerivL_sq v).const_mul M).mono'
      ((Lp.aestronglyMeasurable _).mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
    filter_upwards [hM_ae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h1DerivL v x))]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have h2 : Integrable (fun x : ℝ ↦ 2 * h1ValueL v x * bFamilyPotential 2 v x) volume := by
    refine ((integrable_bFamilyPotential 2 v).abs.const_mul (2 * M)).mono'
      ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _)).mul
        (integrable_bFamilyPotential 2 v).aestronglyMeasurable) ?_
    filter_upwards [hM_ae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) (abs_nonneg _)
  have hfn : chEnergyFlux v =
      fun x ↦ h1ValueL v x * (h1DerivL v x) ^ 2 + 2 * h1ValueL v x * bFamilyPotential 2 v x := by
    rw [funext_iff]
    exact chEnergyFlux_def v
  rw [hfn]
  exact h1.add h2

theorem integral_abs_chEnergyFlux_le (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |chEnergyFlux v x| ≤ 3 * ‖h1ToLInftyL‖ * ‖v‖ ^ 3 := by
  let M : ℝ := ‖h1ToLInftyL‖ * ‖v‖
  have hM_nn : 0 ≤ M := by positivity
  have hM_ae := abs_h1ValueL_ae_le_opNorm_mul v
  have hi1 : Integrable (fun x : ℝ ↦ M * (h1DerivL v x) ^ 2) volume :=
    (integrable_h1DerivL_sq v).const_mul M
  have hi2 : Integrable (fun x : ℝ ↦ 2 * M * |bFamilyPotential 2 v x|) volume :=
    (integrable_bFamilyPotential 2 v).abs.const_mul (2 * M)
  have h1_le : ∫ x : ℝ, M * (h1DerivL v x) ^ 2 ≤ M * ‖v‖ ^ 2 := by
    rw [integral_const_mul, ← norm_lp_two_sq_eq_integral]
    have hd := norm_h1DerivL_le v
    have hsq : ‖h1DerivL v‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    exact mul_le_mul_of_nonneg_left hsq hM_nn
  have h2_le : ∫ x : ℝ, 2 * M * |bFamilyPotential 2 v x| ≤ 2 * M * ‖v‖ ^ 2 := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_bFamilyPotential_two_le v) (by positivity)
  calc ∫ x : ℝ, |chEnergyFlux v x|
      ≤ ∫ x : ℝ, (M * (h1DerivL v x) ^ 2 + 2 * M * |bFamilyPotential 2 v x|) := by
        refine integral_mono_ae (integrable_chEnergyFlux v).abs (hi1.add hi2) ?_
        filter_upwards [hM_ae] with x hx
        rw [chEnergyFlux_def]
        calc |h1ValueL v x * (h1DerivL v x) ^ 2 + 2 * h1ValueL v x * bFamilyPotential 2 v x|
            ≤ |h1ValueL v x * (h1DerivL v x) ^ 2| + |2 * h1ValueL v x * bFamilyPotential 2 v x| :=
              abs_add_le _ _
          _ = |h1ValueL v x| * (h1DerivL v x) ^ 2 +
                2 * |h1ValueL v x| * |bFamilyPotential 2 v x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
                abs_of_nonneg (sq_nonneg (h1DerivL v x))]
          _ ≤ M * (h1DerivL v x) ^ 2 + 2 * M * |bFamilyPotential 2 v x| := by gcongr
    _ = (∫ x : ℝ, M * (h1DerivL v x) ^ 2) + ∫ x : ℝ, 2 * M * |bFamilyPotential 2 v x| :=
        integral_add hi1 hi2
    _ ≤ M * ‖v‖ ^ 2 + 2 * M * ‖v‖ ^ 2 := add_le_add h1_le h2_le
    _ = 3 * ‖h1ToLInftyL‖ * ‖v‖ ^ 3 := by dsimp only [M]; ring

private lemma integral_sq_sub_lp_le (a c : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, |a x ^ 2 - c x ^ 2| ≤ (‖a‖ + ‖c‖) * ‖a - c‖ := by
  let a' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp (a - c)).norm.toLp fun x ↦ ‖(a - c) x‖
  let b' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp (a + c)).norm.toLp fun x ↦ ‖(a + c) x‖
  have ha_eq : ‖a'‖ = ‖a - c‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ ((a - c) x : ℝ)) (Lp.aestronglyMeasurable _)]
  have hb_eq : ‖b'‖ = ‖a + c‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ ((a + c) x : ℝ)) (Lp.aestronglyMeasurable _)]
  have hint : Integrable (fun x : ℝ ↦ |(a - c) x| * |(a + c) x|) volume :=
    (Lp.memLp (a - c)).norm.integrable_mul (Lp.memLp (a + c)).norm
  calc ∫ x : ℝ, |a x ^ 2 - c x ^ 2|
      ≤ ∫ x : ℝ, |(a - c) x| * |(a + c) x| := by
        refine integral_mono_ae ((integrable_lp_two_sq a).sub (integrable_lp_two_sq c)).abs hint ?_
        filter_upwards [Lp.coeFn_sub a c, Lp.coeFn_add a c] with x hs ha
        rw [hs, ha, Pi.sub_apply, Pi.add_apply, ← abs_mul,
          show (a x - c x) * (a x + c x) = a x ^ 2 - c x ^ 2 by ring]
    _ = inner ℝ a' b' := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp (a - c)).norm.coeFn_toLp,
          (Lp.memLp (a + c)).norm.coeFn_toLp] with x ha hb
        rw [ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    _ ≤ ‖a'‖ * ‖b'‖ := real_inner_le_norm a' b'
    _ = ‖a - c‖ * ‖a + c‖ := by rw [ha_eq, hb_eq]
    _ ≤ (‖a‖ + ‖c‖) * ‖a - c‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_add_le a c) (norm_nonneg _)

theorem integral_abs_chEnergyDensity_sub_le (w v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |chEnergyDensity w x - chEnergyDensity v x| ≤
      2 * (‖w‖ + ‖v‖) * ‖w - v‖ := by
  have h1 : ∫ x : ℝ, |(h1ValueL w x) ^ 2 - (h1ValueL v x) ^ 2| ≤
      (‖w‖ + ‖v‖) * ‖w - v‖ := by
    refine (integral_sq_sub_lp_le (h1ValueL w) (h1ValueL v)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (add_le_add (norm_h1ValueL_le w) (norm_h1ValueL_le v)) (norm_h1ValueL_le _)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 : ∫ x : ℝ, |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2| ≤
      (‖w‖ + ‖v‖) * ‖w - v‖ := by
    refine (integral_sq_sub_lp_le (h1DerivL w) (h1DerivL v)).trans ?_
    rw [← map_sub]
    exact mul_le_mul (add_le_add (norm_h1DerivL_le w) (norm_h1DerivL_le v)) (norm_h1DerivL_le _)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hi1 := ((integrable_h1ValueL_sq w).sub (integrable_h1ValueL_sq v)).abs
  have hi2 := ((integrable_h1DerivL_sq w).sub (integrable_h1DerivL_sq v)).abs
  calc ∫ x : ℝ, |chEnergyDensity w x - chEnergyDensity v x|
      ≤ ∫ x : ℝ, (|(h1ValueL w x) ^ 2 - (h1ValueL v x) ^ 2| +
          |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|) := by
        refine integral_mono ((integrable_chEnergyDensity w).sub
          (integrable_chEnergyDensity v)).abs (hi1.add hi2) fun x ↦ ?_
        rw [chEnergyDensity_def, chEnergyDensity_def]
        have heq : (h1ValueL w x) ^ 2 + (h1DerivL w x) ^ 2 -
            ((h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2) =
            ((h1ValueL w x) ^ 2 - (h1ValueL v x) ^ 2) +
              ((h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2) := by ring
        rw [heq]; exact abs_add_le _ _
    _ = (∫ x : ℝ, |(h1ValueL w x) ^ 2 - (h1ValueL v x) ^ 2|) +
          ∫ x : ℝ, |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2| := integral_add hi1 hi2
    _ ≤ (‖w‖ + ‖v‖) * ‖w - v‖ + (‖w‖ + ‖v‖) * ‖w - v‖ := add_le_add h1 h2
    _ = 2 * (‖w‖ + ‖v‖) * ‖w - v‖ := by ring

private lemma integral_abs_bFamilyPotential_two_sub_le (w v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |bFamilyPotential 2 w x - bFamilyPotential 2 v x| ≤
      2 * (‖w‖ + ‖v‖) * ‖w - v‖ := by
  have hd_int : Integrable (fun y : ℝ ↦ bFamilyDensity 2 w y - bFamilyDensity 2 v y) volume :=
    (integrable_bFamilyDensity 2 w).sub (integrable_bFamilyDensity 2 v)
  have hp_int : Integrable (fun x : ℝ ↦ bFamilyPotential 2 w x - bFamilyPotential 2 v x) volume :=
    (integrable_bFamilyPotential 2 w).sub (integrable_bFamilyPotential 2 v)
  calc ∫ x : ℝ, |bFamilyPotential 2 w x - bFamilyPotential 2 v x|
      ≤ ∫ x : ℝ, helmholtzConv1D (fun y ↦ |bFamilyDensity 2 w y - bFamilyDensity 2 v y|) x := by
        refine integral_mono hp_int.abs (memLp_one_iff_integrable.mp
          (memLp_helmholtzConv1D_of_integrable hd_int.abs le_rfl)) fun x ↦ ?_
        rw [bFamilyPotential_def, bFamilyPotential_def, helmholtzConv1D_def,
          helmholtzConv1D_def, helmholtzConv1D_def,
          ← integral_sub
            (integrable_helmholtzKernel1D_mul_of_integrable (integrable_bFamilyDensity 2 w) x)
            (integrable_helmholtzKernel1D_mul_of_integrable (integrable_bFamilyDensity 2 v) x)]
        have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun y : ℝ ↦
          helmholtzKernel1D (x - y) * bFamilyDensity 2 w y -
            helmholtzKernel1D (x - y) * bFamilyDensity 2 v y)
        simp only [Real.norm_eq_abs] at h0
        refine h0.trans (integral_mono
          ((integrable_helmholtzKernel1D_mul_of_integrable (integrable_bFamilyDensity 2 w) x).sub
            (integrable_helmholtzKernel1D_mul_of_integrable
              (integrable_bFamilyDensity 2 v) x)).abs
          (integrable_helmholtzKernel1D_mul_of_integrable hd_int.abs x) fun y ↦ ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)]
    _ = ∫ y : ℝ, |bFamilyDensity 2 w y - bFamilyDensity 2 v y| :=
        integral_helmholtzConv1D hd_int.abs
    _ ≤ (|(2 : ℝ) / 2| + |(3 - (2 : ℝ)) / 2|) * (‖w‖ + ‖v‖) * ‖w - v‖ :=
        integral_norm_bFamilyDensity_sub_le 2 w v
    _ ≤ 2 * (‖w‖ + ‖v‖) * ‖w - v‖ := by
        have hcoeff : |(2 : ℝ) / 2| + |(3 - (2 : ℝ)) / 2| ≤ 2 := by norm_num
        have hnn : 0 ≤ (‖w‖ + ‖v‖) * ‖w - v‖ :=
          mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        nlinarith

private lemma integral_abs_chEnergyFlux_sub_le (w v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |chEnergyFlux w x - chEnergyFlux v x| ≤
      5 * ‖h1ToLInftyL‖ * (‖w‖ + ‖v‖) ^ 2 * ‖w - v‖ := by
  let L : ℝ := ‖h1ToLInftyL‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hv_ae : ∀ᵐ x ∂volume, |h1ValueL v x| ≤ L * ‖v‖ := abs_h1ValueL_ae_le_opNorm_mul v
  have hdiff_ae : ∀ᵐ x ∂volume, |h1ValueL w x - h1ValueL v x| ≤ L * ‖w - v‖ := by
    filter_upwards [abs_h1ValueL_ae_le_opNorm_mul (w - v),
      map_sub h1ValueL w v ▸ Lp.coeFn_sub (h1ValueL w) (h1ValueL v)] with x hx hs
    rwa [hs, Pi.sub_apply] at hx
  have hi1 : Integrable (fun x : ℝ ↦ L * ‖w - v‖ * (h1DerivL w x) ^ 2) volume :=
    (integrable_h1DerivL_sq w).const_mul _
  have hi2 : Integrable (fun x : ℝ ↦
      L * ‖v‖ * |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|) volume :=
    ((integrable_h1DerivL_sq w).sub (integrable_h1DerivL_sq v)).abs.const_mul _
  have hi3 : Integrable (fun x : ℝ ↦ 2 * (L * ‖w - v‖) * |bFamilyPotential 2 w x|) volume :=
    (integrable_bFamilyPotential 2 w).abs.const_mul _
  have hi4 : Integrable (fun x : ℝ ↦
      2 * (L * ‖v‖) * |bFamilyPotential 2 w x - bFamilyPotential 2 v x|) volume :=
    ((integrable_bFamilyPotential 2 w).sub (integrable_bFamilyPotential 2 v)).abs.const_mul _
  have hpt : ∀ᵐ x ∂volume, |chEnergyFlux w x - chEnergyFlux v x| ≤
      (L * ‖w - v‖ * (h1DerivL w x) ^ 2 +
        L * ‖v‖ * |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|) +
      (2 * (L * ‖w - v‖) * |bFamilyPotential 2 w x| +
        2 * (L * ‖v‖) * |bFamilyPotential 2 w x - bFamilyPotential 2 v x|) := by
    filter_upwards [hv_ae, hdiff_ae] with x hxv hxd
    rw [chEnergyFlux_def, chEnergyFlux_def]
    have heq : h1ValueL w x * (h1DerivL w x) ^ 2 + 2 * h1ValueL w x * bFamilyPotential 2 w x -
        (h1ValueL v x * (h1DerivL v x) ^ 2 + 2 * h1ValueL v x * bFamilyPotential 2 v x) =
        ((h1ValueL w x - h1ValueL v x) * (h1DerivL w x) ^ 2 +
          h1ValueL v x * ((h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2)) +
        (2 * (h1ValueL w x - h1ValueL v x) * bFamilyPotential 2 w x +
          2 * h1ValueL v x * (bFamilyPotential 2 w x - bFamilyPotential 2 v x)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (h1DerivL w x))]
      exact mul_le_mul_of_nonneg_right hxd (sq_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hxv (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      gcongr
    · rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      gcongr
  have h1_bd : ∫ x : ℝ, L * ‖w - v‖ * (h1DerivL w x) ^ 2 ≤ L * ‖w‖ ^ 2 * ‖w - v‖ := by
    rw [integral_const_mul, ← norm_lp_two_sq_eq_integral]
    have hsq : ‖h1DerivL w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_h1DerivL_le w) 2
    calc L * ‖w - v‖ * ‖h1DerivL w‖ ^ 2
        ≤ L * ‖w - v‖ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = L * ‖w‖ ^ 2 * ‖w - v‖ := by ring
  have h2_bd : ∫ x : ℝ, L * ‖v‖ * |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2| ≤
      L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖ := by
    rw [integral_const_mul]
    have hsq : ∫ x : ℝ, |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2| ≤ (‖w‖ + ‖v‖) * ‖w - v‖ := by
      refine (integral_sq_sub_lp_le (h1DerivL w) (h1DerivL v)).trans ?_
      rw [← map_sub]
      exact mul_le_mul (add_le_add (norm_h1DerivL_le w) (norm_h1DerivL_le v)) (norm_h1DerivL_le _)
        (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc L * ‖v‖ * ∫ x : ℝ, |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|
        ≤ L * ‖v‖ * ((‖w‖ + ‖v‖) * ‖w - v‖) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖ := by ring
  have h3_bd : ∫ x : ℝ, 2 * (L * ‖w - v‖) * |bFamilyPotential 2 w x| ≤
      2 * L * ‖w‖ ^ 2 * ‖w - v‖ := by
    rw [integral_const_mul]
    calc 2 * (L * ‖w - v‖) * ∫ x : ℝ, |bFamilyPotential 2 w x|
        ≤ 2 * (L * ‖w - v‖) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (integral_abs_bFamilyPotential_two_le w) (by positivity)
      _ = 2 * L * ‖w‖ ^ 2 * ‖w - v‖ := by ring
  have h4_bd : ∫ x : ℝ, 2 * (L * ‖v‖) * |bFamilyPotential 2 w x - bFamilyPotential 2 v x| ≤
      4 * L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖ := by
    rw [integral_const_mul]
    calc 2 * (L * ‖v‖) * ∫ x : ℝ, |bFamilyPotential 2 w x - bFamilyPotential 2 v x|
        ≤ 2 * (L * ‖v‖) * (2 * (‖w‖ + ‖v‖) * ‖w - v‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_bFamilyPotential_two_sub_le w v) (by positivity)
      _ = 4 * L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖ := by ring
  have hsum1 := integral_add (hi1.add hi2) (hi3.add hi4)
  have hsum2 := integral_add hi1 hi2
  have hsum3 := integral_add hi3 hi4
  dsimp only [Pi.add_apply] at hsum1 hsum2 hsum3
  calc ∫ x : ℝ, |chEnergyFlux w x - chEnergyFlux v x|
      ≤ ∫ x : ℝ, ((L * ‖w - v‖ * (h1DerivL w x) ^ 2 +
            L * ‖v‖ * |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|) +
          (2 * (L * ‖w - v‖) * |bFamilyPotential 2 w x| +
            2 * (L * ‖v‖) * |bFamilyPotential 2 w x - bFamilyPotential 2 v x|)) :=
        integral_mono_ae ((integrable_chEnergyFlux w).sub (integrable_chEnergyFlux v)).abs
          ((hi1.add hi2).add (hi3.add hi4)) hpt
    _ = ((∫ x : ℝ, L * ‖w - v‖ * (h1DerivL w x) ^ 2) +
          ∫ x : ℝ, L * ‖v‖ * |(h1DerivL w x) ^ 2 - (h1DerivL v x) ^ 2|) +
        ((∫ x : ℝ, 2 * (L * ‖w - v‖) * |bFamilyPotential 2 w x|) +
          ∫ x : ℝ, 2 * (L * ‖v‖) * |bFamilyPotential 2 w x - bFamilyPotential 2 v x|) := by
        rw [hsum1, hsum2, hsum3]
    _ ≤ (L * ‖w‖ ^ 2 * ‖w - v‖ + L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖) +
        (2 * L * ‖w‖ ^ 2 * ‖w - v‖ + 4 * L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖) :=
        add_le_add (add_le_add h1_bd h2_bd) (add_le_add h3_bd h4_bd)
    _ ≤ 5 * L * (‖w‖ + ‖v‖) ^ 2 * ‖w - v‖ := by
        have hnn : 0 ≤ L * ‖w - v‖ := mul_nonneg hL_nn (norm_nonneg _)
        have hpoly : 3 * ‖w‖ ^ 2 + 5 * ‖v‖ * (‖w‖ + ‖v‖) ≤ 5 * (‖w‖ + ‖v‖) ^ 2 := by
          nlinarith [norm_nonneg w, norm_nonneg v]
        calc (L * ‖w‖ ^ 2 * ‖w - v‖ + L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖) +
              (2 * L * ‖w‖ ^ 2 * ‖w - v‖ + 4 * L * ‖v‖ * (‖w‖ + ‖v‖) * ‖w - v‖)
            = (L * ‖w - v‖) * (3 * ‖w‖ ^ 2 + 5 * ‖v‖ * (‖w‖ + ‖v‖)) := by ring
          _ ≤ (L * ‖w - v‖) * (5 * (‖w‖ + ‖v‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hpoly hnn
          _ = 5 * L * (‖w‖ + ‖v‖) ^ 2 * ‖w - v‖ := by ring

private lemma continuousOn_integral_mul_chEnergyDensity
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : ContinuousOn u (Ici 0))
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hw_bd : ∀ x, |w x| ≤ M) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, w x * chEnergyDensity (u t) x) (Ici 0) := by
  intro t₀ ht₀
  have hM : 0 ≤ M := (abs_nonneg (w 0)).trans (hw_bd 0)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦ M * (2 * (‖u t‖ + ‖u t₀‖) * ‖u t - u t₀‖))
      (𝓝[Ici 0] t₀) (𝓝 0) := by
    have hct := hu t₀ ht₀
    have hc : ContinuousWithinAt (fun t : ℝ ↦ M * (2 * (‖u t‖ + ‖u t₀‖) * ‖u t - u t₀‖))
        (Ici 0) t₀ :=
      continuousWithinAt_const.mul ((continuousWithinAt_const.mul
        (hct.norm.add continuousWithinAt_const)).mul (hct.sub continuousWithinAt_const).norm)
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi_t := (integrable_chEnergyDensity (u t)).bdd_mul (c := M) hw_meas
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd x)
  have hi_t0 := (integrable_chEnergyDensity (u t₀)).bdd_mul (c := M) hw_meas
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd x)
  have hi_diff := ((integrable_chEnergyDensity (u t)).sub
    (integrable_chEnergyDensity (u t₀))).abs.const_mul M
  rw [← integral_sub hi_t hi_t0, Real.norm_eq_abs]
  have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
    (fun x : ℝ ↦ w x * chEnergyDensity (u t) x - w x * chEnergyDensity (u t₀) x)
  simp only [Real.norm_eq_abs] at h0
  calc |∫ x : ℝ, w x * chEnergyDensity (u t) x - w x * chEnergyDensity (u t₀) x|
      ≤ ∫ x : ℝ, |w x * chEnergyDensity (u t) x - w x * chEnergyDensity (u t₀) x| := h0
    _ ≤ ∫ x : ℝ, M * |chEnergyDensity (u t) x - chEnergyDensity (u t₀) x| := by
        refine integral_mono (hi_t.sub hi_t0).abs hi_diff fun x ↦ ?_
        dsimp only; rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)
    _ = M * ∫ x : ℝ, |chEnergyDensity (u t) x - chEnergyDensity (u t₀) x| :=
        integral_const_mul _ _
    _ ≤ M * (2 * (‖u t‖ + ‖u t₀‖) * ‖u t - u t₀‖) :=
        mul_le_mul_of_nonneg_left (integral_abs_chEnergyDensity_sub_le (u t) (u t₀)) hM

theorem continuousOn_integral_mul_chEnergyFlux
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : ContinuousOn u (Ici 0))
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hw_bd : ∀ x, |w x| ≤ M) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, w x * chEnergyFlux (u t) x) (Ici 0) := by
  intro t₀ ht₀
  have hM : 0 ≤ M := (abs_nonneg (w 0)).trans (hw_bd 0)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦
      M * (5 * ‖h1ToLInftyL‖ * (‖u t‖ + ‖u t₀‖) ^ 2 * ‖u t - u t₀‖)) (𝓝[Ici 0] t₀) (𝓝 0) := by
    have hct := hu t₀ ht₀
    have hc : ContinuousWithinAt (fun t : ℝ ↦
        M * (5 * ‖h1ToLInftyL‖ * (‖u t‖ + ‖u t₀‖) ^ 2 * ‖u t - u t₀‖)) (Ici 0) t₀ :=
      continuousWithinAt_const.mul (((continuousWithinAt_const.mul
        ((hct.norm.add continuousWithinAt_const).pow 2))).mul
        (hct.sub continuousWithinAt_const).norm)
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi_t := (integrable_chEnergyFlux (u t)).bdd_mul (c := M) hw_meas
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd x)
  have hi_t0 := (integrable_chEnergyFlux (u t₀)).bdd_mul (c := M) hw_meas
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd x)
  have hi_diff := ((integrable_chEnergyFlux (u t)).sub
    (integrable_chEnergyFlux (u t₀))).abs.const_mul M
  rw [← integral_sub hi_t hi_t0, Real.norm_eq_abs]
  have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
    (fun x : ℝ ↦ w x * chEnergyFlux (u t) x - w x * chEnergyFlux (u t₀) x)
  simp only [Real.norm_eq_abs] at h0
  calc |∫ x : ℝ, w x * chEnergyFlux (u t) x - w x * chEnergyFlux (u t₀) x|
      ≤ ∫ x : ℝ, |w x * chEnergyFlux (u t) x - w x * chEnergyFlux (u t₀) x| := h0
    _ ≤ ∫ x : ℝ, M * |chEnergyFlux (u t) x - chEnergyFlux (u t₀) x| := by
        refine integral_mono (hi_t.sub hi_t0).abs hi_diff fun x ↦ ?_
        dsimp only; rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)
    _ = M * ∫ x : ℝ, |chEnergyFlux (u t) x - chEnergyFlux (u t₀) x| :=
        integral_const_mul _ _
    _ ≤ M * (5 * ‖h1ToLInftyL‖ * (‖u t‖ + ‖u t₀‖) ^ 2 * ‖u t - u t₀‖) :=
        mul_le_mul_of_nonneg_left (integral_abs_chEnergyFlux_sub_le (u t) (u t₀)) hM

private lemma integrable_testFunction_smul_real (φ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) :
    Integrable (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then v t else 0)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then v t else 0)) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : 0 < t
    · have hev : (fun s : ℝ ↦ (φ : ℝ → ℝ) s • (if 0 ≤ s then v s else 0)) =ᶠ[𝓝 t]
          fun s ↦ (φ : ℝ → ℝ) s • v s := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        rw [ite_eq_left hs.le]
      have hc : ContinuousAt (fun s : ℝ ↦ (φ : ℝ → ℝ) s • v s) t :=
        φ.contDiff.continuous.continuousAt.smul
          ((hv t (le_of_lt ht)).continuousAt (mem_nhds_iff.mpr
            ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, ht⟩))
      exact hc.congr hev.symm
    · have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ ht (φ.tsupport_subset hm)
      have hopen : IsOpen (tsupport (φ : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev : (fun s : ℝ ↦ (φ : ℝ → ℝ) s • (if 0 ≤ s then v s else 0)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds ht_not] with s hs
        rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, Pi.zero_apply]
      exact continuousAt_const.congr hev.symm
  exact hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right

private lemma integral_mul_chEnergyDensity_sub_eq_of_testFunction
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) {a c : ℝ} (ha : 0 ≤ a) (hcc : 0 ≤ c) :
    (∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u c) x) -
      (∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u a) x) =
    ∫ r in a..c, ∫ x : ℝ, deriv (χ : ℝ → ℝ) x * chEnergyFlux (u r) x := by
  obtain ⟨hw, hcons⟩ := (isConservativeCHSolution_iff u).mp hc
  have hu_cont : ContinuousOn u (Ici 0) :=
    (isWeakBFamilySolution_def 2 u).mp ((isWeakCHSolution_iff u).mp hw) |>.1
  obtain ⟨M₀, hM₀⟩ := χ.contDiff.continuous.bounded_above_of_compact_support χ.hasCompactSupport
  obtain ⟨M₁, hM₁⟩ :=
    (χ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
      χ.hasCompactSupport.deriv
  let E : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u t) x else 0
  let F : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ x : ℝ, deriv (χ : ℝ → ℝ) x * chEnergyFlux (u t) x else 0
  have hE_cont : ContinuousOn (fun t ↦ ∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u t) x) (Ici 0) :=
    continuousOn_integral_mul_chEnergyDensity hu_cont χ.contDiff.continuous.aestronglyMeasurable hM₀
  have hF_cont : ContinuousOn
      (fun t ↦ ∫ x : ℝ, deriv (χ : ℝ → ℝ) x * chEnergyFlux (u t) x) (Ici 0) :=
    continuousOn_integral_mul_chEnergyFlux hu_cont
      (χ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable hM₁
  have hwline : HasWeakLineDerivOn volume ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ E F 1 := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      (hE_cont.mono Ioi_subset_Ici_self |>.congr fun t ht ↦ ite_eq_left ht.le).locallyIntegrableOn
        measurableSet_Ioi,
      (hF_cont.mono Ioi_subset_Ici_self |>.congr fun t ht ↦ ite_eq_left ht.le).locallyIntegrableOn
        measurableSet_Ioi, fun φ ↦ ?_⟩
    let φ' : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ∂_{(1 : ℝ)} φ
    have hi1 : Integrable (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t • E t) volume := by
      have heq : (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t • E t) = fun t ↦ (φ' : ℝ → ℝ) t • E t := by
        ext t; rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
      rw [heq]; exact integrable_testFunction_smul_real φ' hE_cont
    have hi2 : Integrable (fun t : ℝ ↦ (φ : ℝ → ℝ) t • F t) volume :=
      integrable_testFunction_smul_real φ hF_cont
    have hi1_line : Integrable (fun t : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • E t) volume := by
      refine hi1.congr (.of_forall fun t ↦ ?_)
      dsimp only; rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_one_apply_eq_deriv]
    let U₀ : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let W₀ : Opens (ℝ × ℝ) := ⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩
    have hV : (U₀ : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) ⊆ (W₀ : Set (ℝ × ℝ)) :=
      fun _ hp ↦ ⟨hp.1, trivial⟩
    let η : 𝓓(W₀, ℝ) := TestFunction.prodSMulCLM χ hV φ
    have hcongr : (∫ t : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • E t + (φ : ℝ → ℝ) t • F t)) =
        ∫ t : ℝ, ∫ x : ℝ,
          deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) +
          deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
            (h1ValueL (u t) x * (h1DerivL (u t) x) ^ 2 +
              2 * h1ValueL (u t) x * bFamilyPotential 2 (u t) x) := by
      have hadd0 := integral_add hi1_line hi2
      rw [hadd0]
      have h1_eq : (∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • E t) =
          ∫ t : ℝ, deriv (φ : ℝ → ℝ) t * E t := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
          smul_eq_mul]
      have h2_eq : (∫ t : ℝ, (φ : ℝ → ℝ) t • F t) = ∫ t : ℝ, (φ : ℝ → ℝ) t * F t :=
        integral_congr_ae (.of_forall fun _ ↦ smul_eq_mul _ _)
      have hadd1 := integral_add (hi1.congr (.of_forall fun _ ↦ smul_eq_mul _ _))
        (hi2.congr (.of_forall fun _ ↦ smul_eq_mul _ _))
      rw [h1_eq, h2_eq, ← hadd1]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hds : ∀ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t =
          deriv (φ : ℝ → ℝ) t * (χ : ℝ → ℝ) x := fun x ↦ by
        have heq' : (fun s : ℝ ↦ (η : ℝ × ℝ → ℝ) (s, x)) =
            fun s ↦ (χ : ℝ → ℝ) x * (φ : ℝ → ℝ) s := by
          ext s; dsimp only [η]; rw [TestFunction.prodSMulCLM_apply, smul_eq_mul]
        rw [heq', deriv_const_mul _ (φ.contDiff.differentiable (by simp) t), mul_comm]
      have hdx : ∀ x : ℝ, deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x =
          (φ : ℝ → ℝ) t * deriv (χ : ℝ → ℝ) x := fun x ↦ by
        have heq' : (fun y : ℝ ↦ (η : ℝ × ℝ → ℝ) (t, y)) =
            fun y ↦ (φ : ℝ → ℝ) t * (χ : ℝ → ℝ) y := by
          ext y; dsimp only [η]; rw [TestFunction.prodSMulCLM_apply, smul_eq_mul, mul_comm]
        rw [heq', deriv_const_mul _ (χ.contDiff.differentiable (by simp) x)]
      by_cases ht : 0 < t
      · dsimp only [E, F]
        rw [ite_eq_left ht.le, ite_eq_left ht.le, ← integral_const_mul, ← integral_const_mul]
        have hi_x1 : Integrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) t *
            ((χ : ℝ → ℝ) x * chEnergyDensity (u t) x)) volume :=
          ((integrable_chEnergyDensity (u t)).bdd_mul (c := M₀)
            χ.contDiff.continuous.aestronglyMeasurable
            (.of_forall fun x ↦ hM₀ x)).const_mul (deriv (φ : ℝ → ℝ) t)
        have hi_x2 : Integrable (fun x : ℝ ↦ (φ : ℝ → ℝ) t *
            (deriv (χ : ℝ → ℝ) x * chEnergyFlux (u t) x)) volume :=
          ((integrable_chEnergyFlux (u t)).bdd_mul (c := M₁)
            (χ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable
            (.of_forall fun x ↦ hM₁ x)).const_mul ((φ : ℝ → ℝ) t)
        have hadd_x := integral_add hi_x1 hi_x2
        rw [← hadd_x]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hds x, hdx x, chEnergyDensity_def, chEnergyFlux_def]; ring
      · have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ ht (φ.tsupport_subset hm)
        have hφ0 : (φ : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport ht_not
        have hφ'0 : deriv (φ : ℝ → ℝ) t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ ht_not (tsupport_deriv_subset hm)
        dsimp only
        rw [hφ0, hφ'0, zero_mul, zero_mul, add_zero]
        symm
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hds x, hdx x, hφ0, hφ'0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero]
        rfl
    have hz : ∫ t : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • E t + (φ : ℝ → ℝ) t • F t) = 0 :=
      hcongr.trans (hcons η)
    have hadd0 := integral_add hi1_line hi2
    rw [hadd0] at hz
    linarith
  let T : ℝ := max a c + 1
  have ha_mem : a ∈ Icc 0 T := ⟨ha, by linarith [le_max_left a c]⟩
  have hc_mem : c ∈ Icc 0 T := ⟨hcc, by linarith [le_max_right a c]⟩
  let I₀ : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  have hF_cont_Icc : ContinuousOn F (Icc 0 T) :=
    (hF_cont.mono Icc_subset_Ici_self).congr fun t ht ↦ by
      dsimp only [F]; rw [ite_eq_left (mem_Icc.mp ht).1]
  have hF_int : IntegrableOn F (I₀ : Set ℝ) volume :=
    hF_cont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsub := (hwline.mono (Ω' := I₀) fun _ hx ↦ (mem_Ioo.mp hx).1).integral_eq_sub hF_int
    (hE_cont.mono Icc_subset_Ici_self)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ite_eq_left (mem_Ioo.mp ht).1.le)
    ha_mem hc_mem
  have hEc : E c = ∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u c) x := ite_eq_left hcc
  have hEa : E a = ∫ x : ℝ, (χ : ℝ → ℝ) x * chEnergyDensity (u a) x := ite_eq_left ha
  have hint_F : ∫ r in a..c, F r =
      ∫ r in a..c, ∫ x : ℝ, deriv (χ : ℝ → ℝ) x * chEnergyFlux (u r) x := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr0 : 0 ≤ r := by
      rcases le_total a c with hle | hle
      · rw [Set.uIcc_of_le hle, mem_Icc] at hr; exact ha.trans hr.1
      · rw [Set.uIcc_of_ge hle, mem_Icc] at hr; exact hcc.trans hr.1
    exact ite_eq_left hr0
  rw [← hint_F, hsub, ← hEc, ← hEa]

private lemma integral_mul_chEnergyDensity_sub_eq_of_compactSupport
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g')
    (hg_supp : HasCompactSupport g) {a c : ℝ} (ha : 0 ≤ a) (hcc : 0 ≤ c) :
    (∫ x : ℝ, g x * chEnergyDensity (u c) x) - (∫ x : ℝ, g x * chEnergyDensity (u a) x) =
      ∫ r in a..c, ∫ x : ℝ, g' x * chEnergyFlux (u r) x := by
  obtain ⟨hw, _⟩ := (isConservativeCHSolution_iff u).mp hc
  have hu_cont : ContinuousOn u (Ici 0) :=
    (isWeakBFamilySolution_def 2 u).mp ((isWeakCHSolution_iff u).mp hw) |>.1
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  obtain ⟨M₀, hM₀⟩ := hgc.bounded_above_of_compact_support hg_supp
  have hg'_supp : HasCompactSupport g' :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx ↦
      tsupport_deriv_subset (subset_tsupport (deriv g) (by
        rw [Function.mem_support, (hd x).deriv]; exact hx))
  obtain ⟨M₁, hM₁⟩ := hg'c.bounded_above_of_compact_support hg'_supp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (g' 0)).trans (hM₁ 0)
  let ρ (k : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking (c := (0 : ℝ)) one_pos k
  let χk (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨(ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g,
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ρ k).contDiff_normed hgc.locallyIntegrable,
      (ρ k).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hg_supp, subset_univ _⟩
  have hχk_deriv : ∀ (k : ℕ) (x : ℝ),
      deriv (χk k : ℝ → ℝ) x = ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g') x := fun k x ↦ by
    have hg_cd1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
      ⟨fun y ↦ (hd y).differentiableAt, by
        have heq : deriv g = g' := funext fun y ↦ (hd y).deriv
        rwa [heq]⟩
    have hf := hg_supp.fderiv_convolution_right_apply (lsmul ℝ ℝ)
      ((ρ k).integrable_normed (μ := volume)).locallyIntegrable hg_cd1 x 1
    rw [← fderiv_apply_one_eq_deriv, TestFunction.coe_mk, hf]
    congr 1; ext y; rw [fderiv_apply_one_eq_deriv, (hd y).deriv]
  have htu_g : TendstoUniformly (fun k : ℕ ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g) g atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (hg_supp.uniformContinuous_of_continuous hgc)
  have htu_g' : TendstoUniformly (fun k : ℕ ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g') g'
      atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (hg'_supp.uniformContinuous_of_continuous hg'c)
  have hχk_lim : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ (χk k : ℝ → ℝ) x) atTop (𝓝 (g x)) := fun x ↦
    htu_g.tendsto_at x
  have hχk'_lim : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ deriv (χk k : ℝ → ℝ) x) atTop (𝓝 (g' x)) :=
    fun x ↦ (htu_g'.tendsto_at x).congr fun k ↦ (hχk_deriv k x).symm
  have hLHS : Tendsto (fun k : ℕ ↦
      (∫ x : ℝ, (χk k : ℝ → ℝ) x * chEnergyDensity (u c) x) -
        ∫ x : ℝ, (χk k : ℝ → ℝ) x * chEnergyDensity (u a) x)
      atTop (𝓝 ((∫ x : ℝ, g x * chEnergyDensity (u c) x) -
        ∫ x : ℝ, g x * chEnergyDensity (u a) x)) := by
    have hside (s : ℝ) : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, (χk k : ℝ → ℝ) x * chEnergyDensity (u s) x)
        atTop (𝓝 (∫ x : ℝ, g x * chEnergyDensity (u s) x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ M₀ * chEnergyDensity (u s) x)
        (fun k ↦ (χk k).contDiff.continuous.aestronglyMeasurable.mul
          (integrable_chEnergyDensity (u s)).aestronglyMeasurable)
        ((integrable_chEnergyDensity (u s)).const_mul M₀)
        (fun k ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ (hχk_lim x).mul_const _)
      have hconv_le : |((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g) x| ≤ M₀ := by
        simpa only [Real.norm_eq_abs] using (ρ k).norm_normed_convolution_le hM₀ x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chEnergyDensity_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right hconv_le (chEnergyDensity_nonneg _ _)
    exact (hside c).sub (hside a)
  obtain ⟨C_norm, hC_norm⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hu_cont.norm.mono fun r hr ↦ by
      rcases le_total a c with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr; exact ha.trans hr.1
      · rw [uIcc_of_ge hle, mem_Icc] at hr; exact hcc.trans hr.1)
  let B_flux : ℝ := M₁ * (3 * ‖h1ToLInftyL‖ * (max C_norm 0) ^ 3)
  have hRHS : Tendsto (fun k : ℕ ↦
      ∫ r in a..c, ∫ x : ℝ, deriv (χk k : ℝ → ℝ) x * chEnergyFlux (u r) x)
      atTop (𝓝 (∫ r in a..c, ∫ x : ℝ, g' x * chEnergyFlux (u r) x)) := by
    let Fk (k : ℕ) (r : ℝ) : ℝ := ∫ x : ℝ, deriv (χk k : ℝ → ℝ) x * chEnergyFlux (u r) x
    have hFk_meas (k : ℕ) : AEStronglyMeasurable (Fk k) (volume.restrict (uIoc a c)) := by
      have hc_r := continuousOn_integral_mul_chEnergyFlux hu_cont
        ((χk k).contDiff.continuous_deriv (by simp)).aestronglyMeasurable (M := M₁) fun x ↦ by
          rw [hχk_deriv k x]
          simpa only [Real.norm_eq_abs] using (ρ k).norm_normed_convolution_le hM₁ x
      refine (hc_r.mono fun r hr ↦ ?_).aestronglyMeasurable measurableSet_uIoc
      have hr' := uIoc_subset_uIcc hr
      rcases le_total a c with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr'; exact ha.trans hr'.1
      · rw [uIcc_of_ge hle, mem_Icc] at hr'; exact hcc.trans hr'.1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ B_flux) (.of_forall hFk_meas) ?_ intervalIntegrable_const ?_
    · refine .of_forall fun k ↦ .of_forall fun r hr ↦ ?_
      have hi1 := (integrable_chEnergyFlux (u r)).bdd_mul (c := M₁)
        ((χk k).contDiff.continuous_deriv (by simp)).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, hχk_deriv k x]
          simpa only [Real.norm_eq_abs] using (ρ k).norm_normed_convolution_le hM₁ x)
      have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (fun x : ℝ ↦ deriv (χk k : ℝ → ℝ) x * chEnergyFlux (u r) x)
      simp only [Real.norm_eq_abs] at h0
      have hnr : ‖u r‖ ≤ max C_norm 0 := by
        have h1 := hC_norm r (uIoc_subset_uIcc hr)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      calc |Fk k r| ≤ ∫ x : ℝ, |deriv (χk k : ℝ → ℝ) x * chEnergyFlux (u r) x| := h0
        _ ≤ ∫ x : ℝ, M₁ * |chEnergyFlux (u r) x| := by
            refine integral_mono hi1.abs ((integrable_chEnergyFlux (u r)).abs.const_mul M₁)
              fun x ↦ ?_
            dsimp only; rw [abs_mul, hχk_deriv k x]
            exact mul_le_mul_of_nonneg_right
              (by simpa only [Real.norm_eq_abs] using (ρ k).norm_normed_convolution_le hM₁ x)
              (abs_nonneg _)
        _ = M₁ * ∫ x : ℝ, |chEnergyFlux (u r) x| := integral_const_mul _ _
        _ ≤ M₁ * (3 * ‖h1ToLInftyL‖ * ‖u r‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (integral_abs_chEnergyFlux_le (u r)) hM₁_nn
        _ ≤ B_flux := by
            dsimp only [B_flux]
            have hpow : ‖u r‖ ^ 3 ≤ (max C_norm 0) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) hnr 3
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hM₁_nn
    · refine .of_forall fun r _ ↦ ?_
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ M₁ * |chEnergyFlux (u r) x|)
        (fun k ↦ ((χk k).contDiff.continuous_deriv (by simp)).aestronglyMeasurable.mul
          (integrable_chEnergyFlux (u r)).aestronglyMeasurable)
        ((integrable_chEnergyFlux (u r)).abs.const_mul M₁)
        (fun k ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ (hχk'_lim x).mul_const _)
      rw [Real.norm_eq_abs, abs_mul, hχk_deriv k x]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using (ρ k).norm_normed_convolution_le hM₁ x)
        (abs_nonneg _)
  have heq_seq : (fun k : ℕ ↦ (∫ x : ℝ, (χk k : ℝ → ℝ) x * chEnergyDensity (u c) x) -
      ∫ x : ℝ, (χk k : ℝ → ℝ) x * chEnergyDensity (u a) x) =
      fun k : ℕ ↦ ∫ r in a..c, ∫ x : ℝ, deriv (χk k : ℝ → ℝ) x * chEnergyFlux (u r) x :=
    funext fun k ↦ integral_mul_chEnergyDensity_sub_eq_of_testFunction hc (χk k) ha hcc
  exact tendsto_nhds_unique hLHS (heq_seq ▸ hRHS)

/-- Weak spatial pairing identity for the Camassa–Holm energy density `u² + (u')²` against any
bounded `C¹` weight `w` with bounded derivative `w'`:
`∫ w(x) (u² + (u')²)(c, x) dx - ∫ w(x) (u² + (u')²)(a, x) dx =`
`∫_a^c ∫ w'(x) (u (u')² + 2 u G(u² + (1/2) (u')²))(r, x) dx dr`. -/
theorem integral_mul_chEnergyDensity_sub_eq_of_isConservativeCHSolution
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    {w w' : ℝ → ℝ} (hd : ∀ x, HasDerivAt w (w' x) x) (hw'c : Continuous w')
    {M M' : ℝ} (hw_bd : ∀ x, |w x| ≤ M) (hw'_bd : ∀ x, |w' x| ≤ M')
    {a c : ℝ} (ha : 0 ≤ a) (hcc : 0 ≤ c) :
    (∫ x : ℝ, w x * chEnergyDensity (u c) x) - (∫ x : ℝ, w x * chEnergyDensity (u a) x) =
      ∫ r in a..c, ∫ x : ℝ, w' x * chEnergyFlux (u r) x := by
  obtain ⟨hw, _⟩ := (isConservativeCHSolution_iff u).mp hc
  have hu_cont : ContinuousOn u (Ici 0) :=
    (isWeakBFamilySolution_def 2 u).mp ((isWeakCHSolution_iff u).mp hw) |>.1
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hM_nn : 0 ≤ M := (abs_nonneg (w 0)).trans (hw_bd 0)
  have hM'_nn : 0 ≤ M' := (abs_nonneg (w' 0)).trans (hw'_bd 0)
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Mb, hMb⟩ :=
    ((bump.contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
      bump.hasCompactSupport.deriv
  have hMb_nn : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by positivity
  let wn (n : ℕ) (x : ℝ) : ℝ := bump (x / R n) * w x
  let wn' (n : ℕ) (x : ℝ) : ℝ :=
    (R n)⁻¹ * deriv bump (x / R n) * w x + bump (x / R n) * w' x
  have hwn_deriv (n : ℕ) (x : ℝ) : HasDerivAt (wn n) (wn' n x) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / R n) (R n)⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const (R n)⁻¹
    have hb :=
      (((bump.contDiff (n := 1)).differentiable one_ne_zero (x / R n)).hasDerivAt).comp x hdiv
    refine (hb.mul (hd x)).congr_deriv ?_
    dsimp only [Function.comp_def, wn']; ring
  have hwn'_cont (n : ℕ) : Continuous (wn' n) :=
    ((continuous_const.mul (((bump.contDiff (n := 1)).continuous_deriv le_rfl).comp
      (continuous_id.div_const _))).mul hwc).add
      ((bump.continuous.comp (continuous_id.div_const _)).mul hw'c)
  have hwn_supp (n : ℕ) : HasCompactSupport (wn n) := by
    have hs : HasCompactSupport (fun x : ℝ ↦ bump (x / R n)) := by
      have heq : (fun x : ℝ ↦ bump (x / R n)) =
          (bump : ℝ → ℝ) ∘ ⇑(Homeomorph.mulRight₀ (R n)⁻¹ (inv_ne_zero (hR_pos n).ne')) := by
        ext x; simp only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
      rw [heq]
      exact bump.hasCompactSupport.comp_homeomorph _
    exact hs.mul_right
  have hwn_bd (n : ℕ) (x : ℝ) : |wn n x| ≤ M := by
    dsimp only [wn]; rw [abs_mul]
    calc |bump (x / R n)| * |w x| ≤ 1 * M :=
          mul_le_mul (by rw [abs_of_nonneg (bump.nonneg' _)]; exact bump.le_one)
            (hw_bd x) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  let K' : ℝ := Mb * M + M'
  have hK'_nn : 0 ≤ K' := by positivity
  have hwn'_bd (n : ℕ) (x : ℝ) : |wn' n x| ≤ K' := by
    dsimp only [wn']
    have hR1 : (R n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n])
    calc |(R n)⁻¹ * deriv bump (x / R n) * w x + bump (x / R n) * w' x|
        ≤ |(R n)⁻¹ * deriv bump (x / R n) * w x| + |bump (x / R n) * w' x| := abs_add_le _ _
      _ = (R n)⁻¹ * |deriv bump (x / R n)| * |w x| + |bump (x / R n)| * |w' x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hR_pos n))]
      _ ≤ 1 * Mb * M + 1 * M' := by
          gcongr
          · simpa only [Real.norm_eq_abs] using hMb (x / R n)
          · exact hw_bd x
          · rw [abs_of_nonneg (bump.nonneg' _)]; exact bump.le_one
          · exact hw'_bd x
      _ = K' := by dsimp only [K']; ring
  have hwn_lim (x : ℝ) : Tendsto (fun n : ℕ ↦ wn n x) atTop (𝓝 (w x)) := by
    have hev : ∀ᶠ n : ℕ in atTop, wn n x = w x := by
      filter_upwards [eventually_gt_atTop (Nat.ceil |x|)] with n hn
      have hxlt : |x / R n| < 1 := by
        rw [abs_div, abs_of_pos (hR_pos n), div_lt_one (hR_pos n)]
        have hc : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
        have hn' : ((Nat.ceil |x| : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
        dsimp only [R]; linarith
      dsimp only [wn]
      rw [bump.one_of_mem_closedBall (by rw [Real.closedBall_eq_Icc]; constructor <;>
        linarith [(abs_lt.mp hxlt).1, (abs_lt.mp hxlt).2]), one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hwn'_lim (x : ℝ) : Tendsto (fun n : ℕ ↦ wn' n x) atTop (𝓝 (w' x)) := by
    have hev : ∀ᶠ n : ℕ in atTop, wn' n x = w' x := by
      filter_upwards [eventually_gt_atTop (Nat.ceil |x|)] with n hn
      have hxlt : |x / R n| < 1 := by
        rw [abs_div, abs_of_pos (hR_pos n), div_lt_one (hR_pos n)]
        have hc : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
        have hn' : ((Nat.ceil |x| : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
        dsimp only [R]; linarith
      have hb1 : (fun y : ℝ ↦ bump y) =ᶠ[𝓝 (x / R n)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hxlt)] with y hy
        exact bump.one_of_mem_closedBall (by
          rw [Real.closedBall_eq_Icc]; constructor <;>
            linarith [(mem_Ioo.mp hy).1, (mem_Ioo.mp hy).2])
      have hd0 : deriv bump (x / R n) = 0 := by
        rw [hb1.deriv_eq]; exact deriv_const _ (1 : ℝ)
      dsimp only [wn']
      rw [hd0, mul_zero, zero_mul, zero_add,
        bump.one_of_mem_closedBall (by rw [Real.closedBall_eq_Icc]; constructor <;>
          linarith [(abs_lt.mp hxlt).1, (abs_lt.mp hxlt).2]), one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hLHS : Tendsto (fun n : ℕ ↦
      (∫ x : ℝ, wn n x * chEnergyDensity (u c) x) - ∫ x : ℝ, wn n x * chEnergyDensity (u a) x)
      atTop (𝓝 ((∫ x : ℝ, w x * chEnergyDensity (u c) x) -
        ∫ x : ℝ, w x * chEnergyDensity (u a) x)) := by
    have hside (s : ℝ) : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, wn n x * chEnergyDensity (u s) x)
        atTop (𝓝 (∫ x : ℝ, w x * chEnergyDensity (u s) x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ M * chEnergyDensity (u s) x)
        (fun n ↦ (bump.continuous.comp (continuous_id.div_const _)).mul hwc
          |>.aestronglyMeasurable.mul (integrable_chEnergyDensity (u s)).aestronglyMeasurable)
        ((integrable_chEnergyDensity (u s)).const_mul M)
        (fun n ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ (hwn_lim x).mul_const _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chEnergyDensity_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hwn_bd n x) (chEnergyDensity_nonneg _ _)
    exact (hside c).sub (hside a)
  obtain ⟨C_norm, hC_norm⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hu_cont.norm.mono fun r hr ↦ by
      rcases le_total a c with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr; exact ha.trans hr.1
      · rw [uIcc_of_ge hle, mem_Icc] at hr; exact hcc.trans hr.1)
  let B_flux : ℝ := K' * (3 * ‖h1ToLInftyL‖ * (max C_norm 0) ^ 3)
  have hRHS : Tendsto (fun n : ℕ ↦ ∫ r in a..c, ∫ x : ℝ, wn' n x * chEnergyFlux (u r) x)
      atTop (𝓝 (∫ r in a..c, ∫ x : ℝ, w' x * chEnergyFlux (u r) x)) := by
    let Fn (n : ℕ) (r : ℝ) : ℝ := ∫ x : ℝ, wn' n x * chEnergyFlux (u r) x
    have hFn_meas (n : ℕ) : AEStronglyMeasurable (Fn n) (volume.restrict (uIoc a c)) := by
      have hc_r := continuousOn_integral_mul_chEnergyFlux hu_cont
        (hwn'_cont n).aestronglyMeasurable (M := K') (hwn'_bd n)
      refine (hc_r.mono fun r hr ↦ ?_).aestronglyMeasurable measurableSet_uIoc
      have hr' := uIoc_subset_uIcc hr
      rcases le_total a c with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr'; exact ha.trans hr'.1
      · rw [uIcc_of_ge hle, mem_Icc] at hr'; exact hcc.trans hr'.1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ B_flux) (.of_forall hFn_meas) ?_ intervalIntegrable_const ?_
    · refine .of_forall fun n ↦ .of_forall fun r hr ↦ ?_
      have hi1 := (integrable_chEnergyFlux (u r)).bdd_mul (c := K')
        (hwn'_cont n).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact hwn'_bd n x)
      have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (fun x : ℝ ↦ wn' n x * chEnergyFlux (u r) x)
      simp only [Real.norm_eq_abs] at h0
      have hnr : ‖u r‖ ≤ max C_norm 0 := by
        have h1 := hC_norm r (uIoc_subset_uIcc hr)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      calc |Fn n r| ≤ ∫ x : ℝ, |wn' n x * chEnergyFlux (u r) x| := h0
        _ ≤ ∫ x : ℝ, K' * |chEnergyFlux (u r) x| := by
            refine integral_mono hi1.abs ((integrable_chEnergyFlux (u r)).abs.const_mul K')
              fun x ↦ ?_
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hwn'_bd n x) (abs_nonneg _)
        _ = K' * ∫ x : ℝ, |chEnergyFlux (u r) x| := integral_const_mul _ _
        _ ≤ K' * (3 * ‖h1ToLInftyL‖ * ‖u r‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (integral_abs_chEnergyFlux_le (u r)) hK'_nn
        _ ≤ B_flux := by
            dsimp only [B_flux]
            have hpow : ‖u r‖ ^ 3 ≤ (max C_norm 0) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) hnr 3
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hK'_nn
    · refine .of_forall fun r _ ↦ ?_
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ K' * |chEnergyFlux (u r) x|)
        (fun n ↦ (hwn'_cont n).aestronglyMeasurable.mul
          (integrable_chEnergyFlux (u r)).aestronglyMeasurable)
        ((integrable_chEnergyFlux (u r)).abs.const_mul K')
        (fun n ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ (hwn'_lim x).mul_const _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hwn'_bd n x) (abs_nonneg _)
  have heq_seq : (fun n : ℕ ↦ (∫ x : ℝ, wn n x * chEnergyDensity (u c) x) -
      ∫ x : ℝ, wn n x * chEnergyDensity (u a) x) =
      fun n : ℕ ↦ ∫ r in a..c, ∫ x : ℝ, wn' n x * chEnergyFlux (u r) x :=
    funext fun n ↦ integral_mul_chEnergyDensity_sub_eq_of_compactSupport
      hc (hwn_deriv n) (hwn'_cont n) (hwn_supp n) ha hcc
  exact tendsto_nhds_unique hLHS (heq_seq ▸ hRHS)

/-- Conservation of global `H¹(ℝ)` energy (`\eqref{conserved}`) for conservative weak Camassa–Holm
solutions: `‖u(t)‖_{H¹} = ‖u(0)‖_{H¹}` for all `t ≥ 0`. -/
theorem norm_eq_of_isConservativeCHSolution
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    {t : ℝ} (ht : 0 ≤ t) : ‖u t‖ = ‖u 0‖ := by
  have h := integral_mul_chEnergyDensity_sub_eq_of_isConservativeCHSolution hc
    (w := fun _ ↦ (1 : ℝ)) (w' := fun _ ↦ (0 : ℝ))
    (fun x ↦ hasDerivAt_const x (1 : ℝ)) continuous_const
    (M := 1) (M' := 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) le_rfl ht
  simp only [one_mul, zero_mul, integral_zero, intervalIntegral.integral_zero,
    integral_chEnergyDensity] at h
  have hsq : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := sub_eq_zero.mp h
  nlinarith [norm_nonneg (u t), norm_nonneg (u 0)]

end Papers.arxiv_2408_07043
