module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Zubelli, Kuldeep Singh, Vinicius
   Albani, Ioannis Kourakis, "Travelling wave solutions of an equation of Harry Dym type arising
   in the Black-Scholes framework", arXiv:2412.19020, https://arxiv.org/abs/2412.19020. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.MonotoneContinuity
public import Papers.arxiv_2412_19020.SagdeevPotential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit Soliton Solutions, Uniqueness, and Monotonicity for the Financial Harry Dym Equation

This module completes the travelling-wave analysis of Section 4 of Zubelli, Singh, Albani, and
Kourakis (`arXiv:2412.19020v2`) for the Financial Harry Dym (FHD) equation. It constructs the
explicit smooth one-parameter soliton family `fhdSoliton v₀ Λ` on the wave-speed window
`0 < Λ < v₀ ^ 3`, establishes both the sharp existence equivalence and uniqueness up to spatial
translation, and proves the exact parameter-dependence of soliton amplitude, decay length, and
half-width together with an explicit counterexample to the monotonicity remark in Section 4.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2412.19020».solitonCoord` and `Papers.«arxiv-2412.19020».solitonParam`:
  the smooth diffeomorphism `ξ(s) = (2 / √(1 - Λ)) * s - 2 * artanh (√(1 - Λ) * tanh s)` for
  `Λ ∈ (0, 1)` and its global inverse `s(ξ)`.
* `Papers.«arxiv-2412.19020».unitFhdSoliton` and `Papers.«arxiv-2412.19020».fhdSoliton`:
  explicit dark-soliton solutions `fhdSoliton v₀ Λ ξ = v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ`,
  with smoothness (`contDiff_fhdSoliton`), symmetry, monotonicity on half-lines, energy balance,
  second-order ODE, localization (`isLocalizedProfile_fhdSoliton`), and full third-order ODE
  (`isFhdTravellingWaveODE_fhdSoliton`).
* `Papers.«arxiv-2412.19020».exists_localized_pos_soliton_iff`: sharp existence equivalence
  `↔ Λ ∈ Set.Ioo 0 (v₀ ^ 3)` for non-constant positive localized travelling waves.
* `Papers.«arxiv-2412.19020».eq_shift_fhdSoliton_of_localized`: uniqueness up to translation of any
  non-constant positive localized travelling wave via two-sided Grönwall comparison.
* `Papers.«arxiv-2412.19020».solitonAmplitude`,
  `Papers.«arxiv-2412.19020».solitonDecayLength`, and
  `Papers.«arxiv-2412.19020».solitonHalfWidth`: exact amplitude `v₀ - Λ / v₀ ^ 2` (strictly
  decreasing in `Λ`), decay length `1 / √(1 - Λ / v₀ ^ 3)` (strictly increasing in `Λ`), and
  level-crossing half-width (strictly increasing in `Λ`), together with
  `Papers.«arxiv-2412.19020».line292_erratum_counterexample`.

## Source correspondence

* Section 4, quadrature `(e6)`–`(e7)` and existence window `Λ ∈ (0, v₀ ^ 3)` (lines 264–278):
  `solitonCoord`, `solitonParam`, `unitFhdSoliton`, `fhdSoliton`,
  `exists_localized_pos_soliton_iff`, `eq_shift_fhdSoliton_of_localized`.
* Section 4, qualitative dependence on `Λ` (lines 289–292): `solitonAmplitude`,
  `solitonDecayLength`, `solitonHalfWidth`, `strictAntiOn_solitonAmplitude`,
  `strictMonoOn_solitonDecayLength`, `strictMonoOn_solitonHalfWidth`.

## Notes

* Section 4, line 292 (`arXiv:2412.19020v2`) states that as `Λ` increases, the soliton width
  decreases while its maximum amplitude increases. For the positive localized soliton family
  with `v₀ > 0` and `Λ ∈ (0, v₀ ^ 3)` (in particular `v₀ = 1` as in Fig. 1), the exact formulas
  show the opposite monotonicity: the dip amplitude `v₀ - Λ / v₀ ^ 2` strictly decreases with `Λ`,
  whereas both the spatial decay length `(1 - Λ / v₀ ^ 3) ^ (-1/2)` and the half-width at any
  relative depth `θ ∈ (0, 1)` strictly increase with `Λ` (`line292_erratum_counterexample` gives
  the explicit witness `v₀ = 1`, `Λ₁ = 1 / 4`, `Λ₂ = 3 / 4`).
-/

@[expose] public section

noncomputable section

open Filter Set

open scoped ContDiff Topology

namespace Papers.arxiv_2412_19020

/-! ### Smooth Global Phase Coordinate and Inverse -/

/-- The spatial phase coordinate `ξ(s) = (2 / √(1 - Λ)) * s - 2 * artanh (√(1 - Λ) * tanh s)`
integrating the travelling-wave quadrature for `Λ ∈ (0, 1)`. -/
def solitonCoord (Λ s : ℝ) : ℝ :=
  (2 / √(1 - Λ)) * s - 2 * Real.artanh (√(1 - Λ) * Real.tanh s)

theorem solitonCoord_def :
    solitonCoord = fun Λ s : ℝ =>
      (2 / √(1 - Λ)) * s - 2 * Real.artanh (√(1 - Λ) * Real.tanh s) :=
  rfl

@[simp, grind =]
theorem solitonCoord_apply (Λ s : ℝ) :
    solitonCoord Λ s = (2 / √(1 - Λ)) * s - 2 * Real.artanh (√(1 - Λ) * Real.tanh s) :=
  rfl

theorem solitonCoord_zero (Λ : ℝ) : solitonCoord Λ 0 = 0 := by
  simp [solitonCoord]

theorem solitonCoord_neg (Λ s : ℝ) : solitonCoord Λ (-s) = -solitonCoord Λ s := by
  simp only [solitonCoord_apply, Real.tanh_neg, mul_neg, Real.artanh_neg_eq_neg_artanh]
  ring

private lemma sqrt_one_sub_pos {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) : 0 < √(1 - Λ) :=
  Real.sqrt_pos.mpr (sub_pos.mpr hΛ.2)

private lemma sqrt_one_sub_lt_one {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) : √(1 - Λ) < 1 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [hΛ.1])

private lemma sq_sqrt_one_sub {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) : √(1 - Λ) ^ 2 = 1 - Λ :=
  Real.sq_sqrt (sub_pos.mpr hΛ.2).le

private lemma sqrt_one_sub_mul_tanh_mem_Ioo {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    √(1 - Λ) * Real.tanh s ∈ Set.Ioo (-1 : ℝ) 1 := by
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have ha_lt : √(1 - Λ) < 1 := sqrt_one_sub_lt_one hΛ
  have htl : -1 < Real.tanh s := Real.neg_one_lt_tanh s
  have htu : Real.tanh s < 1 := Real.tanh_lt_one s
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma one_sub_one_sub_mul_tanh_sq_pos {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    0 < 1 - (1 - Λ) * Real.tanh s ^ 2 := by
  have ht2 : Real.tanh s ^ 2 < 1 := by
    nlinarith [Real.neg_one_lt_tanh s, Real.tanh_lt_one s]
  have h1 : 0 < 1 - Λ := sub_pos.mpr hΛ.2
  have hmul : (1 - Λ) * Real.tanh s ^ 2 < (1 - Λ) * 1 := mul_lt_mul_of_pos_left ht2 h1
  linarith [hΛ.1]

private lemma one_sub_one_sub_mul_tanh_sq_le_one {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    1 - (1 - Λ) * Real.tanh s ^ 2 ≤ 1 := by
  have h1 : 0 < 1 - Λ := sub_pos.mpr hΛ.2
  nlinarith [sq_nonneg (Real.tanh s)]

/-- Exact derivative of the phase coordinate `solitonCoord Λ` for `Λ ∈ (0, 1)`. -/
theorem hasDerivAt_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    HasDerivAt (solitonCoord Λ)
      (2 * Λ / (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2))) s := by
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have ha_sq : √(1 - Λ) ^ 2 = 1 - Λ := sq_sqrt_one_sub hΛ
  have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh s ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ s
  have hlin : HasDerivAt (fun t : ℝ => (2 / √(1 - Λ)) * t) (2 / √(1 - Λ)) s := by
    simpa using (hasDerivAt_id s).const_mul (2 / √(1 - Λ))
  have htanh : HasDerivAt (fun t : ℝ => √(1 - Λ) * Real.tanh t)
      (√(1 - Λ) * (1 / Real.cosh s ^ 2)) s :=
    (Real.hasDerivAt_tanh s).const_mul √(1 - Λ)
  have hartanh : HasDerivAt (fun t : ℝ => Real.artanh (√(1 - Λ) * Real.tanh t))
      ((1 - (√(1 - Λ) * Real.tanh s) ^ 2)⁻¹ * (√(1 - Λ) * (1 / Real.cosh s ^ 2))) s :=
    htanh.artanh (sqrt_one_sub_mul_tanh_mem_Ioo hΛ s)
  have hsub := hlin.sub (hartanh.const_mul 2)
  change HasDerivAt (solitonCoord Λ) _ s at hsub
  refine hsub.congr_deriv ?_
  have hcosh : 1 / Real.cosh s ^ 2 = 1 - Real.tanh s ^ 2 := (Real.one_sub_tanh_sq s).symm
  have hsq : (√(1 - Λ) * Real.tanh s) ^ 2 = (1 - Λ) * Real.tanh s ^ 2 := by
    rw [mul_pow, ha_sq]
  rw [hcosh, hsq]
  field_simp [ha_pos.ne', hden_pos.ne']
  rw [ha_sq]
  ring

theorem deriv_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    deriv (solitonCoord Λ) s =
      2 * Λ / (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2)) :=
  (hasDerivAt_solitonCoord hΛ s).deriv

/-- Uniform positive lower bound on the derivative of `solitonCoord Λ`. -/
theorem le_deriv_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    2 * Λ / √(1 - Λ) ≤ deriv (solitonCoord Λ) s := by
  rw [deriv_solitonCoord hΛ s]
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh s ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ s
  have hden_le : 1 - (1 - Λ) * Real.tanh s ^ 2 ≤ 1 :=
    one_sub_one_sub_mul_tanh_sq_le_one hΛ s
  have hnum : 0 < 2 * Λ := by linarith [hΛ.1]
  calc
    2 * Λ / √(1 - Λ) = 2 * Λ / (√(1 - Λ) * 1) := by ring
    _ ≤ 2 * Λ / (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2)) := by
      gcongr

theorem deriv_solitonCoord_pos {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    0 < deriv (solitonCoord Λ) s := by
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have hlb : 0 < 2 * Λ / √(1 - Λ) := div_pos (by linarith [hΛ.1]) ha_pos
  exact lt_of_lt_of_le hlb (le_deriv_solitonCoord hΛ s)

theorem strictMono_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    StrictMono (solitonCoord Λ) :=
  strictMono_of_deriv_pos (deriv_solitonCoord_pos hΛ)

theorem tendsto_solitonCoord_atTop {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Tendsto (solitonCoord Λ) atTop atTop := by
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have ha_lt : √(1 - Λ) < 1 := sqrt_one_sub_lt_one hΛ
  have hlin : Tendsto (fun s : ℝ => (2 / √(1 - Λ)) * s) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos two_pos ha_pos)
  have ha_mem : √(1 - Λ) * 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [mul_one]
    exact ⟨by linarith, ha_lt⟩
  have hcorr : Tendsto (fun s : ℝ => 2 * Real.artanh (√(1 - Λ) * Real.tanh s))
      atTop (𝓝 (2 * Real.artanh (√(1 - Λ) * 1))) :=
    ((Real.continuousAt_artanh ha_mem).tendsto.comp
      (tendsto_const_nhds.mul Real.tendsto_tanh_atTop)).const_mul 2
  have heq : solitonCoord Λ = fun s : ℝ =>
      (2 / √(1 - Λ)) * s + -(2 * Real.artanh (√(1 - Λ) * Real.tanh s)) := by
    ext s; simp [solitonCoord, sub_eq_add_neg]
  rw [heq]
  exact hlin.atTop_add hcorr.neg

theorem tendsto_solitonCoord_atBot {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Tendsto (solitonCoord Λ) atBot atBot := by
  have heq : solitonCoord Λ = fun s : ℝ => -solitonCoord Λ (-s) := by
    ext s; rw [solitonCoord_neg, neg_neg]
  rw [heq]
  exact tendsto_neg_atBot_iff.mpr ((tendsto_solitonCoord_atTop hΛ).comp tendsto_neg_atBot_atTop)

theorem continuous_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Continuous (solitonCoord Λ) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_solitonCoord hΛ s).continuousAt

theorem surjective_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Function.Surjective (solitonCoord Λ) := by
  intro ξ
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_solitonCoord_atTop hΛ).eventually_ge_atTop ξ)
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_solitonCoord_atBot hΛ).eventually_le_atBot ξ)
  exact intermediate_value_univ a b (continuous_solitonCoord hΛ) ⟨ha a le_rfl, hb b le_rfl⟩

/-- Smoothness (`C^ω`, hence `C^∞`) of `solitonCoord Λ` for `Λ ∈ (0, 1)`. -/
theorem contDiff_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    ContDiff ℝ ⊤ (solitonCoord Λ) := by
  have hlog_expr : solitonCoord Λ = fun s : ℝ =>
      (2 / √(1 - Λ)) * s -
        Real.log ((1 + √(1 - Λ) * Real.tanh s) / (1 - √(1 - Λ) * Real.tanh s)) := by
    ext s
    have hmem := Set.Ioo_subset_Icc_self (sqrt_one_sub_mul_tanh_mem_Ioo hΛ s)
    rw [solitonCoord_apply, Real.artanh_eq_half_log hmem]
    ring
  rw [hlog_expr]
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ => (2 / √(1 - Λ)) * s) :=
    contDiff_const.mul contDiff_id
  have hnum : ContDiff ℝ ⊤ (fun s : ℝ => 1 + √(1 - Λ) * Real.tanh s) :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_tanh)
  have hden : ContDiff ℝ ⊤ (fun s : ℝ => 1 - √(1 - Λ) * Real.tanh s) :=
    contDiff_const.sub (contDiff_const.mul Real.contDiff_tanh)
  have hden_ne : ∀ s : ℝ, 1 - √(1 - Λ) * Real.tanh s ≠ 0 := fun s =>
    (sub_pos.mpr (sqrt_one_sub_mul_tanh_mem_Ioo hΛ s).2).ne'
  have harg_ne : ∀ s : ℝ,
      (1 + √(1 - Λ) * Real.tanh s) / (1 - √(1 - Λ) * Real.tanh s) ≠ 0 := by
    intro s
    have hm := sqrt_one_sub_mul_tanh_mem_Ioo hΛ s
    exact (div_pos (by linarith [hm.1]) (by linarith [hm.2])).ne'
  exact hlin.sub ((hnum.div hden hden_ne).log harg_ne)

/-- The phase coordinate `solitonCoord Λ` as a homeomorphism `ℝ ≃ₜ ℝ` for `Λ ∈ (0, 1)`. -/
def solitonCoordHomeomorph (Λ : ℝ) (hΛ : Λ ∈ Set.Ioo 0 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_solitonCoord hΛ).orderIsoOfSurjective
    (solitonCoord Λ) (surjective_solitonCoord hΛ)).toHomeomorph

@[simp]
theorem solitonCoordHomeomorph_apply {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    solitonCoordHomeomorph Λ hΛ s = solitonCoord Λ s :=
  rfl

/-- The inverse phase parameter `s(ξ)` solving `solitonCoord Λ (solitonParam Λ ξ) = ξ` for
`Λ ∈ (0, 1)` (extended by `0` outside `(0, 1)`). -/
def solitonParam (Λ ξ : ℝ) : ℝ :=
  if h : Λ ∈ Set.Ioo 0 1 then (solitonCoordHomeomorph Λ h).symm ξ else 0

theorem solitonParam_def :
    solitonParam = fun Λ ξ : ℝ =>
      if h : Λ ∈ Set.Ioo 0 1 then (solitonCoordHomeomorph Λ h).symm ξ else 0 :=
  rfl

@[grind =]
theorem solitonParam_apply (Λ ξ : ℝ) :
    solitonParam Λ ξ =
      if h : Λ ∈ Set.Ioo 0 1 then (solitonCoordHomeomorph Λ h).symm ξ else 0 :=
  rfl

theorem solitonParam_of_mem {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    solitonParam Λ ξ = (solitonCoordHomeomorph Λ hΛ).symm ξ := by
  rw [solitonParam]
  split_ifs
  rfl

theorem solitonParam_of_notMem {Λ : ℝ} (hΛ : Λ ∉ Set.Ioo 0 1) (ξ : ℝ) :
    solitonParam Λ ξ = 0 := by
  rw [solitonParam]
  split_ifs
  rfl

theorem solitonCoord_solitonParam {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    solitonCoord Λ (solitonParam Λ ξ) = ξ := by
  rw [solitonParam_of_mem hΛ ξ]
  exact (solitonCoordHomeomorph Λ hΛ).apply_symm_apply ξ

theorem solitonParam_solitonCoord {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (s : ℝ) :
    solitonParam Λ (solitonCoord Λ s) = s := by
  rw [solitonParam_of_mem hΛ (solitonCoord Λ s)]
  exact (solitonCoordHomeomorph Λ hΛ).symm_apply_apply s

theorem solitonParam_zero (Λ : ℝ) : solitonParam Λ 0 = 0 := by
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · calc
      solitonParam Λ 0 = solitonParam Λ (solitonCoord Λ 0) := by rw [solitonCoord_zero]
      _ = 0 := solitonParam_solitonCoord hΛ 0
  · exact solitonParam_of_notMem hΛ 0

theorem solitonParam_neg (Λ ξ : ℝ) : solitonParam Λ (-ξ) = -solitonParam Λ ξ := by
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · apply (strictMono_solitonCoord hΛ).injective
    rw [solitonCoord_solitonParam hΛ (-ξ), solitonCoord_neg, solitonCoord_solitonParam hΛ ξ]
  · simp [solitonParam_of_notMem hΛ]

theorem strictMono_solitonParam {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    StrictMono (solitonParam Λ) := by
  intro x y hxy
  by_contra hnot
  rw [not_lt] at hnot
  have hle := (strictMono_solitonCoord hΛ).monotone hnot
  rw [solitonCoord_solitonParam hΛ y, solitonCoord_solitonParam hΛ x] at hle
  linarith

theorem tendsto_solitonParam_atTop {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Tendsto (solitonParam Λ) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  refine eventually_atTop.mpr ⟨solitonCoord Λ B, fun ξ hξ => ?_⟩
  rw [← solitonParam_solitonCoord hΛ B]
  exact (strictMono_solitonParam hΛ).monotone hξ

theorem tendsto_solitonParam_atBot {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) :
    Tendsto (solitonParam Λ) atBot atBot := by
  have heq : solitonParam Λ = fun ξ : ℝ => -solitonParam Λ (-ξ) := by
    ext ξ; rw [solitonParam_neg, neg_neg]
  rw [heq]
  exact tendsto_neg_atBot_iff.mpr ((tendsto_solitonParam_atTop hΛ).comp tendsto_neg_atBot_atTop)

theorem continuous_solitonParam (Λ : ℝ) : Continuous (solitonParam Λ) := by
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · have heq : solitonParam Λ = (solitonCoordHomeomorph Λ hΛ).symm := by
      ext ξ; exact solitonParam_of_mem hΛ ξ
    rw [heq]
    exact (solitonCoordHomeomorph Λ hΛ).symm.continuous
  · have heq : solitonParam Λ = fun _ => 0 := by
      ext ξ; exact solitonParam_of_notMem hΛ ξ
    rw [heq]
    exact continuous_const

/-- Exact derivative of the inverse phase parameter `solitonParam Λ` for `Λ ∈ (0, 1)`. -/
theorem hasDerivAt_solitonParam {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    HasDerivAt (solitonParam Λ)
      (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) / (2 * Λ)) ξ := by
  have hcont : ContinuousAt (solitonParam Λ) ξ := (continuous_solitonParam Λ).continuousAt
  have hderiv := hasDerivAt_solitonCoord hΛ (solitonParam Λ ξ)
  have hne : 2 * Λ / (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2)) ≠ 0 := by
    have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
    have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2 :=
      one_sub_one_sub_mul_tanh_sq_pos hΛ (solitonParam Λ ξ)
    exact div_ne_zero (by linarith [hΛ.1]) (mul_ne_zero ha_pos.ne' hden_pos.ne')
  have hinv := hderiv.of_local_left_inverse hcont hne
    (Eventually.of_forall fun y => solitonCoord_solitonParam hΛ y)
  refine hinv.congr_deriv ?_
  rw [inv_div]

theorem deriv_solitonParam {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    deriv (solitonParam Λ) ξ =
      √(1 - Λ) * (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) / (2 * Λ) :=
  (hasDerivAt_solitonParam hΛ ξ).deriv

/-- Smoothness (`C^ω`, hence `C^∞`) of `solitonParam Λ`. -/
theorem contDiff_solitonParam (Λ : ℝ) : ContDiff ℝ ⊤ (solitonParam Λ) := by
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · have heq : solitonParam Λ = (solitonCoordHomeomorph Λ hΛ).symm := by
      ext ξ; exact solitonParam_of_mem hΛ ξ
    rw [heq]
    have hf : ContDiff ℝ ⊤ ((solitonCoordHomeomorph Λ hΛ : ℝ → ℝ)) :=
      contDiff_solitonCoord hΛ
    have h0 : ∀ s : ℝ,
        2 * Λ / (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2)) ≠ 0 := fun s =>
      div_ne_zero (by linarith [hΛ.1])
        (mul_ne_zero (sqrt_one_sub_pos hΛ).ne' (one_sub_one_sub_mul_tanh_sq_pos hΛ s).ne')
    exact (solitonCoordHomeomorph Λ hΛ).contDiff_symm_deriv h0
      (hasDerivAt_solitonCoord hΛ) hf
  · have heq : solitonParam Λ = fun _ => 0 := by
      ext ξ; exact solitonParam_of_notMem hΛ ξ
    rw [heq]
    exact contDiff_const

/-! ### Explicit Dark-Soliton Profiles and Travelling-Wave Properties -/

/-- Normalized (`v₀ = 1`) explicit FHD soliton profile
`w(ξ) = Λ / (1 - (1 - Λ) * tanh (s(ξ)) ^ 2)`. -/
def unitFhdSoliton (Λ ξ : ℝ) : ℝ :=
  Λ / (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2)

theorem unitFhdSoliton_def :
    unitFhdSoliton = fun Λ ξ : ℝ =>
      Λ / (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) :=
  rfl

@[simp, grind =]
theorem unitFhdSoliton_apply (Λ ξ : ℝ) :
    unitFhdSoliton Λ ξ = Λ / (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) :=
  rfl

/-- Explicit FHD soliton profile with asymptotic background `v₀` and wave speed `Λ`:
`fhdSoliton v₀ Λ ξ = v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ`. -/
def fhdSoliton (v₀ Λ ξ : ℝ) : ℝ :=
  v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ

theorem fhdSoliton_def :
    fhdSoliton = fun v₀ Λ ξ : ℝ => v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ :=
  rfl

@[simp, grind =]
theorem fhdSoliton_apply (v₀ Λ ξ : ℝ) :
    fhdSoliton v₀ Λ ξ = v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ :=
  rfl

/-- Equivalent hyperbolic-sine form of the normalized soliton profile:
`unitFhdSoliton Λ ξ = 1 - (1 - Λ) / (1 + Λ * sinh (solitonParam Λ ξ) ^ 2)`. -/
theorem unitFhdSoliton_eq_sinh (Λ ξ : ℝ) :
    unitFhdSoliton Λ ξ = 1 - (1 - Λ) / (1 + Λ * Real.sinh (solitonParam Λ ξ) ^ 2) := by
  set s := solitonParam Λ ξ
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · have hcosh : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hcosh_sq : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have htanh : Real.tanh s = Real.sinh s / Real.cosh s := Real.tanh_eq_sinh_div_cosh s
    have h1s : 1 + Real.sinh s ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + Λ * Real.sinh s ^ 2 ≠ 0 := by
      have : 0 < 1 + Λ * Real.sinh s ^ 2 := by
        nlinarith [hΛ.1, sq_nonneg (Real.sinh s)]
      exact this.ne'
    rw [unitFhdSoliton_apply]
    change Λ / (1 - (1 - Λ) * Real.tanh s ^ 2) = 1 - (1 - Λ) / (1 + Λ * Real.sinh s ^ 2)
    rw [htanh, div_pow, hcosh_sq]
    have hlhs : 1 - (1 - Λ) * (Real.sinh s ^ 2 / (1 + Real.sinh s ^ 2)) =
        (1 + Λ * Real.sinh s ^ 2) / (1 + Real.sinh s ^ 2) := by
      field_simp [h1s]; ring
    rw [hlhs]
    field_simp [hden2, h1s]
    ring
  · have hs0 : s = 0 := solitonParam_of_notMem hΛ ξ
    simp [unitFhdSoliton_apply, s, hs0]

theorem unitFhdSoliton_even (Λ ξ : ℝ) : unitFhdSoliton Λ (-ξ) = unitFhdSoliton Λ ξ := by
  simp [unitFhdSoliton_apply, solitonParam_neg]

theorem unitFhdSoliton_zero (Λ : ℝ) : unitFhdSoliton Λ 0 = Λ := by
  simp [unitFhdSoliton_apply, solitonParam_zero]

theorem fhdSoliton_even (v₀ Λ ξ : ℝ) : fhdSoliton v₀ Λ (-ξ) = fhdSoliton v₀ Λ ξ := by
  rw [fhdSoliton_apply, unitFhdSoliton_even, ← fhdSoliton_apply]

theorem fhdSoliton_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (Λ : ℝ) : fhdSoliton v₀ Λ 0 = Λ / v₀ ^ 2 := by
  rw [fhdSoliton_apply, unitFhdSoliton_zero]
  field_simp [hv₀]

theorem contDiff_unitFhdSoliton (Λ : ℝ) : ContDiff ℝ ⊤ (unitFhdSoliton Λ) := by
  by_cases hΛ : Λ ∈ Set.Ioo 0 1
  · have hden : ContDiff ℝ ⊤
        (fun ξ : ℝ => 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) :=
      contDiff_const.sub
        (contDiff_const.mul ((Real.contDiff_tanh.comp (contDiff_solitonParam Λ)).pow 2))
    have hden_ne : ∀ ξ : ℝ, 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2 ≠ 0 := fun ξ =>
      (one_sub_one_sub_mul_tanh_sq_pos hΛ (solitonParam Λ ξ)).ne'
    simpa [unitFhdSoliton_def] using (contDiff_const (c := Λ)).fun_div hden hden_ne
  · have heq : unitFhdSoliton Λ = fun _ => Λ := by
      ext ξ
      simp [unitFhdSoliton_apply, solitonParam_of_notMem hΛ ξ]
    rw [heq]
    exact contDiff_const

theorem contDiff_fhdSoliton (v₀ Λ : ℝ) : ContDiff ℝ ⊤ (fhdSoliton v₀ Λ) := by
  simpa [fhdSoliton_def] using contDiff_const.mul (contDiff_unitFhdSoliton (Λ / v₀ ^ 3))

private lemma unit_param_mem_Ioo {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    Λ / v₀ ^ 3 ∈ Set.Ioo 0 1 := by
  have hv3 : 0 < v₀ ^ 3 := pow_pos hv₀ 3
  exact ⟨div_pos hΛ.1 hv3, (div_lt_one hv3).mpr hΛ.2⟩

theorem unitFhdSoliton_mem_Ico {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    unitFhdSoliton Λ ξ ∈ Set.Ico Λ 1 := by
  rw [unitFhdSoliton_apply]
  have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ _
  have hden_le : 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2 ≤ 1 :=
    one_sub_one_sub_mul_tanh_sq_le_one hΛ _
  have ht2 : Real.tanh (solitonParam Λ ξ) ^ 2 < 1 := by
    nlinarith [Real.neg_one_lt_tanh (solitonParam Λ ξ), Real.tanh_lt_one (solitonParam Λ ξ)]
  have hden_gt : Λ < 1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2 := by
    nlinarith [hΛ.2]
  refine ⟨?_, ?_⟩
  · exact (le_div_iff₀ hden_pos).mpr (by nlinarith [hΛ.1])
  · exact (div_lt_one hden_pos).mpr hden_gt

theorem fhdSoliton_mem_Ico {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (ξ : ℝ) :
    fhdSoliton v₀ Λ ξ ∈ Set.Ico (Λ / v₀ ^ 2) v₀ := by
  have hmem := unitFhdSoliton_mem_Ico (unit_param_mem_Ioo hv₀ hΛ) ξ
  rw [fhdSoliton_apply]
  refine ⟨?_, ?_⟩
  · calc
      Λ / v₀ ^ 2 = v₀ * (Λ / v₀ ^ 3) := by field_simp [hv₀.ne']
      _ ≤ v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ := mul_le_mul_of_nonneg_left hmem.1 hv₀.le
  · calc
      v₀ * unitFhdSoliton (Λ / v₀ ^ 3) ξ < v₀ * 1 := mul_lt_mul_of_pos_left hmem.2 hv₀
      _ = v₀ := mul_one v₀

theorem fhdSoliton_pos {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (ξ : ℝ) :
    0 < fhdSoliton v₀ Λ ξ := by
  have hmem := fhdSoliton_mem_Ico hv₀ hΛ ξ
  have hmin : 0 < Λ / v₀ ^ 2 := div_pos hΛ.1 (sq_pos_of_pos hv₀)
  exact lt_of_lt_of_le hmin hmem.1

/-- Exact first derivative of `unitFhdSoliton Λ` for `Λ ∈ (0, 1)`. -/
theorem hasDerivAt_unitFhdSoliton {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    HasDerivAt (unitFhdSoliton Λ)
      (√(1 - Λ) ^ 3 * Real.tanh (solitonParam Λ ξ) * (1 - Real.tanh (solitonParam Λ ξ) ^ 2) /
        (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2)) ξ := by
  set s := solitonParam Λ ξ
  have hs := hasDerivAt_solitonParam hΛ ξ
  have ht : HasDerivAt (Real.tanh ∘ solitonParam Λ)
      ((1 / Real.cosh s ^ 2) * (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2) / (2 * Λ))) ξ :=
    (Real.hasDerivAt_tanh s).comp ξ hs
  change HasDerivAt (fun x => Real.tanh (solitonParam Λ x))
      ((1 / Real.cosh s ^ 2) * (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2) / (2 * Λ))) ξ at ht
  have htsq : HasDerivAt (fun x => Real.tanh (solitonParam Λ x) ^ 2)
      (2 * Real.tanh s ^ 1 *
        ((1 / Real.cosh s ^ 2) * (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2) / (2 * Λ)))) ξ :=
    ht.pow 2
  have hden : HasDerivAt (fun x => 1 - (1 - Λ) * Real.tanh (solitonParam Λ x) ^ 2)
      (0 - (1 - Λ) * (2 * Real.tanh s ^ 1 *
        ((1 / Real.cosh s ^ 2) *
          (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2) / (2 * Λ))))) ξ :=
    (hasDerivAt_const ξ 1).sub (htsq.const_mul (1 - Λ))
  have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh s ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ s
  have hquot : HasDerivAt (unitFhdSoliton Λ)
      ((0 * (1 - (1 - Λ) * Real.tanh s ^ 2) -
        Λ * (0 - (1 - Λ) * (2 * Real.tanh s ^ 1 *
          ((1 / Real.cosh s ^ 2) *
            (√(1 - Λ) * (1 - (1 - Λ) * Real.tanh s ^ 2) / (2 * Λ)))))) /
        (1 - (1 - Λ) * Real.tanh s ^ 2) ^ 2) ξ :=
    (hasDerivAt_const ξ Λ).div hden hden_pos.ne'
  refine hquot.congr_deriv ?_
  have hcosh : 1 / Real.cosh s ^ 2 = 1 - Real.tanh s ^ 2 := (Real.one_sub_tanh_sq s).symm
  have ha3 : √(1 - Λ) ^ 3 = (1 - Λ) * √(1 - Λ) := by
    rw [pow_succ', sq_sqrt_one_sub hΛ]; ring
  rw [hcosh, ha3]
  field_simp [hΛ.1.ne', hden_pos.ne']
  ring

theorem deriv_unitFhdSoliton {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    deriv (unitFhdSoliton Λ) ξ =
      √(1 - Λ) ^ 3 * Real.tanh (solitonParam Λ ξ) * (1 - Real.tanh (solitonParam Λ ξ) ^ 2) /
        (1 - (1 - Λ) * Real.tanh (solitonParam Λ ξ) ^ 2) :=
  (hasDerivAt_unitFhdSoliton hΛ ξ).deriv

theorem hasDerivAt_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (ξ : ℝ) :
    HasDerivAt (fhdSoliton v₀ Λ)
      (v₀ * (√(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
        (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2) /
        (1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2))) ξ :=
  (hasDerivAt_unitFhdSoliton (unit_param_mem_Ioo hv₀ hΛ) ξ).const_mul v₀

theorem deriv_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (ξ : ℝ) :
    deriv (fhdSoliton v₀ Λ) ξ =
      v₀ * (√(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
        (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2) /
        (1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2)) :=
  (hasDerivAt_fhdSoliton hv₀ hΛ ξ).deriv

private lemma deriv_fhdSoliton_pos_of_pos {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < deriv (fhdSoliton v₀ Λ) ξ := by
  have hΛ₁ := unit_param_mem_Ioo hv₀ hΛ
  rw [deriv_fhdSoliton hv₀ hΛ ξ]
  have hs_pos : 0 < solitonParam (Λ / v₀ ^ 3) ξ := by
    rw [← solitonParam_zero (Λ / v₀ ^ 3)]
    exact strictMono_solitonParam hΛ₁ hξ
  have ht_pos : 0 < Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono hs_pos
  have h1t_pos : 0 < 1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2 := by
    rw [Real.one_sub_tanh_sq]
    exact div_pos one_pos (pow_pos (Real.cosh_pos _) 2)
  have ha_pos : 0 < √(1 - Λ / v₀ ^ 3) := sqrt_one_sub_pos hΛ₁
  have hden_pos : 0 < 1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ₁ _
  exact mul_pos hv₀ (div_pos (mul_pos (mul_pos (pow_pos ha_pos 3) ht_pos) h1t_pos) hden_pos)

private lemma deriv_fhdSoliton_ne_zero_of_ne_zero {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (fhdSoliton v₀ Λ) ξ ≠ 0 := by
  rcases hξ.lt_or_gt with hlt | hgt
  · have hpos : 0 < deriv (fhdSoliton v₀ Λ) (-ξ) :=
      deriv_fhdSoliton_pos_of_pos hv₀ hΛ (neg_pos.mpr hlt)
    have heven : deriv (fhdSoliton v₀ Λ) ξ = -deriv (fhdSoliton v₀ Λ) (-ξ) := by
      rw [deriv_fhdSoliton hv₀ hΛ ξ, deriv_fhdSoliton hv₀ hΛ (-ξ), solitonParam_neg, Real.tanh_neg]
      ring
    linarith
  · exact (deriv_fhdSoliton_pos_of_pos hv₀ hΛ hgt).ne'

theorem strictMonoOn_fhdSoliton_Ici {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    StrictMonoOn (fhdSoliton v₀ Λ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_fhdSoliton v₀ Λ).continuous.continuousOn
    fun ξ hξ => ?_
  rw [interior_Ici] at hξ
  exact deriv_fhdSoliton_pos_of_pos hv₀ hΛ hξ

theorem strictAntiOn_fhdSoliton_Iic {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    StrictAntiOn (fhdSoliton v₀ Λ) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hx' : -x ∈ Set.Ici 0 := neg_nonneg.mpr hx
  have hy' : -y ∈ Set.Ici 0 := neg_nonneg.mpr hy
  rw [← fhdSoliton_even v₀ Λ x, ← fhdSoliton_even v₀ Λ y]
  exact strictMonoOn_fhdSoliton_Ici hv₀ hΛ hy' hx' (neg_lt_neg hxy)

theorem fhdSoliton_nonconst {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    ∃ ξ₁ ξ₂ : ℝ, fhdSoliton v₀ Λ ξ₁ ≠ fhdSoliton v₀ Λ ξ₂ := by
  refine ⟨0, 1, ?_⟩
  exact (strictMonoOn_fhdSoliton_Ici hv₀ hΛ self_mem_Ici (by norm_num) one_pos).ne

/-- Normalized energy balance `(1 / 2) * (w') ^ 2 + S(1, Λ, w) = 0` for `unitFhdSoliton Λ`. -/
theorem energyBalance_unitFhdSoliton {Λ : ℝ} (hΛ : Λ ∈ Set.Ioo 0 1) (ξ : ℝ) :
    (1 / 2) * (deriv (unitFhdSoliton Λ) ξ) ^ 2 +
      sagdeevPotential 1 Λ (unitFhdSoliton Λ ξ) = 0 := by
  set t := Real.tanh (solitonParam Λ ξ)
  set D := 1 - (1 - Λ) * t ^ 2
  have hD : D ≠ 0 := (one_sub_one_sub_mul_tanh_sq_pos hΛ _).ne'
  have ha3_sq : (√(1 - Λ) ^ 3) ^ 2 = (1 - Λ) ^ 3 := by
    calc
      (√(1 - Λ) ^ 3) ^ 2 = (√(1 - Λ) ^ 2) ^ 3 := by ring
      _ = (1 - Λ) ^ 3 := by rw [sq_sqrt_one_sub hΛ]
  rw [deriv_unitFhdSoliton hΛ ξ, sagdeevPotential_apply, unitFhdSoliton_apply]
  change (1 / 2) * (√(1 - Λ) ^ 3 * t * (1 - t ^ 2) / D) ^ 2 +
    (Λ - (Λ / D) * 1 ^ 2) * (Λ / D - 1) ^ 2 / (2 * (Λ / D) * 1 ^ 2) = 0
  have h1 : (√(1 - Λ) ^ 3 * t * (1 - t ^ 2) / D) ^ 2 =
      (1 - Λ) ^ 3 * t ^ 2 * (1 - t ^ 2) ^ 2 / D ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, ha3_sq]
  rw [h1]
  field_simp [hΛ.1.ne', hD]
  ring

/-- Energy balance `(1 / 2) * (u') ^ 2 + sagdeevPotential v₀ Λ u = 0` for `fhdSoliton v₀ Λ`. -/
theorem energyBalance_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (ξ : ℝ) :
    (1 / 2) * (deriv (fhdSoliton v₀ Λ) ξ) ^ 2 +
      sagdeevPotential v₀ Λ (fhdSoliton v₀ Λ ξ) = 0 := by
  have hΛ₁ := unit_param_mem_Ioo hv₀ hΛ
  have hderiv : deriv (fhdSoliton v₀ Λ) ξ = v₀ * deriv (unitFhdSoliton (Λ / v₀ ^ 3)) ξ := by
    rw [deriv_fhdSoliton hv₀ hΛ ξ, deriv_unitFhdSoliton hΛ₁ ξ]
  rw [fhdSoliton_apply, sagdeevPotential_scaling hv₀.ne', hderiv]
  have hen := energyBalance_unitFhdSoliton hΛ₁ ξ
  linear_combination v₀ ^ 2 * hen

/-- Explicit `fhdSoliton v₀ Λ` satisfies the reduced second-order travelling-wave ODE everywhere. -/
theorem secondOrderODE_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (ξ : ℝ) :
    (Λ / 2) * (1 / (fhdSoliton v₀ Λ ξ) ^ 2 - 1 / v₀ ^ 2) + (fhdSoliton v₀ Λ ξ - v₀) =
      deriv (deriv (fhdSoliton v₀ Λ)) ξ := by
  set u := fhdSoliton v₀ Λ
  have hc : ContDiff ℝ ⊤ u := contDiff_fhdSoliton v₀ Λ
  have h3 : ContDiff ℝ ((1 : ℕ∞ω) + 1 + 1) u := hc.of_le (by norm_num)
  have hne : ∀ x : ℝ, u x ≠ 0 := fun x => (fhdSoliton_pos hv₀ hΛ x).ne'
  have hu_diff : Differentiable ℝ u := hc.differentiable (by simp)
  have hu1_diff : Differentiable ℝ (deriv u) :=
    (hc.of_le (by norm_num) : ContDiff ℝ 2 u).differentiable_deriv_two
  have h_off : ∀ x : ℝ, x ≠ 0 →
      (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀) = deriv (deriv u) x := by
    intro x hx
    have hE : (fun t => (1 / 2) * (deriv u t) ^ 2 + sagdeevPotential v₀ Λ (u t)) = fun _ => 0 :=
      funext (energyBalance_fhdSoliton hv₀ hΛ)
    have hd1 : HasDerivAt (fun t => (1 / 2) * (deriv u t) ^ 2)
        ((1 / 2) * (2 * deriv u x ^ 1 * deriv (deriv u) x)) x :=
      (((hu1_diff x).hasDerivAt).pow 2).const_mul (1 / 2)
    have hd2 : HasDerivAt (fun t => sagdeevPotential v₀ Λ (u t))
        (deriv (sagdeevPotential v₀ Λ) (u x) * deriv u x) x := by
      have hs := (@hasDerivAt_sagdeevPotential v₀ Λ (u x) hv₀.ne' (hne x)).comp x
        (hu_diff x).hasDerivAt
      change HasDerivAt (fun t => sagdeevPotential v₀ Λ (u t)) _ x at hs
      rwa [← deriv_sagdeevPotential hv₀.ne' (hne x)] at hs
    have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hsum := hd1.fun_add hd2
    rw [hE] at hsum
    have heq := hsum.unique hzero
    have hdu_ne : deriv u x ≠ 0 := deriv_fhdSoliton_ne_zero_of_ne_zero hv₀ hΛ hx
    have hfac : deriv u x * (deriv (deriv u) x + deriv (sagdeevPotential v₀ Λ) (u x)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 hdu_ne
    · have hS := @neg_deriv_sagdeevPotential v₀ Λ (u x) hv₀.ne' (hne x)
      linarith
  by_cases hξ : ξ = 0
  · subst hξ
    have hcontL : ContinuousAt
        (fun x : ℝ => (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀)) 0 := by
      have huc : ContinuousAt u 0 := hc.continuous.continuousAt
      refine ContinuousAt.add ?_ (huc.sub continuousAt_const)
      refine ContinuousAt.mul continuousAt_const ?_
      exact (continuousAt_const.div (huc.pow 2) (pow_ne_zero 2 (hne 0))).sub continuousAt_const
    have hcontR : ContinuousAt (fun x : ℝ => deriv (deriv u) x) 0 :=
      h3.deriv'.deriv'.continuous.continuousAt
    have hlimL := hcontL.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hlimR := hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hev : (fun x : ℝ => (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀)) =ᶠ[𝓝[≠] 0]
        fun x : ℝ => deriv (deriv u) x :=
      eventually_nhdsWithin_of_forall fun x hx => h_off x hx
    exact tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
  · exact h_off ξ hξ

/-- Localization of `fhdSoliton v₀ Λ` at `±∞`: `u → v₀`, `u' → 0`, and `u'' → 0`. -/
theorem isLocalizedProfile_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    IsLocalizedProfile v₀ (fhdSoliton v₀ Λ) := by
  have hΛ₁ := unit_param_mem_Ioo hv₀ hΛ
  have hlim_tanh_top :
      Tendsto (fun ξ : ℝ => Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_solitonParam_atTop hΛ₁)
  have hlim_tanh_bot :
      Tendsto (fun ξ : ℝ => Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ)) atBot (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_solitonParam_atBot hΛ₁)
  have hden_top : Tendsto
      (fun ξ : ℝ => 1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2)
      atTop (𝓝 (Λ / v₀ ^ 3)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - Λ / v₀ ^ 3)).mul (hlim_tanh_top.pow 2)) using 2
    ring
  have hden_bot : Tendsto
      (fun ξ : ℝ => 1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2)
      atBot (𝓝 (Λ / v₀ ^ 3)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - Λ / v₀ ^ 3)).mul (hlim_tanh_bot.pow 2)) using 2
    ring
  have hu_top : Tendsto (fhdSoliton v₀ Λ) atTop (𝓝 v₀) := by
    have hunit : Tendsto (unitFhdSoliton (Λ / v₀ ^ 3)) atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := Λ / v₀ ^ 3)).div hden_top hΛ₁.1.ne'
      rwa [div_self hΛ₁.1.ne'] at hdiv
    simpa [fhdSoliton_def, mul_one] using hunit.const_mul v₀
  have hu_bot : Tendsto (fhdSoliton v₀ Λ) atBot (𝓝 v₀) := by
    have heq : fhdSoliton v₀ Λ = fun ξ => fhdSoliton v₀ Λ (-ξ) := by
      ext ξ; exact (fhdSoliton_even v₀ Λ ξ).symm
    rw [heq]
    exact hu_top.comp tendsto_neg_atBot_atTop
  have hdu_top : Tendsto (deriv (fhdSoliton v₀ Λ)) atTop (𝓝 0) := by
    have heq : deriv (fhdSoliton v₀ Λ) = fun ξ =>
        v₀ * (√(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
          (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2) /
          (1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2)) :=
      funext (deriv_fhdSoliton hv₀ hΛ)
    rw [heq]
    have hnum : Tendsto (fun ξ : ℝ =>
        √(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
          (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2))
        atTop (𝓝 (√(1 - Λ / v₀ ^ 3) ^ 3 * 1 * (1 - 1 ^ 2))) :=
      ((tendsto_const_nhds.mul hlim_tanh_top).mul
        (tendsto_const_nhds.sub (hlim_tanh_top.pow 2)))
    have hq := (hnum.div hden_top hΛ₁.1.ne').const_mul v₀
    simpa using hq
  have hdu_bot : Tendsto (deriv (fhdSoliton v₀ Λ)) atBot (𝓝 0) := by
    have heq : deriv (fhdSoliton v₀ Λ) = fun ξ =>
        v₀ * (√(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
          (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2) /
          (1 - (1 - Λ / v₀ ^ 3) * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2)) :=
      funext (deriv_fhdSoliton hv₀ hΛ)
    rw [heq]
    have hnum : Tendsto (fun ξ : ℝ =>
        √(1 - Λ / v₀ ^ 3) ^ 3 * Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) *
          (1 - Real.tanh (solitonParam (Λ / v₀ ^ 3) ξ) ^ 2))
        atBot (𝓝 (√(1 - Λ / v₀ ^ 3) ^ 3 * (-1) * (1 - (-1) ^ 2))) :=
      ((tendsto_const_nhds.mul hlim_tanh_bot).mul
        (tendsto_const_nhds.sub (hlim_tanh_bot.pow 2)))
    have hq := (hnum.div hden_bot hΛ₁.1.ne').const_mul v₀
    simpa using hq
  have hddu_lim : ∀ {l : Filter ℝ}, Tendsto (fhdSoliton v₀ Λ) l (𝓝 v₀) →
      Tendsto (deriv (deriv (fhdSoliton v₀ Λ))) l (𝓝 0) := by
    intro l hu_l
    have heq : deriv (deriv (fhdSoliton v₀ Λ)) = fun ξ =>
        (Λ / 2) * (1 / (fhdSoliton v₀ Λ ξ) ^ 2 - 1 / v₀ ^ 2) + (fhdSoliton v₀ Λ ξ - v₀) :=
      funext fun ξ => (secondOrderODE_fhdSoliton hv₀ hΛ ξ).symm
    rw [heq]
    have hlim : Tendsto (fun ξ =>
        (Λ / 2) * (1 / (fhdSoliton v₀ Λ ξ) ^ 2 - 1 / v₀ ^ 2) + (fhdSoliton v₀ Λ ξ - v₀))
        l (𝓝 ((Λ / 2) * (1 / v₀ ^ 2 - 1 / v₀ ^ 2) + (v₀ - v₀))) :=
      ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.div (hu_l.pow 2) (pow_ne_zero 2 hv₀.ne')).sub
          tendsto_const_nhds))).add (hu_l.sub tendsto_const_nhds)
    simpa using hlim
  exact ⟨hu_bot, hu_top, hdu_bot, hdu_top, hddu_lim hu_bot, hddu_lim hu_top⟩

/-- `fhdSoliton v₀ Λ` solves the divided travelling-wave ODE everywhere on `ℝ`. -/
theorem isFhdTravellingWaveDivODE_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    IsFhdTravellingWaveDivODE Λ (fhdSoliton v₀ Λ) := by
  set u := fhdSoliton v₀ Λ
  have hc : ContDiff ℝ ⊤ u := contDiff_fhdSoliton v₀ Λ
  have hc3 : ContDiff ℝ 3 u := hc.of_le le_top
  have hc111 : ContDiff ℝ ((1 : ℕ∞ω) + 1 + 1) u := hc.of_le (by norm_num)
  have hne : ∀ ξ : ℝ, u ξ ≠ 0 := fun ξ => (fhdSoliton_pos hv₀ hΛ ξ).ne'
  refine ⟨hc3, hne, fun ξ => ?_⟩
  have hu_diff : Differentiable ℝ u := hc.differentiable (by simp)
  have hu2_diff : Differentiable ℝ (deriv (deriv u)) :=
    hc111.deriv'.deriv'.differentiable_one
  have h_eq : (fun x => (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀)) =
      deriv (deriv u) :=
    funext (secondOrderODE_fhdSoliton hv₀ hΛ)
  have h0 : HasDerivAt u (deriv u ξ) ξ := (hu_diff ξ).hasDerivAt
  have hinv : HasDerivAt (fun x => (Λ / 2) * ((u x) ^ 2)⁻¹)
      ((Λ / 2) * (-(2 * u ξ ^ 1 * deriv u ξ) / ((u ξ) ^ 2) ^ 2)) ξ :=
    ((h0.pow 2).inv (pow_ne_zero 2 (hne ξ))).const_mul (Λ / 2)
  have h1 : HasDerivAt (fun x => (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀))
      ((Λ / 2) * (-(2 * u ξ ^ 1 * deriv u ξ) / ((u ξ) ^ 2) ^ 2) + deriv u ξ) ξ := by
    have heq_fn : (fun x => (Λ / 2) * ((u x) ^ 2)⁻¹ - Λ / (2 * v₀ ^ 2) + (u x - v₀)) =
        fun x => (Λ / 2) * (1 / (u x) ^ 2 - 1 / v₀ ^ 2) + (u x - v₀) := by
      ext x; ring
    have hd := ((hinv.sub_const (Λ / (2 * v₀ ^ 2))).fun_add (h0.sub_const v₀))
    rwa [heq_fn] at hd
  have h2 : HasDerivAt (deriv (deriv u)) (deriv (deriv (deriv u)) ξ) ξ :=
    (hu2_diff ξ).hasDerivAt
  rw [h_eq] at h1
  have hderiv_eq := h1.unique h2
  calc
    -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ
        = (Λ / 2) * (-(2 * u ξ ^ 1 * deriv u ξ) / ((u ξ) ^ 2) ^ 2) + deriv u ξ := by
      field_simp [hne ξ]
    _ = deriv (deriv (deriv u)) ξ := hderiv_eq

/-- `fhdSoliton v₀ Λ` solves the Financial Harry Dym travelling-wave ODE everywhere on `ℝ`. -/
theorem isFhdTravellingWaveODE_fhdSoliton {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    IsFhdTravellingWaveODE Λ (fhdSoliton v₀ Λ) :=
  (isFhdTravellingWaveDivODE_fhdSoliton hv₀ hΛ).toODE

/-! ### Sharp Wave-Speed Existence Window and Uniqueness up to Translation -/

/-- Sharp characterization of the existence window: a non-constant positive localized travelling
wave of the FHD equation with background `v₀ > 0` exists if and only if `Λ ∈ (0, v₀ ^ 3)`. -/
theorem exists_localized_pos_soliton_iff {v₀ Λ : ℝ} (hv₀ : 0 < v₀) :
    (∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile v₀ u) ↔
      Λ ∈ Set.Ioo 0 (v₀ ^ 3) := by
  constructor
  · intro hex
    by_contra hnot
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    exact not_exists_localized_pos_soliton_of_outside_Ioo hv₀ hnot hex
  · intro hΛ
    exact ⟨fhdSoliton v₀ Λ, fhdSoliton_nonconst hv₀ hΛ,
      isFhdTravellingWaveODE_fhdSoliton hv₀ hΛ, fhdSoliton_pos hv₀ hΛ,
      isLocalizedProfile_fhdSoliton hv₀ hΛ⟩

/-- Sharp characterization for the divided travelling-wave ODE on positive localized profiles. -/
theorem exists_localized_pos_divSoliton_iff {v₀ Λ : ℝ} (hv₀ : 0 < v₀) :
    (∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveDivODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile v₀ u) ↔
      Λ ∈ Set.Ioo 0 (v₀ ^ 3) := by
  constructor
  · rintro ⟨u, hnc, hdiv, hpos, hloc⟩
    exact (exists_localized_pos_soliton_iff hv₀).mp ⟨u, hnc, hdiv.toODE, hpos, hloc⟩
  · intro hΛ
    exact ⟨fhdSoliton v₀ Λ, fhdSoliton_nonconst hv₀ hΛ,
      isFhdTravellingWaveDivODE_fhdSoliton hv₀ hΛ, fhdSoliton_pos hv₀ hΛ,
      isLocalizedProfile_fhdSoliton hv₀ hΛ⟩

private lemma exists_isLocalMax_of_tendsto_lt {u : ℝ → ℝ} {v₀ ξ₁ : ℝ}
    (hcont : Continuous u) (hbot : Tendsto u atBot (𝓝 v₀)) (htop : Tendsto u atTop (𝓝 v₀))
    (hgt : v₀ < u ξ₁) :
    ∃ ξ₀ : ℝ, IsLocalMax u ξ₀ ∧ u ξ₁ ≤ u ξ₀ := by
  let m : ℝ := (v₀ + u ξ₁) / 2
  have hvm : v₀ < m := by dsimp [m]; linarith
  have hmu : m < u ξ₁ := by dsimp [m]; linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop.eventually (eventually_lt_nhds hvm))
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually (eventually_lt_nhds hvm))
  let a : ℝ := min A ξ₁
  let b : ℝ := max B ξ₁
  have hξ₁_mem : ξ₁ ∈ Set.Icc a b := ⟨min_le_right A ξ₁, le_max_right B ξ₁⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₁, hξ₁_mem⟩ hcont.continuousOn
  have hle_ξ₀ : u ξ₁ ≤ u ξ₀ := hmax hξ₁_mem
  have hglobal : ∀ ξ : ℝ, u ξ ≤ u ξ₀ := by
    intro ξ
    by_cases hmem : ξ ∈ Set.Icc a b
    · exact hmax hmem
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt_b
      · exact le_trans (hA ξ (le_trans hlt.le (min_le_left A ξ₁))).le (le_trans hmu.le hle_ξ₀)
      · exact le_trans (hB ξ (le_trans (le_max_left B ξ₁) hgt_b.le)).le (le_trans hmu.le hle_ξ₀)
  exact ⟨ξ₀, Filter.Eventually.of_forall hglobal, hle_ξ₀⟩

private lemma exists_isLocalMin_of_lt_tendsto {u : ℝ → ℝ} {v₀ ξ₁ : ℝ}
    (hcont : Continuous u) (hbot : Tendsto u atBot (𝓝 v₀)) (htop : Tendsto u atTop (𝓝 v₀))
    (hlt : u ξ₁ < v₀) :
    ∃ ξ₀ : ℝ, IsLocalMin u ξ₀ ∧ u ξ₀ ≤ u ξ₁ := by
  obtain ⟨ξ₀, hmax, hle⟩ :=
    exists_isLocalMax_of_tendsto_lt hcont.neg hbot.neg htop.neg (neg_lt_neg hlt)
  refine ⟨ξ₀, ?_, neg_le_neg_iff.mp hle⟩
  filter_upwards [hmax] with ξ hξ
  exact neg_le_neg_iff.mp hξ

private lemma mem_Icc_of_localized {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hu : IsFhdTravellingWaveDivODE Λ u) (hpos : ∀ ξ : ℝ, 0 < u ξ)
    (hloc : IsLocalizedProfile v₀ u) (ξ : ℝ) :
    u ξ ∈ Set.Icc (Λ / v₀ ^ 2) v₀ := by
  have hen := energyBalance_of_isFhdTravellingWaveDivODE hu hv₀.ne' hloc
  have hS_nonpos : ∀ x : ℝ, sagdeevPotential v₀ Λ (u x) ≤ 0 := fun x => by
    have h0 := hen x
    have hkin : 0 ≤ (1 / 2) * (deriv u x) ^ 2 := by positivity
    linarith
  have hturn_lt : Λ / v₀ ^ 2 < v₀ := (div_lt_iff₀ (sq_pos_of_pos hv₀)).mpr (by
    have : v₀ * v₀ ^ 2 = v₀ ^ 3 := by ring
    linarith [hΛ.2])
  have hle : u ξ ≤ v₀ := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨ξ₀, hmax, hle_ξ₀⟩ := exists_isLocalMax_of_tendsto_lt
      hu.contDiff.continuous hloc.tendsto_atBot hloc.tendsto_atTop hgt
    have h0 := hen ξ₀
    rw [hmax.deriv_eq_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
    rcases (sagdeevPotential_eq_zero_iff hv₀.ne' (hpos ξ₀).ne').mp h0 with heq | heq <;>
      linarith
  have hge : Λ / v₀ ^ 2 ≤ u ξ := by
    by_contra hlt
    rw [not_le] at hlt
    have hne : u ξ ≠ v₀ := (lt_trans hlt hturn_lt).ne
    have hmul : u ξ * v₀ ^ 2 < Λ := (lt_div_iff₀ (sq_pos_of_pos hv₀)).mp hlt
    have hS_pos : 0 < sagdeevPotential v₀ Λ (u ξ) :=
      (sagdeevPotential_pos_iff hv₀.ne' (hpos ξ)).mpr ⟨hne, hmul⟩
    linarith [hS_nonpos ξ]
  exact ⟨hge, hle⟩

private lemma abs_fhdForce_sub_le {v₀ Λ a b : ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (ha : a ∈ Set.Icc (Λ / v₀ ^ 2) v₀) (hb : b ∈ Set.Icc (Λ / v₀ ^ 2) v₀) :
    |((Λ / 2) * (1 / a ^ 2 - 1 / v₀ ^ 2) + (a - v₀)) -
        ((Λ / 2) * (1 / b ^ 2 - 1 / v₀ ^ 2) + (b - v₀))| ≤
      (1 + Λ * v₀ / (Λ / v₀ ^ 2) ^ 4) * |a - b| := by
  set m := Λ / v₀ ^ 2
  have hm_pos : 0 < m := div_pos hΛ.1 (sq_pos_of_pos hv₀)
  have ha_pos : 0 < a := lt_of_lt_of_le hm_pos ha.1
  have hb_pos : 0 < b := lt_of_lt_of_le hm_pos hb.1
  have hid : ((Λ / 2) * (1 / a ^ 2 - 1 / v₀ ^ 2) + (a - v₀)) -
      ((Λ / 2) * (1 / b ^ 2 - 1 / v₀ ^ 2) + (b - v₀)) =
      (a - b) - (Λ * (a + b) / (2 * a ^ 2 * b ^ 2)) * (a - b) := by
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hab_le : a + b ≤ 2 * v₀ := by linarith [ha.2, hb.2]
  have hden_ge : 2 * m ^ 4 ≤ 2 * a ^ 2 * b ^ 2 := by
    have ha2 : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm_pos.le ha.1 2
    have hb2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hm_pos.le hb.1 2
    calc
      2 * m ^ 4 = 2 * (m ^ 2 * m ^ 2) := by ring
      _ ≤ 2 * (a ^ 2 * b ^ 2) := by gcongr
      _ = 2 * a ^ 2 * b ^ 2 := by ring
  have hfrac_nonneg : 0 ≤ Λ * (a + b) / (2 * a ^ 2 * b ^ 2) :=
    div_nonneg (mul_nonneg hΛ.1.le (by linarith)) (by positivity)
  have hfrac_le : Λ * (a + b) / (2 * a ^ 2 * b ^ 2) ≤ Λ * v₀ / m ^ 4 := by
    calc
      Λ * (a + b) / (2 * a ^ 2 * b ^ 2)
          ≤ Λ * (2 * v₀) / (2 * m ^ 4) :=
        div_le_div₀ (mul_nonneg hΛ.1.le (by linarith)) (mul_le_mul_of_nonneg_left hab_le hΛ.1.le)
          (by positivity) hden_ge
      _ = Λ * v₀ / m ^ 4 := by ring
  rw [hid]
  calc
    |(a - b) - (Λ * (a + b) / (2 * a ^ 2 * b ^ 2)) * (a - b)|
        ≤ |a - b| + |(Λ * (a + b) / (2 * a ^ 2 * b ^ 2)) * (a - b)| := abs_sub _ _
    _ = |a - b| + (Λ * (a + b) / (2 * a ^ 2 * b ^ 2)) * |a - b| := by
      rw [abs_mul, abs_of_nonneg hfrac_nonneg]
    _ ≤ |a - b| + (Λ * v₀ / m ^ 4) * |a - b| := by gcongr
    _ = (1 + Λ * v₀ / m ^ 4) * |a - b| := by ring

/-- Uniqueness up to spatial translation: any non-constant positive localized travelling-wave
solution of the divided FHD ODE for `0 < Λ < v₀ ^ 3` is a translate `ξ ↦ fhdSoliton v₀ Λ (ξ - ξ₀)`
of the explicit dark soliton. -/
theorem eq_shift_fhdSoliton_of_localized {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hu : IsFhdTravellingWaveDivODE Λ u) (hpos : ∀ ξ : ℝ, 0 < u ξ)
    (hloc : IsLocalizedProfile v₀ u) (hnonconst : ∃ ξ₁ : ℝ, u ξ₁ ≠ v₀) :
    ∃ ξ₀ : ℝ, ∀ ξ : ℝ, u ξ = fhdSoliton v₀ Λ (ξ - ξ₀) := by
  obtain ⟨ξ₁, hξ₁⟩ := hnonconst
  have hmem₁ := mem_Icc_of_localized hv₀ hΛ hu hpos hloc ξ₁
  have hlt₁ : u ξ₁ < v₀ := lt_of_le_of_ne hmem₁.2 hξ₁
  obtain ⟨ξ₀, hmin, hle_min⟩ := exists_isLocalMin_of_lt_tendsto
    hu.contDiff.continuous hloc.tendsto_atBot hloc.tendsto_atTop hlt₁
  have hen := energyBalance_of_isFhdTravellingWaveDivODE hu hv₀.ne' hloc
  have h0 := hen ξ₀
  rw [hmin.deriv_eq_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
  have hu_ξ₀ : u ξ₀ = Λ / v₀ ^ 2 := by
    rcases (sagdeevPotential_eq_zero_iff hv₀.ne' (hpos ξ₀).ne').mp h0 with heq | heq
    · linarith
    · exact heq
  let y₁ : ℝ → ℝ := fun t => u (t + ξ₀)
  let y₂ : ℝ → ℝ := fhdSoliton v₀ Λ
  have hy₁_c3 : ContDiff ℝ 3 y₁ := hu.contDiff.comp (contDiff_id.add contDiff_const)
  have hy₁_d1 : Differentiable ℝ y₁ := hy₁_c3.differentiable (by simp)
  have hy₁_d2 : Differentiable ℝ (deriv y₁) :=
    (hy₁_c3.of_le (by norm_num) : ContDiff ℝ 2 y₁).differentiable_deriv_two
  have hy₂_c3 : ContDiff ℝ 3 y₂ := (contDiff_fhdSoliton v₀ Λ).of_le le_top
  have hy₂_d1 : Differentiable ℝ y₂ := hy₂_c3.differentiable (by simp)
  have hy₂_d2 : Differentiable ℝ (deriv y₂) :=
    (hy₂_c3.of_le (by norm_num) : ContDiff ℝ 2 y₂).differentiable_deriv_two
  have hdy₁ : ∀ t : ℝ, deriv y₁ t = deriv u (t + ξ₀) := fun t => by
    have hshift : HasDerivAt (fun x => u (x + ξ₀)) (deriv u (t + ξ₀) * 1) t :=
      ((hu.contDiff.differentiable (by simp) (t + ξ₀)).hasDerivAt).comp t
        ((hasDerivAt_id' t).add_const ξ₀)
    simpa using hshift.deriv
  have hddy₁ : ∀ t : ℝ, deriv (deriv y₁) t = deriv (deriv u) (t + ξ₀) := fun t => by
    have heq : deriv y₁ = fun x => deriv u (x + ξ₀) := funext hdy₁
    rw [heq]
    have hu1_diff : Differentiable ℝ (deriv u) :=
      (hu.contDiff.of_le (by norm_num) : ContDiff ℝ 2 u).differentiable_deriv_two
    have hshift : HasDerivAt (fun x => deriv u (x + ξ₀)) (deriv (deriv u) (t + ξ₀) * 1) t := by
      simpa only [Function.comp_def] using
        (hu1_diff (t + ξ₀)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const ξ₀)
    simpa using hshift.deriv
  have hode_u := secondOrderODE_of_isLocalizedProfile hu hv₀.ne' hloc
  let fForce : ℝ → ℝ := fun y => (Λ / 2) * (1 / y ^ 2 - 1 / v₀ ^ 2) + (y - v₀)
  have hy₁_ode : ∀ t : ℝ, deriv (deriv y₁) t = fForce (y₁ t) := fun t => by
    rw [hddy₁ t]
    exact (hode_u (t + ξ₀)).symm
  have hy₂_ode : ∀ t : ℝ, deriv (deriv y₂) t = fForce (y₂ t) := fun t =>
    (secondOrderODE_fhdSoliton hv₀ hΛ t).symm
  let Z : ℝ → ℝ × ℝ := fun t => (y₁ t - y₂ t, deriv y₁ t - deriv y₂ t)
  let Z' : ℝ → ℝ × ℝ := fun t => (deriv y₁ t - deriv y₂ t, fForce (y₁ t) - fForce (y₂ t))
  have hZ_init : ‖Z 0‖ ≤ 0 := by
    have h1 : y₁ 0 - y₂ 0 = 0 := by
      change u (0 + ξ₀) - fhdSoliton v₀ Λ 0 = 0
      rw [zero_add, hu_ξ₀, fhdSoliton_zero hv₀.ne' Λ, sub_self]
    have h2 : deriv y₁ 0 - deriv y₂ 0 = 0 := by
      rw [hdy₁ 0, zero_add, hmin.deriv_eq_zero, deriv_fhdSoliton hv₀ hΛ 0,
        solitonParam_zero, Real.tanh_zero]
      simp
    simp [Z, h1, h2]
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := fun t => by
    have hd1 := (hy₁_d1 t).hasDerivAt.fun_sub ((hy₂_d1 t).hasDerivAt)
    have hd2 := ((hy₁_d2 t).hasDerivAt.fun_sub ((hy₂_d2 t).hasDerivAt))
    rw [hy₁_ode t, hy₂_ode t] at hd2
    exact hd1.prodMk hd2
  let K : ℝ := max 1 (1 + Λ * v₀ / (Λ / v₀ ^ 2) ^ 4)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK2 : 1 + Λ * v₀ / (Λ / v₀ ^ 2) ^ 4 ≤ K := le_max_right 1 _
  have hZ_bound : ∀ t : ℝ, ‖Z' t‖ ≤ K * ‖Z t‖ + 0 := fun t => by
    rw [add_zero, Prod.norm_def, max_le_iff]
    have hy1_mem := mem_Icc_of_localized hv₀ hΛ hu hpos hloc (t + ξ₀)
    have hy2_mem := Set.Ico_subset_Icc_self (fhdSoliton_mem_Ico hv₀ hΛ t)
    have hlip := abs_fhdForce_sub_le hv₀ hΛ hy1_mem hy2_mem
    have hnorm1 : ‖y₁ t - y₂ t‖ ≤ ‖Z t‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hnorm2 : ‖deriv y₁ t - deriv y₂ t‖ ≤ ‖Z t‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    constructor
    · calc
        ‖deriv y₁ t - deriv y₂ t‖ ≤ 1 * ‖Z t‖ := by simpa using hnorm2
        _ ≤ K * ‖Z t‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
    · calc
        ‖fForce (y₁ t) - fForce (y₂ t)‖
            ≤ (1 + Λ * v₀ / (Λ / v₀ ^ 2) ^ 4) * |y₁ t - y₂ t| := hlip
        _ ≤ K * ‖Z t‖ := by
          gcongr
          simpa [Real.norm_eq_abs] using hnorm1
  refine ⟨ξ₀, fun ξ => ?_⟩
  let t := ξ - ξ₀
  have ht_mem : t ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_right 0 t, le_max_right 0 t⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_left 0 t, le_max_left 0 t⟩
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le h0_mem
    (fun s _ => (hZ_deriv s).hasDerivWithinAt) hZ_init (fun s _ => hZ_bound s) t ht_mem
  rw [gronwallBound_ε0_δ0] at hgron
  have hZ0 : Z t = 0 := norm_le_zero_iff.mp hgron
  have hdiff0 : y₁ t - y₂ t = 0 := congrArg Prod.fst hZ0
  have heq_t : u (t + ξ₀) = fhdSoliton v₀ Λ t := sub_eq_zero.mp hdiff0
  simpa [t, sub_add_cancel] using heq_t

/-- Uniqueness up to spatial translation stated directly for `IsFhdTravellingWaveODE`. -/
theorem eq_shift_fhdSoliton_of_isFhdTravellingWaveODE {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hu : IsFhdTravellingWaveODE Λ u) (hpos : ∀ ξ : ℝ, 0 < u ξ)
    (hloc : IsLocalizedProfile v₀ u) (hnonconst : ∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) :
    ∃ ξ₀ : ℝ, ∀ ξ : ℝ, u ξ = fhdSoliton v₀ Λ (ξ - ξ₀) := by
  have hdiv : IsFhdTravellingWaveDivODE Λ u :=
    (isFhdTravellingWaveDivODE_iff_of_ne_zero fun ξ => (hpos ξ).ne').mpr hu
  have hneq : ∃ ξ₁ : ℝ, u ξ₁ ≠ v₀ := by
    obtain ⟨ξ₁, ξ₂, hne⟩ := hnonconst
    by_cases h1 : u ξ₁ = v₀
    · exact ⟨ξ₂, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨ξ₁, h1⟩
  exact eq_shift_fhdSoliton_of_localized hv₀ hΛ hdiv hpos hloc hneq

/-! ### Exact Amplitude, Decay Length, Half-Width Monotonicity, and Erratum Witness -/

/-- Maximum dip amplitude `v₀ - u(0) = v₀ - Λ / v₀ ^ 2` of the FHD soliton profile. -/
def solitonAmplitude (v₀ Λ : ℝ) : ℝ := v₀ - Λ / v₀ ^ 2

theorem solitonAmplitude_def :
    solitonAmplitude = fun v₀ Λ : ℝ => v₀ - Λ / v₀ ^ 2 :=
  rfl

@[simp, grind =]
theorem solitonAmplitude_apply (v₀ Λ : ℝ) :
    solitonAmplitude v₀ Λ = v₀ - Λ / v₀ ^ 2 :=
  rfl

theorem solitonAmplitude_eq_sub_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (Λ : ℝ) :
    solitonAmplitude v₀ Λ = v₀ - fhdSoliton v₀ Λ 0 := by
  rw [solitonAmplitude_apply, fhdSoliton_zero hv₀ Λ]

theorem sub_fhdSoliton_le_solitonAmplitude {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (ξ : ℝ) :
    v₀ - fhdSoliton v₀ Λ ξ ≤ solitonAmplitude v₀ Λ := by
  have hmem := fhdSoliton_mem_Ico hv₀ hΛ ξ
  rw [solitonAmplitude_apply]
  linarith [hmem.1]

/-- Exact amplitude monotonicity: `Λ ↦ solitonAmplitude v₀ Λ` is strictly decreasing on
`(0, v₀ ^ 3)`. -/
theorem strictAntiOn_solitonAmplitude {v₀ : ℝ} (hv₀ : 0 < v₀) :
    StrictAntiOn (solitonAmplitude v₀) (Set.Ioo 0 (v₀ ^ 3)) := by
  intro Λ₁ _ Λ₂ _ hlt
  rw [solitonAmplitude_apply, solitonAmplitude_apply]
  have hv2 : 0 < v₀ ^ 2 := sq_pos_of_pos hv₀
  gcongr

/-- Asymptotic spatial decay length `1 / √(1 - Λ / v₀ ^ 3)` of the FHD soliton profile. -/
def solitonDecayLength (v₀ Λ : ℝ) : ℝ := 1 / √(1 - Λ / v₀ ^ 3)

theorem solitonDecayLength_def :
    solitonDecayLength = fun v₀ Λ : ℝ => 1 / √(1 - Λ / v₀ ^ 3) :=
  rfl

@[simp, grind =]
theorem solitonDecayLength_apply (v₀ Λ : ℝ) :
    solitonDecayLength v₀ Λ = 1 / √(1 - Λ / v₀ ^ 3) :=
  rfl

/-- Exact decay-length monotonicity: `Λ ↦ solitonDecayLength v₀ Λ` is strictly increasing on
`(0, v₀ ^ 3)`. -/
theorem strictMonoOn_solitonDecayLength {v₀ : ℝ} (hv₀ : 0 < v₀) :
    StrictMonoOn (solitonDecayLength v₀) (Set.Ioo 0 (v₀ ^ 3)) := by
  intro Λ₁ h₁ Λ₂ h₂ hlt
  rw [solitonDecayLength_apply, solitonDecayLength_apply]
  have hv3 : 0 < v₀ ^ 3 := pow_pos hv₀ 3
  have hpos₂ : 0 < 1 - Λ₂ / v₀ ^ 3 := sub_pos.mpr ((div_lt_one hv3).mpr h₂.2)
  have hsub : 1 - Λ₂ / v₀ ^ 3 < 1 - Λ₁ / v₀ ^ 3 := by
    have : Λ₁ / v₀ ^ 3 < Λ₂ / v₀ ^ 3 := div_lt_div_of_pos_right hlt hv3
    linarith
  have hsqrt : √(1 - Λ₂ / v₀ ^ 3) < √(1 - Λ₁ / v₀ ^ 3) := Real.sqrt_lt_sqrt hpos₂.le hsub
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hpos₂) hsqrt

/-- Exact positive half-width at relative recovery depth `θ ∈ (0, 1)`, solving
`fhdSoliton v₀ Λ (solitonHalfWidth v₀ Λ θ) = Λ / v₀ ^ 2 + θ * (v₀ - Λ / v₀ ^ 2)`. -/
def solitonHalfWidth (v₀ Λ θ : ℝ) : ℝ :=
  solitonCoord (Λ / v₀ ^ 3) (Real.arsinh √(θ / ((1 - θ) * (Λ / v₀ ^ 3))))

theorem solitonHalfWidth_def :
    solitonHalfWidth = fun v₀ Λ θ : ℝ =>
      solitonCoord (Λ / v₀ ^ 3) (Real.arsinh √(θ / ((1 - θ) * (Λ / v₀ ^ 3)))) :=
  rfl

@[simp, grind =]
theorem solitonHalfWidth_apply (v₀ Λ θ : ℝ) :
    solitonHalfWidth v₀ Λ θ =
      solitonCoord (Λ / v₀ ^ 3) (Real.arsinh √(θ / ((1 - θ) * (Λ / v₀ ^ 3)))) :=
  rfl

/-- Exact level-crossing identity characterizing `solitonHalfWidth v₀ Λ θ`. -/
theorem fhdSoliton_solitonHalfWidth {v₀ Λ θ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hθ : θ ∈ Set.Ioo 0 1) :
    fhdSoliton v₀ Λ (solitonHalfWidth v₀ Λ θ) = Λ / v₀ ^ 2 + θ * (v₀ - Λ / v₀ ^ 2) := by
  have hΛ₁ := unit_param_mem_Ioo hv₀ hΛ
  set Λ₁ := Λ / v₀ ^ 3
  set r := √(θ / ((1 - θ) * Λ₁))
  set s := Real.arsinh r
  have hs_param : solitonParam Λ₁ (solitonHalfWidth v₀ Λ θ) = s := by
    rw [solitonHalfWidth_apply]
    exact solitonParam_solitonCoord hΛ₁ s
  have hsinh : Real.sinh s ^ 2 = θ / ((1 - θ) * Λ₁) := by
    rw [Real.sinh_arsinh]
    have hnonneg : 0 ≤ θ / ((1 - θ) * Λ₁) :=
      div_nonneg hθ.1.le (mul_nonneg (sub_pos.mpr hθ.2).le hΛ₁.1.le)
    exact Real.sq_sqrt hnonneg
  rw [fhdSoliton_apply, unitFhdSoliton_eq_sinh, hs_param, hsinh]
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  dsimp only [Λ₁]
  field_simp [hv₀.ne', hΛ.1.ne', h1θ]
  ring

theorem solitonHalfWidth_pos {v₀ Λ θ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hθ : θ ∈ Set.Ioo 0 1) :
    0 < solitonHalfWidth v₀ Λ θ := by
  have hΛ₁ := unit_param_mem_Ioo hv₀ hΛ
  have hr_pos : 0 < √(θ / ((1 - θ) * (Λ / v₀ ^ 3))) :=
    Real.sqrt_pos.mpr (div_pos hθ.1 (mul_pos (sub_pos.mpr hθ.2) hΛ₁.1))
  have hs_pos : 0 < Real.arsinh √(θ / ((1 - θ) * (Λ / v₀ ^ 3))) :=
    Real.arsinh_pos_iff.mpr hr_pos
  rw [solitonHalfWidth_apply, ← solitonCoord_zero (Λ / v₀ ^ 3)]
  exact strictMono_solitonCoord hΛ₁ hs_pos

/-- Exact derivative of the normalized (`v₀ = 1`) half-width with respect to `Λ ∈ (0, 1)`. -/
theorem hasDerivAt_unitHalfWidth {θ Λ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hΛ : Λ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x : ℝ => solitonHalfWidth 1 x θ)
      (((1 - Λ) * √(1 - Λ))⁻¹ * Real.arsinh √(θ / ((1 - θ) * Λ))) Λ := by
  set c := θ / (1 - θ)
  have hc_pos : 0 < c := div_pos hθ.1 (sub_pos.mpr hθ.2)
  have ha_pos : 0 < √(1 - Λ) := sqrt_one_sub_pos hΛ
  have ha_sq : √(1 - Λ) ^ 2 = 1 - Λ := sq_sqrt_one_sub hΛ
  have hr_pos : 0 < √(c / Λ) := Real.sqrt_pos.mpr (div_pos hc_pos hΛ.1)
  have hr_sq : √(c / Λ) ^ 2 = c / Λ := Real.sq_sqrt (div_pos hc_pos hΛ.1).le
  set a : ℝ → ℝ := fun x => √(1 - x)
  set r : ℝ → ℝ := fun x => √(c / x)
  set s : ℝ → ℝ := fun x => Real.arsinh (r x)
  have ha_deriv : HasDerivAt a (-1 / (2 * a Λ)) Λ := by
    have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) Λ := by
      simpa using (hasDerivAt_id Λ).const_sub 1
    exact h1x.sqrt (sub_pos.mpr hΛ.2).ne'
  have hr_deriv : HasDerivAt r (-c / Λ ^ 2 / (2 * r Λ)) Λ := by
    have hcx : HasDerivAt (fun x : ℝ => c / x) (-c / Λ ^ 2) Λ := by
      have hi := (hasDerivAt_inv hΛ.1.ne').const_mul c
      have heq : (fun x : ℝ => c * x⁻¹) = fun x => c / x := by ext x; ring
      rw [heq] at hi
      refine hi.congr_deriv ?_
      ring
    exact hcx.sqrt (div_pos hc_pos hΛ.1).ne'
  have hs_deriv : HasDerivAt s ((√(1 + r Λ ^ 2))⁻¹ * (-c / Λ ^ 2 / (2 * r Λ))) Λ :=
    hr_deriv.arsinh
  have hs_deriv' : HasDerivAt s (-Real.tanh (s Λ) / (2 * Λ)) Λ := by
    refine hs_deriv.congr_deriv ?_
    have ht : Real.tanh (s Λ) = r Λ / √(1 + r Λ ^ 2) := Real.tanh_arsinh (r Λ)
    have h1r : 0 < √(1 + r Λ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [ht]
    calc
      (√(1 + r Λ ^ 2))⁻¹ * (-c / Λ ^ 2 / (2 * r Λ))
          = -(r Λ ^ 2 / Λ) / (2 * r Λ * √(1 + r Λ ^ 2)) := by
        rw [hr_sq]; field_simp [hΛ.1.ne', hr_pos.ne', h1r.ne']
      _ = -(r Λ / √(1 + r Λ ^ 2)) / (2 * Λ) := by
        field_simp [hΛ.1.ne', hr_pos.ne', h1r.ne']
  have h2a_deriv : HasDerivAt (fun x : ℝ => 2 / a x) (-2 * (-1 / (2 * a Λ)) / a Λ ^ 2) Λ := by
    have hinv := ha_deriv.fun_inv ha_pos.ne'
    have heq : (fun x : ℝ => 2 * (a x)⁻¹) = fun x => 2 / a x := by ext x; ring
    have hm := hinv.const_mul 2
    rw [heq] at hm
    refine hm.congr_deriv ?_
    ring
  have hprod_deriv : HasDerivAt (fun x : ℝ => (2 / a x) * s x)
      ((-2 * (-1 / (2 * a Λ)) / a Λ ^ 2) * s Λ + (2 / a Λ) * (-Real.tanh (s Λ) / (2 * Λ))) Λ :=
    h2a_deriv.mul hs_deriv'
  have hq_deriv : HasDerivAt (fun x : ℝ => a x * Real.tanh (s x))
      ((-1 / (2 * a Λ)) * Real.tanh (s Λ) +
        a Λ * ((1 / Real.cosh (s Λ) ^ 2) * (-Real.tanh (s Λ) / (2 * Λ)))) Λ :=
    ha_deriv.mul ((Real.hasDerivAt_tanh (s Λ)).comp Λ hs_deriv')
  have hmem : a Λ * Real.tanh (s Λ) ∈ Set.Ioo (-1 : ℝ) 1 :=
    sqrt_one_sub_mul_tanh_mem_Ioo hΛ (s Λ)
  have hartanh_deriv := (hq_deriv.artanh hmem).const_mul 2
  have hfull := hprod_deriv.fun_sub hartanh_deriv
  have heq_fn : (fun x : ℝ => (2 / a x) * s x - 2 * Real.artanh (a x * Real.tanh (s x))) =
      fun x : ℝ => solitonHalfWidth 1 x θ := by
    ext x
    have hcx : θ / ((1 - θ) * x) = c / x := by
      dsimp [c]
      rw [div_mul_eq_div_div]
    simp only [solitonHalfWidth_apply, solitonCoord_apply, div_one, one_pow, a, s, r, hcx]
  rw [heq_fn] at hfull
  refine hfull.congr_deriv ?_
  have hcosh : 1 / Real.cosh (s Λ) ^ 2 = 1 - Real.tanh (s Λ) ^ 2 :=
    (Real.one_sub_tanh_sq (s Λ)).symm
  have hsq_at : (a Λ * Real.tanh (s Λ)) ^ 2 = (1 - Λ) * Real.tanh (s Λ) ^ 2 := by
    change (√(1 - Λ) * Real.tanh (s Λ)) ^ 2 = _
    rw [mul_pow, ha_sq]
  have hden_pos : 0 < 1 - (1 - Λ) * Real.tanh (s Λ) ^ 2 :=
    one_sub_one_sub_mul_tanh_sq_pos hΛ (s Λ)
  have ha3 : a Λ ^ 3 = (1 - Λ) * √(1 - Λ) := by
    change √(1 - Λ) ^ 3 = _
    rw [pow_succ', ha_sq]; ring
  have hs_eq : s Λ = Real.arsinh √(θ / ((1 - θ) * Λ)) := by
    have hcx : θ / ((1 - θ) * Λ) = c / Λ := by
      dsimp [c]
      rw [div_mul_eq_div_div]
    simp [s, r, hcx]
  rw [hcosh, hsq_at, ← hs_eq]
  set D := 1 - (1 - Λ) * Real.tanh (s Λ) ^ 2
  have ha_sq' : a Λ ^ 2 = 1 - Λ := ha_sq
  have ha_ne : a Λ ≠ 0 := ha_pos.ne'
  have hD : D ≠ 0 := hden_pos.ne'
  have hnum_eq : Λ + a Λ ^ 2 * (1 - Real.tanh (s Λ) ^ 2) = D := by
    dsimp [D]
    rw [ha_sq']
    ring
  calc
    (-2 * (-1 / (2 * a Λ)) / a Λ ^ 2) * s Λ + (2 / a Λ) * (-Real.tanh (s Λ) / (2 * Λ)) -
        2 * (D⁻¹ *
          ((-1 / (2 * a Λ)) * Real.tanh (s Λ) +
            a Λ * ((1 - Real.tanh (s Λ) ^ 2) * (-Real.tanh (s Λ) / (2 * Λ)))))
        = s Λ / a Λ ^ 3 - Real.tanh (s Λ) / (a Λ * Λ) +
            (Real.tanh (s Λ) * (Λ + a Λ ^ 2 * (1 - Real.tanh (s Λ) ^ 2))) / (a Λ * Λ * D) := by
      field_simp [ha_ne, hΛ.1.ne', hD]
      ring
    _ = s Λ / a Λ ^ 3 := by
      rw [hnum_eq, mul_comm (a Λ * Λ) D, mul_comm (Real.tanh (s Λ)) D,
        mul_div_mul_left _ _ hD]
      ring
    _ = ((1 - Λ) * √(1 - Λ))⁻¹ * s Λ := by
      rw [ha3, div_eq_inv_mul]

/-- Exact half-width monotonicity: for `v₀ > 0` and `θ ∈ (0, 1)`, `Λ ↦ solitonHalfWidth v₀ Λ θ`
is strictly increasing on `(0, v₀ ^ 3)`. -/
theorem strictMonoOn_solitonHalfWidth {v₀ θ : ℝ} (hv₀ : 0 < v₀) (hθ : θ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun Λ : ℝ => solitonHalfWidth v₀ Λ θ) (Set.Ioo 0 (v₀ ^ 3)) := by
  have hunit : StrictMonoOn (fun x : ℝ => solitonHalfWidth 1 x θ) (Set.Ioo 0 1) := by
    have hcont : ContinuousOn (fun x : ℝ => solitonHalfWidth 1 x θ) (Set.Ioo 0 1) := fun x hx =>
      (hasDerivAt_unitHalfWidth hθ hx).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_unitHalfWidth hθ hx).deriv]
    have hx_sub : 0 < 1 - x := sub_pos.mpr hx.2
    have hinv : 0 < ((1 - x) * √(1 - x))⁻¹ :=
      inv_pos.mpr (mul_pos hx_sub (Real.sqrt_pos.mpr hx_sub))
    have hrs : 0 < Real.arsinh √(θ / ((1 - θ) * x)) := Real.arsinh_pos_iff.mpr
      (Real.sqrt_pos.mpr (div_pos hθ.1 (mul_pos (sub_pos.mpr hθ.2) hx.1)))
    exact mul_pos hinv hrs
  intro Λ₁ h₁ Λ₂ h₂ hlt
  have h₁' := unit_param_mem_Ioo hv₀ h₁
  have h₂' := unit_param_mem_Ioo hv₀ h₂
  have hdiv : Λ₁ / v₀ ^ 3 < Λ₂ / v₀ ^ 3 := div_lt_div_of_pos_right hlt (pow_pos hv₀ 3)
  have hstep := hunit h₁' h₂' hdiv
  simp only [solitonHalfWidth_apply, one_pow, div_one] at hstep ⊢
  exact hstep

/-- Exact full-width monotonicity: `Λ ↦ 2 * solitonHalfWidth v₀ Λ θ` is strictly increasing on
`(0, v₀ ^ 3)`. -/
theorem strictMonoOn_two_mul_solitonHalfWidth {v₀ θ : ℝ} (hv₀ : 0 < v₀) (hθ : θ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun Λ : ℝ => 2 * solitonHalfWidth v₀ Λ θ) (Set.Ioo 0 (v₀ ^ 3)) := by
  intro Λ₁ h₁ Λ₂ h₂ hlt
  exact mul_lt_mul_of_pos_left (strictMonoOn_solitonHalfWidth hv₀ hθ h₁ h₂ hlt) two_pos

/-- Concrete counterexample for `v₀ = 1` with `Λ₁ = 1 / 4 < 3 / 4 = Λ₂`: both parameter values
produce non-constant positive localized travelling-wave solitons of the FHD equation, yet
increasing `Λ` strictly decreases the dip amplitude and strictly increases both the decay length
and the half-width at `θ = 1 / 2`. -/
theorem line292_erratum_counterexample :
    (1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (3 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (1 / 4 : ℝ) < 3 / 4 ∧
      ((∃ ξ₁ ξ₂ : ℝ, fhdSoliton 1 (1 / 4) ξ₁ ≠ fhdSoliton 1 (1 / 4) ξ₂) ∧
        IsFhdTravellingWaveODE (1 / 4) (fhdSoliton 1 (1 / 4)) ∧
        (∀ ξ : ℝ, 0 < fhdSoliton 1 (1 / 4) ξ) ∧
        IsLocalizedProfile 1 (fhdSoliton 1 (1 / 4))) ∧
      ((∃ ξ₁ ξ₂ : ℝ, fhdSoliton 1 (3 / 4) ξ₁ ≠ fhdSoliton 1 (3 / 4) ξ₂) ∧
        IsFhdTravellingWaveODE (3 / 4) (fhdSoliton 1 (3 / 4)) ∧
        (∀ ξ : ℝ, 0 < fhdSoliton 1 (3 / 4) ξ) ∧
        IsLocalizedProfile 1 (fhdSoliton 1 (3 / 4))) ∧
      solitonAmplitude 1 (3 / 4) < solitonAmplitude 1 (1 / 4) ∧
      solitonDecayLength 1 (1 / 4) < solitonDecayLength 1 (3 / 4) ∧
      solitonHalfWidth 1 (1 / 4) (1 / 2) < solitonHalfWidth 1 (3 / 4) (1 / 2) := by
  have h1 : (1 / 4 : ℝ) ∈ Set.Ioo 0 ((1 : ℝ) ^ 3) := by norm_num
  have h2 : (3 / 4 : ℝ) ∈ Set.Ioo 0 ((1 : ℝ) ^ 3) := by norm_num
  have hlt : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨by norm_num, by norm_num, hlt, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fhdSoliton_nonconst one_pos h1, isFhdTravellingWaveODE_fhdSoliton one_pos h1,
      fhdSoliton_pos one_pos h1, isLocalizedProfile_fhdSoliton one_pos h1⟩
  · exact ⟨fhdSoliton_nonconst one_pos h2, isFhdTravellingWaveODE_fhdSoliton one_pos h2,
      fhdSoliton_pos one_pos h2, isLocalizedProfile_fhdSoliton one_pos h2⟩
  · exact strictAntiOn_solitonAmplitude one_pos h1 h2 hlt
  · exact strictMonoOn_solitonDecayLength one_pos h1 h2 hlt
  · exact strictMonoOn_solitonHalfWidth one_pos hθ h1 h2 hlt

end Papers.arxiv_2412_19020
