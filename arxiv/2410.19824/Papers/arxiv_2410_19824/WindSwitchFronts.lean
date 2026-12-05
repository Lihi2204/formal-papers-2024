module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_19824.ModelAndReaction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Spatially Dependent Step Wind and Existence of Wind-Switch Traveling Fronts

Formalization of Sections 5–6 and Type 1 uniqueness/monotonicity from Section 7 of Chandrasekhar,
Jones, Barker, and Linn (`arXiv:2410.19824v1`): step wind `w(z)` (eq. (10)), wind-switch
traveling fronts `IsWindSwitchFront` (eqs. (11)–(13)), linearization matrices and Hamiltonian
(eqs. (14)–(19)), Proposition 1 (repaired wave-speed intervals), and uniqueness/monotonicity of
Type 1 (`β < α`) fronts.

## Main declarations

* Step wind & front definition: `Papers.arxiv_2410_19824.stepWind`, `stepWind_def`,
  `stepWind_of_neg`, `stepWind_zero`, `stepWind_of_pos`, `IsWindSwitchFront`,
  `isWindSwitchFront_def`, `isWindSwitchFront_iff`, `hasDerivWithinAt_deriv_Iic_zero`,
  `hasDerivWithinAt_deriv_Ici_zero`, `second_deriv_jump_at_zero`, `isWindSwitchFront_same_iff`.
* Linearization & Hamiltonian: `windSwitchLinearMatrix`, `stableEigenvalueTop`,
  `unstableEigenvalueBot`, `windSwitchHamiltonian`, `hasDerivAt_windSwitchHamiltonian_left`,
  `hasDerivAt_windSwitchHamiltonian_right`.
* Proposition 1 & Type 1 uniqueness/monotonicity: `exists_isWindSwitchFront_iff_of_gt`,
  `speed_mem_Ioo_of_isWindSwitchFront_of_lt`, `exists_isWindSwitchFront_of_lt_of_le`,
  `unique_isWindSwitchFront_of_gt`, `windSwitchFront_zero_strictMono_of_gt`.

## Source correspondence

* Section 5, eq. (10): `stepWind*`.
* Section 6, eqs. (11)–(13): `IsWindSwitchFront`, `hasDerivWithinAt_deriv_Iic_zero`,
  `hasDerivWithinAt_deriv_Ici_zero`, `second_deriv_jump_at_zero`, `isWindSwitchFront_same_iff`.
* Section 6.1, eqs. (14)–(19): `windSwitchLinearMatrix`, `stableEigenvalueTop`,
  `unstableEigenvalueBot`, `windSwitchHamiltonian`, `hasDerivAt_windSwitchHamiltonian_*`.
* Section 6.1–6.3, Proposition 1:
  `exists_isWindSwitchFront_iff_of_gt`, `speed_mem_Ioo_of_isWindSwitchFront_of_lt`,
  `exists_isWindSwitchFront_of_lt_of_le`.
* Section 7: `unique_isWindSwitchFront_of_gt`,
  `windSwitchFront_zero_strictMono_of_gt`.

## Formalization Notes

* Eq. (17) prints a minus sign before the square root
  (`(-c₁* - √(c₁*² + 4l)) / 2`); the positive unstable eigenvalue is `(-c₁* + √(c₁*² + 4l)) / 2`.
* Proposition 1 (`main.tex:378`) reverses the interval endpoints (`ĉ + α < c < ĉ + β` for `α > β`,
  `ĉ + β < c < ĉ + α` for `α < β`); `c₁* < ĉ < c₂*` (`β < α`) gives `ĉ + β < c < ĉ + α`
  (`main.tex:407`), and `c₂* < ĉ < c₁*` (`α < β`) gives `ĉ + α < c < ĉ + β` (`main.tex:419`), with
  Case 2 sufficiency (`α < β`) holding under `c ≤ α` (`c₁* ≤ 0`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Spatially Dependent Step Wind -/

section StepWind

/-- Discontinuous step wind profile `w(z)` with upstream wind `α` (`z < 0`), `0` at the switch
location `z = 0`, and downstream wind `β` (`z > 0`) (eq. (10)). -/
def stepWind (α β z : ℝ) : ℝ := if z < 0 then α else if 0 < z then β else 0

theorem stepWind_def (α β : ℝ) :
    stepWind α β = fun z ↦ if z < 0 then α else if 0 < z then β else 0 := rfl

@[simp, grind =]
theorem stepWind_of_neg (α β : ℝ) {z : ℝ} (hz : z < 0) : stepWind α β z = α :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp, grind =]
theorem stepWind_zero (α β : ℝ) : stepWind α β 0 = 0 := by simp [stepWind]

@[simp, grind =]
theorem stepWind_of_pos (α β : ℝ) {z : ℝ} (hz : 0 < z) : stepWind α β z = β := by
  rw [stepWind, ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.mpr h.le)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

end StepWind

/-! ### 2. Wind-Switch Traveling Fronts and Corner Conditions at `z = 0` -/

section WindSwitchDefinition

/-- A wind-switch traveling front `(c, u)` connecting `(0, 0)` at `-∞` to `(u₂, 0)` at `+∞`
with piecewise-constant damping `c - α` on `(-∞, 0)` and `c - β` on `(0, ∞)` (eqs. (11)–(13)). -/
def IsWindSwitchFront (f : ℝ → ℝ) (u₂ α β c : ℝ) (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Continuous (deriv u) ∧
    ODE.IsDampedSecondOrderSolutionOn f (c - α) u (Iio 0) ∧
    ODE.IsDampedSecondOrderSolutionOn f (c - β) u (Ioi 0) ∧
    (∀ z : ℝ, u z ∈ Ioo 0 u₂) ∧ (∀ z : ℝ, 0 < deriv u z) ∧
    Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 u₂) ∧
    Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0)

theorem isWindSwitchFront_def (f : ℝ → ℝ) (u₂ α β c : ℝ) (u : ℝ → ℝ) :
    IsWindSwitchFront f u₂ α β c u = (Differentiable ℝ u ∧ Continuous (deriv u) ∧
      ODE.IsDampedSecondOrderSolutionOn f (c - α) u (Iio 0) ∧
      ODE.IsDampedSecondOrderSolutionOn f (c - β) u (Ioi 0) ∧
      (∀ z : ℝ, u z ∈ Ioo 0 u₂) ∧ (∀ z : ℝ, 0 < deriv u z) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 u₂) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isWindSwitchFront_iff {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ} :
    IsWindSwitchFront f u₂ α β c u ↔ Differentiable ℝ u ∧ Continuous (deriv u) ∧
      ODE.IsDampedSecondOrderSolutionOn f (c - α) u (Iio 0) ∧
      ODE.IsDampedSecondOrderSolutionOn f (c - β) u (Ioi 0) ∧
      (∀ z : ℝ, u z ∈ Ioo 0 u₂) ∧ (∀ z : ℝ, 0 < deriv u z) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 u₂) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) := Iff.rfl

private lemma hasDerivWithinAt_Iic_of_limit {φ φ' : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous φ) (hd : ∀ z < (0 : ℝ), HasDerivAt φ (φ' z) z)
    (hlim : Tendsto φ' (𝓝[Iio 0] 0) (𝓝 L)) : HasDerivWithinAt φ L (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine nhdsWithin_mono 0 (s := Iic 0 \ {0}) (t := Iio 0) (fun _ hz ↦ lt_of_le_of_ne hz.1 hz.2) ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.2 hcont.continuousOn
    fun x hx ↦ (hd x hx.2).differentiableAt.differentiableWithinAt
  rw [slope_def_field, show (φ z - φ 0) / (z - 0) = (φ 0 - φ z) / (0 - z) by ring, ← hsl,
    (hd ξ hξ.2).deriv]
  refine hδ_lim hξ.2 ?_
  rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hz.1, hξ.1]

private lemma hasDerivWithinAt_Ici_of_limit {φ φ' : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous φ) (hd : ∀ z > (0 : ℝ), HasDerivAt φ (φ' z) z)
    (hlim : Tendsto φ' (𝓝[Ioi 0] 0) (𝓝 L)) : HasDerivWithinAt φ L (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine nhdsWithin_mono 0 (s := Ici 0 \ {0}) (t := Ioi 0)
    (fun _ hz ↦ lt_of_le_of_ne hz.1 (Ne.symm hz.2)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.1 hcont.continuousOn
    fun x hx ↦ (hd x hx.1).differentiableAt.differentiableWithinAt
  rw [slope_def_field, ← hsl, (hd ξ hξ.1).deriv]
  refine hδ_lim hξ.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hz.2, hξ.2]

private lemma tendsto_rhs_nhdsWithin {f u du : ℝ → ℝ} {d : ℝ} {S : Set ℝ}
    (hf : Continuous f) (hu : Continuous u) (hdu : Continuous du) :
    Tendsto (fun z ↦ -d * du z - f (u z)) (𝓝[S] 0) (𝓝 (-d * du 0 - f (u 0))) :=
  (((tendsto_const_nhds (x := -d)).mul (hdu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
    ((hf.comp hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))

/-- Left-hand second derivative at `z = 0`: `u''(0⁻) = -(c - α) u'(0) - f(u(0))`. -/
theorem hasDerivWithinAt_deriv_Iic_zero {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) :
    HasDerivWithinAt (deriv u) (-(c - α) * deriv u 0 - f (u 0)) (Iic 0) 0 :=
  hasDerivWithinAt_Iic_of_limit hu.2.1 (fun z hz ↦ (hu.2.2.1 z hz).2)
    (tendsto_rhs_nhdsWithin hf hu.1.continuous hu.2.1)

/-- Right-hand second derivative at `z = 0`: `u''(0⁺) = -(c - β) u'(0) - f(u(0))`. -/
theorem hasDerivWithinAt_deriv_Ici_zero {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) :
    HasDerivWithinAt (deriv u) (-(c - β) * deriv u 0 - f (u 0)) (Ici 0) 0 :=
  hasDerivWithinAt_Ici_of_limit hu.2.1 (fun z hz ↦ (hu.2.2.2.1 z hz).2)
    (tendsto_rhs_nhdsWithin hf hu.1.continuous hu.2.1)

/-- Jump of the second derivative across `z = 0`: `u''(0⁺) - u''(0⁻) = (β - α) u'(0)`. -/
theorem second_deriv_jump_at_zero {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) :
    derivWithin (deriv u) (Ici 0) 0 - derivWithin (deriv u) (Iic 0) 0 = (β - α) * deriv u 0 := by
  rw [(hasDerivWithinAt_deriv_Ici_zero hf hu).derivWithin (uniqueDiffWithinAt_Ici 0),
    (hasDerivWithinAt_deriv_Iic_zero hf hu).derivWithin (uniqueDiffWithinAt_Iic 0)]; ring

/-- When `α = β`, `IsWindSwitchFront` reduces to `IsConstantWindFront` at speed `c - α`. -/
theorem isWindSwitchFront_same_iff {f : ℝ → ℝ} {u₂ α c : ℝ} {u : ℝ → ℝ} (hf : Continuous f) :
    IsWindSwitchFront f u₂ α α c u ↔ IsConstantWindFront f u₂ (c - α) u :=
  ⟨fun hu ↦ ⟨fun z ↦ (lt_trichotomy z 0).elim (hu.2.2.1 z) fun h ↦ h.elim
      (fun h0 ↦ h0 ▸ ⟨(hu.1 0).hasDerivAt, by simpa [Iic_union_Ici] using
        (hasDerivWithinAt_deriv_Iic_zero hf hu).union (hasDerivWithinAt_deriv_Ici_zero hf hu)⟩)
      (hu.2.2.2.1 z), hu.2.2.2.2⟩,
   fun ⟨hsol, hmem, hdpos, hbot, htop, hdbot, hdtop⟩ ↦
     ⟨hsol.differentiable, hsol.continuous_deriv, hsol.on (Iio 0), hsol.on (Ioi 0),
       hmem, hdpos, hbot, htop, hdbot, hdtop⟩⟩

end WindSwitchDefinition

/-! ### 3. Linearization Matrices, Asymptotic Eigenvalues, and Hamiltonian -/

section LinearizationAndHamiltonian

/-- Linearization matrix `M_± = [[0, 1], [-f'(u*), -c*]]` at `(u*, 0)` (eq. (14)). -/
def windSwitchLinearMatrix (cStar df_u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -df_u | 1, 1 => -cStar

theorem windSwitchLinearMatrix_def (cStar df_u : ℝ) :
    windSwitchLinearMatrix cStar df_u = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -df_u | 1, 1 => -cStar := rfl

@[simp, grind =]
theorem windSwitchLinearMatrix_apply (cStar df_u : ℝ) (i j : Fin 2) :
    windSwitchLinearMatrix cStar df_u i j =
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -df_u | 1, 1 => -cStar := rfl

/-- Stable eigenvalue `λ_s = (-c₂* - √(c₂*² - 4 f'(u₂))) / 2` at `(u₂, 0)` (eq. (15)). -/
def stableEigenvalueTop (cStar df_u₂ : ℝ) : ℝ := (-cStar - Real.sqrt (cStar ^ 2 - 4 * df_u₂)) / 2

theorem stableEigenvalueTop_def (cStar df_u₂ : ℝ) :
    stableEigenvalueTop cStar df_u₂ = (-cStar - Real.sqrt (cStar ^ 2 - 4 * df_u₂)) / 2 := rfl

@[simp, grind =]
theorem stableEigenvalueTop_apply (cStar df_u₂ : ℝ) :
    stableEigenvalueTop cStar df_u₂ = (-cStar - Real.sqrt (cStar ^ 2 - 4 * df_u₂)) / 2 := rfl

/-- When `f'(u₂) < 0`, `stableEigenvalueTop cStar df_u₂ < 0`. -/
theorem stableEigenvalueTop_neg {cStar df_u₂ : ℝ} (hdf : df_u₂ < 0) :
    stableEigenvalueTop cStar df_u₂ < 0 := ODE.dampedRoot2_neg_of_neg cStar hdf

/-- When `f'(u₂) < 0`, `stableEigenvalueTop · df_u₂` is strictly antitone in `cStar`. -/
theorem strictAnti_stableEigenvalueTop {df_u₂ : ℝ} (hdf : df_u₂ < 0) :
    StrictAnti (fun cStar ↦ stableEigenvalueTop cStar df_u₂) :=
  ODE.strictAnti_dampedRoot2_of_neg hdf

/-- Unstable eigenvalue `λ_us = (-c₁* + √(c₁*² + 4 l)) / 2` at `(0, 0)` (repaired eq. (17)). -/
def unstableEigenvalueBot (cStar l : ℝ) : ℝ := (-cStar + Real.sqrt (cStar ^ 2 + 4 * l)) / 2

theorem unstableEigenvalueBot_def (cStar l : ℝ) :
    unstableEigenvalueBot cStar l = (-cStar + Real.sqrt (cStar ^ 2 + 4 * l)) / 2 := rfl

@[simp, grind =]
theorem unstableEigenvalueBot_apply (cStar l : ℝ) :
    unstableEigenvalueBot cStar l = (-cStar + Real.sqrt (cStar ^ 2 + 4 * l)) / 2 := rfl

theorem unstableEigenvalueBot_eq_dampedRoot1 (cStar l : ℝ) :
    unstableEigenvalueBot cStar l = ODE.dampedRoot1 cStar (-l) := by
  simp only [unstableEigenvalueBot_apply, ODE.dampedRoot1_apply, mul_neg, sub_neg_eq_add]

/-- When `0 < l`, `unstableEigenvalueBot cStar l > 0`. -/
theorem unstableEigenvalueBot_pos {cStar l : ℝ} (hl : 0 < l) :
    0 < unstableEigenvalueBot cStar l := by
  rw [unstableEigenvalueBot_eq_dampedRoot1]; exact ODE.dampedRoot1_pos_of_neg cStar (by linarith)

/-- When `0 < l`, `unstableEigenvalueBot · l` is strictly antitone in `cStar`. -/
theorem strictAnti_unstableEigenvalueBot {l : ℝ} (hl : 0 < l) :
    StrictAnti (fun cStar ↦ unstableEigenvalueBot cStar l) :=
  (show (fun cStar ↦ unstableEigenvalueBot cStar l) = fun cStar ↦ ODE.dampedRoot1 cStar (-l) from
    funext fun cStar ↦ unstableEigenvalueBot_eq_dampedRoot1 cStar l) ▸
    ODE.strictAnti_dampedRoot1_of_neg (by linarith)

/-- Mechanical energy / Hamiltonian `H(u, s) = s² / 2 + ∫₀ᵘ f(r) dr` (eq. (18)). -/
def windSwitchHamiltonian (f : ℝ → ℝ) (u s : ℝ) : ℝ := s ^ 2 / 2 + ∫ r in (0 : ℝ)..u, f r

theorem windSwitchHamiltonian_def (f : ℝ → ℝ) (u s : ℝ) :
    windSwitchHamiltonian f u s = s ^ 2 / 2 + ∫ r in (0 : ℝ)..u, f r := rfl

@[simp, grind =]
theorem windSwitchHamiltonian_apply (f : ℝ → ℝ) (u s : ℝ) :
    windSwitchHamiltonian f u s = s ^ 2 / 2 + ∫ r in (0 : ℝ)..u, f r := rfl

private lemma hasDerivAt_windSwitchHamiltonian_aux {f : ℝ → ℝ} {cStar z : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu_z : HasDerivAt u (deriv u z) z)
    (hdu_z : HasDerivAt (deriv u) (-cStar * deriv u z - f (u z)) z) :
    HasDerivAt (fun t ↦ windSwitchHamiltonian f (u t) (deriv u t))
      (-cStar * (deriv u z) ^ 2) z :=
  (((hdu_z.pow 2).div_const 2).add
    ((ODE.hasDerivAt_dampedPotential hf (u z)).comp z hu_z)).congr_deriv (by ring)

/-- Energy rate along a wind-switch front for `z < 0`: `d/dz H(u(z), u'(z)) = -(c - α) u'(z)²`
(eq. (19) on `z < 0`). -/
theorem hasDerivAt_windSwitchHamiltonian_left {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) {z : ℝ} (hz : z < 0) :
    HasDerivAt (fun t ↦ windSwitchHamiltonian f (u t) (deriv u t))
      (-(c - α) * (deriv u z) ^ 2) z :=
  hasDerivAt_windSwitchHamiltonian_aux hf (hu.2.2.1 z hz).1 (hu.2.2.1 z hz).2

/-- Energy rate along a wind-switch front for `z > 0`: `d/dz H(u(z), u'(z)) = -(c - β) u'(z)²`
(eq. (19) on `z > 0`). -/
theorem hasDerivAt_windSwitchHamiltonian_right {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ windSwitchHamiltonian f (u t) (deriv u t))
      (-(c - β) * (deriv u z) ^ 2) z :=
  hasDerivAt_windSwitchHamiltonian_aux hf (hu.2.2.2.1 z hz).1 (hu.2.2.2.1 z hz).2

end LinearizationAndHamiltonian

/-! ### 4. Phase-Plane Separatrix Bridge and Shooting Estimates -/

section ShootingBridge

private lemma mem_dom_of_eq_univ {u : ℝ → ℝ} (h : ODE.saddleRisingDomain u = univ) (s : ℝ) :
    s ∈ ODE.saddleRisingDomain u := by rw [h]; trivial

private lemma neBot_nhdsWithin_Ioo_right {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] b).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le

private lemma neBot_nhdsWithin_Ioo_left {a b : ℝ} (hab : a < b) : (𝓝[Ioo a b] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le

private lemma phaseVelocityProfile_zero {g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (_hu : ODE.IsUnstableSaddleBranch g c u) : ODE.phaseVelocityProfile u 0 = 0 := by
  rw [ODE.phaseVelocityProfile_def]; exact dite_eq_right fun ⟨s, hs, hsu⟩ ↦ (hs s le_rfl).1.ne' hsu

private lemma extend_left_to_unstableSaddleBranch {g : ℝ → ℝ} {K : ℝ≥0}
    (hg_cont : Continuous g) (hLip : LipschitzWith K g) (c₁ : ℝ) {v : ℝ → ℝ}
    (hv_diff : Differentiable ℝ v) (hv_c1 : Continuous (deriv v))
    (hv_sol : ODE.IsDampedSecondOrderSolutionOn g c₁ v (Iio 0))
    (hv_pos : ∀ z ≤ (0 : ℝ), 0 < v z ∧ 0 < deriv v z)
    (hv_bot : Tendsto v atBot (𝓝 0)) (hdv_bot : Tendsto (deriv v) atBot (𝓝 0)) :
    let vL : ℝ → ℝ := fun z ↦ (ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) z).1
    ODE.IsUnstableSaddleBranch g c₁ vL ∧ (∀ z ≤ (0 : ℝ), vL z = v z) ∧
      v 0 ∈ vL '' ODE.saddleRisingDomain vL ∧ ODE.phaseVelocityProfile vL (v 0) = deriv v 0 := by
  intro vL; let γ := ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0)
  have hvL_sol := ODE.isDampedSecondOrderSolution_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hdvL := ODE.deriv_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hvL0 : vL 0 = v 0 := by simp [vL]
  let y : ℝ → ℝ × ℝ := fun z ↦ (v z, deriv v z)
  have hdv_Iic : HasDerivWithinAt (deriv v) (-c₁ * deriv v 0 - g (v 0)) (Iic 0) 0 :=
    hasDerivWithinAt_Iic_of_limit hv_c1 (fun z hz ↦ (hv_sol z hz).2)
      (((tendsto_const_nhds (x := -c₁)).mul
        (hv_c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hg_cont.comp hv_diff.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hy_ic : ∀ z ∈ Iic (0 : ℝ),
      HasDerivWithinAt y (ODE.dampedPlanarField g c₁ (y z)) (Iic 0) z := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h ↦ h ▸ (hv_diff 0).hasDerivAt.hasDerivWithinAt.prodMk hdv_Iic)
      (fun hlt ↦ (hv_sol z hlt).1.hasDerivWithinAt.prodMk (hv_sol z hlt).2.hasDerivWithinAt)
  have hy_eq : ∀ z ≤ (0 : ℝ), y z = γ z := fun z hz ↦ by
    have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (ε := 0)
      (right_mem_Icc.mpr hz)
      (fun s hs ↦ ((hy_ic s hs.2).mono (fun _ (hx : _ ∈ Icc z 0) ↦ hx.2)).fun_sub
        (ODE.hasDerivAt_dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) s).hasDerivWithinAt)
      (by simp [y])
      (fun s _ ↦ show ‖ODE.dampedPlanarField g c₁ (y s) - ODE.dampedPlanarField g c₁ (γ s)‖ ≤
          ((max 1 (‖c₁‖₊ + K) : ℝ≥0) : ℝ) * ‖y s - γ s‖ + 0 by
        rw [add_zero]
        simpa [dist_eq_norm] using (ODE.lipschitzWith_dampedPlanarField hLip c₁).dist_le_mul _ _)
      z (left_mem_Icc.mpr hz)).trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) le_rfl)
    simp only [zero_mul] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hvL_eq : ∀ z ≤ (0 : ℝ), vL z = v z := fun z hz ↦ (congrArg Prod.fst (hy_eq z hz)).symm
  have h0_dom : (0 : ℝ) ∈ ODE.saddleRisingDomain vL := fun t ht ↦ by
    rw [hvL_eq t ht, hdvL t, ← (congrArg Prod.snd (hy_eq t ht))]; exact hv_pos t ht
  refine ⟨⟨hvL_sol,
      hv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hvL_eq z hz).symm),
      hdv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by
        rw [hdvL z, ← (congrArg Prod.snd (hy_eq z hz))]),
      0, fun z hz ↦ h0_dom z hz⟩, hvL_eq, ⟨0, h0_dom, hvL0⟩, ?_⟩
  rw [← hvL0, ODE.phaseVelocityProfile_eq_deriv hvL_sol.differentiable h0_dom]; simp [hdvL]

private lemma split_windSwitchFront_saddleBranches {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
    ∃ vL wR : ℝ → ℝ, ODE.IsUnstableSaddleBranch gExt (c - α) vL ∧
      ODE.IsUnstableSaddleBranch (ODE.reflectBistable gExt) (-(c - β)) wR ∧
      (∀ z ≤ (0 : ℝ), u z = u₂ * vL z) ∧ (∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) ∧
      u 0 / u₂ ∈ vL '' ODE.saddleRisingDomain vL ∧
      1 - u 0 / u₂ ∈ wR '' ODE.saddleRisingDomain wR ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = deriv u 0 / u₂ ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = ODE.phaseVelocityProfile wR (1 - u 0 / u₂) := by
  intro gExt; have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
  obtain ⟨K, hLip⟩ := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  obtain ⟨hdiff, hcd, hL, hR, hmem, hdpos, hbot, htop, hdbot, hdtop⟩ := isWindSwitchFront_iff.mp hu
  let v : ℝ → ℝ := fun z ↦ u z / u₂
  have hv_diff : Differentiable ℝ v := fun z ↦ (hdiff z).div_const u₂
  have hdv : deriv v = fun z ↦ deriv u z / u₂ := funext fun z ↦ by dsimp [v]; rw [deriv_div_const]
  have hv_c1 : Continuous (deriv v) := by rw [hdv]; exact hcd.div_const u₂
  have hv_mem : ∀ z : ℝ, v z ∈ Ioo (0 : ℝ) 1 := fun z ↦
    ⟨div_pos (hmem z).1 hu₂, (div_lt_one hu₂).mpr (hmem z).2⟩
  have hv_dpos : ∀ z : ℝ, 0 < deriv v z := fun z ↦ by rw [hdv]; exact div_pos (hdpos z) hu₂
  have hv_sol : ∀ {d : ℝ} {S : Set ℝ}, ODE.IsDampedSecondOrderSolutionOn f d u S →
      ODE.IsDampedSecondOrderSolutionOn gExt d v S := fun hS z hz ↦ by
    obtain ⟨h1, h2⟩ := hS z hz; refine ⟨by rw [hdv]; exact h1.div_const u₂, ?_⟩
    rw [hdv]; refine (h2.div_const u₂).congr_deriv ?_
    have hge := ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨(hv_mem z).1.le, (hv_mem z).2.le⟩
    dsimp [gExt] at hge ⊢; rw [hge]; dsimp [v]; rw [mul_div_cancel₀ _ hu₂.ne']; ring
  obtain ⟨hvL_br, hvL_eq, hvL_mem, hvL_val⟩ := extend_left_to_unstableSaddleBranch
    hgExt.2.2.1.continuous hLip (c - α) hv_diff hv_c1 (hv_sol hL)
    (fun z _ ↦ ⟨(hv_mem z).1, hv_dpos z⟩) (by simpa [v] using hbot.div_const u₂)
    (by rw [hdv]; simpa using hdbot.div_const u₂)
  let w : ℝ → ℝ := ODE.reflectWave v
  have hw_diff : Differentiable ℝ w := fun z ↦
    ((hv_diff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).const_sub 1 |>.differentiableAt
  have hdw : deriv w = fun z ↦ deriv v (-z) := funext fun z ↦ ODE.deriv_reflectWave (hv_diff (-z))
  have hw_solL :
      ODE.IsDampedSecondOrderSolutionOn (ODE.reflectBistable gExt) (-(c - β)) w (Iio 0) :=
    fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hv_sol hR (-z) (neg_pos.mpr hz)
      rw [hdw]; refine ⟨ODE.hasDerivAt_reflectWave h1, ?_⟩
      refine (h2.comp z (hasDerivAt_id z).neg).congr_deriv ?_
      simp only [ODE.reflectBistable_apply, ODE.reflectWave_apply, w, sub_sub_cancel]; ring
  obtain ⟨hwR_br, hwR_eq, hwR_mem, hwR_val⟩ := extend_left_to_unstableSaddleBranch
    (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hgExt).2.2.1.continuous
    (ODE.lipschitzWith_reflectBistable_iff.mpr hLip) (-(c - β)) hw_diff
    (by rw [hdw]; exact hv_c1.comp continuous_neg) hw_solL
    (fun z _ ↦ ⟨sub_pos.mpr (hv_mem (-z)).2, by rw [hdw]; exact hv_dpos (-z)⟩)
    (by simpa [w, ODE.reflectWave_def, div_self hu₂.ne'] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.div_const u₂ |>.comp tendsto_neg_atBot_atTop))
    (by rw [hdw, hdv]; simpa [Function.comp_def] using
      (hdtop.div_const u₂).comp tendsto_neg_atBot_atTop)
  have hw0 : w 0 = 1 - u 0 / u₂ := by simp [w, v, ODE.reflectWave_apply]
  refine ⟨_, _, hvL_br, hwR_br,
    fun z hz ↦ by have h := hvL_eq z hz; dsimp only at h; rw [h]; dsimp [v]; field_simp [hu₂.ne'],
    fun z hz ↦ by
      have h := hwR_eq (-z) (neg_nonpos.mpr hz); dsimp only at h
      have hwz : w (-z) = 1 - u z / u₂ := by simp [w, v, ODE.reflectWave_apply]
      rw [ODE.reflectWave_apply, h, hwz, sub_sub_cancel, mul_div_cancel₀ _ hu₂.ne'],
    hvL_mem, by rwa [← hw0], by simpa [v, hdv] using hvL_val, ?_⟩
  rw [hvL_val, ← hw0, hwR_val, hdw, hdv]; simp

private lemma glue_windSwitchFront_of_phaseVelocity_eq {f : ℝ → ℝ} {u₁ u₂ α β c x₀ : ℝ}
    {vL wR : ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂)
    (hvL : ODE.IsUnstableSaddleBranch (ODE.compactBistableExt (rescaledReaction f u₂)) (c - α) vL)
    (hwR : ODE.IsUnstableSaddleBranch
      (ODE.reflectBistable (ODE.compactBistableExt (rescaledReaction f u₂))) (-(c - β)) wR)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hvL_mem : x₀ ∈ vL '' ODE.saddleRisingDomain vL)
    (hwR_mem : 1 - x₀ ∈ wR '' ODE.saddleRisingDomain wR)
    (heq : ODE.phaseVelocityProfile vL x₀ = ODE.phaseVelocityProfile wR (1 - x₀)) :
    ∃ u : ℝ → ℝ, IsWindSwitchFront f u₂ α β c u ∧ u 0 = u₂ * x₀ := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1; let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
  obtain ⟨s₁, hs₁_dom, hs₁_eq⟩ := hvL_mem; obtain ⟨s₂, hs₂_dom, hs₂_eq⟩ := hwR_mem
  let v₁ : ℝ → ℝ := fun z ↦ vL (z + s₁); let v₂ : ℝ → ℝ := fun z ↦ ODE.reflectWave wR (z - s₂)
  have hwR_ref : ODE.IsDampedSecondOrderSolution gExt (c - β) (ODE.reflectWave wR) := by
    simpa using ODE.isDampedSecondOrderSolution_reflectWave_iff.mpr hwR.sol
  have hv₁_sol := hvL.sol.translate s₁
  have hv₂_sol : ODE.IsDampedSecondOrderSolution gExt (c - β) v₂ := by
    simpa [v₂, sub_eq_add_neg] using hwR_ref.translate (-s₂)
  have hd1 : deriv v₁ = fun z ↦ deriv vL (z + s₁) := funext fun z ↦ by
    simpa [v₁, Function.comp_def] using
      ((hvL.sol.hasDerivAt (z + s₁)).comp z ((hasDerivAt_id z).add_const s₁)).deriv
  have hd2 : deriv v₂ = fun z ↦ deriv wR (-(z - s₂)) := funext fun z ↦ by
    simpa [v₂, Function.comp_def, ODE.deriv_reflectWave (hwR.sol.differentiable _)] using
      ((hwR_ref.hasDerivAt (z - s₂)).comp z ((hasDerivAt_id z).sub_const s₂)).deriv
  have hdv₁0 : deriv v₁ 0 = ODE.phaseVelocityProfile vL x₀ := by
    rw [hd1]; dsimp only
    rw [zero_add, ← hs₁_eq, ODE.phaseVelocityProfile_eq_deriv hvL.sol.differentiable hs₁_dom]
  have hdv₂0 : deriv v₂ 0 = ODE.phaseVelocityProfile vL x₀ := by
    rw [hd2]; dsimp only
    rw [zero_sub, neg_neg, ← ODE.phaseVelocityProfile_eq_deriv hwR.sol.differentiable hs₂_dom,
      hs₂_eq, heq]
  let V : ℝ → ℝ := fun z ↦ if z ≤ 0 then v₁ z else v₂ z
  have hV_Iic : ∀ z ≤ (0 : ℝ), V z = v₁ z := fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hV_Ici : ∀ z ≥ (0 : ℝ), V z = v₂ z := fun z hz ↦ by
    dsimp [V]; by_cases h0 : z ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, le_antisymm h0 hz]
      simp [v₁, v₂, ODE.reflectWave_apply, hs₁_eq, hs₂_eq]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
  have hV_hd : ∀ z : ℝ, HasDerivAt V (if z ≤ 0 then deriv v₁ z else deriv v₂ z) z := fun z ↦ by
    rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · simpa [hneg.le] using (hv₁_sol.hasDerivAt z).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦ hV_Iic t ht.le)
    · simp only [le_rfl, ↓reduceIte]
      have hL := (hv₁_sol.hasDerivAt 0).hasDerivWithinAt.congr
        (fun x (hx : x ∈ Iic 0) ↦ hV_Iic x hx) (hV_Iic 0 le_rfl)
      have hR : HasDerivWithinAt V (deriv v₁ 0) (Ici 0) 0 := hdv₁0 ▸ hdv₂0 ▸
        (hv₂_sol.hasDerivAt 0).hasDerivWithinAt.congr
          (fun x (hx : x ∈ Ici 0) ↦ hV_Ici x hx) (hV_Ici 0 le_rfl)
      simpa [Iic_union_Ici] using hL.union hR
    · simpa [not_le.mpr hpos] using (hv₂_sol.hasDerivAt z).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ hV_Ici t ht.le)
  have hdV : deriv V = fun z ↦ if z ≤ 0 then deriv v₁ z else deriv v₂ z :=
    funext fun z ↦ (hV_hd z).deriv
  have hV_mem : ∀ z : ℝ, V z ∈ Ioo (0 : ℝ) 1 := fun z ↦ by
    rcases le_or_gt z 0 with hle | hgt
    · rw [hV_Iic z hle]
      have hdom := ODE.saddleRisingDomain_lower hs₁_dom (show z + s₁ ≤ s₁ by linarith)
      refine ⟨(hdom _ le_rfl).1, ((eq_or_lt_of_le hle).elim (fun h ↦ by simp [h, hs₁_eq])
        fun hlt ↦ ((ODE.strictMonoOn_saddleRisingDomain hvL.sol.differentiable hdom hs₁_dom
          (by linarith)).trans_eq hs₁_eq).le).trans_lt hx₀.2⟩
    · rw [hV_Ici z hgt.le]; dsimp [v₂, ODE.reflectWave_apply]
      have hdom := ODE.saddleRisingDomain_lower hs₂_dom (show -(z - s₂) ≤ s₂ by linarith)
      have hlt_ref := (ODE.strictMonoOn_saddleRisingDomain hwR.sol.differentiable hdom hs₂_dom
        (by linarith)).trans_eq hs₂_eq
      exact ⟨by linarith [hx₀.1], by linarith [(hdom _ le_rfl).1]⟩
  let u : ℝ → ℝ := fun z ↦ u₂ * V z
  have hdu : deriv u = fun z ↦ u₂ * deriv V z :=
    funext fun z ↦ by dsimp [u]; rw [deriv_const_mul _ ((hV_hd z).differentiableAt)]
  have hdu_Iio : ∀ z < (0 : ℝ), deriv u z = u₂ * deriv v₁ z :=
    fun z hz ↦ by rw [hdu, hdV]; simp [hz.le]
  have hdu_Ioi : ∀ z > (0 : ℝ), deriv u z = u₂ * deriv v₂ z :=
    fun z hz ↦ by rw [hdu, hdV]; simp [not_le.mpr hz]
  have h_ode : ∀ {d : ℝ} {vi : ℝ → ℝ} {S : Set ℝ}, IsOpen S →
      ODE.IsDampedSecondOrderSolution gExt d vi →
      (∀ z ∈ S, V z = vi z) → (∀ z ∈ S, deriv u z = u₂ * deriv vi z) →
      ODE.IsDampedSecondOrderSolutionOn f d u S := fun hS_open hvi hV_eq hdu_eq z hz ↦ by
    have hduz : deriv u z = u₂ * if z ≤ 0 then deriv v₁ z else deriv v₂ z := by rw [hdu, hdV]
    refine ⟨((hV_hd z).const_mul u₂).congr_deriv (by rw [← hduz, hdu_eq z hz]),
      (((hvi.hasDerivAt_deriv z).const_mul u₂).congr_of_eventuallyEq
        (eventually_of_mem (hS_open.mem_nhds hz) fun t ht ↦ hdu_eq t ht)).congr_deriv ?_⟩
    have hge := ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨(hV_mem z).1.le, (hV_mem z).2.le⟩
    dsimp [gExt] at hge ⊢; rw [hV_eq z hz] at hge
    rw [hdu_eq z hz, hge]; dsimp [u]; rw [hV_eq z hz, mul_sub, mul_div_cancel₀ _ hu₂.ne']; ring
  have harg : Tendsto (fun z : ℝ ↦ -(z - s₂)) atTop atBot :=
    (tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := s₂))).congr fun z ↦ by ring
  have hsh : Tendsto (fun z : ℝ ↦ z + s₁) atBot atBot := tendsto_id.atBot_add tendsto_const_nhds
  refine ⟨u, ⟨fun z ↦ ((hV_hd z).differentiableAt.const_mul u₂),
      by rw [hdu, hdV]; exact continuous_const.mul (Continuous.if_le hv₁_sol.continuous_deriv
        hv₂_sol.continuous_deriv continuous_id continuous_const
        fun z hz ↦ by rw [hz, hdv₁0, hdv₂0]),
      h_ode isOpen_Iio hv₁_sol (fun z hz ↦ hV_Iic z hz.le) hdu_Iio,
      h_ode isOpen_Ioi hv₂_sol (fun z hz ↦ hV_Ici z hz.le) hdu_Ioi,
      fun z ↦ ⟨mul_pos hu₂ (hV_mem z).1, mul_lt_of_lt_one_right hu₂ (hV_mem z).2⟩,
      fun z ↦ by
        rw [hdu, hdV]; dsimp only; refine mul_pos hu₂ ?_; by_cases h0 : z ≤ 0
        · simp only [h0, ↓reduceIte]; rw [hd1]
          exact (ODE.saddleRisingDomain_lower hs₁_dom (show z + s₁ ≤ s₁ by linarith) _ le_rfl).2
        · simp only [h0, ↓reduceIte]; rw [hd2]
          exact (ODE.saddleRisingDomain_lower hs₂_dom (show -(z - s₂) ≤ s₂ by linarith) _ le_rfl).2,
      (by simpa using (hvL.tendsto_atBot.comp hsh).const_mul u₂ :
        Tendsto (fun z ↦ u₂ * v₁ z) atBot (𝓝 0)).congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by dsimp [u]; rw [hV_Iic z hz]),
      (by simpa [v₂, ODE.reflectWave_apply, mul_comm] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hwR.tendsto_atBot.comp harg)).const_mul u₂ :
        Tendsto (fun z ↦ u₂ * v₂ z) atTop (𝓝 u₂)).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ by dsimp [u]; rw [hV_Ici z hz]),
      (by simpa [hd1] using (hvL.tendsto_deriv_atBot.comp hsh).const_mul u₂ :
        Tendsto (fun z ↦ u₂ * deriv v₁ z) atBot (𝓝 0)).congr'
        ((eventually_lt_atBot (0 : ℝ)).mono fun z hz ↦ (hdu_Iio z hz).symm),
      (by simpa [hd2] using (hwR.tendsto_deriv_atBot.comp harg).const_mul u₂ :
        Tendsto (fun z ↦ u₂ * deriv v₂ z) atTop (𝓝 0)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ (hdu_Ioi z hz).symm)⟩,
    by simp [u, v₁, hV_Iic 0 le_rfl, hs₁_eq]⟩

private lemma exists_seq_mvt_deriv_zero_atTop_local {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  choose ξ hξ_mem hξ_d using fun n : ℕ ↦
    exists_deriv_eq_slope u (by linarith : (n : ℝ) < (n : ℝ) + 1)
      hu.continuous.continuousOn hu.differentiableOn
  exact ⟨ξ, tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop, by
    simpa using ((hlim.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).sub
      (hlim.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
        dsimp [Function.comp_def]; rw [hξ_d n]; ring⟩

private lemma exists_seq_energy_tendsto_potential {g : ℝ → ℝ} {L : ℝ} {u : ℝ → ℝ}
    (hcont : Continuous g) (hu : Differentiable ℝ u) (htop : Tendsto u atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧
      Tendsto (fun n ↦ ODE.dampedMechanicalEnergy g (u (ξ n)) (deriv u (ξ n)))
        atTop (𝓝 (ODE.dampedPotential g L)) := by
  obtain ⟨ξ, hξ_top, hξ_d⟩ := exists_seq_mvt_deriv_zero_atTop_local hu htop
  exact ⟨ξ, hξ_top, by
    simpa [ODE.dampedMechanicalEnergy_def, Function.comp_def] using ((hξ_d.pow 2).div_const 2).add
      ((ODE.continuous_dampedPotential hcont).continuousAt.tendsto.comp (htop.comp hξ_top))⟩

private lemma exists_lt_of_tendsto_atBot_zero {u : ℝ → ℝ} (hbot : Tendsto u atBot (𝓝 0))
    (hcont : Continuous u) {s₁ y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ u s₁) : ∃ s ≤ s₁, u s = y := by
  obtain ⟨sL, hsL_le, hsL_lt⟩ :=
    ((eventually_le_atBot s₁).and (hbot.eventually (Iio_mem_nhds hy0))).exists
  obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc hsL_le hcont.continuousOn ⟨hsL_lt.le, hy1⟩
  exact ⟨s, hs.2, hsu⟩

private lemma mem_image_Iio_of_lt_sMax {g : ℝ → ℝ} {c sMax y : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsUnstableSaddleBranch g c u) (hIio : Iio sMax ⊆ ODE.saddleRisingDomain u)
    (hy0 : 0 < y) (hy1 : y < u sMax) : y ∈ u '' ODE.saddleRisingDomain u := by
  obtain ⟨s, hs_le, hsu⟩ :=
    exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot hu.sol.continuous hy0 hy1.le
  exact ⟨s, hIio (lt_of_le_of_ne hs_le fun h ↦ by rw [h] at hsu; linarith), hsu⟩

private lemma le_at_sMax_of_lt {g : ℝ → ℝ} {c sMax r : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsUnstableSaddleBranch g c u) (hIio : Iio sMax ⊆ ODE.saddleRisingDomain u)
    (hr : r < sMax) : u r ≤ u sMax :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hu.sol.continuous.continuousAt (x := sMax)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio sMax)))
    (eventually_of_mem (Ioo_mem_nhdsLT hr) fun _ ht ↦
      (ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable (hIio hr) (hIio ht.2) ht.1).le)

private lemma exists_sMax_of_ne_univ {g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsUnstableSaddleBranch g c u) (huniv : ODE.saddleRisingDomain u ≠ univ) :
    let sMax := sSup (ODE.saddleRisingDomain u)
    BddAbove (ODE.saddleRisingDomain u) ∧ Iio sMax ⊆ ODE.saddleRisingDomain u ∧
      sMax ∉ ODE.saddleRisingDomain u ∧ 0 < u sMax ∧ deriv u sMax = 0 ∧ 0 ≤ g (u sMax) := by
  intro sMax
  obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
  have hdom_bdd : BddAbove (ODE.saddleRisingDomain u) := by
    obtain ⟨r, hr⟩ : (ODE.saddleRisingDomain u)ᶜ.Nonempty := nonempty_compl.mpr huniv
    exact ⟨r, fun s hs ↦ not_lt.mp fun hgt ↦ hr (ODE.saddleRisingDomain_lower hs hgt.le)⟩
  have hIio : Iio sMax ⊆ ODE.saddleRisingDomain u := fun t ht ↦ by
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht
    exact ODE.saddleRisingDomain_lower hr htr.le
  have hnot_mem : sMax ∉ ODE.saddleRisingDomain u := fun hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (ODE.isOpen_saddleRisingDomain hu.sol.continuous hu.sol.continuous_deriv) sMax hmem
    linarith [le_csSup hdom_bdd (hball (a := sMax + δ / 2) (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith))]
  have hu_pos : 0 < u sMax :=
    (hIio (sub_one_lt sMax) _ le_rfl).1.trans_le (le_at_sMax_of_lt hu hIio (sub_one_lt sMax))
  have hdu_zero : deriv u sMax = 0 := le_antisymm
    (not_lt.mp fun hpos ↦ hnot_mem fun t ht ↦ (eq_or_lt_of_le ht).elim
      (fun h ↦ h ▸ ⟨hu_pos, hpos⟩) (fun h ↦ hIio h t le_rfl))
    (ge_of_tendsto ((hu.sol.continuous_deriv.continuousAt (x := sMax)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio sMax)))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIio ht t le_rfl).2.le))
  have hf_nn : 0 ≤ g (u sMax) := by
    have hnp : -c * deriv u sMax - g (u sMax) ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp (hu.sol.hasDerivAt_deriv sMax)).mono_left
        (nhdsWithin_mono sMax fun x (hx : x ∈ Iio sMax) ↦ ne_of_lt hx))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, hdu_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hIio ht t le_rfl).2.le (sub_neg.mpr ht).le)
    rw [hdu_zero, mul_zero, zero_sub] at hnp; linarith
  exact ⟨hdom_bdd, hIio, hnot_mem, hu_pos, hdu_zero, hf_nn⟩

private lemma eta_lt_u_sMax {g : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hu : ODE.IsUnstableSaddleBranch g c u) (huniv : ODE.saddleRisingDomain u ≠ univ) :
    η < u (sSup (ODE.saddleRisingDomain u)) := by
  have hcb := ODE.isCompactIntervalBistable_of_isAlleeBistableNonlinearity hg
  obtain ⟨_, _, _, hu_pos, hdu_zero, hf_nn⟩ := exists_sMax_of_ne_univ hu huniv
  set sMax := sSup (ODE.saddleRisingDomain u)
  refine not_le.mp fun hle ↦ (eq_or_lt_of_le hle).elim (fun heq ↦ ?_) fun hlt ↦
    (hcb.neg_of_mem_Ioo_left ⟨hu_pos, hlt⟩).not_ge hf_nn
  have hueq := ODE.eq_of_isDampedSecondOrderSolution hLip hu.sol
    (ODE.isDampedSecondOrderSolution_const c hcb.eta_eq_zero) (s₀ := sMax) heq (by simp [hdu_zero])
  linarith [hcb.eta_pos, tendsto_nhds_unique hu.tendsto_atBot
    (by rw [hueq]; exact tendsto_const_nhds : Tendsto u atBot (𝓝 η))]

private lemma eta_mem_image_of_ne_univ {g : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hu : ODE.IsUnstableSaddleBranch g c u) (huniv : ODE.saddleRisingDomain u ≠ univ) :
    η ∈ u '' ODE.saddleRisingDomain u :=
  mem_image_Iio_of_lt_sMax hu (exists_sMax_of_ne_univ hu huniv).2.1
    (ODE.isAlleeBistableNonlinearity_iff.mp hg).1 (eta_lt_u_sMax hg hLip hu huniv)

private lemma tendsto_deriv_atTop_zero_of_tendsto {g : ℝ → ℝ} {c L : ℝ} {u : ℝ → ℝ}
    (hcont : Continuous g) (hu : ODE.IsUnstableSaddleBranch g c u)
    (huniv : ODE.saddleRisingDomain u = univ) (htop : Tendsto u atTop (𝓝 L)) :
    Tendsto (deriv u) atTop (𝓝 0) := by
  rcases le_or_gt 0 c with hc | hc
  · obtain ⟨ξ, hξ_top, hE_lim⟩ :=
      exists_seq_energy_tendsto_potential hcont hu.sol.differentiable htop
    have hant := ODE.antitone_dampedMechanicalEnergy hcont hc hu.sol
    have hge : ∀ s, ODE.dampedPotential g L ≤ ODE.dampedMechanicalEnergy g (u s) (deriv u s) :=
      fun s ↦ le_of_tendsto hE_lim ((hξ_top.eventually (Ici_mem_atTop s)).mono fun n hn ↦ hant hn)
    have ht := tendsto_atTop_ciInf hant ⟨ODE.dampedPotential g L, by rintro _ ⟨s, rfl⟩; exact hge s⟩
    have hE_top : Tendsto (fun s ↦ ODE.dampedMechanicalEnergy g (u s) (deriv u s))
        atTop (𝓝 (ODE.dampedPotential g L)) := by
      rwa [tendsto_nhds_unique (ht.comp hξ_top) hE_lim] at ht
    have hsq : Tendsto (fun s ↦ (deriv u s) ^ 2 / 2) atTop (𝓝 0) := by
      simpa [ODE.dampedMechanicalEnergy_def, Function.comp_def] using
        hE_top.sub ((ODE.continuous_dampedPotential hcont).continuousAt.tendsto.comp htop)
    exact Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hsq (ε ^ 2 / 2)
      (by positivity)).mono fun s hs ↦ by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hs
        rw [dist_zero_right, Real.norm_eq_abs]
        nlinarith [sq_abs (deriv u s), abs_nonneg (deriv u s)]
  · rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := |g L| + 1; have hM : 0 < M := by positivity
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
      ((hcont.continuousAt.tendsto.comp htop).eventually (Metric.ball_mem_nhds (g L) one_pos))
    let δ : ℝ := min (ε / 2) (2 * M); have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
    let ηStep : ℝ := δ / (2 * M); have hηStep : 0 < ηStep := by positivity
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp
      (htop.eventually (Metric.ball_mem_nhds L (by positivity : 0 < δ * ηStep / 4)))
    refine eventually_atTop.mpr ⟨max s₀ s₁, fun t ht ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (mem_dom_of_eq_univ huniv t t le_rfl).2]
    by_contra hge
    have hdu_low : ∀ r ∈ Icc t (t + ηStep), δ / 2 ≤ deriv u r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · linarith [not_lt.mp hge, min_le_left (ε / 2) (2 * M)]
      · obtain ⟨ξ', hξ', hsl⟩ := exists_deriv_eq_slope (deriv u) hgt
          hu.sol.continuous_deriv.continuousOn hu.sol.differentiable_deriv.differentiableOn
        have hdd_low : -M ≤ deriv (deriv u) ξ' := by
          rw [hu.sol.deriv_deriv_eq ξ']
          have h1 := hs₀ ξ' ((le_max_left s₀ s₁).trans (ht.trans hξ'.1.le))
          rw [Function.comp_def, Real.dist_eq, abs_lt] at h1
          have h2 : 0 ≤ -c * deriv u ξ' :=
            mul_nonneg (by linarith) (mem_dom_of_eq_univ huniv ξ' ξ' le_rfl).2.le
          have h3 : -M ≤ -g L - 1 := by dsimp [M]; rw [neg_add']; linarith [le_abs_self (g L)]
          linarith
        have hprod := (le_div_iff₀ (sub_pos.mpr hgt)).mp (hdd_low.trans_eq hsl)
        have hM_prod : -M * ηStep = -(δ / 2) := by dsimp [ηStep]; field_simp [hM.ne']
        nlinarith [not_lt.mp hge, min_le_left (ε / 2) (2 * M), hr.2]
    obtain ⟨ξ'', hξ'', hsl'⟩ := exists_deriv_eq_slope u (lt_add_of_pos_right t hηStep)
      hu.sol.continuous.continuousOn hu.sol.differentiable.differentiableOn
    have hu_inc := (le_div_iff₀ (sub_pos.mpr (lt_add_of_pos_right t hηStep))).mp
      ((hdu_low ξ'' ⟨hξ''.1.le, hξ''.2.le⟩).trans_eq hsl')
    have hb1 := hs₁ t ((le_max_right s₀ s₁).trans ht)
    have hb2 := hs₁ (t + ηStep)
      ((le_max_right s₀ s₁).trans (ht.trans (le_add_of_nonneg_right hηStep.le)))
    rw [Real.dist_eq, abs_lt] at hb1 hb2; linarith

private lemma tendsto_atTop_iSup_of_saddleRisingDomain_eq_univ {g : ℝ → ℝ} {c B : ℝ}
    {u : ℝ → ℝ} (hu : ODE.IsUnstableSaddleBranch g c u)
    (huniv : ODE.saddleRisingDomain u = univ) (hub : ∀ s, u s ≤ B) :
    StrictMono u ∧ BddAbove (range u) ∧
      Tendsto u atTop (𝓝 (⨆ s, u s)) ∧ ⨆ s, u s ∈ Ioc 0 B := by
  have hmono : StrictMono u := by
    have := ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable
    rwa [huniv, strictMonoOn_univ] at this
  have hbdd : BddAbove (range u) := ⟨B, by rintro _ ⟨s, rfl⟩; exact hub s⟩
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono.monotone hbdd,
    (mem_dom_of_eq_univ huniv 0 0 le_rfl).1.trans_le (le_ciSup hbdd 0), ciSup_le hub⟩

private lemma mem_image_eta_of_nonpos {g : ℝ → ℝ} {η c : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hc : c ≤ 0) (hu : ODE.IsUnstableSaddleBranch g c u) :
    η ∈ u '' ODE.saddleRisingDomain u := by
  by_cases huniv : ODE.saddleRisingDomain u = univ
  · have hcb := ODE.isCompactIntervalBistable_of_isAlleeBistableNonlinearity hg
    have hcont : Continuous g := (ODE.isAlleeBistableNonlinearity_iff.mp hg).2.2.1.continuous
    have hE_lim0 : Tendsto (fun t ↦ ODE.dampedMechanicalEnergy g (u t) (deriv u t))
        atBot (𝓝 0) := by
      simpa [ODE.dampedMechanicalEnergy_def, ODE.dampedPotential_zero, Function.comp_def] using
        ((hu.tendsto_deriv_atBot.pow 2).div_const 2).add
          (((ODE.continuous_dampedPotential hcont).continuousAt (x := 0)).tendsto.comp
            hu.tendsto_atBot)
    have hE_nn : ∀ s, 0 ≤ ODE.dampedMechanicalEnergy g (u s) (deriv u s) := fun s ↦
      le_of_tendsto hE_lim0 ((eventually_le_atBot s).mono fun t ht ↦ by
        have := ODE.dampedMechanicalEnergy_sub_eq hcont hu.sol t s
        have : 0 ≤ ∫ r in t..s, (deriv u r) ^ 2 :=
          intervalIntegral.integral_nonneg ht fun r _ ↦ sq_nonneg (deriv u r)
        nlinarith)
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, η ≤ u s₁ := by
      by_contra hno; push Not at hno
      obtain ⟨_, _, htop, hL_mem⟩ :=
        tendsto_atTop_iSup_of_saddleRisingDomain_eq_univ hu huniv fun s ↦ (hno s).le
      obtain ⟨ξ, _, hE_lim⟩ :=
        exists_seq_energy_tendsto_potential hcont hu.sol.differentiable htop
      linarith [ge_of_tendsto hE_lim (.of_forall fun n ↦ hE_nn (ξ n)),
        ODE.dampedPotential_lt_zero hcb hL_mem]
    obtain ⟨s, _, hsu⟩ := exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot hu.sol.continuous
      hcb.eta_pos hs₁
    exact ⟨s, mem_dom_of_eq_univ huniv s, hsu⟩
  · exact eta_mem_image_of_ne_univ hg hLip hu huniv

private lemma Ioc_one_subset_image_of_damping_lt_speed {g : ℝ → ℝ} {η c cHat : ℝ} {K : ℝ≥0}
    {U u : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hc : c < cHat)
    (hu : ODE.IsUnstableSaddleBranch g c u) :
    Ioc (0 : ℝ) 1 ⊆ u '' ODE.saddleRisingDomain u := by
  obtain ⟨hη0, hη1, hcd, hg0, _, _, _, _, hg_pos, _, hd0, _, _⟩ :=
    ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hU_im := hU.image_saddleRisingDomain_eq_Ioo
  let p := ODE.phaseVelocityProfile u
  let pHat := ODE.phaseVelocityProfile U
  have hgap : ∀ {x₀ : ℝ}, x₀ ∈ u '' ODE.saddleRisingDomain u → x₀ < 1 →
      ∀ x ∈ Ioc (0 : ℝ) x₀, pHat x < p x := fun {x₀} hx₀ hx1 ↦
    ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hc hu hU.isUnstableSaddleBranch hx₀
      (by rw [hU_im]; exact ⟨by obtain ⟨s, hs, rfl⟩ := hx₀; exact (hs s le_rfl).1, hx1⟩)
  have h1_mem : (1 : ℝ) ∈ u '' ODE.saddleRisingDomain u := by
    by_contra h1_not
    have hlt_one : ∀ x ∈ u '' ODE.saddleRisingDomain u, x < 1 := by
      rintro x ⟨s, hs, rfl⟩; by_contra hge
      obtain ⟨t, ht_le, htu⟩ := exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot
        hu.sol.continuous zero_lt_one (not_lt.mp hge)
      exact h1_not ⟨t, ODE.saddleRisingDomain_lower hs ht_le, htu⟩
    have h_eta : η ∈ u '' ODE.saddleRisingDomain u := by
      by_cases huniv : ODE.saddleRisingDomain u = univ
      · by_contra heta_not
        have hlt_eta : ∀ s, u s < η := fun s ↦ by
          by_contra hge
          obtain ⟨t, _, htu⟩ := exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot
            hu.sol.continuous hη0 (not_lt.mp hge)
          exact heta_not ⟨t, mem_dom_of_eq_univ huniv t, htu⟩
        obtain ⟨_, _, htop, hL_mem⟩ :=
          tendsto_atTop_iSup_of_saddleRisingDomain_eq_univ hu huniv fun s ↦ (hlt_eta s).le
        obtain ⟨ξ, hξ_top, hξ_d⟩ := exists_seq_mvt_deriv_zero_atTop_local hu.sol.differentiable htop
        have hL_in : (⨆ s, u s) ∈ Ioo 0 1 := ⟨hL_mem.1, hL_mem.2.trans_lt hη1⟩
        have hpHat_lim := (ODE.hasDerivAt_phaseVelocityProfile hU.sol
          (hU_im.symm ▸ hL_in)).continuousAt.tendsto.comp (htop.comp hξ_top)
        have hge_ev : ∀ᶠ n in atTop, pHat (u (ξ n)) ≤ deriv u (ξ n) := by
          filter_upwards [(htop.comp hξ_top).eventually (Ioi_mem_nhds (half_lt_self hL_mem.1))]
            with n _
          have hn_dom := mem_dom_of_eq_univ huniv (ξ n)
          rw [← ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable hn_dom]
          exact (hgap ⟨ξ n, hn_dom, rfl⟩ ((hlt_eta (ξ n)).trans hη1) (u (ξ n))
            ⟨(hn_dom _ le_rfl).1, le_rfl⟩).le
        linarith [le_of_tendsto_of_tendsto hpHat_lim hξ_d hge_ev,
          ODE.phaseVelocityProfile_pos hU.sol.differentiable (hU_im.symm ▸ hL_in)]
      · exact eta_mem_image_of_ne_univ hg hLip hu huniv
    let δ₀ : ℝ := p η - pHat η
    have hδ₀ : 0 < δ₀ := sub_pos.mpr (hgap h_eta hη1 η ⟨hη0, le_rfl⟩)
    have hlower : ∀ {x₀ : ℝ}, x₀ ∈ u '' ODE.saddleRisingDomain u → η ≤ x₀ → x₀ < 1 →
        δ₀ ≤ p x₀ - pHat x₀ := fun {x₀} hx₀ hη_le hx1 ↦ by
      have hsub := ODE.Ioc_subset_image_saddleRisingDomain hu hx₀
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc η x₀)
        (fun x hx ↦ ((ODE.hasDerivAt_phaseVelocityProfile hu.sol
            (hsub ⟨hη0.trans_le hx.1, hx.2⟩)).continuousAt.sub
          (ODE.hasDerivAt_phaseVelocityProfile hU.sol
            (by rw [hU_im]; exact ⟨hη0.trans_le hx.1, hx.2.trans_lt hx1⟩)).continuousAt
          ).continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact ((ODE.hasDerivAt_phaseVelocityProfile hu.sol (hsub ⟨hη0.trans hx.1, hx.2.le⟩)).sub
            (ODE.hasDerivAt_phaseVelocityProfile hU.sol
              (by rw [hU_im]; exact ⟨hη0.trans hx.1, hx.2.trans hx1⟩))).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          have hp1 := ODE.phaseVelocityProfile_pos hu.sol.differentiable
            (hsub ⟨hη0.trans hx.1, hx.2.le⟩)
          have hp2 := ODE.phaseVelocityProfile_pos hU.sol.differentiable
            (by rw [hU_im]; exact ⟨hη0.trans hx.1, hx.2.trans hx1⟩)
          have hfrac : 0 ≤ g x * (p x - pHat x) / (p x * pHat x) :=
            div_nonneg (mul_nonneg (hg_pos x ⟨hx.1, hx.2.trans hx1⟩).le
              (sub_pos.mpr (hgap hx₀ hx1 x ⟨hη0.trans hx.1, hx.2.le⟩)).le) (mul_pos hp1 hp2).le
          have hrew : (-c - g x / p x) - (-cHat - g x / pHat x) =
              (cHat - c) + g x * (p x - pHat x) / (p x * pHat x) := by
            dsimp [p, pHat] at hp1 hp2 ⊢; field_simp [hp1.ne', hp2.ne']; ring
          dsimp [p, pHat] at hrew hfrac ⊢; linarith)
        (left_mem_Icc.mpr hη_le) (right_mem_Icc.mpr hη_le) hη_le
    by_cases huniv : ODE.saddleRisingDomain u = univ
    · obtain ⟨hmono, hbdd, htop, _⟩ := tendsto_atTop_iSup_of_saddleRisingDomain_eq_univ
        hu huniv fun s ↦ (hlt_one (u s) ⟨s, mem_dom_of_eq_univ huniv s, rfl⟩).le
      obtain ⟨s_η, _, hu_η⟩ := h_eta
      have hL_gt : η < ⨆ s, u s := by
        rw [← hu_η]; exact (hmono (lt_add_one s_η)).trans_le (le_ciSup hbdd _)
      obtain ⟨ξ, hξ_top, hξ_d⟩ := exists_seq_mvt_deriv_zero_atTop_local hu.sol.differentiable htop
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((htop.comp hξ_top).eventually (Ioi_mem_nhds hL_gt))
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_d.eventually (Iio_mem_nhds hδ₀))
      let k := max N M; have hk_dom := mem_dom_of_eq_univ huniv (ξ k)
      have hk_gt : η < u (ξ k) := hN k (le_max_left N M)
      have hk_lt1 : u (ξ k) < 1 := hlt_one _ ⟨ξ k, hk_dom, rfl⟩
      have hMk := hM k (le_max_right N M)
      rw [← ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable hk_dom] at hMk
      linarith [hlower ⟨ξ k, hk_dom, rfl⟩ hk_gt.le hk_lt1, ODE.phaseVelocityProfile_pos
        hU.sol.differentiable (by rw [hU_im]; exact ⟨hη0.trans hk_gt, hk_lt1⟩)]
    · obtain ⟨hdom_bdd, hIio, hnot_mem, _, hdu_zero, _⟩ := exists_sMax_of_ne_univ hu huniv
      set sMax := sSup (ODE.saddleRisingDomain u)
      have hu_gt_one : 1 < u sMax := by
        by_contra hle; obtain ⟨s_η, hs_η, hu_η⟩ := h_eta
        have hlim_d : Tendsto (deriv u) (𝓝[<] sMax) (𝓝 0) :=
          hdu_zero ▸ hu.sol.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        obtain ⟨t, ht_d, ht_mem⟩ := ((hlim_d.eventually (Iio_mem_nhds hδ₀)).and
          (Ioo_mem_nhdsLT (lt_of_le_of_ne (le_csSup hdom_bdd hs_η) fun h ↦
            hnot_mem (h ▸ hs_η)))).exists
        have ht_dom := hIio ht_mem.2
        have ht_gt_η : η < u t := hu_η ▸
          ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable hs_η ht_dom ht_mem.1
        have ht_lt1 : u t < 1 := hlt_one _ ⟨t, ht_dom, rfl⟩
        rw [← ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable ht_dom] at ht_d
        linarith [hlower ⟨t, ht_dom, rfl⟩ ht_gt_η.le ht_lt1, ODE.phaseVelocityProfile_pos
          hU.sol.differentiable (by rw [hU_im]; exact ⟨hη0.trans ht_gt_η, ht_lt1⟩)]
      exact h1_not (mem_image_Iio_of_lt_sMax hu hIio zero_lt_one hu_gt_one)
  exact ODE.Ioc_subset_image_saddleRisingDomain hu h1_mem

private lemma one_notMem_image_of_speed_lt_damping {g : ℝ → ℝ} {η cHat c : ℝ}
    {U u : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hc : cHat < c)
    (hu : ODE.IsUnstableSaddleBranch g c u) : (1 : ℝ) ∉ u '' ODE.saddleRisingDomain u := by
  intro h1
  obtain ⟨_, _, hcd, hg0, _, _, _, _, _, _, hd0, _, _⟩ := ODE.isAlleeBistableNonlinearity_iff.mp hg
  have hp1_pos := ODE.phaseVelocityProfile_pos hu.sol.differentiable h1
  have hp1_cont := (ODE.hasDerivAt_phaseVelocityProfile hu.sol h1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  have hU_im := hU.image_saddleRisingDomain_eq_Ioo
  have hpHat_lim : Tendsto (ODE.phaseVelocityProfile U) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (hU.tendsto_deriv_atTop.eventually (Metric.ball_mem_nhds 0 hε))
    filter_upwards [Ioo_mem_nhdsLT (hU.mem_Ioo S).2] with x hx
    obtain ⟨s, hs_dom, hsu⟩ : x ∈ U '' ODE.saddleRisingDomain U := by
      rw [hU_im]; exact ⟨(hU.mem_Ioo S).1.trans hx.1, hx.2⟩
    rw [← hsu, ODE.phaseVelocityProfile_eq_deriv hU.sol.differentiable hs_dom]
    exact hS s (hU.strictMono.lt_iff_lt.mp (by rw [hsu]; exact hx.1)).le
  have hlt_ev : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      ODE.phaseVelocityProfile u x < ODE.phaseVelocityProfile U x := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact ODE.phaseVelocity_lt_of_damping_lt hcd hg0 hd0 hc hU.isUnstableSaddleBranch hu
      (by rw [hU_im]; exact hx) (ODE.Ioc_subset_image_saddleRisingDomain hu h1 ⟨hx.1, hx.2.le⟩) x
      ⟨hx.1, le_rfl⟩
  linarith [le_of_tendsto_of_tendsto hp1_cont hpHat_lim (hlt_ev.mono fun _ h ↦ h.le)]

private lemma not_tendsto_interior_pos_of_damped {g : ℝ → ℝ} {c L : ℝ} {u : ℝ → ℝ}
    (hg_cont : Continuous g) (hgL : 0 < g L) (hu : ODE.IsUnstableSaddleBranch g c u)
    (huniv : ODE.saddleRisingDomain u = univ) (htop : Tendsto u atTop (𝓝 L)) : False := by
  obtain ⟨ξ, hξ_top, hξ_d⟩ := exists_seq_mvt_deriv_zero_atTop_local hu.sol.differentiable htop
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
    ((hg_cont.continuousAt.tendsto.comp htop).eventually (Ioi_mem_nhds (half_lt_self hgL)))
  let δ : ℝ := g L / (4 * (|c| + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hξ_top.eventually (Ici_mem_atTop s₀)).and (hξ_d.eventually (Iio_mem_nhds hδ)))
  let t₀ := ξ N
  have hmul_bd : |c| * δ ≤ g L / 4 := by
    dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  have hdu_lt : ∀ t ≥ t₀, deriv u t < δ := fun t ht ↦ by
    by_contra hge
    let B : Set ℝ := {r | t₀ ≤ r ∧ δ ≤ deriv u r}
    have hB_bdd : BddBelow B := ⟨t₀, fun _ hr ↦ hr.1⟩
    let tStar := sInf B
    have htStar_mem : tStar ∈ B :=
      (isClosed_Ici.inter (isClosed_le continuous_const hu.sol.continuous_deriv)).csInf_mem
        ⟨t, ht, not_lt.mp hge⟩ hB_bdd
    have htStar_gt : t₀ < tStar := lt_of_le_of_ne htStar_mem.1 fun heq ↦
      not_le_of_gt (hN N le_rfl).2
        (by have h1 : δ ≤ deriv u tStar := htStar_mem.2; rwa [← heq] at h1)
    have hlt_left : ∀ r ∈ Ioo t₀ tStar, deriv u r < δ := fun r hr ↦ not_le.mp fun hle ↦
      (csInf_le hB_bdd ⟨hr.1.le, hle⟩).not_gt hr.2
    have hne := neBot_nhdsWithin_Ioo_right htStar_gt
    have hdu_eq : deriv u tStar = δ := le_antisymm
      (le_of_tendsto (hu.sol.continuous_deriv.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo t₀ tStar)))
        (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hlt_left r hr).le))
      htStar_mem.2
    have hdd_nn : 0 ≤ -c * deriv u tStar - g (u tStar) :=
      ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hu.sol.hasDerivAt_deriv tStar)).mono_left
        (nhdsWithin_mono tStar fun x (hx : x ∈ Ioo t₀ tStar) ↦ ne_of_lt hx.2))
        (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
          rw [slope_def_field, hdu_eq, ← neg_div_neg_eq]
          exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (hlt_left r hr).le))
            (neg_nonneg.mpr (sub_nonpos.mpr hr.2.le)))
    rw [hdu_eq] at hdd_nn
    have hg_t := hs₀ tStar ((hN N le_rfl).1.trans htStar_mem.1); rw [Function.comp_def] at hg_t
    have hc_bd : -c * δ ≤ |c| * δ := by
      simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_abs c) hδ.le
    linarith
  let T : ℝ := t₀ + 4 * δ / g L + 1
  have hT_gt : t₀ < T := by dsimp [T]; linarith [div_pos (by positivity : 0 < 4 * δ) hgL]
  obtain ⟨ξ', hξ'_mem, hslope⟩ := exists_deriv_eq_slope (deriv u) hT_gt
    hu.sol.continuous_deriv.continuousOn hu.sol.differentiable_deriv.differentiableOn
  have hdd_le : deriv (deriv u) ξ' ≤ -g L / 4 := by
    rw [hu.sol.deriv_deriv_eq ξ']
    have hg' := hs₀ ξ' ((hN N le_rfl).1.trans hξ'_mem.1.le); rw [Function.comp_def] at hg'
    have hc_bd : -c * deriv u ξ' ≤ |c| * δ := by
      calc -c * deriv u ξ' ≤ |c| * |deriv u ξ'| := by
            rw [← abs_neg]; simpa [abs_mul] using le_abs_self (-c * deriv u ξ')
        _ = |c| * deriv u ξ' := by
            rw [abs_of_pos (mem_dom_of_eq_univ huniv ξ' ξ' le_rfl).2]
        _ ≤ |c| * δ := mul_le_mul_of_nonneg_left (hdu_lt ξ' hξ'_mem.1.le).le (abs_nonneg c)
    linarith
  rw [hslope] at hdd_le
  have hprod := (div_le_iff₀ (sub_pos.mpr hT_gt)).mp hdd_le
  have hT_sub : (-g L / 4) * (T - t₀) = -δ - g L / 4 := by dsimp [T]; field_simp [hgL.ne']; ring
  linarith [(hN N le_rfl).2, (mem_dom_of_eq_univ huniv T T le_rfl).2]

private lemma exists_upper_root_of_speed_lt_damping {g : ℝ → ℝ} {η cHat c : ℝ} {K : ℝ≥0}
    {U u : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hc : cHat < c)
    (hu : ODE.IsUnstableSaddleBranch g c u) :
    ∃ xMax ∈ Icc η 1, xMax < 1 ∧ Ioo (0 : ℝ) xMax ⊆ u '' ODE.saddleRisingDomain u ∧
      Tendsto (ODE.phaseVelocityProfile u) (𝓝[<] xMax) (𝓝 0) := by
  obtain ⟨hη0, hη1, hcd, _, _, hg1, _, _, hg_pos, _, _, _, _⟩ :=
    ODE.isAlleeBistableNonlinearity_iff.mp hg
  have h1_not := one_notMem_image_of_speed_lt_damping hg hU hc hu
  by_cases huniv : ODE.saddleRisingDomain u = univ
  · have hlt1 : ∀ s, u s < 1 := fun s ↦ by
      by_contra hge
      obtain ⟨t, _, htu⟩ := exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot hu.sol.continuous
        zero_lt_one (not_lt.mp hge)
      exact h1_not ⟨t, mem_dom_of_eq_univ huniv t, htu⟩
    obtain ⟨hmono, hbdd, htop, hL_mem⟩ :=
      tendsto_atTop_iSup_of_saddleRisingDomain_eq_univ hu huniv fun s ↦ (hlt1 s).le
    set L := ⨆ s, u s
    have htop' : Tendsto u atTop (𝓝 L) := htop
    have hL_ge : η ≤ L := not_lt.mp fun hlt ↦ by
      obtain ⟨s, _, hsu⟩ := ODE.Ioo_subset_image_saddleRisingDomain_of_allee hg hLip hu
        ⟨hL_mem.1, hlt⟩
      linarith [hmono (lt_add_one s), le_ciSup hbdd (s + 1)]
    have hL_lt1 : L < 1 := lt_of_le_of_ne (ciSup_le fun s ↦ (hlt1 s).le) fun hL_eq ↦ by
      have htop1 : Tendsto u atTop (𝓝 1) := by rwa [hL_eq] at htop'
      have hwave : ODE.IsBistableTravelingWave g c u :=
        ⟨⟨hu.sol, fun s ↦ ⟨(mem_dom_of_eq_univ huniv s s le_rfl).1, hlt1 s⟩,
            hu.tendsto_atBot, htop1⟩, fun s ↦ (mem_dom_of_eq_univ huniv s s le_rfl).2,
          hu.tendsto_deriv_atBot, tendsto_deriv_atTop_zero_of_tendsto hcd.continuous hu huniv htop1⟩
      have hcb := ODE.isCompactIntervalBistable_of_isAlleeBistableNonlinearity hg
      linarith [ODE.eq_bistableWaveSpeed_of_isBistableTravelingWave hcb hwave,
        ODE.eq_bistableWaveSpeed_of_isBistableTravelingWave hcb hU]
    have hL_eq_η : L = η := le_antisymm (not_lt.mp fun hgt ↦
      not_tendsto_interior_pos_of_damped hcd.continuous (hg_pos L ⟨hgt, hL_lt1⟩) hu huniv htop')
      hL_ge
    rw [hL_eq_η] at htop'
    have hd_top := tendsto_deriv_atTop_zero_of_tendsto hcd.continuous hu huniv htop'
    refine ⟨η, ⟨le_rfl, hη1.le⟩, hη1, ODE.Ioo_subset_image_saddleRisingDomain_of_allee hg hLip hu,
      ?_⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hd_top.eventually (Metric.ball_mem_nhds 0 hε))
    have huS_lt : u S < η := hL_eq_η ▸ (hmono (lt_add_one S)).trans_le (le_ciSup hbdd _)
    filter_upwards [Ioo_mem_nhdsLT huS_lt] with x hx
    obtain ⟨s, hs_dom, hsu⟩ := ODE.Ioo_subset_image_saddleRisingDomain_of_allee hg hLip hu
      ⟨(mem_dom_of_eq_univ huniv S S le_rfl).1.trans hx.1, hx.2⟩
    rw [← hsu, ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable hs_dom]
    exact hS s (hmono.lt_iff_lt.mp (by rw [hsu]; exact hx.1)).le
  · obtain ⟨_, hIio, _, _, hdu_zero, _⟩ := exists_sMax_of_ne_univ hu huniv
    set sMax := sSup (ODE.saddleRisingDomain u)
    have hu_gt_η := eta_lt_u_sMax hg hLip hu huniv
    have hu_lt1 : u sMax < 1 := lt_of_le_of_ne (not_lt.mp fun hgt ↦
      h1_not (mem_image_Iio_of_lt_sMax hu hIio zero_lt_one hgt))
      fun heq ↦ by
        have hueq := ODE.eq_of_isDampedSecondOrderSolution hLip hu.sol
          (ODE.isDampedSecondOrderSolution_const c hg1) (s₀ := sMax) heq (by simp [hdu_zero])
        linarith [tendsto_nhds_unique hu.tendsto_atBot
          (by rw [hueq]; exact tendsto_const_nhds : Tendsto u atBot (𝓝 1))]
    refine ⟨u sMax, ⟨hu_gt_η.le, hu_lt1.le⟩, hu_lt1,
      fun x hx ↦ mem_image_Iio_of_lt_sMax hu hIio hx.1 hx.2, ?_⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hdu_zero ▸ hu.sol.continuous_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (deriv u) (𝓝[<] sMax) (𝓝 0)) ε hε
    let s₁ := sMax - min (1 / 2) (δ / 2)
    have hs₁_lt : s₁ < sMax := by
      dsimp [s₁]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)]
    have hu_s₁_lt : u s₁ < u sMax :=
      lt_of_le_of_ne (le_at_sMax_of_lt hu hIio hs₁_lt) fun heq ↦ by
        obtain ⟨r, hr⟩ := exists_between hs₁_lt
        linarith [ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable
          (hIio hs₁_lt) (hIio hr.2) hr.1, le_at_sMax_of_lt hu hIio hr.2]
    filter_upwards [Ioo_mem_nhdsLT hu_s₁_lt] with x hx
    obtain ⟨s, hs_le, hsu⟩ := exists_lt_of_tendsto_atBot_zero hu.tendsto_atBot hu.sol.continuous
      ((hIio hs₁_lt s₁ le_rfl).1.trans hx.1) hx.2.le
    have hs_lt_sMax : s < sMax := lt_of_le_of_ne hs_le fun h ↦ by rw [h] at hsu; linarith [hx.2]
    have hs_dom := hIio hs_lt_sMax
    have hs_ge : s₁ ≤ s := not_lt.mp fun hlt ↦
      (ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable hs_dom (hIio hs₁_lt) hlt).not_ge
        (hsu.symm ▸ hx.1.le)
    rw [← hsu, ODE.phaseVelocityProfile_eq_deriv hu.sol.differentiable hs_dom]
    refine hδ_d hs_lt_sMax ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_sMax)]
    have : sMax - s₁ ≤ δ / 2 := by dsimp [s₁]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    linarith

private lemma exists_first_nonpos_deriv_nonpos {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Icc a b)) (ha : 0 < h a) (hb : h b ≤ 0) :
    ∃ yStar ∈ Ioc a b, h yStar = 0 ∧ ∀ d : ℝ, HasDerivAt h d yStar → d ≤ 0 := by
  let S : Set ℝ := {y ∈ Icc a b | h y ≤ 0}; have hS_bdd : BddBelow S := ⟨a, fun _ hy ↦ hy.1.1⟩
  let yStar := sInf S
  have hS_eq : S = Subtype.val '' {y : Icc a b | h y ≤ 0} := by ext y; simp [S]; tauto
  have hyStar_mem : yStar ∈ S := by
    have hm := (isClosed_Icc.isClosedMap_subtype_val _
      (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hcont) continuous_const)).csInf_mem
      ⟨b, ⟨b, right_mem_Icc.mpr hab.le⟩, hb, rfl⟩ (hS_eq ▸ hS_bdd)
    dsimp [yStar]; rwa [hS_eq]
  have hyStar_gt : a < yStar :=
    lt_of_le_of_ne hyStar_mem.1.1 fun heq ↦ not_le_of_gt ha (heq ▸ hyStar_mem.2)
  have hpos_left : ∀ y ∈ Ioo a yStar, 0 < h y := fun y hy ↦ not_le.mp fun hle ↦
    (csInf_le hS_bdd ⟨⟨hy.1.le, hy.2.le.trans hyStar_mem.1.2⟩, hle⟩).not_gt hy.2
  have hne := neBot_nhdsWithin_Ioo_right hyStar_gt
  have hh_zero : h yStar = 0 := le_antisymm hyStar_mem.2
    (ge_of_tendsto ((hcont yStar hyStar_mem.1).tendsto.mono_left
      (nhdsWithin_mono yStar ((Ioo_subset_Ioo_right hyStar_mem.1.2).trans Ioo_subset_Icc_self)))
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hpos_left y hy).le))
  refine ⟨yStar, ⟨hyStar_gt, hyStar_mem.1.2⟩, hh_zero, fun d hd ↦ not_lt.mp fun hd_pos ↦ ?_⟩
  obtain ⟨y, hy_sl, hy_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono yStar fun x (hx : x ∈ Ioo a yStar) ↦ ne_of_lt hx.2)).eventually
    (Ioi_mem_nhds hd_pos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hh_zero, sub_zero] at hy_sl
  linarith [((div_pos_iff.mp hy_sl).resolve_left fun h' ↦ (sub_neg.mpr hy_mem.2).not_gt h'.2).1,
    hpos_left y hy_mem]

private lemma pos_right_of_hasDerivAt_pos {h : ℝ → ℝ} {x₀ b d : ℝ}
    (hd : HasDerivAt h d x₀) (hd_pos : 0 < d) (hh₀ : h x₀ = 0) (hb : x₀ < b) :
    ∃ t ∈ Ioo x₀ b, 0 < h t := by
  have hne := neBot_nhdsWithin_Ioo_left hb
  obtain ⟨t, ht_sl, ht_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono x₀ fun y (hy : y ∈ Ioo x₀ b) ↦ ne_of_gt hy.1)).eventually
    (Ioi_mem_nhds hd_pos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hh₀, sub_zero] at ht_sl
  exact ⟨t, ht_mem,
    ((div_pos_iff.mp ht_sl).resolve_right fun h' ↦ (sub_pos.mpr ht_mem.1).not_gt h'.2).1⟩

private lemma type1_phaseVelocity_crossing_sign {g : ℝ → ℝ} {η cHat α β c x₀ : ℝ} {K : ℝ≥0}
    {U uL wR : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hU : ODE.IsBistableTravelingWave g cHat U) (hαβ : β < α) (hc_lo : cHat + β < c)
    (hc_hi : c < cHat + α) (huL : ODE.IsUnstableSaddleBranch g (c - α) uL)
    (hwR : ODE.IsUnstableSaddleBranch (ODE.reflectBistable g) (-(c - β)) wR)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (heq : ODE.phaseVelocityProfile uL x₀ = ODE.phaseVelocityProfile wR (1 - x₀)) :
    (∀ x ∈ Ioo (0 : ℝ) x₀, ODE.phaseVelocityProfile uL x < ODE.phaseVelocityProfile wR (1 - x)) ∧
    (∀ x ∈ Ioo x₀ 1, ODE.phaseVelocityProfile wR (1 - x) < ODE.phaseVelocityProfile uL x) := by
  have huL_im := Ioc_one_subset_image_of_damping_lt_speed hg hLip hU (by linarith) huL
  have hwR_im := Ioc_one_subset_image_of_damping_lt_speed
    (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hg)
    (ODE.lipschitzWith_reflectBistable_iff.mpr hLip) hU.reflect (by linarith) hwR
  let P : ℝ → ℝ := ODE.phaseVelocityProfile uL
  let Q : ℝ → ℝ := fun x ↦ ODE.phaseVelocityProfile wR (1 - x)
  let h : ℝ → ℝ := fun x ↦ (P x) ^ 2 / 2 - (Q x) ^ 2 / 2
  have hP_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < P x := fun x hx ↦
    ODE.phaseVelocityProfile_pos huL.sol.differentiable (huL_im ⟨hx.1, hx.2.le⟩)
  have hQ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Q x := fun x hx ↦
    ODE.phaseVelocityProfile_pos hwR.sol.differentiable
      (hwR_im ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-(c - α) * P x + (c - β) * Q x) x :=
    fun x hx ↦ ((ODE.hasDerivAt_half_sq_phaseVelocityProfile huL.sol (huL_im ⟨hx.1, hx.2.le⟩)).sub
      ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hwR.sol
        (hwR_im ⟨by linarith [hx.2], by linarith [hx.1]⟩)).comp x
        (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)))).congr_deriv
      (by simp only [ODE.reflectBistable_apply, sub_sub_cancel]; dsimp [P, Q]; ring)
  have hh_zero : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → h y = 0 →
      HasDerivAt h ((α - β) * P y) y ∧ 0 < (α - β) * P y := fun {y} hy hhy ↦ by
    have hPy := hP_pos y hy; have hQy := hQ_pos y hy
    have hPQ : P y = Q y := by dsimp [h] at hhy; nlinarith
    exact ⟨(hh_deriv y hy).congr_deriv (by rw [hPQ]; ring), mul_pos (sub_pos.mpr hαβ) hPy⟩
  have hh_cont : ContinuousOn h (Ioo 0 1) :=
    fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
  have hh₀ : h x₀ = 0 := by dsimp [h, P, Q]; rw [heq, sub_self]
  obtain ⟨hd₀, hd₀_pos⟩ := hh_zero hx₀ hh₀
  have hno_cross : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → u₂ < 1 →
      0 < h u₁ → h u₂ ≤ 0 → False := fun {u₁ u₂} hu₁ hu₁₂ hu₂ hhu₁ hhu₂ ↦ by
    obtain ⟨yS, hyS_mem, hyS_zero, hder_le⟩ := exists_first_nonpos_deriv_nonpos hu₁₂
      (hh_cont.mono fun y hy ↦ ⟨hu₁.trans_le hy.1, hy.2.trans_lt hu₂⟩) hhu₁ hhu₂
    have hS := hh_zero ⟨hu₁.trans hyS_mem.1, hyS_mem.2.trans_lt hu₂⟩ hyS_zero
    linarith [hder_le _ hS.1, hS.2]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hhx_neg : h x < 0 := by
      by_contra hge
      have hne := neBot_nhdsWithin_Ioo_right hx.2
      obtain ⟨t, ht_sl, ht_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hd₀).mono_left
        (nhdsWithin_mono x₀ fun y (hy : y ∈ Ioo x x₀) ↦ ne_of_lt hy.2)).eventually
        (Ioi_mem_nhds hd₀_pos)).and self_mem_nhdsWithin).exists
      rw [slope_def_field, hh₀, sub_zero] at ht_sl
      have hht_neg : h t < 0 :=
        ((div_pos_iff.mp ht_sl).resolve_left fun h' ↦ (sub_neg.mpr ht_mem.2).not_gt h'.2).1
      have hhx_pos : 0 < h x := lt_of_le_of_ne (not_lt.mp hge) fun hxeq ↦ by
        obtain ⟨hdx, hdx_pos⟩ := hh_zero ⟨hx.1, hx.2.trans hx₀.2⟩ hxeq.symm
        obtain ⟨r, hr_mem, hhr_pos⟩ := pos_right_of_hasDerivAt_pos hdx hdx_pos hxeq.symm ht_mem.1
        exact hno_cross (hx.1.trans hr_mem.1) hr_mem.2 (ht_mem.2.trans hx₀.2) hhr_pos hht_neg.le
      exact hno_cross hx.1 ht_mem.1 (ht_mem.2.trans hx₀.2) hhx_pos hht_neg.le
    have hPx := hP_pos x ⟨hx.1, hx.2.trans hx₀.2⟩; have hQx := hQ_pos x ⟨hx.1, hx.2.trans hx₀.2⟩
    dsimp [h] at hhx_neg; nlinarith
  · have hhx_pos : 0 < h x := by
      by_contra hle
      obtain ⟨t, ht_mem, hht_pos⟩ := pos_right_of_hasDerivAt_pos hd₀ hd₀_pos hh₀ hx.1
      exact hno_cross (hx₀.1.trans ht_mem.1) ht_mem.2 hx.2 hht_pos (not_lt.mp hle)
    have hPx := hP_pos x ⟨hx₀.1.trans hx.1, hx.2⟩; have hQx := hQ_pos x ⟨hx₀.1.trans hx.1, hx.2⟩
    dsimp [h] at hhx_pos; nlinarith

end ShootingBridge

/-! ### 5. Proposition 1 (Wave-Speed Intervals) and Type 1 Uniqueness & Monotonicity -/

section MainResults

private structure RescaledSetup (f : ℝ → ℝ) (u₁ u₂ : ℝ) where
  hu₂ : 0 < u₂
  K : ℝ≥0
  hLip : LipschitzWith K (ODE.compactBistableExt (rescaledReaction f u₂))
  hgExt : ODE.IsAlleeBistableNonlinearity (ODE.compactBistableExt (rescaledReaction f u₂)) (u₁ / u₂)
  hUHat : ODE.IsBistableTravelingWave (ODE.compactBistableExt (rescaledReaction f u₂))
    (constWindSpeed f u₁ u₂) (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂))
  hpHat_refl : ∀ x ∈ Ioo (0 : ℝ) 1, ODE.phaseVelocityProfile
    (ODE.reflectWave (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂))) (1 - x) =
    ODE.phaseVelocityProfile (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂)) x

private noncomputable def mkRescaledSetup {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) : RescaledSetup f u₁ u₂ := by
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  let ex := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  have hUHat := (ODE.isBistableTravelingWave_bistableWaveProfile hg_cb).congr_of_eqOn
    (fun x hx ↦ (ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨hx.1.le, hx.2.le⟩).symm)
  refine ⟨hf.1.trans hf.2.1, ex.choose, ex.choose_spec,
    ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb, hUHat, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hsu⟩ := hUHat.image_saddleRisingDomain_eq_Ioo ▸ hx
  have hs_ref := mem_dom_of_eq_univ hUHat.reflect.saddleRisingDomain_eq_univ (-s)
  rw [← show ODE.reflectWave (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂)) (-s) =
      1 - x by simp [ODE.reflectWave_apply, hsu],
    ODE.phaseVelocityProfile_eq_deriv hUHat.reflect.sol.differentiable hs_ref,
    ODE.deriv_reflectWave (hUHat.sol.differentiable _), neg_neg, ← hsu,
    ODE.phaseVelocityProfile_eq_deriv hUHat.sol.differentiable hs]

private lemma zero_div_u2_mem_Ioo {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hu₂ : 0 < u₂) (hu : IsWindSwitchFront f u₂ α β c u) : u 0 / u₂ ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (hu.2.2.2.2.1 0).1 hu₂, (div_lt_one hu₂).mpr (hu.2.2.2.2.1 0).2⟩

private lemma deriv_zero_eq_of_split {u₂ : ℝ} {u uL wR : ℝ → ℝ}
    (hu_diff : Differentiable ℝ u) (huL_diff : Differentiable ℝ uL)
    (hwR_diff : Differentiable ℝ wR) (hu_left : ∀ z ≤ (0 : ℝ), u z = u₂ * uL z)
    (hu_right : ∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) :
    deriv u 0 = u₂ * deriv uL 0 ∧ deriv u 0 = u₂ * deriv wR 0 :=
  ⟨((hu_diff 0).hasDerivAt.hasDerivWithinAt (s := Iic 0) |>.derivWithin
      (uniqueDiffWithinAt_Iic 0)).symm.trans
      ((((huL_diff 0).hasDerivAt.const_mul u₂).hasDerivWithinAt.congr
        (fun x (hx : x ∈ Iic 0) ↦ hu_left x hx) (hu_left 0 le_rfl)).derivWithin
        (uniqueDiffWithinAt_Iic 0)),
    ((hu_diff 0).hasDerivAt.hasDerivWithinAt (s := Ici 0) |>.derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (by
        have h2 := ((ODE.hasDerivAt_reflectWave (hwR_diff (-0)).hasDerivAt).const_mul u₂
          ).hasDerivWithinAt.congr (fun x (hx : x ∈ Ici 0) ↦ hu_right x hx) (hu_right 0 le_rfl)
        rw [neg_zero] at h2; exact h2.derivWithin (uniqueDiffWithinAt_Ici 0))⟩

private lemma phaseVelocity_lt_of_allee_damping_lt {g : ℝ → ℝ} {η c₁ c₂ x₀ : ℝ}
    {w₁ w₂ : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hlt : c₁ < c₂) (hw₁ : ODE.IsUnstableSaddleBranch g c₁ w₁)
    (hw₂ : ODE.IsUnstableSaddleBranch g c₂ w₂)
    (h1 : x₀ ∈ w₁ '' ODE.saddleRisingDomain w₁) (h2 : x₀ ∈ w₂ '' ODE.saddleRisingDomain w₂) :
    ODE.phaseVelocityProfile w₂ x₀ < ODE.phaseVelocityProfile w₁ x₀ :=
  ODE.phaseVelocity_lt_of_damping_lt hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.2.2.2.2.2.2.1 hlt
    hw₁ hw₂ h1 h2 x₀ ⟨hx₀.1, le_rfl⟩

private lemma phaseVelocity_le_of_damping_le_at {g : ℝ → ℝ} {η c₁ c₂ x₀ : ℝ} {K : ℝ≥0}
    {w₁ w₂ : ℝ → ℝ} (hg : ODE.IsAlleeBistableNonlinearity g η) (hLip : LipschitzWith K g)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hle : c₁ ≤ c₂)
    (hw₁ : ODE.IsUnstableSaddleBranch g c₁ w₁) (hw₂ : ODE.IsUnstableSaddleBranch g c₂ w₂)
    (h1 : x₀ ∈ w₁ '' ODE.saddleRisingDomain w₁) (h2 : x₀ ∈ w₂ '' ODE.saddleRisingDomain w₂) :
    ODE.phaseVelocityProfile w₂ x₀ ≤ ODE.phaseVelocityProfile w₁ x₀ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · obtain ⟨τ, hτ, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hg hLip hw₁ hw₂
    rw [show w₂ = fun s ↦ w₁ (s + τ) from funext hτ,
      ODE.phaseVelocityProfile_translate hw₁.sol.differentiable τ x₀]
  · exact (phaseVelocity_lt_of_allee_damping_lt hg hx₀ hlt hw₁ hw₂ h1 h2).le

private lemma continuousOn_phaseVelocity_Icc_zero {g : ℝ → ℝ} {c : ℝ} {vL : ℝ → ℝ}
    (hvL : ODE.IsUnstableSaddleBranch g c vL)
    (hvL_im : Ioc (0 : ℝ) 1 ⊆ vL '' ODE.saddleRisingDomain vL) :
    ContinuousOn (ODE.phaseVelocityProfile vL) (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (ODE.tendsto_phaseVelocityProfile_zero hvL) ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hpos'
    · simpa [phaseVelocityProfile_zero hvL] using hε
    · rw [phaseVelocityProfile_zero hvL]; exact hδ_lim hpos' hdist
  · exact (ODE.hasDerivAt_phaseVelocityProfile hvL.sol
      (hvL_im ⟨hpos, hx.2⟩)).continuousAt.continuousWithinAt

private lemma speed_intervals_of_front {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    let cHat := constWindSpeed f u₁ u₂
    (β < α → cHat + β < c ∧ c < cHat + α) ∧ (α < β → cHat + α < c ∧ c < cHat + β) := by
  intro cHat
  let S := mkRescaledSetup hf
  let hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt
  let hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip
  let UHat := ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂)
  obtain ⟨vL, wR, hvL, hwR, _, _, hvL_mem, hwR_mem, _, hmatch⟩ :=
    split_windSwitchFront_saddleBranches hf hu
  let x₀ := u 0 / u₂
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := zero_div_u2_mem_Ioo S.hu₂ hu
  have hx₀_ref : 1 - x₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hU_im : x₀ ∈ UHat '' ODE.saddleRisingDomain UHat :=
    S.hUHat.image_saddleRisingDomain_eq_Ioo.symm ▸ hx₀
  have hUref_im :
      1 - x₀ ∈ ODE.reflectWave UHat '' ODE.saddleRisingDomain (ODE.reflectWave UHat) :=
    S.hUHat.reflect.image_saddleRisingDomain_eq_Ioo.symm ▸ hx₀_ref
  let pHat := ODE.phaseVelocityProfile UHat x₀
  let pL := ODE.phaseVelocityProfile vL x₀
  let pR := ODE.phaseVelocityProfile wR (1 - x₀)
  have hpHat_eq : ODE.phaseVelocityProfile (ODE.reflectWave UHat) (1 - x₀) = pHat :=
    S.hpHat_refl x₀ hx₀
  have hL1 : c < cHat + α → pHat < pL := fun h ↦ phaseVelocity_lt_of_allee_damping_lt S.hgExt
    hx₀ (by linarith) hvL S.hUHat.isUnstableSaddleBranch hvL_mem hU_im
  have hL2 : cHat + α < c → pL < pHat := fun h ↦ phaseVelocity_lt_of_allee_damping_lt S.hgExt
    hx₀ (by linarith) S.hUHat.isUnstableSaddleBranch hvL hU_im hvL_mem
  have hL3 : c ≤ cHat + α → pHat ≤ pL := fun h ↦ phaseVelocity_le_of_damping_le_at S.hgExt
    S.hLip hx₀ (by linarith) hvL S.hUHat.isUnstableSaddleBranch hvL_mem hU_im
  have hL4 : cHat + α ≤ c → pL ≤ pHat := fun h ↦ phaseVelocity_le_of_damping_le_at S.hgExt
    S.hLip hx₀ (by linarith) S.hUHat.isUnstableSaddleBranch hvL hU_im hvL_mem
  have hR1 : cHat + β < c → pHat < pR := fun h ↦ by
    rw [← hpHat_eq]; exact phaseVelocity_lt_of_allee_damping_lt hgRef hx₀_ref (by linarith) hwR
      S.hUHat.reflect.isUnstableSaddleBranch hwR_mem hUref_im
  have hR2 : c < cHat + β → pR < pHat := fun h ↦ by
    rw [← hpHat_eq]; exact phaseVelocity_lt_of_allee_damping_lt hgRef hx₀_ref (by linarith)
      S.hUHat.reflect.isUnstableSaddleBranch hwR hUref_im hwR_mem
  have hR3 : cHat + β ≤ c → pHat ≤ pR := fun h ↦ by
    rw [← hpHat_eq]; exact phaseVelocity_le_of_damping_le_at hgRef hLipRef hx₀_ref (by linarith)
      hwR S.hUHat.reflect.isUnstableSaddleBranch hwR_mem hUref_im
  have hR4 : c ≤ cHat + β → pR ≤ pHat := fun h ↦ by
    rw [← hpHat_eq]; exact phaseVelocity_le_of_damping_le_at hgRef hLipRef hx₀_ref (by linarith)
      S.hUHat.reflect.isUnstableSaddleBranch hwR hUref_im hwR_mem
  have hp_eq : pL = pR := by dsimp [pL, pR, x₀]; exact hmatch
  refine ⟨fun hαβ ↦ ?_, fun hαβ ↦ ?_⟩
  · have hc_hi : c < cHat + α := by_contra fun hge ↦ by
      have hle : cHat + α ≤ c := not_lt.mp hge; linarith [hR1 (by linarith), hL4 hle]
    exact ⟨by_contra fun hle ↦ by linarith [hL1 hc_hi, hR4 (not_lt.mp hle)], hc_hi⟩
  · have hc_lo : cHat + α < c := by_contra fun hle ↦ by
      have hge : c ≤ cHat + α := not_lt.mp hle; linarith [hR2 (by linarith), hL3 hge]
    exact ⟨hc_lo, by_contra fun hge ↦ by linarith [hL2 hc_lo, hR3 (not_lt.mp hge)]⟩

/-- **Proposition 1, Case 1 (`β < α`, convergent wind, Type 1)**:
wind-switch fronts of speed `c` exist iff `ĉ + β < c < ĉ + α`. -/
theorem exists_isWindSwitchFront_iff_of_gt {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α) :
    (∃ u : ℝ → ℝ, IsWindSwitchFront f u₂ α β c u) ↔
      constWindSpeed f u₁ u₂ + β < c ∧ c < constWindSpeed f u₁ u₂ + α := by
  let S := mkRescaledSetup hf; constructor
  · rintro ⟨u, hu⟩; exact (speed_intervals_of_front hf hu).1 hαβ
  · rintro ⟨hc_lo, hc_hi⟩
    obtain ⟨vL, hvL⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz S.hgExt S.hLip (c - α)
    obtain ⟨wR, hwR⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz
      (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt)
      (ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip) (-(c - β))
    have hvL_im := Ioc_one_subset_image_of_damping_lt_speed S.hgExt S.hLip S.hUHat (by linarith) hvL
    have hwR_im := Ioc_one_subset_image_of_damping_lt_speed
      (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt)
      (ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip) S.hUHat.reflect (by linarith) hwR
    let P : ℝ → ℝ := ODE.phaseVelocityProfile vL
    let Q : ℝ → ℝ := fun x ↦ ODE.phaseVelocityProfile wR (1 - x)
    have hP0 : P 0 = 0 := phaseVelocityProfile_zero hvL
    have hQ1 : Q 1 = 0 := by dsimp [Q]; rw [sub_self]; exact phaseVelocityProfile_zero hwR
    have hP1_pos : 0 < P 1 :=
      ODE.phaseVelocityProfile_pos hvL.sol.differentiable (hvL_im (right_mem_Ioc.mpr zero_lt_one))
    have hQ0_pos : 0 < Q 0 := by
      dsimp [Q]; rw [sub_zero]
      exact ODE.phaseVelocityProfile_pos hwR.sol.differentiable
        (hwR_im (right_mem_Ioc.mpr zero_lt_one))
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc zero_le_one
      ((continuousOn_phaseVelocity_Icc_zero hvL hvL_im).sub
        ((continuousOn_phaseVelocity_Icc_zero hwR hwR_im).comp
          (continuous_const.sub continuous_id).continuousOn
          fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩))
      (show (0 : ℝ) ∈ Icc ((P - Q) 0) ((P - Q) 1) from ⟨by dsimp; linarith, by dsimp; linarith⟩)
    have hx₀_ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx₀_mem.1 fun h ↦ by subst h; dsimp at hx₀_eq; linarith,
       lt_of_le_of_ne hx₀_mem.2 fun h ↦ by subst h; dsimp at hx₀_eq; linarith⟩
    obtain ⟨u, hu, _⟩ := glue_windSwitchFront_of_phaseVelocity_eq hf hvL hwR hx₀_ioo
      (hvL_im ⟨hx₀_ioo.1, hx₀_ioo.2.le⟩)
      (hwR_im ⟨sub_pos.mpr hx₀_ioo.2, by linarith [hx₀_ioo.1]⟩) (sub_eq_zero.mp hx₀_eq)
    exact ⟨u, hu⟩

/-- **Proposition 1, Case 2 necessity (`α < β`, divergent wind, Type 2)**:
any wind-switch traveling front of speed `c` satisfies `ĉ + α < c < ĉ + β`. -/
theorem speed_mem_Ioo_of_isWindSwitchFront_of_lt {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : α < β)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    constWindSpeed f u₁ u₂ + α < c ∧ c < constWindSpeed f u₁ u₂ + β :=
  (speed_intervals_of_front hf hu).2 hαβ

/-- **Proposition 1, Case 2 sufficiency (`α < β`, divergent wind, Type 2)**:
for every `c ∈ (ĉ + α, ĉ + β)` with `c ≤ α` (`c₁* ≤ 0`), there exists a wind-switch front. -/
theorem exists_isWindSwitchFront_of_lt_of_le {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂)
    (hc_lo : constWindSpeed f u₁ u₂ + α < c) (hc_hi : c < constWindSpeed f u₁ u₂ + β)
    (hc_le : c ≤ α) : ∃ u : ℝ → ℝ, IsWindSwitchFront f u₂ α β c u := by
  let S := mkRescaledSetup hf
  let hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt
  let hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip
  let η := u₁ / u₂
  obtain ⟨vL, hvL⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz S.hgExt S.hLip (c - α)
  obtain ⟨wR, hwR⟩ := ODE.exists_isUnstableSaddleBranch_of_lipschitz hgRef hLipRef (-(c - β))
  obtain ⟨s_η, hs_η, hvL_η⟩ := mem_image_eta_of_nonpos S.hgExt S.hLip (by linarith) hvL
  obtain ⟨xR, hxR_mem, hxR_lt1, hvL_im, hP_lim⟩ :=
    exists_upper_root_of_speed_lt_damping S.hgExt S.hLip S.hUHat (by linarith) hvL
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
    (ODE.isOpen_saddleRisingDomain hvL.sol.continuous hvL.sol.continuous_deriv) s_η hs_η
  have hs_step : s_η + δ / 2 ∈ ODE.saddleRisingDomain vL := hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ_pos)]; linarith)
  have hxR_gt_eta : η < xR := by
    by_contra hle
    have hxR_im : xR ∈ vL '' ODE.saddleRisingDomain vL :=
      ODE.Ioc_subset_image_saddleRisingDomain hvL ⟨s_η + δ / 2, hs_step, rfl⟩
        ⟨S.hgExt.1.trans_le hxR_mem.1, by
          have : η < vL (s_η + δ / 2) := by
            dsimp [η]; rw [← hvL_η]
            exact ODE.strictMonoOn_saddleRisingDomain hvL.sol.differentiable hs_η hs_step
              (by linarith)
          linarith [not_lt.mp hle]⟩
    linarith [ODE.phaseVelocityProfile_pos hvL.sol.differentiable hxR_im, tendsto_nhds_unique
      ((ODE.hasDerivAt_phaseVelocityProfile hvL.sol hxR_im).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio xR))) hP_lim]
  obtain ⟨yR, hyR_mem, hyR_lt1, hwR_im, hQ_lim_y⟩ :=
    exists_upper_root_of_speed_lt_damping hgRef hLipRef S.hUHat.reflect (by linarith) hwR
  let xL : ℝ := 1 - yR; have hxL_pos : 0 < xL := sub_pos.mpr hyR_lt1
  have hxL_lt_xR : xL < xR := (by dsimp [xL]; linarith [hyR_mem.1] : xL ≤ η).trans_lt hxR_gt_eta
  let P : ℝ → ℝ := ODE.phaseVelocityProfile vL
  let Q : ℝ → ℝ := fun x ↦ ODE.phaseVelocityProfile wR (1 - x)
  have hQ_lim_xL : Tendsto Q (𝓝[>] xL) (𝓝 0) :=
    hQ_lim_y.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 xL) (𝓝 (1 - xL)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto
        rw [show 1 - xL = yR by dsimp [xL]; ring] at h1; exact h1.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun x (hx : xL < x) ↦
        show 1 - x < yR by dsimp [xL] at hx; linarith))
  have hPxL := ODE.phaseVelocityProfile_pos hvL.sol.differentiable (hvL_im ⟨hxL_pos, hxL_lt_xR⟩)
  obtain ⟨a, ha_mem, ha_pos⟩ := Filter.Eventually.exists (Filter.Eventually.and
    (Ioo_mem_nhdsGT hxL_lt_xR)
    ((((ODE.hasDerivAt_phaseVelocityProfile hvL.sol
        (hvL_im ⟨hxL_pos, hxL_lt_xR⟩)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi xL))).sub hQ_lim_xL).eventually
      (Ioi_mem_nhds (sub_pos.mpr (by simpa [P] using hPxL)))))
  have hwR_xR : 1 - xR ∈ Ioo (0 : ℝ) yR :=
    ⟨sub_pos.mpr hxR_lt1, by dsimp [xL] at hxL_lt_xR; linarith⟩
  obtain ⟨b, hb_mem, hb_neg⟩ := Filter.Eventually.exists (Filter.Eventually.and
    (Ioo_mem_nhdsLT ha_mem.2)
    ((hP_lim.sub (((ODE.hasDerivAt_phaseVelocityProfile hwR.sol
        (hwR_im hwR_xR)).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio xR)))).eventually
      (Iio_mem_nhds (sub_neg.mpr (by
        simpa [Q] using ODE.phaseVelocityProfile_pos hwR.sol.differentiable (hwR_im hwR_xR))))))
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hb_mem.1.le
    (fun x hx ↦ ((ODE.hasDerivAt_phaseVelocityProfile hvL.sol
        (hvL_im ⟨hxL_pos.trans (ha_mem.1.trans_le hx.1), hx.2.trans_lt hb_mem.2⟩)).continuousAt.sub
      ((ODE.hasDerivAt_phaseVelocityProfile hwR.sol
        (hwR_im ⟨sub_pos.mpr ((hx.2.trans_lt hb_mem.2).trans hxR_lt1), by
          have : xL < x := ha_mem.1.trans_le hx.1; dsimp [xL] at this; linarith⟩)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt)
    ⟨hb_neg.le, ha_pos.le⟩
  have hx₀_ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hxL_pos.trans (ha_mem.1.trans_le hx₀_mem.1), (hx₀_mem.2.trans_lt hb_mem.2).trans hxR_lt1⟩
  obtain ⟨u, hu, _⟩ := glue_windSwitchFront_of_phaseVelocity_eq hf hvL hwR hx₀_ioo
    (hvL_im ⟨hx₀_ioo.1, hx₀_mem.2.trans_lt hb_mem.2⟩)
    (hwR_im ⟨sub_pos.mpr hx₀_ioo.2, by
      have : xL < x₀ := ha_mem.1.trans_le hx₀_mem.1; dsimp [xL] at this; linarith⟩)
    (sub_eq_zero.mp hx₀_eq)
  exact ⟨u, hu⟩

/-- **Uniqueness of Type 1 fronts at fixed wave speed (`β < α`, Section 7)**. -/
theorem unique_isWindSwitchFront_of_gt {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u v : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : IsWindSwitchFront f u₂ α β c u) (hv : IsWindSwitchFront f u₂ α β c v) : u = v := by
  let S := mkRescaledSetup hf
  let hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt
  let hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip
  obtain ⟨hc_lo, hc_hi⟩ := (exists_isWindSwitchFront_iff_of_gt hf hαβ).mp ⟨u, hu⟩
  obtain ⟨uL, uR, huL, huR, hu_left, hu_right, _, _, huL_val, hmatch_u⟩ :=
    split_windSwitchFront_saddleBranches hf hu
  obtain ⟨vL, vR, hvL, hvR, hv_left, hv_right, _, _, hvL_val, hmatch_v⟩ :=
    split_windSwitchFront_saddleBranches hf hv
  obtain ⟨τL, hτL, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch S.hgExt S.hLip huL hvL
  obtain ⟨τR, hτR, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch hgRef hLipRef huR hvR
  have hPL : ODE.phaseVelocityProfile vL = ODE.phaseVelocityProfile uL := funext fun x ↦ by
    rw [show vL = fun s ↦ uL (s + τL) from funext hτL,
      ODE.phaseVelocityProfile_translate huL.sol.differentiable τL x]
  have hPR : ODE.phaseVelocityProfile vR = ODE.phaseVelocityProfile uR := funext fun x ↦ by
    rw [show vR = fun s ↦ uR (s + τR) from funext hτR,
      ODE.phaseVelocityProfile_translate huR.sol.differentiable τR x]
  rw [hPL, hPR] at hmatch_v
  let x₁ := u 0 / u₂; let x₂ := v 0 / u₂; have hx₂ := zero_div_u2_mem_Ioo S.hu₂ hv
  obtain ⟨hlt_left, hlt_right⟩ := type1_phaseVelocity_crossing_sign S.hgExt S.hLip S.hUHat hαβ
    hc_lo hc_hi huL huR (zero_div_u2_mem_Ioo S.hu₂ hu) hmatch_u
  have hx_eq : x₁ = x₂ := by
    rcases lt_trichotomy x₂ x₁ with hlt | heq | hgt
    · linarith [hlt_left x₂ ⟨hx₂.1, hlt⟩, hmatch_v]
    · exact heq.symm
    · linarith [hlt_right x₂ ⟨hgt, hx₂.2⟩, hmatch_v]
  have hu0_eq : u 0 = v 0 := (div_left_inj₀ S.hu₂.ne').mp hx_eq
  have hdu0_eq : deriv u 0 = deriv v 0 := (div_left_inj₀ S.hu₂.ne').mp
    (by rw [← huL_val, ← hvL_val, hPL]; exact congrArg (ODE.phaseVelocityProfile uL) hx_eq)
  obtain ⟨huL_d0, huR_d0⟩ := deriv_zero_eq_of_split hu.1 huL.sol.differentiable
    huR.sol.differentiable hu_left hu_right
  obtain ⟨hvL_d0, hvR_d0⟩ := deriv_zero_eq_of_split hv.1 hvL.sol.differentiable
    hvR.sol.differentiable hv_left hv_right
  have huL_eq : uL = vL := ODE.eq_of_isDampedSecondOrderSolution S.hLip huL.sol hvL.sol (s₀ := 0)
    ((mul_right_inj' S.hu₂.ne').mp
      ((hu_left 0 le_rfl).symm.trans (hu0_eq.trans (hv_left 0 le_rfl))))
    ((mul_right_inj' S.hu₂.ne').mp (huL_d0.symm.trans (hdu0_eq.trans hvL_d0)))
  have huR_eq : uR = vR := ODE.eq_of_isDampedSecondOrderSolution hLipRef huR.sol hvR.sol (s₀ := 0)
    (by have h1 := hu_right 0 le_rfl; have h2 := hv_right 0 le_rfl
        simp only [ODE.reflectWave_apply, neg_zero] at h1 h2
        have := (mul_right_inj' S.hu₂.ne').mp (h1.symm.trans (hu0_eq.trans h2)); linarith)
    ((mul_right_inj' S.hu₂.ne').mp (huR_d0.symm.trans (hdu0_eq.trans hvR_d0)))
  ext z; rcases le_or_gt z 0 with hle | hgt
  · rw [hu_left z hle, hv_left z hle, huL_eq]
  · rw [hu_right z hgt.le, hv_right z hgt.le, huR_eq]

/-- **Strict monotonicity of Type 1 front position `u(0)` in wave speed `c`
(`β < α`, Section 7)**. -/
theorem windSwitchFront_zero_strictMono_of_gt {f : ℝ → ℝ} {u₁ u₂ α β c₁ c₂ : ℝ} {u v : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α) (hc : c₁ < c₂)
    (hu : IsWindSwitchFront f u₂ α β c₁ u) (hv : IsWindSwitchFront f u₂ α β c₂ v) : u 0 < v 0 := by
  let S := mkRescaledSetup hf
  let hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr S.hgExt
  let hLipRef := ODE.lipschitzWith_reflectBistable_iff.mpr S.hLip
  obtain ⟨_, hc₁_hi⟩ := (exists_isWindSwitchFront_iff_of_gt hf hαβ).mp ⟨u, hu⟩
  obtain ⟨hc₂_lo, hc₂_hi⟩ := (exists_isWindSwitchFront_iff_of_gt hf hαβ).mp ⟨v, hv⟩
  obtain ⟨uL, uR, huL, huR, _, _, huL_mem, huR_mem, _, hmatch_u⟩ :=
    split_windSwitchFront_saddleBranches hf hu
  obtain ⟨vL, vR, hvL, hvR, _, _, hvL_mem, hvR_mem, _, hmatch_v⟩ :=
    split_windSwitchFront_saddleBranches hf hv
  let x₁ := u 0 / u₂; let x₂ := v 0 / u₂; have hx₁ := zero_div_u2_mem_Ioo S.hu₂ hu
  have hlt1 := phaseVelocity_lt_of_allee_damping_lt S.hgExt hx₁ (by linarith) huL hvL huL_mem
    (Ioc_one_subset_image_of_damping_lt_speed S.hgExt S.hLip S.hUHat (by linarith) hvL
      ⟨hx₁.1, hx₁.2.le⟩)
  have hlt2 := phaseVelocity_lt_of_allee_damping_lt hgRef
    ⟨sub_pos.mpr hx₁.2, sub_lt_self 1 hx₁.1⟩ (by linarith) hvR huR
    (Ioc_one_subset_image_of_damping_lt_speed hgRef hLipRef S.hUHat.reflect (by linarith) hvR
      ⟨sub_pos.mpr hx₁.2, by linarith [hx₁.1]⟩) huR_mem
  have hstrict : ODE.phaseVelocityProfile vL x₁ < ODE.phaseVelocityProfile vR (1 - x₁) := by
    dsimp [x₁] at hlt1 hlt2 ⊢; linarith
  obtain ⟨_, hlt_right⟩ := type1_phaseVelocity_crossing_sign S.hgExt S.hLip S.hUHat hαβ
    hc₂_lo hc₂_hi hvL hvR (zero_div_u2_mem_Ioo S.hu₂ hv) hmatch_v
  have hx₁_lt_x₂ : x₁ < x₂ := by
    rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [heq] at hstrict; linarith
    · exfalso; linarith [hlt_right x₁ ⟨hgt, hx₁.2⟩]
  exact (div_lt_div_iff_of_pos_right S.hu₂).mp hx₁_lt_x₂

end MainResults

end Papers.arxiv_2410_19824
