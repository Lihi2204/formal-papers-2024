module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth M. Stokes, Tim Rogers, Richard James,
   "Speed and shape of population fronts with density-dependent diffusion", arXiv:2407.07915
   (v2), https://arxiv.org/abs/2407.07915v2, DOI: https://doi.org/10.1007/s11538-024-01381-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_07915.TravellingWave
public import Papers.arxiv_2407_07915.VariationalPrinciple

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold-Dependent Diffusion: Flux Approximation, Variational Bound, and Front Profile

Formalizes Section 3.3 of Stokes, Rogers, and James (`arXiv:2407.07915v2`)
for the threshold diffusion coefficient `D(u) = max(0, u - θ)` with `0 < θ < 1` and logistic
reaction `f(u) = u * (1 - u)`:
- Flux-variable ODE `w(w' - c) + f D = 0` for `w = D v`.
- Piecewise linear/quadratic flux approximation `w̃(u)` with `C¹` matching at `u = θ`, and the
  associated `C¹` piecewise trial function `s̃(u)` on `(0, 1)`.
- Exact evaluation of the variational quotient `2 * variationalQuotient D f s̃` in terms of the
  three Gauss hypergeometric functions `H₁(θ)`, `H₂(θ)`, `H₃(θ)`, wired into the variational speed
  lower bound `2 * thresholdHypergeomBound θ ≤ c ^ 2`, together with verification over `ℂ` that the
  principal-branch formula displayed in Section 3.3 matches `(thresholdHypergeomBound θ : ℂ)`.
- Approximate wavespeed `c ≈ (1 / √2) * (1 + θ^2) * (1 - θ)^2` and sharp-fronted inverse wave
  profile `z(u) = -∫ (D / w̃) du` vanishing for `u ≤ θ`.

## Main declarations

* `IsFluxODE`, `isFluxODE_of_isReducedPhaseODE`: flux-variable ODE `w(w' - c) + f D = 0`.
* `thresholdDiffusion`, `fluxApproxW`, `thresholdTrialS`: threshold diffusion `max(0, u - θ)`,
  piecewise quadratic flux approximation `w̃`, and `C¹` trial function `s̃`.
* `hasDerivAt_fluxApproxW_at_theta`, `hasDerivAt_thresholdTrialS_at_theta`,
  `hasDerivAt_thresholdTrialS_on_Ioo`, `deriv_thresholdTrialS_eq_ode`: `C¹` regularity on all of
  `(0, 1)` and ODE satisfaction of `w̃` and `s̃`.
* `thresholdH1`, `thresholdH2`, `thresholdH3`, `thresholdHypergeomBound`,
  `thresholdTrialS_variationalQuotient`, `threshold_variational_speed_lower_bound`: exact
  hypergeometric variational quotient and speed lower bound `2 * thresholdHypergeomBound θ ≤ c^2`.
* `thresholdPaperComplexFormula`, `thresholdPaperComplexFormula_eq`: equivalence over `ℂ` between
  the principal-branch Mathematica formula printed in Section 3.3 and `thresholdHypergeomBound θ`.
* `thresholdApproxSpeed`, `thresholdApproxInverse`, `tendsto_thresholdApproxInverse_nhdsGT`,
  `hasDerivAt_thresholdApproxInverse`: approximate wavespeed and sharp-fronted inverse profile.

## Source correspondence

From `main.tex` (`arXiv:2407.07915v2`, Section ):
* Line 277: `thresholdDiffusion`.
* Line 283 (flux ODE): `IsFluxODE`, `isFluxODE_of_isReducedPhaseODE`.
* Lines 285–292 (trial function `s̃`): `fluxApproxW`, `hasDerivAt_fluxApproxW_at_theta`,
  `thresholdTrialS`, `thresholdTrialS_continuous_at_theta`, `hasDerivAt_thresholdTrialS_at_theta`,
  `hasDerivAt_thresholdTrialS_on_Ioo`, `deriv_thresholdTrialS_eq_ode`.
* Lines 295–317 (hypergeometric lower bound): `thresholdH1`, `thresholdH2`, `thresholdH3`,
  `thresholdHypergeomBound`, `thresholdTrialS_variationalQuotient`,
  `threshold_variational_speed_lower_bound`, `thresholdPaperComplexFormula`,
  `thresholdPaperComplexFormula_eq`.
* Lines 320, 341–344 ( and inverse front profile): `thresholdApproxSpeed`,
  `thresholdApproxInverse`, `tendsto_thresholdApproxInverse_nhdsGT`,
  `hasDerivAt_thresholdApproxInverse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_07915

/-! ### Flux-Variable ODE -/

/-- The flux-variable travelling-wave ODE `W(u) * (W'(u) - c) + f(u) * D(u) = 0` for
`W(u) = D(u) * V(u)` on a domain `S ⊆ ℝ`. -/
def IsFluxODE (D f : ℝ → ℝ) (c : ℝ) (W : ℝ → ℝ) (S : Set ℝ := Set.Ioo 0 1) : Prop :=
  ∀ u ∈ S, W u * (deriv W u - c) + f u * D u = 0

/-- Definitional expansion of `IsFluxODE`. -/
theorem isFluxODE_def (D f : ℝ → ℝ) (c : ℝ) (W : ℝ → ℝ) (S : Set ℝ := Set.Ioo 0 1) :
    IsFluxODE D f c W S ↔ ∀ u ∈ S, W u * (deriv W u - c) + f u * D u = 0 := by
  unfold IsFluxODE
  exact Iff.rfl

/-- **Flux-variable ODE derivation**: if `V` solves the reduced phase-plane ODE
`IsReducedPhaseODE D f c V S` and `D, V` are differentiable at each `u ∈ S`, then
`W(u) = D(u) * V(u)` solves `IsFluxODE D f c W S`. -/
theorem isFluxODE_of_isReducedPhaseODE {D f V : ℝ → ℝ} {c : ℝ} {S : Set ℝ}
    (hODE : IsReducedPhaseODE D f c V S)
    (hD : ∀ u ∈ S, DifferentiableAt ℝ D u) (hV : ∀ u ∈ S, DifferentiableAt ℝ V u) :
    IsFluxODE D f c (fun x ↦ D x * V x) S := by
  rw [isReducedPhaseODE_def D f c V S] at hODE
  intro u hu
  have hW : HasDerivAt (fun x ↦ D x * V x) (deriv (fun x ↦ D x * V x) u) u :=
    ((hD u hu).mul (hV u hu)).hasDerivAt
  rw [hW.deriv]
  have h_red := hODE u hu
  linear_combination D u * h_red

/-! ### Threshold Diffusion, Flux Approximation, and Trial Function -/

/-- Threshold-dependent diffusion coefficient `D(u) = max(0, u - θ)` vanishing below the
critical density `θ`. -/
def thresholdDiffusion (θ u : ℝ) : ℝ := max 0 (u - θ)

/-- Definitional expansion of `thresholdDiffusion`. -/
theorem thresholdDiffusion_def (θ u : ℝ) : thresholdDiffusion θ u = max 0 (u - θ) := by
  unfold thresholdDiffusion; rfl

/-- Below threshold (`u ≤ θ`), `thresholdDiffusion θ u = 0`. -/
@[simp]
theorem thresholdDiffusion_of_le {θ u : ℝ} (hu : u ≤ θ) : thresholdDiffusion θ u = 0 :=
  max_eq_left (sub_nonpos.mpr hu)

/-- Above threshold (`θ ≤ u`), `thresholdDiffusion θ u = u - θ`. -/
@[simp]
theorem thresholdDiffusion_of_ge {θ u : ℝ} (hu : θ ≤ u) : thresholdDiffusion θ u = u - θ :=
  max_eq_right (sub_nonneg.mpr hu)

/-- `thresholdDiffusion θ u` is everywhere non-negative. -/
theorem thresholdDiffusion_nonneg (θ u : ℝ) : 0 ≤ thresholdDiffusion θ u :=
  le_max_left 0 (u - θ)

/-- Piecewise linear/quadratic flux approximation `w̃(u)` equal to `c * u` on `u ≤ θ` and
`c * (1 - u) * (u - θ^2) / (1 - θ)^2` on `u > θ`. -/
def fluxApproxW (θ c u : ℝ) : ℝ :=
  if u ≤ θ then c * u else c * (1 - u) * (u - θ ^ 2) / (1 - θ) ^ 2

/-- Definitional expansion of `fluxApproxW`. -/
theorem fluxApproxW_def (θ c u : ℝ) :
    fluxApproxW θ c u =
      if u ≤ θ then c * u else c * (1 - u) * (u - θ ^ 2) / (1 - θ) ^ 2 := by
  unfold fluxApproxW; rfl

/-- Left branch of `fluxApproxW` for `u ≤ θ`. -/
theorem fluxApproxW_left {θ c u : ℝ} (hu : u ≤ θ) : fluxApproxW θ c u = c * u := by
  unfold fluxApproxW
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu))

/-- Right branch of `fluxApproxW` for `θ < u`. -/
theorem fluxApproxW_right {θ c u : ℝ} (hu : θ < u) :
    fluxApproxW θ c u = c * (1 - u) * (u - θ ^ 2) / (1 - θ) ^ 2 := by
  unfold fluxApproxW
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hu) h))

/-- Value of `fluxApproxW` at the threshold `u = θ`. -/
@[simp]
theorem fluxApproxW_at_theta (θ c : ℝ) : fluxApproxW θ c θ = c * θ :=
  fluxApproxW_left le_rfl

/-- Value of `fluxApproxW` at `u = 1` for `θ < 1`. -/
@[simp]
theorem fluxApproxW_at_one {θ c : ℝ} (hθ : θ < 1) : fluxApproxW θ c 1 = 0 := by
  rw [fluxApproxW_right hθ]
  ring

/-- Helper: right-branch quadratic expression matches `fluxApproxW θ c u` for `θ ≤ u` when
`θ ≠ 1`. -/
private lemma fluxApproxW_eq_right_on_Ici {θ c : ℝ} (hθ : θ ≠ 1) {u : ℝ} (hu : θ ≤ u) :
    fluxApproxW θ c u = c * (1 - u) * (u - θ ^ 2) / (1 - θ) ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [fluxApproxW_at_theta]
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
    field_simp [h1θ]
  · exact fluxApproxW_right hlt

/-- **`C¹` matching of `w̃` at `u = θ`**: for `θ ≠ 1`, `fluxApproxW θ c` is differentiable at
`u = θ` with two-sided derivative `c`. -/
theorem hasDerivAt_fluxApproxW_at_theta {θ c : ℝ} (hθ : θ ≠ 1) :
    HasDerivAt (fluxApproxW θ c) c θ := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hL : HasDerivWithinAt (fluxApproxW θ c) c (Set.Iic θ) θ := by
    have hd : HasDerivWithinAt (fun u ↦ c * u) c (Set.Iic θ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul c).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ fluxApproxW_left hu) (fluxApproxW_at_theta θ c)
  have hR_raw : HasDerivAt (fun u ↦ c * (1 - u) * (u - θ ^ 2) / (1 - θ) ^ 2) c θ := by
    have h1 : HasDerivAt (fun u ↦ 1 - u) (-1) θ := by
      simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
    have h2 : HasDerivAt (fun u ↦ u - θ ^ 2) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (θ ^ 2)
    have hmul := ((h1.const_mul c).fun_mul h2).div_const ((1 - θ) ^ 2)
    convert hmul using 1
    field_simp [h1θ]
    ring
  have hR : HasDerivWithinAt (fluxApproxW θ c) c (Set.Ici θ) θ :=
    hR_raw.hasDerivWithinAt.congr
      (fun u hu ↦ fluxApproxW_eq_right_on_Ici hθ hu)
      (fluxApproxW_eq_right_on_Ici hθ le_rfl)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

/-- Strict positivity of `fluxApproxW θ c u` on `(0, 1)` for `0 < θ < 1` and `c > 0`. -/
theorem fluxApproxW_pos {θ c u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hc : 0 < c)
    (hu₀ : 0 < u) (hu₁ : u < 1) : 0 < fluxApproxW θ c u := by
  by_cases hu : u ≤ θ
  · rw [fluxApproxW_left hu]
    exact mul_pos hc hu₀
  · push Not at hu
    rw [fluxApproxW_right hu]
    have hθ_sq : θ ^ 2 < θ := by nlinarith
    have h1u : 0 < 1 - u := sub_pos.mpr hu₁
    have huθ2 : 0 < u - θ ^ 2 := by linarith
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    positivity

/-- Piecewise trial function `s̃(u)` generated by `w̃(u)` via `s̃' = c s̃ / w̃` (Eq. 23):
`u * θ ^ ((1 - θ) / (1 + θ) - 1)` for `u ≤ θ`, and `((u - θ^2) / (1 - u)) ^ ((1 - θ) / (1 + θ))`
for `u > θ`. -/
def thresholdTrialS (θ u : ℝ) : ℝ :=
  if u ≤ θ then u * θ ^ ((1 - θ) / (1 + θ) - 1)
  else ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ))

/-- Definitional expansion of `thresholdTrialS`. -/
theorem thresholdTrialS_def (θ u : ℝ) :
    thresholdTrialS θ u =
      if u ≤ θ then u * θ ^ ((1 - θ) / (1 + θ) - 1)
      else ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ)) := by
  unfold thresholdTrialS; rfl

/-- Left branch of `thresholdTrialS` for `u ≤ θ`. -/
theorem thresholdTrialS_left {θ u : ℝ} (hu : u ≤ θ) :
    thresholdTrialS θ u = u * θ ^ ((1 - θ) / (1 + θ) - 1) := by
  unfold thresholdTrialS
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu))

/-- Right branch of `thresholdTrialS` for `θ < u`. -/
theorem thresholdTrialS_right {θ u : ℝ} (hu : θ < u) :
    thresholdTrialS θ u = ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ)) := by
  unfold thresholdTrialS
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hu) h))

/-- Value of `thresholdTrialS` at `u = θ` for `0 < θ`. -/
theorem thresholdTrialS_at_theta {θ : ℝ} (hθ₀ : 0 < θ) :
    thresholdTrialS θ θ = θ ^ ((1 - θ) / (1 + θ)) := by
  rw [thresholdTrialS_left le_rfl, Real.rpow_sub_one hθ₀.ne']
  field_simp [hθ₀.ne']

/-- Helper: right-branch power expression matches `thresholdTrialS θ u` for `θ ≤ u` when
`0 < θ < 1`. -/
private lemma thresholdTrialS_eq_right_on_Ici {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {u : ℝ} (hu : θ ≤ u) :
    thresholdTrialS θ u = ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ)) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [thresholdTrialS_at_theta hθ₀]
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.ne'
    have hq : (θ - θ ^ 2) / (1 - θ) = θ := by
      field_simp [h1θ]
    rw [hq]
  · exact thresholdTrialS_right hlt

/-- **Continuity of `s̃` at `u = θ`**: for `0 < θ < 1`, both branches of `thresholdTrialS θ`
meet continuously at `u = θ` with value `θ ^ ((1 - θ) / (1 + θ))`. -/
theorem thresholdTrialS_continuous_at_theta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ContinuousAt (thresholdTrialS θ) θ := by
  have hL_raw : ContinuousAt (fun u ↦ u * θ ^ ((1 - θ) / (1 + θ) - 1)) θ :=
    continuousAt_id.mul continuousAt_const
  have hL : ContinuousWithinAt (thresholdTrialS θ) (Set.Iic θ) θ :=
    hL_raw.continuousWithinAt.congr
      (fun u hu ↦ thresholdTrialS_left hu) (thresholdTrialS_left le_rfl)
  have hq_pos : 0 < (θ - θ ^ 2) / (1 - θ) := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hθ_sq : 0 < θ - θ ^ 2 := by nlinarith
    positivity
  have hq_cont : ContinuousAt (fun u ↦ (u - θ ^ 2) / (1 - u)) θ :=
    (continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hθ₁.ne')
  have hR_raw : ContinuousAt (fun u ↦ ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ))) θ :=
    hq_cont.rpow continuousAt_const (Or.inl hq_pos.ne')
  have hR : ContinuousWithinAt (thresholdTrialS θ) (Set.Ici θ) θ :=
    hR_raw.continuousWithinAt.congr
      (fun u hu ↦ thresholdTrialS_eq_right_on_Ici hθ₀ hθ₁ hu)
      (thresholdTrialS_eq_right_on_Ici hθ₀ hθ₁ le_rfl)
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

/-- Strict positivity of `thresholdTrialS θ u` on `(0, 1)` for `0 < θ < 1`. -/
theorem thresholdTrialS_pos {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu₀ : 0 < u) (hu₁ : u < 1) : 0 < thresholdTrialS θ u := by
  by_cases hu : u ≤ θ
  · rw [thresholdTrialS_left hu]
    exact mul_pos hu₀ (Real.rpow_pos_of_pos hθ₀ _)
  · push Not at hu
    rw [thresholdTrialS_right hu]
    have hθ_sq : θ ^ 2 < θ := by nlinarith
    have h1u : 0 < 1 - u := sub_pos.mpr hu₁
    have huθ2 : 0 < u - θ ^ 2 := by linarith
    exact Real.rpow_pos_of_pos (div_pos huθ2 h1u) _

/-- Derivative of `thresholdTrialS θ` on `(0, θ)`. -/
theorem hasDerivAt_thresholdTrialS_left {θ u : ℝ} (hu : u < θ) :
    HasDerivAt (thresholdTrialS θ) (θ ^ ((1 - θ) / (1 + θ) - 1)) u := by
  have hd : HasDerivAt (fun x ↦ x * θ ^ ((1 - θ) / (1 + θ) - 1))
      (θ ^ ((1 - θ) / (1 + θ) - 1)) u := by
    simpa using (hasDerivAt_id u).mul_const (θ ^ ((1 - θ) / (1 + θ) - 1))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hu] with x hx
  exact thresholdTrialS_left (le_of_lt hx)

/-- Derivative of `thresholdTrialS θ` on `(θ, 1)`. -/
theorem hasDerivAt_thresholdTrialS_right {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (huθ : θ < u) (hu₁ : u < 1) :
    HasDerivAt (thresholdTrialS θ)
      (((1 - θ) / (1 + θ)) * ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ) - 1) *
        ((1 - θ ^ 2) / (1 - u) ^ 2)) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have huθ2 : 0 < u - θ ^ 2 := by linarith
  have hq_pos : 0 < (u - θ ^ 2) / (1 - u) := div_pos huθ2 h1u
  have hq : HasDerivAt (fun x ↦ (x - θ ^ 2) / (1 - x)) ((1 - θ ^ 2) / (1 - u) ^ 2) u := by
    have hnum : HasDerivAt (fun x ↦ x - θ ^ 2) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (θ ^ 2)
    have hden : HasDerivAt (fun x ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    convert hnum.fun_div hden h1u.ne' using 1
    field_simp [h1u.ne']
    ring
  have hrpow : HasDerivAt (fun x ↦ ((x - θ ^ 2) / (1 - x)) ^ ((1 - θ) / (1 + θ)))
      (((1 - θ) / (1 + θ)) * ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ) - 1) *
        ((1 - θ ^ 2) / (1 - u) ^ 2)) u := by
    convert hq.rpow_const (Or.inl hq_pos.ne') (p := (1 - θ) / (1 + θ)) using 1
    ring
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds huθ] with x hx
  exact thresholdTrialS_right hx

/-- **Right-branch derivative value at `θ`**: the right-branch expression matches the left-branch
slope `θ ^ ((1 - θ) / (1 + θ) - 1)` at `u = θ`. -/
private lemma hasDerivAt_thresholdTrialS_right_at_theta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    HasDerivAt (fun u ↦ ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ)))
      (θ ^ ((1 - θ) / (1 + θ) - 1)) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hq_val : (θ - θ ^ 2) / (1 - θ) = θ := by
    field_simp [h1θ.ne']
  have hq : HasDerivAt (fun x ↦ (x - θ ^ 2) / (1 - x)) ((1 - θ ^ 2) / (1 - θ) ^ 2) θ := by
    have hnum : HasDerivAt (fun x ↦ x - θ ^ 2) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (θ ^ 2)
    have hden : HasDerivAt (fun x ↦ 1 - x) (-1) θ := by
      simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
    convert hnum.fun_div hden h1θ.ne' using 1
    field_simp [h1θ.ne']
    ring
  have hrpow : HasDerivAt (fun x ↦ ((x - θ ^ 2) / (1 - x)) ^ ((1 - θ) / (1 + θ)))
      (((1 - θ) / (1 + θ)) * ((θ - θ ^ 2) / (1 - θ)) ^ ((1 - θ) / (1 + θ) - 1) *
        ((1 - θ ^ 2) / (1 - θ) ^ 2)) θ := by
    convert hq.rpow_const (Or.inl (by rw [hq_val]; exact hθ₀.ne')) (p := (1 - θ) / (1 + θ)) using 1
    ring
  convert hrpow using 1
  rw [hq_val]
  have hfac : ((1 - θ) / (1 + θ)) * ((1 - θ ^ 2) / (1 - θ) ^ 2) = 1 := by
    field_simp [h1θ.ne', h1θ_plus.ne']
    ring
  calc
    θ ^ ((1 - θ) / (1 + θ) - 1) =
        θ ^ ((1 - θ) / (1 + θ) - 1) * (((1 - θ) / (1 + θ)) * ((1 - θ ^ 2) / (1 - θ) ^ 2)) := by
      rw [hfac, mul_one]
    _ = ((1 - θ) / (1 + θ)) * θ ^ ((1 - θ) / (1 + θ) - 1) * ((1 - θ ^ 2) / (1 - θ) ^ 2) := by
      ring

/-- **`C¹` matching of `s̃` at `u = θ`**: for `0 < θ < 1`, `thresholdTrialS θ` has two-sided
derivative `θ ^ ((1 - θ) / (1 + θ) - 1)` at `u = θ`. -/
theorem hasDerivAt_thresholdTrialS_at_theta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    HasDerivAt (thresholdTrialS θ) (θ ^ ((1 - θ) / (1 + θ) - 1)) θ := by
  have hL : HasDerivWithinAt (thresholdTrialS θ) (θ ^ ((1 - θ) / (1 + θ) - 1)) (Set.Iic θ) θ := by
    have hd : HasDerivWithinAt (fun x ↦ x * θ ^ ((1 - θ) / (1 + θ) - 1))
        (θ ^ ((1 - θ) / (1 + θ) - 1)) (Set.Iic θ) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (θ ^ ((1 - θ) / (1 + θ) - 1))).hasDerivWithinAt
    exact hd.congr (fun x hx ↦ thresholdTrialS_left hx) (thresholdTrialS_left le_rfl)
  have hR : HasDerivWithinAt (thresholdTrialS θ) (θ ^ ((1 - θ) / (1 + θ) - 1)) (Set.Ici θ) θ :=
    (hasDerivAt_thresholdTrialS_right_at_theta hθ₀ hθ₁).hasDerivWithinAt.congr
      (fun x hx ↦ thresholdTrialS_eq_right_on_Ici hθ₀ hθ₁ hx)
      (thresholdTrialS_eq_right_on_Ici hθ₀ hθ₁ le_rfl)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

/-- **`C¹` differentiability on `(0, 1)`**: for `0 < θ < 1`, `thresholdTrialS θ` is everywhere
differentiable on the entire open interval `Set.Ioo 0 1` (including `u = θ`). -/
theorem hasDerivAt_thresholdTrialS_on_Ioo {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (thresholdTrialS θ) (deriv (thresholdTrialS θ) u) u := by
  rcases lt_trichotomy u θ with huθ | rfl | huθ
  · have hd := hasDerivAt_thresholdTrialS_left huθ
    rw [hd.deriv]
    exact hd
  · have hd := hasDerivAt_thresholdTrialS_at_theta hθ₀ hθ₁
    rw [hd.deriv]
    exact hd
  · have hd := hasDerivAt_thresholdTrialS_right hθ₀ hθ₁ huθ hu.2
    rw [hd.deriv]
    exact hd

/-- Strict positivity of `deriv (thresholdTrialS θ) u` on all of `(0, 1)` for `0 < θ < 1`. -/
theorem thresholdTrialS_deriv_pos {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (thresholdTrialS θ) u := by
  rcases lt_trichotomy u θ with huθ | rfl | huθ
  · rw [(hasDerivAt_thresholdTrialS_left huθ).deriv]
    exact Real.rpow_pos_of_pos hθ₀ _
  · rw [(hasDerivAt_thresholdTrialS_at_theta hθ₀ hθ₁).deriv]
    exact Real.rpow_pos_of_pos hθ₀ _
  · rw [(hasDerivAt_thresholdTrialS_right hθ₀ hθ₁ huθ hu.2).deriv]
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    have h1θ_plus : 0 < 1 + θ := by linarith
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hθ_sq : θ ^ 2 < θ := by nlinarith
    have huθ2 : 0 < u - θ ^ 2 := by linarith
    have h1θ2 : 0 < 1 - θ ^ 2 := by nlinarith
    have hq : 0 < (u - θ ^ 2) / (1 - u) := div_pos huθ2 h1u
    have hrpow : 0 < ((u - θ ^ 2) / (1 - u)) ^ ((1 - θ) / (1 + θ) - 1) :=
      Real.rpow_pos_of_pos hq _
    positivity

/-- **Trial-function ODE**: for `0 < θ < 1`, `c ≠ 0`, and all `u ∈ (0, 1)` (including `u = θ`),
`s̃` satisfies `s̃'(u) = c * s̃(u) / w̃(u)`. -/
theorem deriv_thresholdTrialS_eq_ode {θ c u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hc : c ≠ 0)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (thresholdTrialS θ) u = c * thresholdTrialS θ u / fluxApproxW θ c u := by
  rcases lt_trichotomy u θ with huθ | rfl | huθ
  · rw [(hasDerivAt_thresholdTrialS_left huθ).deriv,
      thresholdTrialS_left huθ.le, fluxApproxW_left huθ.le]
    field_simp [hc, hu.1.ne']
  · rw [(hasDerivAt_thresholdTrialS_at_theta hθ₀ hθ₁).deriv,
      thresholdTrialS_left le_rfl, fluxApproxW_at_theta]
    field_simp [hc, hθ₀.ne']
  · rw [(hasDerivAt_thresholdTrialS_right hθ₀ hθ₁ huθ hu.2).deriv,
      thresholdTrialS_right huθ, fluxApproxW_right huθ]
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hθ_sq : θ ^ 2 < θ := by nlinarith
    have huθ2 : 0 < u - θ ^ 2 := by linarith
    have hq_pos : 0 < (u - θ ^ 2) / (1 - u) := div_pos huθ2 h1u
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.ne'
    have h1θ_plus : 1 + θ ≠ 0 := by linarith
    rw [Real.rpow_sub_one hq_pos.ne']
    field_simp [hc, h1u.ne', huθ2.ne', h1θ, h1θ_plus]
    ring

/-! ### Hypergeometric Variational Lower Bound and Errata Witness -/

/-- First Gauss hypergeometric factor `H₁(θ) = ₂F₁(-2θ/(θ+1), (θ+3)/(θ+1); 2 + 2/(θ+1); 1/(θ+1))`
in Eq. (24). -/
def thresholdH1 (θ : ℝ) : ℝ :=
  ordinaryHypergeometric (-2 * θ / (θ + 1)) ((θ + 3) / (θ + 1))
    (2 + 2 / (θ + 1)) (1 / (θ + 1))

/-- Definitional expansion of `thresholdH1`. -/
theorem thresholdH1_def (θ : ℝ) :
    thresholdH1 θ =
      ordinaryHypergeometric (-2 * θ / (θ + 1)) ((θ + 3) / (θ + 1))
        (2 + 2 / (θ + 1)) (1 / (θ + 1)) := by
  unfold thresholdH1; rfl

/-- Second Gauss hypergeometric factor `H₂(θ) = ₂F₁((θ+3)/(θ+1), 2/(θ+1) - 1; 2 + 2/(θ+1); 1/(θ+1))`
in Eq. (24). -/
def thresholdH2 (θ : ℝ) : ℝ :=
  ordinaryHypergeometric ((θ + 3) / (θ + 1)) (2 / (θ + 1) - 1)
    (2 + 2 / (θ + 1)) (1 / (θ + 1))

/-- Definitional expansion of `thresholdH2`. -/
theorem thresholdH2_def (θ : ℝ) :
    thresholdH2 θ =
      ordinaryHypergeometric ((θ + 3) / (θ + 1)) (2 / (θ + 1) - 1)
        (2 + 2 / (θ + 1)) (1 / (θ + 1)) := by
  unfold thresholdH2; rfl

/-- Third Gauss hypergeometric factor `H₃(θ) = ₂F₁((θ+3)/(θ+1), 2/(θ+1) - 3; 2 + 2/(θ+1); 1/(θ+1))`
in Eq. (24). -/
def thresholdH3 (θ : ℝ) : ℝ :=
  ordinaryHypergeometric ((θ + 3) / (θ + 1)) (2 / (θ + 1) - 3)
    (2 + 2 / (θ + 1)) (1 / (θ + 1))

/-- Definitional expansion of `thresholdH3`. -/
theorem thresholdH3_def (θ : ℝ) :
    thresholdH3 θ =
      ordinaryHypergeometric ((θ + 3) / (θ + 1)) (2 / (θ + 1) - 3)
        (2 + 2 / (θ + 1)) (1 / (θ + 1)) := by
  unfold thresholdH3; rfl

/-- Helper: shared Gamma prefactor `Γ(2 + 2/(θ+1)) / (Γ((θ+3)/(θ+1)) * Γ(1)) = (θ + 3) / (θ + 1)`
for `0 < θ`. -/
private lemma threshold_gamma_ratio {θ : ℝ} (hθ₀ : 0 < θ) :
    Real.Gamma (2 + 2 / (θ + 1)) /
        (Real.Gamma ((θ + 3) / (θ + 1)) * Real.Gamma ((2 + 2 / (θ + 1)) - (θ + 3) / (θ + 1))) =
      (θ + 3) / (θ + 1) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have ha_pos : 0 < (θ + 3) / (θ + 1) := by positivity
  rw [show (2 + 2 / (θ + 1)) - (θ + 3) / (θ + 1) = 1 by field_simp [hθ1]; ring,
    Real.Gamma_one, mul_one,
    show 2 + 2 / (θ + 1) = (θ + 3) / (θ + 1) + 1 by field_simp [hθ1]; ring,
    Real.Gamma_add_one ha_pos.ne']
  exact mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha_pos).ne'

/-- Helper: general Euler integral specialization for `₂F₁((θ+3)/(θ+1), b; 2 + 2/(θ+1); 1/(θ+1))`
when `0 < θ < 1`. -/
private lemma threshold_euler_integral_general {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (b : ℝ) :
    ordinaryHypergeometric ((θ + 3) / (θ + 1)) b (2 + 2 / (θ + 1)) (1 / (θ + 1)) =
      ((θ + 3) / (θ + 1)) *
        ∫ t in (0 : ℝ)..1,
          t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (-b) := by
  have hθ1 : 0 < θ + 1 := by linarith
  have ha : 0 < (θ + 3) / (θ + 1) := by positivity
  have hac : (θ + 3) / (θ + 1) < 2 + 2 / (θ + 1) := by
    rw [show 2 + 2 / (θ + 1) = (θ + 3) / (θ + 1) + 1 by field_simp [hθ1.ne']; ring]; linarith
  have hx : |1 / (θ + 1)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hθ1]; linarith
  rw [Real.ordinaryHypergeometric_eq_euler_integral b ha hac hx, threshold_gamma_ratio hθ₀]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (θ + 3) / (θ + 1) - 1 = 1 + (1 - θ) / (1 + θ) by field_simp [hθ1.ne']; ring,
    show (2 + 2 / (θ + 1)) - (θ + 3) / (θ + 1) - 1 = 0 by field_simp [hθ1.ne']; ring,
    Real.rpow_zero, mul_one, one_div_mul_eq_div]

/-- Euler integral representation of `thresholdH1 θ` for `0 < θ < 1`. -/
theorem thresholdH1_eq_euler_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    thresholdH1 θ =
      ((θ + 3) / (θ + 1)) *
        ∫ t in (0 : ℝ)..1,
          t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (1 - (1 - θ) / (1 + θ)) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  rw [thresholdH1_def, ordinaryHypergeometric_symm,
    threshold_euler_integral_general hθ₀ hθ₁ (-2 * θ / (θ + 1)),
    show -(-2 * θ / (θ + 1)) = 1 - (1 - θ) / (1 + θ) by (field_simp [hθ1]; ring)]

/-- Euler integral representation of `thresholdH2 θ` for `0 < θ < 1`. -/
theorem thresholdH2_eq_euler_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    thresholdH2 θ =
      ((θ + 3) / (θ + 1)) *
        ∫ t in (0 : ℝ)..1,
          t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (-((1 - θ) / (1 + θ))) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  rw [thresholdH2_def, threshold_euler_integral_general hθ₀ hθ₁ (2 / (θ + 1) - 1),
    show -(2 / (θ + 1) - 1) = -((1 - θ) / (1 + θ)) by (field_simp [hθ1]; ring)]

/-- Euler integral representation of `thresholdH3 θ` for `0 < θ < 1`. -/
theorem thresholdH3_eq_euler_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    thresholdH3 θ =
      ((θ + 3) / (θ + 1)) *
        ∫ t in (0 : ℝ)..1,
          t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (2 - (1 - θ) / (1 + θ)) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  rw [thresholdH3_def, threshold_euler_integral_general hθ₀ hθ₁ (2 / (θ + 1) - 3),
    show -(2 / (θ + 1) - 3) = 2 - (1 - θ) / (1 + θ) by (field_simp [hθ1]; ring)]

/-- Helper: positivity of `∫ t in 0..1, t ^ p * (1 - t / (θ + 1)) ^ q` when `0 < θ` and
`0 ≤ p`. -/
private lemma threshold_euler_factor_integral_pos {θ p q : ℝ} (hθ₀ : 0 < θ) (hp : 0 ≤ p) :
    0 < ∫ t in (0 : ℝ)..1, t ^ p * (1 - t / (θ + 1)) ^ q := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hpos : ∀ t : ℝ, t ≤ 1 → 0 < 1 - t / (θ + 1) := fun t ht ↦ by
    have : t / (θ + 1) < 1 := (div_lt_iff₀ hθ1).mpr (by linarith)
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * (1 - t / (θ + 1)) ^ q) (Set.Icc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp).continuousOn.mul
      (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_id.div_const (θ + 1))).continuousOn
        fun t ht ↦ Or.inl (hpos t ht.2).ne')
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1.le p) (Real.rpow_nonneg (hpos t ht.2).le q))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) p)
        (Real.rpow_pos_of_pos (hpos (1 / 2) (by norm_num)) q)⟩

/-- Strict positivity of `thresholdH1 θ` for `0 < θ < 1`. -/
theorem thresholdH1_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) : 0 < thresholdH1 θ := by
  rw [thresholdH1_eq_euler_integral hθ₀ hθ₁]
  have hα : 0 < (1 - θ) / (1 + θ) := div_pos (sub_pos.mpr hθ₁) (by linarith)
  exact mul_pos (by positivity) (threshold_euler_factor_integral_pos hθ₀ (by linarith))

/-- Strict positivity of `thresholdH2 θ` for `0 < θ < 1`. -/
theorem thresholdH2_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) : 0 < thresholdH2 θ := by
  rw [thresholdH2_eq_euler_integral hθ₀ hθ₁]
  have hα : 0 < (1 - θ) / (1 + θ) := div_pos (sub_pos.mpr hθ₁) (by linarith)
  exact mul_pos (by positivity) (threshold_euler_factor_integral_pos hθ₀ (by linarith))

/-- Strict positivity of `thresholdH3 θ` for `0 < θ < 1`. -/
theorem thresholdH3_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) : 0 < thresholdH3 θ := by
  rw [thresholdH3_eq_euler_integral hθ₀ hθ₁]
  have hα : 0 < (1 - θ) / (1 + θ) := div_pos (sub_pos.mpr hθ₁) (by linarith)
  exact mul_pos (by positivity) (threshold_euler_factor_integral_pos hθ₀ (by linarith))

/-- Helper: continuous formula matching `1 / deriv (thresholdTrialS θ) u` on `(θ, 1)`. -/
private def thresholdDenRight (θ u : ℝ) : ℝ :=
  ((1 - u) ^ (1 + (1 - θ) / (1 + θ)) / (1 - θ) ^ 2) *
    (u - θ ^ 2) ^ (1 - (1 - θ) / (1 + θ))

private lemma thresholdDenRight_eq_inv_deriv {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (huθ : θ < u) (hu₁ : u < 1) :
    1 / deriv (thresholdTrialS θ) u = thresholdDenRight θ u := by
  rw [(hasDerivAt_thresholdTrialS_right hθ₀ hθ₁ huθ hu₁).deriv]
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have huθ2 : 0 < u - θ ^ 2 := by linarith
  have hq_pos : 0 < (u - θ ^ 2) / (1 - u) := div_pos huθ2 h1u
  have hα_prod : α * (1 - θ ^ 2) = (1 - θ) ^ 2 := by
    dsimp [α]; field_simp [h1θ_plus.ne']; ring
  rw [Real.rpow_sub_one hq_pos.ne', Real.div_rpow huθ2.le h1u.le]
  dsimp [thresholdDenRight]
  rw [show ((1 - θ) / (1 + θ)) = α from rfl,
    Real.rpow_sub huθ2 (1 : ℝ) α, Real.rpow_one,
    Real.rpow_add h1u (1 : ℝ) α, Real.rpow_one]
  have h1u_rpow : (1 - u) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1u α).ne'
  have huθ2_rpow : (u - θ ^ 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos huθ2 α).ne'
  have hα_ne : α ≠ 0 := div_ne_zero h1θ.ne' h1θ_plus.ne'
  have h1θ2_ne : 1 - θ ^ 2 ≠ 0 := by nlinarith
  dsimp [α] at hα_prod ⊢
  field_simp [h1u.ne', huθ2.ne', h1u_rpow, huθ2_rpow, hα_ne, h1θ2_ne, h1θ.ne', h1θ_plus.ne']
  ring

private lemma thresholdDenRight_subst {θ t : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1 - θ) * thresholdDenRight θ (1 - (1 - θ) * t) =
      (1 - θ) * (1 + θ) ^ (1 - (1 - θ) / (1 + θ)) *
        (t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (1 - (1 - θ) / (1 + θ))) := by
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have h1_sub : 1 - (1 - (1 - θ) * t) = (1 - θ) * t := by ring
  have h_sub_sq : 1 - (1 - θ) * t - θ ^ 2 =
      ((1 - θ) * (1 + θ)) * (1 - t / (θ + 1)) := by
    field_simp [show θ + 1 ≠ 0 by linarith]; ring
  have h1t_theta : 0 < 1 - t / (θ + 1) := by
    have : t / (θ + 1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  dsimp [thresholdDenRight]
  rw [show (1 - θ) / (1 + θ) = α from rfl, h1_sub, h_sub_sq,
    Real.mul_rpow h1θ.le ht₀.le,
    Real.mul_rpow (mul_nonneg h1θ.le h1θ_plus.le) h1t_theta.le,
    Real.mul_rpow h1θ.le h1θ_plus.le,
    Real.rpow_add h1θ (1 : ℝ) α, Real.rpow_one,
    Real.rpow_sub h1θ (1 : ℝ) α, Real.rpow_one]
  have h1θ_rpow : (1 - θ) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1θ α).ne'
  field_simp [h1θ.ne', h1θ_rpow]

/-- Helper: two functions equal on `Set.Ioo a b` agree a.e. as implications from `Set.uIoc a b`
when `a ≤ b`. -/
private lemma ae_uIoc_eq_of_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ u ∈ Set.Ioo a b, f u = g u) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → f u = g u := by
  refine ae_iff.mpr (measure_mono_null (fun u hu ↦ ?_) (measure_singleton (b : ℝ)))
  simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hab, mem_Ioc] at hu
  rcases eq_or_lt_of_le hu.1.2 with rfl | hlt
  · exact mem_singleton _
  · exact False.elim (hu.2 (hfg u ⟨hu.1.1, hlt⟩))

/-- Helper: `1 / deriv (thresholdTrialS θ) u = θ ^ (1 - α)` for `u < θ`. -/
private lemma thresholdTrialS_inv_deriv_left {θ u : ℝ} (hθ₀ : 0 < θ) (huθ : u < θ) :
    1 / deriv (thresholdTrialS θ) u = θ ^ (1 - (1 - θ) / (1 + θ)) := by
  rw [(hasDerivAt_thresholdTrialS_left huθ).deriv,
    Real.rpow_sub hθ₀ (1 : ℝ) ((1 - θ) / (1 + θ)),
    Real.rpow_sub hθ₀ ((1 - θ) / (1 + θ)) (1 : ℝ), Real.rpow_one]
  field_simp [hθ₀.ne', (Real.rpow_pos_of_pos hθ₀ ((1 - θ) / (1 + θ))).ne']

/-- Helper: interval integrability of `1 / deriv (thresholdTrialS θ)` on `0..θ` and `θ..1`. -/
private lemma thresholdTrialS_inv_deriv_integrable_split {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    IntervalIntegrable (fun u ↦ 1 / deriv (thresholdTrialS θ) u) volume 0 θ ∧
      IntervalIntegrable (fun u ↦ 1 / deriv (thresholdTrialS θ) u) volume θ 1 := by
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos h1θ h1θ_plus
  have hα_lt1 : α < 1 := (div_lt_one h1θ_plus).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_const (c := θ ^ (1 - α))).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_Ioo hθ₀.le fun u hu ↦ (thresholdTrialS_inv_deriv_left hθ₀ hu.2).symm
  · have hcont_denR : ContinuousOn (thresholdDenRight θ) (Set.Icc θ 1) := by
      unfold thresholdDenRight
      refine (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith)).div_const _).continuousOn.mul ?_
      exact ((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousOn
    refine (hcont_denR.intervalIntegrable_of_Icc hθ₁.le).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_Ioo hθ₁.le fun u hu ↦
      (thresholdDenRight_eq_inv_deriv hθ₀ hθ₁ hu.1 hu.2).symm

/-- Helper: left piece of the denominator integral `∫₀^θ (1 / s̃'(u)) du = θ ^ (2 - α)`. -/
private lemma thresholdTrialS_inv_deriv_integral_left {θ : ℝ} (hθ₀ : 0 < θ) :
    (∫ u in (0 : ℝ)..θ, 1 / deriv (thresholdTrialS θ) u) = θ ^ (2 - (1 - θ) / (1 + θ)) := by
  set α := (1 - θ) / (1 + θ)
  have hcongr : (∫ u in (0 : ℝ)..θ, 1 / deriv (thresholdTrialS θ) u) =
      ∫ _ in (0 : ℝ)..θ, θ ^ (1 - α) :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_eq_of_Ioo hθ₀.le fun u hu ↦ thresholdTrialS_inv_deriv_left hθ₀ hu.2)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    show 2 - α = 1 + (1 - α) by ring, Real.rpow_add hθ₀ (1 : ℝ) (1 - α), Real.rpow_one]

/-- **Denominator integral in Eq. (24)**: for `0 < θ < 1`,
`∫₀¹ (1 / s̃'(u)) du = θ^(2 - α) + ((1 - θ) * (1 + θ)^(2 - α) / (θ + 3)) * H₁(θ)`
where `α = (1 - θ) / (1 + θ)`. -/
theorem thresholdTrialS_inv_deriv_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∫ u in (0 : ℝ)..1, 1 / deriv (thresholdTrialS θ) u) =
      θ ^ (2 - (1 - θ) / (1 + θ)) +
        ((1 - θ) * (1 + θ) ^ (2 - (1 - θ) / (1 + θ)) / (θ + 3)) * thresholdH1 θ := by
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  obtain ⟨hint_left, hint_right⟩ := thresholdTrialS_inv_deriv_integrable_split hθ₀ hθ₁
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    thresholdTrialS_inv_deriv_integral_left hθ₀]
  have hval_right : (∫ u in θ..1, 1 / deriv (thresholdTrialS θ) u) =
      ((1 - θ) * (1 + θ) ^ (2 - α) / (θ + 3)) * thresholdH1 θ := by
    have hcongr1 : (∫ u in θ..1, 1 / deriv (thresholdTrialS θ) u) =
        ∫ u in θ..1, thresholdDenRight θ u :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_eq_of_Ioo hθ₁.le fun u hu ↦ thresholdDenRight_eq_inv_deriv hθ₀ hθ₁ hu.1 hu.2)
    rw [hcongr1]
    have hsubst := intervalIntegral.mul_integral_comp_sub_mul
      (f := thresholdDenRight θ) (a := (0 : ℝ)) (b := 1) (c := 1 - θ) (d := 1)
    simp only [mul_one, mul_zero, sub_zero, sub_sub_self] at hsubst
    rw [← hsubst, ← intervalIntegral.integral_const_mul]
    have hcongr2 : (∫ t in (0 : ℝ)..1, (1 - θ) * thresholdDenRight θ (1 - (1 - θ) * t)) =
        ∫ t in (0 : ℝ)..1, (1 - θ) * (1 + θ) ^ (1 - α) *
          (t ^ (1 + α) * (1 - t / (θ + 1)) ^ (1 - α)) :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_eq_of_Ioo zero_le_one fun t ht ↦ thresholdDenRight_subst hθ₀ hθ₁ ht.1 ht.2)
    have hθ3 : θ + 3 ≠ 0 := by linarith
    have hI1 : (∫ t in (0 : ℝ)..1, t ^ (1 + α) * (1 - t / (θ + 1)) ^ (1 - α)) =
        ((θ + 1) / (θ + 3)) * thresholdH1 θ := by
      rw [thresholdH1_eq_euler_integral hθ₀ hθ₁, ← mul_assoc,
        show ((θ + 1) / (θ + 3)) * ((θ + 3) / (θ + 1)) = 1 by field_simp [h1θ_plus.ne', hθ3],
        one_mul]
    rw [hcongr2, intervalIntegral.integral_const_mul, hI1,
      show (1 + θ) ^ (2 - α) = (1 + θ) ^ (1 - α) * (1 + θ) by
        rw [show 2 - α = (1 - α) + 1 by ring, Real.rpow_add h1θ_plus (1 - α) 1, Real.rpow_one]]
    field_simp [h1θ_plus.ne', hθ3]
    ring
  rw [hval_right]

/-- Strict positivity of the denominator integral for `0 < θ < 1`. -/
theorem thresholdTrialS_inv_deriv_integral_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < ∫ u in (0 : ℝ)..1, 1 / deriv (thresholdTrialS θ) u := by
  rw [thresholdTrialS_inv_deriv_integral hθ₀ hθ₁]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hH1 : 0 < thresholdH1 θ := thresholdH1_pos hθ₀ hθ₁
  have h1 : 0 < θ ^ (2 - (1 - θ) / (1 + θ)) := Real.rpow_pos_of_pos hθ₀ _
  have h2 : 0 < ((1 - θ) * (1 + θ) ^ (2 - (1 - θ) / (1 + θ)) / (θ + 3)) * thresholdH1 θ := by
    have : 0 < (1 + θ) ^ (2 - (1 - θ) / (1 + θ)) := Real.rpow_pos_of_pos h1θ_plus _
    positivity
  linarith

/-- Helper: continuous formula matching
`unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u` on `(θ, 1)`. -/
private def thresholdNumRight (θ u : ℝ) : ℝ :=
  u * (u - θ) * (1 - u) ^ (1 + (1 - θ) / (1 + θ)) * (u - θ ^ 2) ^ (-((1 - θ) / (1 + θ)))

private lemma thresholdNumRight_eq_integrand {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (huθ : θ < u) (hu₁ : u < 1) :
    unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u = thresholdNumRight θ u := by
  rw [unitLogistic_def, thresholdDiffusion_of_ge huθ.le, thresholdTrialS_right huθ]
  set α := (1 - θ) / (1 + θ)
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have huθ2 : 0 < u - θ ^ 2 := by linarith
  rw [Real.div_rpow huθ2.le h1u.le]
  dsimp [thresholdNumRight]
  rw [show (1 - θ) / (1 + θ) = α from rfl,
    Real.rpow_neg huθ2.le α, Real.rpow_add h1u (1 : ℝ) α, Real.rpow_one]
  have h1u_rpow : (1 - u) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1u α).ne'
  have huθ2_rpow : (u - θ ^ 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos huθ2 α).ne'
  field_simp [h1u_rpow, huθ2_rpow]

private lemma thresholdNumRight_subst {θ t : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1 - θ) * thresholdNumRight θ (1 - (1 - θ) * t) =
      ((1 - θ) ^ 3 * (1 + θ) ^ (-((1 - θ) / (1 + θ)))) *
        (-θ ^ 3 * (t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (-((1 - θ) / (1 + θ)))) +
          θ * (2 * θ ^ 2 + θ - 1) *
            (t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (1 - (1 - θ) / (1 + θ))) +
          (1 - θ) * (θ + 1) ^ 2 *
            (t ^ (1 + (1 - θ) / (1 + θ)) * (1 - t / (θ + 1)) ^ (2 - (1 - θ) / (1 + θ)))) := by
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hθ1_ne : θ + 1 ≠ 0 := by linarith
  have h1t_theta : 0 < 1 - t / (θ + 1) := by
    have : t / (θ + 1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have h1_sub : 1 - (1 - (1 - θ) * t) = (1 - θ) * t := by ring
  have h_sub_θ : 1 - (1 - θ) * t - θ = (1 - θ) * (1 - t) := by ring
  have h_sub_sq : 1 - (1 - θ) * t - θ ^ 2 =
      ((1 - θ) * (1 + θ)) * (1 - t / (θ + 1)) := by
    field_simp [hθ1_ne]
    ring
  dsimp [thresholdNumRight]
  rw [show (1 - θ) / (1 + θ) = α from rfl, h1_sub, h_sub_θ, h_sub_sq,
    Real.mul_rpow h1θ.le ht₀.le,
    Real.mul_rpow (mul_nonneg h1θ.le h1θ_plus.le) h1t_theta.le,
    Real.mul_rpow h1θ.le h1θ_plus.le,
    Real.rpow_add h1θ (1 : ℝ) α, Real.rpow_one,
    Real.rpow_add ht₀ (1 : ℝ) α, Real.rpow_one,
    Real.rpow_neg h1θ.le α, Real.rpow_neg h1θ_plus.le α,
    Real.rpow_sub h1t_theta (1 : ℝ) α, Real.rpow_one,
    Real.rpow_sub h1t_theta (2 : ℝ) α, Real.rpow_two]
  have hpoly : (1 - (1 - θ) * t) * (1 - t) =
      -θ ^ 3 + θ * (2 * θ ^ 2 + θ - 1) * (1 - t / (θ + 1)) +
        (1 - θ) * (θ + 1) ^ 2 * (1 - t / (θ + 1)) ^ 2 := by
    field_simp [hθ1_ne]
    ring
  have h1θ_rpow : (1 - θ) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1θ α).ne'
  calc
    (1 - θ) * ((1 - (1 - θ) * t) * ((1 - θ) * (1 - t)) *
        ((1 - θ) * (1 - θ) ^ α * (t * t ^ α)) *
        (((1 - θ) ^ α)⁻¹ * ((1 + θ) ^ α)⁻¹ * (1 - t / (θ + 1)) ^ (-α)))
      = (1 - θ) ^ 3 * ((1 + θ) ^ α)⁻¹ * t ^ α * (1 - t / (θ + 1)) ^ (-α) *
          (t * ((1 - (1 - θ) * t) * (1 - t))) := by
        field_simp [h1θ_rpow]
    _ = (1 - θ) ^ 3 * ((1 + θ) ^ α)⁻¹ * t ^ α * (1 - t / (θ + 1)) ^ (-α) *
          (t * (-θ ^ 3 + θ * (2 * θ ^ 2 + θ - 1) * (1 - t / (θ + 1)) +
            (1 - θ) * (θ + 1) ^ 2 * (1 - t / (θ + 1)) ^ 2)) := by
        rw [hpoly]
    _ = ((1 - θ) ^ 3 * ((1 + θ) ^ α)⁻¹) *
          (-θ ^ 3 * (t * t ^ α * (1 - t / (θ + 1)) ^ (-α)) +
            θ * (2 * θ ^ 2 + θ - 1) *
              (t * t ^ α * ((1 - t / (θ + 1)) / (1 - t / (θ + 1)) ^ α)) +
            (1 - θ) * (θ + 1) ^ 2 *
              (t * t ^ α * ((1 - t / (θ + 1)) ^ 2 / (1 - t / (θ + 1)) ^ α))) := by
        rw [Real.rpow_neg h1t_theta.le α]
        ring

/-- Helper: `ContinuousOn (thresholdNumRight θ) (Set.Icc θ 1)` for `0 < θ < 1`. -/
private lemma thresholdNumRight_continuousOn {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ContinuousOn (thresholdNumRight θ) (Set.Icc θ 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hα_pos : 0 < (1 - θ) / (1 + θ) := div_pos h1θ h1θ_plus
  unfold thresholdNumRight
  have h1 : ContinuousOn (fun u : ℝ ↦ u * (u - θ) * (1 - u) ^ (1 + (1 - θ) / (1 + θ)))
      (Set.Icc θ 1) :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).mul
      ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith))).continuousOn
  have h2 : ContinuousOn (fun u : ℝ ↦ (u - θ ^ 2) ^ (-((1 - θ) / (1 + θ)))) (Set.Icc θ 1) := by
    refine ContinuousOn.rpow_const (continuous_id.sub continuous_const).continuousOn
      fun u hu ↦ Or.inl ?_
    have hθ_sq : θ ^ 2 < θ := by nlinarith
    linarith [hu.1]
  exact h1.mul h2

/-- Helper: interval integrability of `unitLogistic * thresholdDiffusion θ / thresholdTrialS θ` on
`0..θ` and `θ..1` for `0 < θ < 1`. -/
private lemma thresholdTrialS_numerator_integrable_split {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    IntervalIntegrable
        (fun u ↦ unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) volume 0 θ ∧
      IntervalIntegrable
        (fun u ↦ unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) volume θ 1 := by
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_Ioo hθ₀.le fun u hu ↦ by
      rw [thresholdDiffusion_of_le hu.2.le, mul_zero, zero_div]
  · refine ((thresholdNumRight_continuousOn hθ₀ hθ₁).intervalIntegrable_of_Icc hθ₁.le).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_Ioo hθ₁.le fun u hu ↦
      (thresholdNumRight_eq_integrand hθ₀ hθ₁ hu.1 hu.2).symm

/-- Helper: the numerator integral on `0..1` reduces to `∫ u in θ..1, thresholdNumRight θ u`. -/
private lemma thresholdTrialS_num_eq_numRight_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∫ u in (0 : ℝ)..1, unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) =
      ∫ u in θ..1, thresholdNumRight θ u := by
  obtain ⟨hint_left, hint_right⟩ := thresholdTrialS_numerator_integrable_split hθ₀ hθ₁
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hval_left :
      (∫ u in (0 : ℝ)..θ, unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) = 0 := by
    have hcongr : (∫ u in (0 : ℝ)..θ,
        unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) =
        ∫ _ in (0 : ℝ)..θ, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_eq_of_Ioo hθ₀.le fun u hu ↦ by
          rw [thresholdDiffusion_of_le hu.2.le, mul_zero, zero_div])
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hval_left, zero_add]
  exact intervalIntegral.integral_congr_ae
    (ae_uIoc_eq_of_Ioo hθ₁.le fun u hu ↦ thresholdNumRight_eq_integrand hθ₀ hθ₁ hu.1 hu.2)

/-- **Numerator integral in Eq. (24)**: for `0 < θ < 1`,
`∫₀¹ (f(u) * D(u) / s̃(u)) du` equals
`((1 - θ)^3 * (1 + θ)^(1 - α) / (θ + 3)) * (-θ^3 H₂(θ) + θ(2θ^2 + θ - 1) H₁(θ) +`
`(1 - θ)(θ + 1)^2 H₃(θ))`. -/
theorem thresholdTrialS_numerator_integral {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∫ u in (0 : ℝ)..1, unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) =
      ((1 - θ) ^ 3 * (1 + θ) ^ (1 - (1 - θ) / (1 + θ)) / (θ + 3)) *
        (-θ ^ 3 * thresholdH2 θ + θ * (2 * θ ^ 2 + θ - 1) * thresholdH1 θ +
          (1 - θ) * (θ + 1) ^ 2 * thresholdH3 θ) := by
  set α := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos h1θ h1θ_plus
  rw [thresholdTrialS_num_eq_numRight_integral hθ₀ hθ₁]
  have hsubst := intervalIntegral.mul_integral_comp_sub_mul
    (f := thresholdNumRight θ) (a := (0 : ℝ)) (b := 1) (c := 1 - θ) (d := 1)
  simp only [mul_one, mul_zero, sub_zero, sub_sub_self] at hsubst
  rw [← hsubst, ← intervalIntegral.integral_const_mul]
  let g2 : ℝ → ℝ := fun t ↦ t ^ (1 + α) * (1 - t / (θ + 1)) ^ (-α)
  let g1 : ℝ → ℝ := fun t ↦ t ^ (1 + α) * (1 - t / (θ + 1)) ^ (1 - α)
  let g3 : ℝ → ℝ := fun t ↦ t ^ (1 + α) * (1 - t / (θ + 1)) ^ (2 - α)
  have hcont_g : ∀ q : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ (1 + α) * (1 - t / (θ + 1)) ^ q)
      (Set.Icc 0 1) := fun q ↦ by
    refine (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn.mul ?_
    refine ContinuousOn.rpow_const
      (continuous_const.sub (continuous_id.div_const (θ + 1))).continuousOn fun t ht ↦ Or.inl ?_
    have : t / (θ + 1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith [ht.2])
    linarith
  have hg2 : IntervalIntegrable g2 volume 0 1 :=
    (hcont_g (-α)).intervalIntegrable_of_Icc zero_le_one
  have hg1 : IntervalIntegrable g1 volume 0 1 :=
    (hcont_g (1 - α)).intervalIntegrable_of_Icc zero_le_one
  have hg3 : IntervalIntegrable g3 volume 0 1 :=
    (hcont_g (2 - α)).intervalIntegrable_of_Icc zero_le_one
  have hcongr2 : (∫ t in (0 : ℝ)..1, (1 - θ) * thresholdNumRight θ (1 - (1 - θ) * t)) =
      ∫ t in (0 : ℝ)..1, ((1 - θ) ^ 3 * (1 + θ) ^ (-α)) *
        (-θ ^ 3 * g2 t + θ * (2 * θ ^ 2 + θ - 1) * g1 t + (1 - θ) * (θ + 1) ^ 2 * g3 t) :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_eq_of_Ioo zero_le_one fun t ht ↦ thresholdNumRight_subst hθ₀ hθ₁ ht.1 ht.2)
  rw [hcongr2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hg2.const_mul _).add (hg1.const_mul _)) (hg3.const_mul _),
    intervalIntegral.integral_add (hg2.const_mul _) (hg1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hθ3 : θ + 3 ≠ 0 := by linarith
  have hcancel : ((θ + 1) / (θ + 3)) * ((θ + 3) / (θ + 1)) = 1 := by
    field_simp [h1θ_plus.ne', hθ3]
  have hI1 : (∫ t in (0 : ℝ)..1, g1 t) = ((θ + 1) / (θ + 3)) * thresholdH1 θ := by
    rw [thresholdH1_eq_euler_integral hθ₀ hθ₁, ← mul_assoc, hcancel, one_mul]
  have hI2 : (∫ t in (0 : ℝ)..1, g2 t) = ((θ + 1) / (θ + 3)) * thresholdH2 θ := by
    rw [thresholdH2_eq_euler_integral hθ₀ hθ₁, ← mul_assoc, hcancel, one_mul]
  have hI3 : (∫ t in (0 : ℝ)..1, g3 t) = ((θ + 1) / (θ + 3)) * thresholdH3 θ := by
    rw [thresholdH3_eq_euler_integral hθ₀ hθ₁, ← mul_assoc, hcancel, one_mul]
  rw [hI1, hI2, hI3, show (1 + θ) ^ (1 - α) = (1 + θ) ^ (-α) * (1 + θ) by
    rw [show 1 - α = (-α) + 1 by ring, Real.rpow_add h1θ_plus (-α) 1, Real.rpow_one]]
  field_simp [h1θ_plus.ne', hθ3]
  ring

/-- Strict positivity of the numerator integral for `0 < θ < 1`. -/
theorem thresholdTrialS_numerator_integral_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < ∫ u in (0 : ℝ)..1, unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u := by
  rw [thresholdTrialS_num_eq_numRight_integral hθ₀ hθ₁]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have hα_nonneg : 0 ≤ (1 - θ) / (1 + θ) := by positivity
  have hmid : (θ + 1) / 2 ∈ Set.Icc θ 1 := ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_pos hθ₁ (thresholdNumRight_continuousOn hθ₀ hθ₁)
    (fun u hu ↦ ?_) ⟨(θ + 1) / 2, hmid, ?_⟩
  · unfold thresholdNumRight
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr hu.1.le))
      (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
      (Real.rpow_nonneg (by linarith [hu.1]) _)
  · unfold thresholdNumRight
    have h1 : 0 < (θ + 1) / 2 := by linarith
    have h2 : 0 < (θ + 1) / 2 - θ := by linarith
    have h3 : 0 < 1 - (θ + 1) / 2 := by linarith
    have h4 : 0 < (θ + 1) / 2 - θ ^ 2 := by linarith
    positivity

/-- Positive-real repaired hypergeometric variational quotient `variationalQuotient D f s̃`
from Eq. (24) for `0 < θ < 1`. -/
def thresholdHypergeomBound (θ : ℝ) : ℝ :=
  (((1 - θ) ^ 3 * (1 + θ) ^ (1 - (1 - θ) / (1 + θ)) / (θ + 3)) *
    (-θ ^ 3 * thresholdH2 θ + θ * (2 * θ ^ 2 + θ - 1) * thresholdH1 θ +
      (1 - θ) * (θ + 1) ^ 2 * thresholdH3 θ)) /
  (θ ^ (2 - (1 - θ) / (1 + θ)) +
    ((1 - θ) * (1 + θ) ^ (2 - (1 - θ) / (1 + θ)) / (θ + 3)) * thresholdH1 θ)

/-- Definitional expansion of `thresholdHypergeomBound`. -/
theorem thresholdHypergeomBound_def (θ : ℝ) :
    thresholdHypergeomBound θ =
      (((1 - θ) ^ 3 * (1 + θ) ^ (1 - (1 - θ) / (1 + θ)) / (θ + 3)) *
        (-θ ^ 3 * thresholdH2 θ + θ * (2 * θ ^ 2 + θ - 1) * thresholdH1 θ +
          (1 - θ) * (θ + 1) ^ 2 * thresholdH3 θ)) /
      (θ ^ (2 - (1 - θ) / (1 + θ)) +
        ((1 - θ) * (1 + θ) ^ (2 - (1 - θ) / (1 + θ)) / (θ + 3)) * thresholdH1 θ) := by
  unfold thresholdHypergeomBound; rfl

/-- **Exact hypergeometric variational bound (Eq. 24)**: for `0 < θ < 1`,
`2 * variationalQuotient (thresholdDiffusion θ) unitLogistic (thresholdTrialS θ)`
equals `2 * thresholdHypergeomBound θ`. -/
theorem thresholdTrialS_variationalQuotient {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    2 * variationalQuotient (thresholdDiffusion θ) unitLogistic (thresholdTrialS θ) =
      2 * thresholdHypergeomBound θ := by
  rw [variationalQuotient_def, thresholdTrialS_numerator_integral hθ₀ hθ₁,
    thresholdTrialS_inv_deriv_integral hθ₀ hθ₁, thresholdHypergeomBound_def]

/-- Strict positivity of `thresholdHypergeomBound θ` for `0 < θ < 1`. -/
theorem thresholdHypergeomBound_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < thresholdHypergeomBound θ := by
  rw [thresholdHypergeomBound_def, ← thresholdTrialS_numerator_integral hθ₀ hθ₁,
    ← thresholdTrialS_inv_deriv_integral hθ₀ hθ₁]
  exact div_pos (thresholdTrialS_numerator_integral_pos hθ₀ hθ₁)
    (thresholdTrialS_inv_deriv_integral_pos hθ₀ hθ₁)

/-- Helper: pointwise differential identity along a flux solution `W` on `u ∈ (θ, 1)` where
`D(u) = u - θ > 0`. -/
private lemma threshold_pointwise_flux_identity {θ c u : ℝ} {W : ℝ → ℝ}
    (hODE : W u * (deriv W u - c) + unitLogistic u * thresholdDiffusion θ u = 0)
    (hW : HasDerivAt W (deriv W u) u)
    (hs_diff : HasDerivAt (thresholdTrialS θ) (deriv (thresholdTrialS θ) u) u)
    (hs_ne : thresholdTrialS θ u ≠ 0) (hD_ne : thresholdDiffusion θ u ≠ 0) :
    HasDerivAt (fun w ↦ (1 / 2) * (W w ^ 2 / thresholdTrialS θ w))
      (variationalIntegrandPhi (thresholdDiffusion θ) (thresholdTrialS θ) c u
          (W u / thresholdDiffusion θ u) -
        unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u) u := by
  have hscale := ((hW.pow 2).fun_div hs_diff hs_ne).const_mul (1 / 2 : ℝ)
  convert hscale using 1
  rw [variationalIntegrandPhi_def]
  have hDW : thresholdDiffusion θ u * (W u / thresholdDiffusion θ u) = W u :=
    mul_div_cancel₀ _ hD_ne
  have hW_term : W u * deriv W u = c * W u - unitLogistic u * thresholdDiffusion θ u := by
    linarith
  rw [hDW]
  calc
    c * (W u / thresholdTrialS θ u) -
        (1 / 2) * (deriv (thresholdTrialS θ) u / thresholdTrialS θ u ^ 2) * W u ^ 2 -
        unitLogistic u * thresholdDiffusion θ u / thresholdTrialS θ u
      = (W u * deriv W u) / thresholdTrialS θ u -
          (1 / 2) * (deriv (thresholdTrialS θ) u / thresholdTrialS θ u ^ 2) * W u ^ 2 := by
        rw [hW_term]; field_simp [hs_ne]; ring
    _ = (1 / 2) * (((2 * W u ^ (2 - 1) * deriv W u) * thresholdTrialS θ u -
          W u ^ 2 * deriv (thresholdTrialS θ) u) / thresholdTrialS θ u ^ 2) := by
        field_simp [hs_ne]; ring

/-- **Threshold variational speed lower bound (Section 3.3)**: for `0 < θ < 1`, any sharp-front
flux solution `(c, W)` of `IsFluxODE (thresholdDiffusion θ) unitLogistic c W (Set.Ioo θ 1)` with
interface flux `W(θ⁺) = c * θ` and vanishing `W(u)^2 / s̃(u) → 0` as `u → 1⁻` satisfies
`2 * thresholdHypergeomBound θ ≤ c ^ 2` (equivalently
`(1 / 2) * c ^ 2 ≥ thresholdHypergeomBound θ`). -/
theorem threshold_variational_speed_lower_bound {θ c : ℝ} {W : ℝ → ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hODE : IsFluxODE (thresholdDiffusion θ) unitLogistic c W (Set.Ioo θ 1))
    (hW_diff : ∀ u ∈ Set.Ioo θ 1, HasDerivAt W (deriv W u) u)
    (hint_phi : IntervalIntegrable
      (fun u ↦ variationalIntegrandPhi (thresholdDiffusion θ) (thresholdTrialS θ) c u
        (W u / thresholdDiffusion θ u))
      volume θ 1)
    (hbdyθ : Tendsto W (𝓝[>] θ) (𝓝 (c * θ)))
    (hbdy₁ : Tendsto (fun u ↦ W u ^ 2 / thresholdTrialS θ u) (𝓝[<] 1) (𝓝 0)) :
    2 * thresholdHypergeomBound θ ≤ c ^ 2 := by
  set α := (1 - θ) / (1 + θ)
  set s := thresholdTrialS θ
  let g : ℝ → ℝ := fun u ↦ (1 / 2) * (W u ^ 2 / s u)
  let h : ℝ → ℝ := fun u ↦
    variationalIntegrandPhi (thresholdDiffusion θ) s c u (W u / thresholdDiffusion θ u) -
      unitLogistic u * thresholdDiffusion θ u / s u
  have hint_num_R : IntervalIntegrable
      (fun u ↦ unitLogistic u * thresholdDiffusion θ u / s u) volume θ 1 :=
    (thresholdTrialS_numerator_integrable_split hθ₀ hθ₁).2
  have hint_h : IntervalIntegrable h volume θ 1 := hint_phi.sub hint_num_R
  have hsub_ab : ∀ a b : ℝ, θ < a → a ≤ b → b < 1 → (∫ u in a..b, h u) = g b - g a := by
    intro a b ha hab hb
    have hsub_set : Set.uIcc a b ⊆ Set.uIcc θ 1 := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hθ₁.le]
      exact Set.Icc_subset_Icc (by linarith) (by linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_)
      (hint_h.mono_set hsub_set)
    rw [Set.uIcc_of_le hab] at hu
    have hu_θ1 : u ∈ Set.Ioo θ 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    have hu_01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hθ₀ hu_θ1.1, hu_θ1.2⟩
    have hD_ne : thresholdDiffusion θ u ≠ 0 := by
      rw [thresholdDiffusion_of_ge hu_θ1.1.le]; linarith [hu_θ1.1]
    exact threshold_pointwise_flux_identity (hODE u hu_θ1) (hW_diff u hu_θ1)
      (hasDerivAt_thresholdTrialS_on_Ioo hθ₀ hθ₁ hu_01)
      (thresholdTrialS_pos hθ₀ hθ₁ hu_01.1 hu_01.2).ne' hD_ne
  have hprim : ContinuousOn (fun b ↦ ∫ u in θ..b, h u) (Set.Icc θ 1) := by
    have hint_icc := hint_h
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hθ₁.le, ← Set.uIcc_of_le hθ₁.le]
      at hint_icc
    simpa [Set.uIcc_of_le hθ₁.le] using
      intervalIntegral.continuousOn_primitive_interval hint_icc
  have hsplit_θ : ∀ a ∈ Set.Icc θ 1, ∀ b ∈ Set.Icc a 1,
      (∫ u in a..b, h u) = (∫ u in θ..b, h u) - (∫ u in θ..a, h u) := by
    intro a ha b hb
    have hi1 : IntervalIntegrable h volume θ a := hint_h.mono_set <| by
      rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hθ₁.le]
      exact Set.Icc_subset_Icc le_rfl ha.2
    have hi2 : IntervalIntegrable h volume a b := hint_h.mono_set <| by
      rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le hθ₁.le]
      exact Set.Icc_subset_Icc ha.1 hb.2
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint_a1 : ∀ a : ℝ, θ < a → a < 1 → (∫ u in a..1, h u) = -g a := by
    intro a ha ha1
    have hc1 : ContinuousWithinAt (fun b ↦ ∫ u in θ..b, h u) (Set.Iio 1) 1 :=
      (hprim 1 ⟨hθ₁.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hθ₁) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hlim_b : Tendsto (fun b ↦ ∫ u in a..b, h u) (𝓝[<] 1) (𝓝 (∫ u in a..1, h u)) := by
      rw [hsplit_θ a ⟨ha.le, ha1.le⟩ 1 ⟨ha1.le, le_rfl⟩]
      refine (hc1.tendsto.sub tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
      exact (hsplit_θ a ⟨ha.le, ha1.le⟩ b ⟨hb.1.le, hb.2.le⟩).symm
    have hg₁ : Tendsto (fun b ↦ g b - g a) (𝓝[<] 1) (𝓝 (0 - g a)) :=
      (by simpa [g] using hbdy₁.const_mul (1 / 2 : ℝ) : Tendsto g (𝓝[<] 1) (𝓝 0)).sub
        tendsto_const_nhds
    have ht2 : Tendsto (fun b ↦ ∫ u in a..b, h u) (𝓝[<] 1) (𝓝 (0 - g a)) := by
      refine hg₁.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
      exact (hsub_ab a b ha hb.1.le hb.2).symm
    linarith [tendsto_nhds_unique hlim_b ht2]
  have hs_θ_pos : 0 < s θ := by
    dsimp [s]; rw [thresholdTrialS_at_theta hθ₀]; exact Real.rpow_pos_of_pos hθ₀ _
  have hgθ_val : (1 / 2) * ((c * θ) ^ 2 / s θ) = (c ^ 2 / 2) * θ ^ (2 - α) := by
    dsimp [s, α]
    rw [thresholdTrialS_at_theta hθ₀,
      show (2 : ℝ) - (1 - θ) / (1 + θ) = 1 + (1 - (1 - θ) / (1 + θ)) by ring,
      Real.rpow_add hθ₀ (1 : ℝ) (1 - (1 - θ) / (1 + θ)), Real.rpow_one,
      Real.rpow_sub hθ₀ (1 : ℝ) ((1 - θ) / (1 + θ)), Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hθ₀ ((1 - θ) / (1 + θ))).ne']
  have hgθ : Tendsto g (𝓝[>] θ) (𝓝 ((c ^ 2 / 2) * θ ^ (2 - α))) := by
    rw [← hgθ_val]
    have hs_gt : Tendsto s (𝓝[>] θ) (𝓝 (s θ)) :=
      (thresholdTrialS_continuous_at_theta hθ₀ hθ₁).continuousWithinAt
    exact tendsto_const_nhds.mul ((hbdyθ.pow 2).div hs_gt hs_θ_pos.ne')
  have hlim_a : Tendsto (fun a ↦ ∫ u in a..1, h u) (𝓝[>] θ) (𝓝 (∫ u in θ..1, h u)) := by
    have hcθ : ContinuousWithinAt (fun a ↦ ∫ u in θ..a, h u) (Set.Ioi θ) θ :=
      (hprim θ ⟨le_rfl, hθ₁.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hθ₁) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hθ_eq : (∫ u in θ..1, h u) = (∫ u in θ..1, h u) - (∫ u in θ..θ, h u) := by simp
    rw [hθ_eq]
    refine (tendsto_const_nhds.sub hcθ.tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθ₁] with a ha
    exact (hsplit_θ a ⟨ha.1.le, ha.2.le⟩ 1 ⟨ha.2.le, le_rfl⟩).symm
  have htθ : Tendsto (fun a ↦ ∫ u in a..1, h u) (𝓝[>] θ) (𝓝 (-((c ^ 2 / 2) * θ ^ (2 - α)))) := by
    refine hgθ.neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθ₁] with a ha
    exact (hint_a1 a ha.1 ha.2).symm
  have h_ibp : (∫ u in θ..1, h u) = -((c ^ 2 / 2) * θ ^ (2 - α)) :=
    tendsto_nhds_unique hlim_a htθ
  have h_sub_int : (∫ u in θ..1, h u) =
      (∫ u in θ..1, variationalIntegrandPhi (thresholdDiffusion θ) s c u
          (W u / thresholdDiffusion θ u)) -
        (∫ u in θ..1, unitLogistic u * thresholdDiffusion θ u / s u) :=
    intervalIntegral.integral_sub hint_phi hint_num_R
  have hint_den_R : IntervalIntegrable (fun u ↦ 1 / deriv s u) volume θ 1 :=
    (thresholdTrialS_inv_deriv_integrable_split hθ₀ hθ₁).2
  have hmono : (∫ u in θ..1, variationalIntegrandPhi (thresholdDiffusion θ) s c u
        (W u / thresholdDiffusion θ u)) ≤
      ∫ u in θ..1, (c ^ 2 / 2) * (1 / deriv s u) := by
    rw [intervalIntegral.integral_of_le hθ₁.le, intervalIntegral.integral_of_le hθ₁.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (hint_phi.1.mono_set Ioo_subset_Ioc_self)
      ((hint_den_R.const_mul (c ^ 2 / 2)).1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo
      fun u hu ↦ ?_
    have hu_01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hθ₀ hu.1, hu.2⟩
    have hle := variationalIntegrandPhi_le (D := thresholdDiffusion θ) (c := c)
      (W u / thresholdDiffusion θ u) (thresholdTrialS_pos hθ₀ hθ₁ hu_01.1 hu_01.2).ne'
      (thresholdTrialS_deriv_pos hθ₀ hθ₁ hu_01)
    have heq : (c ^ 2 / 2) * (1 / deriv s u) = c ^ 2 / (2 * deriv s u) := by ring
    exact heq ▸ hle
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnum_total :
      (∫ u in (0 : ℝ)..1, unitLogistic u * thresholdDiffusion θ u / s u) =
        ∫ u in θ..1, unitLogistic u * thresholdDiffusion θ u / s u := by
    dsimp [s]
    rw [thresholdTrialS_num_eq_numRight_integral hθ₀ hθ₁]
    exact intervalIntegral.integral_congr_ae
      (ae_uIoc_eq_of_Ioo hθ₁.le fun u hu ↦
        (thresholdNumRight_eq_integrand hθ₀ hθ₁ hu.1 hu.2).symm)
  have hden_total : (∫ u in (0 : ℝ)..1, 1 / deriv s u) =
      θ ^ (2 - α) + ∫ u in θ..1, 1 / deriv s u := by
    obtain ⟨hint_den_L, _⟩ := thresholdTrialS_inv_deriv_integrable_split hθ₀ hθ₁
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_den_L hint_den_R,
      thresholdTrialS_inv_deriv_integral_left hθ₀]
  rw [← thresholdTrialS_variationalQuotient hθ₀ hθ₁, variationalQuotient_def]
  have hden_pos := thresholdTrialS_inv_deriv_integral_pos hθ₀ hθ₁
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  dsimp [s] at h_ibp h_sub_int hmono hnum_total hden_total
  nlinarith [h_ibp, h_sub_int, hmono, hnum_total, hden_total]

/-- Principal-branch complex formula from `main.tex` lines 295–302 matching Mathematica's output:
fractional powers of negative numbers `θ - 1 < 0` and `θ^2 - 1 < 0` use `Complex.cpow`. -/
def thresholdPaperComplexFormula (θ : ℝ) : ℂ :=
  let zθ : ℂ := (θ : ℂ)
  let α : ℂ := (1 - zθ) / (1 + zθ)
  ((zθ + 1) * (zθ ^ 2 - 1) ^ ((zθ - 1) / (zθ + 1)) *
    (zθ ^ 3 * (thresholdH2 θ : ℂ) - (2 * zθ ^ 2 + zθ - 1) * zθ * (thresholdH1 θ : ℂ) +
      (zθ - 1) * (zθ + 1) ^ 2 * (thresholdH3 θ : ℂ))) /
  ((zθ - 1) ^ (-α - 3) * zθ ^ (2 - α) * (zθ + 3) -
    (zθ - 1) ^ (-3 : ℂ) * (zθ + 1) * (zθ ^ 2 - 1) ^ (1 - α) * (thresholdH1 θ : ℂ))

/-- Definitional expansion of `thresholdPaperComplexFormula`. -/
theorem thresholdPaperComplexFormula_def (θ : ℝ) :
    thresholdPaperComplexFormula θ =
      ((θ : ℂ) + 1) * ((θ : ℂ) ^ 2 - 1) ^ (((θ : ℂ) - 1) / ((θ : ℂ) + 1)) *
        ((θ : ℂ) ^ 3 * (thresholdH2 θ : ℂ) -
          (2 * (θ : ℂ) ^ 2 + (θ : ℂ) - 1) * (θ : ℂ) * (thresholdH1 θ : ℂ) +
          ((θ : ℂ) - 1) * ((θ : ℂ) + 1) ^ 2 * (thresholdH3 θ : ℂ)) /
      (((θ : ℂ) - 1) ^ (-((1 - (θ : ℂ)) / (1 + (θ : ℂ))) - 3) *
          (θ : ℂ) ^ (2 - (1 - (θ : ℂ)) / (1 + (θ : ℂ))) * ((θ : ℂ) + 3) -
        ((θ : ℂ) - 1) ^ (-3 : ℂ) * ((θ : ℂ) + 1) *
          ((θ : ℂ) ^ 2 - 1) ^ (1 - (1 - (θ : ℂ)) / (1 + (θ : ℂ))) * (thresholdH1 θ : ℂ)) := by
  unfold thresholdPaperComplexFormula; rfl

/-- Helper: principal-branch complex power of a strictly negative real number `-p` (`p > 0`) at a
real exponent `r` equals `(p ^ r : ℂ) * exp(i * π * r)`. -/
private lemma neg_ofReal_cpow_ofReal {p : ℝ} (hp : 0 < p) (r : ℝ) :
    ((-p : ℝ) : ℂ) ^ (r : ℂ) = ((p ^ r : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * r)) := by
  have harg : Complex.arg ((-p : ℝ) : ℂ) = Real.pi := Complex.arg_ofReal_of_neg (by linarith)
  have hnorm : ‖((-p : ℝ) : ℂ)‖ = p := by
    rw [Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg]
  have htrig : (Real.cos (Real.pi * r) : ℂ) + (Real.sin (Real.pi * r) : ℂ) * Complex.I =
      Complex.exp (Complex.I * (Real.pi * r)) := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    push_cast
    rfl
  rw [Complex.cpow_ofReal, hnorm, harg, htrig]

/-- Helper: principal-branch complex power of a strictly positive real number `p > 0` at a real
exponent `r` equals `(p ^ r : ℂ)`. -/
private lemma pos_ofReal_cpow_ofReal {p : ℝ} (hp : 0 < p) (r : ℝ) :
    ((p : ℝ) : ℂ) ^ (r : ℂ) = ((p ^ r : ℝ) : ℂ) := by
  have harg : Complex.arg ((p : ℝ) : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hp.le
  have hnorm : ‖((p : ℝ) : ℂ)‖ = p := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  rw [Complex.cpow_ofReal, hnorm, harg, zero_mul, Real.cos_zero, Real.sin_zero]
  simp

private lemma exp_neg_three_pi_mul_I :
    Complex.exp (-(3 * (Real.pi : ℂ)) * Complex.I) = -1 := by
  have harg : (-(3 * (Real.pi : ℂ))) * Complex.I = (((-(3 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (-(3 * Real.pi)) = -1 := by
    rw [Real.cos_neg, show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi]
  have hsin : Real.sin (-(3 * Real.pi)) = 0 := by
    rw [Real.sin_neg, show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi, neg_zero]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp

/-- **Principal-branch equivalence for Eq. (24)**: for every `θ ∈ (0, 1)`, the literal Mathematica
expression printed in `main.tex` lines 295–302 interpreted via the principal complex power
`Complex.cpow` equals `(thresholdHypergeomBound θ : ℂ)` (the common phase factor
`-exp(-i * π * α)` cancels identically between numerator and denominator). -/
theorem thresholdPaperComplexFormula_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    thresholdPaperComplexFormula θ = (thresholdHypergeomBound θ : ℂ) := by
  set α : ℝ := (1 - θ) / (1 + θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have h1θ2 : 0 < 1 - θ ^ 2 := by nlinarith
  have hphase_ne : Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hc_pow1 : ((θ : ℂ) ^ 2 - 1) ^ (((θ : ℂ) - 1) / ((θ : ℂ) + 1)) =
      (((1 - θ ^ 2) ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) := by
    have hbase : ((θ : ℂ) ^ 2 - 1) = ((-(1 - θ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have hexp : ((θ : ℂ) - 1) / ((θ : ℂ) + 1) = ((-α : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [hbase, hexp]
    convert neg_ofReal_cpow_ofReal h1θ2 (-α) using 3
    push_cast; rfl
  have hc_pow2 : ((θ : ℂ) - 1) ^ (-((1 - (θ : ℂ)) / (1 + (θ : ℂ))) - 3) =
      -(((1 - θ) ^ (-α - 3) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) := by
    have hbase : ((θ : ℂ) - 1) = ((-(1 - θ) : ℝ) : ℂ) := by push_cast; ring
    have hexp : -((1 - (θ : ℂ)) / (1 + (θ : ℂ))) - 3 = ((-α - 3 : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [hbase, hexp, neg_ofReal_cpow_ofReal h1θ (-α - 3)]
    have hexp_split : Complex.exp (Complex.I * ((Real.pi : ℂ) * ((-α - 3 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) *
          Complex.exp (-(3 * (Real.pi : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split, exp_neg_three_pi_mul_I]
    ring
  have hc_pow3 : ((θ : ℂ) ^ 2 - 1) ^ (1 - (1 - (θ : ℂ)) / (1 + (θ : ℂ))) =
      -(((1 - θ ^ 2) ^ (1 - α) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) := by
    have hbase : ((θ : ℂ) ^ 2 - 1) = ((-(1 - θ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have hexp : 1 - (1 - (θ : ℂ)) / (1 + (θ : ℂ)) = ((1 - α : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [hbase, hexp, neg_ofReal_cpow_ofReal h1θ2 (1 - α)]
    have hexp_split : Complex.exp (Complex.I * ((Real.pi : ℂ) * ((1 - α : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (Real.pi * (-α : ℂ))) * Complex.exp (Real.pi * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split, Complex.exp_pi_mul_I]
    ring
  have hc_pow4 : ((θ : ℂ) - 1) ^ (-3 : ℂ) = -(((1 - θ) ^ (-3 : ℝ) : ℝ) : ℂ) := by
    have hbase : ((θ : ℂ) - 1) = ((-(1 - θ) : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by push_cast; ring,
      neg_ofReal_cpow_ofReal h1θ (-3),
      show Complex.I * (Real.pi * (-3 : ℝ)) = -(3 * (Real.pi : ℂ)) * Complex.I by
        push_cast; ring,
      exp_neg_three_pi_mul_I]
    ring
  have hc_pow5 : (θ : ℂ) ^ (2 - (1 - (θ : ℂ)) / (1 + (θ : ℂ))) =
      ((θ ^ (2 - α) : ℝ) : ℂ) := by
    have hexp : 2 - (1 - (θ : ℂ)) / (1 + (θ : ℂ)) = ((2 - α : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [hexp]
    exact pos_ofReal_cpow_ofReal hθ₀ (2 - α)
  have hsplit_pow1 : (1 - θ ^ 2) ^ (-α) = (1 - θ) ^ (-α) * (1 + θ) ^ (-α) := by
    rw [show 1 - θ ^ 2 = (1 - θ) * (1 + θ) by ring, Real.mul_rpow h1θ.le h1θ_plus.le]
  have hsplit_pow2 : (1 - θ ^ 2) ^ (1 - α) = (1 - θ) ^ (1 - α) * (1 + θ) ^ (1 - α) := by
    rw [show 1 - θ ^ 2 = (1 - θ) * (1 + θ) by ring, Real.mul_rpow h1θ.le h1θ_plus.le]
  have h1θ_rpow1 : (1 - θ) ^ (1 - α) = (1 - θ) * (1 - θ) ^ (-α) := by
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add h1θ, Real.rpow_one]
  have h1θ_rpow2 : (1 - θ) ^ (-α - 3) = (1 - θ) ^ (-α) * (1 - θ) ^ (-3 : ℝ) := by
    rw [show -α - 3 = -α + -3 by ring, Real.rpow_add h1θ]
  have h1θp_rpow1 : (1 + θ) ^ (1 - α) = (1 + θ) * (1 + θ) ^ (-α) := by
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add h1θ_plus, Real.rpow_one]
  have h1θp_rpow2 : (1 + θ) ^ (2 - α) = (1 + θ) * (1 + θ) ^ (1 - α) := by
    rw [show 2 - α = 1 + (1 - α) by ring, Real.rpow_add h1θ_plus, Real.rpow_one]
  have h1θ_neg3 : (1 - θ) ^ (-3 : ℝ) = ((1 - θ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h1θ.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [thresholdPaperComplexFormula_def, hc_pow1, hc_pow2, hc_pow3, hc_pow4, hc_pow5]
  rw [thresholdHypergeomBound_def]
  set P := Complex.exp (Complex.I * (Real.pi * (-α : ℂ)))
  have hnum_id :
      ((θ : ℂ) + 1) * ((((1 - θ ^ 2) ^ (-α) : ℝ) : ℂ) * P) *
          ((θ : ℂ) ^ 3 * (thresholdH2 θ : ℂ) -
            (2 * (θ : ℂ) ^ 2 + (θ : ℂ) - 1) * (θ : ℂ) * (thresholdH1 θ : ℂ) +
            ((θ : ℂ) - 1) * ((θ : ℂ) + 1) ^ 2 * (thresholdH3 θ : ℂ)) =
        (-P * ((1 - θ) ^ (-α) * (1 - θ) ^ (-3 : ℝ) * (θ + 3) : ℝ)) *
          ((((1 - θ) ^ 3 * (1 + θ) ^ (1 - α) / (θ + 3)) *
            (-θ ^ 3 * thresholdH2 θ + θ * (2 * θ ^ 2 + θ - 1) * thresholdH1 θ +
              (1 - θ) * (θ + 1) ^ 2 * thresholdH3 θ) : ℝ) : ℂ) := by
    rw [hsplit_pow1, h1θp_rpow1, h1θ_neg3]
    push_cast
    have h1θ_ne : (1 - (θ : ℂ)) ≠ 0 := by exact_mod_cast h1θ.ne'
    have hθ3_ne : ((θ : ℂ) + 3) ≠ 0 := by exact_mod_cast (by linarith : θ + 3 ≠ 0)
    have h1θ_neg_rpow_ne : (((1 - θ) ^ (-α) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h1θ (-α)).ne'
    field_simp [h1θ_ne, hθ3_ne, h1θ_neg_rpow_ne]
    ring
  have hden_id :
      -(((1 - θ) ^ (-α - 3) : ℝ) : ℂ) * P * ((θ ^ (2 - α) : ℝ) : ℂ) * ((θ : ℂ) + 3) -
          -(((1 - θ) ^ (-3 : ℝ) : ℝ) : ℂ) * ((θ : ℂ) + 1) *
            (-(((1 - θ ^ 2) ^ (1 - α) : ℝ) : ℂ) * P) * (thresholdH1 θ : ℂ) =
        (-P * ((1 - θ) ^ (-α) * (1 - θ) ^ (-3 : ℝ) * (θ + 3) : ℝ)) *
          ((θ ^ (2 - α) + ((1 - θ) * (1 + θ) ^ (2 - α) / (θ + 3)) *
            thresholdH1 θ : ℝ) : ℂ) := by
    rw [h1θ_rpow2, hsplit_pow2, h1θ_rpow1, h1θp_rpow2]
    push_cast
    have h1θ_ne : (1 - (θ : ℂ)) ≠ 0 := by exact_mod_cast h1θ.ne'
    have hθ3_ne : ((θ : ℂ) + 3) ≠ 0 := by exact_mod_cast (by linarith : θ + 3 ≠ 0)
    have h1θ_neg_rpow_ne : (((1 - θ) ^ (-α) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h1θ (-α)).ne'
    have h1θ_neg3_ne : (((1 - θ) ^ (-3 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h1θ (-3)).ne'
    field_simp [h1θ_ne, hθ3_ne, h1θ_neg_rpow_ne, h1θ_neg3_ne]
    ring
  have hfac_ne : (-P * ((1 - θ) ^ (-α) * (1 - θ) ^ (-3 : ℝ) * (θ + 3) : ℝ)) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr hphase_ne) ?_
    exact_mod_cast (mul_pos (mul_pos (Real.rpow_pos_of_pos h1θ (-α))
      (Real.rpow_pos_of_pos h1θ (-3))) (by linarith : 0 < θ + 3)).ne'
  rw [hnum_id, hden_id, mul_div_mul_left _ _ hfac_ne]
  push_cast
  rfl

/-! ### Approximate Wavespeed and Sharp-Fronted Inverse Profile -/

/-- Approximate wavespeed `c ≈ (1 / √2) * (1 + θ^2) * (1 - θ)^2` from Eq. (25). -/
def thresholdApproxSpeed (θ : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * (1 + θ ^ 2) * (1 - θ) ^ 2

/-- Definitional expansion of `thresholdApproxSpeed`. -/
theorem thresholdApproxSpeed_def (θ : ℝ) :
    thresholdApproxSpeed θ = (1 / Real.sqrt 2) * (1 + θ ^ 2) * (1 - θ) ^ 2 := by
  unfold thresholdApproxSpeed; rfl

/-- Strict positivity of `thresholdApproxSpeed θ` for `θ < 1`. -/
theorem thresholdApproxSpeed_pos {θ : ℝ} (hθ₁ : θ < 1) : 0 < thresholdApproxSpeed θ := by
  unfold thresholdApproxSpeed
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  positivity

/-- Sharp-fronted inverse wavefront profile `z(u) = -∫ (D / w̃) du` vanishing identically for
`u ≤ θ` and given logarithmically for `u > θ` (lines 341–344). -/
def thresholdApproxInverse (θ u : ℝ) : ℝ :=
  if θ < u then
    (Real.sqrt 2 / ((1 + θ) * (1 + θ ^ 2))) *
      (θ * Real.log ((u - θ ^ 2) / (θ - θ ^ 2)) + Real.log ((1 - u) / (1 - θ)))
  else 0

/-- Definitional expansion of `thresholdApproxInverse`. -/
theorem thresholdApproxInverse_def (θ u : ℝ) :
    thresholdApproxInverse θ u =
      if θ < u then
        (Real.sqrt 2 / ((1 + θ) * (1 + θ ^ 2))) *
          (θ * Real.log ((u - θ ^ 2) / (θ - θ ^ 2)) + Real.log ((1 - u) / (1 - θ)))
      else 0 := by
  unfold thresholdApproxInverse; rfl

/-- For `u ≤ θ`, the sharp-fronted inverse profile vanishes: `thresholdApproxInverse θ u = 0`. -/
theorem thresholdApproxInverse_of_le {θ u : ℝ} (hu : u ≤ θ) :
    thresholdApproxInverse θ u = 0 := by
  unfold thresholdApproxInverse
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hu) h))

/-- **Continuity at the sharp front**: as `u → θ⁺`, `thresholdApproxInverse θ u → 0` for
`0 < θ < 1`. -/
theorem tendsto_thresholdApproxInverse_nhdsGT {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    Tendsto (thresholdApproxInverse θ) (𝓝[>] θ) (𝓝 0) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have hθθ2 : 0 < θ - θ ^ 2 := by linarith
  let g : ℝ → ℝ := fun u ↦
    (Real.sqrt 2 / ((1 + θ) * (1 + θ ^ 2))) *
      (θ * Real.log ((u - θ ^ 2) / (θ - θ ^ 2)) + Real.log ((1 - u) / (1 - θ)))
  have hq1 : ContinuousAt (fun u ↦ (u - θ ^ 2) / (θ - θ ^ 2)) θ :=
    (continuousAt_id.sub continuousAt_const).div_const _
  have hq2 : ContinuousAt (fun u ↦ (1 - u) / (1 - θ)) θ :=
    (continuousAt_const.sub continuousAt_id).div_const _
  have hlog1 : ContinuousAt (fun u ↦ Real.log ((u - θ ^ 2) / (θ - θ ^ 2))) θ :=
    (Real.continuousAt_log (by rw [div_self hθθ2.ne']; exact one_ne_zero)).comp hq1
  have hlog2 : ContinuousAt (fun u ↦ Real.log ((1 - u) / (1 - θ))) θ :=
    (Real.continuousAt_log (by rw [div_self h1θ.ne']; exact one_ne_zero)).comp hq2
  have hg_cont : ContinuousAt g θ :=
    continuousAt_const.mul ((continuousAt_const.mul hlog1).add hlog2)
  have hg_val : g θ = 0 := by
    dsimp [g]
    rw [div_self hθθ2.ne', div_self h1θ.ne', Real.log_one, mul_zero, add_zero, mul_zero]
  have ht : Tendsto g (𝓝[>] θ) (𝓝 0) := by
    rw [← hg_val]
    exact hg_cont.continuousWithinAt
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  unfold thresholdApproxInverse
  exact (ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu))).symm

/-- **Inverse wavefront ODE**: for `0 < θ < 1` and `u ∈ (θ, 1)`, `thresholdApproxInverse θ` has
derivative `-(thresholdDiffusion θ u / fluxApproxW θ (thresholdApproxSpeed θ) u)`. -/
theorem hasDerivAt_thresholdApproxInverse {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (huθ : θ < u) (hu₁ : u < 1) :
    HasDerivAt (thresholdApproxInverse θ)
      (-(thresholdDiffusion θ u / fluxApproxW θ (thresholdApproxSpeed θ) u)) u := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1θ_plus : 0 < 1 + θ := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hθ_sq : θ ^ 2 < θ := by nlinarith
  have hθθ2 : 0 < θ - θ ^ 2 := by linarith
  have huθ2 : 0 < u - θ ^ 2 := by linarith
  have hq1_pos : 0 < (u - θ ^ 2) / (θ - θ ^ 2) := div_pos huθ2 hθθ2
  have hq2_pos : 0 < (1 - u) / (1 - θ) := div_pos h1u h1θ
  have hq1 : HasDerivAt (fun x ↦ (x - θ ^ 2) / (θ - θ ^ 2)) (1 / (θ - θ ^ 2)) u := by
    simpa using ((hasDerivAt_id u).sub_const (θ ^ 2)).div_const (θ - θ ^ 2)
  have hq2 : HasDerivAt (fun x ↦ (1 - x) / (1 - θ)) (-1 / (1 - θ)) u := by
    have hnum : HasDerivAt (fun x ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    simpa using hnum.div_const (1 - θ)
  have hlog1 : HasDerivAt (fun x ↦ Real.log ((x - θ ^ 2) / (θ - θ ^ 2)))
      (1 / (u - θ ^ 2)) u := by
    convert hq1.log hq1_pos.ne' using 1
    field_simp [huθ2.ne', hθθ2.ne']
  have hlog2 : HasDerivAt (fun x ↦ Real.log ((1 - x) / (1 - θ)))
      (-1 / (1 - u)) u := by
    convert hq2.log hq2_pos.ne' using 1
    field_simp [h1u.ne', h1θ.ne']
  have hg : HasDerivAt
      (fun x ↦ (Real.sqrt 2 / ((1 + θ) * (1 + θ ^ 2))) *
        (θ * Real.log ((x - θ ^ 2) / (θ - θ ^ 2)) + Real.log ((1 - x) / (1 - θ))))
      (-(thresholdDiffusion θ u / fluxApproxW θ (thresholdApproxSpeed θ) u)) u := by
    convert ((hlog1.const_mul θ).add hlog2).const_mul
      (Real.sqrt 2 / ((1 + θ) * (1 + θ ^ 2))) using 1
    rw [thresholdDiffusion_of_ge huθ.le, fluxApproxW_right huθ, thresholdApproxSpeed_def]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
    have h1θ2_pos : 0 < 1 + θ ^ 2 := by positivity
    field_simp [h1θ.ne', h1θ_plus.ne', h1θ2_pos.ne', h1u.ne', huθ2.ne', hsqrt2]
    ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds huθ] with x hx
  unfold thresholdApproxInverse
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))

end Papers.arxiv_2407_07915
