module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v1), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.LorentzTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exterior Schwarzschild Metric, Static Observer, and Diagonal Tetrads (Section 4.3)

This module formalizes the exterior Schwarzschild spacetime domains and metrics, the static
accelerating observer and its full kinematics, the diagonal orthonormal tetrads on `{r > 2m}` and
`{r > 3m}`, and the Eq. `\eqref{stat}` erratum counterexample from Section 4.3 of Blixt, Jiménez
Cano, and Wojnar, *Foliation-generating observers under Lorentz transformations*
(`arXiv:2408.16513v1`), under standard Lean axioms. (The meridional geodesic observer and local
Lorentz boost are formalized in `SchwarzschildGeodesic`.)

## Main declarations

* `schwarzschildDomain`, `schwarzschildGeodesicDomain`, `schwarzschildDiag`,
  `schwarzschildMetric`, `schwarzschildGeodesicMetric`, `isLorentzianMetric_schwarzschildMetric`,
  `isLorentzianMetric_schwarzschildGeodesicMetric`: exterior domains `{r > 0, r > 2m, θ ∈ (0, π)}`
  and `{r > 0, r > 3m, θ ∈ (0, π)}` and smooth `(3, 1)` Lorentzian Schwarzschild metrics.
* `schwarzschildStaticObs`, `schwarzschildGeodesicStaticObs`,
  `schwarzschildStaticObs_accel_coords`, `schwarzschildStaticObs_vorticity`,
  `schwarzschildStaticObs_extrinsicCurv`, `schwarzschildStaticObs_expansion`,
  `schwarzschildStaticObs_shear`, `schwarzschildStaticObs_totallyGeodesicFoliation`,
  `schwarzschildStaticObs_isInvolutiveDistribution`: static observer and its kinematics.
* `schwarzschildStaticPrinted_norm_ne_neg_one`,
  `exists_schwarzschildDomain_staticPrinted_norm_ne_neg_one`: counterexample to the printed
  Eq. `\eqref{stat}` formula `((1 - m/r)^{-1/2}, 0, 0, 0)` for `m > 0`.
* `schwarzschildDiagTetradVec`, `schwarzschildStaticTetrad`, `schwarzschildDiagTetrad`: diagonal
  orthonormal tetrads on `schwarzschildDomain m` and `schwarzschildGeodesicDomain m`.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v1`), Section 4.3, lines 513–577:
  - Eq. `\eqref{stat}` (line 517), Eq. (526): `schwarzschildStaticObs*`.
  - Eqs. (561)–(567): `schwarzschildStaticTetrad`, `schwarzschildDiagTetrad`.

## Formalization notes

* Section 4.3, Eq. `\eqref{stat}` (line 517, `arXiv:2408.16513v1`): prints
  `u^\mu = ((1 - m/r)^{-1/2}, 0, 0, 0)` instead of `((1 - 2m/r)^{-1/2}, 0, 0, 0)`; under the
  Schwarzschild metric (Eqs. (526), (561)), the printed vector has norm squared
  `-(r - 2m)/(r - m) ≠ -1` for `m > 0` (`schwarzschildStaticPrinted_norm_ne_neg_one`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 0. Private Coordinate & Calculus Helpers -/

section Helpers

private theorem fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private theorem minkowskiDiag_three_eq (A : Fin 4) :
    minkowskiDiag 3 A = if A = 0 then -1 else 1 := by
  fin_cases A
  · exact minkowskiDiag_zero 3
  · exact minkowskiDiag_succ 3 0
  · exact minkowskiDiag_succ 3 1
  · exact minkowskiDiag_succ 3 2

private theorem contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private theorem contDiffOn_sqrt_of_pos {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ x ∈ U, 0 < f x) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (f x)) U := fun x hx ↦
  ((Real.contDiffAt_sqrt (hpos x hx).ne').contDiffWithinAt).comp x (hf x hx) (mapsTo_univ _ _)

private theorem partialDeriv_r_of_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {φ : ℝ → ℝ} {x : U} {d : ℝ}
    (hev : f =ᶠ[𝓝 x.1] fun y ↦ φ (y 1)) (hd : HasDerivAt φ d (x.1 1)) (μ : Fin 4) :
    partialDeriv f μ x.1 = if μ = 1 then d else 0 := by
  rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv_comp_proj hd.differentiableAt,
    hd.deriv]
  simp [eq_comm]

private theorem chart_eq_of_metric_basis {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U))
    {x : U} {v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
    (h : ∀ μ : Fin n, g x v (chartCoordBasis U x μ) = g x w (chartCoordBasis U x μ)) : v = w := by
  apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  change g x (v - w) z = 0; rw [tangent_eq_sum_chartCoordBasis U x z, map_sum]
  exact Finset.sum_eq_zero fun μ _ ↦ by
    rw [map_smul, smul_eq_mul, map_sub, sub_apply, h μ, sub_self, mul_zero]

private theorem chartMetricOfDiag_vecSection_basis {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_s : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → Fin n → ℝ) (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (α : Fin n) :
    chartMetricOfDiag U d hd_s hd_ne x (chartVecSection U V hV x) (chartCoordBasis U x α) =
      d x.1 α * V x.1 α := by
  rw [chartMetricOfDiag_apply, chartTangentEquiv_chartVecSection,
    chartTangentEquiv_chartCoordBasis, Finset.sum_eq_single α] <;> simp +contextual

private theorem chartMetricOfDiag_covDeriv_sub_comm {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_s : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → Fin n → ℝ) (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    (chartMetricOfDiag U d hd_s hd_ne) x
        ((chartMetricOfDiag U d hd_s hd_ne).leviCivitaConnection (chartVecSection U V hV) x
          (chartCoordBasis U x ν)) (chartCoordBasis U x μ) -
      (chartMetricOfDiag U d hd_s hd_ne) x
        ((chartMetricOfDiag U d hd_s hd_ne).leviCivitaConnection (chartVecSection U V hV) x
          (chartCoordBasis U x μ)) (chartCoordBasis U x ν) =
      partialDeriv (fun y ↦ d y μ * V y μ) ν x.1 -
        partialDeriv (fun y ↦ d y ν * V y ν) μ x.1 := by
  have hd (a) := ((hd_s a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hVd (a) := ((hV a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  rw [chartMetricOfDiag_covDeriv_basis U d hd_s hd_ne V hV x ν μ,
    chartMetricOfDiag_covDeriv_basis U d hd_s hd_ne V hV x μ ν,
    partialDeriv_mul (hd μ) (hVd μ), partialDeriv_mul (hd ν) (hVd ν)]
  by_cases hμν : μ = ν
  · subst hμν; simp
  · simp [hμν, Ne.symm hμν]; ring

private theorem chartMetricOfDiag_metric_accel_basis {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_s : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → Fin n → ℝ) (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (u : ObserverField (chartMetricOfDiag U d hd_s hd_ne))
    (hu : u.toContMDiffSection = chartVecSection U V hV) (x : U) (μ : Fin n) :
    chartMetricOfDiag U d hd_s hd_ne x (u.accel x) (chartCoordBasis U x μ) =
      ∑ α : Fin n, V x.1 α * (partialDeriv (fun y ↦ d y μ * V y μ) α x.1 -
        partialDeriv (fun y ↦ d y α * V y α) μ x.1) := by
  rw [u.metric_accel_eq_sub_covDeriv x (chartCoordBasis U x μ)]
  have hsec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) y) = chartVecSection U V hV :=
    congrArg DFunLike.coe hu
  have hux : u x = ∑ α : Fin n, V x.1 α • chartCoordBasis U x α := by
    rw [hsec]; simpa [chartTangentEquiv_chartVecSection] using
      tangent_eq_sum_chartCoordBasis U x (chartVecSection U V hV x)
  conv_lhs => rw [hux]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← mul_sub, hsec]
  exact Finset.sum_congr rfl fun α _ ↦
    congrArg (V x.1 α * ·) (chartMetricOfDiag_covDeriv_sub_comm U d hd_s hd_ne V hV x α μ)

private theorem chartMetricOfDiag_static_kinematics
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (d : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hd_s : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ) (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (hV_sp : ∀ y (α : Fin 4), α ≠ 0 → V y α = 0)
    (u : ObserverField (chartMetricOfDiag U d hd_s hd_ne))
    (hu : u.toContMDiffSection = chartVecSection U V hV) (x : U) (hv0 : V x.1 0 ≠ 0) :
    u.vorticity x = 0 ∧
      ((∀ α : Fin 4, partialDeriv (fun y ↦ d y α) 0 x.1 = 0) → u.extrinsicCurv x = 0) := by
  have hsec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) = chartVecSection U V hV :=
    congrArg DFunLike.coe hu
  have hb0 : chartCoordBasis U x 0 = (V x.1 0)⁻¹ • u x := by
    apply (chartTangentEquiv U x).injective
    rw [chartTangentEquiv_chartCoordBasis, map_smul, hsec, chartTangentEquiv_chartVecSection]
    ext i; by_cases hi : i = 0 <;> simp [hi, inv_mul_cancel₀ hv0, hV_sp x.1 i]
  have hortho {α : Fin 4} (hα : α ≠ 0) :
      chartMetricOfDiag U d hd_s hd_ne x (u x) (chartCoordBasis U x α) = 0 := by
    rw [hsec, chartMetricOfDiag_vecSection_basis, hV_sp x.1 α hα, mul_zero]
  refine ⟨LinearMap.BilinForm.ext_basis (chartCoordBasis U x) fun μ ν ↦ ?_, fun hd_st ↦
      LinearMap.BilinForm.ext_basis (chartCoordBasis U x) fun μ ν ↦ ?_⟩ <;>
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
  · by_cases hμ : μ = 0
    · subst hμ; rw [hb0, map_smul, LinearMap.smul_apply, u.vorticity_apply_self_left, smul_zero]
    · by_cases hν : ν = 0
      · subst hν; rw [hb0, map_smul, u.vorticity_apply_self_right, smul_zero]
      · rw [u.vorticity_apply, hortho hμ, hortho hν]
        change (2⁻¹ : ℝ) * _ = 0
        rw [mul_zero, mul_zero, add_zero, sub_zero, hsec,
          chartMetricOfDiag_covDeriv_sub_comm U d hd_s hd_ne V hV x ν μ]
        have hlow (α : Fin 4) (hα : α ≠ 0) : (fun y ↦ d y α * V y α) = fun _ ↦ 0 :=
          funext fun y ↦ by simp [hV_sp y α hα]
        rw [hlow μ hμ, hlow ν hν, partialDeriv_const, partialDeriv_const, sub_self, mul_zero]
  · by_cases hμ : μ = 0
    · subst hμ
      rw [hb0, map_smul, LinearMap.smul_apply, u.extrinsicCurv_apply_self_left, smul_zero]
    · by_cases hν : ν = 0
      · subst hν; rw [hb0, map_smul, u.extrinsicCurv_apply_self_right, smul_zero]
      · rw [u.extrinsicCurv_apply, hortho hμ, hortho hν]
        change (2⁻¹ : ℝ) * _ = 0
        rw [mul_zero, mul_zero, add_zero, hsec,
          chartMetricOfDiag_covDeriv_basis U d hd_s hd_ne V hV x ν μ,
          chartMetricOfDiag_covDeriv_basis U d hd_s hd_ne V hV x μ ν]
        have hv0_fn (α : Fin 4) (hα : α ≠ 0) : (fun y ↦ V y α) = fun _ ↦ 0 :=
          funext fun y ↦ hV_sp y α hα
        have hsum0 (β : Fin 4) :
            ∑ α : Fin 4, partialDeriv (fun y ↦ d y β) α x.1 * V x.1 α = 0 := by
          rw [Finset.sum_eq_single 0] <;> simp +contextual [hd_st β, hV_sp]
        rw [hv0_fn μ hμ, hv0_fn ν hν, hV_sp x.1 μ hμ, hV_sp x.1 ν hν]; simp [hsum0]

private theorem bilinNormSq_chartMetricOfDiag {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_s : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (x : U) (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    bilinNormSq (chartMetricOfDiag U d hd_s hd_ne) x B =
      ∑ μ : Fin n, ∑ ν : Fin n,
        (d x.1 μ)⁻¹ * (d x.1 ν)⁻¹ * (B (chartCoordBasis U x μ) (chartCoordBasis U x ν)) ^ 2 :=
  bilinNormSq_eq_sum_orthogonal (chartMetricOfDiag U d hd_s hd_ne) B
    (chartCoordBasis U x) (d x.1) (hd_ne x.1 x.2) (chartMetricOfDiag_apply_basis U d hd_s hd_ne x)

end Helpers

/-! ### 1. Exterior Schwarzschild Domains and Lorentzian Metrics -/

section MetricAndDomains

private theorem isOpen_schwarzschildSet (c m : ℝ) :
    IsOpen {x : Fin 4 → ℝ | 0 < x 1 ∧ c * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi} :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_Ioo.preimage (continuous_apply 2)))

private theorem nonempty_schwarzschildSet (c m : ℝ) :
    {x : Fin 4 → ℝ | 0 < x 1 ∧ c * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}.Nonempty :=
  ⟨![0, max 1 (c * m + 1), Real.pi / 2, 0],
    ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_of_lt_of_le (by linarith) (le_max_right _ _),
      by simp only [Matrix.cons_val, Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]⟩⟩

/-- Exterior Schwarzschild domain `{x : Fin 4 → ℝ | 0 < x 1 ∧ 2 * m < x 1 ∧ x 2 ∈ Ioo 0 π}`. -/
def schwarzschildDomain (m : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) :=
  ⟨{x | 0 < x 1 ∧ 2 * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}, isOpen_schwarzschildSet 2 m⟩

@[simp] theorem mem_schwarzschildDomain {m : ℝ} {x : Fin 4 → ℝ} :
    x ∈ schwarzschildDomain m ↔ 0 < x 1 ∧ 2 * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

theorem schwarzschildDomain_nonempty (m : ℝ) :
    (schwarzschildDomain m : Set (Fin 4 → ℝ)).Nonempty := nonempty_schwarzschildSet 2 m

instance instNonemptySchwarzschildDomain (m : ℝ) : Nonempty (schwarzschildDomain m) :=
  (schwarzschildDomain_nonempty m).to_subtype

theorem schwarzschildDomain_r_pos {m : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain m) :
    0 < x 1 := hx.1
theorem schwarzschildDomain_two_mul_lt_r {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) : 2 * m < x 1 := hx.2.1
theorem schwarzschildDomain_sub_two_mul_pos {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) : 0 < x 1 - 2 * m := sub_pos.mpr hx.2.1
theorem schwarzschildDomain_sin_pos {m : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain m) :
    0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
theorem schwarzschildDomain_lapse_pos {m : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain m) :
    0 < 1 - 2 * m / x 1 := by
  rw [show 1 - 2 * m / x 1 = (x 1 - 2 * m) / x 1 by field_simp [hx.1.ne']]
  exact div_pos (sub_pos.mpr hx.2.1) hx.1

/-- Outer photon-sphere domain `{x : Fin 4 → ℝ | 0 < x 1 ∧ 3 * m < x 1 ∧ x 2 ∈ Ioo 0 π}`. -/
def schwarzschildGeodesicDomain (m : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) :=
  ⟨{x | 0 < x 1 ∧ 3 * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}, isOpen_schwarzschildSet 3 m⟩

@[simp] theorem mem_schwarzschildGeodesicDomain {m : ℝ} {x : Fin 4 → ℝ} :
    x ∈ schwarzschildGeodesicDomain m ↔
      0 < x 1 ∧ 3 * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

theorem schwarzschildGeodesicDomain_nonempty (m : ℝ) :
    (schwarzschildGeodesicDomain m : Set (Fin 4 → ℝ)).Nonempty := nonempty_schwarzschildSet 3 m

instance instNonemptySchwarzschildGeodesicDomain (m : ℝ) :
    Nonempty (schwarzschildGeodesicDomain m) := (schwarzschildGeodesicDomain_nonempty m).to_subtype

theorem schwarzschildGeodesicDomain_r_pos {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 0 < x 1 := hx.1
theorem schwarzschildGeodesicDomain_three_mul_lt_r {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 3 * m < x 1 := hx.2.1
theorem schwarzschildGeodesicDomain_sub_three_mul_pos {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 0 < x 1 - 3 * m := sub_pos.mpr hx.2.1
theorem schwarzschildGeodesicDomain_sin_pos {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 0 < Real.sin (x 2) :=
  Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
theorem schwarzschildGeodesicDomain_geodesicLapse_pos {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 0 < 1 - 3 * m / x 1 := by
  rw [show 1 - 3 * m / x 1 = (x 1 - 3 * m) / x 1 by field_simp [hx.1.ne']]
  exact div_pos (sub_pos.mpr hx.2.1) hx.1

theorem schwarzschildGeodesicDomain_subset {m : ℝ} (hm : 0 ≤ m) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : x ∈ schwarzschildDomain m :=
  ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
theorem schwarzschildGeodesicDomain_two_mul_lt_r {m : ℝ} (hm : 0 < m) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 2 * m < x 1 :=
  (schwarzschildGeodesicDomain_subset hm.le hx).2.1
theorem schwarzschildGeodesicDomain_lapse_pos {m : ℝ} (hm : 0 < m) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : 0 < 1 - 2 * m / x 1 :=
  schwarzschildDomain_lapse_pos (schwarzschildGeodesicDomain_subset hm.le hx)

/-- Diagonal entries `(-(1 - 2m/r), (1 - 2m/r)⁻¹, r², r² sin² θ)` of the Schwarzschild metric. -/
def schwarzschildDiag (m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 - 2 * m / x 1), (1 - 2 * m / x 1)⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

theorem schwarzschildDiag_def (m : ℝ) (x : Fin 4 → ℝ) : schwarzschildDiag m x =
    ![-(1 - 2 * m / x 1), (1 - 2 * m / x 1)⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] := by
  unfold schwarzschildDiag; rfl
@[simp] theorem schwarzschildDiag_zero (m : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildDiag m x 0 = -(1 - 2 * m / x 1) := by unfold schwarzschildDiag; rfl
@[simp] theorem schwarzschildDiag_one (m : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildDiag m x 1 = (1 - 2 * m / x 1)⁻¹ := by unfold schwarzschildDiag; rfl
@[simp] theorem schwarzschildDiag_two (m : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildDiag m x 2 = x 1 ^ 2 := by unfold schwarzschildDiag; rfl
@[simp] theorem schwarzschildDiag_three (m : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildDiag m x 3 = x 1 ^ 2 * Real.sin (x 2) ^ 2 := by unfold schwarzschildDiag; rfl

private theorem contDiffOn_schwarzschildLapse (m : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 1 - 2 * m / x 1) (schwarzschildDomain m) :=
  contDiffOn_const.sub (contDiffOn_const.div (contDiff_coord 1).contDiffOn fun _ hx ↦ hx.1.ne')

private theorem contDiffOn_schwarzschildDiag (m : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildDiag m x i) (schwarzschildDomain m) := by
  fin_cases i
  · exact (contDiffOn_schwarzschildLapse m).neg
  · exact (contDiffOn_schwarzschildLapse m).inv fun _ hx ↦ (schwarzschildDomain_lapse_pos hx).ne'
  · exact ((contDiff_coord 1).pow 2).contDiffOn
  · exact (((contDiff_coord 1).pow 2).mul
      ((Real.contDiff_sin.comp (contDiff_coord 2)).pow 2)).contDiffOn

/-- Smoothness of `schwarzschildDiag m` on `schwarzschildDomain m`. -/
theorem schwarzschildDiag_contDiffOn (m : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildDiag m x i) (schwarzschildDomain m) :=
  contDiffOn_schwarzschildDiag m i

private theorem schwarzschildDiag_zero_lt (m : ℝ) :
    ∀ x ∈ schwarzschildDomain m, schwarzschildDiag m x 0 < 0 :=
  fun _ hx ↦ neg_lt_zero.mpr (schwarzschildDomain_lapse_pos hx)

private theorem schwarzschildDiag_succ_pos (m : ℝ) :
    ∀ x ∈ schwarzschildDomain m, ∀ i : Fin 3, 0 < schwarzschildDiag m x i.succ := fun x hx i ↦ by
  fin_cases i
  · exact inv_pos.mpr (schwarzschildDomain_lapse_pos hx)
  · exact sq_pos_of_pos hx.1
  · exact mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos (schwarzschildDomain_sin_pos hx))

private theorem schwarzschildDiag_ne_zero (m : ℝ) :
    ∀ x ∈ schwarzschildDomain m, ∀ j : Fin 4, schwarzschildDiag m x j ≠ 0 := fun x hx j ↦
  Fin.cases (schwarzschildDiag_zero_lt m x hx).ne
    (fun i ↦ (schwarzschildDiag_succ_pos m x hx i).ne') j

/-- Smooth nondegenerate exterior Schwarzschild metric on `schwarzschildDomain m`. -/
def schwarzschildMetric (m : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := schwarzschildDomain m) :=
  chartMetricOfDiag (schwarzschildDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag m) (schwarzschildDiag_ne_zero m)

theorem schwarzschildMetric_apply (m : ℝ) (x : schwarzschildDomain m)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwarzschildMetric m x v w = ∑ i : Fin 4, schwarzschildDiag m x.1 i *
      chartTangentEquiv (schwarzschildDomain m) x v i *
      chartTangentEquiv (schwarzschildDomain m) x w i := chartMetricOfDiag_apply _ _ _ _ x v w

theorem schwarzschildMetric_apply_basis (m : ℝ) (x : schwarzschildDomain m) (μ ν : Fin 4) :
    schwarzschildMetric m x (chartCoordBasis (schwarzschildDomain m) x μ)
        (chartCoordBasis (schwarzschildDomain m) x ν) =
      if μ = ν then schwarzschildDiag m x.1 μ else 0 :=
  chartMetricOfDiag_apply_basis _ _ _ _ x μ ν

theorem isLorentzianMetric_schwarzschildMetric (m : ℝ) :
    IsLorentzianMetric 3 (schwarzschildMetric m) :=
  isLorentzianMetric_chartMetricOfDiag (schwarzschildDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag m) (schwarzschildDiag_zero_lt m) (schwarzschildDiag_succ_pos m)

private theorem contDiffOn_schwarzschildDiag_geodesic (m : ℝ) (hm : 0 < m) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildDiag m x i) (schwarzschildGeodesicDomain m) :=
  (contDiffOn_schwarzschildDiag m i).mono fun _ hx ↦ schwarzschildGeodesicDomain_subset hm.le hx

private theorem schwarzschildDiag_ne_zero_geodesic (m : ℝ) (hm : 0 < m) :
    ∀ x ∈ schwarzschildGeodesicDomain m, ∀ j : Fin 4, schwarzschildDiag m x j ≠ 0 :=
  fun x hx j ↦ schwarzschildDiag_ne_zero m x (schwarzschildGeodesicDomain_subset hm.le hx) j

/-- Smooth nondegenerate Schwarzschild metric on `schwarzschildGeodesicDomain m` (`r > 3m`). -/
def schwarzschildGeodesicMetric (m : ℝ) (hm : 0 < m) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := schwarzschildGeodesicDomain m) :=
  chartMetricOfDiag (schwarzschildGeodesicDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag_geodesic m hm) (schwarzschildDiag_ne_zero_geodesic m hm)

theorem schwarzschildGeodesicMetric_apply (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwarzschildGeodesicMetric m hm x v w = ∑ i : Fin 4, schwarzschildDiag m x.1 i *
      chartTangentEquiv (schwarzschildGeodesicDomain m) x v i *
      chartTangentEquiv (schwarzschildGeodesicDomain m) x w i :=
  chartMetricOfDiag_apply _ _ _ _ x v w

theorem schwarzschildGeodesicMetric_apply_basis (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (μ ν : Fin 4) :
    schwarzschildGeodesicMetric m hm x (chartCoordBasis (schwarzschildGeodesicDomain m) x μ)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x ν) =
      if μ = ν then schwarzschildDiag m x.1 μ else 0 :=
  chartMetricOfDiag_apply_basis _ _ _ _ x μ ν

theorem isLorentzianMetric_schwarzschildGeodesicMetric (m : ℝ) (hm : 0 < m) :
    IsLorentzianMetric 3 (schwarzschildGeodesicMetric m hm) :=
  isLorentzianMetric_chartMetricOfDiag (schwarzschildGeodesicDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag_geodesic m hm)
    (fun x hx ↦ schwarzschildDiag_zero_lt m x (schwarzschildGeodesicDomain_subset hm.le hx))
    (fun x hx i ↦ schwarzschildDiag_succ_pos m x (schwarzschildGeodesicDomain_subset hm.le hx) i)

/-- Coordinate-basis pairing of a smooth vector field with `chartCoordBasis` under
`schwarzschildGeodesicMetric`. -/
theorem schwarzschildGeodesicMetric_vecSection_basis (m : ℝ) (hm : 0 < m)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) (schwarzschildGeodesicDomain m))
    (x : schwarzschildGeodesicDomain m) (α : Fin 4) :
    schwarzschildGeodesicMetric m hm x
        (chartVecSection (schwarzschildGeodesicDomain m) V hV x)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x α) =
      schwarzschildDiag m x.1 α * V x.1 α :=
  chartMetricOfDiag_vecSection_basis _ _ _ _ V hV x α

/-- Coordinate-basis Levi-Civita covariant derivative formula for `schwarzschildGeodesicMetric`. -/
theorem schwarzschildGeodesicMetric_covDeriv_basis (m : ℝ) (hm : 0 < m)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) (schwarzschildGeodesicDomain m))
    (x : schwarzschildGeodesicDomain m) (ν μ : Fin 4) :
    schwarzschildGeodesicMetric m hm x
        ((schwarzschildGeodesicMetric m hm).leviCivitaConnection
          (chartVecSection (schwarzschildGeodesicDomain m) V hV) x
          (chartCoordBasis (schwarzschildGeodesicDomain m) x ν))
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ) =
      schwarzschildDiag m x.1 μ * partialDeriv (fun y ↦ V y μ) ν x.1 +
        (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ schwarzschildDiag m y μ) ν x.1 * V x.1 μ +
          (if μ = ν then
            ∑ α : Fin 4, partialDeriv (fun y ↦ schwarzschildDiag m y μ) α x.1 * V x.1 α else 0) -
          partialDeriv (fun y ↦ schwarzschildDiag m y ν) μ x.1 * V x.1 ν) :=
  chartMetricOfDiag_covDeriv_basis _ _ _ _ V hV x ν μ

/-- Exterior-derivative pairing identity for `schwarzschildGeodesicMetric`. -/
theorem schwarzschildGeodesicMetric_covDeriv_sub_comm (m : ℝ) (hm : 0 < m)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) (schwarzschildGeodesicDomain m))
    (x : schwarzschildGeodesicDomain m) (ν μ : Fin 4) :
    schwarzschildGeodesicMetric m hm x
        ((schwarzschildGeodesicMetric m hm).leviCivitaConnection
          (chartVecSection (schwarzschildGeodesicDomain m) V hV) x
          (chartCoordBasis (schwarzschildGeodesicDomain m) x ν))
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ) -
      schwarzschildGeodesicMetric m hm x
        ((schwarzschildGeodesicMetric m hm).leviCivitaConnection
          (chartVecSection (schwarzschildGeodesicDomain m) V hV) x
          (chartCoordBasis (schwarzschildGeodesicDomain m) x μ))
        (chartCoordBasis (schwarzschildGeodesicDomain m) x ν) =
      partialDeriv (fun y ↦ schwarzschildDiag m y μ * V y μ) ν x.1 -
        partialDeriv (fun y ↦ schwarzschildDiag m y ν * V y ν) μ x.1 :=
  chartMetricOfDiag_covDeriv_sub_comm _ _ _ _ V hV x ν μ

/-- Coordinate-basis acceleration pairing formula for an observer in `schwarzschildGeodesicMetric`.
-/
theorem schwarzschildGeodesicMetric_metric_accel_basis (m : ℝ) (hm : 0 < m)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) (schwarzschildGeodesicDomain m))
    (u : ObserverField (schwarzschildGeodesicMetric m hm))
    (hu : u.toContMDiffSection = chartVecSection (schwarzschildGeodesicDomain m) V hV)
    (x : schwarzschildGeodesicDomain m) (μ : Fin 4) :
    schwarzschildGeodesicMetric m hm x (u.accel x)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ) =
      ∑ α : Fin 4, V x.1 α *
        (partialDeriv (fun y ↦ schwarzschildDiag m y μ * V y μ) α x.1 -
          partialDeriv (fun y ↦ schwarzschildDiag m y α * V y α) μ x.1) :=
  chartMetricOfDiag_metric_accel_basis _ _ _ _ V hV u hu x μ

/-- Coordinate divergence formula for a smooth vector field in `schwarzschildGeodesicMetric`. -/
theorem schwarzschildGeodesicMetric_divVec (m : ℝ) (hm : 0 < m)
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) (schwarzschildGeodesicDomain m))
    (x : schwarzschildGeodesicDomain m) :
    divVec (schwarzschildGeodesicMetric m hm).leviCivitaConnection
        (chartVecSection (schwarzschildGeodesicDomain m) V hV) x =
      ∑ μ : Fin 4, (partialDeriv (fun y ↦ V y μ) μ x.1 +
        (2⁻¹ : ℝ) * ∑ α : Fin 4, (schwarzschildDiag m x.1 μ)⁻¹ *
          partialDeriv (fun y ↦ schwarzschildDiag m y μ) α x.1 * V x.1 α) :=
  chartMetricOfDiag_divVec _ _ _ _ V hV x

/-- Squared norm of a bilinear form in `schwarzschildGeodesicMetric` in coordinate basis. -/
theorem bilinNormSq_schwarzschildGeodesicMetric (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)) :
    bilinNormSq (schwarzschildGeodesicMetric m hm) x B =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (schwarzschildDiag m x.1 μ)⁻¹ * (schwarzschildDiag m x.1 ν)⁻¹ *
          (B (chartCoordBasis (schwarzschildGeodesicDomain m) x μ)
            (chartCoordBasis (schwarzschildGeodesicDomain m) x ν)) ^ 2 :=
  bilinNormSq_chartMetricOfDiag _ _ _ _ x B

end MetricAndDomains

/-! ### 2. Static Accelerating Observer and Errata Counterexample -/

section StaticObserver

/-- Coordinate components `((√(1 - 2m/r))⁻¹, 0, 0, 0)` of the static Schwarzschild observer. -/
def schwarzschildStaticVec (m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(Real.sqrt (1 - 2 * m / x 1))⁻¹, 0, 0, 0]

theorem schwarzschildStaticVec_def (m : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildStaticVec m x = ![(Real.sqrt (1 - 2 * m / x 1))⁻¹, 0, 0, 0] := by
  unfold schwarzschildStaticVec; rfl

theorem schwarzschildStaticVec_eq_rpow {m : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain m) :
    schwarzschildStaticVec m x = ![(1 - 2 * m / x 1) ^ (-(1 / 2 : ℝ)), 0, 0, 0] := by
  rw [schwarzschildStaticVec_def]; ext i; fin_cases i
  · rw [Real.rpow_neg (schwarzschildDomain_lapse_pos hx).le, ← Real.sqrt_eq_rpow]
  all_goals rfl

private theorem schwarzschildStaticVec_spatial (m : ℝ) (y : Fin 4 → ℝ) (α : Fin 4)
    (hα : α ≠ 0) : schwarzschildStaticVec m y α = 0 := by
  fin_cases α <;> simp_all [schwarzschildStaticVec_def]

private theorem contDiffOn_schwarzschildStaticVec (m : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildStaticVec m x i) (schwarzschildDomain m) := by
  fin_cases i
  · exact (contDiffOn_sqrt_of_pos (contDiffOn_schwarzschildLapse m)
      (fun _ hx ↦ schwarzschildDomain_lapse_pos hx)).inv fun _ hx ↦
        (Real.sqrt_pos.mpr (schwarzschildDomain_lapse_pos hx)).ne'
  all_goals exact contDiffOn_const

private theorem schwarzschildStaticVec_norm_sq {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) :
    ∑ i : Fin 4, schwarzschildDiag m x i * schwarzschildStaticVec m x i *
      schwarzschildStaticVec m x i = -1 := by
  have hl := schwarzschildDomain_lapse_pos hx
  simp only [Fin.sum_univ_four, schwarzschildDiag_def, schwarzschildStaticVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
  field_simp [(Real.sqrt_pos.mpr hl).ne']; rw [Real.sq_sqrt hl.le]

/-- Static accelerating observer `u = ((1 - 2m/r)^{-1/2}, 0, 0, 0)` on `schwarzschildDomain m`.
-/
def schwarzschildStaticObs (m : ℝ) : ObserverField (schwarzschildMetric m) where
  toContMDiffSection := chartVecSection (schwarzschildDomain m) (schwarzschildStaticVec m)
    (contDiffOn_schwarzschildStaticVec m)
  norm_sq x := by
    rw [schwarzschildMetric_apply, chartTangentEquiv_chartVecSection]
    exact schwarzschildStaticVec_norm_sq x.2

@[simp] theorem schwarzschildStaticObs_coords (m : ℝ) (x : schwarzschildDomain m) :
    chartTangentEquiv (schwarzschildDomain m) x (schwarzschildStaticObs m x) =
      ![(Real.sqrt (1 - 2 * m / x.1 1))⁻¹, 0, 0, 0] :=
  chartTangentEquiv_chartVecSection _ _ _ x

theorem schwarzschildStaticObs_coords_rpow (m : ℝ) (x : schwarzschildDomain m) :
    chartTangentEquiv (schwarzschildDomain m) x (schwarzschildStaticObs m x) =
      ![(1 - 2 * m / x.1 1) ^ (-(1 / 2 : ℝ)), 0, 0, 0] := by
  rw [schwarzschildStaticObs_coords, ← schwarzschildStaticVec_def,
    schwarzschildStaticVec_eq_rpow x.2]

/-- **Errata verification**: the printed vector `((1 - m/r)^{-1/2}, 0, 0, 0)` has Schwarzschild
norm squared `-(r - 2m) / (r - m)` for `m > 0`. -/
theorem schwarzschildStaticPrinted_norm_sq {m : ℝ} (hm : 0 < m) (x : schwarzschildDomain m) :
    let v := (chartTangentEquiv (schwarzschildDomain m) x).symm
      ![(Real.sqrt (1 - m / x.1 1))⁻¹, 0, 0, 0]
    schwarzschildMetric m x v v = -(x.1 1 - 2 * m) / (x.1 1 - m) := by
  intro v; rw [schwarzschildMetric_apply, (chartTangentEquiv _ x).apply_symm_apply]
  have hr := x.2.1; have hrm : 0 < x.1 1 - m := by linarith [x.2.2.1]
  have hpos : 0 < 1 - m / x.1 1 := by
    rw [show 1 - m / x.1 1 = (x.1 1 - m) / x.1 1 by field_simp [hr.ne']]; exact div_pos hrm hr
  simp only [Fin.sum_univ_four, schwarzschildDiag_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero]
  rw [show -(1 - 2 * m / x.1 1) * (Real.sqrt (1 - m / x.1 1))⁻¹ *
        (Real.sqrt (1 - m / x.1 1))⁻¹ =
      -(1 - 2 * m / x.1 1) / (Real.sqrt (1 - m / x.1 1) ^ 2) by ring, Real.sq_sqrt hpos.le]
  field_simp [hr.ne', hrm.ne', hpos.ne']

/-- **Errata counterexample**: for every `m > 0` and `x : schwarzschildDomain m`, the printed
vector `((1 - m/r)^{-1/2}, 0, 0, 0)` fails `g(v, v) = -1`. -/
theorem schwarzschildStaticPrinted_norm_ne_neg_one {m : ℝ} (hm : 0 < m)
    (x : schwarzschildDomain m) :
    let v := (chartTangentEquiv (schwarzschildDomain m) x).symm
      ![(Real.sqrt (1 - m / x.1 1))⁻¹, 0, 0, 0]
    schwarzschildMetric m x v v ≠ -1 := by
  intro v heq; rw [schwarzschildStaticPrinted_norm_sq hm x] at heq
  have hrm : 0 < x.1 1 - m := by linarith [x.2.2.1]
  linarith [(div_eq_iff hrm.ne').mp heq]

theorem exists_schwarzschildDomain_staticPrinted_norm_ne_neg_one (m : ℝ) (hm : 0 < m) :
    ∃ x : schwarzschildDomain m,
      let v := (chartTangentEquiv (schwarzschildDomain m) x).symm
        ![(1 - m / x.1 1) ^ (-(1 / 2 : ℝ)), 0, 0, 0]
      schwarzschildMetric m x v v ≠ -1 := by
  obtain ⟨x⟩ := instNonemptySchwarzschildDomain m; refine ⟨x, ?_⟩
  have hpos : 0 < 1 - m / x.1 1 := by
    rw [show 1 - m / x.1 1 = (x.1 1 - m) / x.1 1 by field_simp [x.2.1.ne']]
    exact div_pos (by linarith [x.2.2.1]) x.2.1
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  exact schwarzschildStaticPrinted_norm_ne_neg_one hm x

private theorem partialDeriv_staticLower0 {m : ℝ} (x : schwarzschildDomain m) (μ : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y 0 * schwarzschildStaticVec m y 0) μ x.1 =
      if μ = 1 then -(m / (x.1 1 ^ 2 * Real.sqrt (1 - 2 * m / x.1 1))) else 0 := by
  let φ : ℝ → ℝ := fun r ↦ -Real.sqrt (1 - 2 * m / r)
  have hev : (fun y : Fin 4 → ℝ ↦ schwarzschildDiag m y 0 * schwarzschildStaticVec m y 0)
      =ᶠ[𝓝 x.1] fun y ↦ φ (y 1) := by
    filter_upwards [(schwarzschildDomain m).isOpen.mem_nhds x.2] with y hy
    have hl := schwarzschildDomain_lapse_pos hy
    dsimp [φ]; rw [schwarzschildDiag_zero, schwarzschildStaticVec_def, Matrix.cons_val_zero]
    field_simp [(Real.sqrt_pos.mpr hl).ne']; rw [Real.sq_sqrt hl.le]
  have hr := x.2.1; have hl := schwarzschildDomain_lapse_pos x.2
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * m / s) (2 * m / x.1 1 ^ 2) (x.1 1) := by
    convert (hasDerivAt_const (x.1 1) (1 : ℝ)).sub ((hasDerivAt_inv hr.ne').const_mul (2 * m))
      using 1 <;> [ext s; ring]
    simp [div_eq_mul_inv]
  have hd : HasDerivAt φ
      (-(1 / (2 * Real.sqrt (1 - 2 * m / x.1 1)) * (2 * m / x.1 1 ^ 2))) (x.1 1) :=
    ((Real.hasDerivAt_sqrt hl.ne').comp (x.1 1) h1).neg
  rw [partialDeriv_r_of_eq hev hd μ]; split_ifs
  · field_simp [hr.ne', (Real.sqrt_pos.mpr hl).ne']
  · rfl

/-- Vanishing time partial derivative `∂_t (schwarzschildDiag m y α) = 0` on
`schwarzschildDomain m`. -/
theorem schwarzschildDiag_partialDeriv_zero (m : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) (α : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y α) 0 x = 0 := by
  have hcd := ((contDiffOn_schwarzschildDiag m α).contDiffAt
    ((schwarzschildDomain m).isOpen.mem_nhds hx)).differentiableAt (by simp)
  refine partialDeriv_eq_zero_of_independent hcd (Filter.Eventually.of_forall fun _ ↦ ?_)
  fin_cases α <;> simp

/-- Coordinate acceleration of `schwarzschildStaticObs`: `\dot{u}^μ = (0, m / r², 0, 0)`. -/
theorem schwarzschildStaticObs_accel_coords (m : ℝ) (x : schwarzschildDomain m) :
    chartTangentEquiv (schwarzschildDomain m) x ((schwarzschildStaticObs m).accel x) =
      ![0, m / x.1 1 ^ 2, 0, 0] := by
  suffices heq : (schwarzschildStaticObs m).accel x =
      (chartTangentEquiv (schwarzschildDomain m) x).symm ![0, m / x.1 1 ^ 2, 0, 0] by
    rw [heq, (chartTangentEquiv (schwarzschildDomain m) x).apply_symm_apply]
  refine chart_eq_of_metric_basis (schwarzschildMetric m) fun μ ↦ ?_
  have hlhs := chartMetricOfDiag_metric_accel_basis (schwarzschildDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag m) (schwarzschildDiag_ne_zero m) (schwarzschildStaticVec m)
    (contDiffOn_schwarzschildStaticVec m) (schwarzschildStaticObs m) rfl x μ
  change schwarzschildMetric m x ((schwarzschildStaticObs m).accel x)
    (chartCoordBasis (schwarzschildDomain m) x μ) = _ at hlhs
  rw [hlhs, schwarzschildMetric_apply, (chartTangentEquiv _ x).apply_symm_apply,
    chartTangentEquiv_chartCoordBasis, Fin.sum_univ_four]
  have hzero (α : Fin 4) (hα : α ≠ 0) :
      (fun y ↦ schwarzschildDiag m y α * schwarzschildStaticVec m y α) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [schwarzschildStaticVec_spatial m y α hα]
  have hv (α : Fin 4) (hα : α ≠ 0) := schwarzschildStaticVec_spatial m x.1 α hα
  rw [hv 1 (by simp), hv 2 (by simp), hv 3 (by simp), zero_mul, zero_mul, zero_mul,
    add_zero, add_zero, add_zero]
  rcases fin4_eq μ with rfl | rfl | rfl | rfl
  · rw [partialDeriv_staticLower0 x 0]; simp [Fin.sum_univ_four]
  · rw [hzero 1 (by simp), partialDeriv_const, partialDeriv_staticLower0 x 1]
    have hl := schwarzschildDomain_lapse_pos x.2
    simp only [Fin.sum_univ_four, schwarzschildStaticVec_def, schwarzschildDiag_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_add, add_zero, mul_one, zero_sub, neg_neg]
    rw [show (Real.sqrt (1 - 2 * m / x.1 1))⁻¹ * (m / (x.1 1 ^ 2 * Real.sqrt (1 - 2 * m / x.1 1)))
        = m / (x.1 1 ^ 2 * Real.sqrt (1 - 2 * m / x.1 1) ^ 2) by ring, Real.sq_sqrt hl.le]
    field_simp [x.2.1.ne', hl.ne']
  · rw [hzero 2 (by simp), partialDeriv_const, partialDeriv_staticLower0 x 2]
    simp [Fin.sum_univ_four]
  · rw [hzero 3 (by simp), partialDeriv_const, partialDeriv_staticLower0 x 3]
    simp [Fin.sum_univ_four]

theorem schwarzschildStaticObs_accel_ne_zero {m : ℝ} (hm : m ≠ 0) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).accel x ≠ 0 := by
  intro ha
  have hc := congrArg (fun v ↦ chartTangentEquiv (schwarzschildDomain m) x v 1) ha
  rw [schwarzschildStaticObs_accel_coords, map_zero] at hc
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, div_eq_zero_iff] at hc
  exact hc.elim hm (pow_ne_zero 2 x.2.1.ne')

@[simp] theorem schwarzschildStaticObs_vorticity (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).vorticity x = 0 :=
  (chartMetricOfDiag_static_kinematics (schwarzschildDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag m) (schwarzschildDiag_ne_zero m) (schwarzschildStaticVec m)
    (contDiffOn_schwarzschildStaticVec m) (schwarzschildStaticVec_spatial m)
    (schwarzschildStaticObs m) rfl x
    (inv_ne_zero (Real.sqrt_pos.mpr (schwarzschildDomain_lapse_pos x.2)).ne')).1

@[simp] theorem schwarzschildStaticObs_extrinsicCurv (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).extrinsicCurv x = 0 :=
  (chartMetricOfDiag_static_kinematics (schwarzschildDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag m) (schwarzschildDiag_ne_zero m) (schwarzschildStaticVec m)
    (contDiffOn_schwarzschildStaticVec m) (schwarzschildStaticVec_spatial m)
    (schwarzschildStaticObs m) rfl x
    (inv_ne_zero (Real.sqrt_pos.mpr (schwarzschildDomain_lapse_pos x.2)).ne')).2
    (schwarzschildDiag_partialDeriv_zero m x.2)

@[simp] theorem schwarzschildStaticObs_expansion (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).expansion x = 0 := by
  rw [← (schwarzschildStaticObs m).metricTrace_extrinsicCurv x,
    schwarzschildStaticObs_extrinsicCurv, LinearMap.BilinForm.metricTrace_zero]

@[simp] theorem schwarzschildStaticObs_shear (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).shear x = 0 := by
  ext v w; rw [ObserverField.shear_apply, ← ObserverField.extrinsicCurv_apply,
    schwarzschildStaticObs_extrinsicCurv, schwarzschildStaticObs_expansion]; simp

@[simp] theorem schwarzschildStaticObs_vorticityScalar (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).vorticityScalar x = 0 :=
  (schwarzschildStaticObs m).vorticityScalar_eq_zero_of_vorticity_eq_zero
    (schwarzschildStaticObs_vorticity m x)

@[simp] theorem schwarzschildStaticObs_shearScalar (m : ℝ) (x : schwarzschildDomain m) :
    (schwarzschildStaticObs m).shearScalar x = 0 :=
  (schwarzschildStaticObs m).shearScalar_eq_zero_of_shear_eq_zero
    (schwarzschildStaticObs_shear m x)

theorem schwarzschildStaticObs_totallyGeodesicFoliation (m : ℝ) :
    (schwarzschildStaticObs m).almostProduct.IsDistFoliation ∧
      (schwarzschildStaticObs m).almostProduct.IsDistGeodesic :=
  ((schwarzschildStaticObs m).spatialDist_totallyGeodesicFoliation_iff).mpr
    ⟨schwarzschildStaticObs_vorticity m, schwarzschildStaticObs_shear m,
      schwarzschildStaticObs_expansion m⟩

theorem schwarzschildStaticObs_isInvolutiveDistribution (m : ℝ) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (schwarzschildStaticObs m).spatialDist :=
  ((schwarzschildStaticObs m).spatialDist_isInvolutiveDistribution_iff).mpr
    (schwarzschildStaticObs_vorticity m)

private theorem contDiffOn_schwarzschildStaticVec_geodesic (m : ℝ) (hm : 0 < m) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildStaticVec m x i) (schwarzschildGeodesicDomain m) :=
  (contDiffOn_schwarzschildStaticVec m i).mono fun _ hx ↦
    schwarzschildGeodesicDomain_subset hm.le hx

/-- Static Schwarzschild observer restricted to `schwarzschildGeodesicDomain m` (`r > 3m`). -/
def schwarzschildGeodesicStaticObs (m : ℝ) (hm : 0 < m) :
    ObserverField (schwarzschildGeodesicMetric m hm) where
  toContMDiffSection := chartVecSection (schwarzschildGeodesicDomain m) (schwarzschildStaticVec m)
    (contDiffOn_schwarzschildStaticVec_geodesic m hm)
  norm_sq x := by
    rw [schwarzschildGeodesicMetric_apply, chartTangentEquiv_chartVecSection]
    exact schwarzschildStaticVec_norm_sq (schwarzschildGeodesicDomain_subset hm.le x.2)

@[simp] theorem schwarzschildGeodesicStaticObs_coords (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    chartTangentEquiv (schwarzschildGeodesicDomain m) x (schwarzschildGeodesicStaticObs m hm x) =
      ![(Real.sqrt (1 - 2 * m / x.1 1))⁻¹, 0, 0, 0] :=
  chartTangentEquiv_chartVecSection _ _ _ x

@[simp] theorem schwarzschildGeodesicStaticObs_vorticity (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicStaticObs m hm).vorticity x = 0 :=
  (chartMetricOfDiag_static_kinematics (schwarzschildGeodesicDomain m) (schwarzschildDiag m)
    (contDiffOn_schwarzschildDiag_geodesic m hm) (schwarzschildDiag_ne_zero_geodesic m hm)
    (schwarzschildStaticVec m) (contDiffOn_schwarzschildStaticVec_geodesic m hm)
    (schwarzschildStaticVec_spatial m) (schwarzschildGeodesicStaticObs m hm) rfl x
    (inv_ne_zero (Real.sqrt_pos.mpr (schwarzschildGeodesicDomain_lapse_pos hm x.2)).ne')).1

theorem schwarzschildGeodesicStaticObs_isDistFoliation (m : ℝ) (hm : 0 < m) :
    (schwarzschildGeodesicStaticObs m hm).almostProduct.IsDistFoliation :=
  ((schwarzschildGeodesicStaticObs m hm).spatialDist_isDistFoliation_iff).mpr
    (schwarzschildGeodesicStaticObs_vorticity m hm)

theorem schwarzschildGeodesicStaticObs_isInvolutiveDistribution (m : ℝ) (hm : 0 < m) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (schwarzschildGeodesicStaticObs m hm).spatialDist :=
  ((schwarzschildGeodesicStaticObs m hm).spatialDist_isInvolutiveDistribution_iff).mpr
    (schwarzschildGeodesicStaticObs_vorticity m hm)

end StaticObserver

/-! ### 3. Diagonal Schwarzschild Tetrads -/

section DiagTetrads

/-- Coordinate components `e_A^μ` of the diagonal Schwarzschild orthonormal tetrad
`diag((1 - 2m/r)^{-1/2}, (1 - 2m/r)^{1/2}, 1/r, 1/(r sin θ))`. -/
def schwarzschildDiagTetradVec (m : ℝ) (A : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match A with
  | 0 => ![(Real.sqrt (1 - 2 * m / x 1))⁻¹, 0, 0, 0]
  | 1 => ![0, Real.sqrt (1 - 2 * m / x 1), 0, 0]
  | 2 => ![0, 0, (x 1)⁻¹, 0]
  | 3 => ![0, 0, 0, (x 1 * Real.sin (x 2))⁻¹]

theorem schwarzschildDiagTetradVec_def (m : ℝ) (A : Fin 4) (x : Fin 4 → ℝ) :
    schwarzschildDiagTetradVec m A x =
      match A with
      | 0 => ![(Real.sqrt (1 - 2 * m / x 1))⁻¹, 0, 0, 0]
      | 1 => ![0, Real.sqrt (1 - 2 * m / x 1), 0, 0]
      | 2 => ![0, 0, (x 1)⁻¹, 0]
      | 3 => ![0, 0, 0, (x 1 * Real.sin (x 2))⁻¹] := by
  unfold schwarzschildDiagTetradVec; rfl

private theorem contDiffOn_schwarzschildDiagTetradVec (m : ℝ) (A i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildDiagTetradVec m A x i) (schwarzschildDomain m) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt (1 - 2 * m / x 1))
      (schwarzschildDomain m) :=
    contDiffOn_sqrt_of_pos (contDiffOn_schwarzschildLapse m)
      (fun _ hx ↦ schwarzschildDomain_lapse_pos hx)
  fin_cases A <;> fin_cases i
  all_goals first
    | exact contDiffOn_const | exact hsqrt
    | exact hsqrt.inv fun _ hx ↦ (Real.sqrt_pos.mpr (schwarzschildDomain_lapse_pos hx)).ne'
    | exact (contDiff_coord 1).contDiffOn.inv fun _ hx ↦ hx.1.ne'
    | exact ((contDiff_coord 1).contDiffOn.mul
        (Real.contDiff_sin.comp (contDiff_coord 2)).contDiffOn).inv fun _ hx ↦
          mul_ne_zero hx.1.ne' (schwarzschildDomain_sin_pos hx).ne'

private theorem schwarzschildDiagTetradVec_ortho (m : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) (A B : Fin 4) :
    ∑ i : Fin 4, schwarzschildDiag m x i * schwarzschildDiagTetradVec m A x i *
        schwarzschildDiagTetradVec m B x i =
      minkowskiEta 3 A B := by
  have hr := hx.1; have hl := schwarzschildDomain_lapse_pos hx
  have hsin := schwarzschildDomain_sin_pos hx
  have hsq : Real.sqrt (1 - 2 * m / x 1) ^ 2 = 1 - 2 * m / x 1 := Real.sq_sqrt hl.le
  rw [minkowskiEta_apply]
  rcases fin4_eq A with rfl | rfl | rfl | rfl <;> rcases fin4_eq B with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, minkowskiDiag_three_eq, ↓reduceIte, Fin.reduceEq,
      schwarzschildDiag_def, schwarzschildDiagTetradVec_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add]
  · rw [show -(1 - 2 * m / x 1) * (Real.sqrt (1 - 2 * m / x 1))⁻¹ *
        (Real.sqrt (1 - 2 * m / x 1))⁻¹ =
      -(1 - 2 * m / x 1) / (Real.sqrt (1 - 2 * m / x 1) ^ 2) by ring, hsq, neg_div, div_self hl.ne']
  · rw [show (1 - 2 * m / x 1)⁻¹ * Real.sqrt (1 - 2 * m / x 1) * Real.sqrt (1 - 2 * m / x 1) =
      (1 - 2 * m / x 1)⁻¹ * (Real.sqrt (1 - 2 * m / x 1) ^ 2) by ring, hsq, inv_mul_cancel₀ hl.ne']
  · field_simp [hr.ne']
  · field_simp [hr.ne', hsin.ne']

/-- The diagonal orthonormal tetrad on `schwarzschildDomain m` associated to
`schwarzschildStaticObs`. -/
def schwarzschildStaticTetrad (m : ℝ) : OrthonormalTetrad 3 (schwarzschildMetric m) :=
  OrthonormalTetrad.ofChart (schwarzschildMetric m) (schwarzschildDiagTetradVec m)
    (contDiffOn_schwarzschildDiagTetradVec m) fun x A B ↦ by
      rw [schwarzschildMetric_apply, chartTangentEquiv_chartVecSection,
        chartTangentEquiv_chartVecSection]
      exact schwarzschildDiagTetradVec_ortho m x.2 A B

@[simp] theorem schwarzschildStaticTetrad_observer (m : ℝ) :
    (schwarzschildStaticTetrad m).observer = schwarzschildStaticObs m := by
  ext x; apply (chartTangentEquiv (schwarzschildDomain m) x).injective
  rw [OrthonormalTetrad.observer_apply, schwarzschildStaticTetrad,
    OrthonormalTetrad.ofChart_vec_apply, chartTangentEquiv_chartVecSection,
    schwarzschildStaticObs_coords, schwarzschildDiagTetradVec_def]

private theorem contDiffOn_schwarzschildDiagTetradVec_geodesic (m : ℝ) (hm : 0 < m)
    (A i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildDiagTetradVec m A x i) (schwarzschildGeodesicDomain m) :=
  (contDiffOn_schwarzschildDiagTetradVec m A i).mono fun _ hx ↦
    schwarzschildGeodesicDomain_subset hm.le hx

/-- The diagonal orthonormal tetrad on `schwarzschildGeodesicDomain m` (`r > 3m`) for `m > 0`. -/
def schwarzschildDiagTetrad (m : ℝ) (hm : 0 < m) :
    OrthonormalTetrad 3 (schwarzschildGeodesicMetric m hm) :=
  OrthonormalTetrad.ofChart (schwarzschildGeodesicMetric m hm) (schwarzschildDiagTetradVec m)
    (contDiffOn_schwarzschildDiagTetradVec_geodesic m hm) fun x A B ↦ by
      rw [schwarzschildGeodesicMetric_apply, chartTangentEquiv_chartVecSection,
        chartTangentEquiv_chartVecSection]
      exact schwarzschildDiagTetradVec_ortho m (schwarzschildGeodesicDomain_subset hm.le x.2) A B

@[simp] theorem schwarzschildDiagTetrad_vec_coords (m : ℝ) (hm : 0 < m) (A : Fin 4)
    (x : schwarzschildGeodesicDomain m) :
    chartTangentEquiv (schwarzschildGeodesicDomain m) x ((schwarzschildDiagTetrad m hm).vec A x) =
      schwarzschildDiagTetradVec m A x.1 := by
  rw [schwarzschildDiagTetrad, OrthonormalTetrad.ofChart_vec_apply,
    chartTangentEquiv_chartVecSection]

@[simp] theorem schwarzschildDiagTetrad_observer (m : ℝ) (hm : 0 < m) :
    (schwarzschildDiagTetrad m hm).observer = schwarzschildGeodesicStaticObs m hm := by
  ext x; apply (chartTangentEquiv (schwarzschildGeodesicDomain m) x).injective
  rw [OrthonormalTetrad.observer_apply, schwarzschildDiagTetrad_vec_coords,
    schwarzschildGeodesicStaticObs_coords, schwarzschildDiagTetradVec_def]

end DiagTetrads

end Papers.arxiv_2408_16513
