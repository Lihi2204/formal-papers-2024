module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.SchwarzschildExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Schwarzschild Meridional Geodesic Observer and Local Lorentz Boost (Section 4.3)

This module formalizes the meridional geodesic observer `\tilde{u}` on `{r > 3m}` (`m > 0`) in
exterior Schwarzschild spacetime, its vanishing acceleration, expansion and polar blow-ups at
`θ → 0⁺` and `θ → π⁻`, full vorticity and shear tensors, non-foliation, vorticity and shear
scalars, the Eq. (555) erratum counterexample, and the local `(0, 2)` Lorentz boost from Section 4.3
of Blixt, Jiménez Cano, and Wojnar, *Foliation-generating observers under Lorentz transformations*
(`arXiv:2408.16513v2`), under standard Lean axioms.

## Main declarations

* `schwarzschildGeodesicVec`, `schwarzschildGeodesicObs`, `schwarzschildGeodesicObs_accel`,
  `schwarzschildGeodesicObs_expansion`, `schwarzschildGeodesicObs_expansion_cot`,
  `schwarzschildGeodesicObs_expansion_tendsto_zero_atTop`,
  `schwarzschildGeodesicObs_expansion_tendsto_pi_atBot`: meridional geodesic observer (`m > 0`,
  `r > 3m`), vanishing acceleration, expansion, and polar blow-up limits.
* `schwarzschildGeodesicObs_vorticity_basis`, `schwarzschildGeodesicObs_vorticity_eq_zero_iff`,
  `schwarzschildGeodesicObs_not_isDistFoliation`,
  `schwarzschildGeodesicObs_not_isInvolutiveDistribution`, `schwarzschildGeodesicObs_shear_basis`,
  `schwarzschildGeodesicObs_shear_basis_of_cos_ne_zero`,
  `schwarzschildGeodesicObs_vorticityScalar`,
  `schwarzschildGeodesicObs_vorticityScalar_paperSign_false`,
  `schwarzschildGeodesicObs_shearScalar`, `schwarzschildGeodesicObs_shearScalar_cot`: vorticity,
  non-foliation (`r = 6m` locus only), shear tensor, and scalars.
* `schwarzschildBoostMatrix`, `isLorentzMatrix_schwarzschildBoostMatrix`,
  `contMDiff_schwarzschildBoostMatrix`, `schwarzschildBoostMatrix_generates_geodesicObs`: local
  `(0, 2)` Lorentz boost mapping `schwarzschildDiagTetrad` to `schwarzschildGeodesicObs`.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`), Section 4.3, lines 513–577:
  - Eq. `\eqref{eq:Schwutilde}` (line 521), Eqs. (530)–(551): `schwarzschildGeodesicObs*`.
  - Eqs. (555)–(556): `schwarzschildGeodesicObs_vorticityScalar*`, `..._shearScalar*`.
  - Eqs. (569)–(576): `schwarzschildBoostMatrix`, `schwarzschildBoostMatrix_generates_geodesicObs`.

## Formalization notes

* Section 4.3, Eq. (555) (`arXiv:2408.16513v2`): omits the absolute value on `r - 6m` in
  `ω = (1/2) √(m / (2 r³)) ((r - 6m) / (r - 3m))`, making the printed RHS negative for
  `3m < r < 6m` whereas `√(ω_{μν} ω^{μν}) ≥ 0` (`schwarzschildGeodesicObs_vorticityScalar`,
  `schwarzschildGeodesicObs_vorticityScalar_paperSign_false`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 0. Private Coordinate & Matrix Helpers -/

section Helpers

private theorem fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private theorem fin4_antisymm_ext (F M : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ a b, F a b = -F b a) (hM : ∀ a b, M a b = -M b a)
    (h01 : F 0 1 = M 0 1) (h02 : F 0 2 = M 0 2) (h12 : F 1 2 = M 1 2)
    (h3 : ∀ a : Fin 4, a ≠ 3 → F a 3 = 0 ∧ M a 3 = 0) {μ ν : Fin 4} : F μ ν = M μ ν := by
  have hd {K : Fin 4 → Fin 4 → ℝ} (hK : ∀ a b, K a b = -K b a) (a) : K a a = 0 := by
    linarith [hK a a]
  have hz {a : Fin 4} (ha : a ≠ 3) : F a 3 = M a 3 := (h3 a ha).1.trans (h3 a ha).2.symm
  rcases fin4_eq μ with rfl | rfl | rfl | rfl <;> rcases fin4_eq ν with rfl | rfl | rfl | rfl
  all_goals first
    | rw [hd hF, hd hM] | exact h01 | exact h02 | exact h12 | exact hz (by decide)
    | rw [hF, hM, h01] | rw [hF, hM, h02] | rw [hF, hM, h12] | rw [hF, hM, hz (by decide)]

private theorem fin4_symm_ext (F M : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ a b, F a b = F b a) (hM : ∀ a b, M a b = M b a)
    (h00 : F 0 0 = M 0 0) (h01 : F 0 1 = M 0 1) (h02 : F 0 2 = M 0 2) (h11 : F 1 1 = M 1 1)
    (h12 : F 1 2 = M 1 2) (h22 : F 2 2 = M 2 2) (h33 : F 3 3 = M 3 3)
    (h3 : ∀ a : Fin 4, a ≠ 3 → F a 3 = 0 ∧ M a 3 = 0) {μ ν : Fin 4} : F μ ν = M μ ν := by
  have hz {a : Fin 4} (ha : a ≠ 3) : F a 3 = M a 3 := (h3 a ha).1.trans (h3 a ha).2.symm
  rcases fin4_eq μ with rfl | rfl | rfl | rfl <;> rcases fin4_eq ν with rfl | rfl | rfl | rfl
  all_goals first
    | exact h00 | exact h01 | exact h02 | exact h11 | exact h12 | exact h22 | exact h33
    | exact hz (by decide) | (rw [hF, hM]; exact h01) | (rw [hF, hM]; exact h02)
    | (rw [hF, hM]; exact h12) | (rw [hF, hM]; exact hz (by decide))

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

end Helpers

/-! ### 1. Meridional Geodesic Observer, Kinematics, Polar Singularity, and Scalars -/

section GeodesicObserver

/-- Coordinate components `((√(1 - 3m/r))⁻¹, 0, √(m / (r² (r - 3m))), 0)` of the meridional
geodesic Schwarzschild observer. -/
def schwarzschildGeodesicVec (m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(Real.sqrt (1 - 3 * m / x 1))⁻¹, 0, Real.sqrt (m / (x 1 ^ 2 * (x 1 - 3 * m))), 0]

theorem schwarzschildGeodesicVec_def (m : ℝ) (x : Fin 4 → ℝ) : schwarzschildGeodesicVec m x =
    ![(Real.sqrt (1 - 3 * m / x 1))⁻¹, 0, Real.sqrt (m / (x 1 ^ 2 * (x 1 - 3 * m))), 0] := by
  unfold schwarzschildGeodesicVec; rfl

theorem schwarzschildGeodesicVec_eq_rpow {m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) : schwarzschildGeodesicVec m x =
    ![(1 - 3 * m / x 1) ^ (-(1 / 2 : ℝ)), 0, Real.sqrt (m / (x 1 ^ 2 * (x 1 - 3 * m))), 0] := by
  rw [schwarzschildGeodesicVec_def]; ext i; fin_cases i
  · rw [Real.rpow_neg (schwarzschildGeodesicDomain_geodesicLapse_pos hx).le, ← Real.sqrt_eq_rpow]
  all_goals rfl

private theorem contDiffOn_schwarzschildGeodesicVec (m : ℝ) (hm : 0 < m) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ schwarzschildGeodesicVec m x i) (schwarzschildGeodesicDomain m) := by
  have hl : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 1 - 3 * m / x 1)
      (schwarzschildGeodesicDomain m) :=
    contDiffOn_const.sub (contDiffOn_const.div (contDiff_coord 1).contDiffOn
      fun _ hx ↦ (schwarzschildGeodesicDomain_r_pos hx).ne')
  have hden : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1 ^ 2 * (x 1 - 3 * m))
      (schwarzschildGeodesicDomain m) :=
    (((contDiff_coord 1).pow 2).mul ((contDiff_coord 1).sub contDiff_const)).contDiffOn
  fin_cases i
  · exact (contDiffOn_sqrt_of_pos hl
      (fun _ hx ↦ schwarzschildGeodesicDomain_geodesicLapse_pos hx)).inv fun _ hx ↦
        (Real.sqrt_pos.mpr (schwarzschildGeodesicDomain_geodesicLapse_pos hx)).ne'
  · exact contDiffOn_const
  · exact contDiffOn_sqrt_of_pos (contDiffOn_const.div hden fun _ hx ↦
        (mul_pos (sq_pos_of_pos (schwarzschildGeodesicDomain_r_pos hx))
          (schwarzschildGeodesicDomain_sub_three_mul_pos hx)).ne')
      fun _ hx ↦ div_pos hm (mul_pos (sq_pos_of_pos (schwarzschildGeodesicDomain_r_pos hx))
        (schwarzschildGeodesicDomain_sub_three_mul_pos hx))
  · exact contDiffOn_const

/-- Meridional geodesic Schwarzschild observer `\tilde{u}` for `m > 0` on
`schwarzschildGeodesicDomain m` (`r > 3m`). -/
def schwarzschildGeodesicObs (m : ℝ) (hm : 0 < m) :
    ObserverField (schwarzschildGeodesicMetric m hm) where
  toContMDiffSection := chartVecSection (schwarzschildGeodesicDomain m)
    (schwarzschildGeodesicVec m) (contDiffOn_schwarzschildGeodesicVec m hm)
  norm_sq x := by
    rw [schwarzschildGeodesicMetric_apply, chartTangentEquiv_chartVecSection]
    have hr := schwarzschildGeodesicDomain_r_pos x.2
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
    have h12 : 1 - 2 * m / x.1 1 = (x.1 1 - 2 * m) / x.1 1 := by field_simp [hr.ne']
    have h13 : 1 - 3 * m / x.1 1 = (x.1 1 - 3 * m) / x.1 1 := by field_simp [hr.ne']
    have h1 : x.1 1 - m * 3 ≠ 0 := by linarith
    simp only [Fin.sum_univ_four, schwarzschildDiag_def, schwarzschildGeodesicVec_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    rw [show -(1 - 2 * m / x.1 1) * (Real.sqrt (1 - 3 * m / x.1 1))⁻¹ *
          (Real.sqrt (1 - 3 * m / x.1 1))⁻¹ =
        -(1 - 2 * m / x.1 1) / (Real.sqrt (1 - 3 * m / x.1 1) ^ 2) by ring,
      show x.1 1 ^ 2 * Real.sqrt (m / (x.1 1 ^ 2 * (x.1 1 - 3 * m))) *
          Real.sqrt (m / (x.1 1 ^ 2 * (x.1 1 - 3 * m))) =
        x.1 1 ^ 2 * (Real.sqrt (m / (x.1 1 ^ 2 * (x.1 1 - 3 * m))) ^ 2) by ring,
      Real.sq_sqrt (schwarzschildGeodesicDomain_geodesicLapse_pos x.2).le,
      Real.sq_sqrt (div_nonneg hm.le (mul_pos (sq_pos_of_pos hr) hr3).le), h12, h13]
    field_simp [hr.ne', hr3.ne', h1]; ring

@[simp] theorem schwarzschildGeodesicObs_coords (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    chartTangentEquiv (schwarzschildGeodesicDomain m) x (schwarzschildGeodesicObs m hm x) =
      ![(Real.sqrt (1 - 3 * m / x.1 1))⁻¹, 0,
        Real.sqrt (m / (x.1 1 ^ 2 * (x.1 1 - 3 * m))), 0] :=
  chartTangentEquiv_chartVecSection _ _ _ x

private theorem partialDeriv_geodesicLower0 {m : ℝ} (x : schwarzschildGeodesicDomain m)
    (μ : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y 0 * schwarzschildGeodesicVec m y 0) μ x.1 =
      if μ = 1 then -(m * (x.1 1 - 6 * m)) /
        (2 * x.1 1 * (x.1 1 - 3 * m) * Real.sqrt (x.1 1 * (x.1 1 - 3 * m))) else 0 := by
  let φ : ℝ → ℝ := fun r ↦ -(r - 2 * m) * (Real.sqrt (r * (r - 3 * m)))⁻¹
  have hev : (fun y : Fin 4 → ℝ ↦ schwarzschildDiag m y 0 * schwarzschildGeodesicVec m y 0)
      =ᶠ[𝓝 x.1] fun y ↦ φ (y 1) := by
    filter_upwards [(schwarzschildGeodesicDomain m).isOpen.mem_nhds x.2] with y hy
    have hr := schwarzschildGeodesicDomain_r_pos hy
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos hy
    dsimp [φ]; rw [schwarzschildDiag_zero, schwarzschildGeodesicVec_def, Matrix.cons_val_zero,
      show 1 - 2 * m / y 1 = (y 1 - 2 * m) / y 1 by field_simp [hr.ne'],
      show 1 - 3 * m / y 1 = (y 1 - 3 * m) / y 1 by field_simp [hr.ne'],
      Real.sqrt_div hr3.le, Real.sqrt_mul hr.le]
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hr3).ne']
    rw [Real.sq_sqrt hr.le]; ring
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hp : 0 < x.1 1 * (x.1 1 - 3 * m) := mul_pos hr hr3
  have hsq := (Real.sqrt_pos.mpr hp).ne'
  have hd := (((hasDerivAt_id (x.1 1)).sub_const (2 * m)).fun_neg).fun_mul
    (((Real.hasDerivAt_sqrt hp.ne').comp (x.1 1)
      ((hasDerivAt_id (x.1 1)).fun_mul ((hasDerivAt_id (x.1 1)).sub_const (3 * m)))).inv hsq)
  rw [partialDeriv_r_of_eq hev hd μ]; split_ifs
  · dsimp; rw [Real.sq_sqrt hp.le]
    set d3 := x.1 1 - 3 * m; field_simp [hr.ne', hr3.ne', hsq]; ring
  · rfl

private theorem partialDeriv_geodesicLower2 {m : ℝ} (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (μ : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y 2 * schwarzschildGeodesicVec m y 2) μ x.1 =
      if μ = 1 then Real.sqrt m * (x.1 1 - 6 * m) /
        (2 * (x.1 1 - 3 * m) * Real.sqrt (x.1 1 - 3 * m)) else 0 := by
  let φ : ℝ → ℝ := fun r ↦ Real.sqrt m * (r * (Real.sqrt (r - 3 * m))⁻¹)
  have hev : (fun y : Fin 4 → ℝ ↦ schwarzschildDiag m y 2 * schwarzschildGeodesicVec m y 2)
      =ᶠ[𝓝 x.1] fun y ↦ φ (y 1) := by
    filter_upwards [(schwarzschildGeodesicDomain m).isOpen.mem_nhds x.2] with y hy
    have hr := schwarzschildGeodesicDomain_r_pos hy
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos hy
    dsimp [φ]; rw [schwarzschildDiag_two, schwarzschildGeodesicVec_def]; simp only [Matrix.cons_val]
    rw [Real.sqrt_div hm.le, Real.sqrt_mul (sq_nonneg (y 1)), Real.sqrt_sq hr.le]
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr3).ne']
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hs3 := (Real.sqrt_pos.mpr hr3).ne'
  have hd := ((hasDerivAt_id (x.1 1)).fun_mul (((Real.hasDerivAt_sqrt hr3.ne').comp (x.1 1)
    ((hasDerivAt_id (x.1 1)).sub_const (3 * m))).inv hs3)).const_mul (Real.sqrt m)
  rw [partialDeriv_r_of_eq hev hd μ]; split_ifs
  · dsimp; rw [Real.sq_sqrt hr3.le]
    set d3 := x.1 1 - 3 * m; field_simp [hr3.ne', hs3]; ring
  · rfl

private theorem partialDeriv_geodesicLower_zero_of_ne_one {m : ℝ} (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (a : Fin 4) {b : Fin 4} (hb : b ≠ 1) :
    partialDeriv (fun y ↦ schwarzschildDiag m y a * schwarzschildGeodesicVec m y a) b x.1 = 0 := by
  rcases fin4_eq a with rfl | rfl | rfl | rfl
  · rw [partialDeriv_geodesicLower0 x b, ite_eq_right_iff.mpr fun h ↦ (hb h).elim]
  · simp [schwarzschildGeodesicVec_def, partialDeriv_const]
  · rw [partialDeriv_geodesicLower2 hm x b, ite_eq_right_iff.mpr fun h ↦ (hb h).elim]
  · simp [schwarzschildGeodesicVec_def, partialDeriv_const]

private theorem partialDeriv_geodesicLower_zero_of_odd {m : ℝ}
    (x : schwarzschildGeodesicDomain m) {a : Fin 4} (ha : a = 1 ∨ a = 3) (b : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y a * schwarzschildGeodesicVec m y a) b x.1 = 0 := by
  have hz : (fun y ↦ schwarzschildDiag m y a * schwarzschildGeodesicVec m y a) = fun _ ↦ 0 :=
    funext fun y ↦ by rcases ha with rfl | rfl <;> simp [schwarzschildGeodesicVec_def]
  rw [hz, partialDeriv_const]

/-- The meridional Schwarzschild observer `schwarzschildGeodesicObs` is geodesic. -/
@[simp] theorem schwarzschildGeodesicObs_accel (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) : (schwarzschildGeodesicObs m hm).accel x = 0 := by
  refine chart_eq_of_metric_basis (schwarzschildGeodesicMetric m hm) fun μ ↦ ?_
  rw [map_zero, zero_apply]
  have hlhs := schwarzschildGeodesicMetric_metric_accel_basis m hm (schwarzschildGeodesicVec m)
    (contDiffOn_schwarzschildGeodesicVec m hm) (schwarzschildGeodesicObs m hm) rfl x μ
  rw [hlhs, Fin.sum_univ_four]
  have hv1 : schwarzschildGeodesicVec m x.1 1 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
  have hv3 : schwarzschildGeodesicVec m x.1 3 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
  rw [hv1, hv3, zero_mul, zero_mul, add_zero, add_zero]
  have hz (a : Fin 4) {b : Fin 4} (hb : b ≠ 1) :=
    partialDeriv_geodesicLower_zero_of_ne_one hm x a hb
  have ho {a : Fin 4} (ha : a = 1 ∨ a = 3) (b : Fin 4) :=
    partialDeriv_geodesicLower_zero_of_odd x ha b
  rcases fin4_eq μ with rfl | rfl | rfl | rfl
  · rw [hz 0 (by decide), hz 0 (by decide), hz 2 (by decide)]; ring
  · rw [ho (Or.inl rfl) 0, ho (Or.inl rfl) 2, partialDeriv_geodesicLower0 x 1,
      partialDeriv_geodesicLower2 hm x 1]
    have hr := schwarzschildGeodesicDomain_r_pos x.2
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
    simp only [schwarzschildGeodesicVec_def, Matrix.cons_val_zero, Matrix.cons_val, ↓reduceIte,
      zero_sub]
    rw [show 1 - 3 * m / x.1 1 = (x.1 1 - 3 * m) / x.1 1 by field_simp [hr.ne'],
      Real.sqrt_div hr3.le, Real.sqrt_mul hr.le, Real.sqrt_div hm.le,
      Real.sqrt_mul (sq_nonneg (x.1 1)), Real.sqrt_sq hr.le]
    field_simp [hr.ne', hr3.ne', (Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hr3).ne']
    rw [Real.sq_sqrt hm.le]; ring
  · rw [hz 2 (by decide), hz 2 (by decide), hz 0 (by decide)]; ring
  · rw [ho (Or.inr rfl) 0, ho (Or.inr rfl) 2, hz 0 (by decide), hz 2 (by decide)]; ring

private theorem partialDeriv_schwarzschildDiag_two_eq (m : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain m) (μ : Fin 4) :
    partialDeriv (fun y ↦ schwarzschildDiag m y μ) 2 x =
      if μ = 3 then 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have hcd := ((schwarzschildDiag_contDiffOn m μ).contDiffAt
    ((schwarzschildDomain m).isOpen.mem_nhds hx)).differentiableAt (by simp)
  rcases fin4_eq μ with rfl | rfl | rfl | rfl
  · exact partialDeriv_eq_zero_of_independent hcd (Filter.Eventually.of_forall fun _ ↦ by simp)
  · exact partialDeriv_eq_zero_of_independent hcd (Filter.Eventually.of_forall fun _ ↦ by simp)
  · exact partialDeriv_eq_zero_of_independent hcd (Filter.Eventually.of_forall fun _ ↦ by simp)
  · simp only [↓reduceIte]; refine partialDeriv_eq_deriv hcd ?_
    have hev : (fun t : ℝ ↦ schwarzschildDiag m (Function.update x 2 t) 3) =
        fun θ ↦ x 1 ^ 2 * Real.sin θ ^ 2 := funext fun t ↦ by simp
    rw [hev]; convert ((Real.hasDerivAt_sin (x 2)).pow 2).const_mul (x 1 ^ 2) using 1; ring

private theorem partialDeriv_schwarzschildGeodesicVec_indep (m : ℝ) (hm : 0 < m)
    {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildGeodesicDomain m) {ν μ : Fin 4} (hν : ν ≠ 1) :
    partialDeriv (fun y ↦ schwarzschildGeodesicVec m y μ) ν x = 0 := by
  have hcd := ((contDiffOn_schwarzschildGeodesicVec m hm μ).contDiffAt
    ((schwarzschildGeodesicDomain m).isOpen.mem_nhds hx)).differentiableAt (by simp)
  refine partialDeriv_eq_zero_of_independent hcd (Filter.Eventually.of_forall fun _ ↦ ?_)
  fin_cases ν <;> try exact (hν rfl).elim
  all_goals fin_cases μ <;> simp [schwarzschildGeodesicVec_def]

private theorem partialDeriv_schwarzschildGeodesicVec_0_one {m : ℝ}
    (x : schwarzschildGeodesicDomain m) :
    partialDeriv (fun y ↦ schwarzschildGeodesicVec m y 0) 1 x.1 =
      -(3 * m / (2 * x.1 1 * (x.1 1 - 3 * m) * Real.sqrt (1 - 3 * m / x.1 1))) := by
  let φ : ℝ → ℝ := fun r ↦ Real.sqrt r * (Real.sqrt (r - 3 * m))⁻¹
  have hev : (fun y : Fin 4 → ℝ ↦ schwarzschildGeodesicVec m y 0) =ᶠ[𝓝 x.1] fun y ↦ φ (y 1) := by
    filter_upwards [(schwarzschildGeodesicDomain m).isOpen.mem_nhds x.2] with y hy
    have hr := schwarzschildGeodesicDomain_r_pos hy
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos hy
    dsimp [φ]; rw [schwarzschildGeodesicVec_def, Matrix.cons_val_zero,
      show 1 - 3 * m / y 1 = (y 1 - 3 * m) / y 1 by field_simp [hr.ne'],
      Real.sqrt_div hr3.le, inv_div]; ring
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hsr := (Real.sqrt_pos.mpr hr).ne'; have hs3 := (Real.sqrt_pos.mpr hr3).ne'
  have hd := (Real.hasDerivAt_sqrt hr.ne').fun_mul (((Real.hasDerivAt_sqrt hr3.ne').comp (x.1 1)
    ((hasDerivAt_id (x.1 1)).sub_const (3 * m))).inv hs3)
  rw [partialDeriv_r_of_eq hev hd 1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  dsimp; rw [show 1 - 3 * m / x.1 1 = (x.1 1 - 3 * m) / x.1 1 by field_simp [hr.ne'],
    Real.sqrt_div hr3.le, Real.sq_sqrt hr3.le]
  field_simp [hr.ne', hr3.ne', hsr, hs3]; rw [Real.sq_sqrt hr.le]; ring

private theorem partialDeriv_schwarzschildGeodesicVec_2_one {m : ℝ} (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    partialDeriv (fun y ↦ schwarzschildGeodesicVec m y 2) 1 x.1 =
      -(Real.sqrt m * (3 * x.1 1 - 6 * m)) /
        (2 * x.1 1 ^ 2 * (x.1 1 - 3 * m) * Real.sqrt (x.1 1 - 3 * m)) := by
  let φ : ℝ → ℝ := fun r ↦ Real.sqrt m * (r⁻¹ * (Real.sqrt (r - 3 * m))⁻¹)
  have hev : (fun y : Fin 4 → ℝ ↦ schwarzschildGeodesicVec m y 2) =ᶠ[𝓝 x.1] fun y ↦ φ (y 1) := by
    filter_upwards [(schwarzschildGeodesicDomain m).isOpen.mem_nhds x.2] with y hy
    have hr := schwarzschildGeodesicDomain_r_pos hy
    dsimp [φ]; rw [schwarzschildGeodesicVec_def]; simp only [Matrix.cons_val]
    rw [Real.sqrt_div hm.le, Real.sqrt_mul (sq_nonneg (y 1)), Real.sqrt_sq hr.le]; ring
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hs3 := (Real.sqrt_pos.mpr hr3).ne'
  have hd := ((hasDerivAt_inv hr.ne').fun_mul (((Real.hasDerivAt_sqrt hr3.ne').comp (x.1 1)
    ((hasDerivAt_id (x.1 1)).sub_const (3 * m))).inv hs3)).const_mul (Real.sqrt m)
  rw [partialDeriv_r_of_eq hev hd 1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  dsimp; rw [Real.sq_sqrt hr3.le]; field_simp [hr.ne', hr3.ne', hs3]; ring

/-- Expansion scalar `\tilde{\Theta} = √(m / (r - 3m)) * (cos θ / sin θ) / r`. -/
theorem schwarzschildGeodesicObs_expansion (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).expansion x =
      Real.sqrt (m / (x.1 1 - 3 * m)) * (Real.cos (x.1 2) / Real.sin (x.1 2)) / x.1 1 := by
  rw [ObserverField.expansion_def]
  change divVec (schwarzschildGeodesicMetric m hm).leviCivitaConnection
    (chartVecSection (schwarzschildGeodesicDomain m) (schwarzschildGeodesicVec m)
      (contDiffOn_schwarzschildGeodesicVec m hm)) x = _
  rw [schwarzschildGeodesicMetric_divVec, Fin.sum_univ_four]
  have hdiag (μ : Fin 4) := partialDeriv_schwarzschildDiag_two_eq m
    (schwarzschildGeodesicDomain_subset hm.le x.2) μ
  have hd0 (β : Fin 4) :=
    schwarzschildDiag_partialDeriv_zero m (schwarzschildGeodesicDomain_subset hm.le x.2) β
  have hv_zero (β : Fin 4) : partialDeriv (fun y ↦ schwarzschildGeodesicVec m y β) β x.1 = 0 := by
    fin_cases β
    · exact partialDeriv_schwarzschildGeodesicVec_indep m hm x.2 (by decide)
    · exact partialDeriv_const 0 1 x.1
    · exact partialDeriv_schwarzschildGeodesicVec_indep m hm x.2 (by decide)
    · exact partialDeriv_const 0 3 x.1
  have hsum_α (β : Fin 4) :
      ∑ α : Fin 4, (schwarzschildDiag m x.1 β)⁻¹ *
            partialDeriv (fun y ↦ schwarzschildDiag m y β) α x.1 *
            schwarzschildGeodesicVec m x.1 α =
        (schwarzschildDiag m x.1 β)⁻¹ * partialDeriv (fun y ↦ schwarzschildDiag m y β) 2 x.1 *
          schwarzschildGeodesicVec m x.1 2 := by
    rw [Fin.sum_univ_four]
    have hv1 : schwarzschildGeodesicVec m x.1 1 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
    have hv3 : schwarzschildGeodesicVec m x.1 3 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
    rw [hv1, hv3, hd0 β]; ring
  simp_rw [hv_zero, zero_add, hsum_α, hdiag]
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hsin := (schwarzschildGeodesicDomain_sin_pos x.2).ne'
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, schwarzschildDiag_three,
    schwarzschildGeodesicVec_def, Matrix.cons_val]
  rw [Real.sqrt_div hm.le, Real.sqrt_div hm.le, Real.sqrt_mul (sq_nonneg (x.1 1)),
    Real.sqrt_sq hr.le]
  field_simp [hr.ne', hsin]; ring

theorem schwarzschildGeodesicObs_expansion_cot (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).expansion x =
      Real.sqrt (m / (x.1 1 - 3 * m)) * Real.cot (x.1 2) / x.1 1 := by
  rw [schwarzschildGeodesicObs_expansion, Real.cot_eq_cos_div_sin]

private theorem tendsto_pole_cos_div_sin {F : Filter ℝ} {sgn : ℝ}
    (hsin : Tendsto Real.sin F (𝓝[>] 0)) (hcos : Tendsto (fun θ ↦ sgn * Real.cos θ) F (𝓝 1)) :
    Tendsto (fun θ ↦ sgn * (Real.cos θ / Real.sin θ)) F atTop :=
  ((tendsto_inv_nhdsGT_zero.comp hsin).atTop_mul_pos zero_lt_one hcos).congr fun _ ↦ by
    dsimp; ring

/-- Polar singularity at `θ → 0⁺`: `\tilde{\Theta}(t, r, θ, φ) → +∞` as `θ → 0⁺`. -/
theorem schwarzschildGeodesicObs_expansion_tendsto_zero_atTop (m : ℝ) (hm : 0 < m)
    {t r φ : ℝ} (hr3 : 3 * m < r) :
    Tendsto (fun θ : ℝ ↦ if hθ : θ ∈ Set.Ioo 0 Real.pi then
        (schwarzschildGeodesicObs m hm).expansion (⟨![t, r, θ, φ], by
          simpa [mem_schwarzschildGeodesicDomain] using ⟨by linarith, hr3, hθ⟩⟩) else 0)
      (𝓝[>] 0) atTop := by
  have hc : 0 < Real.sqrt (m / (r - 3 * m)) / r :=
    div_pos (Real.sqrt_pos.mpr (div_pos hm (sub_pos.mpr hr3))) (by linarith)
  have hsin : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa using Real.continuous_sin.tendsto 0 : Tendsto Real.sin (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
         exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2⟩
  have hcot := tendsto_pole_cos_div_sin hsin
    ((by simpa using Real.continuous_cos.tendsto 0 :
      Tendsto (fun θ ↦ (1 : ℝ) * Real.cos θ) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds)
  refine (hcot.const_mul_atTop hc).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  simp only [hθ, ↓reduceDIte, schwarzschildGeodesicObs_expansion, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Polar singularity at `θ → π⁻`: `\tilde{\Theta}(t, r, θ, φ) → -∞` as `θ → π⁻`. -/
theorem schwarzschildGeodesicObs_expansion_tendsto_pi_atBot (m : ℝ) (hm : 0 < m)
    {t r φ : ℝ} (hr3 : 3 * m < r) :
    Tendsto (fun θ : ℝ ↦ if hθ : θ ∈ Set.Ioo 0 Real.pi then
        (schwarzschildGeodesicObs m hm).expansion (⟨![t, r, θ, φ], by
          simpa [mem_schwarzschildGeodesicDomain] using ⟨by linarith, hr3, hθ⟩⟩) else 0)
      (𝓝[<] Real.pi) atBot := by
  have hc : 0 < Real.sqrt (m / (r - 3 * m)) / r :=
    div_pos (Real.sqrt_pos.mpr (div_pos hm (sub_pos.mpr hr3))) (by linarith)
  have hsin : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa using Real.continuous_sin.tendsto Real.pi :
        Tendsto Real.sin (𝓝 Real.pi) (𝓝 0)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
         exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2⟩
  have hneg_cot := tendsto_pole_cos_div_sin hsin
    ((by convert (Real.continuous_cos.tendsto Real.pi).const_mul (-1 : ℝ) using 1; norm_num :
      Tendsto (fun θ ↦ (-1 : ℝ) * Real.cos θ) (𝓝 Real.pi) (𝓝 1)).mono_left nhdsWithin_le_nhds)
  refine (tendsto_neg_atTop_atBot.comp (hneg_cot.const_mul_atTop hc)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  simp only [Function.comp_apply, hθ, ↓reduceDIte, schwarzschildGeodesicObs_expansion,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Full coordinate basis evaluation of the vorticity tensor `\tilde{ω}_{μν}` of
`schwarzschildGeodesicObs`. -/
theorem schwarzschildGeodesicObs_vorticity_basis (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (μ ν : Fin 4) :
    (schwarzschildGeodesicObs m hm).vorticity x
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x ν) =
      -((x.1 1 - 6 * m) / 4) * Real.sqrt (x.1 1 / (x.1 1 - 3 * m) ^ 3) *
        Matrix.of ![![0, m / x.1 1 ^ 2, 0, 0], ![-(m / x.1 1 ^ 2), 0, Real.sqrt (m / x.1 1), 0],
          ![0, -Real.sqrt (m / x.1 1), 0, 0], ![0, 0, 0, 0]] μ ν := by
  set Mat : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, m / x.1 1 ^ 2, 0, 0], ![-(m / x.1 1 ^ 2), 0, Real.sqrt (m / x.1 1), 0],
      ![0, -Real.sqrt (m / x.1 1), 0, 0], ![0, 0, 0, 0]]
  set c : ℝ := -((x.1 1 - 6 * m) / 4) * Real.sqrt (x.1 1 / (x.1 1 - 3 * m) ^ 3)
  have hω (a b : Fin 4) :
      (schwarzschildGeodesicObs m hm).vorticity x (chartCoordBasis _ x a) (chartCoordBasis _ x b) =
        (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ schwarzschildDiag m y a *
            schwarzschildGeodesicVec m y a) b x.1 -
          partialDeriv (fun y ↦ schwarzschildDiag m y b *
            schwarzschildGeodesicVec m y b) a x.1) := by
    have hsec : ((schwarzschildGeodesicObs m hm :
          Π y : schwarzschildGeodesicDomain m, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y)) =
        chartVecSection _ _ (contDiffOn_schwarzschildGeodesicVec m hm) := rfl
    rw [ObserverField.vorticity_apply, schwarzschildGeodesicObs_accel]
    simp only [map_zero, zero_apply, zero_mul, add_zero, sub_zero, hsec]
    exact congrArg ((2⁻¹ : ℝ) * ·)
      (schwarzschildGeodesicMetric_covDeriv_sub_comm m hm _
        (contDiffOn_schwarzschildGeodesicVec m hm) x b a)
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hsr := (Real.sqrt_pos.mpr hr).ne'; have hs3 := (Real.sqrt_pos.mpr hr3).ne'
  have hcube : Real.sqrt ((x.1 1 - 3 * m) ^ 3) = (x.1 1 - 3 * m) * Real.sqrt (x.1 1 - 3 * m) := by
    rw [show (x.1 1 - 3 * m) ^ 3 = (x.1 1 - 3 * m) ^ 2 * (x.1 1 - 3 * m) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr3.le]
  refine fin4_antisymm_ext
    (fun a b ↦ (schwarzschildGeodesicObs m hm).vorticity x (chartCoordBasis _ x a)
      (chartCoordBasis _ x b))
    (fun a b ↦ c * Mat a b) (fun a b ↦ (schwarzschildGeodesicObs m hm).vorticity_antisymm x _ _)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [Mat]) ?_ ?_ ?_ ?_
  · rw [hω 0 1, partialDeriv_geodesicLower0 x 1,
      partialDeriv_geodesicLower_zero_of_odd x (Or.inl rfl) 0, ite_eq_left_iff.mpr (by simp),
      sub_zero]
    simp only [Mat, c, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_div hr.le, hcube, Real.sqrt_mul hr.le]
    set d3 := x.1 1 - 3 * m; field_simp [hr.ne', hr3.ne', hsr, hs3]; rw [Real.sq_sqrt hr.le]; ring
  · rw [hω 0 2, partialDeriv_geodesicLower_zero_of_ne_one hm x 0 (by decide),
      partialDeriv_geodesicLower_zero_of_ne_one hm x 2 (by decide), sub_self, mul_zero]; simp [Mat]
  · rw [hω 1 2, partialDeriv_geodesicLower_zero_of_odd x (Or.inl rfl) 2,
      partialDeriv_geodesicLower2 hm x 1, ite_eq_left_iff.mpr (by simp), zero_sub]
    simp only [Mat, c, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [Real.sqrt_div hm.le, Real.sqrt_div hr.le, hcube]
    set d3 := x.1 1 - 3 * m; field_simp [hr.ne', hr3.ne', hsr, hs3]; ring
  · intro a ha; refine ⟨?_, by fin_cases a <;> simp_all [Mat]⟩
    rw [hω a 3, partialDeriv_geodesicLower_zero_of_ne_one hm x a (by decide),
      partialDeriv_geodesicLower_zero_of_odd x (Or.inr rfl) a, sub_self, mul_zero]

/-- The vorticity tensor of `schwarzschildGeodesicObs` vanishes at `x` iff `x.1 1 = 6 * m`. -/
theorem schwarzschildGeodesicObs_vorticity_eq_zero_iff (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).vorticity x = 0 ↔ x.1 1 = 6 * m := by
  constructor
  · intro h0
    have h01 := congrArg (fun B ↦ B (chartCoordBasis (schwarzschildGeodesicDomain m) x 0)
      (chartCoordBasis (schwarzschildGeodesicDomain m) x 1)) h0
    rw [schwarzschildGeodesicObs_vorticity_basis, LinearMap.zero_apply, LinearMap.zero_apply] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hr := schwarzschildGeodesicDomain_r_pos x.2
    have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
    have hs := (Real.sqrt_pos.mpr (div_pos hr (pow_pos hr3 3))).ne'
    rcases mul_eq_zero.mp h01 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hsub | h3 <;> [linarith; exact (hs h3).elim]
    · exact (div_ne_zero hm.ne' (pow_ne_zero 2 hr.ne') h2).elim
  · intro hr6
    refine LinearMap.BilinForm.ext_basis (chartCoordBasis (schwarzschildGeodesicDomain m) x)
      fun μ ν ↦ ?_
    rw [schwarzschildGeodesicObs_vorticity_basis, LinearMap.zero_apply, LinearMap.zero_apply, hr6]
    simp

theorem schwarzschildGeodesicObs_not_isDistFoliation (m : ℝ) (hm : 0 < m) :
    ¬ (schwarzschildGeodesicObs m hm).almostProduct.IsDistFoliation := by
  rw [(schwarzschildGeodesicObs m hm).spatialDist_isDistFoliation_iff]
  intro h
  let x : schwarzschildGeodesicDomain m := ⟨![0, 4 * m, Real.pi / 2, 0],
    mem_schwarzschildGeodesicDomain.mpr ⟨by simp [hm], by simp; linarith,
      ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩⟩⟩
  have hr6 := (schwarzschildGeodesicObs_vorticity_eq_zero_iff m hm x).mp (h x)
  change 4 * m = 6 * m at hr6; linarith

theorem schwarzschildGeodesicObs_not_isInvolutiveDistribution (m : ℝ) (hm : 0 < m) :
    ¬ IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (schwarzschildGeodesicObs m hm).spatialDist := by
  rw [(schwarzschildGeodesicObs m hm).spatialDist_isInvolutiveDistribution_iff]
  intro h; exact schwarzschildGeodesicObs_not_isDistFoliation m hm
    (((schwarzschildGeodesicObs m hm).spatialDist_isDistFoliation_iff).mpr h)

private theorem schwarzschildGeodesicObs_shear_calc {m : ℝ} (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (a b : Fin 4) :
    (schwarzschildGeodesicObs m hm).shear x (chartCoordBasis _ x a) (chartCoordBasis _ x b) =
      (2⁻¹ : ℝ) * (schwarzschildDiag m x.1 a *
          partialDeriv (fun y ↦ schwarzschildGeodesicVec m y a) b x.1 +
        schwarzschildDiag m x.1 b *
          partialDeriv (fun y ↦ schwarzschildGeodesicVec m y b) a x.1 +
        if a = b then partialDeriv (fun y ↦ schwarzschildDiag m y a) 2 x.1 *
          schwarzschildGeodesicVec m x.1 2 else 0) -
      (3⁻¹ : ℝ) *
        (Real.sqrt (m / (x.1 1 - 3 * m)) * (Real.cos (x.1 2) / Real.sin (x.1 2)) / x.1 1) *
        ((if a = b then schwarzschildDiag m x.1 a else 0) +
          (schwarzschildDiag m x.1 a * schwarzschildGeodesicVec m x.1 a) *
          (schwarzschildDiag m x.1 b * schwarzschildGeodesicVec m x.1 b)) := by
  rw [ObserverField.shear_apply, ← ObserverField.extrinsicCurv_apply,
    ObserverField.spatialProj_apply]
  have hdim : ((Module.finrank ℝ (Fin 4 → ℝ) - 1 : ℕ) : ℝ) = 3 := by simp
  have hsec : ((schwarzschildGeodesicObs m hm :
        Π y : schwarzschildGeodesicDomain m, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y)) =
      chartVecSection _ _ (contDiffOn_schwarzschildGeodesicVec m hm) := rfl
  have hK : (schwarzschildGeodesicObs m hm).extrinsicCurv x
        (chartCoordBasis _ x a) (chartCoordBasis _ x b) =
      (2⁻¹ : ℝ) * (schwarzschildDiag m x.1 a *
          partialDeriv (fun y ↦ schwarzschildGeodesicVec m y a) b x.1 +
        schwarzschildDiag m x.1 b *
          partialDeriv (fun y ↦ schwarzschildGeodesicVec m y b) a x.1 +
        if a = b then ∑ α : Fin 4, partialDeriv (fun y ↦ schwarzschildDiag m y a) α x.1 *
          schwarzschildGeodesicVec m x.1 α else 0) := by
    rw [ObserverField.extrinsicCurv_apply, schwarzschildGeodesicObs_accel]
    simp only [map_zero, zero_apply, zero_mul, add_zero, hsec]
    rw [schwarzschildGeodesicMetric_covDeriv_basis m hm _
        (contDiffOn_schwarzschildGeodesicVec m hm) x b a,
      schwarzschildGeodesicMetric_covDeriv_basis m hm _
        (contDiffOn_schwarzschildGeodesicVec m hm) x a b]
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab, Ne.symm hab]; ring
  have hpair (α : Fin 4) :
      schwarzschildGeodesicMetric m hm x ((schwarzschildGeodesicObs m hm) x)
        (chartCoordBasis _ x α) = schwarzschildDiag m x.1 α * schwarzschildGeodesicVec m x.1 α :=
    schwarzschildGeodesicMetric_vecSection_basis m hm _
      (contDiffOn_schwarzschildGeodesicVec m hm) x α
  have hsum_d (β : Fin 4) :
      ∑ α : Fin 4, partialDeriv (fun y ↦ schwarzschildDiag m y β) α x.1 *
          schwarzschildGeodesicVec m x.1 α =
        partialDeriv (fun y ↦ schwarzschildDiag m y β) 2 x.1 *
          schwarzschildGeodesicVec m x.1 2 := by
    rw [Fin.sum_univ_four]
    have hv1 : schwarzschildGeodesicVec m x.1 1 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
    have hv3 : schwarzschildGeodesicVec m x.1 3 = 0 := by rw [schwarzschildGeodesicVec_def]; rfl
    rw [hv1, hv3, schwarzschildDiag_partialDeriv_zero m
      (schwarzschildGeodesicDomain_subset hm.le x.2) β]; ring
  rw [hdim]; change _ - (3⁻¹ : ℝ) * (schwarzschildGeodesicObs m hm).expansion x * _ = _
  rw [hK, hpair a, hpair b, schwarzschildGeodesicMetric_apply_basis,
    schwarzschildGeodesicObs_expansion, hsum_d a]

/-- Full smooth coordinate-basis evaluation of the shear tensor `\tilde{σ}_{μν}` of
`schwarzschildGeodesicObs`, valid on all of `schwarzschildGeodesicDomain m` (including `θ = π/2`).
-/
theorem schwarzschildGeodesicObs_shear_basis (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) (μ ν : Fin 4) :
    (schwarzschildGeodesicObs m hm).shear x
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x ν) =
      -(m * (x.1 1 - 2 * m) / (3 * x.1 1 * (x.1 1 - 3 * m))) *
        Real.sqrt (m / (x.1 1 - 3 * m)) / (x.1 1 * Real.sin (x.1 2)) *
        Matrix.of
          ![![Real.cos (x.1 2),
              -(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.sin (x.1 2),
              -x.1 1 * Real.sqrt (x.1 1 / m) * Real.cos (x.1 2), 0],
            ![-(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.sin (x.1 2),
              x.1 1 ^ 2 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m) ^ 2) * Real.cos (x.1 2),
              (9 * x.1 1 ^ 2 / (4 * m)) * Real.sin (x.1 2), 0],
            ![-x.1 1 * Real.sqrt (x.1 1 / m) * Real.cos (x.1 2),
              (9 * x.1 1 ^ 2 / (4 * m)) * Real.sin (x.1 2),
              (x.1 1 ^ 3 / m) * Real.cos (x.1 2), 0],
            ![0, 0, 0,
              -(2 * x.1 1 ^ 3 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m))) *
                Real.sin (x.1 2) ^ 2 * Real.cos (x.1 2)]] μ ν := by
  set Mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![Real.cos (x.1 2), -(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.sin (x.1 2),
        -x.1 1 * Real.sqrt (x.1 1 / m) * Real.cos (x.1 2), 0],
      ![-(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.sin (x.1 2),
        x.1 1 ^ 2 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m) ^ 2) * Real.cos (x.1 2),
        (9 * x.1 1 ^ 2 / (4 * m)) * Real.sin (x.1 2), 0],
      ![-x.1 1 * Real.sqrt (x.1 1 / m) * Real.cos (x.1 2),
        (9 * x.1 1 ^ 2 / (4 * m)) * Real.sin (x.1 2), (x.1 1 ^ 3 / m) * Real.cos (x.1 2), 0],
      ![0, 0, 0, -(2 * x.1 1 ^ 3 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m))) *
        Real.sin (x.1 2) ^ 2 * Real.cos (x.1 2)]]
  set c : ℝ := -(m * (x.1 1 - 2 * m) / (3 * x.1 1 * (x.1 1 - 3 * m))) *
    Real.sqrt (m / (x.1 1 - 3 * m)) / (x.1 1 * Real.sin (x.1 2))
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr2 : 0 < x.1 1 - 2 * m := sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm x.2)
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have h12 : 1 - 2 * m / x.1 1 = (x.1 1 - 2 * m) / x.1 1 := by field_simp [hr.ne']
  have h13 : 1 - 3 * m / x.1 1 = (x.1 1 - 3 * m) / x.1 1 := by field_simp [hr.ne']
  have hsr := (Real.sqrt_pos.mpr hr).ne'; have hs3 := (Real.sqrt_pos.mpr hr3).ne'
  have hsm := (Real.sqrt_pos.mpr hm).ne'; have hsin := (schwarzschildGeodesicDomain_sin_pos x.2).ne'
  have hv1_fn : (fun y ↦ schwarzschildGeodesicVec m y 1) = fun _ ↦ 0 := by
    ext y; rw [schwarzschildGeodesicVec_def]; rfl
  have hv3_fn : (fun y ↦ schwarzschildGeodesicVec m y 3) = fun _ ↦ 0 := by
    ext y; rw [schwarzschildGeodesicVec_def]; rfl
  have hdiag_two (β : Fin 4) := partialDeriv_schwarzschildDiag_two_eq m
    (schwarzschildGeodesicDomain_subset hm.le x.2) β
  have hv_indep {a b : Fin 4} (hb : b ≠ 1) :=
    partialDeriv_schwarzschildGeodesicVec_indep m hm x.2 (μ := a) hb
  refine fin4_symm_ext
    (fun a b ↦ (schwarzschildGeodesicObs m hm).shear x (chartCoordBasis _ x a)
      (chartCoordBasis _ x b))
    (fun a b ↦ c * Mat a b) (fun a b ↦ (schwarzschildGeodesicObs m hm).shear_symm x _ _)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [schwarzschildGeodesicObs_shear_calc hm x 0 0, hv_indep (by decide), hdiag_two 0]
    simp only [Mat, c, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      schwarzschildDiag_zero, schwarzschildGeodesicVec_def, Matrix.cons_val_zero, h12, h13,
      Real.sqrt_div hm.le, Real.sqrt_div hr3.le, Matrix.of_apply]
    field_simp [hr.ne', hr2.ne', hr3.ne', hsr, hs3, hsin]
    rw [Real.sq_sqrt hr.le, Real.sq_sqrt hr3.le]; ring
  · rw [schwarzschildGeodesicObs_shear_calc hm x 0 1, hv1_fn, partialDeriv_const,
      partialDeriv_schwarzschildGeodesicVec_0_one x]
    simp only [Mat, c, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, sub_zero,
      schwarzschildDiag_zero, schwarzschildGeodesicVec_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, h12, h13, Real.sqrt_div hr3.le, Real.sqrt_div hm.le,
      Real.sqrt_div hr.le]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hsr, hs3, hsm, hsin]; ring
  · rw [schwarzschildGeodesicObs_shear_calc hm x 0 2, hv_indep (by decide), hv_indep (by decide)]
    simp only [Mat, c, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, zero_sub,
      schwarzschildDiag_zero, schwarzschildDiag_two, schwarzschildGeodesicVec_def,
      Matrix.cons_val_zero, Matrix.cons_val, Matrix.of_apply, h12, h13, Real.sqrt_div hr3.le,
      Real.sqrt_div hm.le, Real.sqrt_div hr.le, Real.sqrt_mul (sq_nonneg (x.1 1)),
      Real.sqrt_sq hr.le]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hsr, hs3, hsm, hsin]
    rw [show √m ^ 2 = m from Real.sq_sqrt hm.le, Real.sq_sqrt hr3.le]
  · rw [schwarzschildGeodesicObs_shear_calc hm x 1 1, hv1_fn, partialDeriv_const, hdiag_two 1]
    simp only [Mat, c, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      schwarzschildDiag_one, schwarzschildGeodesicVec_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, h12, Real.sqrt_div hm.le, Matrix.of_apply, Matrix.cons_val]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hs3, hsin]; ring
  · rw [schwarzschildGeodesicObs_shear_calc hm x 1 2, hv1_fn, partialDeriv_const,
      partialDeriv_schwarzschildGeodesicVec_2_one hm x]
    simp only [Mat, c, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, zero_mul, sub_zero,
      schwarzschildDiag_two, schwarzschildGeodesicVec_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, Matrix.of_apply, Real.sqrt_div hm.le]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hs3, hsm, hsin]; ring
  · rw [schwarzschildGeodesicObs_shear_calc hm x 2 2, hv_indep (by decide), hdiag_two 2]
    simp only [Mat, c, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      schwarzschildDiag_two, schwarzschildGeodesicVec_def, Matrix.cons_val, Real.sqrt_div hm.le,
      Real.sqrt_mul (sq_nonneg (x.1 1)), Real.sqrt_sq hr.le, Matrix.of_apply]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hs3, hsm, hsin]
    rw [Real.sq_sqrt hr3.le, Real.sq_sqrt hm.le]; ring
  · rw [schwarzschildGeodesicObs_shear_calc hm x 3 3, hv3_fn, partialDeriv_const, hdiag_two 3]
    simp only [Mat, c, ↓reduceIte, mul_zero, add_zero, zero_add, schwarzschildDiag_three,
      schwarzschildGeodesicVec_def, Matrix.cons_val, Real.sqrt_div hm.le,
      Real.sqrt_mul (sq_nonneg (x.1 1)), Real.sqrt_sq hr.le, Matrix.of_apply]
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hs3, hsm, hsin]; ring
  · intro a ha; refine ⟨?_, by fin_cases a <;> simp_all [Mat]⟩
    rw [schwarzschildGeodesicObs_shear_calc hm x a 3, hv3_fn, partialDeriv_const,
      hv_indep (by decide)]
    simp [ha, schwarzschildGeodesicVec_def]

/-- Factored form of the shear tensor `\tilde{σ}_{μν}` off the equator (`cos θ ≠ 0`). -/
theorem schwarzschildGeodesicObs_shear_basis_of_cos_ne_zero (m : ℝ) (hm : 0 < m)
    {x : schwarzschildGeodesicDomain m} (hcos : Real.cos (x.1 2) ≠ 0) (μ ν : Fin 4) :
    (schwarzschildGeodesicObs m hm).shear x
        (chartCoordBasis (schwarzschildGeodesicDomain m) x μ)
        (chartCoordBasis (schwarzschildGeodesicDomain m) x ν) =
      -(m * (x.1 1 - 2 * m) / (3 * x.1 1 * (x.1 1 - 3 * m))) *
        (schwarzschildGeodesicObs m hm).expansion x *
        Matrix.of
          ![![1, -(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.tan (x.1 2),
              -x.1 1 * Real.sqrt (x.1 1 / m), 0],
            ![-(9 / 4 : ℝ) * Real.sqrt (x.1 1 / m) * Real.tan (x.1 2),
              x.1 1 ^ 2 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m) ^ 2),
              (9 * x.1 1 ^ 2 / (4 * m)) * Real.tan (x.1 2), 0],
            ![-x.1 1 * Real.sqrt (x.1 1 / m),
              (9 * x.1 1 ^ 2 / (4 * m)) * Real.tan (x.1 2),
              x.1 1 ^ 3 / m, 0],
            ![0, 0, 0,
              -(2 * x.1 1 ^ 3 * (x.1 1 - 3 * m) / (m * (x.1 1 - 2 * m))) *
                Real.sin (x.1 2) ^ 2]] μ ν := by
  rw [schwarzschildGeodesicObs_shear_basis, schwarzschildGeodesicObs_expansion,
    Real.tan_eq_sin_div_cos]
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hsin := (schwarzschildGeodesicDomain_sin_pos x.2).ne'
  set d2 := x.1 1 - 2 * m; set d3 := x.1 1 - 3 * m
  have hd2 : d2 ≠ 0 := (sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm x.2)).ne'
  have hd3 : d3 ≠ 0 := (schwarzschildGeodesicDomain_sub_three_mul_pos x.2).ne'
  rcases fin4_eq μ with rfl | rfl | rfl | rfl <;> rcases fin4_eq ν with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero] <;>
    field_simp [hr.ne', hd2, hd3, hm.ne', hsin, hcos]

/-- Vorticity scalar `\tilde{ω} = (1/2) √(m / (2 r³)) (|r - 6m| / (r - 3m))`. -/
theorem schwarzschildGeodesicObs_vorticityScalar (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).vorticityScalar x =
      (1 / 2 : ℝ) * Real.sqrt (m / (2 * x.1 1 ^ 3)) *
        (|x.1 1 - 6 * m| / (x.1 1 - 3 * m)) := by
  rw [ObserverField.vorticityScalar_def]
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hnorm :
      bilinNormSq (schwarzschildGeodesicMetric m hm) x
          ((schwarzschildGeodesicObs m hm).vorticity x) =
        ((1 / 2 : ℝ) * Real.sqrt (m / (2 * x.1 1 ^ 3)) *
          (|x.1 1 - 6 * m| / (x.1 1 - 3 * m))) ^ 2 := by
    rw [bilinNormSq_schwarzschildGeodesicMetric, Fin.sum_univ_four]
    have hω (μ ν : Fin 4) := schwarzschildGeodesicObs_vorticity_basis m hm x μ ν
    simp_rw [Fin.sum_univ_four, hω]
    have hr := schwarzschildGeodesicDomain_r_pos x.2
    have hr2 : 0 < x.1 1 - 2 * m := sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm x.2)
    have h12 : 1 - 2 * m / x.1 1 = (x.1 1 - 2 * m) / x.1 1 := by field_simp [hr.ne']
    simp only [Fin.isValue, schwarzschildDiag_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.of_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add,
      mul_pow, div_pow, neg_sq, inv_neg, inv_inv]
    rw [Real.sq_sqrt (div_nonneg hr.le (pow_nonneg hr3.le 3)),
      Real.sq_sqrt (div_nonneg hm.le hr.le),
      Real.sq_sqrt (div_nonneg hm.le (mul_nonneg (by norm_num) (pow_nonneg hr.le 3))),
      sq_abs, h12]
    set d2 := x.1 1 - 2 * m; set d3 := x.1 1 - 3 * m
    field_simp [hr.ne', hr2.ne', hr3.ne']; ring
  rw [hnorm]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (div_nonneg (abs_nonneg _) hr3.le))

theorem schwarzschildGeodesicObs_vorticityScalar_of_six_mul_le (m : ℝ) (hm : 0 < m)
    {x : schwarzschildGeodesicDomain m} (hx6 : 6 * m ≤ x.1 1) :
    (schwarzschildGeodesicObs m hm).vorticityScalar x =
      (1 / 2 : ℝ) * Real.sqrt (m / (2 * x.1 1 ^ 3)) * ((x.1 1 - 6 * m) / (x.1 1 - 3 * m)) := by
  rw [schwarzschildGeodesicObs_vorticityScalar, abs_of_nonneg (sub_nonneg.mpr hx6)]

/-- **Errata counterexample**: for `m > 0` and `3m < r < 6m`, `(1/2) √(m / (2 r³)) ((r - 6m) /
(r - 3m))` is strictly negative and unequal to `vorticityScalar`. -/
theorem schwarzschildGeodesicObs_vorticityScalar_paperSign_false (m : ℝ) (hm : 0 < m)
    {x : schwarzschildGeodesicDomain m} (hx6 : x.1 1 < 6 * m) :
    (schwarzschildGeodesicObs m hm).vorticityScalar x ≠
      (1 / 2 : ℝ) * Real.sqrt (m / (2 * x.1 1 ^ 3)) * ((x.1 1 - 6 * m) / (x.1 1 - 3 * m)) := by
  have hnonneg := (schwarzschildGeodesicObs m hm).vorticityScalar_nonneg x
  have hneg : (1 / 2 : ℝ) * Real.sqrt (m / (2 * x.1 1 ^ 3)) *
      ((x.1 1 - 6 * m) / (x.1 1 - 3 * m)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (div_pos hm (mul_pos (by norm_num)
          (pow_pos (schwarzschildGeodesicDomain_r_pos x.2) 3)))))
      (div_neg_of_neg_of_pos (sub_neg.mpr hx6)
        (schwarzschildGeodesicDomain_sub_three_mul_pos x.2))
  linarith

theorem exists_schwarzschildGeodesicObs_vorticityScalar_paperSign_false :
    ∃ x : schwarzschildGeodesicDomain 1,
      (schwarzschildGeodesicObs 1 zero_lt_one).vorticityScalar x ≠
        (1 / 2 : ℝ) * Real.sqrt (1 / (2 * x.1 1 ^ 3)) * ((x.1 1 - 6 * 1) / (x.1 1 - 3 * 1)) := by
  let x : schwarzschildGeodesicDomain 1 := ⟨![0, 4, Real.pi / 2, 0],
    mem_schwarzschildGeodesicDomain.mpr ⟨by simp, by simp; norm_num,
      ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩⟩⟩
  exact ⟨x, schwarzschildGeodesicObs_vorticityScalar_paperSign_false 1 zero_lt_one
    (by simp [x]; norm_num)⟩

/-- Shear scalar `\tilde{σ} = (1/2) √(m/(6 r³)) √(27(r-2m)² + 16 r(r-3m)(cos θ / sin θ)²) /
(r - 3m)`. -/
theorem schwarzschildGeodesicObs_shearScalar (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).shearScalar x =
      (1 / 2 : ℝ) * Real.sqrt (m / (6 * x.1 1 ^ 3)) *
        (Real.sqrt (27 * (x.1 1 - 2 * m) ^ 2 +
          16 * x.1 1 * (x.1 1 - 3 * m) * (Real.cos (x.1 2) / Real.sin (x.1 2)) ^ 2) /
          (x.1 1 - 3 * m)) := by
  rw [ObserverField.shearScalar_def]
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have hnorm :
      bilinNormSq (schwarzschildGeodesicMetric m hm) x ((schwarzschildGeodesicObs m hm).shear x) =
        ((1 / 2 : ℝ) * Real.sqrt (m / (6 * x.1 1 ^ 3)) *
          (Real.sqrt (27 * (x.1 1 - 2 * m) ^ 2 +
            16 * x.1 1 * (x.1 1 - 3 * m) * (Real.cos (x.1 2) / Real.sin (x.1 2)) ^ 2) /
            (x.1 1 - 3 * m))) ^ 2 := by
    rw [bilinNormSq_schwarzschildGeodesicMetric, Fin.sum_univ_four]
    have hσ (μ ν : Fin 4) := schwarzschildGeodesicObs_shear_basis m hm x μ ν
    simp_rw [Fin.sum_univ_four, hσ]
    have hr := schwarzschildGeodesicDomain_r_pos x.2
    have hr2 : 0 < x.1 1 - 2 * m := sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm x.2)
    have h12 : 1 - 2 * m / x.1 1 = (x.1 1 - 2 * m) / x.1 1 := by field_simp [hr.ne']
    have hrad : 0 ≤ 27 * (x.1 1 - 2 * m) ^ 2 +
        16 * x.1 1 * (x.1 1 - 3 * m) * (Real.cos (x.1 2) / Real.sin (x.1 2)) ^ 2 := by positivity
    have hsin := (schwarzschildGeodesicDomain_sin_pos x.2).ne'
    simp only [Fin.isValue, schwarzschildDiag_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.of_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add,
      mul_pow, div_pow, neg_sq, inv_neg, inv_inv]
    rw [h12, Real.sq_sqrt (div_nonneg hm.le hr3.le), Real.sq_sqrt (div_nonneg hr.le hm.le),
      Real.sq_sqrt (div_nonneg hm.le (mul_nonneg (by norm_num) (pow_nonneg hr.le 3)))]
    conv_rhs => rw [← div_pow (Real.cos (x.1 2)) (Real.sin (x.1 2)) 2, Real.sq_sqrt hrad]
    set d2 := x.1 1 - 2 * m; set d3 := x.1 1 - 3 * m
    field_simp [hr.ne', hr2.ne', hr3.ne', hm.ne', hsin]
    rw [show Real.sin (x.1 2) ^ 2 = 1 - Real.cos (x.1 2) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (x.1 2)]]; ring
  rw [hnorm]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (div_nonneg (Real.sqrt_nonneg _) hr3.le))

theorem schwarzschildGeodesicObs_shearScalar_cot (m : ℝ) (hm : 0 < m)
    (x : schwarzschildGeodesicDomain m) :
    (schwarzschildGeodesicObs m hm).shearScalar x =
      (1 / 2 : ℝ) * Real.sqrt (m / (6 * x.1 1 ^ 3)) *
        (Real.sqrt (27 * (x.1 1 - 2 * m) ^ 2 +
          16 * x.1 1 * (x.1 1 - 3 * m) * Real.cot (x.1 2) ^ 2) / (x.1 1 - 3 * m)) := by
  rw [schwarzschildGeodesicObs_shearScalar, Real.cot_eq_cos_div_sin]

end GeodesicObserver

/-! ### 2. Local Lorentz Boost Generating `schwarzschildGeodesicObs` -/

section LocalBoost

/-- Local Lorentz boost matrix `Λ(x)` in the `(0, 2)` plane transforming `schwarzschildDiagTetrad`
so that its zeroth leg becomes `schwarzschildGeodesicObs`. -/
def schwarzschildBoostMatrix (m : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)), 0, Real.sqrt (m / (x 1 - 3 * m)), 0],
      ![0, 1, 0, 0],
      ![Real.sqrt (m / (x 1 - 3 * m)), 0, Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)), 0],
      ![0, 0, 0, 1]]

theorem schwarzschildBoostMatrix_def (m : ℝ) (x : Fin 4 → ℝ) : schwarzschildBoostMatrix m x =
    Matrix.of
      ![![Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)), 0, Real.sqrt (m / (x 1 - 3 * m)), 0],
        ![0, 1, 0, 0],
        ![Real.sqrt (m / (x 1 - 3 * m)), 0, Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)), 0],
        ![0, 0, 0, 1]] := by
  unfold schwarzschildBoostMatrix; rfl

theorem isLorentzMatrix_schwarzschildBoostMatrix (m : ℝ) (hm : 0 < m) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildGeodesicDomain m) :
    IsLorentzMatrix (schwarzschildBoostMatrix m x) := by
  rw [isLorentzMatrix_def]
  have hr2 : 0 < x 1 - 2 * m := sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm hx)
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos hx
  have hcs : Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)) ^ 2 -
      Real.sqrt (m / (x 1 - 3 * m)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (div_pos hr2 hr3).le, Real.sq_sqrt (div_pos hm hr3).le]
    have hne : x 1 - m * 3 ≠ 0 := by linarith
    field_simp [hr3.ne', hne]; ring
  ext A B
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_four]
  rcases fin4_eq A with rfl | rfl | rfl | rfl <;> rcases fin4_eq B with rfl | rfl | rfl | rfl <;>
    simp only [minkowskiDiag_zero, show minkowskiDiag 3 1 = 1 from minkowskiDiag_succ 3 0,
      show minkowskiDiag 3 2 = 1 from minkowskiDiag_succ 3 1,
      show minkowskiDiag 3 3 = 1 from minkowskiDiag_succ 3 2,
      Fin.reduceEq, ite_true, ite_false, schwarzschildBoostMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    nlinarith [hcs]

theorem contMDiff_schwarzschildBoostMatrix (m : ℝ) (hm : 0 < m) (A B : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : schwarzschildGeodesicDomain m ↦ schwarzschildBoostMatrix m x.1 A B) := by
  have hch : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt ((x 1 - 2 * m) / (x 1 - 3 * m)))
      (schwarzschildGeodesicDomain m) :=
    contDiffOn_sqrt_of_pos ((((contDiff_coord 1).sub contDiff_const).contDiffOn).div
        (((contDiff_coord 1).sub contDiff_const).contDiffOn)
        fun _ hx ↦ (schwarzschildGeodesicDomain_sub_three_mul_pos hx).ne')
      fun _ hx ↦ div_pos (sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm hx))
        (schwarzschildGeodesicDomain_sub_three_mul_pos hx)
  have hsh : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt (m / (x 1 - 3 * m)))
      (schwarzschildGeodesicDomain m) :=
    contDiffOn_sqrt_of_pos (contDiffOn_const.div
        (((contDiff_coord 1).sub contDiff_const).contDiffOn)
        fun _ hx ↦ (schwarzschildGeodesicDomain_sub_three_mul_pos hx).ne')
      fun _ hx ↦ div_pos hm (schwarzschildGeodesicDomain_sub_three_mul_pos hx)
  intro x₀
  have hmem := (schwarzschildGeodesicDomain m).isOpen.mem_nhds x₀.2
  fin_cases A <;> fin_cases B <;> dsimp only [schwarzschildBoostMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact contMDiffAt_const
    | exact (hch.contDiffAt hmem).contMDiffAt.comp x₀ (contMDiff_subtype_val x₀)
    | exact (hsh.contDiffAt hmem).contMDiffAt.comp x₀ (contMDiff_subtype_val x₀)

/-- Applying `schwarzschildBoostMatrix m` to `schwarzschildDiagTetrad m hm` yields a tetrad whose
observer is `schwarzschildGeodesicObs m hm`. -/
theorem schwarzschildBoostMatrix_generates_geodesicObs (m : ℝ) (hm : 0 < m) :
    ((schwarzschildDiagTetrad m hm).lorentzTransform
        (fun x ↦ schwarzschildBoostMatrix m x.1) (contMDiff_schwarzschildBoostMatrix m hm)
        (fun x ↦ isLorentzMatrix_schwarzschildBoostMatrix m hm x.2)).observer =
      schwarzschildGeodesicObs m hm := by
  ext x; rw [OrthonormalTetrad.lorentzTransform_observer_apply]
  apply (chartTangentEquiv (schwarzschildGeodesicDomain m) x).injective
  rw [map_sum, Fin.sum_univ_four, schwarzschildGeodesicObs_coords]
  simp only [map_smul, schwarzschildDiagTetrad_vec_coords]
  have hr := schwarzschildGeodesicDomain_r_pos x.2
  have hr2 : 0 < x.1 1 - 2 * m := sub_pos.mpr (schwarzschildGeodesicDomain_two_mul_lt_r hm x.2)
  have hr3 := schwarzschildGeodesicDomain_sub_three_mul_pos x.2
  have h12 : 1 - 2 * m / x.1 1 = (x.1 1 - 2 * m) / x.1 1 := by field_simp [hr.ne']
  have h13 : 1 - 3 * m / x.1 1 = (x.1 1 - 3 * m) / x.1 1 := by field_simp [hr.ne']
  have hsr := (Real.sqrt_pos.mpr hr).ne'
  ext i
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, schwarzschildBoostMatrix_def,
      Matrix.of_apply, schwarzschildDiagTetradVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, mul_zero, add_zero, zero_add]
  · rw [h12, h13, Real.sqrt_div hr2.le, Real.sqrt_div hr2.le, Real.sqrt_div hr3.le]
    field_simp [(Real.sqrt_pos.mpr hr2).ne', (Real.sqrt_pos.mpr hr3).ne', hsr]
  · rw [Real.sqrt_div hm.le, Real.sqrt_div hm.le, Real.sqrt_mul (sq_nonneg (x.1 1)),
      Real.sqrt_sq hr.le]
    field_simp [hr.ne', hsr]

end LocalBoost

end Papers.arxiv_2408_16513
