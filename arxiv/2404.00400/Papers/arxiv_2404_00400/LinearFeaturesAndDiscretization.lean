module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v3, https://arxiv.org/abs/2404.00400v3, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Linear Features, Turning-Kernel Classification, and 2D Anisotropic Finite Differences

Formalization of Sections 6.2, 7 (Table 1 and boundary conditions), and Appendix A of
Hillen–D'Orsogna–Mantooth–Lindsay (*Mean First Passage Times for Transport Equations*):

1. **Linear-feature distance modulation**: `linearFeatureConc` and
   `linearFeatureAlpha`, cutoff and positivity/unit-interval bounds, large-`k₀`
   and small-`d₀` limits, and a concrete Euclidean witness on `[-1, 1]^2`.
2. **Turning-kernel taxonomy and boundary conditions**: `IsGeneralTurnKernel`,
   `IsDiffusiveTurnKernel`, `IsAnisotropicTurnKernel`,
   `IsAbsorbingVelBC`, and `IsReflectingVelBC`, the constant
   overlap characterization, and nontrivial overlap/separation witnesses on `AddCircle (2 * π)`.
3. **2D anisotropic finite-difference discretization**: rectangular mesh coordinates
   (`fdGridStep`, `fdGridCoord`,
   `OnRectGridDirichlet`), centered second-order stencils
   (`fdSecondX₁`, `fdSecondX₂`,
   `fdMixedX₁₂`, `anisoDiffusionDiscreteOp`), degree `≤ 3`
   polynomial exactness, and quantitative/`O(Δx₁ ^ 2 + Δx₂ ^ 2)` `ContDiff ℝ 4` consistency.

## Main declarations

* `linearFeatureConc`, `linearFeatureAlpha`,
  `linearFeatureAlpha_ge_of_nonneg`,
  `linearFeatureAlpha_lt_one_of_nonneg`,
  `tendsto_linearFeatureAlpha_atTop`,
  `linearFeature_vertical_segment_witness`.
* `IsGeneralTurnKernel`, `IsDiffusiveTurnKernel`,
  `IsAnisotropicTurnKernel`, `IsAbsorbingVelBC`,
  `IsReflectingVelBC`, `isDiffusive_and_isAnisotropic_iff`,
  `isDiffusive_and_isAnisotropic_uniform_circle`,
  `exists_anisotropic_not_diffusive_circle`,
  `exists_diffusive_not_anisotropic_circle`,
  `exists_general_neither_diffusive_nor_anisotropic_circle`.
* `fdGridStep`, `fdGridCoord`, `OnRectGridDirichlet`, `fdSecondX₁`, `fdSecondX₁_def`,
  `fdSecondX₂`, `fdSecondX₂_def`, `fdMixedX₁₂`, `fdMixedX₁₂_def`,
  `anisoDiffusionDiscreteOp`, `partialX1`,
  `partialX2`, `partialX11`,
  `partialX22`, `partialX12`,
  `anisoDiffusionPDEOp`, `anisoDiffusionDiscreteOp_poly_eq`,
  `abs_anisoDiffusionDiscreteOp_sub_pde_le`,
  `fdMixedX₁₂_sub_partialX12_isBigO`,
  `anisoDiffusionDiscreteOp_sub_pde_isBigO`.

## Source correspondence

`main.tex`:
* Eq. (78) (L1433–1457): `linearFeatureConc`,
  `linearFeatureAlpha`, `linearFeatureAlpha_ge_of_nonneg`,
  `linearFeatureAlpha_lt_one_of_nonneg`,
  `linearFeatureAlpha_eq_zero_of_nonpos_cutoff`,
  `tendsto_linearFeatureAlpha_atTop`,
  `linearFeature_vertical_segment_witness`.
* Eq. (3), Eq. (29), Eq. (38), Section 7 Table 1
  (L1500–1530): `IsGeneralTurnKernel`, `IsDiffusiveTurnKernel`,
  `IsAnisotropicTurnKernel`,
  `isDiffusive_and_isAnisotropic_iff`, and circle overlap/separation witnesses.
* Eqs. (79)–(80) (L1534–1542): `IsAbsorbingVelBC`,
  `IsReflectingVelBC`, `exists_nontrivial_velBC_witnesses`.
* Eqs. (81)–(82) (L1582–1605): `fdGridStep`,
  `fdGridCoord`, `OnRectGridDirichlet`,
  `fdSecondX₁`, `fdSecondX₂`,
  `fdMixedX₁₂`, `anisoDiffusionDiscreteOp`,
  `anisoDiffusionDiscreteOp_grid`,
  `anisoDiffusionDiscreteOp_poly_eq`,
  `abs_anisoDiffusionDiscreteOp_sub_pde_le`,
  `fdMixedX₁₂_sub_partialX12_isBigO`,
  `anisoDiffusionDiscreteOp_sub_pde_isBigO`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2404_00400

open NumericalAnalysis

/-! ### 1. Linear-Feature Distance Modulation -/
section LinearFeature
variable {X : Type*}

/-- Modulated von Mises concentration `k(x) = k₀` when `d x < d₀`, and `0` otherwise. -/
@[expose] def linearFeatureConc (d₀ k₀ : ℝ) (d : X → ℝ) (x : X) : ℝ :=
  if d x < d₀ then k₀ else 0

theorem linearFeatureConc_def (d₀ k₀ : ℝ) (d : X → ℝ) :
    linearFeatureConc d₀ k₀ d = fun x ↦ if d x < d₀ then k₀ else 0 := rfl

@[simp, grind =]
theorem linearFeatureConc_apply (d₀ k₀ : ℝ) (d : X → ℝ) (x : X) :
    linearFeatureConc d₀ k₀ d x = if d x < d₀ then k₀ else 0 := rfl
/-- Constant concentration `k₀` inside the cutoff (`d x < d₀`). -/
theorem linearFeatureConc_eq_of_lt {d₀ k₀ : ℝ} {d : X → ℝ} {x : X} (hx : d x < d₀) :
    linearFeatureConc d₀ k₀ d x = k₀ := ite_eq_left_iff.mpr fun h ↦ absurd hx h
/-- Vanishing concentration `0` outside the cutoff (`d₀ ≤ d x`). -/
theorem linearFeatureConc_eq_zero_of_le {d₀ k₀ : ℝ} {d : X → ℝ} {x : X} (hx : d₀ ≤ d x) :
    linearFeatureConc d₀ k₀ d x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- Modulated anisotropy indicator `α(x) = I₂(k(x)) / I₀(k(x))` induced by `d`. -/
@[expose] def linearFeatureAlpha (d₀ k₀ : ℝ) (d : X → ℝ) (x : X) : ℝ :=
  Real.besselI 2 (linearFeatureConc d₀ k₀ d x) / Real.besselI 0 (linearFeatureConc d₀ k₀ d x)

theorem linearFeatureAlpha_def (d₀ k₀ : ℝ) (d : X → ℝ) :
    linearFeatureAlpha d₀ k₀ d = fun x ↦
      Real.besselI 2 (linearFeatureConc d₀ k₀ d x) /
        Real.besselI 0 (linearFeatureConc d₀ k₀ d x) := rfl

@[simp, grind =]
theorem linearFeatureAlpha_apply (d₀ k₀ : ℝ) (d : X → ℝ) (x : X) :
    linearFeatureAlpha d₀ k₀ d x =
      Real.besselI 2 (linearFeatureConc d₀ k₀ d x) /
        Real.besselI 0 (linearFeatureConc d₀ k₀ d x) := rfl

/-- Outside the cutoff (`d₀ ≤ d x`), `linearFeatureAlpha` vanishes (`I₂(0)/I₀(0) = 0`). -/
theorem linearFeatureAlpha_eq_zero_of_le {d₀ k₀ : ℝ} {d : X → ℝ} {x : X} (hx : d₀ ≤ d x) :
    linearFeatureAlpha d₀ k₀ d x = 0 := by
  rw [linearFeatureAlpha_apply, linearFeatureConc_eq_zero_of_le hx, Real.besselI_zero]; simp

/-- Inside the cutoff (`d x < d₀`), `linearFeatureAlpha` equals `I₂(k₀) / I₀(k₀)`. -/
theorem linearFeatureAlpha_eq_of_lt {d₀ k₀ : ℝ} {d : X → ℝ} {x : X} (hx : d x < d₀) :
    linearFeatureAlpha d₀ k₀ d x = Real.besselI 2 k₀ / Real.besselI 0 k₀ := by
  rw [linearFeatureAlpha_apply, linearFeatureConc_eq_of_lt hx]

private lemma besselI_two_div_zero_eq_mul_besselIRatio {k : ℝ} (hk : 0 ≤ k) :
    Real.besselI 2 k / Real.besselI 0 k = Real.besselIRatio 1 k * Real.besselIRatio 0 k := by
  rcases hk.eq_or_lt with rfl | hkpos
  · simp [Real.besselI_zero, Real.besselIRatio_zero]
  · have h1 : Real.besselI 1 k ≠ 0 := (Real.besselI_pos (by norm_num) hkpos).ne'
    rw [Real.besselIRatio_eq_div 1 hkpos, Real.besselIRatio_eq_div 0 hkpos,
      show (1 : ℝ) + 1 = 2 by norm_num, zero_add, div_mul_div_cancel₀ h1]

/-- For `d x < d₀` and `0 ≤ k₀`, `linearFeatureAlpha` factors as `A₁(k₀) * A₀(k₀)`. -/
theorem linearFeatureAlpha_eq_mul_besselIRatio {d₀ k₀ : ℝ} {d : X → ℝ} {x : X}
    (hk₀ : 0 ≤ k₀) (hx : d x < d₀) :
    linearFeatureAlpha d₀ k₀ d x = Real.besselIRatio 1 k₀ * Real.besselIRatio 0 k₀ := by
  rw [linearFeatureAlpha_eq_of_lt hx, besselI_two_div_zero_eq_mul_besselIRatio hk₀]

/-- Nonnegativity of the linear-feature anisotropy indicator whenever `0 ≤ k₀`. -/
theorem linearFeatureAlpha_ge_of_nonneg {d₀ k₀ : ℝ} {d : X → ℝ} (hk₀ : 0 ≤ k₀) (x : X) :
    0 ≤ linearFeatureAlpha d₀ k₀ d x := by
  by_cases hx : d x < d₀
  · rw [linearFeatureAlpha_eq_mul_besselIRatio hk₀ hx]
    exact mul_nonneg (Real.besselIRatio_nonneg (by norm_num) hk₀)
      (Real.besselIRatio_nonneg (by norm_num) hk₀)
  · rw [linearFeatureAlpha_eq_zero_of_le (not_lt.mp hx)]

/-- Strict upper bound `linearFeatureAlpha < 1` whenever `0 ≤ k₀`. -/
theorem linearFeatureAlpha_lt_one_of_nonneg {d₀ k₀ : ℝ} {d : X → ℝ} (hk₀ : 0 ≤ k₀) (x : X) :
    linearFeatureAlpha d₀ k₀ d x < 1 := by
  by_cases hx : d x < d₀
  · rw [linearFeatureAlpha_eq_mul_besselIRatio hk₀ hx]
    have h0_nn : 0 ≤ Real.besselIRatio 0 k₀ := Real.besselIRatio_nonneg (by norm_num) hk₀
    calc Real.besselIRatio 1 k₀ * Real.besselIRatio 0 k₀
        ≤ 1 * Real.besselIRatio 0 k₀ :=
          mul_le_mul_of_nonneg_right (Real.besselIRatio_lt_one (by norm_num) k₀).le h0_nn
      _ = Real.besselIRatio 0 k₀ := one_mul _
      _ < 1 := Real.besselIRatio_lt_one (by norm_num) k₀
  · rw [linearFeatureAlpha_eq_zero_of_le (not_lt.mp hx)]; exact zero_lt_one

/-- Strict positivity `0 < linearFeatureAlpha` inside the cutoff when `0 < k₀`. -/
theorem linearFeatureAlpha_pos_of_lt {d₀ k₀ : ℝ} {d : X → ℝ} {x : X}
    (hk₀ : 0 < k₀) (hx : d x < d₀) : 0 < linearFeatureAlpha d₀ k₀ d x := by
  rw [linearFeatureAlpha_eq_mul_besselIRatio hk₀.le hx]
  exact mul_pos (Real.besselIRatio_pos (by norm_num) hk₀)
    (Real.besselIRatio_pos (by norm_num) hk₀)

/-- Isotropic limit at `d₀ ≤ 0`: for a nonnegative distance `d`, `linearFeatureAlpha ≡ 0`. -/
theorem linearFeatureAlpha_eq_zero_of_nonpos_cutoff {d₀ k₀ : ℝ} {d : X → ℝ}
    (hd₀ : d₀ ≤ 0) (hd : ∀ x, 0 ≤ d x) (x : X) :
    linearFeatureAlpha d₀ k₀ d x = 0 :=
  linearFeatureAlpha_eq_zero_of_le (hd₀.trans (hd x))

/-- Singular radial alignment limit: for `d x < d₀`, `linearFeatureAlpha d₀ k₀ d x → 1` as
`k₀ → +∞`. -/
theorem tendsto_linearFeatureAlpha_atTop {d₀ : ℝ} {d : X → ℝ} {x : X} (hx : d x < d₀) :
    Tendsto (fun k₀ : ℝ ↦ linearFeatureAlpha d₀ k₀ d x) atTop (𝓝 1) := by
  have hmul : Tendsto (fun k₀ : ℝ ↦ Real.besselIRatio 1 k₀ * Real.besselIRatio 0 k₀)
      atTop (𝓝 (1 * 1)) :=
    (Real.tendsto_besselIRatio_atTop 1).mul (Real.tendsto_besselIRatio_atTop 0)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k₀ hk₀
  exact (linearFeatureAlpha_eq_mul_besselIRatio hk₀ hx).symm
end LinearFeature

private lemma infDist_vertical_segment_of_axis (a : ℝ) :
    Metric.infDist (!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1} = |a| := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1}
  have hmem0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ S := by simp [S]
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hmem0).trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
  · refine (Metric.le_infDist ⟨_, hmem0⟩).mpr fun y hy ↦ ?_
    simpa [dist_eq_norm, hy.1] using
      PiLp.norm_apply_le (!₂[a, 0] - y : EuclideanSpace ℝ (Fin 2)) 0

/-- Concrete Euclidean witness on `[-1, 1]^2` for the vertical segment `S = {0} × [-1, 1]` with
`d₀ = 0.02` and `k₀ = 25`: points on `S` and within `0.01 < 0.02` receive `k = 25` and
`0 < α < 1`, whereas points at distance `0.5 ≥ 0.02` revert to isotropic `k = 0`, `α = 0`. -/
theorem linearFeature_vertical_segment_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1}
    let dS : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Metric.infDist x S
    let xIn : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let xMid : EuclideanSpace ℝ (Fin 2) := !₂[0.01, 0]
    let xOut : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
    (∀ i : Fin 2, xIn i ∈ Set.Icc (-1 : ℝ) 1 ∧ xMid i ∈ Set.Icc (-1 : ℝ) 1 ∧
      xOut i ∈ Set.Icc (-1 : ℝ) 1) ∧
    dS xIn = 0 ∧ dS xMid = 0.01 ∧ dS xOut = 0.5 ∧
    linearFeatureConc 0.02 25 dS xIn = 25 ∧
    0 < linearFeatureAlpha 0.02 25 dS xIn ∧ linearFeatureAlpha 0.02 25 dS xIn < 1 ∧
    linearFeatureConc 0.02 25 dS xMid = 25 ∧
    0 < linearFeatureAlpha 0.02 25 dS xMid ∧ linearFeatureAlpha 0.02 25 dS xMid < 1 ∧
    linearFeatureConc 0.02 25 dS xOut = 0 ∧
    linearFeatureAlpha 0.02 25 dS xOut = 0 := by
  intro S dS xIn xMid xOut
  have hIn : dS xIn = 0 := by simpa [dS, S, xIn] using infDist_vertical_segment_of_axis 0
  have hMid : dS xMid = 0.01 := by
    simpa [dS, S, xMid, abs_of_pos (by norm_num : (0 : ℝ) < 0.01)] using
      infDist_vertical_segment_of_axis 0.01
  have hOut : dS xOut = 0.5 := by
    simpa [dS, S, xOut, abs_of_pos (by norm_num : (0 : ℝ) < 0.5)] using
      infDist_vertical_segment_of_axis 0.5
  have hk25 : (0 : ℝ) < 25 := by norm_num
  have hbox : ∀ i : Fin 2, xIn i ∈ Set.Icc (-1 : ℝ) 1 ∧ xMid i ∈ Set.Icc (-1 : ℝ) 1 ∧
      xOut i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [xIn, xMid, xOut]
  refine ⟨hbox, hIn, hMid, hOut,
    linearFeatureConc_eq_of_lt (by linarith [hIn]),
    linearFeatureAlpha_pos_of_lt hk25 (by linarith [hIn]),
    linearFeatureAlpha_lt_one_of_nonneg hk25.le xIn,
    linearFeatureConc_eq_of_lt (by linarith [hMid]),
    linearFeatureAlpha_pos_of_lt hk25 (by linarith [hMid]),
    linearFeatureAlpha_lt_one_of_nonneg hk25.le xMid,
    linearFeatureConc_eq_zero_of_le (by linarith [hOut]),
    linearFeatureAlpha_eq_zero_of_le (by linarith [hOut])⟩

/-! ### 2. Section 7 Turning-Kernel Classification and Boundary Conditions -/
section TurnKernels
variable {X V : Type*} [MeasurableSpace V]

/-- General turning-kernel hypotheses: nonnegativity, `L²(V × V)` square-integrability, and
unit column normalization `∫ v, K x v v' dν = 1`. -/
@[expose] def IsGeneralTurnKernel (ν : Measure V) (K : X → V → V → ℝ) : Prop :=
  (∀ x v v', 0 ≤ K x v v') ∧
  (∀ x, Integrable (fun p : V × V ↦ (K x p.1 p.2) ^ 2) (ν.prod ν)) ∧
  (∀ x v', ∫ v, K x v v' ∂ν = 1)

@[simp, grind =]
theorem isGeneralTurnKernel_iff (ν : Measure V) (K : X → V → V → ℝ) :
    IsGeneralTurnKernel ν K ↔ (∀ x v v', 0 ≤ K x v v') ∧
      (∀ x, Integrable (fun p : V × V ↦ (K x p.1 p.2) ^ 2) (ν.prod ν)) ∧
      (∀ x v', ∫ v, K x v v' ∂ν = 1) := Iff.rfl

/-- Diffusive turning-kernel hypotheses: general kernel plus incoming-velocity reflection
symmetry `K x v (-v') = K x v v'` and unit row normalization `∫ v', K x v v' dν = 1`. -/
@[expose] def IsDiffusiveTurnKernel [Neg V] (ν : Measure V) (K : X → V → V → ℝ) : Prop :=
  IsGeneralTurnKernel ν K ∧ (∀ x v v', K x v v' = K x v (-v')) ∧ (∀ x v, ∫ v', K x v v' ∂ν = 1)

@[simp, grind =]
theorem isDiffusiveTurnKernel_iff [Neg V] (ν : Measure V) (K : X → V → V → ℝ) :
    IsDiffusiveTurnKernel ν K ↔ IsGeneralTurnKernel ν K ∧
      (∀ x v v', K x v v' = K x v (-v')) ∧ (∀ x v, ∫ v', K x v v' ∂ν = 1) := Iff.rfl

/-- Anisotropic rank-one turning-kernel hypotheses: general kernel generated by a symmetric
directional distribution `q`, i.e., `K x v v' = q x v` and `q x (-v) = q x v`. -/
@[expose] def IsAnisotropicTurnKernel [Neg V] (ν : Measure V) (K : X → V → V → ℝ)
    (q : X → V → ℝ) : Prop :=
  IsGeneralTurnKernel ν K ∧ (∀ x v v', K x v v' = q x v) ∧ (∀ x v, q x (-v) = q x v)

@[simp, grind =]
theorem isAnisotropicTurnKernel_iff [Neg V] (ν : Measure V) (K : X → V → V → ℝ)
    (q : X → V → ℝ) :
    IsAnisotropicTurnKernel ν K q ↔
      IsGeneralTurnKernel ν K ∧ (∀ x v v', K x v v' = q x v) ∧ (∀ x v, q x (-v) = q x v) :=
  Iff.rfl

/-- Characterization of the overlap between diffusive and anisotropic kernels on any finite
nonzero velocity measure: an anisotropic kernel is diffusive iff `q(x, v) = |V|⁻¹` identically. -/
theorem isDiffusive_and_isAnisotropic_iff [Neg V] {ν : Measure V}
    (hν : 0 < ν.real Set.univ) (K : X → V → V → ℝ) (q : X → V → ℝ) :
    IsDiffusiveTurnKernel ν K ∧ IsAnisotropicTurnKernel ν K q ↔
      IsAnisotropicTurnKernel ν K q ∧ ∀ x v, q x v = (ν.real Set.univ)⁻¹ := by
  constructor
  · rintro ⟨hD, hA⟩
    refine ⟨hA, fun x v ↦ ?_⟩
    have h1 : ∫ v', K x v v' ∂ν = 1 := hD.2.2 x v
    simp_rw [hA.2.1 x v] at h1
    rw [integral_const, smul_eq_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  · rintro ⟨hA, hconst⟩
    refine ⟨⟨hA.1, fun x v v' ↦ ?_, fun x v ↦ ?_⟩, hA⟩
    · rw [hA.2.1 x v v', hA.2.1 x v (-v')]
    · simp_rw [hA.2.1 x v, hconst x v]
      rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hν.ne']
end TurnKernels

section BoundaryConditions
/-- Absorbing boundary condition on outgoing velocities: `Θ x v = 0` whenever `⟪v, nHat x⟫ > 0`. -/
@[expose] def IsAbsorbingVelBC {X V : Type*} [Inner ℝ V] (nHat : X → V) (Θ : X → V → ℝ) : Prop :=
  ∀ x v, 0 < ⟪v, nHat x⟫_ℝ → Θ x v = 0

@[simp, grind =]
theorem isAbsorbingVelBC_iff {X V : Type*} [Inner ℝ V] (nHat : X → V) (Θ : X → V → ℝ) :
    IsAbsorbingVelBC nHat Θ ↔ ∀ x v, 0 < ⟪v, nHat x⟫_ℝ → Θ x v = 0 := Iff.rfl

/-- Reflecting boundary condition on incoming velocities: for `⟪v, nHat x⟫ ≤ 0`, `Θ x v`
equals the integral of `I x v v' * Θ x v'` over outgoing velocities `{v' | ⟪v', nHat x⟫ > 0}`. -/
@[expose] def IsReflectingVelBC {X V : Type*} [MeasurableSpace V] [Inner ℝ V]
    (ν : Measure V) (nHat : X → V) (I : X → V → V → ℝ) (Θ : X → V → ℝ) : Prop :=
  ∀ x v, ⟪v, nHat x⟫_ℝ ≤ 0 →
    Θ x v = ∫ v' in {v' : V | 0 < ⟪v', nHat x⟫_ℝ}, I x v v' * Θ x v' ∂ν

@[simp, grind =]
theorem isReflectingVelBC_iff {X V : Type*} [MeasurableSpace V] [Inner ℝ V]
    (ν : Measure V) (nHat : X → V) (I : X → V → V → ℝ) (Θ : X → V → ℝ) :
    IsReflectingVelBC ν nHat I Θ ↔ ∀ x v, ⟪v, nHat x⟫_ℝ ≤ 0 →
      Θ x v = ∫ v' in {v' : V | 0 < ⟪v', nHat x⟫_ℝ}, I x v v' * Θ x v' ∂ν := Iff.rfl

/-- The identically zero function satisfies both absorbing and reflecting velocity BCs. -/
theorem isAbsorbing_and_isReflecting_zero {X V : Type*} [MeasurableSpace V] [Inner ℝ V]
    (ν : Measure V) (nHat : X → V) (I : X → V → V → ℝ) :
    IsAbsorbingVelBC nHat (fun _ _ ↦ 0) ∧ IsReflectingVelBC ν nHat I (fun _ _ ↦ 0) := by
  simp [isAbsorbingVelBC_iff, isReflectingVelBC_iff]

/-- Nontrivial positive and negative witnesses for `IsAbsorbingVelBC` and `IsReflectingVelBC` on
`EuclideanSpace ℝ (Fin 2)` with `nHat = !₂[1, 0]` and Dirac measure at `!₂[1, 0]`. -/
theorem exists_nontrivial_velBC_witnesses :
    let nHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac !₂[1, 0]
    (IsAbsorbingVelBC nHat (fun _ v ↦ if 0 < v 0 then 0 else 1) ∧
      ¬ IsAbsorbingVelBC nHat (fun _ _ ↦ 1)) ∧
    (IsReflectingVelBC ν nHat (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      ¬ IsReflectingVelBC ν nHat (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)) := by
  intro nHat ν
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, !₂[(1 : ℝ), 0]⟫_ℝ = v 0 := fun v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hpos_dirac : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      {v' : EuclideanSpace ℝ (Fin 2) | 0 < ⟪v', nHat 0⟫_ℝ} := by simp [nHat]
  refine ⟨⟨fun _ v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by rwa [← hinner]) h, fun h ↦ ?_⟩,
      ⟨fun x v _ ↦ ?_, fun h ↦ ?_⟩⟩
  · have := h 0 !₂[1, 0] (by simp [nHat]); norm_num at this
  · rw [setIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ absurd hpos_dirac h]; simp
  · have := h 0 !₂[-1, 0] (by simp [nHat, hinner]); norm_num at this
end BoundaryConditions

section CircleWitnesses
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma integrable_sq_continuous_prod
    {f : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    Integrable (fun p ↦ (f p) ^ 2) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_one_add_const_mul_fourier_re {n : ℤ} (hn : n ≠ 0) (c : ℝ) :
    ∫ θ : AddCircle (2 * Real.pi),
        (1 + c * (fourier (T := 2 * Real.pi) n θ).re) ∂AddCircle.haarAddCircle = 1 := by
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ (fourier n θ).re)
      AddCircle.haarAddCircle :=
    (Complex.continuous_re.comp (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : ∫ θ : AddCircle (2 * Real.pi), (fourier n θ).re ∂AddCircle.haarAddCircle = 0 := by
    refine integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (g := ↑((2 * Real.pi) / 2 / (n : ℝ))) fun θ ↦ ?_
    simpa using congrArg Complex.re (fourier_add_half_inv_index hn Real.two_pi_pos θ)
  rw [integral_add (integrable_const 1) (hint.const_mul c), integral_const_mul, hzero, mul_zero,
    add_zero]
  simp

private lemma fourier_neg_arg (n : ℤ) (θ : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) n (-θ) = starRingEnd ℂ (fourier (T := 2 * Real.pi) n θ) := by
  rw [← fourier_neg (T := 2 * Real.pi), fourier_apply, fourier_apply, neg_smul, smul_neg]

private lemma fourier_re_neg (n : ℤ) (θ : AddCircle (2 * Real.pi)) :
    (fourier (T := 2 * Real.pi) n (-θ)).re = (fourier (T := 2 * Real.pi) n θ).re := by
  rw [fourier_neg_arg, Complex.conj_re]

private lemma fourier_re_abs_le_one (n : ℤ) (θ : AddCircle (2 * Real.pi)) :
    |(fourier (T := 2 * Real.pi) n θ).re| ≤ 1 := by
  simpa [fourier_apply, Circle.norm_coe] using
    Complex.abs_re_le_norm (fourier (T := 2 * Real.pi) n θ)

private lemma fourier_im_abs_le_one (n : ℤ) (θ : AddCircle (2 * Real.pi)) :
    |(fourier (T := 2 * Real.pi) n θ).im| ≤ 1 := by
  simpa [fourier_apply, Circle.norm_coe] using
    Complex.abs_im_le_norm (fourier (T := 2 * Real.pi) n θ)

private lemma one_add_half_prod_nonneg {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ 1 + (1 / 2 : ℝ) * a * b := by
  have h1 : |a * b| ≤ 1 := by
    rw [abs_mul]
    calc |a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hb zero_le_one
      _ = 1 := one_mul 1
  linarith [(abs_le.mp h1).1]

/-- Overlap witness on `[Nontrivial]` `AddCircle (2 * π)`: the uniform kernel `K ≡ 1` wrt
normalized Haar measure satisfies both `IsDiffusiveTurnKernel` and `IsAnisotropicTurnKernel`. -/
theorem isDiffusive_and_isAnisotropic_uniform_circle :
    Nontrivial (AddCircle (2 * Real.pi)) ∧
    IsDiffusiveTurnKernel (X := ℝ) (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (fun _ _ _ ↦ 1) ∧
    IsAnisotropicTurnKernel (X := ℝ) (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) := by
  have hne : (0 : AddCircle (2 * Real.pi)) ≠ ↑((2 * Real.pi) / 2 / (1 : ℤ)) := by
    intro heq
    have h1 := congrArg (fourier (T := 2 * Real.pi) 1) heq
    have hshift := fourier_add_half_inv_index (T := 2 * Real.pi) (n := 1) one_ne_zero
      Real.two_pi_pos 0
    rw [zero_add, fourier_eval_zero] at hshift
    rw [fourier_eval_zero, hshift] at h1
    norm_num at h1
  refine ⟨⟨⟨0, _, hne⟩⟩, ⟨⟨fun _ _ _ ↦ zero_le_one, fun _ ↦ integrable_const _,
    fun _ _ ↦ by simp⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩,
    ⟨⟨fun _ _ _ ↦ zero_le_one, fun _ ↦ integrable_const _, fun _ _ ↦ by simp⟩,
      fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Strict separation witness (`Anisotropic \ Diffusive`) on `[Nontrivial]` `AddCircle (2 * π)`:
`q x θ = 1 + (1 / 2) cos(2θ)` defines an anisotropic kernel that is not diffusive. -/
theorem exists_anisotropic_not_diffusive_circle :
    ∃ K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ,
    ∃ q : ℝ → AddCircle (2 * Real.pi) → ℝ,
      IsAnisotropicTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K q ∧
      ¬ IsDiffusiveTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K := by
  let c2 : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (fourier (T := 2 * Real.pi) 2 θ).re
  let q : ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ θ ↦ 1 + (1 / 2 : ℝ) * c2 θ
  let K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ := fun x θ _ ↦ q x θ
  have hc2_cont : Continuous c2 := Complex.continuous_re.comp (fourier 2).continuous
  have hcont : Continuous fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      K 0 p.1 p.2 := continuous_const.add (continuous_const.mul (hc2_cont.comp continuous_fst))
  refine ⟨K, q, ⟨⟨fun _ θ _ ↦ ?_, fun _ ↦ integrable_sq_continuous_prod hcont, fun _ _ ↦ ?_⟩,
    fun _ _ _ ↦ rfl, fun _ θ ↦ by dsimp only [q, c2]; rw [fourier_re_neg]⟩, fun hD ↦ ?_⟩
  · dsimp only [K, q, c2]
    simpa using one_add_half_prod_nonneg (fourier_re_abs_le_one 2 θ) (abs_one.le)
  · simpa [K, q, c2] using integral_one_add_const_mul_fourier_re (n := 2) (by decide) (1 / 2)
  · have h1 := hD.2.2 0 0
    simp only [K, q, c2, fourier_eval_zero, Complex.one_re, mul_one,
      integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul] at h1
    norm_num at h1

/-- Strict separation witness (`Diffusive \ Anisotropic`) on `[Nontrivial]` `AddCircle (2 * π)`:
`K x θ θ' = 1 + (1 / 2) cos(2θ) cos(2θ')` is diffusive yet admits no `q` with
`IsAnisotropicTurnKernel`. -/
theorem exists_diffusive_not_anisotropic_circle :
    ∃ K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ,
      IsDiffusiveTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K ∧
      ¬ ∃ q : ℝ → AddCircle (2 * Real.pi) → ℝ,
        IsAnisotropicTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K q := by
  let c2 : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (fourier (T := 2 * Real.pi) 2 θ).re
  let K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ :=
    fun _ θ θ' ↦ 1 + (1 / 2 : ℝ) * c2 θ * c2 θ'
  have hc2_cont : Continuous c2 := Complex.continuous_re.comp (fourier 2).continuous
  have hcont : Continuous fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      K 0 p.1 p.2 :=
    continuous_const.add
      ((continuous_const.mul (hc2_cont.comp continuous_fst)).mul (hc2_cont.comp continuous_snd))
  refine ⟨K, ⟨⟨fun _ θ θ' ↦ one_add_half_prod_nonneg (fourier_re_abs_le_one 2 θ)
    (fourier_re_abs_le_one 2 θ'), fun _ ↦ integrable_sq_continuous_prod hcont, fun _ θ' ↦ ?_⟩,
    fun _ θ θ' ↦ by dsimp only [K, c2]; rw [fourier_re_neg], fun _ θ ↦ ?_⟩, ?_⟩
  · simpa [K, c2, mul_comm, mul_left_comm, mul_assoc] using
      integral_one_add_const_mul_fourier_re (n := 2) (by decide) ((1 / 2 : ℝ) * c2 θ')
  · simpa [K, c2, mul_assoc] using
      integral_one_add_const_mul_fourier_re (n := 2) (by decide) ((1 / 2 : ℝ) * c2 θ)
  · rintro ⟨q, hA⟩
    have h0 := hA.2.1 0 0 0
    have hpi := hA.2.1 0 0 ↑((2 * Real.pi) / 2 / (2 : ℤ))
    have hshift := fourier_add_half_inv_index (T := 2 * Real.pi) (n := 2)
      (by decide) Real.two_pi_pos 0
    rw [zero_add, fourier_eval_zero] at hshift
    rw [← h0] at hpi
    simp only [K, c2, fourier_eval_zero, Complex.one_re, mul_one, hshift, Complex.neg_re] at hpi
    norm_num at hpi

/-- Strict separation witness (`General \ (Diffusive ∪ Anisotropic)`) on `[Nontrivial]`
`AddCircle (2 * π)`: `K x θ θ' = 1 + (1 / 2) cos θ sin θ'` is a general turning kernel that is
neither diffusive nor anisotropic. -/
theorem exists_general_neither_diffusive_nor_anisotropic_circle :
    ∃ K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ,
      IsGeneralTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K ∧
      ¬ IsDiffusiveTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K ∧
      ¬ ∃ q : ℝ → AddCircle (2 * Real.pi) → ℝ,
        IsAnisotropicTurnKernel (AddCircle.haarAddCircle (T := 2 * Real.pi)) K q := by
  let c1 : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (fourier (T := 2 * Real.pi) 1 θ).re
  let s1 : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (fourier (T := 2 * Real.pi) 1 θ).im
  let K : ℝ → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ :=
    fun _ θ θ' ↦ 1 + (1 / 2 : ℝ) * c1 θ * s1 θ'
  have hc1_cont : Continuous c1 := Complex.continuous_re.comp (fourier 1).continuous
  have hs1_cont : Continuous s1 := Complex.continuous_im.comp (fourier 1).continuous
  have hcont : Continuous fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      K 0 p.1 p.2 :=
    continuous_const.add
      ((continuous_const.mul (hc1_cont.comp continuous_fst)).mul (hs1_cont.comp continuous_snd))
  let θ₀ : AddCircle (2 * Real.pi) := ↑((2 * Real.pi) / 4)
  have hs1_val : s1 θ₀ = 1 := by
    have hcoe : fourier (T := 2 * Real.pi) 1 θ₀ = Complex.I := by
      rw [fourier_coe_apply]
      have harg : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(2 * Real.pi / 4) / ↑(2 * Real.pi) =
          ↑Real.pi / 2 * Complex.I := by
        push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    dsimp only [s1]; rw [hcoe]; simp
  have hs1_neg : s1 (-θ₀) = -1 := by
    dsimp only [s1]
    rw [fourier_neg_arg, Complex.conj_im]
    change -(s1 θ₀) = -1
    rw [hs1_val]
  have hneq : K 0 0 θ₀ ≠ K 0 0 (-θ₀) := by
    simp only [K, c1, fourier_eval_zero, Complex.one_re, mul_one, hs1_val, hs1_neg]
    norm_num
  refine ⟨K, ⟨fun _ θ θ' ↦ one_add_half_prod_nonneg (fourier_re_abs_le_one 1 θ)
    (fourier_im_abs_le_one 1 θ'), fun _ ↦ integrable_sq_continuous_prod hcont, fun _ θ' ↦ ?_⟩,
    fun hD ↦ hneq (hD.2.1 0 0 θ₀), ?_⟩
  · simpa [K, c1, s1, mul_comm, mul_left_comm, mul_assoc] using
      integral_one_add_const_mul_fourier_re (n := 1) one_ne_zero ((1 / 2 : ℝ) * s1 θ')
  · rintro ⟨q, hA⟩
    exact hneq ((hA.2.1 0 0 θ₀).trans (hA.2.1 0 0 (-θ₀)).symm)
end CircleWitnesses

/-! ### 3. Appendix A 2D Anisotropic Finite-Difference Discretization -/
section GridHelpers
/-- Uniform mesh step `(b - a) / (N - 1)` on `[a, b]` with `N` grid points. -/
@[expose] def fdGridStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / ((N : ℝ) - 1)
theorem fdGridStep_def (a b : ℝ) (N : ℕ) :
    fdGridStep a b N = (b - a) / ((N : ℝ) - 1) := rfl
/-- Positivity of the mesh step `fdGridStep a b N` when `a < b` and `1 < N`. -/
theorem fdGridStep_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 < N) :
    0 < fdGridStep a b N :=
  div_pos (sub_pos.mpr hab) (sub_pos.mpr (by exact_mod_cast hN))

/-- Grid coordinate `a + i * fdGridStep a b N` for 0-based index `i : ℕ`. -/
@[expose] def fdGridCoord (a b : ℝ) (N i : ℕ) : ℝ := a + (i : ℝ) * fdGridStep a b N
theorem fdGridCoord_def (a b : ℝ) (N i : ℕ) :
    fdGridCoord a b N i = a + (i : ℝ) * fdGridStep a b N := rfl
/-- Left endpoint value `fdGridCoord a b N 0 = a`. -/
@[simp, grind =]
theorem fdGridCoord_zero (a b : ℝ) (N : ℕ) : fdGridCoord a b N 0 = a := by
  simp [fdGridCoord]
/-- Right endpoint value `fdGridCoord a b N (N - 1) = b` when `1 < N`. -/
@[simp, grind =]
theorem fdGridCoord_last {a b : ℝ} {N : ℕ} (hN : 1 < N) :
    fdGridCoord a b N (N - 1) = b := by
  have hden : ((N : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
  rw [fdGridCoord, fdGridStep, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    mul_div_cancel₀ _ hden]
  ring
/-- Forward step relation `fdGridCoord a b N (i + 1) = fdGridCoord a b N i + fdGridStep a b N`. -/
theorem fdGridCoord_succ (a b : ℝ) (N i : ℕ) :
    fdGridCoord a b N (i + 1) = fdGridCoord a b N i + fdGridStep a b N := by
  simp only [fdGridCoord, Nat.cast_add, Nat.cast_one]; ring
/-- Backward step relation `fdGridCoord a b N (i - 1) = fdGridCoord a b N i - fdGridStep a b N`. -/
theorem fdGridCoord_pred (a b : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    fdGridCoord a b N (i - 1) = fdGridCoord a b N i - fdGridStep a b N := by
  rw [fdGridCoord, fdGridCoord, Nat.cast_sub hi, Nat.cast_one]; ring
/-- Enclosure `fdGridCoord a b N i ∈ Set.Icc a b` for `a ≤ b`, `1 < N`, and `i < N`. -/
theorem fdGridCoord_mem_Icc {a b : ℝ} (hab : a ≤ b) {N i : ℕ} (hN : 1 < N) (hi : i < N) :
    fdGridCoord a b N i ∈ Set.Icc a b := by
  have hden : 0 < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
  have hstep : 0 ≤ fdGridStep a b N := div_nonneg (sub_nonneg.mpr hab) hden.le
  have hi_le : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have : i ≤ N - 1 := Nat.le_pred_of_lt hi
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
    exact_mod_cast this
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hstep), ?_⟩
  calc a + (i : ℝ) * fdGridStep a b N
      ≤ a + ((N : ℝ) - 1) * fdGridStep a b N :=
        add_le_add_right (mul_le_mul_of_nonneg_right hi_le hstep) a
    _ = b := by rw [fdGridStep, mul_div_cancel₀ _ hden.ne']; ring

/-- Homogeneous Dirichlet boundary condition on an `N₁ × N₂` rectangular mesh (0-based indices):
`TGrid j k = 0` whenever `j = 0`, `j + 1 = N₁`, `k = 0`, or `k + 1 = N₂`. -/
@[expose] def OnRectGridDirichlet (N₁ N₂ : ℕ) (TGrid : ℕ → ℕ → ℝ) : Prop :=
  ∀ j k, (j = 0 ∨ j + 1 = N₁ ∨ k = 0 ∨ k + 1 = N₂) → TGrid j k = 0
@[simp, grind =]
theorem onRectGridDirichlet_iff (N₁ N₂ : ℕ) (TGrid : ℕ → ℕ → ℝ) :
    OnRectGridDirichlet N₁ N₂ TGrid ↔
      ∀ j k, (j = 0 ∨ j + 1 = N₁ ∨ k = 0 ∨ k + 1 = N₂) → TGrid j k = 0 := Iff.rfl

/-- Evaluating a boundary-vanishing function `T` at rectangular grid nodes satisfies
`OnRectGridDirichlet`. -/
theorem onRectGridDirichlet_of_boundary {a b c d : ℝ} {N₁ N₂ : ℕ} (hN₁ : 1 < N₁) (hN₂ : 1 < N₂)
    {T : ℝ × ℝ → ℝ}
    (hT : ∀ x : ℝ × ℝ, (x.1 = a ∨ x.1 = b ∨ x.2 = c ∨ x.2 = d) → T x = 0) :
    OnRectGridDirichlet N₁ N₂ (fun j k ↦ T (fdGridCoord a b N₁ j, fdGridCoord c d N₂ k)) := by
  intro j k hjk
  apply hT
  rcases hjk with rfl | hj | rfl | hk
  · left; exact fdGridCoord_zero a b N₁
  · right; left; rw [show j = N₁ - 1 by omega, fdGridCoord_last hN₁]
  · right; right; left; exact fdGridCoord_zero c d N₂
  · right; right; right; rw [show k = N₂ - 1 by omega, fdGridCoord_last hN₂]

/-- Positive and negative witnesses for `OnRectGridDirichlet` on a nontrivial `3 × 3` grid. -/
theorem exists_nontrivial_onRectGridDirichlet_witnesses :
    OnRectGridDirichlet 3 3 (fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0) ∧
      ¬ OnRectGridDirichlet 3 3 (fun _ _ ↦ 1) := by
  refine ⟨fun j k hjk ↦ ?_, fun h ↦ ?_⟩
  · rcases hjk with rfl | hj | rfl | hk <;> simp_all
  · have := h 0 0 (Or.inl rfl); norm_num at this
end GridHelpers

section DiscreteStencils
/-- Second-order centered difference approximation to `∂²_{x₁x₁} T` built from
`NumericalAnalysis.evenCenteredDiff 1`. -/
@[expose] noncomputable def fdSecondX₁ (Δx₁ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  evenCenteredDiff 1 (Δx₁, 0) T x / Δx₁ ^ 2
theorem fdSecondX₁_def (Δx₁ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdSecondX₁ Δx₁ T x = evenCenteredDiff 1 (Δx₁, 0) T x / Δx₁ ^ 2 := rfl
@[simp, grind =]
theorem fdSecondX₁_eq (Δx₁ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdSecondX₁ Δx₁ T x = (T (x.1 + Δx₁, x.2) - 2 * T x + T (x.1 - Δx₁, x.2)) / Δx₁ ^ 2 := by
  rcases x with ⟨x₁, x₂⟩
  rw [fdSecondX₁_def, evenCenteredDiff_one]
  simp [nsmul_eq_mul]

/-- Second-order centered difference approximation to `∂²_{x₂x₂} T` built from
`NumericalAnalysis.evenCenteredDiff 1`. -/
@[expose] noncomputable def fdSecondX₂ (Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  evenCenteredDiff 1 (0, Δx₂) T x / Δx₂ ^ 2
theorem fdSecondX₂_def (Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdSecondX₂ Δx₂ T x = evenCenteredDiff 1 (0, Δx₂) T x / Δx₂ ^ 2 := rfl
@[simp, grind =]
theorem fdSecondX₂_eq (Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdSecondX₂ Δx₂ T x = (T (x.1, x.2 + Δx₂) - 2 * T x + T (x.1, x.2 - Δx₂)) / Δx₂ ^ 2 := by
  rcases x with ⟨x₁, x₂⟩
  rw [fdSecondX₂_def, evenCenteredDiff_one]
  simp [nsmul_eq_mul]

/-- Second-order centered difference approximation to the mixed derivative `∂²_{x₁x₂} T` built as
the composition of `NumericalAnalysis.oddAvgDiff` along `x₁` and `x₂`. -/
@[expose] noncomputable def fdMixedX₁₂ (Δx₁ Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  oddAvgDiff (Δx₁, 0) (oddAvgDiff (0, Δx₂) T) x / (Δx₁ * Δx₂)
theorem fdMixedX₁₂_def (Δx₁ Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdMixedX₁₂ Δx₁ Δx₂ T x =
      oddAvgDiff (Δx₁, 0) (oddAvgDiff (0, Δx₂) T) x / (Δx₁ * Δx₂) := rfl
@[simp, grind =]
theorem fdMixedX₁₂_eq (Δx₁ Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdMixedX₁₂ Δx₁ Δx₂ T x =
      (T (x.1 + Δx₁, x.2 + Δx₂) - T (x.1 + Δx₁, x.2 - Δx₂) -
        T (x.1 - Δx₁, x.2 + Δx₂) + T (x.1 - Δx₁, x.2 - Δx₂)) / (4 * Δx₁ * Δx₂) := by
  rcases x with ⟨x₁, x₂⟩
  simp only [fdMixedX₁₂_def, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk,
    add_zero, sub_zero, div_eq_mul_inv, mul_inv]
  ring

/-- Commuted composition of `oddAvgDiff` along `x₂` and `x₁` also equals `fdMixedX₁₂`. -/
theorem fdMixedX₁₂_eq_oddAvgDiff_comp_symm (Δx₁ Δx₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fdMixedX₁₂ Δx₁ Δx₂ T x =
      oddAvgDiff (0, Δx₂) (oddAvgDiff (Δx₁, 0) T) x / (Δx₁ * Δx₂) := by
  rcases x with ⟨x₁, x₂⟩
  simp only [fdMixedX₁₂_eq, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk,
    add_zero, sub_zero, div_eq_mul_inv, mul_inv]
  ring

/-- Discrete 2D anisotropic diffusion operator `D₁₁ ∂²_{x₁x₁} + 2 D₁₂ ∂²_{x₁x₂} + D₂₂ ∂²_{x₂x₂}`
using centered second-order differences. -/
@[expose] noncomputable def anisoDiffusionDiscreteOp (D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ : ℝ)
    (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  D₁₁ * fdSecondX₁ Δx₁ T x + 2 * D₁₂ * fdMixedX₁₂ Δx₁ Δx₂ T x + D₂₂ * fdSecondX₂ Δx₂ T x
theorem anisoDiffusionDiscreteOp_def (D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ : ℝ)
    (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x =
      D₁₁ * fdSecondX₁ Δx₁ T x + 2 * D₁₂ * fdMixedX₁₂ Δx₁ Δx₂ T x +
        D₂₂ * fdSecondX₂ Δx₂ T x := rfl
/-- Expanded 9-point finite-difference stencil with `2 * Δx₁ * Δx₂` cross-term denominator. -/
theorem anisoDiffusionDiscreteOp_eq (D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ : ℝ)
    (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x =
      D₁₁ * (T (x.1 + Δx₁, x.2) - 2 * T x + T (x.1 - Δx₁, x.2)) / Δx₁ ^ 2 +
      D₁₂ * (T (x.1 + Δx₁, x.2 + Δx₂) - T (x.1 + Δx₁, x.2 - Δx₂) -
        T (x.1 - Δx₁, x.2 + Δx₂) + T (x.1 - Δx₁, x.2 - Δx₂)) / (2 * Δx₁ * Δx₂) +
      D₂₂ * (T (x.1, x.2 + Δx₂) - 2 * T x + T (x.1, x.2 - Δx₂)) / Δx₂ ^ 2 := by
  simp only [anisoDiffusionDiscreteOp_def, fdSecondX₁_eq, fdSecondX₂_eq, fdMixedX₁₂_eq,
    div_eq_mul_inv, mul_inv]
  ring

/-- Grid evaluation of `anisoDiffusionDiscreteOp` at an interior rectangular grid node `(j, k)`
in terms of the nodal array `TGrid`. -/
theorem anisoDiffusionDiscreteOp_grid {a b c d : ℝ} {N₁ N₂ j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (D₁₁ D₁₂ D₂₂ : ℝ) (T : ℝ × ℝ → ℝ) :
    let Δx₁ := fdGridStep a b N₁
    let Δx₂ := fdGridStep c d N₂
    let TGrid := fun p q ↦ T (fdGridCoord a b N₁ p, fdGridCoord c d N₂ q)
    let x := (fdGridCoord a b N₁ j, fdGridCoord c d N₂ k)
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x =
      D₁₁ * (TGrid (j + 1) k - 2 * TGrid j k + TGrid (j - 1) k) / Δx₁ ^ 2 +
      D₁₂ * (TGrid (j + 1) (k + 1) - TGrid (j + 1) (k - 1) -
        TGrid (j - 1) (k + 1) + TGrid (j - 1) (k - 1)) / (2 * Δx₁ * Δx₂) +
      D₂₂ * (TGrid j (k + 1) - 2 * TGrid j k + TGrid j (k - 1)) / Δx₂ ^ 2 := by
  intro Δx₁ Δx₂ TGrid x
  rw [anisoDiffusionDiscreteOp_eq]
  simp only [TGrid, x, Δx₁, Δx₂, fdGridCoord_succ, fdGridCoord_pred _ _ _ hj,
    fdGridCoord_pred _ _ _ hk]

/-- When `D₁₁ = 1`, `D₁₂ = 0`, `D₂₂ = 1`, and `Δx₁ = Δx₂ = h`, `anisoDiffusionDiscreteOp` agrees
with `NumericalAnalysis.gridAxisEvenDiff 1` scaled by `h ^ (-2)`. -/
theorem anisoDiffusionDiscreteOp_eq_gridAxisEvenDiff (h : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    let u : ℤ × ℤ → ℝ := fun p ↦ T (x.1 + (p.1 : ℝ) * h, x.2 + (p.2 : ℝ) * h)
    anisoDiffusionDiscreteOp 1 0 1 h h T x = gridAxisEvenDiff 1 u (0, 0) / h ^ 2 := by
  intro u
  rw [anisoDiffusionDiscreteOp_eq, gridAxisEvenDiff_one]
  norm_num [u, ← sub_eq_add_neg]; ring

/-- Pointwise additivity of `anisoDiffusionDiscreteOp` in the grid function. -/
@[simp]
theorem anisoDiffusionDiscreteOp_add (D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ : ℝ)
    (T₁ T₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ (fun y ↦ T₁ y + T₂ y) x =
      anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T₁ x +
        anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T₂ x := by
  simp only [anisoDiffusionDiscreteOp_eq, div_eq_mul_inv]; ring
/-- Pointwise scalar homogeneity of `anisoDiffusionDiscreteOp` in the grid function. -/
@[simp]
theorem anisoDiffusionDiscreteOp_smul (D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ c : ℝ)
    (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ (fun y ↦ c * T y) x =
      c * anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x := by
  simp only [anisoDiffusionDiscreteOp_eq, div_eq_mul_inv]; ring
end DiscreteStencils

section PartialDerivativesAndPDE
/-- First partial derivative `∂_{x₁} T` on `ℝ × ℝ`. -/
@[expose] noncomputable def partialX1 (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ T (t, x.2)) x.1

/-- First partial derivative `∂_{x₂} T` on `ℝ × ℝ`. -/
@[expose] noncomputable def partialX2 (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ T (x.1, s)) x.2

/-- Pure second partial derivative `∂²_{x₁x₁} T` on `ℝ × ℝ`. -/
@[expose] noncomputable def partialX11 (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t ↦ T (t, x.2)) x.1

/-- Pure second partial derivative `∂²_{x₂x₂} T` on `ℝ × ℝ`. -/
@[expose] noncomputable def partialX22 (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun s ↦ T (x.1, s)) x.2

/-- Mixed second partial derivative `∂_{x₁}(∂_{x₂} T)` on `ℝ × ℝ`. -/
@[expose] noncomputable def partialX12 (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialX1 (partialX2 T) x

/-- Exact continuous 2D anisotropic diffusion operator
`D₁₁ ∂²_{x₁x₁} T + 2 D₁₂ ∂²_{x₁x₂} T + D₂₂ ∂²_{x₂x₂} T`. -/
@[expose] noncomputable def anisoDiffusionPDEOp (D₁₁ D₁₂ D₂₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  D₁₁ * partialX11 T x + 2 * D₁₂ * partialX12 T x + D₂₂ * partialX22 T x

theorem partialX1_def (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX1 T x = deriv (fun t ↦ T (t, x.2)) x.1 := rfl

theorem partialX2_def (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX2 T x = deriv (fun s ↦ T (x.1, s)) x.2 := rfl

theorem partialX11_def (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX11 T x = iteratedDeriv 2 (fun t ↦ T (t, x.2)) x.1 := rfl

theorem partialX22_def (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX22 T x = iteratedDeriv 2 (fun s ↦ T (x.1, s)) x.2 := rfl

theorem partialX12_def (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX12 T x = partialX1 (partialX2 T) x := rfl

theorem anisoDiffusionPDEOp_def (D₁₁ D₁₂ D₂₂ : ℝ) (T : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T x =
      D₁₁ * partialX11 T x + 2 * D₁₂ * partialX12 T x + D₂₂ * partialX22 T x := rfl

private lemma contDiff_slice_line {n : ℕ} {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ n T)
    (y v : ℝ × ℝ) : ContDiff ℝ n fun r : ℝ ↦ T (y + r • v) :=
  hT.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma hasDerivAt_iteratedFDeriv_line_prod {m : ℕ} {T : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ (m + 1 : ℕ) T) (y v : ℝ × ℝ) (w : Fin m → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m T (y + s • v) w)
      (iteratedFDeriv ℝ (m + 1) T (y + t • v) (Fin.cons v w)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m T) (y + t • v) :=
    (hT.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_succ_self m)) _
  have heval : HasFDerivAt (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ m T z w)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ w).comp
        (fderiv ℝ (iteratedFDeriv ℝ m T) (y + t • v))) (y + t • v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ w).hasFDerivAt.comp
      (y + t • v) hdiff.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  refine (heval.comp_hasDerivAt t hline).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [iteratedFDeriv_succ_apply_left]; rfl

private lemma iteratedDeriv_line_eq_iteratedFDeriv {n m : ℕ} {T : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ n T) (hm : m ≤ n) (y v : ℝ × ℝ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ T (y + s • v)) t =
      iteratedFDeriv ℝ m T (y + t • v) (fun _ ↦ v) := by
  induction m generalizing t with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hEq : iteratedDeriv k (fun s ↦ T (y + s • v)) =
        fun s ↦ iteratedFDeriv ℝ k T (y + s • v) (fun _ ↦ v) :=
      funext fun s ↦ ih (Nat.le_of_succ_le hm) s
    rw [iteratedDeriv_succ, hEq,
      (hasDerivAt_iteratedFDeriv_line_prod (hT.of_le (by exact_mod_cast hm)) y v _ t).deriv]
    congr 1; ext i <;> cases i using Fin.cases <;> rfl

private lemma partialX1_eq_fderiv {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 1 T) (x : ℝ × ℝ) :
    partialX1 T x = iteratedFDeriv ℝ 1 T x ![(1, 0)] := by
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 1 (fun t ↦ T (t, x₂)) x₁) 0
  have hfn : (fun z : ℝ ↦ T (x₁ + z, x₂)) = fun r ↦ T ((x₁, x₂) + r • ((1 : ℝ), (0 : ℝ))) :=
    funext fun r ↦ by simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX1_def, ← iteratedDeriv_one, ← h, hfn,
    iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (1, 0) 0, zero_smul, add_zero]
  congr 1; funext i; fin_cases i; rfl

private lemma partialX2_eq_fderiv {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 1 T) (x : ℝ × ℝ) :
    partialX2 T x = iteratedFDeriv ℝ 1 T x ![(0, 1)] := by
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 1 (fun s ↦ T (x₁, s)) x₂) 0
  have hfn : (fun z : ℝ ↦ T (x₁, x₂ + z)) = fun r ↦ T ((x₁, x₂) + r • ((0 : ℝ), (1 : ℝ))) :=
    funext fun r ↦ by simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX2_def, ← iteratedDeriv_one, ← h, hfn,
    iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (0, 1) 0, zero_smul, add_zero]
  congr 1; funext i; fin_cases i; rfl

private lemma partialX11_eq_fderiv {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 2 T) (x : ℝ × ℝ) :
    partialX11 T x = iteratedFDeriv ℝ 2 T x (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 2 (fun t ↦ T (t, x₂)) x₁) 0
  have hfn : (fun z : ℝ ↦ T (x₁ + z, x₂)) = fun r ↦ T ((x₁, x₂) + r • ((1 : ℝ), (0 : ℝ))) :=
    funext fun r ↦ by simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX11_def, ← h, hfn,
    iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (1, 0) 0, zero_smul, add_zero]

private lemma partialX22_eq_fderiv {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 2 T) (x : ℝ × ℝ) :
    partialX22 T x = iteratedFDeriv ℝ 2 T x (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 2 (fun s ↦ T (x₁, s)) x₂) 0
  have hfn : (fun z : ℝ ↦ T (x₁, x₂ + z)) = fun r ↦ T ((x₁, x₂) + r • ((0 : ℝ), (1 : ℝ))) :=
    funext fun r ↦ by simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX22_def, ← h, hfn,
    iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (0, 1) 0, zero_smul, add_zero]

private lemma partialX12_eq_fderiv {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 2 T) (x : ℝ × ℝ) :
    partialX12 T x = iteratedFDeriv ℝ 2 T x ![(1, 0), (0, 1)] := by
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 1 (fun t ↦ partialX2 T (t, x₂)) x₁) 0
  have hfn : (fun z : ℝ ↦ partialX2 T (x₁ + z, x₂)) =
      fun r ↦ iteratedFDeriv ℝ 1 T ((x₁, x₂) + r • ((1 : ℝ), (0 : ℝ))) ![(0, 1)] :=
    funext fun r ↦ by
      rw [← partialX2_eq_fderiv (hT.of_le (by norm_num))]; simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX12_def, partialX1_def, ← iteratedDeriv_one, ← h, hfn, iteratedDeriv_one,
    (hasDerivAt_iteratedFDeriv_line_prod (m := 1) hT (x₁, x₂) (1, 0) _ 0).deriv, zero_smul,
    add_zero]
  rfl

/-- Schwarz symmetry of mixed second partial derivatives for `ContDiff ℝ 2` functions. -/
theorem partialX12_eq_partialX2_partialX1 {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (x : ℝ × ℝ) : partialX12 T x = partialX2 (partialX1 T) x := by
  have hsymm : iteratedFDeriv ℝ 2 T x ![(1, 0), (0, 1)] =
      iteratedFDeriv ℝ 2 T x ![(0, 1), (1, 0)] :=
    (hT.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).iteratedFDeriv_cons
  rw [partialX12_eq_fderiv hT, hsymm]
  rcases x with ⟨x₁, x₂⟩
  have h := congrFun (iteratedDeriv_comp_const_add 1 (fun s ↦ partialX1 T (x₁, s)) x₂) 0
  have hfn : (fun z : ℝ ↦ partialX1 T (x₁, x₂ + z)) =
      fun r ↦ iteratedFDeriv ℝ 1 T ((x₁, x₂) + r • ((0 : ℝ), (1 : ℝ))) ![(1, 0)] :=
    funext fun r ↦ by
      rw [← partialX1_eq_fderiv (hT.of_le (by norm_num))]; simp [Prod.smul_mk, smul_eq_mul]
  rw [add_zero] at h
  rw [partialX2_def, ← iteratedDeriv_one, ← h, hfn, iteratedDeriv_one,
    (hasDerivAt_iteratedFDeriv_line_prod (m := 1) hT (x₁, x₂) (0, 1) _ 0).deriv, zero_smul,
    add_zero]
  rfl

private lemma partialX1_contDiff {T : ℝ × ℝ → ℝ} {n : ℕ} (hT : ContDiff ℝ (n + 1 : ℕ) T) :
    ContDiff ℝ n (partialX1 T) := by
  have hfun : partialX1 T = fun x ↦
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ ![(1, 0)]
        (iteratedFDeriv ℝ 1 T x) :=
    funext fun x ↦ partialX1_eq_fderiv (hT.of_le (by exact_mod_cast Nat.le_add_left 1 n)) x
  rw [hfun]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ _).contDiff.comp
    (hT.iteratedFDeriv_right (i := 1) (m := n) (by norm_cast))
end PartialDerivativesAndPDE

section PolynomialExactness
private lemma hasDerivAt_x1_monomial (a b : ℕ) (x₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ a * x₂ ^ b) ((a : ℝ) * t ^ (a - 1) * x₂ ^ b) t := by
  rcases a with _ | a
  · simp [hasDerivAt_const]
  · simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (a + 1) t).mul_const (x₂ ^ b)

private lemma hasDerivAt_x2_monomial (a b : ℕ) (x₁ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ x₁ ^ a * u ^ b) ((b : ℝ) * x₁ ^ a * s ^ (b - 1)) s := by
  rcases b with _ | b
  · simp [hasDerivAt_const]
  · simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow (b + 1) s).const_mul (x₁ ^ a)

private lemma partialX11_monomial (a b : ℕ) (x : ℝ × ℝ) :
    partialX11 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      (a : ℝ) * ((a - 1 : ℕ) : ℝ) * x.1 ^ (a - 2) * x.2 ^ b := by
  rw [partialX11_def, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ t ^ a * x.2 ^ b) = fun t ↦ (a : ℝ) * t ^ (a - 1) * x.2 ^ b from
      funext fun t ↦ (hasDerivAt_x1_monomial a b x.2 t).deriv]
  rcases a with _ | _ | a
  · simp
  · simp
  · have hd2 : HasDerivAt (fun t : ℝ ↦ ((a + 1 + 1 : ℕ) : ℝ) * t ^ (a + 1) * x.2 ^ b)
        (((a + 1 + 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) * x.1 ^ a * x.2 ^ b) x.1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hasDerivAt_pow (a + 1) x.1).const_mul ((a + 1 + 1 : ℕ) : ℝ)).mul_const (x.2 ^ b)
    simpa [Nat.cast_add, Nat.cast_one] using hd2.deriv

private lemma partialX22_monomial (a b : ℕ) (x : ℝ × ℝ) :
    partialX22 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      (b : ℝ) * ((b - 1 : ℕ) : ℝ) * x.1 ^ a * x.2 ^ (b - 2) := by
  rw [partialX22_def, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ x.1 ^ a * s ^ b) = fun s ↦ (b : ℝ) * x.1 ^ a * s ^ (b - 1) from
      funext fun s ↦ (hasDerivAt_x2_monomial a b x.1 s).deriv]
  rcases b with _ | _ | b
  · simp
  · simp
  · have hd2 : HasDerivAt (fun s : ℝ ↦ ((b + 1 + 1 : ℕ) : ℝ) * x.1 ^ a * s ^ (b + 1))
        (((b + 1 + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * x.1 ^ a * x.2 ^ b) x.2 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow (b + 1) x.2).const_mul (((b + 1 + 1 : ℕ) : ℝ) * x.1 ^ a)
    simpa [Nat.cast_add, Nat.cast_one] using hd2.deriv

private lemma partialX12_monomial (a b : ℕ) (x : ℝ × ℝ) :
    partialX12 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      (a : ℝ) * (b : ℝ) * x.1 ^ (a - 1) * x.2 ^ (b - 1) := by
  rw [partialX12_def, partialX1_def,
    show (fun t ↦ partialX2 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) (t, x.2)) =
      fun t ↦ (b : ℝ) * t ^ a * x.2 ^ (b - 1) from
      funext fun t ↦ (hasDerivAt_x2_monomial a b t x.2).deriv]
  rcases a with _ | a
  · simp
  · have hd : HasDerivAt (fun t : ℝ ↦ (b : ℝ) * t ^ (a + 1) * x.2 ^ (b - 1))
        (((a + 1 : ℕ) : ℝ) * (b : ℝ) * x.1 ^ a * x.2 ^ (b - 1)) x.1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hasDerivAt_pow (a + 1) x.1).const_mul (b : ℝ)).mul_const (x.2 ^ (b - 1))
    simpa [Nat.cast_add, Nat.cast_one] using hd.deriv

/-- Exactness of `fdSecondX₁` on monomials `x₁ ^ a * x₂ ^ b` for all `a ≤ 3` and `b : ℕ`. -/
theorem fdSecondX₁_monomial_eq {a : ℕ} (ha : a ≤ 3) (b : ℕ) {Δx₁ : ℝ} (hΔ₁ : Δx₁ ≠ 0)
    (x : ℝ × ℝ) :
    fdSecondX₁ Δx₁ (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      partialX11 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x := by
  rw [fdSecondX₁_eq, partialX11_monomial]
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> field_simp <;> ring

/-- Exactness of `fdSecondX₂` on monomials `x₁ ^ a * x₂ ^ b` for all `a : ℕ` and `b ≤ 3`. -/
theorem fdSecondX₂_monomial_eq (a : ℕ) {b : ℕ} (hb : b ≤ 3) {Δx₂ : ℝ} (hΔ₂ : Δx₂ ≠ 0)
    (x : ℝ × ℝ) :
    fdSecondX₂ Δx₂ (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      partialX22 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x := by
  rw [fdSecondX₂_eq, partialX22_monomial]
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb' with rfl | rfl | rfl | rfl <;> field_simp <;> ring

/-- Exactness of `fdMixedX₁₂` on monomials `x₁ ^ a * x₂ ^ b` whenever `a + b ≤ 3`. -/
theorem fdMixedX₁₂_monomial_eq {a b : ℕ} (hab : a + b ≤ 3) {Δx₁ Δx₂ : ℝ}
    (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) (x : ℝ × ℝ) :
    fdMixedX₁₂ Δx₁ Δx₂ (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      partialX12 (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x := by
  rw [fdMixedX₁₂_eq, partialX12_monomial]
  have hcases : a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
  rcases hcases with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring

/-- Exactness of `anisoDiffusionDiscreteOp` on monomials `x₁ ^ a * x₂ ^ b` with `a + b ≤ 3`. -/
theorem anisoDiffusionDiscreteOp_monomial_eq (D₁₁ D₁₂ D₂₂ : ℝ) {a b : ℕ} (hab : a + b ≤ 3)
    {Δx₁ Δx₂ : ℝ} (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x =
      anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ (fun y : ℝ × ℝ ↦ y.1 ^ a * y.2 ^ b) x := by
  rw [anisoDiffusionDiscreteOp_def, anisoDiffusionPDEOp_def,
    fdSecondX₁_monomial_eq (by omega) b hΔ₁ x, fdMixedX₁₂_monomial_eq hab hΔ₁ hΔ₂ x,
    fdSecondX₂_monomial_eq a (by omega) hΔ₂ x]

private lemma anisoDiffusionPDEOp_add (D₁₁ D₁₂ D₂₂ : ℝ) {T₁ T₂ : ℝ × ℝ → ℝ}
    (hT₁ : ContDiff ℝ 2 T₁) (hT₂ : ContDiff ℝ 2 T₂) (x : ℝ × ℝ) :
    anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ (fun y ↦ T₁ y + T₂ y) x =
      anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T₁ x + anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T₂ x := by
  have hadd : iteratedFDeriv ℝ 2 (fun y ↦ T₁ y + T₂ y) x =
      iteratedFDeriv ℝ 2 T₁ x + iteratedFDeriv ℝ 2 T₂ x := by
    rw [show (fun y ↦ T₁ y + T₂ y) = T₁ + T₂ from rfl, iteratedFDeriv_add hT₁ hT₂]; rfl
  simp only [anisoDiffusionPDEOp_def, partialX11_eq_fderiv (hT₁.add hT₂),
    partialX11_eq_fderiv hT₁, partialX11_eq_fderiv hT₂, partialX22_eq_fderiv (hT₁.add hT₂),
    partialX22_eq_fderiv hT₁, partialX22_eq_fderiv hT₂, partialX12_eq_fderiv (hT₁.add hT₂),
    partialX12_eq_fderiv hT₁, partialX12_eq_fderiv hT₂, hadd, add_apply]
  ring

private lemma anisoDiffusionPDEOp_smul (D₁₁ D₁₂ D₂₂ c : ℝ) {T : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ 2 T) (x : ℝ × ℝ) :
    anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ (fun y ↦ c * T y) x =
      c * anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T x := by
  have hcT : ContDiff ℝ 2 fun y ↦ c * T y := contDiff_const.mul hT
  have hsm : iteratedFDeriv ℝ 2 (fun y ↦ c * T y) x = c • iteratedFDeriv ℝ 2 T x := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := c) hT.contDiffAt
  simp only [anisoDiffusionPDEOp_def, partialX11_eq_fderiv hcT, partialX11_eq_fderiv hT,
    partialX22_eq_fderiv hcT, partialX22_eq_fderiv hT, partialX12_eq_fderiv hcT,
    partialX12_eq_fderiv hT, hsm, smul_apply, smul_eq_mul]
  ring

/-- Full degree `≤ 3` polynomial exactness: `anisoDiffusionDiscreteOp` equals
`anisoDiffusionPDEOp` on any finite linear combination of monomials `x₁ ^ a * x₂ ^ b` with
`a + b ≤ 3` whenever `Δx₁ ≠ 0` and `Δx₂ ≠ 0`. -/
theorem anisoDiffusionDiscreteOp_poly_eq (D₁₁ D₁₂ D₂₂ : ℝ) {s : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, p.1 + p.2 ≤ 3) (c : ℕ × ℕ → ℝ) {Δx₁ Δx₂ : ℝ}
    (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) (x : ℝ × ℝ) :
    anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂
        (fun y : ℝ × ℝ ↦ ∑ p ∈ s, c p * (y.1 ^ p.1 * y.2 ^ p.2)) x =
      anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂
        (fun y : ℝ × ℝ ↦ ∑ p ∈ s, c p * (y.1 ^ p.1 * y.2 ^ p.2)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [anisoDiffusionDiscreteOp_def, fdSecondX₁_eq, fdSecondX₂_eq, fdMixedX₁₂_eq,
      anisoDiffusionPDEOp_def, partialX11_def, partialX22_def, partialX12_def, partialX1_def,
      partialX2_def]
  | @insert p s hps ih =>
    have hp_le : p.1 + p.2 ≤ 3 := hs p (Finset.mem_insert_self p s)
    have hs_le : ∀ q ∈ s, q.1 + q.2 ≤ 3 := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcd_p : ContDiff ℝ 2 fun y : ℝ × ℝ ↦ c p * (y.1 ^ p.1 * y.2 ^ p.2) :=
      contDiff_const.mul ((contDiff_fst.pow p.1).mul (contDiff_snd.pow p.2))
    have hcd_s : ContDiff ℝ 2 fun y : ℝ × ℝ ↦ ∑ q ∈ s, c q * (y.1 ^ q.1 * y.2 ^ q.2) :=
      ContDiff.sum fun q _ ↦ contDiff_const.mul ((contDiff_fst.pow q.1).mul (contDiff_snd.pow q.2))
    simp_rw [Finset.sum_insert hps]
    rw [anisoDiffusionDiscreteOp_add, anisoDiffusionDiscreteOp_smul, ih hs_le,
      anisoDiffusionPDEOp_add D₁₁ D₁₂ D₂₂ hcd_p hcd_s,
      anisoDiffusionPDEOp_smul D₁₁ D₁₂ D₂₂ (c p)
        ((contDiff_fst.pow p.1).mul (contDiff_snd.pow p.2)),
      anisoDiffusionDiscreteOp_monomial_eq D₁₁ D₁₂ D₂₂ hp_le hΔ₁ hΔ₂ x]

/-- Sharpness witness for degree `≤ 3`: on `x₁ ^ 4` and `x₁ ^ 3 * x₂` at the origin, the
discretization errors are `2 * Δx₁ ^ 2` and `Δx₁ ^ 2`. -/
theorem fd_degree_four_error_witness {Δx₁ Δx₂ : ℝ} (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) :
    fdSecondX₁ Δx₁ (fun y : ℝ × ℝ ↦ y.1 ^ 4 * y.2 ^ 0) (0, 0) -
        partialX11 (fun y : ℝ × ℝ ↦ y.1 ^ 4 * y.2 ^ 0) (0, 0) = 2 * Δx₁ ^ 2 ∧
      fdMixedX₁₂ Δx₁ Δx₂ (fun y : ℝ × ℝ ↦ y.1 ^ 3 * y.2 ^ 1) (0, 0) -
        partialX12 (fun y : ℝ × ℝ ↦ y.1 ^ 3 * y.2 ^ 1) (0, 0) = Δx₁ ^ 2 := by
  rw [fdSecondX₁_eq, partialX11_monomial, fdMixedX₁₂_eq, partialX12_monomial]
  constructor <;> field_simp <;> ring
end PolynomialExactness

section TruncationError
private lemma mem_uIcc_symm_of_zero {r δ : ℝ} (hr : r ∈ Set.uIcc 0 δ) : r ∈ Set.uIcc (-δ) δ := by
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, h2⟩)
  · exact Set.mem_uIcc.mpr (Or.inr ⟨h1, by linarith⟩)

private lemma mem_uIcc_symm_of_neg_zero {r δ : ℝ} (hr : r ∈ Set.uIcc 0 (-δ)) :
    r ∈ Set.uIcc (-δ) δ := by
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, h2⟩)
  · exact Set.mem_uIcc.mpr (Or.inl ⟨h1, by linarith⟩)

private lemma abs_uIcc_le_abs {r δ : ℝ} (hr : r ∈ Set.uIcc (-δ) δ) : |r| ≤ |δ| := by
  have h1 : -|δ| ≤ -δ := neg_le_neg (le_abs_self δ)
  have h2 : -|δ| ≤ δ := neg_abs_le δ
  have h3 : δ ≤ |δ| := le_abs_self δ
  have h4 : -δ ≤ |δ| := neg_le_abs δ
  rcases Set.mem_uIcc.mp hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma taylor_remainder_lagrange_zero {g : ℝ → ℝ} {δ : ℝ} {n : ℕ} (hδ : δ ≠ 0)
    (hg : ContDiff ℝ (n + 1) g) :
    ∃ ξ ∈ Set.uIoo 0 δ,
      g δ - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * δ ^ k * iteratedDeriv k g 0 =
        iteratedDeriv (n + 1) g ξ * δ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hδ.symm hg.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  rw [taylor_within_apply] at hrem
  have hu := uniqueDiffOn_uIcc hδ.symm
  have hsum : ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (δ - 0) ^ k) • iteratedDerivWithin k g (Set.uIcc 0 δ) 0 =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * δ ^ k * iteratedDeriv k g 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [sub_zero, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu
      ((hg.of_le (by exact_mod_cast hk_le)).contDiffAt) Set.left_mem_uIcc]
  rw [hsum] at hrem
  simpa [sub_zero] using hrem

private lemma taylor_order_two_symm_error {g : ℝ → ℝ} {δ M : ℝ} (hδ : δ ≠ 0) (hg : ContDiff ℝ 3 g)
    (hbd : ∀ r ∈ Set.uIcc (-δ) δ, |iteratedDeriv 3 g r| ≤ M) :
    |(g δ - g (-δ)) / (2 * δ) - deriv g 0| ≤ (M / 6) * δ ^ 2 := by
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_remainder_lagrange_zero (n := 2) hδ hg
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_remainder_lagrange_zero (n := 2) (neg_ne_zero.mpr hδ) hg
  have hsum : ∀ x : ℝ, ∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ * x ^ k * iteratedDeriv k g 0 =
      g 0 + deriv g 0 * x + iteratedDeriv 2 g 0 * x ^ 2 / 2 := fun x ↦ by
    simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one]; ring
  rw [hsum] at hrem₁ hrem₂
  have hdiff : g δ - g (-δ) - 2 * δ * deriv g 0 =
      iteratedDeriv 3 g ξ₁ * δ ^ 3 / 6 - iteratedDeriv 3 g ξ₂ * (-δ) ^ 3 / 6 := by
    have h1 := hrem₁; have h2 := hrem₂
    norm_num [Nat.factorial] at h1 h2; linarith [show (-δ) ^ 2 = δ ^ 2 by ring]
  have hB1 : |iteratedDeriv 3 g ξ₁ * δ ^ 3 / 6| ≤ M * |δ| ^ 3 / 6 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    gcongr; exact hbd ξ₁ (mem_uIcc_symm_of_zero (Set.uIoo_subset_uIcc_self hξ₁))
  have hB2 : |iteratedDeriv 3 g ξ₂ * (-δ) ^ 3 / 6| ≤ M * |δ| ^ 3 / 6 := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    gcongr; exact hbd ξ₂ (mem_uIcc_symm_of_neg_zero (Set.uIoo_subset_uIcc_self hξ₂))
  have hq : |(g δ - g (-δ)) / (2 * δ) - deriv g 0| =
      |g δ - g (-δ) - 2 * δ * deriv g 0| / (2 * |δ|) := by
    rw [div_sub' (mul_ne_zero two_ne_zero hδ), abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hq, div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hδ)), hdiff]
  exact (abs_sub _ _).trans ((add_le_add hB1 hB2).trans_eq
    (by rw [show |δ| ^ 3 = |δ| ^ 2 * |δ| by ring, sq_abs]; ring))

private lemma taylor_order_three_secondDiff_error {g : ℝ → ℝ} {δ M : ℝ}
    (hδ : δ ≠ 0) (hg : ContDiff ℝ 4 g)
    (hbd : ∀ r ∈ Set.uIcc (-δ) δ, |iteratedDeriv 4 g r| ≤ M) :
    |(g δ - 2 * g 0 + g (-δ)) / δ ^ 2 - iteratedDeriv 2 g 0| ≤ (M / 12) * δ ^ 2 := by
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_remainder_lagrange_zero (n := 3) hδ hg
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_remainder_lagrange_zero (n := 3) (neg_ne_zero.mpr hδ) hg
  have hsum : ∀ x : ℝ, ∑ k ∈ Finset.range 4, (k.factorial : ℝ)⁻¹ * x ^ k * iteratedDeriv k g 0 =
      g 0 + deriv g 0 * x + iteratedDeriv 2 g 0 * x ^ 2 / 2 +
        iteratedDeriv 3 g 0 * x ^ 3 / 6 := fun x ↦ by
    simp [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one]; ring
  rw [hsum] at hrem₁ hrem₂
  have hdiff : g δ - 2 * g 0 + g (-δ) - δ ^ 2 * iteratedDeriv 2 g 0 =
      iteratedDeriv 4 g ξ₁ * δ ^ 4 / 24 + iteratedDeriv 4 g ξ₂ * (-δ) ^ 4 / 24 := by
    have h1 := hrem₁; have h2 := hrem₂
    norm_num [Nat.factorial] at h1 h2
    linarith [show (-δ) ^ 2 = δ ^ 2 by ring, show (-δ) ^ 3 = -(δ ^ 3) by ring]
  have h4 : |δ| ^ 4 = δ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hB1 : |iteratedDeriv 4 g ξ₁ * δ ^ 4 / 24| ≤ M * δ ^ 4 / 24 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24), h4]
    gcongr; exact hbd ξ₁ (mem_uIcc_symm_of_zero (Set.uIoo_subset_uIcc_self hξ₁))
  have hB2 : |iteratedDeriv 4 g ξ₂ * (-δ) ^ 4 / 24| ≤ M * δ ^ 4 / 24 := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 24), h4]
    gcongr; exact hbd ξ₂ (mem_uIcc_symm_of_neg_zero (Set.uIoo_subset_uIcc_self hξ₂))
  have hq : |(g δ - 2 * g 0 + g (-δ)) / δ ^ 2 - iteratedDeriv 2 g 0| =
      |g δ - 2 * g 0 + g (-δ) - δ ^ 2 * iteratedDeriv 2 g 0| / δ ^ 2 := by
    rw [div_sub' (pow_ne_zero 2 hδ), abs_div, abs_of_pos (sq_pos_of_ne_zero hδ)]
  rw [hq, div_le_iff₀ (sq_pos_of_ne_zero hδ), hdiff]
  exact (abs_add_le _ _).trans ((add_le_add hB1 hB2).trans_eq (by ring))

private lemma abs_iteratedFDeriv_four_unit_le {T : ℝ × ℝ → ℝ} {y : ℝ × ℝ} {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 4 T y‖ ≤ M) (v : Fin 4 → ℝ × ℝ) (hv : ∀ i, ‖v i‖ = 1) :
    |iteratedFDeriv ℝ 4 T y v| ≤ M := by
  have h := (iteratedFDeriv ℝ 4 T y).le_opNorm v
  rw [Real.norm_eq_abs, Finset.prod_eq_one (fun i _ ↦ hv i), mul_one] at h
  exact h.trans hM

private lemma norm_prod_e1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]

private lemma norm_prod_e2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]

/-- Quantitative second-order truncation error for `fdSecondX₁` on `ContDiff ℝ 4` functions. -/
theorem abs_fdSecondX₁_sub_partialX11_le {Δx₁ M : ℝ} {T : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hΔ₁ : Δx₁ ≠ 0) (hT : ContDiff ℝ 4 T)
    (hbd : ∀ y, |y.1 - x.1| ≤ |Δx₁| → y.2 = x.2 → ‖iteratedFDeriv ℝ 4 T y‖ ≤ M) :
    |fdSecondX₁ Δx₁ T x - partialX11 T x| ≤ (M / 12) * Δx₁ ^ 2 := by
  rcases x with ⟨x₁, x₂⟩
  let g : ℝ → ℝ := fun r ↦ T ((x₁, x₂) + r • ((1 : ℝ), (0 : ℝ)))
  have hg2 : iteratedDeriv 2 g 0 = partialX11 T (x₁, x₂) := by
    rw [partialX11_eq_fderiv (hT.of_le (by norm_num)),
      iteratedDeriv_line_eq_iteratedFDeriv hT (by norm_num) (x₁, x₂) (1, 0) 0, zero_smul, add_zero]
  have hg4 : ∀ r ∈ Set.uIcc (-Δx₁) Δx₁, |iteratedDeriv 4 g r| ≤ M := fun r hr ↦ by
    rw [iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (1, 0) r]
    refine abs_iteratedFDeriv_four_unit_le (hbd _ ?_ (by simp)) _ (fun _ ↦ norm_prod_e1)
    simpa [Prod.smul_mk, smul_eq_mul] using abs_uIcc_le_abs hr
  have h := taylor_order_three_secondDiff_error hΔ₁ (contDiff_slice_line hT (x₁, x₂) (1, 0)) hg4
  rw [← hg2]
  simpa [g, fdSecondX₁_eq, Prod.smul_mk, smul_eq_mul, ← sub_eq_add_neg] using h

/-- Quantitative second-order truncation error for `fdSecondX₂` on `ContDiff ℝ 4` functions. -/
theorem abs_fdSecondX₂_sub_partialX22_le {Δx₂ M : ℝ} {T : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hΔ₂ : Δx₂ ≠ 0) (hT : ContDiff ℝ 4 T)
    (hbd : ∀ y, y.1 = x.1 → |y.2 - x.2| ≤ |Δx₂| → ‖iteratedFDeriv ℝ 4 T y‖ ≤ M) :
    |fdSecondX₂ Δx₂ T x - partialX22 T x| ≤ (M / 12) * Δx₂ ^ 2 := by
  rcases x with ⟨x₁, x₂⟩
  let g : ℝ → ℝ := fun r ↦ T ((x₁, x₂) + r • ((0 : ℝ), (1 : ℝ)))
  have hg2 : iteratedDeriv 2 g 0 = partialX22 T (x₁, x₂) := by
    rw [partialX22_eq_fderiv (hT.of_le (by norm_num)),
      iteratedDeriv_line_eq_iteratedFDeriv hT (by norm_num) (x₁, x₂) (0, 1) 0, zero_smul, add_zero]
  have hg4 : ∀ r ∈ Set.uIcc (-Δx₂) Δx₂, |iteratedDeriv 4 g r| ≤ M := fun r hr ↦ by
    rw [iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl (x₁, x₂) (0, 1) r]
    refine abs_iteratedFDeriv_four_unit_le (hbd _ (by simp) ?_) _ (fun _ ↦ norm_prod_e2)
    simpa [Prod.smul_mk, smul_eq_mul] using abs_uIcc_le_abs hr
  have h := taylor_order_three_secondDiff_error hΔ₂ (contDiff_slice_line hT (x₁, x₂) (0, 1)) hg4
  rw [← hg2]
  simpa [g, fdSecondX₂_eq, Prod.smul_mk, smul_eq_mul, ← sub_eq_add_neg] using h

private lemma hasDerivAt_slice_x1_zero {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 1 T) (z : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ ↦ T (z + r • ((1 : ℝ), (0 : ℝ)))) (partialX1 T z) 0 := by
  have heq : deriv (fun r : ℝ ↦ T (z + r • ((1 : ℝ), (0 : ℝ)))) 0 = partialX1 T z := by
    rw [← iteratedDeriv_one, iteratedDeriv_line_eq_iteratedFDeriv hT le_rfl z (1, 0) 0,
      zero_smul, add_zero, partialX1_eq_fderiv hT]
    congr 1; funext i; fin_cases i; rfl
  rw [← heq]
  exact ((contDiff_slice_line hT z (1, 0)).differentiable (by simp) 0).hasDerivAt

private lemma norm_fin4_e2_e1 :
    ∀ i : Fin 4, ‖(![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ)),
      ((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))] : Fin 4 → ℝ × ℝ) i‖ = 1 := fun i ↦ by
  fin_cases i <;> simp [Prod.norm_def]

private lemma deriv3_mixed_x2_diff_bound {T : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {Δx₁ Δx₂ M : ℝ}
    (hΔ₂ : Δx₂ ≠ 0) (hT : ContDiff ℝ 4 T)
    (hbd : ∀ y, |y.1 - x.1| ≤ |Δx₁| → |y.2 - x.2| ≤ |Δx₂| → ‖iteratedFDeriv ℝ 4 T y‖ ≤ M)
    {r : ℝ} (hr : r ∈ Set.uIcc (-Δx₁) Δx₁) :
    |(iteratedFDeriv ℝ 3 T (x + r • ((1 : ℝ), (0 : ℝ)) + Δx₂ • ((0 : ℝ), (1 : ℝ)))
        (fun _ ↦ ((1 : ℝ), (0 : ℝ))) -
      iteratedFDeriv ℝ 3 T (x + r • ((1 : ℝ), (0 : ℝ)) - Δx₂ • ((0 : ℝ), (1 : ℝ)))
        (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) / (2 * Δx₂)| ≤ M := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let η : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 3 T (x + r • e₁ + s • e₂) (fun _ ↦ e₁)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (-|Δx₂|) |Δx₂|) (x := -|Δx₂|) (y := |Δx₂|) (C := M)
    (fun s _ ↦ (hasDerivAt_iteratedFDeriv_line_prod (m := 3) hT (x + r • e₁) e₂
      (fun _ ↦ e₁) s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      refine abs_iteratedFDeriv_four_unit_le (hbd _ ?_ ?_) _
        (Fin.cases norm_prod_e2 fun _ ↦ norm_prod_e1)
      · simpa [e₁, e₂, Prod.smul_mk, smul_eq_mul] using abs_uIcc_le_abs hr
      · simpa [e₁, e₂, Prod.smul_mk, smul_eq_mul] using abs_le.mpr hs)
    (convex_Icc _ _) ⟨le_rfl, _root_.neg_le_self (abs_nonneg Δx₂)⟩
    ⟨_root_.neg_le_self (abs_nonneg Δx₂), le_rfl⟩
  have hnorm : ‖|Δx₂| - -|Δx₂|‖ = 2 * |Δx₂| := by
    rw [Real.norm_eq_abs, show |Δx₂| - -|Δx₂| = 2 * |Δx₂| by ring, abs_of_nonneg (by positivity)]
  rw [hnorm] at hmvt
  change |η |Δx₂| - η (-|Δx₂|)| ≤ M * (2 * |Δx₂|) at hmvt
  have hη_diff : |η Δx₂ - η (-Δx₂)| = |η |Δx₂| - η (-|Δx₂|)| := by
    rcases lt_or_gt_of_ne hΔ₂ with h | h
    · simp only [abs_of_neg h, neg_neg, abs_sub_comm]
    · rw [abs_of_pos h]
  have hη_bd : |η Δx₂ - η (-Δx₂)| ≤ M * (2 * |Δx₂|) := by rw [hη_diff]; exact hmvt
  have hrew : (iteratedFDeriv ℝ 3 T (x + r • e₁ + Δx₂ • e₂) (fun _ ↦ e₁) -
      iteratedFDeriv ℝ 3 T (x + r • e₁ - Δx₂ • e₂) (fun _ ↦ e₁)) / (2 * Δx₂) =
      (η Δx₂ - η (-Δx₂)) / (2 * Δx₂) := by simp only [η, neg_smul, ← sub_eq_add_neg]
  rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hΔ₂))]
  exact hη_bd

/-- Quantitative second-order truncation error for `fdMixedX₁₂` on `ContDiff ℝ 4` functions. -/
theorem abs_fdMixedX₁₂_sub_partialX12_le {Δx₁ Δx₂ M : ℝ} {T : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) (hT : ContDiff ℝ 4 T)
    (hbd : ∀ y, |y.1 - x.1| ≤ |Δx₁| → |y.2 - x.2| ≤ |Δx₂| → ‖iteratedFDeriv ℝ 4 T y‖ ≤ M) :
    |fdMixedX₁₂ Δx₁ Δx₂ T x - partialX12 T x| ≤ (M / 6) * (Δx₁ ^ 2 + Δx₂ ^ 2) := by
  rcases x with ⟨x₁, x₂⟩
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let D₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
    fun u y ↦ (u (y.1, y.2 + Δx₂) - u (y.1, y.2 - Δx₂)) / (2 * Δx₂)
  let φ : ℝ → ℝ :=
    fun r ↦ (T (((x₁, x₂) + Δx₂ • e₂) + r • e₁) - T (((x₁, x₂) - Δx₂ • e₂) + r • e₁)) / (2 * Δx₂)
  have hφ_cd : ContDiff ℝ 3 φ :=
    ((contDiff_slice_line (hT.of_le (by norm_num)) _ e₁).sub
      (contDiff_slice_line (hT.of_le (by norm_num)) _ e₁)).div_const (2 * Δx₂)
  have hφ_deriv : deriv φ 0 = D₂ (partialX1 T) (x₁, x₂) := by
    have hd := (((hasDerivAt_slice_x1_zero (hT.of_le (by norm_num))
      ((x₁, x₂) + Δx₂ • e₂)).fun_sub (hasDerivAt_slice_x1_zero (hT.of_le (by norm_num))
      ((x₁, x₂) - Δx₂ • e₂))).div_const (2 * Δx₂)).deriv
    simpa [φ, D₂, e₁, e₂, Prod.smul_mk, smul_eq_mul] using hd
  have hφ_deriv3 : ∀ r ∈ Set.uIcc (-Δx₁) Δx₁, |iteratedDeriv 3 φ r| ≤ M := fun r hr ↦ by
    have h1 : ContDiff ℝ 3 fun s ↦ T (((x₁, x₂) + Δx₂ • e₂) + s • e₁) :=
      contDiff_slice_line (hT.of_le (by norm_num)) _ e₁
    have h2 : ContDiff ℝ 3 fun s ↦ T (((x₁, x₂) - Δx₂ • e₂) + s • e₁) :=
      contDiff_slice_line (hT.of_le (by norm_num)) _ e₁
    dsimp only [φ]
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub h1.contDiffAt h2.contDiffAt,
      iteratedDeriv_line_eq_iteratedFDeriv hT (by norm_num) _ e₁ r,
      iteratedDeriv_line_eq_iteratedFDeriv hT (by norm_num) _ e₁ r,
      add_right_comm, sub_add_eq_add_sub]
    exact deriv3_mixed_x2_diff_bound hΔ₂ hT hbd hr
  have hterm1 : |(φ Δx₁ - φ (-Δx₁)) / (2 * Δx₁) - D₂ (partialX1 T) (x₁, x₂)| ≤
      (M / 6) * Δx₁ ^ 2 := by
    rw [← hφ_deriv]; exact taylor_order_two_symm_error hΔ₁ hφ_cd hφ_deriv3
  let ψ : ℝ → ℝ := fun s ↦ partialX1 T ((x₁, x₂) + s • e₂)
  have hψ_cd : ContDiff ℝ 3 ψ :=
    (partialX1_contDiff hT).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hψ_deriv : deriv ψ 0 = partialX12 T (x₁, x₂) := by
    have h := congrFun (iteratedDeriv_comp_const_add 1 (fun s ↦ partialX1 T (x₁, s)) x₂) 0
    have hfn : (fun z : ℝ ↦ partialX1 T (x₁, x₂ + z)) = ψ := by
      ext z; simp [ψ, e₂, Prod.smul_mk, smul_eq_mul]
    rw [add_zero, hfn, iteratedDeriv_one, iteratedDeriv_one] at h
    rw [partialX12_eq_partialX2_partialX1 (hT.of_le (by norm_num)), partialX2_def, ← h]
  have hψ_deriv3 : ∀ s ∈ Set.uIcc (-Δx₂) Δx₂, |iteratedDeriv 3 ψ s| ≤ M := fun s hs ↦ by
    have hψ_eq : ψ = fun u ↦ iteratedFDeriv ℝ 1 T ((x₁, x₂) + u • e₂) ![e₁] :=
      funext fun u ↦ partialX1_eq_fderiv (hT.of_le (by norm_num)) _
    have hd1 : iteratedDeriv 1 ψ =
        fun u ↦ iteratedFDeriv ℝ 2 T ((x₁, x₂) + u • e₂) ![e₂, e₁] := funext fun u ↦ by
      rw [iteratedDeriv_one, hψ_eq,
        (hasDerivAt_iteratedFDeriv_line_prod (m := 1) (hT.of_le (by norm_num)) _ e₂ _ u).deriv]
      rfl
    have hd2 : iteratedDeriv 2 ψ =
        fun u ↦ iteratedFDeriv ℝ 3 T ((x₁, x₂) + u • e₂) ![e₂, e₂, e₁] := funext fun u ↦ by
      rw [iteratedDeriv_succ, hd1,
        (hasDerivAt_iteratedFDeriv_line_prod (m := 2) (hT.of_le (by norm_num)) _ e₂ _ u).deriv]
      rfl
    rw [iteratedDeriv_succ, hd2,
      (hasDerivAt_iteratedFDeriv_line_prod (m := 3) hT (x₁, x₂) e₂ _ s).deriv]
    refine abs_iteratedFDeriv_four_unit_le (hbd _ (by simp [e₂]) ?_) _ norm_fin4_e2_e1
    simpa [e₂, Prod.smul_mk, smul_eq_mul] using abs_uIcc_le_abs hs
  have hterm2 : |D₂ (partialX1 T) (x₁, x₂) - partialX12 T (x₁, x₂)| ≤ (M / 6) * Δx₂ ^ 2 := by
    have h := taylor_order_two_symm_error hΔ₂ hψ_cd hψ_deriv3
    rw [← hψ_deriv]
    simpa [ψ, D₂, e₂, Prod.smul_mk, smul_eq_mul, ← sub_eq_add_neg] using h
  have hsplit : fdMixedX₁₂ Δx₁ Δx₂ T (x₁, x₂) - partialX12 T (x₁, x₂) =
      ((φ Δx₁ - φ (-Δx₁)) / (2 * Δx₁) - D₂ (partialX1 T) (x₁, x₂)) +
        (D₂ (partialX1 T) (x₁, x₂) - partialX12 T (x₁, x₂)) := by
    simp only [fdMixedX₁₂_eq, φ, D₂, e₁, e₂, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, ← sub_eq_add_neg, div_eq_mul_inv, mul_inv]
    ring
  rw [hsplit]
  calc |((φ Δx₁ - φ (-Δx₁)) / (2 * Δx₁) - D₂ (partialX1 T) (x₁, x₂)) +
          (D₂ (partialX1 T) (x₁, x₂) - partialX12 T (x₁, x₂))|
      ≤ |(φ Δx₁ - φ (-Δx₁)) / (2 * Δx₁) - D₂ (partialX1 T) (x₁, x₂)| +
          |D₂ (partialX1 T) (x₁, x₂) - partialX12 T (x₁, x₂)| := abs_add_le _ _
    _ ≤ (M / 6) * Δx₁ ^ 2 + (M / 6) * Δx₂ ^ 2 := add_le_add hterm1 hterm2
    _ = (M / 6) * (Δx₁ ^ 2 + Δx₂ ^ 2) := by ring

/-- Quantitative second-order truncation error for `anisoDiffusionDiscreteOp` on `ContDiff ℝ 4`
functions over unequal steps `Δx₁ ≠ 0`, `Δx₂ ≠ 0`. -/
theorem abs_anisoDiffusionDiscreteOp_sub_pde_le
    {D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ M : ℝ} {T : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hΔ₁ : Δx₁ ≠ 0) (hΔ₂ : Δx₂ ≠ 0) (hT : ContDiff ℝ 4 T)
    (hbd : ∀ y, |y.1 - x.1| ≤ |Δx₁| → |y.2 - x.2| ≤ |Δx₂| → ‖iteratedFDeriv ℝ 4 T y‖ ≤ M) :
    |anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x -
        anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T x| ≤
      (|D₁₁| * (M / 12) + 2 * |D₁₂| * (M / 6) + |D₂₂| * (M / 12)) * (Δx₁ ^ 2 + Δx₂ ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd x (by simp) (by simp))
  have h1 := abs_fdSecondX₁_sub_partialX11_le hΔ₁ hT fun y hy1 hy2 ↦
    hbd y hy1 (by rw [hy2, sub_self, abs_zero]; exact abs_nonneg _)
  have h2 := abs_fdSecondX₂_sub_partialX22_le hΔ₂ hT fun y hy1 hy2 ↦
    hbd y (by rw [hy1, sub_self, abs_zero]; exact abs_nonneg _) hy2
  have h12 := abs_fdMixedX₁₂_sub_partialX12_le hΔ₁ hΔ₂ hT hbd
  have hdecomp : anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ Δx₁ Δx₂ T x -
        anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T x =
      D₁₁ * (fdSecondX₁ Δx₁ T x - partialX11 T x) +
        (2 * D₁₂) * (fdMixedX₁₂ Δx₁ Δx₂ T x - partialX12 T x) +
        D₂₂ * (fdSecondX₂ Δx₂ T x - partialX22 T x) := by
    simp only [anisoDiffusionDiscreteOp_def, anisoDiffusionPDEOp_def]; ring
  have hm12 : 0 ≤ M / 12 := div_nonneg hM (by norm_num)
  rw [hdecomp]
  calc |D₁₁ * (fdSecondX₁ Δx₁ T x - partialX11 T x) +
          (2 * D₁₂) * (fdMixedX₁₂ Δx₁ Δx₂ T x - partialX12 T x) +
          D₂₂ * (fdSecondX₂ Δx₂ T x - partialX22 T x)|
      ≤ (|D₁₁ * (fdSecondX₁ Δx₁ T x - partialX11 T x)| +
            |(2 * D₁₂) * (fdMixedX₁₂ Δx₁ Δx₂ T x - partialX12 T x)|) +
          |D₂₂ * (fdSecondX₂ Δx₂ T x - partialX22 T x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |D₁₁| * |fdSecondX₁ Δx₁ T x - partialX11 T x| +
          (2 * |D₁₂|) * |fdMixedX₁₂ Δx₁ Δx₂ T x - partialX12 T x| +
          |D₂₂| * |fdSecondX₂ Δx₂ T x - partialX22 T x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |D₁₁| * ((M / 12) * (Δx₁ ^ 2 + Δx₂ ^ 2)) +
          (2 * |D₁₂|) * ((M / 6) * (Δx₁ ^ 2 + Δx₂ ^ 2)) +
          |D₂₂| * ((M / 12) * (Δx₁ ^ 2 + Δx₂ ^ 2)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hm12))
            (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h12 (by positivity)))
          (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hm12))
            (abs_nonneg _))
    _ = (|D₁₁| * (M / 12) + 2 * |D₁₂| * (M / 6) + |D₂₂| * (M / 12)) * (Δx₁ ^ 2 + Δx₂ ^ 2) := by
        ring

private lemma exists_local_bound_iteratedFDeriv_four {T : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ 4 T) (x : ℝ × ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall x 1, ‖iteratedFDeriv ℝ 4 T y‖ ≤ M := by
  have hcont : Continuous fun y : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ 4 T y‖ :=
    (hT.continuous_iteratedFDeriv le_rfl).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨M₀, fun y hy ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₀ y hy⟩

private lemma mem_nhdsWithin_ne_zero_Ioo : Set.Ioo (-1 : ℝ) 1 ∩ {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ) :=
  Filter.inter_mem
    (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
    self_mem_nhdsWithin

private lemma mem_closedBall_of_box {x y : ℝ × ℝ} {h₁ h₂ : ℝ}
    (h1 : h₁ ∈ Set.Ioo (-1 : ℝ) 1) (h2 : h₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hy1 : |y.1 - x.1| ≤ |h₁|) (hy2 : |y.2 - x.2| ≤ |h₂|) : y ∈ Metric.closedBall x 1 := by
  rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (hy1.trans (abs_lt.mpr h1).le) (hy2.trans (abs_lt.mpr h2).le)

/-- Second-order asymptotic consistency of `fdSecondX₁` on `ContDiff ℝ 4` functions. -/
theorem fdSecondX₁_sub_partialX11_isBigO {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 4 T) (x : ℝ × ℝ) :
    (fun h : ℝ ↦ fdSecondX₁ h T x - partialX11 T x) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨M, hbdM⟩ := exists_local_bound_iteratedFDeriv_four hT x
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 12, ?_⟩
  filter_upwards [mem_nhdsWithin_ne_zero_Ioo] with h ⟨hIoo, hne⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg h)]
  exact abs_fdSecondX₁_sub_partialX11_le hne hT fun y hy1 hy2 ↦ hbdM y (mem_closedBall_of_box hIoo
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) hy1 (by rw [hy2, sub_self, abs_zero]))

/-- Second-order asymptotic consistency of `fdSecondX₂` on `ContDiff ℝ 4` functions. -/
theorem fdSecondX₂_sub_partialX22_isBigO {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 4 T) (x : ℝ × ℝ) :
    (fun h : ℝ ↦ fdSecondX₂ h T x - partialX22 T x) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨M, hbdM⟩ := exists_local_bound_iteratedFDeriv_four hT x
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 12, ?_⟩
  filter_upwards [mem_nhdsWithin_ne_zero_Ioo] with h ⟨hIoo, hne⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg h)]
  exact abs_fdSecondX₂_sub_partialX22_le hne hT fun y hy1 hy2 ↦ hbdM y (mem_closedBall_of_box
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) hIoo (by rw [hy1, sub_self, abs_zero]) hy2)

/-- Second-order asymptotic consistency of `fdMixedX₁₂` on `ContDiff ℝ 4` functions. -/
theorem fdMixedX₁₂_sub_partialX12_isBigO {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ 4 T) (x : ℝ × ℝ) :
    (fun h : ℝ × ℝ ↦ fdMixedX₁₂ h.1 h.2 T x - partialX12 T x)
      =O[(𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))] (fun h : ℝ × ℝ ↦ h.1 ^ 2 + h.2 ^ 2) := by
  obtain ⟨M, hbdM⟩ := exists_local_bound_iteratedFDeriv_four hT x
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 6, ?_⟩
  filter_upwards [Filter.prod_mem_prod mem_nhdsWithin_ne_zero_Ioo mem_nhdsWithin_ne_zero_Ioo]
    with h ⟨⟨h1_Ioo, h1_ne⟩, ⟨h2_Ioo, h2_ne⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact abs_fdMixedX₁₂_sub_partialX12_le h1_ne h2_ne hT fun y hy1 hy2 ↦
    hbdM y (mem_closedBall_of_box h1_Ioo h2_Ioo hy1 hy2)

/-- Second-order asymptotic consistency of `anisoDiffusionDiscreteOp` on `ContDiff ℝ 4`
functions as `(Δx₁, Δx₂) → (0, 0)` with `Δx₁ ≠ 0`, `Δx₂ ≠ 0`. -/
theorem anisoDiffusionDiscreteOp_sub_pde_isBigO (D₁₁ D₁₂ D₂₂ : ℝ) {T : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ 4 T) (x : ℝ × ℝ) :
    (fun h : ℝ × ℝ ↦
      anisoDiffusionDiscreteOp D₁₁ D₁₂ D₂₂ h.1 h.2 T x -
        anisoDiffusionPDEOp D₁₁ D₁₂ D₂₂ T x)
      =O[(𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))] (fun h : ℝ × ℝ ↦ h.1 ^ 2 + h.2 ^ 2) := by
  obtain ⟨M, hbdM⟩ := exists_local_bound_iteratedFDeriv_four hT x
  rw [Asymptotics.isBigO_iff]
  refine ⟨|D₁₁| * (M / 12) + 2 * |D₁₂| * (M / 6) + |D₂₂| * (M / 12), ?_⟩
  filter_upwards [Filter.prod_mem_prod mem_nhdsWithin_ne_zero_Ioo mem_nhdsWithin_ne_zero_Ioo]
    with h ⟨⟨h1_Ioo, h1_ne⟩, ⟨h2_Ioo, h2_ne⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact abs_anisoDiffusionDiscreteOp_sub_pde_le h1_ne h2_ne hT fun y hy1 hy2 ↦
    hbdM y (mem_closedBall_of_box h1_Ioo h2_Ioo hy1 hy2)
end TruncationError
end Papers.arxiv_2404_00400
