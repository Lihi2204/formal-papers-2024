module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. J. S. Nascimento, "Analytic conjugation
   between planar differential systems and potential systems", arXiv:2404.02036,
   https://arxiv.org/abs/2404.02036v1, DOI: https://doi.org/10.21167/cqdv24e24015. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: F. J. S. Nascimento,
"Analytic conjugation between planar differential systems and potential systems",
arXiv:2404.02036 (v1), https://arxiv.org/abs/2404.02036v1 (DOI: 10.21167/cqdv24e24015).
Original paper copyright (c) 2024 F. J. S. Nascimento, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2404_02036/README.md.
-/

public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Dynamics.PlanarCenter.ReversibleCenter
import PaperLib.Dynamics.PlanarCenter.RotationalNormalForm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse

/-!
# Energy-Parameterized Period Functions and the Inverse Potential Problem

This module formalizes the energy-parameterized period formula for rotational Poincaré normal forms
and the solution of the analytic inverse potential problem via Morse coordinates and Abel inversion.

Given a rotational planar vector field `X_f(ξ, η) = (f(ξ² + η²) η, -f(ξ² + η²) ξ)` with `f`
real-analytic at `0` and `f(0) > 0`, its radial energy primitive `F(z) = (1 / 2) ∫_0^z f(s) ds` is
locally invertible around `0`, and the period of periodic orbits parameterized by energy levels
`H(ξ, η) = F(ξ² + η²) = E` is given near `0` by the real-analytic function
`T(E) = π (F⁻¹)'(E) = π / F'(F⁻¹(E)) = 2π / f(F⁻¹(E))`.

Conversely, for any function `T` real-analytic at `0` with `T(0) > 0`, the odd analytic half-profile
`abelHalfProfile T z = (√2 / (2π)) z ∫_0^1 T((1 - v²) z²) dv` has positive derivative at `0`, so
its local inverse `ψ` defines an even real-analytic potential `V(x) = ψ(x)²` with `V(0) = V'(0) = 0`
and `V''(0) > 0` whose Newtonian potential vector field `Y_V(x, y) = (y, -V'(x))` has a
non-degenerate center at `(0, 0)` with energy-parameterized period function equal to `T(E)`.

## Main declarations

- `Papers.arxiv_2404_02036.exists_analytic_energyPeriod_rotational`: local analytic inversion of
  the radial energy primitive `F` and energy-parameterized period formula
  `T(E) = π (F⁻¹)'(E)` for `rotationalVectorField f`.
- `Papers.arxiv_2404_02036.analyticAt_potentialVectorField`,
  `Papers.arxiv_2404_02036.analyticOnNhd_potentialVectorField`,
  `Papers.arxiv_2404_02036.hasFDerivAt_potentialHamiltonian`,
  `Papers.arxiv_2404_02036.hasDerivAt_potentialHamiltonian_comp`,
  `Papers.arxiv_2404_02036.potentialHamiltonian_comp_eq_of_isPlanarIntegralCurveIn`,
  `Papers.arxiv_2404_02036.planarJacobianDet_potentialVectorField_zero`,
  `Papers.arxiv_2404_02036.isNonDegeneratePlanarCenter_potentialVectorField`: analyticity, energy
  conservation, Jacobian determinant `V''(0)`, and non-degenerate center property for
  `potentialVectorField V`.
- `Papers.arxiv_2404_02036.exists_odd_analyticOnNhd_inv`,
  `Papers.arxiv_2404_02036.exists_morsePotential_centerPeriod`: symmetric local inversion of odd
  analytic profiles, Morse-coordinate diffeomorphism `Ψ_morse`, angular orbit reparametrization,
  minimal period reduction, and Abel integral identity.
- `Papers.arxiv_2404_02036.abelHalfProfile`,
  `Papers.arxiv_2404_02036.analyticAt_abelHalfProfile`,
  `Papers.arxiv_2404_02036.deriv_abelHalfProfile_zero`,
  `Papers.arxiv_2404_02036.exists_abelHalfProfile_period_integral_eq`: analyticity, derivative at
  `0`, and power-series Abel inversion identity for `abelHalfProfile T`.
- `Papers.arxiv_2404_02036.exists_potential_of_analytic_period`,
  `Papers.arxiv_2404_02036.exists_potential_with_rotational_period`: construction of an even
  analytic potential `V` realizing any positive analytic period function `T`, and specialization to
  the rotational energy-period function.

## Source correspondence

Corresponds to F. J. S. Nascimento, *Analytic conjugation between planar differential systems and
potential systems*, `arXiv:2404.02036v1`:

- `\label{lem2}`, `\label{eq11}`:
  `Papers.arxiv_2404_02036.exists_analytic_energyPeriod_rotational`.
- `\label{zeta}`, `\label{eq20}`:
  `Papers.arxiv_2404_02036.analyticOnNhd_potentialVectorField`,
  `Papers.arxiv_2404_02036.potentialHamiltonian_comp_eq_of_isPlanarIntegralCurveIn`,
  `Papers.arxiv_2404_02036.planarJacobianDet_potentialVectorField_zero`,
  `Papers.arxiv_2404_02036.isNonDegeneratePlanarCenter_potentialVectorField`,
  `Papers.arxiv_2404_02036.exists_odd_analyticOnNhd_inv`,
  `Papers.arxiv_2404_02036.exists_morsePotential_centerPeriod`.
- `\label{lem3}`: `Papers.arxiv_2404_02036.abelHalfProfile`,
  `Papers.arxiv_2404_02036.analyticAt_abelHalfProfile`,
  `Papers.arxiv_2404_02036.deriv_abelHalfProfile_zero`,
  `Papers.arxiv_2404_02036.exists_abelHalfProfile_period_integral_eq`,
  `Papers.arxiv_2404_02036.exists_potential_of_analytic_period`,
  `Papers.arxiv_2404_02036.exists_potential_with_rotational_period`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Dynamics Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2404_02036

/-! ### 1. Energy-Parameterized Period Function of Rotational Normal Forms -/

section RotationalEnergyPeriod

/-- If `f : ℝ → ℝ` is real-analytic at `0` with `0 < f 0`, then `F := rotationalEnergyPrimitive f`
admits a local inverse `F_inv` real-analytic on `Ioo (-E₀) E₀` (`E₀ > 0`) with left inverse radius
`r₀ > 0`, the energy-parameterized period function `T(E) := π * deriv F_inv E` is real-analytic on
`Ioo (-E₀) E₀` (and `Ico 0 E₀`) with `T(E) = π / deriv F (F_inv E) = 2π / f(F_inv E)`, and for
every open neighborhood `Ω` of `(0, 0)` the minimal period of `rotationalVectorField f` in `Ω`
satisfies `centerPeriodFun (rotationalVectorField f) Ω q = T (rotationalHamiltonian f q)` on a
punctured neighborhood of `(0, 0)`. -/
theorem exists_analytic_energyPeriod_rotational {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ E₀ > 0, ∃ r₀ > 0, ∃ F_inv : ℝ → ℝ,
      let F := rotationalEnergyPrimitive f
      let H := rotationalHamiltonian f
      let T : ℝ → ℝ := fun E ↦ Real.pi * deriv F_inv E
      AnalyticOnNhd ℝ F_inv (Ioo (-E₀) E₀) ∧ F_inv 0 = 0 ∧
      (∀ E ∈ Ioo (-E₀) E₀, F (F_inv E) = E) ∧
      (∀ z ∈ Ioo (-r₀ ^ 2) (r₀ ^ 2), F_inv (F z) = z) ∧
      AnalyticOnNhd ℝ T (Ioo (-E₀) E₀) ∧ AnalyticOnNhd ℝ T (Ico 0 E₀) ∧
      T 0 = Real.pi / deriv F 0 ∧ T 0 = 2 * Real.pi / f 0 ∧ 0 < T 0 ∧
      (∀ E ∈ Ioo (-E₀) E₀,
        T E = Real.pi / deriv F (F_inv E) ∧ T E = 2 * Real.pi / f (F_inv E)) ∧
      ∀ Ω : Set (ℝ × ℝ), IsOpen Ω → (0, 0) ∈ Ω →
        ∀ᶠ q in 𝓝[≠] (0, 0),
          H q ∈ Ioo 0 E₀ ∧ centerPeriodFun (rotationalVectorField f) Ω q = T (H q) := by
  obtain ⟨F_inv, hFinv_an0, hFinv_0, _, hleft, hright, hderiv⟩ :=
    exists_analyticAt_inv_rotationalEnergyPrimitive hf hf0
  set F := rotationalEnergyPrimitive f
  set H := rotationalHamiltonian f
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp <|
    hleft.and ((eventually_hasDerivAt_rotationalEnergyPrimitive hf).and
      (hf.continuousAt.eventually (Ioi_mem_nhds hf0)))
  set r₀ : ℝ := Real.sqrt (δ₁ / 2)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_sq : r₀ ^ 2 = δ₁ / 2 := Real.sq_sqrt (by positivity)
  have hz_props : ∀ z ∈ Ioo (-r₀ ^ 2) (r₀ ^ 2),
      F_inv (F z) = z ∧ HasDerivAt F ((1 / 2 : ℝ) * f z) z ∧ 0 < f z := fun z hz ↦ by
    refine hball₁ z ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hz.1, hr₀_sq], by linarith [hz.2, hr₀_sq]⟩
  have hFinv_tend : Tendsto F_inv (𝓝 0) (𝓝 0) := by
    simpa [hFinv_0] using hFinv_an0.continuousAt.tendsto
  have h0_r₀ : (0 : ℝ) ∈ Ioo (-r₀ ^ 2) (r₀ ^ 2) :=
    ⟨neg_lt_zero.mpr (sq_pos_of_pos hr₀), sq_pos_of_pos hr₀⟩
  have hFinv_in_z : ∀ᶠ E in 𝓝 0, F_inv E ∈ Ioo (-r₀ ^ 2) (r₀ ^ 2) :=
    hFinv_tend.eventually (isOpen_Ioo.mem_nhds h0_r₀)
  obtain ⟨E₀, hE₀, hballE⟩ := Metric.eventually_nhds_iff_ball.mp <|
    hFinv_an0.eventually_analyticAt.and (hright.and (hderiv.and hFinv_in_z))
  have hIoo_sub_ball : Ioo (-E₀) E₀ ⊆ Metric.ball (0 : ℝ) E₀ := fun E hE ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hE
  have hFinv_an : AnalyticOnNhd ℝ F_inv (Ioo (-E₀) E₀) :=
    fun E hE ↦ (hballE E (hIoo_sub_ball hE)).1
  let T : ℝ → ℝ := fun E ↦ Real.pi * deriv F_inv E
  have hT_an : AnalyticOnNhd ℝ T (Ioo (-E₀) E₀) :=
    fun E hE ↦ analyticAt_const.mul (hFinv_an E hE).deriv
  have hT_eq : ∀ E ∈ Ioo (-E₀) E₀,
      T E = Real.pi / deriv F (F_inv E) ∧ T E = 2 * Real.pi / f (F_inv E) := fun E hE ↦ by
    obtain ⟨_, _, hdE, hFinvE_mem⟩ := hballE E (hIoo_sub_ball hE)
    obtain ⟨_, hFd, hfpos⟩ := hz_props (F_inv E) hFinvE_mem
    have hT2 : T E = 2 * Real.pi / f (F_inv E) := by dsimp [T]; rw [hdE]; field_simp [hfpos.ne']
    exact ⟨by rw [hT2, hFd.deriv]; field_simp [hfpos.ne'], hT2⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-E₀) E₀ := ⟨by linarith, hE₀⟩
  have hT0_F : T 0 = Real.pi / deriv F 0 := by simpa [hFinv_0] using (hT_eq 0 h0_mem).1
  have hT0_f : T 0 = 2 * Real.pi / f 0 := by simpa [hFinv_0] using (hT_eq 0 h0_mem).2
  refine ⟨E₀, hE₀, r₀, hr₀, F_inv, hFinv_an, hFinv_0,
    fun E hE ↦ (hballE E (hIoo_sub_ball hE)).2.1, fun z hz ↦ (hz_props z hz).1,
    hT_an, hT_an.mono fun E hE ↦ ⟨by linarith [hE.1], hE.2⟩,
    hT0_F, hT0_f, by change 0 < T 0; rw [hT0_f]; exact div_pos Real.two_pi_pos hf0,
    hT_eq, fun Ω hΩ h0Ω ↦ ?_⟩
  have hper := centerPeriodFun_rotationalVectorField_eq_deriv_inv
    hf hf0 hΩ h0Ω hFinv_an0 hFinv_0 hright
  have hrad_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hrad_tend : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (𝓝[≠] (0, 0)) (𝓝 0) := by
    simpa using (hrad_cont.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  have hH_tend : Tendsto H (𝓝[≠] (0, 0)) (𝓝 0) := by
    simpa [H, rotationalHamiltonian_apply] using
      (analyticAt_rotationalHamiltonian hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_mono : StrictMonoOn F (Ico 0 (r₀ ^ 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 (r₀ ^ 2))
      (fun z hz ↦ (hz_props z ⟨by linarith [hz.1, h0_r₀.2], hz.2⟩)
        |>.2.1.continuousAt.continuousWithinAt)
      fun z hz ↦ by
        rw [interior_Ico] at hz
        have hz' : z ∈ Ioo (-r₀ ^ 2) (r₀ ^ 2) := ⟨by linarith [hz.1, h0_r₀.2], hz.2⟩
        rw [(hz_props z hz').2.1.deriv]; exact mul_pos (by norm_num) (hz_props z hz').2.2
  filter_upwards [hper, self_mem_nhdsWithin, hrad_tend.eventually (isOpen_Ioo.mem_nhds h0_r₀),
    hH_tend.eventually (isOpen_Ioo.mem_nhds h0_mem)] with q hperq hqne hradq hHq
  have hsq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hqne (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  have hHq_pos : 0 < H q := by
    rw [show H q = F (q.1 ^ 2 + q.2 ^ 2) from rotationalHamiltonian_apply f q,
      ← rotationalEnergyPrimitive_zero f]
    exact hF_mono ⟨le_rfl, h0_r₀.2⟩ ⟨hsq_pos.le, hradq.2⟩ hsq_pos
  exact ⟨⟨hHq_pos, hHq.2⟩, hperq.1⟩

end RotationalEnergyPeriod

/-! ### 2. Potential Centers and Morse-Coordinate Period Formulas -/

section PotentialCenterAndMorse

/-- `potentialVectorField V` is real-analytic at `q` whenever `V` is real-analytic at `q.1`. -/
theorem analyticAt_potentialVectorField {V : ℝ → ℝ} {q : ℝ × ℝ}
    (hV : AnalyticAt ℝ V q.1) : AnalyticAt ℝ (potentialVectorField V) q := by
  rw [show potentialVectorField V = fun r : ℝ × ℝ ↦ (r.2, -deriv V r.1) from
    funext (potentialVectorField_apply V)]
  exact analyticAt_snd.prod ((hV.deriv.comp analyticAt_fst).neg)

/-- `potentialVectorField V` is real-analytic on `I ×ˢ Set.univ` whenever `V` is real-analytic on
`I`. -/
theorem analyticOnNhd_potentialVectorField {V : ℝ → ℝ} {I : Set ℝ}
    (hV : AnalyticOnNhd ℝ V I) : AnalyticOnNhd ℝ (potentialVectorField V) (I ×ˢ Set.univ) :=
  fun q hq ↦ analyticAt_potentialVectorField (hV q.1 hq.1)

/-- Fréchet derivative of `potentialHamiltonian V` at `q` when `V` is differentiable at `q.1`. -/
theorem hasFDerivAt_potentialHamiltonian {V : ℝ → ℝ} {q : ℝ × ℝ}
    (hV : DifferentiableAt ℝ V q.1) :
    HasFDerivAt (potentialHamiltonian V)
      (deriv V q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  rw [show potentialHamiltonian V = fun r : ℝ × ℝ ↦ r.2 ^ 2 / 2 + V r.1 from
    funext (potentialHamiltonian_apply V)]
  have hy : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2 ^ 2 / 2)
      (q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hy1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) q.2 q.2 := by
      convert (hasDerivAt_pow 2 q.2).div_const 2 using 1; ring
    exact hy1.comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hx : HasFDerivAt (fun r : ℝ × ℝ ↦ V r.1)
      (deriv V q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hV.hasDerivAt.comp_hasFDerivAt q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  convert hy.add hx using 1
  apply ContinuousLinearMap.ext; intro v; simp [add_comm]

/-- Instantaneous conservation of `potentialHamiltonian V` along trajectories of
`potentialVectorField V`. -/
theorem hasDerivAt_potentialHamiltonian_comp {V : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V (γ t).1)
    (hγ : HasDerivAt γ (potentialVectorField V (γ t)) t) :
    HasDerivAt (fun s ↦ potentialHamiltonian V (γ s)) 0 t := by
  have hd := (hasFDerivAt_potentialHamiltonian hV).comp_hasDerivAt t hγ
  have hzero : (deriv V (γ t).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (γ t).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (potentialVectorField V (γ t)) = 0 := by
    simp [potentialVectorField_apply, smul_eq_mul]; ring
  rwa [hzero] at hd

/-- Global conservation of `potentialHamiltonian V` along any integral curve of
`potentialVectorField V` in `I ×ˢ Set.univ` when `V` is real-analytic on `I`. -/
theorem potentialHamiltonian_comp_eq_of_isPlanarIntegralCurveIn {V : ℝ → ℝ} {I : Set ℝ}
    {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hV : AnalyticOnNhd ℝ V I)
    (hγ : IsPlanarIntegralCurveIn (potentialVectorField V) (I ×ˢ Set.univ) q γ) (t : ℝ) :
    potentialHamiltonian V (γ t) = potentialHamiltonian V q := by
  have hd : ∀ s, HasDerivAt (fun u ↦ potentialHamiltonian V (γ u)) 0 s := fun s ↦
    hasDerivAt_potentialHamiltonian_comp (hV (γ s).1 (hγ.2.1 s).1).differentiableAt (hγ.2.2 s)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rwa [hγ.1] at hconst

/-- At `(0, 0)`, `iteratedDeriv 2 V 0 = deriv (deriv V) 0` and the Jacobian determinant of
`potentialVectorField V` equals `deriv (deriv V) 0 = iteratedDeriv 2 V 0`. -/
theorem planarJacobianDet_potentialVectorField_zero {V : ℝ → ℝ} (hV : AnalyticAt ℝ V 0) :
    iteratedDeriv 2 V 0 = deriv (deriv V) 0 ∧
      planarJacobianDet (potentialVectorField V) (0, 0) = deriv (deriv V) 0 ∧
      planarJacobianDet (potentialVectorField V) (0, 0) = iteratedDeriv 2 V 0 := by
  have hit : iteratedDeriv 2 V 0 = deriv (deriv V) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hdet : planarJacobianDet (potentialVectorField V) (0, 0) = deriv (deriv V) 0 := by
    rw [planarJacobianDet_eq_partials (analyticAt_potentialVectorField hV).differentiableAt]
    simp only [potentialVectorField_apply, deriv_const, zero_mul, deriv_id'', one_mul, zero_sub]
    have hneg : HasDerivAt (fun x ↦ -deriv V x) (-deriv (deriv V) 0) 0 :=
      hV.deriv.differentiableAt.hasDerivAt.neg
    rw [hneg.deriv, neg_neg]
  exact ⟨hit, hdet, hdet.trans hit.symm⟩

/-- If `I ⊆ ℝ` is open with `0 ∈ I`, `V` is real-analytic on `I`, `V 0 = 0`, `deriv V 0 = 0`, and
`0 < iteratedDeriv 2 V 0`, then `potentialHamiltonian V (0, 0) = 0` and `(0, 0)` is a
non-degenerate planar center of `potentialVectorField V` in `I ×ˢ Set.univ`. -/
theorem isNonDegeneratePlanarCenter_potentialVectorField {V : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (h0I : 0 ∈ I) (hV : AnalyticOnNhd ℝ V I)
    (hV0 : V 0 = 0) (hdV0 : deriv V 0 = 0) (hddV0 : 0 < iteratedDeriv 2 V 0) :
    potentialHamiltonian V (0, 0) = 0 ∧
      IsNonDegeneratePlanarCenter (potentialVectorField V) (I ×ˢ Set.univ) (0, 0) := by
  have hY0 : potentialVectorField V (0, 0) = 0 := by
    rw [potentialVectorField_apply, hdV0, neg_zero]; rfl
  have hdet : 0 < planarJacobianDet (potentialVectorField V) (0, 0) := by
    rw [(planarJacobianDet_potentialVectorField_zero (hV 0 h0I)).2.2]; exact hddV0
  exact ⟨by simp [potentialHamiltonian_apply, hV0],
    isNonDegeneratePlanarCenter_of_analyticOnNhd_isReversibleOn (hI.prod isOpen_univ)
      ⟨h0I, trivial⟩ (analyticOnNhd_potentialVectorField hV) hY0 hdet
      isLinearInvolution_planarFlipY (isReversibleOn_potentialVectorField V _)⟩

private lemma odd_deriv_even_on_Ioo {φ : ℝ → ℝ} {z₀ : ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hφ_odd : ∀ z, φ (-z) = -φ z)
    {z : ℝ} (hz : z ∈ Ioo (-z₀) z₀) : deriv φ (-z) = deriv φ z := by
  have hnz : -z ∈ Ioo (-z₀) z₀ := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h1 : HasDerivAt (fun u ↦ φ (-u)) (-deriv φ (-z)) z := by
    simpa [Function.comp_def, mul_comm] using
      (hφ_an (-z) hnz).differentiableAt.hasDerivAt.scomp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun u ↦ -φ u) (-deriv φ z) z :=
    (hφ_an z hz).differentiableAt.hasDerivAt.neg
  have heq := (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hφ_odd u).symm)).unique h2
  linarith

/-- Symmetric local analytic inversion for an odd function `φ : ℝ → ℝ` real-analytic at `0` with
`0 < deriv φ 0`: there exist radii `z₀ > 0` and `x₀ > 0` and a globally odd function `ψ : ℝ → ℝ`
real-analytic on `Ioo (-x₀) x₀` inverting `φ` between `Ioo (-z₀) z₀` and `Ioo (-x₀) x₀`. -/
theorem exists_odd_analyticOnNhd_inv {φ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 0) (hφ_odd : ∀ z, φ (-z) = -φ z) (hφ' : 0 < deriv φ 0) :
    ∃ z₀ > 0, ∃ x₀ > 0, ∃ ψ : ℝ → ℝ,
      AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀) ∧ (∀ z ∈ Ioo (-z₀) z₀, 0 < deriv φ z) ∧
      Function.Odd ψ ∧ AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀) ∧ ψ 0 = 0 ∧
      deriv ψ 0 = (deriv φ 0)⁻¹ ∧ 0 < deriv ψ 0 ∧
      (∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ ψ (φ z) = z) ∧
      (∀ x ∈ Ioo (-x₀) x₀,
        ψ x ∈ Ioo (-z₀) z₀ ∧ φ (ψ x) = x ∧ deriv ψ x = (deriv φ (ψ x))⁻¹) := by
  have hφ0 : φ 0 = 0 := by have h := hφ_odd 0; simp only [neg_zero] at h; linarith
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ 0) hφ'.ne')
  have hL : fderiv ℝ φ 0 = (L : ℝ →L[ℝ] ℝ) := by
    rw [hφ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]; ext; simp [L, smul_eq_mul]
  obtain ⟨Θ, hΘ, h0_src, _, _, hΘ_symm_an⟩ :=
    hφ.exists_openPartialHomeomorph hL Filter.univ_mem
  have hnhds : Θ.source ∩ ({z | AnalyticAt ℝ φ z} ∩ {z | 0 < deriv φ z}) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (Θ.open_source.mem_nhds h0_src)
      (Filter.inter_mem hφ.eventually_analyticAt
        (hφ.deriv.continuousAt.eventually (Ioi_mem_nhds hφ')))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set z₀ : ℝ := r / 2
  have hz₀ : 0 < z₀ := by positivity
  have hIcc_ball : Icc (-z₀) z₀ ⊆ Metric.ball (0 : ℝ) r := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [z₀] at hz; linarith [hz.1], by dsimp [z₀] at hz; linarith [hz.2]⟩
  have hφ_Icc_an : ∀ z ∈ Icc (-z₀) z₀, AnalyticAt ℝ φ z := fun z hz ↦ (hball (hIcc_ball hz)).2.1
  have hφ_Icc_pos : ∀ z ∈ Icc (-z₀) z₀, 0 < deriv φ z := fun z hz ↦ (hball (hIcc_ball hz)).2.2
  have hφ_mono : StrictMonoOn φ (Icc (-z₀) z₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-z₀) z₀)
      (fun z hz ↦ (hφ_Icc_an z hz).continuousAt.continuousWithinAt)
      fun z hz ↦ hφ_Icc_pos z (interior_subset hz)
  set x₀ : ℝ := φ z₀
  have hx₀ : 0 < x₀ := by
    rw [← hφ0]; exact hφ_mono ⟨by linarith, hz₀.le⟩ ⟨by linarith, le_rfl⟩ hz₀
  have hφ_neg_z₀ : φ (-z₀) = -x₀ := by rw [hφ_odd, neg_inj]
  have hmap_z : ∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ Θ.symm (φ z) = z := fun z hz ↦ by
    have hz_Icc : z ∈ Icc (-z₀) z₀ := Ioo_subset_Icc_self hz
    have hlt1 : -x₀ < φ z := hφ_neg_z₀ ▸ hφ_mono ⟨le_rfl, by linarith⟩ hz_Icc hz.1
    have hlt2 : φ z < x₀ := hφ_mono hz_Icc ⟨by linarith, le_rfl⟩ hz.2
    exact ⟨⟨hlt1, hlt2⟩, by rw [← hΘ]; exact Θ.left_inv (hball (hIcc_ball hz_Icc)).1⟩
  have hΘ_tgt : ∀ x ∈ Ioo (-x₀) x₀,
      x ∈ Θ.target ∧ Θ.symm x ∈ Ioo (-z₀) z₀ ∧ φ (Θ.symm x) = x := fun x hx ↦ by
    have hcont : ContinuousOn φ (Icc (-z₀) z₀) :=
      fun z hz ↦ (hφ_Icc_an z hz).continuousAt.continuousWithinAt
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo (by linarith : -z₀ ≤ z₀) hcont
      (by rwa [hφ_neg_z₀] : x ∈ Ioo (φ (-z₀)) (φ z₀))
    have hinv : Θ.symm (φ z) = z := (hmap_z z hz).2
    exact ⟨hΘ ▸ Θ.map_source (hball (hIcc_ball (Ioo_subset_Icc_self hz))).1,
      by rwa [hinv], by rw [hinv]⟩
  have hΘ_odd : ∀ x ∈ Ioo (-x₀) x₀, Θ.symm (-x) = -Θ.symm x := fun x hx ↦ by
    obtain ⟨_, hz, hφz⟩ := hΘ_tgt x hx
    have hnz : -Θ.symm x ∈ Ioo (-z₀) z₀ := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hφnz : φ (-Θ.symm x) = -x := by rw [hφ_odd, hφz]
    rw [← hφnz, (hmap_z (-Θ.symm x) hnz).2]
  let ψ : ℝ → ℝ := fun x ↦ (Θ.symm x - Θ.symm (-x)) / 2
  have hψ_odd : Function.Odd ψ := fun x ↦ by dsimp [ψ]; rw [neg_neg]; ring
  have hψ_eq : ∀ x ∈ Ioo (-x₀) x₀, ψ x = Θ.symm x := fun x hx ↦ by
    dsimp [ψ]; rw [hΘ_odd x hx]; ring
  have hψ_an : AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀) := fun x hx ↦
    (hΘ_symm_an x (hΘ_tgt x hx).1).congr
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hψ_eq y hy).symm)
  have hψ0 : ψ 0 = 0 := by have h := hψ_odd 0; simp only [neg_zero] at h; linarith
  have hψ_deriv : ∀ x ∈ Ioo (-x₀) x₀, deriv ψ x = (deriv φ (ψ x))⁻¹ := fun x hx ↦ by
    have hz : ψ x ∈ Ioo (-z₀) z₀ := by rw [hψ_eq x hx]; exact (hΘ_tgt x hx).2.1
    have hφd := (hφ_Icc_an (ψ x) (Ioo_subset_Icc_self hz)).differentiableAt.hasDerivAt
    have hψd := (hψ_an x hx).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun y ↦ φ (ψ y)) 1 x := (hasDerivAt_id' x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        dsimp; rw [hψ_eq y hy, (hΘ_tgt y hy).2.2])
    exact eq_inv_of_mul_eq_one_right ((hφd.comp x hψd).unique hcomp)
  have hdψ0 : deriv ψ 0 = (deriv φ 0)⁻¹ := by simpa [hψ0] using hψ_deriv 0 ⟨by linarith, hx₀⟩
  refine ⟨z₀, hz₀, x₀, hx₀, ψ, fun z hz ↦ hφ_Icc_an z (Ioo_subset_Icc_self hz),
    fun z hz ↦ hφ_Icc_pos z (Ioo_subset_Icc_self hz), hψ_odd, hψ_an, hψ0, hdψ0,
    by rw [hdψ0]; exact inv_pos.mpr hφ',
    fun z hz ↦ ⟨(hmap_z z hz).1, (hψ_eq (φ z) (hmap_z z hz).1).trans (hmap_z z hz).2⟩,
    fun x hx ↦ ⟨by rw [hψ_eq x hx]; exact (hΘ_tgt x hx).2.1,
      by rw [hψ_eq x hx]; exact (hΘ_tgt x hx).2.2, hψ_deriv x hx⟩⟩

private noncomputable def morsePartialDiffeomorph (φ ψ : ℝ → ℝ) (z₀ x₀ : ℝ)
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hψ_an : AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀))
    (hz : ∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ ψ (φ z) = z)
    (hx : ∀ x ∈ Ioo (-x₀) x₀, ψ x ∈ Ioo (-z₀) z₀ ∧ φ (ψ x) = x) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun q := (Real.sqrt 2 * ψ q.1, q.2)
  invFun w := (φ (w.1 / Real.sqrt 2), w.2)
  source := Ioo (-x₀) x₀ ×ˢ Set.univ
  target := Ioo (-Real.sqrt 2 * z₀) (Real.sqrt 2 * z₀) ×ˢ Set.univ
  map_source' q hq := by
    have hψq := (hx q.1 hq.1).1
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    exact ⟨⟨by nlinarith [hψq.1], by nlinarith [hψq.2]⟩, trivial⟩
  map_target' w hw := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    exact ⟨(hz _ ⟨(lt_div_iff₀ hs2).mpr (by linarith [hw.1.1]),
      (div_lt_iff₀ hs2).mpr (by linarith [hw.1.2])⟩).1, trivial⟩
  left_inv' q hq := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    ext; · dsimp; rw [mul_div_cancel_left₀ _ hs2, (hx q.1 hq.1).2]
    · rfl
  right_inv' w hw := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hw1 : w.1 / Real.sqrt 2 ∈ Ioo (-z₀) z₀ :=
      ⟨(lt_div_iff₀ hs2).mpr (by linarith [hw.1.1]), (div_lt_iff₀ hs2).mpr (by linarith [hw.1.2])⟩
    ext; · dsimp; rw [(hz _ hw1).2, mul_div_cancel₀ _ hs2.ne']
    · rfl
  open_source := isOpen_Ioo.prod isOpen_univ
  open_target := isOpen_Ioo.prod isOpen_univ
  continuousOn_toFun :=
    (continuousOn_const.mul
      (hψ_an.continuousOn.comp continuous_fst.continuousOn
        fun (q : ℝ × ℝ) (h : q ∈ Ioo (-x₀) x₀ ×ˢ Set.univ) ↦ h.1)).prodMk
      continuous_snd.continuousOn
  continuousOn_invFun := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    refine (hφ_an.continuousOn.comp (continuous_fst.continuousOn.div_const _) fun w hw ↦
      ⟨(lt_div_iff₀ hs2).mpr (by linarith [hw.1.1]),
        (div_lt_iff₀ hs2).mpr (by linarith [hw.1.2])⟩).prodMk continuous_snd.continuousOn

@[simp] private lemma morsePartialDiffeomorph_apply (φ ψ : ℝ → ℝ) (z₀ x₀ : ℝ)
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hψ_an : AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀))
    (hz : ∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ ψ (φ z) = z)
    (hx : ∀ x ∈ Ioo (-x₀) x₀, ψ x ∈ Ioo (-z₀) z₀ ∧ φ (ψ x) = x) (q : ℝ × ℝ) :
    morsePartialDiffeomorph φ ψ z₀ x₀ hφ_an hψ_an hz hx q = (Real.sqrt 2 * ψ q.1, q.2) := rfl

@[simp] private lemma morsePartialDiffeomorph_symm_apply (φ ψ : ℝ → ℝ) (z₀ x₀ : ℝ)
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hψ_an : AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀))
    (hz : ∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ ψ (φ z) = z)
    (hx : ∀ x ∈ Ioo (-x₀) x₀, ψ x ∈ Ioo (-z₀) z₀ ∧ φ (ψ x) = x) (w : ℝ × ℝ) :
    (morsePartialDiffeomorph φ ψ z₀ x₀ hφ_an hψ_an hz hx).symm w =
      (φ (w.1 / Real.sqrt 2), w.2) := rfl

private lemma even_integral_two_pi_eq_four_mul_half_pi {g : ℝ → ℝ} (hg : Continuous g)
    (hpi : ∀ u, g (u + Real.pi) = g u) (hrefl : ∀ u, g (Real.pi - u) = g u) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
  have hint (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi)
      (hint Real.pi (2 * Real.pi))]
    have hshift : ∫ θ in Real.pi..(2 * Real.pi), g θ = ∫ u in (0 : ℝ)..Real.pi, g u := by
      have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
      simp only [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring, hpi] at hc
      exact hc.symm
    linarith [hshift]
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) Real.pi)]
    have hsub : ∫ θ in (Real.pi / 2)..Real.pi, g θ = ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
      have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, hrefl] at hc
      exact hc.symm
    linarith [hsub]
  rw [h1, h2]; ring

private lemma abel_integral_eq_angular_integral {φ : ℝ → ℝ} {z₀ E : ℝ}
    (hz₀ : 0 < z₀) (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hE : E ∈ Ioo 0 (z₀ ^ 2)) :
    let V_pos_inv : ℝ → ℝ := fun s ↦ φ (Real.sqrt s)
    IntervalIntegrable (fun s ↦ deriv V_pos_inv s / Real.sqrt (E - s)) volume 0 E ∧
      2 * Real.sqrt 2 * (∫ s in (0 : ℝ)..E, deriv V_pos_inv s / Real.sqrt (E - s)) =
        2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (Real.sqrt E * Real.sin θ) := by
  intro V_pos_inv
  have hE_pos : 0 < E := hE.1
  set r : ℝ := Real.sqrt E
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hE_pos
  have hr_lt : r < z₀ := (Real.sqrt_lt' hz₀).mpr hE.2
  let sub : ℝ → ℝ := fun θ ↦ E * (Real.sin θ) ^ 2
  let sub' : ℝ → ℝ := fun θ ↦ 2 * E * Real.sin θ * Real.cos θ
  let g : ℝ → ℝ := fun s ↦ deriv V_pos_inv s / Real.sqrt (E - s)
  have hsub_cont : Continuous sub := by dsimp [sub]; fun_prop
  have hsub_deriv : ∀ θ, HasDerivAt sub (sub' θ) θ := fun θ ↦
    (((Real.hasDerivAt_sin θ).pow 2).const_mul E).congr_deriv (by dsimp [sub']; ring)
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have hsub'_nonneg : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ sub' θ := fun θ hθ ↦ by
    rw [min_eq_left hpi2_pos.le, max_eq_right hpi2_pos.le] at hθ
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    dsimp [sub']; positivity
  have hsub0 : sub 0 = 0 := by simp [sub]
  have hsub_pi2 : sub (Real.pi / 2) = E := by simp [sub]
  have hae_eq : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (g ∘ sub) θ * sub' θ = deriv φ (r * Real.sin θ) := fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hs_pos : 0 < sub θ := by dsimp [sub]; positivity
    have hsqrt_s : Real.sqrt (sub θ) = r * Real.sin θ := by
      dsimp [sub, r]; rw [Real.sqrt_mul hE_pos.le, Real.sqrt_sq hsin.le]
    have hmem_z : Real.sqrt (sub θ) ∈ Ioo (-z₀) z₀ := by
      rw [hsqrt_s]
      have hpos_rsin : 0 < r * Real.sin θ := mul_pos hr_pos hsin
      have hle : r * Real.sin θ ≤ r := mul_le_of_le_one_right hr_pos.le (Real.sin_le_one θ)
      exact ⟨by linarith, lt_of_le_of_lt hle hr_lt⟩
    have hdVinv : HasDerivAt V_pos_inv
        (deriv φ (Real.sqrt (sub θ)) * (1 / (2 * Real.sqrt (sub θ)))) (sub θ) :=
      (hφ_an _ hmem_z).differentiableAt.hasDerivAt.comp (sub θ) (Real.hasDerivAt_sqrt hs_pos.ne')
    have hsqrt_Es : Real.sqrt (E - sub θ) = r * Real.cos θ := by
      have hdiff : E - sub θ = E * (Real.cos θ) ^ 2 := by
        dsimp [sub]; linear_combination -E * Real.sin_sq_add_cos_sq θ
      rw [hdiff, Real.sqrt_mul hE_pos.le, Real.sqrt_sq hcos.le]
    dsimp [g, Function.comp_def, sub']
    rw [hdVinv.deriv, hsqrt_s, hsqrt_Es]
    have hr_sq : r ^ 2 = E := Real.sq_sqrt hE_pos.le
    field_simp [hsin.ne', hcos.ne', hr_pos.ne']
    linear_combination -deriv φ (r * Real.sin θ) * hr_sq
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      (g ∘ sub) θ * sub' θ = deriv φ (r * Real.sin θ) := by
    rw [uIoc_of_le hpi2_pos.le]
    have hne_pi2 : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi / 2 := ae_iff.mpr (by simp)
    filter_upwards [hne_pi2] with θ hne hmem
    exact hae_eq θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hrhs_cont : Continuous (fun θ : ℝ ↦ deriv φ (r * Real.sin θ)) := by
    refine hφ_an.deriv.continuousOn.comp_continuous (by fun_prop) fun θ ↦ ?_
    have habs : |r * Real.sin θ| ≤ r := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)
    exact abs_lt.mp (lt_of_le_of_lt habs hr_lt)
  have hint_lhs : IntervalIntegrable (fun θ ↦ (g ∘ sub) θ * sub' θ) volume 0 (Real.pi / 2) :=
    (hrhs_cont.intervalIntegrable 0 (Real.pi / 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun θ hθ hmem ↦ (hθ hmem).symm))
  have hint_g : IntervalIntegrable g volume 0 E := by
    rw [← hsub0, ← hsub_pi2]
    exact (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hsub_cont.continuousOn (fun x _ ↦ hsub_deriv x) hsub'_nonneg).mp hint_lhs
  have heq_int : ∫ s in (0 : ℝ)..E, g s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (r * Real.sin θ) :=
    calc ∫ s in (0 : ℝ)..E, g s
        = ∫ s in sub 0..sub (Real.pi / 2), g s := by rw [hsub0, hsub_pi2]
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), (g ∘ sub) θ * sub' θ :=
          (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
            hsub_cont.continuousOn (fun x _ ↦ hsub_deriv x) hsub'_nonneg).symm
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (r * Real.sin θ) :=
          intervalIntegral.integral_congr_ae hae
  exact ⟨hint_g, by rw [heq_int]⟩

private lemma morse_clock_orderIso {φ : ℝ → ℝ} {z₀ E : ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀)) (hφ_pos : ∀ z ∈ Ioo (-z₀) z₀, 0 < deriv φ z)
    (hz₀ : 0 < z₀) (hE : E ∈ Ioo 0 (z₀ ^ 2))
    {w_E τ_E : ℝ → ℝ}
    (hw_def : ∀ s, w_E s = deriv φ (Real.sqrt E * Real.sin s) / Real.sqrt 2)
    (hτ_def : ∀ θ, τ_E θ = ∫ s in (0 : ℝ)..θ, w_E s) :
    ∃ e : ℝ ≃o ℝ, (∀ θ, e θ = τ_E θ) ∧ 0 < τ_E (2 * Real.pi) ∧
      (∀ s, 0 < w_E s) ∧
      (∀ t, HasDerivAt e.symm (w_E (e.symm t))⁻¹ t) ∧
      (∀ t, e.symm (t + τ_E (2 * Real.pi)) = e.symm t + 2 * Real.pi) := by
  set r : ℝ := Real.sqrt E
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < z₀ := (Real.sqrt_lt' hz₀).mpr hE.2
  have hrsin_mem : ∀ s, r * Real.sin s ∈ Ioo (-z₀) z₀ := fun s ↦ by
    have habs : |r * Real.sin s| ≤ r := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one s)
    exact abs_lt.mp (lt_of_le_of_lt habs hr_lt)
  have hw_eq : w_E = fun s ↦ deriv φ (r * Real.sin s) / Real.sqrt 2 := funext hw_def
  have hw_cont : Continuous w_E := by
    rw [hw_eq]; exact (hφ_an.deriv.continuousOn.comp_continuous (by fun_prop) hrsin_mem).div_const _
  have hw_pos : ∀ s, 0 < w_E s := fun s ↦ by
    rw [hw_def]; exact div_pos (hφ_pos _ (hrsin_mem s)) (Real.sqrt_pos.mpr two_pos)
  have hτ_eq_fn : τ_E = fun θ ↦ ∫ s in (0 : ℝ)..θ, w_E s := funext hτ_def
  have hτ_deriv : ∀ θ, HasDerivAt τ_E (w_E θ) θ := fun θ ↦ by
    rw [hτ_eq_fn]
    exact intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 θ)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hw_cont.continuousAt
  have hτ_mono : StrictMono τ_E :=
    strictMono_of_deriv_pos fun θ ↦ by rw [(hτ_deriv θ).deriv]; exact hw_pos θ
  have hIcc_sub : Icc (-r) r ⊆ Ioo (-z₀) z₀ := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -r ≤ r)) (hφ_an.deriv.continuousOn.mono hIcc_sub)
  set c_min : ℝ := deriv φ z_min / Real.sqrt 2
  have hc_min_pos : 0 < c_min :=
    div_pos (hφ_pos z_min (hIcc_sub hz_min_mem)) (Real.sqrt_pos.mpr two_pos)
  have hw_ge : ∀ s, c_min ≤ w_E s := fun s ↦ by
    rw [hw_def]
    have habs : |r * Real.sin s| ≤ r := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one s)
    exact div_le_div_of_nonneg_right (hz_min (abs_le.mp habs)) (Real.sqrt_pos.mpr two_pos).le
  have hsub_mono : Monotone (fun θ ↦ τ_E θ - c_min * θ) :=
    monotone_of_deriv_nonneg (fun θ ↦ ((hτ_deriv θ).fun_sub ((hasDerivAt_id' θ).const_mul c_min))
      |>.differentiableAt) fun θ ↦ by
        rw [((hτ_deriv θ).fun_sub ((hasDerivAt_id' θ).const_mul c_min)).deriv]; linarith [hw_ge θ]
  have hτ0 : τ_E 0 = 0 := by rw [hτ_def]; simp
  have hτ_surj : Function.Surjective τ_E := fun t ↦ by
    have hcont_τ : Continuous τ_E :=
      continuous_iff_continuousAt.mpr fun θ ↦ (hτ_deriv θ).continuousAt
    set B : ℝ := |t| / c_min + 1
    have hB_pos : 0 ≤ B := by positivity
    have hlow : τ_E (-B) ≤ t := by
      have hle := hsub_mono (neg_nonpos.mpr hB_pos)
      simp only [hτ0, mul_zero, sub_zero] at hle
      have hBt : c_min * (-B) ≤ t := by
        dsimp [B]; rw [neg_add, mul_add, mul_neg, mul_div_cancel₀ _ hc_min_pos.ne']
        linarith [neg_abs_le t]
      linarith
    have hhigh : t ≤ τ_E B := by
      have hge := hsub_mono hB_pos
      simp only [hτ0, mul_zero, sub_zero] at hge
      have hBt : t ≤ c_min * B := by
        dsimp [B]; rw [mul_add, mul_div_cancel₀ _ hc_min_pos.ne']; linarith [le_abs_self t]
      linarith
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont_τ.continuousOn
      ⟨hlow, hhigh⟩
    exact ⟨θ, hθ⟩
  let e : ℝ ≃o ℝ := hτ_mono.orderIsoOfSurjective τ_E hτ_surj
  have he_apply : ∀ θ, e θ = τ_E θ := fun _ ↦ rfl
  have he_symm_deriv : ∀ t, HasDerivAt e.symm (w_E (e.symm t))⁻¹ t := fun t ↦
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hτ_deriv (e.symm t))
      (hw_pos (e.symm t)).ne' (Eventually.of_forall e.right_inv)
  set P_E : ℝ := τ_E (2 * Real.pi)
  have hP_pos : 0 < P_E := hτ0 ▸ hτ_mono Real.two_pi_pos
  have hw_per : Function.Periodic w_E (2 * Real.pi) := fun s ↦ by
    rw [hw_def, hw_def, Real.sin_add_two_pi]
  have hτ_per_shift : ∀ θ, τ_E (θ + 2 * Real.pi) = τ_E θ + P_E := fun θ ↦ by
    dsimp [P_E]; rw [hτ_def, hτ_def, hτ_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable 0 (2 * Real.pi))
      (hw_cont.intervalIntegrable (2 * Real.pi) (θ + 2 * Real.pi))]
    have hc := intervalIntegral.integral_comp_add_right w_E (2 * Real.pi) (a := 0) (b := θ)
    rw [show (fun x ↦ w_E (x + 2 * Real.pi)) = w_E from funext hw_per, zero_add] at hc
    linarith [hc]
  exact ⟨e, he_apply, hP_pos, hw_pos, he_symm_deriv, fun t ↦
    e.injective (by rw [e.apply_symm_apply, he_apply, hτ_per_shift, ← he_apply,
      e.apply_symm_apply])⟩

private lemma morse_periodic_orbit_and_period {φ V : ℝ → ℝ} {z₀ x₀ E : ℝ}
    {Ψ_morse : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hφ_an : AnalyticOnNhd ℝ φ (Ioo (-z₀) z₀))
    (hφ_pos : ∀ z ∈ Ioo (-z₀) z₀, 0 < deriv φ z)
    (hV_an : AnalyticOnNhd ℝ V (Ioo (-x₀) x₀))
    (hΨ_src : Ψ_morse.source = Ioo (-x₀) x₀ ×ˢ Set.univ)
    (hΨ_tgt : Ψ_morse.target = Ioo (-Real.sqrt 2 * z₀) (Real.sqrt 2 * z₀) ×ˢ Set.univ)
    (hΨ_symm0 : Ψ_morse.symm (0, 0) = (0, 0))
    (hΨ_ham : ∀ q ∈ Ioo (-x₀) x₀ ×ˢ Set.univ,
      potentialHamiltonian V q = ((Ψ_morse q).1 ^ 2 + (Ψ_morse q).2 ^ 2) / 2)
    (hz₀ : 0 < z₀) (hE : E ∈ Ioo 0 (z₀ ^ 2))
    {σ_E : ℝ → ℝ × ℝ} {w_E τ_E : ℝ → ℝ}
    (hσ_def : ∀ θ, σ_E θ = (φ (Real.sqrt E * Real.sin θ),
      Real.sqrt 2 * Real.sqrt E * Real.cos θ))
    (hw_def : ∀ s, w_E s = deriv φ (Real.sqrt E * Real.sin s) / Real.sqrt 2)
    (hτ_def : ∀ θ, τ_E θ = ∫ s in (0 : ℝ)..θ, w_E s)
    (hσ_mem : ∀ θ, σ_E θ ∈ Ioo (-x₀) x₀ ×ˢ Set.univ)
    (hΨ_σ : ∀ θ, Ψ_morse (σ_E θ) =
      (Real.sqrt 2 * Real.sqrt E * Real.sin θ, Real.sqrt 2 * Real.sqrt E * Real.cos θ))
    (hσ_deriv : ∀ θ, HasDerivAt σ_E (w_E θ • potentialVectorField V (σ_E θ)) θ)
    {q : ℝ × ℝ} (hqΩ : q ∈ Ioo (-x₀) x₀ ×ˢ Set.univ) (hqE : potentialHamiltonian V q = E) :
    DefinesPeriodicOrbitSurrounding (potentialVectorField V)
      (Ioo (-x₀) x₀ ×ˢ Set.univ) (0, 0) q ∧
      centerPeriodFun (potentialVectorField V)
        (Ioo (-x₀) x₀ ×ˢ Set.univ) q = τ_E (2 * Real.pi) := by
  set r : ℝ := Real.sqrt E
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < z₀ := (Real.sqrt_lt' hz₀).mpr hE.2
  have hr_sq : r ^ 2 = E := Real.sq_sqrt hE.1.le
  obtain ⟨e, he_apply, hP_pos, hw_pos, he_symm_deriv, he_symm_per⟩ :=
    morse_clock_orderIso hφ_an hφ_pos hz₀ hE hw_def hτ_def
  have hτ0 : τ_E 0 = 0 := by rw [hτ_def]; simp
  let γ_E : ℝ → ℝ × ℝ := fun t ↦ σ_E (e.symm t)
  let Ω_Y : Set (ℝ × ℝ) := Ioo (-x₀) x₀ ×ˢ Set.univ
  have hγ_curve : IsPlanarIntegralCurveIn (potentialVectorField V) Ω_Y (γ_E 0) γ_E := by
    refine ⟨rfl, fun t ↦ hσ_mem (e.symm t), fun t ↦ ?_⟩
    have hd := (hσ_deriv (e.symm t)).scomp t (he_symm_deriv t)
    refine hd.congr_deriv ?_
    rw [potentialVectorField_apply]
    have hw_ne := (hw_pos (e.symm t)).ne'
    ext <;> dsimp [γ_E] <;> field_simp [hw_ne]
  set P_E : ℝ := τ_E (2 * Real.pi)
  have hγ_per : Function.Periodic γ_E P_E := fun t ↦ by
    dsimp [γ_E]; rw [hσ_def, hσ_def, he_symm_per t, Real.sin_add_two_pi, Real.cos_add_two_pi]
  set R₀ : ℝ := Real.sqrt 2 * r
  have hR₀_pos : 0 < R₀ := mul_pos (Real.sqrt_pos.mpr two_pos) hr_pos
  have hrot_eq : Ψ_morse ∘ σ_E = rotationalOrbit (fun _ ↦ (1 : ℝ)) (0, R₀) := by
    funext θ; rw [Function.comp_apply, hΨ_σ θ, rotationalOrbit_apply]; dsimp [R₀, r]; ext <;> simp
  have hrot_surr : IsPeriodicOrbitSurrounding (0, 0) (rotationalOrbit (fun _ ↦ (1 : ℝ)) (0, R₀)) :=
    isPeriodicOrbitSurrounding_rotationalOrbit zero_lt_one
      (fun h ↦ hR₀_pos.ne' (congrArg Prod.snd h))
  have hfill_sub : TauCeti.filledHull (Set.range (rotationalOrbit (fun _ ↦ (1 : ℝ)) (0, R₀))) ⊆
      Ψ_morse.symm.source := by
    refine (filledHull_range_rotationalOrbit_subset (fun _ ↦ (1 : ℝ)) (0, R₀)).trans fun w hw ↦ ?_
    rw [OpenPartialHomeomorph.symm_source, hΨ_tgt]
    have hw_sq : w.1 ^ 2 ≤ R₀ ^ 2 := by
      have h1 : w.1 ^ 2 + w.2 ^ 2 ≤ 0 ^ 2 + R₀ ^ 2 := hw; nlinarith [sq_nonneg w.2]
    have habs : |w.1| ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR₀_pos.le]; exact Real.sqrt_le_sqrt hw_sq
    have hR₀_lt : R₀ < Real.sqrt 2 * z₀ :=
      mul_lt_mul_of_pos_left hr_lt (Real.sqrt_pos.mpr two_pos)
    exact ⟨⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩, trivial⟩
  have hσ_eq_symm : σ_E = Ψ_morse.symm ∘ rotationalOrbit (fun _ ↦ (1 : ℝ)) (0, R₀) := by
    rw [← hrot_eq]; funext θ; exact (Ψ_morse.left_inv (hΨ_src.symm ▸ hσ_mem θ)).symm
  have hσ_surr : IsPeriodicOrbitSurrounding (0, 0) σ_E := by
    rw [hσ_eq_symm, ← hΨ_symm0]
    exact Ψ_morse.symm.isPeriodicOrbitSurrounding_comp
      (isPlanarIntegralCurveIn_rotationalOrbit (f := fun _ ↦ (1 : ℝ)) (q := (0, R₀))
        (Ω := Set.univ) fun _ ↦ trivial).continuous hrot_surr hfill_sub
  have hrange_γ : Set.range γ_E = Set.range σ_E := by
    ext p; exact ⟨fun ⟨t, ht⟩ ↦ ⟨e.symm t, ht⟩,
      fun ⟨θ, hθ⟩ ↦ ⟨e θ, by dsimp [γ_E]; rwa [e.symm_apply_apply]⟩⟩
  have hγ_surr : IsPeriodicOrbitSurrounding (0, 0) γ_E :=
    ⟨⟨P_E, hP_pos, hγ_per⟩, hrange_γ ▸ hσ_surr.2⟩
  have hγ_min : orbitMinimalPeriod γ_E = P_E := by
    refine le_antisymm (orbitMinimalPeriod_le_of_periodic hP_pos hγ_per) ?_
    rw [orbitMinimalPeriod_def]
    refine le_csInf ⟨P_E, hP_pos, hγ_per⟩ fun T ⟨hT_pos, hT_per⟩ ↦ ?_
    have he0 : e.symm 0 = 0 :=
      e.injective (by rw [e.apply_symm_apply, he_apply, hτ0])
    have hθT_pos : 0 < e.symm T := by rw [← he0]; exact e.symm.strictMono hT_pos
    have hΨT0 := congrArg Ψ_morse (by simpa using hT_per 0 : γ_E T = γ_E 0)
    dsimp [γ_E] at hΨT0; rw [he0, hΨ_σ (e.symm T), hΨ_σ 0] at hΨT0
    have hcos_eq := congrArg Prod.snd hΨT0
    simp only [Real.cos_zero, mul_one] at hcos_eq
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (e.symm T)).mp
      (mul_left_cancel₀ hR₀_pos.ne' (by simpa [R₀, r] using hcos_eq))
    have hk_pos : (0 : ℝ) < k := by
      by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) Real.two_pi_pos.le]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.mp hk_pos : (1 : ℤ) ≤ k)
    have h2pi_le : 2 * Real.pi ≤ e.symm T := by
      calc 2 * Real.pi = 1 * (2 * Real.pi) := by ring
        _ ≤ (k : ℝ) * (2 * Real.pi) := by gcongr
        _ = e.symm T := hk
    dsimp [P_E]; rw [← he_apply]
    exact (e.monotone h2pi_le).trans_eq (e.apply_symm_apply T)
  have hΨq_sq : (Ψ_morse q).1 ^ 2 + (Ψ_morse q).2 ^ 2 = R₀ ^ 2 := by
    have hham := hΨ_ham q hqΩ; rw [hqE] at hham
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp [R₀]; rw [mul_pow, hs2, hr_sq]; linarith [hham]
  have hlevel := levelSet_rotationalHamiltonian_eq_range_rotationalOrbit (f := fun _ ↦ (1 : ℝ))
    (R := R₀ ^ 2 + 1) (z₀ := R₀ ^ 2) (by positivity) continuousOn_const
    (fun _ _ ↦ zero_lt_one) ⟨sq_pos_of_pos hR₀_pos, by linarith⟩
  have hΨq_in_range : Ψ_morse q ∈ Set.range (rotationalOrbit (fun _ ↦ (1 : ℝ)) (0, R₀)) := by
    have hmem_lvl : Ψ_morse q ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < R₀ ^ 2 + 1 ∧
        rotationalHamiltonian (fun _ ↦ (1 : ℝ)) w =
          rotationalEnergyPrimitive (fun _ ↦ (1 : ℝ)) (R₀ ^ 2)} :=
      ⟨by linarith, by rw [rotationalHamiltonian_apply, hΨq_sq]⟩
    rw [hlevel, Real.sqrt_sq hR₀_pos.le] at hmem_lvl
    obtain ⟨θ₁, hθ₁⟩ := hmem_lvl
    refine ⟨θ₁ + Real.pi / 2, ?_⟩
    rw [rotationalOrbit_apply] at hθ₁ ⊢
    simp only [one_mul, zero_mul, add_zero, neg_zero, zero_add, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, mul_neg] at hθ₁ ⊢
    rw [← neg_mul]; exact hθ₁
  obtain ⟨θ₀, hθ₀⟩ := hΨq_in_range
  rw [← hrot_eq, Function.comp_apply] at hθ₀
  have hσ_θ₀ : σ_E θ₀ = q := Ψ_morse.injOn (hΨ_src.symm ▸ hσ_mem θ₀) (hΨ_src.symm ▸ hqΩ) hθ₀
  have hγ_eθ₀ : γ_E (e θ₀) = q := by dsimp [γ_E]; rw [e.symm_apply_apply, hσ_θ₀]
  have hshift_curve : IsPlanarIntegralCurveIn (potentialVectorField V) Ω_Y q
      (fun t ↦ γ_E (t + e θ₀)) := hγ_eθ₀ ▸ hγ_curve.shift (e θ₀)
  have hY_c1 : ContDiffOn ℝ 1 (potentialVectorField V) Ω_Y :=
    fun z hz ↦ (analyticOnNhd_potentialVectorField hV_an z hz).contDiffAt.contDiffWithinAt
  refine ⟨⟨fun t ↦ γ_E (t + e θ₀), hshift_curve, hγ_surr.shift (e θ₀)⟩, ?_⟩
  rw [centerPeriodFun_eq_orbitMinimalPeriod (isOpen_Ioo.prod isOpen_univ) hY_c1 hshift_curve,
    orbitMinimalPeriod_shift, hγ_min]

/-- Morse-coordinate construction for `V x := (ψ x) ^ 2` from an odd analytic profile `φ` with
`0 < deriv φ 0`: constructs `z₀, x₀ > 0`, the odd analytic inverse `ψ`, the Morse diffeomorphism
`Ψ_morse` transforming `potentialHamiltonian V` into `(Z₁² + Z₂²) / 2`, the angular orbit
parametrization `σ_E` and clock `τ_E`, the minimal period identity
`centerPeriodFun = 2√2 ∫_0^{π/2} φ'(√E sin θ) dθ`, and the Abel integral identity for the
positive branch inverse `V_pos_inv E := φ (√E)`. -/
theorem exists_morsePotential_centerPeriod {φ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 0) (hφ_odd : ∀ z, φ (-z) = -φ z) (hφ' : 0 < deriv φ 0) :
    ∃ z₀ > 0, ∃ x₀ > 0, ∃ ψ : ℝ → ℝ, ∃ Ψ_morse : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      let V : ℝ → ℝ := fun x ↦ (ψ x) ^ 2
      let V_pos_inv : ℝ → ℝ := fun E ↦ φ (Real.sqrt E)
      let Ω_Y : Set (ℝ × ℝ) := Ioo (-x₀) x₀ ×ˢ Set.univ
      Function.Odd ψ ∧ AnalyticOnNhd ℝ ψ (Ioo (-x₀) x₀) ∧ ψ 0 = 0 ∧ deriv ψ 0 = (deriv φ 0)⁻¹ ∧
      (∀ z ∈ Ioo (-z₀) z₀, φ z ∈ Ioo (-x₀) x₀ ∧ ψ (φ z) = z) ∧
      (∀ x ∈ Ioo (-x₀) x₀, ψ x ∈ Ioo (-z₀) z₀ ∧ φ (ψ x) = x) ∧
      AnalyticOnNhd ℝ V (Ioo (-x₀) x₀) ∧ Function.Even V ∧ V 0 = 0 ∧ deriv V 0 = 0 ∧
      deriv (deriv V) 0 = 2 * (deriv ψ 0) ^ 2 ∧ iteratedDeriv 2 V 0 = 2 / (deriv φ 0) ^ 2 ∧
      0 < deriv (deriv V) 0 ∧ 0 < iteratedDeriv 2 V 0 ∧
      IsNonDegeneratePlanarCenter (potentialVectorField V) Ω_Y (0, 0) ∧
      Ψ_morse.source = Ω_Y ∧
      Ψ_morse.target = Ioo (-Real.sqrt 2 * z₀) (Real.sqrt 2 * z₀) ×ˢ Set.univ ∧
      (∀ q, Ψ_morse q = (Real.sqrt 2 * ψ q.1, q.2)) ∧ IsAnalyticDiffeomorph Ψ_morse ∧
      (∀ q ∈ Ω_Y, potentialHamiltonian V q = ((Ψ_morse q).1 ^ 2 + (Ψ_morse q).2 ^ 2) / 2) ∧
      (∀ x ∈ Ico 0 x₀, V_pos_inv (V x) = x) ∧
      ∀ E ∈ Ioo 0 (z₀ ^ 2),
        let r := Real.sqrt E
        let σ_E : ℝ → ℝ × ℝ := fun θ ↦ (φ (r * Real.sin θ), Real.sqrt 2 * r * Real.cos θ)
        let τ_E : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, deriv φ (r * Real.sin s) / Real.sqrt 2
        (∀ θ, σ_E θ ∈ Ω_Y ∧ potentialHamiltonian V (σ_E θ) = E ∧
          (Ψ_morse (σ_E θ)).1 ^ 2 + (Ψ_morse (σ_E θ)).2 ^ 2 = 2 * E ∧
          deriv σ_E θ = (deriv φ (r * Real.sin θ) / Real.sqrt 2) • potentialVectorField V (σ_E θ)) ∧
        StrictMono τ_E ∧
        τ_E (2 * Real.pi) =
          2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (r * Real.sin θ) ∧
        V_pos_inv E ∈ Ioo 0 x₀ ∧ V (V_pos_inv E) = E ∧
        IntervalIntegrable (fun s ↦ deriv V_pos_inv s / Real.sqrt (E - s)) volume 0 E ∧
        2 * Real.sqrt 2 * (∫ s in (0 : ℝ)..E, deriv V_pos_inv s / Real.sqrt (E - s)) =
          2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (r * Real.sin θ) ∧
        ∀ q ∈ Ω_Y, potentialHamiltonian V q = E →
          DefinesPeriodicOrbitSurrounding (potentialVectorField V) Ω_Y (0, 0) q ∧
            centerPeriodFun (potentialVectorField V) Ω_Y q = τ_E (2 * Real.pi) := by
  obtain ⟨z₀, hz₀, x₀, hx₀, ψ, hφ_an, hφ_pos, hψ_odd, hψ_an, hψ0, hdψ0, _, hz_inv, hx_inv⟩ :=
    exists_odd_analyticOnNhd_inv hφ hφ_odd hφ'
  let V : ℝ → ℝ := fun x ↦ (ψ x) ^ 2
  let V_pos_inv : ℝ → ℝ := fun E ↦ φ (Real.sqrt E)
  let Ω_Y : Set (ℝ × ℝ) := Ioo (-x₀) x₀ ×ˢ Set.univ
  have hφ0 : φ 0 = 0 := by have h := hφ_odd 0; simp only [neg_zero] at h; linarith
  have hV_an : AnalyticOnNhd ℝ V (Ioo (-x₀) x₀) := fun x hx ↦ (hψ_an x hx).pow 2
  have hV_even : Function.Even V := fun x ↦ by dsimp [V]; rw [hψ_odd x, neg_sq]
  have hV0 : V 0 = 0 := by dsimp [V]; rw [hψ0, sq, zero_mul]
  have hdV_eq : ∀ x ∈ Ioo (-x₀) x₀, HasDerivAt V (2 * ψ x * deriv ψ x) x := fun x hx ↦ by
    convert ((hψ_an x hx).differentiableAt.hasDerivAt.pow 2) using 1; ring
  have h0_x₀ : (0 : ℝ) ∈ Ioo (-x₀) x₀ := ⟨by linarith, hx₀⟩
  have hdV0 : deriv V 0 = 0 := by rw [(hdV_eq 0 h0_x₀).deriv, hψ0]; ring
  have hddV0 : deriv (deriv V) 0 = 2 * (deriv ψ 0) ^ 2 := by
    have hev : deriv V =ᶠ[𝓝 0] fun x ↦ 2 * ψ x * deriv ψ x :=
      eventually_of_mem (isOpen_Ioo.mem_nhds h0_x₀) fun x hx ↦ (hdV_eq x hx).deriv
    have hd_prod : HasDerivAt (fun x ↦ 2 * ψ x * deriv ψ x)
        ((2 * deriv ψ 0) * deriv ψ 0 + (2 * ψ 0) * deriv (deriv ψ) 0) 0 :=
      (((hψ_an 0 h0_x₀).differentiableAt.hasDerivAt.const_mul 2).fun_mul
        (hψ_an 0 h0_x₀).deriv.differentiableAt.hasDerivAt)
    rw [(hd_prod.congr_of_eventuallyEq hev).deriv, hψ0]; ring
  have hitV0 : iteratedDeriv 2 V 0 = 2 / (deriv φ 0) ^ 2 := by
    rw [(planarJacobianDet_potentialVectorField_zero (hV_an 0 h0_x₀)).1, hddV0, hdψ0]
    field_simp [hφ'.ne']
  have hitV0_pos : 0 < iteratedDeriv 2 V 0 := by rw [hitV0]; positivity
  have hddV0_pos : 0 < deriv (deriv V) 0 := by
    rw [← (planarJacobianDet_potentialVectorField_zero (hV_an 0 h0_x₀)).1]; exact hitV0_pos
  have hcenter := (isNonDegeneratePlanarCenter_potentialVectorField isOpen_Ioo h0_x₀ hV_an hV0 hdV0
    hitV0_pos).2
  set Ψ_morse := morsePartialDiffeomorph φ ψ z₀ x₀ hφ_an hψ_an hz_inv
    (fun x hx ↦ ⟨(hx_inv x hx).1, (hx_inv x hx).2.1⟩)
  have hΨ_an : IsAnalyticDiffeomorph Ψ_morse := by
    refine ⟨fun q hq ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ (Real.sqrt 2 * ψ r.1, r.2)) q :=
        (analyticAt_const.mul ((hψ_an q.1 hq.1).comp analyticAt_fst)).prod analyticAt_snd
      exact h1.congr (Eventually.of_forall fun r ↦ by simp [Ψ_morse])
    · have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hw1 : w.1 / Real.sqrt 2 ∈ Ioo (-z₀) z₀ :=
        ⟨(lt_div_iff₀ hs2).mpr (by linarith [hw.1.1]), (div_lt_iff₀ hs2).mpr (by linarith [hw.1.2])⟩
      have hdiv : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ r.1 / Real.sqrt 2) w :=
        analyticAt_fst.div analyticAt_const hs2.ne'
      have h2 : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ (φ (r.1 / Real.sqrt 2), r.2)) w :=
        (AnalyticAt.comp_of_eq (f := fun r : ℝ × ℝ ↦ r.1 / Real.sqrt 2) (g := φ)
          (hφ_an _ hw1) hdiv rfl).prod analyticAt_snd
      exact h2.congr (Eventually.of_forall fun r ↦ by simp [Ψ_morse])
  have hΨ_ham : ∀ q ∈ Ω_Y, potentialHamiltonian V q = ((Ψ_morse q).1 ^ 2 + (Ψ_morse q).2 ^ 2) / 2 :=
    fun q _ ↦ by
      rw [potentialHamiltonian_apply]; simp only [Ψ_morse, morsePartialDiffeomorph_apply]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      dsimp [V]; linear_combination -(ψ q.1) ^ 2 * hs2 / 2
  have hV_right_branch : ∀ x ∈ Ico 0 x₀, V_pos_inv (V x) = x := fun x hx ↦ by
    have hx_Ioo : x ∈ Ioo (-x₀) x₀ := ⟨by linarith [hx.1], hx.2⟩
    have hψ_nonneg : 0 ≤ ψ x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [hψ0]
      · have hmono : StrictMonoOn ψ (Ioo (-x₀) x₀) :=
          strictMonoOn_of_deriv_pos (convex_Ioo (-x₀) x₀) hψ_an.continuousOn fun y hy ↦ by
            rw [interior_Ioo] at hy; rw [(hx_inv y hy).2.2]
            exact inv_pos.mpr (hφ_pos (ψ y) (hx_inv y hy).1)
        rw [← hψ0]; exact (hmono h0_x₀ hx_Ioo hx_pos).le
    dsimp [V_pos_inv, V]; rw [Real.sqrt_sq hψ_nonneg, (hx_inv x hx_Ioo).2.1]
  refine ⟨z₀, hz₀, x₀, hx₀, ψ, Ψ_morse, hψ_odd, hψ_an, hψ0, hdψ0, hz_inv,
    fun x hx ↦ ⟨(hx_inv x hx).1, (hx_inv x hx).2.1⟩,
    hV_an, hV_even, hV0, hdV0, hddV0, hitV0, hddV0_pos, hitV0_pos, hcenter,
    rfl, rfl, fun q ↦ by simp [Ψ_morse], hΨ_an, hΨ_ham, hV_right_branch, fun E hE ↦ ?_⟩
  set r : ℝ := Real.sqrt E
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < z₀ := (Real.sqrt_lt' hz₀).mpr hE.2
  have hr_sq : r ^ 2 = E := Real.sq_sqrt hE.1.le
  let σ_E : ℝ → ℝ × ℝ := fun θ ↦ (φ (r * Real.sin θ), Real.sqrt 2 * r * Real.cos θ)
  let w_E : ℝ → ℝ := fun s ↦ deriv φ (r * Real.sin s) / Real.sqrt 2
  let τ_E : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, w_E s
  have hrsin_mem : ∀ θ, r * Real.sin θ ∈ Ioo (-z₀) z₀ := fun θ ↦ by
    have habs : |r * Real.sin θ| ≤ r := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)
    exact abs_lt.mp (lt_of_le_of_lt habs hr_lt)
  have hσ_mem : ∀ θ, σ_E θ ∈ Ω_Y := fun θ ↦ ⟨(hz_inv _ (hrsin_mem θ)).1, trivial⟩
  have hΨ_σ : ∀ θ, Ψ_morse (σ_E θ) = (Real.sqrt 2 * r * Real.sin θ, Real.sqrt 2 * r * Real.cos θ) :=
    fun θ ↦ by simp [Ψ_morse, σ_E, (hz_inv _ (hrsin_mem θ)).2, mul_assoc]
  have hΨ_σ_norm : ∀ θ, (Ψ_morse (σ_E θ)).1 ^ 2 + (Ψ_morse (σ_E θ)).2 ^ 2 = 2 * E := fun θ ↦ by
    rw [hΨ_σ θ]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (Real.sqrt 2 * r * Real.sin θ) ^ 2 + (Real.sqrt 2 * r * Real.cos θ) ^ 2
        = (Real.sqrt 2) ^ 2 * r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 2 * E := by rw [hs2, hr_sq, Real.sin_sq_add_cos_sq, mul_one]
  have hσ_ham : ∀ θ, potentialHamiltonian V (σ_E θ) = E := fun θ ↦ by
    rw [hΨ_ham (σ_E θ) (hσ_mem θ), hΨ_σ_norm θ]; ring
  have hσ_deriv : ∀ θ, HasDerivAt σ_E (w_E θ • potentialVectorField V (σ_E θ)) θ := fun θ ↦ by
    have hd1 : HasDerivAt (fun s ↦ φ (r * Real.sin s))
        (deriv φ (r * Real.sin θ) * (r * Real.cos θ)) θ :=
      (hφ_an _ (hrsin_mem θ)).differentiableAt.hasDerivAt.comp θ
        ((Real.hasDerivAt_sin θ).const_mul r)
    have hd2 : HasDerivAt (fun s ↦ Real.sqrt 2 * r * Real.cos s)
        (-Real.sqrt 2 * r * Real.sin θ) θ := by
      convert (Real.hasDerivAt_cos θ).const_mul (Real.sqrt 2 * r) using 1; ring
    refine (hd1.prodMk hd2).congr_deriv ?_
    rw [potentialVectorField_apply]; dsimp [σ_E, w_E]
    have hx_mem : φ (r * Real.sin θ) ∈ Ioo (-x₀) x₀ := (hz_inv _ (hrsin_mem θ)).1
    rw [(hdV_eq _ hx_mem).deriv, (hx_inv _ hx_mem).2.2, (hz_inv _ (hrsin_mem θ)).2]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hdφ_ne : deriv φ (r * Real.sin θ) ≠ 0 := (hφ_pos _ (hrsin_mem θ)).ne'
    ext; · dsimp; field_simp [hs2_ne]
    · dsimp; field_simp [hs2_ne, hdφ_ne]; rw [hs2_sq]; ring
  have hw_cont : Continuous w_E :=
    (hφ_an.deriv.continuousOn.comp_continuous (by fun_prop) hrsin_mem).div_const _
  have hτ_deriv : ∀ θ, HasDerivAt τ_E (w_E θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 θ)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hw_cont.continuousAt
  have hτ_mono : StrictMono τ_E := strictMono_of_deriv_pos fun θ ↦ by
    rw [(hτ_deriv θ).deriv]; exact div_pos (hφ_pos _ (hrsin_mem θ)) (Real.sqrt_pos.mpr two_pos)
  have hτ_2pi : τ_E (2 * Real.pi) =
      2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), deriv φ (r * Real.sin θ) := by
    let g : ℝ → ℝ := fun θ ↦ deriv φ (r * Real.sin θ)
    have hg_cont : Continuous g := hφ_an.deriv.continuousOn.comp_continuous (by fun_prop) hrsin_mem
    have hg_pi : ∀ u, g (u + Real.pi) = g u := fun u ↦ by
      dsimp [g]; rw [Real.sin_add_pi, mul_neg, odd_deriv_even_on_Ioo hφ_an hφ_odd (hrsin_mem u)]
    have hg_refl : ∀ u, g (Real.pi - u) = g u := fun u ↦ by dsimp [g]; rw [Real.sin_pi_sub]
    dsimp [τ_E, w_E]
    rw [intervalIntegral.integral_div,
      even_integral_two_pi_eq_four_mul_half_pi hg_cont hg_pi hg_refl]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hs2_ne]; rw [hs2_sq]; ring
  have hVinv_mem : V_pos_inv E ∈ Ioo 0 x₀ := by
    have hmono : StrictMonoOn φ (Ioo (-z₀) z₀) :=
      strictMonoOn_of_deriv_pos (convex_Ioo (-z₀) z₀) hφ_an.continuousOn
        fun z hz ↦ hφ_pos z (interior_subset hz)
    have hr_mem : r ∈ Ioo (-z₀) z₀ := ⟨by linarith, hr_lt⟩
    exact ⟨hφ0 ▸ hmono ⟨by linarith, hz₀⟩ hr_mem hr_pos, (hz_inv r hr_mem).1.2⟩
  obtain ⟨habel_int, habel_eq⟩ := abel_integral_eq_angular_integral hz₀ hφ_an hE
  refine ⟨fun θ ↦ ⟨hσ_mem θ, hσ_ham θ, hΨ_σ_norm θ, (hσ_deriv θ).deriv⟩,
    hτ_mono, hτ_2pi, hVinv_mem,
    by dsimp [V, V_pos_inv]; rw [(hz_inv r ⟨by linarith, hr_lt⟩).2, hr_sq],
    habel_int, habel_eq, fun q hqΩ hqE ↦ ?_⟩
  exact morse_periodic_orbit_and_period hφ_an hφ_pos hV_an rfl rfl
    (by simp [Ψ_morse, hφ0]) hΨ_ham hz₀ hE (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hσ_mem hΨ_σ hσ_deriv hqΩ hqE

end PotentialCenterAndMorse

/-! ### 3. Abel Inversion and Construction of Iso-Periodic Potentials -/

section AbelInversionAndPotential

/-- Odd half-profile `φ(z) = (√2 / (2π)) * z * ∫ v in 0..1, T((1 - v²) * z²)` solving the
symmetric Abel period equation for an energy-period function `T : ℝ → ℝ`. -/
noncomputable def abelHalfProfile (T : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Real.sqrt 2 / (2 * Real.pi)) * z * ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2)

/-- Unfolding equation for `abelHalfProfile`. -/
theorem abelHalfProfile_def (T : ℝ → ℝ) (z : ℝ) :
    abelHalfProfile T z =
      (Real.sqrt 2 / (2 * Real.pi)) * z * ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2) := rfl

/-- Pointwise evaluation equation for `abelHalfProfile`. -/
@[grind =] theorem abelHalfProfile_apply (T : ℝ → ℝ) (z : ℝ) :
    abelHalfProfile T z =
      (Real.sqrt 2 / (2 * Real.pi)) * z * ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2) := rfl

@[simp, grind =] theorem abelHalfProfile_zero (T : ℝ → ℝ) :
    abelHalfProfile T 0 = 0 := by simp [abelHalfProfile_def]

@[simp, grind =] theorem abelHalfProfile_neg (T : ℝ → ℝ) (z : ℝ) :
    abelHalfProfile T (-z) = -abelHalfProfile T z := by
  simp only [abelHalfProfile_def, neg_sq]; ring

/-- For every `T : ℝ → ℝ`, `abelHalfProfile T` is an odd function on `ℝ`. -/
theorem odd_abelHalfProfile (T : ℝ → ℝ) : Function.Odd (abelHalfProfile T) :=
  abelHalfProfile_neg T

private lemma wallis_beta_product_eq_pi_div_two (m : ℕ) :
    (2 * (m : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ m) *
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (2 * m)) = Real.pi / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hv_rec : (2 * (k : ℝ) + 3) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ (k + 1)) =
        (2 * (k : ℝ) + 2) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ k) := by
      let F : ℝ → ℝ := fun v ↦ v * (1 - v ^ 2) ^ (k + 1)
      let F' : ℝ → ℝ := fun v ↦
        (2 * (k : ℝ) + 3) * (1 - v ^ 2) ^ (k + 1) - (2 * (k : ℝ) + 2) * (1 - v ^ 2) ^ k
      have hFd : ∀ v, HasDerivAt F (F' v) v := fun v ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * v) v := by
          convert (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_pow 2 v) using 1; ring
        refine ((hasDerivAt_id' v).fun_mul (h1.pow (k + 1))).congr_deriv ?_
        dsimp [F']; push_cast; ring
      have hint1 : IntervalIntegrable (fun v : ℝ ↦ (2 * (k : ℝ) + 3) * (1 - v ^ 2) ^ (k + 1))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hint2 : IntervalIntegrable (fun v : ℝ ↦ (2 * (k : ℝ) + 2) * (1 - v ^ 2) ^ k)
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hFd v)
        (hint1.sub hint2)
      rw [show F 1 - F 0 = 0 by simp [F], intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      linarith
    have hsin_rec :
        (2 * (k : ℝ) + 2) * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (2 * k + 2)) =
          (2 * (k : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (2 * k)) := by
      rw [integral_sin_pow]
      simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, Real.cos_pi_div_two,
        mul_zero, sub_self, zero_div, zero_add]
      push_cast
      have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]
    rw [Nat.cast_add, Nat.cast_one, show 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring,
      show 2 * (k + 1) = 2 * k + 2 by omega, hv_rec]
    calc (2 * (k : ℝ) + 2) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ k) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k + 2))
        = (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ k) *
            ((2 * (k : ℝ) + 2) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k + 2))) := by
          ring
      _ = (2 * (k : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ k) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * k)) := by rw [hsin_rec]; ring
      _ = Real.pi / 2 := ih

private lemma hasFPowerSeriesOnBall_abelAux {T : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall T p 0 r) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (fun w : ℝ ↦ ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * w)) q 0 r ∧
      ∀ m : ℕ, q.coeff m = p.coeff m * ∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ m := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun v ↦ (1 - v ^ 2) • ContinuousLinearMap.id ℝ ℝ
  have hLc : Continuous L := (continuous_const.sub (continuous_id.pow 2)).smul continuous_const
  have hL1 : ∀ᵐ v : ℝ, v ∈ Set.uIoc (0 : ℝ) 1 → ‖L v‖ ≤ 1 :=
    Filter.Eventually.of_forall fun v hv ↦ by
      rw [uIoc_of_le zero_le_one, mem_Ioc] at hv
      have hv_sq : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      refine (L v).opNorm_le_bound zero_le_one fun u ↦ ?_
      simpa [L, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - v ^ 2)] using
        mul_le_of_le_one_left (norm_nonneg u) (by nlinarith [sq_nonneg v])
  have hq := hp.intervalIntegral_comp hLc.aestronglyMeasurable hL1
  refine ⟨fun m ↦ ∫ v in (0 : ℝ)..1, (p m).compContinuousLinearMap fun _ ↦ L v, ?_, fun m ↦ ?_⟩
  · simpa [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hq
  · let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply (𝕜 := ℝ) (E := fun _ : Fin m ↦ ℝ) (F := ℝ) (fun _ ↦ 1)
    have hcont_m : Continuous (fun v : ℝ ↦ (p m).compContinuousLinearMap fun _ ↦ L v) := by
      have hc := ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m ↦ ℝ) (fun _ ↦ ℝ) ℝ).cont.comp
        (continuous_pi fun _ ↦ continuous_id)).clm_apply (continuous_const (y := p m))
      exact hc.comp hLc
    have hev := (ev.intervalIntegral_comp_comm (hcont_m.intervalIntegrable (μ := volume) 0 1)).symm
    change ev (∫ v in (0 : ℝ)..1, (p m).compContinuousLinearMap fun _ ↦ L v) = _
    rw [hev]
    have hterm : (fun v : ℝ ↦ ev ((p m).compContinuousLinearMap fun _ ↦ L v)) =
        fun v : ℝ ↦ p.coeff m * (1 - v ^ 2) ^ m := by
      funext v
      dsimp only [ev, ContinuousMultilinearMap.apply_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, L]
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]; ring
    rw [hterm, intervalIntegral.integral_const_mul]

/-- If `T : ℝ → ℝ` is real-analytic at `0`, then `abelHalfProfile T` is real-analytic at `0`. -/
theorem analyticAt_abelHalfProfile {T : ℝ → ℝ} (hT : AnalyticAt ℝ T 0) :
    AnalyticAt ℝ (abelHalfProfile T) 0 := by
  obtain ⟨p, r, hp⟩ := hT
  obtain ⟨q, hq, _⟩ := hasFPowerSeriesOnBall_abelAux hp
  have hG : AnalyticAt ℝ (fun z : ℝ ↦ ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2)) 0 :=
    AnalyticAt.comp_of_eq (f := fun z : ℝ ↦ z ^ 2) hq.analyticAt (analyticAt_id.pow 2) (by simp)
  rw [show abelHalfProfile T = fun z : ℝ ↦
      ((Real.sqrt 2 / (2 * Real.pi)) * z) * ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2) from
    funext (abelHalfProfile_def T)]
  exact (analyticAt_const.mul analyticAt_id).mul hG

/-- If `T : ℝ → ℝ` is real-analytic at `0`, then
`deriv (abelHalfProfile T) 0 = (Real.sqrt 2 / (2 * Real.pi)) * T 0`. -/
theorem deriv_abelHalfProfile_zero {T : ℝ → ℝ} (hT : AnalyticAt ℝ T 0) :
    deriv (abelHalfProfile T) 0 = (Real.sqrt 2 / (2 * Real.pi)) * T 0 := by
  obtain ⟨p, r, hp⟩ := hT
  obtain ⟨q, hq, _⟩ := hasFPowerSeriesOnBall_abelAux hp
  let G : ℝ → ℝ := fun z ↦ ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * z ^ 2)
  have hG_an : AnalyticAt ℝ G 0 :=
    AnalyticAt.comp_of_eq (f := fun z : ℝ ↦ z ^ 2) hq.analyticAt (analyticAt_id.pow 2) (by simp)
  have hd1 : HasDerivAt (fun z : ℝ ↦ (Real.sqrt 2 / (2 * Real.pi)) * z)
      (Real.sqrt 2 / (2 * Real.pi)) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2 / (2 * Real.pi))
  have hd := hd1.fun_mul hG_an.differentiableAt.hasDerivAt
  have hfn : (fun z : ℝ ↦ ((Real.sqrt 2 / (2 * Real.pi)) * z) * G z) = abelHalfProfile T :=
    funext fun z ↦ (abelHalfProfile_def T z).symm
  rw [hfn] at hd
  have hG0 : G 0 = T 0 := by simp [G]
  rw [hd.deriv, hG0]; ring

private lemma abs_coeff_le_norm (q : FormalMultilinearSeries ℝ ℝ ℝ) (m : ℕ) :
    |q.coeff m| ≤ ‖q m‖ := by
  have h := (q m).le_opNorm (fun _ : Fin m ↦ (1 : ℝ))
  simp only [Finset.prod_const_one, norm_one, mul_one] at h
  rwa [FormalMultilinearSeries.coeff, ← Real.norm_eq_abs]

private lemma hasSum_abel_combo_and_summable {G : ℝ → ℝ}
    {q : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hq : HasFPowerSeriesOnBall G q 0 r) {E : ℝ} (hE_pos : 0 < E)
    (hE_eball : E ∈ Metric.eball (0 : ℝ) r) :
    (∀ w : ℝ, |w| ≤ E →
      HasSum (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * q.coeff m * w ^ m) (G w + 2 * w * deriv G w)) ∧
    Summable (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * |q.coeff m| * E ^ m) := by
  have hE_rad : (‖E‖₊ : ℝ≥0∞) < q.radius := by
    have h1 : E ∈ Metric.eball (0 : ℝ) q.radius := Metric.eball_subset_eball hq.r_le hE_eball
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using h1
  refine ⟨fun w hw_le ↦ ?_, ?_⟩
  · have hw_eball : w ∈ Metric.eball (0 : ℝ) r := by
      simp only [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        abs_of_pos hE_pos] at hE_eball ⊢
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hw_le) hE_eball
    have hsum1 : HasSum (fun m : ℕ ↦ q.coeff m * w ^ m) (G w) := by
      have hs := hq.hasSum hw_eball; rw [zero_add] at hs
      exact hs.congr_fun fun m ↦ by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    have hsum_fd := hq.fderiv.hasSum hw_eball; rw [zero_add] at hsum_fd
    have hsum_ev := (ContinuousLinearMap.apply ℝ ℝ w).hasSum hsum_fd
    have hfd_w : (fderiv ℝ G w) w = w * deriv G w := by
      rw [(hq.analyticOnNhd w hw_eball).differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    rw [ContinuousLinearMap.apply_apply, hfd_w] at hsum_ev
    have hsum_ev' : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * q.coeff (n + 1) * w ^ (n + 1))
        (w * deriv G w) := by
      refine hsum_ev.congr_fun fun n ↦ ?_
      dsimp only [ContinuousLinearMap.apply_apply]
      rw [q.derivSeries_apply_diag n w, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul]; ring
    have hsum_shift : HasSum (fun m : ℕ ↦ (m : ℝ) * q.coeff m * w ^ m) (w * deriv G w) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
        Nat.cast_add, Nat.cast_one]
      exact hsum_ev'
    rw [mul_assoc]
    exact (hsum1.add (hsum_shift.mul_left 2)).congr_fun fun m ↦ by ring
  · let q1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries
    have hq1_rad : (‖E‖₊ : ℝ≥0∞) < q1.radius := by
      have hle1 : q.derivSeries.radius ≤ q1.radius :=
        FormalMultilinearSeries.radius_le_of_le fun n ↦
          (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans <|
            mul_le_of_le_one_left (norm_nonneg _) <|
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simpa using f.le_opNorm 1
      exact lt_of_lt_of_le hE_rad (q.radius_le_radius_derivSeries.trans hle1)
    have hs0 : Summable (fun m : ℕ ↦ |q.coeff m| * E ^ m) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hE_pos.le m))
        (fun m ↦ by
          have hEn : E ^ m = ‖E‖ ^ m := by rw [Real.norm_eq_abs, abs_of_pos hE_pos]
          rw [hEn]
          exact mul_le_mul_of_nonneg_right (abs_coeff_le_norm q m) (by positivity))
        (q.summable_norm_mul_pow hE_rad)
    have hs1_shift : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |q.coeff (n + 1)| * E ^ (n + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((q1.summable_norm_mul_pow hq1_rad).mul_right E)
      have hcoeff1 : q1.coeff n = ((n : ℝ) + 1) * q.coeff (n + 1) := by
        change (q.derivSeries.coeff n) 1 = _; simp [nsmul_eq_mul, q.derivSeries_coeff_one n]
      have hle := abs_coeff_le_norm q1 n
      rw [hcoeff1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hE_pos.le (n + 1))
      simpa [Real.norm_eq_abs, abs_of_pos hE_pos, pow_succ, mul_assoc] using hmul
    have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * |q.coeff m| * E ^ m) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hs1_shift)
    exact (hs0.add (hs1.mul_left 2)).congr fun m ↦ by ring

/-- Power-series Abel inversion identity: for any `T : ℝ → ℝ` real-analytic at `0`, there exists
`E₁ > 0` such that `T` is real-analytic on `Ioo (-E₁) E₁` and for all `E ∈ Ioo 0 E₁`,
`2 * Real.sqrt 2 * ∫ θ in 0..(π / 2), deriv (abelHalfProfile T) (√E * sin θ) = T E`. -/
theorem exists_abelHalfProfile_period_integral_eq {T : ℝ → ℝ} (hT : AnalyticAt ℝ T 0) :
    ∃ E₁ > 0, AnalyticOnNhd ℝ T (Ioo (-E₁) E₁) ∧
      ∀ E ∈ Ioo 0 E₁,
        2 * Real.sqrt 2 *
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            deriv (abelHalfProfile T) (Real.sqrt E * Real.sin θ)) = T E := by
  obtain ⟨p, r, hp⟩ := hT
  obtain ⟨q, hq, hq_coeff⟩ := hasFPowerSeriesOnBall_abelAux hp
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  set E₁ : ℝ := (δ : ℝ)
  have hE₁_pos : 0 < E₁ := by exact_mod_cast hδ_pos
  have hE₁_lt_r : ENNReal.ofReal E₁ < r := by simpa [E₁] using hδ_lt
  have hIoo_eball : ∀ w ∈ Ioo (-E₁) E₁, w ∈ Metric.eball (0 : ℝ) r := fun w hw ↦ by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact lt_trans (ENNReal.ofReal_lt_ofReal_iff hE₁_pos |>.mpr (abs_lt.mpr hw)) hE₁_lt_r
  have hT_an : AnalyticOnNhd ℝ T (Ioo (-E₁) E₁) := fun w hw ↦ hp.analyticOnNhd w (hIoo_eball w hw)
  let G : ℝ → ℝ := fun w ↦ ∫ v in (0 : ℝ)..1, T ((1 - v ^ 2) * w)
  have hG_an : ∀ w ∈ Ioo (-E₁) E₁, AnalyticAt ℝ G w :=
    fun w hw ↦ hq.analyticOnNhd w (hIoo_eball w hw)
  set C₀ : ℝ := Real.sqrt 2 / (2 * Real.pi)
  have hderiv_φ : ∀ z : ℝ, z ^ 2 ∈ Ioo (-E₁) E₁ →
      deriv (abelHalfProfile T) z = C₀ * (G (z ^ 2) + 2 * z ^ 2 * deriv G (z ^ 2)) :=
    fun z hz ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ C₀ * u) C₀ z := by
        simpa using (hasDerivAt_id' z).const_mul C₀
      have hd2 : HasDerivAt (fun u : ℝ ↦ G (u ^ 2)) (deriv G (z ^ 2) * (2 * z)) z := by
        have hsqd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * z) z := by
          convert (hasDerivAt_id' z).pow 2 using 1; ring
        exact HasDerivAt.comp (h₂ := G) (h := fun u : ℝ ↦ u ^ 2) z
          (hG_an (z ^ 2) hz).differentiableAt.hasDerivAt hsqd
      have hd := hd1.fun_mul hd2
      have hfn : (fun u : ℝ ↦ (C₀ * u) * G (u ^ 2)) = abelHalfProfile T :=
        funext fun u ↦ (abelHalfProfile_def T u).symm
      rw [hfn] at hd; rw [hd.deriv]; ring
  refine ⟨E₁, hE₁_pos, hT_an, fun E hE ↦ ?_⟩
  have hE_eball : E ∈ Metric.eball (0 : ℝ) r := hIoo_eball E ⟨by linarith [hE.1], hE.2⟩
  obtain ⟨hhasSum_G_combo, hsum_base⟩ := hasSum_abel_combo_and_summable hq hE.1 hE_eball
  have hsum_dom : Summable (fun m : ℕ ↦ |C₀| * (2 * (m : ℝ) + 1) * |q.coeff m| * E ^ m) :=
    (hsum_base.mul_left |C₀|).congr fun m ↦ by ring
  let F_term : ℕ → ℝ → ℝ := fun m θ ↦
    C₀ * (2 * (m : ℝ) + 1) * q.coeff m * E ^ m * (Real.sin θ) ^ (2 * m)
  have hhasSum_int : HasSum (fun m : ℕ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F_term m θ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        deriv (abelHalfProfile T) (Real.sqrt E * Real.sin θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ |C₀| * (2 * (m : ℝ) + 1) * |q.coeff m| * E ^ m)
      (fun m ↦ Continuous.aestronglyMeasurable (by dsimp [F_term]; fun_prop))
      (fun m ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hsum_dom) intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    · dsimp [F_term]
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1),
        abs_of_pos (pow_pos hE.1 m), abs_pow]
      have hEp : 0 ≤ E ^ m := pow_nonneg hE.1.le m
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))
    · set z : ℝ := Real.sqrt E * Real.sin θ
      have hz_sq : z ^ 2 = E * (Real.sin θ) ^ 2 := by
        dsimp [z]; rw [mul_pow, Real.sq_sqrt hE.1.le]
      have hsin_sq : (Real.sin θ) ^ 2 ≤ 1 := by
        have h := Real.abs_sin_le_one θ; nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ)]
      have hz_nonneg : 0 ≤ E * (Real.sin θ) ^ 2 := mul_nonneg hE.1.le (sq_nonneg _)
      have hz_le : |z ^ 2| ≤ E := by
        rw [hz_sq, abs_of_nonneg hz_nonneg]; exact mul_le_of_le_one_right hE.1.le hsin_sq
      rw [hderiv_φ z (abs_lt.mp (lt_of_le_of_lt hz_le hE.2))]
      refine ((hhasSum_G_combo (z ^ 2) hz_le).mul_left C₀).congr_fun fun m ↦ ?_
      dsimp [F_term]; rw [hz_sq, mul_pow, ← pow_mul]; ring
  have hhasSum_T : HasSum (fun m : ℕ ↦ p.coeff m * E ^ m) (T E) := by
    have hs := hp.hasSum hE_eball; rw [zero_add] at hs
    exact hs.congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  refine ((hhasSum_int.mul_left (2 * Real.sqrt 2)).congr_fun fun m ↦ ?_).unique hhasSum_T
  dsimp [F_term]; rw [intervalIntegral.integral_const_mul, hq_coeff m]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2C₀ : 2 * Real.sqrt 2 * C₀ = 2 / Real.pi := by
    dsimp [C₀]
    rw [show 2 * Real.sqrt 2 * (Real.sqrt 2 / (2 * Real.pi)) = (Real.sqrt 2) ^ 2 / Real.pi by ring,
      hs2]
  symm
  calc 2 * Real.sqrt 2 *
        (C₀ * (2 * (m : ℝ) + 1) * (p.coeff m * ∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ m) * E ^ m *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m))
      = (2 * Real.sqrt 2 * C₀) * p.coeff m * E ^ m *
          ((2 * (m : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (1 - v ^ 2) ^ m) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m))) := by ring
    _ = (2 / Real.pi) * p.coeff m * E ^ m * (Real.pi / 2) := by
          rw [h2C₀, wallis_beta_product_eq_pi_div_two m]
    _ = p.coeff m * E ^ m := by field_simp [Real.pi_ne_zero]

/-- Solution of the analytic inverse potential problem: for any `T : ℝ → ℝ` real-analytic at `0`
with `0 < T 0`, there exist an even function `V : ℝ → ℝ` real-analytic at `0` with `V 0 = 0`,
`deriv V 0 = 0`, and `0 < deriv (deriv V) 0 = iteratedDeriv 2 V 0`, its positive branch inverse
`V_pos_inv`, open neighborhoods `U_Y ⊆ Ω_Y` of `(0, 0)`, and `E₁ > 0` such that `(0, 0)` is a
non-degenerate planar center of `potentialVectorField V` in `Ω_Y`, and every `q ∈ U_Y \ {(0, 0)}`
has `potentialHamiltonian V q ∈ Ioo 0 E₁` and minimal period `T (potentialHamiltonian V q)`. -/
theorem exists_potential_of_analytic_period {T : ℝ → ℝ}
    (hT : AnalyticAt ℝ T 0) (hT0 : 0 < T 0) :
    ∃ V V_pos_inv : ℝ → ℝ, ∃ Ω_Y U_Y : Set (ℝ × ℝ), ∃ E₁ > 0,
      AnalyticAt ℝ V 0 ∧ Function.Even V ∧ V 0 = 0 ∧ deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧ 0 < iteratedDeriv 2 V 0 ∧
      IsOpen Ω_Y ∧ (0, 0) ∈ Ω_Y ∧ IsOpen U_Y ∧ U_Y ⊆ Ω_Y ∧ (0, 0) ∈ U_Y ∧
      AnalyticOnNhd ℝ (potentialVectorField V) Ω_Y ∧
      IsNonDegeneratePlanarCenter (potentialVectorField V) Ω_Y (0, 0) ∧
      AnalyticOnNhd ℝ T (Ioo (-E₁) E₁) ∧
      (∀ q ∈ U_Y, q ≠ (0, 0) →
        potentialHamiltonian V q ∈ Ioo 0 E₁ ∧
          centerPeriodFun (potentialVectorField V) Ω_Y q = T (potentialHamiltonian V q)) ∧
      (∀ E ∈ Ioo 0 E₁,
        0 < V_pos_inv E ∧ V (V_pos_inv E) = E ∧
          IntervalIntegrable (fun s ↦ deriv V_pos_inv s / Real.sqrt (E - s)) volume 0 E ∧
          2 * Real.sqrt 2 * (∫ s in (0 : ℝ)..E, deriv V_pos_inv s / Real.sqrt (E - s)) = T E) := by
  let φ := abelHalfProfile T
  have hφ_an : AnalyticAt ℝ φ 0 := analyticAt_abelHalfProfile hT
  have hφ_odd : ∀ z, φ (-z) = -φ z := abelHalfProfile_neg T
  have hφ'_pos : 0 < deriv φ 0 := by
    rw [deriv_abelHalfProfile_zero hT]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr two_pos) Real.two_pi_pos) hT0
  obtain ⟨z₀, hz₀, x₀, hx₀, ψ, Ψ_morse, _, _, hψ0, _, _, _, hV_an, hV_even, hV0, hdV0, _, _,
    hddV0_pos, hitV0_pos, hcenter, hΨ_src, _, hΨ_apply, _, hΨ_ham, _, hmorse_per⟩ :=
    exists_morsePotential_centerPeriod hφ_an hφ_odd hφ'_pos
  obtain ⟨E_T, hE_T_pos, hT_an_ET, habel_T⟩ := exists_abelHalfProfile_period_integral_eq hT
  let V : ℝ → ℝ := fun x ↦ (ψ x) ^ 2
  let V_pos_inv : ℝ → ℝ := fun E ↦ φ (Real.sqrt E)
  let Ω_Y : Set (ℝ × ℝ) := Ioo (-x₀) x₀ ×ˢ Set.univ
  set E₁ : ℝ := min (z₀ ^ 2) E_T
  have hE₁_pos : 0 < E₁ := lt_min (sq_pos_of_pos hz₀) hE_T_pos
  have hΩ_open : IsOpen Ω_Y := isOpen_Ioo.prod isOpen_univ
  have h0_Ω : ((0 : ℝ), (0 : ℝ)) ∈ Ω_Y := ⟨⟨by linarith, hx₀⟩, trivial⟩
  let U_Y : Set (ℝ × ℝ) := {q ∈ Ω_Y | potentialHamiltonian V q < E₁}
  have hH_cont : ContinuousOn (potentialHamiltonian V) Ω_Y := by
    rw [show potentialHamiltonian V = fun r : ℝ × ℝ ↦ r.2 ^ 2 / 2 + V r.1 from
      funext (potentialHamiltonian_apply V)]
    exact ((continuousOn_snd.pow 2).div_const 2).add
      (hV_an.continuousOn.comp continuousOn_fst fun _ h ↦ h.1)
  have hU_open : IsOpen U_Y := hH_cont.isOpen_inter_preimage hΩ_open isOpen_Iio
  have h0_U : ((0 : ℝ), (0 : ℝ)) ∈ U_Y := by
    refine ⟨h0_Ω, ?_⟩
    rw [potentialHamiltonian_apply]; dsimp [V] at hV0 ⊢; linarith
  refine ⟨V, V_pos_inv, Ω_Y, U_Y, E₁, hE₁_pos, hV_an 0 ⟨by linarith, hx₀⟩, hV_even, hV0, hdV0,
    hddV0_pos, hitV0_pos, hΩ_open, h0_Ω, hU_open, fun _ h ↦ h.1, h0_U,
    analyticOnNhd_potentialVectorField hV_an, hcenter,
    hT_an_ET.mono (fun e he ↦ ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) he.1,
      lt_of_lt_of_le he.2 (min_le_right _ _)⟩),
    fun q hqU hqne ↦ ?_, fun E hE ↦ ?_⟩
  · have hqΩ : q ∈ Ω_Y := hqU.1
    have hHq_pos : 0 < potentialHamiltonian V q := by
      rw [hΨ_ham q hqΩ]
      by_contra hle
      have hsq0 : (Ψ_morse q).1 ^ 2 + (Ψ_morse q).2 ^ 2 = 0 :=
        le_antisymm (by linarith [not_lt.mp hle]) (by positivity)
      have hΨq0 : Ψ_morse q = (0, 0) :=
        Prod.ext (by nlinarith [sq_nonneg (Ψ_morse q).1, sq_nonneg (Ψ_morse q).2])
          (by nlinarith [sq_nonneg (Ψ_morse q).1, sq_nonneg (Ψ_morse q).2])
      have hΨ00 : Ψ_morse (0, 0) = (0, 0) := by rw [hΨ_apply, hψ0, mul_zero]
      exact hqne (Ψ_morse.injOn (hΨ_src.symm ▸ hqΩ) (hΨ_src.symm ▸ h0_Ω) (hΨq0.trans hΨ00.symm))
    have hHq_z₀ : potentialHamiltonian V q ∈ Ioo 0 (z₀ ^ 2) :=
      ⟨hHq_pos, lt_of_lt_of_le hqU.2 (min_le_left _ _)⟩
    have hHq_ET : potentialHamiltonian V q ∈ Ioo 0 E_T :=
      ⟨hHq_pos, lt_of_lt_of_le hqU.2 (min_le_right _ _)⟩
    obtain ⟨_, _, hτ_eq, _, _, _, _, hq_per⟩ := hmorse_per (potentialHamiltonian V q) hHq_z₀
    rw [(hq_per q hqΩ rfl).2, hτ_eq, habel_T (potentialHamiltonian V q) hHq_ET]
    exact ⟨⟨hHq_pos, hqU.2⟩, rfl⟩
  · have hE_z₀ : E ∈ Ioo 0 (z₀ ^ 2) := ⟨hE.1, lt_of_lt_of_le hE.2 (min_le_left _ _)⟩
    have hE_ET : E ∈ Ioo 0 E_T := ⟨hE.1, lt_of_lt_of_le hE.2 (min_le_right _ _)⟩
    obtain ⟨_, _, _, hVinv_mem, hV_Vinv, habel_int, habel_eq, _⟩ := hmorse_per E hE_z₀
    exact ⟨hVinv_mem.1, hV_Vinv, habel_int, habel_eq.trans (habel_T E hE_ET)⟩

/-- Specialization of the inverse potential construction to a rotational normal form
`rotationalVectorField f` (`AnalyticAt ℝ f 0`, `0 < f 0`): constructs the local energy inverse
`F_inv` of `rotationalEnergyPrimitive f`, its energy-period function `T(E) = π * deriv F_inv E`,
and an even real-analytic potential `V` with `V 0 = deriv V 0 = 0 < iteratedDeriv 2 V 0` whose
potential Hamiltonian center at `(0, 0)` has the same energy-parameterized period function `T(E)`.
-/
theorem exists_potential_with_rotational_period {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ E₁ > 0, ∃ F_inv V V_pos_inv : ℝ → ℝ, ∃ Ω_Y U_Y : Set (ℝ × ℝ),
      let F := rotationalEnergyPrimitive f
      let H_X := rotationalHamiltonian f
      let H_Y := potentialHamiltonian V
      let T : ℝ → ℝ := fun E ↦ Real.pi * deriv F_inv E
      AnalyticOnNhd ℝ F_inv (Ioo (-E₁) E₁) ∧ F_inv 0 = 0 ∧
      (∀ E ∈ Ioo (-E₁) E₁, F (F_inv E) = E) ∧ AnalyticOnNhd ℝ T (Ioo (-E₁) E₁) ∧ 0 < T 0 ∧
      (∀ E ∈ Ioo (-E₁) E₁,
        T E = Real.pi / deriv F (F_inv E) ∧ T E = 2 * Real.pi / f (F_inv E)) ∧
      (∀ Ω : Set (ℝ × ℝ), IsOpen Ω → (0, 0) ∈ Ω →
        ∀ᶠ q in 𝓝[≠] (0, 0),
          H_X q ∈ Ioo 0 E₁ ∧ centerPeriodFun (rotationalVectorField f) Ω q = T (H_X q)) ∧
      AnalyticAt ℝ V 0 ∧ Function.Even V ∧ V 0 = 0 ∧ deriv V 0 = 0 ∧
      0 < deriv (deriv V) 0 ∧ 0 < iteratedDeriv 2 V 0 ∧
      IsOpen Ω_Y ∧ (0, 0) ∈ Ω_Y ∧ IsOpen U_Y ∧ U_Y ⊆ Ω_Y ∧ (0, 0) ∈ U_Y ∧
      AnalyticOnNhd ℝ (potentialVectorField V) Ω_Y ∧
      IsNonDegeneratePlanarCenter (potentialVectorField V) Ω_Y (0, 0) ∧
      (∀ q ∈ U_Y, q ≠ (0, 0) →
        H_Y q ∈ Ioo 0 E₁ ∧ centerPeriodFun (potentialVectorField V) Ω_Y q = T (H_Y q)) ∧
      (∀ E ∈ Ioo 0 E₁,
        0 < V_pos_inv E ∧ V (V_pos_inv E) = E ∧
          IntervalIntegrable (fun s ↦ deriv V_pos_inv s / Real.sqrt (E - s)) volume 0 E ∧
          2 * Real.sqrt 2 * (∫ s in (0 : ℝ)..E, deriv V_pos_inv s / Real.sqrt (E - s)) = T E) := by
  obtain ⟨E₀, hE₀, _, _, F_inv, hFinv_an, hFinv_0, hFinv_right, _, hT_an, _, _, _, hT0_pos,
    hT_eq, hrot_per⟩ := exists_analytic_energyPeriod_rotational hf hf0
  let T : ℝ → ℝ := fun E ↦ Real.pi * deriv F_inv E
  obtain ⟨V, V_pos_inv, Ω_Y, U_Y', E₁', hE₁', hV_an, hV_even, hV0, hdV0, hddV0, hitV0,
    hΩ_open, h0_Ω, hU'_open, hU'_sub, h0_U', hY_an, hY_center, _, hY_per, hY_abel⟩ :=
    exists_potential_of_analytic_period (hT_an 0 ⟨by linarith, hE₀⟩) hT0_pos
  set E₁ : ℝ := min E₀ E₁'
  have hE₁_pos : 0 < E₁ := lt_min hE₀ hE₁'
  have hsub_E₀ : Ioo (-E₁) E₁ ⊆ Ioo (-E₀) E₀ := fun e he ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) he.1, lt_of_lt_of_le he.2 (min_le_left _ _)⟩
  let W_V : Set (ℝ × ℝ) := U_Y' ∩ {q : ℝ × ℝ | AnalyticAt ℝ V q.1}
  have hWV_open : IsOpen W_V :=
    hU'_open.inter ((isOpen_analyticAt ℝ V).preimage continuous_fst)
  have hH_Y_cont : ContinuousOn (potentialHamiltonian V) W_V := by
    rw [show potentialHamiltonian V = fun r : ℝ × ℝ ↦ r.2 ^ 2 / 2 + V r.1 from
      funext (potentialHamiltonian_apply V)]
    refine ((continuousOn_snd.pow 2).div_const 2).add fun q hq ↦ ?_
    exact (hq.2.continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  let U_Y : Set (ℝ × ℝ) := {q ∈ W_V | potentialHamiltonian V q < E₁}
  have hU_open : IsOpen U_Y := hH_Y_cont.isOpen_inter_preimage hWV_open isOpen_Iio
  have h0_U : ((0 : ℝ), (0 : ℝ)) ∈ U_Y :=
    ⟨⟨h0_U', hV_an⟩, by rw [potentialHamiltonian_apply, hV0]; linarith⟩
  refine ⟨E₁, hE₁_pos, F_inv, V, V_pos_inv, Ω_Y, U_Y,
    hFinv_an.mono hsub_E₀, hFinv_0, fun e he ↦ hFinv_right e (hsub_E₀ he),
    hT_an.mono hsub_E₀, hT0_pos, fun e he ↦ hT_eq e (hsub_E₀ he),
    fun Ω hΩ h0Ω ↦ ?_,
    hV_an, hV_even, hV0, hdV0, hddV0, hitV0,
    hΩ_open, h0_Ω, hU_open, fun _ h ↦ hU'_sub h.1.1, h0_U,
    hY_an, hY_center,
    fun q hqU hqne ↦ ⟨⟨(hY_per q hqU.1.1 hqne).1.1, hqU.2⟩, (hY_per q hqU.1.1 hqne).2⟩,
    fun E hE ↦ hY_abel E ⟨hE.1, lt_of_lt_of_le hE.2 (min_le_right _ _)⟩⟩
  have hHX_tend : Tendsto (rotationalHamiltonian f) (𝓝[≠] (0, 0)) (𝓝 0) := by
    simpa [rotationalHamiltonian_apply] using
      (analyticAt_rotationalHamiltonian hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hrot_per Ω hΩ h0Ω,
    hHX_tend.eventually (Iio_mem_nhds hE₁_pos)] with q hq hlt
  exact ⟨⟨hq.1.1, hlt⟩, hq.2⟩

end AbelInversionAndPotential

end Papers.arxiv_2404_02036
