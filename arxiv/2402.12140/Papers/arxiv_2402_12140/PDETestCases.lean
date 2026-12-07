module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v4), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ModifiedShuOsher

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PDE Convergence Norms, Test Cases, and SSP Separation

Formalization of Section 8 Item 1 (`\label{item:BurgersNon}`), Section 10
(`\label{sec:ResultsStrictlyConvexSpectra}`), and Appendix B Item 1 (`\label{item:Burgers}`) of
*Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations*
(`arXiv:2402.12140v4`, `manuscript.tex`), reusing
`ModifiedShuOsherTableau`, `ModifiedShuOsherTableau.step_convex_le_of_hasSSPCoeff`,
`shuOsherRK3Modified`, `forwardEulerStep`, and `ButcherTableau.IsOrderTwo`.

## Main declarations

- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - Convergence norms (`\label{eq:L1Norm}`): `linftyErrorOn`, `linftyErrorOn_def`,
    `linftyErrorOn_nonneg`, `le_linftyErrorOn`, `linftyErrorOn_le`,
    `linftyErrorOn_univ_id_zero`, `weightedL1Error`, `weightedL1Error_def`,
    `weightedL1Error_nonneg`, `weightedL1Error_le_linftyErrorOn`, `volume_real_Icc_neg_five_five`.
  - 1D Linear Advection (`\label{subsec:1D_Adv_Gauss}`, `\label{eq:AdvEq}`): `advectionGaussian`,
    `advectionGaussian_def`, `advectionGaussian_pos`, `advectionGaussian_zero_time`,
    `hasDerivAt_advectionGaussian_time`, `hasDerivAt_advectionGaussian_space`,
    `advectionGaussian_solves_advEq`.
  - 2D Linearized Euler (`\label{eq:2DLinEuler}`, `\label{eq:2DLinEuler_IC}`):
    `linearizedEulerFluxX`, `linearizedEulerFluxX_def`, `linearizedEulerFluxY`,
    `linearizedEulerFluxY_def`, `linearizedEulerLHS`, `linearizedEulerLHS_def`,
    `linearizedEulerSol`, `linearizedEulerSol_def`, `linearizedEulerPaperSource`,
    `linearizedEulerPaperSource_def`, `linearizedEulerRepairedSource`,
    `linearizedEulerRepairedSource_def`, `linearizedEuler_repairedSource_eq`,
    `erratum_linearizedEulerSource_counterexample`.
  - Burgers' equation & SSP separation (`\label{item:BurgersNon}`, `\label{eq:BurgersEqSourceTerm}`,
    `\label{eq:BurgersSourceTermManufacturedSol}`, `\label{item:Burgers}`): `burgersFlux`,
    `burgersFlux_def`, `burgersRiemannIC`, `burgersRiemannIC_def`,
    `erratum_burgersRiemannIC_branch_overlap`, `burgersRiemann_rankineHugoniot`,
    `burgersRiemann_laxEntropy`, `burgersManufacturedSol`,
    `burgersManufacturedSol_def`, `burgersManufacturedSource`, `burgersManufacturedSource_def`,
    `burgersManufacturedSol_solves_pde`, `burgersManufacturedSol_periodic`,
    `burgersManufacturedSol_mem_Icc`, `burgersBreakingIC`, `burgersBreakingIC_def`,
    `neg_two_pi_le_deriv_burgersBreakingIC`, `deriv_burgersBreakingIC_half`,
    `periodicTotalVariation`, `periodicTotalVariation_def`, `periodicTotalVariation_nonneg`,
    `periodicTotalVariation_const`, `convexOn_periodicTotalVariation`, `upwindPeriodicAdvection`,
    `upwindPeriodicAdvection_def`, `upwindPeriodicAdvection_apply`,
    `periodicTotalVariation_forwardEulerStep_upwind_le`, `step_periodicTotalVariation_le`,
    `shuOsherRK3Modified_step_periodicTotalVariation_le`, `nonSSPOrderTwoModifiedTableau`,
    `nonSSPOrderTwoModifiedTableau_def`, `nonSSPOrderTwoModifiedTableau_isExplicit`,
    `nonSSPOrderTwoModifiedTableau_hasRowSumOne`, `nonSSPOrderTwoModifiedTableau_isOrderTwo`,
    `not_nonSSPOrderTwoModifiedTableau_hasSSPCoeff`, `burgers_nonSSP_tv_increase_witness`.
  - 2D Compressible Euler vortex (`\label{subsec:2DCEEIsentropicVortexAdv}`,
    `\label{eq:EulerEqs}`–`\label{eq:IsentropicVortexPressure}`): `eulerTotalEnergyPaper`,
    `eulerTotalEnergyPaper_def`, `eulerTotalEnergyStd`, `eulerTotalEnergyStd_def`,
    `eulerPressureFromConserved`, `eulerPressureFromConserved_def`,
    `erratum_eulerTotalEnergy_eos_mismatch`, `isovortexGaussian`, `isovortexGaussian_def`,
    `isovortexBase`, `isovortexBase_def`, `isovortex_base_pos`, `isovortexDensity`,
    `isovortexDensity_def`, `isovortexPressure`, `isovortexPressure_def`, `isovortexPaperVel`,
    `isovortexPaperVel_def`, `isovortexRepairedVel`, `isovortexRepairedVel_def`,
    `compressibleEulerFluxX`, `compressibleEulerFluxX_def`, `compressibleEulerFluxY`,
    `compressibleEulerFluxY_def`, `compressibleEulerResidual`, `compressibleEulerResidual_def`,
    `isovortexPaperState`, `isovortexPaperState_def`, `isovortexRepairedState`,
    `isovortexRepairedState_def`, `erratum_isovortex_radialVel_continuity`,
    `isovortex_repaired_solves_compressibleEuler`.

## Source correspondence & errata

- Sec. 8 (`\label{item:BurgersNon}`, line 1055), Sec. 10 (lines 1343–1703), App. B Item 1
  (`\label{item:Burgers}`).
- Erratum 1 (line 1055): second branch of `u₀(x)` writes `x ≥ 0` overlapping `x < 0.5`; intended
  split is `x ≥ 0.5` (`burgersRiemannIC`, `erratum_burgersRiemannIC_branch_overlap`).
- Erratum 2 (lines 1461–1465): printed source `s` for `\label{eq:2DLinEuler}` misses
  `-2 sin(2π t) sin(2π y)` in rows 0, 3, flips sign in row 1, and misses `2 cos(2π t) cos(2π y)`
  with flipped `sin` sign in row 2 (`erratum_linearizedEulerSource_counterexample`).
- Erratum 3 (line 1632 vs 1922): writes `E = ρ (p/(γ-1) + |v|^2/2)` instead of
  `p/(γ-1) + ρ |v|^2/2` (`erratum_eulerTotalEnergy_eos_mismatch`).
- Erratum 4 (line 1654): writes `M^2` instead of `\mathrm{Ma}_\infty^2` (`2 / 5`).
- Erratum 5 (line 1660): writes radial velocity `v_∞ + (I g/(2π R)) c` instead of rotational
  `v_∞ + (I g/(2π R)) (-c_y, c_x)` (`erratum_isovortex_radialVel_continuity`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

namespace NumericalAnalysis

section PrivateHelpers

private lemma hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') x := hf.add hg

private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := hf.mul hg

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ -(f t)) (-f') x := hf.neg

private lemma hasDerivAt_sin_linear (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * (t + b))) (a * Real.cos (a * (x + b))) x :=
  ((((hasDerivAt_id' x).add_const b).const_mul a).sin).congr_deriv (by ring)

private lemma hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * (t + b))) (-a * Real.sin (a * (x + b))) x :=
  ((((hasDerivAt_id' x).add_const b).const_mul a).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_pi (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  simpa using hasDerivAt_sin_linear (2 * Real.pi) 0 x

private lemma hasDerivAt_cos_two_pi (x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * t))
      (-2 * Real.pi * Real.sin (2 * Real.pi * x)) x := by
  simpa using hasDerivAt_cos_linear (2 * Real.pi) 0 x

end PrivateHelpers

/-! ### Convergence Error Norms (`\label{eq:L1Norm}`) -/

section ConvergenceNorms

/-- `L^∞` error norm on `Ω : Set α`: `sup_{x ∈ Ω} |uNum x - uExact x|`. -/
noncomputable def linftyErrorOn {α : Type*} (Ω : Set α) (uNum uExact : α → ℝ) : ℝ :=
  sSup ((fun x ↦ |uNum x - uExact x|) '' Ω)

/-- Definitional unfolding of `linftyErrorOn`. -/
lemma linftyErrorOn_def {α : Type*} (Ω : Set α) (uNum uExact : α → ℝ) :
    linftyErrorOn Ω uNum uExact = sSup ((fun x ↦ |uNum x - uExact x|) '' Ω) := rfl

/-- Non-negativity of `linftyErrorOn` on a nonempty domain with bounded error image. -/
theorem linftyErrorOn_nonneg {α : Type*} {Ω : Set α} (hΩ : Ω.Nonempty) {uNum uExact : α → ℝ}
    (hbdd : BddAbove ((fun x ↦ |uNum x - uExact x|) '' Ω)) :
    0 ≤ linftyErrorOn Ω uNum uExact := by
  obtain ⟨x, hx⟩ := hΩ; exact (abs_nonneg _).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Pointwise bound `|uNum x - uExact x| ≤ linftyErrorOn Ω uNum uExact` for `x ∈ Ω`. -/
theorem le_linftyErrorOn {α : Type*} {Ω : Set α} {uNum uExact : α → ℝ}
    (hbdd : BddAbove ((fun x ↦ |uNum x - uExact x|) '' Ω)) {x : α} (hx : x ∈ Ω) :
    |uNum x - uExact x| ≤ linftyErrorOn Ω uNum uExact :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound `linftyErrorOn Ω uNum uExact ≤ C` from uniform pointwise bounds on nonempty `Ω`. -/
theorem linftyErrorOn_le {α : Type*} {Ω : Set α} (hΩ : Ω.Nonempty) {uNum uExact : α → ℝ}
    {C : ℝ} (hC : ∀ x ∈ Ω, |uNum x - uExact x| ≤ C) :
    linftyErrorOn Ω uNum uExact ≤ C :=
  csSup_le (hΩ.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)

/-- Junk-value witness: `linftyErrorOn Set.univ id 0 = 0` via `Real.sSup_of_not_bddAbove`. -/
theorem linftyErrorOn_univ_id_zero : linftyErrorOn (Set.univ : Set ℝ) id 0 = 0 := by
  rw [linftyErrorOn_def]; refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  have hle : |(|M| + 1) - (0 : ℝ)| ≤ M := hM ⟨|M| + 1, Set.mem_univ _, rfl⟩
  rw [sub_zero, abs_of_pos (by positivity)] at hle; linarith [le_abs_self M]

/-- Domain-averaged `L^1` convergence error norm (`\label{eq:L1Norm}`). -/
noncomputable def weightedL1Error {α : Type*} [MeasureTheory.MeasureSpace α] (Ω : Set α)
    (uNum uExact : α → ℝ) : ℝ :=
  (MeasureTheory.volume.real Ω)⁻¹ * ∫ x in Ω, |uNum x - uExact x|

/-- Definitional unfolding of `weightedL1Error`. -/
lemma weightedL1Error_def {α : Type*} [MeasureTheory.MeasureSpace α] (Ω : Set α)
    (uNum uExact : α → ℝ) : weightedL1Error Ω uNum uExact =
      (MeasureTheory.volume.real Ω)⁻¹ * ∫ x in Ω, |uNum x - uExact x| := rfl

/-- `weightedL1Error` is unconditionally non-negative. -/
theorem weightedL1Error_nonneg {α : Type*} [MeasureTheory.MeasureSpace α] (Ω : Set α)
    (uNum uExact : α → ℝ) : 0 ≤ weightedL1Error Ω uNum uExact :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)

/-- On any nonempty, finite-volume, positive-measure domain `Ω` where `|uNum - uExact|` is
integrable and bounded above, `weightedL1Error Ω uNum uExact ≤ linftyErrorOn Ω uNum uExact`. -/
theorem weightedL1Error_le_linftyErrorOn {α : Type*} [MeasureTheory.MeasureSpace α]
    {Ω : Set α} (hΩ : Ω.Nonempty) (hfin : MeasureTheory.volume Ω ≠ ⊤)
    (hpos : 0 < MeasureTheory.volume.real Ω) {uNum uExact : α → ℝ}
    (hint : MeasureTheory.IntegrableOn (fun x ↦ |uNum x - uExact x|) Ω)
    (hbdd : BddAbove ((fun x ↦ |uNum x - uExact x|) '' Ω)) :
    weightedL1Error Ω uNum uExact ≤ linftyErrorOn Ω uNum uExact := by
  let L := linftyErrorOn Ω uNum uExact
  let μ := MeasureTheory.volume.restrict Ω
  let g := hint.aestronglyMeasurable.mk (fun x ↦ |uNum x - uExact x|)
  have hfg : (fun x ↦ |uNum x - uExact x|) =ᵐ[μ] g := hint.aestronglyMeasurable.ae_eq_mk
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := MeasureTheory.exists_measurable_superset_of_null hfg
  have hg_meas : MeasurableSet {x | L < g x} :=
    measurableSet_lt measurable_const hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hnull_g : μ {x | L < g x} = 0 := by
    rw [MeasureTheory.Measure.restrict_apply hg_meas]
    rw [MeasureTheory.Measure.restrict_apply hZ_meas] at hZ_null
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hZ_null
    rw [Set.mem_inter_iff] at hx ⊢
    exact ⟨hZ_sub (ne_of_lt ((le_linftyErrorOn hbdd hx.2).trans_lt hx.1)), hx.2⟩
  have hae : (fun x ↦ |uNum x - uExact x|) ≤ᵐ[μ] fun _ ↦ L := by
    refine hfg.trans_le ?_; change μ {x | ¬ g x ≤ L} = 0; simpa [not_le] using hnull_g
  have hint_le : (∫ x in Ω, |uNum x - uExact x|) ≤ MeasureTheory.volume.real Ω * L := by
    have hconst := MeasureTheory.integrableOn_const (μ := MeasureTheory.volume) (s := Ω)
      (C := L) hfin
    simpa [MeasureTheory.setIntegral_const, smul_eq_mul] using
      MeasureTheory.integral_mono_ae hint hconst hae
  have hinv_le : (MeasureTheory.volume.real Ω)⁻¹ * (MeasureTheory.volume.real Ω * L) ≤ L := by
    rw [← mul_assoc]
    simpa [one_mul] using mul_le_mul_of_nonneg_right
      ((inv_mul_cancel₀ hpos.ne').le) (linftyErrorOn_nonneg hΩ hbdd)
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)).trans hinv_le

/-- Volume of the Sec. 10.1.1 advection domain `[-5, 5]` equals `10`. -/
theorem volume_real_Icc_neg_five_five :
    MeasureTheory.volume.real (Set.Icc (-5 : ℝ) 5) = 10 := by
  rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num

end ConvergenceNorms

/-! ### 1D Linear Advection of a Gaussian Pulse (`\label{subsec:1D_Adv_Gauss}`) -/

section LinearAdvectionGaussian

/-- Exact Gaussian pulse `u(t, x) = exp(-(x - t)^2 / 0.1)` of `\label{eq:AdvEq}`. -/
noncomputable def advectionGaussian (t x : ℝ) : ℝ :=
  Real.exp (-((x - t) ^ 2) / (1 / 10 : ℝ))

/-- Definitional unfolding of `advectionGaussian`. -/
lemma advectionGaussian_def (t x : ℝ) :
    advectionGaussian t x = Real.exp (-((x - t) ^ 2) / (1 / 10 : ℝ)) := rfl

/-- `advectionGaussian t x` is strictly positive everywhere. -/
theorem advectionGaussian_pos (t x : ℝ) : 0 < advectionGaussian t x := Real.exp_pos _

/-- Initial Gaussian profile `advectionGaussian 0 x = exp(-x^2 / 0.1)`. -/
@[simp] theorem advectionGaussian_zero_time (x : ℝ) :
    advectionGaussian 0 x = Real.exp (-(x ^ 2) / (1 / 10 : ℝ)) := by simp [advectionGaussian]

/-- Time derivative `∂_t u = 20 (x - t) u(t, x)` of `advectionGaussian`. -/
theorem hasDerivAt_advectionGaussian_time (t x : ℝ) :
    HasDerivAt (fun τ ↦ advectionGaussian τ x) (20 * (x - t) * advectionGaussian t x) t := by
  have harg : HasDerivAt (fun τ ↦ -((x - τ) ^ 2) / (1 / 10 : ℝ)) (20 * (x - t)) t :=
    (((((hasDerivAt_id' t).const_sub x).pow 2).neg).div_const (1 / 10 : ℝ)).congr_deriv
      (by simp; ring)
  simpa [advectionGaussian, mul_comm] using harg.exp

/-- Spatial derivative `∂_x u = -20 (x - t) u(t, x)` of `advectionGaussian`. -/
theorem hasDerivAt_advectionGaussian_space (t x : ℝ) :
    HasDerivAt (fun ξ ↦ advectionGaussian t ξ) (-20 * (x - t) * advectionGaussian t x) x := by
  have harg : HasDerivAt (fun ξ ↦ -((ξ - t) ^ 2) / (1 / 10 : ℝ)) (-20 * (x - t)) x :=
    (((((hasDerivAt_id' x).sub_const t).pow 2).neg).div_const (1 / 10 : ℝ)).congr_deriv
      (by simp; ring)
  simpa [advectionGaussian, mul_comm] using harg.exp

/-- `advectionGaussian` solves `u_t + u_x = 0` identically on `ℝ × ℝ` (`\label{eq:AdvEq}`). -/
theorem advectionGaussian_solves_advEq (t x : ℝ) :
    deriv (fun τ ↦ advectionGaussian τ x) t + deriv (fun ξ ↦ advectionGaussian t ξ) x = 0 := by
  rw [(hasDerivAt_advectionGaussian_time t x).deriv,
    (hasDerivAt_advectionGaussian_space t x).deriv]; ring

end LinearAdvectionGaussian

/-! ### 2D Linearized Euler Equations and Source Erratum (`\label{eq:2DLinEuler}`) -/

section LinearizedEuler2D

/-- `x`-flux of `\label{eq:2DLinEuler}` around `(1, 1, 1, 1)`. -/
def linearizedEulerFluxX (W : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => W 1 + W 0 | 1 => W 1 + W 3 | 2 => W 2 | 3 => W 3 + W 1

/-- Definitional unfolding of `linearizedEulerFluxX`. -/
lemma linearizedEulerFluxX_def (W : Fin 4 → ℝ) : linearizedEulerFluxX W =
    fun | 0 => W 1 + W 0 | 1 => W 1 + W 3 | 2 => W 2 | 3 => W 3 + W 1 := rfl

/-- `y`-flux of `\label{eq:2DLinEuler}` around `(1, 1, 1, 1)`. -/
def linearizedEulerFluxY (W : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => W 2 + W 0 | 1 => W 1 | 2 => W 2 + W 3 | 3 => W 3 + W 2

/-- Definitional unfolding of `linearizedEulerFluxY`. -/
lemma linearizedEulerFluxY_def (W : Fin 4 → ℝ) : linearizedEulerFluxY W =
    fun | 0 => W 2 + W 0 | 1 => W 1 | 2 => W 2 + W 3 | 3 => W 3 + W 2 := rfl

/-- Left-hand side PDE operator `∂_t W + ∂_x F_x(W) + ∂_y F_y(W)` of `\label{eq:2DLinEuler}`. -/
noncomputable def linearizedEulerLHS (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) (t x y : ℝ) : Fin 4 → ℝ :=
  fun i ↦ deriv (fun τ ↦ W τ x y i) t +
    deriv (fun ξ ↦ linearizedEulerFluxX (W t ξ y) i) x +
    deriv (fun η ↦ linearizedEulerFluxY (W t x η) i) y

/-- Definitional unfolding of `linearizedEulerLHS`. -/
lemma linearizedEulerLHS_def (W : ℝ → ℝ → ℝ → Fin 4 → ℝ) (t x y : ℝ) :
    linearizedEulerLHS W t x y = fun i ↦ deriv (fun τ ↦ W τ x y i) t +
      deriv (fun ξ ↦ linearizedEulerFluxX (W t ξ y) i) x +
      deriv (fun η ↦ linearizedEulerFluxY (W t x η) i) y := rfl

/-- Manufactured solution `(\rho', u', v', p')` from `\label{eq:2DLinEuler_IC}`. -/
noncomputable def linearizedEulerSol (t x y : ℝ) : Fin 4 → ℝ
  | 0 => -Real.cos (2 * Real.pi * t) * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))
  | 1 => Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * x)
  | 2 => Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * y)
  | 3 => -Real.cos (2 * Real.pi * t) * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))

/-- Definitional unfolding of `linearizedEulerSol`. -/
lemma linearizedEulerSol_def (t x y : ℝ) : linearizedEulerSol t x y = fun
    | 0 => -Real.cos (2 * Real.pi * t) * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))
    | 1 => Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * x)
    | 2 => Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * y)
    | 3 => -Real.cos (2 * Real.pi * t) *
        (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) := rfl

/-- Printed source term `s(t, x, y)` in `manuscript.tex` lines 1462–1464 (erroneous). -/
noncomputable def linearizedEulerPaperSource (t x y : ℝ) : Fin 4 → ℝ
  | 0 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
      (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)))
  | 1 => 2 * Real.pi * (Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x))
  | 2 => 2 * Real.pi * (Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
  | 3 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
      (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)))

/-- Definitional unfolding of `linearizedEulerPaperSource`. -/
lemma linearizedEulerPaperSource_def (t x y : ℝ) : linearizedEulerPaperSource t x y = fun
    | 0 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
        (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)))
    | 1 => 2 * Real.pi * (Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x))
    | 2 => 2 * Real.pi * (Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
    | 3 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
        (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y))) := rfl

/-- Repaired exact manufactured source term for `linearizedEulerSol`. -/
noncomputable def linearizedEulerRepairedSource (t x y : ℝ) : Fin 4 → ℝ
  | 0 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
      (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
      2 * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
  | 1 => 2 * Real.pi * -(Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x))
  | 2 => 2 * Real.pi * (2 * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * y) -
      Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
  | 3 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
      (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
      2 * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))

/-- Definitional unfolding of `linearizedEulerRepairedSource`. -/
lemma linearizedEulerRepairedSource_def (t x y : ℝ) : linearizedEulerRepairedSource t x y = fun
    | 0 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
        (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
        2 * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
    | 1 => 2 * Real.pi * -(Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x))
    | 2 => 2 * Real.pi * (2 * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * y) -
        Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
    | 3 => 2 * Real.pi * (-Real.cos (2 * Real.pi * t) *
        (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
        2 * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y)) := rfl

/-- `linearizedEulerSol` solves `\label{eq:2DLinEuler}` identically on `ℝ^3` with
`linearizedEulerRepairedSource`. -/
theorem linearizedEuler_repairedSource_eq (t x y : ℝ) :
    linearizedEulerLHS linearizedEulerSol t x y = linearizedEulerRepairedSource t x y := by
  have hr_t : HasDerivAt (fun τ ↦ linearizedEulerSol τ x y 0)
      (2 * Real.pi * Real.sin (2 * Real.pi * t) *
        (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))) t :=
    ((hasDerivAt_cos_two_pi t).neg.mul_const _).congr_deriv (by ring)
  have hr_x : HasDerivAt (fun ξ ↦ linearizedEulerSol t ξ y 0)
      (-2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * x)) x :=
    (((hasDerivAt_sin_two_pi x).sub_const _).const_mul _).congr_deriv (by ring)
  have hr_y : HasDerivAt (fun η ↦ linearizedEulerSol t x η 0)
      (2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * y)) y :=
    (((hasDerivAt_sin_two_pi y).const_sub _).const_mul _).congr_deriv (by ring)
  have hu_t : HasDerivAt (fun τ ↦ linearizedEulerSol τ x y 1)
      (2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * x)) t :=
    ((hasDerivAt_sin_two_pi t).mul_const _).congr_deriv (by ring)
  have hu_x : HasDerivAt (fun ξ ↦ linearizedEulerSol t ξ y 1)
      (-2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x)) x :=
    ((hasDerivAt_cos_two_pi x).const_mul (Real.sin (2 * Real.pi * t))).congr_deriv (by ring)
  have hv_t : HasDerivAt (fun τ ↦ linearizedEulerSol τ x y 2)
      (2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * y)) t :=
    ((hasDerivAt_sin_two_pi t).mul_const _).congr_deriv (by ring)
  have hv_y : HasDerivAt (fun η ↦ linearizedEulerSol t x η 2)
      (-2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y)) y :=
    ((hasDerivAt_cos_two_pi y).const_mul (Real.sin (2 * Real.pi * t))).congr_deriv (by ring)
  have hp : ∀ a b c : ℝ, linearizedEulerSol a b c 3 = linearizedEulerSol a b c 0 := fun _ _ _ ↦ rfl
  ext i; fin_cases i
  · change deriv (fun τ ↦ linearizedEulerSol τ x y 0) t +
      deriv (fun ξ ↦ linearizedEulerSol t ξ y 1 + linearizedEulerSol t ξ y 0) x +
      deriv (fun η ↦ linearizedEulerSol t x η 2 + linearizedEulerSol t x η 0) y = _
    rw [hr_t.deriv, (hasDerivAt_fun_add hu_x hr_x).deriv, (hasDerivAt_fun_add hv_y hr_y).deriv]
    simp only [linearizedEulerRepairedSource]; ring
  · change deriv (fun τ ↦ linearizedEulerSol τ x y 1) t +
      deriv (fun ξ ↦ linearizedEulerSol t ξ y 1 + linearizedEulerSol t ξ y 3) x +
      deriv (fun _ : ℝ ↦ linearizedEulerSol t x y 1) y = _
    simp_rw [hp]; rw [hu_t.deriv, (hasDerivAt_fun_add hu_x hr_x).deriv, deriv_const]
    simp only [linearizedEulerRepairedSource]; ring
  · change deriv (fun τ ↦ linearizedEulerSol τ x y 2) t +
      deriv (fun _ : ℝ ↦ linearizedEulerSol t x y 2) x +
      deriv (fun η ↦ linearizedEulerSol t x η 2 + linearizedEulerSol t x η 3) y = _
    simp_rw [hp]; rw [hv_t.deriv, deriv_const, (hasDerivAt_fun_add hv_y hr_y).deriv]
    simp only [linearizedEulerRepairedSource]; ring
  · change deriv (fun τ ↦ linearizedEulerSol τ x y 3) t +
      deriv (fun ξ ↦ linearizedEulerSol t ξ y 3 + linearizedEulerSol t ξ y 1) x +
      deriv (fun η ↦ linearizedEulerSol t x η 3 + linearizedEulerSol t x η 2) y = _
    simp_rw [hp]
    rw [hr_t.deriv, (hasDerivAt_fun_add hr_x hu_x).deriv, (hasDerivAt_fun_add hr_y hv_y).deriv]
    simp only [linearizedEulerRepairedSource]; ring

/-- **Erratum Disproof (Sec. 10.1.2)**: at `(t, x, y) = (1/4, 1/4, 1/4)`, EVERY component
`i : Fin 4` of `linearizedEulerLHS linearizedEulerSol` disagrees with
`linearizedEulerPaperSource`. -/
theorem erratum_linearizedEulerSource_counterexample :
    ∀ i : Fin 4,
      linearizedEulerLHS linearizedEulerSol (1 / 4) (1 / 4) (1 / 4) i ≠
        linearizedEulerPaperSource (1 / 4) (1 / 4) (1 / 4) i := by
  intro i; rw [linearizedEuler_repairedSource_eq]
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  fin_cases i <;>
    simp [linearizedEulerRepairedSource, linearizedEulerPaperSource,
      show 2 * Real.pi * (4⁻¹ : ℝ) = 2 * Real.pi * (1 / 4 : ℝ) by norm_num, hsin, hcos] <;>
    linarith [Real.pi_pos]

end LinearizedEuler2D

/-! ### Burgers' Equation, Riemann Shock, and SSP TVD Separation -/

section BurgersAndTotalVariation

/-- Inviscid Burgers flux `f(u) = u^2 / 2`. -/
noncomputable def burgersFlux (u : ℝ) : ℝ := u ^ 2 / 2

/-- Definitional unfolding of `burgersFlux`. -/
lemma burgersFlux_def (u : ℝ) : burgersFlux u = u ^ 2 / 2 := rfl

/-- Section 8 Item 1 (`\label{item:BurgersNon}`) Riemann initial condition. -/
noncomputable def burgersRiemannIC (x : ℝ) : ℝ := if x < 1 / 2 then (3 / 2 : ℝ) else 1 / 2

/-- Definitional unfolding of `burgersRiemannIC`. -/
lemma burgersRiemannIC_def (x : ℝ) :
    burgersRiemannIC x = if x < 1 / 2 then (3 / 2 : ℝ) else 1 / 2 := rfl

/-- **Erratum Disproof (Sec. 8 `\label{item:BurgersNon}`, line 1055)**: the literal piecewise
branches `x < 0.5` and `x ≥ 0` overlap with conflicting values on `[0, 0.5)`, e.g. at `x = 1/4`. -/
theorem erratum_burgersRiemannIC_branch_overlap :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, x < 1 / 2 ∧ 0 ≤ x ∧ (3 / 2 : ℝ) ≠ 1 / 2 :=
  ⟨1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Rankine–Hugoniot shock speed for `burgersRiemannIC` equals `1`. -/
theorem burgersRiemann_rankineHugoniot :
    (burgersFlux (3 / 2) - burgersFlux (1 / 2)) / (3 / 2 - 1 / 2) = 1 := by
  norm_num [burgersFlux]

/-- Lax entropy inequalities `f'(u_R) < s < f'(u_L)` (`1/2 < 1 < 3/2`) for `burgersRiemannIC`. -/
theorem burgersRiemann_laxEntropy :
    deriv burgersFlux (1 / 2) < 1 ∧ 1 < deriv burgersFlux (3 / 2) := by
  have hd : ∀ u : ℝ, deriv burgersFlux u = u := fun u ↦
    (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).deriv
  rw [hd, hd]; norm_num

/-- Manufactured `1`-periodic smooth solution `u(t, x) = 2 + sin(2π(x - t))` of forced Burgers'
equation (`\label{eq:BurgersEqSourceTerm}`). -/
noncomputable def burgersManufacturedSol (t x : ℝ) : ℝ :=
  2 + Real.sin (2 * Real.pi * (x - t))

/-- Definitional unfolding of `burgersManufacturedSol`. -/
lemma burgersManufacturedSol_def (t x : ℝ) :
    burgersManufacturedSol t x = 2 + Real.sin (2 * Real.pi * (x - t)) := rfl

/-- Manufactured Burgers source (`\label{eq:BurgersSourceTermManufacturedSol}`). -/
noncomputable def burgersManufacturedSource (t x : ℝ) : ℝ :=
  2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) * (1 + Real.sin (2 * Real.pi * (x - t)))

/-- Definitional unfolding of `burgersManufacturedSource`. -/
lemma burgersManufacturedSource_def (t x : ℝ) : burgersManufacturedSource t x =
    2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) *
      (1 + Real.sin (2 * Real.pi * (x - t))) := rfl

/-- `burgersManufacturedSol` solves `∂_t u + (1/2) ∂_x (u^2) = s` everywhere on `ℝ^2`. -/
theorem burgersManufacturedSol_solves_pde (t x : ℝ) :
    deriv (fun τ ↦ burgersManufacturedSol τ x) t +
      (1 / 2 : ℝ) * deriv (fun ξ ↦ burgersManufacturedSol t ξ ^ 2) x =
      burgersManufacturedSource t x := by
  have ht : HasDerivAt (fun τ ↦ burgersManufacturedSol τ x)
      (-2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) t :=
    ((((hasDerivAt_id' t).const_sub x).const_mul (2 * Real.pi)).sin.const_add 2).congr_deriv
      (by ring)
  have hx : HasDerivAt (fun ξ ↦ burgersManufacturedSol t ξ)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) x :=
    ((((hasDerivAt_id' x).sub_const t).const_mul (2 * Real.pi)).sin.const_add 2).congr_deriv
      (by ring)
  rw [ht.deriv, (hasDerivAt_fun_sq hx).deriv]
  simp only [burgersManufacturedSol, burgersManufacturedSource]; ring

/-- `burgersManufacturedSol` is `1`-periodic in space. -/
theorem burgersManufacturedSol_periodic (t x : ℝ) :
    burgersManufacturedSol t (x + 1) = burgersManufacturedSol t x := by
  simp only [burgersManufacturedSol]
  rw [show 2 * Real.pi * (x + 1 - t) = 2 * Real.pi * (x - t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- `burgersManufacturedSol t x ∈ [1, 3]` everywhere on `ℝ^2`. -/
theorem burgersManufacturedSol_mem_Icc (t x : ℝ) :
    burgersManufacturedSol t x ∈ Set.Icc (1 : ℝ) 3 := by
  have hs := Real.sin_mem_Icc (2 * Real.pi * (x - t))
  exact ⟨by linarith [hs.1, show burgersManufacturedSol t x = 2 + _ from rfl],
    by linarith [hs.2, show burgersManufacturedSol t x = 2 + _ from rfl]⟩

/-- Appendix B Item 1 (`\label{item:Burgers}`) initial condition `u₀(x) = 2 + sin(2π x)`. -/
noncomputable def burgersBreakingIC (x : ℝ) : ℝ := 2 + Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `burgersBreakingIC`. -/
lemma burgersBreakingIC_def (x : ℝ) :
    burgersBreakingIC x = 2 + Real.sin (2 * Real.pi * x) := rfl

private lemma deriv_burgersBreakingIC_eq (x : ℝ) :
    deriv burgersBreakingIC x = 2 * Real.pi * Real.cos (2 * Real.pi * x) :=
  ((hasDerivAt_sin_two_pi x).const_add 2).deriv

/-- Global derivative lower bound `-2π ≤ u₀'(x)`, giving shock breaking time `1 / (2π)`. -/
theorem neg_two_pi_le_deriv_burgersBreakingIC (x : ℝ) :
    -2 * Real.pi ≤ deriv burgersBreakingIC x := by
  rw [deriv_burgersBreakingIC_eq]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * x), Real.pi_pos]

/-- Exact minimum slope `u₀'(1/2) = -2π` attained at `x = 1/2`. -/
theorem deriv_burgersBreakingIC_half : deriv burgersBreakingIC (1 / 2) = -2 * Real.pi := by
  rw [deriv_burgersBreakingIC_eq, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  ring

/-- Periodic discrete total variation seminorm `∑ j : Fin N, |u (j + 1) - u j|` on `Fin N → ℝ`. -/
def periodicTotalVariation {N : ℕ} [NeZero N] (u : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |u (j + 1) - u j|

/-- Definitional unfolding of `periodicTotalVariation`. -/
lemma periodicTotalVariation_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    periodicTotalVariation u = ∑ j : Fin N, |u (j + 1) - u j| := rfl

/-- `periodicTotalVariation` is non-negative. -/
theorem periodicTotalVariation_nonneg {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    0 ≤ periodicTotalVariation u := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Constant vectors have zero periodic total variation. -/
@[simp] theorem periodicTotalVariation_const {N : ℕ} [NeZero N] (c : ℝ) :
    periodicTotalVariation (fun _ : Fin N ↦ c) = 0 := by simp [periodicTotalVariation]

/-- `periodicTotalVariation` is convex on `Fin N → ℝ`. -/
theorem convexOn_periodicTotalVariation {N : ℕ} [NeZero N] :
    ConvexOn ℝ Set.univ (periodicTotalVariation (N := N)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [periodicTotalVariation_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (a • u + b • v) (j + 1) - (a • u + b • v) j =
    a * (u (j + 1) - u j) + b * (v (j + 1) - v j) by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Periodic upwind linear advection semidiscretization `L(u)_j = u_{j-1} - u_j`. -/
def upwindPeriodicAdvection {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  u (j - 1) - u j

/-- Definitional unfolding of `upwindPeriodicAdvection`. -/
lemma upwindPeriodicAdvection_def {N : ℕ} [NeZero N] (u : Fin N → ℝ) :
    upwindPeriodicAdvection u = fun j ↦ u (j - 1) - u j := rfl

/-- Evaluation formula for `upwindPeriodicAdvection`. -/
@[simp] lemma upwindPeriodicAdvection_apply {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    upwindPeriodicAdvection u j = u (j - 1) - u j := rfl

/-- **Harten / Forward-Euler TVD Bound**: for `τ ∈ [0, 1]`, Forward Euler on
`upwindPeriodicAdvection` does not increase `periodicTotalVariation`. -/
theorem periodicTotalVariation_forwardEulerStep_upwind_le {N : ℕ} [NeZero N] {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (u : Fin N → ℝ) :
    periodicTotalVariation (forwardEulerStep (upwindPeriodicAdvection (N := N)) τ u) ≤
      periodicTotalVariation u := by
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hterm : ∀ j : Fin N,
      |forwardEulerStep (upwindPeriodicAdvection (N := N)) τ u (j + 1) -
          forwardEulerStep (upwindPeriodicAdvection (N := N)) τ u j| ≤
        (1 - τ) * |u (j + 1) - u j| + τ * |u j - u (j - 1)| := fun j ↦ by
    rw [forwardEulerStep_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      upwindPeriodicAdvection_apply, upwindPeriodicAdvection_apply, smul_eq_mul, smul_eq_mul,
      add_sub_cancel_right]
    rw [show u (j + 1) + τ * (u j - u (j + 1)) - (u j + τ * (u (j - 1) - u j)) =
      (1 - τ) * (u (j + 1) - u j) + τ * (u j - u (j - 1)) by ring]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg h1τ, abs_of_nonneg hτ.1])
  have hshift : (∑ j : Fin N, |u j - u (j - 1)|) = periodicTotalVariation u := by
    rw [periodicTotalVariation_def]
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun j ↦ ?_; simp
  calc
    periodicTotalVariation (forwardEulerStep (upwindPeriodicAdvection (N := N)) τ u)
        ≤ ∑ j : Fin N, ((1 - τ) * |u (j + 1) - u j| + τ * |u j - u (j - 1)|) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 - τ) * periodicTotalVariation u + τ * periodicTotalVariation u := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← periodicTotalVariation_def, hshift]
    _ = periodicTotalVariation u := by ring

/-- **SSP Total Variation Preservation**: every explicit, row-sum-one modified Shu–Osher tableau
`M` with SSP coefficient `c` satisfies `e_TV ≤ 0` on `upwindPeriodicAdvection` for `0 ≤ h ≤ c`. -/
theorem step_periodicTotalVariation_le {s N : ℕ} [NeZero N] {M : ModifiedShuOsherTableau s}
    {h c : ℝ} (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (hSSP : M.HasSSPCoeff c)
    (hh0 : 0 ≤ h) (hhc : h ≤ c) (u : Fin N → ℝ) :
    periodicTotalVariation (M.step (upwindPeriodicAdvection (N := N)) h u) ≤
      periodicTotalVariation u :=
  M.step_convex_le_of_hasSSPCoeff hM hRow hSSP convexOn_periodicTotalVariation
    (fun _ hτ ↦ periodicTotalVariation_forwardEulerStep_upwind_le hτ)
    zero_le_one hh0 (hhc.trans_eq (mul_one c).symm) u

/-- Specialization of `step_periodicTotalVariation_le` to `shuOsherRK3Modified` (`c = 1`). -/
theorem shuOsherRK3Modified_step_periodicTotalVariation_le {N : ℕ} [NeZero N] {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (u : Fin N → ℝ) :
    periodicTotalVariation (shuOsherRK3Modified.step (upwindPeriodicAdvection (N := N)) h u) ≤
      periodicTotalVariation u :=
  step_periodicTotalVariation_le shuOsherRK3Modified_isExplicit shuOsherRK3Modified_hasRowSumOne
    shuOsherRK3Modified_hasSSPCoeff_one hh0 hh1 u

/-- Explicit, row-sum-one, second-order 3-stage modified Shu–Osher tableau realizing the midpoint
method with negative `β_{2,0} = -1/2` and `outAlpha 2 = 0, outBeta 2 = 1`. -/
noncomputable def nonSSPOrderTwoModifiedTableau : ModifiedShuOsherTableau 3 where
  alpha := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
  beta := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 0 => -1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
  v := fun i ↦ match i.1 with | 0 => 1 | _ => 0
  outAlpha := fun j ↦ match j.1 with | 0 => 1 | _ => 0
  outBeta := fun j ↦ match j.1 with | 2 => 1 | _ => 0
  outV := 0

/-- Definitional unfolding of `nonSSPOrderTwoModifiedTableau`. -/
lemma nonSSPOrderTwoModifiedTableau_def : nonSSPOrderTwoModifiedTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0,
      Matrix.of fun i j ↦
        match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 0 => -1 / 2 | 2, 1 => 1 / 2 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 | _ => 0,
      fun j ↦ match j.1 with | 0 => 1 | _ => 0,
      fun j ↦ match j.1 with | 2 => 1 | _ => 0, 0⟩ := rfl

/-- `nonSSPOrderTwoModifiedTableau` is explicit. -/
theorem nonSSPOrderTwoModifiedTableau_isExplicit : nonSSPOrderTwoModifiedTableau.IsExplicit := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all [nonSSPOrderTwoModifiedTableau]

/-- `nonSSPOrderTwoModifiedTableau` has all stage and output row sums equal to `1`. -/
theorem nonSSPOrderTwoModifiedTableau_hasRowSumOne :
    nonSSPOrderTwoModifiedTableau.HasRowSumOne := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [nonSSPOrderTwoModifiedTableau]
  · rw [Fin.sum_univ_three]; norm_num [nonSSPOrderTwoModifiedTableau]

private lemma nonSSPOrderTwoModifiedTableau_A :
    (1 - nonSSPOrderTwoModifiedTableau.alpha)⁻¹ * nonSSPOrderTwoModifiedTableau.beta =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0 := by
  have hinv : (1 - nonSSPOrderTwoModifiedTableau.alpha)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦ if j.1 ≤ i.1 then (1 : ℝ) else 0 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [nonSSPOrderTwoModifiedTableau, Matrix.one_apply]
  rw [hinv]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [nonSSPOrderTwoModifiedTableau]

/-- `nonSSPOrderTwoModifiedTableau.toButcherTableau` satisfies the second-order conditions. -/
theorem nonSSPOrderTwoModifiedTableau_isOrderTwo :
    nonSSPOrderTwoModifiedTableau.toButcherTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ModifiedShuOsherTableau.toButcherTableau_weights,
    ModifiedShuOsherTableau.toButcherTableau_nodes, nonSSPOrderTwoModifiedTableau_A]
  simp only [Fin.sum_univ_three, Pi.add_apply, Matrix.vecMul_eq_sum, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [nonSSPOrderTwoModifiedTableau]

/-- `nonSSPOrderTwoModifiedTableau` has zero SSP coefficient (`∀ c > 0, ¬ HasSSPCoeff c`). -/
theorem not_nonSSPOrderTwoModifiedTableau_hasSSPCoeff :
    ∀ c > 0, ¬ nonSSPOrderTwoModifiedTableau.HasSSPCoeff c :=
  ModifiedShuOsherTableau.not_hasSSPCoeff_of_outAlpha_zero_outBeta_one
    nonSSPOrderTwoModifiedTableau rfl rfl

/-- **SSP vs Non-SSP Separation Witness**: on `upwindPeriodicAdvection` with unit pulse
`u₀ = ![1, 0, 0, 0, 0] : Fin 5 → ℝ` at `h = 1`, `shuOsherRK3Modified` satisfies `e_TV ≤ 0`,
whereas `nonSSPOrderTwoModifiedTableau` gives `e_TV = 1 / 2 > 0`. -/
theorem burgers_nonSSP_tv_increase_witness :
    let u₀ : Fin 5 → ℝ := Fin.cases 1 (fun _ ↦ 0)
    periodicTotalVariation
        (shuOsherRK3Modified.step (upwindPeriodicAdvection (N := 5)) 1 u₀) ≤
      periodicTotalVariation u₀ ∧
    periodicTotalVariation
        (nonSSPOrderTwoModifiedTableau.step (upwindPeriodicAdvection (N := 5)) 1 u₀) -
      periodicTotalVariation u₀ = 1 / 2 := by
  intro u₀
  refine ⟨shuOsherRK3Modified_step_periodicTotalVariation_le zero_le_one le_rfl u₀, ?_⟩
  let F := upwindPeriodicAdvection (N := 5)
  let M := nonSSPOrderTwoModifiedTableau
  have hu : ∀ k : Fin 5, u₀ k = match k.1 with | 0 => 1 | _ => 0 :=
    fun k ↦ by fin_cases k <;> rfl
  have hsub : ∀ j : Fin 5, j - 1 = match j.1 with
      | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3 := fun j ↦ by fin_cases j <;> decide
  have hadd : ∀ j : Fin 5, j + 1 = match j.1 with
      | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0 := fun j ↦ by fin_cases j <;> decide
  have hY0 : M.stages F 1 u₀ 0 = u₀ :=
    ModifiedShuOsherTableau.stages_zero nonSSPOrderTwoModifiedTableau_isExplicit
      nonSSPOrderTwoModifiedTableau_hasRowSumOne F 1 u₀
  have hY1 : M.stages F 1 u₀ 1 = fun j ↦ u₀ j + (1 / 2 : ℝ) * F u₀ j := by
    ext j; rw [ModifiedShuOsherTableau.stages_apply, Fin.sum_univ_three]
    have hlt : (0 : ℕ) < 1 ∧ ¬ ((1 : ℕ) < 1) ∧ ¬ ((2 : ℕ) < 1) := by decide
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hlt.1, hlt.2.1, hlt.2.2,
      ↓reduceIte, hY0]
    norm_num [M, nonSSPOrderTwoModifiedTableau]
  have hY2 : M.stages F 1 u₀ 2 = fun j ↦ u₀ j + (1 / 2 : ℝ) * F (M.stages F 1 u₀ 1) j := by
    ext j; rw [ModifiedShuOsherTableau.stages_apply, Fin.sum_univ_three]
    have hlt : (0 : ℕ) < 2 ∧ (1 : ℕ) < 2 ∧ ¬ ((2 : ℕ) < 2) := by decide
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hlt.1, hlt.2.1, hlt.2.2,
      ↓reduceIte, hY0]
    have hcoeff : M.v 2 = 0 ∧ M.alpha 2 0 = 0 ∧ M.alpha 2 1 = 1 ∧
        M.beta 2 0 = -1 / 2 ∧ M.beta 2 1 = 1 / 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1, hcoeff.2.2.2.2, zero_smul,
      zero_add, one_smul, add_zero, one_mul, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hY1]; dsimp only; ring
  have hstep : M.step F 1 u₀ = fun j ↦ u₀ j + F (M.stages F 1 u₀ 2) j := by
    ext j; rw [ModifiedShuOsherTableau.step_apply, Fin.sum_univ_three]
    have hcoeff : M.outV = 0 ∧ M.outAlpha 0 = 1 ∧ M.outAlpha 1 = 0 ∧ M.outAlpha 2 = 0 ∧
        M.outBeta 0 = 0 ∧ M.outBeta 1 = 0 ∧ M.outBeta 2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Fin.isValue, hY0, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1,
      hcoeff.2.2.2.2.1, hcoeff.2.2.2.2.2.1, hcoeff.2.2.2.2.2.2, zero_smul, zero_add, one_smul,
      add_zero, one_mul, Pi.zero_apply, Pi.add_apply]
  have hs : ∀ k : Fin 5, M.stages F 1 u₀ 1 k = match k.1 with | 0 => 1 / 2 | 1 => 1 / 2 | _ => 0 :=
    fun k ↦ by rw [hY1]; (fin_cases k <;> simp [F, hsub, hu]); norm_num
  have ht : ∀ k : Fin 5, M.stages F 1 u₀ 2 k = match k.1 with | 0 => 3 / 4 | 2 => 1 / 4 | _ => 0 :=
    fun k ↦ by rw [hY2]; (fin_cases k <;> simp [F, hsub, hs, hu]); all_goals norm_num
  have hout : ∀ k : Fin 5, M.step F 1 u₀ k =
      match k.1 with | 0 => 1 / 4 | 1 => 3 / 4 | 2 => -1 / 4 | 3 => 1 / 4 | _ => 0 :=
    fun k ↦ by rw [hstep]; (fin_cases k <;> simp [F, hsub, ht, hu]); all_goals norm_num
  have htv0 : periodicTotalVariation u₀ = 2 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_five]; simp [hadd, hu]; norm_num
  have htv1 : periodicTotalVariation (M.step F 1 u₀) = 5 / 2 := by
    rw [periodicTotalVariation_def, Fin.sum_univ_five]; simp [hadd, hout]; norm_num
  rw [htv0, htv1]; norm_num

end BurgersAndTotalVariation

/-! ### 2D Compressible Euler Isentropic Vortex (`\label{subsec:2DCEEIsentropicVortexAdv}`) -/

section CompressibleEulerIsentropicVortex

/-- Paper's erroneous total energy (`manuscript.tex` line 1632): multiplies `p / (γ - 1)` by `ρ`. -/
noncomputable def eulerTotalEnergyPaper (ρ vx vy p γ : ℝ) : ℝ :=
  ρ * (p / (γ - 1) + (vx ^ 2 + vy ^ 2) / 2)

/-- Definitional unfolding of `eulerTotalEnergyPaper`. -/
lemma eulerTotalEnergyPaper_def (ρ vx vy p γ : ℝ) :
    eulerTotalEnergyPaper ρ vx vy p γ = ρ * (p / (γ - 1) + (vx ^ 2 + vy ^ 2) / 2) := rfl

/-- Standard ideal-gas total energy `E = p / (γ - 1) + ρ (vx^2 + vy^2) / 2` (App. B line 1922). -/
noncomputable def eulerTotalEnergyStd (ρ vx vy p γ : ℝ) : ℝ :=
  p / (γ - 1) + ρ * (vx ^ 2 + vy ^ 2) / 2

/-- Definitional unfolding of `eulerTotalEnergyStd`. -/
lemma eulerTotalEnergyStd_def (ρ vx vy p γ : ℝ) :
    eulerTotalEnergyStd ρ vx vy p γ = p / (γ - 1) + ρ * (vx ^ 2 + vy ^ 2) / 2 := rfl

/-- Ideal-gas pressure recovery from conserved variables (App. B line 1922). -/
noncomputable def eulerPressureFromConserved (ρ vx vy E γ : ℝ) : ℝ :=
  (γ - 1) * (E - (1 / 2 : ℝ) * ρ * (vx ^ 2 + vy ^ 2))

/-- Definitional unfolding of `eulerPressureFromConserved`. -/
lemma eulerPressureFromConserved_def (ρ vx vy E γ : ℝ) : eulerPressureFromConserved ρ vx vy E γ =
    (γ - 1) * (E - (1 / 2 : ℝ) * ρ * (vx ^ 2 + vy ^ 2)) := rfl

/-- **Erratum Disproof (Sec. 10.2.2, line 1632 vs App. B line 1922)**:
`eulerPressureFromConserved` inverts `eulerTotalEnergyStd` for all `γ ≠ 1`, while
`eulerTotalEnergyPaper` fails at `(2, 0, 0, 1, 7 / 5)`. -/
theorem erratum_eulerTotalEnergy_eos_mismatch :
    (∀ ρ vx vy p γ : ℝ, γ ≠ 1 →
      eulerPressureFromConserved ρ vx vy (eulerTotalEnergyStd ρ vx vy p γ) γ = p) ∧
    eulerTotalEnergyPaper 2 0 0 1 (7 / 5) ≠ eulerTotalEnergyStd 2 0 0 1 (7 / 5) ∧
    eulerPressureFromConserved 2 0 0 (eulerTotalEnergyPaper 2 0 0 1 (7 / 5)) (7 / 5) ≠ 1 := by
  refine ⟨fun ρ vx vy p γ hγ ↦ ?_, by norm_num [eulerTotalEnergyPaper, eulerTotalEnergyStd],
    by norm_num [eulerTotalEnergyPaper, eulerPressureFromConserved]⟩
  simp only [eulerPressureFromConserved, eulerTotalEnergyStd]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]; ring

/-- Isentropic vortex Gaussian `g(t, x, y) = exp((1 - ((x - t)^2 + (y - t)^2)) / (2 R^2))` with
`R = 3 / 2`. -/
noncomputable def isovortexGaussian (t x y : ℝ) : ℝ :=
  Real.exp ((1 - ((x - t) ^ 2 + (y - t) ^ 2)) / (2 * (3 / 2 : ℝ) ^ 2))

/-- Definitional unfolding of `isovortexGaussian`. -/
lemma isovortexGaussian_def (t x y : ℝ) : isovortexGaussian t x y =
    Real.exp ((1 - ((x - t) ^ 2 + (y - t) ^ 2)) / (2 * (3 / 2 : ℝ) ^ 2)) := rfl

/-- Thermodynamic base `1 - I^2 Ma_∞^2 (γ - 1) g^2 / (8 π^2)` (`I = 27/2`, `Ma_∞ = 2/5`,
`γ = 7/5`). -/
noncomputable def isovortexBase (t x y : ℝ) : ℝ :=
  1 - (27 / 2 : ℝ) ^ 2 * (2 / 5 : ℝ) ^ 2 * ((7 / 5 : ℝ) - 1) *
    isovortexGaussian t x y ^ 2 / (8 * Real.pi ^ 2)

/-- Definitional unfolding of `isovortexBase`. -/
lemma isovortexBase_def (t x y : ℝ) : isovortexBase t x y = 1 -
    (27 / 2 : ℝ) ^ 2 * (2 / 5 : ℝ) ^ 2 * ((7 / 5 : ℝ) - 1) *
      isovortexGaussian t x y ^ 2 / (8 * Real.pi ^ 2) := rfl

/-- **Vortex Thermodynamic Positivity**: `169 / 250 ≤ isovortexBase t x y` (`> 0`) on `ℝ^3`. -/
theorem isovortex_base_pos (t x y : ℝ) :
    169 / 250 ≤ isovortexBase t x y ∧ 0 < isovortexBase t x y := by
  have hg2_le : isovortexGaussian t x y ^ 2 ≤ Real.exp (1 / 2) := by
    rw [isovortexGaussian_def, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (x - t) ^ 2 + (y - t) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h9 : (2 : ℝ) * (3 / 2 : ℝ) ^ 2 = 9 / 2 := by norm_num
    rw [h9]; linarith
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have hsq_lt : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hc : (27 / 2 : ℝ) ^ 2 * (2 / 5 : ℝ) ^ 2 * ((7 / 5 : ℝ) - 1) = 1458 / 125 := by norm_num
  have hnum_le : (1458 / 125 : ℝ) * isovortexGaussian t x y ^ 2 ≤ 2916 / 125 := by
    have h := mul_le_mul_of_nonneg_left (hg2_le.trans hexp_half_lt.le)
      (by norm_num : (0 : ℝ) ≤ 1458 / 125)
    norm_num at h
    exact h
  have hfrac : (1458 / 125 : ℝ) * isovortexGaussian t x y ^ 2 / (8 * Real.pi ^ 2) ≤ 81 / 250 :=
    calc (1458 / 125 : ℝ) * isovortexGaussian t x y ^ 2 / (8 * Real.pi ^ 2)
        ≤ (2916 / 125 : ℝ) / (8 * Real.pi ^ 2) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (2916 / 125 : ℝ) / 72 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 81 / 250 := by norm_num
  have hlow : 169 / 250 ≤ isovortexBase t x y := by rw [isovortexBase_def, hc]; linarith
  exact ⟨hlow, lt_of_lt_of_le (by norm_num) hlow⟩

/-- Isentropic vortex density `ρ(t, x, y) = isovortexBase(t, x, y)^(1 / (γ - 1))`. -/
noncomputable def isovortexDensity (t x y : ℝ) : ℝ :=
  isovortexBase t x y ^ ((1 : ℝ) / ((7 / 5 : ℝ) - 1))

/-- Definitional unfolding of `isovortexDensity`. -/
lemma isovortexDensity_def (t x y : ℝ) :
    isovortexDensity t x y = isovortexBase t x y ^ ((1 : ℝ) / ((7 / 5 : ℝ) - 1)) := rfl

/-- Isentropic vortex pressure `p(t, x, y) = ρ^γ / (γ Ma_∞^2)`. -/
noncomputable def isovortexPressure (t x y : ℝ) : ℝ :=
  isovortexDensity t x y ^ (7 / 5 : ℝ) / ((7 / 5 : ℝ) * (2 / 5 : ℝ) ^ 2)

/-- Definitional unfolding of `isovortexPressure`. -/
lemma isovortexPressure_def (t x y : ℝ) : isovortexPressure t x y =
    isovortexDensity t x y ^ (7 / 5 : ℝ) / ((7 / 5 : ℝ) * (2 / 5 : ℝ) ^ 2) := rfl

/-- Printed radial vortex velocity (`manuscript.tex` line 1660): `v_∞ + (I g/(2π R)) (c_x, c_y)`. -/
noncomputable def isovortexPaperVel (t x y : ℝ) : ℝ × ℝ :=
  let s := (27 / 2 : ℝ) * isovortexGaussian t x y / (2 * Real.pi * (3 / 2 : ℝ))
  (1 + s * (x - t), 1 + s * (y - t))

/-- Definitional unfolding of `isovortexPaperVel`. -/
lemma isovortexPaperVel_def (t x y : ℝ) : isovortexPaperVel t x y =
    let s := (27 / 2 : ℝ) * isovortexGaussian t x y / (2 * Real.pi * (3 / 2 : ℝ))
    (1 + s * (x - t), 1 + s * (y - t)) := rfl

/-- Repaired rotational vortex velocity: `v_∞ + (I g / (2π R)) (-c_y, c_x)`. -/
noncomputable def isovortexRepairedVel (t x y : ℝ) : ℝ × ℝ :=
  let s := (27 / 2 : ℝ) * isovortexGaussian t x y / (2 * Real.pi * (3 / 2 : ℝ))
  (1 - s * (y - t), 1 + s * (x - t))

/-- Definitional unfolding of `isovortexRepairedVel`. -/
lemma isovortexRepairedVel_def (t x y : ℝ) : isovortexRepairedVel t x y =
    let s := (27 / 2 : ℝ) * isovortexGaussian t x y / (2 * Real.pi * (3 / 2 : ℝ))
    (1 - s * (y - t), 1 + s * (x - t)) := rfl

/-- `x`-flux of `\label{eq:EulerEqs}` on conserved variables `U = (ρ, ρ v_x, ρ v_y, E)`. -/
noncomputable def compressibleEulerFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))
  fun | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p | 2 => U 1 * U 2 / U 0 | 3 => (U 3 + p) * (U 1 / U 0)

/-- Definitional unfolding of `compressibleEulerFluxX`. -/
lemma compressibleEulerFluxX_def (γ : ℝ) (U : Fin 4 → ℝ) : compressibleEulerFluxX γ U =
    let p := (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))
    fun | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p | 2 => U 1 * U 2 / U 0 | 3 => (U 3 + p) * (U 1 / U 0) :=
  rfl

/-- `y`-flux of `\label{eq:EulerEqs}` on conserved variables `U = (ρ, ρ v_x, ρ v_y, E)`. -/
noncomputable def compressibleEulerFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))
  fun | 0 => U 2 | 1 => U 1 * U 2 / U 0 | 2 => U 2 ^ 2 / U 0 + p | 3 => (U 3 + p) * (U 2 / U 0)

/-- Definitional unfolding of `compressibleEulerFluxY`. -/
lemma compressibleEulerFluxY_def (γ : ℝ) (U : Fin 4 → ℝ) : compressibleEulerFluxY γ U =
    let p := (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0))
    fun | 0 => U 2 | 1 => U 1 * U 2 / U 0 | 2 => U 2 ^ 2 / U 0 + p | 3 => (U 3 + p) * (U 2 / U 0) :=
  rfl

/-- Residual of `\label{eq:EulerEqs}`: `∂_t U + ∂_x F_x(U) + ∂_y F_y(U)`. -/
noncomputable def compressibleEulerResidual (γ : ℝ) (U : ℝ → ℝ → ℝ → Fin 4 → ℝ) (t x y : ℝ) :
    Fin 4 → ℝ :=
  fun i ↦ deriv (fun τ ↦ U τ x y i) t +
    deriv (fun ξ ↦ compressibleEulerFluxX γ (U t ξ y) i) x +
    deriv (fun η ↦ compressibleEulerFluxY γ (U t x η) i) y

/-- Definitional unfolding of `compressibleEulerResidual`. -/
lemma compressibleEulerResidual_def (γ : ℝ) (U : ℝ → ℝ → ℝ → Fin 4 → ℝ) (t x y : ℝ) :
    compressibleEulerResidual γ U t x y = fun i ↦ deriv (fun τ ↦ U τ x y i) t +
      deriv (fun ξ ↦ compressibleEulerFluxX γ (U t ξ y) i) x +
      deriv (fun η ↦ compressibleEulerFluxY γ (U t x η) i) y := rfl

/-- Printed conserved vortex state (radial velocity & paper energy). -/
noncomputable def isovortexPaperState (t x y : ℝ) : Fin 4 → ℝ
  | 0 => isovortexDensity t x y | 1 => isovortexDensity t x y * (isovortexPaperVel t x y).1
  | 2 => isovortexDensity t x y * (isovortexPaperVel t x y).2
  | 3 => eulerTotalEnergyPaper (isovortexDensity t x y) (isovortexPaperVel t x y).1
      (isovortexPaperVel t x y).2 (isovortexPressure t x y) (7 / 5)

/-- Definitional unfolding of `isovortexPaperState`. -/
lemma isovortexPaperState_def (t x y : ℝ) : isovortexPaperState t x y = fun
    | 0 => isovortexDensity t x y | 1 => isovortexDensity t x y * (isovortexPaperVel t x y).1
    | 2 => isovortexDensity t x y * (isovortexPaperVel t x y).2
    | 3 => eulerTotalEnergyPaper (isovortexDensity t x y) (isovortexPaperVel t x y).1
        (isovortexPaperVel t x y).2 (isovortexPressure t x y) (7 / 5) := rfl

/-- Repaired conserved vortex state using `isovortexRepairedVel` and `eulerTotalEnergyStd`. -/
noncomputable def isovortexRepairedState (t x y : ℝ) : Fin 4 → ℝ
  | 0 => isovortexDensity t x y | 1 => isovortexDensity t x y * (isovortexRepairedVel t x y).1
  | 2 => isovortexDensity t x y * (isovortexRepairedVel t x y).2
  | 3 => eulerTotalEnergyStd (isovortexDensity t x y) (isovortexRepairedVel t x y).1
      (isovortexRepairedVel t x y).2 (isovortexPressure t x y) (7 / 5)

/-- Definitional unfolding of `isovortexRepairedState`. -/
lemma isovortexRepairedState_def (t x y : ℝ) : isovortexRepairedState t x y = fun
    | 0 => isovortexDensity t x y | 1 => isovortexDensity t x y * (isovortexRepairedVel t x y).1
    | 2 => isovortexDensity t x y * (isovortexRepairedVel t x y).2
    | 3 => eulerTotalEnergyStd (isovortexDensity t x y) (isovortexRepairedVel t x y).1
        (isovortexRepairedVel t x y).2 (isovortexPressure t x y) (7 / 5) := rfl

private lemma isovortex_density_pos (t x y : ℝ) : 0 < isovortexDensity t x y :=
  Real.rpow_pos_of_pos (isovortex_base_pos t x y).2 _

private lemma hasDerivAt_isovortexGaussian (t x y : ℝ) :
    HasDerivAt (fun τ ↦ isovortexGaussian τ x y)
      ((4 / 9 : ℝ) * ((x - t) + (y - t)) * isovortexGaussian t x y) t ∧
    HasDerivAt (fun ξ ↦ isovortexGaussian t ξ y)
      (-(4 / 9 : ℝ) * (x - t) * isovortexGaussian t x y) x ∧
    HasDerivAt (fun η ↦ isovortexGaussian t x η)
      (-(4 / 9 : ℝ) * (y - t) * isovortexGaussian t x y) y := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun τ ↦ (x - τ) ^ 2) (-2 * (x - t)) t :=
      (((hasDerivAt_id' t).const_sub x).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ (y - τ) ^ 2) (-2 * (y - t)) t :=
      (((hasDerivAt_id' t).const_sub y).pow 2).congr_deriv (by ring)
    exact ((((h1.add h2).const_sub 1).div_const (2 * (3 / 2 : ℝ) ^ 2)).exp).congr_deriv
      (by simp [isovortexGaussian]; ring)
  · have h1 : HasDerivAt (fun ξ ↦ (ξ - t) ^ 2) (2 * (x - t)) x :=
      (((hasDerivAt_id' x).sub_const t).pow 2).congr_deriv (by ring)
    exact ((((h1.add_const ((y - t) ^ 2)).const_sub 1).div_const
      (2 * (3 / 2 : ℝ) ^ 2)).exp).congr_deriv (by simp [isovortexGaussian]; ring)
  · have h1 : HasDerivAt (fun η ↦ (η - t) ^ 2) (2 * (y - t)) y :=
      (((hasDerivAt_id' y).sub_const t).pow 2).congr_deriv (by ring)
    exact ((((h1.const_add ((x - t) ^ 2)).const_sub 1).div_const
      (2 * (3 / 2 : ℝ) ^ 2)).exp).congr_deriv (by simp [isovortexGaussian]; ring)

private lemma hasDerivAt_isovortex_thermo (t x y : ℝ) :
    let K : ℝ := (27 / 2 : ℝ) / (2 * Real.pi * (3 / 2 : ℝ))
    let g := isovortexGaussian t x y; let B := isovortexBase t x y
    let cB : ℝ := (27 / 2 : ℝ) ^ 2 * (2 / 5 : ℝ) ^ 2 * ((7 / 5 : ℝ) - 1) / (8 * Real.pi ^ 2)
    let A_ρ : ℝ := (5 / 2 : ℝ) * B ^ (3 / 2 : ℝ) * (2 * cB * (4 / 9 : ℝ) * g ^ 2)
    (HasDerivAt (fun τ ↦ isovortexDensity τ x y) (-A_ρ * ((x - t) + (y - t))) t ∧
      HasDerivAt (fun ξ ↦ isovortexDensity t ξ y) (A_ρ * (x - t)) x ∧
      HasDerivAt (fun η ↦ isovortexDensity t x η) (A_ρ * (y - t)) y) ∧
    (HasDerivAt (fun τ ↦ isovortexPressure τ x y)
        (-K ^ 2 * isovortexDensity t x y * g ^ 2 * ((x - t) + (y - t))) t ∧
      HasDerivAt (fun ξ ↦ isovortexPressure t ξ y)
        (K ^ 2 * isovortexDensity t x y * g ^ 2 * (x - t)) x ∧
      HasDerivAt (fun η ↦ isovortexPressure t x η)
        (K ^ 2 * isovortexDensity t x y * g ^ 2 * (y - t)) y) := by
  intro K g B cB A_ρ
  obtain ⟨hgt, hgx, hgy⟩ := hasDerivAt_isovortexGaussian t x y
  have hB_pos : ∀ a b c : ℝ, 0 < isovortexBase a b c := fun a b c ↦ (isovortex_base_pos a b c).2
  have hB_eq : ∀ a b c : ℝ, isovortexBase a b c = 1 - cB * isovortexGaussian a b c ^ 2 :=
    fun _ _ _ ↦ by simp only [isovortexBase, cB]; ring
  have hB_t : HasDerivAt (fun τ ↦ isovortexBase τ x y)
      (-2 * cB * (4 / 9 : ℝ) * g ^ 2 * ((x - t) + (y - t))) t := by
    simp_rw [hB_eq]
    exact (((hasDerivAt_fun_sq hgt).const_mul cB).const_sub 1).congr_deriv (by ring)
  have hB_x : HasDerivAt (fun ξ ↦ isovortexBase t ξ y)
      (2 * cB * (4 / 9 : ℝ) * g ^ 2 * (x - t)) x := by
    simp_rw [hB_eq]
    exact (((hasDerivAt_fun_sq hgx).const_mul cB).const_sub 1).congr_deriv (by ring)
  have hB_y : HasDerivAt (fun η ↦ isovortexBase t x η)
      (2 * cB * (4 / 9 : ℝ) * g ^ 2 * (y - t)) y := by
    simp_rw [hB_eq]
    exact (((hasDerivAt_fun_sq hgy).const_mul cB).const_sub 1).congr_deriv (by ring)
  have hexp1 : (1 : ℝ) / ((7 / 5 : ℝ) - 1) = 5 / 2 := by norm_num
  have hexp2 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  have hp_eq : ∀ a b c : ℝ, isovortexPressure a b c =
      isovortexBase a b c ^ (7 / 2 : ℝ) / ((7 / 5 : ℝ) * (2 / 5 : ℝ) ^ 2) := fun a b c ↦ by
    simp only [isovortexPressure, isovortexDensity, hexp1, ← Real.rpow_mul (hB_pos a b c).le]
    norm_num
  have hK_id : (7 / 2 : ℝ) / ((7 / 5 : ℝ) * (2 / 5 : ℝ) ^ 2) * (2 * cB * (4 / 9 : ℝ)) = K ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; simp only [cB, K]; field_simp [hpi]; ring
  have hρ_pow : B ^ ((7 / 2 : ℝ) - 1) = isovortexDensity t x y := by
    simp only [isovortexDensity, hexp1]; norm_num [B]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [isovortexDensity, hexp1]
    exact (hB_t.rpow_const (Or.inl (hB_pos t x y).ne')).congr_deriv
      (by rw [hexp2]; dsimp only [A_ρ, B]; ring)
  · simp only [isovortexDensity, hexp1]
    exact (hB_x.rpow_const (Or.inl (hB_pos t x y).ne')).congr_deriv
      (by rw [hexp2]; dsimp only [A_ρ, B]; ring)
  · simp only [isovortexDensity, hexp1]
    exact (hB_y.rpow_const (Or.inl (hB_pos t x y).ne')).congr_deriv
      (by rw [hexp2]; dsimp only [A_ρ, B]; ring)
  · simp_rw [hp_eq]
    refine ((hB_t.rpow_const (Or.inl (hB_pos t x y).ne')).div_const _).congr_deriv ?_
    rw [hρ_pow]; linear_combination -isovortexDensity t x y * g ^ 2 * ((x - t) + (y - t)) * hK_id
  · simp_rw [hp_eq]
    refine ((hB_x.rpow_const (Or.inl (hB_pos t x y).ne')).div_const _).congr_deriv ?_
    rw [hρ_pow]; linear_combination isovortexDensity t x y * g ^ 2 * (x - t) * hK_id
  · simp_rw [hp_eq]
    refine ((hB_y.rpow_const (Or.inl (hB_pos t x y).ne')).div_const _).congr_deriv ?_
    rw [hρ_pow]; linear_combination isovortexDensity t x y * g ^ 2 * (y - t) * hK_id

/-- **Erratum Disproof (Sec. 10.2.2, line 1660)**: `isovortexPaperVel` violates the compressible
Euler continuity equation `∂_t ρ + ∂_x (ρ v_x) + ∂_y (ρ v_y) ≠ 0` at `(0, 0, 0)`. -/
theorem erratum_isovortex_radialVel_continuity :
    compressibleEulerResidual (7 / 5) isovortexPaperState 0 0 0 0 ≠ 0 := by
  obtain ⟨⟨hρ_t, hρ_x, hρ_y⟩, _⟩ := hasDerivAt_isovortex_thermo 0 0 0
  obtain ⟨_, hgx, hgy⟩ := hasDerivAt_isovortexGaussian 0 0 0
  let K : ℝ := (27 / 2 : ℝ) / (2 * Real.pi * (3 / 2 : ℝ))
  have hsub0 : HasDerivAt (fun ξ : ℝ ↦ ξ - 0) 1 0 := (hasDerivAt_id' (0 : ℝ)).sub_const 0
  have hpx : ∀ ξ : ℝ, (isovortexPaperVel 0 ξ 0).1 = 1 + K * isovortexGaussian 0 ξ 0 * (ξ - 0) :=
    fun ξ ↦ by simp only [isovortexPaperVel, K]; ring
  have hpy : ∀ η : ℝ, (isovortexPaperVel 0 0 η).2 = 1 + K * isovortexGaussian 0 0 η * (η - 0) :=
    fun η ↦ by simp only [isovortexPaperVel, K]; ring
  have hvx : HasDerivAt (fun ξ ↦ (isovortexPaperVel 0 ξ 0).1) (K * isovortexGaussian 0 0 0) 0 := by
    simp_rw [hpx]; exact (((hgx.const_mul K).mul hsub0).const_add 1).congr_deriv (by simp)
  have hvy : HasDerivAt (fun η ↦ (isovortexPaperVel 0 0 η).2) (K * isovortexGaussian 0 0 0) 0 := by
    simp_rw [hpy]; exact (((hgy.const_mul K).mul hsub0).const_add 1).congr_deriv (by simp)
  have hfx : HasDerivAt (fun ξ ↦ isovortexDensity 0 ξ 0 * (isovortexPaperVel 0 ξ 0).1)
      (isovortexDensity 0 0 0 * (K * isovortexGaussian 0 0 0)) 0 :=
    (hasDerivAt_fun_mul hρ_x hvx).congr_deriv (by simp [isovortexPaperVel])
  have hfy : HasDerivAt (fun η ↦ isovortexDensity 0 0 η * (isovortexPaperVel 0 0 η).2)
      (isovortexDensity 0 0 0 * (K * isovortexGaussian 0 0 0)) 0 :=
    (hasDerivAt_fun_mul hρ_y hvy).congr_deriv (by simp [isovortexPaperVel])
  have hres : compressibleEulerResidual (7 / 5) isovortexPaperState 0 0 0 0 =
      2 * isovortexDensity 0 0 0 * K * isovortexGaussian 0 0 0 := by
    change deriv (fun τ ↦ isovortexDensity τ 0 0) 0 +
      deriv (fun ξ ↦ isovortexDensity 0 ξ 0 * (isovortexPaperVel 0 ξ 0).1) 0 +
      deriv (fun η ↦ isovortexDensity 0 0 η * (isovortexPaperVel 0 0 η).2) 0 = _
    rw [hρ_t.deriv, hfx.deriv, hfy.deriv]; ring
  rw [hres]
  have hK_pos : 0 < K := by positivity [Real.pi_pos]
  exact ne_of_gt (mul_pos (mul_pos (mul_pos zero_lt_two (isovortex_density_pos 0 0 0)) hK_pos)
    (Real.exp_pos _))

private lemma hasDerivAt_isovortexRepairedVel (t x y : ℝ) :
    let K : ℝ := (27 / 2 : ℝ) / (2 * Real.pi * (3 / 2 : ℝ))
    let g := isovortexGaussian t x y; let cx := x - t; let cy := y - t
    let dux := (4 / 9 : ℝ) * K * cx * cy * g; let duy := K * g * (-(4 / 9 : ℝ) * cy ^ 2 + 1)
    let dvx := K * g * (1 - (4 / 9 : ℝ) * cx ^ 2); let dvy := -(4 / 9 : ℝ) * K * cx * cy * g
    (HasDerivAt (fun τ ↦ (isovortexRepairedVel τ x y).1) (-dux - (-duy)) t ∧
      HasDerivAt (fun ξ ↦ (isovortexRepairedVel t ξ y).1) dux x ∧
      HasDerivAt (fun η ↦ (isovortexRepairedVel t x η).1) (-duy) y) ∧
    (HasDerivAt (fun τ ↦ (isovortexRepairedVel τ x y).2) (-dvx - dvy) t ∧
      HasDerivAt (fun ξ ↦ (isovortexRepairedVel t ξ y).2) dvx x ∧
      HasDerivAt (fun η ↦ (isovortexRepairedVel t x η).2) dvy y) := by
  intro K g cx cy dux duy dvx dvy
  obtain ⟨hgt, hgx, hgy⟩ := hasDerivAt_isovortexGaussian t x y
  have hvel1 : ∀ a b c : ℝ, (isovortexRepairedVel a b c).1 =
      1 - K * isovortexGaussian a b c * (c - a) :=
    fun _ _ _ ↦ by simp only [isovortexRepairedVel, K]; ring
  have hvel2 : ∀ a b c : ℝ, (isovortexRepairedVel a b c).2 =
      1 + K * isovortexGaussian a b c * (b - a) :=
    fun _ _ _ ↦ by simp only [isovortexRepairedVel, K]; ring
  simp_rw [hvel1, hvel2]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact (((hgt.const_mul K).mul ((hasDerivAt_id' t).const_sub y)).const_sub 1).congr_deriv
      (by dsimp only [dux, duy, g, cx, cy]; ring)
  · exact (((hgx.const_mul K).mul_const cy).const_sub 1).congr_deriv
      (by dsimp only [dux, g, cx, cy]; ring)
  · exact (((hgy.const_mul K).mul ((hasDerivAt_id' y).sub_const t)).const_sub 1).congr_deriv
      (by dsimp only [duy, g, cy]; ring)
  · exact (((hgt.const_mul K).mul ((hasDerivAt_id' t).const_sub x)).const_add 1).congr_deriv
      (by dsimp only [dvx, dvy, g, cx, cy]; ring)
  · exact (((hgx.const_mul K).mul ((hasDerivAt_id' x).sub_const t)).const_add 1).congr_deriv
      (by dsimp only [dvx, g, cx]; ring)
  · exact (((hgy.const_mul K).mul_const cx).const_add 1).congr_deriv
      (by dsimp only [dvy, g, cx, cy]; ring)

private lemma isovortexRepaired_flux_eq (t x y : ℝ) :
    let ρ := isovortexDensity t x y; let vx := (isovortexRepairedVel t x y).1
    let vy := (isovortexRepairedVel t x y).2; let p := isovortexPressure t x y
    let E := eulerTotalEnergyStd ρ vx vy p (7 / 5)
    compressibleEulerFluxX (7 / 5) (isovortexRepairedState t x y) =
      (fun | 0 => ρ * vx | 1 => ρ * vx ^ 2 + p | 2 => ρ * vx * vy | 3 => (E + p) * vx) ∧
    compressibleEulerFluxY (7 / 5) (isovortexRepairedState t x y) =
      (fun | 0 => ρ * vy | 1 => ρ * vx * vy | 2 => ρ * vy ^ 2 + p | 3 => (E + p) * vy) := by
  have hρ : isovortexDensity t x y ≠ 0 := (isovortex_density_pos t x y).ne'
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [compressibleEulerFluxX, compressibleEulerFluxY, isovortexRepairedState,
      eulerTotalEnergyStd] <;> field_simp [hρ] <;> ring

/-- **Full 2D Compressible Euler Solution Theorem**: under `isovortexRepairedVel` and
`eulerTotalEnergyStd`, all four components `(ρ, ρ v_x, ρ v_y, E)` of `\label{eq:EulerEqs}`
vanish identically on `ℝ^3`. -/
theorem isovortex_repaired_solves_compressibleEuler (t x y : ℝ) :
    compressibleEulerResidual (7 / 5) isovortexRepairedState t x y = 0 := by
  obtain ⟨⟨hρ_t, hρ_x, hρ_y⟩, ⟨hp_t, hp_x, hp_y⟩⟩ := hasDerivAt_isovortex_thermo t x y
  obtain ⟨⟨hvx_t, hvx_x, hvx_y⟩, ⟨hvy_t, hvy_x, hvy_y⟩⟩ := hasDerivAt_isovortexRepairedVel t x y
  have hE_t := (hp_t.div_const ((7 / 5 : ℝ) - 1)).add
    ((hasDerivAt_fun_mul hρ_t (hasDerivAt_fun_add (hasDerivAt_fun_sq hvx_t)
      (hasDerivAt_fun_sq hvy_t))).div_const 2)
  have hE_x := (hp_x.div_const ((7 / 5 : ℝ) - 1)).add
    ((hasDerivAt_fun_mul hρ_x (hasDerivAt_fun_add (hasDerivAt_fun_sq hvx_x)
      (hasDerivAt_fun_sq hvy_x))).div_const 2)
  have hE_y := (hp_y.div_const ((7 / 5 : ℝ) - 1)).add
    ((hasDerivAt_fun_mul hρ_y (hasDerivAt_fun_add (hasDerivAt_fun_sq hvx_y)
      (hasDerivAt_fun_sq hvy_y))).div_const 2)
  have hfx := fun a b c ↦ (isovortexRepaired_flux_eq a b c).1
  have hfy := fun a b c ↦ (isovortexRepaired_flux_eq a b c).2
  ext i; fin_cases i
  · simp only [compressibleEulerResidual, Pi.zero_apply, hfx, hfy, isovortexRepairedState]
    rw [hρ_t.deriv, (hasDerivAt_fun_mul hρ_x hvx_x).deriv, (hasDerivAt_fun_mul hρ_y hvy_y).deriv]
    simp only [isovortexRepairedVel]; ring
  · simp only [compressibleEulerResidual, Pi.zero_apply, hfx, hfy, isovortexRepairedState]
    rw [(hasDerivAt_fun_mul hρ_t hvx_t).deriv,
      (hasDerivAt_fun_add (hasDerivAt_fun_mul hρ_x (hasDerivAt_fun_sq hvx_x)) hp_x).deriv,
      (hasDerivAt_fun_mul (hasDerivAt_fun_mul hρ_y hvx_y) hvy_y).deriv]
    simp only [isovortexRepairedVel]; ring
  · simp only [compressibleEulerResidual, Pi.zero_apply, hfx, hfy, isovortexRepairedState]
    rw [(hasDerivAt_fun_mul hρ_t hvy_t).deriv,
      (hasDerivAt_fun_mul (hasDerivAt_fun_mul hρ_x hvx_x) hvy_x).deriv,
      (hasDerivAt_fun_add (hasDerivAt_fun_mul hρ_y (hasDerivAt_fun_sq hvy_y)) hp_y).deriv]
    simp only [isovortexRepairedVel]; ring
  · simp only [compressibleEulerResidual, Pi.zero_apply, hfx, hfy, isovortexRepairedState,
      eulerTotalEnergyStd]
    have hEt' : HasDerivAt (fun τ ↦ isovortexPressure τ x y / (7 / 5 - 1) +
        isovortexDensity τ x y * ((isovortexRepairedVel τ x y).1 ^ 2 +
          (isovortexRepairedVel τ x y).2 ^ 2) / 2) _ t := hE_t
    have hEx' : HasDerivAt (fun ξ ↦ (isovortexPressure t ξ y / (7 / 5 - 1) +
        isovortexDensity t ξ y * ((isovortexRepairedVel t ξ y).1 ^ 2 +
          (isovortexRepairedVel t ξ y).2 ^ 2) / 2 + isovortexPressure t ξ y) *
          (isovortexRepairedVel t ξ y).1) _ x :=
      hasDerivAt_fun_mul (hasDerivAt_fun_add hE_x hp_x) hvx_x
    have hEy' : HasDerivAt (fun η ↦ (isovortexPressure t x η / (7 / 5 - 1) +
        isovortexDensity t x η * ((isovortexRepairedVel t x η).1 ^ 2 +
          (isovortexRepairedVel t x η).2 ^ 2) / 2 + isovortexPressure t x η) *
          (isovortexRepairedVel t x η).2) _ y :=
      hasDerivAt_fun_mul (hasDerivAt_fun_add hE_y hp_y) hvy_y
    rw [hEt'.deriv, hEx'.deriv, hEy'.deriv]; simp only [isovortexRepairedVel]; norm_num; ring

end CompressibleEulerIsentropicVortex

end NumericalAnalysis

end Papers.arxiv_2402_12140
