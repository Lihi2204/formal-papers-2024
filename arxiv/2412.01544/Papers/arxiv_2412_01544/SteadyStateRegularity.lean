module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01544.VelocityAndCenterBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Dirichlet Uniqueness, Radial `C²` Poisson Regularity, and Distributional Vlasov Equation

This module formalizes the elliptic boundary-value uniqueness, classical `C²` potential regularity,
and distributional stationary Vlasov equation for Section 3 and Theorem 5.2 of Håkan Andréasson,
Markus Kunze, and Gerhard Rein, *Steady states of the spherically symmetric Vlasov-Poisson system
as fixed points of a mass-preserving algorithm* (`arXiv:2412.01544v1`), under standard Lean axioms:
1. **Dirichlet boundary-value uniqueness on `B = ball 0 1`** (`main.tex`, lines 239–241):
   `U_ρ(x) = -1` on `∂B` for `ρ ∈ D`, and `U_ρ` uniquely solves `Δ U = 4π ρ` on `B`, `U = -1` on
   `∂B` (`gravPotential_extendZeroLp_eq_neg_one_of_mem_sphere`,
   `eqOn_gravPotential_extendZeroLp_of_dirichlet_bvp`).
2. **Global `C²` regularity, classical Poisson equation, and decay at infinity**: for any
   continuous nonnegative profile `g : ℝ → ℝ` vanishing on `[1, ∞)`, `gravPotential (fun y ↦ g ‖y‖)`
   is `C²(ℝ³)`, solves `Δ U(x) = 4π g ‖x‖` everywhere on `ℝ³`, and tends to `0` at infinity
   (`contDiff_two_gravPotential_radial_of_continuous`,
   `laplacian_gravPotential_radial_of_continuous`, `tendsto_gravPotential_radial_cocompact`).
3. **Distributional stationary Vlasov equation for `polytropicAnsatz E₀ k U`** (`k > -1`,
   `U ∈ C²(ℝ³)`): phase-space integrability and weak stationary Vlasov identity
   (`integrable_uncurry_polytropicAnsatz`, `isDistributionalVlasovSol_polytropicAnsatz`).

## Main declarations
* `Papers.«arxiv-2412.01544».gravPotential_extendZeroLp_eq_neg_one_of_mem_sphere`
* `Papers.«arxiv-2412.01544».eqOn_gravPotential_extendZeroLp_of_dirichlet_bvp`
* `Papers.«arxiv-2412.01544».contDiff_two_gravPotential_radial_of_continuous`
* `Papers.«arxiv-2412.01544».laplacian_gravPotential_radial_of_continuous`
* `Papers.«arxiv-2412.01544».tendsto_gravPotential_radial_cocompact`
* `Papers.«arxiv-2412.01544».integrable_uncurry_polytropicAnsatz`
* `Papers.«arxiv-2412.01544».isDistributionalVlasovSol_polytropicAnsatz`

## Source correspondence
* `main.tex` (`arXiv:2412.01544v1`): Section 2 (lines 159–175),
  Section 3 (`\label{sect_T}`, lines 239–241), and Section 5, Theorem 5.2 (`\label{main_thm}`,
  lines 427–438).
-/

public section
noncomputable section
namespace Papers.arxiv_2412_01544

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Dirichlet Boundary-Value Problem Uniqueness on `B = ball 0 1` -/

section DirichletUniqueness

/-- For `ρ ∈ polytropeSpace p` (`p > 3/2`), the gravitational potential `U_ρ` equals `-1` on the
unit sphere `∂B = sphere 0 1`. -/
theorem gravPotential_extendZeroLp_eq_neg_one_of_mem_sphere {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    gravPotential (extendZeroLp ρ) x = -1 := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int, _, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  rw [gravPotential_congr_ae hae x]
  exact gravPotential_radial_sphere_one hg_meas hg_nn hrad_int hrad_mass
    (mem_sphere_zero_iff_norm.mp hx)

/-- **Dirichlet uniqueness for `U_ρ` on `closedBall 0 1`**: for `ρ ∈ polytropeSpace p`
(`p > 3/2`), `gravPotential (extendZeroLp ρ)` is the unique function continuous on `closedBall 0 1`
that equals `-1` on `sphere 0 1` and solves `Δ U = 4π ρ` distributionally on `ball 0 1`. -/
theorem eqOn_gravPotential_extendZeroLp_of_dirichlet_bvp {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {U : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU_cont : ContinuousOn U (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hU_bdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, U x = -1)
    (hU_weak : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      ∫ x, Δ φ x * U x = 4 * Real.pi * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ x * (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x) :
    Set.EqOn U (gravPotential (extendZeroLp ρ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (1 ≤ p) := ⟨one_le_of_three_halves_lt hp⟩
  let Ω : TopologicalSpace.Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  set Uρ : E3 → ℝ := gravPotential (extendZeroLp ρ)
  set W : E3 → ℝ := U - Uρ
  have hUρ_cont : Continuous Uρ := continuous_gravPotential_extendZeroLp hp ρ
  have hW_cont : ContinuousOn W (Metric.closedBall (0 : E3) 1) := hU_cont.sub hUρ_cont.continuousOn
  have hW_cont_ball : ContinuousOn W Ω := hW_cont.mono Metric.ball_subset_closedBall
  have hW_weak : TauCeti.WeaklyHarmonicOn volume Ω W := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hW_cont_ball.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ ↦ ?_⟩
    have hφ_cd2 : ContDiff ℝ 2 (φ : E3 → ℝ) := φ.contDiff.of_le (by simp)
    have hintU : Integrable (fun x : E3 ↦ Δ (φ : E3 → ℝ) x * U x) volume := by
      have hc_all : Continuous (fun x : E3 ↦ Δ (φ : E3 → ℝ) x * U x) := by
        rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ Metric.ball (0 : E3) 1
        · exact ((hφ_cd2.continuous_laplacian.continuousOn.mul hU_cont).mono
            Metric.ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hx)
        · have hnot : x ∉ tsupport (Δ (φ : E3 → ℝ)) := fun hm ↦
            hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset (φ : E3 → ℝ) hm))
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      exact hc_all.integrable_of_hasCompactSupport
        (HasCompactSupport.laplacian φ.hasCompactSupport).mul_right
    have hintUρ : Integrable (fun x : E3 ↦ Δ (φ : E3 → ℝ) x * Uρ x) volume :=
      (hφ_cd2.continuous_laplacian.mul hUρ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.laplacian φ.hasCompactSupport).mul_right
    rw [show (fun x : E3 ↦ Δ (φ : E3 → ℝ) x • W x) =
      fun x : E3 ↦ Δ (φ : E3 → ℝ) x * U x - Δ (φ : E3 → ℝ) x * Uρ x from funext fun x ↦ by
        simp only [W, Pi.sub_apply, smul_eq_mul]; ring,
      integral_sub hintU hintUρ,
      hU_weak φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset,
      integral_laplacian_mul_gravPotential_extendZeroLp ρ hφ_cd2 φ.hasCompactSupport, sub_self]
  have hW_harm : HarmonicOnNhd W (interior (Metric.closedBall (0 : E3) 1)) := by
    rw [interior_closedBall (0 : E3) one_ne_zero]
    exact (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hW_cont_ball).mpr hW_weak
  have h0_harm : HarmonicOnNhd (0 : E3 → ℝ) (interior (Metric.closedBall (0 : E3) 1)) := by
    rw [interior_closedBall (0 : E3) one_ne_zero]
    exact (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn
      (μ := (volume : Measure E3)) (Ω := Ω) continuousOn_const).mpr TauCeti.weaklyHarmonicOn_zero
  have hW_zero : Set.EqOn W 0 (Metric.closedBall (0 : E3) 1) := by
    refine TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall (0 : E3) 1)
      hW_cont continuousOn_const hW_harm h0_harm ?_
    rw [frontier_closedBall (0 : E3) one_ne_zero]; intro x hx
    simp only [W, Uρ, Pi.sub_apply, Pi.zero_apply, hU_bdry x hx,
      gravPotential_extendZeroLp_eq_neg_one_of_mem_sphere hp hρ hx, sub_self]
  intro x hx; simpa only [W, Uρ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using hW_zero hx

end DirichletUniqueness

/-! ### 2. Global `C²` Regularity and Classical Poisson Equation for Continuous Radial Densities -/

section ContinuousRadialRegularity

/-- Removable point singularity for Fréchet differentiability at `0`. -/
private lemma hasFDerivAt_zero_of_punctured {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {f' : E3 → E3 →L[ℝ] F} (hf_cont : Continuous f)
    (hf_deriv : ∀ x : E3, x ≠ 0 → HasFDerivAt f (f' x) x) (hf'_cont : ContinuousAt f' 0) :
    HasFDerivAt f (f' 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf'_cont c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ_pos] with x hx
  simp only [sub_zero]; by_cases hx0 : x = 0
  · subst hx0; simp
  · let γ : ℝ → F := fun t ↦ f (t • x) - f 0 - t • f' 0 x
    have hγ_cont : Continuous γ :=
      (hf_cont.comp (continuous_id.smul continuous_const)).sub continuous_const |>.sub
        (continuous_id.smul continuous_const)
    have hε_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖γ 1 - γ ε‖ ≤ c * ‖x‖ * (1 - ε) := fun ε hε ↦ by
      have hderiv : ∀ t ∈ Set.Icc ε 1,
          HasDerivWithinAt γ ((f' (t • x) - f' 0) x) (Set.Icc ε 1) t := fun t ht ↦ by
        have htx0 : t • x ≠ 0 := smul_ne_zero (lt_of_lt_of_le hε.1 ht.1).ne' hx0
        have hlin : HasDerivAt (fun r : ℝ ↦ r • x) x t := by
          simpa [one_smul] using (hasDerivAt_id t).smul_const x
        have h1 := ((hf_deriv (t • x) htx0).comp_hasDerivAt t hlin).sub_const (f 0)
        have h2 : HasDerivAt (fun r : ℝ ↦ r • f' 0 x) (f' 0 x) t := by
          simpa [one_smul] using (hasDerivAt_id t).smul_const (f' 0 x)
        exact (by rw [sub_apply]; exact h1.sub h2 : HasDerivAt γ _ t).hasDerivWithinAt
      have hbound : ∀ t ∈ Set.Ico ε 1, ‖(f' (t • x) - f' 0) x‖ ≤ c * ‖x‖ := fun t ht ↦ by
        have htx_ball : t • x ∈ Metric.ball (0 : E3) δ := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le hε.1 ht.1).le]
          exact (mul_le_of_le_one_left (norm_nonneg x) ht.2.le).trans_lt (mem_ball_zero_iff.mp hx)
        have hdist : ‖f' (t • x) - f' 0‖ < c := by simpa [dist_eq_norm] using hδ htx_ball
        exact ((f' (t • x) - f' 0).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x))
      exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
        (Set.right_mem_Icc.mpr hε.2.le)
    have hlimL : Tendsto (fun ε : ℝ ↦ ‖γ 1 - γ ε‖) (𝓝[>] 0) (𝓝 ‖γ 1 - γ 0‖) :=
      (((continuous_const.sub hγ_cont).norm).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun ε : ℝ ↦ c * ‖x‖ * (1 - ε)) (𝓝[>] 0) (𝓝 (c * ‖x‖ * (1 - 0))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa [γ] using le_of_tendsto_of_tendsto hlimL hlimR
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hε_bound)

private def radialEnclosedMean (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ t in (0 : ℝ)..1, t ^ 2 * g (t * r)
private def radialPotentialProfile (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ 2 * radialEnclosedMean g r - 4 * Real.pi * ∫ s in r..1, s * g s
private def radialForceHessian (g : ℝ → ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  if x = 0 then ((4 * Real.pi / 3) * g 0) • ContinuousLinearMap.id ℝ E3
  else radialEnclosedMean g ‖x‖ • ContinuousLinearMap.id ℝ E3 +
    ((4 * Real.pi * g ‖x‖ - 3 * radialEnclosedMean g ‖x‖) / ‖x‖ ^ 2) •
      ContinuousLinearMap.smulRight (innerSL ℝ x) x

private lemma continuous_radialEnclosedMean {g : ℝ → ℝ} (hg_cont : Continuous g) :
    Continuous (radialEnclosedMean g) :=
  continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow 2).mul (hg_cont.comp (continuous_snd.mul continuous_fst))) 0 1

private lemma radialEnclosedMean_zero (g : ℝ → ℝ) :
    radialEnclosedMean g 0 = (4 * Real.pi / 3) * g 0 := by
  dsimp only [radialEnclosedMean]
  have hc : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t ^ 2 * g (t * 0) = g 0 * t ^ 2 := fun t _ ↦ by
    rw [mul_zero]; ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

private lemma radialEnclosedMean_mul_cube (g : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ^ 3 * radialEnclosedMean g r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * g s := by
  dsimp only [radialEnclosedMean]
  have hsub := intervalIntegral.integral_comp_mul_right (fun s : ℝ ↦ s ^ 2 * g s) hr (a := 0)
    (b := 1); simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  have h1 : (∫ t in (0 : ℝ)..1, t ^ 2 * g (t * r)) =
      (r ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, (t * r) ^ 2 * g (t * r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by field_simp [hr]
  rw [h1, hsub]; field_simp [hr]

private lemma gravPotential_radial_eq_profile {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_supp : ∀ r, 1 ≤ r → g r = 0) (x : E3) :
    gravPotential (fun y : E3 ↦ g ‖y‖) x = radialPotentialProfile g ‖x‖ := by
  have hae_ext : (fun y : E3 ↦ g ‖y‖) =ᵐ[volume] fun y : E3 ↦ radialExtendZero g ‖y‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with y hy0
    by_cases hy1 : ‖y‖ < 1
    · exact (radialExtendZero_of_mem g ⟨norm_pos_iff.mpr hy0, hy1⟩).symm
    · rw [hg_supp ‖y‖ (not_lt.mp hy1), radialExtendZero_of_notMem g (fun h ↦ hy1 h.2)]
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero, gravPotential_def]; simp only [zero_sub, norm_neg]
    have hball_eq : (∫ y : E3, g ‖y‖ / ‖y‖) = ∫ y in Metric.ball (0 : E3) 1, g ‖y‖ / ‖y‖ := by
      rw [← integral_indicator measurableSet_ball]; congr 1; ext y
      by_cases hy : y ∈ Metric.ball (0 : E3) 1
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy,
          hg_supp ‖y‖ (not_lt.mp (by simpa [mem_ball_zero_iff] using hy)), zero_div]
    have hball_int : IntegrableOn (fun y : E3 ↦ g ‖y‖ / ‖y‖) (Metric.ball 0 1) volume := by
      rw [integrableOn_ball_radial_iff (φ := fun s : ℝ ↦ g s / s)]
      have hint_sg : IntegrableOn (fun s : ℝ ↦ s * g s) (Set.Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          ((continuous_id.mul hg_cont).intervalIntegrable 0 1)
      exact hint_sg.congr_fun (fun s hs ↦ by field_simp [hs.1.ne']) measurableSet_Ioo
    rw [hball_eq, setIntegral_ball_eq_four_pi_integral (fun s : ℝ ↦ g s / s) zero_le_one hball_int]
    have hc : ∀ s ∈ Set.uIoc (0 : ℝ) 1, s ^ 2 * (g s / s) = s * g s := fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs; field_simp [hs.1.ne']
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hc)]; dsimp [radialPotentialProfile]; ring
  · set r : ℝ := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx0
    have hint_Ioi : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume := by
      have hc : Set.EqOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s)
          ((Set.Ioo (0 : ℝ) 1).indicator fun s ↦ s ^ 2 * g s) (Set.Ioi 0) := fun s hs ↦ by
        dsimp only; by_cases hs1 : s < 1
        · rw [radialExtendZero_of_mem g ⟨hs, hs1⟩, Set.indicator_of_mem (⟨hs, hs1⟩ : s ∈ Ioo 0 1)]
        · rw [radialExtendZero_of_notMem g (fun h ↦ hs1 h.2), mul_zero,
            Set.indicator_of_notMem (fun h : s ∈ Ioo 0 1 ↦ hs1 h.2)]
      have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (((continuous_id.pow 2).mul hg_cont).intervalIntegrable 0 1)
      exact ((hint_Ioo.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
        (fun s hs ↦ (hc hs).symm) measurableSet_Ioi
    rw [gravPotential_congr_ae hae_ext x,
      gravPotential_radial_formula hg_cont.measurable (fun s hs ↦ hg_nn s hs.1.le) hint_Ioi hx0]
    have hIoo : (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) =
        ∫ s in (0 : ℝ)..r, s ^ 2 * g s := by
      rw [intervalIntegral.integral_of_le hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_; by_cases hs1 : s < 1
      · rw [radialExtendZero_of_mem g ⟨hs.1, hs1⟩]
      · rw [radialExtendZero_of_notMem g (fun h ↦ hs1 h.2), hg_supp s (not_lt.mp hs1)]
    have hIoi : (∫ s in Set.Ioi r, s * radialExtendZero g s) = ∫ s in r..1, s * g s := by
      rcases lt_or_ge r 1 with hr1 | hr1
      · have heq_ind : Set.EqOn (fun s : ℝ ↦ s * radialExtendZero g s)
            ((Set.Ioo r 1).indicator fun s ↦ s * g s) (Set.Ioi r) := fun s hs ↦ by
          dsimp only; by_cases hs1 : s < 1
          · rw [radialExtendZero_of_mem g ⟨hr.trans hs, hs1⟩,
              Set.indicator_of_mem (⟨hs, hs1⟩ : s ∈ Set.Ioo r 1)]
          · rw [radialExtendZero_of_notMem g (fun h ↦ hs1 h.2), mul_zero,
              Set.indicator_of_notMem (fun h : s ∈ Set.Ioo r 1 ↦ hs1 h.2)]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_ind,
          MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
          intervalIntegral.integral_of_le hr1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      · rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            rw [radialExtendZero_of_notMem g (fun h ↦ by linarith [mem_Ioi.mp hs, hr1, h.2]),
              mul_zero],
          intervalIntegral.integral_symm, eq_comm, neg_eq_zero, intervalIntegral.integral_of_le hr1,
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hg_supp s hs.1.le, mul_zero]]
    change -(4 * Real.pi / r) * (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) -
        4 * Real.pi * (∫ s in Set.Ioi r, s * radialExtendZero g s) =
      -r ^ 2 * radialEnclosedMean g r - 4 * Real.pi * ∫ s in r..1, s * g s
    rw [hIoo, hIoi, show -(4 * Real.pi / r) * (∫ s in (0 : ℝ)..r, s ^ 2 * g s) =
      -(4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * g s) / r by ring,
      ← radialEnclosedMean_mul_cube g hr.ne']; congr 1; rw [div_eq_iff hr.ne']; ring

private lemma hasDerivAt_radialPotentialProfile {g : ℝ → ℝ} (hg_cont : Continuous g) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (radialPotentialProfile g) (r * radialEnclosedMean g r) r := by
  have hs2_cont : Continuous fun s : ℝ ↦ s ^ 2 * g s := (continuous_id.pow 2).mul hg_cont
  have hs_cont : Continuous fun s : ℝ ↦ s * g s := continuous_id.mul hg_cont
  let v : ℝ → ℝ := fun u ↦ -(4 * Real.pi / u) * (∫ s in (0 : ℝ)..u, s ^ 2 * g s) -
    4 * Real.pi * ∫ s in u..1, s * g s
  have hev : v =ᶠ[𝓝 r] radialPotentialProfile g := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'; dsimp only [v, radialPotentialProfile]; congr 1
    rw [show -(4 * Real.pi / u) * (∫ s in (0 : ℝ)..u, s ^ 2 * g s) =
      -(4 * Real.pi * ∫ s in (0 : ℝ)..u, s ^ 2 * g s) / u by ring,
      ← radialEnclosedMean_mul_cube g hu0, div_eq_iff hu0]; ring
  have hd_s2 := intervalIntegral.integral_hasDerivAt_right (hs2_cont.intervalIntegrable 0 r)
    (hs2_cont.stronglyMeasurableAtFilter _ _) hs2_cont.continuousAt
  have hd_s_flip : HasDerivAt (fun u : ℝ ↦ ∫ s in u..1, s * g s) (-(r * g r)) r := by
    rw [show (fun u : ℝ ↦ ∫ s in u..1, s * g s) = fun u : ℝ ↦ -∫ s in (1 : ℝ)..u, s * g s from
      funext fun u ↦ intervalIntegral.integral_symm 1 u]
    exact (intervalIntegral.integral_hasDerivAt_right (hs_cont.intervalIntegrable 1 r)
      (hs_cont.stronglyMeasurableAtFilter _ _) hs_cont.continuousAt).neg
  have hd_inv : HasDerivAt (fun u : ℝ ↦ -(4 * Real.pi / u)) (4 * Real.pi / r ^ 2) r := by
    rw [show (fun u : ℝ ↦ -(4 * Real.pi / u)) = fun u : ℝ ↦ -(4 * Real.pi * u⁻¹) from
      funext fun u ↦ by ring]
    exact (((hasDerivAt_inv hr.ne').const_mul (4 * Real.pi)).neg).congr_deriv (by ring)
  refine (((hd_inv.mul hd_s2).sub (hd_s_flip.const_mul (4 * Real.pi))).congr_deriv
    ?_).congr_of_eventuallyEq hev.symm
  rw [show (4 * Real.pi / r ^ 2) * (∫ s in (0 : ℝ)..r, s ^ 2 * g s) +
      (-(4 * Real.pi / r)) * (r ^ 2 * g r) - 4 * Real.pi * (-(r * g r)) =
    (4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * g s) / r ^ 2 by field_simp [hr.ne']; ring,
    ← radialEnclosedMean_mul_cube g hr.ne', div_eq_iff (pow_ne_zero 2 hr.ne')]; ring

private lemma hasDerivAt_radialEnclosedMean {g : ℝ → ℝ} (hg_cont : Continuous g) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (radialEnclosedMean g) ((4 * Real.pi * g r - 3 * radialEnclosedMean g r) / r) r := by
  have hs2_cont : Continuous fun s : ℝ ↦ s ^ 2 * g s := (continuous_id.pow 2).mul hg_cont
  let w : ℝ → ℝ := fun u ↦ (4 * Real.pi / u ^ 3) * ∫ s in (0 : ℝ)..u, s ^ 2 * g s
  have hev : w =ᶠ[𝓝 r] radialEnclosedMean g := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'; dsimp only [w]
    rw [show (4 * Real.pi / u ^ 3) * ∫ s in (0 : ℝ)..u, s ^ 2 * g s =
      (4 * Real.pi * ∫ s in (0 : ℝ)..u, s ^ 2 * g s) / u ^ 3 by ring,
      ← radialEnclosedMean_mul_cube g hu0, div_eq_iff (pow_ne_zero 3 hu0)]; ring
  have hd_s2 := intervalIntegral.integral_hasDerivAt_right (hs2_cont.intervalIntegrable 0 r)
    (hs2_cont.stronglyMeasurableAtFilter _ _) hs2_cont.continuousAt
  have hd_pref : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi / u ^ 3) (-12 * Real.pi / r ^ 4) r := by
    rw [show (fun u : ℝ ↦ 4 * Real.pi / u ^ 3) =
      fun u : ℝ ↦ 4 * Real.pi * (fun x : ℝ ↦ x ^ 3)⁻¹ u from
        funext fun u ↦ by simp [div_eq_mul_inv]]
    exact (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr.ne')).const_mul (4 * Real.pi)).congr_deriv
      (by field_simp [hr.ne']; ring)
  refine ((hd_pref.mul hd_s2).congr_deriv ?_).congr_of_eventuallyEq hev.symm
  have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  have hint_eq : ∫ s in (0 : ℝ)..r, s ^ 2 * g s = r ^ 3 * radialEnclosedMean g r / (4 * Real.pi) :=
    by field_simp [hpi]; linarith [radialEnclosedMean_mul_cube g hr.ne']
  rw [hint_eq]; field_simp [hr.ne', hpi]; ring

private lemma hasFDerivAt_gravPotential_radial_of_continuous {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_supp : ∀ r, 1 ≤ r → g r = 0) (x : E3) :
    HasFDerivAt (gravPotential (fun y : E3 ↦ g ‖y‖))
      (innerSL ℝ (radialEnclosedMean g ‖x‖ • x)) x := by
  rw [show gravPotential (fun y : E3 ↦ g ‖y‖) = fun y : E3 ↦ radialPotentialProfile g ‖y‖ from
    funext (gravPotential_radial_eq_profile hg_cont hg_nn hg_supp)]
  have hu_cont : Continuous (radialPotentialProfile g) := by
    have hs_cont : Continuous fun s : ℝ ↦ s * g s := continuous_id.mul hg_cont
    have hint_cont : Continuous fun r : ℝ ↦ ∫ s in r..1, s * g s := by
      rw [show (fun r : ℝ ↦ ∫ s in r..1, s * g s) = fun r : ℝ ↦ -∫ s in (1 : ℝ)..r, s * g s from
        funext fun r ↦ intervalIntegral.integral_symm 1 r]
      exact (intervalIntegral.continuous_primitive
        (fun a b ↦ hs_cont.intervalIntegrable a b) 1).neg
    exact ((continuous_id.pow 2).neg.mul (continuous_radialEnclosedMean hg_cont)).sub
      (continuous_const.mul hint_cont)
  have hpunc : ∀ y : E3, y ≠ 0 → HasFDerivAt (fun z : E3 ↦ radialPotentialProfile g ‖z‖)
      (innerSL ℝ (radialEnclosedMean g ‖y‖ • y)) y := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    refine ((hasDerivAt_radialPotentialProfile hg_cont hy_pos).comp_hasFDerivAt y
      (TauCeti.hasFDerivAt_norm_of_ne hy)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul]; field_simp [hy_pos.ne']
  by_cases hx0 : x = 0
  · subst hx0; exact hasFDerivAt_zero_of_punctured (hu_cont.comp continuous_norm) hpunc
      ((innerSL ℝ).continuous.comp
        (((continuous_radialEnclosedMean hg_cont).comp continuous_norm).smul
          continuous_id)).continuousAt
  · exact hpunc x hx0

private lemma continuousAt_radialForceHessian_zero {g : ℝ → ℝ} (hg_cont : Continuous g) :
    ContinuousAt (radialForceHessian g) 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0))
    (ε / (16 * Real.pi)) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩; rw [dist_eq_norm]; by_cases hy0 : y = 0
  · subst hy0; simp [hε]
  · dsimp only [radialForceHessian]; simp only [hy0, ↓reduceIte]
    set a : ℝ := radialEnclosedMean g ‖y‖ - (4 * Real.pi / 3) * g 0
    set b : ℝ := 4 * Real.pi * g ‖y‖ - 3 * radialEnclosedMean g ‖y‖
    let P : E3 →L[ℝ] E3 := (‖y‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ y) y
    rw [show (radialEnclosedMean g ‖y‖ • ContinuousLinearMap.id ℝ E3 +
          (b / ‖y‖ ^ 2) • ContinuousLinearMap.smulRight (innerSL ℝ y) y) -
        ((4 * Real.pi / 3) * g 0) • ContinuousLinearMap.id ℝ E3 =
        a • ContinuousLinearMap.id ℝ E3 + b • P by
      ext v i; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, P, a]
      change radialEnclosedMean g ‖y‖ * v i + (b / ‖y‖ ^ 2) * (⟪y, v⟫_ℝ * y i) -
          ((4 * Real.pi / 3) * g 0) * v i =
        (radialEnclosedMean g ‖y‖ - (4 * Real.pi / 3) * g 0) * v i +
          b * ((‖y‖ ^ 2)⁻¹ * (⟪y, v⟫_ℝ * y i)); ring]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hP_le : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one fun v ↦ by
      simp only [P, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        norm_smul, Real.norm_eq_abs, one_mul, abs_inv, abs_of_pos (sq_pos_of_pos hy_pos)]
      calc (‖y‖ ^ 2)⁻¹ * (|⟪y, v⟫_ℝ| * ‖y‖)
          ≤ (‖y‖ ^ 2)⁻¹ * ((‖y‖ * ‖v‖) * ‖y‖) := by gcongr; exact abs_real_inner_le_norm y v
        _ = ‖v‖ := by field_simp [hy_pos.ne']
    have h_int_sub : |a| ≤ (4 * Real.pi / 3) * (ε / (16 * Real.pi)) := by
      dsimp only [a]; rw [← radialEnclosedMean_zero g]; dsimp only [radialEnclosedMean]
      have hint (r : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * g (t * r)) volume 0 1 :=
        ((continuous_id.pow 2).mul (hg_cont.comp (continuous_id.mul continuous_const)))
          |>.intervalIntegrable 0 1
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        ← intervalIntegral.integral_sub (hint ‖y‖) (hint 0),
        show (4 * Real.pi / 3) * (ε / (16 * Real.pi)) =
          4 * Real.pi * ((ε / (16 * Real.pi)) * ∫ t in (0 : ℝ)..1, t ^ 2) by
            rw [integral_pow]; norm_num; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnorm_le : ‖∫ t in (0 : ℝ)..1, (t ^ 2 * g (t * ‖y‖) - t ^ 2 * g (t * 0))‖ ≤
          ∫ t in (0 : ℝ)..1, (ε / (16 * Real.pi)) * t ^ 2 := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
          intervalIntegral.integral_mono_on zero_le_one (((hint ‖y‖).sub (hint 0)).norm)
            ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1) fun t ht ↦ ?_
        rw [mul_zero, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
        have hty : dist (t * ‖y‖) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 (norm_nonneg y))]
          exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt (mem_ball_zero_iff.mp hy)
        simpa [Real.dist_eq] using (hδ hty).le
      rw [intervalIntegral.integral_const_mul] at hnorm_le; simpa [Real.norm_eq_abs] using hnorm_le
    have hg_diff : |g ‖y‖ - g 0| < ε / (16 * Real.pi) := by
      have hy_real : dist ‖y‖ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]; exact mem_ball_zero_iff.mp hy
      simpa [Real.dist_eq] using hδ hy_real
    have hb_le : |b| ≤ 8 * Real.pi * (ε / (16 * Real.pi)) := by
      rw [show b = 4 * Real.pi * (g ‖y‖ - g 0) - 3 * a by dsimp [a, b]; ring]
      have htri : |4 * Real.pi * (g ‖y‖ - g 0) - 3 * a| ≤
          4 * Real.pi * |g ‖y‖ - g 0| + 3 * |a| :=
        (abs_sub _ _).trans_eq (by
          rw [abs_mul (4 * Real.pi), abs_mul 3 a, abs_of_pos (by positivity : 0 < 4 * Real.pi),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      linarith [mul_le_mul_of_nonneg_left hg_diff.le (by positivity : 0 ≤ 4 * Real.pi), h_int_sub]
    calc ‖a • ContinuousLinearMap.id ℝ E3 + b • P‖
        ≤ |a| * 1 + |b| * 1 := (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg a))
            (mul_le_mul_of_nonneg_left hP_le (abs_nonneg b))
      _ ≤ (4 * Real.pi / 3) * (ε / (16 * Real.pi)) + 8 * Real.pi * (ε / (16 * Real.pi)) := by
          linarith [h_int_sub, hb_le]
      _ = (7 / 12 : ℝ) * ε := by field_simp [Real.pi_ne_zero]; ring
      _ < ε := by linarith

private lemma hasFDerivAt_radialForce {g : ℝ → ℝ} (hg_cont : Continuous g) (x : E3) :
    HasFDerivAt (fun y : E3 ↦ radialEnclosedMean g ‖y‖ • y) (radialForceHessian g x) x := by
  have hm_cont : Continuous (radialEnclosedMean g) := continuous_radialEnclosedMean hg_cont
  have hpunc : ∀ y : E3, y ≠ 0 →
      HasFDerivAt (fun z : E3 ↦ radialEnclosedMean g ‖z‖ • z) (radialForceHessian g y) y := by
    intro y hy; have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hm_fd : HasFDerivAt (fun z : E3 ↦ radialEnclosedMean g ‖z‖)
        (((4 * Real.pi * g ‖y‖ - 3 * radialEnclosedMean g ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y) y := by
      refine ((hasDerivAt_radialEnclosedMean hg_cont hy_pos).comp_hasFDerivAt y
        (TauCeti.hasFDerivAt_norm_of_ne hy)).congr_fderiv ?_
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hy_pos.ne']
    dsimp only [radialForceHessian]; simp only [hy, ↓reduceIte]
    refine (hm_fd.smul (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, mul_smul, id_eq]
  by_cases hx0 : x = 0
  · subst hx0; exact hasFDerivAt_zero_of_punctured
      ((hm_cont.comp continuous_norm).smul continuous_id) hpunc
      (continuousAt_radialForceHessian_zero hg_cont)
  · exact hpunc x hx0

private lemma continuous_radialForceHessian {g : ℝ → ℝ} (hg_cont : Continuous g) :
    Continuous (radialForceHessian g) := by
  have hm_cont : Continuous (radialEnclosedMean g) := continuous_radialEnclosedMean hg_cont
  rw [continuous_iff_continuousAt]; intro x; by_cases hx0 : x = 0
  · subst hx0; exact continuousAt_radialForceHessian_zero hg_cont
  · have h1 : ContinuousAt (fun y : E3 ↦ radialEnclosedMean g ‖y‖ • ContinuousLinearMap.id ℝ E3)
        x := ((hm_cont.comp continuous_norm).smul continuous_const).continuousAt
    have h2_sc : ContinuousAt
        (fun y : E3 ↦ (4 * Real.pi * g ‖y‖ - 3 * radialEnclosedMean g ‖y‖) / ‖y‖ ^ 2) x :=
      (((continuous_const.mul (hg_cont.comp continuous_norm)).sub
        (continuous_const.mul (hm_cont.comp continuous_norm))).continuousAt).div
        ((continuous_norm.pow 2).continuousAt) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0))
    have h2_op : Continuous (fun y : E3 ↦
        ContinuousLinearMap.smulRightL ℝ E3 E3 (innerSL ℝ y) y) :=
      ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp (innerSL ℝ).continuous).clm_apply
        continuous_id
    refine (h1.add (h2_sc.smul h2_op.continuousAt)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
    have hy' : y ≠ 0 := hy; simp [radialForceHessian, hy']

/-- **Global `C²` regularity of the gravitational potential for continuous radial densities**:
for any continuous nonnegative profile `g : ℝ → ℝ` supported in `(-∞, 1]`, the radial Newtonian
potential `gravPotential (fun x ↦ g ‖x‖)` is `C²` on all of `ℝ³` (even when `g` is merely
continuous or Hölder across `‖x‖ = 1`). -/
theorem contDiff_two_gravPotential_radial_of_continuous {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_supp : ∀ r, 1 ≤ r → g r = 0) :
    ContDiff ℝ 2 (gravPotential (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖)) := by
  have hF_cd1 : ContDiff ℝ 1 (fun x : E3 ↦ radialEnclosedMean g ‖x‖ • x) :=
    contDiff_one_iff_hasFDerivAt.mpr
      ⟨radialForceHessian g, continuous_radialForceHessian hg_cont, hasFDerivAt_radialForce hg_cont⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_gravPotential_radial_of_continuous hg_cont hg_nn hg_supp
    x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show fderiv ℝ (gravPotential (fun x : E3 ↦ g ‖x‖)) =
    (innerSL ℝ).toContinuousLinearMap ∘ (fun x : E3 ↦ radialEnclosedMean g ‖x‖ • x) by
      ext x v; rw [(hasFDerivAt_gravPotential_radial_of_continuous hg_cont hg_nn hg_supp x).fderiv]
      rfl]
  exact (innerSL ℝ).toContinuousLinearMap.contDiff.comp hF_cd1

/-- **Classical Poisson equation `Δ U = 4π ρ` on `ℝ³` for continuous radial densities**:
for any continuous nonnegative profile `g : ℝ → ℝ` vanishing on `[1, ∞)`,
`Δ (gravPotential (fun y ↦ g ‖y‖)) x = 4π g ‖x‖` holds pointwise everywhere on `ℝ³`. -/
theorem laplacian_gravPotential_radial_of_continuous {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_supp : ∀ r, 1 ≤ r → g r = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖)) x = 4 * Real.pi * g ‖x‖ := by
  let U : E3 → ℝ := gravPotential (fun y : E3 ↦ g ‖y‖)
  let F : E3 → E3 := fun y ↦ radialEnclosedMean g ‖y‖ • y
  have hU_cd2 := contDiff_two_gravPotential_radial_of_continuous hg_cont hg_nn hg_supp
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ U) x :=
    ((hU_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [show Δ (gravPotential (fun y : E3 ↦ g ‖y‖)) x = Δ U x from rfl,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_fd]
  have hdir : ∀ i : Fin 3, fderiv ℝ (fun y : E3 ↦ fderiv ℝ U y (b i)) x (b i) =
      ⟪radialForceHessian g x (b i), b i⟫_ℝ := fun i ↦ by
    rw [show (fun y : E3 ↦ fderiv ℝ U y (b i)) = fun y : E3 ↦ ⟪b i, F y⟫_ℝ from funext fun y ↦ by
      rw [(hasFDerivAt_gravPotential_radial_of_continuous hg_cont hg_nn hg_supp y).fderiv,
        innerSL_apply_apply, real_inner_comm]]
    have hval := ((innerSL ℝ (b i)).hasFDerivAt.comp x (hasFDerivAt_radialForce hg_cont x)).fderiv
    change fderiv ℝ (fun y : E3 ↦ ⟪b i, F y⟫_ℝ) x = _ at hval
    rw [hval, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  simp_rw [hdir]; by_cases hx0 : x = 0
  · subst hx0; simp only [radialForceHessian, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, RCLike.conj_to_real, b.inner_eq_ite, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, norm_zero]; norm_num; ring
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    dsimp only [radialForceHessian]; simp only [hx0, ↓reduceIte, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, b.inner_eq_ite]
    have hsum_sq : ∑ i : Fin 3, ⟪x, b i⟫_ℝ * ⟪x, b i⟫_ℝ = ‖x‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm (b i) x, Real.norm_eq_abs, sq_abs, pow_two]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hsum_sq]; field_simp [hx_pos.ne']; norm_num; ring

/-- **Decay at infinity `U(x) → 0` as `‖x‖ → ∞`** for any continuous nonnegative radial density
supported in `closedBall 0 1`. -/
theorem tendsto_gravPotential_radial_cocompact {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_supp : ∀ r, 1 ≤ r → g r = 0) :
    Tendsto (gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖))
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  let M : ℝ := 4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ 2 * g s
  have hnorm_top : Tendsto (fun x : E3 ↦ ‖x‖) (cocompact E3) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [(isCompact_closedBall (0 : E3) B).compl_mem_cocompact] with x hx
    exact (not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)).le
  refine (tendsto_const_nhds.div_atTop hnorm_top : Tendsto (fun x : E3 ↦ -M / ‖x‖) _ _).congr' ?_
  filter_upwards [(isCompact_closedBall (0 : E3) 1).compl_mem_cocompact] with x hx
  have hx_gt1 : 1 < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt1
  rw [gravPotential_radial_eq_profile hg_cont hg_nn hg_supp x]; dsimp only [radialPotentialProfile]
  have htail_zero : ∫ s in ‖x‖..1, s * g s = 0 := by
    rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hx_gt1.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hg_supp s hs.1.le, mul_zero]
  have hs2_cont : Continuous fun s : ℝ ↦ s ^ 2 * g s := (continuous_id.pow 2).mul hg_cont
  have hs2_split : ∫ s in (0 : ℝ)..‖x‖, s ^ 2 * g s = ∫ s in (0 : ℝ)..1, s ^ 2 * g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hs2_cont.intervalIntegrable 0 1)
        (hs2_cont.intervalIntegrable 1 ‖x‖), intervalIntegral.integral_of_le hx_gt1.le,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hg_supp s hs.1.le, mul_zero],
      add_zero]
  have hcube := radialEnclosedMean_mul_cube g hx_pos.ne'
  rw [hs2_split] at hcube; rw [htail_zero, mul_zero, sub_zero]; dsimp only [M]
  rw [show -(4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ 2 * g s) / ‖x‖ =
    -(‖x‖ ^ 3 * radialEnclosedMean g ‖x‖) / ‖x‖ by rw [← hcube], div_eq_iff hx_pos.ne']; ring

end ContinuousRadialRegularity

/-! ### 3. Distributional Stationary Vlasov Equation for `polytropicAnsatz` -/

section PolytropicWeakVlasov

private lemma integral_polytropicAnsatz_eq (E₀ : ℝ) {k : ℝ} (hk : -1 < k) (U : E3 → ℝ) (x : E3) :
    (∫ v : E3, polytropicAnsatz E₀ k U x v) =
      polytropicConst k * posPartRpow (k + 3 / 2) (E₀ - U x) := by
  let Ushift : E3 → ℝ := fun y ↦ U y - (E₀ + 1)
  have hshift : ∀ v : E3, polytropicAnsatz E₀ k U x v = polytropicAnsatz (-1) k Ushift x v :=
    fun v ↦ by
      rw [polytropicAnsatz_def, polytropicAnsatz_def, particleEnergy_def, particleEnergy_def]
      congr 1; dsimp [Ushift]; ring
  simp_rw [hshift]
  rw [integral_polytropicAnsatz_neg_one_eq hk Ushift x, polytropicInducedDensity_def]
  congr 2; dsimp [Ushift]; ring

private lemma integrable_polytropicAnsatz_slice (E₀ : ℝ) {k : ℝ} (hk : -1 < k)
    (U : E3 → ℝ) (x : E3) : Integrable (fun v : E3 ↦ polytropicAnsatz E₀ k U x v) volume := by
  by_cases ha : E₀ - U x ≤ 0
  · rw [show (fun v : E3 ↦ polytropicAnsatz E₀ k U x v) = 0 from funext fun v ↦ by
      rw [polytropicAnsatz_def, particleEnergy_def, Pi.zero_apply]
      exact posPartRpow_of_nonpos (by nlinarith [sq_nonneg ‖v‖])]; exact integrable_zero _ _ _
  · by_contra hnot; have hzero := MeasureTheory.integral_undef hnot
    rw [integral_polytropicAnsatz_eq E₀ hk U x] at hzero
    exact (mul_pos (polytropicConst_pos hk) (posPartRpow_pos_iff.mpr (lt_of_not_ge ha))).ne' hzero

private lemma measurable_uncurry_polytropicAnsatz (E₀ k : ℝ) {U : E3 → ℝ} (hU_cont : Continuous U) :
    Measurable (Function.uncurry (polytropicAnsatz E₀ k U)) := by
  rw [show Function.uncurry (polytropicAnsatz E₀ k U) =
    fun p : E3 × E3 ↦ posPartRpow k (E₀ - ((1 / 2 : ℝ) * ‖p.2‖ ^ 2 + U p.1)) from
      funext fun ⟨x, v⟩ ↦ by
        change polytropicAnsatz E₀ k U x v = _; rw [polytropicAnsatz_def, particleEnergy_def]]
  exact (measurable_posPartRpow k).comp <| measurable_const.sub <|
    (measurable_const.mul ((measurable_norm.comp measurable_snd).pow_const 2)).add
      (hU_cont.measurable.comp measurable_fst)

private lemma integrableOn_uncurry_polytropicAnsatz_closedBall (E₀ : ℝ) {k : ℝ} (hk : -1 < k)
    {U : E3 → ℝ} (hU_cont : Continuous U) (R : ℝ) :
    IntegrableOn (Function.uncurry (polytropicAnsatz E₀ k U))
      (Metric.closedBall (0 : E3) R ×ˢ Metric.closedBall (0 : E3) R) (volume.prod volume) := by
  let S : Set (E3 × E3) := Metric.closedBall (0 : E3) R ×ˢ Metric.closedBall (0 : E3) R
  let g : E3 × E3 → ℝ := S.indicator (Function.uncurry (polytropicAnsatz E₀ k U))
  have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hg_meas : Measurable g :=
    (measurable_uncurry_polytropicAnsatz E₀ k hU_cont).indicator hS_meas
  rw [← integrable_indicator_iff hS_meas,
    MeasureTheory.integrable_prod_iff hg_meas.aestronglyMeasurable]
  have hf_nn : ∀ x v : E3, 0 ≤ polytropicAnsatz E₀ k U x v := fun x v ↦ by
    rw [polytropicAnsatz_def]; exact posPartRpow_nonneg _ _
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · refine (integrable_polytropicAnsatz_slice E₀ hk U x).mono'
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    dsimp only [g]; by_cases hp : (x, v) ∈ S
    · rw [Set.indicator_of_mem hp, Function.uncurry_apply_pair, Real.norm_of_nonneg (hf_nn x v)]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact hf_nn x v
  · have hcont_x : Continuous fun x : E3 ↦ polytropicConst k * posPartRpow (k + 3 / 2) (E₀ - U x) :=
      continuous_const.mul ((continuous_posPartRpow (by linarith)).comp
        (continuous_const.sub hU_cont))
    refine ((hcont_x.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).integrable_indicator measurableSet_closedBall).mono'
      hg_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R
    · rw [Set.indicator_of_mem hx, ← integral_polytropicAnsatz_eq E₀ hk U x]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_polytropicAnsatz_slice E₀ hk U x) (ae_of_all _ fun v ↦ ?_)
      dsimp only [g]; by_cases hv : v ∈ Metric.closedBall (0 : E3) R
      · rw [Set.indicator_of_mem (⟨hx, hv⟩ : (x, v) ∈ S), Function.uncurry_apply_pair,
          Real.norm_of_nonneg (hf_nn x v)]
      · rw [Set.indicator_of_notMem (fun h : (x, v) ∈ S ↦ hv h.2), norm_zero]; exact hf_nn x v
    · have hz : ∀ v : E3, ‖g (x, v)‖ = 0 := fun v ↦ by
        simp [g, Set.indicator_of_notMem (fun h : (x, v) ∈ S ↦ hx h.1)]
      simp_rw [hz, integral_zero, Set.indicator_of_notMem hx, le_rfl]

/-- **Global phase-space integrability of `polytropicAnsatz E₀ k U`** on `ℝ³ × ℝ³` (`k > -1`)
whenever `U` is continuous and `E₀ ≤ U(x)` outside `ball 0 1`. -/
theorem integrable_uncurry_polytropicAnsatz (E₀ : ℝ) {k : ℝ} (hk : -1 < k)
    {U : EuclideanSpace ℝ (Fin 3) → ℝ} (hU_cont : Continuous U)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → E₀ ≤ U x) :
    Integrable (Function.uncurry (polytropicAnsatz E₀ k U)) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    (continuous_const.sub hU_cont).continuousOn
  let R : ℝ := max 1 (Real.sqrt (2 * max M 0) + 1)
  have hsub : Function.support (Function.uncurry (polytropicAnsatz E₀ k U)) ⊆
      Metric.closedBall (0 : E3) R ×ˢ Metric.closedBall (0 : E3) R := by
    rintro ⟨x, v⟩ hne
    rw [Function.mem_support, Function.uncurry_apply_pair, polytropicAnsatz_def] at hne
    have hpos : 0 < E₀ - particleEnergy U x v :=
      lt_of_not_ge fun hle ↦ hne (posPartRpow_of_nonpos hle)
    rw [particleEnergy_def] at hpos
    have hx_lt1 : ‖x‖ < 1 := lt_of_not_ge fun hge1 ↦ by nlinarith [hsupp x hge1, sq_nonneg ‖v‖]
    have h1 := hM x (mem_closedBall_zero_iff.mpr hx_lt1.le); rw [Real.norm_eq_abs] at h1
    have hE_le : E₀ - U x ≤ max M 0 := (le_abs_self _).trans (h1.trans (le_max_left M 0))
    have hv_le : ‖v‖ ≤ Real.sqrt (2 * max M 0) :=
      (Real.le_sqrt (norm_nonneg v) (by positivity)).mpr (by nlinarith)
    exact ⟨mem_closedBall_zero_iff.mpr (hx_lt1.le.trans (le_max_left _ _)),
      mem_closedBall_zero_iff.mpr ((hv_le.trans (by linarith)).trans (le_max_right _ _))⟩
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp
    (integrableOn_uncurry_polytropicAnsatz_closedBall E₀ hk hU_cont R)

private lemma locallyIntegrable_polytropicAnsatz (E₀ : ℝ) {k : ℝ} (hk : -1 < k)
    {U : E3 → ℝ} (hU_cont : Continuous U) :
    LocallyIntegrable (Function.uncurry (polytropicAnsatz E₀ k U)) (volume.prod volume) ∧
    LocallyIntegrable (fun p : E3 × E3 ↦ ‖p.2‖ * |polytropicAnsatz E₀ k U p.1 p.2|)
      (volume.prod volume) := by
  have hloc1 : LocallyIntegrable (Function.uncurry (polytropicAnsatz E₀ k U))
      (volume.prod volume) := by
    rw [MeasureTheory.locallyIntegrable_iff]; intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E3 × E3)
    refine (integrableOn_uncurry_polytropicAnsatz_closedBall E₀ hk hU_cont (max R₀ 0)).mono_set
      fun ⟨x, v⟩ hp ↦ ?_
    have hdist : dist (x, v) (0, 0) ≤ max R₀ 0 := (hR₀ hp).trans (le_max_left _ _)
    rw [Prod.dist_eq, max_le_iff] at hdist; exact ⟨by simpa using hdist.1, by simpa using hdist.2⟩
  refine ⟨hloc1, ?_⟩
  rw [show (fun p : E3 × E3 ↦ ‖p.2‖ * |polytropicAnsatz E₀ k U p.1 p.2|) =
    fun p : E3 × E3 ↦ ‖p.2‖ * Function.uncurry (polytropicAnsatz E₀ k U) p from
      funext fun ⟨x, v⟩ ↦ by rw [Function.uncurry_apply_pair, polytropicAnsatz_def,
        abs_of_nonneg (posPartRpow_nonneg _ _)]]
  exact hloc1.continuous_mul (continuous_norm.comp continuous_snd)

private def smoothPosPartRpow (k ε s : ℝ) : ℝ := if 0 < s then s ^ (k + 2) / (s ^ 2 + ε) else 0
private def smoothPosPartRpowDeriv (k ε s : ℝ) : ℝ :=
  if 0 < s then ((k + 2) * s ^ (k + 1) * (s ^ 2 + ε) - s ^ (k + 2) * (2 * s)) / (s ^ 2 + ε) ^ 2
  else 0

private lemma smoothPosPartRpow_nonneg (k : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ smoothPosPartRpow k ε s := by
  dsimp only [smoothPosPartRpow]; split_ifs with hs
  · exact div_nonneg (Real.rpow_nonneg hs.le _) (by nlinarith)
  · exact le_rfl

private lemma smoothPosPartRpow_le_posPartRpow (k : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    smoothPosPartRpow k ε s ≤ posPartRpow k s := by
  dsimp only [smoothPosPartRpow]; split_ifs with hs
  · rw [posPartRpow_of_pos hs, Real.rpow_add hs, Real.rpow_two, mul_div_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le k)
      ((div_le_one (by nlinarith)).mpr (by linarith))
  · rw [posPartRpow_of_nonpos (not_lt.mp hs)]

private lemma tendsto_smoothPosPartRpow (k : ℝ) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothPosPartRpow k (1 / ((n : ℝ) + 1)) s) atTop
      (𝓝 (posPartRpow k s)) := by
  dsimp only [smoothPosPartRpow]; by_cases hs : 0 < s
  · simp only [hs, ↓reduceIte, posPartRpow_of_pos hs]
    have hden : Tendsto (fun n : ℕ ↦ s ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s ^ 2 + 0)) :=
      tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := tendsto_const_nhds (x := s ^ (k + 2)) |>.div hden (by positivity)
    have hval : s ^ (k + 2) / (s ^ 2 + 0) = s ^ k := by
      rw [add_zero, Real.rpow_add hs, Real.rpow_two]; field_simp [hs.ne']
    rwa [hval] at hlim
  · simp only [hs, ↓reduceIte, posPartRpow_of_nonpos (not_lt.mp hs), tendsto_const_nhds]

private lemma contDiff_one_smoothPosPartRpow {k : ℝ} (hk : -1 < k) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothPosPartRpow k ε) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hpunc : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt (smoothPosPartRpow k ε) (smoothPosPartRpowDeriv k ε s) s := fun s hs0 ↦ by
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · rw [show smoothPosPartRpowDeriv k ε s = 0 by simp [smoothPosPartRpowDeriv, not_lt.mpr hlt.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [smoothPosPartRpow, not_lt.mpr (mem_Iio.mp ht).le]
    · have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ (k + 2)) ((k + 2) * s ^ (k + 1)) s :=
        (Real.hasDerivAt_rpow_const (p := k + 2) (Or.inl hgt.ne')).congr_deriv (by congr 2; ring)
      have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const ε
      rw [show smoothPosPartRpowDeriv k ε s =
        ((k + 2) * s ^ (k + 1) * (s ^ 2 + ε) - s ^ (k + 2) * (2 * s)) / (s ^ 2 + ε) ^ 2 by
          simp [smoothPosPartRpowDeriv, hgt]]
      refine (hd_num.div hd_den (by positivity)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht; simp [smoothPosPartRpow, mem_Ioi.mp ht]
  have hcont_rpow_zero (α : ℝ) (hα : 0 < α) : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using ((Real.continuousAt_rpow_const 0 α
      (Or.inr hα.le)).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hden0 : Tendsto (fun s : ℝ ↦ s ^ 2 + ε) (𝓝[>] 0) (𝓝 (0 ^ 2 + ε)) :=
    (((continuous_pow 2).add continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont0_of {F q : ℝ → ℝ} (hF : ∀ s, F s = if 0 < s then q s else 0)
      (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) : ContinuousAt F 0 := by
    have h0 : F 0 = 0 := by rw [hF 0]; simp
    rw [ContinuousAt, h0, Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [eventually_nhdsWithin_iff.mp (hq.eventually (Metric.ball_mem_nhds 0 hδ))]
      with s hs
    rw [hF s]; split_ifs with hs_pos
    · exact hs hs_pos
    · simp [hδ]
  have hf_cont0 : ContinuousAt (smoothPosPartRpow k ε) 0 := by
    have hd := (hcont_rpow_zero (k + 2) hk2).div hden0 (by positivity); rw [zero_div] at hd
    exact hcont0_of (fun _ ↦ rfl) hd
  have hg_cont0 : ContinuousAt (smoothPosPartRpowDeriv k ε) 0 := by
    have h1 : Tendsto (fun s : ℝ ↦ (k + 2) * s ^ (k + 1) * (s ^ 2 + ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := k + 2)).mul (hcont_rpow_zero (k + 1) hk1)).mul hden0
    have h2 : Tendsto (fun s : ℝ ↦ s ^ (k + 2) * (2 * s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont_rpow_zero (k + 2) hk2).mul
        (((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds :
          Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] 0) (𝓝 (2 * 0)))
    have hd := (h1.sub h2).div (hden0.pow 2) (by positivity); rw [sub_self, zero_div] at hd
    exact hcont0_of (fun _ ↦ rfl) hd
  have hd_all := hasDerivAt_of_hasDerivAt_of_ne' hpunc hf_cont0 hg_cont0
  rw [contDiff_one_iff_deriv]; refine ⟨fun s ↦ (hd_all s).differentiableAt, ?_⟩
  rw [show deriv (smoothPosPartRpow k ε) = smoothPosPartRpowDeriv k ε from
    funext fun s ↦ (hd_all s).deriv, continuous_iff_continuousAt]; intro s
  by_cases hs0 : s = 0
  · subst hs0; exact hg_cont0
  · rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [smoothPosPartRpowDeriv, not_lt.mpr (mem_Iio.mp ht).le]
    · have hc1 := Real.continuousAt_rpow_const s (k + 1) (Or.inl hgt.ne')
      have hc2 := Real.continuousAt_rpow_const s (k + 2) (Or.inl hgt.ne')
      have hc_quot : ContinuousAt
          (fun t : ℝ ↦ ((k + 2) * t ^ (k + 1) * (t ^ 2 + ε) - t ^ (k + 2) * (2 * t)) /
            (t ^ 2 + ε) ^ 2) s :=
        (((continuousAt_const.mul hc1).mul ((continuousAt_id.pow 2).add
          continuousAt_const)).sub (hc2.mul (continuousAt_const.mul continuousAt_id))).div
          (((continuousAt_id.pow 2).add continuousAt_const).pow 2) (by positivity)
      refine hc_quot.congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht; simp [smoothPosPartRpowDeriv, mem_Ioi.mp ht]

private lemma contDiff_slice_fst {h : E3 → E3 → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (v : E3) : ContDiff ℝ 1 (fun x ↦ h x v) := hh.comp (contDiff_id.prodMk contDiff_const)
private lemma contDiff_slice_snd {h : E3 → E3 → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (x : E3) : ContDiff ℝ 1 (fun v ↦ h x v) := hh.comp (contDiff_const.prodMk contDiff_id)
private lemma hasCompactSupport_slice_fst {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (v : E3) : HasCompactSupport (fun x ↦ h x v) :=
  hc.comp_isClosedEmbedding
    (show Isometry fun y : E3 ↦ (y, v) from fun _ _ ↦ by simp [Prod.edist_eq]).isClosedEmbedding
private lemma hasCompactSupport_slice_snd {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (x : E3) : HasCompactSupport (fun v ↦ h x v) :=
  hc.comp_isClosedEmbedding
    (show Isometry fun w : E3 ↦ (x, w) from fun _ _ ↦ by simp [Prod.edist_eq]).isClosedEmbedding

private lemma continuous_fderiv_slice_fst {h : E3 → E3 → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) :
    Continuous (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ h y p.2) p.1 p.2) := by
  have hfd : ∀ p : E3 × E3, fderiv ℝ (fun y ↦ h y p.2) p.1 =
      (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inl ℝ E3 E3) := fun p ↦ by
    simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair, ContinuousLinearMap.inl]
      using (((hh.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt).comp p.1
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
  simp_rw [hfd]
  exact ((hh.continuous_fderiv one_ne_zero).clm_comp continuous_const).clm_apply continuous_snd

private lemma continuous_fderiv_slice_snd {h : E3 → E3 → ℝ}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) {U : E3 → ℝ} (hU : ContDiff ℝ 2 U) :
    Continuous (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ h p.1 w) p.2 (gradient U p.1)) := by
  have hfd : ∀ p : E3 × E3, fderiv ℝ (fun w ↦ h p.1 w) p.2 =
      (fderiv ℝ (Function.uncurry h) p).comp (ContinuousLinearMap.inr ℝ E3 E3) := fun p ↦ by
    simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair, ContinuousLinearMap.inr]
      using (((hh.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt).comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
  simp_rw [hfd]
  have hgrad : Continuous (gradient U) := (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
    ((hU.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  exact ((hh.continuous_fderiv one_ne_zero).clm_comp continuous_const).clm_apply
    (hgrad.comp continuous_fst)

private lemma hasCompactSupport_fderiv_slice_fst {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) :
    HasCompactSupport (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ h y p.2) p.1 p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun ⟨x, v⟩ hne ↦ ?_
  by_contra hx; apply Function.mem_support.mp hne
  have hslice : (fun y ↦ h y v) =ᶠ[nhds x] 0 := by
    filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := v))).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with y hy
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry h) hy
  simp [hslice.fderiv_eq]

private lemma hasCompactSupport_fderiv_slice_snd {h : E3 → E3 → ℝ}
    (hc : HasCompactSupport (Function.uncurry h)) (U : E3 → ℝ) :
    HasCompactSupport (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ h p.1 w) p.2 (gradient U p.1)) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun ⟨x, v⟩ hne ↦ ?_
  by_contra hx; apply Function.mem_support.mp hne
  have hslice : (fun w ↦ h x w) =ᶠ[nhds v] 0 := by
    filter_upwards [((continuousAt_const (y := x)).prodMk continuousAt_id).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry h) hw
  simp [hslice.fderiv_eq]

/-- **Distributional stationary Vlasov equation for `polytropicAnsatz E₀ k U`** (`k > -1`,
`U ∈ C²(ℝ³)`): even when `-1 < k ≤ 0` (where `(E₀ - E)_+^k` is discontinuous or Hölder at the
energy cutoff `E = E₀`), `polytropicAnsatz E₀ k U` solves the stationary Vlasov equation weakly
on `ℝ³ × ℝ³`. -/
theorem isDistributionalVlasovSol_polytropicAnsatz (E₀ : ℝ) {k : ℝ} (hk : -1 < k)
    {U : EuclideanSpace ℝ (Fin 3) → ℝ} (hU : ContDiff ℝ 2 U) :
    IsDistributionalVlasovSol (polytropicAnsatz E₀ k U) U := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  obtain ⟨hloc1, hloc2⟩ := locallyIntegrable_polytropicAnsatz E₀ hk hU.continuous
  rw [isDistributionalVlasovSol_def]; refine ⟨hloc1, hloc2, fun ψ hψ_cd hψ_supp ↦ ?_⟩
  let Dψ : E3 × E3 → ℝ := fun p ↦
    fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 - fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1)
  have hDψ_cont : Continuous Dψ :=
    (continuous_fderiv_slice_fst hψ_cd).sub (continuous_fderiv_slice_snd hψ_cd hU)
  have hDψ_supp : HasCompactSupport Dψ :=
    (hasCompactSupport_fderiv_slice_fst hψ_supp).sub (hasCompactSupport_fderiv_slice_snd hψ_supp U)
  let fn : ℕ → E3 → E3 → ℝ := fun n x v ↦
    smoothPosPartRpow k (1 / ((n : ℝ) + 1)) (E₀ - particleEnergy U x v)
  have harg_cd : ContDiff ℝ 1 (fun p : E3 × E3 ↦ E₀ - particleEnergy U p.1 p.2) := by
    rw [show (fun p : E3 × E3 ↦ E₀ - particleEnergy U p.1 p.2) =
      fun p : E3 × E3 ↦ E₀ - ((1 / 2 : ℝ) * ‖p.2‖ ^ 2 + U p.1) from
        funext fun ⟨x, v⟩ ↦ by rw [particleEnergy_def]]
    exact contDiff_const.sub
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).add (hU1.comp contDiff_fst))
  have hfn_zero_int : ∀ n : ℕ,
      ∫ p : E3 × E3, fn n p.1 p.2 * Dψ p ∂(volume.prod volume) = 0 := fun n ↦ by
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hg_cd : ContDiff ℝ 1 (smoothPosPartRpow k ε) :=
      contDiff_one_smoothPosPartRpow hk (by positivity)
    have hfn_cd : ContDiff ℝ 1 (Function.uncurry (fn n)) := hg_cd.comp harg_cd
    have hvp : ∀ x v : E3, fderiv ℝ (fun y ↦ fn n y v) x v -
        fderiv ℝ (fun w ↦ fn n x w) v (gradient U x) = 0 := fun x v ↦ by
      set s : ℝ := E₀ - particleEnergy U x v
      have hg_d := (hg_cd.differentiable one_ne_zero s).hasDerivAt
      have hUx := (hU1.differentiable one_ne_zero x).hasFDerivAt
      have harg_x : HasFDerivAt (fun y : E3 ↦ E₀ - particleEnergy U y v) (-fderiv ℝ U x) x := by
        have h1 : HasFDerivAt (fun y : E3 ↦ E₀ - ((1 / 2 : ℝ) * ‖v‖ ^ 2 + U y))
            (0 - (0 + fderiv ℝ U x)) x :=
          (hasFDerivAt_const E₀ x).sub ((hasFDerivAt_const ((1 / 2 : ℝ) * ‖v‖ ^ 2) x).add hUx)
        rw [show (fun y : E3 ↦ E₀ - particleEnergy U y v) =
          fun y : E3 ↦ E₀ - ((1 / 2 : ℝ) * ‖v‖ ^ 2 + U y) from
            funext fun _ ↦ by rw [particleEnergy_def]]; simpa using h1
      have hfx : fderiv ℝ (fun y ↦ fn n y v) x v =
          deriv (smoothPosPartRpow k ε) s * (-fderiv ℝ U x v) := by
        have hc := (hg_d.comp_hasFDerivAt x harg_x).fderiv
        change fderiv ℝ (fun y ↦ fn n y v) x = _ at hc; rw [hc]; simp
      have hv_sq : HasFDerivAt (fun w : E3 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
        have h0 := TauCeti.hasFDerivAt_norm_sq_sub (0 : E3) v
        simp only [sub_zero] at h0; exact h0.congr_fderiv (by ext; simp [nsmul_eq_mul])
      have harg_v : HasFDerivAt (fun w : E3 ↦ E₀ - particleEnergy U x w) (-innerSL ℝ v) v := by
        rw [show (fun w : E3 ↦ E₀ - particleEnergy U x w) =
          fun w : E3 ↦ E₀ - ((1 / 2 : ℝ) * ‖w‖ ^ 2 + U x) from
            funext fun _ ↦ by rw [particleEnergy_def]]
        refine ((hasFDerivAt_const E₀ v).sub
          ((hv_sq.const_mul (1 / 2 : ℝ)).add (hasFDerivAt_const (U x) v))).congr_fderiv ?_
        ext u; simp only [sub_apply, zero_apply, add_apply, smul_apply, innerSL_apply_apply,
          neg_apply, smul_eq_mul]; ring
      have hfv : fderiv ℝ (fun w ↦ fn n x w) v (gradient U x) =
          deriv (smoothPosPartRpow k ε) s * (-⟪v, gradient U x⟫_ℝ) := by
        have hc := (hg_d.comp_hasFDerivAt v harg_v).fderiv
        change fderiv ℝ (fun w ↦ fn n x w) v = _ at hc; rw [hc]; simp
      rw [hfx, hfv, real_inner_comm, inner_gradient_left, sub_self]
    let hfun : E3 → E3 → ℝ := fun x v ↦ fn n x v * ψ x v
    have hh_cd : ContDiff ℝ 1 (Function.uncurry hfun) := hfn_cd.mul hψ_cd
    have hh_supp : HasCompactSupport (Function.uncurry hfun) := hψ_supp.mul_left
    have h_eq : ∀ p : E3 × E3, fn n p.1 p.2 * Dψ p =
        fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 -
          fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1) := fun p ↦ by
      have hm1 := (((contDiff_slice_fst hfn_cd p.2).differentiable one_ne_zero p.1).hasFDerivAt.mul
        ((contDiff_slice_fst hψ_cd p.2).differentiable one_ne_zero p.1).hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ hfun y p.2) p.1 = _ at hm1
      have hm2 := (((contDiff_slice_snd hfn_cd p.1).differentiable one_ne_zero p.2).hasFDerivAt.mul
        ((contDiff_slice_snd hψ_cd p.1).differentiable one_ne_zero p.2).hasFDerivAt).fderiv
      change fderiv ℝ (fun w ↦ hfun p.1 w) p.2 = _ at hm2
      have h1 : fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 = fn n p.1 p.2 *
          fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 + ψ p.1 p.2 * fderiv ℝ (fun y ↦ fn n y p.2) p.1 p.2 :=
        by rw [hm1]; simp only [add_apply, smul_apply, smul_eq_mul]
      have h2 : fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1) =
          fn n p.1 p.2 * fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1) +
            ψ p.1 p.2 * fderiv ℝ (fun w ↦ fn n p.1 w) p.2 (gradient U p.1) := by
        rw [hm2]; simp only [add_apply, smul_apply, smul_eq_mul]
      dsimp only [Dψ]
      rw [h1, h2, show fn n p.1 p.2 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 +
          ψ p.1 p.2 * fderiv ℝ (fun y ↦ fn n y p.2) p.1 p.2 -
        (fn n p.1 p.2 * fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1) +
          ψ p.1 p.2 * fderiv ℝ (fun w ↦ fn n p.1 w) p.2 (gradient U p.1)) =
        fn n p.1 p.2 * (fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2 -
          fderiv ℝ (fun w ↦ ψ p.1 w) p.2 (gradient U p.1)) +
        ψ p.1 p.2 * (fderiv ℝ (fun y ↦ fn n y p.2) p.1 p.2 -
          fderiv ℝ (fun w ↦ fn n p.1 w) p.2 (gradient U p.1)) by ring, hvp p.1 p.2]; ring
    simp_rw [h_eq]
    have hint1 : Integrable (fun p : E3 × E3 ↦ fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2)
        (volume.prod volume) := (continuous_fderiv_slice_fst hh_cd).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_slice_fst hh_supp)
    have hint2 : Integrable (fun p : E3 × E3 ↦ fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1))
        (volume.prod volume) :=
      (continuous_fderiv_slice_snd hh_cd hU).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_slice_snd hh_supp U)
    have hz1 : ∫ p : E3 × E3, fderiv ℝ (fun y ↦ hfun y p.2) p.1 p.2 ∂(volume.prod volume) = 0 := by
      rw [integral_prod_symm _ hint1]
      simp_rw [fun v : E3 ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (μ := volume) (contDiff_slice_fst hh_cd v) (hasCompactSupport_slice_fst hh_supp v) v]; simp
    have hz2 : ∫ p : E3 × E3, fderiv ℝ (fun w ↦ hfun p.1 w) p.2 (gradient U p.1)
        ∂(volume.prod volume) = 0 := by
      rw [integral_prod _ hint2]
      simp_rw [fun x : E3 ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (μ := volume) (contDiff_slice_snd hh_cd x) (hasCompactSupport_slice_snd hh_supp x)
        (gradient U x)]; simp
    rw [integral_sub hint1 hint2, hz1, hz2, sub_zero]
  let bound : E3 × E3 → ℝ := fun p ↦ polytropicAnsatz E₀ k U p.1 p.2 * ‖Dψ p‖
  have hbound_int : Integrable bound (volume.prod volume) :=
    hloc1.integrable_smul_right_of_hasCompactSupport hDψ_cont.norm hDψ_supp.norm
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun p : E3 × E3 ↦ fn n p.1 p.2 * Dψ p) (volume.prod volume) :=
    fun n ↦ (((contDiff_one_smoothPosPartRpow hk (by positivity)).continuous.comp
      harg_cd.continuous).mul hDψ_cont).aestronglyMeasurable
  have h_dom : ∀ n : ℕ, ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      ‖fn n p.1 p.2 * Dψ p‖ ≤ bound p := fun n ↦ ae_of_all _ fun p ↦ by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [fn, bound]
    rw [norm_mul, Real.norm_of_nonneg (smoothPosPartRpow_nonneg k hε _), polytropicAnsatz_def]
    exact mul_le_mul_of_nonneg_right (smoothPosPartRpow_le_posPartRpow k hε _) (norm_nonneg _)
  have h_lim : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      Tendsto (fun n : ℕ ↦ fn n p.1 p.2 * Dψ p) atTop
        (𝓝 (polytropicAnsatz E₀ k U p.1 p.2 * Dψ p)) := ae_of_all _ fun p ↦ by
    rw [polytropicAnsatz_def]
    exact (tendsto_smoothPosPartRpow k (E₀ - particleEnergy U p.1 p.2)).mul tendsto_const_nhds
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    h_dom h_lim
  have hconst0 : Tendsto (fun n : ℕ ↦ ∫ p : E3 × E3, fn n p.1 p.2 * Dψ p ∂(volume.prod volume))
      atTop (𝓝 0) := by simp_rw [hfn_zero_int]; exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hconst0

end PolytropicWeakVlasov
end Papers.arxiv_2412_01544
