module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright
   (c) 2024 Philipp J. di Dio, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.RichterMoment
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2411_03145.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Density
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Truncated Moment Functionals, Richter's Theorem, and Regular Density Extensions

Formalizes the core Section 2 theory of Philipp J. di Dio, *"Absolutely Continuous
Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"*
(`arXiv:2411.03145v1`), proved under standard Lean axioms.

## Main declarations

* Gaussian & mollifier families: `gaussianApproxDensity`, `gaussianApproxMeasure`,
  `hasSmoothDensityFamily_gaussianApproxMeasure`, `isDiracApproxFamily_gaussianApproxMeasure`,
  `mollifierApproxMeasure`, `hasCompactSmoothDensityFamily_mollifierApproxMeasure`,
  `isDiracApproxFamily_mollifierApproxMeasure`.
* Truncated main theorems: `richter_truncated_moment`, `exists_diracApprox_sum_of_mem_interior`,
  `exists_pos_diracApprox_sum_of_mem_interior_of_ne_zero`,
  `boolSign_zero_mem_interior_and_no_pos_atom`, `exists_l1_density_of_mem_interior`,
  `exists_smooth_density_of_mem_interior`, `exists_compactSmooth_density_of_mem_interior`,
  `boundedTrigSubspace`, `exists_smooth_and_compactSmooth_density_witness`.

## Source correspondence (`main.tex`)

`\label{exm:gaussian}` (ll. 282–299), `\label{thm:richter}` (ll. 337–344),
`\label{thm:main}` (ll. 352–364), `\label{cor:densityExtension}` (ll. 404–406).

## Formalization notes

* `\label{thm:main}`: `1 ≤ k` requires `L ≠ 0`; when `1 ∉ V`, `0` can lie in the interior
  (`boolSign_zero_mem_interior_and_no_pos_atom`), forcing `k = 0`.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

/-- Canonical module topology on `Module.Dual ℝ W` scoped to `Papers.arxiv_2411_03145`. -/
scoped instance instTopologicalSpaceDual (W : Type*) [AddCommGroup W] [Module ℝ W] :
    TopologicalSpace (Module.Dual ℝ W) := moduleTopology ℝ (Module.Dual ℝ W)
/-- `Module.Dual ℝ W` carries `moduleTopology ℝ` within `Papers.arxiv_2411_03145`. -/
scoped instance instIsModuleTopologyDual (W : Type*) [AddCommGroup W] [Module ℝ W] :
    IsModuleTopology ℝ (Module.Dual ℝ W) := ⟨rfl⟩
/-- Topological additive group structure on `Module.Dual ℝ W` from `moduleTopology ℝ`. -/
scoped instance instIsTopologicalAddGroupDual (W : Type*) [AddCommGroup W] [Module ℝ W] :
    IsTopologicalAddGroup (Module.Dual ℝ W) :=
  IsModuleTopology.isTopologicalAddGroup ℝ (Module.Dual ℝ W)
/-- Continuous scalar multiplication on `Module.Dual ℝ W` from `moduleTopology ℝ`. -/
scoped instance instContinuousSMulDual (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ContinuousSMul ℝ (Module.Dual ℝ W) := IsModuleTopology.toContinuousSMul ℝ (Module.Dual ℝ W)

private noncomputable def natIooSeq (m : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / (m + 2 : ℝ), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩⟩
private lemma tendsto_natIooSeq : Tendsto (fun m : ℕ ↦ (natIooSeq m : ℝ)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun m ↦ by dsimp [natIooSeq]; push_cast; ring
private lemma integrable_withDensity_ofReal_iff' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) {g : α → ℝ} :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x ↦ g x * ρ x) μ :=
  (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem (.of_forall hρ₀)).trans
    (integrable_congr (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm]))
private lemma integral_withDensity_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) (g : α → ℝ) :
    (∫ x, g x ∂μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) = ∫ x, g x * ρ x ∂μ := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_aem (.of_forall hρ₀)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

/-! ### 1. Gaussian Dirac-Approximating Family -/
section GaussianExample
/-- Centered Gaussian kernel `g_{σ, x}(y) = (√(2πσ²))⁻¹ exp(-(x - y)² / (2σ²))` on `ℝ`. -/
noncomputable def gaussianApproxDensity (σ x y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * σ ^ 2))
theorem gaussianApproxDensity_def : gaussianApproxDensity = fun σ x y : ℝ ↦
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * σ ^ 2)) := by rfl
@[simp, grind =] theorem gaussianApproxDensity_apply (σ x y : ℝ) : gaussianApproxDensity σ x y =
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * σ ^ 2)) := by rfl
/-- Pointwise nonnegativity of `gaussianApproxDensity`. -/
theorem gaussianApproxDensity_nonneg (σ x y : ℝ) : 0 ≤ gaussianApproxDensity σ x y := by
  rw [gaussianApproxDensity_apply]; positivity
/-- Smoothness (`C^∞`) of `y ↦ gaussianApproxDensity σ x y` on `ℝ`. -/
theorem contDiff_gaussianApproxDensity (σ x : ℝ) : ContDiff ℝ ∞ (gaussianApproxDensity σ x) := by
  rw [gaussianApproxDensity_def]; exact contDiff_const.mul
    (((contDiff_const.sub contDiff_id).pow 2).neg.div_const (2 * σ ^ 2)).exp
private lemma integral_mul_gaussianApproxDensity_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) (g : ℝ → ℝ) :
    (∫ y : ℝ, g y * gaussianApproxDensity σ x y) = (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u : ℝ, g (x + σ * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
  have hsc := Measure.integral_comp_mul_left
    (fun z : ℝ ↦ g (x + z) * gaussianApproxDensity σ x (x + z)) σ
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hsc
  rw [show (∫ y : ℝ, g y * gaussianApproxDensity σ x y) = σ * ∫ u : ℝ,
      g (x + σ * u) * gaussianApproxDensity σ x (x + σ * u) by
        rw [← integral_add_left_eq_self (μ := volume) _ x, hsc]; field_simp [hσ.ne'],
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only; rw [gaussianApproxDensity_apply,
    show Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le],
    show -(x - (x + σ * u)) ^ 2 / (2 * σ ^ 2) = -(1 / 2 : ℝ) * u ^ 2 by field_simp [hσ.ne']; ring]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
/-- Integrability of `gaussianApproxDensity σ x` on `ℝ` for `0 < σ`. -/
theorem integrable_gaussianApproxDensity {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (gaussianApproxDensity σ x) volume := by
  rw [show gaussianApproxDensity σ x = fun y : ℝ ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(1 / (2 * σ ^ 2)) * (x - y) ^ 2) by
    ext y; rw [gaussianApproxDensity_apply]; ring_nf]
  exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_left x).const_mul _
/-- Unit-mass normalization `∫ y, gaussianApproxDensity σ x y = 1` for `0 < σ`. -/
theorem integral_gaussianApproxDensity {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (∫ y : ℝ, gaussianApproxDensity σ x y) = 1 := by
  have h := integral_mul_gaussianApproxDensity_eq hσ x (fun _ ↦ 1)
  have hg := integral_gaussian (1 / 2 : ℝ)
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at hg
  simp only [one_mul] at h; rw [h, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
/-- Gaussian measure family `dδ_{σ, x}(y) = g_{σ, x}(y) dy` for `σ ∈ (0, 1)` and `x ∈ ℝ`. -/
noncomputable def gaussianApproxMeasure (σ : Set.Ioo (0 : ℝ) 1) (x : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianApproxDensity σ.1 x y))
theorem gaussianApproxMeasure_def : gaussianApproxMeasure = fun (σ : Set.Ioo (0 : ℝ) 1) (x : ℝ) ↦
    volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianApproxDensity σ.1 x y)) := by rfl
@[simp, grind =] theorem gaussianApproxMeasure_apply (σ : Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    gaussianApproxMeasure σ x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianApproxDensity σ.1 x y)) := by rfl
/-- `gaussianApproxMeasure` has nonnegative `C^∞` `L¹` densities with respect to `volume`. -/
theorem hasSmoothDensityFamily_gaussianApproxMeasure :
    HasSmoothDensityFamily volume gaussianApproxMeasure :=
  hasSmoothDensityFamily_iff.mpr fun σ x ↦ ⟨_, gaussianApproxDensity_nonneg σ.1 x,
    contDiff_gaussianApproxDensity σ.1 x, integrable_gaussianApproxDensity σ.2.1 x, rfl⟩
/-- Convergence of Gaussian Dirac approximations at continuity points of bounded measurable
functions. -/
theorem tendsto_integral_mul_gaussianApproxDensity_of_continuousAt {g : ℝ → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) {x : ℝ}
    (hg_cont : ContinuousAt g x) :
    Tendsto (fun σ : ℝ ↦ ∫ y : ℝ, g y * gaussianApproxDensity σ x y) (𝓝[>] 0) (𝓝 (g x)) := by
  have hlim : Tendsto (fun σ : ℝ ↦ ∫ u : ℝ, g (x + σ * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, g x * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) :=
    tendsto_integral_filter_of_dominated_convergence (fun u ↦ M * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      (.of_forall fun _ ↦ ((hg_meas.comp (measurable_const.add
        (measurable_const.mul measurable_id))).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2))).measurable).aestronglyMeasurable)
      (.of_forall fun _ ↦ .of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hg_bd _) (Real.exp_nonneg _))
      ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).const_mul M)
      (.of_forall fun u ↦ by
        have hc : Continuous (fun σ : ℝ ↦ x + σ * u) :=
          continuous_const.add (continuous_id.mul continuous_const)
        exact (hg_cont.tendsto.comp
          (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
  have hsc := hlim.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hg := integral_gaussian (1 / 2 : ℝ)
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at hg
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u : ℝ, g x * Real.exp (-(1 / 2 : ℝ) * u ^ 2) = g x by
    rw [integral_const_mul, hg]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']] at hsc
  exact hsc.congr' (by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact (integral_mul_gaussianApproxDensity_eq hσ x g).symm)
/-- As `σ → 0⁺`, `∫ y, f y * gaussianApproxDensity σ x y → f x` for `f ∈ C_b(ℝ, ℝ)`. -/
theorem tendsto_integral_gaussianApproxDensity (f : BoundedContinuousFunction ℝ ℝ) (x : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ y : ℝ, f y * gaussianApproxDensity σ x y) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_integral_mul_gaussianApproxDensity_of_continuousAt f.continuous.measurable
    (fun y ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) f.continuous.continuousAt
/-- `gaussianApproxMeasure` is a Dirac-approximating family on `ℝ` for `C_b(ℝ, ℝ)`. -/
theorem isDiracApproxFamily_gaussianApproxMeasure :
    IsDiracApproxFamily (Set.range fun f : BoundedContinuousFunction ℝ ℝ ↦ (f : ℝ → ℝ))
      gaussianApproxMeasure := by
  rw [isDiracApproxFamily_iff]; rintro x; refine ⟨natIooSeq, ?_⟩; rintro _ ⟨f, rfl⟩
  have hm : ∀ i, Measurable (gaussianApproxDensity (natIooSeq i).1 x) :=
    fun i ↦ (contDiff_gaussianApproxDensity _ x).continuous.measurable
  refine ⟨fun i ↦ (integrable_withDensity_ofReal_iff' (hm i).aemeasurable
    (gaussianApproxDensity_nonneg _ x)).mpr (((integrable_gaussianApproxDensity
      (natIooSeq i).2.1 x).const_mul ‖f‖).mono' (f.continuous.measurable.mul (hm i)
        ).aestronglyMeasurable (.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (gaussianApproxDensity_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y)
            (gaussianApproxDensity_nonneg _ _ _))),
    ((tendsto_integral_gaussianApproxDensity f x).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_natIooSeq, .of_forall fun i ↦ (natIooSeq i).2.1⟩)).congr fun i ↦
        (integral_withDensity_ofReal' (hm i).aemeasurable
          (gaussianApproxDensity_nonneg _ x) f).symm⟩

private noncomputable def mollifierApproxDensity (σ : Set.Ioo (0 : ℝ) 1) (x y : ℝ) : ℝ :=
  (ContDiffBump.mk (σ.1 / 2) σ.1 (half_pos σ.2.1) (half_lt_self σ.2.1) :
    ContDiffBump x).normed volume y

/-- Compactly supported smooth mollifier measure family on `ℝ` for `σ ∈ (0, 1)` and `x ∈ ℝ`. -/
noncomputable def mollifierApproxMeasure (σ : Set.Ioo (0 : ℝ) 1) (x : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (mollifierApproxDensity σ x y)

/-- Non-vacuity witness: `mollifierApproxMeasure` has nonnegative `C_c^∞` `L¹` densities on `ℝ`. -/
theorem hasCompactSmoothDensityFamily_mollifierApproxMeasure :
    HasCompactSmoothDensityFamily volume mollifierApproxMeasure :=
  hasCompactSmoothDensityFamily_iff.mpr fun σ x ↦
    ⟨mollifierApproxDensity σ x, ContDiffBump.nonneg_normed _,
      ContDiffBump.contDiff_normed _ (n := ⊤), ContDiffBump.hasCompactSupport_normed _,
      (ContDiffBump.contDiff_normed _ (n := ⊤)).continuous.integrable_of_hasCompactSupport
        (ContDiffBump.hasCompactSupport_normed _), rfl⟩

/-- `mollifierApproxMeasure` is a Dirac-approximating family on `ℝ` for `C_b(ℝ, ℝ)`. -/
theorem isDiracApproxFamily_mollifierApproxMeasure :
    IsDiracApproxFamily (Set.range fun f : BoundedContinuousFunction ℝ ℝ ↦ (f : ℝ → ℝ))
      mollifierApproxMeasure := by
  rw [isDiracApproxFamily_iff]
  intro x
  refine ⟨natIooSeq, ?_⟩
  rintro _ ⟨f, rfl⟩
  let φ : ℕ → ContDiffBump x := fun m ↦
    ContDiffBump.mk ((natIooSeq m).1 / 2) (natIooSeq m).1
      (half_pos (natIooSeq m).2.1) (half_lt_self (natIooSeq m).2.1)
  have hnonneg : ∀ m y, 0 ≤ mollifierApproxDensity (natIooSeq m) x y :=
    fun m y ↦ ContDiffBump.nonneg_normed _ y
  have hint_dens : ∀ m, Integrable (mollifierApproxDensity (natIooSeq m) x) volume :=
    fun m ↦ ContDiffBump.integrable_normed (φ m)
  have hmass : ∀ m, (∫ y : ℝ, mollifierApproxDensity (natIooSeq m) x y) = 1 :=
    fun m ↦ ContDiffBump.integral_normed (φ m)
  have hprod_int : ∀ m, Integrable (fun y : ℝ ↦ (f : ℝ →
    ℝ) y * mollifierApproxDensity (natIooSeq m) x y)
      volume := fun m ↦
    ((hint_dens m).const_mul ‖f‖).mono'
      (f.continuous.measurable.mul (ContDiffBump.continuous_normed (φ m)).measurable
        ).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hnonneg m y)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (hnonneg m y))
  have hm_aem : ∀ m, AEMeasurable (mollifierApproxDensity (natIooSeq m) x) volume :=
    fun m ↦ (ContDiffBump.continuous_normed (φ m)).measurable.aemeasurable
  refine ⟨fun m ↦ (integrable_withDensity_ofReal_iff' (hm_aem m) (hnonneg m)).mpr
      (hprod_int m), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x))
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hrad_lt : (natIooSeq m).1 < r := by
    have h1 : 1 / r < (m + 2 : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 2))
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < m + 2)).mpr
      (by have := (div_lt_iff₀ hr_pos).mp h1; linarith)
  dsimp only
  rw [Real.dist_eq, show mollifierApproxMeasure (natIooSeq m) x =
      volume.withDensity fun y ↦ ENNReal.ofReal (mollifierApproxDensity (natIooSeq m) x y) from rfl,
    integral_withDensity_ofReal' (hm_aem m) (hnonneg m),
    ← mul_one (f x), ← hmass m, ← integral_const_mul,
    ← integral_sub (hprod_int m) ((hint_dens m).const_mul (f x))]
  have hpt : ∀ y : ℝ,
      ‖(f : ℝ → ℝ) y * mollifierApproxDensity (natIooSeq m) x y -
        (f : ℝ → ℝ) x * mollifierApproxDensity (natIooSeq m) x y‖ ≤
      (ε / 2) * mollifierApproxDensity (natIooSeq m) x y := fun y ↦ by
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hnonneg m y)]
    by_cases hy : y ∈ Metric.ball x (natIooSeq m).1
    · refine mul_le_mul_of_nonneg_right ?_ (hnonneg m y)
      exact le_of_lt (by simpa [Real.dist_eq] using hr_cont ((mem_ball.mp hy).trans hrad_lt))
    · have hzero : mollifierApproxDensity (natIooSeq m) x y = 0 := by
        change (φ m).normed volume y = 0
        rw [ContDiffBump.normed_def,
          (φ m).zero_of_le_dist (not_lt.mp (by simpa [mem_ball, φ] using hy)), zero_div]
      rw [hzero, mul_zero, mul_zero]
  have hle := norm_integral_le_integral_norm
    (f := fun y : ℝ ↦ (f : ℝ → ℝ) y * mollifierApproxDensity (natIooSeq m) x y -
      (f : ℝ → ℝ) x * mollifierApproxDensity (natIooSeq m) x y) (μ := volume)
  rw [Real.norm_eq_abs] at hle
  exact (hle.trans (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((hint_dens m).const_mul (ε / 2)) (.of_forall hpt))).trans_lt
    (by rw [integral_const_mul, hmass m, mul_one]; exact half_lt_self hε)

end GaussianExample

/-! ### 3. Richter's Theorem, Main Truncated Theorem, and Regularity Extension -/
section MainTruncatedTheorem
/-- Bridge between `truncatedMomentCone` and `MeasureTheory.RepresentsSubspaceMoments`. -/
theorem mem_truncatedMomentCone_iff_exists_representsSubspaceMoments {X : Type*}
    [MeasurableSpace X] {V : Submodule ℝ (X → ℝ)} {L : Module.Dual ℝ V} :
    L ∈ truncatedMomentCone V ↔
      ∃ μ : Measure X, MeasureTheory.RepresentsSubspaceMoments V μ L := by
  rw [mem_truncatedMomentCone_iff]; simp_rw [MeasureTheory.representsSubspaceMoments_iff]
/-- Pointed-cone characterization of `truncatedMomentCone V` for finite-dimensional `V`. -/
theorem truncatedMomentCone_eq_pointedCone_hull {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] (hV : ∀ f : V, Measurable (f : X → ℝ)) :
    truncatedMomentCone V =
      (PointedCone.hull ℝ (Set.range (truncatedEvalDual V)) : Set (Module.Dual ℝ V)) := by
  ext L; rw [mem_truncatedMomentCone_iff_exists_representsSubspaceMoments]
  have h := Set.ext_iff.mp (MeasureTheory.setOf_exists_representsSubspaceMoments_eq_hull V hV) L
  simp_rw [← truncatedEvalDual_def] at h; exact h
/-- **Richter's theorem for truncated moment cones**. -/
theorem richter_truncated_moment {X : Type*} [MeasurableSpace X] {n : ℕ} (hn : 0 < n)
    {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n) {L : Module.Dual ℝ V}
    (hL : L ∈ truncatedMomentCone V) :
    ∃ (k : ℕ) (_ : k ≤ n) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ i, 0 < c i) ∧ LinearIndependent ℝ (fun i ↦ truncatedEvalDual V (x i)) ∧
        ∀ f : V, L f = ∑ i, c i * (f : X → ℝ) (x i) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨μ, hμ⟩ := mem_truncatedMomentCone_iff_exists_representsSubspaceMoments.mp hL
  obtain ⟨k, hk, x, c, hc, hli, hsum⟩ :=
    MeasureTheory.exists_pos_sum_eval_of_representsSubspaceMoments hμ
  exact ⟨k, hdim ▸ hk, x, c, hc, by simpa [truncatedEvalDual_def] using hli, hsum⟩
private noncomputable def evalCoordEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (b : Module.Basis (Fin m) ℝ W) :
    Module.Dual ℝ W ≃L[ℝ] (Fin m → ℝ) :=
  have : IsModuleTopology ℝ (Fin m → ℝ) := isModuleTopologyOfFiniteDimensional
  ({ toFun := fun M i ↦ M (b i), invFun := fun α ↦ b.constr ℝ α,
     left_inv := fun M ↦ b.ext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : Module.Dual ℝ W ≃ₗ[ℝ] (Fin m → ℝ)
  ).toContinuousLinearEquivOfIsModuleTopology
private lemma evalCoordEquiv_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (b : Module.Basis (Fin m) ℝ W) (M : Module.Dual ℝ W)
    (j : Fin m) : evalCoordEquiv b M j = M (b j) := by
  have : IsModuleTopology ℝ (Fin m → ℝ) := isModuleTopologyOfFiniteDimensional
  simp [evalCoordEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
private lemma nonempty_interior_pointedCone_hull_pi {n : ℕ} {S : Set (Fin n → ℝ)}
    (hspan : Submodule.span ℝ S = ⊤) :
    (interior (PointedCone.hull ℝ S : Set (Fin n → ℝ))).Nonempty := by
  obtain ⟨B, hBS, hspanB, hliB⟩ := exists_linearIndependent ℝ S; rw [hspan] at hspanB
  let _ : Fintype B := Set.Finite.fintype hliB.finite
  let b : Module.Basis B ℝ (Fin n → ℝ) :=
    Module.Basis.mk hliB (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hspanB.ge)
  let e := b.equivFun.symm.toContinuousLinearEquiv
  refine ⟨e (fun _ ↦ 1), mem_interior.mpr ⟨e '' Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ), ?_,
    e.toHomeomorph.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi),
    ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, rfl⟩⟩⟩
  rintro _ ⟨α, hα, rfl⟩; change b.equivFun.symm α ∈ PointedCone.hull ℝ S
  rw [Module.Basis.equivFun_symm_apply]
  refine Submodule.sum_mem (PointedCone.hull ℝ S) fun j _ ↦ ?_; rw [Module.Basis.mk_apply]
  exact (PointedCone.hull ℝ S).smul_mem (hα j (Set.mem_univ j)).le
    (PointedCone.subset_hull (hBS j.2))
private lemma exists_functional_notMem_span {m : ℕ} {S : Set (Fin m → ℝ)}
    (hne : Submodule.span ℝ S ≠ ⊤) :
    ∃ (w : Fin m → ℝ) (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ), ℓ w ≠ 0 ∧ S ⊆ LinearMap.ker ℓ := by
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ℝ, w ∉ Submodule.span ℝ S := by
    by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨ℓ, hℓw, hℓ_ker⟩ := Submodule.exists_le_ker_of_notMem hw
  exact ⟨w, ℓ, hℓw, fun z hz ↦ hℓ_ker (Submodule.subset_span hz)⟩
/-- Hahn–Banach separation produces a nonzero nonnegative test function `p ∈ V` with `L p ≤ 0`
whenever `L ∉ interior (truncatedMomentCone V)`. -/
theorem exists_nonneg_nonzero_le_zero_of_notMem_interior {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ V] (_hdim : 0 < Module.finrank ℝ V)
    (hV : ∀ f : V, Measurable (f : X → ℝ)) {L : Module.Dual ℝ V}
    (hL : L ∉ interior (truncatedMomentCone V)) :
    ∃ p : V, p ≠ 0 ∧ (∀ x : X, 0 ≤ (p : X → ℝ) x) ∧ L p ≤ 0 := by
  let m := Module.finrank ℝ V; let b := Module.finBasis ℝ V; let ψ := evalCoordEquiv b
  let S : Set (Fin m → ℝ) := ψ '' Set.range (truncatedEvalDual V)
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra hne; obtain ⟨w, ℓ, hℓw, hℓS⟩ := exists_functional_notMem_span hne
    have hq_zero : (∑ j : Fin m, ℓ (Pi.single j 1) • b j : V) = 0 :=
      Subtype.ext (funext fun x ↦ by
        have h0 : ℓ (ψ (truncatedEvalDual V x)) = 0 := hℓS ⟨_, ⟨x, rfl⟩, rfl⟩
        rw [show ψ (truncatedEvalDual V x) = ∑ j : Fin m, ((b j : X → ℝ) x) • Pi.single j 1 by
          ext k; simp [ψ, evalCoordEquiv_apply, Finset.sum_apply, Pi.single_apply], map_sum] at h0
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm] using h0)
    have hc := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ ℓ (Pi.single j 1))
      hq_zero
    exact hℓw (by rw [show w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]; simp [hc])
  have hsub : (PointedCone.hull ℝ S : Set (Fin m → ℝ)) ⊆ ψ '' truncatedMomentCone V := by
    intro z hz; induction hz using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, truncatedEvalDual_mem_truncatedMomentCone hV x, rfl⟩
    | zero => exact ⟨0, zero_mem_truncatedMomentCone V, map_zero ψ⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨M₁, hM₁, rfl⟩; rcases ih2 with ⟨M₂, hM₂, rfl⟩
      exact ⟨M₁ + M₂, add_mem_truncatedMomentCone hM₁ hM₂, map_add ψ M₁ M₂⟩
    | smul r _ _ ih =>
      rcases ih with ⟨M, hM, rfl⟩
      exact ⟨(r : ℝ) • M, smul_mem_truncatedMomentCone r.2 hM, map_smul ψ _ M⟩
  obtain ⟨z₀, hz₀⟩ := (nonempty_interior_pointedCone_hull_pi hspan).mono (interior_mono hsub)
  have hC_conv : Convex ℝ (ψ '' truncatedMomentCone V) :=
    (convex_truncatedMomentCone V).linear_image ψ.toLinearMap
  have hψL_not : ψ L ∉ interior (ψ '' truncatedMomentCone V) := by
    change ψ L ∉ interior (ψ.toHomeomorph '' truncatedMomentCone V)
    rw [← ψ.toHomeomorph.image_interior]; rintro ⟨M, hM, hML⟩; exact hL (ψ.injective hML ▸ hM)
  obtain ⟨φ, hφ_lt⟩ := geometric_hahn_banach_point_open hC_conv.interior isOpen_interior hψL_not
  have hφ_ne : φ ≠ 0 := fun h0 ↦ (lt_irrefl (0 : ℝ)) (by simpa [h0] using hφ_lt z₀ hz₀)
  have hφ_le : ∀ z ∈ closure (ψ '' truncatedMomentCone V), φ (ψ L) ≤ φ z := by
    rw [← Convex.closure_interior_eq_closure_of_nonempty_interior hC_conv ⟨z₀, hz₀⟩]
    exact fun z hz ↦
      le_on_closure (fun u hu ↦ (hφ_lt u hu).le) continuousOn_const φ.continuous.continuousOn hz
  let p : V := ∑ j : Fin m, φ (Pi.single j 1) • b j
  have hφ_eval : ∀ M : Module.Dual ℝ V, φ (ψ M) = M p := fun M ↦ by
    rw [show ψ M = ∑ j : Fin m, M (b j) • Pi.single j (1 : ℝ) by
      ext k; simp [ψ, evalCoordEquiv_apply, Finset.sum_apply, Pi.single_apply], map_sum]
    simp [p, map_sum, mul_comm]
  have hp_cone : ∀ M ∈ truncatedMomentCone V, L p ≤ M p := fun M hM ↦ by
    simpa [hφ_eval] using hφ_le (ψ M) (subset_closure ⟨M, hM, rfl⟩)
  refine ⟨p, fun hp0 ↦ hφ_ne (ContinuousLinearMap.ext fun z ↦ by
    simpa [hp0] using hφ_eval (ψ.symm z)), fun x ↦ ?_,
    by simpa using hp_cone 0 (zero_mem_truncatedMomentCone V)⟩
  by_contra hx_neg; push Not at hx_neg; let t : ℝ := (|L p| + 1) / (-(p : X → ℝ) x)
  have hle := hp_cone (t • truncatedEvalDual V x)
    (smul_mem_truncatedMomentCone (div_pos (by positivity) (neg_pos.mpr hx_neg)).le
      (truncatedEvalDual_mem_truncatedMomentCone hV x))
  rw [show (t • truncatedEvalDual V x) p = -(|L p| + 1) by
    simp only [LinearMap.smul_apply, truncatedEvalDual_apply, smul_eq_mul, t]
    field_simp [hx_neg.ne]] at hle
  linarith [le_abs_self (-L p), abs_neg (L p)]
private noncomputable def approxEvalDual {X : Type*} [MeasurableSpace X] (V : Submodule ℝ (X → ℝ))
    (ν : Measure X) (hint : ∀ f : V, Integrable (f : X → ℝ) ν) : Module.Dual ℝ V where
  toFun f := ∫ y, (f : X → ℝ) y ∂ν
  map_add' f g := integral_add (hint f) (hint g)
  map_smul' c f := integral_smul c (f : X → ℝ)
/-- **Main truncated moment representation via Dirac-approximating families**. -/
theorem exists_diracApprox_sum_of_mem_interior {X Λ : Type*} [MeasurableSpace X] {n : ℕ}
    (hn : 0 < n) {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n)
    {δ : Λ → X → Measure X} (hδ : IsDiracApproxFamily (V : Set (X → ℝ)) δ)
    {L : Module.Dual ℝ V} (hL : L ∈ interior (truncatedMomentCone V)) :
    ∃ (k : ℕ) (_ : k ≤ n) (x : Fin k → X) (c : Fin k → ℝ) (σ : Fin k → Λ),
      (∀ i, 0 < c i) ∧ (∀ (i : Fin k) (f : V), Integrable (f : X → ℝ) (δ (σ i) (x i))) ∧
        (∀ f : V, L f = ∑ i, c i * ∫ y, (f : X → ℝ) y ∂δ (σ i) (x i)) ∧
        ∀ f : V, L f = ∫ y, (f : X → ℝ) y ∂∑ i, ENNReal.ofReal (c i) • δ (σ i) (x i) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let b := (Module.finBasis ℝ V).reindex (finCongr hdim); let ψ := evalCoordEquiv b
  let Sδ : Set (Module.Dual ℝ V) := {M | ∃ (σ : Λ) (x : X)
    (hint : ∀ f : V, Integrable (f : X → ℝ) (δ σ x)), M = approxEvalDual V (δ σ x) hint}
  let K : PointedCone ℝ (Fin n → ℝ) := PointedCone.hull ℝ (ψ '' Sδ)
  have hEval_cl : ∀ x : X, ψ (truncatedEvalDual V x) ∈ closure (K : Set (Fin n → ℝ)) := fun x ↦ by
    obtain ⟨σSeq, hσ⟩ := isDiracApproxFamily_iff.mp hδ x
    refine mem_closure_of_tendsto (tendsto_pi_nhds.mpr fun j ↦ by
      simpa [ψ, evalCoordEquiv_apply, approxEvalDual] using (hσ (b j) (b j).2).2)
      (.of_forall fun m ↦ PointedCone.subset_hull
        ⟨_, ⟨σSeq m, x, fun f ↦ (hσ f f.2).1 m, rfl⟩, rfl⟩)
  have hCone_cl : ψ '' truncatedMomentCone V ⊆ closure (K : Set (Fin n → ℝ)) := by
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨k, _, y, a, ha_pos, _, hM_sum⟩ := richter_truncated_moment hn hdim hM
    have hM_eq : ψ M = ∑ r : Fin k, Real.toNNReal (a r) • ψ (truncatedEvalDual V (y r)) := by
      ext j; simp only [ψ, evalCoordEquiv_apply, hM_sum (b j), Finset.sum_apply, Pi.smul_apply,
        NNReal.smul_def, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Real.coe_toNNReal _ (ha_pos r).le, truncatedEvalDual_apply]
    rw [hM_eq, ← K.topologicalClosure_coe]
    exact Submodule.sum_mem K.topologicalClosure fun r _ ↦ K.topologicalClosure.smul_mem _
      (SetLike.mem_coe.mp (K.topologicalClosure_coe.symm ▸ hEval_cl (y r)))
  have hψL_int_cl : ψ L ∈ interior (closure (K : Set (Fin n → ℝ))) := by
    have h1 : ψ L ∈ ψ.toHomeomorph '' interior (truncatedMomentCone V) := ⟨L, hL, rfl⟩
    rw [ψ.toHomeomorph.image_interior] at h1; exact interior_mono hCone_cl h1
  have hspan_top : Submodule.span ℝ (ψ '' Sδ) = ⊤ := by
    by_contra hne; obtain ⟨w, ℓ, hℓw, hℓS⟩ := exists_functional_notMem_span hne
    have hK_ker : (K : Set (Fin n → ℝ)) ⊆ LinearMap.ker ℓ := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem _ hu => exact hℓS hu
      | zero => exact (LinearMap.ker ℓ).zero_mem
      | add _ _ _ _ h₁ h₂ => exact (LinearMap.ker ℓ).add_mem h₁ h₂
      | smul r _ _ h => exact (LinearMap.ker ℓ).smul_mem (r : ℝ) h
    have hcl_ker : closure (K : Set (Fin n → ℝ)) ⊆ LinearMap.ker ℓ :=
      closure_minimal hK_ker (isClosed_eq ℓ.continuous_of_finiteDimensional continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ ψ L + t • w) (𝓝[>] 0) (𝓝 (ψ L)) := by
      have hc : Continuous (fun t : ℝ ↦ ψ L + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_mem, ht_pos⟩ := ((htend.eventually (mem_of_superset
      (IsOpen.mem_nhds isOpen_interior hψL_int_cl)
      (interior_subset.trans hcl_ker))).and self_mem_nhdsWithin).exists
    have htw : ℓ (ψ L + t • w) = 0 := ht_mem
    rw [map_add, map_smul, show ℓ (ψ L) = 0 from hcl_ker (interior_subset hψL_int_cl),
      zero_add, smul_eq_mul] at htw
    exact (mul_ne_zero (ht_pos : (0 : ℝ) < t).ne' hℓw) htw
  have hψL_K : ψ L ∈ K := interior_subset ((Convex.interior_closure_eq_interior_of_nonempty_interior
    (ConvexCone.convex (K : ConvexCone ℝ (Fin n → ℝ)))
    (nonempty_interior_pointedCone_hull_pi hspan_top)) ▸ hψL_int_cl)
  obtain ⟨k, hk_le, c, v, hc_pos, hv_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hψL_K
  rw [Module.finrank_fin_fun] at hk_le
  choose M hM_Sδ hv_eq using hv_mem; choose σ x hint hM_def using hM_Sδ
  have hL_eq : L = ∑ i : Fin k, c i • M i := ψ.injective
    (by rw [map_sum, ← hsum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hv_eq i])
  have hsum_apply : ∀ f : V, L f = ∑ i : Fin k, c i * ∫ y, (f : X → ℝ) y ∂δ (σ i) (x i) :=
    fun f ↦ by
      have hf := congr($hL_eq f)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hf
      exact hf.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hM_def i]; rfl)
  refine ⟨k, hk_le, x, c, σ, hc_pos, hint, hsum_apply, fun f ↦ ?_⟩
  rw [hsum_apply f, ← integral_sum_ofReal_smul_measure (fun i ↦ (hc_pos i).le) (fun i ↦ hint i f)]
/-- When `L ≠ 0`, the atom count `k` satisfies `1 ≤ k ≤ n`. -/
theorem exists_pos_diracApprox_sum_of_mem_interior_of_ne_zero {X Λ : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n)
    {δ : Λ → X → Measure X} (hδ : IsDiracApproxFamily (V : Set (X → ℝ)) δ)
    {L : Module.Dual ℝ V} (hL : L ∈ interior (truncatedMomentCone V)) (hL_ne : L ≠ 0) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (x : Fin k → X) (c : Fin k → ℝ) (σ : Fin k → Λ),
      (∀ i, 0 < c i) ∧ (∀ (i : Fin k) (f : V), Integrable (f : X → ℝ) (δ (σ i) (x i))) ∧
        ∀ f : V, L f = ∑ i, c i * ∫ y, (f : X → ℝ) y ∂δ (σ i) (x i) := by
  obtain ⟨k, hk_le, x, c, σ, hc, hint, hsum, _⟩ :=
    exists_diracApprox_sum_of_mem_interior hn hdim hδ hL
  refine ⟨k, ?_, hk_le, x, c, σ, hc, hint, hsum⟩
  by_contra hk0; obtain rfl : k = 0 := by omega
  exact hL_ne (LinearMap.ext fun f ↦ by simpa using hsum f)
/-- **Zero-functional sharpness counterexample on `Bool` (`n = 1`, `1 ∉ V`)**: `0 ∈ interior`
forces `k = 0`. -/
theorem boolSign_zero_mem_interior_and_no_pos_atom :
    Module.finrank ℝ MeasureTheory.boolSignSubspace = 1 ∧
      IsDiracApproxFamily (MeasureTheory.boolSignSubspace : Set (Bool → ℝ))
        (fun (_ : Unit) (x : Bool) ↦ Measure.dirac x) ∧
      (0 : Module.Dual ℝ MeasureTheory.boolSignSubspace) ∈
        interior (truncatedMomentCone MeasureTheory.boolSignSubspace) ∧
      ¬∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 1) (x : Fin k → Bool) (c : Fin k → ℝ) (_ : Fin k → Unit),
        (∀ i, 0 < c i) ∧ ∀ f : MeasureTheory.boolSignSubspace,
          (0 : Module.Dual ℝ MeasureTheory.boolSignSubspace) f =
            ∑ i, c i * ∫ y, (f : Bool → ℝ) y ∂Measure.dirac (x i) := by
  refine ⟨MeasureTheory.finrank_boolSignSubspace,
    isDiracApproxFamily_dirac_of_measurableSingleton _, ?_, ?_⟩
  · have huniv : truncatedMomentCone MeasureTheory.boolSignSubspace = Set.univ := by
      ext L; simp only [Set.mem_univ, iff_true]
      let sgn : MeasureTheory.boolSignSubspace := ⟨fun b : Bool ↦ if b then (1 : ℝ) else -1,
        MeasureTheory.boolSignSubspace_def ▸ Submodule.subset_span rfl⟩
      have hpt : ∀ (b : Bool) (h : 0 ≤ (if b then L sgn else -L sgn)),
          (if b then L sgn else -L sgn) •
            truncatedEvalDual MeasureTheory.boolSignSubspace b = L :=
        fun b _ ↦ LinearMap.ext fun ⟨f, hf⟩ ↦ by
          rcases MeasureTheory.mem_boolSignSubspace_iff.mp hf with ⟨a, rfl⟩
          change _ = L (a • sgn); rw [map_smul]; cases b <;> simp [sgn] <;> ring
      rcases le_or_gt 0 (L sgn) with hpos | hneg
      · exact hpt true hpos ▸ smul_mem_truncatedMomentCone hpos
          (truncatedEvalDual_mem_truncatedMomentCone_of_measurableSingleton _ true)
      · exact hpt false (neg_nonneg.mpr hneg.le) ▸ smul_mem_truncatedMomentCone
          (neg_nonneg.mpr hneg.le)
          (truncatedEvalDual_mem_truncatedMomentCone_of_measurableSingleton _ false)
    rw [huniv, interior_univ]; trivial
  · rintro ⟨k, hk1, hkle1, x, c, _, hc, hsum⟩; obtain rfl : k = 1 := le_antisymm hkle1 hk1
    exact MeasureTheory.not_exists_single_pos_eval_boolSignSubspace_zero
      ⟨x 0, c 0, hc 0, fun f ↦ by simpa [integral_dirac] using hsum f⟩
/-- Ambient smooth or `C_c^∞` density representation along an embedding `ι : X → E` for
`L ∈ interior (truncatedMomentCone V)`. -/
theorem exists_ambient_smooth_density_of_mem_interior {X E Λ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) {V : Submodule ℝ (X → ℝ)}
    (hdim : Module.finrank ℝ V = n) {μ : Measure X} (ι : X → E) {δ : Λ → X → Measure X}
    (hδ : IsDiracApproxFamily (V : Set (X → ℝ)) δ) (comp : Bool)
    (hfam : ∀ (σ : Λ) (x : X), ∃ φ : E → ℝ, (∀ z, 0 ≤ φ z) ∧ ContDiff ℝ ∞ φ ∧
      (comp = true → HasCompactSupport φ) ∧ Integrable (fun y ↦ φ (ι y)) μ ∧
      δ σ x = μ.withDensity fun y ↦ ENNReal.ofReal (φ (ι y)))
    {L : Module.Dual ℝ V} (hL : L ∈ interior (truncatedMomentCone V)) :
    ∃ ρ : E → ℝ, (∀ z, 0 ≤ ρ z) ∧ ContDiff ℝ ∞ ρ ∧ (comp = true → HasCompactSupport ρ) ∧
      Integrable (fun y ↦ ρ (ι y)) μ ∧
      (∀ f : V, Integrable (f : X → ℝ) (μ.withDensity fun y ↦ ENNReal.ofReal (ρ (ι y)))) ∧
      ∀ f : V, L f = ∫ y, (f : X → ℝ) y ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ (ι y)) := by
  obtain ⟨k, _, x, c, σ, hc, hint, _, hsum_meas⟩ :=
    exists_diracApprox_sum_of_mem_interior hn hdim hδ hL
  choose φ hφ₀ hφ_s hφ_c hφ_int hδ_eq using fun i : Fin k ↦ hfam (σ i) (x i)
  let ρ : E → ℝ := fun z ↦ ∑ i : Fin k, c i * φ i z
  have hρ_comp : comp = true → HasCompactSupport ρ := fun hc_flag ↦ by
    have h := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i : Fin k ↦ c i • φ i) fun i _ ↦ (hφ_c i hc_flag).smul_left
    rwa [show (∑ i : Fin k, c i • φ i) = ρ by ext z; simp [ρ, Finset.sum_apply, smul_eq_mul]] at h
  have hmeas_eq : (∑ i : Fin k, ENNReal.ofReal (c i) • δ (σ i) (x i)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (ρ (ι y))) := by
    simp_rw [hδ_eq]
    exact sum_smul_withDensity_ofReal (c := c) (fun i ↦ (hc i).le) (fun i y ↦ hφ₀ i (ι y))
      fun i ↦ (hφ_int i).1.aemeasurable
  exact ⟨ρ, fun z ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i).le (hφ₀ i z),
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ_s i), hρ_comp,
    integrable_finsetSum _ fun i _ ↦ (hφ_int i).const_mul (c i),
    fun f ↦ hmeas_eq ▸ integrable_sum_ofReal_smul_measure c fun i ↦ hint i f,
    fun f ↦ by rw [← hmeas_eq, hsum_meas f]⟩
/-- **`L¹` density extension** for `L ∈ interior (truncatedMomentCone V)`. -/
theorem exists_l1_density_of_mem_interior {X Λ : Type*} [MeasurableSpace X] {n : ℕ} (hn : 0 < n)
    {V : Submodule ℝ (X → ℝ)} (hdim : Module.finrank ℝ V = n) {μ : Measure X}
    {δ : Λ → X → Measure X} (hδ : IsDiracApproxFamily (V : Set (X → ℝ)) δ)
    (hl1 : HasL1DensityFamily μ δ) {L : Module.Dual ℝ V}
    (hL : L ∈ interior (truncatedMomentCone V)) :
    ∃ ρ : X → ℝ, (∀ y, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
      (∀ f : V, Integrable (f : X → ℝ) (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
      ∀ f : V, L f = ∫ y, (f : X → ℝ) y ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y) := by
  obtain ⟨k, _, x, c, σ, hc, hint, _, hsum⟩ :=
    exists_diracApprox_sum_of_mem_interior hn hdim hδ hL
  obtain ⟨ρ, hρ₀, hρ_int, heq⟩ := exists_l1Density_sum_smul (fun i ↦ (hc i).le)
    (fun i ↦ hasL1DensityFamily_iff.mp hl1 (σ i) (x i))
  exact ⟨ρ, hρ₀, hρ_int, fun f ↦ heq ▸ integrable_sum_ofReal_smul_measure c fun i ↦ hint i f,
    fun f ↦ by rw [← heq, hsum f]⟩
/-- **`C^∞` density extension** for `L ∈ interior (truncatedMomentCone V)`. -/
theorem exists_smooth_density_of_mem_interior {E Λ : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) {V : Submodule ℝ (E → ℝ)}
    (hdim : Module.finrank ℝ V = n) {μ : Measure E} {δ : Λ → E → Measure E}
    (hδ : IsDiracApproxFamily (V : Set (E → ℝ)) δ) (hs : HasSmoothDensityFamily μ δ)
    {L : Module.Dual ℝ V} (hL : L ∈ interior (truncatedMomentCone V)) :
    ∃ ρ : E → ℝ, (∀ y, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
      (∀ f : V, Integrable (f : E → ℝ) (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
      ∀ f : V, L f = ∫ y, (f : E → ℝ) y ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y) :=
  let ⟨ρ, h₀, h1, _, h2, h3, h4⟩ :=
    exists_ambient_smooth_density_of_mem_interior hn hdim id hδ false
      (fun σ x ↦ let ⟨φ, a, b, c, d⟩ := hasSmoothDensityFamily_iff.mp hs σ x
        ⟨φ, a, b, Bool.noConfusion, c, d⟩) hL
  ⟨ρ, h₀, h1, h2, h3, h4⟩
/-- **`C_c^∞` density extension** for `L ∈ interior (truncatedMomentCone V)`. -/
theorem exists_compactSmooth_density_of_mem_interior {E Λ : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) {V : Submodule ℝ (E → ℝ)}
    (hdim : Module.finrank ℝ V = n) {μ : Measure E} {δ : Λ → E → Measure E}
    (hδ : IsDiracApproxFamily (V : Set (E → ℝ)) δ) (hcs : HasCompactSmoothDensityFamily μ δ)
    {L : Module.Dual ℝ V} (hL : L ∈ interior (truncatedMomentCone V)) :
    ∃ ρ : E → ℝ, (∀ y, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Integrable ρ μ ∧
      (∀ f : V, Integrable (f : E → ℝ) (μ.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
      ∀ f : V, L f = ∫ y, (f : E → ℝ) y ∂μ.withDensity fun y ↦ ENNReal.ofReal (ρ y) :=
  let ⟨ρ, h₀, h1, hc, h2, h3, h4⟩ :=
    exists_ambient_smooth_density_of_mem_interior hn hdim id hδ true
      (fun σ x ↦ let ⟨φ, a, b, c, d, e⟩ := hasCompactSmoothDensityFamily_iff.mp hcs σ x
        ⟨φ, a, b, fun _ ↦ c, d, e⟩) hL
  ⟨ρ, h₀, h1, hc rfl, h2, h3, h4⟩

/-- Two-dimensional subspace `span {1, Real.cos} ⊆ C_b(ℝ, ℝ)` used for smooth and `C_c^∞`
joint-hypothesis non-vacuity witnesses. -/
noncomputable def boundedTrigSubspace : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {1, Real.cos}

private instance instFiniteDimensionalBoundedTrigSubspace :
    FiniteDimensional ℝ boundedTrigSubspace := by
  rw [boundedTrigSubspace]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

private lemma mem_boundedTrigSubspace_boundedContinuous {f : ℝ → ℝ}
    (hf : f ∈ boundedTrigSubspace) :
    ∃ g : BoundedContinuousFunction ℝ ℝ, (g : ℝ → ℝ) = f := by
  induction hf using Submodule.span_induction with
  | mem _ hh =>
    rcases hh with rfl | rfl
    · exact ⟨BoundedContinuousFunction.const ℝ 1, rfl⟩
    · exact ⟨{ toContinuousMap := ⟨Real.cos, Real.continuous_cos⟩
               map_bounded' := ⟨2, fun x y ↦ by
                 rw [Real.dist_eq]; exact (abs_sub _ _).trans
                   (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])⟩ }, rfl⟩
  | zero => exact ⟨0, rfl⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₁, rfl⟩; rcases ih₂ with ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, rfl⟩
  | smul c _ _ ih =>
    rcases ih with ⟨g, rfl⟩; exact ⟨c • g, rfl⟩

/-- Unconditional non-degenerate (`dim V = 2`, `L ≠ 0`) joint-hypothesis witness inhabiting
`IsDiracApproxFamily`, `HasL1DensityFamily`, `HasSmoothDensityFamily`,
`HasCompactSmoothDensityFamily`, and `L ∈ interior (truncatedMomentCone V)` for
`exists_pos_diracApprox_sum_of_mem_interior_of_ne_zero`, `exists_l1_density_of_mem_interior`,
`exists_smooth_density_of_mem_interior`, and `exists_compactSmooth_density_of_mem_interior`. -/
theorem exists_smooth_and_compactSmooth_density_witness :
    let V := boundedTrigSubspace
    let L : Module.Dual ℝ V :=
      truncatedEvalDual V 0 + truncatedEvalDual V Real.pi
    Module.finrank ℝ V = 2 ∧ L ≠ 0 ∧
      IsDiracApproxFamily (V : Set (ℝ → ℝ)) gaussianApproxMeasure ∧
      IsDiracApproxFamily (V : Set (ℝ → ℝ)) mollifierApproxMeasure ∧
      HasL1DensityFamily volume gaussianApproxMeasure ∧
      HasSmoothDensityFamily volume gaussianApproxMeasure ∧
      HasCompactSmoothDensityFamily volume mollifierApproxMeasure ∧
      L ∈ interior (truncatedMomentCone V) ∧
      (∃ ρ : ℝ → ℝ, (∀ y, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ Integrable ρ volume ∧
        (∀ f : V, Integrable (f : ℝ → ℝ) (volume.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
        ∀ f : V, L f = ∫ y, (f : ℝ → ℝ) y ∂volume.withDensity fun y ↦ ENNReal.ofReal (ρ y)) ∧
      (∃ ρ : ℝ → ℝ, (∀ y, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Integrable ρ volume ∧
        (∀ f : V, Integrable (f : ℝ → ℝ) (volume.withDensity fun y ↦ ENNReal.ofReal (ρ y))) ∧
        ∀ f : V, L f = ∫ y, (f : ℝ → ℝ) y ∂volume.withDensity fun y ↦ ENNReal.ofReal (ρ y)) := by
  intro V L
  let g0 : V := ⟨1, Submodule.subset_span (Or.inl rfl)⟩
  let g1 : V := ⟨Real.cos, Submodule.subset_span (Or.inr rfl)⟩
  have hli : LinearIndependent ℝ ![g0, g1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun (congrArg Subtype.val hc) 0
    have hpi := congr_fun (congrArg Subtype.val hc) Real.pi
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply, g0, g1, Pi.one_apply, Real.cos_zero,
      Real.cos_pi] at h0 hpi
    intro i; fin_cases i <;> dsimp <;> linarith
  have hspan : Submodule.span ℝ (Set.range ![g0, g1]) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨f, hf⟩ _
    have hmem : ∀ u, u ∈ Submodule.span ℝ {(1 : ℝ → ℝ), Real.cos} →
        ∀ hu : u ∈ boundedTrigSubspace,
          (⟨u, hu⟩ : V) ∈ Submodule.span ℝ (Set.range ![g0, g1]) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        intro _; rcases hv with rfl | rfl
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add _ _ hx hy ihx ihy =>
        intro _; exact Submodule.add_mem _ (ihx hx) (ihy hy)
      | smul a _ hx ihx =>
        intro _; exact Submodule.smul_mem _ a (ihx hx)
    exact hmem f hf hf
  have hdim : Module.finrank ℝ V = 2 := by
    simpa [Fintype.card_fin] using (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge))
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun M : Module.Dual ℝ V ↦ M g0) h0
    simp [L, g0] at hv
  have hV_sub : (V : Set (ℝ → ℝ)) ⊆ Set.range fun f : BoundedContinuousFunction ℝ ℝ ↦
      (f : ℝ → ℝ) := fun f hf ↦ mem_boundedTrigSubspace_boundedContinuous hf
  have hδ_g : IsDiracApproxFamily (V : Set (ℝ → ℝ)) gaussianApproxMeasure :=
    isDiracApproxFamily_gaussianApproxMeasure.mono hV_sub
  have hδ_m : IsDiracApproxFamily (V : Set (ℝ → ℝ)) mollifierApproxMeasure :=
    isDiracApproxFamily_mollifierApproxMeasure.mono hV_sub
  have hV_meas : ∀ f : V, Measurable (f : ℝ → ℝ) := fun f ↦
    let ⟨g, hg⟩ := mem_boundedTrigSubspace_boundedContinuous f.2
    hg ▸ g.continuous.measurable
  have hL_int : L ∈ interior (truncatedMomentCone V) := by
    let e : Fin 2 → Module.Dual ℝ V := ![truncatedEvalDual V 0, truncatedEvalDual V Real.pi]
    have he_li : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congr($hc g0); have hpi := congr($hc g1)
      simp [e, Fin.sum_univ_two, g0, g1, Real.cos_zero, Real.cos_pi] at h0 hpi
      intro i; fin_cases i <;> dsimp <;> linarith
    let b : Module.Basis (Fin 2) ℝ (Module.Dual ℝ V) :=
      basisOfLinearIndependentOfCardEqFinrank he_li
        (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, hdim])
    let φ := TauCeti.ModuleTopology.equivFunHomeomorph b
    let α₀ : Fin 2 → ℝ := ![1, 1]
    refine mem_interior.mpr ⟨φ.symm '' (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)), ?_,
      φ.symm.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi), α₀,
      fun i _ ↦ by fin_cases i <;> dsimp [α₀] <;> norm_num, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      rw [TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply, Module.Basis.equivFun_symm_apply]
      refine sum_smul_mem_truncatedMomentCone Finset.univ (fun i _ ↦ (hα i (Set.mem_univ i)).le)
        fun i _ ↦ ?_
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
      fin_cases i <;> exact truncatedEvalDual_mem_truncatedMomentCone hV_meas _
    · rw [TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply, Module.Basis.equivFun_symm_apply,
        Fin.sum_univ_two]
      simp [b, α₀, e, L]
  exact ⟨hdim, hL_ne, hδ_g, hδ_m,
    hasSmoothDensityFamily_gaussianApproxMeasure.hasL1DensityFamily,
    hasSmoothDensityFamily_gaussianApproxMeasure,
    hasCompactSmoothDensityFamily_mollifierApproxMeasure, hL_int,
    exists_smooth_density_of_mem_interior zero_lt_two hdim hδ_g
      hasSmoothDensityFamily_gaussianApproxMeasure hL_int,
    exists_compactSmooth_density_of_mem_interior zero_lt_two hdim hδ_m
      hasCompactSmoothDensityFamily_mollifierApproxMeasure hL_int⟩

end MainTruncatedTheorem

end Papers.arxiv_2411_03145
