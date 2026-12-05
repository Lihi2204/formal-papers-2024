module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import Papers.arxiv_2410_04131.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Outer-Function and Inner–Outer Factorization Toolkit for $H^p(\mathbb{D})$ (`arXiv:2410.04131`)

Self-contained outer-function and inner–outer factorization toolkit for the one-variable Hardy
spaces $H^p(\mathbb{D})$ ($0 < p < \infty$, via `PolydiscHardy p 1` and `Complex.DiskHardySpace p`)
and $H^\infty(\mathbb{D})$ (`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`), strictly under
standard Lean axioms:

1. `IsOuterPolydiscHardyOne` bridging `PolydiscHardy p 1` to `IsOuterDiskHardy`.
2. `hInftyCoord`, linear embedding `hInftyToPolydiscHardy`, and multiplier action
   `hInftyMulPolydiscHardy`.
3. Outer closure properties on $H^\infty(\mathbb{D})$ and $H^p(\mathbb{D})$ (constants, scalar
   multiples, units, boundary linear factors $z - \zeta$ with $|\zeta| = 1$, and $H^\infty$
   outer/unit multipliers).
4. Removable singularity division `exists_hInfty_sub_const_eq_coord_sub_mul` and
   `isUnit_add_two_of_norm_le_one`.
5. `exists_hInfty_outer_mul_eq_hInfty` ($O_2 f = g \in H^\infty$) and
   `exists_inner_outer_polydiscHardyOne` ($f = I O$ with $I$ inner and $O \in H^p$ outer).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar continuous_circleChar norm_circleChar
  circleChar_coe_real circleChar_add)
open Complex (HInftyBanachAlg IsOuterElement IsInnerElement radialBoundaryValue
  HasRadialBoundaryLimitAt bcfZeroExtend)
open Complex.DiskHardySpace (ofPolydisc radialLimit)
open scoped ENNReal

namespace Papers.arxiv_2410_04131

/-! ### 1. Outer Functions on `PolydiscHardy p 1` and Circle-Measure Bridges -/

/-- An element `f : PolydiscHardy p 1` ($0 < p < \infty$) is *outer* if its corresponding
`Complex.DiskHardySpace p` element `Complex.DiskHardySpace.ofPolydisc f` satisfies
`IsOuterDiskHardy`. -/
def IsOuterPolydiscHardyOne {p : ℝ} (f : PolydiscHardy p 1) : Prop :=
  IsOuterDiskHardy (ofPolydisc f)

theorem isOuterPolydiscHardyOne_def {p : ℝ} (f : PolydiscHardy p 1) :
    IsOuterPolydiscHardyOne f = IsOuterDiskHardy (ofPolydisc f) := by rfl

@[simp, grind =]
theorem isOuterPolydiscHardyOne_iff {p : ℝ} {f : PolydiscHardy p 1} :
    IsOuterPolydiscHardyOne f ↔ IsOuterDiskHardy (ofPolydisc f) := by rfl

private lemma volume_unitAddCircle_eq :
    (volume : Measure UnitAddCircle) = unitCircleMeasure := by
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma toCircle_eq_circleChar (θ : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle θ : ℂ) = circleChar θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [circleChar_coe_real, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1; push_cast; ring

private lemma mem_ball_of_mem_unitPolydisc {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    z 0 ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)

private lemma const_mem_unitPolydisc_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
  mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_circleChar, mul_one, Complex.norm_of_nonneg hr0]; exact hr1

private lemma exists_polar_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ (r : ℝ) (φ : AddCircle (1 : ℝ)), 0 ≤ r ∧ r < 1 ∧ z = (r : ℂ) * circleChar φ := by
  refine ⟨‖z‖, ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)),
    norm_nonneg z, mem_ball_zero_iff.mp hz, ?_⟩
  rw [circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg z : ℂ) * Complex.I := by push_cast; field_simp [hpi]
  rw [harg, Complex.norm_mul_exp_arg_mul_I]

private lemma complex_poissonKernel_eq_polydisc {r : ℝ} (hr0 : 0 ≤ r) (φ ψ : AddCircle (1 : ℝ)) :
    poissonKernel 0 ((r : ℂ) * circleChar φ) (circleChar ψ) =
      PolydiscHardyCore.poissonKernel r (φ - ψ) := by
  rw [poissonKernel_def, PolydiscHardyCore.poissonKernel_def, sub_zero, sub_zero,
    norm_circleChar, one_pow, norm_mul, Complex.norm_of_nonneg hr0, norm_circleChar, mul_one]
  congr 1
  have hfac : circleChar ψ - (r : ℂ) * circleChar φ =
      circleChar ψ * ((1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (circleChar ψ) (r : ℂ), mul_assoc,
      ← circleChar_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_circleChar, one_mul]

private lemma arg_div_two_pi_toCircle (t : UnitAddCircle) :
    ((Complex.arg (AddCircle.toCircle t : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle) = t := by
  refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
  rw [toCircle_eq_circleChar, circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      ((Complex.arg (AddCircle.toCircle t : ℂ) / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg (AddCircle.toCircle t : ℂ) : ℂ) * Complex.I := by push_cast; field_simp [hpi]
  rw [harg]
  have h1 := Complex.norm_mul_exp_arg_mul_I (AddCircle.toCircle t : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1

private lemma continuous_poissonKernel_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (φ : AddCircle (1 : ℝ)) :
    Continuous (fun ψ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (φ - ψ)) :=
  (PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)

private lemma integrable_poissonKernel_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (φ : AddCircle (1 : ℝ)) {F : AddCircle (1 : ℝ) → ℝ} (hF : Integrable F unitCircleMeasure) :
    Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel r (φ - ψ) * F ψ) unitCircleMeasure :=
  (hF.norm.const_mul ((1 + r) / (1 - r))).mono'
    ((continuous_poissonKernel_sub hr0 hr1 φ).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Eventually.of_forall fun ψ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)]
      exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hr0 hr1 _)
        (abs_nonneg _))

private lemma tendsto_radial_of_hasRadialBoundaryLimitAt
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} {θ : AddCircle (1 : ℝ)} {L : ℂ}
    (hL : HasRadialBoundaryLimitAt a θ L) :
    Tendsto (fun r : ℝ ↦ bcfZeroExtend a.1 ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (radialBoundaryValue a θ)) := by
  rw [hL.radialBoundaryValue_eq]
  simpa only [toCircle_eq_circleChar] using Complex.hasRadialBoundaryLimitAt_iff.mp hL

/-! ### 2. Coordinate Element and $H^\infty(\mathbb{D})$ Action on `PolydiscHardy p 1` -/

/-- The coordinate element $z \mapsto z$ in $H^\infty(\mathbb{D})$. -/
noncomputable def hInftyCoord : HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.hInftyCoord

theorem hInftyCoord_def : hInftyCoord = Complex.hInftyCoord := by rfl

@[simp, grind =]
theorem hInftyCoord_apply (z : ball (0 : ℂ) 1) : hInftyCoord.1 z = z.1 :=
  Complex.coe_hInftyCoord_apply z

theorem norm_hInftyCoord_le_one : ‖hInftyCoord‖ ≤ 1 := by
  rw [hInftyCoord_def, Complex.norm_hInftyCoord]

private lemma differentiableOn_hInfty_proj (a : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0)) (unitPolydisc 1) :=
  a.2.comp (differentiable_apply (0 : Fin 1)).differentiableOn
    (fun _ hz ↦ mem_ball_of_mem_unitPolydisc hz)

private lemma satisfiesPolydiscHardyBound_hInfty_proj (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0)) := by
  have hp : 0 < p := Fact.out
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨‖a‖ ^ p, fun r hr ↦ ?_⟩
  rw [polydiscRadialMean_def]
  have hcont : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖bcfZeroExtend a.1 (polydiscRadialPoint r θ 0)‖ ^ p) :=
    (((differentiableOn_hInfty_proj a).continuousOn.comp_continuous
      (continuous_polydiscRadialPoint r) (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const
      fun _ ↦ Or.inr hp.le
  calc ∫ θ, ‖bcfZeroExtend a.1 (polydiscRadialPoint r θ 0)‖ ^ p ∂(polydiscTorusMeasure 1)
      ≤ ∫ _ : Fin 1 → AddCircle (1 : ℝ), ‖a‖ ^ p ∂(polydiscTorusMeasure 1) :=
        MeasureTheory.integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun θ ↦
          Real.rpow_le_rpow (norm_nonneg _) (Complex.norm_bcfZeroExtend_le_norm a _) hp.le
    _ = ‖a‖ ^ p := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- The canonical $\mathbb{C}$-linear embedding
$H^\infty(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$ for $0 < p < \infty$. -/
noncomputable def hInftyToPolydiscHardy (p : ℝ) [Fact (0 < p)] :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] PolydiscHardy p 1 where
  toFun a := PolydiscHardy.mkOfDifferentiableOn
    (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0))
    (differentiableOn_hInfty_proj a) (satisfiesPolydiscHardyBound_hInfty_proj p a)
  map_add' a b := PolydiscHardy.ext fun z hz ↦ by
    simp only [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz, PolydiscHardy.add_apply]
    exact Complex.bcfZeroExtend_add_of_mem a b (mem_ball_of_mem_unitPolydisc hz)
  map_smul' c a := PolydiscHardy.ext fun z hz ↦ by
    simp only [RingHom.id_apply, PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      PolydiscHardy.smul_apply]
    exact Complex.bcfZeroExtend_smul_of_mem c a (mem_ball_of_mem_unitPolydisc hz)

@[simp, grind =]
theorem hInftyToPolydiscHardy_apply_of_mem (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    hInftyToPolydiscHardy p a z =
      a.1 ⟨z 0, mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)⟩ := by
  change PolydiscHardy.mkOfDifferentiableOn _ _ _ z = _
  rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz,
    Complex.bcfZeroExtend_of_mem a.1 (mem_ball_of_mem_unitPolydisc hz)]

theorem hInftyToPolydiscHardy_one_apply (p : ℝ) [Fact (0 < p)] {z : Fin 1 → ℂ}
    (hz : z ∈ unitPolydisc 1) : hInftyToPolydiscHardy p 1 z = 1 := by
  rw [hInftyToPolydiscHardy_apply_of_mem p 1 hz]; rfl

theorem hInftyToPolydiscHardy_mul_apply (p : ℝ) [Fact (0 < p)]
    (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : Fin 1 → ℂ) :
    hInftyToPolydiscHardy p (a * b) z =
      hInftyToPolydiscHardy p a z * hInftyToPolydiscHardy p b z := by
  by_cases hz : z ∈ unitPolydisc 1
  · rw [hInftyToPolydiscHardy_apply_of_mem p (a * b) hz,
      hInftyToPolydiscHardy_apply_of_mem p a hz,
      hInftyToPolydiscHardy_apply_of_mem p b hz]; rfl
  · rw [PolydiscHardy.eq_zero_of_notMem _ hz, PolydiscHardy.eq_zero_of_notMem _ hz,
      PolydiscHardy.eq_zero_of_notMem _ hz, mul_zero]

private lemma differentiableOn_hInfty_mul_polydisc {p : ℝ}
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) :
    DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0) * f z) (unitPolydisc 1) :=
  (differentiableOn_hInfty_proj a).mul f.differentiableOn

private lemma satisfiesPolydiscHardyBound_hInfty_mul_polydisc (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) :
    SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0) * f z) := by
  have hp : 0 < p := Fact.out
  obtain ⟨M, hM⟩ := (satisfiesPolydiscHardyBound_iff p 1 f).mp f.hardyBound
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨‖a‖ ^ p * M, fun r hr ↦ ?_⟩
  rw [polydiscRadialMean_def]
  have hint_f : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖f (polydiscRadialPoint r θ)‖ ^ p) (polydiscTorusMeasure 1) :=
    (((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_af : Integrable (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖bcfZeroExtend a.1 (polydiscRadialPoint r θ 0) * f (polydiscRadialPoint r θ)‖ ^ p)
      (polydiscTorusMeasure 1) :=
    ((((differentiableOn_hInfty_mul_polydisc a f).continuousOn.comp_continuous
      (continuous_polydiscRadialPoint r) (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const
      fun _ ↦ Or.inr hp.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ θ, ‖bcfZeroExtend a.1 (polydiscRadialPoint r θ 0) * f (polydiscRadialPoint r θ)‖ ^ p
        ∂(polydiscTorusMeasure 1)
      ≤ ∫ θ, ‖a‖ ^ p * ‖f (polydiscRadialPoint r θ)‖ ^ p ∂(polydiscTorusMeasure 1) :=
        MeasureTheory.integral_mono hint_af (hint_f.const_mul _) fun θ ↦ by
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (Complex.norm_bcfZeroExtend_le_norm a _) hp.le)
            (Real.rpow_nonneg (norm_nonneg _) p)
    _ = ‖a‖ ^ p * polydiscRadialMean p f r := by
        rw [MeasureTheory.integral_const_mul, polydiscRadialMean_def]
    _ ≤ ‖a‖ ^ p * M := mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (norm_nonneg _) p)

/-- Pointwise multiplier action of $H^\infty(\mathbb{D})$ on $H^p(\mathbb{D})$ ($0 < p < \infty$),
sending `(a, f)` to $z \mapsto a(z_0) f(z)$. -/
noncomputable def hInftyMulPolydiscHardy (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) : PolydiscHardy p 1 :=
  PolydiscHardy.mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ bcfZeroExtend a.1 (z 0) * f z)
    (differentiableOn_hInfty_mul_polydisc a f)
    (satisfiesPolydiscHardyBound_hInfty_mul_polydisc p a f)

@[simp, grind =]
theorem hInftyMulPolydiscHardy_apply_of_mem (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) {z : Fin 1 → ℂ}
    (hz : z ∈ unitPolydisc 1) :
    hInftyMulPolydiscHardy p a f z =
      a.1 ⟨z 0, mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)⟩ * f z := by
  change PolydiscHardy.mkOfDifferentiableOn _ _ _ z = _
  rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz,
    Complex.bcfZeroExtend_of_mem a.1 (mem_ball_of_mem_unitPolydisc hz)]

@[simp]
theorem hInftyMulPolydiscHardy_one_mul (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) :
    hInftyMulPolydiscHardy p 1 f = f :=
  PolydiscHardy.ext fun z hz ↦ by
    rw [hInftyMulPolydiscHardy_apply_of_mem p 1 f hz]; exact one_mul (f z)

theorem hInftyMulPolydiscHardy_mul_assoc (p : ℝ) [Fact (0 < p)]
    (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) :
    hInftyMulPolydiscHardy p (a * b) f =
      hInftyMulPolydiscHardy p a (hInftyMulPolydiscHardy p b f) :=
  PolydiscHardy.ext fun z hz ↦ by
    rw [hInftyMulPolydiscHardy_apply_of_mem p (a * b) f hz,
      hInftyMulPolydiscHardy_apply_of_mem p a _ hz, hInftyMulPolydiscHardy_apply_of_mem p b f hz]
    exact mul_assoc _ _ _

theorem hInftyMulPolydiscHardy_mul_add (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f g : PolydiscHardy p 1) :
    hInftyMulPolydiscHardy p a (f + g) =
      hInftyMulPolydiscHardy p a f + hInftyMulPolydiscHardy p a g :=
  PolydiscHardy.ext fun z hz ↦ by
    rw [hInftyMulPolydiscHardy_apply_of_mem p a (f + g) hz, PolydiscHardy.add_apply,
      PolydiscHardy.add_apply, hInftyMulPolydiscHardy_apply_of_mem p a f hz,
      hInftyMulPolydiscHardy_apply_of_mem p a g hz, mul_add]

theorem hInftyMulPolydiscHardy_smul_mul (p : ℝ) [Fact (0 < p)] (c : ℂ)
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) :
    hInftyMulPolydiscHardy p (c • a) f = c • hInftyMulPolydiscHardy p a f :=
  PolydiscHardy.ext fun z hz ↦ by
    rw [hInftyMulPolydiscHardy_apply_of_mem p (c • a) f hz, PolydiscHardy.smul_apply,
      hInftyMulPolydiscHardy_apply_of_mem p a f hz]
    exact mul_assoc _ _ _

theorem hInftyMulPolydiscHardy_hInftyToPolydiscHardy (p : ℝ) [Fact (0 < p)]
    (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyMulPolydiscHardy p a (hInftyToPolydiscHardy p b) = hInftyToPolydiscHardy p (a * b) :=
  PolydiscHardy.ext fun z hz ↦ by
    rw [hInftyMulPolydiscHardy_apply_of_mem p a _ hz, hInftyToPolydiscHardy_apply_of_mem p b hz,
      hInftyToPolydiscHardy_apply_of_mem p (a * b) hz]; rfl

/-! ### 3. Outer Closure Properties on $H^\infty(\mathbb{D})$ and $H^p(\mathbb{D})$ -/

/-- Every non-zero constant is an outer element of $H^\infty(\mathbb{D})$. -/
theorem isOuterElement_const_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) :=
  Complex.isOuterElement_algebraMap hc

/-- Non-zero complex scalar multiples of outer elements in $H^\infty(\mathbb{D})$ are outer. -/
theorem isOuterElement_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0)
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha : IsOuterElement a) : IsOuterElement (c • a) := by
  rcases ha with ⟨ha_ne, ha_rad, ha_bd_ne, ha_int, ha_jensen⟩
  have hbd_eq : ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue (c • a) t = c * radialBoundaryValue a t := by
    filter_upwards [ha_rad] with t ⟨_, hL⟩
    rw [(hL.smul c).radialBoundaryValue_eq, hL.radialBoundaryValue_eq]
  have hlog_ae : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue (c • a) t‖) =ᵐ[volume]
      fun t : UnitAddCircle ↦ Real.log ‖c‖ + Real.log ‖radialBoundaryValue a t‖ := by
    filter_upwards [hbd_eq, ha_bd_ne] with t ht hne
    rw [ht, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hne)]
  refine ⟨fun z ↦ mul_ne_zero hc (ha_ne z), ha_rad.mono fun _ ⟨L, hL⟩ ↦ ⟨c * L, hL.smul c⟩,
    by filter_upwards [hbd_eq, ha_bd_ne] with t ht hne; rw [ht]; exact mul_ne_zero hc hne,
    ((integrable_const (Real.log ‖c‖)).add ha_int).congr hlog_ae.symm, ?_⟩
  rw [integral_congr_ae hlog_ae, integral_add (integrable_const _) ha_int, integral_const,
    MeasureTheory.probReal_univ, one_smul, ← ha_jensen]
  change Real.log ‖c * a.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = _
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr (ha_ne _))]

/-- For every unimodular complex scalar $\zeta$ ($|\zeta| = 1$), the linear factor
$z - \zeta$ is an outer element of $H^\infty(\mathbb{D})$. -/
theorem isOuterElement_coord_sub_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsOuterElement (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ζ) := by
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ζ
  have hv_ne : ∀ z : ball (0 : ℂ) 1, v.1 z ≠ 0 := fun z h0 ↦ by
    have hz_eq : z.1 - ζ = 0 := by
      simpa [v, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one] using h0
    have hlt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    rw [sub_eq_zero.mp hz_eq, hζ] at hlt; exact lt_irrefl _ hlt
  have hrad : ∀ t : UnitAddCircle,
      HasRadialBoundaryLimitAt v t ((AddCircle.toCircle t : ℂ) - ζ) := fun t ↦ by
    have hv_eq : v = Complex.hInftyCoord +
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (-ζ) := by
      simp [v, hInftyCoord_def, sub_eq_add_neg]
    rw [hv_eq, sub_eq_add_neg]
    exact (Complex.hasRadialBoundaryLimitAt_hInftyCoord t).add
      (Complex.hasRadialBoundaryLimitAt_algebraMap (-ζ) t)
  have hrad_val : ∀ t : UnitAddCircle, radialBoundaryValue v t = (AddCircle.toCircle t : ℂ) - ζ :=
    fun t ↦ (hrad t).radialBoundaryValue_eq
  have hbd_ne : ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0 := by
    rw [ae_iff]
    set S : Set UnitAddCircle := {t : UnitAddCircle | ¬ radialBoundaryValue v t ≠ 0}
    rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
    · rw [hS, measure_empty]
    · have hS_eq : S = {t₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨ht₀, fun t ht ↦ by
        simp only [S, Set.mem_ofPred_eq, not_not, hrad_val, sub_eq_zero] at ht ht₀
        exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (ht.trans ht₀.symm))⟩
      rw [hS_eq, ← Metric.closedBall_zero]
      simp
  have hcm : ∀ x : ℝ, (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
      circleMap 0 1 (2 * Real.pi * x) := fun x ↦ by
    simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.log ‖circleMap 0 1 (2 * Real.pi * x) - ζ‖) volume 0 1 := by
    simpa [div_self Real.two_pi_pos.ne'] using
      (circleIntegrable_log_norm_sub_const (c := 0) (a := ζ) 1).comp_mul_left (c := 2 * Real.pi)
  have hmeas_log : Measurable (fun t : UnitAddCircle ↦
      Real.log ‖(AddCircle.toCircle t : ℂ) - ζ‖) :=
    Real.measurable_log.comp (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
      continuous_const).norm.measurable)
  have hint_u : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖(AddCircle.toCircle t : ℂ) - ζ‖) volume := by
    rw [← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure hmeas_log.aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    simpa only [IntegrableOn, Function.comp_def, zero_add, hcm] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  have hfun_eq : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) =
      fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - ζ‖ :=
    funext fun t ↦ by rw [hrad_val]
  refine ⟨hv_ne, Eventually.of_forall fun t ↦ ⟨_, hrad t⟩, hbd_ne, hfun_eq ▸ hint_u, ?_⟩
  rw [hfun_eq, ← UnitAddCircle.intervalIntegral_preimage 0
    (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - ζ‖), zero_add]
  simp_rw [hcm]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ‖)
      Real.two_pi_pos.ne', mul_zero, mul_one,
    show (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap 0 1 θ - ζ‖ =
      Real.circleAverage (fun z : ℂ ↦ Real.log ‖z - ζ‖) 0 1 by rw [Real.circleAverage_def],
    circleAverage_log_norm_sub_const₁ hζ]
  have hv0 : v.1 ⟨0, mem_ball_self zero_lt_one⟩ = -ζ := by
    simp [v, Algebra.algebraMap_eq_smul_one]
  rw [hv0, norm_neg, hζ, Real.log_one]

private lemma radialLimit_hInftyToPolydiscHardy_ae (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    radialLimit (ofPolydisc (hInftyToPolydiscHardy p a)) =ᵐ[unitCircleMeasure]
      radialBoundaryValue a := by
  rw [← volume_unitAddCircle_eq]
  filter_upwards [Complex.fatouRadialLimitProperty a] with θ ⟨_, hL⟩
  refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto
    ((tendsto_radial_of_hasRadialBoundaryLimitAt hL).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz := mul_circleChar_mem_ball hr0.le hr1 θ
  rw [Complex.bcfZeroExtend_of_mem a.1 hz, Complex.DiskHardySpace.ofPolydisc_apply,
    hInftyToPolydiscHardy_apply_of_mem p a (const_mem_unitPolydisc_of_mem_ball hz)]

private lemma radialLimit_hInftyMulPolydiscHardy_ae (p : ℝ) [Fact (0 < p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : PolydiscHardy p 1) :
    radialLimit (ofPolydisc (hInftyMulPolydiscHardy p a f)) =ᵐ[unitCircleMeasure]
      fun θ ↦ radialBoundaryValue a θ * radialLimit (ofPolydisc f) θ := by
  have ha_rad : ∀ᵐ θ ∂unitCircleMeasure, ∃ L : ℂ, HasRadialBoundaryLimitAt a θ L := by
    rw [← volume_unitAddCircle_eq]; exact Complex.fatouRadialLimitProperty a
  filter_upwards [ha_rad, Complex.DiskHardySpace.ae_tendsto_radialLimit (ofPolydisc f)]
    with θ ⟨_, hL⟩ hf_lim
  refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto
    (((tendsto_radial_of_hasRadialBoundaryLimitAt hL).mul hf_lim).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz := mul_circleChar_mem_ball hr0.le hr1 θ
  rw [Complex.bcfZeroExtend_of_mem a.1 hz, Complex.DiskHardySpace.ofPolydisc_apply,
    Complex.DiskHardySpace.ofPolydisc_apply,
    hInftyMulPolydiscHardy_apply_of_mem p a f (const_mem_unitPolydisc_of_mem_ball hz)]

/-- Every outer element of $H^\infty(\mathbb{D})$ embeds as an outer element of $H^p(\mathbb{D})$
($0 < p < \infty$). -/
theorem isOuterPolydiscHardyOne_of_isOuterElement (p : ℝ) [Fact (0 < p)]
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha : IsOuterElement a) :
    IsOuterPolydiscHardyOne (hInftyToPolydiscHardy p a) := by
  rcases ha with ⟨ha_ne, _, ha_bd_ne, ha_int, ha_jensen⟩
  have hrad := radialLimit_hInftyToPolydiscHardy_ae p a
  rw [← volume_unitAddCircle_eq] at hrad
  rw [isOuterPolydiscHardyOne_iff, isOuterDiskHardy_iff]
  refine ⟨fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · rw [Complex.DiskHardySpace.ofPolydisc_apply,
      hInftyToPolydiscHardy_apply_of_mem p a (const_mem_unitPolydisc_of_mem_ball hz)]
    exact ha_ne ⟨z, hz⟩
  · rw [← volume_unitAddCircle_eq]; filter_upwards [hrad, ha_bd_ne] with θ hθ hne; rwa [hθ]
  · rw [← volume_unitAddCircle_eq]
    exact ha_int.congr (hrad.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  · rw [Complex.DiskHardySpace.ofPolydisc_apply,
      hInftyToPolydiscHardy_apply_of_mem p a (const_mem_unitPolydisc_of_mem_ball
        (mem_ball_self zero_lt_one)), ← volume_unitAddCircle_eq]
    exact ha_jensen.trans <| integral_congr_ae <| hrad.mono fun θ hθ ↦ by
      change Real.log ‖radialBoundaryValue a θ‖ =
        Real.log ‖radialLimit (ofPolydisc (hInftyToPolydiscHardy p a)) θ‖
      rw [hθ]

/-- Every non-zero constant embedded from $H^\infty(\mathbb{D})$ is outer in $H^p(\mathbb{D})$. -/
theorem isOuterPolydiscHardyOne_const_of_ne_zero (p : ℝ) [Fact (0 < p)] {c : ℂ} (hc : c ≠ 0) :
    IsOuterPolydiscHardyOne (hInftyToPolydiscHardy p
      (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c)) :=
  isOuterPolydiscHardyOne_of_isOuterElement p (isOuterElement_const_of_ne_zero hc)

/-- Non-zero complex scalar multiples of outer elements in $H^p(\mathbb{D})$ are outer. -/
theorem isOuterPolydiscHardyOne_smul_of_ne_zero {p : ℝ} [Fact (0 < p)] {c : ℂ} (hc : c ≠ 0)
    {f : PolydiscHardy p 1} (hf : IsOuterPolydiscHardyOne f) :
    IsOuterPolydiscHardyOne (c • f) := by
  rw [isOuterPolydiscHardyOne_iff, isOuterDiskHardy_iff] at hf ⊢
  rcases hf with ⟨hf_ne, hf_bd_ne, hf_int, hf_jensen⟩
  have hrad : radialLimit (ofPolydisc (c • f)) =ᵐ[unitCircleMeasure]
      fun θ ↦ c * radialLimit (ofPolydisc f) θ := by
    filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit (ofPolydisc f)] with θ hlim
    exact Complex.DiskHardySpace.radialLimit_eq_of_tendsto
      (by simpa only [Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.smul_apply] using
        hlim.const_mul c)
  have hlog_ae : (fun θ ↦ Real.log ‖radialLimit (ofPolydisc (c • f)) θ‖) =ᵐ[unitCircleMeasure]
      fun θ ↦ Real.log ‖c‖ + Real.log ‖radialLimit (ofPolydisc f) θ‖ := by
    filter_upwards [hrad, hf_bd_ne] with θ hθ hne
    rw [hθ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hne)]
  refine ⟨fun z hz ↦ by
      rw [Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.smul_apply]
      exact mul_ne_zero hc (hf_ne z hz),
    by filter_upwards [hrad, hf_bd_ne] with θ hθ hne; rw [hθ]; exact mul_ne_zero hc hne,
    ((integrable_const _).add hf_int).congr hlog_ae.symm, ?_⟩
  rw [integral_congr_ae hlog_ae, integral_add (integrable_const _) hf_int, integral_const,
    MeasureTheory.probReal_univ, one_smul, ← hf_jensen, Complex.DiskHardySpace.ofPolydisc_apply,
    PolydiscHardy.smul_apply, ← Complex.DiskHardySpace.ofPolydisc_apply f 0, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hc)
      (norm_ne_zero_iff.mpr (hf_ne 0 (mem_ball_self zero_lt_one)))]

/-- Every unit of $H^\infty(\mathbb{D})$ embeds as an outer element of $H^p(\mathbb{D})$. -/
theorem isOuterPolydiscHardyOne_of_isUnit (p : ℝ) [Fact (0 < p)]
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    IsOuterPolydiscHardyOne (hInftyToPolydiscHardy p u) :=
  isOuterPolydiscHardyOne_of_isOuterElement p (Complex.isOuterElement_of_isUnit hu)

/-- Multiplying an outer element of $H^p(\mathbb{D})$ by an outer element of $H^\infty(\mathbb{D})$
yields an outer element of $H^p(\mathbb{D})$. -/
theorem isOuterPolydiscHardyOne_hInftyMul_of_isOuterElement (p : ℝ) [Fact (0 < p)]
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha : IsOuterElement a)
    {O : PolydiscHardy p 1} (hO : IsOuterPolydiscHardyOne O) :
    IsOuterPolydiscHardyOne (hInftyMulPolydiscHardy p a O) := by
  rcases ha with ⟨ha_ne, _, ha_bd_ne, ha_int, ha_jensen⟩
  rw [isOuterPolydiscHardyOne_iff, isOuterDiskHardy_iff] at hO ⊢
  rcases hO with ⟨hO_ne, hO_bd_ne, hO_int, hO_jensen⟩
  have hrad := radialLimit_hInftyMulPolydiscHardy_ae p a O
  have ha_bd_ne' : ∀ᵐ θ ∂unitCircleMeasure, radialBoundaryValue a θ ≠ 0 := by
    rwa [← volume_unitAddCircle_eq]
  have ha_int' : Integrable (fun θ ↦ Real.log ‖radialBoundaryValue a θ‖) unitCircleMeasure := by
    rwa [← volume_unitAddCircle_eq]
  have hlog_ae : (fun θ ↦ Real.log ‖radialLimit (ofPolydisc (hInftyMulPolydiscHardy p a O)) θ‖)
      =ᵐ[unitCircleMeasure]
      fun θ ↦ Real.log ‖radialBoundaryValue a θ‖ + Real.log ‖radialLimit (ofPolydisc O) θ‖ := by
    filter_upwards [hrad, ha_bd_ne', hO_bd_ne] with θ hθ han hOn
    rw [hθ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr han) (norm_ne_zero_iff.mpr hOn)]
  refine ⟨fun z hz ↦ by
      rw [Complex.DiskHardySpace.ofPolydisc_apply,
        hInftyMulPolydiscHardy_apply_of_mem p a O (const_mem_unitPolydisc_of_mem_ball hz)]
      exact mul_ne_zero (ha_ne ⟨z, hz⟩) (hO_ne z hz),
    by filter_upwards [hrad, ha_bd_ne', hO_bd_ne] with θ hθ han hOn
       rw [hθ]; exact mul_ne_zero han hOn,
    (ha_int'.add hO_int).congr hlog_ae.symm, ?_⟩
  rw [integral_congr_ae hlog_ae, integral_add ha_int' hO_int, ← volume_unitAddCircle_eq,
    ← ha_jensen, volume_unitAddCircle_eq, ← hO_jensen, Complex.DiskHardySpace.ofPolydisc_apply,
    hInftyMulPolydiscHardy_apply_of_mem p a O
      (const_mem_unitPolydisc_of_mem_ball (mem_ball_self zero_lt_one)),
    ← Complex.DiskHardySpace.ofPolydisc_apply O 0, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (ha_ne _))
      (norm_ne_zero_iff.mpr (hO_ne 0 (mem_ball_self zero_lt_one)))]

/-- Multiplying an outer element of $H^p(\mathbb{D})$ by a unit of $H^\infty(\mathbb{D})$ yields
an outer element of $H^p(\mathbb{D})$. -/
theorem isOuterPolydiscHardyOne_hInftyMul_of_isUnit (p : ℝ) [Fact (0 < p)]
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u)
    {O : PolydiscHardy p 1} (hO : IsOuterPolydiscHardyOne O) :
    IsOuterPolydiscHardyOne (hInftyMulPolydiscHardy p u O) :=
  isOuterPolydiscHardyOne_hInftyMul_of_isOuterElement p (Complex.isOuterElement_of_isUnit hu) hO

/-- For every unimodular complex scalar $\zeta$ ($|\zeta| = 1$), the linear factor
$z - \zeta$ is outer in $H^p(\mathbb{D})$ ($0 < p < \infty$). -/
theorem isOuterPolydiscHardyOne_coord_sub_of_norm_eq_one (p : ℝ) [Fact (0 < p)] {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) :
    IsOuterPolydiscHardyOne (hInftyToPolydiscHardy p
      (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ζ)) :=
  isOuterPolydiscHardyOne_of_isOuterElement p (isOuterElement_coord_sub_of_norm_eq_one hζ)

/-! ### 4. Removable Singularity Division and Invertibility in $H^\infty(\mathbb{D})$ -/

/-- Removable singularity division in $H^\infty(\mathbb{D})$: for every $a \in H^\infty(\mathbb{D})$
and $w \in \mathbb{D}$, there exists $b \in H^\infty(\mathbb{D})$ with
$a(z) - a(w) = (z - w) b(z)$. -/
theorem exists_hInfty_sub_const_eq_coord_sub_mul (a : HInftyBanachAlg (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ b : HInftyBanachAlg (ball (0 : ℂ) 1),
      a - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (a.1 ⟨w, hw⟩) =
        (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) w) * b := by
  let g : ℂ → ℂ := dslope (bcfZeroExtend a.1) w
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hw)).mpr a.2
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set δ : ℝ := (1 - ‖w‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcb_sub : closedBall w δ ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hzw : ‖z - w‖ ≤ δ := mem_closedBall_iff_norm.mp hz
    have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa [add_comm] using norm_le_norm_add_norm_sub' z w
    dsimp [δ] at hzw; linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w δ).exists_bound_of_continuousOn
    (hg_diff.continuousOn.mono hcb_sub)
  let M : ℝ := max (max M₁ 0) (2 * ‖a‖ / δ)
  have hg_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M := fun z _ ↦ by
    by_cases hzm : z ∈ closedBall w δ
    · exact (hM₁ z hzm).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
    · have hgt : δ < ‖z - w‖ := by rwa [mem_closedBall_iff_norm, not_le] at hzm
      have hne : z ≠ w := fun h ↦ by rw [h, sub_self, norm_zero] at hgt; linarith
      have hgz : g z = (bcfZeroExtend a.1 z - bcfZeroExtend a.1 w) / (z - w) := by
        simp [g, dslope_of_ne _ hne, slope_def_field]
      rw [hgz, norm_div]
      have hnum : ‖bcfZeroExtend a.1 z - bcfZeroExtend a.1 w‖ ≤ 2 * ‖a‖ :=
        (norm_sub_le _ _).trans (by
          linarith [Complex.norm_bcfZeroExtend_le_norm a z, Complex.norm_bcfZeroExtend_le_norm a w])
      exact (div_le_div₀ (by positivity) hnum hδ hgt.le).trans (le_max_right _ _)
  have hg_hol : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨hg_diff, M, le_trans (le_max_right M₁ 0) (le_max_left _ _), hg_bdd⟩
  refine ⟨Complex.toHInftyBanachAlg hg_hol, Subtype.ext ?_⟩
  ext z
  change a.1 z - a.1 ⟨w, hw⟩ = (z.1 - w) * g z.1
  have hmul : (z.1 - w) * g z.1 = bcfZeroExtend a.1 z.1 - bcfZeroExtend a.1 w := by
    simpa [g, smul_eq_mul] using sub_smul_dslope (bcfZeroExtend a.1) w z.1
  rw [hmul, Complex.bcfZeroExtend_of_mem a.1 z.2, Complex.bcfZeroExtend_of_mem a.1 hw]

/-- If $I \in H^\infty(\mathbb{D})$ has $\|I\| \le 1$, then $I + 2$ is invertible in
$H^\infty(\mathbb{D})$. -/
theorem isUnit_add_two_of_norm_le_one {I : HInftyBanachAlg (ball (0 : ℂ) 1)} (hI : ‖I‖ ≤ 1) :
    IsUnit (I + algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) 2) := by
  refine (Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound _).mpr
    ⟨1, zero_lt_one, fun z ↦ ?_⟩
  have hIz : ‖I.1 z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm I.1 z).trans hI
  have hval : (I + algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) 2).1 z = I.1 z + 2 := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hval]
  have htri : (2 : ℝ) ≤ ‖I.1 z + 2‖ + ‖I.1 z‖ := by
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
      _ = ‖(I.1 z + 2) - I.1 z‖ := by congr 1; ring
      _ ≤ ‖I.1 z + 2‖ + ‖I.1 z‖ := norm_sub_le _ _
  linarith

/-! ### 5. Bounded Outer Multiplier and Inner–Outer Factorization in $H^p(\mathbb{D})$ -/

private lemma max_zero_log_le_rpow {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    max 0 (Real.log x) ≤ (1 / p) * x ^ p := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hlog : Real.log x ≤ 0 := by
      rcases eq_or_lt_of_le hx with rfl | _
      · simp
      · exact Real.log_nonpos hx hx1
    rw [max_eq_left hlog]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hx p)
  · have hxpos : 0 < x := lt_trans zero_lt_one hx1
    rw [max_eq_right (Real.log_nonneg hx1.le), one_div, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos p)
    rw [Real.log_rpow hxpos] at h2; linarith

private lemma exp_neg_max_zero_log_mul_le_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-max 0 (Real.log x)) * x ≤ 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hlog : Real.log x ≤ 0 := by
      rcases eq_or_lt_of_le hx with rfl | _
      · simp
      · exact Real.log_nonpos hx hx1
    rw [max_eq_left hlog, neg_zero, Real.exp_zero, one_mul]; exact hx1
  · have hxpos : 0 < x := lt_trans zero_lt_one hx1
    rw [max_eq_right (Real.log_nonneg hx1.le), Real.exp_neg, Real.exp_log hxpos,
      inv_mul_cancel₀ hxpos.ne']

private lemma rpow_le_eps_add_rpow {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) : t ^ q ≤ ε + ε ^ (1 - p / q) * t ^ p := by
  rcases le_or_gt (t ^ q) ε with hle | hgt
  · linarith [mul_nonneg (Real.rpow_nonneg hε.le (1 - p / q)) (Real.rpow_nonneg ht p)]
  · have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · exfalso; rw [Real.zero_rpow hq.ne'] at hgt; linarith
      · exact hpos
    have hpow1 : 1 ≤ (t ^ q / ε) ^ (p / q - 1) :=
      Real.one_le_rpow ((one_le_div hε).mpr hgt.le) (sub_nonneg.mpr ((one_le_div hq).mpr hqp))
    have hmul : t ^ q ≤ t ^ q * (t ^ q / ε) ^ (p / q - 1) := by
      simpa using mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg ht q)
    have hident : t ^ q * (t ^ q / ε) ^ (p / q - 1) = ε ^ (1 - p / q) * t ^ p := by
      rw [Real.div_rpow (Real.rpow_nonneg ht q) hε.le, ← Real.rpow_mul ht, mul_div_assoc',
        ← Real.rpow_add ht_pos, show q + q * (p / q - 1) = p by field_simp [hq.ne']; ring,
        div_eq_mul_inv, ← Real.rpow_neg hε.le, show -(p / q - 1) = 1 - p / q by ring, mul_comm]
    linarith

private lemma norm_le_one_of_ae_radialLimit_le_one {p : ℝ} [Fact (0 < p)]
    (hd : Complex.DiskHardySpace p)
    (hbd : ∀ᵐ ψ ∂unitCircleMeasure, ‖radialLimit hd ψ‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖hd z‖ ≤ 1 := by
  have hp : 0 < p := Fact.out
  obtain ⟨r₀, φ, hr₀0, hr₀1, rfl⟩ := exists_polar_ball hz
  set q : ℝ := min p 1
  have hq : 0 < q := lt_min hp zero_lt_one
  have hq1 : q ≤ 1 := min_le_right p 1
  have hqp : q ≤ p := min_le_left p 1
  set r₁ : ℝ := (r₀ + 1) / 2
  have hr₀_lt_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  set C_K : ℝ := (1 + r₁) / (1 - r₁)
  have hCK_pos : 0 < C_K := div_pos (by linarith) (by linarith)
  have hpow_le : ‖hd ((r₀ : ℂ) * circleChar φ)‖ ^ q ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (2 * C_K)
    have hδ : 0 < δ := by positivity
    set s₀ : ℝ := max r₁ (r₀ / r₁)
    have hs₀_lt1 : s₀ < 1 := max_lt hr₁_lt1 ((div_lt_one hr₁_pos).mpr hr₀_lt_r₁)
    have hstep : ∀ s : ℝ, s₀ < s → s < 1 →
        ‖hd ((r₀ : ℂ) * circleChar φ)‖ ^ q ≤ 1 + C_K * δ + C_K * δ ^ (1 - p / q) *
            ∫ ψ, ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p ∂unitCircleMeasure := by
      intro s hs_gt hs_lt1
      have hs_pos : 0 < s := lt_trans (lt_of_lt_of_le hr₁_pos (le_max_left _ _)) hs_gt
      have hr₀_le_s : r₀ / s ≤ r₁ := by
        rw [div_le_iff₀ hs_pos]
        linarith [(div_lt_iff₀ hr₁_pos).mp (lt_of_le_of_lt (le_max_right _ _) hs_gt)]
      have hr₀s0 : 0 ≤ r₀ / s := div_nonneg hr₀0 hs_pos.le
      have hr₀s1 : r₀ / s < 1 := lt_of_le_of_lt hr₀_le_s hr₁_lt1
      let Fs : ℂ → ℂ := fun w ↦ hd ((s : ℂ) * w)
      have hFs_diff : DifferentiableOn ℂ Fs (ball (0 : ℂ) s⁻¹) :=
        hd.differentiableOn.comp (differentiableOn_const (s : ℂ) |>.mul differentiableOn_id)
          fun w hw ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs_pos.le]
            calc s * ‖w‖ < s * s⁻¹ := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hs_pos
              _ = 1 := mul_inv_cancel₀ hs_pos.ne'
      have hpois := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
        ((one_lt_inv₀ hs_pos).mpr hs_lt1) hFs_diff hq hr₀s0 hr₀s1 φ
      have hval_eq : Fs (((r₀ / s : ℝ) : ℂ) * circleChar φ) = hd ((r₀ : ℂ) * circleChar φ) := by
        dsimp only [Fs]; rw [← mul_assoc]; congr 2; push_cast
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
      rw [hval_eq] at hpois
      have hP_le : ∀ ψ, PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) ≤ C_K := fun ψ ↦
        (PolydiscHardyCore.poissonKernel_le hr₀s0 hr₀s1 _).trans
          (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
      have hcont_hs : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ hd ((s : ℂ) * circleChar ψ)) :=
        hd.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
          (fun ψ ↦ mul_circleChar_mem_ball hs_pos.le hs_lt1 ψ)
      have hP_cont := continuous_poissonKernel_sub hr₀s0 hr₀s1 φ
      have hint_lhs : Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) *
            ‖Fs (circleChar ψ)‖ ^ q) unitCircleMeasure :=
        (hP_cont.mul (hcont_hs.norm.rpow_const fun _ ↦ Or.inr hq.le))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_P : Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ))
          unitCircleMeasure :=
        hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_diff_p : Integrable (fun ψ ↦
          ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p) unitCircleMeasure := by
        obtain ⟨Ms, hMs⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_hs.continuousOn
        have hmem_s : MemLp (fun ψ ↦ hd ((s : ℂ) * circleChar ψ)) (ENNReal.ofReal p)
            unitCircleMeasure :=
          MemLp.of_bound hcont_hs.aestronglyMeasurable Ms
            (Eventually.of_forall fun ψ ↦ hMs ψ (mem_univ ψ))
        have hfin := (hmem_s.sub (Complex.DiskHardySpace.memLp_radialLimit hd)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
        simpa [ENNReal.toReal_ofReal hp.le] using hfin
      have hint_P_c : Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) +
          C_K * δ) unitCircleMeasure := hint_P.add (integrable_const _)
      have hae_le : (fun ψ ↦ PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) *
            ‖Fs (circleChar ψ)‖ ^ q) ≤ᵐ[unitCircleMeasure]
          fun ψ ↦ (PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) + C_K * δ) +
            C_K * δ ^ (1 - p / q) * ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p := by
        filter_upwards [hbd] with ψ hψ
        have hP_nn := PolydiscHardyCore.poissonKernel_nonneg hr₀s0 hr₀s1 (φ - ψ)
        have htri : ‖Fs (circleChar ψ)‖ ≤
            ‖radialLimit hd ψ‖ + ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ := by
          simpa [Fs, add_comm] using
            norm_le_norm_add_norm_sub' (hd ((s : ℂ) * circleChar ψ)) (radialLimit hd ψ)
        have h1q : ‖radialLimit hd ψ‖ ^ q ≤ 1 := by
          simpa [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hψ hq.le
        have htri_q : ‖Fs (circleChar ψ)‖ ^ q ≤
            1 + ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ q := by
          have h1 := (Real.rpow_le_rpow (norm_nonneg _) htri hq.le).trans
            (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq1)
          linarith
        have hstep_q := rpow_le_eps_add_rpow hq hqp
          (norm_nonneg (hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ)) hδ
        have hmul1 := mul_le_mul_of_nonneg_left htri_q hP_nn
        have hmul2 := mul_le_mul_of_nonneg_right (hP_le ψ)
          (Real.rpow_nonneg (norm_nonneg (hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ)) q)
        nlinarith [hCK_pos]
      calc ‖hd ((r₀ : ℂ) * circleChar φ)‖ ^ q
          ≤ ∫ ψ, PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) *
              ‖Fs (circleChar ψ)‖ ^ q ∂unitCircleMeasure := hpois
        _ ≤ ∫ ψ, ((PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) + C_K * δ) +
              C_K * δ ^ (1 - p / q) * ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p)
              ∂unitCircleMeasure :=
            MeasureTheory.integral_mono_ae hint_lhs (hint_P_c.add (hint_diff_p.const_mul _)) hae_le
        _ = (∫ ψ, (PolydiscHardyCore.poissonKernel (r₀ / s) (φ - ψ) + C_K * δ)
              ∂unitCircleMeasure) + C_K * δ ^ (1 - p / q) *
                ∫ ψ, ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p ∂unitCircleMeasure := by
            rw [MeasureTheory.integral_add hint_P_c (hint_diff_p.const_mul _),
              MeasureTheory.integral_const_mul]
        _ = 1 + C_K * δ + C_K * δ ^ (1 - p / q) *
              ∫ ψ, ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p ∂unitCircleMeasure := by
            rw [MeasureTheory.integral_add hint_P (integrable_const _),
              PolydiscHardyCore.integral_poissonKernel_sub hr₀s0 hr₀s1 φ,
              MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have htend : Tendsto (fun s : ℝ ↦ 1 + C_K * δ + C_K * δ ^ (1 - p / q) *
          ∫ ψ, ‖hd ((s : ℂ) * circleChar ψ) - radialLimit hd ψ‖ ^ p ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 + C_K * δ)) := by
      have h0 := (Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow hd).const_mul
        (C_K * δ ^ (1 - p / q))
      simpa [mul_zero, add_zero] using tendsto_const_nhds.add h0
    have hle_lim : ‖hd ((r₀ : ℂ) * circleChar φ)‖ ^ q ≤ 1 + C_K * δ :=
      ge_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsLT hs₀_lt1] with s ⟨hs0, hs1⟩; exact hstep s hs0 hs1)
    have hCKδ : C_K * δ = ε / 2 := by dsimp only [δ]; field_simp [hCK_pos.ne']
    linarith
  by_contra hgt; push Not at hgt
  have : (1 : ℝ) < ‖hd ((r₀ : ℂ) * circleChar φ)‖ ^ q := by
    simpa [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hgt hq
  linarith

/-- For every $f \in H^p(\mathbb{D})$ ($0 < p < \infty$), there exist an outer function
$O_2 \in H^\infty(\mathbb{D})$ and $g \in H^\infty(\mathbb{D})$ such that $O_2 f = g$. -/
theorem exists_hInfty_outer_mul_eq_hInfty (p : ℝ) [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ∃ O₂ g : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsOuterElement O₂ ∧ hInftyMulPolydiscHardy p O₂ f = hInftyToPolydiscHardy p g := by
  have hp : 0 < p := Fact.out
  let fd : Complex.DiskHardySpace p := ofPolydisc f
  let u : UnitAddCircle → ℝ := fun θ ↦ -max 0 (Real.log ‖radialLimit fd θ‖)
  have hu_le : ∀ θ : UnitAddCircle, u θ ≤ 0 := fun θ ↦ neg_nonpos.mpr (le_max_left _ _)
  have hu_int : Integrable u volume := by
    rw [volume_unitAddCircle_eq]
    have hmeas_bd := (Complex.DiskHardySpace.memLp_radialLimit fd).aestronglyMeasurable.aemeasurable
    have hmeas_u : AEStronglyMeasurable u unitCircleMeasure :=
      ((aemeasurable_const.max (Real.measurable_log.comp_aemeasurable
        hmeas_bd.norm)).neg).aestronglyMeasurable
    refine ((Complex.DiskHardySpace.integrable_norm_radialLimit_rpow fd).const_mul (1 / p)).mono'
      hmeas_u (Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (hu_le θ)]
    simpa [u] using max_zero_log_le_rpow hp (norm_nonneg (radialLimit fd θ))
  obtain ⟨O₂, _, hO₂_bd, hO₂_outer⟩ :=
    Complex.exists_outer_norm_le_and_ae_radialBoundaryValue_eq hu_int (M := 0)
      (Eventually.of_forall hu_le)
  let h : PolydiscHardy p 1 := hInftyMulPolydiscHardy p O₂ f
  let hd : Complex.DiskHardySpace p := ofPolydisc h
  have hhd_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖radialLimit hd θ‖ ≤ 1 := by
    have hO₂_bd' : ∀ᵐ θ ∂unitCircleMeasure, ‖radialBoundaryValue O₂ θ‖ = Real.exp (u θ) := by
      rwa [← volume_unitAddCircle_eq]
    filter_upwards [radialLimit_hInftyMulPolydiscHardy_ae p O₂ f, hO₂_bd'] with θ hθ hO₂θ
    rw [hθ, norm_mul, hO₂θ]; exact exp_neg_max_zero_log_mul_le_one (norm_nonneg _)
  have hhol : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) hd :=
    Complex.isBoundedHolomorphicOn_iff.mpr ⟨hd.differentiableOn, 1, zero_le_one,
      fun z hz ↦ norm_le_one_of_ae_radialLimit_le_one hd hhd_bd hz⟩
  refine ⟨O₂, Complex.toHInftyBanachAlg hhol, hO₂_outer, PolydiscHardy.ext fun z hz ↦ ?_⟩
  rw [hInftyToPolydiscHardy_apply_of_mem p _ hz, Complex.coe_toHInftyBanachAlg_apply hhol]
  change h z = hd (z 0)
  rw [Complex.DiskHardySpace.ofPolydisc_apply]
  congr 1; ext i; fin_cases i; rfl

private lemma norm_rpow_le_poissonIntegral_hInfty (v : HInftyBanachAlg (ball (0 : ℂ) 1))
    {q : ℝ} (hq : 0 < q) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ ^ q ≤
      ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialBoundaryValue v ψ‖ ^ q
        ∂unitCircleMeasure := by
  set r₁ : ℝ := (r + 1) / 2
  have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  let s : ℕ → ℝ := fun n ↦ 1 - ((1 - r) / 2) / ((n : ℝ) + 1)
  have hs_ge : ∀ n : ℕ, r₁ ≤ s n := fun n ↦ by
    have hle : ((1 - r) / 2) / ((n : ℝ) + 1) ≤ (1 - r) / 2 :=
      div_le_self (by linarith) (by linarith)
    dsimp [s, r₁]; linarith
  have hs_lt1 : ∀ n : ℕ, s n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ lt_of_lt_of_le hr₁_pos (hs_ge n)
  have hs_tend : Tendsto s atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [s, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((1 - r) / 2)))
      (Eventually.of_forall hs_lt1)
  have hr_s_le : ∀ n : ℕ, r / s n ≤ r₁ := fun n ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | _
    · simpa using hr₁_nn
    · refine (div_le_div_of_nonneg_left hr0 hr₁_pos (hs_ge n)).trans ?_
      rw [div_le_iff₀ hr₁_pos]; dsimp [r₁]; nlinarith
  have hstep : ∀ n : ℕ, ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ ^ q ≤
      ∫ ψ, PolydiscHardyCore.poissonKernel (r / s n) (φ - ψ) *
        ‖bcfZeroExtend v.1 ((s n : ℂ) * circleChar ψ)‖ ^ q ∂unitCircleMeasure := fun n ↦ by
    let Fs : ℂ → ℂ := fun w ↦ bcfZeroExtend v.1 ((s n : ℂ) * w)
    have hFs_diff : DifferentiableOn ℂ Fs (ball (0 : ℂ) (s n)⁻¹) :=
      v.2.comp (differentiableOn_const (s n : ℂ) |>.mul differentiableOn_id) fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hs_pos n).le]
        calc s n * ‖w‖ < s n * (s n)⁻¹ :=
              mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (hs_pos n)
          _ = 1 := mul_inv_cancel₀ (hs_pos n).ne'
    have hpois := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      ((one_lt_inv₀ (hs_pos n)).mpr (hs_lt1 n)) hFs_diff hq
      (div_nonneg hr0 (hs_pos n).le) ((hr_s_le n).trans_lt hr₁_lt1) φ
    have hval : Fs (((r / s n : ℝ) : ℂ) * circleChar φ) =
        bcfZeroExtend v.1 ((r : ℂ) * circleChar φ) := by
      dsimp only [Fs]; rw [← mul_assoc]; congr 2; push_cast
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hs_pos n).ne')
    rwa [hval] at hpois
  set C_K : ℝ := (1 + r₁) / (1 - r₁)
  have hCK_nn : 0 ≤ C_K := div_nonneg (by linarith) (by linarith)
  have hdct : Tendsto (fun n : ℕ ↦ ∫ ψ, PolydiscHardyCore.poissonKernel (r / s n) (φ - ψ) *
        ‖bcfZeroExtend v.1 ((s n : ℂ) * circleChar ψ)‖ ^ q ∂unitCircleMeasure) atTop
      (𝓝 (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        ‖radialBoundaryValue v ψ‖ ^ q ∂unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_K * ‖v‖ ^ q) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ψ ↦ ?_) ?_
    · exact ((continuous_poissonKernel_sub (div_nonneg hr0 (hs_pos n).le)
          ((hr_s_le n).trans_lt hr₁_lt1) φ).mul
          (((v.2.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
            (fun ψ ↦ mul_circleChar_mem_ball (hs_pos n).le (hs_lt1 n) ψ)).norm).rpow_const
            fun _ ↦ Or.inr hq.le)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (PolydiscHardyCore.poissonKernel_nonneg (div_nonneg hr0 (hs_pos n).le)
          ((hr_s_le n).trans_lt hr₁_lt1) _) (Real.rpow_nonneg (norm_nonneg _) q))]
      have hP_le : PolydiscHardyCore.poissonKernel (r / s n) (φ - ψ) ≤ C_K :=
        (PolydiscHardyCore.poissonKernel_le (div_nonneg hr0 (hs_pos n).le)
          ((hr_s_le n).trans_lt hr₁_lt1) _).trans
          (div_le_div₀ (by linarith) (by linarith [hr_s_le n]) (by linarith)
            (by linarith [hr_s_le n]))
      exact mul_le_mul hP_le
        (Real.rpow_le_rpow (norm_nonneg _) (Complex.norm_bcfZeroExtend_le_norm v _) hq.le)
        (Real.rpow_nonneg (norm_nonneg _) q) hCK_nn
    · have hfatou : ∀ᵐ ψ ∂unitCircleMeasure, ∃ L : ℂ, HasRadialBoundaryLimitAt v ψ L := by
        rw [← volume_unitAddCircle_eq]; exact Complex.fatouRadialLimitProperty v
      filter_upwards [hfatou] with ψ ⟨_, hL⟩
      have hP_tend : Tendsto (fun n : ℕ ↦ PolydiscHardyCore.poissonKernel (r / s n) (φ - ψ))
          atTop (𝓝 (PolydiscHardyCore.poissonKernel r (φ - ψ))) := by
        simp_rw [PolydiscHardyCore.poissonKernel_def]
        have hrs_tend : Tendsto (fun n : ℕ ↦ r / s n) atTop (𝓝 r) := by
          have h1 := (tendsto_const_nhds (x := r)).div
            (tendsto_nhds_of_tendsto_nhdsWithin hs_tend) one_ne_zero
          rw [div_one] at h1
          exact h1.congr fun _ ↦ rfl
        have hden_ne : ‖(1 : ℂ) - (r : ℂ) * circleChar (φ - ψ)‖ ^ 2 ≠ 0 := by
          refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
          have := congrArg norm h
          rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0, norm_circleChar, mul_one] at this
          linarith
        exact (tendsto_const_nhds.sub (hrs_tend.pow 2)).div
          (((tendsto_const_nhds.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            hrs_tend).mul tendsto_const_nhds)).norm).pow 2) hden_ne
      exact hP_tend.mul ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp
        ((tendsto_radial_of_hasRadialBoundaryLimitAt hL).comp hs_tend).norm)
  exact ge_of_tendsto hdct (Eventually.of_forall hstep)

private lemma log_le_rpow_sub_one_div {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log x ≤ (x ^ q - 1) / q := by
  rw [le_div_iff₀ hq, mul_comm]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx q)
  rwa [Real.log_rpow hx] at h

private lemma rpow_sub_one_div_le_sub_one {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (hq1 : q ≤ 1) :
    (x ^ q - 1) / q ≤ x - 1 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log x))
    (sub_nonneg.mpr hq1) hq.le (by ring : (1 - q) + q = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log hx, mul_one] at hconv
  rw [div_le_iff₀ hq, Real.rpow_def_of_pos hx, mul_comm (Real.log x) q]; linarith

private lemma log_norm_le_poissonIntegral_of_isOuterElement
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    Real.log ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ ≤
      ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        Real.log ‖radialBoundaryValue v ψ‖ ∂unitCircleMeasure := by
  let q : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hq_pos : ∀ n, 0 < q n := fun n ↦ inv_pos.mpr (by positivity)
  have hq_le1 : ∀ n, q n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    simpa [q, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hz_ball := mul_circleChar_mem_ball hr0 hr1 φ
  have hvz_pos : 0 < ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ := by
    rw [Complex.bcfZeroExtend_of_mem v.1 hz_ball]; exact norm_pos_iff.mpr (hv.1 ⟨_, hz_ball⟩)
  have hP_cont := continuous_poissonKernel_sub hr0 hr1 φ
  have hbd_meas : AEStronglyMeasurable (radialBoundaryValue v) unitCircleMeasure := by
    rw [← volume_unitAddCircle_eq]
    exact (Complex.integrable_radialBoundaryValue v).aestronglyMeasurable
  have hstep : ∀ n : ℕ, (‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ ^ q n - 1) / q n ≤
      ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        ((‖radialBoundaryValue v ψ‖ ^ q n - 1) / q n) ∂unitCircleMeasure := fun n ↦ by
    have hpois := norm_rpow_le_poissonIntegral_hInfty v (hq_pos n) hr0 hr1 φ
    have hint_P : Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel r (φ - ψ))
        unitCircleMeasure :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_vq : Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel r (φ - ψ) *
        ‖radialBoundaryValue v ψ‖ ^ q n) unitCircleMeasure :=
      (integrable_const (((1 + r) / (1 - r)) * ‖v‖ ^ q n)).mono'
        (hP_cont.aestronglyMeasurable.mul
          ((Real.continuous_rpow_const (hq_pos n).le).comp_aestronglyMeasurable hbd_meas.norm))
        (Eventually.of_forall fun ψ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)
            (Real.rpow_nonneg (norm_nonneg _) _))]
          exact mul_le_mul (PolydiscHardyCore.poissonKernel_le hr0 hr1 _)
            (Real.rpow_le_rpow (norm_nonneg _) (Complex.norm_radialBoundaryValue_le_norm v ψ)
              (hq_pos n).le)
            (Real.rpow_nonneg (norm_nonneg _) _) (div_nonneg (by linarith) (by linarith)))
    rw [div_le_iff₀ (hq_pos n)]
    calc ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ ^ q n - 1
        ≤ (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
            ‖radialBoundaryValue v ψ‖ ^ q n ∂unitCircleMeasure) - 1 := by linarith
      _ = (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
            ‖radialBoundaryValue v ψ‖ ^ q n ∂unitCircleMeasure) -
            ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) ∂unitCircleMeasure := by
          rw [PolydiscHardyCore.integral_poissonKernel_sub hr0 hr1 φ]
      _ = ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
            (‖radialBoundaryValue v ψ‖ ^ q n - 1) ∂unitCircleMeasure := by
          rw [← MeasureTheory.integral_sub hint_vq hint_P]
          exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
            ((‖radialBoundaryValue v ψ‖ ^ q n - 1) / q n) ∂unitCircleMeasure) * q n := by
          rw [← MeasureTheory.integral_mul_const]
          exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
            field_simp [(hq_pos n).ne'])
  have hderiv_lim : ∀ {x : ℝ}, 0 < x →
      Tendsto (fun n : ℕ ↦ (x ^ q n - 1) / q n) atTop (𝓝 (Real.log x)) := fun {x} hx ↦ by
    have hder : HasDerivAt (fun t : ℝ ↦ x ^ t) (Real.log x) 0 := by
      simpa [Real.rpow_zero] using (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt
    have hq_nhds : Tendsto q atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
        (Eventually.of_forall fun n ↦ (hq_pos n).ne')
    refine ((hasDerivAt_iff_tendsto_slope.mp hder).comp hq_nhds).congr fun n ↦ ?_
    simp [slope_def_field, Real.rpow_zero]
  have hlog_int : Integrable (fun ψ ↦ Real.log ‖radialBoundaryValue v ψ‖) unitCircleMeasure := by
    rw [← volume_unitAddCircle_eq]; exact hv.2.2.2.1
  have hbd_ne : ∀ᵐ ψ ∂unitCircleMeasure, radialBoundaryValue v ψ ≠ 0 := by
    rw [← volume_unitAddCircle_eq]; exact hv.2.2.1
  set C_K : ℝ := (1 + r) / (1 - r)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        ((‖radialBoundaryValue v ψ‖ ^ q n - 1) / q n) ∂unitCircleMeasure) atTop
      (𝓝 (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        Real.log ‖radialBoundaryValue v ψ‖ ∂unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ψ ↦ C_K * (|Real.log ‖radialBoundaryValue v ψ‖| + (‖v‖ + 1)))
      (fun n ↦ hP_cont.aestronglyMeasurable.mul
        ((continuous_id.div_const (q n)).comp_aestronglyMeasurable
          (((Real.continuous_rpow_const (hq_pos n).le).comp_aestronglyMeasurable
            hbd_meas.norm).sub aestronglyMeasurable_const)))
      ((hlog_int.norm.add (integrable_const (‖v‖ + 1))).const_mul C_K) (fun n ↦ ?_)
      (by filter_upwards [hbd_ne] with ψ hψ
          exact tendsto_const_nhds.mul (hderiv_lim (norm_pos_iff.mpr hψ)))
    filter_upwards [hbd_ne] with ψ hψ
    have hxpos : 0 < ‖radialBoundaryValue v ψ‖ := norm_pos_iff.mpr hψ
    have hlo := log_le_rpow_sub_one_div hxpos (hq_pos n)
    have hhi := (rpow_sub_one_div_le_sub_one hxpos (hq_pos n) (hq_le1 n)).trans
      (sub_le_sub_right (Complex.norm_radialBoundaryValue_le_norm v ψ) 1)
    have habs : |(‖radialBoundaryValue v ψ‖ ^ q n - 1) / q n| ≤
        |Real.log ‖radialBoundaryValue v ψ‖| + (‖v‖ + 1) :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖radialBoundaryValue v ψ‖), norm_nonneg v],
        by linarith [abs_nonneg (Real.log ‖radialBoundaryValue v ψ‖)]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 _)]
    exact mul_le_mul (PolydiscHardyCore.poissonKernel_le hr0 hr1 _) habs
      (abs_nonneg _) (div_nonneg (by linarith) (by linarith))
  exact le_of_tendsto_of_tendsto (hderiv_lim hvz_pos) hrhs_tend (Eventually.of_forall hstep)

private lemma log_norm_eq_poissonIntegral_of_isOuterElement
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    Real.log ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ =
      ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) *
        Real.log ‖radialBoundaryValue v ψ‖ ∂unitCircleMeasure := by
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue v t‖
  have hu_int : Integrable u volume := hv.2.2.2.1
  let g : ℂ → ℝ := fun z ↦ u ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hg_toCircle : ∀ t : UnitAddCircle, g (AddCircle.toCircle t : ℂ) = u t := fun t ↦ by
    dsimp only [g]; rw [arg_div_two_pi_toCircle]
  have hg_circleMap : ∀ θ : ℝ, g (circleMap 0 1 θ) = u ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
    fun θ ↦ by
      have hcm : circleMap 0 1 θ =
          (AddCircle.toCircle ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) := by
        rw [toCircle_eq_circleChar, circleChar_coe_real, circleMap_zero, Complex.ofReal_one,
          one_mul]; congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [hcm, hg_toCircle]
  have hg_ci : CircleIntegrable g 0 1 := by
    rw [CircleIntegrable]
    have hmap : Integrable u (Measure.map (QuotientAddGroup.mk : ℝ → UnitAddCircle)
        (volume.restrict (Ioc 0 (0 + 1)))) := by
      rwa [(AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq]
    have hint01 : IntervalIntegrable (fun x : ℝ ↦ u (x : UnitAddCircle)) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
      simpa only [IntegrableOn, Function.comp_def, zero_add] using
        (integrable_map_measure hmap.aestronglyMeasurable
          AddCircle.measurable_mk'.aemeasurable).mp hmap
    simpa only [zero_div, div_inv_eq_mul, zero_mul, one_mul, inv_mul_eq_div, hg_circleMap]
      using hint01.comp_mul_left (c := (2 * Real.pi)⁻¹)
  have hP_eq : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.planarPoissonIntegral g 0 1 w =
      ∫ ψ : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle ψ : ℂ) * u ψ ∂volume :=
    fun w _ ↦ by
      rw [TauCeti.planarPoissonIntegral_def, ← UnitAddCircle.intervalIntegral_preimage 0
        (fun ψ : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle ψ : ℂ) * u ψ), zero_add]
      have hsub : ∀ x : ℝ,
          poissonKernel 0 w (AddCircle.toCircle (x : UnitAddCircle) : ℂ) * u (x : UnitAddCircle) =
            (poissonKernel 0 w • g) (circleMap 0 1 (2 * Real.pi * x)) := fun x ↦ by
        have hcm : (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
            circleMap 0 1 (2 * Real.pi * x) := by
          simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
        change _ = poissonKernel 0 w (circleMap 0 1 (2 * Real.pi * x)) *
            g (circleMap 0 1 (2 * Real.pi * x))
        rw [← hcm, hg_toCircle]
      simp_rw [hsub]
      rw [intervalIntegral.integral_comp_mul_left
          (fun θ ↦ (poissonKernel 0 w • g) (circleMap 0 1 θ)) Real.two_pi_pos.ne',
        mul_zero, mul_one, Real.circleAverage_def, smul_eq_mul]
  have hharm_lhs : InnerProductSpace.HarmonicOnNhd
      (fun w : ℂ ↦ Real.log ‖bcfZeroExtend v.1 w‖) (ball (0 : ℂ) 1) :=
    fun w hw ↦ ((v.2.analyticOnNhd Metric.isOpen_ball) w hw).harmonicAt_log_norm
      (by rw [Complex.bcfZeroExtend_of_mem v.1 hw]; exact hv.1 ⟨w, hw⟩)
  have hharm_rhs : InnerProductSpace.HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1)
      (ball (0 : ℂ) 1) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci).mono fun w hw ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using (mem_ball_zero_iff.mp hw).ne
  have hle_all : ∀ w ∈ ball (0 : ℂ) 1,
      Real.log ‖bcfZeroExtend v.1 w‖ ≤ TauCeti.planarPoissonIntegral g 0 1 w := fun w hw ↦ by
    obtain ⟨rw_, φw, hrw0, hrw1, rfl⟩ := exists_polar_ball hw
    rw [hP_eq _ hw, volume_unitAddCircle_eq]
    exact (log_norm_le_poissonIntegral_of_isOuterElement hv hrw0 hrw1 φw).trans_eq
      (MeasureTheory.integral_congr_ae (Eventually.of_forall fun ψ ↦ by
        dsimp only [u]; rw [toCircle_eq_circleChar, complex_poissonKernel_eq_polydisc hrw0]))
  have heq0 : Real.log ‖bcfZeroExtend v.1 0‖ = TauCeti.planarPoissonIntegral g 0 1 0 := by
    rw [hP_eq 0 (mem_ball_self zero_lt_one), Complex.bcfZeroExtend_of_mem v.1
      (mem_ball_self zero_lt_one), hv.2.2.2.2]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun ψ ↦ by
      dsimp only; simp [poissonKernel_def, Circle.norm_coe, u])
  have heqOn := TauCeti.eqOn_of_harmonicOnNhd_of_le_of_eq_of_isOpen Metric.isOpen_ball
    (mem_ball_self zero_lt_one) (convex_ball (0 : ℂ) 1).isPreconnected
    hharm_lhs hharm_rhs hle_all heq0
  have hz_ball := mul_circleChar_mem_ball hr0 hr1 φ
  rw [show Real.log ‖bcfZeroExtend v.1 ((r : ℂ) * circleChar φ)‖ =
        TauCeti.planarPoissonIntegral g 0 1 ((r : ℂ) * circleChar φ) from heqOn hz_ball,
    hP_eq _ hz_ball, volume_unitAddCircle_eq]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun ψ ↦ by
    dsimp only; rw [toCircle_eq_circleChar, complex_poissonKernel_eq_polydisc hr0])

/-- **Inner–outer factorization in $H^p(\mathbb{D})$ ($0 < p < \infty$)**: every non-zero
$f \in H^p(\mathbb{D})$ factors as $f = I \cdot O$, where $I \in H^\infty(\mathbb{D})$ is inner
with $\|I\| \le 1$ and $O \in H^p(\mathbb{D})$ is outer. -/
theorem exists_inner_outer_polydiscHardyOne (p : ℝ) [Fact (0 < p)] {f : PolydiscHardy p 1}
    (hf : f ≠ 0) :
    ∃ (I : HInftyBanachAlg (ball (0 : ℂ) 1)) (O : PolydiscHardy p 1),
      IsInnerElement I ∧ ‖I‖ ≤ 1 ∧ IsOuterPolydiscHardyOne O ∧
        f = hInftyMulPolydiscHardy p I O := by
  have hp : 0 < p := Fact.out
  obtain ⟨O₂, g, hO₂, hfac⟩ := exists_hInfty_outer_mul_eq_hInfty p f
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf <| PolydiscHardy.ext fun z hz ↦ by
    have h1 := congrArg (fun h : PolydiscHardy p 1 ↦ h z) hfac
    rw [hInftyMulPolydiscHardy_apply_of_mem p O₂ f hz, hg0, map_zero,
      PolydiscHardy.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hO₂.1 _)
  obtain ⟨I, O₁, hI, hO₁, hg_eq⟩ := Complex.exists_inner_outer_mul_eq hg_ne
  let fd : Complex.DiskHardySpace p := ofPolydisc f
  have hO₁_bd_ne : ∀ᵐ ψ ∂unitCircleMeasure, radialBoundaryValue O₁ ψ ≠ 0 :=
    volume_unitAddCircle_eq ▸ hO₁.2.2.1
  have hO₂_bd_ne : ∀ᵐ ψ ∂unitCircleMeasure, radialBoundaryValue O₂ ψ ≠ 0 :=
    volume_unitAddCircle_eq ▸ hO₂.2.2.1
  have hI_bd_one : ∀ᵐ ψ ∂unitCircleMeasure, ‖radialBoundaryValue I ψ‖ = 1 :=
    volume_unitAddCircle_eq ▸ hI.2.mono fun _ ⟨_, hL, hLnorm⟩ ↦ by rwa [hL.radialBoundaryValue_eq]
  have hrad_ae : ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ ψ ∂unitCircleMeasure, ∃ L : ℂ, HasRadialBoundaryLimitAt a ψ L := fun a ↦
    volume_unitAddCircle_eq ▸ Complex.fatouRadialLimitProperty a
  have hnorm_bd : ∀ᵐ ψ ∂unitCircleMeasure,
      ‖radialLimit fd ψ‖ = ‖radialBoundaryValue O₁ ψ‖ / ‖radialBoundaryValue O₂ ψ‖ := by
    have h1 := radialLimit_hInftyMulPolydiscHardy_ae p O₂ f; rw [hfac] at h1
    filter_upwards [h1, radialLimit_hInftyToPolydiscHardy_ae p g, hrad_ae I, hrad_ae O₁,
      hO₂_bd_ne, hI_bd_one] with ψ h1ψ h2ψ ⟨_, hLI⟩ ⟨_, hLO₁⟩ h2ne hI1
    have hg_bd : radialBoundaryValue g ψ = radialBoundaryValue I ψ * radialBoundaryValue O₁ ψ := by
      have hm := hLI.mul hLO₁; rw [← hg_eq] at hm
      rw [hm.radialBoundaryValue_eq, hLI.radialBoundaryValue_eq, hLO₁.radialBoundaryValue_eq]
    have hrel := congrArg norm (h1ψ.symm.trans (h2ψ.trans hg_bd))
    rw [norm_mul, norm_mul, hI1, one_mul] at hrel
    rw [eq_div_iff (norm_pos_iff.mpr h2ne).ne', mul_comm]; exact hrel
  have hlog_bd : ∀ᵐ ψ ∂unitCircleMeasure,
      Real.log ‖radialBoundaryValue O₁ ψ‖ - Real.log ‖radialBoundaryValue O₂ ψ‖ =
        Real.log ‖radialLimit fd ψ‖ := by
    filter_upwards [hnorm_bd, hO₁_bd_ne, hO₂_bd_ne] with ψ hnorm h1ne h2ne
    rw [hnorm, Real.log_div (norm_ne_zero_iff.mpr h1ne) (norm_ne_zero_iff.mpr h2ne)]
  have hO₁_log_int : Integrable (fun ψ ↦ Real.log ‖radialBoundaryValue O₁ ψ‖) unitCircleMeasure :=
    volume_unitAddCircle_eq ▸ hO₁.2.2.2.1
  have hO₂_log_int : Integrable (fun ψ ↦ Real.log ‖radialBoundaryValue O₂ ψ‖) unitCircleMeasure :=
    volume_unitAddCircle_eq ▸ hO₂.2.2.2.1
  have hf_log_int : Integrable (fun ψ ↦ Real.log ‖radialLimit fd ψ‖) unitCircleMeasure :=
    (hO₁_log_int.sub hO₂_log_int).congr hlog_bd
  have hf_bd_ne : ∀ᵐ ψ ∂unitCircleMeasure, radialLimit fd ψ ≠ 0 := by
    filter_upwards [hnorm_bd, hO₁_bd_ne, hO₂_bd_ne] with ψ hnorm h1ne h2ne
    rw [← norm_ne_zero_iff, hnorm]
    exact div_ne_zero (norm_ne_zero_iff.mpr h1ne) (norm_ne_zero_iff.mpr h2ne)
  let Ofun : (Fin 1 → ℂ) → ℂ := fun z ↦ bcfZeroExtend O₁.1 (z 0) / bcfZeroExtend O₂.1 (z 0)
  have hO_diff : DifferentiableOn ℂ Ofun (unitPolydisc 1) :=
    (O₁.2.div O₂.2 fun w hw ↦ by
      rw [Complex.bcfZeroExtend_of_mem O₂.1 hw]; exact hO₂.1 _).comp
      (differentiable_apply (0 : Fin 1)).differentiableOn
      (fun _ hz ↦ mem_ball_of_mem_unitPolydisc hz)
  have hO_pt_bound : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)),
      ‖Ofun (fun _ ↦ (r : ℂ) * circleChar φ)‖ ^ p ≤
        ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialLimit fd ψ‖ ^ p
          ∂unitCircleMeasure := by
    intro r hr0 hr1 φ
    have hz_ball := mul_circleChar_mem_ball hr0 hr1 φ
    have hO_ne_pt : Ofun (fun _ ↦ (r : ℂ) * circleChar φ) ≠ 0 := by
      dsimp only [Ofun]
      rw [Complex.bcfZeroExtend_of_mem O₁.1 hz_ball, Complex.bcfZeroExtend_of_mem O₂.1 hz_ball]
      exact div_ne_zero (hO₁.1 _) (hO₂.1 _)
    have hP_cont := continuous_poissonKernel_sub hr0 hr1 φ
    have hP_nn := fun ψ ↦ PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 (φ - ψ)
    have hlog_eq : Real.log ‖Ofun (fun _ ↦ (r : ℂ) * circleChar φ)‖ =
        ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) * Real.log ‖radialLimit fd ψ‖
          ∂unitCircleMeasure := by
      dsimp only [Ofun]
      have h1ne : bcfZeroExtend O₁.1 ((r : ℂ) * circleChar φ) ≠ 0 := by
        rw [Complex.bcfZeroExtend_of_mem O₁.1 hz_ball]; exact hO₁.1 _
      have h2ne : bcfZeroExtend O₂.1 ((r : ℂ) * circleChar φ) ≠ 0 := by
        rw [Complex.bcfZeroExtend_of_mem O₂.1 hz_ball]; exact hO₂.1 _
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr h1ne) (norm_ne_zero_iff.mpr h2ne),
        log_norm_eq_poissonIntegral_of_isOuterElement hO₁ hr0 hr1 φ,
        log_norm_eq_poissonIntegral_of_isOuterElement hO₂ hr0 hr1 φ,
        ← MeasureTheory.integral_sub (integrable_poissonKernel_mul hr0 hr1 φ hO₁_log_int)
          (integrable_poissonKernel_mul hr0 hr1 φ hO₂_log_int)]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hlog_bd] with ψ hψ; rw [← mul_sub, hψ]
    let k : AddCircle (1 : ℝ) → ℝ≥0∞ :=
      fun ψ ↦ ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (φ - ψ))
    let ν : Measure (AddCircle (1 : ℝ)) := unitCircleMeasure.withDensity k
    have hk_meas : Measurable k := ENNReal.measurable_ofReal.comp hP_cont.measurable
    have hk_lt_top : ∀ᵐ ψ ∂unitCircleMeasure, k ψ < ∞ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall hP_nn),
        PolydiscHardyCore.integral_poissonKernel_sub hr0 hr1 φ, ENNReal.ofReal_one]⟩
    have hν_int_log : Integrable (fun ψ ↦ p * Real.log ‖radialLimit fd ψ‖) ν := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' hk_meas hk_lt_top]
      simpa only [k, ENNReal.toReal_ofReal (hP_nn _), smul_eq_mul] using
        integrable_poissonKernel_mul hr0 hr1 φ (hf_log_int.const_mul p)
    have hν_int_exp : Integrable (fun ψ ↦ Real.exp (p * Real.log ‖radialLimit fd ψ‖)) ν := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' hk_meas hk_lt_top]
      refine (integrable_poissonKernel_mul hr0 hr1 φ
        (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow fd)).congr ?_
      filter_upwards [hf_bd_ne] with ψ hψ
      simp only [k, ENNReal.toReal_ofReal (hP_nn ψ), smul_eq_mul]
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hψ), mul_comm p]
    have hjensen := convexOn_exp.map_integral_le (μ := ν) Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hν_int_log hν_int_exp
    have hint_lhs : ∫ ψ, p * Real.log ‖radialLimit fd ψ‖ ∂ν =
        p * Real.log ‖Ofun (fun _ ↦ (r : ℂ) * circleChar φ)‖ := by
      rw [integral_withDensity_eq_integral_toReal_smul hk_meas hk_lt_top, hlog_eq,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
      simp only [k, ENNReal.toReal_ofReal (hP_nn ψ), smul_eq_mul]; ring
    have hint_rhs : ∫ ψ, Real.exp (p * Real.log ‖radialLimit fd ψ‖) ∂ν =
        ∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialLimit fd ψ‖ ^ p
          ∂unitCircleMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul hk_meas hk_lt_top]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hf_bd_ne] with ψ hψ
      simp only [k, ENNReal.toReal_ofReal (hP_nn ψ), smul_eq_mul]
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hψ), mul_comm p]
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hO_ne_pt), mul_comm _ p, ← hint_lhs, ← hint_rhs]
    exact hjensen
  have hO_bound : SatisfiesPolydiscHardyBound p 1 Ofun := by
    rw [PolydiscHardy.satisfiesPolydiscHardyBound_one_iff,
      Complex.DiskHardySpace.satisfiesHardyBound_iff]
    refine ⟨∫ ψ, ‖radialLimit fd ψ‖ ^ p ∂unitCircleMeasure, fun r hr ↦ ?_⟩
    rw [Complex.DiskHardySpace.radialMean_def]
    have hint_O : Integrable (fun φ : AddCircle (1 : ℝ) ↦
        ‖Ofun (fun _ ↦ (r : ℂ) * circleChar φ)‖ ^ p) unitCircleMeasure :=
      (((hO_diff.continuousOn.comp_continuous
        (continuous_pi fun _ ↦ continuous_const.mul continuous_circleChar)
        (fun φ ↦ const_mem_unitPolydisc_of_mem_ball
          (mul_circleChar_mem_ball hr.1 hr.2 φ))).norm).rpow_const fun _ ↦ Or.inr hp.le)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_prod : Integrable (Function.uncurry fun φ ψ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialLimit fd ψ‖ ^ p)
        (unitCircleMeasure.prod unitCircleMeasure) := by
      have hP_cont2 : Continuous (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
          PolydiscHardyCore.poissonKernel r (x.1 - x.2)) :=
        (PolydiscHardyCore.continuous_poissonKernel hr.1 hr.2).comp
          (continuous_fst.sub continuous_snd)
      have hf_prod := (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow fd).comp_snd
        unitCircleMeasure
      refine (hf_prod.const_mul ((1 + r) / (1 - r))).mono'
        (hP_cont2.aestronglyMeasurable.mul hf_prod.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (PolydiscHardyCore.poissonKernel_nonneg hr.1 hr.2 _) (Real.rpow_nonneg (norm_nonneg _) p))]
      exact mul_le_mul_of_nonneg_right (PolydiscHardyCore.poissonKernel_le hr.1 hr.2 _)
        (Real.rpow_nonneg (norm_nonneg _) p)
    calc ∫ φ, ‖Ofun (fun _ ↦ (r : ℂ) * circleChar φ)‖ ^ p ∂unitCircleMeasure
        ≤ ∫ φ, (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialLimit fd ψ‖ ^ p
            ∂unitCircleMeasure) ∂unitCircleMeasure :=
          MeasureTheory.integral_mono hint_O hint_prod.integral_prod_left fun φ ↦
            hO_pt_bound hr.1 hr.2 φ
      _ = ∫ ψ, (∫ φ, PolydiscHardyCore.poissonKernel r (φ - ψ) * ‖radialLimit fd ψ‖ ^ p
            ∂unitCircleMeasure) ∂unitCircleMeasure :=
          MeasureTheory.integral_integral_swap hint_prod
      _ = ∫ ψ, ‖radialLimit fd ψ‖ ^ p ∂unitCircleMeasure := by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
          dsimp only; rw [MeasureTheory.integral_mul_const]
          have hP_int : ∫ φ, PolydiscHardyCore.poissonKernel r (φ - ψ) ∂unitCircleMeasure = 1 := by
            have hsym : ∀ φ : AddCircle (1 : ℝ), PolydiscHardyCore.poissonKernel r (φ - ψ) =
                PolydiscHardyCore.poissonKernel r (ψ - φ) := fun φ ↦ by
              rw [← PolydiscHardyCore.poissonKernel_neg, neg_sub]
            simp_rw [hsym]; exact PolydiscHardyCore.integral_poissonKernel_sub hr.1 hr.2 ψ
          rw [hP_int, one_mul]
  let O : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn Ofun hO_diff hO_bound
  have hO_outer : IsOuterPolydiscHardyOne O := by
    rw [isOuterPolydiscHardyOne_iff, isOuterDiskHardy_iff]
    have hO_rad : radialLimit (ofPolydisc O) =ᵐ[unitCircleMeasure]
        fun ψ ↦ radialBoundaryValue O₁ ψ / radialBoundaryValue O₂ ψ := by
      filter_upwards [hrad_ae O₁, hrad_ae O₂, hO₂_bd_ne] with ψ ⟨_, hL₁⟩ ⟨_, hL₂⟩ h2ne
      refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto
        (((tendsto_radial_of_hasRadialBoundaryLimitAt hL₁).div
          (tendsto_radial_of_hasRadialBoundaryLimitAt hL₂) h2ne).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      rw [Complex.DiskHardySpace.ofPolydisc_apply]
      exact (PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hO_diff hO_bound
        (const_mem_unitPolydisc_of_mem_ball (mul_circleChar_mem_ball hr0.le hr1 ψ))).symm
    have hO_log_ae : (fun ψ ↦ Real.log ‖radialLimit (ofPolydisc O) ψ‖) =ᵐ[unitCircleMeasure]
        fun ψ ↦ Real.log ‖radialBoundaryValue O₁ ψ‖ - Real.log ‖radialBoundaryValue O₂ ψ‖ := by
      filter_upwards [hO_rad, hO₁_bd_ne, hO₂_bd_ne] with ψ hψ h1ne h2ne
      rw [hψ, norm_div, Real.log_div (norm_ne_zero_iff.mpr h1ne) (norm_ne_zero_iff.mpr h2ne)]
    refine ⟨fun z hz ↦ ?_,
      by filter_upwards [hO_rad, hO₁_bd_ne, hO₂_bd_ne] with ψ hψ h1ne h2ne
         rw [hψ]; exact div_ne_zero h1ne h2ne,
      (hO₁_log_int.sub hO₂_log_int).congr hO_log_ae.symm, ?_⟩
    · rw [Complex.DiskHardySpace.ofPolydisc_apply,
        PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hO_diff hO_bound
          (const_mem_unitPolydisc_of_mem_ball hz)]
      dsimp only [Ofun]
      rw [Complex.bcfZeroExtend_of_mem O₁.1 hz, Complex.bcfZeroExtend_of_mem O₂.1 hz]
      exact div_ne_zero (hO₁.1 _) (hO₂.1 _)
    · rw [integral_congr_ae hO_log_ae, integral_sub hO₁_log_int hO₂_log_int]
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      rw [Complex.DiskHardySpace.ofPolydisc_apply,
        PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hO_diff hO_bound
          (const_mem_unitPolydisc_of_mem_ball h0)]
      dsimp only [Ofun]
      rw [Complex.bcfZeroExtend_of_mem O₁.1 h0, Complex.bcfZeroExtend_of_mem O₂.1 h0,
        norm_div, Real.log_div (norm_ne_zero_iff.mpr (hO₁.1 _)) (norm_ne_zero_iff.mpr (hO₂.1 _)),
        hO₁.2.2.2.2, hO₂.2.2.2.2, volume_unitAddCircle_eq]
  refine ⟨I, O, hI, hI.norm_le_one, hO_outer, PolydiscHardy.ext fun z hz ↦ ?_⟩
  have hz_ball := mem_ball_of_mem_unitPolydisc hz
  have h1 := congrArg (fun h : PolydiscHardy p 1 ↦ h z) hfac
  rw [hInftyMulPolydiscHardy_apply_of_mem p O₂ f hz, hInftyToPolydiscHardy_apply_of_mem p g hz,
    hg_eq] at h1
  change O₂.1 ⟨z 0, hz_ball⟩ * f z = I.1 ⟨z 0, hz_ball⟩ * O₁.1 ⟨z 0, hz_ball⟩ at h1
  rw [hInftyMulPolydiscHardy_apply_of_mem p I O hz]
  change f z = I.1 ⟨z 0, hz_ball⟩ * PolydiscHardy.mkOfDifferentiableOn Ofun hO_diff hO_bound z
  rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hO_diff hO_bound hz]
  dsimp only [Ofun]
  rw [Complex.bcfZeroExtend_of_mem O₁.1 hz_ball, Complex.bcfZeroExtend_of_mem O₂.1 hz_ball]
  have h2ne : O₂.1 ⟨z 0, hz_ball⟩ ≠ 0 := hO₂.1 _
  apply mul_left_cancel₀ h2ne
  rw [h1]; field_simp [h2ne]

end Papers.arxiv_2410_04131
