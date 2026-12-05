module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Linear Spherical Sliced Optimal Transport: Core Definitions and Slice Geometry

This module formalizes the foundational definitions and geometric constructions from Sections 2.1,
2.2, and 3.1 (together with the great-circle projection geometry used in Appendices A and B) of
Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman,
Catie Chang, and Soheil Kolouri, *"Linear Spherical Sliced Optimal Transport: A Fast Metric for
Comparing Spherical Data"* (`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **Unit Circle and `[0, 1)` Parametrization**: Homeomorphism `unitCircleHomeomorph` between
   `UnitAddCircle` and the unit circle in `EuclideanSpace ℝ (Fin 2)`, `[0, 1)` angle coordinate
   `angleParam`, Haar/uniform pushforward compatibility, and `[0, 1)` circular distance
   `circleDist`.
2. **Circular CDF, Quantile, COT, and LCOT**: Quasi-periodic circular cumulative distribution
   `circularCdf`, circular quantile `circularQuantile`, circular expectation `circularMean`,
   unique antipodal shift minimizer `circularMean ν - 1 / 2` for uniform-reference quadratic
   circular transport, COT costs `cotCouplingCost`, `cotShiftCost`, `cotDist`, and LCOT embeddings
   and discrepancies `lcotEmbeddingGen`, `lcotEmbedding`, `lcotDist`, `lcot2`.
3. **Stiefel Manifold `V₂(ℝᵈ)`, Uniform Slice Law, Great Circles, LSSOT, and SSW**: Matrix
   model homeomorphism `stiefelTwoMatrixHomeomorph`, orthogonal-group column projection
   `orthogonalToStiefelTwo`, normalized `O(d)`-invariant full-support probability measure
   `stiefelUniformMeasure`, two-plane operators `sliceTransposeApply` and `sliceApply`, great
   circle `greatCircle`, coordinate projection `sliceCoordProj`, ambient great-circle geodesic
   nearest-point projection `greatCircleProj1`, and the `LSSOT` and `SSW` discrepancies.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ## 1. Canonical Circle and `[0, 1)` Angle Parametrization -/

/-- Canonical homeomorphism between `UnitAddCircle` (`ℝ / ℤ`) and the Euclidean unit circle in
`ℝ²`, sending an angle class `t` to `(cos (2πt), sin (2πt))`. -/
noncomputable def unitCircleHomeomorph :
    UnitAddCircle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne').trans
    TauCeti.circleSphereHomeomorph

/-- Definitional expansion of `unitCircleHomeomorph`. -/
theorem unitCircleHomeomorph_def :
    unitCircleHomeomorph =
      (AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne').trans
        TauCeti.circleSphereHomeomorph := by rfl

/-- Explicit cosine-sine coordinates of `unitCircleHomeomorph` on a real angle representative. -/
@[grind =]
theorem unitCircleHomeomorph_coe_apply (t : ℝ) :
    (unitCircleHomeomorph (t : UnitAddCircle) : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos (2 * π * t), Real.sin (2 * π * t)] := by
  rw [unitCircleHomeomorph_def, Homeomorph.trans_apply, AddCircle.homeomorphAddCircle_apply_mk]
  have ht : t * ((1 : ℝ)⁻¹ * (2 * π)) = 2 * π * t := by ring
  rw [ht, TauCeti.circleSphereHomeomorph_coe]

private instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

private theorem map_homeomorphAddCircle_haarAddCircle :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne') =
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) := by
  let f : UnitAddCircle ≃ₜ AddCircle (2 * π) :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne'
  let ν : Measure (AddCircle (2 * π)) := (AddCircle.haarAddCircle : Measure UnitAddCircle).map f
  have hf_add : ∀ a b : UnitAddCircle, f (a + b) = f a + f b := fun a b ↦
    Quotient.inductionOn₂ a b fun x y ↦ by
      change f ((x : UnitAddCircle) + (y : UnitAddCircle)) =
        f (x : UnitAddCircle) + f (y : UnitAddCircle)
      rw [← QuotientAddGroup.mk_add, AddCircle.homeomorphAddCircle_apply_mk,
        AddCircle.homeomorphAddCircle_apply_mk, AddCircle.homeomorphAddCircle_apply_mk,
        add_mul, QuotientAddGroup.mk_add]
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff f.measurable.aemeasurable).mpr inferInstance
  have _ : Measure.IsAddLeftInvariant ν := ⟨fun a ↦ by
    have heq : (a + ·) ∘ f = f ∘ (f.symm a + ·) := funext fun z ↦ by simp [hf_add]
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_add a) f.measurable, heq,
      ← Measure.map_map f.measurable (measurable_const_add (f.symm a)), map_add_left_eq_self]⟩
  have _ : Measure.IsAddHaarMeasure ν :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Pushing normalized Haar measure on `UnitAddCircle` forward along `unitCircleHomeomorph` yields
the uniform probability measure on the unit circle in `ℝ²`. -/
theorem map_unitCircleHomeomorph_haarAddCircle :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).map unitCircleHomeomorph =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have hcomp : (unitCircleHomeomorph : UnitAddCircle → _) =
      TauCeti.circleSphereHomeomorph ∘
        AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne' := by
    rw [unitCircleHomeomorph_def]; rfl
  rw [hcomp, ← Measure.map_map TauCeti.circleSphereHomeomorph.measurable
      (AddCircle.homeomorphAddCircle (1 : ℝ) (2 * π) one_ne_zero two_pi_pos.ne').measurable,
    map_homeomorphAddCircle_haarAddCircle,
    TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]

/-- Canonical angle coordinate in `[0, 1)` of a point on the unit circle in `ℝ²`. -/
noncomputable def angleParam (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (unitCircleHomeomorph.symm z) : ℝ)

/-- Definitional expansion of `angleParam`. -/
theorem angleParam_def (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angleParam z = (AddCircle.equivIco (1 : ℝ) 0 (unitCircleHomeomorph.symm z) : ℝ) := by rfl

/-- Every point on the unit circle has `angleParam` in `[0, 1)`. -/
theorem angleParam_mem_Ico (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angleParam z ∈ Set.Ico (0 : ℝ) 1 := by
  rw [angleParam_def]
  have h := (AddCircle.equivIco (1 : ℝ) 0 (unitCircleHomeomorph.symm z)).2
  exact ⟨h.1, by linarith [h.2]⟩

/-- Nonnegativity of `angleParam`. -/
@[simp]
theorem angleParam_nonneg (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 ≤ angleParam z := (angleParam_mem_Ico z).1

/-- Strict upper bound `angleParam z < 1`. -/
@[simp]
theorem angleParam_lt_one (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angleParam z < 1 := (angleParam_mem_Ico z).2

/-- Borel measurability of `angleParam`. -/
@[fun_prop]
theorem measurable_angleParam : Measurable angleParam := by
  have heq : angleParam = fun z ↦
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 (unitCircleHomeomorph.symm z) : ℝ) := by rfl
  rw [heq]
  exact measurable_subtype_coe.comp <|
    (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable.comp
      unitCircleHomeomorph.symm.measurable

/-- Projecting `angleParam z` to `UnitAddCircle` recovers `unitCircleHomeomorph.symm z`. -/
@[simp, grind =]
theorem coe_angleParam (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (angleParam z : UnitAddCircle) = unitCircleHomeomorph.symm z := by
  rw [angleParam_def]; exact AddCircle.coe_equivIco

/-- Applying `unitCircleHomeomorph` to `(angleParam z : UnitAddCircle)` recovers `z`. -/
@[grind =]
theorem unitCircleHomeomorph_coe_angleParam (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    unitCircleHomeomorph (angleParam z : UnitAddCircle) = z := by simp

/-- On `[0, 1)`, `angleParam` is a left inverse to `t ↦ unitCircleHomeomorph (t : UnitAddCircle)`.
-/
@[simp, grind =]
theorem angleParam_unitCircleHomeomorph_coe {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    angleParam (unitCircleHomeomorph (t : UnitAddCircle)) = t := by
  rw [angleParam_def, Homeomorph.symm_apply_apply]
  exact AddCircle.equivIco_coe_of_mem ⟨ht.1, by linarith [ht.2]⟩

private theorem restrict_Ioc_zero_one_eq_restrict_Ioo :
    Measure.restrict (volume : Measure ℝ) (Set.Ioc 0 1) =
      Measure.restrict volume (Set.Ioo 0 1) := by
  refine Measure.restrict_congr_set <| ae_iff.mpr <|
    measure_mono_null (t := {(1 : ℝ)}) (fun x hx ↦ ?_) (by simp)
  have hx' : ¬ (x ∈ Set.Ioc (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1) := hx
  rw [Set.mem_Ioc, Set.mem_Ioo] at hx'
  exact Set.mem_singleton_iff.mpr <| by_contra fun hne ↦
    hx' ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩⟩

private theorem restrict_Ico_zero_one_eq_restrict_Ioo :
    Measure.restrict (volume : Measure ℝ) (Set.Ico 0 1) =
      Measure.restrict volume (Set.Ioo 0 1) := by
  refine Measure.restrict_congr_set <| ae_iff.mpr <|
    measure_mono_null (t := {(0 : ℝ)}) (fun x hx ↦ ?_) (by simp)
  have hx' : ¬ (x ∈ Set.Ico (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1) := hx
  rw [Set.mem_Ico, Set.mem_Ioo] at hx'
  exact Set.mem_singleton_iff.mpr <| by_contra fun hne ↦
    hx' ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩

/-- Pushing the uniform measure on the unit circle forward by `angleParam` yields Lebesgue measure
restricted to `[0, 1)`. -/
theorem map_angleParam_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map angleParam =
      Measure.restrict volume (Set.Ico (0 : ℝ) 1) := by
  rw [← map_unitCircleHomeomorph_haarAddCircle,
    Measure.map_map measurable_angleParam unitCircleHomeomorph.measurable]
  have hcomp : angleParam ∘ unitCircleHomeomorph =
      fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
    funext fun θ ↦ by simp [angleParam_def]
  rw [hcomp, TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := (1 : ℝ)) 0, zero_add,
    TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
  rw [h1, one_smul, restrict_Ioc_zero_one_eq_restrict_Ioo, restrict_Ico_zero_one_eq_restrict_Ioo]

/-- Circular distance `min |x - y| (1 - |x - y|)` between `[0, 1)` angle coordinates. -/
def circleDist (x y : ℝ) : ℝ := min |x - y| (1 - |x - y|)

/-- Definitional expansion of `circleDist`. -/
theorem circleDist_def : circleDist = fun x y ↦ min |x - y| (1 - |x - y|) := by rfl

/-- Pointwise evaluation of `circleDist`. -/
@[simp, grind =]
theorem circleDist_apply (x y : ℝ) : circleDist x y = min |x - y| (1 - |x - y|) := by rfl

/-- For `x, y ∈ [0, 1)`, the metric on `UnitAddCircle` agrees with `circleDist x y`. -/
theorem dist_coe_unitAddCircle_eq_circleDist {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = circleDist x y := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, round_eq, circleDist_apply]
  set z : ℝ := x - y; change |z - (⌊z + 1 / 2⌋ : ℝ)| = min |z| (1 - |z|)
  have hz_gt : -1 < z := by linarith [hx.1, hy.2]
  have hz_lt : z < 1 := by linarith [hx.2, hy.1]
  rcases lt_or_ge z (-(1 / 2)) with h1 | h1
  · have hfl : ⌊z + 1 / 2⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hlhs : |z - (⌊z + 1 / 2⌋ : ℝ)| = 1 + z := by
      rw [hfl]; push_cast; rw [show z - (-1 : ℝ) = z + 1 by ring, abs_of_pos (by linarith)]; ring
    have hrhs : min |z| (1 - |z|) = 1 + z := by
      rw [abs_of_neg (by linarith), show 1 - -z = 1 + z by ring, min_eq_right (by linarith)]
    exact hlhs.trans hrhs.symm
  · rcases lt_or_ge z (1 / 2) with h2 | h2
    · have hfl : ⌊z + 1 / 2⌋ = 0 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hfl]; push_cast; rw [sub_zero]
      rcases lt_or_ge z 0 with hz0 | hz0
      · rw [abs_of_neg hz0, min_eq_left (by linarith)]
      · rw [abs_of_nonneg hz0, min_eq_left (by linarith)]
    · have hfl : ⌊z + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hlhs : |z - (⌊z + 1 / 2⌋ : ℝ)| = 1 - z := by
        rw [hfl]; push_cast; rw [abs_of_neg (by linarith)]; ring
      have hrhs : min |z| (1 - |z|) = 1 - z := by
        rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      exact hlhs.trans hrhs.symm

/-! ## 2. Circular CDF, Quantile, COT, and LCOT -/

/-- Pushforward measure on `[0, 1) ⊆ ℝ` of a measure on the Euclidean unit circle via
`angleParam`. -/
noncomputable def angleMeasure (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Measure ℝ := μ.map angleParam

/-- Definitional expansion of `angleMeasure`. -/
theorem angleMeasure_def (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    angleMeasure μ = μ.map angleParam := by rfl

/-- `angleMeasure μ` is finite whenever `μ` is finite. -/
instance instIsFiniteMeasureAngleMeasure
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (angleMeasure μ) := by
  rw [angleMeasure_def]; exact Measure.isFiniteMeasure_map μ angleParam

/-- `angleMeasure μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureAngleMeasure
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (angleMeasure μ) := by
  rw [angleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_angleParam.aemeasurable).mpr inferInstance

/-- `angleMeasure μ` assigns zero mass to the complement of `[0, 1)`. -/
@[simp, grind =]
theorem angleMeasure_compl_Ico (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    angleMeasure μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [angleMeasure_def, Measure.map_apply measurable_angleParam measurableSet_Ico.compl]
  have hemp : angleParam ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ = ∅ := by ext z; simp [angleParam_mem_Ico z]
  simp [hemp]

/-- Almost every real under `angleMeasure μ` belongs to `[0, 1)`. -/
theorem ae_mem_Ico_angleMeasure (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∀ᵐ x ∂angleMeasure μ, x ∈ Set.Ico (0 : ℝ) 1 :=
  ae_iff.mpr (angleMeasure_compl_Ico μ)

/-- Quasi-periodic cumulative distribution function `F_μ(x) = μ([0, fract x)) + ⌊x⌋` on `ℝ` of a
circular measure `μ`. -/
noncomputable def circularCdf
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (x : ℝ) : ℝ :=
  (angleMeasure μ).real (Set.Ico 0 (Int.fract x)) + (⌊x⌋ : ℝ)

/-- Definitional expansion of `circularCdf`. -/
theorem circularCdf_def (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    circularCdf μ = fun x ↦ (angleMeasure μ).real (Set.Ico 0 (Int.fract x)) + (⌊x⌋ : ℝ) := by rfl

/-- Pointwise expansion of `circularCdf`. -/
@[grind =]
theorem circularCdf_apply (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (x : ℝ) :
    circularCdf μ x = (angleMeasure μ).real (Set.Ico 0 (Int.fract x)) + (⌊x⌋ : ℝ) := by rfl

/-- On `[0, 1)`, `circularCdf μ x` equals the `angleMeasure μ` mass of `[0, x)`. -/
theorem circularCdf_of_mem_Ico (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circularCdf μ x = (angleMeasure μ).real (Set.Ico 0 x) := by
  rw [circularCdf_apply, Int.fract_eq_self.mpr hx, Int.floor_eq_zero_iff.mpr hx]; simp

/-- `circularCdf μ 0 = 0`. -/
@[simp, grind =]
theorem circularCdf_zero (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    circularCdf μ 0 = 0 := by rw [circularCdf_of_mem_Ico μ ⟨le_rfl, zero_lt_one⟩]; simp

/-- Integer-shift equivariance `F_μ(x + n) = F_μ(x) + n` of `circularCdf`. -/
@[simp, grind =]
theorem circularCdf_add_int (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x : ℝ) (n : ℤ) : circularCdf μ (x + n) = circularCdf μ x + n := by
  rw [circularCdf_apply, circularCdf_apply, Int.fract_add_intCast, Int.floor_add_intCast]
  push_cast; ring

/-- Integer-subtraction equivariance `F_μ(x - n) = F_μ(x) - n` of `circularCdf`. -/
@[simp, grind =]
theorem circularCdf_sub_int (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x : ℝ) (n : ℤ) : circularCdf μ (x - n) = circularCdf μ x - n := by
  simpa [sub_eq_add_neg] using circularCdf_add_int μ x (-n)

/-- Value `circularCdf μ 1 = 1` at `1`. -/
@[simp, grind =]
theorem circularCdf_one (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    circularCdf μ 1 = 1 := by
  simpa using circularCdf_add_int μ 0 1

/-- Monotonicity of `circularCdf μ` on `ℝ` for a probability measure `μ`. -/
theorem monotone_circularCdf (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] : Monotone (circularCdf μ) := fun x y hxy ↦ by
  rw [circularCdf_apply, circularCdf_apply]
  rcases (Int.floor_mono hxy).eq_or_lt with heq | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by simp only [Int.fract, heq]; linarith
    have hm : (angleMeasure μ).real (Set.Ico (0 : ℝ) (Int.fract x)) ≤
        (angleMeasure μ).real (Set.Ico (0 : ℝ) (Int.fract y)) :=
      measureReal_mono (Set.Ico_subset_Ico_right hfr)
    rw [heq]; linarith
  · have hfl' : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hlt
    have h1 : (angleMeasure μ).real (Set.Ico 0 (Int.fract x)) ≤ 1 := by
      have h := measureReal_mono (μ := angleMeasure μ) (Set.subset_univ (Set.Ico 0 (Int.fract x)))
      rwa [probReal_univ] at h
    linarith [measureReal_nonneg (μ := angleMeasure μ) (s := Set.Ico 0 (Int.fract y))]

/-- Generalized inverse (quantile) `F_μ⁻¹(u) = inf {x : ℝ | u < F_μ(x)}` of `circularCdf μ`. -/
noncomputable def circularQuantile
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u < circularCdf μ x}

/-- Definitional expansion of `circularQuantile`. -/
theorem circularQuantile_def (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    circularQuantile μ = fun u ↦ sInf {x : ℝ | u < circularCdf μ x} := by rfl

/-- Pointwise expansion of `circularQuantile`. -/
@[grind =]
theorem circularQuantile_apply (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (u : ℝ) : circularQuantile μ u = sInf {x : ℝ | u < circularCdf μ x} := by rfl

private theorem nonempty_setOf_lt_circularCdf
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (u : ℝ) : {x : ℝ | u < circularCdf μ x}.Nonempty := by
  refine ⟨((⌊u⌋ + 1 : ℤ) : ℝ), ?_⟩; change u < circularCdf μ ((⌊u⌋ + 1 : ℤ) : ℝ)
  have hval : circularCdf μ ((⌊u⌋ + 1 : ℤ) : ℝ) = ((⌊u⌋ + 1 : ℤ) : ℝ) := by
    simpa using circularCdf_add_int μ 0 (⌊u⌋ + 1)
  rw [hval]; push_cast; exact Int.lt_floor_add_one u

private theorem floor_mem_lowerBounds_setOf_lt_circularCdf
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) : (⌊u⌋ : ℝ) ∈ lowerBounds {x : ℝ | u < circularCdf μ x} := fun x hx ↦ by
  change u < circularCdf μ x at hx
  by_contra hlt; push Not at hlt
  have hle : circularCdf μ x ≤ (⌊u⌋ : ℝ) :=
    (monotone_circularCdf μ hlt.le).trans_eq (by simpa using circularCdf_add_int μ 0 ⌊u⌋)
  linarith [hx, Int.floor_le u]

private theorem bddBelow_setOf_lt_circularCdf
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) : BddBelow {x : ℝ | u < circularCdf μ x} :=
  ⟨(⌊u⌋ : ℝ), floor_mem_lowerBounds_setOf_lt_circularCdf μ u⟩

/-- Lower and upper floor bounds `⌊u⌋ ≤ circularQuantile μ u ≤ ⌊u⌋ + 1` for a probability
measure `μ`. -/
theorem floor_le_circularQuantile_and_le_floor_add_one
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) : (⌊u⌋ : ℝ) ≤ circularQuantile μ u ∧ circularQuantile μ u ≤ (⌊u⌋ : ℝ) + 1 := by
  rw [circularQuantile_apply]
  refine ⟨le_csInf (nonempty_setOf_lt_circularCdf μ u)
    (floor_mem_lowerBounds_setOf_lt_circularCdf μ u),
    csInf_le (bddBelow_setOf_lt_circularCdf μ u) ?_⟩
  change u < circularCdf μ ((⌊u⌋ : ℝ) + 1)
  have hval : circularCdf μ ((⌊u⌋ : ℝ) + 1) = (⌊u⌋ : ℝ) + 1 := by
    simpa using circularCdf_add_int μ 0 (⌊u⌋ + 1)
  rw [hval]; exact Int.lt_floor_add_one u

/-- Monotonicity of `circularQuantile μ` on `ℝ` for a probability measure `μ`. -/
theorem monotone_circularQuantile
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ] :
    Monotone (circularQuantile μ) := fun u₁ u₂ hu ↦ by
  rw [circularQuantile_apply, circularQuantile_apply]
  exact csInf_le_csInf (bddBelow_setOf_lt_circularCdf μ u₁)
    (nonempty_setOf_lt_circularCdf μ u₂) fun _ hx ↦ lt_of_le_of_lt hu hx

/-- Borel measurability of `circularQuantile μ` for a probability measure `μ`. -/
@[fun_prop]
theorem measurable_circularQuantile
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ] :
    Measurable (circularQuantile μ) := (monotone_circularQuantile μ).measurable

/-- Integer-shift equivariance `F_μ⁻¹(u + n) = F_μ⁻¹(u) + n` of `circularQuantile`. -/
@[simp, grind =]
theorem circularQuantile_add_int
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℤ) : circularQuantile μ (u + n) = circularQuantile μ u + n := by
  rw [circularQuantile_apply, circularQuantile_apply]
  have hset : {x : ℝ | u + (n : ℝ) < circularCdf μ x} =
      (fun y : ℝ ↦ y + (n : ℝ)) '' {y : ℝ | u < circularCdf μ y} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · change u + (n : ℝ) < circularCdf μ x at hx
      refine ⟨x - n, ?_, by ring⟩; change u < circularCdf μ (x - n); rw [circularCdf_sub_int]
      linarith
    · rintro ⟨y, hy, rfl⟩; change u < circularCdf μ y at hy
      change u + (n : ℝ) < circularCdf μ (y + n); rw [circularCdf_add_int]; linarith
  have hbdd_img : BddBelow ((fun y : ℝ ↦ y + (n : ℝ)) '' {y : ℝ | u < circularCdf μ y}) :=
    hset ▸ bddBelow_setOf_lt_circularCdf μ (u + n)
  rw [hset]; refine le_antisymm ?_ ?_
  · have hle : sInf ((fun y : ℝ ↦ y + (n : ℝ)) '' {y : ℝ | u < circularCdf μ y}) - (n : ℝ) ≤
        sInf {y : ℝ | u < circularCdf μ y} :=
      le_csInf (nonempty_setOf_lt_circularCdf μ u) fun y hy ↦ by
        linarith [csInf_le hbdd_img ⟨y, hy, rfl⟩]
    linarith
  · refine le_csInf ((nonempty_setOf_lt_circularCdf μ u).image _) ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only; linarith [csInf_le (bddBelow_setOf_lt_circularCdf μ u) hy]

/-- Integer-subtraction equivariance `F_μ⁻¹(u - n) = F_μ⁻¹(u) - n` of `circularQuantile`. -/
@[simp, grind =]
theorem circularQuantile_sub_int
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℤ) : circularQuantile μ (u - n) = circularQuantile μ u - n := by
  simpa [sub_eq_add_neg] using circularQuantile_add_int μ u (-n)

private theorem angleMeasure_Iio_zero
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    angleMeasure μ (Set.Iio 0) = 0 :=
  measure_mono_null
    (show Set.Iio (0 : ℝ) ⊆ (Set.Ico 0 1)ᶜ from fun _ hx hmem ↦ not_lt_of_ge hmem.1 hx)
    (angleMeasure_compl_Ico μ)

/-- On `(0, 1)`, `circularQuantile μ u` agrees with `(angleMeasure μ).upperQuantile u`. -/
theorem circularQuantile_eq_upperQuantile_of_mem_Ioo
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    circularQuantile μ u = (angleMeasure μ).upperQuantile u := by
  rw [circularQuantile_apply, Measure.upperQuantile_def]
  have hsub : {x : ℝ | u < circularCdf μ x} ⊆ {x : ℝ | u < cdf (angleMeasure μ) x} := by
    intro x hx
    change u < circularCdf μ x at hx
    change u < cdf (angleMeasure μ) x
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exfalso
      have hle : circularCdf μ x ≤ 0 := by simpa using monotone_circularCdf μ hx0.le
      linarith [hu.1]
    · exfalso; simp only [circularCdf_zero] at hx; linarith [hu.1]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · rw [circularCdf_of_mem_Ico μ ⟨hx0.le, hx1⟩] at hx
        rw [cdf_eq_real]
        exact hx.trans_le (measureReal_mono (μ := angleMeasure μ)
          (show Set.Ico (0 : ℝ) x ⊆ Set.Iic x from fun _ hy ↦ hy.2.le))
      · have hcdf1 : cdf (angleMeasure μ) x = 1 := by
          rw [cdf_eq_real]
          have hcompl : angleMeasure μ (Set.Iic x)ᶜ = 0 :=
            measure_mono_null
              (show (Set.Iic x)ᶜ ⊆ (Set.Ico (0 : ℝ) 1)ᶜ from
                fun _ hy hmem ↦ hy (hmem.2.le.trans hx1))
              (angleMeasure_compl_Ico μ)
          have huniv := (measure_add_measure_compl (μ := angleMeasure μ) (s := Set.Iic x)
            measurableSet_Iic).symm
          rw [hcompl, add_zero, measure_univ] at huniv
          rw [Measure.real_def, ← huniv, ENNReal.toReal_one]
        linarith [hu.2]
  refine le_antisymm ?_
    (csInf_le_csInf (Measure.bddBelow_setOf_lt_cdf (angleMeasure μ) hu.1)
      (nonempty_setOf_lt_circularCdf μ u) hsub)
  refine le_csInf (Measure.nonempty_setOf_lt_cdf (angleMeasure μ) hu.2) fun x hx ↦ ?_
  change u < cdf (angleMeasure μ) x at hx
  have hx0 : 0 ≤ x := by
    by_contra hneg; push Not at hneg
    have hcdf0 : cdf (angleMeasure μ) x = 0 := by
      rw [cdf_eq_real, Measure.real_def,
        measure_mono_null
          (show Set.Iic x ⊆ Set.Iio (0 : ℝ) from fun _ hy ↦ lt_of_le_of_lt hy hneg)
          (angleMeasure_Iio_zero μ),
        ENNReal.toReal_zero]
    linarith [hu.1]
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le (bddBelow_setOf_lt_circularCdf μ u) ?_
  change u < circularCdf μ (x + ε)
  rcases lt_or_ge (x + ε) 1 with hxe1 | hxe1
  · rw [circularCdf_of_mem_Ico μ ⟨by linarith, hxe1⟩]; rw [cdf_eq_real] at hx
    have hnull : angleMeasure μ (Set.Iic x \ Set.Ico 0 (x + ε)) = 0 := by
      refine measure_mono_null
        (show Set.Iic x \ Set.Ico 0 (x + ε) ⊆ Set.Iio (0 : ℝ) from fun y hy ↦ ?_)
        (angleMeasure_Iio_zero μ)
      have hy1 : y ≤ x := hy.1
      have hy2 : ¬ (0 ≤ y ∧ y < x + ε) := hy.2
      change y < 0; by_contra hy0; push Not at hy0; exact hy2 ⟨hy0, by linarith⟩
    have hle_m : angleMeasure μ (Set.Iic x) ≤ angleMeasure μ (Set.Ico 0 (x + ε)) :=
      calc angleMeasure μ (Set.Iic x)
        _ ≤ angleMeasure μ (Set.Ico 0 (x + ε) ∪ (Set.Iic x \ Set.Ico 0 (x + ε))) :=
          measure_mono fun y hy ↦
            if hmem : y ∈ Set.Ico 0 (x + ε) then Or.inl hmem else Or.inr ⟨hy, hmem⟩
        _ ≤ angleMeasure μ (Set.Ico 0 (x + ε)) +
            angleMeasure μ (Set.Iic x \ Set.Ico 0 (x + ε)) := measure_union_le _ _
        _ = angleMeasure μ (Set.Ico 0 (x + ε)) := by rw [hnull, add_zero]
    exact hx.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hle_m)
  · have hge1 : 1 ≤ circularCdf μ (x + ε) := by simpa using monotone_circularCdf μ hxe1
    linarith [hu.2]

/-- On `(0, 1)`, `circularQuantile μ` agrees Lebesgue-almost everywhere with
`(angleMeasure μ).quantile`. -/
theorem circularQuantile_ae_eq_quantile_Ioo
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ] :
    circularQuantile μ =ᵐ[Measure.restrict volume (Set.Ioo (0 : ℝ) 1)]
      (angleMeasure μ).quantile := by
  let S : Set ℝ :=
    {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt (angleMeasure μ).quantile (Set.Ioo 0 1) t}
  have hcnt : S.Countable :=
    (Measure.monotoneOn_quantile (angleMeasure μ)).countable_not_continuousWithinAt
  have hzero : Measure.restrict volume (Set.Ioo (0 : ℝ) 1) S = 0 :=
    nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) 1) S).trans_eq (hcnt.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hzero] with t ht hcont
  rw [circularQuantile_eq_upperQuantile_of_mem_Ioo μ ht]
  have hcontAt : ContinuousAt (angleMeasure μ).quantile t :=
    (show ContinuousWithinAt (angleMeasure μ).quantile (Set.Ioo 0 1) t from
      by_contra fun h ↦ hcont ⟨ht, h⟩).continuousAt (isOpen_Ioo.mem_nhds ht)
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt (angleMeasure μ)
    hcontAt.continuousWithinAt

/-- Circular expectation `𝔼(μ) = ∫ y, y d(angleMeasure μ)` in `[0, 1)` angle coordinates. -/
noncomputable def circularMean
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  ∫ y, y ∂angleMeasure μ

/-- Definitional expansion of `circularMean`. -/
theorem circularMean_def (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    circularMean μ = ∫ y, y ∂angleMeasure μ := by rfl

/-- Integrating `circularQuantile ν` over `(0, 1)` recovers `circularMean ν`. -/
theorem setIntegral_circularQuantile_Ioo_eq_circularMean
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    (∫ u in Set.Ioo (0 : ℝ) 1, circularQuantile ν u) = circularMean ν := by
  rw [integral_congr_ae (circularQuantile_ae_eq_quantile_Ioo ν),
    Measure.setIntegral_quantile_eq_integral (angleMeasure ν), circularMean_def]

/-- Coupling formulation of Circular Optimal Transport cost `COT_h(μ, ν)` on the unit circle. -/
noncomputable def cotCouplingCost (h : ℝ → ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  sInf ((fun γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
      ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ) ''
    {γ | TauCeti.IsCoupling γ μ ν})

/-- Definitional expansion of `cotCouplingCost`. -/
theorem cotCouplingCost_def (h : ℝ → ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    cotCouplingCost h μ ν =
      sInf ((fun γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
          ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ) ''
        {γ | TauCeti.IsCoupling γ μ ν}) := by rfl

/-- One-dimensional quantile-shift formulation `inf_{α ∈ ℝ} ∫_0^1 h(|F_μ⁻¹(x) - F_ν⁻¹(x - α)|) dx`
of Circular Optimal Transport cost. -/
noncomputable def cotShiftCost (h : ℝ → ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  sInf (Set.range fun α : ℝ ↦
    ∫ x in Set.Ioo (0 : ℝ) 1, h |circularQuantile μ x - circularQuantile ν (x - α)|)

/-- Definitional expansion of `cotShiftCost`. -/
theorem cotShiftCost_def (h : ℝ → ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    cotShiftCost h μ ν =
      sInf (Set.range fun α : ℝ ↦
        ∫ x in Set.Ioo (0 : ℝ) 1, h |circularQuantile μ x - circularQuantile ν (x - α)|) := by
  rfl

private theorem periodic_sub_circularQuantile
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    Function.Periodic (fun t : ℝ ↦ t - circularQuantile ν t) 1 := fun t ↦ by
  have h1 := circularQuantile_add_int ν t 1; push_cast at h1; linarith

private theorem abs_sub_circularQuantile_le_one
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (t : ℝ) :
    |t - circularQuantile ν t| ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := floor_le_circularQuantile_and_le_floor_add_one ν t
  rw [abs_le]; constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

private theorem setIntegral_periodic_one_sub_shift {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (α : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, g (x - α)) = ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
  rw [← restrict_Ioc_zero_one_eq_restrict_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right g α, show (1 : ℝ) - α = (0 - α) + 1 by ring,
    hper.intervalIntegral_add_eq (0 - α) 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_zero_one_eq_restrict_Ioo]

/-- Explicit quadratic polynomial expansion in `α` of the uniform-reference quadratic shift
objective `∫_{0}^{1} (x - F_ν⁻¹(x - α))² dx`. -/
theorem integral_sq_sub_circularQuantile_shift_eq
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - α)) ^ 2) =
      (∫ u in Set.Ioo (0 : ℝ) 1, (u - circularQuantile ν u) ^ 2) +
        2 * α * (1 / 2 - circularMean ν) + α ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t - circularQuantile ν t
  have hg_meas : Measurable g := measurable_id.sub (measurable_circularQuantile ν)
  have hg_per : Function.Periodic g 1 := periodic_sub_circularQuantile ν
  have hg2_per : Function.Periodic (fun t ↦ g t ^ 2) 1 := fun t ↦ by simp [hg_per t]
  have hbdd_shift : IntegrableOn (fun x ↦ g (x - α)) (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      (hg_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_sub_circularQuantile_le_one ν (x - α))
  have hbdd_sq_shift : IntegrableOn (fun x ↦ g (x - α) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      ((hg_meas.comp (measurable_id.sub measurable_const)).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        exact abs_sub_circularQuantile_le_one ν (x - α))
  have hbdd_u : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using abs_sub_circularQuantile_le_one ν u)
  have hexp : ∀ x : ℝ, (x - circularQuantile ν (x - α)) ^ 2 =
      (g (x - α) ^ 2 + 2 * α * g (x - α)) + α ^ 2 := fun x ↦ by dsimp [g]; ring
  simp_rw [hexp]
  have h12 : IntegrableOn (fun x ↦ g (x - α) ^ 2 + 2 * α * g (x - α))
      (Set.Ioo (0 : ℝ) 1) volume := hbdd_sq_shift.add (hbdd_shift.const_mul (2 * α))
  have hc : IntegrableOn (fun _ : ℝ ↦ α ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  rw [integral_add h12 hc, integral_add hbdd_sq_shift (hbdd_shift.const_mul (2 * α)),
    integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul,
    setIntegral_periodic_one_sub_shift hg2_per α,
    setIntegral_periodic_one_sub_shift hg_per α]
  have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2.le
  have hint_q : IntegrableOn (circularQuantile ν) (Set.Ioo (0 : ℝ) 1) volume := by
    have heq : circularQuantile ν = fun u ↦ u - g u := funext fun u ↦ by dsimp [g]; ring
    rw [heq]; exact hint_id.sub hbdd_u
  have hgu : (∫ u in Set.Ioo (0 : ℝ) 1, g u) = 1 / 2 - circularMean ν := by
    dsimp [g]
    rw [integral_sub hint_id hint_q, setIntegral_circularQuantile_Ioo_eq_circularMean ν]
    have hid : (∫ u in Set.Ioo (0 : ℝ) 1, u) = 1 / 2 := by
      rw [← restrict_Ioc_zero_one_eq_restrict_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    rw [hid]
  rw [hgu]

/-- The uniform-reference quadratic shift objective achieves its unique global minimum at the
antipodal shift `α = circularMean ν - 1 / 2`. -/
theorem antipodal_shift_minimizer_iff
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - α)) ^ 2) ≤
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (x - circularQuantile ν (x - (circularMean ν - 1 / 2))) ^ 2) ↔
      α = circularMean ν - 1 / 2 := by
  rw [integral_sq_sub_circularQuantile_shift_eq ν α,
    integral_sq_sub_circularQuantile_shift_eq ν (circularMean ν - 1 / 2)]
  have hsq : (2 * α * (1 / 2 - circularMean ν) + α ^ 2) -
      (2 * (circularMean ν - 1 / 2) * (1 / 2 - circularMean ν) +
        (circularMean ν - 1 / 2) ^ 2) = (α - (circularMean ν - 1 / 2)) ^ 2 := by ring
  refine ⟨fun hle ↦ ?_, fun h ↦ by subst h; exact le_rfl⟩
  have h0 : (α - (circularMean ν - 1 / 2)) ^ 2 ≤ 0 := by linarith [hsq]
  linarith [sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))]

/-- `p`-Wasserstein Circular Optimal Transport distance `COT_p(μ, ν)^{1/p}` on the unit circle,
realized via `TauCeti.wassersteinEDist` on `UnitAddCircle`. -/
noncomputable def cotDist (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (μ.map unitCircleHomeomorph.symm) (ν.map unitCircleHomeomorph.symm)).toReal

/-- Definitional expansion of `cotDist`. -/
theorem cotDist_def (p : ℝ) (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    cotDist p μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ.map unitCircleHomeomorph.symm) (ν.map unitCircleHomeomorph.symm)).toReal := by rfl

/-- General Linear Circular Optimal Transport (LCOT) embedding `F_ν⁻¹(F_μ(x) - α) - x` with
reference measure `μ` and shift parameter `α`. -/
noncomputable def lcotEmbeddingGen
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (α x : ℝ) : ℝ :=
  circularQuantile ν (circularCdf μ x - α) - x

/-- Definitional expansion of `lcotEmbeddingGen`. -/
theorem lcotEmbeddingGen_def (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcotEmbeddingGen μ ν = fun α x ↦ circularQuantile ν (circularCdf μ x - α) - x := by rfl

/-- Pointwise evaluation of `lcotEmbeddingGen`. -/
@[simp, grind =]
theorem lcotEmbeddingGen_apply (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (α x : ℝ) : lcotEmbeddingGen μ ν α x = circularQuantile ν (circularCdf μ x - α) - x := by rfl

/-- Canonical quadratic uniform-reference LCOT embedding `F_ν⁻¹(x - 𝔼(ν) + 1 / 2) - x`. -/
noncomputable def lcotEmbedding
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (x : ℝ) : ℝ :=
  circularQuantile ν (x - circularMean ν + 1 / 2) - x

/-- Definitional expansion of `lcotEmbedding`. -/
theorem lcotEmbedding_def (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcotEmbedding ν = fun x ↦ circularQuantile ν (x - circularMean ν + 1 / 2) - x := by rfl

/-- Pointwise evaluation of `lcotEmbedding`. -/
@[simp, grind =]
theorem lcotEmbedding_apply (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x : ℝ) : lcotEmbedding ν x = circularQuantile ν (x - circularMean ν + 1 / 2) - x := by rfl

/-- General `L^p(𝕊¹, dμ)` LCOT discrepancy between `ν₁` and `ν₂` with shifts `α₁`, `α₂`. -/
noncomputable def lcotDist
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (p α₁ α₂ : ℝ)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  (∫ z, dist (lcotEmbeddingGen μ ν₁ α₁ (angleParam z) : UnitAddCircle)
      (lcotEmbeddingGen μ ν₂ α₂ (angleParam z) : UnitAddCircle) ^ p ∂μ) ^ (1 / p)

/-- Definitional expansion of `lcotDist`. -/
theorem lcotDist_def (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (p α₁ α₂ : ℝ)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcotDist μ p α₁ α₂ ν₁ ν₂ =
      (∫ z, dist (lcotEmbeddingGen μ ν₁ α₁ (angleParam z) : UnitAddCircle)
        (lcotEmbeddingGen μ ν₂ α₂ (angleParam z) : UnitAddCircle) ^ p ∂μ) ^ (1 / p) := by rfl

/-- Quadratic uniform-reference LCOT distance `LCOT₂(ν₁, ν₂)`. -/
noncomputable def lcot2 (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ℝ :=
  Real.sqrt (∫ t in Set.Ioo (0 : ℝ) 1,
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2)

/-- Definitional expansion of `lcot2`. -/
theorem lcot2_def (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcot2 ν₁ ν₂ = Real.sqrt (∫ t in Set.Ioo (0 : ℝ) 1,
      dist (lcotEmbedding ν₁ t : UnitAddCircle)
        (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2) := by rfl

/-- Specialization of `lcotDist` to the uniform reference measure on `𝕊¹`, `p = 2`, and antipodal
shifts `𝔼(νᵢ) - 1 / 2` coincides with `lcot2`. -/
theorem lcotDist_uniformSphereMeasure_two_eq_lcot2
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcotDist (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) 2
      (circularMean ν₁ - 1 / 2) (circularMean ν₂ - 1 / 2) ν₁ ν₂ = lcot2 ν₁ ν₂ := by
  let μ₀ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hcdf : ∀ x ∈ Set.Ico (0 : ℝ) 1, circularCdf μ₀ x = x := fun x hx ↦ by
    rw [circularCdf_of_mem_Ico μ₀ hx, angleMeasure_def, map_angleParam_uniformSphereMeasure,
      Measure.real_def, Measure.restrict_apply measurableSet_Ico,
      Set.Ico_inter_Ico, max_self, min_eq_left hx.2.le, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hx.1]
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) := (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hemb1 : Measurable (lcotEmbedding ν₁) := by
    rw [lcotEmbedding_def]
    exact ((measurable_circularQuantile ν₁).comp
      ((measurable_id.sub measurable_const).add measurable_const)).sub measurable_id
  have hemb2 : Measurable (lcotEmbedding ν₂) := by
    rw [lcotEmbedding_def]
    exact ((measurable_circularQuantile ν₂).comp
      ((measurable_id.sub measurable_const).add measurable_const)).sub measurable_id
  have hF_meas : Measurable (fun t : ℝ ↦
      dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2) :=
    ((hmk.comp hemb1).dist (hmk.comp hemb2)).pow_const 2
  have hcongr : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dist (lcotEmbeddingGen μ₀ ν₁ (circularMean ν₁ - 1 / 2) (angleParam z) : UnitAddCircle)
        (lcotEmbeddingGen μ₀ ν₂ (circularMean ν₂ - 1 / 2) (angleParam z) : UnitAddCircle) ^
          (2 : ℝ) =
      dist (lcotEmbedding ν₁ (angleParam z) : UnitAddCircle)
        (lcotEmbedding ν₂ (angleParam z) : UnitAddCircle) ^ 2 := fun z ↦ by
    have he1 : lcotEmbeddingGen μ₀ ν₁ (circularMean ν₁ - 1 / 2) (angleParam z) =
        lcotEmbedding ν₁ (angleParam z) := by
      rw [lcotEmbeddingGen_apply, hcdf _ (angleParam_mem_Ico z), lcotEmbedding_apply]
      congr 1; congr 1; ring
    have he2 : lcotEmbeddingGen μ₀ ν₂ (circularMean ν₂ - 1 / 2) (angleParam z) =
        lcotEmbedding ν₂ (angleParam z) := by
      rw [lcotEmbeddingGen_apply, hcdf _ (angleParam_mem_Ico z), lcotEmbedding_apply]
      congr 1; congr 1; ring
    rw [he1, he2, Real.rpow_two]
  have hint : (∫ z, dist
        (lcotEmbeddingGen μ₀ ν₁ (circularMean ν₁ - 1 / 2) (angleParam z) : UnitAddCircle)
        (lcotEmbeddingGen μ₀ ν₂ (circularMean ν₂ - 1 / 2) (angleParam z) : UnitAddCircle) ^
          (2 : ℝ) ∂μ₀) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
      ← integral_map measurable_angleParam.aemeasurable hF_meas.aestronglyMeasurable,
      map_angleParam_uniformSphereMeasure, restrict_Ico_zero_one_eq_restrict_Ioo]
  have h12 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
  rw [lcotDist_def, lcot2_def, Real.sqrt_eq_rpow, hint, h12]

/-! ## 3. Stiefel Manifold `V₂(ℝᵈ)`, Uniform Measure, Great Circles, LSSOT, and SSW -/

/-- Homeomorphism identifying the canonical two-frame Stiefel manifold
`TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2` with the `d × 2` orthonormal-column matrix model
`Matrix.stiefelMatrixSet (Fin d) (Fin 2)`. -/
noncomputable def stiefelTwoMatrixHomeomorph (d : ℕ) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ≃ₜ Matrix.stiefelMatrixSet (Fin d) (Fin 2) where
  toFun U := ⟨Matrix.of fun i j ↦ (U.1 j) i, by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext j k
    have horth := orthonormal_iff_ite.mp (TauCeti.mem_stiefel_iff.mp U.2) j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, mul_comm] using horth⟩
  invFun Q := ⟨fun j ↦ WithLp.toLp 2 (fun i ↦ Q.1 i j), by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
    intro j k
    have hQ := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp
      (Matrix.mem_stiefelMatrixSet_iff.mp Q.2)) j) k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, mul_comm] using hQ⟩
  left_inv U := by ext j i; rfl
  right_inv Q := by ext i j; rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_matrix fun i j ↦
        (PiLp.continuous_apply 2 _ i).comp ((continuous_apply j).comp continuous_subtype_val)) _
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_pi fun j ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          (continuous_pi fun i ↦
            (continuous_apply_apply (ρ := fun _ : Fin d ↦ fun _ : Fin 2 ↦ ℝ) i j).comp
              continuous_subtype_val)) _

/-- Definitional column-entry formula for `stiefelTwoMatrixHomeomorph`. -/
@[simp, grind =]
theorem coe_stiefelTwoMatrixHomeomorph_apply (d : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (i : Fin d) (j : Fin 2) :
    (stiefelTwoMatrixHomeomorph d U : Matrix (Fin d) (Fin 2) ℝ) i j = (U.1 j) i := by
  change Matrix.of (fun i j ↦ (U.1 j) i) i j = (U.1 j) i; simp

/-- Inverse entry formula for `stiefelTwoMatrixHomeomorph`. -/
@[simp, grind =]
theorem coe_stiefelTwoMatrixHomeomorph_symm_apply (d : ℕ)
    (Q : Matrix.stiefelMatrixSet (Fin d) (Fin 2)) (j : Fin 2) (i : Fin d) :
    ((stiefelTwoMatrixHomeomorph d).symm Q).1 j i = Q.1 i j := by
  change (WithLp.toLp 2 (fun i ↦ Q.1 i j) : EuclideanSpace ℝ (Fin d)) i = Q.1 i j; rfl

/-- Canonical projection from `O(d)` onto `V₂(ℝᵈ)` extracting the first two orthonormal columns.
-/
noncomputable def orthogonalToStiefelTwo {d : ℕ} (hd : 2 ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 :=
  ⟨fun j : Fin 2 ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.castLE hd j) 1), by
    rw [TauCeti.mem_stiefel_iff]
    have hb : Orthonormal ℝ
        (fun j : Fin 2 ↦ (EuclideanSpace.single (Fin.castLE hd j) (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))) := by
      rw [orthonormal_iff_ite]; intro j k
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
      simp [Fin.castLE_inj, eq_comm]
    exact (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.orthonormal_comp_iff.mpr
      hb⟩

/-- Definitional expansion of `orthogonalToStiefelTwo`. -/
theorem orthogonalToStiefelTwo_def {d : ℕ} (hd : 2 ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (orthogonalToStiefelTwo hd g : Fin 2 → EuclideanSpace ℝ (Fin d)) =
      fun j : Fin 2 ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv g
          (EuclideanSpace.single (Fin.castLE hd j) 1) := by rfl

/-- Column evaluation of `orthogonalToStiefelTwo`. -/
@[simp, grind =]
theorem coe_orthogonalToStiefelTwo_apply {d : ℕ} (hd : 2 ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin 2) :
    (orthogonalToStiefelTwo hd g).1 j =
      Matrix.UnitaryGroup.toLinearIsometryEquiv g
        (EuclideanSpace.single (Fin.castLE hd j) 1) := by rfl

/-- Continuity of `orthogonalToStiefelTwo`. -/
@[fun_prop]
theorem continuous_orthogonalToStiefelTwo {d : ℕ} (hd : 2 ≤ d) :
    Continuous (orthogonalToStiefelTwo hd) := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  have heq : (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (EuclideanSpace.single (Fin.castLE hd j) 1)) =
      fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ).col (Fin.castLE hd j)) :
          EuclideanSpace ℝ (Fin d)) :=
    funext fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_single g (Fin.castLE hd j)
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦
      (continuous_apply_apply (ρ := fun _ : Fin d ↦ fun _ : Fin d ↦ ℝ) i (Fin.castLE hd j)).comp
        continuous_subtype_val)

/-- Surjectivity of `orthogonalToStiefelTwo`: every orthonormal two-frame in `ℝᵈ` (`2 ≤ d`)
extends to an orthogonal `d × d` matrix. -/
theorem orthogonalToStiefelTwo_surjective {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (orthogonalToStiefelTwo hd) := by
  intro U
  let s : Set (Fin d) := Set.range (Fin.castLE hd)
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ if hi : i.1 < 2 then U.1 ⟨i.1, hi⟩ else 0
  have hv_apply : ∀ j : Fin 2, v (Fin.castLE hd j) = U.1 j := fun j ↦ by
    dsimp [v]; split_ifs with hi
    · rfl
    · exact absurd j.2 hi
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨j, rfl⟩⟩ ⟨_, ⟨k, rfl⟩⟩
    change ⟪v (Fin.castLE hd j), v (Fin.castLE hd k)⟫_ℝ = _
    rw [hv_apply j, hv_apply k]
    have horth := orthonormal_iff_ite.mp (TauCeti.mem_stiefel_iff.mp U.2) j k
    split_ifs with hsub
    · have hjk : j = k := Fin.castLE_injective hd (congr_arg Subtype.val hsub)
      simpa [hjk] using horth
    · have hjk : j ≠ k := fun h ↦ hsub (Subtype.ext (congr_arg (Fin.castLE hd) h))
      simpa [hjk] using horth
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).trans (Fintype.card_fin d).symm)
  let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).repr.symm.trans b.repr.symm
  obtain ⟨g, hg⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective L
  refine ⟨g, ?_⟩
  ext j i
  rw [coe_orthogonalToStiefelTwo_apply, hg]
  have hsingle : (EuclideanSpace.basisFun (Fin d) ℝ).repr.symm
      (EuclideanSpace.single (Fin.castLE hd j) 1) =
      EuclideanSpace.single (Fin.castLE hd j) 1 := by simp
  have hb_single : b.repr.symm (EuclideanSpace.single (Fin.castLE hd j) 1) =
      b (Fin.castLE hd j) := by simp
  change (L (EuclideanSpace.single (Fin.castLE hd j) 1)) i = U.1 j i
  dsimp [L]
  rw [hsingle, hb_single, hb (Fin.castLE hd j) ⟨j, rfl⟩, hv_apply]

/-- Normalized `O(d)`-invariant uniform probability measure `σ` on `V₂(ℝᵈ)` (`2 ≤ d`). -/
noncomputable def stiefelUniformMeasure (d : ℕ) (hd : 2 ≤ d) :
    Measure (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :=
  ((TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ •
    TauCeti.orthogonalGroupMeasure d).map (orthogonalToStiefelTwo hd)

/-- Definitional expansion of `stiefelUniformMeasure`. -/
theorem stiefelUniformMeasure_def (d : ℕ) (hd : 2 ≤ d) :
    stiefelUniformMeasure d hd =
      ((TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ •
        TauCeti.orthogonalGroupMeasure d).map (orthogonalToStiefelTwo hd) := by rfl

private theorem orthogonalGroupMeasure_univ_ne_zero (d : ℕ) :
    TauCeti.orthogonalGroupMeasure d Set.univ ≠ 0 := fun h ↦ by
  have hpos := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `stiefelUniformMeasure d hd` is a probability measure. -/
instance instIsProbabilityMeasureStiefelUniformMeasure (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (stiefelUniformMeasure d hd) := by
  rw [stiefelUniformMeasure_def]
  have _ : IsProbabilityMeasure
      ((TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure d) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero d) (measure_ne_top _ _)⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_orthogonalToStiefelTwo hd).measurable.aemeasurable).mpr inferInstance

/-- Left action of `O(d)` on `V₂(ℝᵈ)` by simultaneous orthogonal transformation of both frame
vectors. -/
noncomputable def stiefelLeftAction {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 :=
  ⟨fun j ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g (U.1 j),
    TauCeti.mem_stiefel_iff.mpr <|
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.orthonormal_comp_iff.mpr
        (TauCeti.mem_stiefel_iff.mp U.2)⟩

/-- Column evaluation of `stiefelLeftAction`. -/
@[simp, grind =]
theorem coe_stiefelLeftAction_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (j : Fin 2) :
    (stiefelLeftAction g U).1 j = Matrix.UnitaryGroup.toLinearIsometryEquiv g (U.1 j) := by rfl

/-- Continuity of `stiefelLeftAction g`. -/
@[fun_prop]
theorem continuous_stiefelLeftAction {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    Continuous (stiefelLeftAction g) :=
  Continuous.subtype_mk
    (continuous_pi fun j ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.comp
        ((continuous_apply j).comp continuous_subtype_val)) _

/-- Left `O(d)`-invariance of `stiefelUniformMeasure`. -/
theorem map_leftAction_stiefelUniformMeasure {d : ℕ} (hd : 2 ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (stiefelUniformMeasure d hd).map (stiefelLeftAction g) = stiefelUniformMeasure d hd := by
  let μO : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
    (TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure d
  have _ : μO.IsMulLeftInvariant := by dsimp [μO]; infer_instance
  rw [stiefelUniformMeasure_def,
    Measure.map_map (continuous_stiefelLeftAction g).measurable
      (continuous_orthogonalToStiefelTwo hd).measurable]
  have hcomp : stiefelLeftAction g ∘ orthogonalToStiefelTwo hd =
      orthogonalToStiefelTwo hd ∘ (g * ·) := funext fun h ↦ by ext j i; simp
  change μO.map (stiefelLeftAction g ∘ orthogonalToStiefelTwo hd) =
    μO.map (orthogonalToStiefelTwo hd)
  rw [hcomp, ← Measure.map_map (continuous_orthogonalToStiefelTwo hd).measurable
    (measurable_const_mul g), map_mul_left_eq_self]

/-- Left invariance of `stiefelUniformMeasure` under any linear isometry equivalence of `ℝᵈ`. -/
theorem map_linearIsometryEquiv_stiefelUniformMeasure {d : ℕ} (hd : 2 ≤ d)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (stiefelUniformMeasure d hd).map
      (fun U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ↦
        (⟨fun j ↦ L (U.1 j), TauCeti.mem_stiefel_iff.mpr <|
          L.toLinearIsometry.orthonormal_comp_iff.mpr (TauCeti.mem_stiefel_iff.mp U.2)⟩ :
          TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)) =
      stiefelUniformMeasure d hd := by
  obtain ⟨g, hg⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective L
  have heq : (fun U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ↦
      (⟨fun j ↦ L (U.1 j), TauCeti.mem_stiefel_iff.mpr <|
        L.toLinearIsometry.orthonormal_comp_iff.mpr (TauCeti.mem_stiefel_iff.mp U.2)⟩ :
        TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)) = stiefelLeftAction g := by
    funext U; ext j i; simp [← hg]
  rw [heq]; exact map_leftAction_stiefelUniformMeasure hd g

/-- Every nonempty open subset of `V₂(ℝᵈ)` has positive `stiefelUniformMeasure` mass. -/
instance instIsOpenPosMeasureStiefelUniformMeasure (d : ℕ) (hd : 2 ≤ d) :
    (stiefelUniformMeasure d hd).IsOpenPosMeasure := by
  let μO : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
    (TauCeti.orthogonalGroupMeasure d Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure d
  have _ : μO.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul (TauCeti.orthogonalGroupMeasure d)
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (orthogonalGroupMeasure_univ_ne_zero d))
  refine ⟨fun V hV ⟨U, hU⟩ ↦ ?_⟩
  rw [stiefelUniformMeasure_def,
    Measure.map_apply (continuous_orthogonalToStiefelTwo hd).measurable hV.measurableSet]
  obtain ⟨g, rfl⟩ := orthogonalToStiefelTwo_surjective hd U
  exact IsOpen.measure_ne_zero μO (hV.preimage (continuous_orthogonalToStiefelTwo hd)) ⟨g, hU⟩

/-- `stiefelUniformMeasure d hd` has full topological support on `V₂(ℝᵈ)`. -/
@[simp, grind =]
theorem support_stiefelUniformMeasure (d : ℕ) (hd : 2 ≤ d) :
    (stiefelUniformMeasure d hd).support = Set.univ := Measure.support_eq_univ

/-- Coordinate operator `Uᵀ x = (⟪U[:,0], x⟫, ⟪U[:,1], x⟫) ∈ ℝ²` of a Stiefel frame `U`. -/
noncomputable def sliceTransposeApply {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪U.1 0, x⟫_ℝ, ⟪U.1 1, x⟫_ℝ]

/-- Definitional expansion of `sliceTransposeApply`. -/
theorem sliceTransposeApply_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    sliceTransposeApply U x = WithLp.toLp 2 ![⟪U.1 0, x⟫_ℝ, ⟪U.1 1, x⟫_ℝ] := by rfl

/-- First coordinate of `sliceTransposeApply U x`. -/
@[simp, grind =]
theorem sliceTransposeApply_apply_zero {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : EuclideanSpace ℝ (Fin d)) : sliceTransposeApply U x 0 = ⟪U.1 0, x⟫_ℝ := by rfl

/-- Second coordinate of `sliceTransposeApply U x`. -/
@[simp, grind =]
theorem sliceTransposeApply_apply_one {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : EuclideanSpace ℝ (Fin d)) : sliceTransposeApply U x 1 = ⟪U.1 1, x⟫_ℝ := by rfl

/-- `sliceTransposeApply U` maps `0` to `0`. -/
@[simp, grind =]
theorem sliceTransposeApply_zero {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    sliceTransposeApply U 0 = 0 := by ext i; fin_cases i <;> simp

/-- Isometric synthesis operator `U z = z₀ U[:,0] + z₁ U[:,1] ∈ ℝᵈ` of a Stiefel frame `U`. -/
noncomputable def sliceApply {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin d) := z 0 • U.1 0 + z 1 • U.1 1

/-- Definitional expansion of `sliceApply`. -/
theorem sliceApply_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (z : EuclideanSpace ℝ (Fin 2)) : sliceApply U z = z 0 • U.1 0 + z 1 • U.1 1 := by rfl

/-- `sliceApply U` maps `0` to `0`. -/
@[simp, grind =]
theorem sliceApply_zero {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    sliceApply U 0 = 0 := by simp [sliceApply_def]

/-- Scalar homogeneity of `sliceApply U`. -/
theorem sliceApply_smul {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : sliceApply U (c • z) = c • sliceApply U z := by
  simp [sliceApply_def, smul_add, mul_smul]

/-- Adjointness `⟪U z, x⟫ = ⟪z, Uᵀ x⟫` between `sliceApply` and `sliceTransposeApply`. -/
theorem inner_sliceApply_left {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (z : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪sliceApply U z, x⟫_ℝ = ⟪z, sliceTransposeApply U x⟫_ℝ := by
  rw [sliceApply_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    PiLp.inner_apply z (sliceTransposeApply U x), Fin.sum_univ_two]
  simp [mul_comm]

/-- Two-dimensional subspace `H(U) = span{U[:,0], U[:,1]} ⊆ ℝᵈ` spanned by `U`. -/
noncomputable def slicePlane {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range U.1)

/-- Definitional expansion of `slicePlane`. -/
theorem slicePlane_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    slicePlane U = Submodule.span ℝ (Set.range U.1) := by rfl

/-- Orthogonal complement `U^⊥ = H(U)^⊥` of `slicePlane U` in `ℝᵈ`. -/
noncomputable def slicePerp {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (slicePlane U)ᗮ

/-- Definitional expansion of `slicePerp`. -/
theorem slicePerp_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    slicePerp U = (slicePlane U)ᗮ := by rfl

/-- Great circle `𝒮(U) = H(U) ∩ 𝕊^{d-1}` determined by a Stiefel two-frame `U`. -/
def greatCircle {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    (s : EuclideanSpace ℝ (Fin d)) ∈ slicePlane U}

/-- Definitional expansion of `greatCircle`. -/
theorem greatCircle_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    greatCircle U = {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (s : EuclideanSpace ℝ (Fin d)) ∈ slicePlane U} := by rfl

/-- Membership criterion for `greatCircle U`. -/
@[simp, grind =]
theorem mem_greatCircle_iff {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    s ∈ greatCircle U ↔ (s : EuclideanSpace ℝ (Fin d)) ∈ slicePlane U := by rfl

/-- `sliceApply U` preserves Euclidean norm: `‖U z‖ = ‖z‖`. -/
@[simp, grind =]
theorem norm_sliceApply_eq {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖sliceApply U z‖ = ‖z‖ := by
  obtain ⟨h0, h1, h01⟩ := TauCeti.mem_stiefel_two_iff.mp U.2
  have hsq : ‖sliceApply U z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sliceApply_def, norm_add_sq_real, norm_smul, norm_smul, h0, h1, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, h01, mul_zero, mul_zero, mul_zero, add_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  nlinarith [norm_nonneg (sliceApply U z), norm_nonneg z]

/-- `sliceTransposeApply U` is a left inverse to `sliceApply U`: `Uᵀ (U z) = z`. -/
@[simp, grind =]
theorem sliceTransposeApply_sliceApply {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (z : EuclideanSpace ℝ (Fin 2)) :
    sliceTransposeApply U (sliceApply U z) = z := by
  obtain ⟨h0, h1, h01⟩ := TauCeti.mem_stiefel_two_iff.mp U.2
  have h10 : ⟪U.1 1, U.1 0⟫_ℝ = 0 := by rwa [real_inner_comm]
  ext i; fin_cases i
  · change sliceTransposeApply U (sliceApply U z) 0 = z 0
    rw [sliceTransposeApply_apply_zero, sliceApply_def, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h0, h01]; ring
  · change sliceTransposeApply U (sliceApply U z) 1 = z 1
    rw [sliceTransposeApply_apply_one, sliceApply_def, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h1, h10]; ring

/-- Orthogonal projection norm identity `‖U Uᵀ x‖ = ‖Uᵀ x‖`. -/
theorem norm_sliceApply_sliceTransposeApply {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sliceApply U (sliceTransposeApply U x)‖ = ‖sliceTransposeApply U x‖ :=
  norm_sliceApply_eq U (sliceTransposeApply U x)

/-- Every vector of the form `sliceApply U z` lies in `slicePlane U`. -/
theorem sliceApply_mem_slicePlane {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) (z : EuclideanSpace ℝ (Fin 2)) :
    sliceApply U z ∈ slicePlane U := by
  rw [slicePlane_def, sliceApply_def]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Membership characterization of `slicePlane U` as the range of `sliceApply U`. -/
theorem mem_slicePlane_iff {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ slicePlane U ↔ ∃ z : EuclideanSpace ℝ (Fin 2), y = sliceApply U z := by
  refine ⟨fun hy ↦ ?_, fun ⟨z, h⟩ ↦ h ▸ sliceApply_mem_slicePlane U z⟩
  rw [slicePlane_def] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j, rfl⟩; fin_cases j
    · exact ⟨WithLp.toLp 2 ![1, 0], by simp [sliceApply_def]⟩
    · exact ⟨WithLp.toLp 2 ![0, 1], by simp [sliceApply_def]⟩
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, by simp [sliceApply_def, add_smul, add_add_add_comm]⟩
  · rintro c _ _ ⟨z, rfl⟩; exact ⟨c • z, (sliceApply_smul U c z).symm⟩

/-- On `slicePlane U`, `y = sliceApply U (sliceTransposeApply U y)`. -/
theorem eq_sliceApply_sliceTransposeApply_of_mem_slicePlane {d : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ slicePlane U) : sliceApply U (sliceTransposeApply U y) = y := by
  obtain ⟨z, rfl⟩ := mem_slicePlane_iff.mp hy; rw [sliceTransposeApply_sliceApply]

/-- A vector belongs to `slicePerp U` if and only if `sliceTransposeApply U x = 0`. -/
@[simp, grind =]
theorem mem_slicePerp_iff {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ slicePerp U ↔ sliceTransposeApply U x = 0 := by
  rw [slicePerp_def, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · ext i; fin_cases i
    · exact h (U.1 0) (by rw [slicePlane_def]; exact Submodule.subset_span ⟨0, rfl⟩)
    · exact h (U.1 1) (by rw [slicePlane_def]; exact Submodule.subset_span ⟨1, rfl⟩)
  · obtain ⟨z, rfl⟩ := mem_slicePlane_iff.mp hy; rw [inner_sliceApply_left, h, inner_zero_right]

/-- Reference basepoint `(1, 0)` on the unit circle in `ℝ²`, used as the totalized value of
`sliceCoordProj` on the measure-zero orthogonal subspace `U^⊥`. -/
noncomputable def defaultCirclePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional expansion of `defaultCirclePoint`. -/
theorem defaultCirclePoint_def :
    defaultCirclePoint = ⟨EuclideanSpace.single 0 1, by simp⟩ := by rfl

/-- Underlying vector of `defaultCirclePoint`. -/
@[simp, grind =]
theorem coe_defaultCirclePoint :
    (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by rfl

/-- Normalized coordinate slice projection `P^U(x) = Uᵀ x / ‖Uᵀ x‖ ∈ 𝕊¹` for `Uᵀ x ≠ 0`,
totalized by `defaultCirclePoint` when `Uᵀ x = 0`. -/
noncomputable def sliceCoordProj {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  classical
  exact if h : sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) = 0 then defaultCirclePoint
  else ⟨‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))‖⁻¹ •
      sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)),
    by simp [norm_smul, norm_eq_zero.not.mpr h]⟩

/-- Definitional expansion of `sliceCoordProj`. -/
theorem sliceCoordProj_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sliceCoordProj U x = (by
      classical
      exact if h : sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) = 0 then
        defaultCirclePoint
      else ⟨‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))‖⁻¹ •
          sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)),
        by simp [norm_smul, norm_eq_zero.not.mpr h]⟩) := by rfl

/-- On `sliceTransposeApply U x = 0`, `sliceCoordProj U x` evaluates to `defaultCirclePoint`. -/
@[simp, grind =]
theorem sliceCoordProj_of_eq_zero {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (h : sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) = 0) :
    sliceCoordProj U x = defaultCirclePoint := by rw [sliceCoordProj_def]; simp [h]

/-- Outside `slicePerp U`, `(sliceCoordProj U x : ℝ²) = ‖Uᵀ x‖⁻¹ • Uᵀ x`. -/
theorem coe_sliceCoordProj_of_ne_zero {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (h : sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) ≠ 0) :
    (sliceCoordProj U x : EuclideanSpace ℝ (Fin 2)) =
      ‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))‖⁻¹ •
        sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) := by
  rw [sliceCoordProj_def]; simp [h]

/-- Joint Borel measurability of `(U, x) ↦ sliceCoordProj U x`. -/
theorem measurable_uncurry_sliceCoordProj {d : ℕ} :
    Measurable (Function.uncurry (sliceCoordProj (d := d))) := by
  let f : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ sliceTransposeApply p.1 (p.2 : EuclideanSpace ℝ (Fin d))
  have hf_cont : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Continuous.inner
        (((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    · exact Continuous.inner
        (((continuous_apply 1).comp continuous_subtype_val).comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
  have hS : MeasurableSet {p | f p = 0} := (isClosed_singleton.preimage hf_cont).measurableSet
  have hval : Measurable (fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (sliceCoordProj p.1 p.2 : EuclideanSpace ℝ (Fin 2))) := by
    have heq : (fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (sliceCoordProj p.1 p.2 : EuclideanSpace ℝ (Fin 2))) =
        {p | f p = 0}.piecewise (fun _ ↦ (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)))
          (fun p ↦ ‖f p‖⁻¹ • f p) := by
      funext p
      by_cases hp : f p = 0
      · simp [Set.piecewise, hp, f]
      · simp [Set.piecewise, hp, f, coe_sliceCoordProj_of_ne_zero hp]
    rw [heq]
    exact Measurable.piecewise hS measurable_const
      (hf_cont.measurable.norm.inv.smul hf_cont.measurable)
  exact hval.subtype_mk

/-- Borel measurability of `sliceCoordProj U` for each fixed frame `U`. -/
@[fun_prop]
theorem measurable_sliceCoordProj {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    Measurable (sliceCoordProj U) :=
  measurable_uncurry_sliceCoordProj.comp (measurable_const.prodMk measurable_id)

/-- Ambient great-circle projection `𝒫¹_{𝒮(U)}(x) = ‖Uᵀ x‖⁻¹ • U (Uᵀ x) ∈ ℝᵈ`. -/
noncomputable def greatCircleProj1 {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
  ‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))‖⁻¹ •
    sliceApply U (sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `greatCircleProj1`. -/
theorem greatCircleProj1_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    greatCircleProj1 U x = ‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))‖⁻¹ •
      sliceApply U (sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))) := by rfl

/-- Outside `slicePerp U`, `greatCircleProj1 U x` equals `sliceApply U (sliceCoordProj U x)`. -/
theorem greatCircleProj1_eq_sliceApply_sliceCoordProj {d : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin d)) ∉ slicePerp U) :
    greatCircleProj1 U x = sliceApply U (sliceCoordProj U x : EuclideanSpace ℝ (Fin 2)) := by
  rw [greatCircleProj1_def, coe_sliceCoordProj_of_ne_zero (mt mem_slicePerp_iff.mpr hx),
    sliceApply_smul]

/-- Outside `slicePerp U`, `greatCircleProj1 U x` has unit Euclidean norm. -/
theorem norm_greatCircleProj1 {d : ℕ} {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin d)) ∉ slicePerp U) : ‖greatCircleProj1 U x‖ = 1 := by
  rw [greatCircleProj1_eq_sliceApply_sliceCoordProj hx, norm_sliceApply_eq]; simp

/-- Outside `slicePerp U`, `greatCircleProj1 U x` belongs to `greatCircle U` and is the unique
minimizer over `y ∈ greatCircle U` of spherical geodesic distance `arccos ⟪x, y⟫`. -/
theorem greatCircleProj1_mem_and_unique_geodesic_minimizer {d : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin d)) ∉ slicePerp U) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨greatCircleProj1 U x, by simp [norm_greatCircleProj1 hx]⟩
    p ∈ greatCircle U ∧
      (∀ y ∈ greatCircle U,
        Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (p : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) ∧
      (∀ y ∈ greatCircle U,
        Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          Real.arccos ⟪(x : EuclideanSpace ℝ (Fin d)), (p : EuclideanSpace ℝ (Fin d))⟫_ℝ ↔
          y = p) := by
  intro p
  let xE : EuclideanSpace ℝ (Fin d) := x
  have hw_ne : sliceTransposeApply U xE ≠ 0 := mt mem_slicePerp_iff.mpr hx
  set w : EuclideanSpace ℝ (Fin 2) := sliceTransposeApply U xE
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hp_mem : p ∈ greatCircle U := by
    rw [mem_greatCircle_iff]; change greatCircleProj1 U x ∈ slicePlane U
    rw [greatCircleProj1_eq_sliceApply_sliceCoordProj hx]; exact sliceApply_mem_slicePlane U _
  have hp_eq : (p : EuclideanSpace ℝ (Fin d)) = sliceApply U (‖w‖⁻¹ • w) := by
    change greatCircleProj1 U x = _; rw [greatCircleProj1_def, sliceApply_smul]
  have hp_inner : ⟪xE, (p : EuclideanSpace ℝ (Fin d))⟫_ℝ = ‖w‖ := by
    rw [real_inner_comm, hp_eq, inner_sliceApply_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  have hinner_le : ∀ y ∈ greatCircle U, ⟪xE, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤ ‖w‖ ∧
      (⟪xE, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = ‖w‖ ↔ y = p) := fun y hy ↦ by
    let z : EuclideanSpace ℝ (Fin 2) := sliceTransposeApply U (y : EuclideanSpace ℝ (Fin d))
    have hy_eq : (y : EuclideanSpace ℝ (Fin d)) = sliceApply U z :=
      (eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hy).symm
    have hz_norm : ‖z‖ = 1 := by
      have h1 : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      rwa [hy_eq, norm_sliceApply_eq] at h1
    have hxy : ⟪xE, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪z, w⟫_ℝ := by
      rw [real_inner_comm, hy_eq, inner_sliceApply_left]
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw_ne]
    have hdiff : ‖z - ‖w‖⁻¹ • w‖ ^ 2 = 2 - 2 * (‖w‖⁻¹ * ⟪z, w⟫_ℝ) := by
      rw [norm_sub_sq_real, hz_norm, hunit, real_inner_smul_right]; ring
    have hzw_le : ⟪z, w⟫_ℝ ≤ ‖w‖ := by
      have h0 : 0 ≤ 2 - 2 * (‖w‖⁻¹ * ⟪z, w⟫_ℝ) := hdiff ▸ sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_left (show ‖w‖⁻¹ * ⟪z, w⟫_ℝ ≤ 1 by linarith) hw_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, mul_one] at h2
    rw [hxy]; refine ⟨hzw_le, ⟨fun heq ↦ ?_, ?_⟩⟩
    · have hsq0 : ‖z - ‖w‖⁻¹ • w‖ ^ 2 = 0 := by
        rw [hdiff, heq, inv_mul_cancel₀ hw_pos.ne']; ring
      have hzeq : z = ‖w‖⁻¹ • w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
      ext i; rw [hy_eq, hzeq, hp_eq]
    · rintro rfl; rw [← hxy, hp_inner]
  refine ⟨hp_mem, fun y hy ↦ ?_, fun y hy ↦ ⟨fun harc ↦ ?_, fun h ↦ by subst h; exact le_rfl⟩⟩
  · change Real.arccos ⟪xE, (p : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤ _
    rw [hp_inner]; exact Real.arccos_le_arccos (hinner_le y hy).1
  · have heq_arc : Real.arccos ⟪xE, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        Real.arccos ⟪xE, (p : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
      le_antisymm harc (Real.arccos_le_arccos (hp_inner ▸ (hinner_le y hy).1))
    have hbnd : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        -1 ≤ ⟪xE, (q : EuclideanSpace ℝ (Fin d))⟫_ℝ ∧
          ⟪xE, (q : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤ 1 := fun q ↦ by
      have h := abs_real_inner_le_norm xE (q : EuclideanSpace ℝ (Fin d))
      have hnx : ‖xE‖ = 1 := norm_eq_of_mem_sphere x
      rwa [hnx, norm_eq_of_mem_sphere q, mul_one, abs_le] at h
    have hc := congr_arg Real.cos heq_arc
    rw [Real.cos_arccos (hbnd y).1 (hbnd y).2, Real.cos_arccos (hbnd p).1 (hbnd p).2,
      hp_inner] at hc
    exact (hinner_le y hy).2.mp hc

/-- Pushforward measure `P^U_# ν` on `𝕊¹` of a measure `ν` on `𝕊^{d-1}` along `sliceCoordProj U`.
-/
noncomputable def slicePushforward {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ν.map (sliceCoordProj U)

/-- Definitional expansion of `slicePushforward`. -/
theorem slicePushforward_def {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    slicePushforward U ν = ν.map (sliceCoordProj U) := by rfl

/-- `slicePushforward U ν` is finite whenever `ν` is finite. -/
instance instIsFiniteMeasureSlicePushforward {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (slicePushforward U ν) := by
  rw [slicePushforward_def]; exact Measure.isFiniteMeasure_map ν (sliceCoordProj U)

/-- `slicePushforward U ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureSlicePushforward {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (slicePushforward U ν) := by
  rw [slicePushforward_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sliceCoordProj U).aemeasurable).mpr
    inferInstance

/-- Linear Spherical Sliced Optimal Transport (LSSOT) embedding
`ν̂^S(x, U) = F_{P^U_# ν}⁻¹(angleParam(P^U x) - 𝔼(P^U_# ν) + 1 / 2)`. -/
noncomputable def lssotEmbedding {d : ℕ}
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) : ℝ :=
  circularQuantile (slicePushforward U ν)
    (angleParam (sliceCoordProj U x) - circularMean (slicePushforward U ν) + 1 / 2)

/-- Definitional expansion of `lssotEmbedding`. -/
theorem lssotEmbedding_def {d : ℕ}
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    lssotEmbedding ν = fun x U ↦ circularQuantile (slicePushforward U ν)
      (angleParam (sliceCoordProj U x) - circularMean (slicePushforward U ν) + 1 / 2) := by rfl

/-- Pointwise evaluation of `lssotEmbedding`. -/
@[simp, grind =]
theorem lssotEmbedding_apply {d : ℕ}
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    lssotEmbedding ν x U = circularQuantile (slicePushforward U ν)
      (angleParam (sliceCoordProj U x) - circularMean (slicePushforward U ν) + 1 / 2) := by rfl

/-- Linear Spherical Sliced Optimal Transport discrepancy `LSSOT₂(ν₁, ν₂)` on `𝕊^{d-1}`
(`2 ≤ d`). -/
noncomputable def lssot2 {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : ℝ :=
  Real.sqrt (∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2
    ∂stiefelUniformMeasure d hd)

/-- Definitional expansion of `lssot2`. -/
theorem lssot2_def {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    lssot2 hd ν₁ ν₂ = Real.sqrt (∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2
      ∂stiefelUniformMeasure d hd) := by rfl

/-- Spherical Sliced Wasserstein discrepancy `SSW_p(μ, ν)` on `𝕊^{d-1}` (`2 ≤ d`). -/
noncomputable def ssw {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : ℝ :=
  (∫ U, cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p
    ∂stiefelUniformMeasure d hd) ^ (1 / p)

/-- Definitional expansion of `ssw`. -/
theorem ssw_def {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ssw hd p μ ν = (∫ U, cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p
      ∂stiefelUniformMeasure d hd) ^ (1 / p) := by rfl

end Papers.arxiv_2411_06055
