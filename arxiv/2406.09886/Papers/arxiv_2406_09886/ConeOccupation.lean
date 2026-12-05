module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2406_09886.ArcsineLaw
public import Papers.arxiv_2406_09886.Sampling
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cone Occupation Time Moments of Multidimensional Brownian Motion

This module formalizes the unnumbered Remark following Proposition 1 (lines 272–274 of
`occupation_time.tex`) in Aurzada–Döring–Pitters
(`arXiv:2406.09886`), under standard Lean axioms:

> The $m$-th moment of the occupation time of a $d$-dimensional Brownian motion in a cone $C$
> equals (up to $t^m$) the probability that the corresponding $d$-dimensional Laplace random walk
> stays in $C$ up to time $m$.

## Main declarations

- `Papers.«arxiv-2406.09886».euclideanBrownian`: `EuclideanSpace ℝ ι`-valued Brownian motion
  formed from an `ι`-indexed independent Brownian coordinate family `W`.
- `Papers.«arxiv-2406.09886».indepBrownianMod`: everywhere-continuous, jointly measurable
  coordinate modification of `IsIndepBrownian W P`.
- `Papers.«arxiv-2406.09886».multivarLaplaceStepLaw`: the $d$-dimensional Laplace random-walk step
  distribution `(expMeasure 1).bind (fun e ↦ (Measure.pi fun _ ↦ gaussianReal 0 e.toNNReal).map
  (WithLp.toLp 2))` on `EuclideanSpace ℝ ι`.
- `Papers.«arxiv-2406.09886».hasLaw_multivarLaplaceWalk_increments`: sampled Brownian increments
  at exponential partial-sum times `T_k = ∑_{i < k} E_i` are i.i.d. with law
  `multivarLaplaceStepLaw ι`.
- `Papers.«arxiv-2406.09886».cone_occupation_moment_eq_persistence`,
  `Papers.«arxiv-2406.09886».cone_occupation_moment_eq_infinitePi_persistence`, and
  `Papers.«arxiv-2406.09886».convexCone_occupation_moment_eq_persistence`: Remark at lines
  272–274 equating `𝔼[(∫_0^t 1_{W_s ∈ C} ds)^m]` to `t^m * ℙ(S_1 ∈ C, ..., S_m ∈ C)`.
- `Papers.«arxiv-2406.09886».posOrthant_multivarLaplaceStepLaw`,
  `Papers.«arxiv-2406.09886».posOrthant_occupation_moment_piGluedWienerProcess`,
  `Papers.«arxiv-2406.09886».posQuadrant_occupation_moment_one_piGluedWienerProcess`, and
  `Papers.«arxiv-2406.09886».nonCone_unitBall_occupation_moment_fails`: explicit positive-orthant
  witness on `piGluedWienerProcess` and sharpness counterexample for the non-cone unit ball.

## Source correspondence

- `occupation_time.tex`: Section 1, Remark at lines 272–274.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset TopologicalSpace
open TauCeti (orderStatistic orderStatistic_def measurable_orderStatistic)
open TauCeti.Probability (uniformMeasure uniformMeasure_eq_smul ae_pos_gammaMeasure
  iIndepFun_eval_infinitePi)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_09886

private lemma sum_filter_lt_eq_range {M : Type*} [AddCommMonoid M] {n k : ℕ} (hkn : k ≤ n)
    (f : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f i.val = ∑ r ∈ Finset.range k, f r :=
  Finset.sum_nbij (fun i : Fin n ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (by simpa using hi))
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hkn⟩,
      by simp [Finset.mem_range.mp hr], rfl⟩)
    (fun _ _ ↦ rfl)

private lemma measurableSet_forall_mem {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {𝓧 : Type*} [MeasurableSpace 𝓧] {f : ι → α → 𝓧} (hf : ∀ i, Measurable (f i))
    {C : Set 𝓧} (hC : MeasurableSet C) : MeasurableSet {x : α | ∀ i, f i x ∈ C} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ hf i hC

/-! ### 1. Euclidean Brownian motion, continuous modification, and cone scaling invariance -/

section EuclideanBrownian

/-- `EuclideanSpace ℝ ι`-valued Brownian motion induced by an `ι`-indexed family of processes `W`.
-/
noncomputable def euclideanBrownian {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ W i t ω)

/-- Unfolding identity for `euclideanBrownian`. -/
theorem euclideanBrownian_def {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    euclideanBrownian W t ω = WithLp.toLp 2 (fun i ↦ W i t ω) := rfl

/-- Coordinate evaluation of `euclideanBrownian`. -/
@[simp]
theorem euclideanBrownian_apply {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : ι) :
    euclideanBrownian W t ω i = W i t ω := rfl

/-- When all coordinates vanish at `t = 0`, `euclideanBrownian W 0 ω = 0`. -/
theorem euclideanBrownian_zero {ι Ω : Type*} {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : ∀ i, W i 0 ω = 0) : euclideanBrownian W 0 ω = 0 := by
  ext i; simp [h0 i]

/-- Coordinatewise path continuity implies continuity of `t ↦ euclideanBrownian W t ω`. -/
theorem continuous_euclideanBrownian {ι Ω : Type*} [Finite ι] {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) :
    Continuous (fun t ↦ euclideanBrownian W t ω) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i ↦ hcont i)

/-- Coordinatewise marginal measurability implies measurability of `euclideanBrownian W t`. -/
theorem measurable_euclideanBrownian_eval {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} (hmeas : ∀ i t, Measurable (W i t)) (t : ℝ≥0) :
    Measurable (fun ω ↦ euclideanBrownian W t ω) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp (Measurable.of_eval fun i ↦ hmeas i t)

/-- Joint measurability of `(ω, t) ↦ euclideanBrownian W t ω` when coordinates are measurable in
`ω` and continuous in `t`. -/
theorem measurable_uncurry_euclideanBrownian {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} (hmeas : ∀ i t, Measurable (W i t))
    (hcont : ∀ i ω, Continuous (fun t ↦ W i t ω)) :
    Measurable (fun p : Ω × ℝ≥0 ↦ euclideanBrownian W p.2 p.1) :=
  measurable_uncurry_of_continuous (measurable_euclideanBrownian_eval hmeas)
    fun ω ↦ continuous_euclideanBrownian fun i ↦ hcont i ω

/-- Coordinatewise everywhere-continuous, jointly measurable modification of `IsIndepBrownian W P`.
-/
noncomputable def indepBrownianMod {ι Ω : Type*} [MeasurableSpace Ω]
    (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (i : ι) : ℝ≥0 → Ω → ℝ :=
  brownianMod (W i) P

/-- `indepBrownianMod W P` vanishes identically at time `0`. -/
theorem indepBrownianMod_zero {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (i : ι) (ω : Ω) :
    indepBrownianMod W P i 0 ω = 0 :=
  brownianMod_zero (hW.coord_isBrownianReal i) ω

/-- Every sample path of `indepBrownianMod W P i` is continuous. -/
theorem continuous_indepBrownianMod {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (i : ι) (ω : Ω) :
    Continuous (fun t ↦ indepBrownianMod W P i t ω) :=
  continuous_brownianMod (hW.coord_isBrownianReal i) ω

/-- Every coordinate marginal `indepBrownianMod W P i t` is measurable. -/
theorem measurable_indepBrownianMod_eval {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (i : ι) (t : ℝ≥0) :
    Measurable (indepBrownianMod W P i t) :=
  measurable_brownianMod_eval (hW.coord_isBrownianReal i) t

/-- On finite index types `ι`, `euclideanBrownian (indepBrownianMod W P)` is indistinguishable from
`euclideanBrownian W`. -/
theorem euclideanBrownian_indepBrownianMod_ae_eq_all {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) :
    ∀ᵐ ω ∂P, ∀ t, euclideanBrownian (indepBrownianMod W P) t ω = euclideanBrownian W t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ι, ∀ t : ℝ≥0, indepBrownianMod W P i t ω = W i t ω :=
    ae_all_iff.mpr fun i ↦ brownianMod_ae_eq_all (hW.coord_isBrownianReal i)
  filter_upwards [hall] with ω hω t
  ext i
  exact hω i t

/-- `indepBrownianMod W P` is again an `IsIndepBrownian` family under `P`. -/
theorem isIndepBrownian_indepBrownianMod {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) :
    IsIndepBrownian (indepBrownianMod W P) P := by
  have _ : IsProbabilityMeasure P := hW.toIsIndepPreBrownian.isProbabilityMeasure
  refine ⟨⟨inferInstance, fun i ↦ (isBrownianReal_brownianMod
      (hW.coord_isBrownianReal i)).toIsPreBrownianReal, ?_⟩,
    fun i ↦ Filter.Eventually.of_forall (continuous_indepBrownianMod hW i)⟩
  refine hW.toIsIndepPreBrownian.iIndepFun.congr fun i ↦ ?_
  filter_upwards [brownianMod_ae_eq_all (hW.coord_isBrownianReal i)] with ω hω
  exact (funext hω).symm

/-- Brownian scaling preserves `IsIndepPreBrownian`. -/
theorem isIndepPreBrownian_smul {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsIndepPreBrownian (fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω) P := by
  refine ⟨hW.isProbabilityMeasure, fun i ↦ (hW.coord i).smul hc, ?_⟩
  exact hW.iIndepFun.comp (fun _ f s ↦ (√(c : ℝ))⁻¹ * f (c * s))
    fun _ ↦ Measurable.of_eval fun s ↦ measurable_const.mul (measurable_pi_apply (c * s))

/-- Brownian scaling preserves `IsIndepBrownian`. -/
theorem isIndepBrownian_smul {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsIndepBrownian (fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω) P :=
  ⟨isIndepPreBrownian_smul hW.toIsIndepPreBrownian hc,
    fun i ↦ ((hW.coord_isBrownianReal i).smul hc).cont⟩

private lemma hasLaw_eval_matrix_of_isIndepPreBrownian {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (I : Finset ℝ≥0) :
    HasLaw (fun ω (i : ι) (t : I) ↦ W i t ω)
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.BrownianReal.projectiveFamily I) P := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hind : iIndepFun (fun i ω (t : I) ↦ W i t ω) P :=
    hW.iIndepFun.comp (fun _ f (t : I) ↦ f t.1)
      fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  exact hind.hasLaw_pi fun i ↦ (hW.coord i).hasLaw I

private lemma measure_euclideanBrownian_mem_cone_scale {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) {C : Set (EuclideanSpace ℝ ι)} (hC_meas : MeasurableSet C)
    (hC_cone : ∀ ⦃r : ℝ⦄ ⦃x : EuclideanSpace ℝ ι⦄, 0 < r → x ∈ C → r • x ∈ C)
    {m : ℕ} (a : Fin m → ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    P {ω | ∀ k : Fin m, euclideanBrownian W (a k) ω ∈ C} =
      P {ω | ∀ k : Fin m, euclideanBrownian W (c * a k) ω ∈ C} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let I : Finset ℝ≥0 := Finset.univ.image a
  let φ : (ι → I → ℝ) → Fin m → EuclideanSpace ℝ ι := fun M k ↦
    WithLp.toLp 2 (fun i ↦ M i ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
  have hφ : Measurable φ := Measurable.of_eval fun k ↦
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦
        (measurable_pi_apply _).comp (measurable_pi_apply i))
  have hL1 := ((hasLaw_map hφ.aemeasurable).comp
    (hasLaw_eval_matrix_of_isIndepPreBrownian hW I)).map_eq
  have hL2 := ((hasLaw_map hφ.aemeasurable).comp
    (hasLaw_eval_matrix_of_isIndepPreBrownian (isIndepPreBrownian_smul hW hc) I)).map_eq
  have hS : MeasurableSet {x : Fin m → EuclideanSpace ℝ ι | ∀ k : Fin m, x k ∈ C} :=
    measurableSet_forall_mem (fun k ↦ measurable_pi_apply k) hC_meas
  have hmeq := congrArg (fun μ : Measure (Fin m → EuclideanSpace ℝ ι) ↦
    μ {x : Fin m → EuclideanSpace ℝ ι | ∀ k : Fin m, x k ∈ C}) (hL1.trans hL2.symm)
  have hc_pos : 0 < Real.sqrt (c : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))
  have hc_inv : 0 < (Real.sqrt (c : ℝ))⁻¹ := inv_pos.mpr hc_pos
  have hev_eq : {ω | ∀ k : Fin m, euclideanBrownian (fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω)
      (a k) ω ∈ C} = {ω | ∀ k : Fin m, euclideanBrownian W (c * a k) ω ∈ C} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun k ↦ ?_
    have hsm : euclideanBrownian (fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω) (a k) ω =
        (√(c : ℝ))⁻¹ • euclideanBrownian W (c * a k) ω := by ext i; rfl
    rw [hsm]
    exact ⟨fun h ↦ by simpa [smul_smul, hc_pos.ne'] using hC_cone hc_pos h,
      fun h ↦ hC_cone hc_inv h⟩
  have hpre1 : ((fun ω ↦ φ (fun i (t : I) ↦ W i t ω)) ⁻¹'
      {x : Fin m → EuclideanSpace ℝ ι | ∀ k : Fin m, x k ∈ C}) =
      {ω | ∀ k : Fin m, euclideanBrownian W (a k) ω ∈ C} := rfl
  have hpre2 : ((fun ω ↦ φ (fun i (t : I) ↦ (√(c : ℝ))⁻¹ * W i (c * t) ω)) ⁻¹'
      {x : Fin m → EuclideanSpace ℝ ι | ∀ k : Fin m, x k ∈ C}) =
      {ω | ∀ k : Fin m, euclideanBrownian (fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω)
        (a k) ω ∈ C} := rfl
  rw [Measure.map_apply_of_aemeasurable ((hasLaw_map hφ.aemeasurable).comp
      (hasLaw_eval_matrix_of_isIndepPreBrownian hW I)).aemeasurable hS,
    Measure.map_apply_of_aemeasurable ((hasLaw_map hφ.aemeasurable).comp
      (hasLaw_eval_matrix_of_isIndepPreBrownian (isIndepPreBrownian_smul hW hc) I)).aemeasurable hS,
    Function.comp_def, Function.comp_def, hpre1, hpre2, hev_eq] at hmeq
  exact hmeq

end EuclideanBrownian

/-! ### 2. Multivariate Laplace random walk step law and increments -/

section MultivarLaplaceWalk

/-- Step distribution of the $d$-dimensional Laplace random walk:
`(expMeasure 1).bind (fun e ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal).map`
`(WithLp.toLp 2))`. -/
noncomputable def multivarLaplaceStepLaw (ι : Type*) [Fintype ι] :
    Measure (EuclideanSpace ℝ ι) :=
  (expMeasure 1).bind fun e ↦
    (Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal).map (WithLp.toLp 2)

private lemma measurable_pi_gaussianReal_toNNReal (ι : Type*) [Fintype ι] :
    Measurable (fun e : ℝ ↦
      (Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal).map (WithLp.toLp 2)) := by
  have hm_pi : Measurable (fun e : ℝ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let f : ℝ → ProbabilityMeasure (ι → ℝ) := fun e ↦
      ProbabilityMeasure.pi fun _ : ι ↦ ⟨gaussianReal 0 e.toNNReal, inferInstance⟩
    have hf : Measurable f := by
      refine Measurable.subtype_mk ?_
      change Measurable fun e : ℝ ↦
        (ProbabilityMeasure.pi fun _ : ι ↦ ⟨gaussianReal 0 e.toNNReal, inferInstance⟩).toMeasure
      exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure _ fun _ ↦
        (measurable_gaussianReal.comp (measurable_const.prodMk measurable_real_toNNReal)).subtype_mk
    have hcoe : (fun e : ℝ ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal) s) =
        fun e : ℝ ↦ (f e : Measure (ι → ℝ)) s := by
      ext e
      have hpi : (f e).toMeasure = Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal :=
        ProbabilityMeasure.toMeasure_pi
          (fun _ : ι ↦ (⟨gaussianReal 0 e.toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ))
      exact congrArg (fun μ : Measure (ι → ℝ) ↦ μ s) hpi.symm
    rw [hcoe]
    exact (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hf)
  exact (Measure.measurable_map _ (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable).comp hm_pi

/-- `multivarLaplaceStepLaw ι` is a probability measure for every finite index type `ι`. -/
instance isProbabilityMeasure_multivarLaplaceStepLaw (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (multivarLaplaceStepLaw ι) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨by
    rw [multivarLaplaceStepLaw, Measure.bind_apply MeasurableSet.univ
      (measurable_pi_gaussianReal_toNNReal ι).aemeasurable]
    have htoLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    have h1 (e : ℝ) :
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal).map (WithLp.toLp 2)) Set.univ = 1 := by
      rw [Measure.map_apply htoLp MeasurableSet.univ]
      simp
    simp [h1]⟩

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂Measure.pi μ = ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succ]
    have hrew : (fun p : ℝ × (Fin n → ℝ) ↦
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p) i)) =
        fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      ext ⟨a, y⟩; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmul : ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * (∏ j : Fin n, f j.succ (p.2 j))
        ∂((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)) =
        (∫⁻ a, f 0 a ∂μ 0) * ∫⁻ y : Fin n → ℝ, (∏ j : Fin n, f j.succ (y j))
          ∂(Measure.pi fun j : Fin n ↦ μ j.succ) :=
      lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_prod _ fun (j : Fin n) _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [hrew]; simpa only [Fin.zero_succAbove] using hmul.trans (by rw [ih fun j ↦ hf j.succ])

private lemma measurePreserving_transpose_pi {ι : Type*} [Fintype ι] {m : ℕ}
    (μ : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun (M : ι → Fin m → ℝ) j i ↦ M i j)
      (Measure.pi fun _ : ι ↦ Measure.pi μ)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun _ : ι ↦ μ j) := by
  let eSwap : (Σ _ : ι, Fin m) ≃ (Σ _ : Fin m, ι) :=
    { toFun p := ⟨p.2, p.1⟩, invFun q := ⟨q.2, q.1⟩, left_inv _ := rfl, right_inv _ := rfl }
  have h1 : MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : ι) (_ : Fin m) ↦ ℝ)).symm
      (Measure.pi fun _ : ι ↦ Measure.pi fun j : Fin m ↦ μ j)
      (Measure.pi fun p : Σ _ : ι, Fin m ↦ μ p.2) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : ι) (j : Fin m) ↦ μ j)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin m, ι ↦ ℝ) eSwap)
      (Measure.pi fun p : Σ _ : ι, Fin m ↦ μ p.2)
      (Measure.pi fun q : Σ _ : Fin m, ι ↦ μ q.1) :=
    measurePreserving_piCongrLeft (fun q : Σ _ : Fin m, ι ↦ μ q.1) eSwap
  have h3 : MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : ι) ↦ ℝ))
      (Measure.pi fun q : Σ _ : Fin m, ι ↦ μ q.1)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun _ : ι ↦ μ j) :=
    TauCeti.measurePreserving_piCurry (fun (j : Fin m) (_ : ι) ↦ μ j)
  exact h3.comp (h2.comp h1)

/-- **Multivariate Laplace random walk increments**: if `W` is an `ι`-indexed independent Brownian
motion with continuous paths and measurable marginals, and `E : Fin m → Ω → ℝ` are i.i.d.
`expMeasure 1` random variables independent of `W`, then the sampled increments
`(euclideanBrownian W (T_{j+1}) - euclideanBrownian W (T_j))_{j < m}` at `T_k = ∑_{i < k} E_i⁺`
have the product law `Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι`. -/
theorem hasLaw_multivarLaplaceWalk_increments {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) (hW_meas : ∀ i t, Measurable (W i t))
    (hW_cont : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {m : ℕ} {E : Fin m → Ω → ℝ}
    (hE_ind : iIndepFun E P) (hE_law : ∀ i, HasLaw (E i) (expMeasure 1) P)
    (hEW : IndepFun (fun ω i ↦ E i ω) (fun ω i t ↦ W i t ω) P) :
    HasLaw (fun ω (j : Fin m) ↦
      euclideanBrownian W
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.succ), (E i ω).toNNReal) ω -
      euclideanBrownian W
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc), (E i ω).toNNReal) ω)
      (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι) P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let 𝓦 := {f : ι → ℝ≥0 → ℝ // ∀ i, Continuous (f i)}
  let Z : Ω → 𝓦 := fun ω ↦ ⟨fun i t ↦ W i t ω, fun i ↦ hW_cont i ω⟩
  have hZ : Measurable Z :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hW_meas i t).subtype_mk
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have heval (i : ι) : Measurable (fun p : 𝓦 × ℝ≥0 ↦ p.1.1 i p.2) :=
    measurable_uncurry_of_continuous (X := fun t (f : 𝓦) ↦ f.1 i t)
      (fun t ↦ (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_subtype_coe))
      (fun f ↦ f.2 i)
  have hEZ : IndepFun (fun ω i ↦ E i ω) Z P := by
    rw [IndepFun_iff_Indep] at hEW ⊢
    simpa [Subtype.instMeasurableSpace, MeasurableSpace.comap_comp, Function.comp_def] using hEW
  let T : (Fin m → ℝ) → Fin (m + 1) → ℝ≥0 := fun e k ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < k), (e i).toNNReal
  have hT_meas (k : Fin (m + 1)) : Measurable (fun e : Fin m → ℝ ↦ T e k) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_real_toNNReal.comp (measurable_pi_apply i)
  have hT_mono (e : Fin m → ℝ) : Monotone (T e) := fun _ _ hk ↦
    Finset.sum_le_sum_of_subset fun _ hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hi hk
  have hT_succ (e : Fin m → ℝ) (j : Fin m) : T e j.succ = T e j.castSucc + (e j).toNNReal := by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.succ) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc) := by simp
    simp only [T, hfilt, Finset.sum_insert hnot, add_comm]
  let G : 𝓦 × (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ ι) := fun p j ↦
    WithLp.toLp 2 fun i ↦ p.1.1 i (T p.2 j.succ) - p.1.1 i (T p.2 j.castSucc)
  have hG : Measurable G := Measurable.of_eval fun j ↦
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp <| Measurable.of_eval fun i ↦
      ((heval i).comp (measurable_fst.prodMk ((hT_meas j.succ).comp measurable_snd))).sub
        ((heval i).comp (measurable_fst.prodMk ((hT_meas j.castSucc).comp measurable_snd)))
  have hG_law : HasLaw G (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι)
      ((P.map Z).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)) := by
    refine ⟨hG.aemeasurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpi_s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hG hpi_s, Measure.prod_apply_symm (hG hpi_s)]
    have hfiber (e : Fin m → ℝ) : (P.map Z) ((Prod.mk · e) ⁻¹' (G ⁻¹' Set.univ.pi s)) =
        ∏ j : Fin m, ((Measure.pi fun _ : ι ↦ gaussianReal 0 (e j).toNNReal).map
          (WithLp.toLp 2)) (s j) := by
      let Φe : 𝓦 → Fin m → EuclideanSpace ℝ ι := fun w j ↦
        WithLp.toLp 2 fun i ↦ w.1 i (T e j.succ) - w.1 i (T e j.castSucc)
      have hΦe : Measurable Φe := Measurable.of_eval fun j ↦
        (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp <| Measurable.of_eval fun i ↦
          ((heval i).comp (measurable_id.prodMk measurable_const)).sub
            ((heval i).comp (measurable_id.prodMk measurable_const))
      rw [show (Prod.mk · e) ⁻¹' (G ⁻¹' Set.univ.pi s) = Φe ⁻¹' Set.univ.pi s from rfl,
        Measure.map_apply hZ (hΦe hpi_s)]
      have hinc_law (i : ι) (j : Fin m) :
          HasLaw (fun ω ↦ W i (T e j.succ) ω - W i (T e j.castSucc) ω)
            (gaussianReal 0 (e j).toNNReal) P := by
        rw [show (e j).toNNReal = nndist (T e j.succ).1 (T e j.castSucc).1 from NNReal.eq <| by
          change ((e j).toNNReal : ℝ) = dist ((T e j.succ : ℝ≥0) : ℝ) ((T e j.castSucc : ℝ≥0) : ℝ)
          rw [hT_succ e j, NNReal.coe_add, Real.dist_eq, add_sub_cancel_left,
            abs_of_nonneg (NNReal.coe_nonneg _)]]
        exact (hW.toIsIndepPreBrownian.coord i).hasLaw_sub (T e j.succ) (T e j.castSucc)
      have hinc_i (i : ι) :
          HasLaw (fun ω j ↦ W i (T e j.succ) ω - W i (T e j.castSucc) ω)
            (Measure.pi fun j : Fin m ↦ gaussianReal 0 (e j).toNNReal) P :=
        ((hW.toIsIndepPreBrownian.coord i).hasIndepIncrements m (T e) (hT_mono e)).hasLaw_pi
          (hinc_law i)
      have hinc_all :
          HasLaw (fun ω (i : ι) (j : Fin m) ↦ W i (T e j.succ) ω - W i (T e j.castSucc) ω)
            (Measure.pi fun _ : ι ↦ Measure.pi fun j : Fin m ↦ gaussianReal 0 (e j).toNNReal)
            P := by
        have hind : iIndepFun
            (fun i ω (j : Fin m) ↦ W i (T e j.succ) ω - W i (T e j.castSucc) ω) P :=
          hW.toIsIndepPreBrownian.iIndepFun.comp
            (fun _ f (j : Fin m) ↦ f (T e j.succ) - f (T e j.castSucc))
            fun _ ↦ Measurable.of_eval fun j ↦
              (measurable_pi_apply (T e j.succ)).sub (measurable_pi_apply (T e j.castSucc))
        exact hind.hasLaw_pi hinc_i
      let ν : Fin m → Measure ℝ := fun j ↦ gaussianReal 0 (e j).toNNReal
      have htr := (measurePreserving_transpose_pi (ι := ι) ν).hasLaw.comp hinc_all
      let toLpPi : (Fin m → ι → ℝ) → (Fin m → EuclideanSpace ℝ ι) :=
        fun y j ↦ WithLp.toLp 2 (y j)
      have htoLpPi : Measurable toLpPi := Measurable.of_eval fun j ↦
        (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp (measurable_pi_apply j)
      have hpre_lp : toLpPi ⁻¹' Set.univ.pi s =
          Set.univ.pi fun j ↦ (WithLp.toLp 2) ⁻¹' s j := by
        ext y; simp [toLpPi]
      change P (Z ⁻¹' (Φe ⁻¹' Set.univ.pi s)) = _
      have hmeas_lhs : P (Z ⁻¹' (Φe ⁻¹' Set.univ.pi s)) =
          (Measure.pi fun j : Fin m ↦ Measure.pi fun _ : ι ↦ ν j)
            (toLpPi ⁻¹' Set.univ.pi s) :=
        htr.measure_eq (htoLpPi hpi_s)
      rw [hmeas_lhs, hpre_lp, Measure.pi_pi]
      have htoLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
        (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
      exact Finset.prod_congr rfl fun j _ ↦
        (Measure.map_apply htoLp (hs j)).symm
    simp_rw [hfiber]
    rw [lintegral_fin_prod_eq_prod
      (f := fun j y ↦ ((Measure.pi fun _ : ι ↦ gaussianReal 0 y.toNNReal).map
        (WithLp.toLp 2)) (s j))
      fun j ↦ (Measure.measurable_coe (hs j)).comp (measurable_pi_gaussianReal_toNNReal ι)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [multivarLaplaceStepLaw, Measure.bind_apply (hs j)
        (measurable_pi_gaussianReal_toNNReal ι).aemeasurable]
  have hlaw_G := hG_law.comp ((indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable)
    (hE_ind.hasLaw_pi hE_law)).mp hEZ.symm)
  exact hlaw_G.congr (Filter.Eventually.of_forall fun ω ↦ by ext j i; rfl)

end MultivarLaplaceWalk

/-! ### 3. Cone occupation time moments = multivariate Laplace walk persistence -/

section ConeOccupationMoments

private theorem cone_occupation_moment_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {C : Set (EuclideanSpace ℝ ι)} (hC_meas : MeasurableSet C)
    (hC_cone : ∀ ⦃r : ℝ⦄ ⦃x : EuclideanSpace ℝ ι⦄, 0 < r → x ∈ C → r • x ∈ C) (m : ℕ) :
    ∫ ω, (occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1))
        (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω) ^ m ∂P =
      (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι).real
        {v : Fin m → EuclideanSpace ℝ ι |
          ∀ k ∈ Finset.Icc 1 m,
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} := by
  have _ : IsProbabilityMeasure P := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let Wm := indepBrownianMod W P
  have hWm := isIndepBrownian_indepBrownianMod hW
  have hWm_meas := measurable_indepBrownianMod_eval hW
  have hWm_cont := continuous_indepBrownianMod hW
  let Bm := euclideanBrownian Wm
  have hBm_meas (t : ℝ≥0) : Measurable (Bm t) :=
    measurable_euclideanBrownian_eval hWm_meas t
  have hBm_cont (ω : Ω) : Continuous (fun t ↦ Bm t ω) :=
    continuous_euclideanBrownian fun i ↦ hWm_cont i ω
  have hBm_joint : Measurable (fun p : Ω × ℝ≥0 ↦ Bm p.2 p.1) :=
    measurable_uncurry_euclideanBrownian hWm_meas hWm_cont
  have hBm_ae := euclideanBrownian_indepBrownianMod_ae_eq_all hW
  let α : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hα_univ : α Set.univ = 1 := by simp [α, Real.volume_Ioc]
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    simpa [hα_univ] using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
  have hα_fin : IsFiniteMeasure α := ⟨by rw [hα_univ]; exact ENNReal.one_lt_top⟩
  have hα_norm : (α Set.univ)⁻¹ • α = uniformMeasure 0 1 := by
    rw [hα_univ, inv_one, one_smul, uniformMeasure_eq_smul]; simp [α]
  let oc : Ω → ℝ := occupationTime α (fun s ω ↦ Bm s.toNNReal ω) C
  have hoc_eq :
      (fun ω ↦ (occupationTime α (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω) ^ m)
        =ᵐ[P] fun ω ↦ (oc ω) ^ m := by
    filter_upwards [hBm_ae] with ω hω
    have heq : occupationTime α (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω = oc ω := by
      simp only [occupationTime_def, oc, Bm]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      exact congrArg (C.indicator fun _ ↦ (1 : ℝ)) (hω s.toNNReal).symm
    rw [heq]
  rw [integral_congr_ae hoc_eq]
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  let μT : Measure ℝ := gammaMeasure ((m : ℝ) + 1) 1
  have : IsProbabilityMeasure μT := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let Q : Measure (Ω × (Fin m → ℝ) × ℝ) := P.prod (μU.prod μT)
  have hoc_meas : Measurable oc := measurable_occupationTime (X := fun (s : ℝ) ω ↦ Bm s.toNNReal ω)
    (hBm_joint.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))) hC_meas
  have hQ_int : ∫ ω, oc ω ^ m ∂P =
      ∫ p, (occupationTime α (fun s p ↦ Bm s.toNNReal p.1) C p) ^ m ∂Q :=
    ((measurePreserving_fst (μ := P) (ν := μU.prod μT)).hasLaw.integral_comp
      (f := fun ω ↦ oc ω ^ m) (hoc_meas.pow_const m).aestronglyMeasurable).symm
  rw [hQ_int]
  have hU_mp : MeasurePreserving (fun p : Ω × (Fin m → ℝ) × ℝ ↦ p.2.1) Q μU :=
    measurePreserving_fst.comp measurePreserving_snd
  have hU_law (i : Fin m) :
      HasLaw (fun p : Ω × (Fin m → ℝ) × ℝ ↦ p.2.1 i) ((α Set.univ)⁻¹ • α) Q := by
    rw [hα_norm]; exact ((measurePreserving_eval _ i).comp hU_mp).hasLaw
  rw [sampling_indicator_moment_of_continuous hα_ne
      (X := fun (s : ℝ) (p : Ω × (Fin m → ℝ) × ℝ) ↦ Bm s.toNNReal p.1)
      (fun s ↦ (hBm_meas s.toNNReal).comp measurable_fst)
      (fun p ↦ (hBm_cont p.1).comp continuous_real_toNNReal) hC_meas
      ((iIndepFun_iff_hasLaw_pi_pi fun i ↦ by rw [← hα_norm]; exact hU_law i).mpr hU_mp.hasLaw)
      hU_law (indepFun_prod (μ := P) (ν := μU.prod μT)
        (measurable_pi_iff.mpr fun (s : ℝ) ↦ hBm_meas s.toNNReal) measurable_fst).symm,
    show α.real Set.univ = 1 by simp [Measure.real, hα_univ], one_pow, one_mul,
    show {p : Ω × (Fin m → ℝ) × ℝ | ∀ i : Fin m, Bm (p.2.1 i).toNNReal p.1 ∈ C} =
        {p | ∀ k : Fin m, Bm (orderStatistic k p.2.1).toNNReal p.1 ∈ C} by
      ext ⟨ω, u, t⟩; simp only [Set.mem_ofPred_eq, orderStatistic_def]
      exact (Tuple.sort u).forall_congr_right.symm]
  have hscale_eq :
      Q {p | ∀ k : Fin m, Bm (orderStatistic k p.2.1).toNNReal p.1 ∈ C} =
      Q {p | ∀ k : Fin m, Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1 ∈ C} := by
    have hm1 : MeasurableSet
        {p : Ω × (Fin m → ℝ) × ℝ | ∀ k : Fin m, Bm (orderStatistic k p.2.1).toNNReal p.1 ∈ C} :=
      measurableSet_forall_mem (fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp
          ((measurable_orderStatistic k).comp (measurable_fst.comp measurable_snd))))) hC_meas
    have hm2 : MeasurableSet
        {p : Ω × (Fin m → ℝ) × ℝ |
          ∀ k : Fin m, Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1 ∈ C} :=
      measurableSet_forall_mem (fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp ((measurable_snd.comp measurable_snd).mul
          ((measurable_orderStatistic k).comp (measurable_fst.comp measurable_snd)))))) hC_meas
    rw [Measure.prod_apply_symm hm1, Measure.prod_apply_symm hm2]
    refine lintegral_congr_ae ?_
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_pos_gammaMeasure ((m : ℝ) + 1) 1)] with ⟨u, t⟩ ht
    simpa only [Set.preimage_ofPred_eq, Real.toNNReal_mul ht.le] using
      measure_euclideanBrownian_mem_cone_scale hWm.toIsIndepPreBrownian hC_meas hC_cone
        (fun k ↦ (orderStatistic k u).toNNReal) (by simpa [Real.toNNReal_eq_zero] using ht)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let eLaw : ℕ → Measure ℝ := fun _ ↦ expMeasure 1
  let Pwalk : Measure (Ω × (ℕ → ℝ)) := P.prod (Measure.infinitePi eLaw)
  have hdev_prob :
      Q {p | ∀ k : Fin m, Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1 ∈ C} =
      Pwalk {p | ∀ k : Fin m,
        Bm (∑ i ∈ Finset.range (k.val + 1), (p.2 i).toNNReal) p.1 ∈ C} := by
    have hU'_law (i : Fin m) : HasLaw (fun q : (Fin m → ℝ) × ℝ ↦ q.1 i) (uniformMeasure 0 1)
        (μU.prod μT) :=
      ((measurePreserving_eval (fun _ : Fin m ↦ uniformMeasure 0 1) i).comp
        measurePreserving_fst).hasLaw
    have hdev := (hasLaw_mul_orderStatistic_eq_partialSums_exp
      ((iIndepFun_iff_hasLaw_pi_pi hU'_law).mpr measurePreserving_fst.hasLaw)
      hU'_law measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id)
      ((iIndepFun_eval_infinitePi eLaw).precomp Fin.val_injective)
      (fun i ↦ (measurePreserving_eval_infinitePi eLaw i.val).hasLaw)).map_eq
    have hA_meas : MeasurableSet
        {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, Bm (p.2 k).toNNReal p.1 ∈ C} :=
      measurableSet_forall_mem (fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp ((measurable_pi_apply k).comp measurable_snd)))) hC_meas
    have hmap_prod {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
        (g : β → Fin m → ℝ) (hg : Measurable g) :
        (P.prod (ν.map g)) {p | ∀ k : Fin m, Bm (p.2 k).toNNReal p.1 ∈ C} =
          (P.prod ν) {p | ∀ k : Fin m, Bm (g p.2 k).toNNReal p.1 ∈ C} := by
      conv_lhs => rw [← Measure.map_id (μ := P)]
      rw [Measure.map_prod_map _ _ measurable_id hg,
        Measure.map_apply (measurable_id.prodMap hg) hA_meas]; rfl
    have h1 := (hmap_prod (μU.prod μT) (fun q k ↦ q.2 * orderStatistic k q.1)
      (Measurable.of_eval fun k ↦
        measurable_snd.mul ((measurable_orderStatistic k).comp measurable_fst))).symm
    have h2 := hmap_prod (Measure.infinitePi eLaw) (fun e k ↦ ∑ j ∈ Finset.Iic k.castSucc, e j.val)
      (Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j.val)
    change (P.prod (μU.prod μT)) _ = _
    rw [h1, hdev, h2]
    refine measure_congr ?_
    have he_pos : ∀ᵐ p ∂Pwalk, ∀ i : ℕ, 0 ≤ p.2 i := ae_all_iff.mpr fun i ↦
      ((measurePreserving_eval_infinitePi eLaw i).comp
        measurePreserving_snd).quasiMeasurePreserving.ae
        ((ae_pos_gammaMeasure 1 1).mono fun _ h ↦ h.le)
    filter_upwards [he_pos] with ⟨ω, e⟩ he
    refine forall_congr' fun k ↦ ?_
    rw [show (∑ j ∈ Finset.Iic k.castSucc, e j.val).toNNReal =
        ∑ i ∈ Finset.range (k.val + 1), (e i).toNNReal from NNReal.eq <| by
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ ↦ he j.val), NNReal.coe_sum,
        show (Finset.Iic k.castSucc : Finset (Fin (m + 1))) =
          Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.val + 1) by
          ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_def, Fin.val_castSucc]; omega,
        sum_filter_lt_eq_range (show k.val + 1 ≤ m + 1 by omega) e]
      exact Finset.sum_congr rfl fun r _ ↦ (Real.coe_toNNReal _ (he r)).symm]
  let Tnat : ℕ → (Ω × (ℕ → ℝ)) → ℝ≥0 := fun k p ↦ ∑ i ∈ Finset.range k, (p.2 i).toNNReal
  let ξ : ℕ → (Ω × (ℕ → ℝ)) → EuclideanSpace ℝ ι :=
    fun i p ↦ Bm (Tnat (i + 1) p) p.1 - Bm (Tnat i p) p.1
  have hWm_walk : IsIndepBrownian (fun i t (p : Ω × (ℕ → ℝ)) ↦ Wm i t p.1) Pwalk := by
    refine ⟨⟨inferInstance, fun i ↦ ⟨fun I ↦
        ((hWm.toIsIndepPreBrownian.coord i).hasLaw I).comp measurePreserving_fst.hasLaw⟩, ?_⟩,
      fun i ↦ Filter.Eventually.of_forall fun p ↦ hWm_cont i p.1⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hm (i : ι) (hi : i ∈ S) :
        MeasurableSet ((fun ω (t : ℝ≥0) ↦ Wm i t ω) ⁻¹' sets i) :=
      (measurable_pi_iff.mpr fun t ↦ hWm_meas i t) (hsets i hi)
    have hpre1 : (⋂ i ∈ S, (fun (p : Ω × (ℕ → ℝ)) t ↦ Wm i t p.1) ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun ω t ↦ Wm i t ω) ⁻¹' sets i) := by ext; simp
    have hpre2 (i : ι) : (fun (p : Ω × (ℕ → ℝ)) t ↦ Wm i t p.1) ⁻¹' sets i =
        Prod.fst ⁻¹' ((fun ω t ↦ Wm i t ω) ⁻¹' sets i) := rfl
    have hmp : MeasurePreserving Prod.fst Pwalk P := measurePreserving_fst
    have hpre_val : Pwalk (⋂ i ∈ S, (fun (p : Ω × (ℕ → ℝ)) t ↦ Wm i t p.1) ⁻¹' sets i) =
        P (⋂ i ∈ S, (fun ω t ↦ Wm i t ω) ⁻¹' sets i) := by
      rw [hpre1]
      exact hmp.measure_preimage
        (MeasurableSet.biInter S.countable_toSet fun i hi ↦ hm i hi).nullMeasurableSet
    rw [hpre_val]
    have hprod : ∏ i ∈ S, Pwalk ((fun p t ↦ Wm i t p.1) ⁻¹' sets i) =
        ∏ i ∈ S, P ((fun ω t ↦ Wm i t ω) ⁻¹' sets i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hpre2, hmp.measure_preimage (hm i hi).nullMeasurableSet]
    rw [hprod]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      hWm.toIsIndepPreBrownian.iIndepFun S hsets
  have hξ_fin : HasLaw (fun p (j : Fin m) ↦ ξ j.val p)
      (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι) Pwalk := by
    have hE_lawM (i : Fin m) : HasLaw (fun p : Ω × (ℕ → ℝ) ↦ p.2 i.val) (expMeasure 1) Pwalk :=
      ((measurePreserving_eval_infinitePi eLaw i.val).comp measurePreserving_snd).hasLaw
    have hE_piM : HasLaw (fun p (i : Fin m) ↦ p.2 i.val)
        (Measure.pi fun _ : Fin m ↦ expMeasure 1) Pwalk :=
      (((iIndepFun_eval_infinitePi eLaw).precomp Fin.val_injective).hasLaw_pi fun (i : Fin m) ↦
        (measurePreserving_eval_infinitePi eLaw i.val).hasLaw).comp measurePreserving_snd.hasLaw
    have hinc := hasLaw_multivarLaplaceWalk_increments hWm_walk
      (fun i t ↦ (hWm_meas i t).comp measurable_fst) (fun i p ↦ hWm_cont i p.1)
      ((iIndepFun_iff_hasLaw_pi_pi hE_lawM).mpr hE_piM) hE_lawM
      (indepFun_prod (μ := P) (ν := Measure.infinitePi eLaw)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hWm_meas i t)
        (Measurable.of_eval fun i : Fin m ↦ measurable_pi_apply i.val)).symm
    have hsum_eq (p : Ω × (ℕ → ℝ)) (k : Fin (m + 1)) :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < k), (p.2 i.val).toNNReal =
          Tnat k.val p := by
      simpa only [Fin.lt_def, Fin.val_castSucc] using
        sum_filter_lt_eq_range (Nat.lt_succ_iff.mp k.isLt) (fun r ↦ (p.2 r).toNNReal)
    refine hinc.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    ext j i
    dsimp only
    rw [hsum_eq p j.succ, hsum_eq p j.castSucc]
    rfl
  have htele (k : ℕ) (p : Ω × (ℕ → ℝ)) : ∑ i ∈ Finset.range k, ξ i p = Bm (Tnat k p) p.1 := by
    rw [Finset.sum_range_sub (fun i ↦ Bm (Tnat i p) p.1) k]
    have hb0 : Bm 0 p.1 = 0 :=
      euclideanBrownian_zero (W := Wm) fun i ↦ indepBrownianMod_zero hW i p.1
    simp [Tnat, hb0]
  rw [Measure.real, hscale_eq, hdev_prob]
  change Pwalk.real {p | ∀ k : Fin m, Bm (Tnat (k.val + 1) p) p.1 ∈ C} = _
  have hwalk_set : {p : Ω × (ℕ → ℝ) | ∀ k : Fin m, Bm (Tnat (k.val + 1) p) p.1 ∈ C} =
      (fun p (j : Fin m) ↦ ξ j.val p) ⁻¹' {v : Fin m → EuclideanSpace ℝ ι |
        ∀ k ∈ Finset.Icc 1 m,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} := by
    ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      rw [sum_filter_lt_eq_range hkm (fun i ↦ ξ i p), htele k p, ← Nat.sub_add_cancel hk1]
      exact h ⟨k - 1, by omega⟩
    · intro h k
      have hk := h (k.val + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩)
      rwa [sum_filter_lt_eq_range (Nat.succ_le_of_lt k.isLt) (fun i ↦ ξ i p), htele] at hk
  have hS_walk : MeasurableSet {v : Fin m → EuclideanSpace ℝ ι |
      ∀ k ∈ Finset.Icc 1 m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} := by
    rw [show {v : Fin m → EuclideanSpace ℝ ι | ∀ k ∈ Finset.Icc 1 m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} =
        ⋂ k ∈ Finset.Icc 1 m, {v | ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k),
          v i ∈ C} by ext v; simp]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) hC_meas
  rw [hwalk_set]
  exact hξ_fin.measureReal_eq hS_walk

/-- **Cone occupation time moments of multidimensional Brownian motion** (Remark at lines
272–274): if `W : ι → ℝ≥0 → Ω → ℝ` is an independent `d`-dimensional Brownian motion
(`[Fintype ι]`), `C ⊆ EuclideanSpace ℝ ι` is a Borel measurable cone (`0 < r → x ∈ C → r • x ∈ C`),
`t ≥ 0`, and `(S_k)` (`S_k = ∑_{j < k} ξ_j`) is a discrete-time random walk with i.i.d. increments
`ξ_j ~ multivarLaplaceStepLaw ι`, then
`𝔼[(∫_0^t 1_{W_s ∈ C} ds)^m] = t^m * ℙ(S_1 ∈ C, ..., S_m ∈ C)`. -/
theorem cone_occupation_moment_eq_persistence {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {C : Set (EuclideanSpace ℝ ι)} (hC_meas : MeasurableSet C)
    (hC_cone : ∀ ⦃r : ℝ⦄ ⦃x : EuclideanSpace ℝ ι⦄, 0 < r → x ∈ C → r • x ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {ξ : ℕ → Ω' → EuclideanSpace ℝ ι}
    (hξ_ind : iIndepFun ξ P') (hξ_law : ∀ i, HasLaw (ξ i) (multivarLaplaceStepLaw ι) P') :
    ∫ ω, (occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω) ^ m ∂P =
      t ^ m * P'.real {ω' | ∀ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, ξ j ω' ∈ C} := by
  have _ : IsProbabilityMeasure P := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hwalk_eq :
      P'.real {ω' | ∀ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, ξ j ω' ∈ C} =
        (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι).real
          {v : Fin m → EuclideanSpace ℝ ι |
            ∀ k ∈ Finset.Icc 1 m,
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} := by
    have hξ_pi : HasLaw (fun ω' (i : Fin m) ↦ ξ i.val ω')
        (Measure.pi fun _ : Fin m ↦ multivarLaplaceStepLaw ι) P' :=
      (hξ_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦ hξ_law i.val
    have hS : MeasurableSet {v : Fin m → EuclideanSpace ℝ ι |
        ∀ k ∈ Finset.Icc 1 m,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} := by
      rw [show {v : Fin m → EuclideanSpace ℝ ι | ∀ k ∈ Finset.Icc 1 m,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v i ∈ C} =
          ⋂ k ∈ Finset.Icc 1 m, {v | ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k),
            v i ∈ C} by ext v; simp]
      exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) hC_meas
    rw [← hξ_pi.measureReal_eq hS]
    congr 1; ext ω'; simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun k hk ↦ by
      rw [sum_filter_lt_eq_range (Finset.mem_Icc.mp hk).2 (fun i ↦ ξ i ω')]
  rw [hwalk_eq]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hocc0 (ω : Ω) :
        occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 0))
          (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω = 0 := by
      simp [occupationTime_def]
    simp_rw [hocc0]
    cases m with
    | zero => simp
    | succ k => simp
  · let c : ℝ≥0 := ⟨t, ht⟩
    have hc : c ≠ 0 := fun h0 ↦ ht_pos.ne' (congrArg NNReal.toReal h0)
    let W' : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ (√(c : ℝ))⁻¹ * W i (c * s) ω
    have hW' := isIndepBrownian_smul hW hc
    have hsqrt_pos : (0 : ℝ) < (√(c : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht_pos)
    have hoc_scale (ω : Ω) :
        occupationTime (volume.restrict (Set.Ioc 0 t))
          (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω =
          t * occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1))
            (fun s ω ↦ euclideanBrownian W' s.toNNReal ω) C ω := by
      rw [occupationTime_Ioc_eq_intervalIntegral _ ht,
        occupationTime_Ioc_eq_intervalIntegral _ zero_le_one]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun s : ℝ ↦ Set.indicator C (fun _ ↦ (1 : ℝ)) (euclideanBrownian W s.toNNReal ω))
        (a := (0 : ℝ)) (b := 1) ht_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      have hcomp' :
          ∫ s in (0 : ℝ)..t,
              Set.indicator C (fun _ ↦ (1 : ℝ)) (euclideanBrownian W s.toNNReal ω) =
            t * ∫ u in (0 : ℝ)..1,
              Set.indicator C (fun _ ↦ (1 : ℝ)) (euclideanBrownian W (t * u).toNNReal ω) := by
        rw [hcomp]; field_simp [ht_pos.ne']
      rw [hcomp']; congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have htu : c * u.toNNReal = (t * u).toNNReal := by
        apply NNReal.eq
        change (c : ℝ) * (u.toNNReal : ℝ) = ((t * u).toNNReal : ℝ)
        rw [Real.toNNReal_mul ht, NNReal.coe_mul, Real.coe_toNNReal t ht]; rfl
      have hvec : euclideanBrownian W' u.toNNReal ω =
          (√(c : ℝ))⁻¹ • euclideanBrownian W (t * u).toNNReal ω := by
        ext i; simp [W', htu]
      have hsqrt_c : (0 : ℝ) < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr ht_pos
      have hmem : euclideanBrownian W' u.toNNReal ω ∈ C ↔
          euclideanBrownian W (t * u).toNNReal ω ∈ C := by
        rw [hvec]
        exact ⟨fun h ↦ by simpa [smul_smul, hsqrt_c.ne'] using hC_cone hsqrt_c h,
          fun h ↦ hC_cone hsqrt_pos h⟩
      by_cases h : euclideanBrownian W' u.toNNReal ω ∈ C
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]
    simp_rw [hoc_scale, mul_pow, integral_const_mul]
    rw [cone_occupation_moment_one hW' hC_meas hC_cone m]

/-- Canonical `Measure.infinitePi` formulation of `cone_occupation_moment_eq_persistence` without
requiring an auxiliary random-walk probability space. -/
theorem cone_occupation_moment_eq_infinitePi_persistence {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {C : Set (EuclideanSpace ℝ ι)} (hC_meas : MeasurableSet C)
    (hC_cone : ∀ ⦃r : ℝ⦄ ⦃x : EuclideanSpace ℝ ι⦄, 0 < r → x ∈ C → r • x ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∫ ω, (occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ euclideanBrownian W s.toNNReal ω) C ω) ^ m ∂P =
      t ^ m * (Measure.infinitePi fun _ : ℕ ↦ multivarLaplaceStepLaw ι).real
        {ξ | ∀ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, ξ j ∈ C} := by
  let μStep : ℕ → Measure (EuclideanSpace ℝ ι) := fun _ ↦ multivarLaplaceStepLaw ι
  exact cone_occupation_moment_eq_persistence hW hC_meas hC_cone ht m
    (iIndepFun_eval_infinitePi μStep)
    fun i ↦ (measurePreserving_eval_infinitePi μStep i).hasLaw

/-- `ConvexCone` wrapper for `cone_occupation_moment_eq_persistence`. -/
theorem convexCone_occupation_moment_eq_persistence {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (K : ConvexCone ℝ (EuclideanSpace ℝ ι)) (hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ ι)))
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {ξ : ℕ → Ω' → EuclideanSpace ℝ ι}
    (hξ_ind : iIndepFun ξ P') (hξ_law : ∀ i, HasLaw (ξ i) (multivarLaplaceStepLaw ι) P') :
    ∫ ω, (occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ euclideanBrownian W s.toNNReal ω) (K : Set (EuclideanSpace ℝ ι)) ω) ^ m ∂P =
      t ^ m * P'.real {ω' | ∀ k ∈ Finset.Icc 1 m,
        ∑ j ∈ Finset.range k, ξ j ω' ∈ (K : Set (EuclideanSpace ℝ ι))} :=
  cone_occupation_moment_eq_persistence hW hK_meas (fun _ _ hr hx ↦ K.smul_mem hr hx) ht m
    hξ_ind hξ_law

end ConeOccupationMoments

/-! ### 4. Positive-orthant witness on `piGluedWienerProcess` and non-cone sharpness -/

section Witnesses

/-- The open positive orthant `{x : EuclideanSpace ℝ ι | ∀ i, 0 < x i}` as a `ConvexCone`. -/
def posOrthantCone (ι : Type*) : ConvexCone ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, 0 < x i}
  smul_mem' _ hc _ hx i := mul_pos hc (hx i)
  add_mem' _ hx _ hy i := add_pos (hx i) (hy i)

/-- Borel measurability of `(posOrthantCone ι : Set (EuclideanSpace ℝ ι))` on finite index types.
-/
theorem measurableSet_posOrthantCone (ι : Type*) [Finite ι] :
    MeasurableSet ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) :
      Set (EuclideanSpace ℝ ι)) :=
  measurableSet_forall_mem (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
    measurableSet_Ioi

private lemma gaussianReal_Ioi_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ioi 0) = (2 : ℝ≥0∞)⁻¹ := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hneg : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi 0) := by
    have hm := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi (0 : ℝ)))
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))
    rw [Measure.map_apply measurable_neg measurableSet_Ioi] at hm
    change gaussianReal 0 v {x : ℝ | x < 0} = _
    simpa [Set.preimage, neg_pos] using hm
  have h0 : gaussianReal 0 v {0} = 0 := measure_singleton 0
  have huniv : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      Set.mem_univ, iff_true]; exact lt_trichotomy x 0
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      rcases hx2 with h | h
      · linarith [Set.mem_Iio.mp hx1, Set.mem_singleton_iff.mp h]
      · linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp h]
  have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      by linarith [Set.mem_singleton_iff.mp hx1, Set.mem_Ioi.mp hx2]
  have hsum : gaussianReal 0 v (Set.Iio 0) +
      (gaussianReal 0 v {0} + gaussianReal 0 v (Set.Ioi 0)) = 1 := by
    rw [← measure_union hdisj2 measurableSet_Ioi,
      ← measure_union hdisj1 (MeasurableSet.union (measurableSet_singleton 0) measurableSet_Ioi),
      huniv, measure_univ]
  rw [hneg, h0, zero_add, ← two_mul, mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

/-- The multivariate Laplace step hits the open positive orthant `{x | ∀ i, 0 < x i}` with exact
probability `1 / 2 ^ Fintype.card ι`. -/
theorem posOrthant_multivarLaplaceStepLaw (ι : Type*) [Fintype ι] :
    (multivarLaplaceStepLaw ι).real
        ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) =
      1 / (2 : ℝ) ^ Fintype.card ι := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hS := measurableSet_posOrthantCone ι
  have heq : multivarLaplaceStepLaw ι
      ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
    rw [multivarLaplaceStepLaw, Measure.bind_apply hS
      (measurable_pi_gaussianReal_toNNReal ι).aemeasurable]
    have hpre : (WithLp.toLp 2 ⁻¹' ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))) = Set.univ.pi fun _ : ι ↦ Set.Ioi (0 : ℝ) := by
      ext x; exact (Set.mem_univ_pi.trans <| forall_congr' fun _ ↦ Set.mem_Ioi).symm
    have htoLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    have hconst : (fun e : ℝ ↦ ((Measure.pi fun _ : ι ↦ gaussianReal 0 e.toNNReal).map
        (WithLp.toLp 2)) ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι))) =ᵐ[expMeasure 1]
        fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
      filter_upwards [ae_pos_gammaMeasure 1 1] with e he
      rw [Measure.map_apply htoLp hS, hpre, Measure.pi_pi]
      simp [gaussianReal_Ioi_zero_eq_half (Real.toNNReal_pos.mpr he).ne', Finset.prod_const,
        Finset.card_univ]
    rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]
  rw [Measure.real, heq, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    inv_pow, one_div]

/-- Intended-domain witness: for `piGluedWienerProcess ι` under `piGluedWienerMeasure ι`, the
moments of the positive-orthant occupation time match the `multivarLaplaceStepLaw ι` random-walk
persistence probabilities, and the first moment equals `t / 2 ^ Fintype.card ι` (for `Fin 2`,
`t / 4`). -/
theorem posOrthant_occupation_moment_piGluedWienerProcess (ι : Type*) [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∫ ω, (occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ euclideanBrownian (piGluedWienerProcess ι) s.toNNReal ω)
        ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))
        ω) ^ m ∂(piGluedWienerMeasure ι) =
      t ^ m * (Measure.infinitePi fun _ : ℕ ↦ multivarLaplaceStepLaw ι).real
        {ξ | ∀ k ∈ Finset.Icc 1 m,
          ∑ j ∈ Finset.range k, ξ j ∈
            ((posOrthantCone ι : ConvexCone ℝ (EuclideanSpace ℝ ι)) :
              Set (EuclideanSpace ℝ ι))} :=
  cone_occupation_moment_eq_infinitePi_persistence (isIndepBrownian_piGluedWienerProcess ι)
    (measurableSet_posOrthantCone ι)
    (fun _ _ hr hx ↦ (posOrthantCone ι).smul_mem hr hx) ht m

/-- Explicit first-moment witness on `piGluedWienerProcess (Fin 2)`: the expected occupation time
of planar Brownian motion in the positive quadrant `{x | 0 < x 0 ∧ 0 < x 1}` during `[0, t]` is
exactly `t / 4` (strictly positive for `t > 0`). -/
theorem posQuadrant_occupation_moment_one_piGluedWienerProcess {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ euclideanBrownian (piGluedWienerProcess (Fin 2)) s.toNNReal ω)
        ((posOrthantCone (Fin 2) : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ω ∂(piGluedWienerMeasure (Fin 2)) =
      t / 4 := by
  let Q2 : Set (EuclideanSpace ℝ (Fin 2)) := (posOrthantCone (Fin 2) : ConvexCone ℝ _)
  have hm := posOrthant_occupation_moment_piGluedWienerProcess (Fin 2) ht 1
  simp only [pow_one] at hm
  have h1 :
      {ξ : ℕ → EuclideanSpace ℝ (Fin 2) |
        ∀ k ∈ Finset.Icc 1 1, ∑ j ∈ Finset.range k, ξ j ∈ Q2} = Function.eval 0 ⁻¹' Q2 := by
    ext ξ; simp [Finset.Icc_self]
  change _ = t * (Measure.infinitePi fun _ : ℕ ↦ multivarLaplaceStepLaw (Fin 2)).real
    {ξ | ∀ k ∈ Finset.Icc 1 1, ∑ j ∈ Finset.range k, ξ j ∈ Q2} at hm
  rw [h1, (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ multivarLaplaceStepLaw (Fin 2)) 0).measureReal_preimage
      (measurableSet_posOrthantCone (Fin 2)).nullMeasurableSet] at hm
  have hev := posOrthant_multivarLaplaceStepLaw (Fin 2)
  change (multivarLaplaceStepLaw (Fin 2)).real Q2 = 1 / (2 : ℝ) ^ Fintype.card (Fin 2) at hev
  rw [Fintype.card_fin] at hev
  norm_num at hev
  rw [hev] at hm
  simpa [div_eq_mul_inv] using hm

/-- Sharpness counterexample: the scaling law `𝔼[A_t(S)] = t * p` fails without the cone
hypothesis. For the unit ball `S = Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`, the normalized
expected occupation time at `t = 1` is at least `1 / 8`, whereas at `t = 10^6` it is strictly less
than `1 / 8`. -/
theorem nonCone_unitBall_occupation_moment_fails :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let occ (t : ℝ) := occupationTime (volume.restrict (Set.Ioc 0 t))
      (fun s ω ↦ euclideanBrownian (piGluedWienerProcess (Fin 2)) s.toNNReal ω) S
    (∃ r : ℝ, r > 0 ∧ ∃ x ∈ S, r • x ∉ S) ∧
      (1 / 8 : ℝ) ≤ ∫ ω, occ 1 ω ∂(piGluedWienerMeasure (Fin 2)) ∧
      (1000000 : ℝ)⁻¹ * ∫ ω, occ 1000000 ω ∂(piGluedWienerMeasure (Fin 2)) < 1 / 8 := by
  intro S occ
  have hnot_cone : ∃ r : ℝ, r > 0 ∧ ∃ x ∈ S, r • x ∉ S := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    have hx₀_norm : ‖x₀‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
      norm_num [x₀, Fin.sum_univ_two]
    refine ⟨(2 : ℝ), by norm_num, x₀, ?_, ?_⟩
    · simp [S, Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
    · simp only [S, Metric.mem_ball, dist_zero_right, not_lt]
      rw [norm_smul, hx₀_norm]; norm_num
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hW := isIndepBrownian_piGluedWienerProcess (Fin 2)
  let B := euclideanBrownian (piGluedWienerProcess (Fin 2))
  have hB_meas (s : ℝ≥0) : Measurable (B s) :=
    measurable_euclideanBrownian_eval
      (fun i t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)) s
  have hB_joint : Measurable (fun p : (Fin 2 → ℕ → C(unitInterval, ℝ)) × ℝ≥0 ↦ B p.2 p.1) :=
    measurable_uncurry_euclideanBrownian
      (fun i t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i))
      fun i ω ↦ continuous_gluedWienerProcess (ω i)
  let pS : ℝ → ℝ := fun s ↦ (piGluedWienerMeasure (Fin 2)).real {ω | B s.toNNReal ω ∈ S}
  have hpS_meas : StronglyMeasurable pS := by
    let G : (Fin 2 → ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun p ↦
      Set.indicator S (fun _ ↦ (1 : ℝ)) (B p.2.toNNReal p.1)
    have hG_meas : Measurable G :=
      (measurable_const.indicator hS_meas).comp
        (hB_joint.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    have hpS_eq : pS = fun s ↦ ∫ ω, G (ω, s) ∂(piGluedWienerMeasure (Fin 2)) := by
      ext s
      have hs_meas : MeasurableSet {ω | B s.toNNReal ω ∈ S} := hB_meas s.toNNReal hS_meas
      rw [show (fun ω ↦ G (ω, s)) = Set.indicator {ω | B s.toNNReal ω ∈ S} (fun _ ↦ (1 : ℝ)) by
        ext ω; by_cases hω : B s.toNNReal ω ∈ S <;> simp [G, hω],
        integral_indicator hs_meas, setIntegral_one_eq_measureReal]
    rw [hpS_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_left'
  have hpS_int (a b : ℝ) : IntervalIntegrable pS volume a b := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := ⟨by simp⟩
    exact intervalIntegrable_iff.mpr <| Integrable.of_bound hpS_meas.aestronglyMeasurable 1
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hfub (t : ℝ) (ht : 0 ≤ t) :
      ∫ ω, occ t ω ∂(piGluedWienerMeasure (Fin 2)) = ∫ s in (0 : ℝ)..t, pS s := by
    let F : (Fin 2 → ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun p ↦
      Set.indicator S (fun _ ↦ (1 : ℝ)) (B p.2.toNNReal p.1)
    have hF_meas : Measurable F :=
      (measurable_const.indicator hS_meas).comp
        (hB_joint.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    let αt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have hαt : IsFiniteMeasure αt := ⟨by simp [αt]⟩
    have hF_int : Integrable F ((piGluedWienerMeasure (Fin 2)).prod αt) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : B p.2.toNNReal p.1 ∈ S <;> simp [F, hp]
    have hton := MeasureTheory.integral_prod F hF_int
    rw [intervalIntegral.integral_of_le ht]
    change ∫ ω, ∫ s, F (ω, s) ∂αt ∂(piGluedWienerMeasure (Fin 2)) = ∫ s, pS s ∂αt
    rw [← hton, integral_prod_symm F hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    have hs_meas : MeasurableSet {ω | B s.toNNReal ω ∈ S} := hB_meas s.toNNReal hS_meas
    rw [show (fun ω ↦ F (ω, s)) = Set.indicator {ω | B s.toNNReal ω ∈ S} (fun _ ↦ (1 : ℝ)) by
      ext ω; by_cases hω : B s.toNNReal ω ∈ S <;> simp [F, hω]]
    rw [integral_indicator hs_meas, setIntegral_one_eq_measureReal]
  have hprob_lower {s : ℝ} (hs0 : 0 ≤ s) : 1 - 4 * s ≤ pS s := by
    let μ := piGluedWienerMeasure (Fin 2)
    have hcoord (i : Fin 2) :
        μ.real {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) i s.toNNReal ω) ^ 2} ≤ 2 * s := by
      have hlaw := (hW.toIsIndepPreBrownian.coord i).hasLaw_eval s.toNNReal
      have hsq : MemLp (piGluedWienerProcess (Fin 2) i s.toNNReal) 2 μ :=
        hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
      have hvar : ∫ ω, (piGluedWienerProcess (Fin 2) i s.toNNReal ω) ^ 2 ∂μ = s := by
        have heq := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
          ((continuous_pow 2).aestronglyMeasurable)
        have hv : variance (id : ℝ → ℝ) (gaussianReal 0 s.toNNReal) = s := by
          rw [variance_id_gaussianReal, Real.coe_toNNReal s hs0]
        have hmean : ∫ x : ℝ, id x ∂gaussianReal 0 s.toNNReal = 0 := integral_id_gaussianReal
        rw [variance_eq_integral aemeasurable_id, hmean] at hv
        simp only [id_eq, sub_zero] at hv
        simpa [Function.comp_def] using heq.trans hv
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (ae_of_all μ fun ω ↦ sq_nonneg _)
        (hsq.integrable_sq) (1 / 2 : ℝ)
      rw [hvar] at hm
      linarith
    have hsub : {ω | B s.toNNReal ω ∈ S}ᶜ ⊆
        {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 0 s.toNNReal ω) ^ 2} ∪
          {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 1 s.toNNReal ω) ^ 2} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, Metric.mem_ball, dist_zero_right,
        not_lt, Set.mem_union] at hω ⊢
      have hsq : 1 ≤ (piGluedWienerProcess (Fin 2) 0 s.toNNReal ω) ^ 2 +
          (piGluedWienerProcess (Fin 2) 1 s.toNNReal ω) ^ 2 := by
        have h2 : (1 : ℝ) ^ 2 ≤ ‖B s.toNNReal ω‖ ^ 2 := pow_le_pow_left₀ zero_le_one hω 2
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, B] using h2
      by_contra hnot; push Not at hnot; linarith
    have hcompl : μ.real ({ω | B s.toNNReal ω ∈ S}ᶜ) ≤ 4 * s := by
      calc μ.real ({ω | B s.toNNReal ω ∈ S}ᶜ)
          ≤ μ.real ({ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 0 s.toNNReal ω) ^ 2} ∪
              {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 1 s.toNNReal ω) ^ 2}) :=
            measureReal_mono hsub
        _ ≤ μ.real {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 0 s.toNNReal ω) ^ 2} +
              μ.real {ω | (1 / 2 : ℝ) ≤ (piGluedWienerProcess (Fin 2) 1 s.toNNReal ω) ^ 2} :=
            measureReal_union_le _ _
        _ ≤ 2 * s + 2 * s := add_le_add (hcoord 0) (hcoord 1)
        _ = 4 * s := by ring
    have hcomp_eq : μ.real ({ω | B s.toNNReal ω ∈ S}ᶜ) = 1 - μ.real {ω | B s.toNNReal ω ∈ S} := by
      change μ.real ((B s.toNNReal ⁻¹' S)ᶜ) = 1 - μ.real (B s.toNNReal ⁻¹' S)
      rw [measureReal_compl (hB_meas s.toNNReal hS_meas)]
      simp [Measure.real]
    change 1 - 4 * s ≤ μ.real {ω | B s.toNNReal ω ∈ S}
    linarith
  have hprob_upper {s : ℝ} (hs : 0 < s) : pS s ≤ 1 / Real.sqrt s := by
    have hsub : {ω | B s.toNNReal ω ∈ S} ⊆
        {ω | |piGluedWienerProcess (Fin 2) 0 s.toNNReal ω| ≤ 1} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, S, Metric.mem_ball, dist_zero_right] at hω ⊢
      have hsq : (piGluedWienerProcess (Fin 2) 0 s.toNNReal ω) ^ 2 < 1 := by
        have h2 : ‖B s.toNNReal ω‖ ^ 2 < 1 := by
          simpa using pow_lt_pow_left₀ hω (norm_nonneg _) (Nat.succ_ne_zero 1)
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          B, euclideanBrownian_apply] at h2
        linarith [sq_nonneg (piGluedWienerProcess (Fin 2) 1 s.toNNReal ω)]
      exact (sq_le_one_iff_abs_le_one _).mp hsq.le
    have hlaw := (hW.toIsIndepPreBrownian.coord 0).hasLaw_eval s.toNNReal
    have hm_set : MeasurableSet {x : ℝ | |x| ≤ 1} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hle1 : (piGluedWienerMeasure (Fin 2)).real {ω | B s.toNNReal ω ∈ S} ≤
        (gaussianReal 0 s.toNNReal).real {x : ℝ | |x| ≤ 1} :=
      (measureReal_mono hsub (μ := piGluedWienerMeasure (Fin 2))).trans_eq
        (hlaw.measureReal_eq hm_set)
    have hgauss : (gaussianReal 0 s.toNNReal).real {x : ℝ | |x| ≤ 1} ≤ 1 / Real.sqrt s := by
      have hsv : (s.toNNReal : ℝ) ≠ 0 := by rw [Real.coe_toNNReal s hs.le]; exact hs.ne'
      rw [gaussianReal_of_var_ne_zero 0 (NNReal.coe_ne_zero.mp hsv)]
      simp only [Measure.real, withDensity_apply _ hm_set]
      have hbd (x : ℝ) : (ENNReal.ofReal (gaussianPDFReal 0 s.toNNReal x) : ℝ≥0∞) ≤
          ENNReal.ofReal (1 / (2 * Real.sqrt s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal_def]; dsimp only; rw [inv_mul_eq_div]
        have hpi2 : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hsq2 : 2 ≤ Real.sqrt (2 * Real.pi) := by
          conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hden : 2 * Real.sqrt s ≤ Real.sqrt (2 * Real.pi * s) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) s]
          exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg s)
        have hden_eq : Real.sqrt (2 * Real.pi * (s.toNNReal : ℝ)) = Real.sqrt (2 * Real.pi * s) :=
          by rw [Real.coe_toNNReal s hs.le]
        have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (s.toNNReal : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        calc Real.exp (-(x - 0) ^ 2 / (2 * (s.toNNReal : ℝ))) /
              Real.sqrt (2 * Real.pi * (s.toNNReal : ℝ))
            ≤ 1 / Real.sqrt (2 * Real.pi * (s.toNNReal : ℝ)) :=
              div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
          _ = 1 / Real.sqrt (2 * Real.pi * s) := by rw [hden_eq]
          _ ≤ 1 / (2 * Real.sqrt s) :=
              one_div_le_one_div_of_le (by positivity) hden
      have hlint : ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (gaussianPDFReal 0 s.toNNReal x) ≤
          ENNReal.ofReal (1 / (2 * Real.sqrt s)) * volume {x : ℝ | |x| ≤ 1} := by
        calc ∫⁻ x in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (gaussianPDFReal 0 s.toNNReal x)
            ≤ ∫⁻ _ in {x : ℝ | |x| ≤ 1}, ENNReal.ofReal (1 / (2 * Real.sqrt s)) :=
              setLIntegral_mono' hm_set fun x _ ↦ hbd x
          _ = ENNReal.ofReal (1 / (2 * Real.sqrt s)) * volume {x : ℝ | |x| ≤ 1} := by
              rw [setLIntegral_const]
      have hvol : volume {x : ℝ | |x| ≤ 1} = 2 := by
        rw [show {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 by ext x; simp [abs_le],
          Real.volume_Icc]; norm_num
      rw [hvol] at hlint
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) hlint
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at hreal
      refine hreal.trans_eq ?_; field_simp
    exact hle1.trans hgauss
  have h1 : (1 / 8 : ℝ) ≤ ∫ ω, occ 1 ω ∂(piGluedWienerMeasure (Fin 2)) := by
    rw [hfub 1 zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 4 : ℝ))
        (hpS_int 0 (1 / 4)) (hpS_int (1 / 4) 1)]
    have htail : 0 ≤ ∫ s in (1 / 4 : ℝ)..1, pS s :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ measureReal_nonneg
    have hhead : (1 / 8 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 4), pS s := by
      have hlin_int : IntervalIntegrable (fun s : ℝ ↦ 1 - 4 * s) volume 0 (1 / 4) :=
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - 4 * s).intervalIntegrable 0 (1 / 4)
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hlin_int (hpS_int 0 (1 / 4))
        fun s hs ↦ hprob_lower hs.1
      have hd (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) (1 / 4)) :
          HasDerivAt (fun t : ℝ ↦ t - 2 * t ^ 2) (1 - 4 * x) x := by
        have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 2)
        exact h.congr_deriv (by ring)
      have hval : ∫ s in (0 : ℝ)..(1 / 4), (1 - 4 * s) = 1 / 8 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int]; norm_num
      linarith
    linarith
  have h2 : (1000000 : ℝ)⁻¹ * ∫ ω, occ 1000000 ω ∂(piGluedWienerMeasure (Fin 2)) < 1 / 8 := by
    rw [hfub 1000000 (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals (b := (10000 : ℝ))
        (hpS_int 0 10000) (hpS_int 10000 1000000)]
    have hhead : ∫ s in (0 : ℝ)..10000, pS s ≤ 10000 := by
      have hle := intervalIntegral.integral_mono_on (by norm_num) (hpS_int 0 10000)
        (intervalIntegrable_const (c := (1 : ℝ))) fun _ _ ↦ measureReal_le_one
      simpa using hle
    have htail : ∫ s in (10000 : ℝ)..1000000, pS s ≤ 9900 := by
      have hle := intervalIntegral.integral_mono_on (by norm_num) (hpS_int 10000 1000000)
        (intervalIntegrable_const (c := (1 / 100 : ℝ))) fun s hs ↦ by
        have hs0 : 0 < s := by linarith [hs.1]
        have hsq : 100 ≤ Real.sqrt s := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
          exact Real.sqrt_le_sqrt (by linarith [hs.1])
        exact (hprob_upper hs0).trans (one_div_le_one_div_of_le (by norm_num) hsq)
      norm_num at hle
      exact hle
    nlinarith
  exact ⟨hnot_cone, h1, h2⟩

end Witnesses

end Papers.arxiv_2406_09886
