module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Bar, Vladimir Pozdnyakov, "High
   Dimensional Space Oddity", arXiv:2409.13046 (v2), https://arxiv.org/abs/2409.13046. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_13046.Defs
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Cdf.QuantileConvergence
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2409_13046.RatioNormality
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Random-Line Nearest-Vertex Geometry and Blocked-Light Phase Transition (`arXiv:2409.13046v2`)

This module formalizes the uniform-sphere bridge, Euclidean projection formulas, sign-vertex
optimality, half-normal distributional representations, law of large numbers and delta-method
asymptotic normality for the nearest-vertex angle and distance, the three-regime blocked-light
phase transition, and the Section 4 worked examples in Bar and Pozdnyakov, *High Dimensional Space
Oddity* (`arXiv:2409.13046v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_13046.hasLaw_stdNormal_euclidean`,
  `Papers.arxiv_2409_13046.hasLaw_sphereDirection_stdNormal`,
  `Papers.arxiv_2409_13046.lineHitProb_eq_blockedLightFraction`: uniform-sphere bridge.
* `Papers.arxiv_2409_13046.infDist_sq_originLine_of_mem_cubeVertices`,
  `Papers.arxiv_2409_13046.originLine_inter_closedBall_nonempty_iff`,
  `Papers.arxiv_2409_13046.prop_signVertex_closest`: projection and sign-vertex optimality.
* `Papers.arxiv_2409_13046.nearestVertexDist_sq_eq`,
  `Papers.arxiv_2409_13046.cos_nearestVertexAngle_eq`,
  `Papers.arxiv_2409_13046.cos_sq_nearestVertexAngle_eq`,
  `Papers.arxiv_2409_13046.identDistrib_nearestVertexDist_sq_halfNormal`,
  `Papers.arxiv_2409_13046.nearestVertexDist_sq_div_tendsto_ae`,
  `Papers.arxiv_2409_13046.nearestVertexDist_sq_div_tendstoInMeasure`: half-normal formulas and
  laws of large numbers for $d^2 / n$.
* `Papers.arxiv_2409_13046.nearestVertexDist_sq_normality`,
  `Papers.arxiv_2409_13046.corr_cos_and_dist_normality`,
  `Papers.arxiv_2409_13046.corr_mainresult`,
  `Papers.arxiv_2409_13046.blockedLightFraction_phase_transition`,
  `Papers.arxiv_2409_13046.exists_radii_tendsto_blockedLightFraction`,
  `Papers.arxiv_2409_13046.tendsto_blockedLightFraction_one_half_iff`,
  `Papers.arxiv_2409_13046.tendsto_blockedLightFraction_crit_add_one`,
  `Papers.arxiv_2409_13046.tendsto_blockedLightFraction_crit_sub_one`: limit laws, phase
  transition, exact $1/2$-threshold characterization, and $\pm 1$ shift worked examples.

## Source correspondence

* `SpaceOddity.tex` lines 261–326: `lineHitProb_eq_blockedLightFraction`,
  `prop_signVertex_closest`, `nearestVertexDist_sq_eq`, `cos_nearestVertexAngle_eq`,
  `cos_sq_nearestVertexAngle_eq`, `identDistrib_nearestVertexDist_sq_halfNormal`,
  `nearestVertexDist_sq_div_tendsto_ae`, `nearestVertexDist_sq_div_tendstoInMeasure`,
  `tendsto_blockedLightFraction_one_half_iff`, `tendsto_blockedLightFraction_crit_add_one`,
  `tendsto_blockedLightFraction_crit_sub_one`.
* `SpaceOddity.tex` lines 361–399:
  `nearestVertexDist_sq_normality`, `corr_nearestVertexAngle_cos_normality`,
  `corr_nearestVertexDist_normality`, `corr_cos_and_dist_normality`, `corr_mainresult`,
  `blockedLightFraction_phase_transition`, `exists_radii_tendsto_blockedLightFraction`.

## Formalization Notes

* `SpaceOddity.tex` lines 298 and 312 (`arXiv:2409.13046v2`):
  `unadjusted_angle_denom_gt_one_counterexample` and
  `halfNormalSeqMeasure_sum_gt_mul_sum_sq_pos`; see `Papers/arxiv_2409_13046/README.md`.
-/

public section

namespace ProbabilityTheory

noncomputable def iidStdGaussian (n : ℕ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi fun _ ↦ gaussianReal 0 1

instance instIsProbabilityMeasureIidStdGaussian (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (iidStdGaussian n) := by
  dsimp [iidStdGaussian]
  infer_instance

private lemma iidStdGaussian_def (n : ℕ) :
    iidStdGaussian n = MeasureTheory.Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := rfl

private lemma iIndepFun_eval_iidStdGaussian (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i) (iidStdGaussian n) :=
  iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma hasLaw_eval_iidStdGaussian (n : ℕ) (i : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω i) (gaussianReal 0 1) (iidStdGaussian n) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq

end ProbabilityTheory

namespace Papers.arxiv_2409_13046

open Filter Function MeasureTheory Metric ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Real Topology

private instance instIsProbabilityMeasureHalfNormal :
    IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_one zero_lt_one

/-! ### Deterministic Euclidean Projection Geometry -/

private lemma cubeVertices_finite (n : ℕ) : (cubeVertices n).Finite := by
  refine (Set.finite_range fun b : Fin n → Bool ↦
    euclideanOfCoords fun i ↦ if b i then 1 else -1).subset fun v hv ↦ ?_
  rw [mem_cubeVertices_iff] at hv
  refine ⟨fun i ↦ decide (v i = 1), ?_⟩
  ext i
  dsimp only
  rw [euclideanOfCoords_apply]
  rcases hv i with h | h
  · simp [h]
  · simp only [h]
    norm_num

private lemma norm_sq_of_mem_cubeVertices {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : ‖v‖ ^ 2 = (n : ℝ) := by
  rw [mem_cubeVertices_iff] at hv
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h1 : ∀ i : Fin n, v.ofLp i ^ 2 = (1 : ℝ) := by
    intro i
    rcases hv i with h | h
    · simp [h]
    · simp [h]
  simp [h1]

private lemma norm_of_mem_cubeVertices {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : ‖v‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_of_mem_cubeVertices hv]

private lemma originLine_zero (n : ℕ) : originLine (0 : EuclideanSpace ℝ (Fin n)) = {0} := by
  ext z
  simp [eq_comm]

private lemma originLine_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) : originLine (c • y) = originLine y := by
  ext z
  simp only [mem_originLine_iff]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t * c, (mul_smul t c y).trans h⟩,
    fun ⟨t, h⟩ ↦ ⟨t / c, by rw [← mul_smul, div_mul_cancel₀ t hc, h]⟩⟩

private lemma infDist_originLine_eq_norm_sub_proj {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    Metric.infDist x (originLine y) = ‖x - (⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y‖ := by
  set c : ℝ := ⟪x, y⟫_ℝ / ‖y‖ ^ 2
  have hmem : c • y ∈ originLine y := mem_originLine_iff.mpr ⟨c, rfl⟩
  refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem)
    ((Metric.le_infDist ⟨0, mem_originLine_iff.mpr ⟨0, zero_smul ℝ y⟩⟩).mpr fun z hz ↦ ?_)
  obtain ⟨t, rfl⟩ := mem_originLine_iff.mp hz
  have horth : ⟪x - c • y, (c - t) • y⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp [c, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))]
  have hsq : ‖x - c • y‖ ^ 2 ≤ ‖x - t • y‖ ^ 2 := by
    have hsplit : x - t • y = (x - c • y) + (c - t) • y := by
      rw [sub_smul]
      abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖(c - t) • y‖]
  rw [dist_eq_norm]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma norm_sub_proj_sq_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ‖x - (⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)]
  ring

/-- For `v ∈ cubeVertices n` and `y ≠ 0`, the squared distance from `v` to `originLine y` equals
`‖v - (⟪v, y⟫ / ‖y‖^2) • y‖^2 = n - ⟪v, y⟫^2 / ‖y‖^2`. -/
theorem infDist_sq_originLine_of_mem_cubeVertices {n : ℕ} {v y : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) (hy : y ≠ 0) :
    Metric.infDist v (originLine y) ^ 2 = ‖v - (⟪v, y⟫_ℝ / ‖y‖ ^ 2) • y‖ ^ 2 ∧
      Metric.infDist v (originLine y) ^ 2 = (n : ℝ) - ⟪v, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
  rw [infDist_originLine_eq_norm_sub_proj v hy]
  exact ⟨rfl, by rw [norm_sub_proj_sq_eq v hy, norm_sq_of_mem_cubeVertices hv]⟩

/-- `originLine y` meets `closedBall v r` iff `infDist v (originLine y) ≤ r`. -/
theorem originLine_inter_closedBall_nonempty_iff {n : ℕ}
    (v y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (originLine y ∩ Metric.closedBall v r).Nonempty ↔ Metric.infDist v (originLine y) ≤ r := by
  refine ⟨fun ⟨z, hzL, hzB⟩ ↦ (Metric.infDist_le_dist_of_mem hzL).trans
    (by simpa [dist_comm] using mem_closedBall.mp hzB), fun hle ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [originLine_zero, Metric.infDist_singleton] at hle
    exact ⟨0, by simp [originLine_zero], mem_closedBall.mpr (by simpa [dist_comm] using hle)⟩
  · refine ⟨(⟪v, y⟫_ℝ / ‖y‖ ^ 2) • y, mem_originLine_iff.mpr ⟨_, rfl⟩, ?_⟩
    rwa [mem_closedBall, dist_comm, dist_eq_norm, ← infDist_originLine_eq_norm_sub_proj v hy]

private lemma nearestVertexDist_nonneg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nearestVertexDist y := by
  rw [nearestVertexDist_def]
  exact le_csInf ((cubeVertices_nonempty n).image _) fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg

/-- `originLine y` meets a radius-`r` vertex ball iff `nearestVertexDist y ≤ r`. -/
theorem exists_originLine_inter_closedBall_nonempty_iff {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : (∃ v ∈ cubeVertices n, (originLine y ∩ Metric.closedBall v r).Nonempty) ↔
      nearestVertexDist y ≤ r := by
  let S : Set ℝ := (fun v ↦ Metric.infDist v (originLine y)) '' cubeVertices n
  have hS_fin : S.Finite := (cubeVertices_finite n).image _
  rw [nearestVertexDist_def]
  refine ⟨fun ⟨v, hv, hne⟩ ↦ (csInf_le hS_fin.bddBelow ⟨v, hv, rfl⟩).trans
    ((originLine_inter_closedBall_nonempty_iff v y r).mp hne), fun hle ↦ ?_⟩
  rcases hS_fin.isCompact.sInf_mem ((cubeVertices_nonempty n).image _) with ⟨v, hv, hv_eq⟩
  exact ⟨v, hv, (originLine_inter_closedBall_nonempty_iff v y r).mpr (hv_eq.trans_le hle)⟩

private lemma lineHitProb_eq_measureReal_nearestVertexDist_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Y : Fin n → Ω → ℝ) (r : ℝ) : lineHitProb P Y r =
      P.real {ω | nearestVertexDist (euclideanOfCoords (fun i ↦ Y i ω)) ≤ r} := by
  rw [lineHitProb_def]
  congr 1
  ext ω
  exact exists_originLine_inter_closedBall_nonempty_iff _ r

private lemma measurable_finset_inf' {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun a ↦ s.inf' hs fun b ↦ f b a) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons b s hbs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf b (Finset.mem_cons_self b ∅)
    · simp_rw [Finset.inf'_cons hs']
      exact (hf b (Finset.mem_cons_self b s)).min
        (ih hs' fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private lemma measurable_csInf_cubeVertices {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ v, Measurable (f v)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ sInf ((fun v ↦ f v y) '' cubeVertices n)) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin n)) := (cubeVertices_finite n).toFinset
  have hF : F.Nonempty :=
    let ⟨v, hv⟩ := cubeVertices_nonempty n
    ⟨v, (cubeVertices_finite n).mem_toFinset.mpr hv⟩
  have hcoe : (F : Set (EuclideanSpace ℝ (Fin n))) = cubeVertices n := by
    ext v
    simp [F]
  have hfun : (fun y ↦ sInf ((fun v ↦ f v y) '' cubeVertices n)) = fun y ↦ F.inf' hF (f · y) :=
    funext fun y ↦ (hcoe ▸ Finset.inf'_eq_csInf_image F hF (f · y)).symm
  rw [hfun]
  exact measurable_finset_inf' F hF fun v _ ↦ hf v

private lemma measurable_nearestVertexDist (n : ℕ) :
    Measurable (nearestVertexDist : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [funext nearestVertexDist_def]
  refine measurable_csInf_cubeVertices fun v ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ Metric.infDist v (originLine y)) =
      fun y ↦ if y = 0 then ‖v‖ else ‖v - (⟪v, y⟫_ℝ / ‖y‖ ^ 2) • y‖ := by
    funext y
    split_ifs with hy
    · subst hy
      simp [originLine_zero]
    · exact infDist_originLine_eq_norm_sub_proj v hy
  rw [hfun]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma measurable_nearestVertexAngle (n : ℕ) :
    Measurable (nearestVertexAngle : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [funext nearestVertexAngle_def]
  refine measurable_csInf_cubeVertices fun v ↦ ?_
  change Measurable fun y ↦ lineVertexAngle v y
  rw [funext (lineVertexAngle_def v)]
  fun_prop

/-! ### Uniform Sphere Bridge and Equality with Blocked-Light Shadow Fraction -/

section FixedDimension
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost surely, all coordinates of a standard normal tuple are nonzero. -/
theorem ae_forall_coord_ne_zero {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) : ∀ᵐ ω ∂P, ∀ i : Fin n, Y i ω ≠ 0 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_all_iff]
  intro i
  refine mem_ae_iff.mpr ?_
  have hcompl : ({ω | Y i ω ≠ 0} : Set Ω)ᶜ = Y i ⁻¹' ({0} : Set ℝ) := by
    ext ω
    simp
  rw [hcompl, ← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable (measurableSet_singleton 0),
    (hlaw i).map_eq]
  exact @MeasureTheory.NullSingletonClass.measure_singleton ℝ _ (gaussianReal 0 1) h0 0

private lemma ae_euclidean_ne_zero {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, euclideanOfCoords (fun i ↦ Y i ω) ≠ 0 := by
  filter_upwards [ae_forall_coord_ne_zero hlaw] with ω hω hzero
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.succ_le_iff.mp hn⟩) hzero
  exact hω ⟨0, Nat.succ_le_iff.mp hn⟩ (by simpa using hi)

private lemma hasLaw_stdNormal_pi {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasLaw (fun ω i ↦ Y i ω) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P := by
  rw [← Measure.infinitePi_eq_pi]
  exact hindep.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)

/-- An independent standard normal tuple has law `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem hasLaw_stdNormal_euclidean {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ euclideanOfCoords (fun i ↦ Y i ω))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  have hpi := hasLaw_stdNormal_pi hindep hlaw
  refine ⟨(measurable_euclideanOfCoords n).comp_aemeasurable hpi.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ euclideanOfCoords (fun i ↦ Y i ω)) =
      WithLp.toLp 2 ∘ fun ω i ↦ Y i ω := by
    ext ω i
    simp
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable hpi.aemeasurable,
    hpi.map_eq, ProbabilityTheory.map_pi_eq_stdGaussian]

/-- Radial projection of an independent standard normal vector has law `uniformSphereMeasure`. -/
theorem hasLaw_sphereDirection_stdNormal {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasLaw (fun ω ↦ TauCeti.sphereDirection e (euclideanOfCoords (fun i ↦ Y i ω)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P :=
  (hasLaw_stdNormal_euclidean hindep hlaw).sphereDirection_stdGaussian e

private lemma totalShadow_eq_inter_preimage (n : ℕ) (r : ℝ) :
    totalShadow n r = circumscribingSphere n ∩ nearestVertexDist ⁻¹' Set.Iic r := by
  ext x
  simp only [mem_totalShadow_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
    ← exists_originLine_inter_closedBall_nonempty_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨z, hzL, hzB⟩ ↦
    let ⟨v, hv, hzv⟩ := mem_vertexBallArrangement_iff.mp hzB
    ⟨v, hv, z, hzL, hzv⟩,
    fun ⟨v, hv, z, hzL, hzv⟩ ↦ ⟨z, hzL, mem_vertexBallArrangement_iff.mpr ⟨v, hv, hzv⟩⟩⟩

private lemma measurableSet_totalShadow (n : ℕ) (r : ℝ) : MeasurableSet (totalShadow n r) := by
  rw [totalShadow_eq_inter_preimage, circumscribingSphere_def]
  exact isClosed_sphere.measurableSet.inter ((measurable_nearestVertexDist n) measurableSet_Iic)

/-- In every dimension `n ≥ 1`, `lineHitProb P Y r` equals `blockedLightFraction n r`. -/
theorem lineHitProb_eq_blockedLightFraction {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) (r : ℝ) :
    lineHitProb P Y r = blockedLightFraction n r := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hR_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hfinrank : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hn_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hfinrank
  let e : Metric.sphere (0 : E) 1 := ⟨(Real.sqrt n)⁻¹ • onesVertex n, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos,
      norm_of_mem_cubeVertices (onesVertex_mem_cubeVertices n), inv_mul_cancel₀ hR_pos.ne']⟩
  let y : Ω → E := fun ω ↦ euclideanOfCoords (fun i ↦ Y i ω)
  let U : Ω → Metric.sphere (0 : E) 1 := fun ω ↦ TauCeti.sphereDirection e (y ω)
  have hU_law := hasLaw_sphereDirection_stdNormal hindep hlaw e
  let S_unit : Set (Metric.sphere (0 : E) 1) := {u | Real.sqrt n • (u : E) ∈ totalShadow n r}
  have hS_meas : MeasurableSet S_unit := (measurableSet_totalShadow n r).preimage (by fun_prop)
  have hae_set : ({ω | ∃ v ∈ cubeVertices n,
      (originLine (y ω) ∩ Metric.closedBall v r).Nonempty} : Set Ω) =ᵐ[P] U ⁻¹' S_unit := by
    filter_upwards [ae_euclidean_ne_zero hn hlaw] with ω hω
    simp only [Set.mem_preimage, S_unit, Set.mem_ofPred_eq,
      totalShadow_eq_inter_preimage, Set.mem_inter_iff, Set.mem_Iic]
    have hU_eq : (U ω : E) = ‖y ω‖⁻¹ • y ω := by
      simpa [U, y, NormedSpace.normalize] using TauCeti.coe_sphereDirection_of_ne_zero e hω
    have hline : originLine (Real.sqrt n • (U ω : E)) = originLine (y ω) := by
      rw [hU_eq, smul_smul]
      exact originLine_smul_of_ne_zero
        (mul_ne_zero hR_pos.ne' (inv_ne_zero (norm_ne_zero_iff.mpr hω))) _
    have hmem_sph : Real.sqrt n • (U ω : E) ∈ circumscribingSphere n := by
      rw [mem_circumscribingSphere_iff, norm_smul, Real.norm_of_nonneg hR_pos.le,
        norm_eq_of_mem_sphere (U ω), mul_one]
    rw [and_iff_right hmem_sph, exists_originLine_inter_closedBall_nonempty_iff,
      nearestVertexDist_def, nearestVertexDist_def, hline]
  rw [lineHitProb_def, measureReal_congr hae_set, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hU_law.aemeasurable hS_meas, hU_law.map_eq,
    blockedLightFraction_def, hypersphereArea_def]
  have hscale := TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map
    (E := E) (n - 1) 0 hR_pos
  have hunit := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  rw [finrank_euclideanSpace_fin] at hunit
  have hhaus : ∀ (A : Set E), MeasurableSet A → A ⊆ Metric.sphere 0 (Real.sqrt n) →
      μHE[n - 1] A = ENNReal.ofReal (Real.sqrt n) ^ (n - 1) *
        (volume : Measure E).toSphere
          {u : Metric.sphere (0 : E) 1 | Real.sqrt n • (u : E) ∈ A} := by
    intro A hA hA_sub
    have hres : μHE[n - 1] A =
        ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 (Real.sqrt n))) A := by
      rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hA_sub]
    rw [hres, hscale, hunit, _root_.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hA,
      Measure.map_apply measurable_subtype_coe (hA.preimage (by fun_prop))]
    congr 2
    ext u
    simp only [Set.mem_preimage, zero_add]
    rfl
  have hsub : totalShadow n r ⊆ Metric.sphere (0 : E) (Real.sqrt n) := fun x hx ↦
    mem_sphere_zero_iff_norm.mpr (mem_circumscribingSphere_iff.mp (mem_totalShadow_iff.mp hx).1)
  have hfull_eq : {u : Metric.sphere (0 : E) 1 |
      Real.sqrt n • (u : E) ∈ Metric.sphere (0 : E) (Real.sqrt n)} = Set.univ := by
    ext u
    simp [norm_smul, abs_of_pos hR_pos]
  have hc_ne : (ENNReal.ofReal (Real.sqrt n) ^ (n - 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hR_pos) _).ne'
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
  have huniv_ne : ((volume : Measure E).toSphere Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  rw [hhaus _ (measurableSet_totalShadow n r) hsub,
    hhaus _ isClosed_sphere.measurableSet Set.Subset.rfl, hfull_eq,
    TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  dsimp [S_unit]
  field_simp [hc_ne, huniv_ne]
end FixedDimension

/-! ### Sign-Vertex Optimality and Uniqueness on Random Lines -/

private lemma sign_mem_pair_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sign x = 1 ∨ Real.sign x = -1 :=
  (lt_or_gt_of_ne hx).elim (Or.inr ∘ Real.sign_of_neg) (Or.inl ∘ Real.sign_of_pos)

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma inner_eq_sum_mul {n : ℕ} (v y : EuclideanSpace ℝ (Fin n)) :
    ⟪v, y⟫_ℝ = ∑ i : Fin n, v i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (v i)

private lemma inner_signVertex_eq_sum_abs {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪signVertex y, y⟫_ℝ = ∑ i : Fin n, |y i| := by
  rw [inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [signVertex_apply, sign_mul_self_eq_abs]

private lemma signVertex_mem_cubeVertices {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, y i ≠ 0) : signVertex y ∈ cubeVertices n :=
  mem_cubeVertices_iff.mpr fun i ↦ signVertex_apply y i ▸ sign_mem_pair_of_ne_zero (hy i)

private lemma inner_eq_sum_abs_iff_eq_signVertex {n : ℕ} {v y : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) (hy : ∀ i : Fin n, y i ≠ 0) :
    ⟪v, y⟫_ℝ = ∑ i : Fin n, |y i| ↔ v = signVertex y := by
  rw [mem_cubeVertices_iff] at hv
  have hterm : ∀ i : Fin n, |v i * y i| = |y i| := by
    intro i
    have hv_abs : |v i| = 1 := by
      rcases hv i with h | h
      · simp [h]
      · simp [h]
    rw [abs_mul, hv_abs, one_mul]
  refine ⟨fun hpos ↦ ?_, fun h ↦ h ▸ inner_signVertex_eq_sum_abs y⟩
  have hzero : ∑ i : Fin n, (|y i| - v i * y i) = 0 := by
    rw [Finset.sum_sub_distrib, ← inner_eq_sum_mul, hpos, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    linarith [le_abs_self (v i * y i), hterm i]).mp hzero
  ext i
  rw [signVertex_apply]
  have hi : v i * y i = |y i| := by
    linarith [hall i (Finset.mem_univ i)]
  rcases lt_or_gt_of_ne (hy i) with hlt | hgt
  · rw [abs_of_neg hlt] at hi
    rw [Real.sign_of_neg hlt]
    exact mul_right_cancel₀ (hy i) (by linarith)
  · rw [abs_of_pos hgt] at hi
    rw [Real.sign_of_pos hgt]
    exact mul_right_cancel₀ (hy i) (by linarith)

private lemma abs_inner_le_and_eq_iff_signVertex {n : ℕ} {v y : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) (hy : ∀ i : Fin n, y i ≠ 0) : |⟪v, y⟫_ℝ| ≤ ∑ i : Fin n, |y i| ∧
      (|⟪v, y⟫_ℝ| = ∑ i : Fin n, |y i| ↔ v = signVertex y ∨ v = -signVertex y) := by
  have hhv := mem_cubeVertices_iff.mp hv
  have hterm : ∀ i, |v i * y i| = |y i| := by
    intro i
    have hv_abs : |v i| = 1 := by
      rcases hhv i with h | h
      · simp [h]
      · simp [h]
    rw [abs_mul, hv_abs, one_mul]
  refine ⟨inner_eq_sum_mul v y ▸ (Finset.abs_sum_le_sum_abs _ _).trans (by simp [hterm]), ?_⟩
  rw [abs_eq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    inner_eq_sum_abs_iff_eq_signVertex hv hy, ← neg_eq_iff_eq_neg, ← inner_neg_left,
    inner_eq_sum_abs_iff_eq_signVertex (neg_mem_cubeVertices_iff.mpr hv) hy, neg_eq_iff_eq_neg]

private lemma infDist_signVertex_le_and_eq_iff {n : ℕ} {v y : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) (hy : ∀ i : Fin n, y i ≠ 0) :
    Metric.infDist (signVertex y) (originLine y) ≤ Metric.infDist v (originLine y) ∧
      (Metric.infDist v (originLine y) = Metric.infDist (signVertex y) (originLine y) ↔
        v = signVertex y ∨ v = -signVertex y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨le_of_eq (congrArg (fun u ↦ Metric.infDist u (originLine y)) (Subsingleton.elim _ _)),
      fun _ ↦ Or.inl (Subsingleton.elim v _),
      fun _ ↦ congrArg (fun u ↦ Metric.infDist u (originLine y)) (Subsingleton.elim _ _)⟩
  · have hy_ne : y ≠ 0 := fun hy0 ↦ hy ⟨0, hn⟩
      (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn⟩) hy0)
    have hy_sq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
    have hmem := signVertex_mem_cubeVertices hy
    have hsq_s := (infDist_sq_originLine_of_mem_cubeVertices hmem hy_ne).2
    have hsq_v := (infDist_sq_originLine_of_mem_cubeVertices hv hy_ne).2
    have habs := abs_inner_le_and_eq_iff_signVertex hv hy
    refine ⟨?_, ?_⟩
    · rw [← inner_signVertex_eq_sum_abs] at habs
      have hle : ⟪v, y⟫_ℝ ^ 2 ≤ ⟪signVertex y, y⟫_ℝ ^ 2 := by
        rw [← sq_abs ⟪v, y⟫_ℝ, ← sq_abs ⟪signVertex y, y⟫_ℝ]
        exact pow_le_pow_left₀ (abs_nonneg _) (habs.1.trans (le_abs_self _)) 2
      have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg ‖y‖)
      exact (abs_le_of_sq_le_sq' (by linarith) Metric.infDist_nonneg).2
    · rw [← sq_eq_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg, hsq_v, hsq_s, sub_right_inj,
        div_left_inj₀ hy_sq, inner_signVertex_eq_sum_abs, ← sq_abs ⟪v, y⟫_ℝ,
        sq_eq_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact habs.2

/-- Almost surely, `±signVertex Y` lie in `cubeVertices n` at equal distance from `originLine Y`
and uniquely minimize distance to `originLine Y` over `cubeVertices n`. -/
theorem prop_signVertex_closest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, let y := euclideanOfCoords (fun i ↦ Y i ω)
      signVertex y ∈ cubeVertices n ∧ -signVertex y ∈ cubeVertices n ∧
        Metric.infDist (signVertex y) (originLine y) =
          Metric.infDist (-signVertex y) (originLine y) ∧
        (∀ v ∈ cubeVertices n,
          Metric.infDist (signVertex y) (originLine y) ≤ Metric.infDist v (originLine y)) ∧
        (∀ v ∈ cubeVertices n, Metric.infDist v (originLine y) =
          Metric.infDist (signVertex y) (originLine y) ↔
            v = signVertex y ∨ v = -signVertex y) := by
  have hpi := hasLaw_stdNormal_pi hindep hlaw
  have hae := ae_forall_coord_ne_zero (ProbabilityTheory.hasLaw_eval_iidStdGaussian n)
  rw [ProbabilityTheory.iidStdGaussian_def, ← hpi.map_eq] at hae
  filter_upwards [ae_of_ae_map hpi.aemeasurable hae] with ω hω
  intro y
  have hy : ∀ i : Fin n, y i ≠ 0 := fun i ↦ by simpa [y] using hω i
  have hmem := signVertex_mem_cubeVertices hy
  have hneg := neg_mem_cubeVertices_iff.mpr hmem
  exact ⟨hmem, hneg, ((infDist_signVertex_le_and_eq_iff hneg hy).2.mpr (Or.inr rfl)).symm,
    fun v hv ↦ (infDist_signVertex_le_and_eq_iff hv hy).1,
    fun v hv ↦ (infDist_signVertex_le_and_eq_iff hv hy).2⟩

/-! ### Distributional Representation via Half-Normal Coordinates -/

private lemma nearestVertexDist_eq_infDist_signVertex {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, y i ≠ 0) :
    nearestVertexDist y = Metric.infDist (signVertex y) (originLine y) := by
  rw [nearestVertexDist_def]
  exact le_antisymm
    (csInf_le ((cubeVertices_finite n).image _).bddBelow
      ⟨signVertex y, signVertex_mem_cubeVertices hy, rfl⟩)
    (le_csInf ((cubeVertices_nonempty n).image _) fun _ ⟨v, hv, h⟩ ↦
      h ▸ (infDist_signVertex_le_and_eq_iff hv hy).1)

private lemma norm_sq_euclidean_eq_sum_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ 2 = ∑ i : Fin n, y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- For `n ≥ 1` and `∀ i, y i ≠ 0`, `nearestVertexDist y ^ 2 = n - (∑ |y_i|)^2 / ∑ y_i^2`. -/
theorem nearestVertexDist_sq_eq {n : ℕ} (hn : 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, y i ≠ 0) :
    nearestVertexDist y ^ 2 = (n : ℝ) - (∑ i : Fin n, |y i|) ^ 2 / ∑ i : Fin n, y i ^ 2 := by
  have i0 : Fin n := ⟨0, Nat.succ_le_iff.mp hn⟩
  have hy_ne : y ≠ 0 := fun hy0 ↦ hy i0
    (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i0) hy0)
  rw [nearestVertexDist_eq_infDist_signVertex hy,
    (infDist_sq_originLine_of_mem_cubeVertices (signVertex_mem_cubeVertices hy) hy_ne).2,
    inner_signVertex_eq_sum_abs, norm_sq_euclidean_eq_sum_sq]

/-- For `n ≥ 1` and `∀ i, y i ≠ 0`, `cos (nearestVertexAngle y) = (∑ |y_i|) / √(n ∑ y_i^2)`. -/
theorem cos_nearestVertexAngle_eq {n : ℕ} (hn : 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, y i ≠ 0) : Real.cos (nearestVertexAngle y) =
      (∑ i : Fin n, |y i|) / Real.sqrt ((n : ℝ) * ∑ i : Fin n, y i ^ 2) := by
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hmem := signVertex_mem_cubeVertices hy
  have hy_ne : y ≠ 0 := fun hy0 ↦ hy ⟨0, hn_pos⟩
    (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn_pos⟩) hy0)
  have hsum_nn : 0 ≤ ∑ i : Fin n, |y i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hangle_eq : nearestVertexAngle y = lineVertexAngle (signVertex y) y := by
    rw [nearestVertexAngle_def]
    refine le_antisymm
      (csInf_le ((cubeVertices_finite n).image _).bddBelow ⟨signVertex y, hmem, rfl⟩)
      (le_csInf ((cubeVertices_nonempty n).image _) fun _ ⟨v, hv, h⟩ ↦ ?_)
    dsimp only at h ⊢
    rw [← h, lineVertexAngle_def, lineVertexAngle_def,
      norm_of_mem_cubeVertices hv, norm_of_mem_cubeVertices hmem]
    refine Real.arccos_le_arccos
      (div_le_div_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    rw [inner_signVertex_eq_sum_abs, abs_of_nonneg hsum_nn]
    exact (abs_inner_le_and_eq_iff_signVertex hv hy).1
  have hnorm_y : ‖y‖ = Real.sqrt (∑ i : Fin n, y i ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_euclidean_eq_sum_sq]
  rw [hangle_eq, lineVertexAngle_def, norm_of_mem_cubeVertices hmem, inner_signVertex_eq_sum_abs,
    abs_of_nonneg hsum_nn, hnorm_y, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.cos_arccos (le_trans (by norm_num) (div_nonneg hsum_nn (Real.sqrt_nonneg _))) ?_
  have hcs := abs_real_inner_le_norm (signVertex y) y
  rw [inner_signVertex_eq_sum_abs, abs_of_nonneg hsum_nn, norm_of_mem_cubeVertices hmem,
    hnorm_y, ← Real.sqrt_mul (Nat.cast_nonneg n)] at hcs
  refine (div_le_one ?_).mpr hcs
  rw [Real.sqrt_mul (Nat.cast_nonneg n), ← hnorm_y]
  exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) (norm_pos_iff.mpr hy_ne)

/-- Evaluating `|⟪v, y⟫| / √(‖v‖ * ‖y‖)` as written in the display proof of Proposition 1
exceeds `1` at `n = 1`, `v = (1)`, `y = (4)`, whereas the true cosine ratio equals `1`. -/
theorem unadjusted_angle_denom_gt_one_counterexample :
    let v : EuclideanSpace ℝ (Fin 1) := onesVertex 1
    let y : EuclideanSpace ℝ (Fin 1) := (4 : ℝ) • onesVertex 1
    v ∈ cubeVertices 1 ∧
      1 < |⟪v, y⟫_ℝ| / Real.sqrt (‖v‖ * ‖y‖) ∧
      |⟪v, y⟫_ℝ| / (‖v‖ * ‖y‖) = 1 := by
  intro v y
  have hv_mem : v ∈ cubeVertices 1 := onesVertex_mem_cubeVertices 1
  have hv_norm : ‖v‖ = 1 := by simpa using norm_of_mem_cubeVertices hv_mem
  have hy_norm : ‖y‖ = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm]
    norm_num
  have hinner : |⟪v, y⟫_ℝ| = 4 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
    norm_num
  refine ⟨hv_mem, ?_, ?_⟩
  · rw [hinner, hv_norm, hy_norm, one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hinner, hv_norm, hy_norm]
    norm_num

/-- Squared cosine identity $\cos^2(\theta) = (\sum |y_i|)^2 / (n \sum y_i^2)$ for the nearest
vertex angle. -/
theorem cos_sq_nearestVertexAngle_eq {n : ℕ} (hn : 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, y i ≠ 0) : Real.cos (nearestVertexAngle y) ^ 2 =
      (∑ i : Fin n, |y i|) ^ 2 / ((n : ℝ) * ∑ i : Fin n, y i ^ 2) := by
  rw [cos_nearestVertexAngle_eq hn hy, div_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]

private lemma hasLaw_abs_stdNormal_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasLaw (fun ω (i : Fin n) ↦ |Y i ω|)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.chiMeasure 1 1) P := by
  have hindep_abs := hindep.comp (fun _ x ↦ |x|) (fun _ ↦ continuous_abs.measurable)
  have hlaw_abs : ∀ i, HasLaw (fun ω ↦ |Y i ω|) (TauCeti.Probability.chiMeasure 1 1) P :=
    fun i ↦ hasLaw_abs_stdNormal (hlaw i)
  rw [← Measure.infinitePi_eq_pi]
  exact hindep_abs.hasLaw_infinitePi hlaw_abs
    (aemeasurable_pi_iff.mpr fun i ↦ (hlaw_abs i).aemeasurable)

/-- For `n ≥ 1`, `d^2` on a standard normal random line has the same distribution as the squared
orthogonal distance from `onesVertex n` to the line spanned by `n` independent half-normals. -/
theorem identDistrib_nearestVertexDist_sq_halfNormal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω' → ℝ}
    (hindepY : iIndepFun Y P) (hlawY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (hindepX : iIndepFun X P')
    (hlawX : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P') :
    IdentDistrib (fun ω ↦ nearestVertexDist (euclideanOfCoords (fun i ↦ Y i ω)) ^ 2)
      (fun ω' ↦ ‖onesVertex n - (⟪onesVertex n, euclideanOfCoords (fun i ↦ X i ω')⟫_ℝ /
        ‖euclideanOfCoords (fun i ↦ X i ω')‖ ^ 2) • euclideanOfCoords (fun i ↦ X i ω')‖ ^ 2)
      P P' := by
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ (n : ℝ) - (∑ i : Fin n, z i) ^ 2 / ∑ i : Fin n, z i ^ 2
  have hY_pi := hasLaw_abs_stdNormal_pi hindepY hlawY
  have hX_pi : HasLaw (fun ω' (i : Fin n) ↦ X i ω')
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.chiMeasure 1 1) P' := by
    rw [← Measure.infinitePi_eq_pi]
    exact hindepX.hasLaw_infinitePi hlawX (aemeasurable_pi_iff.mpr fun i ↦ (hlawX i).aemeasurable)
  have hbase : IdentDistrib (fun ω ↦ φ (fun i ↦ |Y i ω|)) (fun ω' ↦ φ (fun i ↦ X i ω')) P P' := by
    simpa [Function.comp_def] using (hY_pi.identDistrib hX_pi).comp (by fun_prop : Measurable φ)
  have haeY : (fun ω ↦ φ (fun i ↦ |Y i ω|)) =ᵐ[P]
      fun ω ↦ nearestVertexDist (euclideanOfCoords (fun i ↦ Y i ω)) ^ 2 := by
    filter_upwards [ae_forall_coord_ne_zero hlawY] with ω hω
    rw [nearestVertexDist_sq_eq hn (fun i ↦ by simpa using hω i)]
    simp [φ]
  have haeX : (fun ω' ↦ φ (fun i ↦ X i ω')) =ᵐ[P'] fun ω' ↦ ‖onesVertex n -
      (⟪onesVertex n, euclideanOfCoords (fun i ↦ X i ω')⟫_ℝ /
        ‖euclideanOfCoords (fun i ↦ X i ω')‖ ^ 2) • euclideanOfCoords (fun i ↦ X i ω')‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_pos_of_hasLaw_halfNormal (hlawX i)] with ω' hω'
    let x : EuclideanSpace ℝ (Fin n) := euclideanOfCoords (fun i ↦ X i ω')
    have i0 : Fin n := ⟨0, Nat.succ_le_iff.mp hn⟩
    have hx_ne : x ≠ 0 := fun hx0 ↦ (hω' i0).ne'
      (by simpa [x] using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i0) hx0)
    rw [norm_sub_proj_sq_eq (onesVertex n) hx_ne,
      norm_sq_of_mem_cubeVertices (onesVertex_mem_cubeVertices n),
      inner_eq_sum_mul, norm_sq_euclidean_eq_sum_sq]
    simp [φ, x]
  exact ⟨hbase.aemeasurable_fst.congr haeY, hbase.aemeasurable_snd.congr haeX,
    by rw [← Measure.map_congr haeY, ← Measure.map_congr haeX, hbase.map_eq]⟩

/-- For an i.i.d. standard normal sequence `Y : ℕ → Ω → ℝ`, the normalized squared nearest-vertex
distance `d_n^2 / n` converges almost surely to `1 - 2 / π`. -/
theorem nearestVertexDist_sq_div_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ k, HasLaw (Y k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ nearestVertexDist (euclideanOfCoords (fun i : Fin n ↦ Y i.val ω)) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 (1 - 2 / Real.pi)) := by
  have hindep_abs : iIndepFun (fun k ω ↦ |Y k ω|) P :=
    hindep.comp (fun _ x ↦ |x|) (fun _ ↦ continuous_abs.measurable)
  have hlaw_abs : ∀ k, HasLaw (fun ω ↦ |Y k ω|) (TauCeti.Probability.chiMeasure 1 1) P :=
    fun k ↦ hasLaw_abs_stdNormal (hlaw k)
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hae_nz : ∀ᵐ ω ∂P, ∀ k : ℕ, Y k ω ≠ 0 := by
    rw [ae_all_iff]
    intro k
    refine mem_ae_iff.mpr ?_
    have hcompl : ({ω | Y k ω ≠ 0} : Set Ω)ᶜ = Y k ⁻¹' ({0} : Set ℝ) := by
      ext ω
      simp
    rw [hcompl, ← Measure.map_apply_of_aemeasurable (hlaw k).aemeasurable
      (measurableSet_singleton 0), (hlaw k).map_eq]
    exact @MeasureTheory.NullSingletonClass.measure_singleton ℝ _ (gaussianReal 0 1) h0 0
  filter_upwards [halfNormal_one_sub_ratio_tendsto_ae hindep_abs hlaw_abs, hae_nz] with ω hlim hnz
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [nearestVertexDist_sq_eq hn (fun i ↦ by simpa using hnz i.val)]
  simp only [euclideanOfCoords_apply, sq_abs,
    Fin.sum_univ_eq_sum_range (fun k ↦ |Y k ω|) n,
    Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω ^ 2) n]
  field_simp [hn_ne]

/-- For an i.i.d. standard normal sequence `Y : ℕ → Ω → ℝ`, the normalized squared nearest-vertex
distance `d_n^2 / n` converges in probability (`TendstoInMeasure`) to `1 - 2 / π`. -/
theorem nearestVertexDist_sq_div_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ k, HasLaw (Y k) (gaussianReal 0 1) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦
        nearestVertexDist (euclideanOfCoords (fun i : Fin n ↦ Y i.val ω)) ^ 2 / (n : ℝ))
      Filter.atTop (fun _ ↦ 1 - 2 / Real.pi) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (nearestVertexDist_sq_div_tendsto_ae hindep hlaw)
  have hvec : AEMeasurable (fun ω ↦ euclideanOfCoords (fun i : Fin n ↦ Y i.val ω)) P :=
    (measurable_euclideanOfCoords n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i.val).aemeasurable)
  exact ((((measurable_nearestVertexDist n).pow_const 2).div_const (n : ℝ)).comp_aemeasurable
    hvec).aestronglyMeasurable

/-! ### Canonical Half-Normal Sequence Transfer and Delta-Method Asymptotics -/

/-- Canonical infinite product probability measure of standard half-normal laws on `ℕ → ℝ`. -/
noncomputable def halfNormalSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1

/-- Definitional unfolding of `halfNormalSeqMeasure`. -/
theorem halfNormalSeqMeasure_def : halfNormalSeqMeasure =
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1 := by rfl

/-- `halfNormalSeqMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureHalfNormalSeqMeasure :
    IsProbabilityMeasure halfNormalSeqMeasure := by
  rw [halfNormalSeqMeasure_def]
  infer_instance

/-- Under the i.i.d. standard half-normal measure `halfNormalSeqMeasure`, the literal unsquared
inequality $s \le n t$ fails with strictly positive probability for every $n \ge 1$. -/
theorem halfNormalSeqMeasure_sum_gt_mul_sum_sq_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < halfNormalSeqMeasure {ω : ℕ → ℝ |
      (n : ℝ) * ∑ i ∈ Finset.range n, ω i ^ 2 < ∑ i ∈ Finset.range n, ω i} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let I : Set ℝ := Set.Ioo 0 (1 / (n : ℝ))
  let B : Set (ℕ → ℝ) := Set.pi (Finset.range n) fun _ ↦ I
  have hsub : B ⊆ {ω : ℕ → ℝ |
      (n : ℝ) * ∑ i ∈ Finset.range n, ω i ^ 2 < ∑ i ∈ Finset.range n, ω i} := by
    intro ω hω
    change (n : ℝ) * ∑ i ∈ Finset.range n, ω i ^ 2 < ∑ i ∈ Finset.range n, ω i
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun i hi ↦ ?_
    rcases hω i hi with ⟨hlo, hhi⟩
    have hmul : (n : ℝ) * ω i < 1 := (lt_div_iff₀' hn_pos).mp hhi
    nlinarith
  have hgauss_pos : 0 < gaussianReal 0 1 I := by
    have hlt : ((0 : ℝ) : EReal) < ((1 / (n : ℝ) : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by positivity)
    have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero hlt
    rwa [EReal.preimage_coe_Ioo] at hp
  have hchi_pos : 0 < TauCeti.Probability.chiMeasure 1 1 I := by
    have hmap := (hasLaw_abs_stdNormal (HasLaw.id (μ := gaussianReal 0 1))).map_eq.symm
    rw [hmap, Measure.map_apply (by fun_prop) isOpen_Ioo.measurableSet]
    exact hgauss_pos.trans_le (measure_mono fun x hx ↦ by
      change |x| ∈ I
      rwa [abs_of_pos hx.1])
  have hB_pos : 0 < halfNormalSeqMeasure B := by
    dsimp [B]
    rw [halfNormalSeqMeasure_def,
      Measure.infinitePi_pi (μ := fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1)
        (fun _ _ ↦ isOpen_Ioo.measurableSet),
      Finset.prod_const, Finset.card_range]
    exact ENNReal.pow_pos hchi_pos n
  exact hB_pos.trans_le (measure_mono hsub)

private lemma iIndepFun_halfNormalSeqCoord :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) halfNormalSeqMeasure :=
  halfNormalSeqMeasure_def ▸ iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma hasLaw_halfNormalSeqCoord (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (TauCeti.Probability.chiMeasure 1 1) halfNormalSeqMeasure :=
  halfNormalSeqMeasure_def ▸ ⟨(measurable_pi_apply i).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.chiMeasure 1 1) i⟩

private lemma map_abs_stdNormal_comp_eq_halfNormalSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) : P.map (fun ω ↦ Φ (fun i ↦ |Y i ω|)) =
      halfNormalSeqMeasure.map (fun ω : ℕ → ℝ ↦ Φ (fun i : Fin n ↦ ω i.val)) := by
  have hY_pi := hasLaw_abs_stdNormal_pi hindep hlaw
  have hindep_fin := iIndepFun_halfNormalSeqCoord.precomp (Fin.val_injective (n := n))
  have hlaw_fin : ∀ i : Fin n, HasLaw (fun ω : ℕ → ℝ ↦ ω i.val)
      (TauCeti.Probability.chiMeasure 1 1) halfNormalSeqMeasure :=
    fun i ↦ hasLaw_halfNormalSeqCoord i.val
  have hω_pi : HasLaw (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.val)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.chiMeasure 1 1) halfNormalSeqMeasure := by
    rw [← Measure.infinitePi_eq_pi]
    exact hindep_fin.hasLaw_infinitePi hlaw_fin
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw_fin i).aemeasurable)
  change P.map (Φ ∘ fun ω (i : Fin n) ↦ |Y i ω|) =
    halfNormalSeqMeasure.map (Φ ∘ fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.val)
  rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hY_pi.aemeasurable, hY_pi.map_eq,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hω_pi.aemeasurable, hω_pi.map_eq]

private lemma aemeasurable_euclidean_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    AEMeasurable (fun ω ↦ euclideanOfCoords (fun i ↦ Y i ω)) P :=
  (measurable_euclideanOfCoords n).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)

section VaryingDimension
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → Fin n → Ω n → ℝ}

private lemma tendstoInDistribution_varying_congr_eventually {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X W : (n : ℕ) → Ω n → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P Q)
    (hW_meas : ∀ n, AEMeasurable (W n) (P n)) (hXW : ∀ᶠ n in atTop, X n =ᵐ[P n] W n) :
    TendstoInDistribution W atTop (id : ℝ → ℝ) P Q :=
  ⟨hW_meas, measurable_id.aemeasurable, hX.tendsto.congr' <| by
    filter_upwards [hXW] with n hn
    exact Subtype.ext (Measure.map_congr hn)⟩

private lemma tendstoInDistribution_sqrt_transfer_halfNormal
    (hindep : ∀ n, iIndepFun (Y n) (P n)) (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n))
    {φ : (n : ℕ) → (Fin n → ℝ) → ℝ} (hφ : ∀ n, Measurable (φ n)) {θ v : ℝ}
    (hθ : 0 < θ) (hv : 0 ≤ v) {Ψ : ℕ → (ℕ → ℝ) → ℝ}
    (hΨ : TendstoInDistribution Ψ atTop (id : ℝ → ℝ)
      (fun _ ↦ halfNormalSeqMeasure) (gaussianReal 0 v.toNNReal))
    (heq : ∀ (n : ℕ) (ω : ℕ → ℝ), Real.sqrt n * (φ n (fun i ↦ ω i.val) - θ) = Ψ n ω) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n * (Real.sqrt (φ n (fun i ↦ |Y n i ω|)) - Real.sqrt θ))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (v / (4 * θ)).toNNReal) := by
  have hU_meas : ∀ n, AEMeasurable (fun ω ↦ φ n (fun i ↦ |Y n i ω|)) (P n) := fun n ↦
    (hφ n).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
      continuous_abs.measurable.comp_aemeasurable (hlaw n i).aemeasurable)
  have hU : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (φ n (fun i ↦ |Y n i ω|) - θ))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 v.toNNReal) :=
    ⟨fun n ↦ ((hU_meas n).sub_const _).const_mul _, measurable_id.aemeasurable,
      hΨ.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective <| Eq.symm <|
        (map_abs_stdNormal_comp_eq_halfNormalSeq (hindep n) (hlaw n)
          (((hφ n).sub_const _).const_mul _)).trans (by
            congr 1
            ext ω
            exact heq n ω)⟩
  have hraw := hU.smul_sub_of_measurable_of_hasFDerivAt
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hU_meas
    Real.continuous_sqrt.measurable (Real.hasDerivAt_sqrt hθ.ne').hasFDerivAt
  set c : ℝ := 1 / (2 * Real.sqrt θ)
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * v.toNNReal = (v / (4 * θ)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ (div_nonneg hv (by positivity))]
    dsimp [c]
    field_simp [hθ.ne', (Real.sqrt_pos.mpr hθ).ne']
    rw [Real.sq_sqrt hθ.le]
    ring
  refine ⟨fun n ↦ (((Real.continuous_sqrt.measurable.comp_aemeasurable (hU_meas n)).sub_const
    _).const_mul _), measurable_id.aemeasurable,
    (hraw.tendsto.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl).trans
      (le_of_eq (congrArg 𝓝 (ProbabilityMeasure.toMeasure_injective ?_)))⟩
  have hfun : (fun ω' : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ c) (id ω')) = (c * ·) := by
    ext z
    rw [ContinuousLinearMap.toSpanSingleton_apply, id_eq, smul_eq_mul, mul_comm]
  change (gaussianReal 0 v.toNNReal).map _ = (gaussianReal 0 (v / (4 * θ)).toNNReal).map id
  rw [Measure.map_id, hfun, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, hvar]

/-- Asymptotic normality `√n (d^2 / n - (1 - 2/π)) →^d N(0, 8/π - 24/π^2)` for the squared
Euclidean distance `d^2` between a standard normal random line and the nearest vertex of
`cubeVertices n`. -/
theorem nearestVertexDist_sq_normality (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (nearestVertexDist (euclideanOfCoords (fun i ↦ Y n i ω)) ^ 2 / (n : ℝ) -
          (1 - 2 / Real.pi)))
      Filter.atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal) := by
  let φ : (n : ℕ) → (Fin n → ℝ) → ℝ :=
    fun n z ↦ 1 - (∑ i : Fin n, z i) ^ 2 / ((n : ℝ) * ∑ i : Fin n, z i ^ 2)
  have hφ : ∀ n, Measurable (φ n) := fun _ ↦ by fun_prop
  have hU_meas : ∀ n, AEMeasurable (fun ω ↦ φ n (fun i ↦ |Y n i ω|)) (P n) := fun n ↦
    (hφ n).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
      continuous_abs.measurable.comp_aemeasurable (hlaw n i).aemeasurable)
  have hΨ := halfNormal_one_sub_ratio_normality iIndepFun_halfNormalSeqCoord
    hasLaw_halfNormalSeqCoord
  have hU : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n * (φ n (fun i ↦ |Y n i ω|) - (1 - 2 / Real.pi)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal) :=
    ⟨fun n ↦ ((hU_meas n).sub_const _).const_mul _, measurable_id.aemeasurable,
      hΨ.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective <| Eq.symm <|
        (map_abs_stdNormal_comp_eq_halfNormalSeq (hindep n) (hlaw n)
          (((hφ n).sub_const _).const_mul _)).trans (by
            congr 1
            ext ω
            simp [φ, Fin.sum_univ_eq_sum_range (fun k ↦ ω k) n,
              Fin.sum_univ_eq_sum_range (fun k ↦ ω k ^ 2) n])⟩
  refine tendstoInDistribution_varying_congr_eventually hU
    (fun n ↦ (((((measurable_nearestVertexDist n).pow_const 2).div_const (n : ℝ)).comp_aemeasurable
      (aemeasurable_euclidean_coords (hlaw n))).sub_const _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [ae_forall_coord_ne_zero (hlaw n)] with ω hω
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [nearestVertexDist_sq_eq hn (fun i ↦ by simpa using hω i)]
  simp only [φ, euclideanOfCoords_apply, sq_abs]
  field_simp [hn_ne]

/-- Asymptotic normality `√n (cos θ - √(2/π)) →^d N(0, (π - 3)/π)` for the angle `θ` between a
standard normal random line and the nearest vertex of `cubeVertices n`. -/
theorem corr_nearestVertexAngle_cos_normality (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (Real.cos (nearestVertexAngle
        (euclideanOfCoords (fun i ↦ Y n i ω))) - Real.sqrt (2 / Real.pi)))
      Filter.atTop (id : ℝ → ℝ) P (gaussianReal 0 ((Real.pi - 3) / Real.pi).toNNReal) := by
  have hdelta := tendstoInDistribution_sqrt_transfer_halfNormal hindep hlaw
    (φ := fun n z ↦ (∑ i : Fin n, z i) ^ 2 / ((n : ℝ) * ∑ i : Fin n, z i ^ 2))
    (fun _ ↦ by fun_prop) (div_pos zero_lt_two Real.pi_pos) ratioAsymptoticVar_halfNormal_pos.le
    (halfNormal_ratio_normality iIndepFun_halfNormalSeqCoord hasLaw_halfNormalSeqCoord)
    (fun n ω ↦ by
      simp [Fin.sum_univ_eq_sum_range (fun k ↦ ω k) n,
        Fin.sum_univ_eq_sum_range (fun k ↦ ω k ^ 2) n])
  have hvar_eq : (8 / Real.pi - 24 / Real.pi ^ 2) / (4 * (2 / Real.pi)) =
      (Real.pi - 3) / Real.pi := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hvar_eq] at hdelta
  refine tendstoInDistribution_varying_congr_eventually hdelta
    (fun n ↦ (((Real.continuous_cos.measurable.comp
      (measurable_nearestVertexAngle n)).comp_aemeasurable
      (aemeasurable_euclidean_coords (hlaw n))).sub_const _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [ae_forall_coord_ne_zero (hlaw n)] with ω hω
  let y := euclideanOfCoords (fun i ↦ Y n i ω)
  have hcos_nn : 0 ≤ Real.cos (nearestVertexAngle y) := by
    rw [cos_nearestVertexAngle_eq hn (fun i ↦ by simpa [y] using hω i)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)
  have hsq := cos_sq_nearestVertexAngle_eq hn (y := y) (fun i ↦ by simpa [y] using hω i)
  simp only [y, euclideanOfCoords_apply] at hsq
  have hrew : (∑ i, |Y n i ω|) ^ 2 / ((n : ℝ) * ∑ i, |Y n i ω| ^ 2) =
      Real.cos (nearestVertexAngle y) ^ 2 := by
    simpa [y, sq_abs] using hsq.symm
  rw [hrew, Real.sqrt_sq hcos_nn]

/-- Asymptotic normality `d - √((1 - 2/π) n) →^d N(0, 2(π - 3) / (π(π - 2)))` for the Euclidean
distance `d` between a standard normal random line and the nearest vertex of `cubeVertices n`. -/
theorem corr_nearestVertexDist_normality (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ nearestVertexDist
        (euclideanOfCoords (fun i ↦ Y n i ω)) - Real.sqrt ((1 - 2 / Real.pi) * n))
      Filter.atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))).toNNReal) := by
  have hpi_gt_two : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have htheta_pos : 0 < 1 - 2 / Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hpi_gt_two)
  have hdelta := tendstoInDistribution_sqrt_transfer_halfNormal hindep hlaw
    (φ := fun n z ↦ 1 - (∑ i : Fin n, z i) ^ 2 / ((n : ℝ) * ∑ i : Fin n, z i ^ 2))
    (fun _ ↦ by fun_prop) htheta_pos ratioAsymptoticVar_halfNormal_pos.le
    (halfNormal_one_sub_ratio_normality iIndepFun_halfNormalSeqCoord hasLaw_halfNormalSeqCoord)
    (fun n ω ↦ by
      simp only [Fin.sum_univ_eq_sum_range (fun k ↦ ω k) n,
        Fin.sum_univ_eq_sum_range (fun k ↦ ω k ^ 2) n])
  have hvar_eq : (8 / Real.pi - 24 / Real.pi ^ 2) / (4 * (1 - 2 / Real.pi)) =
      2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)) := by
    field_simp [Real.pi_pos.ne', (sub_pos.mpr hpi_gt_two).ne']
    ring
  rw [hvar_eq] at hdelta
  refine tendstoInDistribution_varying_congr_eventually hdelta
    (fun n ↦ ((measurable_nearestVertexDist n).comp_aemeasurable
      (aemeasurable_euclidean_coords (hlaw n))).sub_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [ae_forall_coord_ne_zero (hlaw n)] with ω hω
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  let y := euclideanOfCoords (fun i ↦ Y n i ω)
  have hnV : (n : ℝ) * (1 - (∑ i : Fin n, |Y n i ω|) ^ 2 /
      ((n : ℝ) * ∑ i : Fin n, |Y n i ω| ^ 2)) = nearestVertexDist y ^ 2 := by
    rw [nearestVertexDist_sq_eq hn (fun i ↦ by simpa [y] using hω i)]
    simp only [y, euclideanOfCoords_apply, sq_abs]
    field_simp [hn_ne]
  rw [mul_sub, ← Real.sqrt_mul n.cast_nonneg, hnV, Real.sqrt_sq (nearestVertexDist_nonneg y),
    ← Real.sqrt_mul n.cast_nonneg, mul_comm (n : ℝ)]

/-- Combined asymptotic normality for both `√n (cos θ - √(2/π))` and `d - √((1 - 2/π) n)`. -/
theorem corr_cos_and_dist_normality (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (Real.cos (nearestVertexAngle
        (euclideanOfCoords (fun i ↦ Y n i ω))) - Real.sqrt (2 / Real.pi)))
        Filter.atTop (id : ℝ → ℝ) P (gaussianReal 0 ((Real.pi - 3) / Real.pi).toNNReal) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ nearestVertexDist
          (euclideanOfCoords (fun i ↦ Y n i ω)) - Real.sqrt ((1 - 2 / Real.pi) * n))
        Filter.atTop (id : ℝ → ℝ) P
        (gaussianReal 0 (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))).toNNReal) :=
  ⟨corr_nearestVertexAngle_cos_normality hindep hlaw,
    corr_nearestVertexDist_normality hindep hlaw⟩

/-! ### Phase Transition of Random-Line Hit Probability and Blocked-Light Attainment -/

private lemma lineHitProb_mono {n : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lineHitProb (P n) (Y n) r₁ ≤ lineHitProb (P n) (Y n) r₂ := by
  simp only [lineHitProb_eq_measureReal_nearestVertexDist_le]
  exact measureReal_mono fun _ h ↦ h.trans hr

private noncomputable def critRadius (z : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 - 2 / Real.pi) * n) +
    z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))

private lemma tendsto_const_mul_sqrt_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c * Real.sqrt n) atTop atTop :=
  Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Critical regime: for `r_n = √((1 - 2/π) n) + z √(2(π - 3) / (π(π - 2)))`,
`lineHitProb (P n) (Y n) (r n)` converges to `stdNormalCdf z` as `n → ∞`. -/
theorem corr_mainresult_critical (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) (z : ℝ) {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, r n = Real.sqrt ((1 - 2 / Real.pi) * n) +
      z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))) :
    Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 (stdNormalCdf z)) := by
  set v : ℝ := 2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))
  have hv_pos : 0 < v := div_pos (mul_pos zero_lt_two (sub_pos.mpr Real.pi_gt_three))
    (mul_pos Real.pi_pos (sub_pos.mpr (by linarith [Real.pi_gt_three])))
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    nearestVertexDist (euclideanOfCoords (fun i ↦ Y n i ω)) - Real.sqrt ((1 - 2 / Real.pi) * n)
  have hW_meas : ∀ n, AEMeasurable (W n) (P n) := fun n ↦
    ((measurable_nearestVertexDist n).comp_aemeasurable
      (aemeasurable_euclidean_coords (hlaw n))).sub_const _
  have hpolya :=
    (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (m := 0) (v := v.toNNReal) hv_ne hW_meas (HasLaw.id (μ := gaussianReal 0 v.toNNReal))).mp
      (corr_nearestVertexDist_normality hindep hlaw)
  have hdiff_zero : Tendsto (fun n ↦ |(P n).real {ω | W n ω ≤ z * Real.sqrt v} -
      cdf (gaussianReal 0 v.toNNReal) (z * Real.sqrt v)|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpolya
      (fun _ ↦ abs_nonneg _) fun n ↦ le_csSup ⟨2, ?_⟩ ⟨z * Real.sqrt v, rfl⟩
    rintro _ ⟨x, rfl⟩
    have h1 : 0 ≤ (P n).real {ω | W n ω ≤ x} := measureReal_nonneg
    have h2 : (P n).real {ω | W n ω ≤ x} ≤ 1 :=
      (measureReal_mono (Set.subset_univ {ω | W n ω ≤ x})).trans_eq (by simp)
    have h3 := cdf_nonneg (gaussianReal 0 v.toNNReal) x
    have h4 := cdf_le_one (gaussianReal 0 v.toNNReal) x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcdf_eq : cdf (gaussianReal 0 v.toNNReal) (z * Real.sqrt v) = stdNormalCdf z := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, sub_zero,
      Real.coe_toNNReal v hv_pos.le, mul_div_cancel_right₀ z (Real.sqrt_pos.mpr hv_pos).ne',
      stdNormalCdf_apply]
  rw [← hcdf_eq]
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs] using hdiff_zero)).congr fun n ↦ ?_
  rw [lineHitProb_eq_measureReal_nearestVertexDist_le, hr n]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, W, sub_le_iff_le_add']

/-- Subcritical regime: if `α < 1 - 2 / π` and `r_n ≤ √(α n)`, then
`lineHitProb (P n) (Y n) (r n)` converges to `0` as `n → ∞`. -/
theorem corr_mainresult_subcritical (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n))
    {α : ℝ} (hα : α < 1 - 2 / Real.pi) {r : ℕ → ℝ} (hr : ∀ n : ℕ, r n ≤ Real.sqrt (α * n)) :
    Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦ ?_, fun b hb ↦ ?_⟩
  · rw [lineHitProb_def]
    exact hb.trans_le measureReal_nonneg
  · obtain ⟨z, hz⟩ := ((stdNormalCdf_def ▸ tendsto_cdf_atBot (gaussianReal 0 1) :
      Tendsto stdNormalCdf atBot (𝓝 0)).eventually (gt_mem_nhds hb)).exists
    have hcrit := (corr_mainresult_critical hindep hlaw z (r := critRadius z)
      (fun _ ↦ rfl)).eventually (gt_mem_nhds hz)
    have hcrit_pos : 0 < 1 - 2 / Real.pi :=
      sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    have hc_pos : 0 < Real.sqrt (1 - 2 / Real.pi) - Real.sqrt (max α 0) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (le_max_right α 0) (max_lt hα hcrit_pos))
    filter_upwards [hcrit, (tendsto_const_mul_sqrt_nat hc_pos).eventually_ge_atTop
      (-z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))))] with n hn1 hn2
    refine (lineHitProb_mono ((hr n).trans ((Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (le_max_left α 0) (Nat.cast_nonneg n))).trans ?_))).trans_lt hn1
    rw [critRadius, Real.sqrt_mul (le_max_right α 0), Real.sqrt_mul hcrit_pos.le]
    linarith

/-- Supercritical regime: if `1 - 2 / π < α` and `√(α n) ≤ r_n`, then
`lineHitProb (P n) (Y n) (r n)` converges to `1` as `n → ∞`. -/
theorem corr_mainresult_supercritical (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n))
    {α : ℝ} (hα : 1 - 2 / Real.pi < α) {r : ℕ → ℝ} (hr : ∀ n : ℕ, Real.sqrt (α * n) ≤ r n) :
    Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := ((stdNormalCdf_def ▸ tendsto_cdf_atTop (gaussianReal 0 1) :
      Tendsto stdNormalCdf atTop (𝓝 1)).eventually (lt_mem_nhds hb)).exists
    have hcrit := (corr_mainresult_critical hindep hlaw z (r := critRadius z)
      (fun _ ↦ rfl)).eventually (lt_mem_nhds hz)
    have hc_nn : 0 ≤ 1 - 2 / Real.pi :=
      sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    have hc_pos : 0 < Real.sqrt α - Real.sqrt (1 - 2 / Real.pi) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hc_nn hα)
    filter_upwards [hcrit, (tendsto_const_mul_sqrt_nat hc_pos).eventually_ge_atTop
      (z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))))] with n hn1 hn2
    have hle : critRadius z n ≤ Real.sqrt (α * n) := by
      rw [critRadius, Real.sqrt_mul hc_nn, Real.sqrt_mul (hc_nn.trans hα.le)]
      linarith
    exact hn1.trans_le (lineHitProb_mono (hle.trans (hr n)))
  · rw [lineHitProb_def]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)).trans_lt hb

/-- Complete three-regime threshold and critical-window characterization for
`lineHitProb (P n) (Y n) (r n)`. -/
theorem corr_mainresult (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) :
    (∀ (α : ℝ) (r : ℕ → ℝ), α < 1 - 2 / Real.pi → (∀ n : ℕ, r n ≤ Real.sqrt (α * n)) →
      Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 0)) ∧
    (∀ (α : ℝ) (r : ℕ → ℝ), 1 - 2 / Real.pi < α → (∀ n : ℕ, Real.sqrt (α * n) ≤ r n) →
      Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 1)) ∧
    (∀ (z : ℝ) (r : ℕ → ℝ), (∀ n : ℕ, r n = Real.sqrt ((1 - 2 / Real.pi) * n) +
        z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))) →
      Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 (stdNormalCdf z))) :=
  ⟨fun _ _ hα hr ↦ corr_mainresult_subcritical hindep hlaw hα hr,
    fun _ _ hα hr ↦ corr_mainresult_supercritical hindep hlaw hα hr,
    fun z _ hr ↦ corr_mainresult_critical hindep hlaw z hr⟩

/-- For every target probability `a ∈ (0, 1)`, there exists a radius sequence `r : ℕ → ℝ` along
which `lineHitProb (P n) (Y n) (r n) → a`. -/
theorem exists_radii_tendsto_lineHitProb (hindep : ∀ n, iIndepFun (Y n) (P n))
    (hlaw : ∀ n i, HasLaw (Y n i) (gaussianReal 0 1) (P n)) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ → ℝ, Tendsto (fun n ↦ lineHitProb (P n) (Y n) (r n)) Filter.atTop (𝓝 a) := by
  have h := corr_mainresult_critical hindep hlaw (stdNormalQuantile a)
    (r := critRadius (stdNormalQuantile a)) (fun _ ↦ rfl)
  rw [stdNormalCdf_apply, cdf_gaussianReal_stdNormalQuantile ha.1 ha.2] at h
  exact ⟨_, h⟩
end VaryingDimension

/-! ### Geometric Phase Transition, Exact $1/2$-Threshold Characterization, and Worked Examples -/

private lemma blockedLightFraction_mono {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    blockedLightFraction n r₁ ≤ blockedLightFraction n r₂ := by
  rw [← lineHitProb_eq_blockedLightFraction hn
      (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
      (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) r₁,
    ← lineHitProb_eq_blockedLightFraction hn
      (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
      (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) r₂,
    lineHitProb_eq_measureReal_nearestVertexDist_le,
    lineHitProb_eq_measureReal_nearestVertexDist_le]
  exact measureReal_mono fun _ h ↦ h.trans hr

/-- Parameter-free geometric three-regime phase transition for `blockedLightFraction n (r n)`. -/
theorem blockedLightFraction_phase_transition :
    (∀ (α : ℝ) (r : ℕ → ℝ), α < 1 - 2 / Real.pi → (∀ n : ℕ, r n ≤ Real.sqrt (α * n)) →
      Tendsto (fun n ↦ blockedLightFraction n (r n)) Filter.atTop (𝓝 0)) ∧
    (∀ (α : ℝ) (r : ℕ → ℝ), 1 - 2 / Real.pi < α → (∀ n : ℕ, Real.sqrt (α * n) ≤ r n) →
      Tendsto (fun n ↦ blockedLightFraction n (r n)) Filter.atTop (𝓝 1)) ∧
    (∀ (z : ℝ) (r : ℕ → ℝ), (∀ n : ℕ, r n = Real.sqrt ((1 - 2 / Real.pi) * n) +
        z * Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))) →
      Tendsto (fun n ↦ blockedLightFraction n (r n)) Filter.atTop (𝓝 (stdNormalCdf z))) := by
  have hm := corr_mainresult
    ProbabilityTheory.iIndepFun_eval_iidStdGaussian ProbabilityTheory.hasLaw_eval_iidStdGaussian
  refine ⟨fun α r hα hr ↦ (hm.1 α r hα hr).congr' ?_,
    fun α r hα hr ↦ (hm.2.1 α r hα hr).congr' ?_,
    fun z r hr ↦ (hm.2.2 z r hr).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact lineHitProb_eq_blockedLightFraction hn
      (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
      (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) (r n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact lineHitProb_eq_blockedLightFraction hn
      (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
      (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) (r n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact lineHitProb_eq_blockedLightFraction hn
      (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
      (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) (r n)

/-- Affirmative solution to the blocked-light attainment problem: for every `a ∈ (0, 1)`, there
exists a sequence of radii `r : ℕ → ℝ` such that `blockedLightFraction n (r n) → a` as `n → ∞`. -/
theorem exists_radii_tendsto_blockedLightFraction {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ → ℝ, Tendsto (fun n ↦ blockedLightFraction n (r n)) Filter.atTop (𝓝 a) := by
  obtain ⟨r, hr⟩ := exists_radii_tendsto_lineHitProb
    ProbabilityTheory.iIndepFun_eval_iidStdGaussian ProbabilityTheory.hasLaw_eval_iidStdGaussian ha
  refine ⟨r, hr.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact lineHitProb_eq_blockedLightFraction hn
    (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
    (ProbabilityTheory.hasLaw_eval_iidStdGaussian n) (r n)

/-- Exact necessary and sufficient condition for asymptotic $1/2$ light blockage:
`blockedLightFraction n (r n) → 1 / 2` if and only if $r_n = \sqrt{(1 - 2/\pi)n} + o(1)$. -/
theorem tendsto_blockedLightFraction_one_half_iff (r : ℕ → ℝ) :
    Tendsto (fun n ↦ blockedLightFraction n (r n)) Filter.atTop (𝓝 (1 / 2)) ↔
      Tendsto (fun n ↦ r n - Real.sqrt ((1 - 2 / Real.pi) * n)) Filter.atTop (𝓝 0) := by
  set σ : ℝ := Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos
    (mul_pos zero_lt_two (sub_pos.mpr Real.pi_gt_three))
    (mul_pos Real.pi_pos (sub_pos.mpr (by linarith [Real.pi_gt_three]))))
  have hcrit_lim (z : ℝ) :
      Tendsto (fun n ↦ blockedLightFraction n (critRadius z n)) atTop (𝓝 (stdNormalCdf z)) :=
    blockedLightFraction_phase_transition.2.2 z (critRadius z) (fun _ ↦ rfl)
  have hcdf_zero : stdNormalCdf 0 = 1 / 2 := by
    rw [stdNormalCdf_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  refine ⟨fun hlim ↦ tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩,
    fun hdiff ↦ tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
  · let z : ℝ := (b / 2) / σ
    have hz_neg : z < 0 := div_neg_of_neg_of_pos (by linarith) hσ_pos
    have hcdf_lt : stdNormalCdf z < 1 / 2 := by
      rw [← hcdf_zero, stdNormalCdf_apply, stdNormalCdf_apply]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz_neg
    let m : ℝ := (stdNormalCdf z + 1 / 2) / 2
    have hm1 : stdNormalCdf z < m := by
      dsimp [m]
      linarith
    have hm2 : m < 1 / 2 := by
      dsimp [m]
      linarith
    filter_upwards [eventually_ge_atTop 1,
      (hcrit_lim z).eventually (gt_mem_nhds hm1),
      hlim.eventually (lt_mem_nhds hm2)] with n hn1 hn_crit hn_r
    have hgt_rad : critRadius z n < r n := by
      by_contra hle
      push Not at hle
      linarith [blockedLightFraction_mono hn1 hle]
    have hzσ : z * σ = b / 2 := div_mul_cancel₀ (b / 2) hσ_pos.ne'
    dsimp [critRadius, σ] at hgt_rad hzσ
    linarith
  · let z : ℝ := (b / 2) / σ
    have hz_pos : 0 < z := div_pos (by linarith) hσ_pos
    have hcdf_gt : 1 / 2 < stdNormalCdf z := by
      rw [← hcdf_zero, stdNormalCdf_apply, stdNormalCdf_apply]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz_pos
    let m : ℝ := (1 / 2 + stdNormalCdf z) / 2
    have hm1 : m < stdNormalCdf z := by
      dsimp [m]
      linarith
    have hm2 : 1 / 2 < m := by
      dsimp [m]
      linarith
    filter_upwards [eventually_ge_atTop 1,
      (hcrit_lim z).eventually (lt_mem_nhds hm1),
      hlim.eventually (gt_mem_nhds hm2)] with n hn1 hn_crit hn_r
    have hlt_rad : r n < critRadius z n := by
      by_contra hge
      push Not at hge
      linarith [blockedLightFraction_mono hn1 hge]
    have hzσ : z * σ = b / 2 := div_mul_cancel₀ (b / 2) hσ_pos.ne'
    dsimp [critRadius, σ] at hlt_rad hzσ
    linarith
  · let a : ℝ := (max b 0 + 1 / 2) / 2
    have ha0 : 0 < a := by
      dsimp [a]
      linarith [le_max_right b 0]
    have ha_half : a < 1 / 2 := by
      dsimp [a]
      linarith [max_lt hb (by norm_num : (0 : ℝ) < 1 / 2)]
    have ha1 : a < 1 := by linarith
    let z : ℝ := stdNormalQuantile a
    have hz_neg : z < 0 := by
      rw [← stdNormalQuantile_one_half]
      exact strictMonoOn_stdNormalQuantile ⟨ha0, ha1⟩ ⟨by norm_num, by norm_num⟩ ha_half
    have hcdf_z : stdNormalCdf z = a := by
      rw [stdNormalCdf_apply, cdf_gaussianReal_stdNormalQuantile ha0 ha1]
    have hb_lt_a : b < a := by
      dsimp [a]
      linarith [le_max_left b 0, max_lt hb (by norm_num : (0 : ℝ) < 1 / 2)]
    have hzσ_neg : z * σ < 0 := mul_neg_of_neg_of_pos hz_neg hσ_pos
    filter_upwards [eventually_ge_atTop 1,
      hdiff.eventually (lt_mem_nhds hzσ_neg),
      (hcrit_lim z).eventually (lt_mem_nhds (hcdf_z.symm ▸ hb_lt_a))] with n hn1 hn_diff hn_crit
    have hle_rad : critRadius z n ≤ r n := by
      dsimp [critRadius, σ] at hn_diff ⊢
      linarith
    exact hn_crit.trans_le (blockedLightFraction_mono hn1 hle_rad)
  · let a : ℝ := (1 / 2 + min b 1) / 2
    have ha_half : 1 / 2 < a := by
      dsimp [a]
      linarith [lt_min hb (by norm_num : (1 / 2 : ℝ) < 1)]
    have ha0 : 0 < a := by linarith
    have ha1 : a < 1 := by
      dsimp [a]
      linarith [min_le_right b 1]
    let z : ℝ := stdNormalQuantile a
    have hz_pos : 0 < z := by
      rw [← stdNormalQuantile_one_half]
      exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨ha0, ha1⟩ ha_half
    have hcdf_z : stdNormalCdf z = a := by
      rw [stdNormalCdf_apply, cdf_gaussianReal_stdNormalQuantile ha0 ha1]
    have ha_lt_b : a < b := by
      dsimp [a]
      linarith [min_le_left b 1, lt_min hb (by norm_num : (1 / 2 : ℝ) < 1)]
    have hzσ_pos : 0 < z * σ := mul_pos hz_pos hσ_pos
    filter_upwards [eventually_ge_atTop 1,
      hdiff.eventually (gt_mem_nhds hzσ_pos),
      (hcrit_lim z).eventually (gt_mem_nhds (hcdf_z.symm ▸ ha_lt_b))] with n hn1 hn_diff hn_crit
    have hle_rad : r n ≤ critRadius z n := by
      dsimp [critRadius, σ] at hn_diff ⊢
      linarith
    exact (blockedLightFraction_mono hn1 hle_rad).trans_lt hn_crit

private lemma stdNormalCdf_neg_inv_critStdDev_lt :
    stdNormalCdf (-1 / Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))) < 1 / 400 := by
  set v : ℝ := 2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))
  have hv_pos : 0 < v := div_pos (mul_pos zero_lt_two (sub_pos.mpr Real.pi_gt_three))
    (mul_pos Real.pi_pos (sub_pos.mpr (by linarith [Real.pi_gt_three])))
  set z : ℝ := 1 / Real.sqrt v
  have hz_pos : 0 < z := div_pos zero_lt_one (Real.sqrt_pos.mpr hv_pos)
  have hchernoff : stdNormalCdf (-z) ≤ Real.exp (-z ^ 2 / 2) := by
    rw [stdNormalCdf_apply, cdf_eq_real]
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (-z)
      (neg_nonpos.mpr hz_pos.le) (integrable_exp_mul_gaussianReal (-z))
    rw [mgf_id_gaussianReal] at h
    have hexp_eq : Real.exp (- -z * -z) * Real.exp (0 * -z + ↑(1 : ℝ≥0) * (-z) ^ 2 / 2) =
        Real.exp (-z ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq] at h
    exact h
  have hz_sq : 6 < z ^ 2 / 2 := by
    have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    have hrew : z ^ 2 / 2 = Real.pi * (Real.pi - 2) / (4 * (Real.pi - 3)) := by
      dsimp [z]
      rw [div_pow, one_pow, hv_sq]
      dsimp [v]
      field_simp [(sub_pos.mpr Real.pi_gt_three).ne', Real.pi_pos.ne',
        (sub_pos.mpr (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)).ne']
      ring
    rw [hrew, lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr Real.pi_gt_three))]
    nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    have hexp1 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp1
    have hpow : (163 / 60 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hexp1 6
    have hexp_mul : Real.exp 1 ^ 6 = Real.exp 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (400 : ℝ) < (163 / 60 : ℝ) ^ 6 by norm_num]
  have hexp_lt : Real.exp (-z ^ 2 / 2) < 1 / 400 := by
    have hlt6 : Real.exp (-z ^ 2 / 2) < Real.exp (-6) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg] at hlt6
    exact hlt6.trans ((inv_lt_comm₀ (Real.exp_pos 6) (by norm_num)).mpr (by simpa using hexp6))
  have harg : -1 / Real.sqrt v = -z := by
    dsimp [z]
    ring
  rw [harg]
  exact hchernoff.trans_lt hexp_lt

/-- Worked example (`SpaceOddity.tex`, line 277): at $r_n = \sqrt{(1 - 2/\pi)n} + 1$, the blocked
light fraction converges to $\Phi(1 / \sigma_d) > 399 / 400 = 0.9975$. -/
theorem tendsto_blockedLightFraction_crit_add_one :
    let z := 1 / Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))
    Tendsto (fun n ↦ blockedLightFraction n (Real.sqrt ((1 - 2 / Real.pi) * n) + 1))
      Filter.atTop (𝓝 (stdNormalCdf z)) ∧
      399 / 400 < stdNormalCdf z := by
  intro z
  have hσ_ne : Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (sub_pos.mpr Real.pi_gt_three))
      (mul_pos Real.pi_pos (sub_pos.mpr (by linarith [Real.pi_gt_three]))))).ne'
  have hlim := blockedLightFraction_phase_transition.2.2 z
    (fun n ↦ Real.sqrt ((1 - 2 / Real.pi) * n) + 1) (fun n ↦ by
      dsimp [z]
      rw [div_mul_cancel₀ 1 hσ_ne])
  have hsymm : stdNormalCdf (-z) = 1 - stdNormalCdf z := by
    rw [stdNormalCdf_apply, stdNormalCdf_apply, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hneg_eq : -z = -1 / Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))) := by
    dsimp [z]
    ring
  have hlt := stdNormalCdf_neg_inv_critStdDev_lt
  rw [← hneg_eq, hsymm] at hlt
  exact ⟨hlim, by linarith⟩

/-- Worked example (`SpaceOddity.tex`, line 278): at $r_n = \sqrt{(1 - 2/\pi)n} - 1$, the blocked
light fraction converges to $\Phi(-1 / \sigma_d) < 1 / 400 = 0.0025$. -/
theorem tendsto_blockedLightFraction_crit_sub_one :
    let z := -1 / Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2)))
    Tendsto (fun n ↦ blockedLightFraction n (Real.sqrt ((1 - 2 / Real.pi) * n) - 1))
      Filter.atTop (𝓝 (stdNormalCdf z)) ∧
      stdNormalCdf z < 1 / 400 := by
  intro z
  have hσ_ne : Real.sqrt (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (sub_pos.mpr Real.pi_gt_three))
      (mul_pos Real.pi_pos (sub_pos.mpr (by linarith [Real.pi_gt_three]))))).ne'
  have hlim := blockedLightFraction_phase_transition.2.2 z
    (fun n ↦ Real.sqrt ((1 - 2 / Real.pi) * n) - 1) (fun n ↦ by
      dsimp [z]
      rw [div_mul_cancel₀ (-1) hσ_ne]
      ring)
  exact ⟨hlim, stdNormalCdf_neg_inv_critStdDev_lt⟩

/-! ### Concrete Intended-Domain Instantiations -/

/-- Explicit unconditional instantiation of Proposition 1 on `ProbabilityTheory.iidStdGaussian`. -/
theorem iidStdGaussian_signVertex_closest_instantiation (n : ℕ) :
    ∀ᵐ ω ∂ProbabilityTheory.iidStdGaussian n,
      let y := euclideanOfCoords ω
      signVertex y ∈ cubeVertices n ∧ -signVertex y ∈ cubeVertices n ∧
        Metric.infDist (signVertex y) (originLine y) =
          Metric.infDist (-signVertex y) (originLine y) ∧
        (∀ v ∈ cubeVertices n,
          Metric.infDist (signVertex y) (originLine y) ≤ Metric.infDist v (originLine y)) ∧
        (∀ v ∈ cubeVertices n, Metric.infDist v (originLine y) =
          Metric.infDist (signVertex y) (originLine y) ↔
            v = signVertex y ∨ v = -signVertex y) :=
  prop_signVertex_closest (ProbabilityTheory.iIndepFun_eval_iidStdGaussian n)
    (ProbabilityTheory.hasLaw_eval_iidStdGaussian n)

/-- Explicit unconditional instantiation of Corollary 1 on `ProbabilityTheory.iidStdGaussian`. -/
theorem iidStdGaussian_cos_and_dist_normality_instantiation :
    TendstoInDistribution
        (fun (n : ℕ) (ω : Fin n → ℝ) ↦ Real.sqrt n *
          (Real.cos (nearestVertexAngle (euclideanOfCoords ω)) - Real.sqrt (2 / Real.pi)))
        Filter.atTop (id : ℝ → ℝ) ProbabilityTheory.iidStdGaussian
        (gaussianReal 0 ((Real.pi - 3) / Real.pi).toNNReal) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Fin n → ℝ) ↦
          nearestVertexDist (euclideanOfCoords ω) - Real.sqrt ((1 - 2 / Real.pi) * n))
        Filter.atTop (id : ℝ → ℝ) ProbabilityTheory.iidStdGaussian
        (gaussianReal 0 (2 * (Real.pi - 3) / (Real.pi * (Real.pi - 2))).toNNReal) :=
  corr_cos_and_dist_normality ProbabilityTheory.iIndepFun_eval_iidStdGaussian
    ProbabilityTheory.hasLaw_eval_iidStdGaussian

/-- Explicit instantiation of the three regimes on `ProbabilityTheory.iidStdGaussian`, giving
limits `0` at `r_n = 0`, `1 / 2` at `r_n = √((1 - 2/π) n)`, and `1` at `r_n = √n`. -/
theorem iidStdGaussian_mainresult_instantiation :
    Tendsto (fun n ↦ blockedLightFraction n 0) Filter.atTop (𝓝 0) ∧
      Tendsto (fun n ↦ blockedLightFraction n (Real.sqrt ((1 - 2 / Real.pi) * n)))
        Filter.atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n ↦ blockedLightFraction n (Real.sqrt n)) Filter.atTop (𝓝 1) := by
  have hm := blockedLightFraction_phase_transition
  have hsub : 0 < 1 - 2 / Real.pi :=
    sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  have h0 := hm.1 0 (fun _ ↦ 0) hsub (fun _ ↦ by simp)
  have h1 := hm.2.1 1 (fun n ↦ Real.sqrt n)
    (by linarith [div_pos zero_lt_two Real.pi_pos]) (fun _ ↦ by simp)
  have hmed := hm.2.2 0 (fun n ↦ Real.sqrt ((1 - 2 / Real.pi) * n)) (fun _ ↦ by ring)
  rw [stdNormalCdf_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmed
  exact ⟨h0, hmed, h1⟩

/-- Explicit instantiation of `prop_ratio_normality` on `(ℕ → ℝ, halfNormalSeqMeasure)`. -/
theorem halfNormalSeq_ratio_normality_instantiation :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Real.sqrt n *
        ((∑ i ∈ Finset.range n, ω i) ^ 2 / (n * ∑ i ∈ Finset.range n, ω i ^ 2) - 2 / Real.pi))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ halfNormalSeqMeasure)
      (gaussianReal 0 (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal) := by
  have hlaw0 := hasLaw_halfNormalSeqCoord 0
  have h := prop_ratio_normality
    iIndepFun_halfNormalSeqCoord (fun i ↦ (hasLaw_halfNormalSeqCoord i).identDistrib hlaw0)
    (ae_pos_of_hasLaw_halfNormal hlaw0) (memLp_four_of_hasLaw_halfNormal hlaw0)
    (integral_halfNormal hlaw0) (integral_sq_halfNormal hlaw0)
    (integral_cube_halfNormal hlaw0) (integral_fourth_halfNormal hlaw0)
  rwa [Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le), ratioAsymptoticVar_halfNormal] at h

end Papers.arxiv_2409_13046
