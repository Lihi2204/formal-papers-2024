module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.Defs
public import Papers.arxiv_2408_06166.StepKernel1D

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Dimension-One Sphere Attacks and Minkowski-Sum Gaussian Volume Bounds

This module formalizes the `n = 1` case of Proposition 3 (`\label{t_sphere}`) and Corollary 2
(`= Proposition \ref{t_sphere}`) of Gleb Smirnov, *Detecting adversarial attacks on random samples*
(`arXiv:2408.06166v2`).

In dimension `n = 1`, the sphere `Metric.sphere 0 R` consists of the two points `{-R, R}` rather
than a connected `(n - 2)`-sphere, so the geometric intersection `S_{‖x‖} ∩ S_R(x)` in the
Section 2 proof is empty whenever `‖x‖ ≠ R / 2`. We construct a `1`-dimensional adaptive Markov
attack kernel `sphereAttackKernelOne R` on `EuclideanSpace ℝ (Fin 1)` shifting points by `±R` with
leftward probability `sphereOneLeftWeight R t = stepDownProb R t + stayProb R t / 2` and
complementary rightward probability `stepUpProb R t + stayProb R t / 2`. By the stationary density
identity `stationary_identity_gaussianPDFReal`, the pushforward standard Gaussian density equals
`gaussianPDFReal 0 1` outside `(-R / 2, R / 2)` and `(1 - stayProb R u) * gaussianPDFReal 0 1 u`
inside `(-R / 2, R / 2)`. Integrating `stayProb R` against `gaussianReal 0 1` yields the total
variation deficit `thresholdG R < (gaussianReal 0 1).real (closedBall 0 (R / 2))`, establishing both
`1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω` and
`1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)` for every Borel set `Ω ⊆ EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Papers.«arxiv-2408.06166».sphereOneLeftWeight`: left-shift transition weight on `ℝ` for the
  `1`-dimensional sphere attack kernel (`sphereOneLeftWeight_def`).
* `Papers.«arxiv-2408.06166».sphereAttackKernelOne`: adaptive Markov kernel on
  `EuclideanSpace ℝ (Fin 1)` taking steps in `Metric.sphere 0 R` (`sphereAttackKernelOne_def`,
  `instIsMarkovKernelSphereAttackKernelOne`, `sphereAttackKernelOne_apply_sphere_eq_one`).
* `Papers.«arxiv-2408.06166».falseNegativeRate_add_falseAlarmRate_sphereAttackKernelOne_gt` and
  `Papers.«arxiv-2408.06166».exists_sphere_attack_of_one`: strict adaptive sphere attack
  undetectability `1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω` for `n = 1`.
* `Papers.«arxiv-2408.06166».add_measureReal_sphere_gt_of_one`: strict Minkowski-sum Gaussian
  volume inequality `1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)` for `n = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v2`):

* Section 1, Corollary 2 (`= Proposition \ref{t_sphere}`, lines 300–314, for `n = 1`):
  `Papers.«arxiv-2408.06166».add_measureReal_sphere_gt_of_one`.
* Section 2, Proposition 3 (`\label{t_sphere}`, lines 346–369, for `n = 1`):
  `Papers.«arxiv-2408.06166».sphereAttackKernelOne`,
  `Papers.«arxiv-2408.06166».falseNegativeRate_add_falseAlarmRate_sphereAttackKernelOne_gt`, and
  `Papers.«arxiv-2408.06166».exists_sphere_attack_of_one`.
-/

public section

namespace Papers.arxiv_2408_06166

open MeasureTheory Metric Set
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory

section SphereAttackOne

private def coordToE (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma measurable_coordToE : Measurable coordToE :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

private lemma norm_coordToE (t : ℝ) : ‖coordToE t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
    Finset.sum_singleton, coordToE]
  exact Real.sqrt_sq_eq_abs t

private lemma measurable_eToCoord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (measurable_pi_apply (0 : Fin 1)).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))

private lemma hasLaw_coordToE_gaussianReal :
    HasLaw coordToE (stdGaussian (EuclideanSpace ℝ (Fin 1))) (gaussianReal 0 1) := by
  refine ⟨measurable_coordToE.aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian]
  have h1 :
      (gaussianReal 0 1).map (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) =
        Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).symm
    let pairFn : ℝ → ℝ × (Fin 0 → ℝ) := fun t ↦ (t, fun j : Fin 0 ↦ Fin.elim0 j)
    have hcomp : (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) = e.symm ∘ pairFn := by
      ext t i
      fin_cases i
      rfl
    have hm_pair : Measurable pairFn := measurable_id.prodMk measurable_const
    have hmap_pair :
        (gaussianReal 0 1).map pairFn =
          (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) := by
      have huniq : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) :=
        inferInstance
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rcases Set.eq_empty_or_nonempty t with rfl | ⟨u, hu⟩
      · simp
      · have ht_univ : t = Set.univ := by ext v; simpa [Subsingleton.elim v u] using hu
        subst ht_univ
        have hpre : pairFn ⁻¹' (s ×ˢ Set.univ) = s := by ext x; simp [pairFn]
        rw [Measure.map_apply hm_pair (hs.prod MeasurableSet.univ), hpre, measure_univ, mul_one]
    rw [hcomp, ← Measure.map_map e.symm.measurable hm_pair, hmap_pair]
    exact hmp.map_eq
  have hcomp : coordToE = (WithLp.toLp 2) ∘ fun t : ℝ ↦ (fun _ : Fin 1 ↦ t) := rfl
  have hm : Measurable (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) hm, h1]

private lemma gaussianPDFReal_one_eq (y : ℝ) :
    gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

private lemma continuous_gaussianPDFReal_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_one_eq]
  fun_prop

private lemma gaussianReal_real_eq_integral_one (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]

/-- Left-shift transition weight `stepDownProb R t + stayProb R t / 2` on `ℝ` for the
`1`-dimensional sphere attack kernel, assigning half of the stay mass of `gaussianStepKernel R` to
each of the two steps `t - R` and `t + R`. -/
noncomputable def sphereOneLeftWeight (R t : ℝ) : ℝ :=
  stepDownProb R t + stayProb R t / 2

/-- Unfolding identity for `sphereOneLeftWeight`. -/
theorem sphereOneLeftWeight_def (R t : ℝ) :
    sphereOneLeftWeight R t = stepDownProb R t + stayProb R t / 2 := by
  rfl

private lemma one_sub_sphereOneLeftWeight_eq (R t : ℝ) :
    1 - sphereOneLeftWeight R t = stepUpProb R t + stayProb R t / 2 := by
  rw [sphereOneLeftWeight_def, stepDownProb_def]
  ring

private lemma measurable_sphereOneLeftWeight {R : ℝ} (hR : 0 < R) :
    Measurable (sphereOneLeftWeight R) := by
  have heq :
      sphereOneLeftWeight R = fun t ↦ (1 - stepUpProb R t - stayProb R t) + stayProb R t / 2 :=
    funext fun t ↦ by rw [sphereOneLeftWeight_def, stepDownProb_def]
  rw [heq]
  exact ((measurable_const.sub (measurable_stepUpProb hR)).sub (measurable_stayProb hR)).add
    ((measurable_stayProb hR).div_const 2)

private lemma sphereOneLeftWeight_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ sphereOneLeftWeight R t := by
  rw [sphereOneLeftWeight_def, stepDownProb_eq_stepUpProb_neg hR]
  linarith [stepUpProb_pos hR (-t), stayProb_nonneg hR t]

private lemma sphereOneLeftWeight_le_one {R : ℝ} (hR : 0 < R) (t : ℝ) :
    sphereOneLeftWeight R t ≤ 1 := by
  have hsub : 0 ≤ 1 - sphereOneLeftWeight R t := by
    rw [one_sub_sphereOneLeftWeight_eq]
    linarith [stepUpProb_pos hR t, stayProb_nonneg hR t]
  linarith

/-- Adaptive `1`-dimensional sphere attack Markov kernel on `EuclideanSpace ℝ (Fin 1)`:
for `0 < R`, moves `x` to `x - R e₀` with probability `sphereOneLeftWeight R (x 0)` and to
`x + R e₀` with complementary probability `1 - sphereOneLeftWeight R (x 0)` (defaulting to
`Kernel.id` for `R ≤ 0`). -/
noncomputable def sphereAttackKernelOne (R : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  if hR : 0 < R then
    { toFun := fun x ↦
        ENNReal.ofReal (sphereOneLeftWeight R (x 0)) •
            Measure.dirac (coordToE (x 0 - R)) +
          ENNReal.ofReal (1 - sphereOneLeftWeight R (x 0)) •
            Measure.dirac (coordToE (x 0 + R))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [add_apply, _root_.smul_apply, smul_eq_mul]
        have hw : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ sphereOneLeftWeight R (x 0)) :=
          (measurable_sphereOneLeftWeight hR).comp measurable_eToCoord
        have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ coordToE (x 0 - R)) :=
          measurable_coordToE.comp (measurable_eToCoord.sub_const R)
        have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ coordToE (x 0 + R)) :=
          measurable_coordToE.comp (measurable_eToCoord.add_const R)
        have hd1 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
            Measure.dirac (coordToE (x 0 - R)) s) := by
          simp_rw [Measure.dirac_apply' _ hs]
          exact (measurable_const.indicator hs).comp hm1
        have hd2 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
            Measure.dirac (coordToE (x 0 + R)) s) := by
          simp_rw [Measure.dirac_apply' _ hs]
          exact (measurable_const.indicator hs).comp hm2
        exact (hw.ennreal_ofReal.mul hd1).add ((measurable_const.sub hw).ennreal_ofReal.mul hd2) }
  else
    Kernel.id

/-- Unfolding identity for `sphereAttackKernelOne` when `0 < R`. -/
theorem sphereAttackKernelOne_def {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 1)) :
    sphereAttackKernelOne R x =
      ENNReal.ofReal (sphereOneLeftWeight R (x 0)) •
          Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - R)) +
        ENNReal.ofReal (1 - sphereOneLeftWeight R (x 0)) •
          Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + R)) := by
  simp [sphereAttackKernelOne, hR, coordToE]

/-- `sphereAttackKernelOne R` is a Markov kernel for every `R : ℝ`. -/
instance instIsMarkovKernelSphereAttackKernelOne (R : ℝ) :
    IsMarkovKernel (sphereAttackKernelOne R) := by
  by_cases hR : 0 < R
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    have h0 := sphereOneLeftWeight_nonneg hR (x 0)
    have h1 : 0 ≤ 1 - sphereOneLeftWeight R (x 0) :=
      sub_nonneg.mpr (sphereOneLeftWeight_le_one hR (x 0))
    rw [sphereAttackKernelOne_def hR, add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add h0 h1]
    simp
  · simp only [sphereAttackKernelOne, dite_eq_right hR]
    infer_instance

/-- For `0 < R`, `sphereAttackKernelOne R x` places mass `1` on perturbations in `Metric.sphere 0 R`
for every `x ∈ EuclideanSpace ℝ (Fin 1)`. -/
theorem sphereAttackKernelOne_apply_sphere_eq_one {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 1)) :
    sphereAttackKernelOne R x {x' | x' - x ∈ Metric.sphere 0 R} = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x' | x' - x ∈ Metric.sphere 0 R}
  have hS : MeasurableSet S := (continuous_sub_right x).measurable isClosed_sphere.measurableSet
  have hm1 : WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - R) ∈ S := by
    rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    have hdiff : WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - R) - x = coordToE (-R) := by
      ext i; fin_cases i; simp [coordToE]
    rw [hdiff, norm_coordToE, abs_neg, abs_of_pos hR]
  have hm2 : WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + R) ∈ S := by
    rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    have hdiff : WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + R) - x = coordToE R := by
      ext i; fin_cases i; simp [coordToE]
    rw [hdiff, norm_coordToE, abs_of_pos hR]
  have h0 := sphereOneLeftWeight_nonneg hR (x 0)
  have h1 : 0 ≤ 1 - sphereOneLeftWeight R (x 0) :=
    sub_nonneg.mpr (sphereOneLeftWeight_le_one hR (x 0))
  rw [sphereAttackKernelOne_def hR, add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS,
    indicator_of_mem hm1, indicator_of_mem hm2]
  simp only [Pi.one_apply, mul_one, ← ENNReal.ofReal_add h0 h1]
  simp

private noncomputable def pushDensityOne (R u : ℝ) : ℝ :=
  sphereOneLeftWeight R (u + R) * gaussianPDFReal 0 1 (u + R) +
    (1 - sphereOneLeftWeight R (u - R)) * gaussianPDFReal 0 1 (u - R)

private lemma pushDensityOne_ge {R : ℝ} (hR : 0 < R) (u : ℝ) :
    (1 - stayProb R u) * gaussianPDFReal 0 1 u ≤ pushDensityOne R u := by
  have hstat := stationary_identity_gaussianPDFReal hR u
  have hs1 : 0 ≤ stayProb R (u + R) / 2 * gaussianPDFReal 0 1 (u + R) :=
    mul_nonneg (div_nonneg (stayProb_nonneg hR _) zero_le_two) (gaussianPDFReal_nonneg 0 1 _)
  have hs2 : 0 ≤ stayProb R (u - R) / 2 * gaussianPDFReal 0 1 (u - R) :=
    mul_nonneg (div_nonneg (stayProb_nonneg hR _) zero_le_two) (gaussianPDFReal_nonneg 0 1 _)
  rw [pushDensityOne, sphereOneLeftWeight_def, one_sub_sphereOneLeftWeight_eq]
  linarith

private lemma closedBall_preimage_coordToE (R : ℝ) :
    coordToE ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R / 2) =
      closedBall (0 : ℝ) (R / 2) := by
  ext t
  rw [Set.mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_coordToE,
    Real.norm_eq_abs]

/-- Strict error-rate sum lower bound for `sphereAttackKernelOne`: for `0 < R` and every Borel
acceptance region `Ω ⊆ EuclideanSpace ℝ (Fin 1)`,
`1 - γ(B_{R/2}) < falseNegativeRate γ (sphereAttackKernelOne R) Ω + falseAlarmRate γ Ω`. -/
theorem falseNegativeRate_add_falseAlarmRate_sphereAttackKernelOne_gt {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : MeasurableSet Ω) :
    1 - (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (closedBall 0 (R / 2)) <
      falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin 1))) (sphereAttackKernelOne R) Ω +
        falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin 1))) Ω := by
  let E := EuclideanSpace ℝ (Fin 1)
  let γ := stdGaussian E
  let κ := sphereAttackKernelOne R
  let S : Set ℝ := coordToE ⁻¹' Ω
  have hS_meas : MeasurableSet S := measurable_coordToE hΩ
  have hlaw := hasLaw_coordToE_gaussianReal
  have hmap_eq : (gaussianReal 0 1).map coordToE = γ := hlaw.map_eq
  have hγ_S : (gaussianReal 0 1).real S = γ.real Ω := by
    rw [measureReal_def, measureReal_def, ← hmap_eq, Measure.map_apply measurable_coordToE hΩ]
  have hB :
      (gaussianReal 0 1).real (closedBall (0 : ℝ) (R / 2)) = γ.real (closedBall 0 (R / 2)) := by
    rw [← closedBall_preimage_coordToE R, measureReal_def, measureReal_def, ← hmap_eq,
      Measure.map_apply measurable_coordToE measurableSet_closedBall]
  have hbind_S :
      (1 - thresholdG R) - (1 - (gaussianReal 0 1).real S) ≤ falseNegativeRate γ κ Ω := by
    have hbind_eq :
        (γ.bind κ) Ω =
          ∫⁻ t : ℝ, κ (coordToE t) Ω ∂gaussianReal 0 1 := by
      have hmap : γ = (gaussianReal 0 1).map coordToE := hmap_eq.symm
      rw [Measure.bind_apply hΩ κ.aemeasurable, hmap,
        lintegral_map (κ.measurable_coe hΩ) measurable_coordToE]
    have hlhs_ker :
        ∀ t : ℝ,
          κ (coordToE t) Ω =
            ENNReal.ofReal (sphereOneLeftWeight R t) * S.indicator 1 (t - R) +
              ENNReal.ofReal (1 - sphereOneLeftWeight R t) * S.indicator 1 (t + R) := fun t ↦ by
      have ht0 : coordToE t 0 = t := rfl
      have hm1 : WithLp.toLp 2 (fun _ : Fin 1 ↦ t - R) = coordToE (t - R) := rfl
      have hm2 : WithLp.toLp 2 (fun _ : Fin 1 ↦ t + R) = coordToE (t + R) := rfl
      rw [sphereAttackKernelOne_def hR, ht0, hm1, hm2, add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hΩ,
        Measure.dirac_apply' _ hΩ]
      rfl
    have hm_left :
        Measurable (fun t : ℝ ↦
          ENNReal.ofReal (sphereOneLeftWeight R t * gaussianPDFReal 0 1 t) *
            S.indicator 1 (t - R)) :=
      (((measurable_sphereOneLeftWeight hR).mul
        continuous_gaussianPDFReal_one.measurable).ennreal_ofReal).mul
        ((measurable_one.indicator hS_meas).comp (measurable_id.sub_const R))
    have hm_right :
        Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((1 - sphereOneLeftWeight R t) * gaussianPDFReal 0 1 t) *
            S.indicator 1 (t + R)) :=
      ((((measurable_const.sub (measurable_sphereOneLeftWeight hR)).mul
        continuous_gaussianPDFReal_one.measurable).ennreal_ofReal).mul
        ((measurable_one.indicator hS_meas).comp (measurable_id.add_const R)))
    have hfnr_enn :
        ∫⁻ u : ℝ, S.indicator 1 u * ENNReal.ofReal ((1 - stayProb R u) * gaussianPDFReal 0 1 u)
            ∂volume ≤
          (γ.bind κ) Ω := by
      rw [hbind_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero]
      have hdens :
          (∫⁻ t : ℝ, κ (coordToE t) Ω ∂(volume.withDensity (gaussianPDF 0 1))) =
            ∫⁻ t : ℝ, gaussianPDF 0 1 t * κ (coordToE t) Ω ∂volume := by
        simpa [Function.comp_def] using
          (lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
            ((κ.measurable_coe hΩ).comp measurable_coordToE))
      rw [hdens]
      have hsplit :
          (∫⁻ t : ℝ, gaussianPDF 0 1 t * κ (coordToE t) Ω ∂volume) =
            (∫⁻ t : ℝ,
                ENNReal.ofReal (sphereOneLeftWeight R t * gaussianPDFReal 0 1 t) *
                  S.indicator 1 (t - R)) +
              (∫⁻ t : ℝ,
                ENNReal.ofReal ((1 - sphereOneLeftWeight R t) * gaussianPDFReal 0 1 t) *
                  S.indicator 1 (t + R)) := by
        rw [← lintegral_add_left hm_left]
        refine lintegral_congr fun t ↦ ?_
        have hpdf0 : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
        have hw0 : 0 ≤ sphereOneLeftWeight R t := sphereOneLeftWeight_nonneg hR t
        have hw1 : 0 ≤ 1 - sphereOneLeftWeight R t :=
          sub_nonneg.mpr (sphereOneLeftWeight_le_one hR t)
        rw [hlhs_ker t, gaussianPDF_def, mul_add, ← mul_assoc, ← mul_assoc,
          mul_comm (ENNReal.ofReal (gaussianPDFReal 0 1 t)),
          mul_comm (ENNReal.ofReal (gaussianPDFReal 0 1 t)),
          ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1]
      rw [hsplit]
      have htrans_left := lintegral_add_right_eq_self (μ := volume)
        (fun t : ℝ ↦
          ENNReal.ofReal (sphereOneLeftWeight R t * gaussianPDFReal 0 1 t) *
            S.indicator 1 (t - R)) R
      have htrans_right := lintegral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦
          ENNReal.ofReal ((1 - sphereOneLeftWeight R t) * gaussianPDFReal 0 1 t) *
            S.indicator 1 (t + R)) R
      simp only [add_sub_cancel_right, sub_add_cancel] at htrans_left htrans_right
      rw [← htrans_left, ← htrans_right, ← lintegral_add_left
        (by
          have : Measurable (fun u : ℝ ↦
              ENNReal.ofReal (sphereOneLeftWeight R (u + R) * gaussianPDFReal 0 1 (u + R)) *
                S.indicator 1 u) :=
            (((measurable_sphereOneLeftWeight hR).comp (measurable_id.add_const R)).mul
              (continuous_gaussianPDFReal_one.measurable.comp
                (measurable_id.add_const R))).ennreal_ofReal.mul (measurable_one.indicator hS_meas)
          exact this)]
      refine lintegral_mono fun u ↦ ?_
      have h0 : 0 ≤ (1 - stayProb R u) * gaussianPDFReal 0 1 u :=
        mul_nonneg (sub_nonneg.mpr (stayProb_lt_one hR u).le) (gaussianPDFReal_nonneg 0 1 u)
      have ha0 : 0 ≤ sphereOneLeftWeight R (u + R) * gaussianPDFReal 0 1 (u + R) :=
        mul_nonneg (sphereOneLeftWeight_nonneg hR _) (gaussianPDFReal_nonneg 0 1 _)
      have hb0 : 0 ≤ (1 - sphereOneLeftWeight R (u - R)) * gaussianPDFReal 0 1 (u - R) :=
        mul_nonneg (sub_nonneg.mpr (sphereOneLeftWeight_le_one hR _)) (gaussianPDFReal_nonneg 0 1 _)
      rw [← add_mul, ← ENNReal.ofReal_add ha0 hb0, mul_comm (S.indicator 1 u)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pushDensityOne_ge hR u)) _
    have hlow_real :
        (∫ u : ℝ, S.indicator (fun t ↦ (1 - stayProb R t) * gaussianPDFReal 0 1 t) u) ≤
          falseNegativeRate γ κ Ω := by
      have hint_low :
          Integrable (S.indicator fun t ↦ (1 - stayProb R t) * gaussianPDFReal 0 1 t) := by
        refine (integrable_gaussianPDFReal 0 1).indicator hS_meas |>.mono' ?_
          (ae_of_all _ fun u ↦ ?_)
        · exact ((measurable_const.sub (measurable_stayProb hR)).mul
            continuous_gaussianPDFReal_one.measurable).indicator hS_meas
            |>.aestronglyMeasurable
        · by_cases hu : u ∈ S
          · simp only [indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
            have h0 : 0 ≤ 1 - stayProb R u := sub_nonneg.mpr (stayProb_lt_one hR u).le
            have h1 : 1 - stayProb R u ≤ 1 := sub_le_self 1 (stayProb_nonneg hR u)
            rw [abs_of_nonneg h0]
            exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 u) h1
          · simp [hu]
      have hpos_ae :
          ∀ u : ℝ, 0 ≤ S.indicator (fun t ↦ (1 - stayProb R t) * gaussianPDFReal 0 1 t) u := by
        intro u
        by_cases hu : u ∈ S
        · simp only [indicator_of_mem hu]
          exact mul_nonneg (sub_nonneg.mpr (stayProb_lt_one hR u).le) (gaussianPDFReal_nonneg 0 1 u)
        · simp [hu]
      have hlhs_eq :
          ENNReal.ofReal
              (∫ u : ℝ, S.indicator (fun t ↦ (1 - stayProb R t) * gaussianPDFReal 0 1 t) u) =
            ∫⁻ u : ℝ,
              S.indicator 1 u * ENNReal.ofReal ((1 - stayProb R u) * gaussianPDFReal 0 1 u) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_low (ae_of_all _ hpos_ae)]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ S
        · simp [hu]
        · simp [hu]
      rw [falseNegativeRate_def, Measure.real]
      have hmono := ENNReal.toReal_mono (measure_ne_top (γ.bind κ) Ω) (hlhs_eq.symm ▸ hfnr_enn)
      rwa [ENNReal.toReal_ofReal (integral_nonneg hpos_ae)] at hmono
    have hint_pdf_S : Integrable (S.indicator (gaussianPDFReal 0 1)) :=
      (integrable_gaussianPDFReal 0 1).indicator hS_meas
    have hint_stay : Integrable (fun t : ℝ ↦ stayProb R t * gaussianPDFReal 0 1 t) := by
      refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun t ↦ ?_)
      · exact ((measurable_stayProb hR).mul
          continuous_gaussianPDFReal_one.measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stayProb_nonneg hR t),
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
        exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 t) (stayProb_lt_one hR t).le
    have hint_stay_S :
        Integrable (S.indicator (fun t : ℝ ↦ stayProb R t * gaussianPDFReal 0 1 t)) :=
      hint_stay.indicator hS_meas
    have hsplit_int :
        (∫ u : ℝ, S.indicator (fun t ↦ (1 - stayProb R t) * gaussianPDFReal 0 1 t) u) =
          (∫ u : ℝ, S.indicator (gaussianPDFReal 0 1) u) -
            ∫ u : ℝ, S.indicator (fun t : ℝ ↦ stayProb R t * gaussianPDFReal 0 1 t) u := by
      rw [← integral_sub hint_pdf_S hint_stay_S]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ S <;> simp [hu]; ring
    have hstay_S_le :
        (∫ u : ℝ, S.indicator (fun t : ℝ ↦ stayProb R t * gaussianPDFReal 0 1 t) u) ≤
          thresholdG R := by
      have h1 :
          (∫ u : ℝ, S.indicator (fun t : ℝ ↦ stayProb R t * gaussianPDFReal 0 1 t) u) ≤
            ∫ t : ℝ, stayProb R t * gaussianPDFReal 0 1 t := by
        refine integral_mono hint_stay_S hint_stay fun u ↦ ?_
        by_cases hu : u ∈ S
        · simp only [indicator_of_mem hu, le_refl]
        · rw [indicator_of_notMem hu]
          exact mul_nonneg (stayProb_nonneg hR u) (gaussianPDFReal_nonneg 0 1 u)
      have h2 : (∫ t : ℝ, stayProb R t * gaussianPDFReal 0 1 t) = thresholdG R := by
        have hgauss := integral_stayProb_gaussianReal hR
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hgauss
        simpa [smul_eq_mul, mul_comm] using hgauss
      exact h1.trans_eq h2
    have hpdf_S_eq :
        (∫ u : ℝ, S.indicator (gaussianPDFReal 0 1) u) = (gaussianReal 0 1).real S := by
      rw [gaussianReal_real_eq_integral_one, integral_indicator hS_meas]
    linarith
  have hG_lt := thresholdG_lt_gaussianReal_closedBall hR
  rw [falseAlarmRate_eq_one_sub hΩ, ← hγ_S, ← hB]
  linarith

/-- Adaptive sphere attack undetectability in dimension `n = 1`: for every radius `0 < R`, there
exists a Markov attack kernel `κ` taking steps on `Metric.sphere 0 R` almost surely such that for
every Borel acceptance region `Ω`,
`1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω`. -/
theorem exists_sphere_attack_of_one {R : ℝ} (hR : 0 < R) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
      IsMarkovKernel κ ∧
      (∀ x, κ x {x' | x' - x ∈ Metric.sphere 0 R} = 1) ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet Ω →
        1 - (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (Metric.closedBall 0 (R / 2)) <
          falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin 1))) κ Ω +
            falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin 1))) Ω :=
  ⟨sphereAttackKernelOne R, inferInstance,
    sphereAttackKernelOne_apply_sphere_eq_one hR,
    fun _ hΩ ↦ falseNegativeRate_add_falseAlarmRate_sphereAttackKernelOne_gt hR hΩ⟩

/-- Strict Minkowski-sum Gaussian volume lower bound for spheres in dimension `n = 1`: for every
`0 < R` and every Borel set `Ω ⊆ EuclideanSpace ℝ (Fin 1)`,
`1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)`. -/
theorem add_measureReal_sphere_gt_of_one {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : MeasurableSet Ω) :
    1 - (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (Metric.closedBall 0 (R / 2)) <
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).real Ωᶜ +
        (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (Ω + Metric.sphere 0 R) := by
  obtain ⟨κ, _, hκ_supp, hκ_gt⟩ := exists_sphere_attack_of_one hR
  have hfnr := falseNegativeRate_le_measureReal_sub
    (μ := stdGaussian (EuclideanSpace ℝ (Fin 1)))
    isClosed_sphere.measurableSet hΩ hκ_supp
  have hneg : -(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R) = Metric.sphere 0 R := by
    ext θ; simp
  rw [← add_eq_sub_of_neg_eq_self Ω hneg] at hfnr
  have hgt := hκ_gt Ω hΩ
  rw [falseAlarmRate_def] at hgt
  linarith

end SphereAttackOne

end Papers.arxiv_2408_06166

end
