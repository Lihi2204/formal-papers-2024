module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.SphereCoupling

/-!
# Adaptive Sphere Attacks and Minkowski-Sum Gaussian Volume Bounds (`2 ≤ n`)

This module formalizes the radially refined adaptive sphere attack kernel, the strict
undetectability lower bound in Section 2 (`\label{ell2}`), and the Minkowski-sum Gaussian volume
inequality for spheres in dimensions `2 ≤ n` in Corollary 2 (`= Proposition \ref{t_sphere}`)
of Gleb Smirnov, *Detecting adversarial attacks on random samples* (`arXiv:2408.06166v2`).

Mixing `sphereIntersectionKernel n hn R` with a small radial exchange between concentric shells
inside and outside `Metric.closedBall 0 (R / 2)` yields the strict error-rate sum bound
`1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω` uniformly across all Borel sets
`Ω`, and hence `1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)`.

## Main declarations

* `Papers.«arxiv-2408.06166».outwardSphereStep`: outward radial step of distance `R` on
  `EuclideanSpace ℝ (Fin n)` for `2 ≤ n` (`outwardSphereStep_def`, `measurable_outwardSphereStep`,
  `norm_outwardSphereStep_sub`).
* `Papers.«arxiv-2408.06166».refinedSphereAttackKernel`: radially refined sphere attack Markov
  kernel (`refinedSphereAttackKernel_def`, `instIsMarkovKernelRefinedSphereAttackKernel`,
  `refinedSphereAttackKernel_apply_sphere_eq_one`).
* `Papers.«arxiv-2408.06166».falseNegativeRate_add_falseAlarmRate_refinedSphereAttackKernel_gt` and
  `Papers.«arxiv-2408.06166».exists_sphere_attack_of_two_le`: strict adaptive sphere attack
  undetectability `1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω` in dimensions
  `2 ≤ n`.
* `Papers.«arxiv-2408.06166».add_measureReal_sphere_gt_of_two_le`: strict Minkowski-sum Gaussian
  volume inequality `1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)` for `2 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v2`):

* Section 1, Corollary 2 (`= Proposition \ref{t_sphere}`, lines 300–314, for `2 ≤ n`):
  `Papers.«arxiv-2408.06166».add_measureReal_sphere_gt_of_two_le`.
* Section 2, Proposition 3 (`\label{t_sphere}`, lines 346–369, for `2 ≤ n`):
  `Papers.«arxiv-2408.06166».refinedSphereAttackKernel`,
  `Papers.«arxiv-2408.06166».falseNegativeRate_add_falseAlarmRate_refinedSphereAttackKernel_gt`, and
  `Papers.«arxiv-2408.06166».exists_sphere_attack_of_two_le`.
-/

public section

namespace Papers.arxiv_2408_06166

open MeasureTheory Metric Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace

/-! ### Radial Exchange Refinement & Strict Undetectability Bounds (`2 ≤ n`) -/

section StrictSphereAttack

private def radialShell (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

private lemma measurableSet_radialShell (n : ℕ) (a b : ℝ) :
    MeasurableSet (radialShell n a b) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private noncomputable def radialShift {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 + δ / ‖x‖) • x

private lemma measurable_radialShift {n : ℕ} (δ : ℝ) :
    Measurable (radialShift (n := n) δ) :=
  measurable_realSMul (measurable_vecAdd measurable_const (measurable_const.div measurable_norm))
    measurable_id

private lemma radialShift_zero {n : ℕ} : radialShift (n := n) 0 = id := by
  ext x j; simp [radialShift]

private lemma map_radialShift_restrict_radialShell_apply {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 < a) (δ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (radialShell n a b)).map
        (radialShift δ)) Ω =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ s : ℝ,
          (Icc (a + δ) (b + δ)).indicator
            (fun s ↦
              ENNReal.ofReal
                ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
                  ((s - δ) ^ (n - 1) * Real.exp (-(s - δ) ^ 2 / 2))) *
                Ω.indicator 1 (s • (u : EuclideanSpace ℝ (Fin n)))) s ∂volume)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have hE : Nontrivial E := nontrivial_euclideanSpace_of_pos (by omega)
  let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let φ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (C * Real.exp (-‖x‖ ^ 2 / 2))
  have hφ_meas : Measurable φ :=
    ((Real.continuous_exp.measurable.comp
      (((measurable_norm.pow_const 2).neg).div_const 2)).const_mul C).ennreal_ofReal
  have hγ : stdGaussian E = (volume : Measure E).withDensity φ := by
    simpa [E, C, φ] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))
  let S : Set E := radialShift δ ⁻¹' Ω ∩ radialShell n a b
  have hS_meas : MeasurableSet S :=
    ((measurable_radialShift δ) hΩ).inter (measurableSet_radialShell n a b)
  rw [Measure.map_apply (measurable_radialShift δ) hΩ,
    Measure.restrict_apply ((measurable_radialShift δ) hΩ),
    hγ, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hφ_meas.indicator hS_meas),
    finrank_euclideanSpace_fin]
  refine lintegral_congr fun u ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  let F : ℝ → ℝ≥0∞ :=
    (Icc a b).indicator fun r ↦
      ENNReal.ofReal (C * (r ^ (n - 1) * Real.exp (-r ^ 2 / 2))) *
        Ω.indicator 1 ((r + δ) • (u : E))
  have hind :
      (Ioi (0 : ℝ)).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (r ^ (n - 1)) * S.indicator φ (r • (u : E))) = F := by
    ext r
    by_cases hr_ab : r ∈ Icc a b
    · have hr_pos : 0 < r := lt_of_lt_of_le ha hr_ab.1
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr_pos.le]
      have hshell : r • (u : E) ∈ radialShell n a b :=
        ⟨by rw [hnorm]; exact hr_ab.1, by rw [hnorm]; exact hr_ab.2⟩
      have hshift : radialShift δ (r • (u : E)) = (r + δ) • (u : E) := by
        rw [radialShift, hnorm, smul_smul]; congr 1; field_simp
      have hφ_val :
          ENNReal.ofReal (r ^ (n - 1)) * φ (r • (u : E)) =
            ENNReal.ofReal (C * (r ^ (n - 1) * Real.exp (-r ^ 2 / 2))) := by
        dsimp only [φ]
        rw [hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
        congr 1; ring
      rw [indicator_of_mem (mem_Ioi.mpr hr_pos)]
      dsimp only [F]
      rw [indicator_of_mem hr_ab]
      by_cases hΩr : (r + δ) • (u : E) ∈ Ω
      · have hSr : r • (u : E) ∈ S := ⟨by simpa [hshift] using hΩr, hshell⟩
        rw [indicator_of_mem hSr, indicator_of_mem hΩr, Pi.one_apply, mul_one, hφ_val]
      · have hSr : r • (u : E) ∉ S := fun h ↦ hΩr (by simpa [hshift] using h.1)
        rw [indicator_of_notMem hSr, indicator_of_notMem hΩr, mul_zero, mul_zero]
    · dsimp only [F]
      rw [indicator_of_notMem hr_ab]
      by_cases hr_pos : r ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hr_pos]
        have hr0 : 0 < r := mem_Ioi.mp hr_pos
        have hnorm : ‖r • (u : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
        have hnotS : r • (u : E) ∉ S := fun h ↦
          hr_ab ⟨by simpa [hnorm] using h.2.1, by simpa [hnorm] using h.2.2⟩
        rw [indicator_of_notMem hnotS, mul_zero]
      · rw [indicator_of_notMem hr_pos]
  rw [hind]
  have htrans := lintegral_add_right_eq_self (μ := volume) (fun s : ℝ ↦ F (s - δ)) δ
  simp only [add_sub_cancel_right] at htrans
  rw [htrans]
  refine lintegral_congr fun s ↦ ?_
  dsimp only [F]
  by_cases hs : s ∈ Icc (a + δ) (b + δ)
  · have hs' : s - δ ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [sub_add_cancel, indicator_of_mem hs', indicator_of_mem hs]
    rfl
  · have hs' : s - δ ∉ Icc a b := fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [indicator_of_notMem hs', indicator_of_notMem hs]

private lemma radiallyShifted_restrict_ge {n : ℕ} (hn : 2 ≤ n)
    {a b δ c : ℝ} (ha : 0 < a) (haδ : 0 < a + δ) (hc : 0 ≤ c)
    (hw : ∀ s ∈ Icc (a + δ) (b + δ),
      c * (s ^ (n - 1) * Real.exp (-s ^ 2 / 2)) ≤
        (s - δ) ^ (n - 1) * Real.exp (-(s - δ) ^ 2 / 2))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    ENNReal.ofReal c *
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (radialShell n (a + δ) (b + δ))) Ω ≤
      (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (radialShell n a b)).map
        (radialShift δ)) Ω := by
  have hlhs :
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (radialShell n (a + δ) (b + δ))) Ω =
        (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (radialShell n (a + δ) (b + δ))).map
          (radialShift 0)) Ω := by
    rw [radialShift_zero, Measure.map_id]
  rw [hlhs, map_radialShift_restrict_radialShell_apply hn haδ 0 hΩ,
    map_radialShift_restrict_radialShell_apply hn ha δ hΩ]
  simp only [add_zero, sub_zero]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s ∈ Icc (a + δ) (b + δ)
  · simp only [indicator_of_mem hs, ← mul_assoc]
    gcongr
    have hC : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left (hw s hs) hC
    linarith
  · simp [hs]

/-- Outward radial step of distance `R` on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`), mapping `0` to
`R • sphereBaseVec hn` and every nonzero `x` to `(1 + R / ‖x‖) • x`. -/
noncomputable def outwardSphereStep {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if x = 0 then R • sphereBaseVec hn else (1 + R / ‖x‖) • x

/-- Unfolding identity for `outwardSphereStep`. -/
theorem outwardSphereStep_def {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    outwardSphereStep hn R x =
      by classical exact if x = 0 then R • sphereBaseVec hn else (1 + R / ‖x‖) • x := by
  rfl

/-- `outwardSphereStep hn R` is Borel measurable. -/
theorem measurable_outwardSphereStep {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    Measurable (outwardSphereStep hn R) := by
  classical
  have heq : outwardSphereStep hn R =
      fun x ↦ if x = 0 then R • sphereBaseVec hn else radialShift R x :=
    funext fun x ↦ outwardSphereStep_def hn R x
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_radialShift R)

@[simp, grind =]
theorem norm_outwardSphereStep_sub {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖outwardSphereStep hn R x - x‖ = R := by
  classical
  rw [outwardSphereStep_def]
  split_ifs with hx
  · simp [hx, norm_smul, Real.norm_of_nonneg hR]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsub : (1 + R / ‖x‖) • x - x = (R / ‖x‖) • x := by
      ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

private lemma norm_inwardSphereStep_sub {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖radialShift (-R) x - x‖ = R := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsub : radialShift (-R) x - x = (-(R / ‖x‖)) • x := by
    ext j; simp only [radialShift, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
    div_mul_cancel₀ _ hx_pos.ne']

private noncomputable def sphereMixWeight (n : ℕ) : ℝ :=
  (1 / 11 : ℝ) ^ (n - 1) * (1 / 2)

private lemma sphereMixWeight_pos (n : ℕ) : 0 < sphereMixWeight n := by
  unfold sphereMixWeight; positivity

private lemma sphereMixWeight_le_one (n : ℕ) : sphereMixWeight n ≤ 1 := by
  unfold sphereMixWeight
  have hpow : (1 / 11 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private noncomputable def outerMixKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x :=
    ENNReal.ofReal (sphereMixWeight n) •
        Kernel.deterministic (radialShift (-R)) (measurable_radialShift (-R)) x +
      ENNReal.ofReal (1 - sphereMixWeight n) • sphereIntersectionKernel n hn R x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, _root_.smul_apply, smul_eq_mul]
    exact (((Kernel.deterministic (radialShift (-R))
      (measurable_radialShift (-R))).measurable_coe hs).const_mul _).add
      (((sphereIntersectionKernel n hn R).measurable_coe hs).const_mul _)

private instance instIsMarkovKernelOuterMixKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    IsMarkovKernel (outerMixKernel n hn R) where
  isProbabilityMeasure x := ⟨by
    have h0 : 0 ≤ sphereMixWeight n := (sphereMixWeight_pos n).le
    have h1 : 0 ≤ 1 - sphereMixWeight n := sub_nonneg.mpr (sphereMixWeight_le_one n)
    change (ENNReal.ofReal (sphereMixWeight n) •
        Kernel.deterministic (radialShift (-R)) (measurable_radialShift (-R)) x +
      ENNReal.ofReal (1 - sphereMixWeight n) • sphereIntersectionKernel n hn R x) univ = 1
    rw [add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h0 h1]
    norm_num⟩

/-- Radially refined sphere attack Markov kernel on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`):
* inside `Metric.closedBall 0 (R / 2)`, moves radially outward by distance `R` via
  `outwardSphereStep`;
* on the outer spherical shell `{x | 9 * R / 8 ≤ ‖x‖ ≤ 11 * R / 8}`, mixes an inward radial shift
  of distance `R` (weight `(1 / 11) ^ (n - 1) / 2`) with `sphereIntersectionKernel n hn R`;
* everywhere else outside `Metric.closedBall 0 (R / 2)`, follows
  `sphereIntersectionKernel n hn R`. -/
noncomputable def refinedSphereAttackKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact Kernel.piecewise
    (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := R / 2))
    (Kernel.deterministic (outwardSphereStep hn R) (measurable_outwardSphereStep hn R))
    (Kernel.piecewise (measurableSet_radialShell n (9 * R / 8) (11 * R / 8))
      (outerMixKernel n hn R) (sphereIntersectionKernel n hn R))

/-- Unfolding identity for `refinedSphereAttackKernel` evaluated at a sample `x`. -/
theorem refinedSphereAttackKernel_def (n : ℕ) (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    refinedSphereAttackKernel n hn R x =
      by
        classical
        exact if x ∈ closedBall 0 (R / 2) then
          Measure.dirac (outwardSphereStep hn R x)
        else if 9 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 * R / 8 then
          ENNReal.ofReal ((1 / 11 : ℝ) ^ (n - 1) * (1 / 2)) •
              Measure.dirac ((1 + (-R) / ‖x‖) • x) +
            ENNReal.ofReal (1 - (1 / 11 : ℝ) ^ (n - 1) * (1 / 2)) •
              sphereIntersectionKernel n hn R x
        else
          sphereIntersectionKernel n hn R x := by
  classical
  unfold refinedSphereAttackKernel
  rw [Kernel.piecewise_apply]
  by_cases h1 : x ∈ closedBall 0 (R / 2)
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1, Kernel.piecewise_apply]
    by_cases h2 : 9 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 * R / 8
    · have h2' : x ∈ radialShell n (9 * R / 8) (11 * R / 8) := h2
      rw [ite_eq_left h2', ite_eq_left h2]; rfl
    · have h2' : x ∉ radialShell n (9 * R / 8) (11 * R / 8) := h2
      rw [ite_eq_right h2', ite_eq_right h2]

/-- `refinedSphereAttackKernel` is a Markov kernel. -/
instance instIsMarkovKernelRefinedSphereAttackKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    IsMarkovKernel (refinedSphereAttackKernel n hn R) := by
  classical
  unfold refinedSphereAttackKernel
  infer_instance

/-- For `0 < R`, `refinedSphereAttackKernel n hn R x` concentrates on perturbations in
`Metric.sphere 0 R` for every `x`. -/
theorem refinedSphereAttackKernel_apply_sphere_eq_one {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    refinedSphereAttackKernel n hn R x {x' | x' - x ∈ sphere 0 R} = 1 := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x' | x' - x ∈ sphere 0 R}
  have hS : MeasurableSet S := (continuous_sub_right x).measurable isClosed_sphere.measurableSet
  rw [refinedSphereAttackKernel_def]
  by_cases hball : x ∈ closedBall 0 (R / 2)
  · rw [ite_eq_left hball, Measure.dirac_apply' _ hS,
      indicator_of_mem (show outwardSphereStep hn R x ∈ S from
        mem_sphere_zero_iff_norm.mpr (norm_outwardSphereStep_sub hn hR.le x)),
      Pi.one_apply]
  · rw [ite_eq_right hball]
    have hx_gt : R / 2 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hball
    have hsph : sphereIntersectionKernel n hn R x S = 1 :=
      sphereIntersectionKernel_apply_sphere_eq_one hn hR.le hx_gt
    by_cases hshell : 9 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 * R / 8
    · rw [ite_eq_left hshell]
      have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hmem : (1 + (-R) / ‖x‖) • x ∈ S :=
        mem_sphere_zero_iff_norm.mpr (norm_inwardSphereStep_sub hR.le hx_ne)
      have hdirac : Measure.dirac ((1 + (-R) / ‖x‖) • x) S = 1 := by
        rw [Measure.dirac_apply' _ hS, indicator_of_mem hmem, Pi.one_apply]
      have h0 : 0 ≤ (1 / 11 : ℝ) ^ (n - 1) * (1 / 2) := by positivity
      have h1 : 0 ≤ 1 - (1 / 11 : ℝ) ^ (n - 1) * (1 / 2) :=
        sub_nonneg.mpr (sphereMixWeight_le_one n)
      rw [add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        hdirac, hsph, mul_one, mul_one, ← ENNReal.ofReal_add h0 h1]
      norm_num
    · rw [ite_eq_right hshell]
      exact hsph

private lemma measureReal_radialShell_pos {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real (radialShell n a b) := by
  let E := EuclideanSpace ℝ (Fin n)
  let x₀ : E := ((a + b) / 2) • sphereBaseVec hn
  let U : Set E := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hx₀_U : x₀ ∈ U := by
    have hm_pos : 0 < (a + b) / 2 := by linarith
    have hnorm : ‖x₀‖ = (a + b) / 2 := by
      rw [norm_smul, norm_sphereBaseVec, mul_one, Real.norm_of_nonneg hm_pos.le]
    exact ⟨by linarith, by linarith⟩
  have hU_sub : U ⊆ radialShell n a b := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hx₀_supp : x₀ ∈ (stdGaussian E).support := by
    rw [TauCeti.Probability.support_stdGaussian]; exact mem_univ x₀
  have hU_pos : 0 < (stdGaussian E) U :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp U (hU_open.mem_nhds hx₀_U)
  exact ENNReal.toReal_pos (hU_pos.trans_le (measure_mono hU_sub)).ne' (measure_ne_top _ _)

private lemma outward_shell_dominance {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    ENNReal.ofReal (sphereMixWeight n) *
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict
          (radialShell n (9 * R / 8) (11 * R / 8))) Ω ≤
      (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict
          (radialShell n (R / 8) (3 * R / 8))).map (radialShift R)) Ω := by
  have ha_eq : R / 8 + R = 9 * R / 8 := by ring
  have hb_eq : 3 * R / 8 + R = 11 * R / 8 := by ring
  have h := radiallyShifted_restrict_ge hn (a := R / 8) (b := 3 * R / 8) (δ := R)
    (c := sphereMixWeight n) (by positivity) (by linarith) (sphereMixWeight_pos n).le
    (fun s hs ↦ ?_) hΩ
  · rwa [ha_eq, hb_eq] at h
  · have hs_lo : R / 8 ≤ s - R := by linarith [hs.1]
    have hs_hi : s / 11 ≤ R / 8 := by linarith [hs.2]
    have hpow : ((1 / 11 : ℝ) * s) ^ (n - 1) ≤ (s - R) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith [hs.1]) (by linarith) (n - 1)
    rw [mul_pow] at hpow
    have hexp : Real.exp (-s ^ 2 / 2) ≤ Real.exp (-(s - R) ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : (s - R) ^ 2 ≤ s ^ 2 := by nlinarith [hs_lo]
      linarith
    have hη_bound : sphereMixWeight n ≤ (1 / 11 : ℝ) ^ (n - 1) := by
      dsimp only [sphereMixWeight]; have : 0 ≤ (1 / 11 : ℝ) ^ (n - 1) := by positivity
      linarith
    calc sphereMixWeight n * (s ^ (n - 1) * Real.exp (-s ^ 2 / 2))
      _ ≤ ((1 / 11 : ℝ) ^ (n - 1) * s ^ (n - 1)) * Real.exp (-s ^ 2 / 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hη_bound (pow_nonneg (by linarith [hs.1]) _))
            (Real.exp_nonneg _)
      _ ≤ (s - R) ^ (n - 1) * Real.exp (-(s - R) ^ 2 / 2) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (pow_nonneg (by linarith) _)

private lemma inward_shell_dominance {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    ENNReal.ofReal (Real.exp (-((11 * R / 8) ^ 2) / 2)) *
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict
          (radialShell n (R / 8) (3 * R / 8))) Ω ≤
      (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict
          (radialShell n (9 * R / 8) (11 * R / 8))).map (radialShift (-R))) Ω := by
  have ha_eq : 9 * R / 8 + (-R) = R / 8 := by ring
  have hb_eq : 11 * R / 8 + (-R) = 3 * R / 8 := by ring
  have h := radiallyShifted_restrict_ge hn (a := 9 * R / 8) (b := 11 * R / 8) (δ := -R)
    (c := Real.exp (-((11 * R / 8) ^ 2) / 2)) (by positivity) (by linarith) (by positivity)
    (fun s hs ↦ ?_) hΩ
  · rwa [ha_eq, hb_eq] at h
  · have hpow : s ^ (n - 1) ≤ (s - -R) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith [hs.1]) (by linarith) (n - 1)
    have hexp : Real.exp (-((11 * R / 8) ^ 2) / 2) * Real.exp (-s ^ 2 / 2) ≤
        Real.exp (-(s - -R) ^ 2 / 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsR : s - -R ≤ 11 * R / 8 := by linarith [hs.2]
      have : (s - -R) ^ 2 ≤ (11 * R / 8) ^ 2 := by nlinarith [hs.1]
      have : 0 ≤ s ^ 2 := sq_nonneg s
      linarith
    calc Real.exp (-((11 * R / 8) ^ 2) / 2) * (s ^ (n - 1) * Real.exp (-s ^ 2 / 2))
      _ = s ^ (n - 1) * (Real.exp (-((11 * R / 8) ^ 2) / 2) * Real.exp (-s ^ 2 / 2)) := by ring
      _ ≤ (s - -R) ^ (n - 1) * Real.exp (-(s - -R) ^ 2 / 2) :=
          mul_le_mul hpow hexp (by positivity) (pow_nonneg (by linarith [hs.1]) _)

/-- Strict error-rate sum lower bound for `refinedSphereAttackKernel`: for `2 ≤ n`, `0 < R`, and
every Borel acceptance region `Ω`,
`1 - γ(B_{R/2}) < falseNegativeRate γ (refinedSphereAttackKernel n hn R) Ω + falseAlarmRate γ Ω`. -/
theorem falseNegativeRate_add_falseAlarmRate_refinedSphereAttackKernel_gt {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (closedBall 0 (R / 2)) <
      falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n)))
        (refinedSphereAttackKernel n hn R) Ω +
        falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let κ := refinedSphereAttackKernel n hn R
  let κ₀ := sphereIntersectionKernel n hn R
  let B₀ : Set E := closedBall 0 (R / 2)
  let Ain : Set E := radialShell n (R / 8) (3 * R / 8)
  let Aout : Set E := radialShell n (9 * R / 8) (11 * R / 8)
  let Cset : Set E := B₀ᶜ \ Aout
  let η : ℝ := sphereMixWeight n
  let cin : ℝ := Real.exp (-((11 * R / 8) ^ 2) / 2)
  have hη_pos : 0 < η := sphereMixWeight_pos n
  have hη_le : η ≤ 1 := sphereMixWeight_le_one n
  have hcin_pos : 0 < cin := Real.exp_pos _
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
  have hAin_meas : MeasurableSet Ain := measurableSet_radialShell n (R / 8) (3 * R / 8)
  have hAout_meas : MeasurableSet Aout := measurableSet_radialShell n (9 * R / 8) (11 * R / 8)
  have hC_meas : MeasurableSet Cset := hB₀_meas.compl.diff hAout_meas
  have hAin_sub_B₀ : Ain ⊆ B₀ := fun _ hx ↦ by rw [mem_closedBall_zero_iff]; linarith [hx.2]
  have hAout_sub_B₀c : Aout ⊆ B₀ᶜ := fun _ hx hxB ↦ by
    rw [mem_closedBall_zero_iff] at hxB; linarith [hx.1]
  have hbind_B₀ : ∫⁻ x in B₀, κ x Ω ∂γ = ((γ.restrict B₀).map (outwardSphereStep hn R)) Ω := by
    rw [Measure.map_apply (measurable_outwardSphereStep hn R) hΩ,
      ← lintegral_indicator_one ((measurable_outwardSphereStep hn R) hΩ)]
    refine setLIntegral_congr_fun hB₀_meas fun x hx ↦ ?_
    have hx' : x ∈ closedBall 0 (R / 2) := hx
    rw [refinedSphereAttackKernel_def, ite_eq_left hx', Measure.dirac_apply' _ hΩ]; rfl
  have hAin_le_B₀ : ((γ.restrict Ain).map (radialShift R)) Ω ≤ ∫⁻ x in B₀, κ x Ω ∂γ := by
    rw [hbind_B₀, Measure.map_apply (measurable_radialShift R) hΩ,
      Measure.map_apply (measurable_outwardSphereStep hn R) hΩ,
      Measure.restrict_apply ((measurable_radialShift R) hΩ),
      Measure.restrict_apply ((measurable_outwardSphereStep hn R) hΩ)]
    refine measure_mono fun x hx ↦ ⟨?_, hAin_sub_B₀ hx.2⟩
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.2.1])
    change outwardSphereStep hn R x ∈ Ω; rw [outwardSphereStep_def, ite_eq_right hx_ne]; exact hx.1
  have hAout_inv : (γ.restrict Aout).bind κ₀ = γ.restrict Aout :=
    bind_restrict_radial_sphereIntersectionKernel hn hR.le hAout_meas fun _ _ hxy ↦ by
      simp [Aout, radialShell, hxy]
  have hC_inv : (γ.restrict Cset).bind κ₀ = γ.restrict Cset :=
    bind_restrict_radial_sphereIntersectionKernel hn hR.le hC_meas fun _ _ hxy ↦ by
      simp [Cset, B₀, Aout, radialShell, hxy]
  have hbind_Aout : ∫⁻ x in Aout, κ x Ω ∂γ =
      ENNReal.ofReal η * ((γ.restrict Aout).map (radialShift (-R))) Ω +
        ENNReal.ofReal (1 - η) * (γ.restrict Aout) Ω := by
    let f₁ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal η * (radialShift (-R) ⁻¹' Ω).indicator 1 x
    let f₂ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - η) * κ₀ x Ω
    have hf₁_meas : Measurable f₁ :=
      (measurable_one.indicator ((measurable_radialShift (-R)) hΩ)).const_mul _
    have hcongr : ∫⁻ x in Aout, κ x Ω ∂γ = ∫⁻ x in Aout, (f₁ x + f₂ x) ∂γ := by
      refine setLIntegral_congr_fun hAout_meas fun x hx ↦ ?_
      have hxB₀ : x ∉ closedBall 0 (R / 2) := hAout_sub_B₀c hx
      have hx' : 9 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 * R / 8 := hx
      rw [refinedSphereAttackKernel_def, ite_eq_right hxB₀, ite_eq_left hx',
        add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hΩ]; rfl
    rw [hcongr, lintegral_add_left hf₁_meas f₂]; dsimp only [f₁, f₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator_one ((measurable_radialShift (-R)) hΩ),
      ← Measure.map_apply (measurable_radialShift (-R)) hΩ,
      ← Measure.bind_apply hΩ κ₀.aemeasurable, hAout_inv]
  have hbind_C : ∫⁻ x in Cset, κ x Ω ∂γ = (γ.restrict Cset) Ω := by
    have hcongr : ∫⁻ x in Cset, κ x Ω ∂γ = ∫⁻ x in Cset, κ₀ x Ω ∂γ := by
      refine setLIntegral_congr_fun hC_meas fun x hx ↦ ?_
      have hx1 : x ∉ closedBall 0 (R / 2) := hx.1
      have hx2 : ¬ (9 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 * R / 8) := hx.2
      rw [refinedSphereAttackKernel_def, ite_eq_right hx1, ite_eq_right hx2]
    rw [hcongr, ← Measure.bind_apply hΩ κ₀.aemeasurable, hC_inv]
  have hbind_split : (γ.bind κ) Ω =
      ∫⁻ x in B₀, κ x Ω ∂γ + (∫⁻ x in Aout, κ x Ω ∂γ + ∫⁻ x in Cset, κ x Ω ∂γ) := by
    rw [Measure.bind_apply hΩ κ.aemeasurable, ← lintegral_add_compl (fun x ↦ κ x Ω) hB₀_meas]
    congr 1
    have hB₀c_eq : B₀ᶜ = Aout ∪ Cset := (union_sdiff_cancel hAout_sub_B₀c).symm
    rw [hB₀c_eq, lintegral_union hC_meas disjoint_sdiff_self_right]
  have hout_dom := outward_shell_dominance hn hR hΩ
  have hin_dom := inward_shell_dominance hn hR hΩ
  have hAout_add_C : (γ.restrict Aout) Ω + (γ.restrict Cset) Ω = γ (Ω ∩ B₀ᶜ) := by
    rw [Measure.restrict_apply hΩ, Measure.restrict_apply hΩ]
    have hdisj : Disjoint (Ω ∩ Aout) (Ω ∩ Cset) :=
      disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
    rw [← measure_union hdisj (hΩ.inter hC_meas), ← inter_union_distrib_left,
      union_sdiff_cancel hAout_sub_B₀c]
  have h1_split : (γ.restrict Aout) Ω =
      ENNReal.ofReal η * (γ.restrict Aout) Ω + ENNReal.ofReal (1 - η) * (γ.restrict Aout) Ω := by
    rw [← add_mul, ← ENNReal.ofReal_add hη_pos.le (sub_nonneg.mpr hη_le)]; simp
  have hbind_enn : γ (Ω ∩ B₀ᶜ) + ENNReal.ofReal (η * cin) * γ (Ω ∩ Ain) ≤ (γ.bind κ) Ω := by
    have hin_mul : ENNReal.ofReal (η * cin) * γ (Ω ∩ Ain) ≤
        ENNReal.ofReal η * ((γ.restrict Aout).map (radialShift (-R))) Ω := by
      rw [ENNReal.ofReal_mul hη_pos.le, mul_assoc, ← Measure.restrict_apply hΩ]; gcongr
    calc γ (Ω ∩ B₀ᶜ) + ENNReal.ofReal (η * cin) * γ (Ω ∩ Ain)
      _ = ((γ.restrict Aout) Ω + (γ.restrict Cset) Ω) +
            ENNReal.ofReal (η * cin) * γ (Ω ∩ Ain) := by rw [hAout_add_C]
      _ = ENNReal.ofReal η * (γ.restrict Aout) Ω +
            (ENNReal.ofReal (η * cin) * γ (Ω ∩ Ain) +
              ENNReal.ofReal (1 - η) * (γ.restrict Aout) Ω + (γ.restrict Cset) Ω) := by
          conv_lhs => rw [h1_split]
          ac_rfl
      _ ≤ ((γ.restrict Ain).map (radialShift R)) Ω +
            (ENNReal.ofReal η * ((γ.restrict Aout).map (radialShift (-R))) Ω +
              ENNReal.ofReal (1 - η) * (γ.restrict Aout) Ω + (γ.restrict Cset) Ω) := by gcongr
      _ ≤ ∫⁻ x in B₀, κ x Ω ∂γ + (∫⁻ x in Aout, κ x Ω ∂γ + ∫⁻ x in Cset, κ x Ω ∂γ) := by
          rw [hbind_Aout, hbind_C, add_assoc (ENNReal.ofReal η * _)]; gcongr
      _ = (γ.bind κ) Ω := hbind_split.symm
  have hfnr_real :
      γ.real (Ω ∩ B₀ᶜ) + (η * cin) * γ.real (Ω ∩ Ain) ≤ falseNegativeRate γ κ Ω := by
    rw [falseNegativeRate_def, Measure.real]
    have hle := ENNReal.toReal_mono (measure_ne_top _ _) hbind_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  have hsplit_inter : ∀ {S₁ S₂ : Set E}, MeasurableSet S₁ → MeasurableSet S₂ →
      γ.real S₁ = γ.real (S₁ ∩ S₂) + γ.real (S₁ ∩ S₂ᶜ) := fun {S₁ S₂} h₁ h₂ ↦ by
    rw [← measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (h₁.inter h₂.compl) (measure_ne_top _ _) (measure_ne_top _ _),
      ← inter_union_distrib_left, union_compl_self, inter_univ]
  have hΩ_split := hsplit_inter hΩ hB₀_meas
  have hB₀_split := hsplit_inter hB₀_meas hΩ
  have hAin_split := hsplit_inter hAin_meas hΩ
  have hAin_compl_le : γ.real (Ain ∩ Ωᶜ) ≤ γ.real (B₀ ∩ Ωᶜ) :=
    measureReal_mono (inter_subset_inter_left Ωᶜ hAin_sub_B₀)
  have hAin_pos : 0 < γ.real Ain := measureReal_radialShell_pos hn (by positivity) (by linarith)
  have hc_min_pos : 0 < min 1 (η * cin) := lt_min one_pos (mul_pos hη_pos hcin_pos)
  have hgap : min 1 (η * cin) * γ.real Ain ≤
      γ.real (Ain ∩ Ωᶜ) + (η * cin) * γ.real (Ain ∩ Ω) := by
    have h1 : min 1 (η * cin) * γ.real (Ain ∩ Ωᶜ) ≤ 1 * γ.real (Ain ∩ Ωᶜ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg
    have h2 : min 1 (η * cin) * γ.real (Ain ∩ Ω) ≤ (η * cin) * γ.real (Ain ∩ Ω) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg
    rw [hAin_split]; linarith
  rw [falseAlarmRate_eq_one_sub hΩ, inter_comm Ω B₀] at *
  rw [inter_comm Ω Ain] at hfnr_real
  have hpos_gap : 0 < min 1 (η * cin) * γ.real Ain := mul_pos hc_min_pos hAin_pos
  linarith

/-- Adaptive sphere attack undetectability in dimensions `2 ≤ n`: for every radius `0 < R`, there
exists a Markov attack kernel `κ` taking steps on `Metric.sphere 0 R` almost surely such that for
every Borel acceptance region `Ω`,
`1 - γ(B_{R/2}) < falseNegativeRate γ κ Ω + falseAlarmRate γ Ω`. -/
theorem exists_sphere_attack_of_two_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      IsMarkovKernel κ ∧
      (∀ x, κ x {x' | x' - x ∈ Metric.sphere 0 R} = 1) ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
        1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) <
          falseNegativeRate (stdGaussian (EuclideanSpace ℝ (Fin n))) κ Ω +
            falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) Ω :=
  ⟨refinedSphereAttackKernel n hn R, inferInstance,
    refinedSphereAttackKernel_apply_sphere_eq_one hn hR,
    fun _ hΩ ↦ falseNegativeRate_add_falseAlarmRate_refinedSphereAttackKernel_gt hn hR hΩ⟩

/-- Strict Minkowski-sum Gaussian volume lower bound for spheres in dimensions `2 ≤ n`: for every
`0 < R` and every Borel set `Ω ⊆ EuclideanSpace ℝ (Fin n)`,
`1 - γ(B_{R/2}) < γ(Ωᶜ) + γ(Ω + S_R)`. -/
theorem add_measureReal_sphere_gt_of_two_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 (R / 2)) <
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real Ωᶜ +
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Ω + Metric.sphere 0 R) := by
  obtain ⟨κ, _, hκ_supp, hκ_gt⟩ := exists_sphere_attack_of_two_le hn hR
  have hfnr := falseNegativeRate_le_measureReal_sub
    (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    isClosed_sphere.measurableSet hΩ hκ_supp
  have hneg : -(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) = Metric.sphere 0 R := by
    ext θ; simp
  rw [← add_eq_sub_of_neg_eq_self Ω hneg] at hfnr
  have hgt := hκ_gt Ω hΩ
  rw [falseAlarmRate_def] at hgt
  linarith

end StrictSphereAttack

end Papers.arxiv_2408_06166

end
