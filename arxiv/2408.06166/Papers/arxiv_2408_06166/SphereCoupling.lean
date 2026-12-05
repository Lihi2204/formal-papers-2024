module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.Defs
public import Papers.arxiv_2408_06166.HouseholderFrame

/-!
# Stationary Sphere-Intersection Step Map and Markov Kernel

This module formalizes the geometric sphere-intersection step map `sphereStepMap` and the
stationary Markov kernel `sphereIntersectionKernel` in dimensions `2 ≤ n` from Section 2
(`\label{ell2}`) of Gleb Smirnov, *Detecting adversarial attacks on random samples*
(`arXiv:2408.06166v1`).

Given an observation `x ∈ EuclideanSpace ℝ (Fin n)` with `2 ≤ n` and a perturbation radius `0 ≤ R`:
* Whenever `R / 2 < ‖x‖`, `sphereStepMap hn R x` parameterizes the `(n - 2)`-dimensional
  intersection sphere `S_{‖x‖}(0) ∩ S_R(x)` by mapping the unit `(n - 2)`-sphere via the
  Householder reflection `householderEquiv hn (‖x‖⁻¹ • x)`.
* Whenever `‖x‖ ≤ R / 2`, `sphereStepMap hn R x` returns `x`.
* Pushing `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))` forward
  along `sphereStepMap hn R x` defines `sphereIntersectionKernel n hn R`, which preserves Euclidean
  norm pointwise, steps by exact Euclidean distance `R` outside `Metric.closedBall 0 (R / 2)`,
  and leaves `stdGaussian (EuclideanSpace ℝ (Fin n))` (as well as every radially invariant
  restriction of `stdGaussian`) stationary.

## Main declarations

* `Papers.«arxiv-2408.06166».sphereStepMap`: geometric sphere-intersection step map on
  `EuclideanSpace ℝ (Fin n)` for `2 ≤ n` (`sphereStepMap_def`, `sphereStepMap_of_le`,
  `measurable_sphereStepMap_uncurry`, `measurable_sphereStepMap`, `norm_sphereStepMap`,
  `norm_sphereStepMap_sub`).
* `Papers.«arxiv-2408.06166».sphereIntersectionKernel`: stationary sphere-intersection Markov
  kernel (`sphereIntersectionKernel_def`, `instIsMarkovKernelSphereIntersectionKernel`,
  `sphereIntersectionKernel_apply`, `sphereIntersectionKernel_of_le`,
  `sphereIntersectionKernel_apply_sphere_eq_one`).
* `Papers.«arxiv-2408.06166».invariant_sphereIntersectionKernel_stdGaussian` and
  `Papers.«arxiv-2408.06166».bind_restrict_radial_sphereIntersectionKernel`: stationarity of
  `stdGaussian (EuclideanSpace ℝ (Fin n))` and its radially invariant restrictions under
  `sphereIntersectionKernel n hn R`.

## Source correspondence

Corresponds to Section 2 (`\label{ell2}`, lines 357–361) of
`main.tex` (`arXiv:2408.06166v1`).
-/

public section

namespace Papers.arxiv_2408_06166

open MeasureTheory Metric Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace

section SphereIntersectionKernel

/-- Geometric sphere-intersection step map on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`): for
`R / 2 < ‖x‖` and `w` on the unit `(n - 2)`-sphere, maps `(x, w)` onto the `(n - 2)`-sphere
`S_{‖x‖}(0) ∩ S_R(x)`; for `‖x‖ ≤ R / 2`, returns `x`. -/
noncomputable def sphereStepMap {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    EuclideanSpace ℝ (Fin n) :=
  if R / 2 < ‖x‖ then
    householderEquiv hn (‖x‖⁻¹ • x)
      ((‖x‖ - R ^ 2 / (2 * ‖x‖)) • sphereBaseVec hn +
        (R * Real.sqrt (1 - R ^ 2 / (4 * ‖x‖ ^ 2))) • embedPerp hn w.1)
  else x

/-- Unfolding identity for `sphereStepMap`. -/
theorem sphereStepMap_def {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphereStepMap hn R x w =
      if R / 2 < ‖x‖ then
        householderEquiv hn (‖x‖⁻¹ • x)
          ((‖x‖ - R ^ 2 / (2 * ‖x‖)) • sphereBaseVec hn +
            (R * Real.sqrt (1 - R ^ 2 / (4 * ‖x‖ ^ 2))) • embedPerp hn w.1)
      else x := by rfl

@[simp, grind =]
theorem sphereStepMap_of_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R / 2)
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphereStepMap hn R x w = x := by
  rw [sphereStepMap_def, ite_eq_right (not_lt.mpr hx)]

/-- Joint Borel measurability of `(x, w) ↦ sphereStepMap hn R x w`. -/
theorem measurable_sphereStepMap_uncurry {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
        sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
      sphereStepMap hn R p.1 p.2) := by
  let PType := EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1
  simp_rw [sphereStepMap_def]
  have hnr : Measurable fun p : PType ↦ ‖p.1‖ := measurable_norm.comp measurable_fst
  have hcond : MeasurableSet {p : PType | R / 2 < ‖p.1‖} := measurableSet_lt measurable_const hnr
  have hu : Measurable fun p : PType ↦ ‖p.1‖⁻¹ • p.1 := measurable_realSMul hnr.inv measurable_fst
  have hs₁ : Measurable fun p : PType ↦ ‖p.1‖ - R ^ 2 / (2 * ‖p.1‖) :=
    measurable_vecSub hnr (measurable_const.div (hnr.const_mul 2))
  have hc₁ : Measurable fun p : PType ↦ (‖p.1‖ - R ^ 2 / (2 * ‖p.1‖)) • sphereBaseVec hn :=
    measurable_realSMul hs₁ measurable_const
  have hrad : Measurable fun p : PType ↦ 1 - R ^ 2 / (4 * ‖p.1‖ ^ 2) :=
    measurable_vecSub measurable_const (measurable_const.div ((hnr.pow_const 2).const_mul 4))
  have hs₂ : Measurable fun p : PType ↦ R * Real.sqrt (1 - R ^ 2 / (4 * ‖p.1‖ ^ 2)) :=
    (Real.continuous_sqrt.measurable.comp hrad).const_mul R
  have hc₂ : Measurable fun p : PType ↦
      (R * Real.sqrt (1 - R ^ 2 / (4 * ‖p.1‖ ^ 2))) • embedPerp hn p.2.1 :=
    measurable_realSMul hs₂
      (measurable_embedPerp_comp hn (measurable_subtype_coe.comp measurable_snd))
  exact Measurable.ite hcond
    (measurable_householderEquiv_comp hn hu (measurable_vecAdd hc₁ hc₂)) measurable_fst

/-- Borel measurability of `w ↦ sphereStepMap hn R x w` for each fixed `x`. -/
theorem measurable_sphereStepMap {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (sphereStepMap hn R x) := by
  have heq : sphereStepMap hn R x =
      fun w ↦ if R / 2 < ‖x‖ then
        householderEquiv hn (‖x‖⁻¹ • x)
          ((‖x‖ - R ^ 2 / (2 * ‖x‖)) • sphereBaseVec hn +
            (R * Real.sqrt (1 - R ^ 2 / (4 * ‖x‖ ^ 2))) • embedPerp hn w.1)
      else x := funext (sphereStepMap_def hn R x)
  rw [heq]
  by_cases hx : R / 2 < ‖x‖
  · simp_rw [ite_eq_left hx]
    exact (householderEquiv hn (‖x‖⁻¹ • x)).continuous.measurable.comp
      (measurable_vecAdd measurable_const
        (measurable_realSMul measurable_const
          (measurable_embedPerp_comp hn measurable_subtype_coe)))
  · simp_rw [ite_eq_right hx]
    exact measurable_const

private lemma sphereStepMap_eq_smul_capMap {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n))
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphereStepMap hn R x w =
      ‖x‖ • (capMap hn (capCos_sq_add_capSin_sq hR ‖x‖)
        (TauCeti.sphereDirection (sphereBasePoint hn) x, w) :
        EuclideanSpace ℝ (Fin n)) := by
  rw [sphereStepMap_def, capMap_coe, capVec_def, capCos_def, capSin_def]
  by_cases hx : R / 2 < ‖x‖
  · have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx,
      TauCeti.coe_sphereDirection_of_ne_zero _ hx_ne]
    unfold NormedSpace.normalize
    rw [← (householderEquiv hn (‖x‖⁻¹ • x)).map_smul, smul_add, smul_smul, smul_smul]
    congr 2
    · congr 1; field_simp
    · congr 1; field_simp
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, one_smul, zero_smul, add_zero,
      householderEquiv_sphereBaseVec hn
        (norm_eq_of_mem_sphere (TauCeti.sphereDirection (sphereBasePoint hn) x)),
      TauCeti.norm_smul_sphereDirection]

/-- For `0 ≤ R`, `sphereStepMap` preserves Euclidean norm everywhere. -/
@[simp, grind =]
theorem norm_sphereStepMap {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n))
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    ‖sphereStepMap hn R x w‖ = ‖x‖ := by
  rw [sphereStepMap_eq_smul_capMap hn hR, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (norm_nonneg x)]

/-- For `0 ≤ R` and `R / 2 < ‖x‖`, `sphereStepMap hn R x w` lies at Euclidean distance `R` from
`x`. -/
@[simp, grind =]
theorem norm_sphereStepMap_sub {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R / 2 < ‖x‖)
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    ‖sphereStepMap hn R x w - x‖ = R := by
  have hx_pos : 0 < ‖x‖ := by linarith
  have hu_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hx_eq : x = householderEquiv hn (‖x‖⁻¹ • x) (‖x‖ • sphereBaseVec hn) := by
    rw [map_smul, householderEquiv_sphereBaseVec hn hu_norm, smul_inv_smul₀ hx_pos.ne']
  have hsub_nonneg : 0 ≤ 1 - R ^ 2 / (4 * ‖x‖ ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  let y₀ : EuclideanSpace ℝ (Fin n) :=
    (‖x‖ - R ^ 2 / (2 * ‖x‖)) • sphereBaseVec hn +
      (R * Real.sqrt (1 - R ^ 2 / (4 * ‖x‖ ^ 2))) • embedPerp hn w.1
  have hdiff : householderEquiv hn (‖x‖⁻¹ • x) y₀ - x =
      householderEquiv hn (‖x‖⁻¹ • x) (y₀ - ‖x‖ • sphereBaseVec hn) := by
    rw [map_sub, ← hx_eq]
  rw [sphereStepMap_def, ite_eq_left hx, ← sq_eq_sq₀ (norm_nonneg _) hR]
  change ‖householderEquiv hn (‖x‖⁻¹ • x) y₀ - x‖ ^ 2 = R ^ 2
  rw [hdiff, LinearIsometryEquiv.norm_map]
  have hvec : y₀ - ‖x‖ • sphereBaseVec hn =
      (-(R ^ 2 / (2 * ‖x‖))) • sphereBaseVec hn +
        (R * Real.sqrt (1 - R ^ 2 / (4 * ‖x‖ ^ 2))) • embedPerp hn w.1 := by
    ext j
    simp only [y₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hvec, norm_smul_sphereBaseVec_add_embedPerp_sq, norm_eq_of_mem_sphere w, one_pow, mul_one,
    mul_pow, Real.sq_sqrt hsub_nonneg]
  field_simp
  ring

/-- Stationary sphere-intersection Markov kernel on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`): pushes
the uniform measure on the `(n - 2)`-sphere forward along `sphereStepMap hn R x`, sampling
uniformly on `S_{‖x‖}(0) ∩ S_R(x)` when `R / 2 < ‖x‖` and fixing `x` when `‖x‖ ≤ R / 2`. -/
noncomputable def sphereIntersectionKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n))
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))))).map
    (fun p ↦ sphereStepMap hn R p.1 p.2)

/-- Unfolding identity for `sphereIntersectionKernel`. -/
theorem sphereIntersectionKernel_def (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    sphereIntersectionKernel n hn R =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))))).map
        (fun p ↦ sphereStepMap hn R p.1 p.2) := by rfl

/-- For `2 ≤ n`, `sphereIntersectionKernel n hn R` is a Markov kernel. -/
instance instIsMarkovKernelSphereIntersectionKernel (n : ℕ) (hn : 2 ≤ n) (R : ℝ) :
    IsMarkovKernel (sphereIntersectionKernel n hn R) := by
  have := nontrivial_euclideanSpace_of_pos (m := n - 1) (by omega)
  rw [sphereIntersectionKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_sphereStepMap_uncurry hn R)

@[simp, grind =]
theorem sphereIntersectionKernel_apply (n : ℕ) (hn : 2 ≤ n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphereIntersectionKernel n hn R x =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))).map
        (sphereStepMap hn R x) := by
  ext s hs
  rw [sphereIntersectionKernel_def,
    Kernel.map_apply' _ (measurable_sphereStepMap_uncurry hn R) x hs,
    Kernel.id_prod_apply' _ x ((measurable_sphereStepMap_uncurry hn R) hs),
    Kernel.const_apply, Measure.map_apply (measurable_sphereStepMap hn R x) hs]
  rfl

/-- Inside `Metric.closedBall 0 (R / 2)`, `sphereIntersectionKernel` equals `Measure.dirac x`. -/
theorem sphereIntersectionKernel_of_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R / 2) :
    sphereIntersectionKernel n hn R x = Measure.dirac x := by
  have := nontrivial_euclideanSpace_of_pos (m := n - 1) (by omega)
  rw [sphereIntersectionKernel_apply]
  have hconst : sphereStepMap hn R x = fun _ ↦ x := funext (sphereStepMap_of_le hn hx)
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Outside `Metric.closedBall 0 (R / 2)` (for `0 ≤ R`), `sphereIntersectionKernel` concentrates on
points at distance `R` from `x`. -/
theorem sphereIntersectionKernel_apply_sphere_eq_one {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R / 2 < ‖x‖) :
    sphereIntersectionKernel n hn R x {y | y - x ∈ sphere 0 R} = 1 := by
  have := nontrivial_euclideanSpace_of_pos (m := n - 1) (by omega)
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | y - x ∈ sphere 0 R} :=
    (continuous_sub_right x).measurable isClosed_sphere.measurableSet
  rw [sphereIntersectionKernel_apply, Measure.map_apply (measurable_sphereStepMap hn R x) hS]
  have huniv : sphereStepMap hn R x ⁻¹' {y | y - x ∈ sphere 0 R} = univ := by
    ext w; simp [norm_sphereStepMap_sub hn hR hx w]
  rw [huniv, measure_univ]

private noncomputable def polarCapStep {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (m : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ :=
  (capMap hn (capCos_sq_add_capSin_sq hR m.1.2) (m.1.1, m.2), m.1.2)

private lemma measurable_polarCapStep {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (polarCapStep hn hR) := by
  let MType :=
    (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1
  have hr : Measurable fun m : MType ↦ m.1.2 := measurable_snd.comp measurable_fst
  refine Measurable.prodMk (measurable_toSphere ?_) hr
  have hcond : MeasurableSet {m : MType | R / 2 < m.1.2} := measurableSet_lt measurable_const hr
  have hc : Measurable fun m : MType ↦ capCos R m.1.2 := by
    simp_rw [capCos_def]
    exact Measurable.ite hcond
      (measurable_vecSub measurable_const (measurable_const.div ((hr.pow_const 2).const_mul 2)))
      measurable_const
  have hrad : Measurable fun m : MType ↦ 1 - R ^ 2 / (4 * m.1.2 ^ 2) :=
    measurable_vecSub measurable_const (measurable_const.div ((hr.pow_const 2).const_mul 4))
  have hs : Measurable fun m : MType ↦ capSin R m.1.2 := by
    simp_rw [capSin_def]
    exact Measurable.ite hcond
      (continuous_mul.measurable.comp
        ((measurable_const.div hr).prodMk (Real.continuous_sqrt.measurable.comp hrad)))
      measurable_const
  have hu : Measurable fun m : MType ↦ (m.1.1 : EuclideanSpace ℝ (Fin n)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have ht₁ : Measurable fun m : MType ↦ capCos R m.1.2 • sphereBaseVec hn :=
    measurable_realSMul hc measurable_const
  have ht₂ : Measurable fun m : MType ↦
      capSin R m.1.2 • embedPerp hn (m.2 : EuclideanSpace ℝ (Fin (n - 1))) :=
    measurable_realSMul hs
      (measurable_embedPerp_comp hn (measurable_subtype_coe.comp measurable_snd))
  simpa only [polarCapStep, capMap_coe, capVec_def] using
    measurable_householderEquiv_comp hn hu (measurable_vecAdd ht₁ ht₂)

/-- For `2 ≤ n` and `0 ≤ R`, `stdGaussian (EuclideanSpace ℝ (Fin n))` is invariant under
`sphereIntersectionKernel n hn R`. -/
theorem invariant_sphereIntersectionKernel_stdGaussian {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hR : 0 ≤ R) :
    (sphereIntersectionKernel n hn R).Invariant (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let γ := stdGaussian E
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let σ' := TauCeti.Probability.uniformSphereMeasure E'
  let χ := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1
  have hE : Nontrivial E := nontrivial_euclideanSpace_of_pos (by omega)
  have hE' : Nontrivial E' := nontrivial_euclideanSpace_of_pos (by omega)
  have hχ : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure
      (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  change γ.bind (sphereIntersectionKernel n hn R) = γ
  have hbind_prod : γ.bind (sphereIntersectionKernel n hn R) =
      (γ.prod σ').map (fun p : E × sphere (0 : E') 1 ↦ sphereStepMap hn R p.1 p.2) := by
    rw [sphereIntersectionKernel_def,
      ← Measure.map_comp γ _ (measurable_sphereStepMap_uncurry hn R),
      ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  let polar : E → sphere (0 : E) 1 × ℝ :=
    fun x ↦ (TauCeti.sphereDirection (sphereBasePoint hn) x, ‖x‖)
  have hpolar_meas : Measurable polar :=
    (TauCeti.measurable_sphereDirection _).prodMk measurable_norm
  have hpolar_law : γ.map polar = σ.prod χ :=
    TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (sphereBasePoint hn)
  have hΦ_meas : Measurable (polarCapStep hn hR) := measurable_polarCapStep hn hR
  have hΦ_map : ((σ.prod χ).prod σ').map (polarCapStep hn hR) = σ.prod χ := by
    ext B hB
    rw [Measure.map_apply hΦ_meas hB, ← lintegral_indicator_one (hΦ_meas hB),
      lintegral_prod _ (measurable_one.indicator (hΦ_meas hB)).aemeasurable]
    have hswap1 :
        (∫⁻ p : sphere (0 : E) 1 × ℝ, ∫⁻ w : sphere (0 : E') 1,
            (polarCapStep hn hR ⁻¹' B).indicator 1 (p, w) ∂σ' ∂σ.prod χ) =
          ∫⁻ r : ℝ, ∫⁻ u : sphere (0 : E) 1, ∫⁻ w : sphere (0 : E') 1,
            B.indicator 1 (capMap hn (capCos_sq_add_capSin_sq hR r) (u, w), r) ∂σ' ∂σ ∂χ := by
      have hg_meas : Measurable fun p : sphere (0 : E) 1 × ℝ ↦
          ∫⁻ w : sphere (0 : E') 1, (polarCapStep hn hR ⁻¹' B).indicator 1 (p, w) ∂σ' :=
        (measurable_one.indicator (hΦ_meas hB)).lintegral_prod_right'
      rw [lintegral_prod_symm _ hg_meas.aemeasurable]
      rfl
    rw [hswap1]
    have hinner : ∀ r : ℝ,
        (∫⁻ u : sphere (0 : E) 1, ∫⁻ w : sphere (0 : E') 1,
            B.indicator 1 (capMap hn (capCos_sq_add_capSin_sq hR r) (u, w), r) ∂σ' ∂σ) =
          ∫⁻ z : sphere (0 : E) 1, B.indicator 1 (z, r) ∂σ := fun r ↦ by
      let fr : sphere (0 : E) 1 → ℝ≥0∞ := fun z ↦ B.indicator 1 (z, r)
      have hfr : Measurable fr :=
        (measurable_one.indicator hB).comp (measurable_id.prodMk measurable_const)
      calc
        (∫⁻ u : sphere (0 : E) 1, ∫⁻ w : sphere (0 : E') 1,
            fr (capMap hn (capCos_sq_add_capSin_sq hR r) (u, w)) ∂σ' ∂σ) =
            ∫⁻ q : sphere (0 : E) 1 × sphere (0 : E') 1,
              fr (capMap hn (capCos_sq_add_capSin_sq hR r) q) ∂σ.prod σ' := by
          rw [← lintegral_prod (fun q ↦ fr (capMap hn (capCos_sq_add_capSin_sq hR r) q))
            (hfr.comp (measurable_capMap hn _)).aemeasurable]
        _ = ∫⁻ z : sphere (0 : E) 1, fr z ∂(σ.prod σ').map
              (capMap hn (capCos_sq_add_capSin_sq hR r)) := by
          rw [lintegral_map hfr (measurable_capMap hn _)]
        _ = ∫⁻ z : sphere (0 : E) 1, fr z ∂σ := by
          rw [map_capMap_prod_uniformSphereMeasure]
    simp_rw [hinner]
    rw [← lintegral_prod_symm _ (measurable_one.indicator hB).aemeasurable,
      lintegral_indicator_one hB]
  let unpolar : sphere (0 : E) 1 × ℝ → E := fun q ↦ q.2 • (q.1 : E)
  have hunpolar_meas : Measurable unpolar :=
    measurable_realSMul measurable_snd (measurable_subtype_coe.comp measurable_fst)
  have hfactor : (fun p : E × sphere (0 : E') 1 ↦ sphereStepMap hn R p.1 p.2) =
      unpolar ∘ polarCapStep hn hR ∘ Prod.map polar id :=
    funext fun p ↦ sphereStepMap_eq_smul_capMap hn hR p.1 p.2
  rw [hbind_prod, hfactor,
    ← Measure.map_map hunpolar_meas (hΦ_meas.comp (hpolar_meas.prodMap measurable_id)),
    ← Measure.map_map hΦ_meas (hpolar_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hpolar_meas measurable_id, hpolar_law, Measure.map_id,
    hΦ_map, ← hpolar_law, Measure.map_map hunpolar_meas hpolar_meas]
  have hid : unpolar ∘ polar = id := funext fun y ↦ TauCeti.norm_smul_sphereDirection _ y
  rw [hid, Measure.map_id]

/-- Restricting `stdGaussian` to any measurable radially invariant set `A` leaves it stationary
under `sphereIntersectionKernel` (for `2 ≤ n` and `0 ≤ R`). -/
theorem bind_restrict_radial_sphereIntersectionKernel {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA_rad : ∀ x y : EuclideanSpace ℝ (Fin n), ‖y‖ = ‖x‖ → (y ∈ A ↔ x ∈ A)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A).bind
      (sphereIntersectionKernel n hn R) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let κ₀ := sphereIntersectionKernel n hn R
  have hinv : γ.bind κ₀ = γ := invariant_sphereIntersectionKernel_stdGaussian hn hR
  ext B hB
  rw [Measure.bind_apply hB κ₀.aemeasurable, Measure.restrict_apply hB]
  have honA : ∀ x ∈ A, κ₀ x B = κ₀ x (B ∩ A) := fun x hx ↦ by
    rw [sphereIntersectionKernel_apply,
      Measure.map_apply (measurable_sphereStepMap hn R x) hB,
      Measure.map_apply (measurable_sphereStepMap hn R x) (hB.inter hA)]
    congr 1
    ext w
    simp only [mem_preimage, mem_inter_iff]
    exact ⟨fun hwB ↦ ⟨hwB, (hA_rad x (sphereStepMap hn R x w)
      (norm_sphereStepMap hn hR x w)).2 hx⟩, fun hw ↦ hw.1⟩
  have hoffA : ∀ x ∉ A, κ₀ x (B ∩ A) = 0 := fun x hx ↦ by
    rw [sphereIntersectionKernel_apply,
      Measure.map_apply (measurable_sphereStepMap hn R x) (hB.inter hA)]
    have hempty : sphereStepMap hn R x ⁻¹' (B ∩ A) = ∅ := by
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun _ hwA ↦ hx ((hA_rad x (sphereStepMap hn R x w)
        (norm_sphereStepMap hn hR x w)).1 hwA)
    rw [hempty, measure_empty]
  calc ∫⁻ x, κ₀ x B ∂γ.restrict A
    _ = ∫⁻ x in A, κ₀ x (B ∩ A) ∂γ := setLIntegral_congr_fun hA fun x hx ↦ honA x hx
    _ = ∫⁻ x, A.indicator (fun x ↦ κ₀ x (B ∩ A)) x ∂γ := (lintegral_indicator hA _).symm
    _ = ∫⁻ x, κ₀ x (B ∩ A) ∂γ :=
        lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, hoffA x]
    _ = (γ.bind κ₀) (B ∩ A) := (Measure.bind_apply (hB.inter hA) κ₀.aemeasurable).symm
    _ = γ (B ∩ A) := by rw [hinv]

end SphereIntersectionKernel

end Papers.arxiv_2408_06166

end
