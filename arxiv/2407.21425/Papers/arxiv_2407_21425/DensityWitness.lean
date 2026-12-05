module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_21425.DensityReducibility

/-!
# Three-Dimensional Jump-Density Non-Vacuity Witness (Theorem 3.7)

Constructs an explicit non-degenerate three-dimensional (`d = 3`) `(3/2)`-stable jump density
`g(x) = ‖x‖^{-9/2}` supported on the positive octant `[0, ∞)^3 \ {0}` with regular-closed
directional support `𝒢 = 𝕊^2_+` and volatility curve `G(x) = (max 0 x)^{2/3} e₀`, verifying in
`witnessThree_satisfies_density_reducibility` and `witnessThree_reducibility_applies` that every
hypothesis of the repaired Theorem 3.7 (`reducibility_of_jump_density`) holds jointly in `d = 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

section DensityNonVacuityWitnessThree

private lemma lintegral_Ioo_rpow_eq_top_three {p : ℝ} (hp : p ≤ -1) :
    ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ p) = ⊤ := by
  by_contra hne
  have hae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun v ↦ v ^ p :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ Real.rpow_nonneg hv.1.le _
  have hint : IntegrableOn (fun v : ℝ ↦ v ^ p) (Set.Ioo (0 : ℝ) 1) :=
    ⟨(by fun_prop : Measurable fun v : ℝ ↦ v ^ p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hae).mpr (lt_top_iff_ne_top.mpr hne)⟩
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint
  linarith

/-- First standard unit vector `e₀` on `𝕊^2 ⊂ ℝ^3`. -/
def unitSphereThreeE0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩

/-- Closed positive octant `𝕊^2_+ = {ξ ∈ 𝕊^2 : ∀ i, 0 ≤ ξ_i}` on the unit sphere in `ℝ^3`. -/
def posSphereOctantThree : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {ξ | ∀ i : Fin 3, 0 ≤ (ξ : EuclideanSpace ℝ (Fin 3)) i}

/-- Positive-octant `(3/2)`-stable jump density `g(x) = ‖x‖^{-9/2}` on `[0, ∞)^3 \ {0}` in `ℝ^3`. -/
def witnessDensityThree (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ({y : EuclideanSpace ℝ (Fin 3) | y ≠ 0 ∧ ∀ i : Fin 3, 0 ≤ y i}).indicator
    (fun y ↦ ‖y‖ ^ (-(9 / 2 : ℝ))) x

/-- Volatility curve `G(x) = (max 0 x) ^ (2 / 3) • e₀` in `ℝ^3`. -/
def witnessVolatilityThree (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (max 0 x) ^ ((2 : ℝ) / 3) • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))

/-- Projected radial `(3/2)`-stable Lévy measure `μ₃ = (ν_{e₀})|_{(0, ∞)}` for the 3D jump-density
witness. -/
def witnessRadialDensityMeasureThree : Measure ℝ :=
  (projectedJumpMeasure
    (volume.withDensity fun x ↦ ENNReal.ofReal (witnessDensityThree x))
    (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))).restrict (Set.Ioi 0)

private lemma unitSphereThreeE0_mem_octant : unitSphereThreeE0 ∈ posSphereOctantThree := by
  intro i; fin_cases i <;> simp [unitSphereThreeE0]

private lemma witnessDensityThree_measurable : Measurable witnessDensityThree := by
  refine (measurable_norm.pow_const _).indicator ?_
  have heq : {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0 ∧ ∀ i : Fin 3, 0 ≤ x i} =
      ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) ∩
        ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x i} := by
    ext x; simp
  rw [heq]
  exact (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl.inter
    (MeasurableSet.iInter fun i : Fin 3 ↦ measurableSet_le (by fun_prop) (by fun_prop))

private lemma witnessDensityThree_nonneg (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ witnessDensityThree x := by
  dsimp [witnessDensityThree]
  by_cases hx : x ≠ 0 ∧ ∀ i : Fin 3, 0 ≤ x i
  · rw [Set.indicator_of_mem hx]; exact Real.rpow_nonneg (norm_nonneg x) _
  · rw [Set.indicator_of_notMem hx]

private lemma witnessDensityThree_smul_pos {r : ℝ} (hr : 0 < r)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) =
      posSphereOctantThree.indicator (fun _ ↦ r ^ (-(9 / 2 : ℝ))) ξ := by
  have hne : r • (ξ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [smul_ne_zero_iff]
    refine ⟨hr.ne', norm_ne_zero_iff.mp ?_⟩
    rw [mem_sphere_zero_iff_norm.mp ξ.2]; exact one_ne_zero
  have hnn_iff : (∀ i : Fin 3, 0 ≤ (r • (ξ : EuclideanSpace ℝ (Fin 3))) i) ↔
      ξ ∈ posSphereOctantThree := by
    dsimp [posSphereOctantThree]
    refine forall_congr' fun i ↦ ?_
    change 0 ≤ r * (ξ : EuclideanSpace ℝ (Fin 3)) i ↔ 0 ≤ (ξ : EuclideanSpace ℝ (Fin 3)) i
    exact mul_nonneg_iff_of_pos_left hr
  have hnorm : ‖r • (ξ : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  dsimp [witnessDensityThree]
  by_cases hξ : ξ ∈ posSphereOctantThree
  · have hcond : r • (ξ : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
        ∀ i : Fin 3, 0 ≤ (r • (ξ : EuclideanSpace ℝ (Fin 3))) i := ⟨hne, hnn_iff.mpr hξ⟩
    rw [Set.indicator_of_mem hcond, Set.indicator_of_mem hξ, hnorm]
  · have hcond : ¬ (r • (ξ : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
        ∀ i : Fin 3, 0 ≤ (r • (ξ : EuclideanSpace ℝ (Fin 3))) i) :=
      fun h ↦ hξ (hnn_iff.mp h.2)
    rw [Set.indicator_of_notMem hcond, Set.indicator_of_notMem hξ]

private lemma witnessDensityThree_smul_nonpos {r : ℝ} (hr : r ≤ 0)
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hξ : ξ ∈ posSphereOctantThree) :
    witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) = 0 := by
  dsimp [witnessDensityThree]
  rcases hr.eq_or_lt with rfl | hr_neg
  · simp
  · refine Set.indicator_of_notMem ?_ _
    rintro ⟨_, h_all⟩
    have hzero : (ξ : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; simp only [PiLp.zero_apply]
      have hi := h_all i; simp only [PiLp.smul_apply, smul_eq_mul] at hi
      rcases (hξ i).eq_or_lt with heq | hpos
      · exact heq.symm
      · linarith [mul_neg_of_neg_of_pos hr_neg hpos]
    have h1 := mem_sphere_zero_iff_norm.mp ξ.2
    simp [hzero] at h1

private lemma surfaceDirectionSet_witnessDensityThree :
    surfaceDirectionSet witnessDensityThree = posSphereOctantThree := by
  ext ξ; simp only [surfaceDirectionSet_def, Set.mem_ofPred_eq]
  by_cases hξ : ξ ∈ posSphereOctantThree
  · simp only [hξ, iff_true]
    intro h0
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ 2) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(5 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_mem hξ]
      congr 1
      calc r ^ (-(9 / 2 : ℝ)) * r ^ 2 = r ^ (-(9 / 2 : ℝ)) * r ^ (2 : ℝ) := by norm_cast
        _ = r ^ (-(9 / 2 : ℝ) + 2) := (Real.rpow_add hr _ _).symm
        _ = r ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
    rw [hcongr] at h0
    have htop : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-(5 / 2 : ℝ))) ≤
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(5 / 2 : ℝ))) :=
      lintegral_mono_set Set.Ioo_subset_Ioi_self
    rw [lintegral_Ioo_rpow_eq_top_three (by norm_num), h0] at htop
    exact absurd htop (by simp)
  · simp only [hξ, iff_false, not_not]
    refine (setLIntegral_eq_zero_iff measurableSet_Ioi
      (((witnessDensityThree_measurable.comp (measurable_id.smul measurable_const)).mul
        (measurable_id.pow_const 2)).ennreal_ofReal)).mpr ?_
    filter_upwards [] with r (hr : 0 < r)
    change ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ 2) = 0
    rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_notMem hξ, zero_mul,
      ENNReal.ofReal_zero]

private lemma envelopes_witnessDensityThree_eq :
    lowerDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree) =
      (fun r : ℝ ↦ if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0) ∧
    upperDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree) =
      (fun r : ℝ ↦ if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0) := by
  have himg (r : ℝ) :
      ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3)))) '' posSphereOctantThree) =
      {if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      by_cases hr : 0 < r
      · rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_mem hξ]; simp [hr]
      · rw [witnessDensityThree_smul_nonpos (not_lt.mp hr) hξ]; simp [hr]
    · rintro rfl
      refine ⟨unitSphereThreeE0, unitSphereThreeE0_mem_octant, ?_⟩
      by_cases hr : 0 < r
      · rw [witnessDensityThree_smul_pos hr unitSphereThreeE0,
          Set.indicator_of_mem unitSphereThreeE0_mem_octant]
        simp [hr]
      · rw [witnessDensityThree_smul_nonpos (not_lt.mp hr) unitSphereThreeE0_mem_octant]
        simp [hr]
  refine ⟨?_, ?_⟩ <;> ext r <;>
    simp [lowerDirectionalEnvelope_def, upperDirectionalEnvelope_def,
      surfaceDirectionSet_witnessDensityThree, himg r]

private lemma witnessDensityThree_upper_integrableOn :
    IntegrableOn
      (fun r : ℝ ↦ min (r ^ 3) (r ^ 4) * (if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0))
      (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext v; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hv ↦ (lt_or_ge v 1).imp (fun h ↦ ⟨hv, h⟩) id,
      fun h ↦ h.elim And.left (fun hv1 ↦ zero_lt_one.trans_le hv1)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    refine hpow.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
    have hmin : min (v ^ 3) (v ^ 4) = v ^ 4 :=
      min_eq_right (pow_le_pow_of_le_one hv.1.le hv.2.le (by omega))
    simp only [hmin, hv.1, ↓reduceIte]
    calc v ^ (-(1 / 2 : ℝ)) = v ^ ((4 : ℝ) + -(9 / 2 : ℝ)) := by congr 1; norm_num
      _ = v ^ (4 : ℝ) * v ^ (-(9 / 2 : ℝ)) := Real.rpow_add hv.1 _ _
      _ = v ^ 4 * v ^ (-(9 / 2 : ℝ)) := by norm_cast
  · have hpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num))
    refine hpow.congr_fun (fun v (hv : 1 ≤ v) ↦ ?_) measurableSet_Ici
    have hv_pos : 0 < v := zero_lt_one.trans_le hv
    have hmin : min (v ^ 3) (v ^ 4) = v ^ 3 :=
      min_eq_left (pow_le_pow_right₀ hv (by omega))
    simp only [hmin, hv_pos, ↓reduceIte]
    calc v ^ (-(3 / 2 : ℝ)) = v ^ ((3 : ℝ) + -(9 / 2 : ℝ)) := by congr 1; norm_num
      _ = v ^ (3 : ℝ) * v ^ (-(9 / 2 : ℝ)) := Real.rpow_add hv_pos _ _
      _ = v ^ 3 * v ^ (-(9 / 2 : ℝ)) := by norm_cast

private lemma witnessDensityThree_isLevyMartingale :
    IsLevyMartingaleMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (witnessDensityThree x)) := by
  classical
  have hd : 2 ≤ 3 := by omega
  refine ⟨withDensity_absolutelyContinuous _ _ (measure_singleton 0), ?_⟩
  refine ⟨(by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hdis := lintegral_withDensity_sphericalSurfaceMeasure hd witnessDensityThree_measurable
    witnessDensityThree_nonneg MeasurableSet.univ (fun _ _ ↦ trivial)
    (h := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖min (‖y‖ ^ 2) ‖y‖‖ₑ) (by fun_prop)
  rw [Measure.restrict_univ] at hdis
  rw [hdis]
  let C_top : ℝ≥0∞ := ∫⁻ r in Set.Ioi (0 : ℝ),
    ‖min (r ^ 3) (r ^ 4) * (if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0)‖ₑ
  have hC_lt : C_top < ⊤ := witnessDensityThree_upper_integrableOn.hasFiniteIntegral
  refine lt_of_le_of_lt
    (lintegral_mono fun ξ ↦ ?_)
    (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hC_lt (measure_lt_top _ _))
  rw [surfaceRadialMeasure_def, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict_of_subset Subset.rfl,
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun r ↦
        ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1)))
      (g := fun r ↦
        ‖min (‖r • (ξ : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
          ‖r • (ξ : EuclideanSpace ℝ (Fin 3))‖‖ₑ)
      ((witnessDensityThree_measurable.comp (measurable_id.smul measurable_const)).mul
        (measurable_id.pow_const 2)).ennreal_ofReal
      (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, hr, ↓reduceIte]
  have hnorm_r : ‖r • (ξ : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  rw [hnorm_r, abs_of_nonneg (le_min (sq_nonneg r) hr.le),
    abs_of_nonneg (mul_nonneg (le_min (pow_nonneg hr.le 3) (pow_nonneg hr.le 4))
      (Real.rpow_nonneg hr.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (witnessDensityThree_nonneg _) (sq_nonneg r))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg_le : witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) ≤ r ^ (-(9 / 2 : ℝ)) := by
    rw [witnessDensityThree_smul_pos hr ξ]
    by_cases hξ : ξ ∈ posSphereOctantThree
    · rw [Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ]; exact Real.rpow_nonneg hr.le _
  have hmin_pow : min (r ^ 2) r * r ^ 2 = min (r ^ 3) (r ^ 4) := by
    rcases le_total r 1 with hr1 | hr1
    · rw [min_eq_left (by nlinarith), min_eq_right (pow_le_pow_of_le_one hr.le hr1 (by omega))]
      ring
    · rw [min_eq_right (by nlinarith), min_eq_left (pow_le_pow_right₀ hr1 (by omega))]
      ring
  calc witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1) * min (r ^ 2) r
      = (min (r ^ 2) r * r ^ 2) * witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) := by
        ring
    _ ≤ min (r ^ 3) (r ^ 4) * r ^ (-(9 / 2 : ℝ)) := by
        rw [hmin_pow]
        exact mul_le_mul_of_nonneg_left hg_le (le_min (pow_nonneg hr.le 3) (pow_nonneg hr.le 4))

private lemma witnessDensityThree_proj_scale (x : ℝ) (hx : 0 < x) :
    (projectedJumpMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (witnessDensityThree y))
      (witnessVolatilityThree x)).restrict (Set.Ioi 0) =
    ENNReal.ofReal x • witnessRadialDensityMeasureThree := by
  classical
  have hd : 2 ≤ 3 := by omega
  let ν₃ := volume.withDensity fun y ↦ ENNReal.ofReal (witnessDensityThree y)
  let s : ℝ := x ^ ((2 : ℝ) / 3)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hx _
  have hGx : witnessVolatilityThree x = s • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)) := by
    simp [witnessVolatilityThree, max_eq_right hx.le, s]
  ext A hA
  let B : Set ℝ := A ∩ Set.Ioi 0
  have hB : MeasurableSet B := hA.inter measurableSet_Ioi
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, witnessRadialDensityMeasureThree,
    Measure.restrict_apply hA, hGx, projectedJumpMeasure_def, projectedJumpMeasure_def,
    Measure.map_apply (by fun_prop) hB, Measure.map_apply (by fun_prop) hB]
  have hind_eq (w : EuclideanSpace ℝ (Fin 3)) :
      ν₃ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) ⁻¹' B) =
      ∫⁻ ξ, (∫⁻ r in Set.Ioi (0 : ℝ),
        (((fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) ⁻¹' B).indicator 1
          (r • (ξ : EuclideanSpace ℝ (Fin 3)))) ∂surfaceRadialMeasure witnessDensityThree ξ)
        ∂sphericalSurfaceMeasure 3 hd := by
    have hpre : MeasurableSet ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) ⁻¹' B) :=
      hB.preimage (by fun_prop)
    have hdis := lintegral_withDensity_sphericalSurfaceMeasure hd witnessDensityThree_measurable
      witnessDensityThree_nonneg MeasurableSet.univ (fun _ _ ↦ trivial)
      (h := ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) ⁻¹' B).indicator 1)
      (measurable_const.indicator hpre)
    rw [Measure.restrict_univ, lintegral_indicator hpre] at hdis
    simpa [ν₃] using hdis
  rw [hind_eq (s • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))),
    hind_eq (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))]
  have hinner_meas : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (((fun y : EuclideanSpace ℝ (Fin 3) ↦
          ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator 1
          (r • (ξ : EuclideanSpace ℝ (Fin 3)))) ∂surfaceRadialMeasure witnessDensityThree ξ :=
    measurable_lintegral_surfaceRadialMeasure witnessDensityThree_measurable
      (measurable_const.indicator (hB.preimage (by fun_prop)))
  rw [← lintegral_const_mul _ hinner_meas]
  refine lintegral_congr fun ξ ↦ ?_
  rw [setLIntegral_surfaceRadialMeasure_Ioi witnessDensityThree_measurable,
    setLIntegral_surfaceRadialMeasure_Ioi witnessDensityThree_measurable]
  by_cases hξ : ξ ∈ posSphereOctantThree
  · let α_ξ : ℝ := ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)),
      (ξ : EuclideanSpace ℝ (Fin 3))⟫
    have hrew (c_scale : ℝ) (hc_pos : 0 < c_scale) :
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1)) *
            ((fun y : EuclideanSpace ℝ (Fin 3) ↦
              ⟪c_scale • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator 1
              (r • (ξ : EuclideanSpace ℝ (Fin 3))) =
        ∫⁻ r : ℝ, ((fun r : ℝ ↦ c_scale * r) ⁻¹'
          ((fun u : ℝ ↦ u * α_ξ) ⁻¹' B ∩ Set.Ioi 0)).indicator
            (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(5 / 2 : ℝ)))) r := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r
      · have hcr : 0 < c_scale * r := mul_pos hc_pos hr
        have hmem_eq :
            (r • (ξ : EuclideanSpace ℝ (Fin 3)) ∈
              (fun y : EuclideanSpace ℝ (Fin 3) ↦
                ⟪c_scale • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B) ↔
            r ∈ (fun r : ℝ ↦ c_scale * r) ⁻¹' ((fun u : ℝ ↦ u * α_ξ) ⁻¹' B ∩ Set.Ioi 0) := by
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, hcr, and_true,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [mul_assoc]
        have hpow : witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1) =
            r ^ (-(5 / 2 : ℝ)) := by
          rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_mem hξ]
          calc r ^ (-(9 / 2 : ℝ)) * r ^ 2 = r ^ (-(9 / 2 : ℝ)) * r ^ (2 : ℝ) := by norm_cast
            _ = r ^ (-(9 / 2 : ℝ) + 2) := (Real.rpow_add hr _ _).symm
            _ = r ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
        rw [Set.indicator_of_mem hr, hpow]
        by_cases hm : r • (ξ : EuclideanSpace ℝ (Fin 3)) ∈
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              ⟪c_scale • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_eq.mp hm), Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem_eq.mpr hm), mul_zero]
      · have hnot : ¬ (r ∈ (fun r : ℝ ↦ c_scale * r) ⁻¹'
            ((fun u : ℝ ↦ u * α_ξ) ⁻¹' B ∩ Set.Ioi 0)) := by
          rintro ⟨_, hpos⟩
          exact hr ((mul_pos_iff_of_pos_left hc_pos).mp hpos)
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hnot]
    have h1 := hrew s hs_pos
    have h2 := hrew 1 zero_lt_one
    simp only [one_smul, one_mul] at h2
    rw [h1, h2]
    let D : Set ℝ := (fun u : ℝ ↦ u * α_ξ) ⁻¹' B ∩ Set.Ioi 0
    have hD : MeasurableSet D := (hB.preimage (measurable_id.mul_const α_ξ)).inter measurableSet_Ioi
    let G_fn : ℝ → ℝ≥0∞ := ((fun r : ℝ ↦ s * r) ⁻¹' D).indicator
      fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(5 / 2 : ℝ)))
    have hG_meas : Measurable G_fn :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
        (hD.preimage (measurable_const_mul s))
    have hmap_vol : volume.map (fun r : ℝ ↦ s⁻¹ * r) = ENNReal.ofReal s • volume := by
      rw [Real.map_volume_mul_left (inv_ne_zero hs_pos.ne'), inv_inv, abs_of_pos hs_pos]
    have hinv_eq : ∫⁻ r : ℝ, G_fn r = ENNReal.ofReal s⁻¹ * ∫⁻ u : ℝ, G_fn (s⁻¹ * u) := by
      rw [← lintegral_map hG_meas (measurable_const_mul s⁻¹), hmap_vol, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le),
        inv_mul_cancel₀ hs_pos.ne', ENNReal.ofReal_one, one_mul]
    change ∫⁻ r : ℝ, G_fn r = ENNReal.ofReal x *
      ∫⁻ u : ℝ, D.indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(5 / 2 : ℝ)))) u
    have hG_comp : Measurable fun u : ℝ ↦ G_fn (s⁻¹ * u) :=
      hG_meas.comp (measurable_const_mul s⁻¹)
    have hD_ind_meas : Measurable
        (D.indicator fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(5 / 2 : ℝ)))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hD
    rw [hinv_eq, ← lintegral_const_mul _ hG_comp, ← lintegral_const_mul _ hD_ind_meas]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [G_fn]
    have hmem_iff : s⁻¹ * u ∈ (fun r : ℝ ↦ s * r) ⁻¹' D ↔ u ∈ D := by
      simp only [Set.mem_preimage, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    by_cases hu : u ∈ D
    · have hu_pos : 0 < u := hu.2
      rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le), ← ENNReal.ofReal_mul hx.le]
      congr 1
      rw [Real.mul_rpow (inv_nonneg.mpr hs_pos.le) hu_pos.le, Real.inv_rpow hs_pos.le,
        ← Real.rpow_neg hs_pos.le, neg_neg]
      have hspow : s⁻¹ * s ^ (5 / 2 : ℝ) = x := by
        calc s⁻¹ * s ^ (5 / 2 : ℝ)
            = s ^ (-1 : ℝ) * s ^ (5 / 2 : ℝ) := by rw [Real.rpow_neg_one]
          _ = s ^ ((-1 : ℝ) + (5 / 2 : ℝ)) := (Real.rpow_add hs_pos _ _).symm
          _ = (x ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by dsimp [s]; congr 1; norm_num
          _ = x ^ (((2 : ℝ) / 3) * ((3 : ℝ) / 2)) := (Real.rpow_mul hx.le _ _).symm
          _ = x := by norm_num
      calc s⁻¹ * (s ^ (5 / 2 : ℝ) * u ^ (-(5 / 2 : ℝ)))
          = (s⁻¹ * s ^ (5 / 2 : ℝ)) * u ^ (-(5 / 2 : ℝ)) := by ring
        _ = x * u ^ (-(5 / 2 : ℝ)) := by rw [hspow]
    · rw [Set.indicator_of_notMem (fun hm ↦ hu (hmem_iff.mp hm)),
        Set.indicator_of_notMem hu, mul_zero, mul_zero]
  · have hz1 : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1)) *
          ((fun y : EuclideanSpace ℝ (Fin 3) ↦
            ⟪s • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator 1
            (r • (ξ : EuclideanSpace ℝ (Fin 3))) = 0 := by
      have hind1_m : Measurable fun r : ℝ ↦
          ((fun y : EuclideanSpace ℝ (Fin 3) ↦
            ⟪s • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator
            (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (r • (ξ : EuclideanSpace ℝ (Fin 3))) :=
        (measurable_const.indicator (hB.preimage (by fun_prop))).comp
          (measurable_id.smul measurable_const)
      refine (setLIntegral_eq_zero_iff measurableSet_Ioi
        ((((witnessDensityThree_measurable.comp (measurable_id.smul measurable_const)).mul
          (measurable_id.pow_const 2)).ennreal_ofReal).mul hind1_m)).mpr ?_
      filter_upwards [] with r (hr : 0 < r)
      change ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ 2) *
        ((fun y : EuclideanSpace ℝ (Fin 3) ↦
          ⟪s • (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator
          (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (r • (ξ : EuclideanSpace ℝ (Fin 3))) = 0
      rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_notMem hξ, zero_mul,
        ENNReal.ofReal_zero, zero_mul]
    have hz2 : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ (3 - 1)) *
          ((fun y : EuclideanSpace ℝ (Fin 3) ↦
            ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator 1
            (r • (ξ : EuclideanSpace ℝ (Fin 3))) = 0 := by
      have hind2_m : Measurable fun r : ℝ ↦
          ((fun y : EuclideanSpace ℝ (Fin 3) ↦
            ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator
            (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (r • (ξ : EuclideanSpace ℝ (Fin 3))) :=
        (measurable_const.indicator (hB.preimage (by fun_prop))).comp
          (measurable_id.smul measurable_const)
      refine (setLIntegral_eq_zero_iff measurableSet_Ioi
        ((((witnessDensityThree_measurable.comp (measurable_id.smul measurable_const)).mul
          (measurable_id.pow_const 2)).ennreal_ofReal).mul hind2_m)).mpr ?_
      filter_upwards [] with r (hr : 0 < r)
      change ENNReal.ofReal (witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3))) * r ^ 2) *
        ((fun y : EuclideanSpace ℝ (Fin 3) ↦
          ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' B).indicator
          (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (r • (ξ : EuclideanSpace ℝ (Fin 3))) = 0
      rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_notMem hξ, zero_mul,
        ENNReal.ofReal_zero, zero_mul]
    rw [hz1, hz2, mul_zero]

/-- **Joint 3D Jump-Density Non-Vacuity Theorem**: the three-dimensional `(3/2)`-stable positive
octant jump-density model `(d = 3, Q = 0, g = witnessDensityThree, F(x) = -x + 1,
G = witnessVolatilityThree, a = -1, b = 1, c = 0, μ = witnessRadialDensityMeasureThree)` satisfies
**every** hypothesis of the repaired Theorem 3.7 (`reducibility_of_jump_density`). -/
theorem witnessThree_satisfies_density_reducibility :
    let hd : 2 ≤ 3 := by omega
    let ν₃ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      volume.withDensity fun x ↦ ENNReal.ofReal (witnessDensityThree x)
    Measurable witnessDensityThree ∧
    (∀ x, 0 ≤ witnessDensityThree x) ∧
    IsLevyMartingaleMeasure ν₃ ∧
    IsAffineGeneratingModel (0 : Matrix (Fin 3) (Fin 3) ℝ) ν₃
      (fun x ↦ -x + 1) witnessVolatilityThree (-1) 1 0 witnessRadialDensityMeasureThree ∧
    closure (interior (surfaceDirectionSet witnessDensityThree)) =
      surfaceDirectionSet witnessDensityThree ∧
    Submodule.span ℝ
      ((↑) '' surfaceDirectionSet witnessDensityThree : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ ∧
    0 < sphericalSurfaceMeasure 3 hd
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ξ ∈ surfaceDirectionSet witnessDensityThree ∧
        ∫⁻ r in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal
            (r ^ 3 * witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3)))) = ⊤} ∧
    Measurable
      (lowerDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree)) ∧
    Measurable
      (upperDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree)) ∧
    (∀ r : ℝ, 0 < r → BddAbove
      ((fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3)))) ''
        surfaceDirectionSet witnessDensityThree)) ∧
    (0 < ∫ r in Set.Ioi (0 : ℝ),
      min (r ^ 3) (r ^ 4) *
        lowerDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree) r) ∧
    IntegrableOn
      (fun r : ℝ ↦ min (r ^ 3) (r ^ 4) *
        upperDirectionalEnvelope witnessDensityThree (surfaceDirectionSet witnessDensityThree) r)
      (Set.Ioi 0) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ∫ r in Set.Ioc ε 1,
        r ^ 3 *
          lowerDirectionalEnvelope witnessDensityThree
            (surfaceDirectionSet witnessDensityThree) r ∧
      0 < ∫ r in Set.Ioc 1 ε⁻¹,
        r ^ 4 *
          lowerDirectionalEnvelope witnessDensityThree
            (surfaceDirectionSet witnessDensityThree) r) ∧
    Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal
        ((∫ r in Set.Ioc ε 1,
            r ^ 3 *
              upperDirectionalEnvelope witnessDensityThree
                (surfaceDirectionSet witnessDensityThree) r) /
         (∫ r in Set.Ioc ε 1,
            r ^ 3 *
              lowerDirectionalEnvelope witnessDensityThree
                (surfaceDirectionSet witnessDensityThree) r)))
      (𝓝[>] 0) < ⊤ ∧
    Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal
        ((∫ r in Set.Ioc 1 ε⁻¹,
            r ^ 4 *
              upperDirectionalEnvelope witnessDensityThree
                (surfaceDirectionSet witnessDensityThree) r) /
         (∫ r in Set.Ioc 1 ε⁻¹,
            r ^ 4 *
              lowerDirectionalEnvelope witnessDensityThree
                (surfaceDirectionSet witnessDensityThree) r)))
      (𝓝[>] 0) < ⊤ ∧
    ContinuousOn witnessVolatilityThree (Set.Ici 0) ∧
    ‖(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
    Tendsto (fun x : ℝ ↦ ‖witnessVolatilityThree x‖⁻¹ • witnessVolatilityThree x)
      (𝓝[>] 0) (𝓝 (unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))) := by
  classical
  dsimp only
  have hd : 2 ≤ 3 := by omega
  let ν₃ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (witnessDensityThree x)
  have hν₃ : IsLevyMartingaleMeasure ν₃ := witnessDensityThree_isLevyMartingale
  obtain ⟨hlow_eq, hupp_eq⟩ := envelopes_witnessDensityThree_eq
  let f_env : ℝ → ℝ := fun r ↦ if 0 < r then r ^ (-(9 / 2 : ℝ)) else 0
  have hf_meas : Measurable f_env :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hsmall_int : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      0 < ∫ r in Set.Ioc ε 1, r ^ 3 * f_env r ∧
      0 < ∫ r in Set.Ioc 1 ε⁻¹, r ^ 4 * f_env r := by
    intro ε hε_pos hε_lt1
    refine ⟨?_, ?_⟩
    · have hint_ioc : IntegrableOn (fun r : ℝ ↦ r ^ 3 * f_env r) (Set.Ioc ε 1) := by
        have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ))) (Set.Icc ε 1) :=
          ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hε_pos.trans_le hr.1).ne'
        refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun r hr ↦ ?_) measurableSet_Ioc
        have hr_pos : 0 < r := hε_pos.trans hr.1
        simp only [f_env, hr_pos, ↓reduceIte]
        calc r ^ (-(3 / 2 : ℝ)) = r ^ ((3 : ℝ) + -(9 / 2 : ℝ)) := by congr 1; norm_num
          _ = r ^ (3 : ℝ) * r ^ (-(9 / 2 : ℝ)) := Real.rpow_add hr_pos _ _
          _ = r ^ 3 * r ^ (-(9 / 2 : ℝ)) := by norm_cast
      have hvol_lt : volume (Set.Ioc ε 1) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc ε 1) :=
        integrableOn_const (hs := hvol_lt.ne)
      have hle : ∫ r in Set.Ioc ε 1, (1 : ℝ) ≤ ∫ r in Set.Ioc ε 1, r ^ 3 * f_env r := by
        refine setIntegral_mono_on hconst_int hint_ioc measurableSet_Ioc fun r hr ↦ ?_
        have hr_pos : 0 < r := hε_pos.trans hr.1
        simp only [f_env, hr_pos, ↓reduceIte]
        have hrew : r ^ 3 * r ^ (-(9 / 2 : ℝ)) = r ^ (-(3 / 2 : ℝ)) := by
          calc r ^ 3 * r ^ (-(9 / 2 : ℝ)) = r ^ (3 : ℝ) * r ^ (-(9 / 2 : ℝ)) := by norm_cast
            _ = r ^ ((3 : ℝ) + -(9 / 2 : ℝ)) := (Real.rpow_add hr_pos _ _).symm
            _ = r ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
        rw [hrew]
        calc (1 : ℝ) = (1 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
          _ ≤ r ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hr_pos hr.2 (by norm_num)
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hε_lt1.le), smul_eq_mul, mul_one] at hle
      linarith
    · have h1_lt : 1 < ε⁻¹ := one_lt_inv₀ hε_pos |>.mpr hε_lt1
      have hint_ioc : IntegrableOn (fun r : ℝ ↦ r ^ 4 * f_env r) (Set.Ioc 1 ε⁻¹) := by
        have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Set.Icc 1 ε⁻¹) :=
          ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (zero_lt_one.trans_le hr.1).ne'
        refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun r hr ↦ ?_) measurableSet_Ioc
        have hr_pos : 0 < r := zero_lt_one.trans hr.1
        simp only [f_env, hr_pos, ↓reduceIte]
        calc r ^ (-(1 / 2 : ℝ)) = r ^ ((4 : ℝ) + -(9 / 2 : ℝ)) := by congr 1; norm_num
          _ = r ^ (4 : ℝ) * r ^ (-(9 / 2 : ℝ)) := Real.rpow_add hr_pos _ _
          _ = r ^ 4 * r ^ (-(9 / 2 : ℝ)) := by norm_cast
      let c_low : ℝ := (ε⁻¹) ^ (-(1 / 2 : ℝ))
      have hc_pos : 0 < c_low := Real.rpow_pos_of_pos (zero_lt_one.trans h1_lt) _
      have hvol_lt : volume (Set.Ioc 1 ε⁻¹) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ c_low) (Set.Ioc 1 ε⁻¹) :=
        integrableOn_const (hs := hvol_lt.ne)
      have hle : ∫ r in Set.Ioc 1 ε⁻¹, c_low ≤ ∫ r in Set.Ioc 1 ε⁻¹, r ^ 4 * f_env r := by
        refine setIntegral_mono_on hconst_int hint_ioc measurableSet_Ioc fun r hr ↦ ?_
        have hr_pos : 0 < r := zero_lt_one.trans hr.1
        simp only [f_env, hr_pos, ↓reduceIte]
        have hrew : r ^ 4 * r ^ (-(9 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) := by
          calc r ^ 4 * r ^ (-(9 / 2 : ℝ)) = r ^ (4 : ℝ) * r ^ (-(9 / 2 : ℝ)) := by norm_cast
            _ = r ^ ((4 : ℝ) + -(9 / 2 : ℝ)) := (Real.rpow_add hr_pos _ _).symm
            _ = r ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
        rw [hrew]
        exact Real.rpow_le_rpow_of_nonpos hr_pos hr.2 (by norm_num)
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr h1_lt.le), smul_eq_mul] at hle
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr h1_lt) hc_pos) hle
  refine ⟨witnessDensityThree_measurable, witnessDensityThree_nonneg, hν₃, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsAffineGeneratingModel`
    have hG0 : witnessVolatilityThree 0 = 0 := by simp [witnessVolatilityThree]
    have hG0_Ioi :
        (projectedJumpMeasure ν₃ (witnessVolatilityThree 0)).restrict (Set.Ioi 0) = 0 := by
      rw [hG0, projectedJumpMeasure_def]
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi)]
      have hemp : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ⟪(0 : EuclideanSpace ℝ (Fin 3)), y⟫) ⁻¹' (A ∩ Set.Ioi 0) = ∅ := by
        ext y; simp [inner_zero_left]
      rw [hemp, measure_empty]; simp
    have hG0_Ioi1 :
        (projectedJumpMeasure ν₃ (witnessVolatilityThree 0)).restrict (Set.Ioi 1) = 0 := by
      rw [← Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi zero_le_one), hG0_Ioi,
        Measure.restrict_zero]
    refine ⟨fun _ _ ↦ by ring, ?_, ?_, le_rfl, fun _ _ ↦ by simp, ?_, ?_, ?_, ?_⟩
    · rw [IntegrableOn, hG0_Ioi1]; exact integrable_zero_measure
    · rw [hG0_Ioi1, integral_zero_measure]; exact zero_le_one
    · intro x _
      have hopen_neg : MeasurableSet
          {y : EuclideanSpace ℝ (Fin 3) | ⟪witnessVolatilityThree x, y⟫ < 0} :=
        measurableSet_lt (by fun_prop) measurable_const
      rw [withDensity_apply _ hopen_neg]
      refine (setLIntegral_eq_zero_iff hopen_neg
        witnessDensityThree_measurable.ennreal_ofReal).mpr ?_
      filter_upwards [] with y hy
      change ⟪witnessVolatilityThree x, y⟫ < 0 at hy
      have hg0 : witnessDensityThree y = 0 := by
        dsimp [witnessDensityThree]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨_, hy_nn⟩
        have hGx_nn : ∀ i : Fin 3, 0 ≤ witnessVolatilityThree x i := fun i ↦ by
          dsimp [witnessVolatilityThree, unitSphereThreeE0]
          fin_cases i <;> simp [Real.rpow_nonneg (le_max_left 0 x)]
        have hge : 0 ≤ ⟪witnessVolatilityThree x, y⟫ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy_nn i) (hGx_nn i)
        linarith
      rw [hg0, ENNReal.ofReal_zero]
    · rw [IntegrableOn, hG0_Ioi]; exact integrable_zero_measure
    · -- `IsRadialLevyMeasure witnessRadialDensityMeasureThree`
      refine ⟨by
        rw [witnessRadialDensityMeasureThree, Measure.restrict_apply measurableSet_Iic,
          Set.Iic_inter_Ioi, Set.Ioc_eq_empty (lt_irrefl 0), measure_empty], ?_⟩
      rw [IntegrableOn, witnessRadialDensityMeasureThree,
        Measure.restrict_restrict_of_subset Subset.rfl, ← IntegrableOn, projectedJumpMeasure_def,
        ← integrable_indicator_iff measurableSet_Ioi,
        integrable_map_measure
          ((by fun_prop : Measurable fun r : ℝ ↦ min (r ^ 2) r).indicator
            measurableSet_Ioi).aestronglyMeasurable
          (by fun_prop)]
      refine hν₃.2.mono'
        (((by fun_prop : Measurable fun r : ℝ ↦ min (r ^ 2) r).indicator measurableSet_Ioi).comp
          (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases hy : 0 < ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫
      · rw [Set.indicator_of_mem hy]
        have hle_norm : ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫ ≤ ‖y‖ := by
          calc ⟪(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3)), y⟫
              ≤ ‖(unitSphereThreeE0 : EuclideanSpace ℝ (Fin 3))‖ * ‖y‖ :=
                real_inner_le_norm _ _
            _ = ‖y‖ := by rw [mem_sphere_zero_iff_norm.mp unitSphereThreeE0.2, one_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hy.le)]
        exact min_le_min (pow_le_pow_left₀ hy.le hle_norm 2) hle_norm
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact le_min (sq_nonneg _) (norm_nonneg y)
    · intro x hx
      rw [hG0_Ioi, zero_add, witnessRadialDensityMeasureThree,
        Measure.restrict_restrict_of_subset Subset.rfl]
      rcases hx.eq_or_lt with rfl | hx_pos
      · rw [hG0_Ioi, ENNReal.ofReal_zero, zero_smul]
      · exact witnessDensityThree_proj_scale x hx_pos
  · -- Regular-closedness `closure (interior 𝕊^2_+) = 𝕊^2_+`
    rw [surfaceDirectionSet_witnessDensityThree]
    have hclosed : IsClosed posSphereOctantThree := by
      have heq : posSphereOctantThree =
          ⋂ i : Fin 3, {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 ≤ (ξ : EuclideanSpace ℝ (Fin 3)) i} := by
        ext; simp [posSphereOctantThree]
      rw [heq]
      exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
    refine Subset.antisymm (closure_minimal interior_subset hclosed) fun ξ hξ ↦ ?_
    let U_oct : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      {η | ∀ i : Fin 3, 0 < (η : EuclideanSpace ℝ (Fin 3)) i}
    have hU_open : IsOpen U_oct := by
      have heq : U_oct =
          ⋂ i : Fin 3, {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (η : EuclideanSpace ℝ (Fin 3)) i} := by
        ext; simp [U_oct]
      rw [heq]
      exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
    have hU_sub : U_oct ⊆ interior posSphereOctantThree :=
      interior_maximal (fun _ h i ↦ (h i).le) hU_open
    let u₁ : EuclideanSpace ℝ (Fin 3) := ∑ j : Fin 3, EuclideanSpace.single j (1 : ℝ)
    have hu₁_coord : ∀ i : Fin 3, u₁ i = 1 := fun i ↦ by
      fin_cases i <;> simp [u₁, Fin.sum_univ_three]
    let v_seq : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun n ↦ (ξ : EuclideanSpace ℝ (Fin 3)) + ((n : ℝ) + 1)⁻¹ • u₁
    have hv_pos : ∀ n : ℕ, ∀ i : Fin 3, 0 < v_seq n i := fun n i ↦ by
      simp only [v_seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₁_coord i, mul_one]
      exact add_pos_of_nonneg_of_pos (hξ i) (inv_pos.mpr (by positivity))
    have hv_ne : ∀ n : ℕ, v_seq n ≠ 0 := fun n h0 ↦ by
      have := hv_pos n 0; simp [h0] at this
    let ξ_seq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun n ↦
      ⟨‖v_seq n‖⁻¹ • v_seq n, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]⟩
    have hξ_in : ∀ n : ℕ, ξ_seq n ∈ interior posSphereOctantThree := fun n ↦
      hU_sub fun i ↦ by
        simp only [ξ_seq, PiLp.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hv_ne n))) (hv_pos n i)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hv_tendsto : Tendsto v_seq atTop (𝓝 (ξ : EuclideanSpace ℝ (Fin 3))) := by
      simpa [v_seq] using tendsto_const_nhds.add (hinv_tendsto.smul_const u₁)
    have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖v_seq n‖) atTop (𝓝 1) := by
      rw [← mem_sphere_zero_iff_norm.mp ξ.2]
      exact hv_tendsto.norm
    have hseq_tendsto : Tendsto ξ_seq atTop (𝓝 ξ) := by
      rw [tendsto_subtype_rng]
      simpa using (hnorm_tendsto.inv₀ one_ne_zero).smul hv_tendsto
    exact mem_closure_of_tendsto hseq_tendsto (Eventually.of_forall hξ_in)
  · -- `span(𝕊^2_+) = ℝ^3`
    rw [surfaceDirectionSet_witnessDensityThree, eq_top_iff]
    intro y _
    let e_vec : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun j ↦ ⟨EuclideanSpace.single j (1 : ℝ), by simp⟩
    have he_mem : ∀ j : Fin 3, e_vec j ∈ posSphereOctantThree := fun j i ↦ by
      fin_cases j <;> fin_cases i <;> simp [e_vec]
    have hy : y = ∑ j : Fin 3, y j • (e_vec j : EuclideanSpace ℝ (Fin 3)) := by
      ext i; fin_cases i <;> simp [e_vec, Fin.sum_univ_three]
    rw [hy]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e_vec j, he_mem j, rfl⟩)
  · -- `0 < sphericalSurfaceMeasure 3 hd {ξ ∈ 𝒢 | ∫_{(0, 1]} r^3 g(r ξ) dr = ⊤}`
    rw [surfaceDirectionSet_witnessDensityThree]
    let U_oct : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      {η | ∀ i : Fin 3, 0 < (η : EuclideanSpace ℝ (Fin 3)) i}
    have hU_open : IsOpen U_oct := by
      have heq : U_oct =
          ⋂ i : Fin 3, {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            0 < (η : EuclideanSpace ℝ (Fin 3)) i} := by
        ext; simp [U_oct]
      rw [heq]
      exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
    let u₁ : EuclideanSpace ℝ (Fin 3) := ∑ j : Fin 3, EuclideanSpace.single j (1 : ℝ)
    have hu₁_coord : ∀ i : Fin 3, u₁ i = 1 := fun i ↦ by
      fin_cases i <;> simp [u₁, Fin.sum_univ_three]
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by have := hu₁_coord 0; simp [h0] at this
    have hU_ne : U_oct.Nonempty :=
      ⟨⟨‖u₁‖⁻¹ • u₁, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne)]⟩, fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, hu₁_coord i, mul_one]
        exact inv_pos.mpr (norm_pos_iff.mpr hu₁_ne)⟩
    refine lt_of_lt_of_le (sphericalSurfaceMeasure_open_pos hd hU_open hU_ne) (measure_mono ?_)
    intro ξ hξ_U
    have hξ_oct : ξ ∈ posSphereOctantThree := fun i ↦ (hξ_U i).le
    refine ⟨hξ_oct, ?_⟩
    have hcongr : ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ 3 * witnessDensityThree (r • (ξ : EuclideanSpace ℝ (Fin 3)))) =
        ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [witnessDensityThree_smul_pos hr.1 ξ, Set.indicator_of_mem hξ_oct]
      congr 1
      calc r ^ 3 * r ^ (-(9 / 2 : ℝ)) = r ^ (3 : ℝ) * r ^ (-(9 / 2 : ℝ)) := by norm_cast
        _ = r ^ ((3 : ℝ) + -(9 / 2 : ℝ)) := (Real.rpow_add hr.1 _ _).symm
        _ = r ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    rw [hcongr]
    exact top_unique (by
      rw [← lintegral_Ioo_rpow_eq_top_three (by norm_num : (-(3 / 2 : ℝ)) ≤ -1)]
      exact lintegral_mono_set Set.Ioo_subset_Ioc_self)
  · rw [hlow_eq]; exact hf_meas
  · rw [hupp_eq]; exact hf_meas
  · intro r hr
    rw [surfaceDirectionSet_witnessDensityThree]
    refine ⟨r ^ (-(9 / 2 : ℝ)), ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [witnessDensityThree_smul_pos hr ξ, Set.indicator_of_mem hξ]
  · -- `hunder_pos`
    rw [hlow_eq]
    have hhalf_pos : 0 < ∫ r in Set.Ioc (1 / 2 : ℝ) 1,
        min (r ^ 3) (r ^ 4) * f_env r := by
      have hint_sub : IntegrableOn (fun r : ℝ ↦ min (r ^ 3) (r ^ 4) * f_env r)
          (Set.Ioc (1 / 2 : ℝ) 1) :=
        witnessDensityThree_upper_integrableOn.mono_set
          (fun _ hr ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1)
      have hvol_lt : volume (Set.Ioc (1 / 2 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((1 / 2 : ℝ) ^ 4)) (Set.Ioc (1 / 2 : ℝ) 1) :=
        integrableOn_const (hs := hvol_lt.ne)
      have hle : ∫ r in Set.Ioc (1 / 2 : ℝ) 1, ((1 / 2 : ℝ) ^ 4) ≤
          ∫ r in Set.Ioc (1 / 2 : ℝ) 1, min (r ^ 3) (r ^ 4) * f_env r := by
        refine setIntegral_mono_on hconst_int hint_sub measurableSet_Ioc fun r hr ↦ ?_
        have hr_pos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
        simp only [f_env, hr_pos, ↓reduceIte]
        rw [min_eq_right (pow_le_pow_of_le_one hr_pos.le hr.2 (by omega))]
        have h1 : (1 : ℝ) ≤ r ^ (-(9 / 2 : ℝ)) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (-(9 / 2 : ℝ)) := by norm_num
            _ ≤ r ^ (-(9 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hr_pos hr.2 (by norm_num)
        calc (1 / 2 : ℝ) ^ 4 ≤ r ^ 4 * 1 := by
              rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) hr.1.le 4
          _ ≤ r ^ 4 * r ^ (-(9 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le 4)
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hle
      exact lt_of_lt_of_le (by norm_num) hle
    refine lt_of_lt_of_le hhalf_pos
      (setIntegral_mono_set witnessDensityThree_upper_integrableOn ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      simp only [f_env, hr, ↓reduceIte]
      exact mul_nonneg (le_min (pow_nonneg hr.le 3) (pow_nonneg hr.le 4))
        (Real.rpow_nonneg hr.le _)
    · exact Eventually.of_forall fun _ hr ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
  · -- `hover_int`
    rw [hupp_eq]; exact witnessDensityThree_upper_integrableOn
  · -- `hsmall_pos`
    rw [hlow_eq]
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε (hε_pos : 0 < ε) (hε_lt1 : ε < 1)
    exact hsmall_int hε_pos hε_lt1
  · -- `hq0_top`
    rw [hlow_eq, hupp_eq, Filter.limsup_eq]
    refine lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ?_) ENNReal.one_lt_top
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε (hε_pos : 0 < ε) (hε_lt1 : ε < 1)
    rw [div_self (hsmall_int hε_pos hε_lt1).1.ne', ENNReal.ofReal_one]
  · -- `hqinf_top`
    rw [hlow_eq, hupp_eq, Filter.limsup_eq]
    refine lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ?_) ENNReal.one_lt_top
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε (hε_pos : 0 < ε) (hε_lt1 : ε < 1)
    rw [div_self (hsmall_int hε_pos hε_lt1).2.ne', ENNReal.ofReal_one]
  · unfold witnessVolatilityThree; fun_prop
  · exact mem_sphere_zero_iff_norm.mp unitSphereThreeE0.2
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hs_pos : 0 < (max 0 x) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hx (le_max_right 0 x)) _
    have hnorm : ‖witnessVolatilityThree x‖ = (max 0 x) ^ ((2 : ℝ) / 3) := by
      dsimp [witnessVolatilityThree]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le,
        mem_sphere_zero_iff_norm.mp unitSphereThreeE0.2, mul_one]
    rw [hnorm]; dsimp [witnessVolatilityThree]
    rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]

/-- Direct instantiation of the repaired Theorem 3.7 (`reducibility_of_jump_density`) on the 3D
positive-octant `(3/2)`-stable jump-density witness. -/
theorem witnessThree_reducibility_applies :
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      witnessRadialDensityMeasureThree.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  obtain ⟨hg_m, hg_nn, hν, hgen, hreg, hspan, hc, hum, hom, hbdd, hupos, hoint, hsmall,
    hq0, hqinf, hG_cont, hG0_norm, hG_lim⟩ := witnessThree_satisfies_density_reducibility
  exact (reducibility_of_jump_density (d := 3) (by omega) hg_m hg_nn hν hgen hreg hspan hc
    hum hom hbdd hupos hoint hsmall hq0 hqinf hG_cont hG0_norm hG_lim).2.2

end DensityNonVacuityWitnessThree

end Papers.arxiv_2407_21425
