module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2411_08456.ThreeDimMountainGauge

/-!
# 2D Comparison Measures and Lemma `lem:relationqes`

This module formalizes the 2D comparison densities `g_1, g_2`, the chain probabilities
`beta1, beta2`, and Lemma `lem:relationqes` from Section 4.1 of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`,
`arkiv_version.tex:910-929`):

- The probability measures `g1Measure` (density `2x` on `[0, 1] × [0, 1]`) and `g2Measure`
  (density `2x` on the triangle `Δ_3 = {0 ≤ x, 0 ≤ y, x ≤ 1 - y/3}`).
- Pushforward identities sending `uniformMeasureOn (UnitPrism F)` to `g1Measure` and
  `uniformMeasureOn (Mountain F (0, 0, 3))` to `g2Measure` under
  `(fRadius F ∘ initCoords, lastCoord)`.
- Affine reduction to `0 ∈ interior F` and apex `(0, 0, 3)`, yielding the repaired comparison
  inequalities `lem_relationqes`: `Q_P(n) ≥ beta1 n` and `Q_M(n) ≥ beta2 n`.
- A counterexample (`counterexample_lem_relationqes_literal`) showing that the literal wording of
  Lemma `lem:relationqes` (using unconstrained 2D convex position) fails for `n = 2`, since the
  literal 2D probability equals `1` whereas `Q_M(2) < 1`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Linearity helpers for `initCoords` and `lastCoord` -/

private theorem initCoords_add {d : ℕ} (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    initCoords hd (x + y) = initCoords hd x + initCoords hd y := by
  have h := congrArg Prod.fst ((splitLastEquiv hd).map_add x y)
  simpa only [splitLastEquiv_apply, Prod.fst_add] using h

private theorem lastCoord_add {d : ℕ} (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (x + y) = lastCoord hd x + lastCoord hd y := by
  have h := congrArg Prod.snd ((splitLastEquiv hd).map_add x y)
  simpa only [splitLastEquiv_apply, Prod.snd_add] using h

private theorem initCoords_neg {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    initCoords hd (-x) = -initCoords hd x := by
  have h := congrArg Prod.fst ((splitLastEquiv hd).map_neg x)
  simpa only [splitLastEquiv_apply, Prod.fst_neg] using h

private theorem lastCoord_neg {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (-x) = -lastCoord hd x := by
  have h := congrArg Prod.snd ((splitLastEquiv hd).map_neg x)
  simpa only [splitLastEquiv_apply, Prod.snd_neg] using h

private theorem initCoords_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    initCoords hd (c • x) = c • initCoords hd x := by
  have h := congrArg Prod.fst ((splitLastEquiv hd).map_smul c x)
  simpa only [splitLastEquiv_apply, Prod.smul_fst] using h

private theorem lastCoord_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (c • x) = c * lastCoord hd x := by
  have h := congrArg Prod.snd ((splitLastEquiv hd).map_smul c x)
  simpa only [splitLastEquiv_apply, Prod.smul_snd, smul_eq_mul] using h

/-! ### 2D regions, densities `g_1` and `g_2`, and chain probabilities `beta1`, `beta2` -/

/-- The unit square `[0, 1] × [0, 1] ⊆ ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- The mountain comparison triangle `Δ_3 = {(x, y) : 0 ≤ x, 0 ≤ y, x ≤ 1 - y / 3}`. -/
def mountainTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 - p.2 / 3}

/-- The open mountain comparison triangle `int(Δ_3) = {(x, y) : 0 < x, 0 < y, x < 1 - y / 3}`. -/
def openTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < 1 - p.2 / 3}

theorem mem_unitSquare_iff (p : ℝ × ℝ) :
    p ∈ unitSquare ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by rfl

theorem mem_mountainTriangle_iff (p : ℝ × ℝ) :
    p ∈ mountainTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 - p.2 / 3 := by rfl

theorem mem_openTriangle_iff (p : ℝ × ℝ) :
    p ∈ openTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 < 1 - p.2 / 3 := by rfl

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

theorem measurableSet_mountainTriangle : MeasurableSet mountainTriangle := by
  have heq : mountainTriangle =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 ≤ 1 - p.2 / 3} := by
    ext p; simp [mem_mountainTriangle_iff, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const continuous_fst).measurableSet.inter
    (isClosed_le continuous_const continuous_snd).measurableSet).inter
    (isClosed_le continuous_fst (continuous_const.sub (continuous_snd.div_const 3))).measurableSet

theorem isOpen_openTriangle : IsOpen openTriangle := by
  have heq : openTriangle =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 < 1 - p.2 / 3} := by
    ext p; simp [mem_openTriangle_iff, and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_fst (continuous_const.sub (continuous_snd.div_const 3)))

theorem measurableSet_openTriangle : MeasurableSet openTriangle :=
  isOpen_openTriangle.measurableSet

theorem openTriangle_subset_mountainTriangle : openTriangle ⊆ mountainTriangle := by
  intro p hp
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- The density `g_1(x, y) = 2x · 1_{[0, 1] × [0, 1]}(x, y)`. -/
noncomputable def g1Density (p : ℝ × ℝ) : ℝ≥0∞ :=
  unitSquare.indicator (fun q => ENNReal.ofReal (2 * q.1)) p

/-- The density `g_2(x, y) = 2x · 1_{Δ_3}(x, y)`. -/
noncomputable def g2Density (p : ℝ × ℝ) : ℝ≥0∞ :=
  mountainTriangle.indicator (fun q => ENNReal.ofReal (2 * q.1)) p

theorem g1Density_apply (p : ℝ × ℝ) :
    g1Density p = unitSquare.indicator (fun q => ENNReal.ofReal (2 * q.1)) p := by rfl

theorem g2Density_apply (p : ℝ × ℝ) :
    g2Density p = mountainTriangle.indicator (fun q => ENNReal.ofReal (2 * q.1)) p := by rfl

theorem measurable_g1Density : Measurable g1Density :=
  (ENNReal.continuous_ofReal.measurable.comp
    (measurable_const.mul measurable_fst)).indicator measurableSet_unitSquare

theorem measurable_g2Density : Measurable g2Density :=
  (ENNReal.continuous_ofReal.measurable.comp
    (measurable_const.mul measurable_fst)).indicator measurableSet_mountainTriangle

/-- The comparison probability measure `g1Measure` with density `g_1` on `[0, 1] × [0, 1]`. -/
noncomputable def g1Measure : Measure (ℝ × ℝ) :=
  volume.withDensity g1Density

/-- The comparison probability measure `g2Measure` with density `g_2` on `Δ_3`. -/
noncomputable def g2Measure : Measure (ℝ × ℝ) :=
  volume.withDensity g2Density

theorem g1Measure_def : g1Measure = volume.withDensity g1Density := by rfl

theorem g2Measure_def : g2Measure = volume.withDensity g2Density := by rfl

/-- The 2D chain probability `β_1(n)` under `g1Measure` (`arkiv_version.tex:914`). -/
noncomputable def beta1 (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => g1Measure)).real {p | IsValid2DChain p}

/-- The 2D chain probability `β_2(n)` under `g2Measure` (`arkiv_version.tex:915`). -/
noncomputable def beta2 (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => g2Measure)).real {p | IsValid2DChain p}

theorem beta1_def (n : ℕ) :
    beta1 n = (Measure.pi (fun _ : Fin n => g1Measure)).real {p | IsValid2DChain p} := by rfl

theorem beta2_def (n : ℕ) :
    beta2 n = (Measure.pi (fun _ : Fin n => g2Measure)).real {p | IsValid2DChain p} := by rfl

private theorem lintegral_two_mul_Icc (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ x in Set.Icc (0 : ℝ) a, ENNReal.ofReal (2 * x) ∂volume = ENNReal.ofReal (a ^ 2) := by
  have hint : IntegrableOn (fun x : ℝ => 2 * x) (Set.Ioc 0 a) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        change (0 : ℝ) ≤ 2 * x; linarith [hx.1]),
    ← intervalIntegral.integral_of_le ha]
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem lintegral_six_x_one_sub_Ioo :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * x * (1 - x)) ∂volume = 1 := by
  have hint : IntegrableOn (fun x : ℝ => 6 * x * (1 - x)) (Set.Ioc 0 1) volume :=
    (continuous_const.mul continuous_id |>.mul (continuous_const.sub continuous_id)).continuousOn
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        change (0 : ℝ) ≤ 6 * x * (1 - x)
        have h1 : 0 ≤ x := hx.1.le
        have h2 : 0 ≤ 1 - x := by linarith [hx.2]
        positivity),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcalc : ∫ x in (0 : ℝ)..1, 6 * x * (1 - x) = 1 := by
    have hfun : (fun x : ℝ => 6 * x * (1 - x)) = fun x : ℝ => 6 * x - 6 * x ^ 2 := by
      ext x; ring
    have h1 : IntervalIntegrable (fun x : ℝ => 6 * x) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ => 6 * x ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  rw [hcalc, ENNReal.ofReal_one]

theorem isProbabilityMeasure_g1Measure : IsProbabilityMeasure g1Measure := by
  constructor
  rw [g1Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, lintegral_prod _ measurable_g1Density.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, g1Density (x, y) ∂volume =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (2 * t)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hfun : (fun y : ℝ => g1Density (x, y)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * x)) := by
        ext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [g1Density, mem_unitSquare_iff, hx, hy]
      rw [hfun, lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      have hfun : (fun y : ℝ => g1Density (x, y)) = fun _ => 0 := by
        ext y; simp [g1Density, mem_unitSquare_iff, hx]
      rw [hfun, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, lintegral_two_mul_Icc 1 zero_le_one]
  norm_num

theorem g2Measure_openTriangle : g2Measure openTriangle = 1 := by
  rw [g2Measure_def, withDensity_apply _ measurableSet_openTriangle,
    ← lintegral_indicator measurableSet_openTriangle, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_g2Density.indicator measurableSet_openTriangle).aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, openTriangle.indicator g2Density (x, y) ∂volume =
        (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (6 * t * (1 - t))) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hfun : (fun y : ℝ => openTriangle.indicator g2Density (x, y)) =
          (Set.Ioo (0 : ℝ) (3 * (1 - x))).indicator (fun _ => ENNReal.ofReal (2 * x)) := by
        ext y
        have hmem_iff : (x, y) ∈ openTriangle ↔ y ∈ Set.Ioo (0 : ℝ) (3 * (1 - x)) := by
          simp only [mem_openTriangle_iff, Set.mem_Ioo]
          constructor
          · rintro ⟨_, hy0, hxy⟩; exact ⟨hy0, by linarith⟩
          · rintro ⟨hy0, hy1⟩; exact ⟨hx.1, hy0, by linarith⟩
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (3 * (1 - x))
        · have htri : (x, y) ∈ openTriangle := hmem_iff.mpr hy
          simp [Set.indicator_of_mem hy, Set.indicator_of_mem htri, g2Density,
            Set.indicator_of_mem (openTriangle_subset_mountainTriangle htri)]
        · have hnot : (x, y) ∉ openTriangle := fun h => hy (hmem_iff.mp h)
          simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_indicator measurableSet_Ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by linarith [hx.1])]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hfun : (fun y : ℝ => openTriangle.indicator g2Density (x, y)) = fun _ => 0 := by
        ext y
        have hnot : (x, y) ∉ openTriangle := by
          intro h; exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        simp [Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_six_x_one_sub_Ioo]

theorem isProbabilityMeasure_g2Measure : IsProbabilityMeasure g2Measure := by
  constructor
  rw [g2Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, lintegral_prod _ measurable_g2Density.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, g2Density (x, y) ∂volume =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (6 * t * (1 - t))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hfun : (fun y : ℝ => g2Density (x, y)) =
          (Set.Icc (0 : ℝ) (3 * (1 - x))).indicator (fun _ => ENNReal.ofReal (2 * x)) := by
        ext y
        have hmem_iff : (x, y) ∈ mountainTriangle ↔ y ∈ Set.Icc (0 : ℝ) (3 * (1 - x)) := by
          simp only [mem_mountainTriangle_iff, Set.mem_Icc]
          constructor
          · rintro ⟨_, hy0, hxy⟩; exact ⟨hy0, by linarith⟩
          · rintro ⟨hy0, hy1⟩; exact ⟨hx.1, hy0, by linarith⟩
        by_cases hy : y ∈ Set.Icc (0 : ℝ) (3 * (1 - x))
        · have htri : (x, y) ∈ mountainTriangle := hmem_iff.mpr hy
          simp [Set.indicator_of_mem hy, g2Density, Set.indicator_of_mem htri]
        · have hnot : (x, y) ∉ mountainTriangle := fun h => hy (hmem_iff.mp h)
          simp [Set.indicator_of_notMem hy, g2Density, Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (by linarith [hx.1])]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hfun : (fun y : ℝ => g2Density (x, y)) = fun _ => 0 := by
        ext y
        have hnot : (x, y) ∉ mountainTriangle := by
          intro h; exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        simp [g2Density, Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    lintegral_six_x_one_sub_Ioo]

theorem g2Measure_compl_openTriangle : g2Measure openTriangleᶜ = 0 := by
  have := isProbabilityMeasure_g2Measure
  rw [measure_compl measurableSet_openTriangle (measure_ne_top g2Measure _),
    measure_univ, g2Measure_openTriangle, tsub_self]

/-! ### 1D radial pushforward and 3D pushforward laws -/

/-- The 1D probability measure with density `2x` on `[0, 1]`. -/
noncomputable def radialMeasure1D : Measure ℝ :=
  volume.withDensity ((Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (2 * x)))

private theorem measurable_radialDensity :
    Measurable ((Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (2 * x))) :=
  (ENNReal.continuous_ofReal.measurable.comp
    (measurable_const.mul measurable_id)).indicator measurableSet_Icc

private theorem isProbabilityMeasure_radialMeasure1D : IsProbabilityMeasure radialMeasure1D := by
  constructor
  rw [radialMeasure1D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc, lintegral_two_mul_Icc 1 zero_le_one]
  norm_num

/-- Pushforward of the uniform measure on a valid floor `F` (with `0 ∈ interior F`) under
`fRadius F` is `radialMeasure1D` (density `2x` on `[0, 1]`). -/
theorem map_fRadius_restrict_floor {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    Measure.map (fRadius F) (volume.restrict F) = radialMeasure1D := by
  obtain ⟨hF_comp, hF_conv, hF_vol⟩ := (isValidFloor_def _ _).mp hF
  have hmeas := measurable_fRadius hF_comp hF_conv h0
  have : IsFiniteMeasure (volume.restrict F) := ⟨by rw [Measure.restrict_apply_univ, hF_vol]; simp⟩
  have : IsFiniteMeasure (Measure.map (fRadius F) (volume.restrict F)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic),
    radialMeasure1D, withDensity_apply _ measurableSet_Iic,
    lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  by_cases ha0 : a < 0
  · have hleft : fRadius F ⁻¹' Set.Iic a ∩ F = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hle; exact absurd (le_trans (fRadius_nonneg F w) hle) (not_le_of_gt ha0)
    have hright : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨⟨hx0, _⟩, hxa⟩; linarith
    rw [hleft, hright, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  · push Not at ha0
    by_cases ha1 : a ≤ 1
    · have hleft : fRadius F ⁻¹' Set.Iic a ∩ F = {w | fRadius F w ≤ a} := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          and_iff_left_iff_imp]
        intro hle
        exact (fRadius_le_one_iff hF_comp hF_conv h0).mp (le_trans hle ha1)
      have hright : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = Set.Icc 0 a := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        constructor
        · rintro ⟨⟨hx0, _⟩, hxa⟩; exact ⟨hx0, hxa⟩
        · rintro ⟨hx0, hxa⟩; exact ⟨⟨hx0, le_trans hxa ha1⟩, hxa⟩
      rw [hleft, hright, volume_fRadius_le hF h0 ha0, lintegral_two_mul_Icc a ha0]
    · push Not at ha1
      have hleft : fRadius F ⁻¹' Set.Iic a ∩ F = F := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          and_iff_right_iff_imp]
        intro hw
        exact le_trans ((fRadius_le_one_iff hF_comp hF_conv h0).mpr hw) ha1.le
      have hright : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = Set.Icc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, and_iff_left_iff_imp]
        intro hx; exact le_trans hx.2 ha1.le
      rw [hleft, hright, hF_vol, lintegral_two_mul_Icc 1 zero_le_one]
      norm_num

private theorem radialMeasure1D_prod_Icc_eq_withDensity (H : ℝ) :
    radialMeasure1D.prod (volume.restrict (Set.Icc (0 : ℝ) H)) =
      volume.withDensity ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H).indicator
        (fun p => ENNReal.ofReal (2 * p.1))) := by
  have := isProbabilityMeasure_radialMeasure1D
  have hmeas_ind : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H).indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (2 * p.1))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_fst)).indicator (measurableSet_Icc.prod measurableSet_Icc)
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.volume_eq_prod, lintegral_prod _ (hmeas_ind.indicator hs).aemeasurable,
    radialMeasure1D, lintegral_withDensity_eq_lintegral_mul _ measurable_radialDensity
      (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Measure.restrict_apply (measurable_prodMk_left hs),
      ← lintegral_indicator_one (measurable_prodMk_left hs |>.inter measurableSet_Icc),
      ← lintegral_const_mul _ (measurable_one.indicator
        ((measurable_prodMk_left hs).inter measurableSet_Icc))]
    refine lintegral_congr fun y => ?_
    by_cases hxy : (x, y) ∈ s
    · by_cases hy : y ∈ Set.Icc (0 : ℝ) H
      · have hmem : y ∈ Prod.mk x ⁻¹' s ∩ Set.Icc (0 : ℝ) H := ⟨hxy, hy⟩
        have hprod : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H := ⟨hx, hy⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxy, Set.indicator_of_mem hprod,
          Pi.one_apply, mul_one]
      · have hnot : y ∉ Prod.mk x ⁻¹' s ∩ Set.Icc (0 : ℝ) H := fun h => hy h.2
        have hnotp : (x, y) ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H := fun h => hy h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hxy, Set.indicator_of_notMem hnotp,
          mul_zero]
    · have hnot : y ∉ Prod.mk x ⁻¹' s ∩ Set.Icc (0 : ℝ) H := fun h => hxy h.1
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxy, mul_zero]
  · rw [Set.indicator_of_notMem hx, zero_mul]
    symm
    have hfun : (fun y : ℝ => s.indicator
        ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H).indicator
          (fun p => ENNReal.ofReal (2 * p.1))) (x, y)) = fun _ => 0 := by
      ext y
      by_cases hxy : (x, y) ∈ s
      · have hnot : (x, y) ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) H := fun h => hx h.1
        rw [Set.indicator_of_mem hxy, Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_notMem hxy]
    rw [hfun, lintegral_zero]

/-- Map a 3D point `u` to its `(F-radius, height)` pair `(a(u), π_3(u))`. -/
noncomputable def toRadHeight (F : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (fRadius F (initCoords (by decide) u), lastCoord (by decide) u)

theorem toRadHeight_apply (F : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 3)) :
    toRadHeight F u = (fRadius F (initCoords (by decide) u), lastCoord (by decide) u) := by rfl

theorem continuous_toRadHeight {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    Continuous (toRadHeight F) :=
  ((continuous_fRadius hF_comp hF_conv h0).comp (continuous_initCoords _)).prodMk
    (continuous_lastCoord _)

private theorem map_toRadHeight_prism {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) (H : ℝ) :
    Measure.map (toRadHeight F)
      (volume.restrict {u : EuclideanSpace ℝ (Fin 3) |
        initCoords (by decide) u ∈ F ∧ lastCoord (by decide) u ∈ Set.Icc (0 : ℝ) H}) =
      radialMeasure1D.prod (volume.restrict (Set.Icc (0 : ℝ) H)) := by
  obtain ⟨hF_comp, hF_conv, _⟩ := (isValidFloor_def _ _).mp hF
  set P : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | initCoords (by decide) u ∈ F ∧ lastCoord (by decide) u ∈ Set.Icc (0 : ℝ) H}
  have hP_pre : P = (splitLastEquiv (by decide : 1 ≤ 3)) ⁻¹' (F ×ˢ Set.Icc (0 : ℝ) H) := by
    ext u
    simp only [P, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      splitLastEquiv_apply (by decide : 1 ≤ 3)]
  have hcomp : toRadHeight F = Prod.map (fRadius F) id ∘ splitLastEquiv (by decide : 1 ≤ 3) := by
    ext u <;> simp only [toRadHeight_apply, Function.comp_apply, Prod.map_apply, id_eq,
      splitLastEquiv_apply (by decide : 1 ≤ 3)]
  have hmeas_prod : Measurable (Prod.map (fRadius F) (id : ℝ → ℝ)) :=
    (measurable_fRadius hF_comp hF_conv h0).prodMap measurable_id
  have hmeas_split : Measurable (splitLastEquiv (by decide : 1 ≤ 3)) :=
    (splitLastEquiv (by decide : 1 ≤ 3)).continuous.measurable
  rw [hcomp, ← Measure.map_map hmeas_prod hmeas_split]
  have hmp_res := (volume_preserving_splitLastEquiv (by decide : 1 ≤ 3)).restrict_preimage_emb
    (splitLastEquiv (by decide : 1 ≤ 3)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (F ×ˢ Set.Icc (0 : ℝ) H)
  have hmap_split : Measure.map (splitLastEquiv (by decide : 1 ≤ 3)) (volume.restrict P) =
      (volume.restrict F).prod (volume.restrict (Set.Icc (0 : ℝ) H)) := by
    rw [hP_pre]
    have h1 := hmp_res.map_eq
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    exact h1
  rw [hmap_split, ← Measure.map_prod_map _ _ (measurable_fRadius hF_comp hF_conv h0) measurable_id,
    map_fRadius_restrict_floor hF h0, Measure.map_id]

/-- Volume and pushforward law of the unit prism `F × [0, 1]` under
`(fRadius F ∘ initCoords, lastCoord)`. -/
theorem map_toRadHeight_unitPrism {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    volume (UnitPrism (d := 3) (by decide) F) = 1 ∧
      Measure.map (toRadHeight F) (uniformMeasureOn (UnitPrism (d := 3) (by decide) F)) =
        g1Measure := by
  obtain ⟨hF_comp, hF_conv, _⟩ := (isValidFloor_def _ _).mp hF
  have hmap : Measure.map (toRadHeight F) (volume.restrict (UnitPrism (d := 3) (by decide) F)) =
      g1Measure := by
    have hP : UnitPrism (d := 3) (by decide) F =
        {u : EuclideanSpace ℝ (Fin 3) |
          initCoords (by decide) u ∈ F ∧ lastCoord (by decide) u ∈ Set.Icc (0 : ℝ) 1} := by
      ext u; exact mem_unitPrism_iff _ _ u
    rw [hP, map_toRadHeight_prism hF h0 1, radialMeasure1D_prod_Icc_eq_withDensity 1]
    rfl
  have hvol : volume (UnitPrism (d := 3) (by decide) F) = 1 := by
    have h1 := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) hmap
    rw [Measure.map_apply (continuous_toRadHeight hF_comp hF_conv h0).measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at h1
    have := isProbabilityMeasure_g1Measure
    simpa using h1
  refine ⟨hvol, ?_⟩
  rw [uniformMeasureOn_of_volume_eq_one hvol]
  exact hmap

/-- Exact characterization of the canonical unit mountain `Mountain F (0, 0, 3)` via `fRadius F`. -/
theorem mem_canonicalMountain_iff {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_comp : IsCompact F) (hF_conv : Convex ℝ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ Mountain (d := 3) (by decide) F (appendCoord (by decide) 0 3) ↔
      toRadHeight F u ∈ mountainTriangle := by
  set apex : EuclideanSpace ℝ (Fin 3) := appendCoord (by decide) 0 3
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {x | toRadHeight F x ∈ mountainTriangle}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy s t hs ht hst
    simp only [S, Set.mem_ofPred_eq, mem_mountainTriangle_iff, toRadHeight_apply] at hx hy ⊢
    refine ⟨fRadius_nonneg _ _,
      by rw [lastCoord_add, lastCoord_smul, lastCoord_smul]; nlinarith, ?_⟩
    rw [initCoords_add, initCoords_smul, initCoords_smul, lastCoord_add, lastCoord_smul,
      lastCoord_smul]
    calc fRadius F (s • initCoords (by decide) x + t • initCoords (by decide) y)
        ≤ fRadius F (s • initCoords (by decide) x) + fRadius F (t • initCoords (by decide) y) :=
          fRadius_add_le hF_comp hF_conv h0 _ _
      _ = s * fRadius F (initCoords (by decide) x) + t * fRadius F (initCoords (by decide) y) := by
          rw [fRadius_smul hF_comp hF_conv h0 hs, fRadius_smul hF_comp hF_conv h0 ht]
      _ ≤ s * (1 - lastCoord (by decide) x / 3) + t * (1 - lastCoord (by decide) y / 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hs) (mul_le_mul_of_nonneg_left hy.2.2 ht)
      _ = 1 - (s * lastCoord (by decide) x + t * lastCoord (by decide) y) / 3 := by
          have : s + t = 1 := hst
          nlinarith
  constructor
  · intro hu
    rw [mountain_def] at hu
    refine convexHull_min ?_ hS_conv hu
    rintro x (rfl | ⟨w, hwF, rfl⟩)
    · simp only [S, Set.mem_ofPred_eq, mem_mountainTriangle_iff, toRadHeight_apply, apex,
        initCoords_appendCoord, lastCoord_appendCoord, fRadius_zero (interior_subset h0)]
      norm_num
    · simp only [S, Set.mem_ofPred_eq, mem_mountainTriangle_iff, toRadHeight_apply,
        initCoords_embedFloor, lastCoord_embedFloor]
      refine ⟨fRadius_nonneg _ _, le_rfl, ?_⟩
      simpa using (fRadius_le_one_iff hF_comp hF_conv h0).mpr hwF
  · intro hu
    simp only [mem_mountainTriangle_iff, toRadHeight_apply] at hu
    set h := lastCoord (by decide) u
    have hh0 : 0 ≤ h := hu.2.1
    have h1h : 0 ≤ 1 - h / 3 := le_trans hu.1 hu.2.2
    have hw_smul : initCoords (by decide) u ∈ (1 - h / 3) • F :=
      (mem_smul_iff_fRadius_le hF_comp hF_conv h0 h1h).mpr hu.2.2
    rcases hw_smul with ⟨v, hvF, hvu⟩
    dsimp only at hvu
    have hu_eq : u = (h / 3) • apex + (1 - h / 3) • embedFloor (by decide) v := by
      apply (splitLastEquiv (by decide : 1 ≤ 3)).injective
      apply Prod.ext
      · simp only [splitLastEquiv_apply, initCoords_add, initCoords_smul, apex,
          initCoords_appendCoord, smul_zero, zero_add, initCoords_embedFloor, hvu]
      · simp only [splitLastEquiv_apply, lastCoord_add, lastCoord_smul, apex,
          lastCoord_appendCoord, lastCoord_embedFloor, mul_zero, add_zero]
        change h = h / 3 * 3
        ring
    rw [mountain_def, hu_eq]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr ⟨v, hvF, rfl⟩))
      (by linarith) h1h (by ring)

/-- Volume and pushforward law of the canonical unit mountain `Mountain F (0, 0, 3)` under
`(fRadius F ∘ initCoords, lastCoord)`. -/
theorem map_toRadHeight_canonicalMountain {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F) :
    volume (Mountain (d := 3) (by decide) F (appendCoord (by decide) 0 3)) = 1 ∧
      Measure.map (toRadHeight F)
        (uniformMeasureOn (Mountain (d := 3) (by decide) F (appendCoord (by decide) 0 3))) =
        g2Measure := by
  obtain ⟨hF_comp, hF_conv, _⟩ := (isValidFloor_def _ _).mp hF
  set M := Mountain (d := 3) (by decide) F (appendCoord (by decide) 0 3)
  set P3 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | initCoords (by decide) u ∈ F ∧ lastCoord (by decide) u ∈ Set.Icc (0 : ℝ) 3}
  have hmeas := (continuous_toRadHeight hF_comp hF_conv h0).measurable
  have hM_eq : M = toRadHeight F ⁻¹' mountainTriangle ∩ P3 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, P3, Set.mem_ofPred_eq, Set.mem_Icc]
    rw [mem_canonicalMountain_iff hF_comp hF_conv h0 u]
    constructor
    · intro hu
      rw [mem_mountainTriangle_iff, toRadHeight_apply] at hu
      refine ⟨hu, (fRadius_le_one_iff hF_comp hF_conv h0).mp (by linarith [hu.2.1, hu.2.2]),
        hu.2.1, by linarith [hu.1, hu.2.2]⟩
    · exact fun h => h.1
  have hmap : Measure.map (toRadHeight F) (volume.restrict M) = g2Measure := by
    ext s hs
    rw [Measure.map_apply hmeas hs, hM_eq, Measure.restrict_apply (hmeas hs),
      ← Set.inter_assoc, ← Set.preimage_inter,
      ← Measure.restrict_apply (hmeas (hs.inter measurableSet_mountainTriangle)),
      ← Measure.map_apply hmeas (hs.inter measurableSet_mountainTriangle),
      map_toRadHeight_prism hF h0 3, radialMeasure1D_prod_Icc_eq_withDensity 3,
      withDensity_apply _ (hs.inter measurableSet_mountainTriangle),
      g2Measure_def, withDensity_apply _ hs,
      ← lintegral_indicator (hs.inter measurableSet_mountainTriangle),
      ← lintegral_indicator hs]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s
    · by_cases ht : p ∈ mountainTriangle
      · have hsq : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 3 := by
          exact ⟨⟨ht.1, by linarith [ht.2.1, ht.2.2]⟩, ⟨ht.2.1, by linarith [ht.1, ht.2.2]⟩⟩
        rw [Set.indicator_of_mem (Set.mem_inter hp ht), Set.indicator_of_mem hp,
          Set.indicator_of_mem hsq, g2Density, Set.indicator_of_mem ht]
      · have hnot : p ∉ s ∩ mountainTriangle := fun h => ht h.2
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hp, g2Density,
          Set.indicator_of_notMem ht]
    · have hnot : p ∉ s ∩ mountainTriangle := fun h => hp h.1
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
  have hvol : volume M = 1 := by
    have h1 := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) hmap
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ] at h1
    have := isProbabilityMeasure_g2Measure
    simpa using h1
  refine ⟨hvol, ?_⟩
  rw [uniformMeasureOn_of_volume_eq_one hvol]
  exact hmap

/-! ### Affine reduction and Lemma `lem:relationqes` -/

private noncomputable def shiftFloor3Equiv (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-embedFloor (by decide) x₀)

private noncomputable def shearApex3LinearEquiv (w₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := appendCoord (by decide)
    (initCoords (by decide) u - (lastCoord (by decide) u / 3) • w₀)
    (lastCoord (by decide) u)
  invFun u := appendCoord (by decide)
    (initCoords (by decide) u + (lastCoord (by decide) u / 3) • w₀)
    (lastCoord (by decide) u)
  left_inv u := by
    simp only [initCoords_appendCoord, lastCoord_appendCoord, sub_add_cancel, appendCoord_init_last]
  right_inv u := by
    simp only [initCoords_appendCoord, lastCoord_appendCoord, add_sub_cancel_right,
      appendCoord_init_last]
  map_add' u v := by
    apply (splitLastEquiv (by decide : 1 ≤ 3)).injective
    apply Prod.ext
    · simp only [splitLastEquiv_apply, initCoords_add, initCoords_appendCoord, lastCoord_add]
      rw [add_div, add_smul]
      abel
    · simp only [splitLastEquiv_apply, lastCoord_add, lastCoord_appendCoord]
  map_smul' c u := by
    apply (splitLastEquiv (by decide : 1 ≤ 3)).injective
    apply Prod.ext
    · simp only [splitLastEquiv_apply, initCoords_smul, initCoords_appendCoord, lastCoord_smul,
        RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]
    · simp only [splitLastEquiv_apply, lastCoord_smul, lastCoord_appendCoord, RingHom.id_apply]

private theorem qFloor_ge_of_pushforward {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin 2))}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {μ : Measure (ℝ × ℝ)}
    (hF : IsValidFloor (d := 3) (by decide) F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F)
    (hK_vol : volume K = 1)
    (hmap : Measure.map (toRadHeight F) (uniformMeasureOn K) = μ) :
    (Measure.pi (fun _ : Fin n => μ)).real {p | IsValid2DChain p} ≤
      QFloor (d := 3) (by decide) F K n := by
  obtain ⟨hF_comp, hF_conv, _⟩ := (isValidFloor_def _ _).mp hF
  have : IsProbabilityMeasure (uniformMeasureOn K) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [hK_vol]; simp) (by rw [hK_vol]; simp)
  have hmeas := (continuous_toRadHeight hF_comp hF_conv h0).measurable
  have : IsProbabilityMeasure μ := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hpi_map : Measure.map (fun (u : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) =>
      toRadHeight F (u i)) (Measure.pi (fun _ : Fin n => uniformMeasureOn K)) =
      Measure.pi (fun _ : Fin n => μ) := by
    rw [Measure.pi_map_pi (fun _ => hmeas.aemeasurable)]
    congr 1; funext _; exact hmap
  rw [QFloor_def, Q_def, Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hmeas_pi : Measurable (fun (u : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) =>
      toRadHeight F (u i)) :=
    measurable_pi_iff.mpr fun i => hmeas.comp (measurable_pi_apply i)
  rw [← hpi_map, Measure.map_apply hmeas_pi (measurableSet_isValid2DChain n)]
  refine measure_mono fun u hu => ?_
  exact lem_boundsg_repaired hF h0 hu

/-- Repaired Lemma `lem:relationqes` (`arkiv_version.tex:917-922`): for every valid 2D floor `F`,
every unit mountain `M` with floor `F`, and all `n ≥ 0`,
`Q_P(n) ≥ beta1 n` and `Q_M(n) ≥ beta2 n`. -/
theorem lem_relationqes {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsUnitMountain (d := 3) (by decide) F M) (n : ℕ) :
    beta1 n ≤ QFloor (d := 3) (by decide) F (UnitPrism (d := 3) (by decide) F) n ∧
      beta2 n ≤ QFloor (d := 3) (by decide) F M n := by
  obtain ⟨hF_comp, hF_conv, hF_vol⟩ := (isValidFloor_def _ _).mp hF
  obtain ⟨x₀, hx₀⟩ := floor_interior_nonempty hF
  let F' : Set (EuclideanSpace ℝ (Fin 2)) := (fun w => -x₀ + w) '' F
  have hF'_valid : IsValidFloor (d := 3) (by decide) F' := by
    rw [isValidFloor_def]
    refine ⟨hF_comp.image (continuous_const.add continuous_id), hF_conv.translate (-x₀), ?_⟩
    have hpre : F' = (fun w => w + x₀) ⁻¹' F := by
      ext w; simp only [F', Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa [add_comm] using hy,
        fun hw => ⟨w + x₀, hw, by abel⟩⟩
    rw [hpre, measure_preimage_add_right, hF_vol]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F' := by
    let hhomeo : Homeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      Homeomorph.addLeft (-x₀)
    have himg : F' = hhomeo '' F := rfl
    rw [himg, ← hhomeo.image_interior]
    exact ⟨x₀, hx₀, by simp [hhomeo]⟩
  let Φ := shiftFloor3Equiv x₀
  have hΦ_apply : ∀ u : EuclideanSpace ℝ (Fin 3), Φ u = -embedFloor (by decide) x₀ + u := by
    intro u; simp [Φ, shiftFloor3Equiv, vadd_eq_add]
  have hΦ_floor : Φ '' (embedFloor (by decide) '' F) = embedFloor (by decide) '' F' := by
    have hΦ_embed : ∀ w : EuclideanSpace ℝ (Fin 2),
        Φ (embedFloor (by decide) w) = embedFloor (by decide) (-x₀ + w) := fun w => by
      apply (splitLastEquiv (by decide : 1 ≤ 3)).injective
      rw [hΦ_apply, splitLastEquiv_apply, splitLastEquiv_apply]
      apply Prod.ext
      · simp only [initCoords_add, initCoords_neg, initCoords_embedFloor]
      · simp only [lastCoord_add, lastCoord_neg, lastCoord_embedFloor, neg_zero, add_zero]
    ext y; simp only [Set.mem_image, F']
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨-x₀ + w, ⟨w, hw, rfl⟩, (hΦ_embed w).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨embedFloor (by decide) w, ⟨w, hw, rfl⟩, hΦ_embed w⟩
  constructor
  · have hP'_eq : Φ '' UnitPrism (d := 3) (by decide) F = UnitPrism (d := 3) (by decide) F' := by
      ext y; simp only [Set.mem_image, mem_unitPrism_iff, F']
      constructor
      · rintro ⟨u, ⟨huF, huH⟩, rfl⟩
        refine ⟨⟨initCoords (by decide) u, huF, ?_⟩, ?_⟩
        · simp [hΦ_apply, initCoords_add, initCoords_neg, initCoords_embedFloor]
        · simpa [hΦ_apply, lastCoord_add, lastCoord_neg, lastCoord_embedFloor] using huH
      · rintro ⟨⟨w, hwF, hw_eq⟩, hyH⟩
        refine ⟨embedFloor (by decide) x₀ + y, ⟨?_, ?_⟩, ?_⟩
        · have : initCoords (by decide) (embedFloor (by decide) x₀ + y) = w := by
            rw [initCoords_add, initCoords_embedFloor, ← hw_eq, add_neg_cancel_left]
          rwa [this]
        · simpa [lastCoord_add, lastCoord_embedFloor] using hyH
        · simp [hΦ_apply]
    obtain ⟨hvolP', hmapP'⟩ := map_toRadHeight_unitPrism hF'_valid h0_mem
    have hQ_eq : QFloor (d := 3) (by decide) F (UnitPrism (d := 3) (by decide) F) n =
        QFloor (d := 3) (by decide) F' (UnitPrism (d := 3) (by decide) F') n := by
      rw [QFloor_def, QFloor_def]
      have hsym := Q_image_affineEquiv (n := n) Φ.symm
        (K := UnitPrism (d := 3) (by decide) F')
        (F_emb := embedFloor (by decide) '' F')
        (by rw [hvolP']; simp) (by rw [hvolP']; simp)
      have hpreP : Φ.symm '' UnitPrism (d := 3) (by decide) F' =
          UnitPrism (d := 3) (by decide) F := by
        rw [← hP'_eq, ← Set.image_comp]; simp
      have hpreF : Φ.symm '' (embedFloor (by decide) '' F') =
          embedFloor (by decide) '' F := by
        rw [← hΦ_floor, ← Set.image_comp]; simp
      rw [hpreP, hpreF] at hsym
      exact hsym
    rw [hQ_eq, beta1_def]
    exact qFloor_ge_of_pushforward hF'_valid h0_mem hvolP' hmapP'
  · obtain ⟨z, hz3, rfl⟩ := (isUnitMountain_def _ _ _).mp hM
    let z' : EuclideanSpace ℝ (Fin 3) := Φ z
    let Ψ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (shearApex3LinearEquiv (initCoords (by decide) z')).toAffineEquiv
    let Θ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := Φ.trans Ψ
    have hz'_last : lastCoord (by decide) z' = 3 := by
      simpa [z', hΦ_apply, lastCoord_add, lastCoord_neg, lastCoord_embedFloor] using hz3
    have hΨ_apex : Ψ z' = appendCoord (by decide) 0 3 := by
      change appendCoord (by decide)
        (initCoords (by decide) z' - (lastCoord (by decide) z' / 3) • initCoords (by decide) z')
        (lastCoord (by decide) z') = appendCoord (by decide) 0 3
      rw [hz'_last]; norm_num
    have hΨ_embed : ∀ w : EuclideanSpace ℝ (Fin 2),
        Ψ (embedFloor (by decide) w) = embedFloor (by decide) w := fun w => by
      change appendCoord (by decide : 1 ≤ 3)
        (initCoords (by decide : 1 ≤ 3) (embedFloor (by decide : 1 ≤ 3) w) -
          (lastCoord (by decide : 1 ≤ 3) (embedFloor (by decide : 1 ≤ 3) w) / 3) •
            initCoords (by decide : 1 ≤ 3) z')
        (lastCoord (by decide : 1 ≤ 3) (embedFloor (by decide : 1 ≤ 3) w)) =
        embedFloor (by decide : 1 ≤ 3) w
      simp [initCoords_embedFloor, lastCoord_embedFloor]
    have hΨ_floor : Ψ '' (embedFloor (by decide) '' F') = embedFloor (by decide) '' F' := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (hΨ_embed w).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨embedFloor (by decide) w, ⟨w, hw, rfl⟩, hΨ_embed w⟩
    have hΘ_floor : Θ '' (embedFloor (by decide) '' F) = embedFloor (by decide) '' F' := by
      rw [show Θ '' (embedFloor (by decide) '' F) =
          Ψ '' (Φ '' (embedFloor (by decide) '' F)) by ext; simp [Θ], hΦ_floor, hΨ_floor]
    have hΘ_M : Θ '' Mountain (d := 3) (by decide) F z =
        Mountain (d := 3) (by decide) F' (appendCoord (by decide) 0 3) := by
      rw [mountain_def, mountain_def]
      have himg : Θ '' convexHull ℝ ({z} ∪ embedFloor (by decide : 1 ≤ 3) '' F) =
          convexHull ℝ (Θ '' ({z} ∪ embedFloor (by decide : 1 ≤ 3) '' F)) :=
        Θ.toAffineMap.image_convexHull ({z} ∪ embedFloor (by decide : 1 ≤ 3) '' F)
      rw [himg, Set.image_union, Set.image_singleton, hΘ_floor]
      have hΘz : Θ z = appendCoord (by decide) 0 3 := by simpa [Θ, z'] using hΨ_apex
      rw [hΘz]
    obtain ⟨hvolM', hmapM'⟩ := map_toRadHeight_canonicalMountain hF'_valid h0_mem
    have hQ_eq : QFloor (d := 3) (by decide) F (Mountain (d := 3) (by decide) F z) n =
        QFloor (d := 3) (by decide) F'
          (Mountain (d := 3) (by decide) F' (appendCoord (by decide) 0 3)) n := by
      rw [QFloor_def, QFloor_def]
      have hsym := Q_image_affineEquiv (n := n) Θ.symm
        (K := Mountain (d := 3) (by decide) F' (appendCoord (by decide) 0 3))
        (F_emb := embedFloor (by decide) '' F')
        (by rw [hvolM']; simp) (by rw [hvolM']; simp)
      have hpreM : Θ.symm '' Mountain (d := 3) (by decide) F' (appendCoord (by decide) 0 3) =
          Mountain (d := 3) (by decide) F z := by
        rw [← hΘ_M, ← Set.image_comp]; simp
      have hpreF : Θ.symm '' (embedFloor (by decide) '' F') =
          embedFloor (by decide) '' F := by
        rw [← hΘ_floor, ← Set.image_comp]; simp
      rw [hpreM, hpreF] at hsym
      exact hsym
    rw [hQ_eq, beta2_def]
    exact qFloor_ge_of_pushforward hF'_valid h0_mem hvolM' hmapM'

/-! ### Counterexample to the literal statement of Lemma `lem:relationqes` (`n = 2`) -/

private theorem in2DConvexPositionWithBase_of_nonCollinear {p : Fin 2 → ℝ × ℝ}
    (hdet : ((p 0).1 - 1) * (p 1).2 ≠ ((p 1).1 - 1) * (p 0).2) :
    In2DConvexPositionWithBase p := by
  rw [in2DConvexPositionWithBase_def]
  dsimp only
  intro k
  set pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    Fin.cons (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun i => WithLp.toLp 2 ![(p i).1, (p i).2])
  have hpts_closed : IsClosed (convexHull ℝ (Set.range pts)) :=
    (isCompact_convexHull_of_isCompact (isCompact_range continuous_of_discreteTopology)).isClosed
  have hmem : pts k ∈ convexHull ℝ (Set.range pts) := subset_convexHull ℝ _ ⟨k, rfl⟩
  rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 2) (convex_convexHull ℝ _)
    hpts_closed hmem]
  have h_of_sep : ∀ (v : EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 3, j ≠ k → ⟪v, pts j⟫ < ⟪v, pts k⟫) →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
        ∀ y ∈ convexHull ℝ (Set.range pts), ⟪u, y⟫ ≤ ⟪u, pts k⟫ := by
    intro v hlt
    have hv_ne : v ≠ 0 := by
      intro hv0
      have j_ne : ∃ j : Fin 3, j ≠ k := by
        fin_cases k
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases j_ne with ⟨j, hjk⟩
      have := hlt j hjk
      simp [hv0] at this
    have hle : ∀ j : Fin 3, ⟪v, pts j⟫ ≤ ⟪v, pts k⟫ := fun j => by
      by_cases hjk : j = k
      · subst hjk; exact le_rfl
      · exact le_of_lt (hlt j hjk)
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | ⟪v, y⟫ ≤ ⟪v, pts k⟫} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc s * ⟪v, a⟫ + t * ⟪v, b⟫ ≤ s * ⟪v, pts k⟫ + t * ⟪v, pts k⟫ :=
            add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
        _ = (s + t) * ⟪v, pts k⟫ := by ring
        _ = ⟪v, pts k⟫ := by rw [hst, one_mul]
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)], ?_⟩
    intro y hy
    have hvy : ⟪v, y⟫ ≤ ⟪v, pts k⟫ :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; exact hle j) hconv hy
    simp only [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left hvy (inv_nonneg.mpr (norm_nonneg v))
  have hinner2 : ∀ (a b x y : ℝ),
      ⟪(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![x, y]⟫ =
        a * x + b * y := by
    intro a b x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpts0 : pts 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
  have hpts1 : pts 1 = WithLp.toLp 2 ![(p 0).1, (p 0).2] := rfl
  have hpts2 : pts 2 = WithLp.toLp 2 ![(p 1).1, (p 1).2] := rfl
  set D : ℝ := ((p 0).1 - 1) * (p 1).2 - ((p 1).1 - 1) * (p 0).2
  have hD : D ≠ 0 := sub_ne_zero.mpr hdet
  rcases lt_or_gt_of_ne hD with hDneg | hDpos
  · fin_cases k
    · apply h_of_sep (WithLp.toLp 2 ![(p 1).2 - (p 0).2, (p 0).1 - (p 1).1])
      intro j hj; fin_cases j
      · exact (hj rfl).elim
      · change ⟪_, pts 1⟫ < ⟪_, pts 0⟫; rw [hpts1, hpts0, hinner2, hinner2]; linarith
      · change ⟪_, pts 2⟫ < ⟪_, pts 0⟫; rw [hpts2, hpts0, hinner2, hinner2]; linarith
    · apply h_of_sep (WithLp.toLp 2 ![-(p 1).2, (p 1).1 - 1])
      intro j hj; fin_cases j
      · change ⟪_, pts 0⟫ < ⟪_, pts 1⟫; rw [hpts0, hpts1, hinner2, hinner2]; linarith
      · exact (hj rfl).elim
      · change ⟪_, pts 2⟫ < ⟪_, pts 1⟫; rw [hpts2, hpts1, hinner2, hinner2]; linarith
    · apply h_of_sep (WithLp.toLp 2 ![(p 0).2, 1 - (p 0).1])
      intro j hj; fin_cases j
      · change ⟪_, pts 0⟫ < ⟪_, pts 2⟫; rw [hpts0, hpts2, hinner2, hinner2]; linarith
      · change ⟪_, pts 1⟫ < ⟪_, pts 2⟫; rw [hpts1, hpts2, hinner2, hinner2]; linarith
      · exact (hj rfl).elim
  · fin_cases k
    · apply h_of_sep (WithLp.toLp 2 ![(p 0).2 - (p 1).2, (p 1).1 - (p 0).1])
      intro j hj; fin_cases j
      · exact (hj rfl).elim
      · change ⟪_, pts 1⟫ < ⟪_, pts 0⟫; rw [hpts1, hpts0, hinner2, hinner2]; linarith
      · change ⟪_, pts 2⟫ < ⟪_, pts 0⟫; rw [hpts2, hpts0, hinner2, hinner2]; linarith
    · apply h_of_sep (WithLp.toLp 2 ![(p 1).2, 1 - (p 1).1])
      intro j hj; fin_cases j
      · change ⟪_, pts 0⟫ < ⟪_, pts 1⟫; rw [hpts0, hpts1, hinner2, hinner2]; linarith
      · exact (hj rfl).elim
      · change ⟪_, pts 2⟫ < ⟪_, pts 1⟫; rw [hpts2, hpts1, hinner2, hinner2]; linarith
    · apply h_of_sep (WithLp.toLp 2 ![-(p 0).2, (p 0).1 - 1])
      intro j hj; fin_cases j
      · change ⟪_, pts 0⟫ < ⟪_, pts 2⟫; rw [hpts0, hpts2, hinner2, hinner2]; linarith
      · change ⟪_, pts 1⟫ < ⟪_, pts 2⟫; rw [hpts1, hpts2, hinner2, hinner2]; linarith
      · exact (hj rfl).elim

/-- Counterexample to the literal statement of Lemma `lem:relationqes`
(`arkiv_version.tex:915-920`): under unconstrained 2D convex position, the `n = 2` probability
under `g2Measure` equals `1`, strictly exceeding `Q_M(2) < 1` for the unit mountain `M` over
`[-1/2, 1/2]^2`. -/
theorem counterexample_lem_relationqes_literal :
    let M₀ := Mountain (d := 3) (by decide) unitSquareFloor (appendCoord (by decide) 0 3)
    IsValidFloor (d := 3) (by decide) unitSquareFloor ∧
    IsUnitMountain (d := 3) (by decide) unitSquareFloor M₀ ∧
    (Measure.pi (fun _ : Fin 2 => g2Measure)).real
      {p : Fin 2 → ℝ × ℝ | In2DConvexPositionWithBase p} = 1 ∧
    QFloor (d := 3) (by decide) unitSquareFloor M₀ 2 < 1 := by
  dsimp only
  set M₀ := Mountain (d := 3) (by decide) unitSquareFloor (appendCoord (by decide) 0 3)
  have := isProbabilityMeasure_g2Measure
  refine ⟨isValidFloor_unitSquareFloor, (isUnitMountain_def _ _ _).mpr
    ⟨appendCoord (by decide) 0 3, lastCoord_appendCoord _ 0 3, rfl⟩, ?_, ?_⟩
  · set S : Set (Fin 2 → ℝ × ℝ) := {p | In2DConvexPositionWithBase p}
    set B : Set (Fin 2 → ℝ × ℝ) := {p | ((p 0).1 - 1) * (p 1).2 = ((p 1).1 - 1) * (p 0).2}
    have hB_meas : MeasurableSet B :=
      (isClosed_eq
        (((continuous_fst.comp (continuous_apply 0)).sub continuous_const).mul
          (continuous_snd.comp (continuous_apply 1)))
        (((continuous_fst.comp (continuous_apply 1)).sub continuous_const).mul
          (continuous_snd.comp (continuous_apply 0)))).measurableSet
    have hB_null : (Measure.pi (fun _ : Fin 2 => g2Measure)) B = 0 := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ × ℝ) (0 : Fin 2)
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => g2Measure) (0 : Fin 2)
      have he_eq : Measure.map e (Measure.pi (fun _ : Fin 2 => g2Measure)) =
          g2Measure.prod (Measure.pi (fun _ : Fin 1 => g2Measure)) := hmp.map_eq
      have hpre : B = e ⁻¹' {q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) |
          (q.1.1 - 1) * (q.2 0).2 = ((q.2 0).1 - 1) * q.1.2} := by
        ext p; rfl
      rw [hpre, ← e.measurableEmbedding.map_apply, he_eq]
      have hmeas_q : MeasurableSet {q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) |
          (q.1.1 - 1) * (q.2 0).2 = ((q.2 0).1 - 1) * q.1.2} :=
        (isClosed_eq
          (((continuous_fst.comp continuous_fst).sub continuous_const).mul
            (continuous_snd.comp ((continuous_apply 0).comp continuous_snd)))
          (((continuous_fst.comp ((continuous_apply 0).comp continuous_snd)).sub
            continuous_const).mul
            (continuous_snd.comp continuous_fst))).measurableSet
      rw [Measure.prod_apply hmeas_q]
      have hslice : ∀ x ∈ openTriangle,
          (Measure.pi (fun _ : Fin 1 => g2Measure))
            (Prod.mk x ⁻¹' {q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) |
              (q.1.1 - 1) * (q.2 0).2 = ((q.2 0).1 - 1) * q.1.2}) = 0 := by
        intro x hx
        have hvol_line : volume {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2} = 0 := by
          have hmeas_l : MeasurableSet {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2} :=
            (isClosed_eq (continuous_const.mul continuous_snd)
              ((continuous_fst.sub continuous_const).mul continuous_const)).measurableSet
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_l]
          have hrow : ∀ y₂ : ℝ,
              volume ((fun y₁ : ℝ => (y₁, y₂)) ⁻¹'
                {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2}) = 0 := by
            intro y₂
            have hsub : (fun y₁ : ℝ => (y₁, y₂)) ⁻¹'
                {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2} ⊆
                {1 + (x.1 - 1) * y₂ / x.2} := by
              intro y₁ hy₁
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hy₁ ⊢
              have hx2_ne : x.2 ≠ 0 := ne_of_gt hx.2.1
              field_simp [hx2_ne]
              linarith
            exact measure_mono_null hsub (measure_singleton _)
          exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_l)).mpr
            (Filter.Eventually.of_forall hrow)
        have hg2_line : g2Measure {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2} = 0 :=
          withDensity_absolutelyContinuous volume g2Density hvol_line
        let e1 := MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)
        have hmp1 : MeasurePreserving e1 (Measure.pi (fun _ : Fin 1 => g2Measure)) g2Measure :=
          measurePreserving_funUnique g2Measure (Fin 1)
        have hpre1 : Prod.mk x ⁻¹' {q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) |
              (q.1.1 - 1) * (q.2 0).2 = ((q.2 0).1 - 1) * q.1.2} =
            e1 ⁻¹' {y : ℝ × ℝ | (x.1 - 1) * y.2 = (y.1 - 1) * x.2} := by
          ext r; rfl
        rw [hpre1, ← e1.measurableEmbedding.map_apply, hmp1.map_eq, hg2_line]
      have hae : ∀ᵐ x ∂g2Measure,
          (Measure.pi (fun _ : Fin 1 => g2Measure))
            (Prod.mk x ⁻¹' {q : (ℝ × ℝ) × (Fin 1 → ℝ × ℝ) |
              (q.1.1 - 1) * (q.2 0).2 = ((q.2 0).1 - 1) * q.1.2}) = 0 := by
        have hopen_ae : ∀ᵐ x ∂g2Measure, x ∈ openTriangle := by
          rw [ae_iff]; exact g2Measure_compl_openTriangle
        exact hopen_ae.mono hslice
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_q)).mpr hae
    have hsub : Bᶜ ⊆ S := fun p hp => in2DConvexPositionWithBase_of_nonCollinear hp
    have hS_one : (Measure.pi (fun _ : Fin 2 => g2Measure)) S = 1 := by
      apply le_antisymm
      · exact prob_le_one
      · calc (1 : ℝ≥0∞) = (Measure.pi (fun _ : Fin 2 => g2Measure)) Bᶜ := by
              rw [measure_compl hB_meas (measure_ne_top _ _), measure_univ, hB_null, tsub_zero]
          _ ≤ (Measure.pi (fun _ : Fin 2 => g2Measure)) S := measure_mono hsub
    rw [Measure.real, hS_one]
    simp
  · obtain ⟨hcomp, hconv, _⟩ := (isValidFloor_def _ _).mp isValidFloor_unitSquareFloor
    obtain ⟨hvolM₀, _⟩ := map_toRadHeight_canonicalMountain isValidFloor_unitSquareFloor
      zero_mem_interior_unitSquareFloor
    have : IsProbabilityMeasure (uniformMeasureOn M₀) :=
      isProbabilityMeasure_uniformMeasureOn (by rw [hvolM₀]; simp) (by rw [hvolM₀]; simp)
    have hz0_int : counterexampleZ0 ∈ interior M₀ := by
      have hopen : IsOpen (toRadHeight unitSquareFloor ⁻¹' openTriangle) :=
        isOpen_openTriangle.preimage (continuous_toRadHeight hcomp hconv
          zero_mem_interior_unitSquareFloor)
      have hsub : toRadHeight unitSquareFloor ⁻¹' openTriangle ⊆ M₀ := fun u hu =>
        (mem_canonicalMountain_iff hcomp hconv zero_mem_interior_unitSquareFloor u).mpr
          (openTriangle_subset_mountainTriangle hu)
      have hz0_mem : counterexampleZ0 ∈ toRadHeight unitSquareFloor ⁻¹' openTriangle := by
        simp only [Set.mem_preimage, mem_openTriangle_iff, toRadHeight_apply,
          fRadius_unitSquareFloor, initCoords_apply, lastCoord_apply, counterexampleZ0_def]
        norm_num
      exact interior_maximal hsub hopen hz0_mem
    have hz1_int : counterexampleZ1 ∈ interior M₀ := by
      have hopen : IsOpen (toRadHeight unitSquareFloor ⁻¹' openTriangle) :=
        isOpen_openTriangle.preimage (continuous_toRadHeight hcomp hconv
          zero_mem_interior_unitSquareFloor)
      have hsub : toRadHeight unitSquareFloor ⁻¹' openTriangle ⊆ M₀ := fun u hu =>
        (mem_canonicalMountain_iff hcomp hconv zero_mem_interior_unitSquareFloor u).mpr
          (openTriangle_subset_mountainTriangle hu)
      have hz1_mem : counterexampleZ1 ∈ toRadHeight unitSquareFloor ⁻¹' openTriangle := by
        simp only [Set.mem_preimage, mem_openTriangle_iff, toRadHeight_apply,
          fRadius_unitSquareFloor, initCoords_apply, lastCoord_apply, counterexampleZ1_def]
        norm_num
      exact interior_maximal hsub hopen hz1_mem
    set E : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
      {u | InConvexPositionWithFloor (embedFloor (by decide) '' unitSquareFloor) u}
    have hE_closed : IsClosed E :=
      isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 3)
        (hcomp.image (continuous_embedFloor _))
    have hu0_mem : ![counterexampleZ0, counterexampleZ1] ∈ Eᶜ :=
      counterexample_lem_boundsg_literal.2.2.2.2.2
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior counterexampleZ0 hz0_int
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior counterexampleZ1 hz1_int
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl
      ![counterexampleZ0, counterexampleZ1] hu0_mem
    set r : ℝ := min (min r₀ r₁) r₂
    have hr_pos : 0 < r := lt_min (lt_min hr₀ hr₁) hr₂
    have hbox_sub : Set.pi Set.univ (fun i : Fin 2 =>
        Metric.ball (![counterexampleZ0, counterexampleZ1] i) r) ⊆ Eᶜ := by
      intro u hu
      apply hball₂
      rw [Metric.mem_ball, dist_pi_lt_iff hr₂]
      intro i
      exact lt_of_lt_of_le (hu i trivial) (min_le_right _ _)
    have hball₀_sub : Metric.ball counterexampleZ0 r ⊆ M₀ :=
      (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))).trans
        (hball₀.trans interior_subset)
    have hball₁_sub : Metric.ball counterexampleZ1 r ⊆ M₀ :=
      (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))).trans
        (hball₁.trans interior_subset)
    have hpos_compl : 0 < (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) Eᶜ := by
      calc (0 : ℝ≥0∞)
          < ∏ i : Fin 2, uniformMeasureOn M₀
              (Metric.ball (![counterexampleZ0, counterexampleZ1] i) r) := by
            rw [Fin.prod_univ_two]
            refine ENNReal.mul_pos ?_ ?_
            · rw [uniformMeasureOn_of_volume_eq_one hvolM₀,
                Measure.restrict_apply Metric.isOpen_ball.measurableSet]
              change volume (Metric.ball counterexampleZ0 r ∩ M₀) ≠ 0
              rw [Set.inter_eq_left.mpr hball₀_sub]
              exact ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨counterexampleZ0,
                Metric.mem_ball_self hr_pos⟩)
            · rw [uniformMeasureOn_of_volume_eq_one hvolM₀,
                Measure.restrict_apply Metric.isOpen_ball.measurableSet]
              change volume (Metric.ball counterexampleZ1 r ∩ M₀) ≠ 0
              rw [Set.inter_eq_left.mpr hball₁_sub]
              exact ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨counterexampleZ1,
                Metric.mem_ball_self hr_pos⟩)
        _ = (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀))
              (Set.pi Set.univ fun i : Fin 2 =>
                Metric.ball (![counterexampleZ0, counterexampleZ1] i) r) :=
            (Measure.pi_pi _ _).symm
        _ ≤ (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) Eᶜ := measure_mono hbox_sub
    have hlt_one : (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) E < 1 := by
      have hsum := measure_add_measure_compl hE_closed.measurableSet
        (μ := Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀))
      rw [measure_univ] at hsum
      have hne : (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) E ≠ 1 := by
        intro h1
        rw [h1] at hsum
        have : (Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) Eᶜ = 0 := by
          have := (ENNReal.add_right_inj (a := (1 : ℝ≥0∞)) (by simp)).mp (by simpa using hsum)
          exact this
        exact ne_of_gt hpos_compl this
      exact lt_of_le_of_ne prob_le_one hne
    rw [QFloor_def, Q_def, Measure.real]
    have h1 : ENNReal.toReal ((Measure.pi (fun _ : Fin 2 => uniformMeasureOn M₀)) E) <
        ENNReal.toReal 1 := ENNReal.toReal_strict_mono (by simp) hlt_one
    simpa using h1

end

end Papers.arxiv_2411_08456
