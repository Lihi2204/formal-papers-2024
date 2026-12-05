module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2411_16441.SingleTurn
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Typical-Intersection Angle Law and Exclusion Measure Kernel (Section 4)

This module formalizes the angular geometry of Section 4
(`sections/04_typical_intersection_distribution.tex`) of `arXiv:2411.16441v3`:

1. **Lemma 4.1 (`lem:angle-law`, `eq:angle-density`)**:
   - Jacobian determinant identity `det_offsetMatrix` / `abs_det_offsetMatrix` for the map from
     intersection coordinates to signed offsets of two lines with directions $\alpha_1, \alpha_2$,
     together with the 2D Lebesgue change-of-variables formula `volume_lineIntersection_preimage`
     connecting `offsetMatrix` to `lineIntersection`.
   - Cyclic intersection angle `cyclicPairAngle`, product-intensity evaluation
     `def1PlpIntensity_prod_inter_angle`, Slivnyak–Mecke expected intersection-pair count
     `plp_expected_intersectionPairs_angle`, and the Palm / Campbell ratio derivation
     `lemma4_1_palm_angle_law` of `intersectionAngleMeasure` directly from
     `IsPlanarPoissonLineProcess`.
   - Normalization `integral_sin_zero_pi`, `integral_half_sin_zero_pi`, acute intersection angle
     measure `acuteIntersectionAngleMeasure`, pushforward `lemma4_1_acuteAngle_map`, law
     `lemma4_1_acuteAngle_hasLaw`, and interval density extraction `lemma4_1_angle_density`.
2. **Proposition 4.3 Exclusion Measure Kernel (`eq:Mtheta`, `eq:simple-upper-bound`)**:
   - `intersectionExclusionMeasure t θ = 4 * t * (sin (θ / 2) + cos (θ / 2))`, exact integral
     evaluation `integral_max_abs_sin_eq` / `two_mul_integral_max_abs_sin_eq_exclusionMeasure`,
     and worst-case angular bound `intersectionExclusionMeasure_le` ($M(t, \theta) \le 4\sqrt{2}t$).
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Lemma 4.1: Intersection-Angle Jacobian and Acute Angle Law -/

/-- Linear matrix mapping intersection coordinates $(x, y) \in \mathbb{R}^2$ to the signed offsets
$(p_1, p_2) = (-x\sin\alpha_1 + y\cos\alpha_1,\; -x\sin\alpha_2 + y\cos\alpha_2)$ of two lines
with direction angles $\alpha_1, \alpha_2$ (proof of Lemma 4.1). -/
noncomputable def offsetMatrix (α₁ α₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sin α₁, cos α₁; -sin α₂, cos α₂]

theorem det_offsetMatrix (α₁ α₂ : ℝ) :
    (offsetMatrix α₁ α₂).det = sin (α₂ - α₁) := by
  rw [offsetMatrix, Matrix.det_fin_two_of, sin_sub]
  ring

/-- The Jacobian determinant of the change of variables between intersection coordinates and
signed offsets of two lines with direction angles $\alpha_1, \alpha_2$ equals
$|\sin(\alpha_2 - \alpha_1)|$ (proof of Lemma 4.1). -/
theorem abs_det_offsetMatrix (α₁ α₂ : ℝ) :
    |(offsetMatrix α₁ α₂).det| = |sin (α₂ - α₁)| := by
  rw [det_offsetMatrix]

theorem integral_sin_zero_pi : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by
  rw [integral_sin, cos_pi, cos_zero]
  norm_num

theorem integral_half_sin_zero_pi : ∫ θ in (0 : ℝ)..π, (1 / 2) * sin θ = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_zero_pi]
  norm_num

/-- The probability measure on $(0, \pi / 2)$ with density $f_A(a) = \sin a$ for the acute
intersection angle $A = \min(\Theta, \pi - \Theta)$ (Lemma 4.1). -/
noncomputable def acuteIntersectionAngleMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 (π / 2))).withDensity fun a ↦ ENNReal.ofReal (sin a)

theorem acuteIntersectionAngleMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    acuteIntersectionAngleMeasure s =
      ∫⁻ a in s ∩ Ioo 0 (π / 2), ENNReal.ofReal (sin a) ∂volume := by
  rw [acuteIntersectionAngleMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem lintegral_acuteIntersectionAngleMeasure {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂acuteIntersectionAngleMeasure =
      ∫⁻ a in Ioo 0 (π / 2), ENNReal.ofReal (sin a) * f a ∂volume := by
  rw [acuteIntersectionAngleMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem integral_acuteIntersectionAngleMeasure {f : ℝ → ℝ} :
    ∫ a, f a ∂acuteIntersectionAngleMeasure =
      ∫ a in (0 : ℝ)..(π / 2), sin a * f a := by
  rw [acuteIntersectionAngleMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)]
  refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [uIcc_of_le (by positivity)] at ha
  have hnn : 0 ≤ sin a := sin_nonneg_of_mem_Icc ⟨ha.1, by linarith [ha.2, pi_pos]⟩
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]

theorem isProbabilityMeasure_acuteIntersectionAngleMeasure :
    IsProbabilityMeasure acuteIntersectionAngleMeasure := by
  refine ⟨?_⟩
  rw [acuteIntersectionAngleMeasure_apply MeasurableSet.univ, univ_inter]
  have hint : IntegrableOn sin (Ioo 0 (π / 2)) volume :=
    (Continuous.integrableOn_Icc continuous_sin).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ a ∂volume.restrict (Ioo 0 (π / 2)), 0 ≤ sin a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact (sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity), integral_sin, cos_pi_div_two, cos_zero]
  norm_num

/-- Pushforward characterization for Lemma 4.1: folding $\Theta \in (0, \pi)$ via
$\theta \mapsto \min(\theta, \pi - \theta)$ maps `intersectionAngleMeasure` to
`acuteIntersectionAngleMeasure`. -/
theorem lemma4_1_acuteAngle_map :
    intersectionAngleMeasure.map (fun θ ↦ min θ (π - θ)) = acuteIntersectionAngleMeasure := by
  have hm : Measurable (fun θ : ℝ ↦ min θ (π - θ)) := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm hs, intersectionAngleMeasure_apply (hm hs),
    acuteIntersectionAngleMeasure_apply hs]
  have hsplit : Ioo (0 : ℝ) π =ᵐ[volume] Ioo 0 (π / 2) ∪ Ioo (π / 2) π := by
    rw [ae_eq_set]
    have h1 : Ioo (0 : ℝ) π \ (Ioo 0 (π / 2) ∪ Ioo (π / 2) π) ⊆ {π / 2} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt,
        mem_singleton_iff] at hx ⊢
      rcases hx.2.1 with h | h
      · linarith [hx.1.1]
      · rcases hx.2.2 with h' | h'
        · linarith
        · linarith [hx.1.2]
    have h2 : (Ioo (0 : ℝ) (π / 2) ∪ Ioo (π / 2) π) \ Ioo 0 π = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, h1⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot ⟨h0, by linarith [pi_pos]⟩
      · exact hnot ⟨by linarith [pi_pos], h2⟩
    exact ⟨measure_mono_null h1 volume_singleton, by rw [h2, measure_empty]⟩
  have hinter :
      ((fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo 0 π : Set ℝ) =ᵐ[volume]
        ((fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo 0 (π / 2)) ∪
          ((fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo (π / 2) π) := by
    rw [← inter_union_distrib_left]
    exact EventuallyEqSet.rfl.inter hsplit
  have hdisj :
      Disjoint ((fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo 0 (π / 2))
        ((fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo (π / 2) π) := by
    refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    linarith [hx1.2.2, hx2.2.1]
  have hleft_eq :
      (fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo 0 (π / 2) = s ∩ Ioo 0 (π / 2) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨hx, h0, h2⟩ <;>
      refine ⟨?_, h0, h2⟩
    · rwa [min_eq_left (by linarith)] at hx
    · rwa [min_eq_left (by linarith)]
  have hright_eq :
      (fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo (π / 2) π =
        (fun x ↦ π - x) ⁻¹' (s ∩ Ioo 0 (π / 2)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨hx, h1, h2⟩
      rw [min_eq_right (by linarith)] at hx
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, h1, h2⟩
      refine ⟨?_, by linarith, by linarith⟩
      rwa [min_eq_right (by linarith)]
  have hmp : MeasurePreserving (fun x : ℝ ↦ π - x) volume volume :=
    Measure.measurePreserving_sub_left volume π
  have hright_int :
      (∫⁻ θ in (fun θ ↦ min θ (π - θ)) ⁻¹' s ∩ Ioo (π / 2) π,
          ENNReal.ofReal ((1 / 2) * sin θ) ∂volume) =
        ∫⁻ a in s ∩ Ioo 0 (π / 2), ENNReal.ofReal ((1 / 2) * sin a) ∂volume := by
    rw [hright_eq]
    have hcomp := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft π)
      (fun a ↦ ENNReal.ofReal ((1 / 2) * sin a)) (s ∩ Ioo 0 (π / 2))
    simpa [sin_pi_sub] using hcomp
  rw [setLIntegral_congr hinter,
    lintegral_union ((hm hs).inter measurableSet_Ioo) hdisj,
    hleft_eq, hright_int, ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun a ha ↦ ?_
  have hnn : 0 ≤ (1 / 2) * sin a :=
    mul_nonneg (by positivity) (sin_pos_of_pos_of_lt_pi ha.2.1 (by linarith [ha.2.2, pi_pos])).le
  rw [← ENNReal.ofReal_add hnn hnn]
  congr 1
  ring

/-- **Lemma 4.1 (`lem:angle-law`, acute angle)**: If $\Theta$ has the typical-intersection angle
law `intersectionAngleMeasure`, then the acute angle $A = \min(\Theta, \pi - \Theta)$ has density
$f_A(a) = \sin a$ on $(0, \pi / 2)$. -/
theorem lemma4_1_acuteAngle_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Ω → ℝ} (hΘ : HasLaw Θ intersectionAngleMeasure P) :
    HasLaw (fun ω ↦ min (Θ ω) (π - Θ ω)) acuteIntersectionAngleMeasure P := by
  have hm : Measurable (fun θ : ℝ ↦ min θ (π - θ)) := by fun_prop
  have hae : AEMeasurable (fun ω ↦ min (Θ ω) (π - Θ ω)) P :=
    hm.comp_aemeasurable hΘ.aemeasurable
  refine ⟨hae, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hae hs, ← lemma4_1_acuteAngle_map,
    Measure.map_apply hm hs, ← hΘ.map_eq,
    Measure.map_apply_of_aemeasurable hΘ.aemeasurable (hm hs)]
  rfl

private theorem intersectionAngleMeasure_Ioo_eq {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    intersectionAngleMeasure (Ioo a b) = ENNReal.ofReal (∫ θ in a..b, (1 / 2) * sin θ) := by
  rw [intersectionAngleMeasure_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hb)]
  have hint : IntegrableOn (fun θ : ℝ ↦ (1 / 2) * sin θ) (Ioo a b) volume :=
    (Continuous.integrableOn_Icc (continuous_const.mul continuous_sin)).mono_set
      Ioo_subset_Icc_self
  have hnn : ∀ᵐ θ ∂volume.restrict (Ioo a b), 0 ≤ (1 / 2) * sin θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (by positivity)
      (sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt ha hθ.1) (lt_of_lt_of_le hθ.2 hb)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private theorem acuteIntersectionAngleMeasure_Ioo_eq {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    acuteIntersectionAngleMeasure (Ioo a b) = ENNReal.ofReal (∫ u in a..b, sin u) := by
  rw [acuteIntersectionAngleMeasure_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb)]
  have hint : IntegrableOn sin (Ioo a b) volume :=
    (Continuous.integrableOn_Icc continuous_sin).mono_set Ioo_subset_Icc_self
  have hnn : ∀ᵐ u ∂volume.restrict (Ioo a b), 0 ≤ sin u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt ha hu.1)
      (by linarith [hu.2, hb, pi_pos])).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **Lemma 4.1 (`lem:angle-law`, interval probabilities)**: Extracting interval probabilities
from `HasLaw Θ intersectionAngleMeasure P` for both $\Theta$ on $(0, \pi)$ and the acute angle
$A = \min(\Theta, \pi - \Theta)$ on $(0, \pi / 2)$. See `lemma4_1_palm_angle_law` below for the
direct derivation of `intersectionAngleMeasure` from `IsPlanarPoissonLineProcess` and
`offsetMatrix`. -/
theorem lemma4_1_angle_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Ω → ℝ} (hΘ : HasLaw Θ intersectionAngleMeasure P) :
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π →
      P.real {ω | Θ ω ∈ Ioo a b} = ∫ θ in a..b, (1 / 2) * sin θ) ∧
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
      P.real {ω | min (Θ ω) (π - Θ ω) ∈ Ioo a b} = ∫ u in a..b, sin u) := by
  constructor
  · intro a b ha hab hb
    change (P (Θ ⁻¹' Ioo a b)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hΘ.aemeasurable measurableSet_Ioo, hΘ.map_eq,
      intersectionAngleMeasure_Ioo_eq ha hab hb, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hab fun θ hθ ↦
      mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc ⟨ha.trans hθ.1, hθ.2.trans hb⟩)
  · intro a b ha hab hb
    have hA := lemma4_1_acuteAngle_hasLaw hΘ
    change (P ((fun ω ↦ min (Θ ω) (π - Θ ω)) ⁻¹' Ioo a b)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hA.aemeasurable measurableSet_Ioo, hA.map_eq,
      acuteIntersectionAngleMeasure_Ioo_eq ha hab hb, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hab fun u hu ↦
      sin_nonneg_of_mem_Icc ⟨ha.trans hu.1, by linarith [hu.2, hb, pi_pos]⟩

/-! ## Lemma 4.1 Derivation from the Planar Poisson Line Process and Offset Jacobian -/

/-- The rotation-invariant cyclic intersection angle $\theta_2 - \theta_1 \bmod \pi \in (0, \pi)$
between two non-parallel lines with normal angles $\theta_1, \theta_2 \in [0, \pi)$. -/
noncomputable def cyclicPairAngle (θ₁ θ₂ : ℝ) : ℝ :=
  if θ₁ ≤ θ₂ then θ₂ - θ₁ else θ₂ - θ₁ + π

theorem cyclicPairAngle_of_le {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    cyclicPairAngle θ₁ θ₂ = θ₂ - θ₁ := by simp [cyclicPairAngle, h]

theorem cyclicPairAngle_of_gt {θ₁ θ₂ : ℝ} (h : θ₂ < θ₁) :
    cyclicPairAngle θ₁ θ₂ = θ₂ - θ₁ + π := by simp [cyclicPairAngle, not_le.mpr h]

theorem cyclicPairAngle_mem_Ioo {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Ico 0 π) (h₂ : θ₂ ∈ Ico 0 π)
    (hne : θ₁ ≠ θ₂) : cyclicPairAngle θ₁ θ₂ ∈ Ioo 0 π := by
  unfold cyclicPairAngle
  split_ifs with hle
  · have := lt_of_le_of_ne hle hne; exact ⟨by linarith, by linarith [h₁.1, h₂.2]⟩
  · have := not_le.mp hle; exact ⟨by linarith [h₁.2, h₂.1], by linarith⟩

theorem sin_cyclicPairAngle (θ₁ θ₂ : ℝ) :
    sin (cyclicPairAngle θ₁ θ₂) = if θ₁ ≤ θ₂ then sin (θ₂ - θ₁) else -sin (θ₂ - θ₁) := by
  unfold cyclicPairAngle; split_ifs; exacts [rfl, sin_add_pi _]

theorem abs_sin_sub_eq_sin_cyclicPairAngle {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ico 0 π) (h₂ : θ₂ ∈ Ico 0 π) :
    |sin (θ₂ - θ₁)| = sin (cyclicPairAngle θ₁ θ₂) := by
  rw [sin_cyclicPairAngle]
  split_ifs with hle
  · exact abs_of_nonneg (sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [h₁.1, h₂.2]⟩)
  · have hlt := not_le.mp hle
    have hpos : 0 ≤ sin (θ₁ - θ₂) :=
      sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [h₁.2, h₂.1]⟩
    have hneg : sin (θ₂ - θ₁) ≤ 0 := by
      rw [show θ₂ - θ₁ = -(θ₁ - θ₂) by ring, sin_neg]; linarith
    exact abs_of_nonpos hneg

@[fun_prop]
theorem measurable_cyclicPairAngle : Measurable fun p : ℝ × ℝ ↦ cyclicPairAngle p.1 p.2 := by
  unfold cyclicPairAngle
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (measurable_snd.sub measurable_fst) ((measurable_snd.sub measurable_fst).add measurable_const)

private theorem measurable_lineIntersection_pair :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 := by
  let eE : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hcomp : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      eE (lineIntersection p.1.1 p.1.2 p.2.1 p.2.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · change Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 0
      simp_rw [lineIntersection_apply_zero]; fun_prop
    · change Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 1
      simp_rw [lineIntersection_apply_one]; fun_prop
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p ↦ eE.symm (eE (lineIntersection p.1.1 p.1.2 p.2.1 p.2.2)) := funext fun _ ↦ by simp
  exact heq ▸ eE.symm.measurable.comp hcomp

private theorem measurableSet_inter_angle_pair
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) |
      sin (p.2.1 - p.1.1) ≠ 0 ∧ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
        cyclicPairAngle p.1.1 p.2.1 ∈ B } :=
  ((measurableSet_singleton (0 : ℝ)).compl.preimage (by fun_prop)).inter
    ((hW.preimage measurable_lineIntersection_pair).inter (hB.preimage
      (measurable_cyclicPairAngle.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))))

/-- **2D offset-Jacobian change of variables (proof of Lemma 4.1)**: For any two non-parallel
normal angles $\theta_1, \theta_2$ ($\sin(\theta_2 - \theta_1) \ne 0$) and any spatial window
$W \subseteq \mathbb{R}^2$, the 2D Lebesgue measure of the signed-offset pairs $(r_1, r_2)$ whose
lines intersect inside $W$ equals $|\det(\mathrm{offsetMatrix}(\theta_1, \theta_2))| \cdot |W|$. -/
theorem volume_lineIntersection_preimage {θ₁ θ₂ : ℝ} (h : sin (θ₂ - θ₁) ≠ 0)
    (W : Set (EuclideanSpace ℝ (Fin 2))) :
    volume { r : ℝ × ℝ | lineIntersection θ₁ r.1 θ₂ r.2 ∈ W } =
      ENNReal.ofReal |(offsetMatrix θ₁ θ₂).det| * volume W := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := offsetMatrix (θ₁ - π / 2) (θ₂ - π / 2)
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' A
  let eE : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let eP : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hL : ∀ x : Fin 2 → ℝ,
      L x 0 = x 0 * cos θ₁ + x 1 * sin θ₁ ∧ L x 1 = x 0 * cos θ₂ + x 1 * sin θ₂ := fun x ↦ by
    constructor <;>
    · simp only [L, A, offsetMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sin_sub_pi_div_two, cos_sub_pi_div_two,
        neg_neg]
      ring
  have hset : { r : ℝ × ℝ | lineIntersection θ₁ r.1 θ₂ r.2 ∈ W } =
      eP.symm ⁻¹' (L '' (eE.symm ⁻¹' W)) := by
    ext r; simp only [mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · intro hW
      refine ⟨eE (lineIntersection θ₁ r.1 θ₂ r.2), by simpa using hW, ?_⟩
      ext i; fin_cases i
      · simpa [eE, eP, (hL _).1] using
          Geometry.mem_planarLineCarrier_iff.mp (lineIntersection_mem_left h)
      · simpa [eE, eP, (hL _).2] using
          Geometry.mem_planarLineCarrier_iff.mp (lineIntersection_mem_right h)
    · rintro ⟨x, hxW, hxL⟩
      let z : EuclideanSpace ℝ (Fin 2) := eE.symm x
      have hz1 : z ∈ Geometry.planarLineCarrier θ₁ r.1 := by
        have h0 := congr_fun hxL 0
        exact Geometry.mem_planarLineCarrier_iff.mpr (by simpa [z, eE, eP, (hL _).1] using h0)
      have hz2 : z ∈ Geometry.planarLineCarrier θ₂ r.2 := by
        have h1 := congr_fun hxL 1
        exact Geometry.mem_planarLineCarrier_iff.mpr (by simpa [z, eE, eP, (hL _).2] using h1)
      have hmem : z ∈ Geometry.planarLineCarrier θ₁ r.1 ∩ Geometry.planarLineCarrier θ₂ r.2 :=
        ⟨hz1, hz2⟩
      rw [planarLineCarrier_inter_eq_singleton h, mem_singleton_iff] at hmem
      rwa [← hmem]
  have hmpE : MeasurePreserving eE.symm volume volume :=
    MeasurePreserving.symm eE (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hmpP : MeasurePreserving eP.symm volume volume := (volume_preserving_finTwoArrow ℝ).symm eP
  have hdet : LinearMap.det L = (offsetMatrix θ₁ θ₂).det := by
    rw [LinearMap.det_toLin', det_offsetMatrix, det_offsetMatrix]; congr 1; ring
  rw [hset, hmpP.measure_preimage_equiv, Measure.addHaar_image_linearMap,
    hmpE.measure_preimage_equiv, hdet]

/-- Corollary of `volume_lineIntersection_preimage` rewriting $|\det(\mathrm{offsetMatrix})|$ via
`abs_det_offsetMatrix` to $|\sin(\theta_2 - \theta_1)|$. -/
theorem volume_lineIntersection_preimage_eq_abs_sin {θ₁ θ₂ : ℝ} (h : sin (θ₂ - θ₁) ≠ 0)
    (W : Set (EuclideanSpace ℝ (Fin 2))) :
    volume { r : ℝ × ℝ | lineIntersection θ₁ r.1 θ₂ r.2 ∈ W } =
      ENNReal.ofReal |sin (θ₂ - θ₁)| * volume W := by
  rw [volume_lineIntersection_preimage h W, abs_det_offsetMatrix]

private theorem lintegral_cyclicPairAngle_abs_sin {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ico 0 π)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ θ₂ in Ico 0 π,
        B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) ∂volume) =
      2 * intersectionAngleMeasure B := by
  have hdisj : Disjoint (Ico (0 : ℝ) θ₁) (Ico θ₁ π) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hdisj' : Disjoint (Ico (0 : ℝ) (π - θ₁)) (Ico (π - θ₁) π) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hI1 : (∫⁻ θ₂ in Ico 0 θ₁,
        B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) ∂volume) =
      ∫⁻ u in Ico (π - θ₁) π, B.indicator (fun u ↦ ENNReal.ofReal (sin u)) u ∂volume := by
    have hpre : (fun θ₂ : ℝ ↦ θ₂ + (π - θ₁)) ⁻¹' Ico (π - θ₁) π = Ico 0 θ₁ := by
      ext x; simp only [mem_preimage, mem_Ico]
      exact ⟨fun hx ↦ ⟨by linarith, by linarith⟩, fun hx ↦ ⟨by linarith, by linarith⟩⟩
    calc
      _ = ∫⁻ θ₂ in Ico 0 θ₁,
            B.indicator (fun u ↦ ENNReal.ofReal (sin u)) (θ₂ + (π - θ₁)) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ by
          have hang : cyclicPairAngle θ₁ θ₂ = θ₂ + (π - θ₁) := by
            rw [cyclicPairAngle_of_gt hθ₂.2]; ring
          rw [abs_sin_sub_eq_sin_cyclicPairAngle hθ₁ ⟨hθ₂.1, hθ₂.2.trans hθ₁.2⟩, hang]
          by_cases hm : θ₂ + (π - θ₁) ∈ B <;> simp [hm]
      _ = _ := by
        rw [← hpre]
        exact (measurePreserving_add_right (volume : Measure ℝ)
          (π - θ₁)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (π - θ₁))
          (B.indicator fun u ↦ ENNReal.ofReal (sin u)) _
  have hI2 : (∫⁻ θ₂ in Ico θ₁ π,
        B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) ∂volume) =
      ∫⁻ u in Ico 0 (π - θ₁), B.indicator (fun u ↦ ENNReal.ofReal (sin u)) u ∂volume := by
    have hpre : (fun θ₂ : ℝ ↦ θ₂ - θ₁) ⁻¹' Ico 0 (π - θ₁) = Ico θ₁ π := by
      ext x; simp only [mem_preimage, mem_Ico]
      exact ⟨fun hx ↦ ⟨by linarith, by linarith⟩, fun hx ↦ ⟨by linarith, by linarith⟩⟩
    calc
      _ = ∫⁻ θ₂ in Ico θ₁ π, B.indicator (fun u ↦ ENNReal.ofReal (sin u)) (θ₂ - θ₁) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ by
          rw [abs_sin_sub_eq_sin_cyclicPairAngle hθ₁ ⟨hθ₁.1.trans hθ₂.1, hθ₂.2⟩,
            cyclicPairAngle_of_le hθ₂.1]
          by_cases hm : θ₂ - θ₁ ∈ B <;> simp [hm]
      _ = _ := by
        rw [← hpre]
        exact (measurePreserving_sub_right (volume : Measure ℝ) θ₁).setLIntegral_comp_preimage_emb
          (measurableEmbedding_subRight θ₁) (B.indicator fun u ↦ ENNReal.ofReal (sin u)) _
  rw [(Ico_union_Ico_eq_Ico hθ₁.1 hθ₁.2.le).symm, lintegral_union measurableSet_Ico hdisj,
    hI1, hI2, add_comm, ← lintegral_union measurableSet_Ico hdisj',
    Ico_union_Ico_eq_Ico (by linarith [hθ₁.2]) (by linarith [hθ₁.1]),
    setLIntegral_congr Ioo_ae_eq_Ico.symm, lintegral_indicator hB,
    Measure.restrict_restrict hB, intersectionAngleMeasure_apply hB,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hB.inter measurableSet_Ioo) fun u _ ↦ ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Product-intensity derivation of Lemma 4.1**: Under the product of two copies of the PLP
intensity `def1PlpIntensity lam` ($\lambda \ge 0$), the measure of ordered non-parallel line pairs
whose intersection falls in $W$ with cyclic angle in $B$ equals
$2\pi\lambda^2 |W| \cdot \mathrm{intersectionAngleMeasure}(B)$. -/
theorem def1PlpIntensity_prod_inter_angle {lam : ℝ} (hlam : 0 ≤ lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((def1PlpIntensity lam).prod (def1PlpIntensity lam))
        { p : (ℝ × ℝ) × (ℝ × ℝ) |
          sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
            cyclicPairAngle p.1.1 p.2.1 ∈ B } =
      ENNReal.ofReal (2 * π * lam ^ 2) * volume W * intersectionAngleMeasure B := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { p | sin (p.2.1 - p.1.1) ≠ 0 ∧ lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
      cyclicPairAngle p.1.1 p.2.1 ∈ B }
  have hS : MeasurableSet S := measurableSet_inter_angle_pair hW hB
  let μθ : Measure ℝ := volume.restrict (Ico 0 π)
  let μ0 : Measure (ℝ × ℝ) := μθ.prod volume
  have hind : Measurable (S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have hinner_r : ∀ θ₁ θ₂ : ℝ,
      (∫⁻ r₁, ∫⁻ r₂, S.indicator 1 ((θ₁, r₁), (θ₂, r₂)) ∂volume ∂volume) =
        B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) *
          volume W := fun θ₁ θ₂ ↦ by
    have hm_r : Measurable fun r : ℝ × ℝ ↦
        S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞) ((θ₁, r.1), (θ₂, r.2)) :=
      hind.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    rw [← lintegral_prod _ hm_r.aemeasurable, ← Measure.volume_eq_prod]
    by_cases hBmem : cyclicPairAngle θ₁ θ₂ ∈ B
    · rw [indicator_of_mem hBmem]
      by_cases hsin : sin (θ₂ - θ₁) = 0
      · simp [S, hsin]
      · have hEq : (fun r : ℝ × ℝ ↦
            S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞) ((θ₁, r.1), (θ₂, r.2))) =
            { r : ℝ × ℝ | lineIntersection θ₁ r.1 θ₂ r.2 ∈ W }.indicator 1 :=
          funext fun r ↦ by by_cases hr : lineIntersection θ₁ r.1 θ₂ r.2 ∈ W <;>
            simp [S, hsin, hr, hBmem]
        have hWpre : MeasurableSet { r : ℝ × ℝ | lineIntersection θ₁ r.1 θ₂ r.2 ∈ W } :=
          hW.preimage (measurable_lineIntersection_pair.comp
            ((measurable_const.prodMk measurable_fst).prodMk
              (measurable_const.prodMk measurable_snd)))
        rw [hEq, lintegral_indicator_one hWpre, volume_lineIntersection_preimage_eq_abs_sin hsin W]
    · simp [S, hBmem]
  have hμ0 : (μ0.prod μ0) S = ENNReal.ofReal (2 * π) * volume W * intersectionAngleMeasure B := by
    rw [← lintegral_indicator_one hS, lintegral_prod _ hind.aemeasurable,
      lintegral_prod _ hind.lintegral_prod_right'.aemeasurable]
    have hstep1 :
        (∫⁻ θ₁, ∫⁻ r₁, ∫⁻ q₂, S.indicator 1 ((θ₁, r₁), q₂) ∂μ0 ∂volume ∂μθ) =
          ∫⁻ θ₁, ∫⁻ θ₂, (∫⁻ r₁, ∫⁻ r₂, S.indicator 1 ((θ₁, r₁), (θ₂, r₂)) ∂volume ∂volume)
            ∂μθ ∂μθ := lintegral_congr fun θ₁ ↦ by
      have hq2 : ∀ r₁ : ℝ, (∫⁻ q₂, S.indicator 1 ((θ₁, r₁), q₂) ∂μ0) =
          ∫⁻ θ₂, ∫⁻ r₂, S.indicator 1 ((θ₁, r₁), (θ₂, r₂)) ∂volume ∂μθ := fun _ ↦
        lintegral_prod _ (hind.comp (measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hq2]
      have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          S.indicator (1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞) ((θ₁, q.1.1), (q.1.2, q.2)) :=
        hind.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable
    rw [hstep1]; simp_rw [hinner_r]
    have hθ₁_eval : (∫⁻ θ₁ in Ico 0 π, ∫⁻ θ₂ in Ico 0 π,
          B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) *
            volume W ∂volume ∂volume) =
        ∫⁻ _θ₁ in Ico 0 π, (2 * intersectionAngleMeasure B * volume W) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ico fun θ₁ hθ₁ ↦ by
        have hm_θ₂ : Measurable fun θ₂ : ℝ ↦
            B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) := by
          have heq : (fun θ₂ : ℝ ↦
              B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂)) =
              { θ₂ : ℝ | cyclicPairAngle θ₁ θ₂ ∈ B }.indicator
                (fun θ₂ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) :=
            funext fun θ₂ ↦ by by_cases hm : cyclicPairAngle θ₁ θ₂ ∈ B <;> simp [hm]
          rw [heq]
          exact (by fun_prop : Measurable fun θ₂ : ℝ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|).indicator
            (hB.preimage (measurable_cyclicPairAngle.comp (measurable_const.prodMk measurable_id)))
        rw [lintegral_mul_const _ hm_θ₂, lintegral_cyclicPairAngle_abs_sin hθ₁ hB]
    change (∫⁻ θ₁ in Ico 0 π, ∫⁻ θ₂ in Ico 0 π,
        B.indicator (fun _ ↦ ENNReal.ofReal |sin (θ₂ - θ₁)|) (cyclicPairAngle θ₁ θ₂) *
          volume W ∂volume ∂volume) = _
    rw [hθ₁_eval, setLIntegral_const, Real.volume_Ico, sub_zero,
      show ENNReal.ofReal (2 * π) = 2 * ENNReal.ofReal π by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num]
    ring
  change ((def1PlpIntensity lam).prod (def1PlpIntensity lam)) S = _
  rw [def1PlpIntensity_def, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hμ0,
    ← ENNReal.ofReal_mul hlam, ← sq, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg lam)]
  congr 3; ring

private theorem isPoissonRandomMeasure_lintegral_offDiag
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {S : Set (X × X)} (hS : MeasurableSet S) (hdiag : ∀ x, (x, x) ∉ S) :
    ∫⁻ ω, (∫⁻ x, (∫⁻ y, S.indicator 1 (x, y) ∂N ω) ∂N ω) ∂P = (Λ.prod Λ) S := by
  let A : ℕ → Set X := spanningSets Λ
  have hAm : ∀ n, MeasurableSet (A n) := measurableSet_spanningSets Λ
  have hAmono : Monotone A := monotone_spanningSets Λ
  have hAuniv : ⋃ n, A n = univ := iUnion_spanningSets Λ
  let Sn : ℕ → Set (X × X) := fun n ↦ (A n ×ˢ A n) ∩ S
  have hSnm : ∀ n, MeasurableSet (Sn n) := fun n ↦ ((hAm n).prod (hAm n)).inter hS
  have hSn_mono : Monotone Sn := fun _ _ hmn ↦
    inter_subset_inter_left S (prod_mono (hAmono hmn) (hAmono hmn))
  have hSn_ind_mono : ∀ {m n}, m ≤ n → ∀ p,
      (Sn m).indicator (1 : X × X → ℝ≥0∞) p ≤ (Sn n).indicator 1 p := fun hmn p ↦
    indicator_le_indicator_of_subset (hSn_mono hmn) (fun _ ↦ bot_le) p
  have hSn_y_meas : ∀ n x, Measurable fun y ↦ (Sn n).indicator (1 : X × X → ℝ≥0∞) (x, y) :=
    fun n _ ↦ (measurable_const.indicator (hSnm n)).comp (measurable_const.prodMk measurable_id)
  have hSn_union : ⋃ n, Sn n = S := by
    ext ⟨x, y⟩; simp only [mem_iUnion, Sn, mem_inter_iff, mem_prod]
    refine ⟨fun ⟨_, _, hxy⟩ ↦ hxy, fun hxy ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hAuniv.symm ▸ mem_univ x)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hAuniv.symm ▸ mem_univ y)
    exact ⟨max m k, ⟨hAmono (le_max_left m k) hm, hAmono (le_max_right m k) hk⟩, hxy⟩
  have hNfin : ∀ᵐ ω ∂P, ∀ n, N ω (A n) < ∞ := ae_all_iff.mpr fun n ↦ by
    have h1 := h.lintegral_lintegral_eq (f :=
      (A n).indicator 1) (measurable_const.indicator (hAm n))
    simp only [lintegral_indicator_one (hAm n)] at h1
    exact ae_lt_top' ((Measure.measurable_coe (hAm n)).comp h.measurable).aemeasurable
      (h1 ▸ measure_spanningSets_lt_top Λ n).ne
  let g : ℕ → X × Measure X → ℝ≥0∞ := fun n p ↦
    {p : X × Measure X | p.2 (A n) < ∞}.indicator
      (fun p ↦ ∫⁻ y in A n, (Sn n).indicator 1 (p.1, y) ∂p.2) p
  have hg : ∀ n, Measurable (g n) := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral_param (hAm n)
      ((measurable_const.indicator (hSnm n)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hg_eval : ∀ n {μ : Measure X}, μ (A n) < ∞ → ∀ x,
      g n (x, μ) = ∫⁻ y, (Sn n).indicator 1 (x, y) ∂μ := fun n μ hfin x ↦ by
    dsimp only [g]; rw [indicator_of_mem hfin, ← lintegral_indicator (hAm n)]
    exact lintegral_congr fun y ↦ by
      by_cases hy : y ∈ A n
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem (s := Sn n) (fun hxy ↦ hy hxy.1.2)]
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    {μ : Measure X | μ (A n) < ∞}.indicator (fun μ ↦ ∫⁻ x in A n, g n (x, μ) ∂μ) (N ω)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (Measure.measurable_indicator_lt_top_setLIntegral (hAm n) (hg n)).comp h.measurable
  have hF_eval : ∀ n {ω : Ω}, N ω (A n) < ∞ →
      F n ω = ∫⁻ x, ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω ∂N ω := fun n ω hfin ↦ by
    dsimp only [F]; rw [indicator_of_mem hfin, ← lintegral_indicator (hAm n)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx, hg_eval n hfin]
    · rw [indicator_of_notMem hx]
      exact ((lintegral_eq_zero_iff' (hSn_y_meas n x).aemeasurable).mpr
        (ae_of_all _ fun y ↦ indicator_of_notMem (s := Sn n) (fun hxy ↦ hx hxy.1.1) _)).symm
  have hstep : ∀ n, ∫⁻ ω, F n ω ∂P = (Λ.prod Λ) (Sn n) := fun n ↦ by
    have hlhs : ∫⁻ ω, F n ω ∂P = ∫⁻ ω, ∫⁻ x, g n (x, N ω) ∂N ω ∂P :=
      lintegral_congr_ae (hNfin.mono fun ω hω ↦
        (hF_eval n (hω n)).trans (lintegral_congr fun x ↦ (hg_eval n (hω n) x).symm))
    have hx_eval : ∀ x,
        (∫⁻ ω, g n (x, N ω + Measure.dirac x) ∂P) = ∫⁻ y, (Sn n).indicator 1 (x, y) ∂Λ := fun x ↦ by
      have hcongr : (∫⁻ ω, g n (x, N ω + Measure.dirac x) ∂P) =
          ∫⁻ ω, ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω ∂P :=
        lintegral_congr_ae (hNfin.mono fun ω hω ↦ by
          dsimp only
          have hfin_add : (N ω + Measure.dirac x) (A n) < ∞ := by
            rw [add_apply, Measure.dirac_apply' x (hAm n)]
            exact ENNReal.add_lt_top.mpr ⟨hω n,
              lt_of_le_of_lt (indicator_le_self _ _ x) ENNReal.one_lt_top⟩
          rw [hg_eval n hfin_add, lintegral_add_measure, lintegral_dirac' x (hSn_y_meas n x),
            indicator_of_notMem (s := Sn n) (fun hxx ↦ hdiag x hxx.2), add_zero])
      rw [hcongr]; exact h.lintegral_lintegral_eq (hSn_y_meas n x)
    rw [hlhs, h.lintegral_mecke (hg n)]; simp_rw [hx_eval]
    have hprod := lintegral_prod (μ := Λ) (ν := Λ)
      (f := (Sn n).indicator (1 : X × X → ℝ≥0∞)) (measurable_const.indicator (hSnm n)).aemeasurable
    rw [← hprod, lintegral_indicator_one (hSnm n)]
  have hF_mono_ae : ∀ n, ∀ᵐ ω ∂P, F n ω ≤ F n.succ ω := fun n ↦
    hNfin.mono fun ω hω ↦ by
      rw [hF_eval n (hω n), hF_eval n.succ (hω n.succ)]
      exact lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ hSn_ind_mono (Nat.le_succ n) _
  have hF_sup_ae :
      (fun ω ↦ ⨆ n, F n ω) =ᵐ[P] fun ω ↦ ∫⁻ x, ∫⁻ y, S.indicator 1 (x, y) ∂N ω ∂N ω :=
    hNfin.mono fun ω hω ↦ by
      have hinner_sup : ∀ x,
          (⨆ n, ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω) = ∫⁻ y, S.indicator 1 (x, y) ∂N ω :=
        fun x ↦ by
          rw [← lintegral_iSup (hSn_y_meas · x) (fun _ _ hmn _ ↦ hSn_ind_mono hmn _)]
          exact lintegral_congr fun _ ↦ by rw [← hSn_union, indicator_iUnion_apply]; rfl
      have hfx_meas : ∀ n, Measurable fun x ↦ ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω := fun n ↦
        (funext fun x ↦ (hg_eval n (hω n) x).symm) ▸
          (hg n).comp (measurable_id.prodMk measurable_const)
      calc
        (⨆ n, F n ω) = ⨆ n, ∫⁻ x, ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω ∂N ω := by
          congr 1; ext n; exact hF_eval n (hω n)
        _ = ∫⁻ x, (⨆ n, ∫⁻ y, (Sn n).indicator 1 (x, y) ∂N ω) ∂N ω :=
          (lintegral_iSup hfx_meas fun _ _ hmn _ ↦ lintegral_mono fun _ ↦ hSn_ind_mono hmn _).symm
        _ = ∫⁻ x, ∫⁻ y, S.indicator 1 (x, y) ∂N ω ∂N ω := lintegral_congr hinner_sup
  calc
    ∫⁻ ω, (∫⁻ x, (∫⁻ y, S.indicator 1 (x, y) ∂N ω) ∂N ω) ∂P
      = ∫⁻ ω, (⨆ n, F n ω) ∂P := lintegral_congr_ae hF_sup_ae.symm
    _ = ⨆ n, ∫⁻ ω, F n ω ∂P := lintegral_iSup_ae hF_meas hF_mono_ae
    _ = ⨆ n, (Λ.prod Λ) (Sn n) := by simp_rw [hstep]
    _ = (Λ.prod Λ) (⋃ n, Sn n) := hSn_mono.measure_iUnion.symm
    _ = (Λ.prod Λ) S := by rw [hSn_union]

/-- **Slivnyak–Mecke expected intersection-pair count (Lemma 4.1)**: For a planar Poisson line
process `IsPlanarPoissonLineProcess P Φ_L lam`, the expected number of ordered non-parallel line
pairs in $\Phi_L$ whose intersection falls in $W$ with cyclic angle in $B$ equals
$2\pi\lambda^2 |W| \cdot \mathrm{intersectionAngleMeasure}(B)$. -/
theorem plp_expected_intersectionPairs_angle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ ω, (∫⁻ q₁, (∫⁻ q₂,
        { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
          lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
          cyclicPairAngle p.1.1 p.2.1 ∈ B }.indicator 1 (q₁, q₂) ∂Φ_L ω) ∂Φ_L ω) ∂P) =
      ENNReal.ofReal (2 * π * lam ^ 2) * volume W * intersectionAngleMeasure B := by
  rw [isPoissonRandomMeasure_lintegral_offDiag h.isPoissonRandomMeasure
        (measurableSet_inter_angle_pair hW hB) (fun _ hq ↦ hq.1 (by simp)),
    def1PlpIntensity_prod_inter_angle h.nonneg hW hB]

/-- Total expected count of ordered non-parallel line-pair intersections of a PLP falling inside
a measurable window $W \subseteq \mathbb{R}^2$ equals $2\pi\lambda^2 |W|$ (corresponding to
unordered vertex intensity $\pi\lambda^2$). -/
theorem plp_expected_intersectionPairs_total {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W) :
    (∫⁻ ω, (∫⁻ q₁, (∫⁻ q₂,
        { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
          lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W }.indicator 1 (q₁, q₂)
        ∂Φ_L ω) ∂Φ_L ω) ∂P) =
      ENNReal.ofReal (2 * π * lam ^ 2) * volume W := by
  have h1 := plp_expected_intersectionPairs_angle h hW MeasurableSet.univ
  have hprob := isProbabilityMeasure_intersectionAngleMeasure
  simpa [measure_univ] using h1

/-- **Lemma 4.1 (`lem:angle-law`, Palm / Campbell ratio derivation)**: For any stationary isotropic
planar Poisson line process `IsPlanarPoissonLineProcess P Φ_L lam` with $\lambda > 0$ and any
measurable spatial window $W \subseteq \mathbb{R}^2$ of positive finite area $0 < |W| < \infty$,
normalizing the expected number of ordered non-parallel line pairs intersecting in $W$ with cyclic
angle in $B$ by the total expected ordered intersections in $W$ yields `intersectionAngleMeasure B`
(derived from `def1PlpIntensity`, `offsetMatrix`, `lineIntersection`, and Slivnyak–Mecke). In
particular, its interval probability on $(a, b) \subseteq [0, \pi]$ is
$\int_a^b \frac{1}{2}\sin\theta\,\mathrm{d}\theta$, and the folded acute angle
$\min(\Theta, \pi - \Theta)$ has interval probability $\int_a^b \sin u\,\mathrm{d}u$ on
$(a, b) \subseteq [0, \pi/2]$. -/
theorem lemma4_1_palm_angle_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (hlam : 0 < lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    (hW0 : 0 < volume W) (hWtop : volume W ≠ ∞) :
    (∀ {B : Set ℝ}, MeasurableSet B →
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
            cyclicPairAngle p.1.1 p.2.1 ∈ B }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) /
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) =
        intersectionAngleMeasure B) ∧
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π →
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
            cyclicPairAngle p.1.1 p.2.1 ∈ Ioo a b }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) /
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) =
        ENNReal.ofReal (∫ θ in a..b, (1 / 2) * sin θ)) ∧
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
            min (cyclicPairAngle p.1.1 p.2.1) (π - cyclicPairAngle p.1.1 p.2.1) ∈
              Ioo a b }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) /
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) =
        ENNReal.ofReal (∫ u in a..b, sin u)) := by
  have hc0 : ENNReal.ofReal (2 * π * lam ^ 2) * volume W ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hW0.ne'
  have hctop : ENNReal.ofReal (2 * π * lam ^ 2) * volume W ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop
  have hratio : ∀ {B : Set ℝ}, MeasurableSet B →
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
            cyclicPairAngle p.1.1 p.2.1 ∈ B }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) /
      (∫⁻ ω, ∫⁻ q₁, ∫⁻ q₂,
          { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
            lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W }.indicator 1 (q₁, q₂) ∂Φ_L ω ∂Φ_L ω ∂P) =
        intersectionAngleMeasure B := fun hB ↦ by
    rw [plp_expected_intersectionPairs_angle h hW hB, plp_expected_intersectionPairs_total h hW,
      mul_comm _ (intersectionAngleMeasure _), ENNReal.mul_div_cancel_right hc0 hctop]
  refine ⟨hratio, fun {a b} ha hab hb ↦ ?_, fun {a b} ha hab hb ↦ ?_⟩
  · rw [hratio measurableSet_Ioo, intersectionAngleMeasure_Ioo_eq ha hab hb]
  · have hfold : Measurable (fun θ : ℝ ↦ min θ (π - θ)) := by fun_prop
    have hratio_acute := hratio (hfold (measurableSet_Ioo (a := a) (b := b)))
    rw [show { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
          lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
          min (cyclicPairAngle p.1.1 p.2.1) (π - cyclicPairAngle p.1.1 p.2.1) ∈ Ioo a b } =
        { p : (ℝ × ℝ) × (ℝ × ℝ) | sin (p.2.1 - p.1.1) ≠ 0 ∧
          lineIntersection p.1.1 p.1.2 p.2.1 p.2.2 ∈ W ∧
          cyclicPairAngle p.1.1 p.2.1 ∈ (fun θ ↦ min θ (π - θ)) ⁻¹' Ioo a b } from rfl,
      hratio_acute, ← Measure.map_apply hfold measurableSet_Ioo, lemma4_1_acuteAngle_map,
      acuteIntersectionAngleMeasure_Ioo_eq ha hab hb]

/-! ## Proposition 4.3 Kernel: Exclusion Measure $M(t, \theta)$ and Worst-Case Bound -/

/-- Angle-dependent residual-line exclusion measure $M(t, \theta) = 4t(\sin(\theta/2) +
\cos(\theta/2))$ (Proposition 4.3, eq. `eq:Mtheta`). -/
noncomputable def intersectionExclusionMeasure (t θ : ℝ) : ℝ :=
  4 * t * (sin (θ / 2) + cos (θ / 2))

theorem intersectionExclusionMeasure_def (t θ : ℝ) :
    intersectionExclusionMeasure t θ = 4 * t * (sin (θ / 2) + cos (θ / 2)) := by
  unfold intersectionExclusionMeasure; rfl

theorem intersectionExclusionMeasure_nonneg {t θ : ℝ} (ht : 0 ≤ t) (hθ : θ ∈ Icc 0 π) :
    0 ≤ intersectionExclusionMeasure t θ := by
  rw [intersectionExclusionMeasure_def]
  have hs : 0 ≤ sin (θ / 2) :=
    sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩
  have hc : 0 ≤ cos (θ / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
  positivity

/-- Exact trigonometric integral evaluation from the proof of Proposition 4.3:
$\int_0^\pi \max\{|\sin\alpha|, |\sin(\theta - \alpha)|\}\,\mathrm{d}\alpha
= 2(\sin(\theta/2) + \cos(\theta/2))$ for $\theta \in [0, \pi]$. -/
theorem integral_max_abs_sin_eq {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    (∫ α in (0 : ℝ)..π, max |sin α| |sin (θ - α)|) =
      2 * (sin (θ / 2) + cos (θ / 2)) := by
  have hθ0 : 0 ≤ θ := hθ.1
  have hθpi : θ ≤ π := hθ.2
  let f : ℝ → ℝ := fun α ↦ max |sin α| |sin (θ - α)|
  have hf_cont : Continuous f :=
    continuous_sin.abs.max ((continuous_sin.comp (continuous_const.sub continuous_id)).abs)
  have hi1 : IntervalIntegrable f volume 0 (θ / 2) := hf_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable f volume (θ / 2) ((θ + π) / 2) := hf_cont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable f volume ((θ + π) / 2) π := hf_cont.intervalIntegrable _ _
  have hsplit : (∫ α in (0 : ℝ)..π, f α) =
      (∫ α in (0 : ℝ)..(θ / 2), f α) +
      (∫ α in (θ / 2)..((θ + π) / 2), f α) +
      (∫ α in ((θ + π) / 2)..π, f α) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    linarith
  have hI1 : (∫ α in (0 : ℝ)..(θ / 2), f α) = cos (θ / 2) - cos θ := by
    have hcongr : (∫ α in (0 : ℝ)..(θ / 2), f α) = ∫ α in (0 : ℝ)..(θ / 2), sin (θ - α) := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le (by linarith)] at hα
      have hs1 : 0 ≤ sin α := sin_nonneg_of_mem_Icc ⟨hα.1, by linarith [hα.2]⟩
      have hs2 : 0 ≤ sin (θ - α) := sin_nonneg_of_mem_Icc ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hdiff : sin (θ - α) - sin α = 2 * cos (θ / 2) * sin (θ / 2 - α) := by
        have h1 := sin_add (θ / 2) (θ / 2 - α)
        have h2 := sin_sub (θ / 2) (θ / 2 - α)
        rw [show θ / 2 + (θ / 2 - α) = θ - α by ring] at h1
        rw [show θ / 2 - (θ / 2 - α) = α by ring] at h2
        linarith
      have hcos : 0 ≤ cos (θ / 2) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
      have hsin : 0 ≤ sin (θ / 2 - α) :=
        sin_nonneg_of_mem_Icc ⟨by linarith [hα.2], by linarith [hα.1]⟩
      dsimp only [f]
      rw [abs_of_nonneg hs1, abs_of_nonneg hs2, max_eq_right (by nlinarith)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left sin θ, integral_sin, sub_zero,
      show θ - θ / 2 = θ / 2 by ring]
  have hI2 : (∫ α in (θ / 2)..((θ + π) / 2), f α) = cos (θ / 2) + sin (θ / 2) := by
    have hcongr : (∫ α in (θ / 2)..((θ + π) / 2), f α) =
        ∫ α in (θ / 2)..((θ + π) / 2), sin α := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le (by linarith [pi_pos])] at hα
      have hs1 : 0 ≤ sin α := sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
      dsimp only [f]
      rw [abs_of_nonneg hs1]
      rcases le_total α θ with hle | hle
      · have hs2 : 0 ≤ sin (θ - α) :=
          sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hα.1]⟩
        have hdiff : sin α - sin (θ - α) = 2 * cos (θ / 2) * sin (α - θ / 2) := by
          have h1 := sin_add (θ / 2) (α - θ / 2)
          have h2 := sin_sub (θ / 2) (α - θ / 2)
          rw [show θ / 2 + (α - θ / 2) = α by ring] at h1
          rw [show θ / 2 - (α - θ / 2) = θ - α by ring] at h2
          linarith
        have hcos : 0 ≤ cos (θ / 2) :=
          cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
        have hsin : 0 ≤ sin (α - θ / 2) :=
          sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith⟩
        rw [abs_of_nonneg hs2, max_eq_left (by nlinarith)]
      · have hs2 : 0 ≤ sin (α - θ) :=
          sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hα.2]⟩
        have habs : |sin (θ - α)| = sin (α - θ) := by
          rw [show θ - α = -(α - θ) by ring, sin_neg, abs_neg, abs_of_nonneg hs2]
        have hdiff : sin α - sin (α - θ) = 2 * cos (α - θ / 2) * sin (θ / 2) := by
          have h1 := sin_add (α - θ / 2) (θ / 2)
          have h2 := sin_sub (α - θ / 2) (θ / 2)
          rw [show α - θ / 2 + θ / 2 = α by ring] at h1
          rw [show α - θ / 2 - θ / 2 = α - θ by ring] at h2
          linarith
        have hcos : 0 ≤ cos (α - θ / 2) :=
          cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩
        have hsin : 0 ≤ sin (θ / 2) :=
          sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        rw [habs, max_eq_left (by nlinarith)]
    rw [hcongr, integral_sin, show (θ + π) / 2 = θ / 2 + π / 2 by ring, cos_add_pi_div_two]
    ring
  have hI3 : (∫ α in ((θ + π) / 2)..π, f α) = sin (θ / 2) + cos θ := by
    have hcongr : (∫ α in ((θ + π) / 2)..π, f α) =
        ∫ α in ((θ + π) / 2)..π, sin (α - θ) := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le (by linarith)] at hα
      have hs1 : 0 ≤ sin α := sin_nonneg_of_mem_Icc ⟨by linarith [hα.1, pi_pos], hα.2⟩
      have hs2 : 0 ≤ sin (α - θ) :=
        sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have habs : |sin (θ - α)| = sin (α - θ) := by
        rw [show θ - α = -(α - θ) by ring, sin_neg, abs_neg, abs_of_nonneg hs2]
      have hdiff : sin (α - θ) - sin α = -2 * cos (α - θ / 2) * sin (θ / 2) := by
        have h1 := sin_add (α - θ / 2) (θ / 2)
        have h2 := sin_sub (α - θ / 2) (θ / 2)
        rw [show α - θ / 2 + θ / 2 = α by ring] at h1
        rw [show α - θ / 2 - θ / 2 = α - θ by ring] at h2
        linarith
      have hcos : cos (α - θ / 2) ≤ 0 := by
        have hshift : cos (α - θ / 2) = -cos (π - (α - θ / 2)) := by
          rw [cos_pi_sub, neg_neg]
        rw [hshift]
        have hnn : 0 ≤ cos (π - (α - θ / 2)) :=
          cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, hα.2], by linarith [hα.1]⟩
        linarith
      have hsin : 0 ≤ sin (θ / 2) := sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      dsimp only [f]
      rw [abs_of_nonneg hs1, habs, max_eq_right (by nlinarith)]
    rw [hcongr, intervalIntegral.integral_comp_sub_right sin θ, integral_sin,
      show (θ + π) / 2 - θ = π / 2 - θ / 2 by ring, cos_pi_div_two_sub, cos_pi_sub]
    ring
  rw [hsplit, hI1, hI2, hI3]
  ring

/-- Proof identity of Proposition 4.3 (`04_typical_intersection_distribution.tex`):
$2t \int_0^\pi \max\{|\sin\alpha|, |\sin(\theta - \alpha)|\}\,\mathrm{d}\alpha = M(t, \theta)$. -/
theorem two_mul_integral_max_abs_sin_eq_exclusionMeasure (t : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    2 * t * (∫ α in (0 : ℝ)..π, max |sin α| |sin (θ - α)|) =
      intersectionExclusionMeasure t θ := by
  rw [integral_max_abs_sin_eq hθ, intersectionExclusionMeasure_def]
  ring

/-- Worst-case angular bound for Proposition 4.3:
$M(t, \theta) \le 4\sqrt{2}\,t$ for all $t \ge 0$ and $\theta \in \mathbb{R}$. -/
theorem intersectionExclusionMeasure_le {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    intersectionExclusionMeasure t θ ≤ 4 * √2 * t := by
  rw [intersectionExclusionMeasure_def]
  have hsq : (sin (θ / 2) + cos (θ / 2)) ^ 2 ≤ (√2) ^ 2 := by
    have hsc := sin_sq_add_cos_sq (θ / 2)
    have h2s : 2 * sin (θ / 2) * cos (θ / 2) = sin θ := by
      have := (sin_two_mul (θ / 2)).symm
      rwa [show 2 * (θ / 2) = θ by ring] at this
    have hsin_le : sin θ ≤ 1 := sin_le_one θ
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  have hle : sin (θ / 2) + cos (θ / 2) ≤ √2 := by
    have habs : |sin (θ / 2) + cos (θ / 2)| ≤ √2 :=
      abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)
    exact (le_abs_self _).trans habs
  nlinarith

end Papers.arxiv_2411_16441
