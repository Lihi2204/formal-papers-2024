module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.CarlemanPlanes
public import Papers.arxiv_2406_15077.CollisionKinematics
public import Papers.arxiv_2406_15077.SphericalIntegrals

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Inelastic Boltzmann Collision Operator, Weak Formulations, and Carleman Representation

Hard-sphere inelastic Boltzmann gain, loss-frequency, and collision operators, pre-post weak
identities in `n` and `σ` variables, and the exact pointwise Carleman representation formalized
under standard Lean axioms (`arXiv:2406.15077v2`).

## Main declarations
- `inelasticGainLIntegral`, `inelasticGainOp`, `inelasticLossFreq`, `inelasticCollisionOp`.
- `lintegral_inelasticGainLIntegral_mul`, `lintegral_inelasticGainLIntegral_mul_sigma`,
    `integral_inelasticCollisionOp_mul`, `integral_inelasticCollisionOp_self_mul`.
- `planeMeasure_smul_right`, `inelasticGainLIntegral_eq_carleman`, `inelasticGainOp_eq_carleman`,
    `inelasticGainOp_le_carleman`.

## Source correspondence
- `main.tex` (`arXiv:2406.15077v2`): Section 1.4.2–1.4.3.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077
open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "postV" => inelasticPostVel
local notation "postVStar" => inelasticPostVelStar
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "cPt" => carlemanPoint
local notation "pMeas" => planeMeasure
private abbrev TripleSpace := (R3 × R3) × S2
private abbrev tripleMeasure : Measure TripleSpace := ((volume : Measure R3).prod (volume : Measure
    R3)).prod μS
private lemma continuous_preVel_triple (α : ℝ) : Continuous (fun q : TripleSpace ↦ preV α q.1.1
    q.1.2 q.2.1) ∧ Continuous (fun q : TripleSpace ↦ preVStar α q.1.1 q.1.2 q.2.1) := by
  simp only [inelasticPreVel_def, inelasticPreVelStar_def]; exact ⟨by fun_prop, by fun_prop⟩
private lemma continuous_postVel_triple (α : ℝ) : Continuous (fun q : TripleSpace ↦ postV α q.1.1
    q.1.2 q.2.1) := by
  simp only [inelasticPostVel_def]; fun_prop
private lemma measurable_gainLIntegrand_triple (α : ℝ) {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG :
    Measurable G) : Measurable fun q : TripleSpace ↦ ENNReal.ofReal |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * F
    (preVStar α q.1.1 q.1.2 q.2.1) * G (preV α q.1.1 q.1.2 q.2.1) := by
  obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
  have hk : Continuous fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| := (by fun_prop)
  exact ((ENNReal.measurable_ofReal.comp hk.measurable).mul (hF.comp hc2.measurable)).mul (hG.comp
    hc1.measurable)
private lemma measurable_gainLIntegrand_slice (α : ℝ) {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG :
    Measurable G) (v₁ : R3) : Measurable fun p : R3 × S2 ↦ ENNReal.ofReal |⟪v₁ - p.1, p.2.1⟫_ℝ| * F
    (preVStar α v₁ p.1 p.2.1) * G (preV α v₁ p.1 p.2.1) := by
  obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
  have hk : Continuous fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| := (by fun_prop)
  have hemb : Continuous fun p : R3 × S2 ↦ ((v₁, p.1), p.2) := (by fun_prop)
  exact ((ENNReal.measurable_ofReal.comp hk.measurable).mul (hF.comp (hc2.comp
    hemb).measurable)).mul (hG.comp (hc1.comp hemb).measurable)
private lemma measurableEmbedding_negSphere : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E :=
    R3)).unitSphereEquiv :=
  let f := (LinearIsometryEquiv.neg ℝ (E := R3)).unitSphereEquiv
  let c := (LinearIsometryEquiv.neg ℝ (E := R3)).isometry_unitSphereEquiv.continuous
  (Homeomorph.mk ⟨f, f, fun _ ↦ Subtype.ext (by simp [f]), fun _ ↦ Subtype.ext (by simp [f])⟩ c
    c).measurableEmbedding

/-! ### 1. Gain, Loss-Frequency, and Full Inelastic Collision Operators -/
/-- Extended-nonnegative Lebesgue gain integral over `ℝ³ × S²` (`F` at `'v_*`, `G` at `'v₁`). -/
def inelasticGainLIntegral (α : ℝ) (F G : R3 → ℝ≥0∞) (v₁ : R3) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * α
    ^ 2)) * ∫⁻ vStar, ∫⁻ n : S2, ENNReal.ofReal |⟪v₁ - vStar, n.1⟫_ℝ| * F (preVStar α v₁ vStar n.1)
    * G (preV α v₁ vStar n.1) ∂μS ∂volume
/-- Definitional expansion of `inelasticGainLIntegral`. -/
theorem inelasticGainLIntegral_def (α : ℝ) (F G : R3 → ℝ≥0∞) (v₁ : R3) : inelasticGainLIntegral α F
    G v₁ = ENNReal.ofReal (1 / (2 * α ^ 2)) * ∫⁻ vStar, ∫⁻ n : S2, ENNReal.ofReal |⟪v₁ - vStar,
    n.1⟫_ℝ| * F (preVStar α v₁ vStar n.1) * G (preV α v₁ vStar n.1) ∂μS ∂volume := rfl
/-- Borel measurability of `inelasticGainLIntegral α F G` for measurable `F` and `G`. -/
theorem measurable_inelasticGainLIntegral (α : ℝ) {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG :
    Measurable G) : Measurable (inelasticGainLIntegral α F G) := measurable_const.mul
    (measurable_gainLIntegrand_triple α hF hG).lintegral_prod_right'.lintegral_prod_right'
/-- Monotonicity of `inelasticGainLIntegral` in both functional arguments. -/
theorem inelasticGainLIntegral_mono (α : ℝ) {F₁ F₂ G₁ G₂ : R3 → ℝ≥0∞} (hF : ∀ v, F₁ v ≤ F₂ v) (hG :
    ∀ v, G₁ v ≤ G₂ v) (v₁ : R3) : inelasticGainLIntegral α F₁ G₁ v₁ ≤ inelasticGainLIntegral α F₂
    G₂ v₁ := by
  rw [inelasticGainLIntegral_def, inelasticGainLIntegral_def]; gcongr; exacts [hF _, hG _]
/-- Real-valued inelastic Boltzmann gain operator `Q⁺(f, g)(v₁)` (`f` at `'v_*`, `g` at `'v₁`). -/
def inelasticGainOp (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) : ℝ := (1 / (2 * α ^ 2)) * ∫ p : R3 × S2, |⟪v₁
    - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1 p.2.1) ∂(volume.prod μS)
/-- Definitional expansion of `inelasticGainOp`. -/
theorem inelasticGainOp_def (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) : inelasticGainOp α f g v₁ = (1 / (2 *
    α ^ 2)) * ∫ p : R3 × S2, |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1
    p.2.1) ∂(volume.prod μS) := rfl
/-- Evaluation formula for `inelasticGainOp`. -/
@[simp, grind =] theorem inelasticGainOp_apply (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) : inelasticGainOp α
    f g v₁ = (1 / (2 * α ^ 2)) * ∫ p : R3 × S2, |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1)
    * g (preV α v₁ p.1 p.2.1) ∂(volume.prod μS) := rfl
/-- Nonnegativity of `inelasticGainOp α f g v₁` for `0 ≤ f` and `0 ≤ g`. -/
theorem inelasticGainOp_nonneg (α : ℝ) {f g : R3 → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (v₁ :
    R3) : 0 ≤ inelasticGainOp α f g v₁ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf _)) (hg _))
/-- Scalar homogeneity of `inelasticGainOp` in the right slot `g`. -/
theorem inelasticGainOp_mul_const_right (α c : ℝ) (f g : R3 → ℝ) (v₁ : R3) : inelasticGainOp α f
    (fun v ↦ c * g v) v₁ = c * inelasticGainOp α f g v₁ := by
  rw [inelasticGainOp_def, inelasticGainOp_def, show (fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| * f
    (preVStar α v₁ p.1 p.2.1) * (c * g (preV α v₁ p.1 p.2.1))) = fun p ↦ c * (|⟪v₁ - p.1, p.2.1⟫_ℝ|
    * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1 p.2.1))
    from funext fun _ ↦ by ring, integral_const_mul]; ring
private lemma measurable_gainIntegrand (α : ℝ) {f g : R3 → ℝ} (hf : Measurable f) (hg : Measurable
    g) (v₁ : R3) : Measurable fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1)
    * g (preV α v₁ p.1 p.2.1) := by
  obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
  have hk : Continuous fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| := (by fun_prop)
  have hemb : Continuous fun p : R3 × S2 ↦ ((v₁, p.1), p.2) := (by fun_prop)
  exact (hk.measurable.mul (hf.comp (hc2.comp hemb).measurable)).mul (hg.comp (hc1.comp
    hemb).measurable)
/-- Unconditional bridge `inelasticGainOp = (inelasticGainLIntegral ...).toReal` (`0 ≤ f, g`). -/
theorem inelasticGainOp_eq_toReal_inelasticGainLIntegral (α : ℝ) {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) (v₁ : R3) : inelasticGainOp α
    f g v₁ = (inelasticGainLIntegral α (fun v ↦ ENNReal.ofReal (f v)) (fun v ↦ ENNReal.ofReal (g
    v)) v₁).toReal := by
  have hh_meas := measurable_gainIntegrand α hf hg v₁
  have hh_nn : ∀ p : R3 × S2, 0 ≤ |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α
    v₁ p.1 p.2.1) := fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hf_nn _)) (hg_nn _)
  rw [inelasticGainOp_def, MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nn)
    hh_meas.aestronglyMeasurable, inelasticGainLIntegral_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (2 * α ^ 2)), lintegral_prod _
    hh_meas.ennreal_ofReal.aemeasurable]
  congr 2; refine lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hf_nn _)), ENNReal.ofReal_mul (abs_nonneg _)]
/-- Exact `ENNReal.ofReal` bridge when `inelasticGainLIntegral < ⊤`. -/
theorem ofReal_inelasticGainOp_eq_inelasticGainLIntegral (α : ℝ) {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) {v₁ : R3} (hfin :
    inelasticGainLIntegral α (fun v ↦ ENNReal.ofReal (f v)) (fun v ↦ ENNReal.ofReal (g v)) v₁ < ⊤)
    : ENNReal.ofReal (inelasticGainOp α f g v₁) = inelasticGainLIntegral α (fun v ↦ ENNReal.ofReal
    (f v)) (fun v ↦ ENNReal.ofReal (g v)) v₁ := by
  rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn hg_nn v₁,
    ENNReal.ofReal_toReal hfin.ne]
/-- Upper bound on `inelasticGainOp` from an `ENNReal.ofReal` bound on `inelasticGainLIntegral`. -/
theorem inelasticGainOp_le_of_lintegral_le (α : ℝ) {f g : R3 → ℝ} (hf : Measurable f) (hg :
    Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) {v₁ : R3} {B : ℝ} (hB : 0 ≤ B) (hle
    : inelasticGainLIntegral α (fun v ↦ ENNReal.ofReal (f v)) (fun v ↦ ENNReal.ofReal (g v)) v₁ ≤
    ENNReal.ofReal B) : inelasticGainOp α f g v₁ ≤ B := by
  rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn hg_nn v₁, ←
    ENNReal.toReal_ofReal hB]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
/-- Inner hemisphere representation of the spherical pre-collisional integral for `v₁ ≠ v_*`. -/
theorem half_mul_integral_sphereThree_preVel_eq_incomingHemisphere (α : ℝ) {f g : R3 → ℝ}
    {v₁ vStar : R3} (hne : v₁ ≠ vStar) (hh : Integrable (fun n : S2 ↦ |⟪v₁ - vStar, n.1⟫_ℝ| * f
      (preVStar α v₁ vStar n.1) * g (preV α v₁ vStar n.1)) μS) :
    (1 / 2 : ℝ) * (∫ n : S2, |⟪v₁ - vStar, n.1⟫_ℝ| * f (preVStar α v₁ vStar n.1) * g (preV α v₁
      vStar n.1) ∂μS) = ∫ n : incomingHemisphere (v₁ - vStar), |⟪v₁ - vStar, n.1.1⟫_ℝ| * f
      (preVStar α v₁ vStar n.1.1) * g (preV α v₁ vStar n.1.1) ∂incomingMeasure (v₁ - vStar) := by
  let ν := v₁ - vStar; have hν : ν ≠ 0 := sub_ne_zero.mpr hne
  let h : S2 → ℝ := fun n ↦ |⟪ν, n.1⟫_ℝ| * f (preVStar α v₁ vStar n.1) * g (preV α v₁ vStar n.1)
  let negMap := (LinearIsometryEquiv.neg ℝ (E := R3)).unitSphereEquiv
  have hmp_neg := measurePreserving_unitSphereEquiv (LinearIsometryEquiv.neg ℝ (E := R3))
  have hind : ((outgoingHemisphere ν).indicator h) ∘ negMap = (incomingHemisphere ν).indicator h :=
    funext fun n ↦ by
      have hc : ((negMap n : S2) : R3) = -n.1 := (by simp [negMap])
      have hm : negMap n ∈ outgoingHemisphere ν ↔ n ∈ incomingHemisphere ν := by
        rw [mem_outgoingHemisphere_iff, mem_incomingHemisphere_iff, hc, inner_neg_left,
          neg_lt_zero]
      have hev : h (negMap n) = h n := by
        dsimp only [h]; rw [hc, inner_neg_right, abs_neg, inelasticPreVelStar_neg_dir,
          inelasticPreVel_neg_dir]
      by_cases hn : n ∈ incomingHemisphere ν
      · rw [Function.comp_apply, Set.indicator_of_mem (hm.mpr hn), Set.indicator_of_mem hn, hev]
      · rw [Function.comp_apply, Set.indicator_of_notMem (mt hm.mp hn), Set.indicator_of_notMem hn]
  have hmeIn := MeasurableEmbedding.subtype_coe (measurableSet_incomingHemisphere ν)
  have hmeOut := MeasurableEmbedding.subtype_coe (measurableSet_outgoingHemisphere ν)
  rw [integral_sphere_eq_add_hemispheres hν hh]
  have hIn : (∫ n : incomingHemisphere ν, h n.1 ∂incomingMeasure ν) = ∫ n, (incomingHemisphere
    ν).indicator h n ∂μS := by
    rw [← hmeIn.integral_map, incomingMeasure_def, hmeIn.map_comap, Subtype.range_val, ←
      integral_indicator (measurableSet_incomingHemisphere ν)]
  have hOut : (∫ n : outgoingHemisphere ν, h n.1 ∂outgoingMeasure ν) = ∫ n, (incomingHemisphere
    ν).indicator h n ∂μS := by
    rw [← hmeOut.integral_map, outgoingMeasure_def, hmeOut.map_comap, Subtype.range_val, ←
      integral_indicator (measurableSet_outgoingHemisphere ν), ← hmp_neg.integral_comp
      measurableEmbedding_negSphere ((outgoingHemisphere ν).indicator h), show (fun x ↦
      (outgoingHemisphere ν).indicator h (negMap x)) = ((outgoingHemisphere ν).indicator h) ∘
      negMap from rfl, hind]
  change (1 / 2 : ℝ) * ((∫ n : incomingHemisphere ν, h n.1 ∂incomingMeasure ν) + (∫ n :
    outgoingHemisphere ν, h n.1 ∂outgoingMeasure ν)) = _; rw [hIn, hOut]; ring
/-- Full incoming-hemisphere representation of `inelasticGainOp α f g v₁`. -/
theorem inelasticGainOp_eq_hemisphere_integral (α : ℝ) {f g : R3 → ℝ} {v₁ : R3} (hint : Integrable
    (fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1
    p.2.1)) (volume.prod μS)) : inelasticGainOp α f g v₁ = (1 / α ^ 2) * ∫ vStar, (∫ n :
    incomingHemisphere (v₁ - vStar), |⟪v₁ - vStar, n.1.1⟫_ℝ| * f (preVStar α v₁ vStar n.1.1) * g
    (preV α v₁ vStar n.1.1) ∂incomingMeasure (v₁ - vStar)) := by
  rw [inelasticGainOp_def, integral_prod _ hint,
    show (1 / (2 * α ^ 2) : ℝ) = (1 / α ^ 2) * (1 / 2) by ring, mul_assoc, ← integral_const_mul]
  congr 1; have hae : ∀ᵐ vStar : R3 ∂volume, v₁ ≠ vStar := by
    rw [ae_iff, show {vStar : R3 | ¬ v₁ ≠ vStar} = {v₁} by ext x; simp [eq_comm]]; simp
  refine integral_congr_ae ?_; filter_upwards [hae, hint.prod_right_ae] with _ hne hh
  exact half_mul_integral_sphereThree_preVel_eq_incomingHemisphere α hne hh
/-- Hard-sphere inelastic loss collision frequency `L(f)(v₁) = π ∫ ‖v₁ - v_*‖ f(v_*) dv_*`. -/
def inelasticLossFreq (f : R3 → ℝ) (v₁ : R3) : ℝ := Real.pi * ∫ vStar, ‖v₁ - vStar‖ * f vStar
/-- Definitional expansion of `inelasticLossFreq`. -/
theorem inelasticLossFreq_def (f : R3 → ℝ) (v₁ : R3) : inelasticLossFreq f v₁ = Real.pi * ∫ vStar,
    ‖v₁ - vStar‖ * f vStar := rfl
/-- Evaluation formula for `inelasticLossFreq`. -/
@[simp, grind =] theorem inelasticLossFreq_apply (f : R3 → ℝ) (v₁ : R3) : inelasticLossFreq f v₁ =
    Real.pi * ∫ vStar, ‖v₁ - vStar‖ * f vStar := rfl
/-- Nonnegativity of `inelasticLossFreq f v₁` for `0 ≤ f`. -/
theorem inelasticLossFreq_nonneg {f : R3 → ℝ} (hf : ∀ v, 0 ≤ f v) (v₁ : R3) : 0 ≤ inelasticLossFreq
    f v₁ := mul_nonneg Real.pi_pos.le (integral_nonneg fun vStar ↦ mul_nonneg (norm_nonneg _) (hf
    vStar))
/-- Spherical-flux representation of `inelasticLossFreq` over `S2`. -/
theorem inelasticLossFreq_eq_sphere_integral (f : R3 → ℝ) (v₁ : R3) : inelasticLossFreq f v₁ = (1 /
    2) * ∫ vStar, (∫ n : S2, |⟪v₁ - vStar, n.1⟫_ℝ| * f vStar ∂μS) := by
  rw [show (fun vStar : R3 ↦ ∫ n : S2, |⟪v₁ - vStar, n.1⟫_ℝ| * f vStar ∂μS) = fun vStar ↦ (2 *
    Real.pi) * (‖v₁ - vStar‖ * f vStar) from funext fun _ ↦ (by
      rw [integral_mul_const, integral_sphereThree_abs_inner]; ring),
    integral_const_mul, inelasticLossFreq_def]; ring
/-- Incoming-hemisphere representation of `inelasticLossFreq`. -/
theorem inelasticLossFreq_eq_hemisphere_integral (f : R3 → ℝ) (v₁ : R3) : inelasticLossFreq f v₁ =
    ∫ vStar, (∫ n : incomingHemisphere (v₁ - vStar), |⟪v₁ - vStar, n.1.1⟫_ℝ| * f vStar
    ∂incomingMeasure (v₁ - vStar)) := by
  rw [show (fun vStar : R3 ↦ ∫ n : incomingHemisphere (v₁ - vStar), |⟪v₁ - vStar, n.1.1⟫_ℝ| * f
    vStar ∂incomingMeasure (v₁ - vStar)) = fun vStar ↦ Real.pi * (‖v₁ - vStar‖ * f vStar) from
    funext fun _ ↦ by rw [integral_mul_const, integral_incomingHemisphere_abs_inner]; ring,
    integral_const_mul, inelasticLossFreq_def]
/-- Full inelastic Boltzmann collision operator `Q(f, g)(v₁) = Q⁺(f, g)(v₁) - g(v₁) L(f)(v₁)`. -/
def inelasticCollisionOp (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) : ℝ := inelasticGainOp α f g v₁ - g v₁ *
    inelasticLossFreq f v₁
/-- Definitional expansion of `inelasticCollisionOp`. -/
theorem inelasticCollisionOp_def (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) : inelasticCollisionOp α f g v₁ =
    inelasticGainOp α f g v₁ - g v₁ * inelasticLossFreq f v₁ := rfl
/-- Evaluation formula for `inelasticCollisionOp`. -/
@[simp, grind =] theorem inelasticCollisionOp_apply (α : ℝ) (f g : R3 → ℝ) (v₁ : R3) :
    inelasticCollisionOp α f g v₁ = inelasticGainOp α f g v₁ - g v₁ * inelasticLossFreq f v₁ := rfl
/-- Right scalar homogeneity `Q(f, c • g)(v₁) = c * Q(f, g)(v₁)`. -/
theorem inelasticCollisionOp_mul_const_right (α c : ℝ) (f g : R3 → ℝ) (v₁ : R3) :
    inelasticCollisionOp α f (fun v ↦ c * g v) v₁ = c * inelasticCollisionOp α f g v₁ := by
  rw [inelasticCollisionOp_def, inelasticCollisionOp_def, inelasticGainOp_mul_const_right]; ring

/-! ### 2. Weak Formulations in `n`- and `σ`-Coordinates -/
/-- Extended-nonnegative weak formulation of `inelasticGainLIntegral` in `n`-coordinates. -/
theorem lintegral_inelasticGainLIntegral_mul {α : ℝ} (hα : 0 < α) {F G Φ : R3 → ℝ≥0∞} (hF :
    Measurable F) (hG : Measurable G) (hΦ : Measurable Φ) : ∫⁻ v₁, inelasticGainLIntegral α F G v₁
    * Φ v₁ = ENNReal.ofReal (1 / 2) * ∫⁻ v, ∫⁻ vStar, ∫⁻ n : S2, ENNReal.ofReal |⟪v - vStar,
    n.1⟫_ℝ| * F vStar * G v * Φ (postV α v vStar n.1) ∂μS ∂volume ∂volume := by
  let H : TripleSpace → ℝ≥0∞ := fun q ↦ ENNReal.ofReal |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * F (preVStar α
    q.1.1 q.1.2 q.2.1) * G (preV α q.1.1 q.1.2 q.2.1) * Φ q.1.1
  have hH_meas : Measurable H := (measurable_gainLIntegrand_triple α hF hG).mul (hΦ.comp
    (continuous_fst.comp continuous_fst).measurable)
  have hpull : (fun v₁ : R3 ↦ inelasticGainLIntegral α F G v₁ * Φ v₁) = fun v₁ ↦ ENNReal.ofReal (1
    / (2 * α ^ 2)) * ∫⁻ vStar, ∫⁻ n : S2, H ((v₁, vStar), n) ∂μS ∂volume := by
    ext v₁; have hb := measurable_gainLIntegrand_slice α hF hG v₁
    rw [inelasticGainLIntegral_def, mul_assoc, ← lintegral_prod _ hb.aemeasurable, ←
      lintegral_mul_const _ hb, lintegral_prod _ (hb.mul_const (Φ v₁)).aemeasurable]
  rw [hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod _
    hH_meas.lintegral_prod_right'.aemeasurable, ← lintegral_prod _ hH_meas.aemeasurable,
    lintegral_prod_symm _ hH_meas.aemeasurable, show ENNReal.ofReal (1 / (2 * α ^ 2)) =
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / α ^ 2) by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring,
    mul_assoc]; congr 1; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hslice (n : S2) : ENNReal.ofReal (1 / α ^ 2) * (∫⁻ q : R3 × R3, H (q, n) ∂(volume.prod
    volume)) = ∫⁻ p : R3 × R3, ENNReal.ofReal |⟪p.1 - p.2, n.1⟫_ℝ| * F p.2 * G p.1 * Φ (postV α p.1
    p.2 n.1) ∂(volume.prod volume) := by
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
    have hemb : Continuous fun q : R3 × R3 ↦ (q, n) := (by fun_prop)
    let K : R3 × R3 → ℝ≥0∞ := fun q ↦ F (preVStar α q.1 q.2 n.1) * G (preV α q.1 q.2 n.1) * Φ q.1
    have hK : Measurable K := ((hF.comp (hc2.comp hemb).measurable).mul (hG.comp (hc1.comp
      hemb).measurable)).mul (hΦ.comp continuous_fst.measurable)
    rw [show (fun q : R3 × R3 ↦ H (q, n)) = fun q ↦ ENNReal.ofReal |⟪q.1 - q.2, n.1⟫_ℝ| * K q from
      funext fun _ ↦ by simp only [H, K, mul_assoc],
      ← lintegral_abs_inner_comp_inelasticCollisionCLE hα hn hK]
    refine lintegral_congr fun p ↦ ?_; dsimp only [K]
    rw [inelasticCollisionCLE_apply, inelasticPreVelStar_post hα.ne' p.1 p.2 hn,
      inelasticPreVel_post hα.ne' p.1 p.2 hn]; dsimp only; ac_rfl
  rw [lintegral_congr hslice]
  have hk : Continuous fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| := (by fun_prop)
  have hH' : Measurable fun q : TripleSpace ↦ ENNReal.ofReal |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * F q.1.2 *
    G q.1.1 * Φ (postV α q.1.1 q.1.2 q.2.1) := (((ENNReal.measurable_ofReal.comp hk.measurable).mul
    (hF.comp (continuous_snd.comp continuous_fst).measurable)).mul (hG.comp (continuous_fst.comp
    continuous_fst).measurable)).mul (hΦ.comp (continuous_postVel_triple α).measurable)
  rw [← lintegral_prod_symm _ hH'.aemeasurable, lintegral_prod _ hH'.aemeasurable, lintegral_prod _
    hH'.lintegral_prod_right'.aemeasurable]
/-- Coordinate bridge `v' = inelasticPostVelSigma α v v_* (collisionSigmaDir u n)` for `v ≠ v_*`. -/
theorem inelasticPostVel_eq_sigma_collisionSigmaDir (α : ℝ) {v vStar : R3} (hne : v ≠ vStar) (n :
    R3) : postV α v vStar n = inelasticPostVelSigma α v vStar (collisionSigmaDir (‖vStar - v‖⁻¹ •
    (vStar - v)) n) := by
  have hr : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  let β := restitutionBeta α
  have hdir : (β / 2 * ‖v - vStar‖) • collisionSigmaDir (‖vStar - v‖⁻¹ • (vStar - v)) n = -(β * ⟪v
    - vStar, n⟫_ℝ) • n + (β / 2) • (v - vStar) := by
    rw [norm_sub_rev vStar v, collisionSigmaDir_def, show vStar - v = -(v - vStar) by abel,
      smul_neg, inner_neg_left, inner_smul_left, RCLike.conj_to_real, sub_neg_eq_add, smul_add,
      smul_smul, smul_smul,
      show β / 2 * ‖v - vStar‖ * (2 * -(‖v - vStar‖⁻¹ * ⟪v - vStar, n⟫_ℝ)) = -(β * ⟪v - vStar,
        n⟫_ℝ)
        by field_simp [hr], show β / 2 * ‖v - vStar‖ * ‖v - vStar‖⁻¹ = β / 2 by field_simp [hr]]
  rw [inelasticPostVelSigma_def, hdir, inelasticPostVel_def]; module
/-- Partner bridge `v_*' = inelasticPostVelStarSigma α v v_* (collisionSigmaDir u n)`. -/
theorem inelasticPostVelStar_eq_sigma_collisionSigmaDir (α : ℝ) {v vStar : R3} (hne : v ≠ vStar) (n
    : R3) : postVStar α v vStar n = inelasticPostVelStarSigma α v vStar (collisionSigmaDir (‖vStar
    - v‖⁻¹ • (vStar - v)) n) := by
  have h1 := inelasticPostVel_add_star α v vStar n
  have h2 := inelasticPostVelSigma_add_star α v vStar (collisionSigmaDir (‖vStar - v‖⁻¹ • (vStar -
    v)) n); rw [inelasticPostVel_eq_sigma_collisionSigmaDir α hne n] at h1
  exact add_left_cancel (h1.trans h2.symm)
/-- Extended-nonnegative weak formulation of `inelasticGainLIntegral` in `σ`-coordinates. -/
theorem lintegral_inelasticGainLIntegral_mul_sigma {α : ℝ} (hα : 0 < α) {F G Φ : R3 → ℝ≥0∞} (hF :
    Measurable F) (hG : Measurable G) (hΦ : Measurable Φ) : ∫⁻ v₁, inelasticGainLIntegral α F G v₁
    * Φ v₁ = ENNReal.ofReal (1 / 4) * ∫⁻ v, ∫⁻ vStar, ∫⁻ σ : S2, ENNReal.ofReal ‖v - vStar‖ * F
    vStar * G v * Φ (inelasticPostVelSigma α v vStar σ.1) ∂μS ∂volume ∂volume := by
  rw [lintegral_inelasticGainLIntegral_mul hα hF hG hΦ]
  have hpair (v vStar : R3) : (∫⁻ n : S2, ENNReal.ofReal |⟪v - vStar, n.1⟫_ℝ| * F vStar * G v * Φ
    (postV α v vStar n.1) ∂μS) = ENNReal.ofReal (1 / 2) * ∫⁻ σ : S2, ENNReal.ofReal ‖v - vStar‖ * F
    vStar * G v * Φ (inelasticPostVelSigma α v vStar σ.1) ∂μS := by
    by_cases hne : v = vStar
    · subst hne; simp
    · let u : S2 := ⟨‖vStar - v‖⁻¹ • (vStar - v), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm
      (sub_ne_zero.mpr (Ne.symm hne)))⟩
      let Ψ : R3 → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ‖v - vStar‖ * F vStar * G v * Φ
        (inelasticPostVelSigma α v vStar w)
      have hcont : Continuous fun w : R3 ↦ inelasticPostVelSigma α v vStar w := by
        simp only [inelasticPostVelSigma_def]; fun_prop
      have hcongr : (fun n : S2 ↦ ENNReal.ofReal |⟪v - vStar, n.1⟫_ℝ| * F vStar * G v * Φ (postV α
        v vStar n.1)) = fun n ↦ ENNReal.ofReal |⟪u.1, n.1⟫_ℝ| * Ψ (collisionSigmaDir u.1 n.1) :=
        funext fun n ↦ by
        have hu : ‖v - vStar‖ • u.1 = -(v - vStar) := by
          change ‖v - vStar‖ • (‖vStar - v‖⁻¹ • (vStar - v)) = -(v - vStar)
          rw [norm_sub_rev vStar v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr
            (sub_ne_zero.mpr hne)), one_smul]; abel
        have h := congrArg (fun x : R3 ↦ |⟪x, n.1⟫_ℝ|) hu
        simp only [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg _),
          inner_neg_left, abs_neg] at h
        rw [← h, ENNReal.ofReal_mul (norm_nonneg _), inelasticPostVel_eq_sigma_collisionSigmaDir α
          hne n.1]; dsimp only [Ψ]; ac_rfl
      have hΨ_meas : Measurable Ψ := measurable_const.mul (hΦ.comp hcont.measurable)
      rw [hcongr, lintegral_sphereThree_abs_inner_collisionSigmaDir u hΨ_meas]
  simp_rw [hpair, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 2; norm_num
private lemma measurable_triple_post (α : ℝ) {f g φ : R3 → ℝ} (hf : Measurable f) (hg : Measurable
    g) (hφ : Measurable φ) : Measurable fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2
    * g q.1.1 * φ (postV α q.1.1 q.1.2 q.2.1) := by
  have hk : Continuous fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| := (by fun_prop)
  exact ((hk.measurable.mul (hf.comp (continuous_snd.comp continuous_fst).measurable)).mul (hg.comp
    (continuous_fst.comp continuous_fst).measurable)).mul (hφ.comp (continuous_postVel_triple
    α).measurable)
/-- General Bochner weak identity for `inelasticCollisionOp α f g` against `φ`. -/
theorem integral_inelasticCollisionOp_mul_of_integrable {α : ℝ} (hα : 0 < α) {f g φ : R3 → ℝ} (hf :
    Measurable f) (hg : Measurable g) (hφ : Measurable φ) (hgain_int : Integrable (fun q : (R3 ×
    R3) × S2 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * g q.1.1 * φ (postV α q.1.1 q.1.2 q.2.1))
    ((volume.prod volume).prod μS)) (hloss_int : Integrable (fun q : (R3 × R3) × S2 ↦ |⟪q.1.1 -
    q.1.2, q.2.1⟫_ℝ| * f q.1.2 * g q.1.1 * φ q.1.1) ((volume.prod volume).prod μS)) : Integrable
    (fun v₁ ↦ inelasticCollisionOp α f g v₁ * φ v₁) volume ∧ (∫ v₁, inelasticCollisionOp α f g v₁ *
    φ v₁) = (1 / 2) * ∫ q : (R3 × R3) × S2, |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * g q.1.1 * (φ
    (postV α q.1.1 q.1.2 q.2.1) - φ q.1.1) ∂((volume.prod volume).prod μS) := by
  let μ₂ : Measure (R3 × S2) := (volume : Measure R3).prod μS
  let eAssoc := MeasurableEquiv.prodAssoc (α := R3) (β := R3) (γ := S2)
  have hmp_assoc : MeasurePreserving eAssoc tripleMeasure ((volume : Measure R3).prod μ₂) :=
    measurePreserving_prodAssoc (volume : Measure R3) (volume : Measure R3) μS
  let K : TripleSpace → ℝ := fun q ↦ f (preVStar α q.1.1 q.1.2 q.2.1) * g (preV α q.1.1 q.1.2
    q.2.1) * φ q.1.1
  let J : R3 × (R3 × S2) → ℝ := fun r ↦ (1 / (2 * α ^ 2)) * (|⟪r.1 - r.2.1, r.2.2.1⟫_ℝ| * f
    (preVStar α r.1 r.2.1 r.2.2.1) * g (preV α r.1 r.2.1 r.2.2.1)) * φ r.1
  obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
  have hK_meas : Measurable K := ((hf.comp hc2.measurable).mul (hg.comp hc1.measurable)).mul
    (hφ.comp (continuous_fst.comp continuous_fst).measurable)
  have hJe_eq : (fun q ↦ J (eAssoc q)) = fun q ↦ (1 / 2) * ((1 / α ^ 2) * (|⟪q.1.1 - q.1.2,
    q.2.1⟫_ℝ| * K q)) := funext fun q ↦ by
    change (1 / (2 * α ^ 2)) * (|⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f (preVStar α q.1.1 q.1.2 q.2.1) * g
      (preV α q.1.1 q.1.2 q.2.1)) * φ q.1.1 = _; dsimp only [K]; ring
  have hJ_meas : Measurable (fun q ↦ J (eAssoc q)) := by
    have hk : Continuous fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| := (by fun_prop)
    rw [hJe_eq]; exact measurable_const.mul (measurable_const.mul (hk.measurable.mul hK_meas))
  have hJ_int_μ₃ : Integrable (fun q ↦ J (eAssoc q)) tripleMeasure := by
    refine ⟨hJ_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ q, ‖J (eAssoc q)‖ₑ ∂tripleMeasure) < ⊤
    rw [lintegral_prod_symm _ hJ_meas.eNorm.aemeasurable]
    have hsl (n : S2) : (∫⁻ p : R3 × R3, ‖J (eAssoc (p, n))‖ₑ ∂(volume.prod volume)) =
      ENNReal.ofReal (1 / 2) * ∫⁻ p : R3 × R3, ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f p.2 * g p.1 * φ (postV α
      p.1 p.2 n.1)‖ₑ ∂(volume.prod volume) := by
      have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      have hKn : Measurable fun q : R3 × R3 ↦ ‖K (q, n)‖ₑ := (hK_meas.comp (by fun_prop :
        Continuous fun q : R3 × R3 ↦ (q, n)).measurable).eNorm
      have heq1 : (fun p : R3 × R3 ↦ ‖J (eAssoc (p, n))‖ₑ) = fun p ↦ ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal (1 / α ^ 2) * (ENNReal.ofReal |⟪p.1 - p.2, n.1⟫_ℝ| * ‖K (p, n)‖ₑ)) :=
        funext fun p ↦ by
          rw [congrFun hJe_eq (p, n), eNorm_mul, eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs (1
            / 2), Real.eNorm_eq_ofReal_abs (1 / α ^ 2), Real.eNorm_eq_ofReal_abs |⟪p.1 - p.2,
            n.1⟫_ℝ|, abs_of_pos (by norm_num), abs_of_pos (by positivity), abs_abs]
      rw [heq1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top, ← lintegral_abs_inner_comp_inelasticCollisionCLE hα hn hKn]; congr 1
      refine lintegral_congr fun p ↦ ?_; dsimp only [K]
      rw [inelasticCollisionCLE_apply, inelasticPreVelStar_post hα.ne' p.1 p.2 hn,
        inelasticPreVel_post hα.ne' p.1 p.2 hn]; dsimp only
      rw [show |⟪p.1 - p.2, n.1⟫_ℝ| * f p.2 * g p.1 * φ (postV α p.1 p.2 n.1) =
          |⟪p.1 - p.2, n.1⟫_ℝ| * (f p.2 * g p.1 * φ (postV α p.1 p.2 n.1)) by ring,
        eNorm_mul (|⟪p.1 - p.2, n.1⟫_ℝ|), Real.eNorm_eq_ofReal_abs |⟪p.1 - p.2, n.1⟫_ℝ|, abs_abs]
    simp_rw [hsl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod_symm _
      (measurable_triple_post α hf hg hφ).eNorm.aemeasurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgain_int.2
  have hJ_int : Integrable J ((volume : Measure R3).prod μ₂) := (hmp_assoc.integrable_comp_emb
    eAssoc.measurableEmbedding).mp hJ_int_μ₃
  have hgain_fn : (fun v₁ : R3 ↦ inelasticGainOp α f g v₁ * φ v₁) = fun v₁ ↦ ∫ p, J (v₁, p) ∂μ₂ :=
    funext fun _ ↦ by
    dsimp only [J, inelasticGainOp]; rw [integral_mul_const, integral_const_mul]
  have hgain_v₁_int : Integrable (fun v₁ ↦ inelasticGainOp α f g v₁ * φ v₁) volume := hgain_fn ▸
    hJ_int.integral_prod_left
  have hgain_eval : (∫ v₁, inelasticGainOp α f g v₁ * φ v₁) = (1 / 2) * ∫ q, |⟪q.1.1 - q.1.2,
    q.2.1⟫_ℝ| * f q.1.2 * g q.1.1 * φ (postV α q.1.1 q.1.2 q.2.1) ∂tripleMeasure := by
    rw [hgain_fn, ← integral_prod J hJ_int, ← hmp_assoc.integral_comp eAssoc.measurableEmbedding J,
      integral_prod_symm _ hJ_int_μ₃, integral_prod_symm _ hgain_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_); dsimp only
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    rw [show (fun q : R3 × R3 ↦ J (eAssoc (q, n))) = fun q ↦ (1 / 2) * ((1 / α ^ 2) * (|⟪q.1 - q.2,
      n.1⟫_ℝ| * K (q, n))) from funext fun q ↦ congrFun hJe_eq (q, n), integral_const_mul,
      integral_const_mul, ← integral_abs_inner_comp_inelasticCollisionCLE hα hn (fun q ↦ K (q, n))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [K]
    rw [inelasticCollisionCLE_apply, inelasticPreVelStar_post hα.ne' p.1 p.2 hn,
      inelasticPreVel_post hα.ne' p.1 p.2 hn]; ring
  have hpair_eq : (fun p : R3 × R3 ↦ (1 / 2 : ℝ) * ∫ n : S2, |⟪p.1 - p.2, n.1⟫_ℝ| * f p.2 * g p.1 *
    φ p.1 ∂μS) = fun p ↦ (g p.1 * φ p.1 * Real.pi) * (‖p.1 - p.2‖ * f p.2) := funext fun p ↦ by
    rw [show (fun n : S2 ↦ |⟪p.1 - p.2, n.1⟫_ℝ| * f p.2 * g p.1 * φ p.1) =
      fun n ↦ |⟪p.1 - p.2, n.1⟫_ℝ| * (f p.2 * g p.1 * φ p.1) from funext fun _ ↦ by ring,
      integral_mul_const, integral_sphereThree_abs_inner]; ring
  have hpair_int : Integrable (fun p : R3 × R3 ↦ (g p.1 * φ p.1 * Real.pi) * (‖p.1 - p.2‖ * f p.2))
    (volume.prod volume) := hpair_eq ▸ hloss_int.integral_prod_left.const_mul (1 / 2)
  have hloss_fn : (fun v₁ : R3 ↦ ∫ vStar, (g v₁ * φ v₁ * Real.pi) * (‖v₁ - vStar‖ * f vStar)) = fun
    v₁ ↦ g v₁ * inelasticLossFreq f v₁ * φ v₁ := funext fun _ ↦ by
    rw [integral_const_mul, inelasticLossFreq_def]; ring
  have hloss_v₁_int := hloss_fn ▸ hpair_int.integral_prod_left
  have hloss_eval : (∫ v₁, g v₁ * inelasticLossFreq f v₁ * φ v₁) = (1 / 2) * ∫ q, |⟪q.1.1 - q.1.2,
    q.2.1⟫_ℝ| * f q.1.2 * g q.1.1 * φ q.1.1 ∂tripleMeasure := by
    rw [← hloss_fn, ← integral_prod _ hpair_int, ← hpair_eq, integral_const_mul, integral_prod _
      hloss_int]
  have hsub_fn : (fun v₁ ↦ inelasticCollisionOp α f g v₁ * φ v₁) = fun v₁ ↦ inelasticGainOp α f g
    v₁ * φ v₁ - g v₁ * inelasticLossFreq f v₁ * φ v₁ :=
    funext fun _ ↦ by rw [inelasticCollisionOp_def]; ring
  refine ⟨hsub_fn ▸ hgain_v₁_int.sub hloss_v₁_int, ?_⟩
  rw [hsub_fn, integral_sub hgain_v₁_int hloss_v₁_int, hgain_eval, hloss_eval, ← mul_sub, ←
    integral_sub hgain_int hloss_int]; congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
/-- Symmetric 4-term Bochner weak identity for `inelasticCollisionOp α f f` against `φ`. -/
theorem integral_inelasticCollisionOp_self_mul_of_integrable {α : ℝ} (hα : 0 < α) {f φ : R3 → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (hgain_int : Integrable (fun q : (R3 × R3) × S2 ↦
    |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * φ (postV α q.1.1 q.1.2 q.2.1)) ((volume.prod
    volume).prod μS)) (hloss_int : Integrable (fun q : (R3 × R3) × S2 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ|
    * f q.1.2 * f q.1.1 * φ q.1.1) ((volume.prod volume).prod μS)) : Integrable (fun v₁ ↦
    inelasticCollisionOp α f f v₁ * φ v₁) volume ∧ Integrable (fun q : (R3 × R3) × S2 ↦ |⟪q.1.1 -
    q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * (φ (postV α q.1.1 q.1.2 q.2.1) + φ (postVStar α q.1.1
    q.1.2 q.2.1) - φ q.1.1 - φ q.1.2)) ((volume.prod volume).prod μS) ∧ (∫ v₁, inelasticCollisionOp
    α f f v₁ * φ v₁) = (1 / 4) * ∫ q : (R3 × R3) × S2, |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f
    q.1.1 * (φ (postV α q.1.1 q.1.2 q.2.1) + φ (postVStar α q.1.1 q.1.2 q.2.1) - φ q.1.1 - φ q.1.2)
    ∂((volume.prod volume).prod μS) := by
  obtain ⟨hv₁_int, heval2⟩ := integral_inelasticCollisionOp_mul_of_integrable hα hf hf hφ hgain_int
    hloss_int; let swap3 : TripleSpace → TripleSpace := Prod.map Prod.swap id
  have hmp_swap : MeasurePreserving swap3 tripleMeasure tripleMeasure :=
    (Measure.measurePreserving_swap (μ := (volume : Measure R3)) (ν := (volume : Measure R3))).prod
    (MeasurePreserving.id μS)
  have hemb_swap : MeasurableEmbedding swap3 := ((Homeomorph.prodComm R3 R3).prodCongr
    (Homeomorph.refl (S2))).measurableEmbedding
  let D : TripleSpace → ℝ := fun q ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * (φ (postV α
    q.1.1 q.1.2 q.2.1) - φ q.1.1)
  have hD_int : Integrable D tripleMeasure := (hgain_int.sub hloss_int).congr
    (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply, D]; ring)
  have hD_swap_int : Integrable (fun q ↦ D (swap3 q)) tripleMeasure :=
    (hmp_swap.integrable_comp_emb hemb_swap).mpr hD_int
  have h4_eq : (fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * (φ (postV α
    q.1.1 q.1.2 q.2.1) + φ (postVStar α q.1.1 q.1.2 q.2.1) - φ q.1.1 - φ q.1.2)) = fun q ↦ D q + D
    (swap3 q) := funext fun ⟨⟨v, vStar⟩, n⟩ ↦ by
    dsimp only [D, swap3, Prod.map_apply, Prod.swap_prod_mk, id_eq]
    rw [← neg_sub v vStar, inner_neg_left, abs_neg, inelasticPostVel_swap α v vStar n.1]; ring
  refine ⟨hv₁_int, h4_eq ▸ hD_int.add hD_swap_int, ?_⟩
  rw [heval2, h4_eq, integral_add hD_int hD_swap_int, hmp_swap.integral_comp hemb_swap D]
  dsimp only [D]; ring
private lemma integrable_triple_post_of_L1_2_linear (α : ℝ) {f g φ : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hφ : Measurable φ) (hf_int : Integrable (fun v ↦ |f v| * (1 + ‖v‖ ^ 2))
    volume) (hg_int : Integrable (fun v ↦ |g v| * (1 + ‖v‖ ^ 2)) volume) {C : ℝ} (hφ_bdd : ∀ v, |φ
    v| ≤ C * (1 + ‖v‖)) : Integrable (fun q : TripleSpace ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 *
    g q.1.1 * φ (postV α q.1.1 q.1.2 q.2.1)) tripleMeasure := by
  have hC : 0 ≤ C := (by simpa using (abs_nonneg (φ 0)).trans (hφ_bdd 0))
  let b := |restitutionBeta α|; let K : ℝ := 4 * (1 + b) * C
  have hmaj : Integrable (fun q : TripleSpace ↦ K * ((|g q.1.1| * (1 + ‖q.1.1‖ ^ 2)) * (|f q.1.2| *
    (1 + ‖q.1.2‖ ^ 2)))) tripleMeasure := (((hg_int.mul_prod hf_int).mul_prod (integrable_const (1
    : ℝ))).const_mul K).congr (ae_of_all _ fun _ ↦ by simp [mul_one])
  refine hmaj.mono' (measurable_triple_post α hf hg hφ).aestronglyMeasurable (ae_of_all _ fun q ↦
    ?_)
  have hn1 : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
  have hker : |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| ≤ 1 + ‖q.1.1‖ + ‖q.1.2‖ := by
    have h1 := (abs_real_inner_le_norm (q.1.1 - q.1.2) q.2.1).trans_eq (by rw [hn1, mul_one])
    linarith [norm_sub_le q.1.1 q.1.2]
  have hpost : 1 + ‖postV α q.1.1 q.1.2 q.2.1‖ ≤ (1 + b) * (1 + ‖q.1.1‖ + ‖q.1.2‖) := by
    have htri := (norm_sub_le q.1.1 ((restitutionBeta α * ⟪q.1.1 - q.1.2, q.2.1⟫_ℝ) • q.2.1)).trans
      (by rw [norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_mul])
    rw [← inelasticPostVel_def] at htri
    nlinarith [show 0 ≤ b from abs_nonneg _, norm_nonneg q.1.1, norm_nonneg q.1.2]
  have hφ_le : |φ (postV α q.1.1 q.1.2 q.2.1)| ≤ C * (1 + b) * (1 + ‖q.1.1‖ + ‖q.1.2‖) := (hφ_bdd
    _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpost hC)
  have hsq : (1 + ‖q.1.1‖ + ‖q.1.2‖) ^ 2 ≤ 4 * (1 + ‖q.1.1‖ ^ 2) * (1 + ‖q.1.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖q.1.1‖ - 1), sq_nonneg (‖q.1.2‖ - 1), sq_nonneg (‖q.1.1‖ - ‖q.1.2‖),
      sq_nonneg (‖q.1.1‖ * ‖q.1.2‖), norm_nonneg q.1.1, norm_nonneg q.1.2]
  have hb0 : 0 ≤ b := abs_nonneg _; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_abs]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hker (abs_nonneg (f
    q.1.2))) (abs_nonneg (g q.1.1))) hφ_le (abs_nonneg _) (by positivity)
  have h2 : C * (1 + b) * (|f q.1.2| * |g q.1.1|) * (1 + ‖q.1.1‖ + ‖q.1.2‖) ^ 2 ≤ K * ((|g q.1.1| *
    (1 + ‖q.1.1‖ ^ 2)) * (|f q.1.2| * (1 + ‖q.1.2‖ ^ 2))) := (mul_le_mul_of_nonneg_left hsq (by
    positivity)).trans_eq (by dsimp only [K]; ring)
  linarith [show (1 + ‖q.1.1‖ + ‖q.1.2‖) * |f q.1.2| * |g q.1.1| * (C * (1 + b) * (1 + ‖q.1.1‖ +
    ‖q.1.2‖)) = C * (1 + b) * (|f q.1.2| * |g q.1.1|) * (1 + ‖q.1.1‖ + ‖q.1.2‖) ^ 2 by ring]
/-- Bochner weak identity for `inelasticCollisionOp α f g` against `|φ(v)| ≤ C (1 + ‖v‖)`. -/
theorem integral_inelasticCollisionOp_mul {α : ℝ} (hα : 0 < α) {f g φ : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hφ : Measurable φ) (hf_int : Integrable (fun v ↦ |f v| * (1 + ‖v‖ ^ 2))
    volume) (hg_int : Integrable (fun v ↦ |g v| * (1 + ‖v‖ ^ 2)) volume)
    {C : ℝ} (hφ_bdd : ∀ v, |φ v| ≤ C * (1 + ‖v‖)) :
    Integrable (fun v₁ ↦ inelasticCollisionOp α f g v₁ * φ v₁) volume ∧ (∫ v₁, inelasticCollisionOp
      α f g v₁ * φ v₁) = (1 / 2) * ∫ q : (R3 × R3) × S2, |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * g
      q.1.1 * (φ (postV α q.1.1 q.1.2 q.2.1) - φ q.1.1) ∂((volume.prod volume).prod μS) :=
  integral_inelasticCollisionOp_mul_of_integrable hα hf hg hφ
    (integrable_triple_post_of_L1_2_linear α hf hg hφ hf_int hg_int hφ_bdd)
    ((integrable_triple_post_of_L1_2_linear (-1) hf hg hφ hf_int hg_int hφ_bdd).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [inelasticPostVel_def, restitutionBeta_def]; norm_num))
/-- Symmetric 4-term Bochner weak identity for `inelasticCollisionOp α f f` (`f ∈ L¹₂`). -/
theorem integral_inelasticCollisionOp_self_mul {α : ℝ} (hα : 0 < α) {f φ : R3 → ℝ} (hf : Measurable
    f) (hφ : Measurable φ) (hf_int : Integrable (fun v ↦ |f v| * (1 + ‖v‖ ^ 2)) volume)
    {C : ℝ} (hφ_bdd : ∀ v, |φ v| ≤ C * (1 + ‖v‖)) :
    Integrable (fun v₁ ↦ inelasticCollisionOp α f f v₁ * φ v₁) volume ∧ Integrable (fun q : (R3 ×
      R3) × S2 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * (φ (postV α q.1.1 q.1.2 q.2.1) +
      φ (postVStar α q.1.1 q.1.2 q.2.1) - φ q.1.1 - φ q.1.2)) ((volume.prod volume).prod μS) ∧ (∫
      v₁, inelasticCollisionOp α f f v₁ * φ v₁) = (1 / 4) * ∫ q : (R3 × R3) × S2, |⟪q.1.1 - q.1.2,
      q.2.1⟫_ℝ| * f q.1.2 * f q.1.1 * (φ (postV α q.1.1 q.1.2 q.2.1) + φ (postVStar α q.1.1 q.1.2
      q.2.1) - φ q.1.1 - φ q.1.2) ∂((volume.prod volume).prod μS) :=
  integral_inelasticCollisionOp_self_mul_of_integrable hα hf hφ
    (integrable_triple_post_of_L1_2_linear α hf hf hφ hf_int hf_int hφ_bdd)
    ((integrable_triple_post_of_L1_2_linear (-1) hf hf hφ hf_int hf_int hφ_bdd).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [inelasticPostVel_def, restitutionBeta_def]; norm_num))

/-! ### 3. Exact Pointwise Carleman Representation -/
/-- Rescaling `u` by any nonzero scalar `c ≠ 0` leaves `planeMeasure P u` unchanged. -/
theorem planeMeasure_smul_right {c : ℝ} (hc : c ≠ 0) (P u : R3) : pMeas P (c • u) = pMeas P u := by
  let e : (Submodule.span ℝ {u})ᗮ ≃ₗᵢ[ℝ] (Submodule.span ℝ {c • u})ᗮ :=
    { toFun := fun y ↦ ⟨y.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
        rw [inner_smul_left, RCLike.conj_to_real,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]⟩
      invFun := fun y ↦ ⟨y.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
        have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at h; exact h.resolve_left hc⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  have hm : Measurable (fun y : (Submodule.span ℝ {c • u})ᗮ ↦ P + y.1) := (by fun_prop)
  rw [planeMeasure_def, planeMeasure_def, ← e.measurePreserving.map_eq, Measure.map_map hm
    e.continuous.measurable]; rfl
private lemma measurable_carlemanPlaneLIntegral (β : ℝ) (v₁ : R3) {F : R3 → ℝ≥0∞} (hF : Measurable
    F) : Measurable fun w : R3 ↦ if w = 0 then (0 : ℝ≥0∞) else ∫⁻ vStar, F vStar ∂pMeas (cPt β (v₁
    - w) v₁) (-w) := by
  let P : R3 → R3 := fun w ↦ cPt β (v₁ - w) v₁
  have hP_cont : Continuous P := (by simp only [P, carlemanPoint_def]; fun_prop)
  let uhat : R3 → R3 := fun w ↦ ‖w‖⁻¹ • w
  let K : R3 × R3 → ℝ≥0∞ := fun q ↦ if q.1 ≠ 0 ∧ |⟪q.2 - P q.1, uhat q.1⟫_ℝ| < 1 / 2 then F (q.2 -
    ⟪q.2 - P q.1, uhat q.1⟫_ℝ • uhat q.1) else 0
  have hû : Measurable fun q : R3 × R3 ↦ uhat q.1 := (continuous_fst.norm.measurable.inv).smul
    continuous_fst.measurable
  have hin : Measurable fun q : R3 × R3 ↦ ⟪q.2 - P q.1, uhat q.1⟫_ℝ := (continuous_fst.inner
    continuous_snd).measurable.comp ((continuous_snd.sub (hP_cont.comp
    continuous_fst)).measurable.prodMk hû)
  have hK_meas : Measurable K := Measurable.ite ((isOpen_compl_singleton.preimage
    continuous_fst).measurableSet.inter ((isOpen_lt continuous_abs
    continuous_const).measurableSet.preimage hin)) (hF.comp (continuous_snd.measurable.sub
    (hin.smul hû))) measurable_const
  rw [show (fun w : R3 ↦ if w = 0 then (0 : ℝ≥0∞) else ∫⁻ vStar, F vStar ∂pMeas (P w) (-w)) = fun w
    ↦ ∫⁻ x : R3, K (w, x) from funext fun w ↦ by
      by_cases hw : w = 0
      · subst hw; dsimp only [K]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), show -w = (-1 : ℝ) • w by simp,
          planeMeasure_smul_right (by norm_num) (P w) w]
        have hû1 : ‖uhat w‖ = 1 := norm_smul_inv_norm hw
        have hKw : Measurable fun x : R3 ↦ K (w, x) := hK_meas.comp (by fun_prop)
        rw [lintegral_eq_lintegral_planeMeasure (P := P w) hw hKw]
        have hsl (s : ℝ) : (∫⁻ x, K (w, x) ∂pMeas (P w + s • (‖w‖⁻¹ • w)) w) = if s ∈ Set.Ioo (-(1
          / 2) : ℝ) (1 / 2) then ∫⁻ z, F z ∂pMeas (P w) w else 0 := by
          rw [lintegral_planeMeasure, lintegral_planeMeasure]
          have hpt (y : (Submodule.span ℝ {w})ᗮ) : K (w, P w + s • uhat w + y.1) = if s ∈ Set.Ioo
            (-(1 / 2) : ℝ) (1 / 2) then F (P w + y.1) else 0 := by
            have hy0 : ⟪y.1, uhat w⟫_ℝ = 0 := by
              rw [real_inner_comm, show uhat w = ‖w‖⁻¹ • w from rfl, inner_smul_left,
                RCLike.conj_to_real, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
                mul_zero]
            have h1 : ⟪P w + s • uhat w + y.1 - P w, uhat w⟫_ℝ = s := by
              rw [show P w + s • uhat w + y.1 - P w = s • uhat w + y.1 by abel, inner_add_left,
                inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hû1, one_pow,
                mul_one, hy0, add_zero]
            dsimp only [K]; rw [if_congr (and_iff_right hw) rfl rfl]
            simp only [h1, show P w + s • uhat w + y.1 - s • uhat w = P w + y.1 by abel, abs_lt,
              Set.mem_Ioo]
          simp_rw [show ‖w‖⁻¹ • w = uhat w from rfl, hpt]; split_ifs <;> [rfl; exact
            lintegral_zero]
        rw [lintegral_congr hsl, show (fun s : ℝ ↦ if s ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2) then ∫⁻ z,
          F z ∂pMeas (P w) w else 0) = (Set.Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator fun _ ↦ ∫⁻ z, F z
          ∂pMeas (P w) w from funext fun s ↦ by rw [Set.indicator_apply],
          lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one]]
  exact hK_meas.lintegral_prod_right'
private lemma carleman_slice_along_dir {α : ℝ} (hα : 0 < α) {F G : R3 → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (v₁ : R3) (n : S2) : (∫⁻ vStar, ENNReal.ofReal |⟪v₁ - vStar, n.1⟫_ℝ| * F
    (preVStar α v₁ vStar n.1) * G (preV α v₁ vStar n.1) ∂volume) = ENNReal.ofReal (1 /
    restitutionGamma α ^ 2) * ∫⁻ s : ℝ, ENNReal.ofReal |s| * G (v₁ - s • n.1) * ∫⁻ vStar, F vStar
    ∂pMeas (cPt (restitutionBeta α) (v₁ - s • n.1) v₁) n.1 := by
  let β := restitutionBeta α; let γ := restitutionGamma α
  have hβ_pos : 0 < β := (by linarith [half_lt_restitutionBeta hα])
  have hγ_eq : γ = β / α := restitutionGamma_eq_div hα.ne'
  have hγ_pos : 0 < γ := hγ_eq ▸ div_pos hβ_pos hα
  have hn1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hn0 : n.1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn1; norm_num at hn1
  obtain ⟨hc1, hc2⟩ := continuous_preVel_triple α
  have hk_v : Continuous fun vStar : R3 ↦ |⟪v₁ - vStar, n.1⟫_ℝ| := (by fun_prop)
  have hemb_v : Continuous fun vStar : R3 ↦ ((v₁, vStar), n) := (by fun_prop)
  have hm_vS : Measurable fun vStar : R3 ↦ ENNReal.ofReal |⟪v₁ - vStar, n.1⟫_ℝ| * F (preVStar α v₁
    vStar n.1) * G (preV α v₁ vStar n.1) := ((ENNReal.measurable_ofReal.comp hk_v.measurable).mul
    (hF.comp (hc2.comp hemb_v).measurable)).mul (hG.comp (hc1.comp hemb_v).measurable)
  rw [lintegral_eq_lintegral_planeMeasure (P := v₁) hn0 hm_vS,
    show ‖n.1‖⁻¹ • n.1 = n.1 by rw [hn1, inv_one, one_smul]]
  have ht_eval (t : ℝ) : (∫⁻ vStar, ENNReal.ofReal |⟪v₁ - vStar, n.1⟫_ℝ| * F (preVStar α v₁ vStar
    n.1) * G (preV α v₁ vStar n.1) ∂pMeas (v₁ + t • n.1) n.1) = ENNReal.ofReal |t| * G (v₁ + (γ *
    t) • n.1) * ∫⁻ vStar, F vStar ∂pMeas (v₁ + ((1 - γ) * t) • n.1) n.1 := by
    rw [lintegral_planeMeasure, lintegral_planeMeasure]
    have hpt (y : (Submodule.span ℝ {n.1})ᗮ) : ENNReal.ofReal |⟪v₁ - (v₁ + t • n.1 + y.1), n.1⟫_ℝ|
      * F (preVStar α v₁ (v₁ + t • n.1 + y.1) n.1) * G (preV α v₁ (v₁ + t • n.1 + y.1) n.1) =
      (ENNReal.ofReal |t| * G (v₁ + (γ * t) • n.1)) * F (v₁ + ((1 - γ) * t) • n.1 + y.1) := by
      have hy0 := (real_inner_comm n.1 y.1).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2)
      have hin : ⟪v₁ - (v₁ + t • n.1 + y.1), n.1⟫_ℝ = -t := by
        rw [show v₁ - (v₁ + t • n.1 + y.1) = (-t) • n.1 - y.1 by module, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn1, one_pow,
          mul_one, hy0, sub_zero]
      rw [inelasticPreVel_def, inelasticPreVelStar_def, hin, abs_neg,
        show v₁ - (γ * -t) • n.1 = v₁ + (γ * t) • n.1 by module,
        show v₁ + t • n.1 + y.1 + (γ * -t) • n.1 = v₁ + ((1 - γ) * t) • n.1 + y.1 by module]; ac_rfl
    simp_rw [hpt]; exact lintegral_const_mul _
      (hF.comp (continuous_const.add continuous_subtype_val).measurable)
  simp_rw [ht_eval]; let φ_s : ℝ → ℝ := fun s ↦ -(γ⁻¹ * s)
  have hφ_img : φ_s '' Set.univ = Set.univ := Set.ext fun t ↦
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨-(γ * t), trivial, by dsimp only [φ_s]; field_simp [hγ_pos.ne']⟩⟩
  have hφ_inj : Set.InjOn φ_s Set.univ := fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hγ_pos.ne')
    (neg_inj.mp h)
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (f := φ_s) (f' := fun _ ↦ -γ⁻¹)
    MeasurableSet.univ (fun s _ ↦ ((((hasDerivAt_id s).const_mul γ⁻¹).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).hasDerivWithinAt) hφ_inj (fun t ↦
    ENNReal.ofReal |t| * G (v₁ + (γ * t) • n.1) * ∫⁻ vStar, F vStar ∂pMeas (v₁ + ((1 - γ) * t) •
    n.1) n.1); rw [hφ_img, Measure.restrict_univ] at hsub
  rw [hsub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun s ↦ ?_
  have h1 : γ * φ_s s = -s := (by dsimp only [φ_s]; field_simp [hγ_pos.ne'])
  have h3 : v₁ + ((1 - γ) * φ_s s) • n.1 = cPt β (v₁ - s • n.1) v₁ := by
    dsimp only [φ_s]; rw [carlemanPoint_def, show (1 - γ) * -(γ⁻¹ * s) = (1 / β - 1) * s by
      rw [hγ_eq]; dsimp only [β]; rw [restitutionBeta_def]
      field_simp [hα.ne', (show 1 + α ≠ 0 by linarith)]; ring]; module
  rw [abs_neg, abs_of_pos (inv_pos.mpr hγ_pos), show |φ_s s| = γ⁻¹ * |s| by
      dsimp only [φ_s]; rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hγ_pos)],
    show v₁ + (γ * φ_s s) • n.1 = v₁ - s • n.1 by rw [h1, neg_smul, ← sub_eq_add_neg], h3,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le),
    show γ⁻¹ * (γ⁻¹ * |s|) = 1 / γ ^ 2 * |s| by ring, ENNReal.ofReal_mul (by positivity)]; ac_rfl
/-- **Exact pointwise Carleman representation** of `inelasticGainLIntegral` for `0 < α`. -/
theorem inelasticGainLIntegral_eq_carleman {α : ℝ} (hα : 0 < α) {F G : R3 → ℝ≥0∞} (hF : Measurable
    F) (hG : Measurable G) (v₁ : R3) : inelasticGainLIntegral α F G v₁ = ENNReal.ofReal (1 /
    restitutionBeta α ^ 2) * ∫⁻ v, G v * ENNReal.ofReal ‖v₁ - v‖⁻¹ * (∫⁻ vStar, F vStar ∂pMeas (cPt
    (restitutionBeta α) v v₁) (v - v₁)) ∂volume := by
  let β := restitutionBeta α; have hβ_pos : 0 < β := (by linarith [half_lt_restitutionBeta hα])
  rw [inelasticGainLIntegral_def, lintegral_lintegral_swap (measurable_gainLIntegrand_slice α hF hG
    v₁).aemeasurable]; simp_rw [carleman_slice_along_dir hα hF hG v₁]
  let Ψ : R3 → ℝ≥0∞ := fun w ↦ G (v₁ - w) * ENNReal.ofReal ‖w‖⁻¹ * if w = 0 then 0 else ∫⁻ vStar, F
    vStar ∂pMeas (cPt β (v₁ - w) v₁) (-w)
  have hΨ_meas : Measurable Ψ := ((hG.comp (by fun_prop)).mul
    continuous_norm.measurable.inv.ennreal_ofReal).mul (measurable_carlemanPlaneLIntegral β v₁ hF)
  let Jpos : S2 → ℝ≥0∞ := fun n ↦ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * Ψ (r • n.1)
  have hJpos_meas : Measurable Jpos := by
    have hm_p : Measurable fun p : S2 × ℝ ↦ if p.2 ∈ Set.Ioi (0 : ℝ) then ENNReal.ofReal (p.2 ^ 2)
      * Ψ (p.2 • p.1.1) else 0 := Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hΨ_meas.comp (by fun_prop)))
      measurable_const
    rw [show Jpos = fun n ↦ ∫⁻ r : ℝ, if r ∈ Set.Ioi (0 : ℝ) then ENNReal.ofReal (r ^ 2) * Ψ (r •
      n.1) else 0 from funext fun _ ↦ by
      dsimp only [Jpos]; rw [← lintegral_indicator measurableSet_Ioi]; rfl]; exact
      hm_p.lintegral_prod_right'
  have hray (u : S2) {r : ℝ} (hr : 0 < r) : ENNReal.ofReal r * G (v₁ - r • u.1) * (∫⁻ vStar, F
    vStar ∂pMeas (cPt β (v₁ - r • u.1) v₁) u.1) = ENNReal.ofReal (r ^ 2) * Ψ (r • u.1) := by
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu0 : u.1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; norm_num at hu1
    have hr0 : r ≠ 0 := hr.ne'; dsimp only [Ψ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (smul_ne_zero hr0 hu0)), show -(r • u.1) = (-r) • u.1
      by rw [neg_smul], planeMeasure_smul_right (neg_ne_zero.mpr hr0) _ u.1, norm_smul, hu1,
      mul_one, Real.norm_of_nonneg hr.le, show ENNReal.ofReal r = ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal r⁻¹ by rw [← ENNReal.ofReal_mul (sq_nonneg r), show r ^ 2 * r⁻¹ = r by
        field_simp [hr0]]]; ac_rfl
  let negSph := (LinearIsometryEquiv.neg ℝ (E := R3)).unitSphereEquiv
  have hsplit_s (n : S2) : (∫⁻ s : ℝ, ENNReal.ofReal |s| * G (v₁ - s • n.1) * ∫⁻ vStar, F vStar
    ∂pMeas (cPt (restitutionBeta α) (v₁ - s • n.1) v₁) n.1) = Jpos (negSph n) + Jpos n := by
    have hae_u : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ, show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = {(0 : ℝ)} by
        ext s; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩]; exact measure_singleton 0
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← setLIntegral_congr hae_u,
      Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi, lintegral_add_measure]; congr 1
    · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        measurableEmbedding_neg _ (Set.Iio 0), Set.neg_preimage, Set.neg_Iio, neg_zero]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hc : ((negSph n : S2) : R3) = -n.1 := (by simp [negSph])
      rw [abs_neg, abs_of_pos hr, show v₁ - (-r) • n.1 = v₁ - r • (negSph n).1 by
        rw [hc, neg_smul, smul_neg], show pMeas (cPt β (v₁ - r • (negSph n).1) v₁) n.1 = pMeas (cPt
        β (v₁ - r • (negSph n).1) v₁) (negSph n).1 by rw [hc, show -n.1 = (-1 : ℝ) • n.1 by simp,
          planeMeasure_smul_right (by norm_num)], hray (negSph n) hr]
    · exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr, hray n hr]
  simp_rw [hsplit_s]; have hJn : Measurable fun n ↦ Jpos (negSph n) := hJpos_meas.comp
    measurableEmbedding_negSphere.measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hJn,
    (measurePreserving_unitSphereEquiv (LinearIsometryEquiv.neg ℝ (E := R3))).lintegral_comp_emb
    measurableEmbedding_negSphere Jpos, ← two_mul, ← mul_assoc, ← mul_assoc, show ENNReal.ofReal
    (1 / (2 * α ^ 2)) * ENNReal.ofReal (1 / restitutionGamma α ^ 2) * 2 = ENNReal.ofReal (1 / β ^ 2)
    by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [restitutionGamma_eq_div hα.ne']
       dsimp only [β]; field_simp [hα.ne', hβ_pos.ne']]
  congr 1; have hpol := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hΨ_meas
  rw [finrank_euclideanSpace_fin, ← sphereMeasure_def] at hpol; change ∫⁻ u : S2, Jpos u ∂μS = _
  rw [← hpol]; let subHomeo : R3 ≃ₜ R3 := (Homeomorph.neg R3).trans (Homeomorph.addLeft v₁)
  have hmp_sub : MeasurePreserving subHomeo volume volume := by
    rw [show (subHomeo : R3 → R3) = (fun x : R3 ↦ v₁ + x) ∘ (LinearIsometryEquiv.neg ℝ (E := R3))
      from funext fun v ↦ by simp [subHomeo]]
    exact (measurePreserving_add_left volume v₁).comp
      (LinearIsometryEquiv.neg ℝ (E := R3)).measurePreserving
  rw [← hmp_sub.lintegral_comp_emb subHomeo.measurableEmbedding Ψ]; refine lintegral_congr fun v ↦
    by rw [show subHomeo v = v₁ - v by simp [subHomeo, sub_eq_add_neg]]
       dsimp only [Ψ]; rw [sub_sub_cancel, neg_sub]; split_ifs with hv <;> [simp [hv]; rfl]
/-- Real-valued Carleman representation of `inelasticGainOp α f g v₁`. -/
theorem inelasticGainOp_eq_carleman {α : ℝ} (hα : 0 < α) {f g : R3 → ℝ} (hf : Measurable f) (hg :
    Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) (v₁ : R3) (hf_plane : ∀ᵐ v ∂volume,
    Integrable f (pMeas (cPt (restitutionBeta α) v v₁) (v - v₁))) : inelasticGainOp α f g v₁ = (1 /
    restitutionBeta α ^ 2) * ∫ v, g v * ‖v₁ - v‖⁻¹ * (∫ vStar, f vStar ∂pMeas (cPt (restitutionBeta
    α) v v₁) (v - v₁)) := by
  let β := restitutionBeta α; rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn
    hg_nn v₁, inelasticGainLIntegral_eq_carleman hα hf.ennreal_ofReal hg.ennreal_ofReal v₁,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; congr 1
  let h : R3 → ℝ := fun v ↦ g v * ‖v₁ - v‖⁻¹ * ∫ vStar, f vStar ∂pMeas (cPt β v v₁) (v - v₁)
  let I : R3 → ℝ≥0∞ := fun v ↦ if v₁ - v = 0 then 0 else ∫⁻ vStar, ENNReal.ofReal (f vStar) ∂pMeas
    (cPt β (v₁ - (v₁ - v)) v₁) (-(v₁ - v))
  have hI_meas : Measurable I := (measurable_carlemanPlaneLIntegral β v₁ hf.ennreal_ofReal).comp
    (by fun_prop)
  have hae_ne : ∀ᵐ v : R3 ∂volume, v₁ - v ≠ 0 := by
    rw [ae_iff, show {v : R3 | ¬ v₁ - v ≠ 0} = {v₁} by ext v; simp [sub_eq_zero, eq_comm]]; simp
  have hh_ae : h =ᵐ[volume] fun v ↦ g v * ‖v₁ - v‖⁻¹ * (I v).toReal := by
    filter_upwards [hf_plane, hae_ne] with v hfp hne; dsimp only [h, I]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), sub_sub_cancel, neg_sub, ←
      ofReal_integral_eq_lintegral_ofReal hfp (ae_of_all _ hf_nn), ENNReal.toReal_ofReal
      (integral_nonneg hf_nn)]
  have hh_asm : AEStronglyMeasurable h volume := (((hg.mul ((continuous_const.sub
    continuous_id).norm.measurable.inv)).mul hI_meas.ennreal_toReal).aestronglyMeasurable).congr
    hh_ae.symm
  have hh_nn : ∀ v, 0 ≤ h v := fun v ↦ mul_nonneg (mul_nonneg (hg_nn v) (inv_nonneg.mpr
    (norm_nonneg _))) (integral_nonneg hf_nn)
  rw [show (∫ v, h v) = (∫⁻ v, ENNReal.ofReal (h v)).toReal from
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nn) hh_asm]; congr 1
  refine lintegral_congr_ae ?_; filter_upwards [hf_plane] with v hfp; dsimp only [h]
  rw [ENNReal.ofReal_mul (mul_nonneg (hg_nn v) (inv_nonneg.mpr (norm_nonneg _))),
    ENNReal.ofReal_mul (hg_nn v), ofReal_integral_eq_lintegral_ofReal hfp (ae_of_all _ hf_nn)]
/-- Pointwise Carleman upper bound on `inelasticGainOp α f g v₁` from a uniform plane bound `B`. -/
theorem inelasticGainOp_le_carleman {α : ℝ} (hα : 0 < α) {f g : R3 → ℝ} (hf : Measurable f) (hg :
    Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) (v₁ : R3) {B : ℝ} (hB : 0 ≤ B)
    (hf_plane : ∀ v ≠ v₁, (∫⁻ vStar, ENNReal.ofReal (f vStar) ∂pMeas (cPt (restitutionBeta α) v v₁)
      (v - v₁)) ≤ ENNReal.ofReal B) (hg_riesz : Integrable (fun v ↦ g v * ‖v₁ - v‖⁻¹) volume) :
    inelasticGainOp α f g v₁ ≤ (1 / restitutionBeta α ^ 2) * B * ∫ v, g v * ‖v₁ - v‖⁻¹ := by
  have hg_nn_r : ∀ v, 0 ≤ g v * ‖v₁ - v‖⁻¹ := fun v ↦ mul_nonneg (hg_nn v) (inv_nonneg.mpr
    (norm_nonneg _))
  refine inelasticGainOp_le_of_lintegral_le α hf hg hf_nn hg_nn (mul_nonneg (mul_nonneg (by
    positivity) hB) (integral_nonneg hg_nn_r)) ?_
  rw [inelasticGainLIntegral_eq_carleman hα hf.ennreal_ofReal hg.ennreal_ofReal v₁, mul_assoc,
    ENNReal.ofReal_mul (by positivity)]; gcongr
  rw [ENNReal.ofReal_mul hB, ofReal_integral_eq_lintegral_ofReal hg_riesz (ae_of_all _ hg_nn_r), ←
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun v ↦ ?_
  by_cases hv : v = v₁
  · subst hv; simp
  · rw [← ENNReal.ofReal_mul (hg_nn v), mul_comm (ENNReal.ofReal B)]; gcongr; exact hf_plane v hv

end Papers.arxiv_2406_15077
end
