module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.LightConeBundle
public import PaperLib.Geometry.Lorentzian.LorentzTetrad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Probability Measures, Expectation, and Gravitational Dissipation on the Light Cone

Formalization of Sections 3–4 and Appendix A of *Gravitation as a Statistical Theory on the Light
Cone* (`arXiv:2407.13317v1`) under standard Lean axioms.

## Main declarations

* `positivity_integral_mul_sub_of_symm`, `positivity_product_marginal`
* `RadialSphere`, `densityToFiberMeasure`, `isProbabilityMeasure_densityToFiberMeasure`,
  `integral_densityToFiberMeasure`, `integrable_densityToFiberMeasure_iff`,
  `integrable_val_of_sq`, `integrable_mul_of_sq`, `integrable_sq_norm_densityToFiberMeasure`
* `lightConeExpectation`, `lightConeSecondMoment`, `gravitationalDissipation`,
  `gravitationalDissipationBilin`, `gravitationalDissipation_comm`,
  `gravitationalDissipation_eq_integral_sub`, `gravitationalDissipation_self_nonneg`,
  `lightConeExpectation_tetrad`, `gravitationalDissipation_tetrad`
* `lightConeExpectation_isPastCausal`, `neg_lightConeExpectation_isFutureCausal`,
  `lightConeExpectation_null_iff_concentrated`,
  `lightConeExpectation_isTimelike_of_not_concentrated`, `exists_adaptedFrame_of_timelike`
* `IsNormalizedState`, `rescaledMeasure`, `isProbabilityMeasure_rescaledMeasure`,
  `lightConeExpectation_rescaledMeasure`, `gravitationalDissipation_rescaledMeasure`,
  `normalizeLightConeMeasure`, `isProbabilityMeasure_normalizeLightConeMeasure`,
  `isNormalizedState_normalizeLightConeMeasure`, `rescaledDensity`,
  `integral_rescaledDensity`, `integral_rescaledDensity_mul_lambda`
* `IsDegenerateOfOrder`, `gravitationalDissipation_dualSpacelike_self`,
  `gravitationalDissipation_dualTimelike_self`, `marginalRadial`,
  `gravitationalDissipation_density_dualTimelike_self`, `gravitationalDissipation_posDef_iff`,
  `not_posDef_of_isDegenerateOfOrder`, `gravitationalDissipation_posDef_of_density`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`):
  - Appendix A (`Lemma \ref{lem:positivity}`): `positivity_integral_mul_sub_of_symm`,
    `positivity_product_marginal`.
  - Section 3 (`\eqref{eq:avg}`, `Definition \ref{def:gravdissipation}` `\eqref{eq:variance}`):
    `lightConeExpectation`, `lightConeSecondMoment`, `gravitationalDissipation`,
    `gravitationalDissipationBilin`, `gravitationalDissipation_comm`,
    `gravitationalDissipation_eq_integral_sub`, `gravitationalDissipation_self_nonneg`,
    `lightConeExpectation_tetrad`, `gravitationalDissipation_tetrad`.
  - Section 4: `Lemma \ref{lem:timelike}` & Footnote 4,
    `Corollary \ref{cor:convenient}`, `Lemma 4.4`, `Definition 4.5`, `Definition 4.6`,
    `Theorem 4.7`.

## Formalization Notes

* In `Lemma 4.4` (`main.tex` lines 350–364), pushing forward a probability measure `dP(n)` under
  `n ↦ α⁻¹ n` scales its coordinate density `P(λ, k)` to `α P(α λ, k)` (including the radial
  Jacobian `α`), giving expectation `α⁻¹ ⟨n⟩_P` and unit normalization at `α = λ_avg` rather
  than `α² = λ_avg`.
* In `Theorem 4.7` (`main.tex` lines 384–407), strict positive definiteness of `σ(μ)` for a
  general Borel probability measure holds iff `μ` is not concentrated almost everywhere on any
  affine hyperplane `{v | ω(v) = c}` (`gravitationalDissipation_posDef_iff`), which holds
  unconditionally for `L¹` coordinate densities (`gravitationalDissipation_posDef_of_density`).
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle Filter MeasureTheory Metric Set Topology
open TauCeti.Manifold (ContMDiffNondegenerateMetric TimeOrientation IsLorentzianMetric
  IsFutureCausalVector)
open LorentzianGeometry (PastLightConeFiber LorentzOrthonormalFrame tetradProductMeasure
  sphericalSurfaceMeasure IsPastCausalVector isPastCausalVector_iff isPastLightlikeVector_iff
  isPastCausalVector_iff_isFutureCausalVector_neg exists_lorentzOrthonormalFrame
  finrank_eq_of_isLorentzianMetric)
open scoped ENNReal Topology RealInnerProductSpace Pointwise

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section PositivityLemma

/-- For any symmetric, nonnegative function `P : ℝ → ℝ → ℝ` with `(x, y) ↦ x (x - y) P(x, y)`
integrable on `(0, ∞) × (0, ∞)`, its integral over `(0, ∞) × (0, ∞)` is nonnegative. -/
theorem positivity_integral_mul_sub_of_symm {P : ℝ → ℝ → ℝ}
    (hP_symm : ∀ x y, P x y = P y x) (hP_nonneg : ∀ x y, 0 ≤ P x y)
    (hP_int : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (z.1 - z.2) * P z.1 z.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    0 ≤ ∫ z in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), z.1 * (z.1 - z.2) * P z.1 z.2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioi 0) = μ₀.prod μ₀ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hprod] at hP_int; rw [hprod]
  let f : ℝ × ℝ → ℝ := fun z ↦ z.1 * (z.1 - z.2) * P z.1 z.2
  let g : ℝ × ℝ → ℝ := fun z ↦ z.2 * (z.2 - z.1) * P z.2 z.1
  have hg_int : Integrable g (μ₀.prod μ₀) := by
    rw [show g = f ∘ MeasurableEquiv.prodComm from rfl,
      ← (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding.integrable_map_iff]
    change Integrable f ((μ₀.prod μ₀).map Prod.swap); rwa [Measure.prod_swap]
  have hswap_int : ∫ z, g z ∂(μ₀.prod μ₀) = ∫ z, f z ∂(μ₀.prod μ₀) :=
    (integral_prod g hg_int).trans (integral_prod_symm f hP_int).symm
  have hsum_nonneg : 0 ≤ ∫ z, f z ∂(μ₀.prod μ₀) + ∫ z, g z ∂(μ₀.prod μ₀) := by
    rw [← integral_add hP_int hg_int]; refine integral_nonneg fun z ↦ ?_
    rw [show f z + g z = (z.1 - z.2) ^ 2 * P z.1 z.2 by simp only [f, g, hP_symm z.2 z.1]; ring]
    exact mul_nonneg (sq_nonneg _) (hP_nonneg z.1 z.2)
  linarith

/-- Product-marginal variance positivity on `(0, ∞)` for a nonnegative function `p`. -/
theorem positivity_product_marginal {p : ℝ → ℝ}
    (hp_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ p x) (hp0 : IntegrableOn p (Set.Ioi 0))
    (hp1 : IntegrableOn (fun x ↦ x * p x) (Set.Ioi 0))
    (hp2 : IntegrableOn (fun x ↦ x ^ 2 * p x) (Set.Ioi 0)) :
    0 ≤ (∫ y in Set.Ioi (0 : ℝ), p y) * (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * p x) -
      (∫ x in Set.Ioi (0 : ℝ), x * p x) ^ 2 := by
  let p₀ : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then p x else 0
  have hp₀_nonneg : ∀ x, 0 ≤ p₀ x := fun x ↦ by
    dsimp only [p₀]; split_ifs with hx; exacts [hp_nonneg x hx, le_rfl]
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioi 0) = μ₀.prod μ₀ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hp0_eq : p₀ =ᵐ[μ₀] p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; dsimp only [p₀]; split_ifs; rfl
  have hp1_eq : (fun x ↦ x * p₀ x) =ᵐ[μ₀] fun x ↦ x * p x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; dsimp only [p₀]; split_ifs; rfl
  have hp2_eq : (fun x ↦ x ^ 2 * p₀ x) =ᵐ[μ₀] fun x ↦ x ^ 2 * p x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; dsimp only [p₀]; split_ifs; rfl
  have hterm1 := (hp2.congr_fun_ae hp2_eq.symm).mul_prod (hp0.congr_fun_ae hp0_eq.symm)
  have hterm2 := (hp1.congr_fun_ae hp1_eq.symm).mul_prod (hp1.congr_fun_ae hp1_eq.symm)
  have hfun : (fun z : ℝ × ℝ ↦ z.1 * (z.1 - z.2) * (p₀ z.1 * p₀ z.2)) =
      fun z ↦ (z.1 ^ 2 * p₀ z.1) * p₀ z.2 - (z.1 * p₀ z.1) * (z.2 * p₀ z.2) := by ext z; ring
  have hP_int : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (z.1 - z.2) * (p₀ z.1 * p₀ z.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by rw [IntegrableOn, hprod, hfun]; exact hterm1.sub hterm2
  have hpos := positivity_integral_mul_sub_of_symm
    (fun x y ↦ mul_comm (p₀ x) (p₀ y)) (fun x y ↦ mul_nonneg (hp₀_nonneg x) (hp₀_nonneg y)) hP_int
  rw [hprod, hfun, integral_sub hterm1 hterm2, integral_prod_mul (fun x ↦ x ^ 2 * p₀ x) p₀,
    integral_prod_mul (fun x ↦ x * p₀ x) (fun y ↦ y * p₀ y),
    integral_congr_ae hp0_eq, integral_congr_ae hp1_eq, integral_congr_ae hp2_eq] at hpos
  rw [mul_comm (∫ y in Set.Ioi (0 : ℝ), p y), sq]; exact hpos

end PositivityLemma

section LightConeProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The radial-spherical coordinate space `ℝ>0 × S²` parametrizing a 4D past light cone fiber. -/
abbrev RadialSphere : Type := Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The Borel measure on `PastLightConeFiber τ x` induced by `P : RadialSphere → ℝ`. -/
def densityToFiberMeasure {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    [FiniteDimensional ℝ E] (hg : IsLorentzianMetric 3 g) (P : RadialSphere → ℝ) :
    Measure (PastLightConeFiber τ x) :=
  (F.tetradMeasure hg).withDensity (fun v ↦ ENNReal.ofReal (P ((F.tetradHomeomorph hg).symm v)))

private theorem integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hni; rw [integral_undef hni] at hf; exact zero_ne_one hf

private theorem sigmaFinite_comap_Ioi :
    SigmaFinite (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) := by
  refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]; infer_instance

private lemma measurable_ofReal_density [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_meas : Measurable P) : Measurable (fun v : PastLightConeFiber τ x ↦
      ENNReal.ofReal (P ((F.tetradHomeomorph hg).symm v))) :=
  ENNReal.measurable_ofReal.comp (hP_meas.comp (F.tetradHomeomorph hg).symm.continuous.measurable)

private theorem norm_castModel_nullVector_le {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3) {lam : ℝ} (hlam : 0 < lam)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖tangentSpaceCastModel I x (F.nullVector lam k)‖ ≤
      lam * (‖tangentSpaceCastModel I x F.timelike‖ +
        ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖) := by
  rw [mem_sphere_zero_iff_norm] at hk
  rw [F.nullVector_def, map_smul, map_add, map_sum, norm_smul, Real.norm_of_nonneg hlam.le]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  calc ‖tangentSpaceCastModel I x F.timelike +
          ∑ i : Fin 3, tangentSpaceCastModel I x (k i • F.spacelike i)‖
      ≤ ‖tangentSpaceCastModel I x F.timelike‖ +
          ‖∑ i : Fin 3, tangentSpaceCastModel I x (k i • F.spacelike i)‖ := norm_add_le _ _
    _ ≤ ‖tangentSpaceCastModel I x F.timelike‖ +
          ∑ i : Fin 3, ‖tangentSpaceCastModel I x (k i • F.spacelike i)‖ :=
        add_le_add le_rfl (norm_sum_le _ _)
    _ = ‖tangentSpaceCastModel I x F.timelike‖ +
          ∑ i : Fin 3, ‖k i‖ * ‖tangentSpaceCastModel I x (F.spacelike i)‖ := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, norm_smul]
    _ ≤ ‖tangentSpaceCastModel I x F.timelike‖ +
          ∑ i : Fin 3, 1 * ‖tangentSpaceCastModel I x (F.spacelike i)‖ :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k i).trans hk.le) (norm_nonneg _))
    _ = ‖tangentSpaceCastModel I x F.timelike‖ +
          ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖ := by simp

/-- A nonnegative measurable density `P : RadialSphere → ℝ` with integral `1` defines a Borel
probability measure on `PastLightConeFiber τ x`. -/
theorem isProbabilityMeasure_densityToFiberMeasure [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hP_int1 : ∫ q, P q ∂tetradProductMeasure 3 = 1) :
    IsProbabilityMeasure (densityToFiberMeasure F hg P) := by
  refine ⟨?_⟩; have hP_int := integrable_of_integral_eq_one hP_int1
  have hmap := lintegral_map (μ := tetradProductMeasure 3)
    (measurable_ofReal_density F hg hP_meas) (F.tetradHomeomorph hg).continuous.measurable
  rw [densityToFiberMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change ∫⁻ v, ENNReal.ofReal (P ((F.tetradHomeomorph hg).symm v))
    ∂(tetradProductMeasure 3).map (F.tetradHomeomorph hg) = 1
  rw [hmap]; simp only [Homeomorph.symm_apply_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hP_int (Filter.Eventually.of_forall hP_nonneg),
    hP_int1, ENNReal.ofReal_one]

/-- Integration against `densityToFiberMeasure F hg P` reduces to integration against `P dλ dΩ`. -/
theorem integral_densityToFiberMeasure [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : PastLightConeFiber τ x → V) :
    ∫ v, f v ∂densityToFiberMeasure F hg P =
      ∫ q : RadialSphere, P q • f (F.tetradHomeomorph hg q) ∂tetradProductMeasure 3 := by
  rw [densityToFiberMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_density F hg hP_meas)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), F.integral_tetradMeasure hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Homeomorph.symm_apply_apply, ENNReal.toReal_ofReal (hP_nonneg q)]

/-- Integrability with respect to `densityToFiberMeasure F hg P` is equivalent to integrability of
`q ↦ P q • f (F.tetradHomeomorph hg q)` with respect to `tetradProductMeasure 3`. -/
theorem integrable_densityToFiberMeasure_iff [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : PastLightConeFiber τ x → V) :
    Integrable f (densityToFiberMeasure F hg P) ↔
      Integrable (fun q : RadialSphere ↦ P q • f (F.tetradHomeomorph hg q))
        (tetradProductMeasure 3) := by
  rw [densityToFiberMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_density F hg hP_meas)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← show Measure.map (F.tetradHomeomorph hg) (tetradProductMeasure 3) = F.tetradMeasure hg
      from rfl, (F.tetradHomeomorph hg).measurableEmbedding.integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, ENNReal.toReal_ofReal (hP_nonneg q)]

/-- Finite second moment implies first-moment integrability of
`v ↦ tangentSpaceCastModel I x v.val`. -/
theorem integrable_val_of_sq [SecondCountableTopology E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) [IsFiniteMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ := by
  refine Integrable.mono' (hsq.add (integrable_const (1 : ℝ)))
    ((tangentSpaceCastModel I x).continuous.comp continuous_induced_dom).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have h1 : 0 ≤ (‖tangentSpaceCastModel I x v.val‖ - 1 / 2) ^ 2 := sq_nonneg _
  have h2 : ‖tangentSpaceCastModel I x v.val‖ ≤ ‖tangentSpaceCastModel I x v.val‖ ^ 2 + 1 := by
    linarith
  simpa only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) zero_le_one)] using h2

/-- Finite second moment implies integrability of `v ↦ ω₁ v.val * ω₂ v.val`. -/
theorem integrable_mul_of_sq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    Integrable (fun v : PastLightConeFiber τ x ↦ ω₁ v.val * ω₂ v.val) μ := by
  let ω₁E : E →L[ℝ] ℝ := ω₁.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let ω₂E : E →L[ℝ] ℝ := ω₂.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  refine Integrable.mono' (hsq.const_mul (‖ω₁E‖ * ‖ω₂E‖))
    ((ω₁.continuous.comp continuous_induced_dom).mul
      (ω₂.continuous.comp continuous_induced_dom)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |ω₁ v.val| * |ω₂ v.val|
      ≤ (‖ω₁E‖ * ‖tangentSpaceCastModel I x v.val‖) *
          (‖ω₂E‖ * ‖tangentSpaceCastModel I x v.val‖) :=
        mul_le_mul (ω₁E.le_opNorm _) (ω₂E.le_opNorm _) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖ω₁E‖ * ‖ω₂E‖ * ‖tangentSpaceCastModel I x v.val‖ ^ 2 := by ring

/-- Finite radial second moment `∫ λ² P(λ, k) dλ dΩ` implies finite second moment for
`densityToFiberMeasure F hg P`. -/
theorem integrable_sq_norm_densityToFiberMeasure [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hP_int2 : Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * P q) (tetradProductMeasure 3)) :
    Integrable (fun v : PastLightConeFiber τ x ↦ ‖tangentSpaceCastModel I x v.val‖ ^ 2)
      (densityToFiberMeasure F hg P) := by
  rw [integrable_densityToFiberMeasure_iff F hg hP_nonneg hP_meas]
  let C : ℝ := ‖tangentSpaceCastModel I x F.timelike‖ +
    ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖
  refine Integrable.mono' (hP_int2.const_mul (C ^ 2))
    (hP_meas.aestronglyMeasurable.smul (((tangentSpaceCastModel I x).continuous.comp
      (continuous_induced_dom.comp (F.tetradHomeomorph hg).continuous)).norm.pow
      2).aestronglyMeasurable) (Filter.Eventually.of_forall fun q ↦ ?_)
  have hsq : ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖ ^ 2 ≤ (q.1.1 * C) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_castModel_nullVector_le F q.1.2 q.2.2) 2
  simp only [smul_eq_mul]; rw [Real.norm_of_nonneg (mul_nonneg (hP_nonneg q) (sq_nonneg _))]
  calc P q * ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖ ^ 2
      ≤ P q * (q.1.1 * C) ^ 2 := mul_le_mul_of_nonneg_left hsq (hP_nonneg q)
    _ = C ^ 2 * (q.1.1 ^ 2 * P q) := by ring

/-- The expectation vector `⟨n⟩_μ = ∫ v ∂μ` of a measure `μ` on `PastLightConeFiber τ x`. -/
def lightConeExpectation {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x)) : TangentSpace I x :=
  (tangentSpaceCastModel I x).symm (∫ v, tangentSpaceCastModel I x v.val ∂μ)

theorem lightConeExpectation_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x)) :
    lightConeExpectation μ =
      (tangentSpaceCastModel I x).symm (∫ v, tangentSpaceCastModel I x v.val ∂μ) := by rfl

private theorem continuousLinearMap_lightConeExpectation [CompleteSpace E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    {μ : Measure (PastLightConeFiber τ x)}
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ)
    (ω : TangentSpace I x →L[ℝ] ℝ) : ω (lightConeExpectation μ) = ∫ v, ω v.val ∂μ := by
  let ωE : E →L[ℝ] ℝ := ω.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  change ωE (∫ v, tangentSpaceCastModel I x v.val ∂μ) = _; rw [← ωE.integral_comp_comm hval]; rfl

/-- The second moment tensor `⟨n ⊗ n⟩_μ(ω₁, ω₂) = ∫ ω₁(v) ω₂(v) ∂μ`. -/
def lightConeSecondMoment {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) : ℝ := ∫ v, ω₁ v.val * ω₂ v.val ∂μ

theorem lightConeSecondMoment_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    lightConeSecondMoment μ ω₁ ω₂ = ∫ v, ω₁ v.val * ω₂ v.val ∂μ := by rfl

/-- The gravitational dissipation tensor
`σ(μ)(ω₁, ω₂) = ⟨n ⊗ n⟩_μ(ω₁, ω₂) - ω₁(⟨n⟩_μ) ω₂(⟨n⟩_μ)`. -/
def gravitationalDissipation {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  lightConeSecondMoment μ ω₁ ω₂ - ω₁ (lightConeExpectation μ) * ω₂ (lightConeExpectation μ)

theorem gravitationalDissipation_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) : gravitationalDissipation μ ω₁ ω₂ =
      lightConeSecondMoment μ ω₁ ω₂ -
        ω₁ (lightConeExpectation μ) * ω₂ (lightConeExpectation μ) := by rfl

/-- Symmetry of the gravitational dissipation tensor. -/
theorem gravitationalDissipation_comm {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipation μ ω₁ ω₂ = gravitationalDissipation μ ω₂ ω₁ := by
  simp only [gravitationalDissipation_def, lightConeSecondMoment_def, mul_comm]

/-- The gravitational dissipation tensor as an explicit bilinear form on `T_x^* M`. -/
def gravitationalDissipationBilin
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) where
  toFun ω₁ :=
    { toFun := fun ω₂ ↦ gravitationalDissipation μ ω₁ ω₂
      map_add' := fun ω₂ ω₂' ↦ by
        simp only [gravitationalDissipation_def, lightConeSecondMoment_def, add_apply, mul_add]
        rw [integral_add (integrable_mul_of_sq μ hsq ω₁ ω₂) (integrable_mul_of_sq μ hsq ω₁ ω₂')]
        ring
      map_smul' := fun c ω₂ ↦ by
        simp only [gravitationalDissipation_def, lightConeSecondMoment_def, smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [show (fun v : PastLightConeFiber τ x ↦ ω₁ v.val * (c * ω₂ v.val)) =
          fun v ↦ c * (ω₁ v.val * ω₂ v.val) by ext v; ring, integral_const_mul]; ring }
  map_add' ω₁ ω₁' := LinearMap.ext fun ω₂ ↦ by
    simp only [gravitationalDissipation_def, lightConeSecondMoment_def, add_apply, add_mul,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [integral_add (integrable_mul_of_sq μ hsq ω₁ ω₂) (integrable_mul_of_sq μ hsq ω₁' ω₂)]; ring
  map_smul' c ω₁ := LinearMap.ext fun ω₂ ↦ by
    simp only [gravitationalDissipation_def, lightConeSecondMoment_def, smul_apply, smul_eq_mul,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [show (fun v : PastLightConeFiber τ x ↦ (c * ω₁ v.val) * ω₂ v.val) =
      fun v ↦ c * (ω₁ v.val * ω₂ v.val) by ext v; ring, integral_const_mul]; ring

@[simp]
theorem gravitationalDissipationBilin_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipationBilin μ hsq ω₁ ω₂ = gravitationalDissipation μ ω₁ ω₂ := by rfl

/-- Centered covariance identity for `gravitationalDissipation`. -/
theorem gravitationalDissipation_eq_integral_sub [CompleteSpace E] [SecondCountableTopology E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipation μ ω₁ ω₂ =
      ∫ v, (ω₁ v.val - ω₁ (lightConeExpectation μ)) *
        (ω₂ v.val - ω₂ (lightConeExpectation μ)) ∂μ := by
  have hval := integrable_val_of_sq μ hsq
  set m₁ : ℝ := ω₁ (lightConeExpectation μ); set m₂ : ℝ := ω₂ (lightConeExpectation μ)
  have hm₁ : m₁ = ∫ v, ω₁ v.val ∂μ := continuousLinearMap_lightConeExpectation hval ω₁
  have hm₂ : m₂ = ∫ v, ω₂ v.val ∂μ := continuousLinearMap_lightConeExpectation hval ω₂
  have hi12 := integrable_mul_of_sq μ hsq ω₁ ω₂
  have hi1 : Integrable (fun v : PastLightConeFiber τ x ↦ m₂ * ω₁ v.val) μ :=
    (ContinuousLinearMap.integrable_comp
      (ω₁.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval).const_mul m₂
  have hi2 : Integrable (fun v : PastLightConeFiber τ x ↦ m₁ * ω₂ v.val) μ :=
    (ContinuousLinearMap.integrable_comp
      (ω₂.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval).const_mul m₁
  have hi121 : Integrable (fun v : PastLightConeFiber τ x ↦
      ω₁ v.val * ω₂ v.val - m₂ * ω₁ v.val) μ := hi12.sub hi1
  have hi1212 : Integrable (fun v : PastLightConeFiber τ x ↦
      (ω₁ v.val * ω₂ v.val - m₂ * ω₁ v.val) - m₁ * ω₂ v.val) μ := hi121.sub hi2
  rw [show (fun v : PastLightConeFiber τ x ↦ (ω₁ v.val - m₁) * (ω₂ v.val - m₂)) =
      fun v ↦ ((ω₁ v.val * ω₂ v.val - m₂ * ω₁ v.val) - m₁ * ω₂ v.val) + m₁ * m₂ by ext v; ring,
    integral_add hi1212 (integrable_const _), integral_sub hi121 hi2, integral_sub hi12 hi1,
    integral_const_mul, integral_const_mul, integral_const, ← hm₁, ← hm₂]
  simp [gravitationalDissipation_def, lightConeSecondMoment_def, m₁, m₂]; ring

/-- Universal positive semidefiniteness of `gravitationalDissipation`. -/
theorem gravitationalDissipation_self_nonneg [CompleteSpace E] [SecondCountableTopology E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) (ω : TangentSpace I x →L[ℝ] ℝ) :
    0 ≤ gravitationalDissipation μ ω ω := by
  rw [gravitationalDissipation_eq_integral_sub μ hsq ω ω]
  exact integral_nonneg fun v ↦ mul_self_nonneg _

/-- Tetrad coordinate integral formula for `lightConeExpectation`. -/
theorem lightConeExpectation_tetrad [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P) :
    lightConeExpectation (densityToFiberMeasure F hg P) = (tangentSpaceCastModel I x).symm
      (∫ q : RadialSphere, P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)
        ∂tetradProductMeasure 3) := by
  rw [lightConeExpectation_def, integral_densityToFiberMeasure F hg hP_nonneg hP_meas]; rfl

/-- Tetrad coordinate integral formula for `gravitationalDissipation`. -/
theorem gravitationalDissipation_tetrad [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hP_int1 : Integrable P (tetradProductMeasure 3))
    (hP_int2 : Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * P q) (tetradProductMeasure 3))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipation (densityToFiberMeasure F hg P) ω₁ ω₂ =
      (∫ q : RadialSphere, P q * (ω₁ (F.nullVector q.1.1 q.2.1) * ω₂ (F.nullVector q.1.1 q.2.1))
          ∂tetradProductMeasure 3) -
      (∫ q : RadialSphere, P q * ω₁ (F.nullVector q.1.1 q.2.1) ∂tetradProductMeasure 3) *
      (∫ q : RadialSphere, P q * ω₂ (F.nullVector q.1.1 q.2.1) ∂tetradProductMeasure 3) := by
  let C : ℝ := ‖tangentSpaceCastModel I x F.timelike‖ +
    ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hint_null : Integrable
      (fun q : RadialSphere ↦ P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1))
      (tetradProductMeasure 3) := by
    refine Integrable.mono' ((hP_int1.add hP_int2).const_mul C)
      (hP_meas.aestronglyMeasurable.smul ((tangentSpaceCastModel I x).continuous.comp
        (continuous_induced_dom.comp (F.tetradHomeomorph hg).continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hlam_le : q.1.1 ≤ 1 + q.1.1 ^ 2 := by nlinarith [sq_nonneg (q.1.1 - 1 / 2)]
    rw [norm_smul, Real.norm_of_nonneg (hP_nonneg q)]
    calc P q * ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖
        ≤ P q * (q.1.1 * C) := mul_le_mul_of_nonneg_left
          (norm_castModel_nullVector_le F q.1.2 q.2.2) (hP_nonneg q)
      _ ≤ C * ((1 + q.1.1 ^ 2) * P q) := by
          rw [show P q * (q.1.1 * C) = C * (q.1.1 * P q) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam_le (hP_nonneg q)) hC
      _ = C * (P q + q.1.1 ^ 2 * P q) := by ring
  let ω₁E : E →L[ℝ] ℝ := ω₁.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let ω₂E : E →L[ℝ] ℝ := ω₂.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  rw [gravitationalDissipation_def, lightConeSecondMoment_def,
    integral_densityToFiberMeasure F hg hP_nonneg hP_meas,
    lightConeExpectation_tetrad F hg hP_nonneg hP_meas]
  change (∫ q : RadialSphere, P q • (ω₁ (F.nullVector q.1.1 q.2.1) * ω₂ (F.nullVector q.1.1 q.2.1))
      ∂tetradProductMeasure 3) -
    ω₁E (∫ q : RadialSphere, P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)
      ∂tetradProductMeasure 3) *
    ω₂E (∫ q : RadialSphere, P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)
      ∂tetradProductMeasure 3) = _
  rw [← ω₁E.integral_comp_comm hint_null, ← ω₂E.integral_comp_comm hint_null]
  simp only [smul_eq_mul, map_smul, ω₁E, ω₂E, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

private theorem expectation_eq_nullVector_spatialMean [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ) :
    let lam : PastLightConeFiber τ x → ℝ := fun v ↦ ((F.tetradHomeomorph hg).symm v).1.1
    let k : PastLightConeFiber τ x → EuclideanSpace ℝ (Fin 3) :=
      fun v ↦ ((F.tetradHomeomorph hg).symm v).2.1
    let lamAvg : ℝ := ∫ v, lam v ∂μ
    let u : EuclideanSpace ℝ (Fin 3) := ∫ v, (lam v / lamAvg) • k v ∂μ
    0 < lamAvg ∧ Integrable (fun v ↦ (lam v / lamAvg) • k v) μ ∧
      ‖u‖ ≤ 1 ∧ lightConeExpectation μ = F.nullVector lamAvg u := by
  intro lam k lamAvg u
  have hlam_pos : ∀ v, 0 < lam v :=
    fun v ↦ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1
  have hlam_int : Integrable lam μ := ContinuousLinearMap.integrable_comp
    (F.dualTimelike.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval
  have hlamAvg_pos : 0 < lamAvg := by
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hlam_pos v).le) hlam_int,
      Set.eq_univ_of_forall (s := Function.support lam) fun v ↦ (hlam_pos v).ne', measure_univ]
    exact zero_lt_one
  have hu_int : Integrable (fun v ↦ (lam v / lamAvg) • k v) μ := by
    refine Integrable.mono' (hlam_int.div_const lamAvg)
      (((continuous_subtype_val.comp (continuous_fst.comp
        (F.tetradHomeomorph hg).symm.continuous)).div_const _).smul (continuous_subtype_val.comp
          (continuous_snd.comp (F.tetradHomeomorph hg).symm.continuous))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hk1 : ‖k v‖ = 1 := mem_sphere_zero_iff_norm.1 ((F.tetradHomeomorph hg).symm v).2.2
    rw [norm_smul, hk1, mul_one, Real.norm_of_nonneg (div_nonneg (hlam_pos v).le hlamAvg_pos.le)]
  have hu_norm : ‖u‖ ≤ 1 := by
    calc ‖u‖ ≤ ∫ v, ‖(lam v / lamAvg) • k v‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ v, lam v / lamAvg ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
          have hk1 : ‖k v‖ = 1 := mem_sphere_zero_iff_norm.1 ((F.tetradHomeomorph hg).symm v).2.2
          dsimp only; rw [norm_smul, hk1, mul_one,
            Real.norm_of_nonneg (div_nonneg (hlam_pos v).le hlamAvg_pos.le)])
      _ = (∫ v, lam v ∂μ) / lamAvg := integral_div lamAvg lam
      _ = 1 := div_self hlamAvg_pos.ne'
  have heq : lightConeExpectation μ = F.nullVector lamAvg u := by
    conv_lhs => rw [F.eq_sum_frame hg (lightConeExpectation μ)]
    have h0 : -g x F.timelike (lightConeExpectation μ) = lamAvg :=
      continuousLinearMap_lightConeExpectation hval F.dualTimelike
    have hi : ∀ i : Fin 3, g x (F.spacelike i) (lightConeExpectation μ) = lamAvg * u i := by
      intro i; change F.dualSpacelike i (lightConeExpectation μ) = lamAvg * u i
      rw [continuousLinearMap_lightConeExpectation hval (F.dualSpacelike i)]
      let coord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) i
      rw [show u i = coord u from rfl, (coord.integral_comp_comm hu_int).symm, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [coord, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
        LorentzOrthonormalFrame.dualSpacelike_apply]; dsimp only [lam, k]
      rw [LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_snd,
        LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_fst]
      have hne : g x F.timelike v.val ≠ 0 :=
        neg_ne_zero.1 (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1.ne'
      field_simp [hlamAvg_pos.ne', hne]
    rw [h0, F.nullVector_def, smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hi i, smul_smul]
  exact ⟨hlamAvg_pos, hu_int, hu_norm, heq⟩

/-- For any Borel probability measure `μ` on `PastLightConeFiber τ x` with finite first moment on a
4D Lorentzian manifold, `lightConeExpectation μ` is past-pointing causal. -/
theorem lightConeExpectation_isPastCausal [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    [IsProbabilityMeasure μ]
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ) :
    IsPastCausalVector τ x (lightConeExpectation μ) := by
  obtain ⟨F⟩ := exists_lorentzOrthonormalFrame hg τ x
  obtain ⟨_, _, hu_norm, heq⟩ := expectation_eq_nullVector_spatialMean F hg μ hval
  rw [isPastCausalVector_iff]
  refine ⟨?_, ?_⟩
  · rw [heq, F.apply_nullVector_self]
    have hsq : ‖∫ v, (((F.tetradHomeomorph hg).symm v).1.1 /
        ∫ w, ((F.tetradHomeomorph hg).symm w).1.1 ∂μ) •
        ((F.tetradHomeomorph hg).symm v).2.1 ∂μ‖ ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]; exact hu_norm
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hsq)
  · rw [continuousLinearMap_lightConeExpectation hval (g x (τ x))]
    have hpos_v : ∀ v : PastLightConeFiber τ x, 0 < g x (τ x) v.val :=
      fun v ↦ ((isPastLightlikeVector_iff τ x v.val).1 v.property).2
    have hint : Integrable (fun v : PastLightConeFiber τ x ↦ g x (τ x) v.val) μ :=
      ContinuousLinearMap.integrable_comp
        ((g x (τ x)).comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hpos_v v).le) hint,
      Set.eq_univ_of_forall (s := Function.support (fun v : PastLightConeFiber τ x ↦
        g x (τ x) v.val)) fun v ↦ (hpos_v v).ne', measure_univ]
    exact zero_lt_one

/-- For any Borel probability measure `μ` on `PastLightConeFiber τ x` with finite first moment,
`-lightConeExpectation μ` is future-pointing causal. -/
theorem neg_lightConeExpectation_isFutureCausal [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    [IsProbabilityMeasure μ]
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ) :
    IsFutureCausalVector τ x (-lightConeExpectation μ) :=
  (isPastCausalVector_iff_isFutureCausalVector_neg τ x _).1
    (lightConeExpectation_isPastCausal hg μ hval)

/-- `lightConeExpectation μ` is null (`g_x(⟨n⟩, ⟨n⟩) = 0`) iff `μ` is concentrated almost
everywhere on a single spatial direction `k₀ ∈ S²`. -/
theorem lightConeExpectation_null_iff_concentrated [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ) :
    g x (lightConeExpectation μ) (lightConeExpectation μ) = 0 ↔
      ∃ k₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ᵐ v ∂μ, ((F.tetradHomeomorph hg).symm v).2 = k₀ := by
  let lam : PastLightConeFiber τ x → ℝ := fun v ↦ ((F.tetradHomeomorph hg).symm v).1.1
  let k : PastLightConeFiber τ x → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ ((F.tetradHomeomorph hg).symm v).2.1
  let lamAvg : ℝ := ∫ v, lam v ∂μ
  let u : EuclideanSpace ℝ (Fin 3) := ∫ v, (lam v / lamAvg) • k v ∂μ
  obtain ⟨hlamAvg_pos, hu_int, _, heq⟩ := expectation_eq_nullVector_spatialMean F hg μ hval
  have hlam_pos : ∀ v, 0 < lam v :=
    fun v ↦ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1
  have hlam_int : Integrable lam μ := ContinuousLinearMap.integrable_comp
    (F.dualTimelike.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval
  rw [heq, F.apply_nullVector_self]; constructor
  · intro hzero
    have hu_sq : ‖u‖ ^ 2 = 1 :=
      sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left (pow_ne_zero 2 hlamAvg_pos.ne'))
    have hu1 : ‖u‖ = 1 := sub_eq_zero.1
      ((mul_eq_zero.1 (by linarith : (‖u‖ - 1) * (‖u‖ + 1) = 0)).resolve_right
        (by linarith [norm_nonneg u]))
    refine ⟨⟨u, mem_sphere_zero_iff_norm.2 hu1⟩, ?_⟩
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ u
    have hLu0 := L.integral_comp_comm hu_int
    change ∫ v, L ((lam v / lamAvg) • k v) ∂μ = L u at hLu0
    have hLu : ∫ v, L ((lam v / lamAvg) • k v) ∂μ = 1 := by
      rw [hLu0]; change ⟪u, u⟫ = 1; rw [real_inner_self_eq_norm_sq, hu1, one_pow]
    have hfn_eq : (fun v ↦ (lam v / lamAvg) * (1 - ⟪u, k v⟫)) =
        fun v ↦ lam v / lamAvg - L ((lam v / lamAvg) • k v) := by
      ext v; change _ = _ - ⟪u, (lam v / lamAvg) • k v⟫; rw [inner_smul_right]; ring
    have hint_f : Integrable (fun v ↦ (lam v / lamAvg) * (1 - ⟪u, k v⟫)) μ := by
      rw [hfn_eq]; exact (hlam_int.div_const lamAvg).sub (L.integrable_comp hu_int)
    have hinner_int : ∫ v, (lam v / lamAvg) * (1 - ⟪u, k v⟫) ∂μ = 0 := by
      rw [hfn_eq, integral_sub (hlam_int.div_const lamAvg) (L.integrable_comp hu_int),
        integral_div lamAvg lam, div_self hlamAvg_pos.ne', hLu, sub_self]
    have hnonneg : ∀ v, 0 ≤ (lam v / lamAvg) * (1 - ⟪u, k v⟫) := fun v ↦ by
      refine mul_nonneg (div_nonneg (hlam_pos v).le hlamAvg_pos.le) ?_
      have hk1 : ‖k v‖ = 1 := mem_sphere_zero_iff_norm.1 ((F.tetradHomeomorph hg).symm v).2.2
      have hcs : ⟪u, k v⟫ ≤ ‖u‖ * ‖k v‖ := real_inner_le_norm u (k v)
      rw [hu1, hk1, mul_one] at hcs; linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hint_f).1 hinner_int] with v hv
    have h1_sub : 1 - ⟪u, k v⟫ = 0 :=
      (mul_eq_zero.1 hv).resolve_left (div_ne_zero (hlam_pos v).ne' hlamAvg_pos.ne')
    have hk1 : ‖k v‖ = 1 := mem_sphere_zero_iff_norm.1 ((F.tetradHomeomorph hg).symm v).2.2
    have hdiff_sq : ‖k v - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hk1, hu1, real_inner_comm]; linarith
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq)))
  · rintro ⟨k₀, hk₀⟩
    have hu_eq : u = k₀.1 := by
      have hae : (fun v ↦ (lam v / lamAvg) • k v) =ᵐ[μ] fun v ↦ (lam v / lamAvg) • k₀.1 := by
        filter_upwards [hk₀] with v hv
        change (lam v / lamAvg) • ((F.tetradHomeomorph hg).symm v).2.1 = (lam v / lamAvg) • k₀.1
        rw [hv]
      rw [show u = ∫ v, (lam v / lamAvg) • k v ∂μ from rfl, integral_congr_ae hae,
        integral_smul_const, integral_div lamAvg lam, div_self hlamAvg_pos.ne', one_smul]
    have hk₀_norm : ‖k₀.1‖ = 1 := mem_sphere_zero_iff_norm.1 k₀.2
    change lamAvg ^ 2 * (‖u‖ ^ 2 - 1) = 0; rw [hu_eq, hk₀_norm, one_pow, sub_self, mul_zero]

/-- Whenever `μ` is not concentrated on a single direction `k₀`, `lightConeExpectation μ` is
strictly past-pointing timelike. -/
theorem lightConeExpectation_isTimelike_of_not_concentrated [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ)
    (hnot : ¬ ∃ k₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ᵐ v ∂μ, ((F.tetradHomeomorph hg).symm v).2 = k₀) :
    g x (lightConeExpectation μ) (lightConeExpectation μ) < 0 ∧
      0 < g x (τ x) (lightConeExpectation μ) := by
  have hpc := (isPastCausalVector_iff τ x _).1 (lightConeExpectation_isPastCausal hg μ hval)
  exact ⟨lt_of_le_of_ne hpc.1
    (mt (lightConeExpectation_null_iff_concentrated F hg μ hval).1 hnot), hpc.2⟩

/-- Adapted orthonormal frame whose timelike vector aligns with a past-timelike expectation. -/
theorem exists_adaptedFrame_of_timelike [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {x : M} (μ : Measure (PastLightConeFiber τ x))
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ)
    (htimelike : g x (lightConeExpectation μ) (lightConeExpectation μ) < 0)
    (hpast : 0 < g x (τ x) (lightConeExpectation μ)) :
    ∃ F : LorentzOrthonormalFrame g τ x 3,
      F.timelike =
        (Real.sqrt (-g x (lightConeExpectation μ) (lightConeExpectation μ)))⁻¹ •
          lightConeExpectation μ ∧
      (∀ i : Fin 3,
        ∫ v, (-g x F.timelike v.val) * (((F.tetradHomeomorph hg).symm v).2.1 i) ∂μ = 0) ∧
      lightConeExpectation μ =
        Real.sqrt (-g x (lightConeExpectation μ) (lightConeExpectation μ)) • F.timelike := by
  let m : TangentSpace I x := lightConeExpectation μ; let c : ℝ := Real.sqrt (-g x m m)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (neg_pos.2 htimelike)
  have hc_sq : c ^ 2 = -g x m m := Real.sq_sqrt (neg_pos.2 htimelike).le
  let e₀ : TangentSpace I x := c⁻¹ • m
  have he₀_sq : g x e₀ e₀ = -1 := by
    simp only [e₀, map_smul, smul_apply, smul_eq_mul]
    rw [show c⁻¹ * (c⁻¹ * g x m m) = -(g x m m / (-c ^ 2)) by ring, hc_sq, neg_neg,
      div_self htimelike.ne]
  have he₀_past : 0 < g x (τ x) e₀ := by
    simp only [e₀, map_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 hc_pos) hpast
  let W : Submodule ℝ (TangentSpace I x) :=
    { carrier := {u | g x e₀ u = 0}
      add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at *; linarith
      zero_mem' := by simp
      smul_mem' := fun r _ ha ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at *; simp [ha] }
  let instCore : InnerProductSpace.Core ℝ W :=
    { inner := fun u v ↦ g x u.1 v.1
      conj_inner_symm := fun u v ↦ by simp [g.apply_comm]
      re_inner_nonneg := fun u ↦ hg.nonneg_of_ortho_timelike (by rw [he₀_sq]; norm_num) u.2
      definite := fun u hu ↦ Subtype.ext (by
        by_contra hne
        exact (hg.pos_of_ortho_timelike (by rw [he₀_sq]; norm_num) u.2 hne).ne' hu)
      add_left := fun u v w ↦ by simp
      smul_left := fun r u v ↦ by simp }
  let _ : NormedAddCommGroup W := instCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore instCore.toCore
  have hdimW : Module.finrank ℝ W = 3 := by
    let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g x e₀).toLinearMap
    have hsurj : Function.Surjective φ := fun r ↦ ⟨(-r) • e₀, by simp [φ, he₀_sq]⟩
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    have htop : Module.finrank ℝ (TangentSpace I x) = 4 :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
        (finrank_eq_of_isLorentzianMetric hg x)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      show φ.ker = W from rfl, htop] at hrt; omega
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  let F : LorentzOrthonormalFrame g τ x 3 := ⟨e₀, fun i ↦ (b i).1, he₀_sq, he₀_past,
    fun i ↦ (b i).2, fun i j ↦ orthonormal_iff_ite.1 b.orthonormal i j⟩
  have hm_eq : m = c • F.timelike := by
    change m = c • (c⁻¹ • m); rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  refine ⟨F, rfl, fun i ↦ ?_, hm_eq⟩
  have hint : ∀ v : PastLightConeFiber τ x,
      (-g x F.timelike v.val) * (((F.tetradHomeomorph hg).symm v).2.1 i) =
        g x (F.spacelike i) v.val := fun v ↦ by
    rw [LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_snd]
    exact mul_div_cancel₀ _ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1.ne'
  simp_rw [hint]; rw [← continuousLinearMap_lightConeExpectation hval (g x (F.spacelike i))]
  change g x (F.spacelike i) m = 0
  rw [hm_eq, map_smul, smul_eq_mul, g.apply_comm, F.timelike_ortho i, mul_zero]

/-- A measure `μ` on `PastLightConeFiber τ x` is a **normalized state** with respect to `F` if
`lightConeExpectation μ = F.timelike`. -/
def IsNormalizedState {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (μ : Measure (PastLightConeFiber τ x)) : Prop := lightConeExpectation μ = F.timelike

theorem isNormalizedState_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (μ : Measure (PastLightConeFiber τ x)) :
    IsNormalizedState F μ ↔ lightConeExpectation μ = F.timelike := by rfl

@[simp, grind =]
theorem isNormalizedState_iff {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (μ : Measure (PastLightConeFiber τ x)) :
    IsNormalizedState F μ ↔ lightConeExpectation μ = F.timelike := by rfl

/-- Fiberwise scaling homeomorphism `v ↦ α⁻¹ • v` on `PastLightConeFiber τ x` for `α > 0`. -/
def rescaledFiberHomeomorph {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (α : ℝ) (hα : 0 < α) :
    PastLightConeFiber τ x ≃ₜ PastLightConeFiber τ x where
  toFun v := ⟨α⁻¹ • v.val, v.property.smul (inv_pos.2 hα)⟩
  invFun v := ⟨α • v.val, v.property.smul hα⟩
  left_inv v := by ext; simp [smul_smul, mul_inv_cancel₀ hα.ne']
  right_inv v := by ext; simp [smul_smul, inv_mul_cancel₀ hα.ne']
  continuous_toFun := continuous_induced_rng.2 (continuous_const.smul continuous_induced_dom)
  continuous_invFun := continuous_induced_rng.2 (continuous_const.smul continuous_induced_dom)

/-- Pushforward rescaling of a measure on `PastLightConeFiber τ x` along `v ↦ α⁻¹ • v`. -/
def rescaledMeasure {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (α : ℝ) (hα : 0 < α) (μ : Measure (PastLightConeFiber τ x)) :
    Measure (PastLightConeFiber τ x) := μ.map (rescaledFiberHomeomorph α hα)

/-- Pushforward rescaling preserves probability measures. -/
theorem isProbabilityMeasure_rescaledMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (α : ℝ) (hα : 0 < α) (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rescaledMeasure α hα μ) := by dsimp only [rescaledMeasure]; infer_instance

/-- Rescaling a measure by `α > 0` scales `lightConeExpectation` by `α⁻¹`. -/
theorem lightConeExpectation_rescaledMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (α : ℝ) (hα : 0 < α) (μ : Measure (PastLightConeFiber τ x)) :
    lightConeExpectation (rescaledMeasure α hα μ) = α⁻¹ • lightConeExpectation μ := by
  dsimp only [lightConeExpectation, rescaledMeasure]
  rw [(rescaledFiberHomeomorph α hα).measurableEmbedding.integral_map,
    show (fun v : PastLightConeFiber τ x ↦
      tangentSpaceCastModel I x ((rescaledFiberHomeomorph α hα v).val)) =
      fun v ↦ α⁻¹ • tangentSpaceCastModel I x v.val from
      funext fun v ↦ map_smul (tangentSpaceCastModel I x) α⁻¹ v.val, integral_smul, map_smul]

/-- Rescaling a measure by `α > 0` scales `gravitationalDissipation` by `α⁻¹ ^ 2`. -/
theorem gravitationalDissipation_rescaledMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (α : ℝ) (hα : 0 < α) (μ : Measure (PastLightConeFiber τ x))
    (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipation (rescaledMeasure α hα μ) ω₁ ω₂ =
      α⁻¹ ^ 2 * gravitationalDissipation μ ω₁ ω₂ := by
  rw [gravitationalDissipation_def, lightConeSecondMoment_def, lightConeExpectation_rescaledMeasure]
  dsimp only [rescaledMeasure]; rw [(rescaledFiberHomeomorph α hα).measurableEmbedding.integral_map]
  have h1 : (fun v : PastLightConeFiber τ x ↦
      ω₁ ((rescaledFiberHomeomorph α hα v).val) * ω₂ ((rescaledFiberHomeomorph α hα v).val)) =
      fun v : PastLightConeFiber τ x ↦ α⁻¹ ^ 2 * (ω₁ v.val * ω₂ v.val) := by
    ext v; change ω₁ (α⁻¹ • v.val) * ω₂ (α⁻¹ • v.val) = _; simp only [map_smul, smul_eq_mul]; ring
  rw [h1, integral_const_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    gravitationalDissipation_def, lightConeSecondMoment_def]; ring

/-- Normalization of a measure `μ` with respect to an adapted frame `F` by
`α = -g_x(e₀, ⟨n⟩_μ)`. -/
def normalizeLightConeMeasure {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (μ : Measure (PastLightConeFiber τ x)) (hlam : 0 < -g x F.timelike (lightConeExpectation μ)) :
    Measure (PastLightConeFiber τ x) :=
  rescaledMeasure (-g x F.timelike (lightConeExpectation μ)) hlam μ

/-- Normalizing a probability measure yields a probability measure. -/
theorem isProbabilityMeasure_normalizeLightConeMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (μ : Measure (PastLightConeFiber τ x))
    [IsProbabilityMeasure μ] (hlam : 0 < -g x F.timelike (lightConeExpectation μ)) :
    IsProbabilityMeasure (normalizeLightConeMeasure F μ hlam) :=
  isProbabilityMeasure_rescaledMeasure _ hlam μ

/-- When `lightConeExpectation μ` is aligned with `F.timelike`, `normalizeLightConeMeasure F μ hlam`
is a normalized state. -/
theorem isNormalizedState_normalizeLightConeMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (μ : Measure (PastLightConeFiber τ x))
    (hlam : 0 < -g x F.timelike (lightConeExpectation μ)) (halign : lightConeExpectation μ =
      (-g x F.timelike (lightConeExpectation μ)) • F.timelike) :
    IsNormalizedState F (normalizeLightConeMeasure F μ hlam) := by
  rw [isNormalizedState_iff, normalizeLightConeMeasure, lightConeExpectation_rescaledMeasure]
  conv_lhs => arg 2; rw [halign]
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Radial coordinate rescaling `P̃(λ, k) := P(α λ, k)` for `α > 0`. -/
def rescaledDensity (α : ℝ) (hα : 0 < α) (P : RadialSphere → ℝ) : RadialSphere → ℝ :=
  fun q ↦ P (⟨α * q.1.1, mul_pos hα q.1.2⟩, q.2)

theorem rescaledDensity_def (α : ℝ) (hα : 0 < α) (P : RadialSphere → ℝ) (q : RadialSphere) :
    rescaledDensity α hα P q = P (⟨α * q.1.1, mul_pos hα q.1.2⟩, q.2) := by rfl

private def radialScaleHomeomorph (α : ℝ) (hα : 0 < α) : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ) where
  toFun x := ⟨α * x.1, mul_pos hα x.2⟩
  invFun x := ⟨α⁻¹ * x.1, mul_pos (inv_pos.2 hα) x.2⟩
  left_inv x := by ext; simp [← mul_assoc, inv_mul_cancel₀ hα.ne']
  right_inv x := by ext; simp [← mul_assoc, mul_inv_cancel₀ hα.ne']
  continuous_toFun := continuous_induced_rng.2 (continuous_const.mul continuous_induced_dom)
  continuous_invFun := continuous_induced_rng.2 (continuous_const.mul continuous_induced_dom)

private def radialSphereScaleHomeomorph (α : ℝ) (hα : 0 < α) : RadialSphere ≃ₜ RadialSphere :=
  (radialScaleHomeomorph α hα).prodCongr
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

private lemma radialSphereScaleHomeomorph_apply (α : ℝ) (hα : 0 < α) (q : RadialSphere) :
    radialSphereScaleHomeomorph α hα q = (⟨α * q.1.1, mul_pos hα q.1.2⟩, q.2) := rfl

private theorem map_tetradProductMeasure_radialScale (α : ℝ) (hα : 0 < α) :
    (tetradProductMeasure 3).map (radialSphereScaleHomeomorph α hα) =
      ENNReal.ofReal α⁻¹ • tetradProductMeasure 3 := by
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have hIoi_map : μIoi.map (radialScaleHomeomorph α hα) = ENNReal.ofReal α⁻¹ • μIoi := by
    ext s hs; have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
    rw [Measure.map_apply (radialScaleHomeomorph α hα).continuous.measurable hs,
      smul_apply, smul_eq_mul, hemb.comap_apply, hemb.comap_apply]
    have himg : Subtype.val '' (radialScaleHomeomorph α hα ⁻¹' s) =
        (fun y : ℝ ↦ α * y) ⁻¹' (Subtype.val '' s) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]; constructor
      · rintro ⟨x, hx0, hxs, rfl⟩; exact ⟨α * x, mul_pos hα hx0, hxs, rfl⟩
      · rintro ⟨z, hz0, hzs, hzy⟩
        have hz0' : 0 < z := hz0; rw [hzy] at hz0'
        have hy0 : 0 < y := pos_of_mul_pos_right hz0' hα.le
        refine ⟨y, hy0, ?_, rfl⟩
        have heq : radialScaleHomeomorph α hα ⟨y, hy0⟩ = ⟨z, hz0⟩ := Subtype.ext hzy.symm; rwa [heq]
    rw [himg, Real.volume_preimage_mul_left hα.ne', abs_of_pos (inv_pos.2 hα)]
  have hmap : (tetradProductMeasure 3).map (radialSphereScaleHomeomorph α hα) =
      (μIoi.map (radialScaleHomeomorph α hα)).prod ((sphericalSurfaceMeasure 3).map id) := by
    rw [show (radialSphereScaleHomeomorph α hα : RadialSphere → RadialSphere) =
      Prod.map (radialScaleHomeomorph α hα) id from rfl]
    change (μIoi.prod (sphericalSurfaceMeasure 3)).map _ = _
    rw [Measure.map_prod_map μIoi (sphericalSurfaceMeasure 3)
      (radialScaleHomeomorph α hα).continuous.measurable measurable_id]
  rw [hmap, hIoi_map, Measure.map_id, Measure.prod_smul_left]; rfl

/-- Substitution formula `∫ P(α λ, k) dλ dΩ = α⁻¹ ∫ P(λ, k) dλ dΩ` for `α > 0`. -/
theorem integral_rescaledDensity (α : ℝ) (hα : 0 < α) (P : RadialSphere → ℝ) :
    ∫ q : RadialSphere, rescaledDensity α hα P q ∂tetradProductMeasure 3 =
      α⁻¹ * ∫ q : RadialSphere, P q ∂tetradProductMeasure 3 := by
  rw [show rescaledDensity α hα P = fun q ↦ P (radialSphereScaleHomeomorph α hα q) from rfl,
    ← (radialSphereScaleHomeomorph α hα).measurableEmbedding.integral_map,
    map_tetradProductMeasure_radialScale α hα, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.2 hα).le, smul_eq_mul]

/-- Substitution formula `∫ λ P(α λ, k) dλ dΩ = α⁻¹ ^ 2 ∫ λ P(λ, k) dλ dΩ` for `α > 0`. -/
theorem integral_rescaledDensity_mul_lambda (α : ℝ) (hα : 0 < α) (P : RadialSphere → ℝ) :
    ∫ q : RadialSphere, q.1.1 * rescaledDensity α hα P q ∂tetradProductMeasure 3 =
      α⁻¹ ^ 2 * ∫ q : RadialSphere, q.1.1 * P q ∂tetradProductMeasure 3 := by
  let f : RadialSphere → ℝ := fun q ↦ q.1.1 * P q
  have hfn : (fun q : RadialSphere ↦ α * (q.1.1 * rescaledDensity α hα P q)) =
      fun q ↦ f (radialSphereScaleHomeomorph α hα q) := by
    ext q; simp only [f, rescaledDensity_def, radialSphereScaleHomeomorph_apply]; ring
  have hint : α * ∫ q : RadialSphere, q.1.1 * rescaledDensity α hα P q ∂tetradProductMeasure 3 =
      α⁻¹ * ∫ q : RadialSphere, q.1.1 * P q ∂tetradProductMeasure 3 := by
    rw [← integral_const_mul, hfn,
      ← (radialSphereScaleHomeomorph α hα).measurableEmbedding.integral_map,
      map_tetradProductMeasure_radialScale α hα, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.2 hα).le, smul_eq_mul]
  calc ∫ q : RadialSphere, q.1.1 * rescaledDensity α hα P q ∂tetradProductMeasure 3
      = α⁻¹ * (α * ∫ q : RadialSphere, q.1.1 * rescaledDensity α hα P q
          ∂tetradProductMeasure 3) := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ = α⁻¹ * (α⁻¹ * ∫ q : RadialSphere, q.1.1 * P q ∂tetradProductMeasure 3) := by rw [hint]
    _ = α⁻¹ ^ 2 * ∫ q : RadialSphere, q.1.1 * P q ∂tetradProductMeasure 3 := by ring

/-- Order-`n` degeneracy (`n ≥ 1`) of a Borel measure `μ` on `PastLightConeFiber τ x`. -/
def IsDegenerateOfOrder [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) (n : ℕ) : Prop :=
  0 < n ∧
    ((∃ k : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i, k i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ LinearIndependent ℝ k ∧
      ∀ v ∈ μ.support, ((F.tetradHomeomorph hg).symm v).2.1 ∈ (Submodule.span ℝ (Set.range k))ᗮ) ∨
    (∃ k : Fin (n - 1) → EuclideanSpace ℝ (Fin 3),
      (∀ i, k i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ LinearIndependent ℝ k ∧
      (∀ v ∈ μ.support, ((F.tetradHomeomorph hg).symm v).2.1 ∈ (Submodule.span ℝ (Set.range k))ᗮ) ∧
      ∃ lam₀ : ℝ, ∀ v ∈ μ.support, ((F.tetradHomeomorph hg).symm v).1.1 = lam₀))

theorem isDegenerateOfOrder_def [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) (n : ℕ) :
    IsDegenerateOfOrder F hg μ n ↔
      0 < n ∧
        ((∃ k : Fin n → EuclideanSpace ℝ (Fin 3),
          (∀ i, k i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ LinearIndependent ℝ k ∧
          ∀ v ∈ μ.support,
            ((F.tetradHomeomorph hg).symm v).2.1 ∈ (Submodule.span ℝ (Set.range k))ᗮ) ∨
        (∃ k : Fin (n - 1) → EuclideanSpace ℝ (Fin 3),
          (∀ i, k i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ LinearIndependent ℝ k ∧
          (∀ v ∈ μ.support,
            ((F.tetradHomeomorph hg).symm v).2.1 ∈ (Submodule.span ℝ (Set.range k))ᗮ) ∧
          ∃ lam₀ : ℝ, ∀ v ∈ μ.support, ((F.tetradHomeomorph hg).symm v).1.1 = lam₀)) := by rfl

/-- In an adapted orthonormal frame, `σ(μ)(eⁱ, eⁱ) = ∫ λ² kᵢ² dμ ≥ 0`. -/
theorem gravitationalDissipation_dualSpacelike_self [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x))
    (hval : Integrable (fun v : PastLightConeFiber τ x ↦ tangentSpaceCastModel I x v.val) μ)
    (hadapt : ∀ i : Fin 3,
      ∫ v, (-g x F.timelike v.val) * (((F.tetradHomeomorph hg).symm v).2.1 i) ∂μ = 0)
    (i : Fin 3) :
    gravitationalDissipation μ (F.dualSpacelike i) (F.dualSpacelike i) =
      ∫ v, (((F.tetradHomeomorph hg).symm v).1.1 *
        ((F.tetradHomeomorph hg).symm v).2.1 i) ^ 2 ∂μ ∧
    0 ≤ gravitationalDissipation μ (F.dualSpacelike i) (F.dualSpacelike i) := by
  have hmean : F.dualSpacelike i (lightConeExpectation μ) = 0 := by
    rw [continuousLinearMap_lightConeExpectation hval (F.dualSpacelike i)]
    have hfn : (fun v : PastLightConeFiber τ x ↦ F.dualSpacelike i v.val) =
        fun v ↦ (-g x F.timelike v.val) * (((F.tetradHomeomorph hg).symm v).2.1 i) := by
      ext v; rw [LorentzOrthonormalFrame.dualSpacelike_apply,
        LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_snd]
      exact (mul_div_cancel₀ _ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1.ne').symm
    rw [hfn]; exact hadapt i
  have hsq_eq : gravitationalDissipation μ (F.dualSpacelike i) (F.dualSpacelike i) =
      ∫ v, (((F.tetradHomeomorph hg).symm v).1.1 *
        ((F.tetradHomeomorph hg).symm v).2.1 i) ^ 2 ∂μ := by
    rw [gravitationalDissipation_def, lightConeSecondMoment_def, hmean, mul_zero, sub_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp_rw [LorentzOrthonormalFrame.dualSpacelike_apply,
      LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_fst,
      LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_snd]
    rw [mul_div_cancel₀ _ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1.ne', sq]
  exact ⟨hsq_eq, hsq_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- In any orthonormal frame, `σ(μ)(e⁰, e⁰) = ∫ λ² dμ - (∫ λ dμ)² ≥ 0`. -/
theorem gravitationalDissipation_dualTimelike_self [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    gravitationalDissipation μ F.dualTimelike F.dualTimelike =
      (∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂μ) -
        (∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂μ) ^ 2 ∧
    0 ≤ gravitationalDissipation μ F.dualTimelike F.dualTimelike := by
  have heq : gravitationalDissipation μ F.dualTimelike F.dualTimelike =
      (∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂μ) -
        (∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂μ) ^ 2 := by
    rw [gravitationalDissipation_def, lightConeSecondMoment_def,
      continuousLinearMap_lightConeExpectation (integrable_val_of_sq μ hsq) F.dualTimelike]
    simp only [LorentzOrthonormalFrame.dualTimelike_apply,
      LorentzOrthonormalFrame.tetradHomeomorph_symm_apply_fst, sq]
  exact ⟨heq, gravitationalDissipation_self_nonneg μ hsq F.dualTimelike⟩

/-- Radial marginal density `P(λ) = ∫_{S²} P(λ, k) dΩ` on `(0, ∞)` (extended by `0` outside). -/
def marginalRadial (P : RadialSphere → ℝ) (lam : ℝ) : ℝ :=
  if h : 0 < lam then
    ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      P (⟨lam, h⟩, k) ∂sphericalSurfaceMeasure 3
  else 0

/-- For a coordinate density `P(λ, k)`, `σ(P)(e⁰, e⁰)` equals the radial marginal variance and is
nonnegative via `positivity_product_marginal`. -/
theorem gravitationalDissipation_density_dualTimelike_self [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hP_int1 : ∫ q, P q ∂tetradProductMeasure 3 = 1)
    (hP_int2 : Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * P q) (tetradProductMeasure 3)) :
    gravitationalDissipation (densityToFiberMeasure F hg P) F.dualTimelike F.dualTimelike =
      (∫ y in Set.Ioi (0 : ℝ), marginalRadial P y) *
        (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * marginalRadial P x) -
      (∫ x in Set.Ioi (0 : ℝ), x * marginalRadial P x) ^ 2 ∧
    0 ≤ gravitationalDissipation (densityToFiberMeasure F hg P) F.dualTimelike F.dualTimelike := by
  have hP_int0 : Integrable P (tetradProductMeasure 3) := integrable_of_integral_eq_one hP_int1
  have hP_int1' : Integrable (fun q : RadialSphere ↦ q.1.1 * P q) (tetradProductMeasure 3) := by
    refine Integrable.mono' (hP_int0.add hP_int2)
      ((continuous_induced_dom.comp continuous_fst).aestronglyMeasurable.mul
        hP_meas.aestronglyMeasurable) (Filter.Eventually.of_forall fun q ↦ ?_)
    have hlam : (q.1 : ℝ) ≤ 1 + (q.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg ((q.1 : ℝ) - 1 / 2)]
    change ‖(q.1 : ℝ) * P q‖ ≤ P q + (q.1 : ℝ) ^ 2 * P q
    rw [Real.norm_of_nonneg (mul_nonneg q.1.2.le (hP_nonneg q))]; nlinarith [hP_nonneg q]
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have : SigmaFinite μIoi := sigmaFinite_comap_Ioi
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := sphericalSurfaceMeasure 3
  have hfubini (φ : ℝ → ℝ)
      (hφ_int : Integrable (fun q : RadialSphere ↦ φ q.1.1 * P q) (tetradProductMeasure 3)) :
      IntegrableOn (fun y : ℝ ↦ φ y * marginalRadial P y) (Set.Ioi 0) ∧
        ∫ q : RadialSphere, φ q.1.1 * P q ∂tetradProductMeasure 3 =
          ∫ y in Set.Ioi (0 : ℝ), φ y * marginalRadial P y := by
    change Integrable (fun q : Set.Ioi (0 : ℝ) × _ ↦ φ q.1.1 * P q) (μIoi.prod σ) at hφ_int
    have hleft := hφ_int.integral_prod_left
    rw [show (fun y : Set.Ioi (0 : ℝ) ↦ ∫ k, φ y.1 * P (y, k) ∂σ) =
        fun y : Set.Ioi (0 : ℝ) ↦ φ y.1 * marginalRadial P y.1 from funext fun ⟨y, hy⟩ ↦ by
      rw [integral_const_mul, marginalRadial, dite_eq_left (Set.mem_Ioi.1 hy)]] at hleft
    refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).2 hleft, ?_⟩
    change ∫ q : Set.Ioi (0 : ℝ) × _, φ q.1.1 * P q ∂(μIoi.prod σ) = _
    rw [integral_prod _ hφ_int]; simp_rw [integral_const_mul]
    rw [show (fun y : Set.Ioi (0 : ℝ) ↦ φ y.1 * ∫ k, P (y, k) ∂σ) =
        fun y : Set.Ioi (0 : ℝ) ↦ φ y.1 * marginalRadial P y.1 from funext fun ⟨y, hy⟩ ↦ by
      rw [marginalRadial, dite_eq_left (Set.mem_Ioi.1 hy)],
      ← integral_subtype_comap measurableSet_Ioi]
  obtain ⟨hm0_int, hm0_eq⟩ := hfubini (fun _ ↦ 1) (by simpa only [one_mul] using hP_int0)
  obtain ⟨hm1_int, hm1_eq⟩ := hfubini id (by simpa only [id_eq] using hP_int1')
  obtain ⟨hm2_int, hm2_eq⟩ := hfubini (fun x ↦ x ^ 2) hP_int2
  simp only [one_mul, id_eq] at hm0_int hm0_eq hm1_int hm1_eq
  have hm_nonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ marginalRadial P y := fun y hy ↦ by
    rw [marginalRadial, dite_eq_left (Set.mem_Ioi.1 hy)]
    exact integral_nonneg fun k ↦ hP_nonneg (⟨y, hy⟩, k)
  have hpos := positivity_product_marginal hm_nonneg hm0_int hm1_int hm2_int
  have : IsProbabilityMeasure (densityToFiberMeasure F hg P) :=
    isProbabilityMeasure_densityToFiberMeasure F hg hP_nonneg hP_meas hP_int1
  obtain ⟨hdiag, _⟩ := gravitationalDissipation_dualTimelike_self F hg
    (densityToFiberMeasure F hg P)
    (integrable_sq_norm_densityToFiberMeasure F hg hP_nonneg hP_meas hP_int2)
  have hi2 : ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂densityToFiberMeasure F hg P =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * marginalRadial P x := by
    rw [integral_densityToFiberMeasure F hg hP_nonneg hP_meas, ← hm2_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])
  have hi1 : ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂densityToFiberMeasure F hg P =
      ∫ x in Set.Ioi (0 : ℝ), x * marginalRadial P x := by
    rw [integral_densityToFiberMeasure F hg hP_nonneg hP_meas, ← hm1_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])
  have hformula : gravitationalDissipation (densityToFiberMeasure F hg P)
      F.dualTimelike F.dualTimelike =
      (∫ y in Set.Ioi (0 : ℝ), marginalRadial P y) *
        (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * marginalRadial P x) -
      (∫ x in Set.Ioi (0 : ℝ), x * marginalRadial P x) ^ 2 := by
    rw [hdiag, hi2, hi1, show ∫ y in Set.Ioi (0 : ℝ), marginalRadial P y = 1 from hm0_eq ▸ hP_int1,
      one_mul]
  exact ⟨hformula, hformula ▸ hpos⟩

/-- Sharp affine-hyperplane characterization of strict positive definiteness of
`gravitationalDissipation`. -/
theorem gravitationalDissipation_posDef_iff [CompleteSpace E] [SecondCountableTopology E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    (∀ ω : TangentSpace I x →L[ℝ] ℝ, ω ≠ 0 → 0 < gravitationalDissipation μ ω ω) ↔
      ∀ (ω : TangentSpace I x →L[ℝ] ℝ) (c : ℝ), ω ≠ 0 → ¬ (∀ᵐ v ∂μ, ω v.val = c) := by
  have hval := integrable_val_of_sq μ hsq; constructor
  · intro hpos ω c hω hae
    have hm : ω (lightConeExpectation μ) = c := by
      rw [continuousLinearMap_lightConeExpectation hval ω, integral_congr_ae hae, integral_const]
      simp
    have hzero : gravitationalDissipation μ ω ω = 0 := by
      rw [gravitationalDissipation_eq_integral_sub μ hsq ω ω]
      have hae0 : (fun v : PastLightConeFiber τ x ↦
          (ω v.val - ω (lightConeExpectation μ)) *
            (ω v.val - ω (lightConeExpectation μ))) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae] with v hv; rw [hv, hm, sub_self, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    linarith [hpos ω hω]
  · intro hnot ω hω
    refine lt_of_le_of_ne (gravitationalDissipation_self_nonneg μ hsq ω) fun hzero ↦ ?_
    set m : ℝ := ω (lightConeExpectation μ)
    have hω_int : Integrable (fun v : PastLightConeFiber τ x ↦ ω v.val) μ :=
      ContinuousLinearMap.integrable_comp
        (ω.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap) hval
    have hi1 : Integrable (fun v : PastLightConeFiber τ x ↦ ω v.val * ω v.val - m * ω v.val) μ :=
      (integrable_mul_of_sq μ hsq ω ω).sub (hω_int.const_mul m)
    have hi2 : Integrable (fun v : PastLightConeFiber τ x ↦
        (ω v.val * ω v.val - m * ω v.val) - m * ω v.val) μ := hi1.sub (hω_int.const_mul m)
    have hint_sq : Integrable (fun v : PastLightConeFiber τ x ↦ (ω v.val - m) ^ 2) μ := by
      rw [show (fun v : PastLightConeFiber τ x ↦ (ω v.val - m) ^ 2) =
        fun v ↦ ((ω v.val * ω v.val - m * ω v.val) - m * ω v.val) + m * m by ext v; ring]
      exact hi2.add (integrable_const _)
    have hint0 : ∫ v : PastLightConeFiber τ x, (ω v.val - m) ^ 2 ∂μ = 0 := by
      rw [show (fun v : PastLightConeFiber τ x ↦ (ω v.val - m) ^ 2) =
        fun v ↦ (ω v.val - m) * (ω v.val - m) by ext v; ring,
        ← gravitationalDissipation_eq_integral_sub μ hsq ω ω]; exact hzero.symm
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).1 hint0
    exact hnot ω m hω (by filter_upwards [hae] with v hv; exact sub_eq_zero.1 (sq_eq_zero_iff.1 hv))

/-- Any probability measure `μ` that is degenerate of order `n` concentrates almost everywhere
on a linear or affine hyperplane and therefore fails strict positive definiteness. -/
theorem not_posDef_of_isDegenerateOfOrder [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ)
    {n : ℕ} (hdeg : IsDegenerateOfOrder F hg μ n) :
    ¬ (∀ ω : TangentSpace I x →L[ℝ] ℝ, ω ≠ 0 → 0 < gravitationalDissipation μ ω ω) := by
  let _ : SecondCountableTopology (PastLightConeFiber τ x) :=
    (F.tetradHomeomorph hg).symm.isInducing.secondCountableTopology
  rw [gravitationalDissipation_posDef_iff μ hsq]; push Not
  have hsupp_ae : ∀ᵐ v ∂μ, v ∈ μ.support := Measure.support_mem_ae
  rcases hdeg with ⟨hn, ⟨k, hk_sphere, _, hsupp⟩ | ⟨_, _, _, _, ⟨lam₀, hsupp⟩⟩⟩
  · let i₀ : Fin n := ⟨0, hn⟩; let u : EuclideanSpace ℝ (Fin 3) := k i₀
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 (hk_sphere i₀)
    let ω : TangentSpace I x →L[ℝ] ℝ := ∑ j : Fin 3, u j • F.dualSpacelike j
    have hω_ne : ω ≠ 0 := fun hzero ↦ by
      have hsq1 : ∑ j : Fin 3, u j ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u; rw [hu1, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hj : ∀ j : Fin 3, u j = 0 := fun j ↦ by
        have hv := DFunLike.congr_fun hzero (F.spacelike j); rw [sum_apply] at hv
        simpa [LorentzOrthonormalFrame.dualSpacelike_spacelike] using hv
      simp [hj] at hsq1
    refine ⟨ω, 0, hω_ne, ?_⟩
    filter_upwards [hsupp_ae] with v hv
    have hortho := (Submodule.mem_orthogonal _ _).1 (hsupp v hv) u (Submodule.subset_span ⟨i₀, rfl⟩)
    change (∑ j : Fin 3, u j • F.dualSpacelike j) v.val = 0
    rw [sum_apply]; simp only [smul_apply, smul_eq_mul, LorentzOrthonormalFrame.dualSpacelike_apply]
    have hpos : 0 < -g x F.timelike v.val :=
      (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1
    have hsum : ∑ j : Fin 3, u j * (g x (F.spacelike j) v.val / (-g x F.timelike v.val)) = 0 := by
      have hi : ⟪u, ((F.tetradHomeomorph hg).symm v).2.1⟫ = 0 := hortho
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi; simpa [mul_comm] using hi
    have hsum_eq : ∑ j : Fin 3, u j * g x (F.spacelike j) v.val =
        (-g x F.timelike v.val) *
          ∑ j : Fin 3, u j * (g x (F.spacelike j) v.val / (-g x F.timelike v.val)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc u j * g x (F.spacelike j) v.val
          = u j * ((-g x F.timelike v.val) *
              (g x (F.spacelike j) v.val / (-g x F.timelike v.val))) := by
            rw [mul_div_cancel₀ _ hpos.ne']
        _ = _ := by ring
    rw [hsum_eq, hsum, mul_zero]
  · refine ⟨F.dualTimelike, lam₀, fun hzero ↦ ?_, ?_⟩
    · have h1 := DFunLike.congr_fun hzero F.timelike; simp at h1
    · filter_upwards [hsupp_ae] with v hv; exact hsupp v hv

private theorem sphericalSurfaceMeasure_inner_eq_zero
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) (r : ℝ) :
    sphericalSurfaceMeasure 3
      {k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ⟪b, k.1⟫ = r} = 0 := by
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {k | ⟪b, k.1⟫ = r}
  have hK_closed : IsClosed K :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere K = 0
  rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_apply' hK_closed.measurableSet]
  suffices hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' K)) = 0 by rw [hvol, mul_zero]
  let u₀ : EuclideanSpace ℝ (Fin 3) := ‖b‖⁻¹ • b
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)]
  have hortho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict ![u₀, 0, 0]) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj; subst hi hj
    simp only [↓reduceIte, Set.domRestrict_apply, Matrix.cons_val_zero,
      real_inner_self_eq_norm_sq, hu₀, one_pow]
  obtain ⟨e, he0⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp) (v := ![u₀, 0, 0]) (s := {0})
  have he0' : e 0 = u₀ := he0 0 rfl
  let Φ1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let Φ2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let Φ3 := MeasurableEquiv.funUnique (Fin 1) ℝ
  let Ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
    e.measurableEquiv.trans ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (Φ1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (Φ2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Φ3)))))
  have hΨ_mp : MeasurePreserving Ψ volume (volume.prod (volume.prod volume)) :=
    e.measurePreserving_measurableEquiv.trans ((PiLp.volume_preserving_ofLp (Fin 3)).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        ((MeasurePreserving.id volume).prod
          ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
            ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ))))))
  have hcoords : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Ψ x).1 = ⟪e 0, x⟫ ∧ (Ψ x).2.1 = ⟪e 1, x⟫ ∧ (Ψ x).2.2 = ⟪e 2, x⟫ := fun x ↦
    ⟨e.repr_apply_apply x 0, e.repr_apply_apply x 1, e.repr_apply_apply x 2⟩
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖x‖ ^ 2 = (Ψ x).1 ^ 2 + (Ψ x).2.1 ^ 2 + (Ψ x).2.2 ^ 2 := fun x ↦ by
    rw [show ‖x‖ ^ 2 = ‖e.repr x‖ ^ 2 from by rw [e.repr.norm_map],
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [e.repr_apply_apply, e.repr_apply_apply, e.repr_apply_apply,
      (hcoords x).1, (hcoords x).2.1, (hcoords x).2.2]
  have hinner_b : ∀ x : EuclideanSpace ℝ (Fin 3), ⟪b, x⟫ = ‖b‖ * (Ψ x).1 := fun x ↦ by
    have hb_eq : b = ‖b‖ • e 0 := by
      rw [he0']; dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]
    (conv_lhs => rw [hb_eq]); rw [inner_smul_left, (hcoords x).1]; simp
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {x | r ^ 2 * ‖x‖ ^ 2 = ⟪b, x⟫ ^ 2}
  have hZ_meas : MeasurableSet Z := (isClosed_eq (continuous_const.mul (continuous_norm.pow 2))
    ((continuous_const.inner continuous_id).pow 2)).measurableSet
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' K) ⊆ Z := by
    rintro x ⟨t, ht, y, ⟨k, hk, rfl⟩, rfl⟩
    have hk1 : ‖k.1‖ = 1 := mem_sphere_zero_iff_norm.1 k.2
    have hkx : ‖t • k.1‖ = t := by rw [norm_smul, hk1, mul_one, Real.norm_of_nonneg ht.1.le]
    have hik : ⟪b, t • k.1⟫ = t * r := by rw [inner_smul_right, show ⟪b, k.1⟫ = r from hk]
    change r ^ 2 * ‖t • k.1‖ ^ 2 = ⟪b, t • k.1⟫ ^ 2; rw [hkx, hik]; ring
  refine measure_mono_null hsub ?_; rw [← hΨ_mp.symm.measure_preimage hZ_meas.nullMeasurableSet]
  by_cases hr : r = 0
  · subst hr
    have hpre : Ψ.symm ⁻¹' Z = {0} ×ˢ Set.univ := by
      ext ⟨t₀, t₁, t₂⟩
      simp only [Z, zero_pow (by norm_num : 2 ≠ 0), zero_mul, Set.mem_preimage,
        Set.mem_ofPred_eq, hinner_b, MeasurableEquiv.apply_symm_apply, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true]
      rw [eq_comm, sq_eq_zero_iff, mul_eq_zero]; exact or_iff_right (norm_ne_zero_iff.2 hb)
    rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]
  · have hpre_meas : MeasurableSet (Ψ.symm ⁻¹' Z) := Ψ.symm.measurable hZ_meas
    rw [Measure.prod_apply hpre_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t₀ ↦ ?_); dsimp only
    rw [Measure.prod_apply (measurable_prodMk_left hpre_meas)]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    let d : ℝ := -((r ^ 2 - ‖b‖ ^ 2) * t₀ ^ 2 + r ^ 2 * t₁ ^ 2) / r ^ 2
    have hsub2 : Prod.mk t₁ ⁻¹' (Prod.mk t₀ ⁻¹' (Ψ.symm ⁻¹' Z)) ⊆
        {Real.sqrt d, -Real.sqrt d} := by
      intro t₂ ht₂; have hx : Ψ.symm (t₀, t₁, t₂) ∈ Z := ht₂
      change r ^ 2 * ‖Ψ.symm (t₀, t₁, t₂)‖ ^ 2 = ⟪b, Ψ.symm (t₀, t₁, t₂)⟫ ^ 2 at hx
      rw [hnorm_sq, hinner_b, MeasurableEquiv.apply_symm_apply] at hx
      have hsq2 : t₂ ^ 2 = d := by
        have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr; dsimp only [d]; field_simp [hr2]; linarith
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact sq_eq_sq_iff_eq_or_eq_neg.1
        (hsq2.trans (Real.sq_sqrt (by rw [← hsq2]; exact sq_nonneg t₂)).symm)
    exact measure_mono_null hsub2 ((Set.Finite.insert _ (Set.finite_singleton _)).measure_zero _)

private theorem tetradProductMeasure_affine_slice_eq_zero
    {a : ℝ} {b : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    tetradProductMeasure 3 {q : RadialSphere | q.1.1 * (a + ⟪b, q.2.1⟫) = c} = 0 := by
  let S : Set RadialSphere := {q | q.1.1 * (a + ⟪b, q.2.1⟫) = c}
  have hS_closed : IsClosed S := isClosed_eq ((continuous_induced_dom.comp continuous_fst).mul
    (continuous_const.add (continuous_const.inner
      (continuous_induced_dom.comp continuous_snd)))) continuous_const
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have : SigmaFinite μIoi := sigmaFinite_comap_Ioi
  change (μIoi.prod (sphericalSurfaceMeasure 3)) S = 0
  rw [Measure.prod_apply_symm hS_closed.measurableSet]
  have hsubsingleton_zero : ∀ T : Set (Set.Ioi (0 : ℝ)), T.Subsingleton → μIoi T = 0 := by
    intro T hT; by_cases hne : T.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine measure_mono_null (s := T) (t := {x₀}) (fun x hx ↦ hT hx hx₀) ?_
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply, Set.image_singleton,
        measure_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
  have hae : ∀ᵐ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∂sphericalSurfaceMeasure 3,
      μIoi ((fun lam ↦ (lam, k)) ⁻¹' S) = 0 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (fun h ↦ h hb)
      filter_upwards with k; refine hsubsingleton_zero _ fun lam₁ h₁ lam₂ h₂ ↦ ?_
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hb, inner_zero_left, add_zero] at h₁ h₂
      exact Subtype.ext (mul_right_cancel₀ ha (h₁.trans h₂.symm))
    · have hK0' : ∀ᵐ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
          ∂sphericalSurfaceMeasure 3, a + ⟪b, k.1⟫ ≠ 0 := by
        rw [ae_iff, show {k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ¬ a + ⟪b, k.1⟫ ≠ 0} =
          {k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ⟪b, k.1⟫ = -a} by
          ext k; simp [add_eq_zero_iff_eq_neg']]
        exact sphericalSurfaceMeasure_inner_eq_zero hb (-a)
      filter_upwards [hK0'] with k hk
      refine hsubsingleton_zero _ fun lam₁ h₁ lam₂ h₂ ↦ ?_
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
      exact Subtype.ext (mul_right_cancel₀ hk (h₁.trans h₂.symm))
  exact lintegral_eq_zero_of_ae_eq_zero hae

/-- Unconditional strict positive definiteness of `gravitationalDissipation` for any nonnegative
measurable coordinate density `P` with integral `1` and finite radial second moment. -/
theorem gravitationalDissipation_posDef_of_density [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {P : RadialSphere → ℝ}
    (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hP_int1 : ∫ q, P q ∂tetradProductMeasure 3 = 1)
    (hP_int2 : Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * P q) (tetradProductMeasure 3))
    (ω : TangentSpace I x →L[ℝ] ℝ) (hω : ω ≠ 0) :
    0 < gravitationalDissipation (densityToFiberMeasure F hg P) ω ω := by
  have : IsProbabilityMeasure (densityToFiberMeasure F hg P) :=
    isProbabilityMeasure_densityToFiberMeasure F hg hP_nonneg hP_meas hP_int1
  have hsq := integrable_sq_norm_densityToFiberMeasure F hg hP_nonneg hP_meas hP_int2
  refine (gravitationalDissipation_posDef_iff (densityToFiberMeasure F hg P) hsq).2 ?_ ω hω
  intro η c hη hae
  let a : ℝ := η F.timelike
  let b : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ η (F.spacelike i))
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hη; ext v
    rw [F.eq_sum_frame hg v, map_add, map_smul, map_sum]
    have ha0 : η F.timelike = 0 := hboth.1
    have hb0 : ∀ i : Fin 3, η (F.spacelike i) = 0 :=
      fun i ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) hboth.2
    simp [ha0, hb0]
  have hnull_eq : ∀ q : RadialSphere,
      η (F.nullVector q.1.1 q.2.1) = q.1.1 * (a + ⟪b, q.2.1⟫) := fun q ↦ by
    rw [F.covector_apply_nullVector, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    simp only [star_trivial]; rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ (q.2.1.ofLp i)]; rfl
  have h1 : ∫ _ : PastLightConeFiber τ x, (1 : ℝ) ∂densityToFiberMeasure F hg P = 1 := by
    rw [integral_const]; simp
  have h2 : ∫ v : PastLightConeFiber τ x,
      (if η v.val = c then (1 : ℝ) else 0) ∂densityToFiberMeasure F hg P = 1 := by
    rw [← h1]; exact integral_congr_ae (by filter_upwards [hae] with v hv; simp [hv])
  rw [integral_densityToFiberMeasure F hg hP_nonneg hP_meas] at h2
  have h3 : (fun q : RadialSphere ↦
      P q • (if η ((F.tetradHomeomorph hg q).val) = c then (1 : ℝ) else 0)) =ᵐ[
      tetradProductMeasure 3] fun _ ↦ 0 := by
    have hae_q : ∀ᵐ q : RadialSphere ∂tetradProductMeasure 3,
        q.1.1 * (a + ⟪b, q.2.1⟫) ≠ c := by
      rw [ae_iff]; simpa only [not_not] using tetradProductMeasure_affine_slice_eq_zero hab c
    filter_upwards [hae_q] with q hq
    change P q • (if η (F.nullVector q.1.1 q.2.1) = c then (1 : ℝ) else 0) = 0
    rw [hnull_eq q, ite_eq_right_iff.2 fun h ↦ False.elim (hq h), smul_zero]
  rw [integral_congr_ae h3, integral_zero] at h2; exact zero_ne_one h2

end LightConeProbabilityTheory

end Papers.arxiv_2407_13317

end
