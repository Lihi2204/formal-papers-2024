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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Carleman Affine Planes, Gaussian Delta Limit, and 3D Riesz Potential Bounds

Affine-plane integration, one-dimensional Gaussian delta approximation, two-dimensional plane
Japanese-bracket bounds, and three-dimensional Riesz potential estimates under standard Lean axioms
for the Carleman representation of the inelastic Boltzmann gain operator (`arXiv:2406.15077v2`).
In the far-field region `O₃` of `integral_mul_inv_norm_sub_le_inv_norm`, the intermediate constant
uses factor `8` (`8 √‖v‖ / (4 + ‖v‖²) ≤ 8 ‖v‖⁻¹`), yielding the global `(1 + ‖v‖)⁻¹` Riesz
potential decay bound `integral_mul_inv_norm_sub_le_inv_one_add_norm`.

## Main declarations

- **Carleman affine planes and orthogonal Fubini**:
  `carlemanPoint`, `carlemanPoint_def`, `carlemanPoint_one`, `carlemanPlane`,
  `carlemanPlane_def`, `mem_carlemanPlane_iff`, `planeMeasure`, `planeMeasure_def`,
  `lintegral_planeMeasure`, `integral_planeMeasure`, `planeMeasure_add_mem_orthogonal`,
  `lintegral_eq_lintegral_planeMeasure`, `integral_eq_integral_planeMeasure`,
  `ae_planeMeasure_eq_zero_of_volume_eq_zero`.
- **Plane distance, Gaussian approximation, and 2D Japanese-bracket bound**:
  `planeDist`, `planeDist_def`, `planeDist_nonneg`, `continuous_planeDist`,
  `planeDist_eq_abs_inner`, `planeGaussianApprox`, `planeGaussianApprox_def`,
  `tendsto_integral_mul_gaussian_atTop`, `tendsto_integral_mul_gaussian_nat_atTop`,
  `integrable_rpow_neg_planeMeasure`, `integral_rpow_neg_planeMeasure_le`.
- **3D Riesz potential bounds**:
  `integrableOn_and_setIntegral_ball_inv_norm_sub`, `integrable_mul_inv_norm_sub`,
  `integral_mul_inv_norm_sub_le_const`, `integral_mul_inv_norm_sub_le_inv_norm`,
  `integral_mul_inv_norm_sub_le_inv_one_add_norm`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`):
  - Section 1.4.3 (Carleman hyperplane, lines 497–520): Carleman point `carlemanPoint`, affine
    plane `carlemanPlane`, and plane Lebesgue measure `planeMeasure`.
  - Section 2 (Gaussian approximation, initial plane bound, and `O₂`/`O₃` Riesz bounds,
    lines 756–884): Gaussian plane delta limit, 2D plane Japanese-bracket bound, and 3D Riesz
    potential estimates.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma mem_orthogonal_span_singleton_iff' {u x : R3} :
    x ∈ (Submodule.span ℝ {u})ᗮ ↔ ⟪u, x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private lemma finrank_orthogonal_span_singleton' {u : R3} (hu : u ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {u})ᗮ = 2 := by
  have hadd := (Submodule.span ℝ {u}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hadd; omega

private def orthoSplitEquiv' {u : R3} (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × (Submodule.span ℝ {u})ᗮ) ≃ₗᵢ[ℝ] R3 where
  toFun p := (WithLp.ofLp p).1 • u + (WithLp.ofLp p).2.1
  invFun x := WithLp.toLp 2 (⟪u, x⟫_ℝ, ⟨x - ⟪u, x⟫_ℝ • u,
    mem_orthogonal_span_singleton_iff'.mpr <| by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        sub_self]⟩)
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
      RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
  left_inv p := by
    rcases p with ⟨⟨z, y⟩⟩; apply WithLp.ofLp_injective 2
    have hy : ⟪u, y.1⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff'.mp y.2
    ext <;> simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hy, add_zero, add_sub_cancel_left]
  right_inv x := by simp only; abel
  norm_map' p := by
    rcases p with ⟨⟨z, y⟩⟩
    have hy : ⟪u, y.1⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff'.mp y.2
    change ‖z • u + y.1‖ = ‖WithLp.toLp 2 (z, y)‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_add_sq_real, inner_smul_left, hy, RCLike.conj_to_real, mul_zero, mul_zero, add_zero,
      norm_smul, hu, mul_one]; rfl

private lemma measurePreserving_orthoSplit' {u : R3} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ p.1 • u + p.2.1) volume volume :=
  (orthoSplitEquiv' hu).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ _)

private lemma measurableEmbedding_orthoSplit' {u : R3} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ p.1 • u + p.2.1) := by
  let e1 : ℝ × (Submodule.span ℝ {u})ᗮ ≃ₜ WithLp 2 (ℝ × (Submodule.span ℝ {u})ᗮ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.toHomeomorph
  exact (e1.trans (orthoSplitEquiv' hu).toHomeomorph).toMeasurableEquiv.measurableEmbedding

/-! ### 1. Carleman Affine Planes and Orthogonal Fubini -/

/-- Carleman anchor point `P = (1/β) v' - (1/β - 1) v` on the line through `v` and `v'`. -/
def carlemanPoint (β : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / β) • v' - (1 / β - 1) • v

/-- Definitional unfolding lemma for `carlemanPoint`. -/
theorem carlemanPoint_def (β : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    carlemanPoint β v v' = (1 / β) • v' - (1 / β - 1) • v := rfl

/-- At `β = 1` (elastic collisions), `carlemanPoint 1 v v'` equals `v'`. -/
@[simp]
theorem carlemanPoint_one (v v' : EuclideanSpace ℝ (Fin 3)) : carlemanPoint 1 v v' = v' := by
  simp [carlemanPoint_def]

/-- Carleman affine plane `{x ∈ ℝ³ | ⟪x - P, v - v'⟫ = 0}` orthogonal to `v - v'` through
`P = carlemanPoint β v v'`. -/
def carlemanPlane (β : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ⟪x - carlemanPoint β v v', v - v'⟫_ℝ = 0}

/-- Definitional unfolding lemma for `carlemanPlane`. -/
theorem carlemanPlane_def (β : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    carlemanPlane β v v' = {x | ⟪x - carlemanPoint β v v', v - v'⟫_ℝ = 0} := rfl

/-- Membership characterization for `carlemanPlane`. -/
@[simp, grind =]
theorem mem_carlemanPlane_iff {β : ℝ} {v v' x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ carlemanPlane β v v' ↔ ⟪x - carlemanPoint β v v', v - v'⟫_ℝ = 0 := by
  rw [carlemanPlane_def]; rfl

/-- Two-dimensional Lebesgue measure on the affine plane `P + (span {u})ᗮ` in `ℝ³`. -/
def planeMeasure (P u : EuclideanSpace ℝ (Fin 3)) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume : Measure (Submodule.span ℝ {u})ᗮ).map (fun y ↦ P + y.1)

/-- Definitional unfolding lemma for `planeMeasure`. -/
theorem planeMeasure_def (P u : EuclideanSpace ℝ (Fin 3)) :
    planeMeasure P u = (volume : Measure (Submodule.span ℝ {u})ᗮ).map (fun y ↦ P + y.1) := rfl

private lemma isClosed_orthogonal_span (u : R3) :
    IsClosed ((Submodule.span ℝ {u})ᗮ : Set R3) := by
  rw [show ((Submodule.span ℝ {u})ᗮ : Set R3) = {x : R3 | ⟪u, x⟫_ℝ = 0} by
    ext x; exact mem_orthogonal_span_singleton_iff']
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

private lemma measurableEmbedding_add_orthogonal (P u : R3) :
    MeasurableEmbedding (fun y : (Submodule.span ℝ {u})ᗮ ↦ P + y.1) :=
  ((Homeomorph.addLeft P).isClosedEmbedding.comp
    (isClosed_orthogonal_span u).isClosedEmbedding_subtypeVal).measurableEmbedding

/-- Lebesgue integration against `planeMeasure P u` reduces to integration over `(span {u})ᗮ`. -/
theorem lintegral_planeMeasure (P u : EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    (∫⁻ x, F x ∂planeMeasure P u) = ∫⁻ y : (Submodule.span ℝ {u})ᗮ, F (P + y.1) := by
  rw [planeMeasure_def, (measurableEmbedding_add_orthogonal P u).lintegral_map]

/-- Bochner integration against `planeMeasure P u` reduces to integration over `(span {u})ᗮ`. -/
theorem integral_planeMeasure (P u : EuclideanSpace ℝ (Fin 3))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 3) → E) :
    (∫ x, f x ∂planeMeasure P u) = ∫ y : (Submodule.span ℝ {u})ᗮ, f (P + y.1) := by
  rw [planeMeasure_def, (measurableEmbedding_add_orthogonal P u).integral_map]

/-- Shifting the anchor point `P` by a vector `z ∈ (span {u})ᗮ` preserves `planeMeasure P u`. -/
theorem planeMeasure_add_mem_orthogonal {P u z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (Submodule.span ℝ {u})ᗮ) :
    planeMeasure (P + z) u = planeMeasure P u := by
  let z' : (Submodule.span ℝ {u})ᗮ := ⟨z, hz⟩
  have hmeas : Measurable (fun y : (Submodule.span ℝ {u})ᗮ ↦ P + y.1) :=
    (continuous_const.add continuous_subtype_val).measurable
  rw [planeMeasure_def, planeMeasure_def,
    show (fun y : (Submodule.span ℝ {u})ᗮ ↦ (P + z) + y.1) =
        (fun y : (Submodule.span ℝ {u})ᗮ ↦ P + y.1) ∘ (z' + ·) from
      funext fun y ↦ by simp [z', add_assoc],
    ← Measure.map_map hmeas (continuous_const_add z').measurable,
    (measurePreserving_add_left (volume : Measure (Submodule.span ℝ {u})ᗮ) z').map_eq]

private lemma measurePreserving_planeFubini (P : R3) {u : R3} (hu : u ≠ 0) :
    MeasurePreserving
        (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ P + p.1 • (‖u‖⁻¹ • u) + p.2.1) volume volume ∧
      MeasurableEmbedding
        (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ P + p.1 • (‖u‖⁻¹ • u) + p.2.1) := by
  let û : R3 := ‖u‖⁻¹ • u
  have hû1 : ‖û‖ = 1 := norm_smul_inv_norm hu
  let eK : (Submodule.span ℝ {u})ᗮ ≃ₗᵢ[ℝ] (Submodule.span ℝ {û})ᗮ :=
    { toFun := fun y ↦ ⟨y.1, mem_orthogonal_span_singleton_iff'.mpr <| by
        rw [show û = ‖u‖⁻¹ • u from rfl, inner_smul_left, RCLike.conj_to_real,
          mem_orthogonal_span_singleton_iff'.mp y.2, mul_zero]⟩
      invFun := fun y ↦ ⟨y.1, mem_orthogonal_span_singleton_iff'.mpr <| by
        have h := mem_orthogonal_span_singleton_iff'.mp y.2
        dsimp only [û] at h
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at h
        exact h.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  have hfn :
      (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ P + p.1 • (‖u‖⁻¹ • u) + p.2.1) =
        (fun x : R3 ↦ P + x) ∘ (fun q : ℝ × (Submodule.span ℝ {û})ᗮ ↦ q.1 • û + q.2.1) ∘
          Prod.map id eK := funext fun ⟨s, y⟩ ↦ by
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, eK, û]; rw [add_assoc]; rfl
  rw [hfn]
  refine ⟨((measurePreserving_add_left volume P).comp (measurePreserving_orthoSplit' hû1)).comp
      ((MeasurePreserving.id volume).prod eK.measurePreserving),
    (((Homeomorph.addLeft P).toMeasurableEquiv.measurableEmbedding).comp
      (measurableEmbedding_orthoSplit' hû1)).comp
      (((Homeomorph.refl ℝ).prodCongr eK.toHomeomorph).toMeasurableEquiv.measurableEmbedding)⟩

/-- Orthogonal Fubini decomposition of Lebesgue measure on `ℝ³` into `planeMeasure` slices
along any nonzero normal `u ∈ ℝ³`. -/
theorem lintegral_eq_lintegral_planeMeasure {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂volume =
      ∫⁻ s : ℝ, ∫⁻ x, F x ∂planeMeasure (P + s • (‖u‖⁻¹ • u)) u := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_planeFubini P hu
  rw [← hmp.lintegral_comp_emb hemb F, Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ F (P + p.1 • (‖u‖⁻¹ • u) + p.2.1))
      (hF.comp hmp.measurable).aemeasurable]
  exact lintegral_congr fun s ↦ (lintegral_planeMeasure (P + s • (‖u‖⁻¹ • u)) u F).symm

/-- Orthogonal Fubini decomposition of Bochner integrals on `ℝ³` into `planeMeasure` slices
along any nonzero normal `u ∈ ℝ³`. -/
theorem integral_eq_integral_planeMeasure {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Integrable f volume) :
    ∫ x, f x ∂volume =
      ∫ s : ℝ, ∫ x, f x ∂planeMeasure (P + s • (‖u‖⁻¹ • u)) u := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_planeFubini P hu
  rw [← hmp.integral_comp hemb f, Measure.volume_eq_prod,
    integral_prod (fun p : ℝ × (Submodule.span ℝ {u})ᗮ ↦ f (P + p.1 • (‖u‖⁻¹ • u) + p.2.1))
      ((hmp.integrable_comp_emb hemb).mpr hf)]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only; rw [integral_planeMeasure])

/-- If `N ⊆ ℝ³` is Lebesgue-null and `u ≠ 0`, then almost every parallel affine plane slice
`planeMeasure (P + s • (‖u‖⁻¹ • u)) u` assigns measure zero to `N`. -/
theorem ae_planeMeasure_eq_zero_of_volume_eq_zero {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : volume N = 0) :
    ∀ᵐ s : ℝ ∂volume, planeMeasure (P + s • (‖u‖⁻¹ • u)) u N = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hN
  have hF : Measurable (M.indicator (1 : R3 → ℝ≥0∞)) := measurable_const.indicator hM_meas
  have hzero : ∫⁻ s : ℝ, planeMeasure (P + s • (‖u‖⁻¹ • u)) u M = 0 := by
    have h := lintegral_eq_lintegral_planeMeasure (P := P) hu hF
    simp_rw [lintegral_indicator_one hM_meas] at h; rw [← h, hM_null]
  have hae : ∀ᵐ s : ℝ ∂volume, planeMeasure (P + s • (‖u‖⁻¹ • u)) u M = 0 :=
    (lintegral_eq_zero_iff' (by
      obtain ⟨hmp, _⟩ := measurePreserving_planeFubini P hu
      rw [show (fun s : ℝ ↦ planeMeasure (P + s • (‖u‖⁻¹ • u)) u M) =
          fun s ↦ ∫⁻ y : (Submodule.span ℝ {u})ᗮ,
            M.indicator (1 : R3 → ℝ≥0∞) (P + s • (‖u‖⁻¹ • u) + y.1) from funext fun s ↦ by
        rw [← lintegral_indicator_one hM_meas, lintegral_planeMeasure]]
      exact (hF.comp hmp.measurable).lintegral_prod_right'.aemeasurable)).mp hzero
  filter_upwards [hae] with s hs; exact measure_mono_null hNM hs

/-! ### 2. Plane Distance, Gaussian Approximation, and 2D Japanese-Bracket Bound -/

/-- Euclidean distance from `x ∈ ℝ³` to the affine plane `{y ∈ ℝ³ | ⟪y - P, u⟫ = 0}`. -/
def planeDist (P u x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Metric.infDist x {y | ⟪y - P, u⟫_ℝ = 0}

/-- Definitional unfolding lemma for `planeDist`. -/
theorem planeDist_def (P u x : EuclideanSpace ℝ (Fin 3)) :
    planeDist P u x = Metric.infDist x {y | ⟪y - P, u⟫_ℝ = 0} := rfl

/-- Nonnegativity of `planeDist`. -/
theorem planeDist_nonneg (P u x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ planeDist P u x :=
  Metric.infDist_nonneg

/-- Continuity of `x ↦ planeDist P u x`. -/
@[fun_prop]
theorem continuous_planeDist (P u : EuclideanSpace ℝ (Fin 3)) : Continuous (planeDist P u) := by
  change Continuous fun x ↦ Metric.infDist x {y | ⟪y - P, u⟫_ℝ = 0}
  exact Metric.continuous_infDist_pt _

/-- Exact signed-projection formula for the distance to a plane with nonzero normal `u`:
`planeDist P u x = |⟪x - P, ‖u‖⁻¹ • u⟫|`. -/
theorem planeDist_eq_abs_inner {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    planeDist P u x = |⟪x - P, ‖u‖⁻¹ • u⟫_ℝ| := by
  let û := ‖u‖⁻¹ • u
  have hû1 : ‖û‖ = 1 := norm_smul_inv_norm hu
  let y₀ : R3 := x - ⟪x - P, û⟫_ℝ • û
  have hy₀ : y₀ ∈ {y : R3 | ⟪y - P, u⟫_ℝ = 0} := by
    change ⟪y₀ - P, u⟫_ℝ = 0
    have hy₀_û : ⟪y₀ - P, û⟫_ℝ = 0 := by
      rw [show y₀ - P = (x - P) - ⟪x - P, û⟫_ℝ • û by dsimp [y₀]; abel, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hû1, one_pow, mul_one,
        sub_self]
    rw [show u = ‖u‖ • û by simp [û, smul_smul, hu], inner_smul_right, hy₀_û, mul_zero]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun y hy ↦ ?_)
  · calc planeDist P u x ≤ dist x y₀ := Metric.infDist_le_dist_of_mem hy₀
      _ = |⟪x - P, û⟫_ℝ| := by
        rw [dist_eq_norm, show x - y₀ = ⟪x - P, û⟫_ℝ • û by dsimp [y₀]; abel,
          norm_smul, hû1, mul_one, Real.norm_eq_abs]
  · have hy_û : ⟪y - P, û⟫_ℝ = 0 := by
      change ⟪y - P, u⟫_ℝ = 0 at hy
      rw [show û = ‖u‖⁻¹ • u from rfl, inner_smul_right, hy, mul_zero]
    rw [show x - P = (x - y) + (y - P) by abel, inner_add_left, hy_û, add_zero]
    exact (abs_real_inner_le_norm (x - y) û).trans_eq (by rw [hû1, mul_one, dist_eq_norm])

/-- Gaussian approximation `D_j(v₁) = √(j / π) exp(-(√j · d(v₁, P + uᗮ))²)` to the surface delta
measure on the affine plane `{y | ⟪y - P, u⟫ = 0}`. -/
def planeGaussianApprox (j : ℝ) (P u v₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (j / Real.pi) * Real.exp (-(Real.sqrt j * planeDist P u v₁) ^ 2)

/-- Definitional unfolding lemma for `planeGaussianApprox`. -/
theorem planeGaussianApprox_def (j : ℝ) (P u v₁ : EuclideanSpace ℝ (Fin 3)) :
    planeGaussianApprox j P u v₁ =
      Real.sqrt (j / Real.pi) * Real.exp (-(Real.sqrt j * planeDist P u v₁) ^ 2) := rfl

private lemma integral_gaussian_normed {j : ℝ} (hj : 0 < j) :
    ∫ s : ℝ, Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian j, ← Real.sqrt_mul (div_nonneg hj.le Real.pi_pos.le),
    show (j / Real.pi) * (Real.pi / j) = 1 by field_simp [hj.ne', Real.pi_pos.ne'], Real.sqrt_one]

/-- One-dimensional Gaussian delta approximation limit: for any measurable bounded `φ : ℝ → ℝ`
continuous at `0`, `∫ s, √(j / π) exp(-j s²) φ(s) ds → φ(0)` as `j → ∞` along `ℝ`. -/
theorem tendsto_integral_mul_gaussian_atTop {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ s, |φ s| ≤ M) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun j : ℝ ↦ ∫ s : ℝ, Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2) * φ s)
      atTop (𝓝 (φ 0)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  let c : ℝ := δ ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  let Ctail : ℝ := 2 * M * Real.sqrt (2 * Real.pi) / Real.sqrt Real.pi
  have h_tend_exp : Tendsto (fun j : ℝ ↦ Ctail * (j * Real.exp (-c * j))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℝ ↦ (c * j) ^ 1 * Real.exp (-(c * j))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc_pos)
    have h3 : Tendsto (fun j : ℝ ↦ (Ctail / c) * ((c * j) ^ 1 * Real.exp (-(c * j))))
        atTop (𝓝 0) := by simpa using h2.const_mul (Ctail / c)
    refine h3.congr' (eventually_atTop.mpr ⟨1, fun j _ ↦ ?_⟩)
    rw [pow_one]; field_simp [hc_pos.ne']
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp h_tend_exp (ε / 2) (half_pos hε)
  refine ⟨max 1 J₀, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (le_max_left 1 J₀).trans hj
  have hj_pos : 0 < j := by linarith
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (j / Real.pi) * Real.exp (-j * s ^ 2)
  have hg_nn (s : ℝ) : 0 ≤ g s := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hg_int : Integrable g volume := (integrable_exp_neg_mul_sq hj_pos).const_mul _
  have hg_norm : ∫ s : ℝ, g s = 1 := integral_gaussian_normed hj_pos
  have hgφ_int : Integrable (fun s : ℝ ↦ g s * φ s) volume :=
    (hg_int.const_mul M).mono' (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).measurable).mul hφ_meas).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn s), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hφ_bdd s) (hg_nn s))
  have hg_sub_int : Integrable (fun s : ℝ ↦ g s * (φ s - φ 0)) volume := by
    rw [show (fun s : ℝ ↦ g s * (φ s - φ 0)) = fun s ↦ g s * φ s - g s * φ 0 by ext s; ring]
    exact hgφ_int.sub (hg_int.mul_const (φ 0))
  have hg_abs_int : Integrable (fun s : ℝ ↦ g s * |φ s - φ 0|) volume :=
    hg_sub_int.abs.congr (ae_of_all _ fun s ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hg_nn s)])
  have hdiff_abs : |(∫ s : ℝ, g s * φ s) - φ 0| ≤
      (∫ s in Metric.ball (0 : ℝ) δ, g s * |φ s - φ 0|) +
        (∫ s in (Metric.ball (0 : ℝ) δ)ᶜ, g s * |φ s - φ 0|) := by
    rw [show (∫ s : ℝ, g s * φ s) - φ 0 = ∫ s : ℝ, g s * (φ s - φ 0) by
      rw [show (fun s : ℝ ↦ g s * (φ s - φ 0)) = fun s ↦ g s * φ s - g s * φ 0 by ext s; ring,
        integral_sub hgφ_int (hg_int.mul_const (φ 0)), integral_mul_const, hg_norm, one_mul]]
    calc |∫ s : ℝ, g s * (φ s - φ 0)|
        ≤ ∫ s : ℝ, g s * |φ s - φ 0| := abs_integral_le_integral_abs.trans_eq
          (integral_congr_ae (ae_of_all _ fun s ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hg_nn s)]))
      _ = _ := by
        rw [← setIntegral_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) δ),
          setIntegral_union disjoint_compl_right measurableSet_ball.compl
            hg_abs_int.integrableOn hg_abs_int.integrableOn]
  have hball_le : (∫ s in Metric.ball (0 : ℝ) δ, g s * |φ s - φ 0|) ≤ ε / 2 := by
    have hmono := setIntegral_mono_on hg_abs_int.integrableOn
      (hg_int.const_mul (ε / 2)).integrableOn measurableSet_ball fun s hs ↦ by
        rw [mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ hs).le) (hg_nn s)
    rw [integral_const_mul] at hmono
    have hle1 : (∫ s in Metric.ball (0 : ℝ) δ, g s) ≤ 1 :=
      hg_norm ▸ setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
    nlinarith [half_pos hε]
  have hhalf_int : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hcompl_le : (∫ s in (Metric.ball (0 : ℝ) δ)ᶜ, g s * |φ s - φ 0|) < ε / 2 := by
    have hsqrtj : Real.sqrt (j / Real.pi) ≤ j / Real.sqrt Real.pi := by
      rw [Real.sqrt_div hj_pos.le]
      exact div_le_div_of_nonneg_right
        ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hj_pos.le))
        (Real.sqrt_nonneg _)
    have hdom : ∀ s ∈ (Metric.ball (0 : ℝ) δ)ᶜ, g s * |φ s - φ 0| ≤
        (2 * M * Real.sqrt (j / Real.pi) * Real.exp (-c * j)) *
          Real.exp (-(1 / 2 : ℝ) * s ^ 2) := fun s hs ↦ by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at hs
      have hexp_split : Real.exp (-j * s ^ 2) ≤
          Real.exp (-c * j) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hs2 : δ ^ 2 ≤ s ^ 2 := by nlinarith [sq_abs s]
        have hj2 : (1 / 2 : ℝ) ≤ j / 2 := by linarith
        dsimp only [c]; nlinarith [sq_nonneg s]
      calc g s * |φ s - φ 0|
          ≤ (Real.sqrt (j / Real.pi) * (Real.exp (-c * j) * Real.exp (-(1 / 2 : ℝ) * s ^ 2))) *
              (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (Real.sqrt_nonneg _))
              ((abs_sub (φ s) (φ 0)).trans (by linarith [hφ_bdd s, hφ_bdd 0]))
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hint_le : (∫ s in (Metric.ball (0 : ℝ) δ)ᶜ, g s * |φ s - φ 0|) ≤
        (2 * M * Real.sqrt (j / Real.pi) * Real.exp (-c * j)) *
          ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      refine (setIntegral_mono_on hg_abs_int.integrableOn
        (hhalf_int.const_mul _).integrableOn measurableSet_ball.compl hdom).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hhalf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
        (by positivity)
    have hC_bound :
        (2 * M * Real.sqrt (j / Real.pi) * Real.exp (-c * j)) *
            ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) ≤ Ctail * (j * Real.exp (-c * j)) := by
      rw [show (∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2)) = Real.sqrt (2 * Real.pi) by
        rw [integral_gaussian (1 / 2)]; congr 1; ring]
      calc (2 * M * Real.sqrt (j / Real.pi) * Real.exp (-c * j)) * Real.sqrt (2 * Real.pi)
          ≤ (2 * M * (j / Real.sqrt Real.pi) * Real.exp (-c * j)) * Real.sqrt (2 * Real.pi) := by
            gcongr
        _ = Ctail * (j * Real.exp (-c * j)) := by dsimp only [Ctail]; ring
    have hJ_lt : Ctail * (j * Real.exp (-c * j)) < ε / 2 := by
      have hdist := hJ₀ j ((le_max_right 1 J₀).trans hj)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact (hint_le.trans hC_bound).trans_lt hJ_lt
  rw [Real.dist_eq]; linarith

/-- Natural-number index version of `tendsto_integral_mul_gaussian_atTop`:
`∫ s, √(j / π) exp(-j s²) φ(s) ds → φ(0)` as `j → ∞` in `ℕ`. -/
theorem tendsto_integral_mul_gaussian_nat_atTop {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ s, |φ s| ≤ M) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun j : ℕ ↦
        ∫ s : ℝ, Real.sqrt ((j : ℝ) / Real.pi) * Real.exp (-(j : ℝ) * s ^ 2) * φ s)
      atTop (𝓝 (φ 0)) :=
  (tendsto_integral_mul_gaussian_atTop hφ_meas hφ_bdd hφ_cont).comp tendsto_natCast_atTop_atTop

private lemma rpow_neg_add_orthogonal_le (P u : R3) {s : ℝ} (hs : 2 < s) :
    let K := (Submodule.span ℝ {u})ᗮ
    let p₀ : K := ⟨K.starProjection P, Submodule.starProjection_apply_mem K P⟩
    ∀ y : K, (1 + ‖P + y.1‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖p₀ + y‖ ^ 2) ^ (-s / 2) := by
  intro K p₀ y
  let p₁ : R3 := P - p₀.1
  have horth : ⟪p₁, (p₀ + y).1⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (K.sub_starProjection_mem_orthogonal P _ (p₀ + y).2)
  have hsplit : P + y.1 = p₁ + (p₀ + y).1 := by simp only [p₁, p₀, Submodule.coe_add]; abel
  have hnorm_sq : ‖p₀ + y‖ ^ 2 ≤ ‖P + y.1‖ ^ 2 := by
    calc ‖p₀ + y‖ ^ 2 = ‖(p₀ + y).1‖ ^ 2 := rfl
      _ ≤ ‖p₁‖ ^ 2 + ‖(p₀ + y).1‖ ^ 2 := by linarith [sq_nonneg ‖p₁‖]
      _ = ‖p₁ + (p₀ + y).1‖ ^ 2 := by rw [norm_add_sq_real, horth]; ring
      _ = ‖P + y.1‖ ^ 2 := by rw [← hsplit]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Integrability of the Japanese-bracket weight `x ↦ (1 + ‖x‖²) ^ (-s / 2)` on any affine
plane `planeMeasure P u` (`u ≠ 0`, `s > 2`). -/
theorem integrable_rpow_neg_planeMeasure {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) {s : ℝ}
    (hs : 2 < s) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) (planeMeasure P u) := by
  let K := (Submodule.span ℝ {u})ᗮ
  let p₀ : K := ⟨K.starProjection P, Submodule.starProjection_apply_mem K P⟩
  have hint_K : Integrable (fun y : K ↦ (1 + ‖p₀ + y‖ ^ 2) ^ (-s / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) (r := s)
      (by rw [finrank_orthogonal_span_singleton' hu]; exact hs)).comp_add_left p₀
  rw [planeMeasure_def, (measurableEmbedding_add_orthogonal P u).integrable_map_iff]
  exact hint_K.mono'
    (((continuous_const.add ((continuous_const.add continuous_subtype_val).norm.pow 2)).rpow_const
      fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖P + y.1‖ ^ 2).ne').aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact rpow_neg_add_orthogonal_le P u hs y)

/-- Uniform 2D plane Japanese-bracket integral bound: for `u ≠ 0`, `s > 2`, and any `P ∈ ℝ³`,
`∫ (1 + ‖x‖²) ^ (-s / 2) d(planeMeasure P u)(x) ≤ 2π / (s - 2)`. -/
theorem integral_rpow_neg_planeMeasure_le {P u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) {s : ℝ}
    (hs : 2 < s) :
    (∫ x, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂planeMeasure P u) ≤ 2 * Real.pi / (s - 2) := by
  let K := (Submodule.span ℝ {u})ᗮ
  have hdimK : Module.finrank ℝ K = 2 := finrank_orthogonal_span_singleton' hu
  let p₀ : K := ⟨K.starProjection P, Submodule.starProjection_apply_mem K P⟩
  have hint_K0 : Integrable (fun z : K ↦ (1 + ‖z‖ ^ 2) ^ (-s / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (μ := volume) (r := s) (by rw [hdimK]; exact hs)
  have hint_P : Integrable (fun y : K ↦ (1 + ‖P + y.1‖ ^ 2) ^ (-s / 2)) volume := by
    have h := integrable_rpow_neg_planeMeasure (P := P) hu hs
    rwa [planeMeasure_def, (measurableEmbedding_add_orthogonal P u).integrable_map_iff] at h
  have hle_K : (∫ x, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂planeMeasure P u) ≤
      ∫ z : K, (1 + ‖z‖ ^ 2) ^ (-s / 2) := by
    rw [integral_planeMeasure, ← integral_add_left_eq_self (fun z : K ↦ (1 + ‖z‖ ^ 2) ^ (-s / 2))
      p₀]
    exact integral_mono hint_P (hint_K0.comp_add_left p₀) (rpow_neg_add_orthogonal_le P u hs)
  refine hle_K.trans_eq ?_
  rw [TauCeti.integral_rpow_neg_one_add_norm_sq (V := K) (by rw [hdimK]; exact hs), hdimK]
  have hpos : 0 < (s - 2) / 2 := by linarith
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, div_self two_ne_zero, Real.rpow_one,
    show s / 2 = (s - 2) / 2 + 1 by ring, Real.Gamma_add_one hpos.ne']
  field_simp [(Real.Gamma_pos_of_pos hpos).ne']

/-! ### 3. 3D Riesz Potential `‖v - v₁‖⁻¹` Estimates -/

/-- Integrability and exact evaluation of the 3D Riesz kernel `‖v - v₁‖⁻¹` on any ball
`Metric.ball v R` (`0 ≤ R`): `∫_{B(v, R)} ‖v - v₁‖⁻¹ dv₁ = 2π R²`. -/
theorem integrableOn_and_setIntegral_ball_inv_norm_sub (v : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 ≤ R) :
    IntegrableOn (fun v₁ ↦ ‖v - v₁‖⁻¹) (Metric.ball v R) volume ∧
      (∫ v₁ in Metric.ball v R, ‖v - v₁‖⁻¹) = 2 * Real.pi * R ^ 2 := by
  have hint := TauCeti.integrableOn_norm_sub_rpow_ball (E := R3) (mu := volume) (s := -1)
    (by rw [finrank_euclideanSpace_fin]; norm_num) v (R := R)
  have heval := TauCeti.integral_norm_sub_rpow_ball (E := R3) (mu := volume) (s := -1)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hR v
  simp_rw [Real.rpow_neg_one] at hint heval
  refine ⟨hint, ?_⟩
  rw [heval, finrank_euclideanSpace_fin,
    show (volume : Measure R3).real (Metric.ball 0 1) = 4 * Real.pi / 3 by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]; ring]
  norm_num [show (3 : ℝ) + -1 = 2 by norm_num, Real.rpow_two]; ring

private lemma integrable_of_mul_one_add_norm_sq {g : R3 → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x * (1 + ‖x‖ ^ 2)) volume) :
    Integrable g volume :=
  hg_int.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    exact le_mul_of_one_le_right (hg_nonneg x) (by linarith [sq_nonneg ‖x‖]))

private lemma nonneg_essSup_of_ae_le {g : R3 → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hg_le : ∀ᵐ x ∂volume, g x ≤ M) : 0 ≤ M := by
  obtain ⟨x, hx⟩ := hg_le.exists; exact (hg_nonneg x).trans hx

/-- Integrability of `v₁ ↦ g(v₁) ‖v - v₁‖⁻¹` over `ℝ³` for nonnegative `g ∈ L¹₂ ∩ L^∞`. -/
theorem integrable_mul_inv_norm_sub {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable (fun x ↦ g x * (1 + ‖x‖ ^ 2)) volume)
    {M : ℝ} (hg_le : ∀ᵐ x ∂volume, g x ≤ M) (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v₁ ↦ g v₁ * ‖v - v₁‖⁻¹) volume := by
  have hg1 := integrable_of_mul_one_add_norm_sq hg_meas hg_nonneg hg_int
  have hm : AEStronglyMeasurable (fun v₁ : R3 ↦ g v₁ * ‖v - v₁‖⁻¹) volume :=
    (hg_meas.mul (continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable
  have h_in : IntegrableOn (fun v₁ ↦ g v₁ * ‖v - v₁‖⁻¹) (Metric.ball v 1) volume := by
    refine (((integrableOn_and_setIntegral_ball_inv_norm_sub v zero_le_one).1).const_mul M).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_of_ae hg_le] with v₁ hv₁
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg v₁) (inv_nonneg.mpr (norm_nonneg (v - v₁))))]
    exact mul_le_mul_of_nonneg_right hv₁ (inv_nonneg.mpr (norm_nonneg (v - v₁)))
  have h_out : IntegrableOn (fun v₁ ↦ g v₁ * ‖v - v₁‖⁻¹) (Metric.ball v 1)ᶜ volume := by
    refine hg1.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with v₁ hv₁
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hv₁
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg v₁) (inv_nonneg.mpr (norm_nonneg (v - v₁))))]
    exact mul_le_of_le_one_right (hg_nonneg v₁) (inv_le_one_of_one_le₀ hv₁)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball v 1)]
  exact h_in.union h_out

/-- Velocity-uniform Riesz potential bound:
`∫ g(v₁) ‖v - v₁‖⁻¹ dv₁ ≤ (∫ g) + 2π M` for every `v ∈ ℝ³`. -/
theorem integral_mul_inv_norm_sub_le_const {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x * (1 + ‖x‖ ^ 2)) volume)
    {M : ℝ} (hg_le : ∀ᵐ x ∂volume, g x ≤ M) (v : EuclideanSpace ℝ (Fin 3)) :
    (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤ (∫ v₁, g v₁) + 2 * Real.pi * M := by
  have hg1 := integrable_of_mul_one_add_norm_sq hg_meas hg_nonneg hg_int
  have htot := integrable_mul_inv_norm_sub hg_meas hg_nonneg hg_int hg_le v
  have ⟨hball_int, hball_eval⟩ := integrableOn_and_setIntegral_ball_inv_norm_sub v zero_le_one
  rw [← setIntegral_univ, ← Set.union_compl_self (Metric.ball v 1),
    setIntegral_union disjoint_compl_right measurableSet_ball.compl
      htot.integrableOn htot.integrableOn, add_comm]
  have h_in_le : (∫ v₁ in Metric.ball v 1, g v₁ * ‖v - v₁‖⁻¹) ≤ 2 * Real.pi * M := by
    refine (setIntegral_mono_ae_restrict htot.integrableOn (hball_int.const_mul M) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae hg_le] with v₁ hv₁
      exact mul_le_mul_of_nonneg_right hv₁ (inv_nonneg.mpr (norm_nonneg _))
    · rw [integral_const_mul, hball_eval]; ring
  have h_out_le : (∫ v₁ in (Metric.ball v 1)ᶜ, g v₁ * ‖v - v₁‖⁻¹) ≤ ∫ v₁, g v₁ := by
    refine (setIntegral_mono_on htot.integrableOn hg1.integrableOn measurableSet_ball.compl
      fun v₁ hv₁ ↦ ?_).trans (setIntegral_le_integral hg1 (ae_of_all _ hg_nonneg))
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hv₁
    exact mul_le_of_le_one_right (hg_nonneg v₁) (inv_le_one_of_one_le₀ hv₁)
  exact add_le_add h_out_le h_in_le

/-- Far-field Riesz potential decay bound away from the origin (`v ≠ 0`):
`∫ g(v₁) ‖v - v₁‖⁻¹ dv₁ ≤ (2 ∫ g + (π/2) M + 8 ∫ g(v₁) (1 + ‖v₁‖²)) ‖v‖⁻¹`. -/
theorem integral_mul_inv_norm_sub_le_inv_norm {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x * (1 + ‖x‖ ^ 2)) volume)
    {M : ℝ} (hg_le : ∀ᵐ x ∂volume, g x ≤ M) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤
      (2 * (∫ v₁, g v₁) + (Real.pi / 2) * M + 8 * (∫ v₁, g v₁ * (1 + ‖v₁‖ ^ 2))) * ‖v‖⁻¹ := by
  have hg1 := integrable_of_mul_one_add_norm_sq hg_meas hg_nonneg hg_int
  have htot := integrable_mul_inv_norm_sub hg_meas hg_nonneg hg_int hg_le v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := (1 / 2) * ‖v‖ ^ (-(1 / 2 : ℝ))
  have hR_pos : 0 < R := by positivity
  let O₁ : Set R3 := {v₁ | ‖v₁‖ < ‖v‖ / 2}
  let O₂ : Set R3 := {v₁ | ‖v‖ / 2 ≤ ‖v₁‖} ∩ Metric.ball v R
  let O₃ : Set R3 := {v₁ | ‖v‖ / 2 ≤ ‖v₁‖} ∩ (Metric.ball v R)ᶜ
  have hO₁_meas : MeasurableSet O₁ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hhalf_meas : MeasurableSet {v₁ : R3 | ‖v‖ / 2 ≤ ‖v₁‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hdisj12 : Disjoint O₁ O₂ :=
    Set.disjoint_left.mpr fun v₁ h1 h2 ↦ not_le_of_gt (show ‖v₁‖ < ‖v‖ / 2 from h1) h2.1
  have hdisj123 : Disjoint (O₁ ∪ O₂) O₃ := Set.disjoint_left.mpr fun v₁ h12 h3 ↦
    h12.elim (fun h1 ↦ not_le_of_gt (show ‖v₁‖ < ‖v‖ / 2 from h1) h3.1) (fun h2 ↦ h3.2 h2.2)
  have hunion : (O₁ ∪ O₂) ∪ O₃ = Set.univ := by
    ext v₁; simp only [Set.mem_union, Set.mem_univ, iff_true, O₁, O₂, O₃, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases h1 : ‖v₁‖ < ‖v‖ / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : v₁ ∈ Metric.ball v R <;> [exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩);
        exact Or.inr ⟨not_lt.mp h1, h2⟩]
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj123 (hhalf_meas.inter measurableSet_ball.compl)
      htot.integrableOn htot.integrableOn,
    setIntegral_union hdisj12 (hhalf_meas.inter measurableSet_ball)
      htot.integrableOn htot.integrableOn]
  have hI₁ : (∫ v₁ in O₁, g v₁ * ‖v - v₁‖⁻¹) ≤ 2 * (∫ v₁, g v₁) * ‖v‖⁻¹ := by
    have hm := setIntegral_mono_on htot.integrableOn (hg1.const_mul (2 * ‖v‖⁻¹)).integrableOn
      hO₁_meas fun v₁ hv₁ ↦ by
        have htri : ‖v‖ ≤ ‖v - v₁‖ + ‖v₁‖ := by
          simpa [sub_add_cancel] using norm_add_le (v - v₁) v₁
        have hinv : ‖v - v₁‖⁻¹ ≤ 2 * ‖v‖⁻¹ := by
          rw [show 2 * ‖v‖⁻¹ = (‖v‖ / 2)⁻¹ by field_simp [hv_pos.ne']]
          exact inv_anti₀ (by linarith) (by linarith [show ‖v₁‖ < ‖v‖ / 2 from hv₁])
        rw [mul_comm (2 * ‖v‖⁻¹)]; exact mul_le_mul_of_nonneg_left hinv (hg_nonneg v₁)
    rw [integral_const_mul] at hm
    have hle := setIntegral_le_integral (s := O₁) hg1 (ae_of_all _ hg_nonneg)
    nlinarith [inv_nonneg.mpr hv_pos.le]
  have hI₂ : (∫ v₁ in O₂, g v₁ * ‖v - v₁‖⁻¹) ≤ (Real.pi / 2) * M * ‖v‖⁻¹ := by
    have ⟨hball_int, hball_eval⟩ := integrableOn_and_setIntegral_ball_inv_norm_sub v hR_pos.le
    have hm1 : (∫ v₁ in O₂, g v₁ * ‖v - v₁‖⁻¹) ≤ ∫ v₁ in O₂, M * ‖v - v₁‖⁻¹ := by
      refine setIntegral_mono_ae_restrict htot.integrableOn
        ((hball_int.mono_set Set.inter_subset_right).const_mul M) ?_
      filter_upwards [ae_restrict_of_ae hg_le] with v₁ hv₁
      exact mul_le_mul_of_nonneg_right hv₁ (inv_nonneg.mpr (norm_nonneg _))
    have hle := hm1.trans (setIntegral_mono_set (hball_int.const_mul M)
      (ae_of_all _ fun _ ↦ mul_nonneg (nonneg_essSup_of_ae_le hg_nonneg hg_le)
        (inv_nonneg.mpr (norm_nonneg _))) Set.inter_subset_right.eventuallySubset)
    refine hle.trans_eq ?_; rw [integral_const_mul, hball_eval]
    rw [show R ^ 2 = (1 / 4 : ℝ) * ‖v‖⁻¹ by
      dsimp only [R]; rw [mul_pow, ← Real.rpow_natCast (‖v‖ ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (norm_nonneg v)]; norm_num [Real.rpow_neg_one]]
    ring
  have hI₃ : (∫ v₁ in O₃, g v₁ * ‖v - v₁‖⁻¹) ≤
      8 * (∫ v₁, g v₁ * (1 + ‖v₁‖ ^ 2)) * ‖v‖⁻¹ := by
    have hsqrt_le : ‖v‖ * Real.sqrt ‖v‖ ≤ 4 + ‖v‖ ^ 2 := by
      rcases le_or_gt ‖v‖ 1 with hv1 | hv1
      · have hs1 := Real.sqrt_le_one.mpr hv1; nlinarith [Real.sqrt_nonneg ‖v‖, sq_nonneg ‖v‖]
      · have hs_le : Real.sqrt ‖v‖ ≤ ‖v‖ := (Real.sqrt_le_left (norm_nonneg v)).mpr (by nlinarith)
        nlinarith [Real.sqrt_nonneg ‖v‖]
    have hm := setIntegral_mono_on htot.integrableOn (hg_int.const_mul (8 * ‖v‖⁻¹)).integrableOn
      (hhalf_meas.inter measurableSet_ball.compl) fun v₁ hv₁ ↦ by
        have hv₁_ge : ‖v‖ / 2 ≤ ‖v₁‖ := hv₁.1
        have hdist_ge : R ≤ ‖v - v₁‖ := by
          have hnot := hv₁.2
          rwa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
        have hinv1 : (1 + ‖v₁‖ ^ 2)⁻¹ ≤ 4 / (4 + ‖v‖ ^ 2) := by
          rw [show 4 / (4 + ‖v‖ ^ 2) = ((4 + ‖v‖ ^ 2) / 4)⁻¹ by
            field_simp [show (4 + ‖v‖ ^ 2) ≠ 0 by positivity]]
          exact inv_anti₀ (by positivity) (by nlinarith)
        have hinv2 : ‖v - v₁‖⁻¹ ≤ 2 * Real.sqrt ‖v‖ := by
          rw [← show R⁻¹ = 2 * Real.sqrt ‖v‖ by
            dsimp only [R]; rw [mul_inv, inv_div, div_one, ← Real.rpow_neg (norm_nonneg v),
              neg_neg, ← Real.sqrt_eq_rpow]]
          exact inv_anti₀ hR_pos hdist_ge
        have hkern : (1 + ‖v₁‖ ^ 2)⁻¹ * ‖v - v₁‖⁻¹ ≤ 8 * ‖v‖⁻¹ := by
          calc (1 + ‖v₁‖ ^ 2)⁻¹ * ‖v - v₁‖⁻¹
              ≤ (4 / (4 + ‖v‖ ^ 2)) * (2 * Real.sqrt ‖v‖) :=
                mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
            _ = 8 * Real.sqrt ‖v‖ / (4 + ‖v‖ ^ 2) := by ring
            _ ≤ 8 * ‖v‖⁻¹ := by
              rw [div_le_iff₀ (by positivity),
                show 8 * ‖v‖⁻¹ * (4 + ‖v‖ ^ 2) = (8 * (4 + ‖v‖ ^ 2)) * ‖v‖⁻¹ by ring,
                ← div_eq_mul_inv, le_div_iff₀ hv_pos]; linarith
        calc g v₁ * ‖v - v₁‖⁻¹
            = (g v₁ * (1 + ‖v₁‖ ^ 2)) * ((1 + ‖v₁‖ ^ 2)⁻¹ * ‖v - v₁‖⁻¹) := by
              field_simp [show 1 + ‖v₁‖ ^ 2 ≠ 0 by positivity]
          _ ≤ (8 * ‖v‖⁻¹) * (g v₁ * (1 + ‖v₁‖ ^ 2)) := by
              rw [mul_comm (8 * ‖v‖⁻¹)]
              exact mul_le_mul_of_nonneg_left hkern (mul_nonneg (hg_nonneg v₁) (by positivity))
    rw [integral_const_mul] at hm
    have hle := setIntegral_le_integral (s := O₃) hg_int
      (ae_of_all _ fun v₁ ↦ mul_nonneg (hg_nonneg v₁) (by positivity))
    nlinarith [inv_nonneg.mpr hv_pos.le]
  linarith

/-- Combined global 3D Riesz potential decay bound for all `v ∈ ℝ³`:
`∫ g(v₁) ‖v - v₁‖⁻¹ dv₁ ≤ 2 max C₁ C₂ (1 + ‖v‖)⁻¹`. -/
theorem integral_mul_inv_norm_sub_le_inv_one_add_norm {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x * (1 + ‖x‖ ^ 2)) volume)
    {M : ℝ} (hg_le : ∀ᵐ x ∂volume, g x ≤ M) (v : EuclideanSpace ℝ (Fin 3)) :
    (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤
      2 * max ((∫ v₁, g v₁) + 2 * Real.pi * M)
        (2 * (∫ v₁, g v₁) + (Real.pi / 2) * M + 8 * (∫ v₁, g v₁ * (1 + ‖v₁‖ ^ 2))) *
        (1 + ‖v‖)⁻¹ := by
  let C₁ := (∫ v₁, g v₁) + 2 * Real.pi * M
  let C₂ := 2 * (∫ v₁, g v₁) + (Real.pi / 2) * M + 8 * (∫ v₁, g v₁ * (1 + ‖v₁‖ ^ 2))
  have hmax_nn : 0 ≤ max C₁ C₂ := le_trans (add_nonneg (integral_nonneg hg_nonneg)
    (mul_nonneg (by positivity) (nonneg_essSup_of_ae_le hg_nonneg hg_le))) (le_max_left C₁ C₂)
  rcases le_or_gt ‖v‖ 1 with hv1 | hv1
  · have h1 : (1 : ℝ) ≤ 2 * (1 + ‖v‖)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    calc (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤ C₁ :=
          integral_mul_inv_norm_sub_le_const hg_meas hg_nonneg hg_int hg_le v
      _ ≤ max C₁ C₂ * (2 * (1 + ‖v‖)⁻¹) :=
          (le_max_left C₁ C₂).trans (le_mul_of_one_le_right hmax_nn h1)
      _ = 2 * max C₁ C₂ * (1 + ‖v‖)⁻¹ := by ring
  · have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1; linarith
    have h2 : ‖v‖⁻¹ ≤ 2 * (1 + ‖v‖)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    calc (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤ C₂ * ‖v‖⁻¹ :=
          integral_mul_inv_norm_sub_le_inv_norm hg_meas hg_nonneg hg_int hg_le hv0
      _ ≤ max C₁ C₂ * (2 * (1 + ‖v‖)⁻¹) :=
          (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (inv_nonneg.mpr (norm_nonneg v))).trans
            (mul_le_mul_of_nonneg_left h2 hmax_nn)
      _ = 2 * max C₁ C₂ * (1 + ‖v‖)⁻¹ := by ring

end Papers.arxiv_2406_15077

end
