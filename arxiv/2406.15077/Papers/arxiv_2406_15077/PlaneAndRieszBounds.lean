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

public import Papers.arxiv_2406_15077.GainPlaneBounds
public import Papers.arxiv_2406_15077.LossAndRieszBounds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Carleman Null-Set Bridge, Plane Propagation, and 3D Riesz Potential Estimates

Carleman null-set bridge and Lemmas 2.10–2.12 (`arXiv:2406.15077v2`, Section 2) for mild/weak
solutions of the spatially homogeneous inelastic Boltzmann equation for hard spheres, under
standard Lean axioms:

- **Carleman null-set bridge & a.e. gain bound**: `ae_carlemanPlane_measure_eq_zero`,
  `inelasticGainOp_le_carleman_ae`.
- **Carleman affine-plane propagation (Lemma 2.10)**:
  `plane_integral_f_le_of_planeMeasure_null_of_bounds`,
  `plane_integral_f_le_of_planeMeasure_null`, `lemma_2_7_ae_slice`, `lemma_2_7_of_pointwise`,
  `lemma_2_7`.
- **3D Riesz potential bounds (Lemmas 2.11–2.12)**:
  `lemma_2_8_general`, `lemma_2_8_init_of_le`, `lemma_2_8_init`, `lemma_2_8`,
  `lemma_2_9_away_zero_of_le`, `lemma_2_9_away_zero`, `lemma_2_9_global_of_bounds`,
  `lemma_2_9_global`, `lemma_2_9`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "cPt" => carlemanPoint
local notation "pMeas" => planeMeasure
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "ofR" => ENNReal.ofReal

/-! ### 1. Carleman Null-Set Bridge and A.E. Carleman Gain Bound -/

private lemma meas_gainOp (α : ℝ) {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 := by
  simp only [inelasticGainOp_def]
  have hc1 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preVStar α x.1.2 x.2.1 x.2.2.1) :=
    by simp only [inelasticPreVelStar_def]; fun_prop
  have hc2 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preV α x.1.2 x.2.1 x.2.2.1) := by
    simp only [inelasticPreVel_def]; fun_prop
  exact measurable_const.mul ((((by fun_prop : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦
    |⟪x.1.2 - x.2.1, x.2.2.1⟫_ℝ|).measurable.mul (hf.comp hc1.measurable)).mul
    (hf.comp hc2.measurable)).stronglyMeasurable.integral_prod_right' (ν := volume.prod μS)
      |>.measurable)

private lemma meas_lossF {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ lossF (f p.1) p.2 := by
  simp only [inelasticLossFreq_def]
  exact measurable_const.mul (((by fun_prop : Continuous fun x : (ℝ × R3) × R3 ↦
    ‖x.1.2 - x.2‖).measurable.mul (hf.comp (by fun_prop : Continuous fun x : (ℝ × R3) × R3 ↦
      (x.1.1, x.2)).measurable)).stronglyMeasurable.integral_prod_right' (ν := volume)
      |>.measurable)

private lemma measurableEmbedding_add_orth (P u : R3) :
    MeasurableEmbedding (fun y : (Submodule.span ℝ {u})ᗮ ↦ P + y.1) := by
  have hcl : IsClosed ((Submodule.span ℝ {u})ᗮ : Set R3) := by
    rw [show ((Submodule.span ℝ {u})ᗮ : Set R3) = {x : R3 | ⟪u, x⟫_ℝ = 0} from
      Set.ext fun _ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact ((Homeomorph.addLeft P).isClosedEmbedding.comp
    hcl.isClosedEmbedding_subtypeVal).measurableEmbedding

private lemma measurable_carlemanPlane_of_v1 (β : ℝ) (v₁ : R3) {H : R3 → ℝ≥0∞}
    (hH : Measurable H) : Measurable fun v : R3 ↦
      if v = v₁ then (0 : ℝ≥0∞) else ∫⁻ vStar, H vStar ∂pMeas (cPt β v v₁) (v - v₁) := by
  let e₀ : R3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_arg (fun z : R3 ↦ z 0) h
  let u : R3 → R3 := fun v ↦ if v = v₁ then e₀ else v - v₁
  have hne : ∀ v, u v ≠ 0 := fun v ↦ by
    dsimp only [u]; split_ifs with hv
    · exact he₀
    · exact sub_ne_zero.mpr hv
  let uhat : R3 → R3 := fun v ↦ ‖u v‖⁻¹ • u v
  have hP_meas : Measurable (fun v : R3 ↦ cPt β v v₁) := by
    simp only [carlemanPoint_def]; exact (by fun_prop : Continuous fun v : R3 ↦ _).measurable
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_singleton v₁) measurable_const (by fun_prop)
  have huhat : Measurable uhat := hu_meas.norm.inv.smul hu_meas
  let K : R3 × R3 → ℝ≥0∞ := fun p ↦ if |⟪p.2 - cPt β p.1 v₁, uhat p.1⟫_ℝ| < 1 / 2 then
    H (p.2 - ⟪p.2 - cPt β p.1 v₁, uhat p.1⟫_ℝ • uhat p.1) else 0
  have hin : Measurable fun p : R3 × R3 ↦ ⟪p.2 - cPt β p.1 v₁, uhat p.1⟫_ℝ :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_snd.sub (hP_meas.comp measurable_fst)).prodMk (huhat.comp measurable_fst))
  have hK : Measurable K := Measurable.ite
    ((isOpen_lt continuous_abs continuous_const).measurableSet.preimage hin)
    (hH.comp (measurable_snd.sub (hin.smul (huhat.comp measurable_fst)))) measurable_const
  have h_eq : (fun v : R3 ↦ ∫⁻ x, H x ∂pMeas (cPt β v v₁) (u v)) = fun v ↦ ∫⁻ x : R3, K (v, x) :=
    funext fun v ↦ by
      have ha1 : ‖uhat v‖ = 1 := norm_smul_inv_norm (hne v)
      have hKv : Measurable fun x : R3 ↦ K (v, x) := hK.comp (measurable_const.prodMk measurable_id)
      rw [eq_comm, lintegral_eq_lintegral_planeMeasure (P := cPt β v v₁) (hne v) hKv]
      have hsl (s : ℝ) : (∫⁻ x, K (v, x) ∂pMeas (cPt β v v₁ + s • uhat v) (u v)) =
          (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator
            (fun _ ↦ ∫⁻ x, H x ∂pMeas (cPt β v v₁) (u v)) s := by
        rw [lintegral_planeMeasure, lintegral_planeMeasure]
        have hpt (y : (Submodule.span ℝ {u v})ᗮ) : K (v, cPt β v v₁ + s • uhat v + y.1) =
            if s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) then H (cPt β v v₁ + y.1) else 0 := by
          have hy0 : ⟪uhat v, y.1⟫_ℝ = 0 := by
            rw [show uhat v = ‖u v‖⁻¹ • u v from rfl, inner_smul_left, RCLike.conj_to_real,
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
          have hin_pt : ⟪cPt β v v₁ + s • uhat v + y.1 - cPt β v v₁, uhat v⟫_ℝ = s := by
            rw [show cPt β v v₁ + s • uhat v + y.1 - cPt β v v₁ = s • uhat v + y.1 by abel,
              inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              ha1, one_pow, mul_one, real_inner_comm, hy0, add_zero]
          dsimp only [K]; simp only [hin_pt, show cPt β v v₁ + s • uhat v + y.1 - s • uhat v =
            cPt β v v₁ + y.1 by abel, abs_lt, mem_Ioo]
        simp_rw [hpt, Set.indicator_apply]; split_ifs <;> [rfl; exact lintegral_zero]
      rw [lintegral_congr hsl, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
        Real.volume_Ioo, show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one]
  have hm_u : Measurable fun v : R3 ↦ ∫⁻ x, H x ∂pMeas (cPt β v v₁) (u v) :=
    h_eq ▸ hK.lintegral_prod_right'
  rw [show (fun v : R3 ↦ if v = v₁ then (0 : ℝ≥0∞) else ∫⁻ vStar, H vStar
      ∂pMeas (cPt β v v₁) (v - v₁)) = fun v ↦ if v = v₁ then (0 : ℝ≥0∞) else
        ∫⁻ x, H x ∂pMeas (cPt β v v₁) (u v) from funext fun v ↦ by
    by_cases hv : v = v₁ <;> simp [u, hv]]
  exact Measurable.ite (measurableSet_singleton v₁) measurable_const hm_u

/-- Null-set Carleman bridge: for any `α > 0` and any Lebesgue-null set `N ⊆ ℝ³`, for almost every
`v₁ ∈ ℝ³` and almost every `v ∈ ℝ³`, the Carleman affine plane through `carlemanPoint β v v₁`
orthogonal to `v - v₁` gives measure zero to `N`. -/
theorem ae_carlemanPlane_measure_eq_zero {α : ℝ} (hα : 0 < α) {N : Set R3} (hN : volume N = 0) :
    ∀ᵐ v₁ ∂volume, ∀ᵐ v ∂volume,
      planeMeasure (carlemanPoint (restitutionBeta α) v v₁) (v - v₁) N = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hN
  let F : R3 → ℝ≥0∞ := M.indicator (1 : R3 → ℝ≥0∞)
  have hF : Measurable F := measurable_const.indicator hM_meas
  have hF_ae : F =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hM_null] with x hx
    exact Set.indicator_of_notMem hx _
  have htot : (∫⁻ v₁ : R3, gainLI α F (fun _ ↦ 1) v₁) = 0 := by
    have hpull : (fun v₁ : R3 ↦ gainLI α F (fun _ ↦ 1) v₁) =
        fun v₁ ↦ gainLI α F (fun _ ↦ 1) v₁ * 1 := funext fun _ ↦ (mul_one _).symm
    rw [hpull, lintegral_inelasticGainLIntegral_mul hα hF measurable_const measurable_const]
    have hinner (v : R3) : (∫⁻ vStar : R3, ∫⁻ n : S2, ENNReal.ofReal |⟪v - vStar, n.1⟫_ℝ| *
        F vStar ∂μS) = 0 := by
      rw [lintegral_eq_zero_iff' (by
        exact ((ENNReal.measurable_ofReal.comp (by fun_prop :
          Continuous fun p : R3 × S2 ↦ |⟪v - p.1, p.2.1⟫_ℝ|).measurable).mul
          (hF.comp measurable_fst)).lintegral_prod_right'.aemeasurable)]
      filter_upwards [hF_ae] with vStar hv0
      simp [hv0]
    simp only [mul_one]; simp_rw [hinner]; simp
  have hv₁_ae : ∀ᵐ v₁ ∂volume, gainLI α F (fun _ ↦ 1) v₁ = 0 :=
    (lintegral_eq_zero_iff (measurable_inelasticGainLIntegral α hF measurable_const)).mp htot
  filter_upwards [hv₁_ae] with v₁ hv₁
  let β := restitutionBeta α
  have hβ_pos : 0 < β := by linarith [half_lt_restitutionBeta hα]
  rw [inelasticGainLIntegral_eq_carleman hα hF measurable_const v₁, mul_eq_zero] at hv₁
  have hlint0 : (∫⁻ v : R3, (1 : ℝ≥0∞) * ENNReal.ofReal ‖v₁ - v‖⁻¹ *
      ∫⁻ vStar, F vStar ∂pMeas (cPt β v v₁) (v - v₁)) = 0 :=
    hv₁.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let Φ : R3 → ℝ≥0∞ := fun v ↦ ENNReal.ofReal ‖v₁ - v‖⁻¹ *
    if v = v₁ then 0 else ∫⁻ vStar, F vStar ∂pMeas (cPt β v v₁) (v - v₁)
  have hΦ_meas : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_id).norm.measurable.inv).mul
      (measurable_carlemanPlane_of_v1 β v₁ hF)
  have hae_ne : ∀ᵐ v : R3 ∂volume, v ≠ v₁ := by
    rw [ae_iff, show {v : R3 | ¬v ≠ v₁} = {v₁} by ext; simp]; exact measure_singleton v₁
  have hΦ_zero : (∫⁻ v, Φ v) = 0 := by
    rw [← hlint0]; refine lintegral_congr_ae (hae_ne.mono fun v hv ↦ ?_)
    dsimp only [Φ]; rw [one_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  have hΦ_ae : ∀ᵐ v ∂volume, Φ v = 0 := (lintegral_eq_zero_iff hΦ_meas).mp hΦ_zero
  filter_upwards [hae_ne, hΦ_ae] with v hv hφ
  dsimp only [Φ] at hφ
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), mul_eq_zero] at hφ
  have hnorm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ‖v₁ - v‖⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hv.symm)))
  have hpm0 : (∫⁻ vStar, F vStar ∂pMeas (cPt β v v₁) (v - v₁)) = 0 := hφ.resolve_left hnorm_pos.ne'
  rw [show F = M.indicator 1 from rfl, lintegral_indicator_one hM_meas] at hpm0
  exact measure_mono_null hNM hpm0

/-- A.e. Carleman upper bound on `inelasticGainLIntegral` and `inelasticGainOp`: only requires
the affine-plane bound `∫⁻ f ≤ ofReal B` for `∀ᵐ v ∂volume`. -/
theorem inelasticGainOp_le_carleman_ae {α : ℝ} (hα : 0 < α) {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v) (v₁ : R3) {B : ℝ}
    (hB : 0 ≤ B)
    (hf_plane : ∀ᵐ v ∂volume, (∫⁻ vStar, ofR (f vStar)
      ∂pMeas (cPt (restitutionBeta α) v v₁) (v - v₁)) ≤ ofR B)
    (hg_riesz : Integrable (fun v ↦ g v * ‖v₁ - v‖⁻¹) volume) :
    gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g w)) v₁ ≤
        ofR ((1 / restitutionBeta α ^ 2) * B * ∫ v, g v * ‖v₁ - v‖⁻¹) ∧
      gainOp α f g v₁ ≤ (1 / restitutionBeta α ^ 2) * B * ∫ v, g v * ‖v₁ - v‖⁻¹ := by
  have hβ_pos : 0 < restitutionBeta α := by linarith [half_lt_restitutionBeta hα]
  have hg_nn_r : ∀ v, 0 ≤ g v * ‖v₁ - v‖⁻¹ :=
    fun v ↦ mul_nonneg (hg_nn v) (inv_nonneg.mpr (norm_nonneg _))
  have hlint : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g w)) v₁ ≤
      ofR ((1 / restitutionBeta α ^ 2) * B * ∫ v, g v * ‖v₁ - v‖⁻¹) := by
    rw [inelasticGainLIntegral_eq_carleman hα hf.ennreal_ofReal hg.ennreal_ofReal v₁, mul_assoc,
      ENNReal.ofReal_mul (by positivity)]; gcongr
    rw [ENNReal.ofReal_mul hB, ofReal_integral_eq_lintegral_ofReal hg_riesz (ae_of_all _ hg_nn_r),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hf_plane.mono fun v hv ↦ ?_)
    rw [← ENNReal.ofReal_mul (hg_nn v), mul_comm (ofR B)]; gcongr
  exact ⟨hlint, inelasticGainOp_le_of_lintegral_le α hf hg hf_nn hg_nn
    (mul_nonneg (mul_nonneg (by positivity) hB) (integral_nonneg hg_nn_r)) hlint⟩

/-! ### 2. General Spatial-Weight Mild Evolution Helper -/

private lemma weighted_mild_evolution {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {α : ℝ} {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h : IsInelasticBoltzmannSolution α f₀ f) {ψ : Z → R3} (hψ : Measurable ψ)
    {φ : Z → ℝ} (hφ : Measurable φ) (hφ_nn : ∀ z, 0 ≤ φ z) {t Gmax : ℝ} (ht : 0 ≤ t)
    (hGmax : 0 ≤ Gmax) (hinit : Integrable (fun z ↦ f₀ (ψ z) * φ z) ν)
    (hgain_bd : ∀ τ ∈ Icc 0 t,
      (∫⁻ z, ofR (gainOp α (f τ) (f τ) (ψ z) * φ z) ∂ν) ≤ ofR Gmax) :
    let y : ℝ → ℝ := fun s ↦ ∫ z, f s (ψ z) * φ z ∂ν
    let G : ℝ → ℝ := fun s ↦ ∫ z, collOp α (f s) (f s) (ψ z) * φ z ∂ν
    (∀ s ∈ Icc 0 t, Integrable (fun z ↦ f s (ψ z) * φ z) ν) ∧
      IntegrableOn G (Icc 0 t) volume ∧
      (∀ s ∈ Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), G s ≤ Gmax) ∧
      (∀ {h₁ : ℝ → ℝ}, ContinuousOn h₁ (Icc 0 t) → (∀ s ∈ Icc 0 t, 0 ≤ h₁ s) →
        (∀ s ∈ Icc 0 t, ∀ z, 0 < φ z → h₁ s ≤ lossF (f s) (ψ z)) →
        ∀ᵐ s ∂volume.restrict (Icc 0 t), G s + h₁ s * y s ≤ Gmax) := by
  intro y G
  let μT : Measure ℝ := volume.restrict (Icc 0 t)
  have hfinT : volume (Icc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let GainP : ℝ × Z → ℝ := fun p ↦ gainOp α (f p.1) (f p.1) (ψ p.2) * φ p.2
  let LossP : ℝ × Z → ℝ := fun p ↦ lossF (f p.1) (ψ p.2) * f p.1 (ψ p.2) * φ p.2
  have hGainP_meas : Measurable GainP := ((meas_gainOp α h.measurable).comp
    (measurable_fst.prodMk (hψ.comp measurable_snd))).mul (hφ.comp measurable_snd)
  have hLossP_meas : Measurable LossP :=
    (((meas_lossF h.measurable).comp (measurable_fst.prodMk (hψ.comp measurable_snd))).mul
      (h.measurable.comp (measurable_fst.prodMk (hψ.comp measurable_snd)))).mul
      (hφ.comp measurable_snd)
  have hGainP_nn (p : ℝ × Z) (hp : 0 ≤ p.1) : 0 ≤ GainP p :=
    mul_nonneg (inelasticGainOp_nonneg α (h.nonneg p.1 hp) (h.nonneg p.1 hp) (ψ p.2)) (hφ_nn p.2)
  have hLossP_nn (p : ℝ × Z) (hp : 0 ≤ p.1) : 0 ≤ LossP p :=
    mul_nonneg (mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp) (ψ p.2))
      (h.nonneg p.1 hp (ψ p.2))) (hφ_nn p.2)
  have hGainP_int : Integrable GainP (μT.prod ν) := by
    refine ⟨hGainP_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p : ℝ × Z, ‖GainP p‖ₑ ∂(μT.prod ν)) < ⊤
    rw [lintegral_prod _ hGainP_meas.eNorm.aemeasurable]
    have hsl (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ z : Z, ‖GainP (s, z)‖ₑ ∂ν) ≤ ofR Gmax := by
      refine (lintegral_congr fun z ↦ ?_).trans_le (hgain_bd s hs)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, z) hs.1)]
    exact (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)).trans_lt (by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT)
  have hLossP_int : Integrable LossP (μT.prod ν) := by
    refine ⟨hLossP_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p : ℝ × Z, ‖LossP p‖ₑ ∂(μT.prod ν)) < ⊤
    rw [lintegral_prod_symm _ hLossP_meas.eNorm.aemeasurable]
    have hz_bd (z : Z) : (∫⁻ s : ℝ, ‖LossP (s, z)‖ₑ ∂μT) ≤
        ofR (f₀ (ψ z) * φ z) + ∫⁻ s : ℝ, ‖GainP (s, z)‖ₑ ∂μT := by
      obtain ⟨hg_z, hl_z, hm_z⟩ := h.mild_eq t ht (ψ z)
      have hG_z : Integrable (fun s ↦ GainP (s, z)) μT := hg_z.mul_const (φ z)
      have hL_z : Integrable (fun s ↦ LossP (s, z)) μT := hl_z.mul_const (φ z)
      have hm_mul : f t (ψ z) * φ z = f₀ (ψ z) * φ z +
          ((∫ s, GainP (s, z) ∂μT) - ∫ s, LossP (s, z) ∂μT) := by
        have hid : (∫ s in (0 : ℝ)..t, collOp α (f s) (f s) (ψ z)) * φ z =
            (∫ s, GainP (s, z) ∂μT) - ∫ s, LossP (s, z) ∂μT := by
          rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
            ← integral_mul_const, ← integral_sub hG_z hL_z]
          exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
            dsimp only [GainP, LossP, Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring
        have hm2 := congrArg (· * φ z) hm_z
        rw [add_mul, hid] at hm2; exact hm2
      have hL_le : (∫ s, LossP (s, z) ∂μT) ≤ f₀ (ψ z) * φ z + ∫ s, GainP (s, z) ∂μT := by
        linarith [mul_nonneg (h.nonneg t ht (ψ z)) (hφ_nn z)]
      have hL_eq : ofR (∫ s, LossP (s, z) ∂μT) = ∫⁻ s, ‖LossP (s, z)‖ₑ ∂μT := by
        rw [ofReal_integral_eq_lintegral_ofReal hL_z
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hLossP_nn (s, z) hs.1)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hLossP_nn (s, z) hs.1)]
      have hG_eq : ofR (∫ s, GainP (s, z) ∂μT) = ∫⁻ s, ‖GainP (s, z)‖ₑ ∂μT := by
        have hnn : ∀ᵐ s ∂μT, 0 ≤ GainP (s, z) :=
          (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hGainP_nn (s, z) hs.1
        rw [ofReal_integral_eq_lintegral_ofReal hG_z hnn]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, z) hs.1)]
      have hf₀_nn : 0 ≤ f₀ (ψ z) * φ z :=
        mul_nonneg (by simpa [h.init] using h.nonneg 0 le_rfl (ψ z)) (hφ_nn z)
      calc (∫⁻ s, ‖LossP (s, z)‖ₑ ∂μT) = ofR (∫ s, LossP (s, z) ∂μT) := hL_eq.symm
        _ ≤ ofR (f₀ (ψ z) * φ z + ∫ s, GainP (s, z) ∂μT) := ENNReal.ofReal_le_ofReal hL_le
        _ = ofR (f₀ (ψ z) * φ z) + ∫⁻ s, ‖GainP (s, z)‖ₑ ∂μT := by
            rw [ENNReal.ofReal_add hf₀_nn (integral_nonneg_of_ae ((ae_restrict_mem
              measurableSet_Icc).mono fun s hs ↦ hGainP_nn (s, z) hs.1)), hG_eq]
    have hf₀_meas : Measurable f₀ :=
      (show f₀ = f 0 from funext fun v ↦ (h.init v).symm) ▸ h.measurable_time_slice 0
    refine lt_of_le_of_lt (lintegral_mono hz_bd) ?_
    rw [lintegral_add_left (f := fun z ↦ ofR (f₀ (ψ z) * φ z))
        (ENNReal.measurable_ofReal.comp ((hf₀_meas.comp hψ).mul hφ)),
      ← ofReal_integral_eq_lintegral_ofReal hinit (ae_of_all _ fun z ↦
        mul_nonneg (by simpa [h.init] using h.nonneg 0 le_rfl (ψ z)) (hφ_nn z)),
      ← lintegral_prod_symm _ hGainP_meas.eNorm.aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hGainP_int.2⟩
  have hDiff_int : Integrable (fun p : ℝ × Z ↦ GainP p - LossP p) (μT.prod ν) :=
    hGainP_int.sub hLossP_int
  have hGain_right : Integrable (fun z ↦ ∫ s, GainP (s, z) ∂μT) ν := hGainP_int.integral_prod_right
  have hf_int (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (fun z ↦ f s (ψ z) * φ z) ν := by
    have hdom : ∀ z, ‖f s (ψ z) * φ z‖ ≤ f₀ (ψ z) * φ z + ∫ τ, GainP (τ, z) ∂μT := fun z ↦ by
      have hnn := mul_nonneg (h.nonneg s hs.1 (ψ z)) (hφ_nn z)
      rw [Real.norm_of_nonneg hnn]
      obtain ⟨hgs, hls, hms⟩ := h.mild_eq s hs.1 (ψ z)
      have hgl := (h.mild_eq t ht (ψ z)).1
      have hG_s : IntegrableOn (fun τ ↦ GainP (τ, z)) (Icc 0 s) volume := hgs.mul_const (φ z)
      have hG_t : IntegrableOn (fun τ ↦ GainP (τ, z)) (Icc 0 t) volume := hgl.mul_const (φ z)
      have hL_s : IntegrableOn (fun τ ↦ LossP (τ, z)) (Icc 0 s) volume := hls.mul_const (φ z)
      have hsub : (∫ τ in (0 : ℝ)..s, collOp α (f τ) (f τ) (ψ z)) * φ z =
          (∫ τ in Icc 0 s, GainP (τ, z)) - ∫ τ in Icc 0 s, LossP (τ, z) := by
        rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
          ← integral_mul_const, ← integral_sub hG_s hL_s]
        exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
          dsimp only [GainP, LossP, Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring
      have hL_nn : 0 ≤ ∫ τ in Icc 0 s, LossP (τ, z) :=
        setIntegral_nonneg measurableSet_Icc fun τ hτ ↦ hLossP_nn (τ, z) hτ.1
      have hG_le : (∫ τ in Icc 0 s, GainP (τ, z)) ≤ ∫ τ, GainP (τ, z) ∂μT :=
        setIntegral_mono_set hG_t ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦
          hGainP_nn (τ, z) hτ.1)
          (Icc_subset_Icc_right hs.2).eventuallySubset
      have hm2 := congrArg (· * φ z) hms
      rw [add_mul, hsub] at hm2; linarith
    exact (hinit.add hGain_right).mono'
      (((h.measurable_time_slice s).comp hψ).mul hφ).aestronglyMeasurable (ae_of_all _ hdom)
  have hG_int : IntegrableOn G (Icc 0 t) volume := by
    have heq : (fun s ↦ ∫ z, (GainP (s, z) - LossP (s, z)) ∂ν) = G := funext fun s ↦
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [GainP, LossP]; rw [inelasticCollisionOp_def]; ring)
    exact heq ▸ hDiff_int.integral_prod_left
  have hy_eq (s : ℝ) (hs : s ∈ Icc 0 t) : y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ := by
    let μ_s : Measure ℝ := volume.restrict (Icc 0 s)
    have hDiff_s : Integrable (fun p : ℝ × Z ↦ GainP p - LossP p) (μ_s.prod ν) :=
      hDiff_int.mono_measure (Measure.prod_mono (Measure.restrict_mono
        (Icc_subset_Icc_right hs.2) le_rfl) le_rfl)
    have hy0_eq : y 0 = ∫ z, f₀ (ψ z) * φ z ∂ν :=
      integral_congr_ae (ae_of_all _ fun z ↦ by simp [h.init])
    have hswap : (∫ z, f s (ψ z) * φ z - f₀ (ψ z) * φ z ∂ν) = ∫ τ in (0 : ℝ)..s, G τ := by
      have hz_eq (z : Z) : f s (ψ z) * φ z - f₀ (ψ z) * φ z =
          ∫ τ in Icc 0 s, (GainP (τ, z) - LossP (τ, z)) := by
        obtain ⟨_, _, hms⟩ := h.mild_eq s hs.1 (ψ z)
        have hm2 := congrArg (· * φ z) hms
        rw [add_mul, ← sub_eq_iff_eq_add', intervalIntegral.integral_of_le hs.1,
          ← integral_Icc_eq_integral_Ioc, ← integral_mul_const] at hm2
        rw [hm2]
        exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
          dsimp only [GainP, LossP]; rw [inelasticCollisionOp_def]; ring
      simp_rw [hz_eq]
      rw [← integral_prod_symm _ hDiff_s, integral_prod _ hDiff_s,
        intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only [GainP, LossP]; rw [inelasticCollisionOp_def]; ring)
    rw [integral_sub (hf_int s hs) hinit] at hswap
    rw [hy0_eq]; dsimp only [y] at *; linarith
  have hG_le : ∀ᵐ s ∂μT, G s ≤ Gmax := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hGainP_int.prod_right_ae,
      hLossP_int.prod_right_ae] with s hs hGs hLs
    have hGeval : G s = (∫ z, GainP (s, z) ∂ν) - ∫ z, LossP (s, z) ∂ν := by
      rw [← integral_sub hGs hLs]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [GainP, LossP]; rw [inelasticCollisionOp_def]; ring)
    have hLoss_nn : 0 ≤ ∫ z, LossP (s, z) ∂ν := integral_nonneg fun z ↦ hLossP_nn (s, z) hs.1
    have hGain_le : (∫ z, GainP (s, z) ∂ν) ≤ Gmax := by
      rw [← ENNReal.ofReal_le_ofReal_iff hGmax, ofReal_integral_eq_lintegral_ofReal hGs
        (ae_of_all _ fun z ↦ hGainP_nn (s, z) hs.1)]
      have heq : (∫⁻ z, ofR (GainP (s, z)) ∂ν) = ∫⁻ z, ‖GainP (s, z)‖ₑ ∂ν :=
        lintegral_congr fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, z) hs.1)]
      exact heq ▸ hgain_bd s hs
    linarith
  refine ⟨hf_int, hG_int, hy_eq, hG_le, fun {h₁} _ _ hloss_low ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hGainP_int.prod_right_ae,
    hLossP_int.prod_right_ae] with s hs hGs hLs
  have hGeval : G s = (∫ z, GainP (s, z) ∂ν) - ∫ z, LossP (s, z) ∂ν := by
    rw [← integral_sub hGs hLs]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [GainP, LossP]; rw [inelasticCollisionOp_def]; ring)
  have hGain_le : (∫ z, GainP (s, z) ∂ν) ≤ Gmax := by
    rw [← ENNReal.ofReal_le_ofReal_iff hGmax, ofReal_integral_eq_lintegral_ofReal hGs
      (ae_of_all _ fun z ↦ hGainP_nn (s, z) hs.1)]
    have heq : (∫⁻ z, ofR (GainP (s, z)) ∂ν) = ∫⁻ z, ‖GainP (s, z)‖ₑ ∂ν :=
      lintegral_congr fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, z) hs.1)]
    exact heq ▸ hgain_bd s hs
  have hLoss_ge : h₁ s * y s ≤ ∫ z, LossP (s, z) ∂ν := by
    rw [show h₁ s * y s = ∫ z, h₁ s * (f s (ψ z) * φ z) ∂ν by rw [← integral_const_mul]]
    refine integral_mono ((hf_int s hs).const_mul (h₁ s)) hLs fun z ↦ ?_
    rcases eq_or_lt_of_le (hφ_nn z) with hφ0 | hφpos
    · simp [← hφ0, LossP]
    · calc h₁ s * (f s (ψ z) * φ z)
          = h₁ s * f s (ψ z) * φ z := by ring
        _ ≤ lossF (f s) (ψ z) * f s (ψ z) * φ z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hloss_low s hs z hφpos) (h.nonneg s hs.1 (ψ z)))
              (hφ_nn z)
  linarith

/-! ### 3. Affine-Plane Propagation (Lemma 2.7) -/

/-- Elementary quadratic decay comparison `(1 + ‖x‖²) ^ (-s / 2) ≤ 2 / (1 + ‖x‖)²` for `s > 2`. -/
theorem rpow_neg_le_two_div_sq {s : ℝ} (hs : 2 < s) (x : R3) :
    (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ 2 / (1 + ‖x‖) ^ 2 := by
  have h1 : (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
  calc (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2)⁻¹ := h1
    _ ≤ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = 2 / (1 + ‖x‖) ^ 2 := by ring

/-- Uniform-constant Lemma 2.10 on any affine plane `planeMeasure P u`
(`u ≠ 0`) that gives measure zero to `{x | ‖f₀‖_{∞,s} (1+‖x‖²)^{-s/2} < f₀ x}`, with constants
`C₁, C₂ > 0` depending strictly on `s, H_max, L_max` (independent of `α, f₀, f`). -/
theorem plane_integral_f_le_of_planeMeasure_null_of_bounds {s H_max L_max : ℝ}
    (hs : 2 < s) (hL_max : 0 ≤ L_max) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      MemWeightedLp ⊤ s f₀ → weightedLpNorm ⊤ s f₀ ≤ L_max → boltzmannEntropy f₀ ≤ H_max →
      ∀ {P u : R3}, u ≠ 0 →
        planeMeasure P u {x | weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x} = 0 →
        ∀ t ≥ 0, Integrable (f t) (planeMeasure P u) ∧
          (∫ x, f t x ∂planeMeasure P u) ≤
            C₁ * min (1 + t) (Real.exp (C₂ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hloss_u⟩ :=
    inelasticLossFreq_lower_bound_of_entropy_le (H_max := H_max)
  let B₀ : ℝ := L_max * (2 * Real.pi / (s - 2))
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg hL_max (div_nonneg (by positivity) (by linarith))
  let C₁ : ℝ := max (max (2 * Real.pi) B₀ + 2 * Real.pi / c₁) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C₁, hC₁_pos, c₂, hc₂, fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_top hL_le hH_le
      {P u} hu hN t ht ↦ ?_⟩
  have hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume :=
    (integrable_mul_log_of_memWeightedLp_top h₀.measurable h₀.nonneg h₀.memWeightedLp_one_two
      (hf₀_top.mono_exponent (by linarith : (0 : ℝ) ≤ s))).1
  have hloss := hloss_u hα0 hα1 h₀ h hH₀ hH_le
  let L₀ : ℝ := weightedLpNorm ⊤ s f₀
  let K := (Submodule.span ℝ {u})ᗮ
  let ψ : K → R3 := fun z ↦ P + z.1
  have hψ_meas : Measurable ψ := (continuous_const.add continuous_subtype_val).measurable
  have hinit_P : Integrable f₀ (pMeas P u) := by
    have hmaj := (integrable_rpow_neg_planeMeasure (P := P) hu hs).const_mul L₀
    have hae : ∀ᵐ x ∂pMeas P u, f₀ x ≤ L₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
      filter_upwards [compl_mem_ae_iff.mpr hN] with x hx
      exact not_lt.mp hx
    exact hmaj.mono' h₀.measurable.aestronglyMeasurable
      (hae.mono fun x hx ↦ by rw [Real.norm_of_nonneg (h₀.nonneg x)]; exact hx)
  have hinit_K : Integrable (fun z : K ↦ f₀ (ψ z) * 1) volume := by
    simp_rw [mul_one]
    exact (measurableEmbedding_add_orth P u).integrable_map_iff.mp (planeMeasure_def P u ▸ hinit_P)
  have hy0_le : (∫ z : K, f₀ (ψ z) * 1) ≤ B₀ := by
    simp_rw [mul_one]
    rw [← integral_planeMeasure P u f₀]
    have hae : ∀ᵐ x ∂pMeas P u, f₀ x ≤ L₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
      filter_upwards [compl_mem_ae_iff.mpr hN] with x hx; exact not_lt.mp hx
    calc (∫ x, f₀ x ∂pMeas P u)
        ≤ ∫ x, L₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂pMeas P u :=
          integral_mono_ae hinit_P ((integrable_rpow_neg_planeMeasure hu hs).const_mul L₀) hae
      _ = L₀ * ∫ x, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂pMeas P u := integral_const_mul _ _
      _ ≤ L₀ * (2 * Real.pi / (s - 2)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_neg_planeMeasure_le hu hs)
            (weightedLpNorm_nonneg ⊤ s f₀)
      _ ≤ B₀ := mul_le_mul_of_nonneg_right hL_le (div_nonneg (by positivity) (by linarith))
  have hgain_bd : ∀ τ ∈ Icc 0 t,
      (∫⁻ z : K, ofR (gainOp α (f τ) (f τ) (ψ z) * 1) ∂volume) ≤ ofR (2 * Real.pi) := fun τ hτ ↦ by
    simp_rw [mul_one]
    rw [← lintegral_planeMeasure P u (fun x ↦ ofR (gainOp α (f τ) (f τ) x))]
    have hplane := lintegral_inelasticGainLIntegral_planeMeasure_le (P := P)
      (F := fun w ↦ ofR (f τ w)) (G := fun w ↦ ofR (f τ w)) hα0 hu
      (h.measurable_time_slice τ).ennreal_ofReal (h.measurable_time_slice τ).ennreal_ofReal
    have hmass : (∫⁻ w : R3, ofR (f τ w)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable hτ.1)
        (ae_of_all _ (h.nonneg τ hτ.1)), h.integral_eq_one h₀ hτ.1, ENNReal.ofReal_one]
    rw [hmass, mul_one, mul_one] at hplane
    refine (lintegral_mono fun x ↦ ?_).trans hplane
    rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α (h.measurable_time_slice τ)
      (h.measurable_time_slice τ) (h.nonneg τ hτ.1) (h.nonneg τ hτ.1) x]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨hf_int, hG_int, hy_eq, hG_le, hG_gron⟩ := weighted_mild_evolution h hψ_meas
    measurable_const (fun _ ↦ zero_le_one) ht (by positivity) hinit_K hgain_bd
  have hy_poly : (∫ x, f t x ∂pMeas P u) ≤ C₁ * (1 + t) := by
    rw [integral_planeMeasure P u (f t), show (∫ z : K, f t (P + z.1)) =
      ∫ z : K, f t (ψ z) * 1 from by simp [ψ]]
    have hG_bound : (∫ τ in (0 : ℝ)..t, ∫ z : K, collOp α (f τ) (f τ) (ψ z) * 1) ≤
        2 * Real.pi * t := by
      rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
      refine (setIntegral_mono_ae_restrict hG_int (integrableOn_const (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hG_le).trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]
    have hy0_eq : (∫ z : K, f 0 (ψ z) * 1) = ∫ z : K, f₀ (ψ z) * 1 :=
      integral_congr_ae (ae_of_all _ fun z ↦ by simp [h.init])
    have hy_t := hy_eq t ⟨ht, le_rfl⟩
    dsimp only at hy_t
    rw [hy0_eq] at hy_t
    have hmax : B₀ + 2 * Real.pi * t ≤ max (2 * Real.pi) B₀ * (1 + t) := by
      have h1 := le_max_left (2 * Real.pi) B₀
      have h2 := le_max_right (2 * Real.pi) B₀
      nlinarith
    have hC_ge : max (2 * Real.pi) B₀ ≤ C₁ :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Real.pi / c₁)).trans (le_max_left _ 1)
    calc (∫ z : K, f t (ψ z) * 1) ≤ B₀ + 2 * Real.pi * t := by linarith
      _ ≤ max (2 * Real.pi) B₀ * (1 + t) := hmax
      _ ≤ C₁ * (1 + t) := mul_le_mul_of_nonneg_right hC_ge (by linarith)
  have hy_exp : (∫ x, f t x ∂pMeas P u) ≤ C₁ * Real.exp (c₂ * (1 / α ^ 2 - 1) * t) := by
    let h₁ : ℝ → ℝ := fun τ ↦ c₁ * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)
    have hh₁_cont : ContinuousOn h₁ (Icc 0 t) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hh₁_nn : ∀ τ ∈ Icc 0 t, 0 ≤ h₁ τ := fun τ _ ↦ by dsimp only [h₁]; positivity
    have hloss_low : ∀ τ ∈ Icc 0 t, ∀ z : K, 0 < (1 : ℝ) → h₁ τ ≤ lossF (f τ) (ψ z) :=
      fun τ hτ z _ ↦ by
        have h1 : h₁ τ ≤ c₁ * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) * (1 + ‖ψ z‖) := by
          dsimp only [h₁]
          exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (ψ z)])
        exact h1.trans ((le_max_right _ _).trans (hloss τ hτ.1 (ψ z)))
    have hα_nn : 0 ≤ 1 / α ^ 2 - 1 :=
      sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
    let E : ℝ := Real.exp (c₂ * (1 / α ^ 2 - 1) * t)
    have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hc₂.le hα_nn) ht)
    let M : ℝ := (2 * Real.pi / c₁) * E
    have hM_nn : 0 ≤ M := by positivity
    have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t), (2 * Real.pi : ℝ) ≤ M * h₁ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hexp_ge : Real.exp (-c₂ * (1 / α ^ 2 - 1) * t) ≤
          Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) := Real.exp_le_exp.mpr (by
        have hle := mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hc₂.le hα_nn)
        linarith)
      have hprod_ge : 1 ≤ E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) := by
        calc (1 : ℝ) = E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * t) := by
              dsimp only [E]; rw [← Real.exp_add]; simp
          _ ≤ E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) :=
              mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
      calc (2 * Real.pi : ℝ) = (2 * Real.pi) * 1 := (mul_one _).symm
        _ ≤ (2 * Real.pi) * (E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ = M * h₁ τ := by dsimp only [M, h₁]; field_simp [hc₁.ne']
    have hy0_nn : 0 ≤ ∫ z : K, f 0 (ψ z) * 1 :=
      integral_nonneg fun z ↦ mul_nonneg (h.nonneg 0 le_rfl (ψ z)) zero_le_one
    have hgron := gronwall_le_const_add_init_of_integral_ineq ht hM_nn hy0_nn hG_int hy_eq
      hh₁_cont hh₁_nn (hG_gron hh₁_cont hh₁_nn hloss_low) hbd
    have hy0_eq : (∫ z : K, f 0 (ψ z) * 1) = ∫ z : K, f₀ (ψ z) * 1 :=
      integral_congr_ae (ae_of_all _ fun z ↦ by simp [h.init])
    rw [hy0_eq] at hgron
    rw [integral_planeMeasure P u (f t), show (∫ z : K, f t (P + z.1)) =
      ∫ z : K, f t (ψ z) * 1 from by simp [ψ]]
    have hC_ge : B₀ + 2 * Real.pi / c₁ ≤ C₁ := by
      have := le_max_right (2 * Real.pi) B₀
      exact (by linarith : B₀ + 2 * Real.pi / c₁ ≤ max (2 * Real.pi) B₀ + 2 * Real.pi / c₁).trans
        (le_max_left _ 1)
    calc (∫ z : K, f t (ψ z) * 1) ≤ (2 * Real.pi / c₁) * E + B₀ := by linarith
      _ ≤ (B₀ + 2 * Real.pi / c₁) * E := by nlinarith
      _ ≤ C₁ * E := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hf_map_int : Integrable (f t) (pMeas P u) := by
    rw [planeMeasure_def, (measurableEmbedding_add_orth P u).integrable_map_iff]
    rw [show (f t ∘ fun y : K ↦ P + y.1) = fun z : K ↦ f t (ψ z) * 1 from
      funext fun _ ↦ (mul_one _).symm]
    exact hf_int t ⟨ht, le_rfl⟩
  exact ⟨hf_map_int, le_min hy_poly hy_exp |>.trans_eq (mul_min_of_nonneg _ _ hC₁_pos.le).symm⟩

/-- Lemma 2.10 on any affine plane `planeMeasure P u` (`u ≠ 0`) that
gives measure zero to the initial `L^∞_s` exception set `{x | ‖f₀‖_{∞,s} (1+‖x‖²)^{-s/2} < f₀ x}`.
Holds uniformly for all `t ≥ 0`. -/
theorem plane_integral_f_le_of_planeMeasure_null {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs : 2 < s) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {P u : R3}, u ≠ 0 →
      planeMeasure P u {x | weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x} = 0 →
      ∀ t ≥ 0, Integrable (f t) (planeMeasure P u) ∧
        (∫ x, f t x ∂planeMeasure P u) ≤
          C₁ * min (1 + t) (Real.exp (C₂ * (1 / α ^ 2 - 1) * t)) :=
  let ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := plane_integral_f_le_of_planeMeasure_null_of_bounds
    (H_max := boltzmannEntropy f₀) (L_max := weightedLpNorm ⊤ s f₀) hs
    (weightedLpNorm_nonneg ⊤ s f₀)
  ⟨C₁, hC₁, C₂, hC₂, hmain hα0 hα1 h₀ h hf₀_top le_rfl le_rfl⟩

/-- The `L^∞_s` upper-bound exception set `{x | ‖f₀‖_{∞,s} (1 + ‖x‖²)^(-s/2) < f₀ x}` has
Lebesgue measure zero. -/
theorem null_weightedLpNorm_top_exc {s : ℝ} {f₀ : R3 → ℝ} (hf₀_top : MemWeightedLp ⊤ s f₀) :
    volume {x : R3 | weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x} = 0 := by
  rw [show {x : R3 | weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x} =
    {x : R3 | ¬¬(weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x)} by ext; simp]
  exact ae_iff.mp ((ae_abs_le_weightedLpNorm_top_mul hf₀_top).mono fun x hx ↦ not_lt.mpr
    ((le_abs_self _).trans hx))

/-- Almost-every-parallel-slice version of Lemma 2.10 without any pointwise assumption on `f₀`. -/
theorem lemma_2_7_ae_slice {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (P u : R3), u ≠ 0 → ∀ᵐ r : ℝ ∂volume, ∀ t ≥ 0,
      Integrable (f t) (pMeas (P + r • (‖u‖⁻¹ • u)) u) ∧
        (∫ x, f t x ∂pMeas (P + r • (‖u‖⁻¹ • u)) u) ≤
          C₁ * min (1 + t) (Real.exp (C₂ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ :=
    plane_integral_f_le_of_planeMeasure_null hα0 hα1 hs h₀ h hf₀_top
  refine ⟨C₁, hC₁, C₂, hC₂, fun P u hu ↦ ?_⟩
  filter_upwards [ae_planeMeasure_eq_zero_of_volume_eq_zero (P := P) hu
    (null_weightedLpNorm_top_exc hf₀_top)] with r hr t ht
  exact hmain hu hr t ht

/-- Pointwise Carleman-plane Lemma 2.10 when `f₀` satisfies its
`L^∞_s` decay bound everywhere. -/
theorem lemma_2_7_of_pointwise {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀)
    (hf₀_pt : ∀ x, f₀ x ≤ weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {v v' : R3}, v ≠ v' → ∀ t > 0,
      (∫ vStar, f t vStar ∂pMeas (cPt (restitutionBeta α) v v') (v - v')) ≤
        C₁ * min (1 + t) (Real.exp (C₂ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ :=
    plane_integral_f_le_of_planeMeasure_null hα0 hα1 hs h₀ h hf₀_top
  have hN_empty : {x : R3 | weightedLpNorm ⊤ s f₀ * (1 + ‖x‖ ^ 2) ^ (-s / 2) < f₀ x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_le_of_gt hx (hf₀_pt x)
  refine ⟨C₁, hC₁, C₂, hC₂, fun {v v'} hne t ht ↦ ?_⟩
  exact (hmain (sub_ne_zero.mpr hne) (by rw [hN_empty, measure_empty]) t ht.le).2

/-- Carleman-plane Lemma 2.10 for any `f₀ ∈ L^∞_s` (`s > 2`): for a.e.
target velocity `v' ∈ ℝ³` and a.e. `v ≠ v'`, the Carleman-plane integral against `v - v'` obeys
the quantitative bound simultaneously for all `t > 0`, without pointwise assumptions on `f₀`. -/
theorem lemma_2_7 {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᵐ v' ∂volume, ∀ᵐ v ∂volume, v ≠ v' → ∀ t > 0,
      (∫ vStar, f t vStar ∂pMeas (cPt (restitutionBeta α) v v') (v - v')) ≤
        C₁ * min (1 + t) (Real.exp (C₂ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ :=
    plane_integral_f_le_of_planeMeasure_null hα0 hα1 hs h₀ h hf₀_top
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  filter_upwards [ae_carlemanPlane_measure_eq_zero hα0
    (null_weightedLpNorm_top_exc hf₀_top)] with v' hv'
  filter_upwards [hv'] with v hv hne t ht
  exact (hmain (sub_ne_zero.mpr hne) hv t ht.le).2

/-! ### 4. Initial and Time-Dependent Riesz Potential Bounds (Lemmas 2.8–2.9) -/

/-- General weighted `L¹₂ ∩ L^∞₀` 3D Riesz potential estimate (Lemma 2.11). -/
theorem lemma_2_8_general {g : R3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_12 : Integrable (fun v ↦ g v * (1 + ‖v‖ ^ 2)) volume) (hg_top : MemWeightedLp ⊤ 0 g)
    (v : R3) :
    Integrable (fun v₁ ↦ g v₁ * ‖v - v₁‖⁻¹) volume ∧
      (∫ v₁, g v₁ * ‖v - v₁‖⁻¹) ≤
        2 * max ((∫ v₁, g v₁) + 2 * Real.pi * weightedLpNorm ⊤ 0 g)
          (2 * (∫ v₁, g v₁) + (Real.pi / 2) * weightedLpNorm ⊤ 0 g +
            8 * (∫ v₁, g v₁ * (1 + ‖v₁‖ ^ 2))) * (1 + ‖v‖)⁻¹ := by
  have hg_le : ∀ᵐ x ∂volume, g x ≤ weightedLpNorm ⊤ 0 g := by
    filter_upwards [ae_abs_mul_japaneseWeight_le_weightedLpNorm_top hg_top] with x hx
    rw [japaneseWeight_zero_left, mul_one, abs_of_nonneg (hg_nn x)] at hx; exact hx
  exact ⟨integrable_mul_inv_norm_sub hg_meas hg_nn hg_12 hg_le v,
    integral_mul_inv_norm_sub_le_inv_one_add_norm hg_meas hg_nn hg_12 hg_le v⟩

/-- Uniform-constant initial-datum 3D Riesz potential estimate (Lemma 2.11 at `t = 0`),
with `C > 0` depending strictly on an upper bound `L₀_max` on `‖f₀‖_{∞,0}`. -/
theorem lemma_2_8_init_of_le {L₀_max : ℝ} (hL₀_max : 0 ≤ L₀_max) :
    ∃ C > 0, ∀ {f₀ : R3 → ℝ}, IsNormalizedInitialDatum f₀ → MemWeightedLp ⊤ 0 f₀ →
      weightedLpNorm ⊤ 0 f₀ ≤ L₀_max →
      ∀ v : R3, Integrable (fun v₁ ↦ f₀ v₁ * ‖v - v₁‖⁻¹) volume ∧
        (∫ v₁, f₀ v₁ * ‖v - v₁‖⁻¹) ≤ C * (1 + ‖v‖)⁻¹ := by
  let C : ℝ := 2 * max (1 + 2 * Real.pi * L₀_max) (18 + (Real.pi / 2) * L₀_max)
  have hC_pos : 0 < C := by
    have h1 : 1 ≤ 1 + 2 * Real.pi * L₀_max :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) hL₀_max)
    have h2 := h1.trans (le_max_left _ (18 + (Real.pi / 2) * L₀_max))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun {f₀} h₀ hf₀_top hL₀_le v ↦ ?_⟩
  have hf₀_12 : Integrable (fun v ↦ f₀ v * (1 + ‖v‖ ^ 2)) volume := by
    simpa [japaneseWeight_two] using
      memLp_one_iff_integrable.mp ((memWeightedLp_iff 1 2 f₀).mp h₀.memWeightedLp_one_two)
  have hf₀_12_eq : (∫ v₁, f₀ v₁ * (1 + ‖v₁‖ ^ 2)) = 2 := by
    rw [show (fun v₁ : R3 ↦ f₀ v₁ * (1 + ‖v₁‖ ^ 2)) = fun v₁ ↦ f₀ v₁ + f₀ v₁ * ‖v₁‖ ^ 2 from
      funext fun _ ↦ by ring, integral_add h₀.integrable h₀.integrable_mul_norm_sq,
      h₀.integral_eq_one, h₀.integral_mul_norm_sq_eq_one]
    norm_num
  have hgen := lemma_2_8_general h₀.measurable h₀.nonneg hf₀_12 hf₀_top v
  refine ⟨hgen.1, hgen.2.trans ?_⟩
  rw [h₀.integral_eq_one, hf₀_12_eq]
  have hmax_le : max (1 + 2 * Real.pi * weightedLpNorm ⊤ 0 f₀)
      (2 * 1 + (Real.pi / 2) * weightedLpNorm ⊤ 0 f₀ + 8 * 2) ≤
      max (1 + 2 * Real.pi * L₀_max) (18 + (Real.pi / 2) * L₀_max) :=
    max_le_max
      (by linarith [mul_le_mul_of_nonneg_left hL₀_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)])
      (by linarith [mul_le_mul_of_nonneg_left hL₀_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
    (inv_nonneg.mpr (by positivity))

/-- Initial-datum 3D Riesz potential estimate (Lemma 2.11 at `t = 0`). -/
theorem lemma_2_8_init {f₀ : R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (hf₀_top : MemWeightedLp ⊤ 0 f₀) :
    ∃ C > 0, ∀ v : R3, Integrable (fun v₁ ↦ f₀ v₁ * ‖v - v₁‖⁻¹) volume ∧
      (∫ v₁, f₀ v₁ * ‖v - v₁‖⁻¹) ≤ C * (1 + ‖v‖)⁻¹ :=
  let ⟨C, hC, hmain⟩ := lemma_2_8_init_of_le (weightedLpNorm_nonneg ⊤ 0 f₀)
  ⟨C, hC, hmain h₀ hf₀_top le_rfl⟩

/-- Lemma 2.11 for `f t` at any `t > 0` with `f t ∈ L^∞₀(ℝ³)`. -/
theorem lemma_2_8 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h₀ : IsNormalizedInitialDatum f₀) (h : IsInelasticBoltzmannSolution α f₀ f)
    {t : ℝ} (ht : 0 < t) (hf_top : MemWeightedLp ⊤ 0 (f t)) (v : R3) :
    Integrable (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) volume ∧
      (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤
        2 * max (1 + 2 * Real.pi * weightedLpNorm ⊤ 0 (f t))
          (18 + (Real.pi / 2) * weightedLpNorm ⊤ 0 (f t)) * (1 + ‖v‖)⁻¹ := by
  have hg := lemma_2_8_general (h.measurable_time_slice t) (h.nonneg t ht.le)
    (h.integrable_L1_2 ht.le) hf_top v
  have hm1 : (∫ v₁, f t v₁) = 1 := h.integral_eq_one h₀ ht.le
  have hm2 : (∫ v₁, f t v₁ * (1 + ‖v₁‖ ^ 2)) ≤ 2 := by
    simpa [japaneseWeight_two] using
      (h.weightedLpNorm_one_two_le_two h₀ hα0.le hα1 ht.le).trans_eq'
        (by
          rw [weightedLpNorm_def, eLpNorm_one_eq_lintegral_eNorm
            (memLp_one_iff_integrable.mp ((memWeightedLp_iff 1 2 (f t)).mp
              (h.memWeightedLp_one_two ht.le))).aestronglyMeasurable]
          have hnn : ∀ w, 0 ≤ f t w * japaneseWeight 2 w :=
            fun w ↦ mul_nonneg (h.nonneg t ht.le w) (japaneseWeight_pos 2 w).le
          rw [show (fun w ↦ ‖f t w * japaneseWeight 2 w‖ₑ) = fun w ↦
              ofR (f t w * japaneseWeight 2 w) from funext fun w ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn w)],
            ← ofReal_integral_eq_lintegral_ofReal (by
              simpa [japaneseWeight_two] using h.integrable_L1_2 ht.le) (ae_of_all _ hnn),
            ENNReal.toReal_ofReal (integral_nonneg hnn)]
          simp [japaneseWeight_two])
  refine ⟨hg.1, hg.2.trans ?_⟩
  rw [hm1]
  have hM : 0 ≤ weightedLpNorm ⊤ 0 (f t) := weightedLpNorm_nonneg ⊤ 0 (f t)
  have h1 : 2 + (Real.pi / 2) * weightedLpNorm ⊤ 0 (f t) +
      8 * ∫ v₁, f t v₁ * (1 + ‖v₁‖ ^ 2) ≤
      18 + (Real.pi / 2) * weightedLpNorm ⊤ 0 (f t) := by linarith
  have hle : max (1 + 2 * Real.pi * weightedLpNorm ⊤ 0 (f t))
      (2 * 1 + (Real.pi / 2) * weightedLpNorm ⊤ 0 (f t) +
        8 * ∫ v₁, f t v₁ * (1 + ‖v₁‖ ^ 2)) ≤
      max (1 + 2 * Real.pi * weightedLpNorm ⊤ 0 (f t))
        (18 + (Real.pi / 2) * weightedLpNorm ⊤ 0 (f t)) :=
    max_le_max le_rfl (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
    (inv_nonneg.mpr (by positivity))

/-- Uniform-constant Lemma 2.12 part 1: time-uniform `‖v‖⁻¹` Riesz bound away
from `v = 0` with `C₁ > 0` depending strictly on `L₀_max` (independent of `α, f₀, f`). -/
theorem lemma_2_9_away_zero_of_le {L₀_max : ℝ} (hL₀_max : 0 ≤ L₀_max) :
    ∃ C₁ > 0, ∀ {α : ℝ}, 0 < α → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      MemWeightedLp ⊤ 0 f₀ → weightedLpNorm ⊤ 0 f₀ ≤ L₀_max →
      ∀ {v : R3}, v ≠ 0 → ∀ t ≥ 0,
        Integrable (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) volume ∧
          (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤ C₁ * ‖v‖⁻¹ := by
  obtain ⟨C₀, hC₀, hinit_u⟩ := lemma_2_8_init_of_le hL₀_max
  refine ⟨10 + C₀, by linarith, fun {α} hα0 {f₀ f} h₀ h hf₀_top hL₀_le {v} hv t ht ↦ ?_⟩
  have hinit_riesz := hinit_u h₀ hf₀_top hL₀_le
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let O₁ : Set R3 := {v₁ | ‖v₁‖ < ‖v‖ / 2}
  let φ_in : R3 → ℝ := fun v₁ ↦ if ‖v₁‖ < ‖v‖ / 2 then ‖v - v₁‖⁻¹ else 0
  let φ_out : R3 → ℝ := fun v₁ ↦ if ‖v‖ / 2 ≤ ‖v₁‖ then ‖v - v₁‖⁻¹ else 0
  have hO₁_meas : MeasurableSet O₁ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hO₁c_meas : MeasurableSet {v₁ : R3 | ‖v‖ / 2 ≤ ‖v₁‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hφ_out_meas : Measurable φ_out := Measurable.ite hO₁c_meas
    (continuous_const.sub continuous_id).norm.measurable.inv measurable_const
  have hφ_out_nn : ∀ v₁, 0 ≤ φ_out v₁ := fun v₁ ↦ by
    dsimp only [φ_out]; split_ifs <;> [exact inv_nonneg.mpr (norm_nonneg _); exact le_rfl]
  have hinit_out : Integrable (fun v₁ ↦ f₀ v₁ * φ_out v₁) volume :=
    (hinit_riesz v).1.mono' (h₀.measurable.mul hφ_out_meas).aestronglyMeasurable
      (ae_of_all _ fun v₁ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (h₀.nonneg v₁) (hφ_out_nn v₁))]
        dsimp only [φ_out]; split_ifs
        · exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (h₀.nonneg v₁) (inv_nonneg.mpr (norm_nonneg _)))
  have hgain_bd : ∀ τ ∈ Icc 0 t,
      (∫⁻ v₁, ofR (gainOp α (f τ) (f τ) v₁ * φ_out v₁) ∂volume) ≤ ofR (4 * Real.pi) := fun τ hτ ↦ by
    have hriesz := lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le hα0
      (h.measurable_time_slice τ).ennreal_ofReal (h.measurable_time_slice τ).ennreal_ofReal v
    have hmass : (∫⁻ w : R3, ofR (f τ w)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable hτ.1)
        (ae_of_all _ (h.nonneg τ hτ.1)), h.integral_eq_one h₀ hτ.1, ENNReal.ofReal_one]
    rw [hmass, mul_one, mul_one] at hriesz
    refine (lintegral_mono fun v₁ ↦ ?_).trans hriesz
    have hφ_le : φ_out v₁ ≤ ‖v₁ - v‖⁻¹ := by
      dsimp only [φ_out]; split_ifs
      · rw [norm_sub_rev]
      · exact inv_nonneg.mpr (norm_nonneg _)
    rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α (h.measurable_time_slice τ)
      (h.measurable_time_slice τ) (h.nonneg τ hτ.1) (h.nonneg τ hτ.1) v₁,
      ENNReal.ofReal_mul (ENNReal.toReal_nonneg)]
    exact mul_le_mul' ENNReal.ofReal_toReal_le (ENNReal.ofReal_le_ofReal hφ_le)
  obtain ⟨hf_int, hG_int, hy_eq, _, hG_gron⟩ := weighted_mild_evolution h measurable_id
    hφ_out_meas hφ_out_nn ht (by positivity) hinit_out hgain_bd
  have h_out_int : Integrable (fun v₁ ↦ f t v₁ * φ_out v₁) volume := hf_int t ⟨ht, le_rfl⟩
  have h_out_bd : (∫ v₁, f t v₁ * φ_out v₁) ≤ (8 + C₀) * ‖v‖⁻¹ := by
    let h₁ : ℝ → ℝ := fun _ ↦ Real.pi * ‖v‖ / 2
    have hh₁_cont : ContinuousOn h₁ (Icc 0 t) := continuousOn_const
    have hh₁_nn : ∀ τ ∈ Icc 0 t, 0 ≤ h₁ τ := fun _ _ ↦ by dsimp only [h₁]; positivity
    have hloss_low : ∀ τ ∈ Icc 0 t, ∀ v₁ : R3, 0 < φ_out v₁ → h₁ τ ≤ lossF (f τ) v₁ := by
      intro τ hτ v₁ hφ_pos
      have hv₁_ge : ‖v‖ / 2 ≤ ‖v₁‖ := by
        dsimp only [φ_out] at hφ_pos; by_contra hlt; simp [hlt] at hφ_pos
      have h_int1 : Integrable (fun w ↦ (1 + ‖w‖) * f τ w) volume :=
        ((h.integrable hτ.1).add (h.integrable_mul_norm hτ.1)).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      calc h₁ τ = Real.pi * (‖v‖ / 2) := by dsimp only [h₁]; ring
        _ ≤ Real.pi * ‖v₁‖ := mul_le_mul_of_nonneg_left hv₁_ge Real.pi_pos.le
        _ ≤ lossF (f τ) v₁ := pi_mul_norm_le_inelasticLossFreq (h.measurable_time_slice τ)
            (h.nonneg τ hτ.1) (h.integral_eq_one h₀ hτ.1)
            (h.integral_mul_coord_eq_zero h₀ hτ.1) h_int1 v₁
    let M : ℝ := 8 * ‖v‖⁻¹
    have hM_nn : 0 ≤ M := by positivity
    have hy0_nn : 0 ≤ ∫ v₁ : R3, f 0 v₁ * φ_out v₁ :=
      integral_nonneg fun v₁ ↦ mul_nonneg (h.nonneg 0 le_rfl v₁) (hφ_out_nn v₁)
    have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t), (4 * Real.pi : ℝ) ≤ M * h₁ τ := by
      filter_upwards with _
      dsimp only [M, h₁]; field_simp [hv_pos.ne']; ring_nf; exact le_rfl
    have hgron := gronwall_le_const_add_init_of_integral_ineq ht hM_nn hy0_nn hG_int hy_eq
      hh₁_cont hh₁_nn (hG_gron hh₁_cont hh₁_nn hloss_low) hbd
    simp only [id_eq] at hgron
    have hy0_le : (∫ v₁ : R3, f 0 v₁ * φ_out v₁) ≤ C₀ * ‖v‖⁻¹ := by
      have hid : (fun v₁ ↦ f 0 v₁ * φ_out v₁) = fun v₁ ↦ f₀ v₁ * φ_out v₁ :=
        funext fun v₁ ↦ by simp [h.init]
      rw [hid]
      have hle1 := integral_mono hinit_out (hinit_riesz v).1 fun v₁ ↦ by
        dsimp only [φ_out]; split_ifs
        · exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (h₀.nonneg v₁) (inv_nonneg.mpr (norm_nonneg _))
      have hle2 : C₀ * (1 + ‖v‖)⁻¹ ≤ C₀ * ‖v‖⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_anti₀ hv_pos (by linarith))) hC₀.le
      exact hle1.trans ((hinit_riesz v).2.trans hle2)
    linarith
  have h_in_int : Integrable (fun v₁ ↦ f t v₁ * φ_in v₁) volume := by
    have hφ_in_meas : Measurable φ_in := Measurable.ite hO₁_meas
      (continuous_const.sub continuous_id).norm.measurable.inv measurable_const
    refine ((h.integrable ht).const_mul (2 * ‖v‖⁻¹)).mono'
      ((h.measurable_time_slice t).mul hφ_in_meas).aestronglyMeasurable (ae_of_all _ fun v₁ ↦ ?_)
    have hnn : 0 ≤ φ_in v₁ := by
      dsimp only [φ_in]; split_ifs <;> [exact inv_nonneg.mpr (norm_nonneg _); exact le_rfl]
    rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg t ht v₁) hnn)]
    dsimp only [φ_in]; split_ifs with h1
    · have htri : ‖v‖ ≤ ‖v - v₁‖ + ‖v₁‖ := by simpa [sub_add_cancel] using norm_add_le (v - v₁) v₁
      have hinv : ‖v - v₁‖⁻¹ ≤ 2 * ‖v‖⁻¹ := by
        rw [show 2 * ‖v‖⁻¹ = (‖v‖ / 2)⁻¹ by field_simp [hv_pos.ne']]
        exact inv_anti₀ (by linarith) (by linarith)
      rw [mul_comm (2 * ‖v‖⁻¹)]
      exact mul_le_mul_of_nonneg_left hinv (h.nonneg t ht v₁)
    · rw [mul_zero]; exact mul_nonneg (by positivity) (h.nonneg t ht v₁)
  have h_in_bd : (∫ v₁, f t v₁ * φ_in v₁) ≤ 2 * ‖v‖⁻¹ := by
    have hmono := integral_mono h_in_int ((h.integrable ht).const_mul (2 * ‖v‖⁻¹)) fun v₁ ↦ by
      dsimp only [φ_in]; split_ifs with h1
      · have htri : ‖v‖ ≤ ‖v - v₁‖ + ‖v₁‖ := by simpa [sub_add_cancel] using norm_add_le (v - v₁) v₁
        have hinv : ‖v - v₁‖⁻¹ ≤ 2 * ‖v‖⁻¹ := by
          rw [show 2 * ‖v‖⁻¹ = (‖v‖ / 2)⁻¹ by field_simp [hv_pos.ne']]
          exact inv_anti₀ (by linarith) (by linarith)
        rw [mul_comm (2 * ‖v‖⁻¹)]
        exact mul_le_mul_of_nonneg_left hinv (h.nonneg t ht v₁)
      · rw [mul_zero]; exact mul_nonneg (by positivity) (h.nonneg t ht v₁)
    rw [integral_const_mul, h.integral_eq_one h₀ ht, mul_one] at hmono; exact hmono
  have hsplit : (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) = fun v₁ ↦ f t v₁ * φ_in v₁ + f t v₁ * φ_out v₁ :=
    funext fun v₁ ↦ by
      dsimp only [φ_in, φ_out]; by_cases h1 : ‖v₁‖ < ‖v‖ / 2 <;> simp [h1, not_le]
  refine ⟨hsplit ▸ h_in_int.add h_out_int, ?_⟩
  rw [hsplit, integral_add h_in_int h_out_int]; linarith

/-- Lemma 2.12 part 1: time-uniform `‖v‖⁻¹` Riesz bound away from `v = 0`
under `f₀ ∈ L^∞₀(ℝ³)`. -/
theorem lemma_2_9_away_zero {α : ℝ} (hα0 : 0 < α)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ 0 f₀) :
    ∃ C₁ > 0, ∀ {v : R3}, v ≠ 0 → ∀ t ≥ 0,
      Integrable (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) volume ∧
        (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤ C₁ * ‖v‖⁻¹ :=
  let ⟨C₁, hC₁, hmain⟩ := lemma_2_9_away_zero_of_le (weightedLpNorm_nonneg ⊤ 0 f₀)
  ⟨C₁, hC₁, hmain hα0 h₀ h hf₀_top le_rfl⟩

/-- Uniform-constant Lemma 2.12 part 2: global
`(1 + ‖v‖)⁻¹ min(1 + t, exp(C₃(1/α² - 1)t))` Riesz bound with `C₂, C₃ > 0` depending strictly
on `H_max, L₀_max` (independent of `α, f₀, f`). -/
theorem lemma_2_9_global_of_bounds {H_max L₀_max : ℝ} (hL₀_max : 0 ≤ L₀_max) :
    ∃ C₂ > 0, ∃ C₃ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      MemWeightedLp ⊤ 0 f₀ → weightedLpNorm ⊤ 0 f₀ ≤ L₀_max → boltzmannEntropy f₀ ≤ H_max →
      ∀ v : R3, ∀ t ≥ 0,
        Integrable (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) volume ∧
          (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤
            C₂ * (1 + ‖v‖)⁻¹ * min (1 + t) (Real.exp (C₃ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hloss_u⟩ :=
    inelasticLossFreq_lower_bound_of_entropy_le (H_max := H_max)
  obtain ⟨C₀, hC₀, hinit_u⟩ := lemma_2_8_init_of_le hL₀_max
  obtain ⟨C₁, hC₁, h_away_u⟩ := lemma_2_9_away_zero_of_le hL₀_max
  let C₂ : ℝ := max (2 * (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁)) (2 * C₁)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, c₂, hc₂, fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_top hL₀_le hH_le v t ht ↦ ?_⟩
  have hH₀ : Integrable (fun w ↦ f₀ w * Real.log (f₀ w)) volume :=
    (integrable_mul_log_of_memWeightedLp_top h₀.measurable h₀.nonneg
      h₀.memWeightedLp_one_two hf₀_top).1
  have hloss := hloss_u hα0 hα1 h₀ h hH₀ hH_le
  have hinit_riesz := hinit_u h₀ hf₀_top hL₀_le
  have h_away {w : R3} (hw : w ≠ 0) := h_away_u hα0 h₀ h hf₀_top hL₀_le hw
  let φ : R3 → ℝ := fun v₁ ↦ ‖v - v₁‖⁻¹
  have hφ_meas : Measurable φ := (continuous_const.sub continuous_id).norm.measurable.inv
  have hφ_nn : ∀ v₁, 0 ≤ φ v₁ := fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hgain_bd : ∀ τ ∈ Icc 0 t,
      (∫⁻ v₁, ofR (gainOp α (f τ) (f τ) v₁ * φ v₁) ∂volume) ≤ ofR (4 * Real.pi) := fun τ hτ ↦ by
    have hriesz := lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le hα0
      (h.measurable_time_slice τ).ennreal_ofReal (h.measurable_time_slice τ).ennreal_ofReal v
    have hmass : (∫⁻ w : R3, ofR (f τ w)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable hτ.1)
        (ae_of_all _ (h.nonneg τ hτ.1)), h.integral_eq_one h₀ hτ.1, ENNReal.ofReal_one]
    rw [hmass, mul_one, mul_one] at hriesz
    refine (lintegral_mono fun v₁ ↦ ?_).trans hriesz
    rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α (h.measurable_time_slice τ)
      (h.measurable_time_slice τ) (h.nonneg τ hτ.1) (h.nonneg τ hτ.1) v₁,
      ENNReal.ofReal_mul (ENNReal.toReal_nonneg)]
    simp only [φ, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le (by simp)
  obtain ⟨hf_int, hG_int, hy_eq, hG_le, hG_gron⟩ := weighted_mild_evolution h measurable_id
    hφ_meas hφ_nn ht (by positivity) (hinit_riesz v).1 hgain_bd
  refine ⟨hf_int t ⟨ht, le_rfl⟩, ?_⟩
  rcases le_or_gt ‖v‖ 1 with hv1 | hv1
  · have h1v : (1 : ℝ) ≤ 2 * (1 + ‖v‖)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    have hy_poly : (∫ v₁, f t v₁ * φ v₁) ≤ C₂ * (1 + ‖v‖)⁻¹ * (1 + t) := by
      have hG_bound : (∫ τ in (0 : ℝ)..t, ∫ v₁, collOp α (f τ) (f τ) v₁ * φ v₁) ≤
          4 * Real.pi * t := by
        rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
        refine (setIntegral_mono_ae_restrict hG_int (integrableOn_const (by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hG_le).trans_eq ?_
        rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]
      have hy0_eq : (∫ v₁, f 0 v₁ * φ v₁) = ∫ v₁, f₀ v₁ * φ v₁ :=
        integral_congr_ae (ae_of_all _ fun v₁ ↦ by simp [h.init])
      have hy_t := hy_eq t ⟨ht, le_rfl⟩
      simp only [id_eq] at hy_t
      rw [hy0_eq] at hy_t
      have hC0_le : (∫ v₁, f₀ v₁ * φ v₁) ≤ C₀ :=
        (hinit_riesz v).2.trans (mul_le_of_le_one_right hC₀.le
          (inv_le_one_of_one_le₀ (by linarith [norm_nonneg v])))
      have hC_ge : 2 * max (4 * Real.pi) C₀ ≤ C₂ := by
        have := le_max_left (2 * (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁)) (2 * C₁)
        linarith [show 0 ≤ 4 * Real.pi / c₁ by positivity]
      calc (∫ v₁, f t v₁ * φ v₁) ≤ C₀ + 4 * Real.pi * t := by linarith
        _ ≤ max (4 * Real.pi) C₀ * (1 + t) := by
            have := le_max_left (4 * Real.pi) C₀; have := le_max_right (4 * Real.pi) C₀; nlinarith
        _ ≤ max (4 * Real.pi) C₀ * (2 * (1 + ‖v‖)⁻¹) * (1 + t) := by
            rw [mul_right_comm]
            exact le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) h1v
        _ = (2 * max (4 * Real.pi) C₀) * (1 + ‖v‖)⁻¹ * (1 + t) := by ring
        _ ≤ C₂ * (1 + ‖v‖)⁻¹ * (1 + t) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
              (by linarith)
    have hy_exp : (∫ v₁, f t v₁ * φ v₁) ≤
        C₂ * (1 + ‖v‖)⁻¹ * Real.exp (c₂ * (1 / α ^ 2 - 1) * t) := by
      let h₁ : ℝ → ℝ := fun τ ↦ c₁ * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)
      have hh₁_cont : ContinuousOn h₁ (Icc 0 t) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hh₁_nn : ∀ τ ∈ Icc 0 t, 0 ≤ h₁ τ := fun τ _ ↦ by dsimp only [h₁]; positivity
      have hloss_low : ∀ τ ∈ Icc 0 t, ∀ v₁ : R3, 0 < φ v₁ → h₁ τ ≤ lossF (f τ) v₁ :=
        fun τ hτ v₁ _ ↦ by
          have h1 : h₁ τ ≤ c₁ * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) * (1 + ‖v₁‖) := by
            dsimp only [h₁]; exact le_mul_of_one_le_right (by positivity)
              (by linarith [norm_nonneg v₁])
          exact h1.trans ((le_max_right _ _).trans (hloss τ hτ.1 v₁))
      have hα_nn : 0 ≤ 1 / α ^ 2 - 1 :=
        sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
      let E : ℝ := Real.exp (c₂ * (1 / α ^ 2 - 1) * t)
      have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hc₂.le hα_nn) ht)
      let M : ℝ := (4 * Real.pi / c₁) * E
      have hM_nn : 0 ≤ M := by positivity
      have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t), (4 * Real.pi : ℝ) ≤ M * h₁ τ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        have hexp_ge : Real.exp (-c₂ * (1 / α ^ 2 - 1) * t) ≤
            Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) := Real.exp_le_exp.mpr (by
          have hle := mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hc₂.le hα_nn)
          linarith)
        have hprod_ge : 1 ≤ E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) := by
          calc (1 : ℝ) = E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * t) := by
                dsimp only [E]; rw [← Real.exp_add]; simp
            _ ≤ E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) :=
                mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
        calc (4 * Real.pi : ℝ) = (4 * Real.pi) * 1 := (mul_one _).symm
          _ ≤ (4 * Real.pi) * (E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)) :=
              mul_le_mul_of_nonneg_left hprod_ge (by positivity)
          _ = M * h₁ τ := by dsimp only [M, h₁]; field_simp [hc₁.ne']
      have hy0_nn : 0 ≤ ∫ v₁ : R3, f 0 v₁ * φ v₁ :=
        integral_nonneg fun v₁ ↦ mul_nonneg (h.nonneg 0 le_rfl v₁) (hφ_nn v₁)
      have hgron := gronwall_le_const_add_init_of_integral_ineq ht hM_nn hy0_nn hG_int hy_eq
        hh₁_cont hh₁_nn (hG_gron hh₁_cont hh₁_nn hloss_low) hbd
      simp only [id_eq] at hgron
      have hy0_eq : (∫ v₁, f 0 v₁ * φ v₁) = ∫ v₁, f₀ v₁ * φ v₁ :=
        integral_congr_ae (ae_of_all _ fun v₁ ↦ by simp [h.init])
      rw [hy0_eq] at hgron
      have hC0_le : (∫ v₁, f₀ v₁ * φ v₁) ≤ C₀ :=
        (hinit_riesz v).2.trans (mul_le_of_le_one_right hC₀.le
          (inv_le_one_of_one_le₀ (by linarith [norm_nonneg v])))
      have hC_ge : 2 * (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁) ≤ C₂ := le_max_left _ _
      calc (∫ v₁, f t v₁ * φ v₁) ≤ (4 * Real.pi / c₁) * E + C₀ := by linarith
        _ ≤ (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁) * E := by
            have := le_max_right (4 * Real.pi) C₀; nlinarith
        _ ≤ (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁) * (2 * (1 + ‖v‖)⁻¹) * E := by
            rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) h1v
        _ = (2 * (max (4 * Real.pi) C₀ + 4 * Real.pi / c₁)) * (1 + ‖v‖)⁻¹ * E := by ring
        _ ≤ C₂ * (1 + ‖v‖)⁻¹ * E := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity))
              (by positivity)
    exact (le_min hy_poly hy_exp).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  · have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1; linarith
    have hinv : ‖v‖⁻¹ ≤ 2 * (1 + ‖v‖)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hα_nn : 0 ≤ 1 / α ^ 2 - 1 :=
      sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
    have hmin_ge : 1 ≤ min (1 + t) (Real.exp (c₂ * (1 / α ^ 2 - 1) * t)) :=
      le_min (by linarith) (Real.one_le_exp (mul_nonneg (mul_nonneg hc₂.le hα_nn) ht))
    have hC_ge : 2 * C₁ ≤ C₂ := le_max_right _ _
    calc (∫ v₁, f t v₁ * φ v₁) ≤ C₁ * ‖v‖⁻¹ := (h_away hv0 t ht).2
      _ ≤ C₁ * (2 * (1 + ‖v‖)⁻¹) := mul_le_mul_of_nonneg_left hinv hC₁.le
      _ = (2 * C₁) * (1 + ‖v‖)⁻¹ := by ring
      _ ≤ C₂ * (1 + ‖v‖)⁻¹ := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ ≤ C₂ * (1 + ‖v‖)⁻¹ * min (1 + t) (Real.exp (c₂ * (1 / α ^ 2 - 1) * t)) :=
          le_mul_of_one_le_right (by positivity) hmin_ge

/-- Lemma 2.12 part 2: global `(1 + ‖v‖)⁻¹ min(1 + t, exp(C₃(1/α² - 1)t))`
Riesz bound for all `v ∈ ℝ³` and `t ≥ 0` under `f₀ ∈ L^∞₀(ℝ³)`. -/
theorem lemma_2_9_global {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ 0 f₀) :
    ∃ C₂ > 0, ∃ C₃ > 0, ∀ v : R3, ∀ t ≥ 0,
      Integrable (fun v₁ ↦ f t v₁ * ‖v - v₁‖⁻¹) volume ∧
        (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤
          C₂ * (1 + ‖v‖)⁻¹ * min (1 + t) (Real.exp (C₃ * (1 / α ^ 2 - 1) * t)) :=
  let ⟨C₂, hC₂, C₃, hC₃, hmain⟩ := lemma_2_9_global_of_bounds
    (H_max := boltzmannEntropy f₀) (L₀_max := weightedLpNorm ⊤ 0 f₀) (weightedLpNorm_nonneg ⊤ 0 f₀)
  ⟨C₂, hC₂, C₃, hC₃, hmain hα0 hα1 h₀ h hf₀_top le_rfl le_rfl⟩

/-- Combined Lemma 2.12 for `f₀ ∈ L^∞₀(ℝ³)`. -/
theorem lemma_2_9 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ 0 f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      (∀ {v : R3}, v ≠ 0 → ∀ t > 0,
        (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤ C₁ * ‖v‖⁻¹) ∧
      (∀ v : R3, ∀ t > 0,
        (∫ v₁, f t v₁ * ‖v - v₁‖⁻¹) ≤
          C₂ * (1 + ‖v‖)⁻¹ * min (1 + t) (Real.exp (C₃ * (1 / α ^ 2 - 1) * t))) := by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_2_9_away_zero hα0 h₀ h hf₀_top
  obtain ⟨C₂, hC₂, C₃, hC₃, h2⟩ := lemma_2_9_global hα0 hα1 h₀ h hf₀_top
  exact ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, fun hv t ht ↦ (h1 hv t ht.le).2,
    fun v t ht ↦ (h2 v t ht.le).2⟩

end Papers.arxiv_2406_15077
end
