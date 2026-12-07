module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.InhomogeneousKato

import all Papers.arxiv_2408_15705.InhomogeneousKato
import all Papers.arxiv_2408_15705.InhomogeneousLinear
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Inhomogeneous Linear Well-Posedness in Kato Space (`Theorem th:KatoSou`)

This module extends the classical inhomogeneous solution, boundary trace, and Kato smoothing
operators from `D(A) × classicalForcingSubmodule` to `H × L¹(0, T; X₀)` (`arXiv:2408.15705v2`,
Section 2, Theorem `th:KatoSou` and `\eqref{eq:KatoSou}`):

1. **Continuous linear extension operators**: `inhomStateTrajCLM`, `inhomKatoCLM`,
   `inhomTraceUxRCLM`, `inhomTraceZ1RCLM`, and `inhomTraceVx0RCLM` via `ContinuousLinearMap.extend`.
2. **Compatibility, Dirichlet traces, and Bochner–Duhamel representation**:
   `inhomKatoCLM_traj_eq`, `inhomStateTrajCLM_zero_right`, `inhomKatoCLM_zero_right`,
   `inhomKatoCLM_isZeroBoundary`, `hsInhomDuhamelState`,
   `inhomStateTrajCLM_apply_eq_bochnerDuhamel`, `inhomStateTrajCLM_eq_duhamel_of_ae_eq`, and
   `inhomStateTrajCLM_eq_of_isInhomogeneousMildSolution`.
3. **Theorem `th:KatoSou` (`\eqref{eq:KatoSou}`) and inhomogeneous energy dissipation**:
   `norm_inhomStateTrajCLM_le`, `norm_sq_inhomTraces_le`, `norm_inhomKatoCLM_le`,
   `inhomogeneous_kato_wellPosedness`, and `totalEnergy_inhomStateTraj_sub_le`.

## Main declarations

* `Papers.«arxiv-2408.15705».inhomStateTrajCLM`, `Papers.«arxiv-2408.15705».inhomKatoCLM`,
  `Papers.«arxiv-2408.15705».inhomTraceUxRCLM`, `Papers.«arxiv-2408.15705».inhomTraceZ1RCLM`,
  `Papers.«arxiv-2408.15705».inhomTraceVx0RCLM`: continuous linear inhomogeneous solution and
  boundary trace operators on `H × L¹(0, T; X₀)`.
* `Papers.«arxiv-2408.15705».hsInhomDuhamelState`,
  `Papers.«arxiv-2408.15705».inhomStateTrajCLM_apply_eq_bochnerDuhamel`,
  `Papers.«arxiv-2408.15705».inhomStateTrajCLM_eq_duhamel_of_ae_eq`,
  `Papers.«arxiv-2408.15705».inhomStateTrajCLM_eq_of_isInhomogeneousMildSolution`: Bochner–Duhamel
  variation-of-constants representation and uniqueness for mild solutions.
* `Papers.«arxiv-2408.15705».inhomogeneous_kato_wellPosedness`: Theorem `th:KatoSou`
  (`\eqref{eq:KatoSou}`).
* `Papers.«arxiv-2408.15705».totalEnergy_inhomStateTraj_sub_le`: inhomogeneous energy dissipation
  inequality on `[0, T]`.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 2, Theorem `th:KatoSou` (`\label{eq:KatoSou}`, `main.tex:421–431`, `436–468`).

-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Bochner–Duhamel state formula and classical representation lemmas -/

section BochnerDuhamelHelpers

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private lemma ae_restrict_Ioc_of_ae_restrict_Ioo {T t : ℝ} (ht : t ≤ T) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Ioo 0 T), P s) : ∀ᵐ s ∂volume.restrict (Ioc 0 t), P s := by
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht) hP

omit [Fact (0 < L)] in
private lemma norm_spatialPairCLM_le (U : HirotaSatsumaState L β h) :
    ‖HirotaSatsumaState.spatialPairCLM U‖ ≤ ‖U‖ := by
  rw [HirotaSatsumaState.spatialPairCLM_apply]
  have hsq : ‖SpatialPairL2.mkPair U.u U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    linarith [mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖U.z‖)]
  nlinarith [norm_nonneg (SpatialPairL2.mkPair U.u U.v), norm_nonneg U]

private lemma norm_duhamel_integrand_le (t s : ℝ) (y : SpatialPairL2 L) :
    ‖(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t - s)
        (HirotaSatsumaState.ofSpatialPairCLM y)‖ ≤ ‖y‖ := by
  let S := hsSemigroup L α β h hcond
  refine ((S.toStronglyContinuousSemigroup.realOperator (t - s)).le_opNorm _).trans ?_
  rw [HirotaSatsumaState.norm_ofSpatialPairCLM]
  exact mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real (t - s))

/-- Bochner–Duhamel variation-of-constants state formula
`U(t) = S(t) U₀ + ∫₀ᵗ S(t - s) (f(s), 0) ds` for `U₀ ∈ H` and `f ∈ L¹(0, T; X₀)`. -/
def hsInhomDuhamelState {T : ℝ} (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    HirotaSatsumaState L β h :=
  ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀) +
    ∫ s in Ioc 0 t, (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t - s)
      (HirotaSatsumaState.ofSpatialPairCLM (f s))

private lemma integrableOn_duhamel_integrand {T : ℝ}
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ≤ T) :
    IntegrableOn
      (fun s ↦ (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t - s)
        (HirotaSatsumaState.ofSpatialPairCLM (f s))) (Ioc 0 t) volume := by
  let S := hsSemigroup L α β h hcond
  have hf_int : IntegrableOn (⇑f) (Ioc 0 t) volume := by
    rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact IntegrableOn.mono_set ((Lp.memLp f).integrable le_rfl) (Ioo_subset_Ioo_right ht)
  have hcont : Continuous fun p : ℝ × SpatialPairL2 L ↦
      S.toStronglyContinuousSemigroup.realOperator (t - p.1)
        (HirotaSatsumaState.ofSpatialPairCLM p.2) :=
    continuousOn_univ.mp <| S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
      ((continuous_const (y := t)).sub continuous_fst).continuousOn
      (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp continuous_snd).continuousOn
  exact hf_int.norm.mono'
    (hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hf_int.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ norm_duhamel_integrand_le L α β h hcond t s (f s))

private def bochnerDuhamelForcingCLM {T : ℝ} (t : Icc 0 T) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) →L[ℝ] HirotaSatsumaState L β h :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s in Ioc 0 t.1,
        (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t.1 - s)
          (HirotaSatsumaState.ofSpatialPairCLM (f s))
      map_add' := fun f g ↦ by
        rw [← integral_add (integrableOn_duhamel_integrand L α β h hcond f t.2.2)
          (integrableOn_duhamel_integrand L α β h hcond g t.2.2)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_Ioc_of_ae_restrict_Ioo t.2.2 (Lp.coeFn_add f g))] with s hs hsI
        rw [hs hsI, Pi.add_apply, map_add, map_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_Ioc_of_ae_restrict_Ioo t.2.2 (Lp.coeFn_smul c f))] with s hs hsI
        rw [hs hsI, Pi.smul_apply, map_smul, map_smul] }
    1 fun f ↦ by
      rw [one_mul]
      have hfn : IntegrableOn (fun s ↦ ‖f s‖) (Ioc 0 t.1) volume := by
        rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        exact IntegrableOn.mono_set ((Lp.memLp f).integrable le_rfl).norm
          (Ioo_subset_Ioo_right t.2.2)
      calc ‖∫ s in Ioc 0 t.1,
              (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t.1 - s)
                (HirotaSatsumaState.ofSpatialPairCLM (f s))‖
          ≤ ∫ s in Ioc 0 t.1,
              ‖(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator (t.1 - s)
                (HirotaSatsumaState.ofSpatialPairCLM (f s))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 t.1, ‖f s‖ :=
            setIntegral_mono_ae (integrableOn_duhamel_integrand L α β h hcond f t.2.2).norm hfn
              (Eventually.of_forall fun s ↦ norm_duhamel_integrand_le L α β h hcond t.1 s (f s))
        _ = ∫ s in Ioo 0 t.1, ‖f s‖ := integral_Ioc_eq_integral_Ioo
        _ ≤ ∫ s in Ioo 0 T, ‖f s‖ :=
            setIntegral_mono_set ((Lp.memLp f).integrable le_rfl).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right t.2.2 h)
        _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm

private lemma continuous_hsInhomDuhamelState {T : ℝ} (t : Icc 0 T) :
    Continuous fun p :
        HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) ↦
      hsInhomDuhamelState L α β h hcond p.1 p.2 t.1 :=
  (((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1).continuous.comp
    continuous_fst).add ((bochnerDuhamelForcingCLM L α β h hcond t).continuous.comp continuous_snd)

private lemma classicalInhomCurve_eq_duhamel
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomCurve hcond U₀ f t =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.duhamel
        (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f.toFun s))
        (U₀ : HirotaSatsumaState L β h) t :=
  (isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f).eq_duhamel
    (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp f.continuous_toFun).continuousOn ht

private lemma classicalInhomCurve_eq_of_toLp_eq {T : ℝ}
    (U₀ : hsGeneratorDomain L α β h) {f₁ f₂ : ClassicalForcing L α β h}
    (hf : classicalForcingToLp L α β h T f₁ = classicalForcingToLp L α β h T f₂)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    classicalInhomCurve hcond U₀ f₁ t = classicalInhomCurve hcond U₀ f₂ t := by
  have hae : f₁.toFun =ᵐ[volume.restrict (Ioo 0 T)] f₂.toFun := by
    filter_upwards [(memLp_classicalForcing L α β h T f₁).coeFn_toLp,
      (memLp_classicalForcing L α β h T f₂).coeFn_toLp, Lp.ext_iff.mp hf] with s h1 h2 h12
    exact h1.symm.trans (h12.trans h2)
  rw [classicalInhomCurve_eq_duhamel L α β h hcond U₀ f₁ ht0,
    classicalInhomCurve_eq_duhamel L α β h hcond U₀ f₂ ht0,
    StronglyContinuousSemigroup.duhamel_apply, StronglyContinuousSemigroup.duhamel_apply]
  congr 1; rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hae)] with s hs hsI
  rw [hs hsI]

private lemma hsInhomDuhamelState_apply_coe {T : ℝ}
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : Icc 0 T) :
    hsInhomDuhamelState L α β h hcond (U₀ : HirotaSatsumaState L β h)
      (classicalForcingToLp L α β h T f) t.1 = classicalInhomCurve hcond U₀ f t.1 := by
  rw [classicalInhomCurve_eq_duhamel L α β h hcond U₀ f t.2.1, hsInhomDuhamelState,
    StronglyContinuousSemigroup.duhamel_apply]
  congr 1; rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
      ((memLp_classicalForcing L α β h T f).coeFn_toLp))] with s hs hsI
  exact congrArg _ (congrArg _ (hs hsI))

private lemma classicalInhomCurve_add
    (U₁ U₂ : hsGeneratorDomain L α β h) (f₁ f₂ : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomCurve hcond (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) t =
      classicalInhomCurve hcond U₁ f₁ t + classicalInhomCurve hcond U₂ f₂ t := by
  have hsum : (fun s ↦ (HirotaSatsumaState.ofSpatialPairCLM
      ((classicalForcingAdd L α β h f₁ f₂).toFun s) : HirotaSatsumaState L β h)) =
      (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f₁.toFun s)) +
      (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f₂.toFun s)) := by
    ext1 s; exact map_add HirotaSatsumaState.ofSpatialPairCLM (f₁.toFun s) (f₂.toFun s)
  rw [classicalInhomCurve_eq_duhamel L α β h hcond (U₁ + U₂) _ ht,
    classicalInhomCurve_eq_duhamel L α β h hcond U₁ f₁ ht,
    classicalInhomCurve_eq_duhamel L α β h hcond U₂ f₂ ht, hsum, Submodule.coe_add]
  exact (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.duhamel_add
    (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp f₁.continuous_toFun).continuousOn
    (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp f₂.continuous_toFun).continuousOn _ _ t

private lemma classicalInhomCurve_smul
    (c : ℝ) (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomCurve hcond (c • U₀) (classicalForcingSmul L α β h c f) t =
      c • classicalInhomCurve hcond U₀ f t := by
  have hsm : (fun s ↦ (HirotaSatsumaState.ofSpatialPairCLM
      ((classicalForcingSmul L α β h c f).toFun s) : HirotaSatsumaState L β h)) =
      fun s ↦ c • (HirotaSatsumaState.ofSpatialPairCLM (f.toFun s) : HirotaSatsumaState L β h) := by
    ext1 s; exact map_smul HirotaSatsumaState.ofSpatialPairCLM c (f.toFun s)
  rw [classicalInhomCurve_eq_duhamel L α β h hcond (c • U₀) _ ht,
    classicalInhomCurve_eq_duhamel L α β h hcond U₀ f ht, hsm, Submodule.coe_smul]
  exact (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.duhamel_smul c _ _ t

private lemma classicalInhomTraces_eq_linear_combo
    {U₀ U₁ U₂ : hsGeneratorDomain L α β h} {f₀ f₁ f₂ : ClassicalForcing L α β h} (a b : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hU : classicalInhomCurve hcond U₀ f₀ t =
      a • classicalInhomCurve hcond U₁ f₁ t + b • classicalInhomCurve hcond U₂ f₂ t) :
    classicalInhomUxL hcond U₀ f₀ t =
      a * classicalInhomUxL hcond U₁ f₁ t + b * classicalInhomUxL hcond U₂ f₂ t ∧
    classicalInhomZ1 hcond U₀ f₀ t =
      a * classicalInhomZ1 hcond U₁ f₁ t + b * classicalInhomZ1 hcond U₂ f₂ t ∧
    classicalInhomVx0 hcond U₀ f₀ t =
      a * classicalInhomVx0 hcond U₁ f₁ t + b * classicalInhomVx0 hcond U₂ f₂ t := by
  have hL1 : classicalInhomLiftU hcond U₀ f₀ t =
      a • classicalInhomLiftU hcond U₁ f₁ t + b • classicalInhomLiftU hcond U₂ f₂ t := by
    rw [classicalInhomLiftU_of_nonneg hcond _ _ ht0, classicalInhomLiftU_of_nonneg hcond U₁ f₁ ht0,
      classicalInhomLiftU_of_nonneg hcond U₂ f₂ ht0]
    exact hsLiftU_eq_of_value_eq _ (by
      rw [Wkp.value_add, Wkp.value_smul, Wkp.value_smul, value_hsLiftU, value_hsLiftU, hU]; rfl)
  have hV1 : classicalInhomLiftV hcond U₀ f₀ t =
      a • classicalInhomLiftV hcond U₁ f₁ t + b • classicalInhomLiftV hcond U₂ f₂ t := by
    rw [classicalInhomLiftV_of_nonneg hcond _ _ ht0, classicalInhomLiftV_of_nonneg hcond U₁ f₁ ht0,
      classicalInhomLiftV_of_nonneg hcond U₂ f₂ ht0]
    exact hsLiftV_eq_of_value_eq _ (by
      rw [Wkp.value_add, Wkp.value_smul, Wkp.value_smul, value_hsLiftV, value_hsLiftV, hU]; rfl)
  have hZ1 : classicalInhomLiftZ hcond U₀ f₀ t =
      a • classicalInhomLiftZ hcond U₁ f₁ t + b • classicalInhomLiftZ hcond U₂ f₂ t := by
    rw [classicalInhomLiftZ_of_nonneg hcond _ _ ht0, classicalInhomLiftZ_of_nonneg hcond U₁ f₁ ht0,
      classicalInhomLiftZ_of_nonneg hcond U₂ f₂ ht0]
    exact hsLiftZ_eq_of_value_eq _ (by
      rw [← W1p.valueL_apply, map_add, map_smul, map_smul, W1p.valueL_apply, W1p.valueL_apply,
        value_hsLiftZ, value_hsLiftZ, hU]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [classicalInhomUxL_def, classicalInhomUxL_def, classicalInhomUxL_def, hL1, map_add,
      map_smul, map_smul]; rfl
  · rw [classicalInhomZ1_def, classicalInhomZ1_def, classicalInhomZ1_def, hZ1, map_add, map_smul,
      map_smul]; rfl
  · rw [classicalInhomVx0_def, classicalInhomVx0_def, classicalInhomVx0_def, hV1, map_add,
      map_smul, map_smul]; rfl

private lemma classicalForcingToLp_choose_add {T : ℝ}
    (p q : classicalForcingSubmodule L α β h T) :
    classicalForcingToLp L α β h T (Classical.choose (p + q).2) =
      classicalForcingToLp L α β h T
        (classicalForcingAdd L α β h (Classical.choose p.2) (Classical.choose q.2)) := by
  rw [Classical.choose_spec (p + q).2]
  have hpq : (p + q : classicalForcingSubmodule L α β h T).1 = (p : _) + (q : _) := rfl
  rw [hpq]; apply Lp.ext
  filter_upwards [(memLp_classicalForcing L α β h T
      (classicalForcingAdd L α β h (Classical.choose p.2) (Classical.choose q.2))).coeFn_toLp,
    (memLp_classicalForcing L α β h T (Classical.choose p.2)).coeFn_toLp,
    (memLp_classicalForcing L α β h T (Classical.choose q.2)).coeFn_toLp,
    Lp.coeFn_add (p : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) q,
    Lp.ext_iff.mp (Classical.choose_spec p.2),
    Lp.ext_iff.mp (Classical.choose_spec q.2)] with s h1 h2 h3 hlp2 hp2 hq2
  refine hlp2.trans ?_; rw [Pi.add_apply, ← hp2, ← hq2]
  exact (congrArg₂ (· + ·) h2 h3).trans h1.symm

private lemma classicalForcingToLp_choose_smul {T : ℝ}
    (c : ℝ) (p : classicalForcingSubmodule L α β h T) :
    classicalForcingToLp L α β h T (Classical.choose (c • p).2) =
      classicalForcingToLp L α β h T (classicalForcingSmul L α β h c (Classical.choose p.2)) := by
  rw [Classical.choose_spec (c • p).2]
  have hcp : (c • p : classicalForcingSubmodule L α β h T).1 = c • (p : _) := rfl
  rw [hcp]; apply Lp.ext
  filter_upwards [(memLp_classicalForcing L α β h T
      (classicalForcingSmul L α β h c (Classical.choose p.2))).coeFn_toLp,
    (memLp_classicalForcing L α β h T (Classical.choose p.2)).coeFn_toLp,
    Lp.coeFn_smul c (p : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))),
    Lp.ext_iff.mp (Classical.choose_spec p.2)] with s h1 h2 hlp2 hp2
  refine hlp2.trans ?_; rw [Pi.smul_apply, ← hp2]; exact (congrArg (c • ·) h2).trans h1.symm

end BochnerDuhamelHelpers

/-! ### 2. Continuous linear extension operators and Theorem `th:KatoSou` -/

section InhomogeneousWellPosedness

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ) [Fact (0 < T)]

private def inhomDomEmb :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :=
  (hsGeneratorDomain L α β h).subtypeL.prodMap (classicalForcingSubmodule L α β h T).subtypeL

omit [Fact (0 < T)] in
private lemma denseRange_inhomDomEmb : DenseRange (inhomDomEmb L α β h T) :=
  (dense_hsGeneratorDomain L α β h).denseRange_val.prodMap
    (dense_classicalForcingSubmodule L α β h T).denseRange_val

omit [Fact (0 < T)] in
private lemma isUniformInducing_inhomDomEmb : IsUniformInducing (inhomDomEmb L α β h T) :=
  isUniformEmbedding_subtype_val.isUniformInducing.prod
    isUniformEmbedding_subtype_val.isUniformInducing

private def chooseClassicalForcing
    (g : classicalForcingSubmodule L α β h T) : ClassicalForcing L α β h :=
  Classical.choose g.2

omit [Fact (0 < T)] in
private lemma classicalForcingToLp_chooseClassicalForcing
    (g : classicalForcingSubmodule L α β h T) :
    classicalForcingToLp L α β h T (chooseClassicalForcing L α β h T g) = (g : Lp _ 1 _) :=
  Classical.choose_spec g.2

private def inhomStateTrajDomCLM :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      C(Icc 0 T, HirotaSatsumaState L β h) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ classicalInhomTraj hcond T p.1 (chooseClassicalForcing L α β h T p.2)
      map_add' := fun p q ↦ ContinuousMap.ext fun t ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, classicalInhomTraj_apply]
        exact (classicalInhomCurve_eq_of_toLp_eq L α β h hcond (p.1 + q.1)
          (classicalForcingToLp_choose_add L α β h p.2 q.2) t.2.1 t.2.2).trans
          (classicalInhomCurve_add L α β h hcond p.1 q.1
            (chooseClassicalForcing L α β h T p.2) (chooseClassicalForcing L α β h T q.2) t.2.1)
      map_smul' := fun c p ↦ ContinuousMap.ext fun t ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ContinuousMap.smul_apply,
          classicalInhomTraj_apply]
        exact (classicalInhomCurve_eq_of_toLp_eq L α β h hcond (c • p.1)
          (classicalForcingToLp_choose_smul L α β h c p.2) t.2.1 t.2.2).trans
          (classicalInhomCurve_smul L α β h hcond c p.1
            (chooseClassicalForcing L α β h T p.2) t.2.1) }
    4 fun p ↦ by
      have hb := norm_classicalInhomTraj_le hcond T p.1 (chooseClassicalForcing L α β h T p.2)
      rw [classicalForcingToLp_chooseClassicalForcing] at hb
      have h1 : ‖(p.1 : HirotaSatsumaState L β h)‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
      have h2 : ‖(p.2 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))‖ ≤ ‖p‖ :=
        le_max_right ‖p.1‖ ‖p.2‖
      change ‖classicalInhomTraj hcond T p.1 (chooseClassicalForcing L α β h T p.2)‖ ≤ 4 * ‖p‖
      linarith

private def inhomKatoDomCLM :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ] KatoSpace L T :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ classicalInhomKato hcond T p.1 (chooseClassicalForcing L α β h T p.2)
      map_add' := fun p q ↦ KatoSpace.ext_traj <| ContinuousMap.ext fun t ↦ by
        have htraj := congrArg (fun W ↦ HirotaSatsumaState.spatialPairCLM (W t))
          ((inhomStateTrajDomCLM L α β h hcond T).map_add p q)
        simp only [inhomStateTrajDomCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ContinuousMap.add_apply, classicalInhomTraj_apply,
          KatoSpace.traj_add, classicalInhomKato_traj] at htraj ⊢
        exact htraj.trans (map_add _ _ _)
      map_smul' := fun c p ↦ KatoSpace.ext_traj <| ContinuousMap.ext fun t ↦ by
        have htraj := congrArg (fun W ↦ HirotaSatsumaState.spatialPairCLM (W t))
          ((inhomStateTrajDomCLM L α β h hcond T).map_smul c p)
        simp only [inhomStateTrajDomCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ContinuousMap.smul_apply, classicalInhomTraj_apply,
          KatoSpace.traj_smul, classicalInhomKato_traj, RingHom.id_apply] at htraj ⊢
        exact htraj.trans (map_smul _ _ _) }
    (2 * inhomKatoConst L α β) fun p ↦ by
      have hKpos := inhomKatoConst_pos (Fact.out : 0 < L) (Fact.out : 0 < β) hcond
      have hb := norm_classicalInhomKato_le hcond T p.1 (chooseClassicalForcing L α β h T p.2)
      rw [classicalForcingToLp_chooseClassicalForcing] at hb
      have h1 : ‖(p.1 : HirotaSatsumaState L β h)‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
      have h2 : ‖(p.2 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))‖ ≤ ‖p‖ :=
        le_max_right ‖p.1‖ ‖p.2‖
      change ‖classicalInhomKato hcond T p.1 (chooseClassicalForcing L α β h T p.2)‖ ≤
        (2 * inhomKatoConst L α β) * ‖p‖
      nlinarith

private def mkInhomTraceDomCLM
    (f : hsGeneratorDomain L α β h → ClassicalForcing L α β h → ℝ → ℝ)
    (hf : ∀ U₀ cf, MemLp (f U₀ cf) 2 (volume.restrict (Ioo 0 T)))
    (hcongr : ∀ U₀ f₁ f₂, classicalForcingToLp L α β h T f₁ = classicalForcingToLp L α β h T f₂ →
      ∀ r ∈ Ioo 0 T, f U₀ f₁ r = f U₀ f₂ r)
    (hadd : ∀ U₁ U₂ f₁ f₂, ∀ r ∈ Ioo 0 T,
      f (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) r = f U₁ f₁ r + f U₂ f₂ r)
    (hsmul : ∀ c U₀ cf, ∀ r ∈ Ioo 0 T,
      f (c • U₀) (classicalForcingSmul L α β h c cf) r = c * f U₀ cf r)
    (hsq : ∀ U₀ cf, ‖(hf U₀ cf).toLp (f U₀ cf)‖ ^ 2 ≤
      (5 / (2 * dissipationConst α β)) *
        (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T cf‖) ^ 2) :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (hf p.1 (chooseClassicalForcing L α β h T p.2)).toLp _
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add]; apply Lp.ext
        filter_upwards
          [(hf (p.1 + q.1) (chooseClassicalForcing L α β h T (p.2 + q.2))).coeFn_toLp,
          (hf p.1 (chooseClassicalForcing L α β h T p.2)).coeFn_toLp,
          (hf q.1 (chooseClassicalForcing L α β h T q.2)).coeFn_toLp,
          Lp.coeFn_add ((hf p.1 (chooseClassicalForcing L α β h T p.2)).toLp _)
            ((hf q.1 (chooseClassicalForcing L α β h T q.2)).toLp _),
          ae_restrict_mem measurableSet_Ioo] with r h12 h1 h2 hlp hr
        rw [h12, hlp, Pi.add_apply, h1, h2]
        exact (hcongr (p.1 + q.1) _ _ (classicalForcingToLp_choose_add L α β h p.2 q.2) r hr).trans
          (hadd p.1 q.1 (chooseClassicalForcing L α β h T p.2)
            (chooseClassicalForcing L α β h T q.2) r hr)
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; apply Lp.ext
        filter_upwards
          [(hf (c • p.1) (chooseClassicalForcing L α β h T (c • p.2))).coeFn_toLp,
          (hf p.1 (chooseClassicalForcing L α β h T p.2)).coeFn_toLp,
          Lp.coeFn_smul c ((hf p.1 (chooseClassicalForcing L α β h T p.2)).toLp _),
          ae_restrict_mem measurableSet_Ioo] with r h1 h2 hsm hr
        rw [h1, hsm, Pi.smul_apply, h2, smul_eq_mul]
        exact (hcongr (c • p.1) _ _ (classicalForcingToLp_choose_smul L α β h c p.2) r hr).trans
          (hsmul c p.1 (chooseClassicalForcing L α β h T p.2) r hr) }
    (2 * Real.sqrt (5 / (2 * dissipationConst α β))) fun p ↦ by
      have hKpos := dissipationConst_pos (Fact.out : 0 < β) hcond
      have hbd := hsq p.1 (chooseClassicalForcing L α β h T p.2)
      rw [classicalForcingToLp_chooseClassicalForcing] at hbd
      have h1 : ‖(p.1 : HirotaSatsumaState L β h)‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
      have h2 : ‖(p.2 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))‖ ≤ ‖p‖ :=
        le_max_right ‖p.1‖ ‖p.2‖
      have hsq_p : (‖(p.1 : HirotaSatsumaState L β h)‖ +
          ‖(p.2 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))‖) ^ 2 ≤ (2 * ‖p‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hsq' : ‖(hf p.1 (chooseClassicalForcing L α β h T p.2)).toLp _‖ ^ 2 ≤
          (2 * Real.sqrt (5 / (2 * dissipationConst α β)) * ‖p‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hmul := hbd.trans (mul_le_mul_of_nonneg_left hsq_p (by positivity))
        linarith
      exact le_of_sq_le_sq hsq' (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (norm_nonneg _))

omit [Fact (0 < T)] in
private lemma mkInhomTraceCLM_apply_coe
    (f : hsGeneratorDomain L α β h → ClassicalForcing L α β h → ℝ → ℝ)
    (hf : ∀ U₀ cf, MemLp (f U₀ cf) 2 (volume.restrict (Ioo 0 T)))
    (hcongr : ∀ U₀ f₁ f₂, classicalForcingToLp L α β h T f₁ = classicalForcingToLp L α β h T f₂ →
      ∀ r ∈ Ioo 0 T, f U₀ f₁ r = f U₀ f₂ r)
    (hadd : ∀ U₁ U₂ f₁ f₂, ∀ r ∈ Ioo 0 T,
      f (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) r = f U₁ f₁ r + f U₂ f₂ r)
    (hsmul : ∀ c U₀ cf, ∀ r ∈ Ioo 0 T,
      f (c • U₀) (classicalForcingSmul L α β h c cf) r = c * f U₀ cf r)
    (hsq : ∀ U₀ cf, ‖(hf U₀ cf).toLp (f U₀ cf)‖ ^ 2 ≤
      (5 / (2 * dissipationConst α β)) *
        (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T cf‖) ^ 2)
    (U₀ : hsGeneratorDomain L α β h) (cf : ClassicalForcing L α β h) :
    (mkInhomTraceDomCLM L α β h hcond T f hf hcongr hadd hsmul hsq).extend
        (inhomDomEmb L α β h T)
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T cf) =
      (hf U₀ cf).toLp (f U₀ cf) := by
  let g : classicalForcingSubmodule L α β h T := ⟨classicalForcingToLp L α β h T cf, ⟨cf, rfl⟩⟩
  have h0 : ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T cf) =
      inhomDomEmb L α β h T (U₀, g) := rfl
  rw [h0, ContinuousLinearMap.extend_eq _
    (denseRange_inhomDomEmb L α β h T) (isUniformInducing_inhomDomEmb L α β h T) (U₀, g)]
  apply Lp.ext
  filter_upwards [(hf U₀ (chooseClassicalForcing L α β h T g)).coeFn_toLp,
    (hf U₀ cf).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with r h1 h2 hr
  change ((hf U₀ (chooseClassicalForcing L α β h T g)).toLp _) r = _
  rw [h1, h2]
  exact hcongr U₀ _ _ (classicalForcingToLp_chooseClassicalForcing L α β h T g) r hr

omit [Fact (0 < T)] in
private lemma classicalInhomTraces_congr {U₀ : hsGeneratorDomain L α β h}
    {f₁ f₂ : ClassicalForcing L α β h}
    (hf : classicalForcingToLp L α β h T f₁ = classicalForcingToLp L α β h T f₂)
    {r : ℝ} (hr : r ∈ Ioo 0 T) :
    classicalInhomUxL hcond U₀ f₁ r = classicalInhomUxL hcond U₀ f₂ r ∧
    classicalInhomZ1 hcond U₀ f₁ r = classicalInhomZ1 hcond U₀ f₂ r ∧
    classicalInhomVx0 hcond U₀ f₁ r = classicalInhomVx0 hcond U₀ f₂ r := by
  have hU := classicalInhomTraces_eq_linear_combo L α β h hcond (U₀ := U₀) (U₁ := U₀) (U₂ := U₀)
    (f₀ := f₁) (f₁ := f₂) (f₂ := f₂) 1 0 hr.1.le
    (by simpa using classicalInhomCurve_eq_of_toLp_eq L α β h hcond U₀ hf hr.1.le hr.2.le)
  simpa using hU

private lemma classicalInhomTraces_add_pt {U₁ U₂ : hsGeneratorDomain L α β h}
    {f₁ f₂ : ClassicalForcing L α β h} {r : ℝ} (hr : 0 ≤ r) :
    classicalInhomUxL hcond (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) r =
      classicalInhomUxL hcond U₁ f₁ r + classicalInhomUxL hcond U₂ f₂ r ∧
    classicalInhomZ1 hcond (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) r =
      classicalInhomZ1 hcond U₁ f₁ r + classicalInhomZ1 hcond U₂ f₂ r ∧
    classicalInhomVx0 hcond (U₁ + U₂) (classicalForcingAdd L α β h f₁ f₂) r =
      classicalInhomVx0 hcond U₁ f₁ r + classicalInhomVx0 hcond U₂ f₂ r := by
  simpa using classicalInhomTraces_eq_linear_combo L α β h hcond 1 1 hr
    (by simpa using classicalInhomCurve_add L α β h hcond U₁ U₂ f₁ f₂ hr)

private lemma classicalInhomTraces_smul_pt (c : ℝ) {U₀ : hsGeneratorDomain L α β h}
    {cf : ClassicalForcing L α β h} {r : ℝ} (hr : 0 ≤ r) :
    classicalInhomUxL hcond (c • U₀) (classicalForcingSmul L α β h c cf) r =
      c * classicalInhomUxL hcond U₀ cf r ∧
    classicalInhomZ1 hcond (c • U₀) (classicalForcingSmul L α β h c cf) r =
      c * classicalInhomZ1 hcond U₀ cf r ∧
    classicalInhomVx0 hcond (c • U₀) (classicalForcingSmul L α β h c cf) r =
      c * classicalInhomVx0 hcond U₀ cf r := by
  simpa using classicalInhomTraces_eq_linear_combo L α β h hcond (U₂ := U₀) (f₂ := cf) c 0 hr
    (by simpa using classicalInhomCurve_smul L α β h hcond c U₀ cf hr)

private def inhomTraceUxRDomCLM :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkInhomTraceDomCLM L α β h hcond T (fun U₀ cf ↦ classicalInhomUxL hcond U₀ cf)
    (memLp_classicalInhomTraceUx hcond T)
    (fun _ _ _ hf _ hr ↦ (classicalInhomTraces_congr L α β h hcond T hf hr).1)
    (fun _ _ _ _ _ hr ↦ (classicalInhomTraces_add_pt L α β h hcond hr.1.le).1)
    (fun c _ _ _ hr ↦ (classicalInhomTraces_smul_pt L α β h hcond c hr.1.le).1) fun U₀ cf ↦ by
      have hsum := norm_sq_classicalInhomTraces_le hcond T U₀ cf
      linarith [sq_nonneg ‖(memLp_classicalInhomTraceZ1 hcond T U₀ cf).toLp _‖,
        sq_nonneg ‖(memLp_classicalInhomTraceVx0 hcond T U₀ cf).toLp _‖]

private def inhomTraceZ1RDomCLM :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkInhomTraceDomCLM L α β h hcond T (fun U₀ cf ↦ classicalInhomZ1 hcond U₀ cf)
    (memLp_classicalInhomTraceZ1 hcond T)
    (fun _ _ _ hf _ hr ↦ (classicalInhomTraces_congr L α β h hcond T hf hr).2.1)
    (fun _ _ _ _ _ hr ↦ (classicalInhomTraces_add_pt L α β h hcond hr.1.le).2.1)
    (fun c _ _ _ hr ↦ (classicalInhomTraces_smul_pt L α β h hcond c hr.1.le).2.1) fun U₀ cf ↦ by
      have hsum := norm_sq_classicalInhomTraces_le hcond T U₀ cf
      linarith [sq_nonneg ‖(memLp_classicalInhomTraceUx hcond T U₀ cf).toLp _‖,
        sq_nonneg ‖(memLp_classicalInhomTraceVx0 hcond T U₀ cf).toLp _‖]

private def inhomTraceVx0RDomCLM :
    (hsGeneratorDomain L α β h × classicalForcingSubmodule L α β h T) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkInhomTraceDomCLM L α β h hcond T (fun U₀ cf ↦ classicalInhomVx0 hcond U₀ cf)
    (memLp_classicalInhomTraceVx0 hcond T)
    (fun _ _ _ hf _ hr ↦ (classicalInhomTraces_congr L α β h hcond T hf hr).2.2)
    (fun _ _ _ _ _ hr ↦ (classicalInhomTraces_add_pt L α β h hcond hr.1.le).2.2)
    (fun c _ _ _ hr ↦ (classicalInhomTraces_smul_pt L α β h hcond c hr.1.le).2.2) fun U₀ cf ↦ by
      have hsum := norm_sq_classicalInhomTraces_le hcond T U₀ cf
      linarith [sq_nonneg ‖(memLp_classicalInhomTraceUx hcond T U₀ cf).toLp _‖,
        sq_nonneg ‖(memLp_classicalInhomTraceZ1 hcond T U₀ cf).toLp _‖]

/-- Continuous linear full-state solution operator
`H × L¹(0, T; X₀) →L[ℝ] C([0, T], H)` for `\eqref{eq:HS.Sou}` (`Theorem th:KatoSou`). -/
def inhomStateTrajCLM :
    (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) →L[ℝ]
      C(Icc 0 T, HirotaSatsumaState L β h) :=
  (inhomStateTrajDomCLM L α β h hcond T).extend (inhomDomEmb L α β h T)

/-- Continuous linear Kato-space solution operator
`H × L¹(0, T; X₀) →L[ℝ] KatoSpace L T` for `\eqref{eq:HS.Sou}` (`Theorem th:KatoSou`). -/
def inhomKatoCLM :
    (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) →L[ℝ]
      KatoSpace L T :=
  (inhomKatoDomCLM L α β h hcond T).extend (inhomDomEmb L α β h T)

/-- Continuous linear right-boundary trace operator `(U₀, f) ↦ u_x(·, L) ∈ L²(0, T)`. -/
def inhomTraceUxRCLM :
    (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (inhomTraceUxRDomCLM L α β h hcond T).extend (inhomDomEmb L α β h T)

/-- Continuous linear delay-boundary trace operator `(U₀, f) ↦ z(·, 1) ∈ L²(0, T)`. -/
def inhomTraceZ1RCLM :
    (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (inhomTraceZ1RDomCLM L α β h hcond T).extend (inhomDomEmb L α β h T)

/-- Continuous linear left-boundary trace operator `(U₀, f) ↦ v_x(·, 0) ∈ L²(0, T)`. -/
def inhomTraceVx0RCLM :
    (HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (inhomTraceVx0RDomCLM L α β h hcond T).extend (inhomDomEmb L α β h T)

@[simp] theorem inhomStateTrajCLM_apply_coe
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    inhomStateTrajCLM L α β h hcond T
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      classicalInhomTraj hcond T U₀ f := by
  let g : classicalForcingSubmodule L α β h T := ⟨classicalForcingToLp L α β h T f, ⟨f, rfl⟩⟩
  have h0 : ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      inhomDomEmb L α β h T (U₀, g) := rfl
  rw [h0]; unfold inhomStateTrajCLM
  rw [ContinuousLinearMap.extend_eq (inhomStateTrajDomCLM L α β h hcond T)
    (denseRange_inhomDomEmb L α β h T) (isUniformInducing_inhomDomEmb L α β h T) (U₀, g)]
  apply ContinuousMap.ext fun t ↦ ?_
  simp only [inhomStateTrajDomCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, classicalInhomTraj_apply]
  exact classicalInhomCurve_eq_of_toLp_eq L α β h hcond U₀
    (classicalForcingToLp_chooseClassicalForcing L α β h T g) t.2.1 t.2.2

@[simp] theorem inhomKatoCLM_apply_coe
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    inhomKatoCLM L α β h hcond T
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      classicalInhomKato hcond T U₀ f := by
  let g : classicalForcingSubmodule L α β h T := ⟨classicalForcingToLp L α β h T f, ⟨f, rfl⟩⟩
  have h0 : ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      inhomDomEmb L α β h T (U₀, g) := rfl
  rw [h0]; unfold inhomKatoCLM
  rw [ContinuousLinearMap.extend_eq (inhomKatoDomCLM L α β h hcond T)
    (denseRange_inhomDomEmb L α β h T) (isUniformInducing_inhomDomEmb L α β h T) (U₀, g)]
  apply KatoSpace.ext_traj; apply ContinuousMap.ext fun t ↦ ?_
  simp only [inhomKatoDomCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    classicalInhomKato_traj]
  exact congrArg HirotaSatsumaState.spatialPairCLM
    (classicalInhomCurve_eq_of_toLp_eq L α β h hcond U₀
      (classicalForcingToLp_chooseClassicalForcing L α β h T g) t.2.1 t.2.2)

@[simp] theorem inhomTraceUxRCLM_apply_coe
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    inhomTraceUxRCLM L α β h hcond T
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      (memLp_classicalInhomTraceUx hcond T U₀ f).toLp _ :=
  mkInhomTraceCLM_apply_coe L α β h hcond T _ _ _ _ _ _ U₀ f

@[simp] theorem inhomTraceZ1RCLM_apply_coe
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    inhomTraceZ1RCLM L α β h hcond T
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      (memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _ :=
  mkInhomTraceCLM_apply_coe L α β h hcond T _ _ _ _ _ _ U₀ f

@[simp] theorem inhomTraceVx0RCLM_apply_coe
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    inhomTraceVx0RCLM L α β h hcond T
        ((U₀ : HirotaSatsumaState L β h), classicalForcingToLp L α β h T f) =
      (memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _ :=
  mkInhomTraceCLM_apply_coe L α β h hcond T _ _ _ _ _ _ U₀ f

omit [Fact (0 < T)] in
private lemma denseRange_inhomDom_induction {P : HirotaSatsumaState L β h ×
      Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) → Prop}
    (U₀ : HirotaSatsumaState L β h) (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    (hclosed : IsClosed {q | P q})
    (hdom : ∀ (U : hsGeneratorDomain L α β h) (cf : ClassicalForcing L α β h),
      P ((U : HirotaSatsumaState L β h), classicalForcingToLp L α β h T cf)) :
    P (U₀, f) :=
  (denseRange_inhomDomEmb L α β h T).induction_on (U₀, f) hclosed fun p ↦ by
    have hp : inhomDomEmb L α β h T p = ((p.1 : HirotaSatsumaState L β h),
        classicalForcingToLp L α β h T (chooseClassicalForcing L α β h T p.2)) :=
      Prod.ext rfl (classicalForcingToLp_chooseClassicalForcing L α β h T p.2).symm
    rw [hp]; exact hdom p.1 (chooseClassicalForcing L α β h T p.2)

private lemma continuous_inhomStateTraj_eval (t : Icc 0 T) :
    Continuous fun q :
        HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) ↦
      inhomStateTrajCLM L α β h hcond T q t := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    (ContinuousMap.evalCLM ℝ t).continuous.comp (inhomStateTrajCLM L α β h hcond T).continuous

/-- Pointwise compatibility between the Kato-space trajectory `(inhomKatoCLM ... (U₀, f)).traj`
and the full-state trajectory `inhomStateTrajCLM ... (U₀, f)` on `[0, T]`. -/
@[simp] theorem inhomKatoCLM_traj_apply
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) (t : Icc 0 T) :
    (inhomKatoCLM L α β h hcond T (U₀, f)).traj t =
      HirotaSatsumaState.spatialPairCLM (inhomStateTrajCLM L α β h hcond T (U₀, f) t) := by
  refine denseRange_inhomDom_induction L α β h T U₀ f (P := fun q ↦
      (inhomKatoCLM L α β h hcond T q).traj t =
        HirotaSatsumaState.spatialPairCLM (inhomStateTrajCLM L α β h hcond T q t))
    (isClosed_eq ?_ (HirotaSatsumaState.spatialPairCLM.continuous.comp
      (continuous_inhomStateTraj_eval L α β h hcond T t))) fun U cf ↦ ?_
  · simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, KatoSpace.trajCLM_apply] using
      ((ContinuousMap.evalCLM ℝ t).continuous.comp KatoSpace.trajCLM.continuous).comp
        (inhomKatoCLM L α β h hcond T).continuous
  · rw [inhomKatoCLM_apply_coe, inhomStateTrajCLM_apply_coe, classicalInhomKato_traj,
      classicalInhomTraj_apply]; rfl

/-- Trajectory-level compatibility `(inhomKatoCLM ... (U₀, f)).traj = spatialPairCLM ∘ U`. -/
theorem inhomKatoCLM_traj_eq
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    (inhomKatoCLM L α β h hcond T (U₀, f)).traj =
      ⟨fun t ↦ HirotaSatsumaState.spatialPairCLM
          (inhomStateTrajCLM L α β h hcond T (U₀, f) t),
        HirotaSatsumaState.spatialPairCLM.continuous.comp
          (inhomStateTrajCLM L α β h hcond T (U₀, f)).continuous⟩ :=
  ContinuousMap.ext fun t ↦ inhomKatoCLM_traj_apply L α β h hcond T U₀ f t

/-- At zero forcing `f = 0`, `inhomStateTrajCLM` reduces to the homogeneous semigroup orbit. -/
theorem inhomStateTrajCLM_zero_right
    (U₀ : HirotaSatsumaState L β h) (t : Icc 0 T) :
    inhomStateTrajCLM L α β h hcond T (U₀, 0) t =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1 U₀ := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on
    (p := fun W : HirotaSatsumaState L β h ↦
      inhomStateTrajCLM L α β h hcond T (W, 0) t = S.realOperator t.1 W)
    U₀ (isClosed_eq ((continuous_inhomStateTraj_eval L α β h hcond T t).comp
      (continuous_id.prodMk continuous_const)) (S.realOperator t.1).continuous) fun U ↦ ?_
  have h0 : (0 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) =
      classicalForcingToLp L α β h T (classicalForcingZero L α β h) := by
    apply Lp.ext
    filter_upwards [(memLp_classicalForcing L α β h T (classicalForcingZero L α β h)).coeFn_toLp,
      Lp.coeFn_zero (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))] with s h1 h2
    exact h2.trans ((show (0 : SpatialPairL2 L) = (classicalForcingZero L α β h).toFun s from
      rfl).trans h1.symm)
  rw [h0, inhomStateTrajCLM_apply_coe, classicalInhomTraj_apply,
    classicalInhomCurve_eq_duhamel L α β h hcond U _ t.2.1]
  have hf0 : (fun s ↦ (HirotaSatsumaState.ofSpatialPairCLM
      ((classicalForcingZero L α β h).toFun s) : HirotaSatsumaState L β h)) = 0 := by
    ext1 s; exact map_zero HirotaSatsumaState.ofSpatialPairCLM
  rw [hf0, S.duhamel_zero_forcing]

/-- At zero forcing `f = 0`, `inhomKatoCLM` reduces to `linearKatoCLM`. -/
theorem inhomKatoCLM_zero_right (U₀ : HirotaSatsumaState L β h) :
    inhomKatoCLM L α β h hcond T (U₀, 0) = linearKatoCLM L α β h hcond T U₀ := by
  apply KatoSpace.ext_traj; apply ContinuousMap.ext fun t ↦ ?_
  rw [inhomKatoCLM_traj_apply, inhomStateTrajCLM_zero_right, linearKatoCLM_traj_apply]

/-- Every inhomogeneous Kato-space trajectory `inhomKatoCLM ... (U₀, f)` satisfies homogeneous
Dirichlet boundary conditions `u(t, 0) = u(t, L) = v(t, 0) = v(t, L) = 0` for a.e. `t ∈ (0, T)`. -/
theorem inhomKatoCLM_isZeroBoundary
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    (inhomKatoCLM L α β h hcond T (U₀, f)).IsZeroBoundary := by
  refine denseRange_inhomDom_induction L α β h T U₀ f
    (KatoSpace.isClosed_setOf_isZeroBoundary.preimage (inhomKatoCLM L α β h hcond T).continuous)
    fun U cf ↦ ?_
  rw [inhomKatoCLM_apply_coe]; exact classicalInhomKato_isZeroBoundary hcond T U cf

/-- **Bochner–Duhamel variation-of-constants representation** on `[0, T]` for all initial states
`U₀ ∈ H` and integrable source terms `f ∈ L¹(0, T; X₀)`. -/
theorem inhomStateTrajCLM_apply_eq_bochnerDuhamel
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) (t : Icc 0 T) :
    inhomStateTrajCLM L α β h hcond T (U₀, f) t =
      hsInhomDuhamelState L α β h hcond U₀ f t.1 := by
  refine denseRange_inhomDom_induction L α β h T U₀ f
    (P := fun q ↦ inhomStateTrajCLM L α β h hcond T q t =
      hsInhomDuhamelState L α β h hcond q.1 q.2 t.1)
    (isClosed_eq (continuous_inhomStateTraj_eval L α β h hcond T t)
      (continuous_hsInhomDuhamelState L α β h hcond t)) fun U cf ↦ ?_
  rw [inhomStateTrajCLM_apply_coe, classicalInhomTraj_apply, hsInhomDuhamelState_apply_coe]

/-- When `f ∈ L¹(0, T; X₀)` agrees a.e. on `(0, T)` with `g : ℝ → X₀`,
`inhomStateTrajCLM ... (U₀, f)` coincides on `[0, T]` with
`StronglyContinuousSemigroup.duhamel`. -/
theorem inhomStateTrajCLM_eq_duhamel_of_ae_eq
    (U₀ : HirotaSatsumaState L β h)
    {g : ℝ → SpatialPairL2 L}
    {f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))}
    (hf : ∀ᵐ s ∂volume.restrict (Ioo 0 T), f s = g s) (t : Icc 0 T) :
    inhomStateTrajCLM L α β h hcond T (U₀, f) t =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.duhamel
        (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (g s)) U₀ t.1 := by
  rw [inhomStateTrajCLM_apply_eq_bochnerDuhamel, hsInhomDuhamelState,
    StronglyContinuousSemigroup.duhamel_apply]
  congr 1; rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2) hf)] with s hs hsI
  rw [hs hsI]

/-- Uniqueness on `[0, T]`: under `IsInhomogeneousMildSolution` for forcing `g`,
`inhomStateTrajCLM` coincides on `[0, T]` with the mild solution `U`. -/
theorem inhomStateTrajCLM_eq_of_isInhomogeneousMildSolution
    (U₀ : HirotaSatsumaState L β h)
    {g : ℝ → SpatialPairL2 L}
    {f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))}
    (hf : ∀ᵐ s ∂volume.restrict (Ioo 0 T), f s = g s)
    {U : ℝ → HirotaSatsumaState L β h}
    (hU : IsInhomogeneousMildSolution
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator
      (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (g s)) U₀ U) (t : Icc 0 T) :
    inhomStateTrajCLM L α β h hcond T (U₀, f) t = U t.1 :=
  (inhomStateTrajCLM_eq_duhamel_of_ae_eq L α β h hcond T U₀ hf t).trans
    (hU.eq_duhamel t.2.1).symm

/-- **State estimate `\eqref{eq:KatoSou}_1` (`Theorem th:KatoSou`)**:
`‖U‖_{C([0, T], H)} ≤ 2 (‖U₀‖_H + ‖f‖_{L¹(0, T; X₀)})` for all `(U₀, f) ∈ H × L¹(0, T; X₀)`. -/
theorem norm_inhomStateTrajCLM_le
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    ‖inhomStateTrajCLM L α β h hcond T (U₀, f)‖ ≤ 2 * (‖U₀‖ + ‖f‖) := by
  refine denseRange_inhomDom_induction L α β h T U₀ f (isClosed_le
    (inhomStateTrajCLM L α β h hcond T).continuous.norm
    (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))) fun U cf ↦ ?_
  rw [inhomStateTrajCLM_apply_coe]; exact norm_classicalInhomTraj_le hcond T U cf

/-- **Boundary trace estimate `\eqref{eq:KatoSou}_2` (`Theorem th:KatoSou`)**:
`‖u_x(·, L)‖_{L²(0, T)}² + ‖z(·, 1)‖_{L²(0, T)}² + ‖v_x(·, 0)‖_{L²(0, T)}² ≤
(5 / (2 * dissipationConst α β)) (‖U₀‖_H + ‖f‖_{L¹(0, T; X₀)})²`
for all `(U₀, f) ∈ H × L¹(0, T; X₀)`. -/
theorem norm_sq_inhomTraces_le
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    ‖inhomTraceUxRCLM L α β h hcond T (U₀, f)‖ ^ 2 +
      ‖inhomTraceZ1RCLM L α β h hcond T (U₀, f)‖ ^ 2 +
      ‖inhomTraceVx0RCLM L α β h hcond T (U₀, f)‖ ^ 2 ≤
      (5 / (2 * dissipationConst α β)) * (‖U₀‖ + ‖f‖) ^ 2 := by
  refine denseRange_inhomDom_induction L α β h T U₀ f (P := fun q ↦
      ‖inhomTraceUxRCLM L α β h hcond T q‖ ^ 2 + ‖inhomTraceZ1RCLM L α β h hcond T q‖ ^ 2 +
        ‖inhomTraceVx0RCLM L α β h hcond T q‖ ^ 2 ≤
        (5 / (2 * dissipationConst α β)) * (‖q.1‖ + ‖q.2‖) ^ 2)
    (isClosed_le ((((inhomTraceUxRCLM L α β h hcond T).continuous.norm.pow 2).add
        ((inhomTraceZ1RCLM L α β h hcond T).continuous.norm.pow 2)).add
        ((inhomTraceVx0RCLM L α β h hcond T).continuous.norm.pow 2))
      (continuous_const.mul ((continuous_fst.norm.add continuous_snd.norm).pow 2))) fun U cf ↦ ?_
  rw [inhomTraceUxRCLM_apply_coe, inhomTraceZ1RCLM_apply_coe, inhomTraceVx0RCLM_apply_coe]
  exact norm_sq_classicalInhomTraces_le hcond T U cf

/-- **Kato smoothing estimate `\eqref{eq:KatoSou}_3` (`Theorem th:KatoSou`)**:
`‖(u, v)‖_{Kato} ≤ inhomKatoConst L α β * (‖U₀‖_H + ‖f‖_{L¹(0, T; X₀)})`
for all `(U₀, f) ∈ H × L¹(0, T; X₀)`. -/
theorem norm_inhomKatoCLM_le
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    ‖inhomKatoCLM L α β h hcond T (U₀, f)‖ ≤ inhomKatoConst L α β * (‖U₀‖ + ‖f‖) := by
  refine denseRange_inhomDom_induction L α β h T U₀ f (isClosed_le
    (inhomKatoCLM L α β h hcond T).continuous.norm
    (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))) fun U cf ↦ ?_
  rw [inhomKatoCLM_apply_coe]; exact norm_classicalInhomKato_le hcond T U cf

/-- **Theorem `th:KatoSou` (`\eqref{eq:KatoSou}`, `main.tex:421–431`)**:
under the admissibility condition `IsAdmissibleGain α β`, for every initial state
`U₀ = (u₀, v₀, z₀) ∈ H` and source term `f = (f₁, f₂) ∈ L¹(0, T; X₀)`, the unique mild
Bochner–Duhamel trajectory `U = inhomStateTrajCLM L α β h hcond T (U₀, f) ∈ C([0, T], H)`
satisfies `U(0) = U₀`, has spatial wave component `(u, v) = inhomKatoCLM L α β h hcond T (U₀, f)`
in `KatoSpace L T` with homogeneous Dirichlet boundary traces, and obeys the three a priori
estimates `\eqref{eq:KatoSou}`. -/
theorem inhomogeneous_kato_wellPosedness
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    inhomStateTrajCLM L α β h hcond T (U₀, f)
        ⟨0, left_mem_Icc.2 (Fact.out : 0 < T).le⟩ = U₀ ∧
      (∀ t : Icc 0 T,
        inhomStateTrajCLM L α β h hcond T (U₀, f) t =
          hsInhomDuhamelState L α β h hcond U₀ f t.1) ∧
      (inhomKatoCLM L α β h hcond T (U₀, f)).traj =
        ⟨fun t ↦ HirotaSatsumaState.spatialPairCLM
            (inhomStateTrajCLM L α β h hcond T (U₀, f) t),
          HirotaSatsumaState.spatialPairCLM.continuous.comp
            (inhomStateTrajCLM L α β h hcond T (U₀, f)).continuous⟩ ∧
      (inhomKatoCLM L α β h hcond T (U₀, f)).IsZeroBoundary ∧
      ‖inhomStateTrajCLM L α β h hcond T (U₀, f)‖ ≤ 2 * (‖U₀‖ + ‖f‖) ∧
      ‖inhomTraceUxRCLM L α β h hcond T (U₀, f)‖ ^ 2 +
        ‖inhomTraceZ1RCLM L α β h hcond T (U₀, f)‖ ^ 2 +
        ‖inhomTraceVx0RCLM L α β h hcond T (U₀, f)‖ ^ 2 ≤
        (5 / (2 * dissipationConst α β)) * (‖U₀‖ + ‖f‖) ^ 2 ∧
      ‖inhomKatoCLM L α β h hcond T (U₀, f)‖ ≤ inhomKatoConst L α β * (‖U₀‖ + ‖f‖) :=
  ⟨by rw [inhomStateTrajCLM_apply_eq_bochnerDuhamel, hsInhomDuhamelState]; simp,
   inhomStateTrajCLM_apply_eq_bochnerDuhamel L α β h hcond T U₀ f,
   inhomKatoCLM_traj_eq L α β h hcond T U₀ f,
   inhomKatoCLM_isZeroBoundary L α β h hcond T U₀ f,
   norm_inhomStateTrajCLM_le L α β h hcond T U₀ f,
   norm_sq_inhomTraces_le L α β h hcond T U₀ f,
   norm_inhomKatoCLM_le L α β h hcond T U₀ f⟩

/-! ### 3. Inhomogeneous energy dissipation inequality on `[0, T]` -/

omit [Fact (0 < T)] in
private lemma continuous_setIntegral_sq {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    Continuous fun g : Lp ℝ 2 (volume.restrict (Ioo 0 T)) ↦ ∫ r in Ioo s t, (g r) ^ 2 := by
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun g : Lp ℝ 2 (volume.restrict (Ioo 0 T)) ↦ ‖g - g₀‖) (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using h1.mul (h1.add tendsto_const_nhds :
      Tendsto (fun g ↦ ‖g - g₀‖ + (‖g₀‖ + ‖g₀‖)) (𝓝 g₀) _))
    (fun _ ↦ norm_nonneg _) fun g ↦ ?_
  have hi1 := IntegrableOn.mono_set (Lp.memLp g).integrable_sq (Ioo_subset_Ioo hs ht)
  have hi2 := IntegrableOn.mono_set (Lp.memLp g₀).integrable_sq (Ioo_subset_Ioo hs ht)
  have hprod : IntegrableOn (fun r ↦ |(g - g₀) r| * |(g + g₀) r|) (Ioo 0 T) volume :=
    (Lp.memLp (g - g₀)).abs.integrable_mul (Lp.memLp (g + g₀)).abs
  have hcs2 : (∫ r in Ioo 0 T, |(g - g₀) r| * |(g + g₀) r|) ^ 2 ≤
      (‖g - g₀‖ * ‖g + g₀‖) ^ 2 := by
    have hcs' := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp (g - g₀)).abs (Lp.memLp (g + g₀)).abs
    have he1 : ∫ r in Ioo 0 T, (|(g - g₀) r|) ^ 2 = ‖g - g₀‖ ^ 2 := by
      rw [← setIntegral_sq_eq_norm_sq]; exact integral_congr_ae (ae_of_all _ fun r ↦ sq_abs _)
    have he2 : ∫ r in Ioo 0 T, (|(g + g₀) r|) ^ 2 = ‖g + g₀‖ ^ 2 := by
      rw [← setIntegral_sq_eq_norm_sq]; exact integral_congr_ae (ae_of_all _ fun r ↦ sq_abs _)
    rw [mul_pow, ← he1, ← he2]; simpa only [Pi.abs_apply] using hcs'
  calc ‖(∫ r in Ioo s t, (g r) ^ 2) - (∫ r in Ioo s t, (g₀ r) ^ 2)‖
      = ‖∫ r in Ioo s t, ((g r) ^ 2 - (g₀ r) ^ 2)‖ := by rw [integral_sub hi1 hi2]
    _ ≤ ∫ r in Ioo s t, ‖(g r) ^ 2 - (g₀ r) ^ 2‖ := norm_integral_le_integral_norm _
    _ = ∫ r in Ioo s t, |(g - g₀) r| * |(g + g₀) r| := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) (Lp.coeFn_sub g g₀)),
          (ae_restrict_iff' measurableSet_Ioo).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
            (Lp.coeFn_add g g₀))] with r hsub hadd hrI
        rw [hsub hrI, hadd hrI, Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, ← abs_mul]
        congr 1; ring
    _ ≤ ∫ r in Ioo 0 T, |(g - g₀) r| * |(g + g₀) r| :=
        setIntegral_mono_set hprod (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo hs ht h)
    _ ≤ ‖g - g₀‖ * ‖g + g₀‖ := le_of_sq_le_sq hcs2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖g - g₀‖ * (‖g - g₀‖ + (‖g₀‖ + ‖g₀‖)) := by
        gcongr; have hg : ‖g‖ ≤ ‖g - g₀‖ + ‖g₀‖ := by simpa using norm_add_le (g - g₀) g₀
        linarith [norm_add_le g g₀]

omit [Fact (0 < L)] in
private lemma integrableOn_inhomSourcePairing {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    (W : C(Icc 0 T, HirotaSatsumaState L β h)) :
    IntegrableOn
      (fun r ↦ ⟪f r, HirotaSatsumaState.spatialPairCLM
        (W (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ) (Ioo s t) volume := by
  have hproj : Continuous fun r : ℝ ↦
      HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T (Fact.out : 0 < T).le r)) :=
    HirotaSatsumaState.spatialPairCLM.continuous.comp (W.continuous.comp continuous_projIcc)
  refine (IntegrableOn.mono_set (((Lp.memLp f).integrable le_rfl).norm.mul_const ‖W‖)
    (Ioo_subset_Ioo hs ht)).mono'
    (((Lp.aestronglyMeasurable f).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)).inner
      hproj.aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ?_)
  exact ((Real.norm_eq_abs _).le.trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left
      ((norm_spatialPairCLM_le L β h _).trans (ContinuousMap.norm_coe_le_norm W _))
      (norm_nonneg (f r)))

omit [Fact (0 < L)] in
private lemma isBoundedBilinearMap_inhomSourcePairing {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    IsBoundedBilinearMap ℝ (fun p :
        Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) ×
          C(Icc 0 T, HirotaSatsumaState L β h) ↦
      ∫ r in Ioo s t, ⟪p.1 r, HirotaSatsumaState.spatialPairCLM
        (p.2 (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ) where
  add_left f₁ f₂ W := by
    rw [← integral_add (integrableOn_inhomSourcePairing L β h T hs ht f₁ W)
      (integrableOn_inhomSourcePairing L β h T hs ht f₂ W)]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) (Lp.coeFn_add f₁ f₂))] with
      r hadd hrI
    rw [hadd hrI, Pi.add_apply, inner_add_left]
  smul_left c f W := by
    rw [smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) (Lp.coeFn_smul c f))] with
      r hsm hrI
    rw [hsm hrI, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]
  add_right f W₁ W₂ := by
    rw [← integral_add (integrableOn_inhomSourcePairing L β h T hs ht f W₁)
      (integrableOn_inhomSourcePairing L β h T hs ht f W₂)]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r _ ↦ ?_)
    simp only [ContinuousMap.add_apply, map_add, inner_add_right]
  smul_right c f W := by
    rw [smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r _ ↦ ?_)
    simp only [ContinuousMap.smul_apply, map_smul, inner_smul_right]
  bound := ⟨1, zero_lt_one, fun f W ↦ by
    rw [one_mul]
    calc ‖∫ r in Ioo s t, ⟪f r, HirotaSatsumaState.spatialPairCLM
            (W (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ‖
        ≤ ∫ r in Ioo s t, ‖⟪f r, HirotaSatsumaState.spatialPairCLM
            (W (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioo s t, ‖f r‖ * ‖W‖ :=
          setIntegral_mono_ae (integrableOn_inhomSourcePairing L β h T hs ht f W).norm
            (IntegrableOn.mono_set (((Lp.memLp f).integrable le_rfl).norm.mul_const ‖W‖)
              (Ioo_subset_Ioo hs ht))
            (Eventually.of_forall fun r ↦ ((Real.norm_eq_abs _).le.trans
              (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left
                ((norm_spatialPairCLM_le L β h _).trans (ContinuousMap.norm_coe_le_norm W _))
                (norm_nonneg (f r))))
      _ = (∫ r in Ioo s t, ‖f r‖) * ‖W‖ := MeasureTheory.integral_mul_const _ _
      _ ≤ (∫ r in Ioo 0 T, ‖f r‖) * ‖W‖ :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set ((Lp.memLp f).integrable le_rfl).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo hs ht h))
            (norm_nonneg _)
      _ = ‖f‖ * ‖W‖ := by rw [L1.norm_eq_integral_norm]⟩

omit [Fact (0 < T)] in
private lemma classicalInhom_traces_sum_eq {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (U₀ : hsGeneratorDomain L α β h) (fp : ClassicalForcing L α β h) :
    (∫ r in Ioo s t, ((memLp_classicalInhomTraceUx hcond T U₀ fp).toLp _ r) ^ 2) +
      (∫ r in Ioo s t, ((memLp_classicalInhomTraceZ1 hcond T U₀ fp).toLp _ r) ^ 2) +
      (∫ r in Ioo s t, ((memLp_classicalInhomTraceVx0 hcond T U₀ fp).toLp _ r) ^ 2) =
      ∫ r in Ioo s t, ((classicalInhomUxL hcond U₀ fp r) ^ 2 +
        (classicalInhomZ1 hcond U₀ fp r) ^ 2 + (classicalInhomVx0 hcond U₀ fp r) ^ 2) := by
  have hcongr (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
      ∫ r in Ioo s t, (hg.toLp g r) ^ 2 = ∫ r in Ioo s t, (g r) ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) hg.coeFn_toLp)] with r hr hrI
    rw [hr hrI]
  have hi1 := IntegrableOn.mono_set (memLp_classicalInhomTraceUx hcond T U₀ fp).integrable_sq
    (Ioo_subset_Ioo hs ht)
  have hi2 := IntegrableOn.mono_set (memLp_classicalInhomTraceZ1 hcond T U₀ fp).integrable_sq
    (Ioo_subset_Ioo hs ht)
  have hi3 := IntegrableOn.mono_set (memLp_classicalInhomTraceVx0 hcond T U₀ fp).integrable_sq
    (Ioo_subset_Ioo hs ht)
  rw [hcongr _ (memLp_classicalInhomTraceUx hcond T U₀ fp),
    hcongr _ (memLp_classicalInhomTraceZ1 hcond T U₀ fp),
    hcongr _ (memLp_classicalInhomTraceVx0 hcond T U₀ fp), ← integral_add hi1 hi2]
  exact (integral_add (hi1.add hi2) hi3).symm

private lemma continuous_totalEnergy_inhomStateTraj_eval (τ : Icc 0 T) :
    Continuous fun q :
        HirotaSatsumaState L β h × Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) ↦
      HirotaSatsumaState.totalEnergy (inhomStateTrajCLM L α β h hcond T q τ) :=
  (continuous_const.mul ((continuous_inhomStateTraj_eval L α β h hcond T τ).norm.pow 2)).congr
    fun _ ↦ (HirotaSatsumaState.totalEnergy_eq_half_norm_sq _).symm

/-- **Inhomogeneous energy dissipation inequality** on `[s, t] ⊆ [0, T]` for all
`(U₀, f) ∈ H × L¹(0, T; X₀)`:
`E(U(t)) - E(U(s)) + K_{α,β} ∫_s^t (u_x(r, L)² + z(r, 1)² + v_x(r, 0)²) dr ≤
∫_s^t ⟪f(r), (u(r), v(r))⟫_{X₀} dr`. -/
theorem totalEnergy_inhomStateTraj_sub_le
    (U₀ : HirotaSatsumaState L β h)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    HirotaSatsumaState.totalEnergy
        (inhomStateTrajCLM L α β h hcond T (U₀, f) ⟨t, hs.trans hst, ht⟩) -
      HirotaSatsumaState.totalEnergy
        (inhomStateTrajCLM L α β h hcond T (U₀, f) ⟨s, hs, hst.trans ht⟩) +
      dissipationConst α β *
        ((∫ r in Ioo s t, (inhomTraceUxRCLM L α β h hcond T (U₀, f) r) ^ 2) +
          (∫ r in Ioo s t, (inhomTraceZ1RCLM L α β h hcond T (U₀, f) r) ^ 2) +
          (∫ r in Ioo s t, (inhomTraceVx0RCLM L α β h hcond T (U₀, f) r) ^ 2)) ≤
      ∫ r in Ioo s t, ⟪f r, HirotaSatsumaState.spatialPairCLM
        (inhomStateTrajCLM L α β h hcond T (U₀, f)
          (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ := by
  let hT : 0 < T := Fact.out
  refine denseRange_inhomDom_induction L α β h T U₀ f (P := fun q ↦
      HirotaSatsumaState.totalEnergy
          (inhomStateTrajCLM L α β h hcond T q ⟨t, hs.trans hst, ht⟩) -
        HirotaSatsumaState.totalEnergy
          (inhomStateTrajCLM L α β h hcond T q ⟨s, hs, hst.trans ht⟩) +
        dissipationConst α β *
          ((∫ r in Ioo s t, (inhomTraceUxRCLM L α β h hcond T q r) ^ 2) +
            (∫ r in Ioo s t, (inhomTraceZ1RCLM L α β h hcond T q r) ^ 2) +
            (∫ r in Ioo s t, (inhomTraceVx0RCLM L α β h hcond T q r) ^ 2)) ≤
        ∫ r in Ioo s t, ⟪q.2 r, HirotaSatsumaState.spatialPairCLM
          (inhomStateTrajCLM L α β h hcond T q (Set.projIcc 0 T hT.le r))⟫_ℝ)
    (isClosed_le ?_ ?_) fun U fp ↦ ?_
  · exact ((continuous_totalEnergy_inhomStateTraj_eval L α β h hcond T ⟨t, hs.trans hst, ht⟩).sub
        (continuous_totalEnergy_inhomStateTraj_eval L α β h hcond T ⟨s, hs, hst.trans ht⟩)).add
      (continuous_const.mul
        ((((continuous_setIntegral_sq T hs ht).comp
          (inhomTraceUxRCLM L α β h hcond T).continuous).add
          ((continuous_setIntegral_sq T hs ht).comp
            (inhomTraceZ1RCLM L α β h hcond T).continuous)).add
          ((continuous_setIntegral_sq T hs ht).comp
            (inhomTraceVx0RCLM L α β h hcond T).continuous)))
  · exact (isBoundedBilinearMap_inhomSourcePairing L β h T hs ht).continuous.comp
      (continuous_snd.prodMk (inhomStateTrajCLM L α β h hcond T).continuous)
  · rw [inhomStateTrajCLM_apply_coe, inhomTraceUxRCLM_apply_coe,
      inhomTraceZ1RCLM_apply_coe, inhomTraceVx0RCLM_apply_coe]
    simp only [classicalInhomTraj_apply]
    have heqR : ∫ r in Ioo s t, ⟪(classicalForcingToLp L α β h T fp) r,
          HirotaSatsumaState.spatialPairCLM
            (classicalInhomCurve hcond U fp (Set.projIcc 0 T hT.le r))⟫_ℝ =
        ∫ r in Ioo s t, ⟪fp.toFun r,
          HirotaSatsumaState.spatialPairCLM (classicalInhomCurve hcond U fp r)⟫_ℝ := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
          ((memLp_classicalForcing L α β h T fp).coeFn_toLp))] with r hr hrI
      change ⟪((memLp_classicalForcing L α β h T fp).toLp fp.toFun) r, _⟫_ℝ = _
      rw [hr hrI, Set.projIcc_of_mem hT.le ⟨hs.trans hrI.1.le, hrI.2.le.trans ht⟩]
    have heqL := classicalInhom_traces_sum_eq L α β h hcond T hs ht U fp
    have heqE := totalEnergy_classicalInhomCurve_sub_le hcond U fp hs hst
    calc HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp t) -
          HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp s) +
          dissipationConst α β *
            ((∫ r in Ioo s t, ((memLp_classicalInhomTraceUx hcond T U fp).toLp _ r) ^ 2) +
              (∫ r in Ioo s t, ((memLp_classicalInhomTraceZ1 hcond T U fp).toLp _ r) ^ 2) +
              (∫ r in Ioo s t, ((memLp_classicalInhomTraceVx0 hcond T U fp).toLp _ r) ^ 2))
        = (HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp t) +
            dissipationConst α β *
              ∫ r in Ioo s t, ((classicalInhomUxL hcond U fp r) ^ 2 +
                (classicalInhomZ1 hcond U fp r) ^ 2 + (classicalInhomVx0 hcond U fp r) ^ 2)) -
            HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp s) := by
          rw [heqL]; ring
      _ ≤ (HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp s) +
            ∫ r in Ioo s t, ⟪fp.toFun r,
              HirotaSatsumaState.spatialPairCLM (classicalInhomCurve hcond U fp r)⟫_ℝ) -
            HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U fp s) :=
          sub_le_sub_right heqE _
      _ = ∫ r in Ioo s t, ⟪(classicalForcingToLp L α β h T fp) r,
            HirotaSatsumaState.spatialPairCLM
              (classicalInhomCurve hcond U fp (Set.projIcc 0 T hT.le r))⟫_ℝ :=
          (add_sub_cancel_left _ _).trans heqR.symm

end InhomogeneousWellPosedness

end Papers.arxiv_2408_15705

end
