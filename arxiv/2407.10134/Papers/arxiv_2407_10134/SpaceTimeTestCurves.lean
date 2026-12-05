module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2407_10134.SobolevTools
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Papers.arxiv_2407_10134.EvolutionTools
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Order.Interval

/-!
# Space-Time `C¹` Test Curves and `EvolutionSpace` Integration by Parts

Realizes `C¹` space-time test functions `ψ : ℝ^N × ℝ → ℝ` as weakly differentiable curves in
`W^{1,2}(Ω)` and establishes endpoint-trace integration by parts for bounded weak conservation laws
(`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».continuous_toLp_of_continuous_prod`:
  continuous curve `ℝ → L²(Ω; F)` induced by a continuous function on `ℝ^N × ℝ`.
* `Papers.«arxiv-2407.10134».spaceTime_contDiff_test_curve`:
  `C¹` space-time test curve realization in `W^{1,2}(Ω)` with weak time derivative in `L²(Ω)`.
* `Papers.«arxiv-2407.10134».evolutionSpace_remark_ibp`:
  boundary-term weak formulation for `ψ ∈ C¹` obtained via `TauCeti.EvolutionSpace` integration by
  parts.

## Source correspondence (`main.tex`)

* `\label{cut-off}` (Remark 1, lines 185--202) —
  `spaceTime_contDiff_test_curve`, `evolutionSpace_remark_ibp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Real

section SpaceTimeTestCurves

private lemma isFiniteMeasure_Ioo_curve (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_of_isBounded_curve {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

/-- A continuous function on `ℝ^N × ℝ` induces a continuous curve `ℝ → L²(Ω; F)` whenever `Ω` is
bounded. -/
theorem continuous_toLp_of_continuous_prod {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {Φ : EuclideanSpace ℝ (Fin N) × ℝ → F} (hΦ : Continuous Φ)
    {U : ℝ → Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hU : ∀ t, (U t : _ → F) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ Φ (x, t)) :
    Continuous U := by
  have := isFiniteMeasure_of_isBounded_curve hΩ_bdd
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  set VΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal
  have hVΩ : 0 ≤ VΩ := ENNReal.toReal_nonneg
  set η : ℝ := ε / (2 * Real.sqrt (VΩ + 1))
  obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hΩ_bdd.isCompact_closure.prod
      (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).uniformContinuousOn_of_continuous
      hΦ.continuousOn) η (by positivity)
  refine ⟨min δ' 1, lt_min hδ' zero_lt_one, fun t ht ↦ ?_⟩
  have htIcc : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    have hlt1 : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at hlt1; exact ⟨by linarith, by linarith⟩
  have hint : IntegrableOn (fun x ↦ ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin N))) volume :=
    ((((hΦ.comp (continuous_id.prodMk continuous_const)).sub
      (hΦ.comp (continuous_id.prodMk continuous_const))).norm.pow
      2).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have heq : ∫ x in ↑Ω, ‖(U t - U t₀) x‖ ^ 2 = ∫ x in ↑Ω, ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U t) (U t₀), hU t, hU t₀] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2]
  have hle := setIntegral_mono_on hint (integrableOn_const (C := η ^ 2) hΩ_bdd.measure_lt_top.ne)
    Ω.isOpen.measurableSet fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by rw [← dist_eq_norm]; exact (huc (x, t) ⟨subset_closure hx, htIcc⟩ (x, t₀)
        ⟨subset_closure hx, ⟨by linarith, by linarith⟩⟩
        (by simpa [Prod.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _))).le) 2
  rw [setIntegral_const, Measure.real, smul_eq_mul] at hle
  have hη_sq : VΩ * η ^ 2 ≤ (1 / 4) * ε ^ 2 := by
    have hsq : η ^ 2 = ε ^ 2 / (4 * (VΩ + 1)) := by
      dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hsq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc VΩ * ε ^ 2 ≤ (VΩ + 1) * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 1 / 4 * ε ^ 2 * (4 * (VΩ + 1)) := by ring
  have hsq_lt : ‖U t - U t₀‖ ^ 2 < ε ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, heq]
    exact hle.trans_lt (hη_sq.trans_lt (by linarith [sq_pos_of_pos hε]))
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- Realization of a `C¹` space-time function `ψ : ℝ^N × ℝ → ℝ` as a continuous curve
`Ψ : ℝ → W^{1,2}(Ω)` with continuous `L²(Ω)` weak time derivative `Ψ' = ∂_t ψ`. -/
theorem spaceTime_contDiff_test_curve {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (T : ℝ)
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    ∃ (Ψ : ℝ → TauCeti.W1p volume Ω 2) (Ψ' : ℝ → Lp ℝ 2 μΩ),
      Continuous Ψ ∧ Continuous Ψ' ∧
      (∀ t, (TauCeti.W1p.value (Ψ t) : _ → ℝ) =ᵐ[μΩ] fun x ↦ ψ (x, t)) ∧
      (∀ t, (TauCeti.W1p.gradient (Ψ t) : _ → _) =ᵐ[μΩ]
        fun x ↦ gradient (fun y ↦ ψ (y, t)) x) ∧
      (∀ t, (Ψ' t : _ → ℝ) =ᵐ[μΩ] fun x ↦ deriv (fun s ↦ ψ (x, s)) t) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ TauCeti.W1p.value (Ψ t)) Ψ' 1 := by
  have := isFiniteMeasure_of_isBounded_curve hΩ_bdd
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hdt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      deriv (fun s ↦ ψ (z.1, s)) z.2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ ψ (z.1, s)) z.2) =
        fun z ↦ fderiv ℝ ψ z (0, (1 : ℝ)) := funext fun z ↦
      ((hψ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2
        (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2))).deriv
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))).continuous).comp (hψ.continuous_fderiv one_ne_zero)
  have hgrad_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ ψ (y, z.2)) z.1) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ ψ (y, z.2)) z.1) =
        fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
          ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) :=
      funext fun z ↦ (InnerProductSpace.toDual ℝ _).injective <| by
        ext v
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, z.2))
            ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inl ℝ _ ℝ)) z.1 :=
          (hψ.differentiable one_ne_zero z).hasFDerivAt.comp z.1
            ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
        rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply, h1.fderiv]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((hψ.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  choose Ψ hΨ_val hΨ_grad using fun t : ℝ ↦
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) isOpen_univ (hψ.comp (contDiff_id.prodMk (contDiff_const (c := t)))).contDiffOn
      hΩ_bdd.isCompact_closure subset_closure (subset_univ _)
  have hΨ'_mem_t : ∀ t : ℝ, MemLp (fun x ↦ deriv (fun s ↦ ψ (x, s)) t) 2 μΩ := fun t ↦
    (hdt_cont.comp (continuous_id.prodMk
      continuous_const)).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ_bdd.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  let Ψ' : ℝ → Lp ℝ 2 μΩ := fun t ↦ (hΨ'_mem_t t).toLp _
  have hΨ'_ae : ∀ t, (Ψ' t : _ → ℝ) =ᵐ[μΩ] fun x ↦ deriv (fun s ↦ ψ (x, s)) t :=
    fun t ↦ (hΨ'_mem_t t).coeFn_toLp
  have hΨ_val_cont := continuous_toLp_of_continuous_prod hΩ_bdd hψ.continuous hΨ_val
  have hΨ_grad_cont := continuous_toLp_of_continuous_prod hΩ_bdd hgrad_cont hΨ_grad
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun _ ↦
    TauCeti.W1p.tendsto_iff_value_gradient.mpr ⟨hΨ_val_cont.continuousAt, hΨ_grad_cont.continuousAt⟩
  have hΨ'_cont := continuous_toLp_of_continuous_prod hΩ_bdd hdt_cont hΨ'_ae
  have hΨ_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (Ψ t)) Ψ' 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hloc1 : LocallyIntegrableOn (fun t ↦ TauCeti.W1p.value (Ψ t)) (Ioo 0 T) volume :=
      hΨ_val_cont.locallyIntegrable.locallyIntegrableOn _
    have hloc2 : LocallyIntegrableOn Ψ' (Ioo 0 T) volume :=
      hΨ'_cont.locallyIntegrable.locallyIntegrableOn _
    refine ⟨inferInstance, hloc1, hloc2, fun η ↦ ?_⟩
    apply ext_inner_right ℝ; intro y
    let L : Lp ℝ 2 μΩ →L[ℝ] ℝ := (innerSL ℝ (E := Lp ℝ 2 μΩ)).flip y
    have hld : ∀ t, lineDeriv ℝ (η : ℝ → ℝ) t 1 = deriv (η : ℝ → ℝ) t := fun t ↦ by
      simp [((η.contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasLineDerivAt
        1).lineDeriv]
    have hi1 : ⟪∫ t, lineDeriv ℝ (η : ℝ → ℝ) t 1 • TauCeti.W1p.value (Ψ t), y⟫_ℝ =
        ∫ t, deriv (η : ℝ → ℝ) t * ⟪TauCeti.W1p.value (Ψ t), y⟫_ℝ := by
      have hcomm :=
        L.integral_comp_comm (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc1 η 1)
      refine hcomm.symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
      simp only [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left, hld]
    have hi2 : ⟪-∫ t, (η : ℝ → ℝ) t • Ψ' t, y⟫_ℝ = -∫ t, (η : ℝ → ℝ) t * ⟪Ψ' t, y⟫_ℝ := by
      rw [inner_neg_left]
      have hcomm := L.integral_comp_comm (η.integrable_smul hloc2)
      refine congrArg Neg.neg (hcomm.symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_)))
      simp only [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left]
    rw [hi1, hi2]
    let f : ℝ → ℝ := fun t ↦ ⟪TauCeti.W1p.value (Ψ t), y⟫_ℝ
    let f' : ℝ → ℝ := fun t ↦ ⟪Ψ' t, y⟫_ℝ
    have hf_deriv : ∀ t₀, HasDerivAt f (f' t₀) t₀ := fun t₀ ↦ by
      obtain ⟨M, hM⟩ := (hΩ_bdd.isCompact_closure.prod
        (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).exists_bound_of_continuousOn
        hdt_cont.continuousOn
      obtain ⟨B, hB⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
        (hψ.continuous.comp (continuous_id.prodMk (continuous_const (y := t₀)))).continuousOn
      have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μΩ)
        (F := fun t x ↦ ψ (x, t) * (y : _ → ℝ) x)
        (F' := fun t x ↦ deriv (fun s ↦ ψ (x, s)) t * (y : _ → ℝ) x)
        (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun x ↦ max M 0 * |(y : _ → ℝ) x|)
        (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
        (.of_forall fun _ ↦ (hψ.continuous.comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable y))
        ((((Lp.memLp y).integrable one_le_two).norm.const_mul (max B 0)).mono'
          ((hψ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable y))
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((hB x (subset_closure hx)).trans (le_max_left _ _))
              (abs_nonneg _)))
        ((hdt_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable y))
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx t ht ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((hM (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _))
            (abs_nonneg _))
        (((Lp.memLp y).integrable one_le_two).norm.const_mul (max M 0))
        (.of_forall fun x t _ ↦ ((((hψ.differentiable one_ne_zero)
          (x, t)).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t x)
            (hasDerivAt_id' t))).differentiableAt.hasDerivAt).mul_const _)
      refine (hmain.2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      · dsimp only [f']
        rw [L2.inner_def (Ψ' t₀) y]
        exact (integral_congr_ae ((hΨ'_ae t₀).mono fun x hx ↦ by
          simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])).symm
      · dsimp only [f]
        rw [L2.inner_def (TauCeti.W1p.value (Ψ t)) y]
        exact integral_congr_ae ((hΨ_val t).mono fun x hx ↦ by
          simp only [RCLike.inner_apply, conj_trivial, hx, Function.comp_def, id_eq, mul_comm])
    have hfw := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume)
      (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩)
      ((hΨ_val_cont.inner (continuous_const (y := y))).locallyIntegrable.locallyIntegrableOn _)
      ((hΨ'_cont.inner (continuous_const (y := y))).locallyIntegrable.locallyIntegrableOn _)
      fun t _ ↦ ((hf_deriv t).hasFDerivAt.hasLineDerivAt 1).congr_deriv
        (by rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul])
    have hwid := hfw.integral_lineDeriv_smul_eq_neg_integral_smul η
    refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ by rw [hld, smul_eq_mul]))
      (hwid.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun _ ↦ smul_eq_mul _ _))))
  exact ⟨Ψ, Ψ', hΨ_cont, hΨ'_cont, hΨ_val, hΨ_grad, hΨ'_ae, hΨ_wd⟩

private lemma l2_inner_eq_integral_mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (f g : Lp ℝ 2 (volume.restrict Ω)) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : (g : _ → ℝ) =ᵐ[volume.restrict Ω] φ) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, (f : _ → ℝ) x * φ x := by
  rw [L2.inner_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])

private lemma l2_inner_vec_eq_integral {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (f g : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume.restrict Ω))
    {φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : (g : _ → _) =ᵐ[volume.restrict Ω] φ) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, inner ℝ (f x) (φ x) := by
  rw [L2.inner_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx, real_inner_comm])

/-- `EvolutionSpace` integration by parts for a bounded nonnegative trajectory against any `C¹`
space-time test function `ψ : ℝ^N × ℝ → ℝ`, exposing the endpoint traces at `t = 0` and `t = T`. -/
theorem evolutionSpace_remark_ibp {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1)
    {U : TauCeti.EvolutionSpace (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T}
    (hU_val : TauCeti.EvolutionSpace.value U = hc.toLp c)
    (hU_dt : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p volume Ω 2,
      TauCeti.EvolutionSpace.timeDeriv U t v =
        ⟪sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t),
          TauCeti.W1p.gradient v⟫_ℝ)
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let wU := TauCeti.EvolutionSpace.toContinuousMap hT U
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (wU ⟨T, right_mem_Icc.mpr hT.le⟩ : _ → ℝ) x * ψ (x, T)) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (wU ⟨0, left_mem_Icc.mpr hT.le⟩ : _ → ℝ) x * ψ (x, 0)) -
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c t) x * deriv (fun s ↦ ψ (x, s)) t) -
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
        (gradient (fun y ↦ ψ (y, t)) x)) = 0 := by
  have := isFiniteMeasure_Ioo_curve T
  have := isFiniteMeasure_of_isBounded_curve hΩ.isBounded
  have hΨ_ex := spaceTime_contDiff_test_curve hΩ.isBounded T hψ
  obtain ⟨Ψ, Ψ', hΨ_cont, hΨ'_cont, hΨ_val, hΨ_grad, hΨ'_ae, hΨ_wd⟩ := hΨ_ex
  let Φ_cont : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
    ⟨fun t ↦ TauCeti.W1p.value (Ψ t), by
      have h : Continuous (fun t : Icc 0 T ↦
          (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (Ψ t)) :=
        (TauCeti.W1p.valueL.continuous.comp hΨ_cont).comp continuous_subtype_val
      simpa only [TauCeti.W1p.valueL_apply] using h⟩
  have hΨ_mem : MemLp Ψ 2 (volume.restrict (Ioo 0 T)) :=
    hΨ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo 0 T)) :=
    hΨ'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hΨ_ae : (fun t ↦ TauCeti.W1p.value (Ψ t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Φ_cont (projIcc 0 T hT.le t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change _ = TauCeti.W1p.value (Ψ (projIcc 0 T hT.le t))
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
  have hΨ_wdL : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (Ψ t)) Ψ' 1 :=
    hΨ_wd.congr_ae (.of_forall fun t ↦ (TauCeti.W1p.valueL_apply (Ψ t)).symm)
  have hΨ_aeL : (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (Ψ t))
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ Φ_cont (projIcc 0 T hT.le t) :=
    hΨ_ae.mono fun t ht ↦ (TauCeti.W1p.valueL_apply (Ψ t)).trans ht
  have hbd (t : ℝ) (ht : t ∈ Icc 0 T) :
      ⟪TauCeti.EvolutionSpace.toContinuousMap hT U ⟨t, ht⟩, Φ_cont ⟨t, ht⟩⟫_ℝ =
      ∫ x in ↑Ω, (TauCeti.EvolutionSpace.toContinuousMap hT U ⟨t, ht⟩ : _ → ℝ) x * ψ (x, t) :=
    l2_inner_eq_integral_mul _ _ (hΨ_val t)
  have hlhs :
      (∫ t in Ioo 0 T, TauCeti.EvolutionSpace.timeDeriv U t (Ψ t)) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          (gradient (fun y ↦ ψ (y, t)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hU_dt, hc_bd] with t ht1 hct
    rw [ht1 (Ψ t), l2_inner_vec_eq_integral _ _ (hΨ_grad t)]
    refine integral_congr_ae ?_
    filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one hct (m t)] with x hJx
    rw [hJx]
  have hrhs :
      (∫ t in Ioo 0 T,
        ⟪Ψ' t, (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          (TauCeti.EvolutionSpace.value U t)⟫_ℝ) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω, TauCeti.W1p.value (c t) x * deriv (fun s ↦ ψ (x, s)) t := by
    refine integral_congr_ae ?_
    filter_upwards [hc.coeFn_toLp] with t ht2
    rw [real_inner_comm, hU_val, ht2, TauCeti.W1p.valueL_apply]
    exact l2_inner_eq_integral_mul _ _ (hΨ'_ae t)
  exact evolutionSpace_ibp_of_hasWeakLineDerivOn
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) hT U (Φ_cont := Φ_cont)
    hΨ_mem hΨ'_mem hΨ_wdL hΨ_aeL
    (hbd T (right_mem_Icc.mpr hT.le)) (hbd 0 (left_mem_Icc.mpr hT.le)) hlhs hrhs

end SpaceTimeTestCurves

end Papers.arxiv_2407_10134
