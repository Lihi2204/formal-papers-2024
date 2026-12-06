module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On boundedness of
   Hausdorff-type operators on Sobolev spaces", arXiv:2406.10668v1,
   https://arxiv.org/abs/2406.10668v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10668.IsometryRigidity

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Pointwise Evaluation of Bochner Integrals and `Lᵖ` Boundedness

Formalizes Lemma 2 and Corollary 4 of A. R. Mirotin's *On boundedness of
Hausdorff-type operators on Sobolev spaces* (`arXiv:2406.10668v1`):

- `Papers.arxiv_2406_10668.tendsto_subseq_ae_of_tendsto_lp`: Riesz's theorem that convergence in
  `Lᵖ(Ω, ν; ℂ)` (`1 ≤ p ≤ ∞`) yields `ν`-a.e. convergence along a subsequence.
- `Papers.arxiv_2406_10668.bochner_integral_Lp_apply_ae`: for `1 ≤ p < ∞`, a Bochner
  integrable map `H : T → Lᵖ(Ω, ν; ℂ)`, and a jointly measurable representative `F : T → Ω → ℂ`
  with `F u =ᵐ[ν] H u` for `μ`-a.e. `u`, `((B) ∫ u, H u ∂μ)(x) = ∫ u, F(u, x) ∂μ` for `ν`-a.e.
  `x ∈ Ω`.
- `Papers.arxiv_2406_10668.bochner_integral_banach_function_space_ae`,
  `Papers.arxiv_2406_10668.bochner_integral_banach_function_space_loc_ae`, and
  `Papers.arxiv_2406_10668.bochner_integral_pointwise_banach_space_ae`: Lemma 2,
  extending pointwise a.e. evaluation of Bochner integrals to Banach spaces continuously embedded
  into `Lᵖ(Ω, ν; ℂ)`, locally embedded into `L^{p_k}(E_k, ν)`, or with continuous point
  evaluations.
- `Papers.arxiv_2406_10668.aestronglyMeasurable_compIsoLp`: strong `μ`-measurability of
  `u ↦ f ∘ A(u)` in `Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`) for a measurable family of domain isometries.
- `Papers.arxiv_2406_10668.hausdorffLpOp`, `norm_hausdorffLpOp_le`, and `hausdorffLpOp_apply_ae`:
  Corollary 4, proving boundedness of `ℋ_{μ, Φ, A}` on `Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`) with operator
  norm `‖ℋ_{μ, Φ, A}‖_{Lᵖ → Lᵖ} ≤ ‖Φ‖_{L¹(μ)}`.

## Main declarations

- `Papers.arxiv_2406_10668.tendsto_subseq_ae_of_tendsto_lp`
- `Papers.arxiv_2406_10668.bochner_integral_Lp_apply_ae`
- `Papers.arxiv_2406_10668.bochner_integral_banach_function_space_ae`
- `Papers.arxiv_2406_10668.bochner_integral_banach_function_space_loc_ae`
- `Papers.arxiv_2406_10668.bochner_integral_pointwise_banach_space_ae`
- `Papers.arxiv_2406_10668.aestronglyMeasurable_compIsoLp`
- `Papers.arxiv_2406_10668.hausdorffLpOp`
- `Papers.arxiv_2406_10668.norm_hausdorffLpOp_le`
- `Papers.arxiv_2406_10668.hausdorffLpOp_apply_ae`

## Source correspondence

Corresponds to `arXiv:2406.10668v1`, Section 2: Lemma 2 and Corollary 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_10668

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Lemma 2: Pointwise Evaluation of Bochner Integrals in Function Spaces -/

section BochnerEval

variable {T Ω' : Type*} [MeasurableSpace T] [MeasurableSpace Ω']
  {μ : Measure T} {ν : Measure Ω'}

/-- **Riesz subsequence theorem (Lemma 2(a))**: norm convergence in `Lᵖ(Ω', ν; ℂ)` (`1 ≤ p ≤ ∞`)
implies `ν`-a.e. pointwise convergence along a strictly increasing subsequence. -/
theorem tendsto_subseq_ae_of_tendsto_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℕ → Lp ℂ p ν} {g₀ : Lp ℂ p ν} (hg : Tendsto g atTop (nhds g₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ν, Tendsto (fun k ↦ g (φ k) x) atTop (nhds (g₀ x)) :=
  (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae

private theorem setIntegral_lp_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Set Ω') (hE_fin : ν E < ∞) (g : Lp ℂ p ν) :
    ∫ x in E, ‖g x‖ ∂ν ≤ ((ν E).toReal ^ (1 - 1 / p.toReal)) * ‖g‖ := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE_fin⟩
  have hg_mem : MemLp g p (ν.restrict E) := (Lp.memLp g).restrict E
  have h1 : eLpNorm g 1 (ν.restrict E) ≤
      eLpNorm g p (ν.restrict E) * (ν.restrict E Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hg_mem.aestronglyMeasurable
  have hp_le : eLpNorm g p (ν.restrict E) ≤ eLpNorm g p ν := eLpNorm_restrict_le g p ν E
  have hmul : eLpNorm g 1 (ν.restrict E) ≤
      eLpNorm g p ν * (ν E) ^ (1 - 1 / p.toReal) := by
    refine h1.trans ?_
    have huniv : ν.restrict E Set.univ = ν E := Measure.restrict_apply_univ E
    rw [huniv, one_div_one]
    exact mul_le_mul_of_nonneg_right hp_le zero_le
  have htoReal : (eLpNorm g 1 (ν.restrict E)).toReal ≤
      ‖g‖ * (ν E).toReal ^ (1 - 1 / p.toReal) := by
    have hne1 : eLpNorm g p ν ≠ ∞ := Lp.eLpNorm_ne_top g
    have hne2 : (ν E) ^ (1 - 1 / p.toReal) ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ hE_fin.ne
      by_cases hp_top : p = ∞
      · subst hp_top
        norm_num
      · have hp1 : (1 : ℝ) ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)
        linarith
    calc (eLpNorm g 1 (ν.restrict E)).toReal
        ≤ (eLpNorm g p ν * (ν E) ^ (1 - 1 / p.toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hmul
      _ = (eLpNorm g p ν).toReal * ((ν E) ^ (1 - 1 / p.toReal)).toReal := ENNReal.toReal_mul
      _ = ‖g‖ * (ν E).toReal ^ (1 - 1 / p.toReal) := by
          rw [← Lp.norm_def, ENNReal.toReal_rpow]
  have hint_eq : ∫ x in E, ‖g x‖ ∂ν = (eLpNorm g 1 (ν.restrict E)).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm (hg_mem.integrable (Fact.out : 1 ≤ p)),
      ← eLpNorm_one_eq_lintegral_eNorm]
    exact hg_mem.aestronglyMeasurable
  rw [hint_eq]
  linarith [mul_comm ‖g‖ ((ν E).toReal ^ (1 - 1 / p.toReal))]

private def setIntegralLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Set Ω') (hE_fin : ν E < ∞) : Lp ℂ p ν →L[ℂ] ℂ :=
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE_fin⟩
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x in E, g x ∂ν
      map_add' := fun g₁ g₂ ↦ by
        have h1 : IntegrableOn g₁ E ν := ((Lp.memLp g₁).restrict E).integrable (Fact.out : 1 ≤ p)
        have h2 : IntegrableOn g₂ E ν := ((Lp.memLp g₂).restrict E).integrable (Fact.out : 1 ≤ p)
        calc ∫ x in E, (g₁ + g₂) x ∂ν
            = ∫ x in E, (g₁ x + g₂ x) ∂ν :=
              integral_congr_ae ((ae_restrict_of_ae (Lp.coeFn_add g₁ g₂)).mono fun _ hx ↦ hx)
          _ = ∫ x in E, g₁ x ∂ν + ∫ x in E, g₂ x ∂ν := integral_add h1 h2
      map_smul' := fun c g ↦ by
        calc ∫ x in E, (c • g) x ∂ν
            = ∫ x in E, c • g x ∂ν :=
              integral_congr_ae ((ae_restrict_of_ae (Lp.coeFn_smul c g)).mono fun _ hx ↦ hx)
          _ = c • ∫ x in E, g x ∂ν := integral_smul c _ }
    ((ν E).toReal ^ (1 - 1 / p.toReal))
    (fun g ↦ (norm_integral_le_integral_norm _).trans (setIntegral_lp_norm_le E hE_fin g))

private theorem prod_integrable_of_ae_lp [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Set Ω') (hE_fin : ν E < ∞) {F : T → Ω' → ℂ} {H : T → Lp ℂ p ν}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hFH : ∀ᵐ u ∂μ, (fun x ↦ F u x) =ᵐ[ν] H u) (hH : Integrable H μ) :
    Integrable (Function.uncurry F) (μ.prod (ν.restrict E)) := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE_fin⟩
  have hF_meas_E : AEStronglyMeasurable (Function.uncurry F) (μ.prod (ν.restrict E)) :=
    hF_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨hF_meas_E, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun z ↦ ‖Function.uncurry F z‖ₑ) hF_meas_E.eNorm]
  let C_E : ℝ := (ν E).toReal ^ (1 - 1 / p.toReal)
  have hC_E : 0 ≤ C_E := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hinner : ∀ᵐ u ∂μ, ∫⁻ x, ‖F u x‖ₑ ∂(ν.restrict E) ≤ ENNReal.ofReal (C_E * ‖H u‖) := by
    filter_upwards [hFH] with u hu
    have huE : (fun x ↦ F u x) =ᵐ[ν.restrict E] H u := ae_restrict_of_ae hu
    have hint_Hu : Integrable (H u : Ω' → ℂ) (ν.restrict E) :=
      ((Lp.memLp (H u)).restrict E).integrable (Fact.out : 1 ≤ p)
    calc ∫⁻ x, ‖F u x‖ₑ ∂(ν.restrict E)
        = ∫⁻ x, ‖(H u) x‖ₑ ∂(ν.restrict E) :=
          lintegral_congr_ae (huE.mono fun x hx ↦ by simp [hx])
      _ = ENNReal.ofReal (∫ x in E, ‖(H u) x‖ ∂ν) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hint_Hu).symm
      _ ≤ ENNReal.ofReal (C_E * ‖H u‖) :=
          ENNReal.ofReal_le_ofReal (setIntegral_lp_norm_le E hE_fin (H u))
  change ∫⁻ u, ∫⁻ x, ‖F u x‖ₑ ∂(ν.restrict E) ∂μ < ∞
  refine (lintegral_mono_ae hinner).trans_lt ?_
  have hint_rhs : Integrable (fun u ↦ C_E * ‖H u‖) μ := hH.norm.const_mul C_E
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun u ↦ mul_nonneg hC_E (norm_nonneg _))]
  exact ENNReal.ofReal_lt_top

private theorem sigmaFinite_restrict_biUnion {ι : Type*} (S : Set ι) (hS : S.Countable)
    (U : ι → Set Ω') (hW_meas : MeasurableSet (⋃ i ∈ S, U i))
    (hU_sf : ∀ i ∈ S, SigmaFinite (ν.restrict (U i))) :
    SigmaFinite (ν.restrict (⋃ i ∈ S, U i)) := by
  by_cases hne : S.Nonempty
  · have : Nonempty S := hne.to_subtype
    have : Countable S := hS.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    let W : Set Ω' := ⋃ i ∈ S, U i
    let B : ℕ → Set Ω' := fun m ↦
      let i := (f (Nat.unpair m).1).1
      let j := (Nat.unpair m).2
      have : SigmaFinite (ν.restrict (U i)) := hU_sf _ (f (Nat.unpair m).1).2
      (spanningSets (ν.restrict (U i)) j ∩ U i) ∪ Wᶜ
    refine ⟨⟨⟨B, fun _ ↦ Set.mem_univ _, fun m ↦ ?_, ?_⟩⟩⟩
    · let i := (f (Nat.unpair m).1).1
      let j := (Nat.unpair m).2
      have : SigmaFinite (ν.restrict (U i)) := hU_sf _ (f (Nat.unpair m).1).2
      have hWc0 : (ν.restrict W) Wᶜ = 0 := by
        rw [Measure.restrict_apply hW_meas.compl, Set.compl_inter_self, measure_empty]
      have hle : (ν.restrict W) (B m) ≤ (ν.restrict (U i)) (spanningSets (ν.restrict (U i)) j) := by
        dsimp only [B, i, j]
        calc (ν.restrict W) ((spanningSets (ν.restrict (U i)) j ∩ U i) ∪ Wᶜ)
            ≤ (ν.restrict W) (spanningSets (ν.restrict (U i)) j ∩ U i) + (ν.restrict W) Wᶜ :=
              measure_union_le _ _
          _ = (ν.restrict W) (spanningSets (ν.restrict (U i)) j ∩ U i) := by rw [hWc0, add_zero]
          _ ≤ ν (spanningSets (ν.restrict (U i)) j ∩ U i) := Measure.restrict_apply_le _ _
          _ = (ν.restrict (U i)) (spanningSets (ν.restrict (U i)) j) :=
              (Measure.restrict_apply (measurableSet_spanningSets _ _)).symm
      exact hle.trans_lt (measure_spanningSets_lt_top _ _)
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      by_cases hxW : x ∈ W
      · rcases Set.mem_iUnion.mp hxW with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hi with ⟨hiS, hxU⟩
        obtain ⟨k, hk⟩ := hf ⟨i, hiS⟩
        have := hU_sf i hiS
        have hx_span : x ∈ ⋃ j : ℕ, spanningSets (ν.restrict (U i)) j := by
          rw [iUnion_spanningSets]
          exact Set.mem_univ x
        rcases Set.mem_iUnion.mp hx_span with ⟨j, hxj⟩
        refine Set.mem_iUnion.mpr ⟨Nat.pair k j, Or.inl ?_⟩
        simp only [Nat.unpair_pair, hk]
        exact ⟨hxj, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨0, Or.inr hxW⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
      Measure.restrict_empty]
    infer_instance

/-- **Pointwise a.e. evaluation of Bochner integrals in `Lᵖ(Ω', ν; ℂ)` (`1 ≤ p < ∞`)**: if
`H : T → Lᵖ(Ω', ν; ℂ)` is Bochner integrable and `F : T → Ω' → ℂ` is a jointly measurable
representative with `F u =ᵐ[ν] H u` for `μ`-a.e. `u`, then `((B) ∫ u, H u ∂μ)(x) = ∫ u, F u x ∂μ`
for `ν`-a.e. `x ∈ Ω'`. -/
theorem bochner_integral_Lp_apply_ae [SFinite μ] [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {F : T → Ω' → ℂ} {H : T → Lp ℂ p ν}
    (hF_meas : Measurable (Function.uncurry F))
    (hFH : ∀ᵐ u ∂μ, (fun x ↦ F u x) =ᵐ[ν] H u) (hH : Integrable H μ) :
    ∀ᵐ x ∂ν, ((∫ u, H u ∂μ : Lp ℂ p ν) : Ω' → ℂ) x = ∫ u, F u x ∂μ := by
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let I : Lp ℂ p ν := ∫ u, H u ∂μ
  rcases hH.1.isSeparable_ae_range with ⟨S_range, hS_sep, hH_range⟩
  rcases hS_sep with ⟨D, hD_count, hD_dense⟩
  let D' : Set (Lp ℂ p ν) := insert I D
  have hD'_count : D'.Countable := hD_count.insert I
  let W : Set Ω' := ⋃ g ∈ D',
    ((Lp.memLp g).aefinStronglyMeasurable hp_zero hp_top).sigmaFiniteSet
  have hW_meas : MeasurableSet W :=
    MeasurableSet.biUnion hD'_count fun g _ ↦
      ((Lp.memLp g).aefinStronglyMeasurable hp_zero hp_top).measurableSet
  have hW_sigma : SigmaFinite (ν.restrict W) :=
    sigmaFinite_restrict_biUnion D' hD'_count _ hW_meas
      (fun g _ ↦ ((Lp.memLp g).aefinStronglyMeasurable hp_zero hp_top).sigmaFinite_restrict)
  have hI_compl : (I : Ω' → ℂ) =ᵐ[ν.restrict Wᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.compl_subset_compl.mpr
        (Set.subset_biUnion_of_mem
          (u := fun g ↦ ((Lp.memLp g).aefinStronglyMeasurable hp_zero hp_top).sigmaFiniteSet)
          (Set.mem_insert I D)))
      ((Lp.memLp I).aefinStronglyMeasurable hp_zero hp_top).ae_eq_zero_compl
  have hH_vanish_W : ∀ᵐ u ∂μ, (H u : Ω' → ℂ) =ᵐ[ν.restrict Wᶜ] 0 := by
    filter_upwards [hH_range] with u hu
    have hu_clos : H u ∈ closure D := hD_dense hu
    rw [mem_closure_iff_seq_limit] at hu_clos
    rcases hu_clos with ⟨d, hd_mem, hd_tendsto⟩
    have hd_vanish : ∀ j : ℕ, (d j : Ω' → ℂ) =ᵐ[ν.restrict Wᶜ] 0 := by
      intro j
      have hg_compl :=
        ((Lp.memLp (d j)).aefinStronglyMeasurable hp_zero hp_top).ae_eq_zero_compl
      have hsub_compl : Wᶜ ⊆
          (((Lp.memLp (d j)).aefinStronglyMeasurable hp_zero hp_top).sigmaFiniteSet)ᶜ :=
        Set.compl_subset_compl.mpr
          (Set.subset_biUnion_of_mem
            (u := fun g ↦ ((Lp.memLp g).aefinStronglyMeasurable hp_zero hp_top).sigmaFiniteSet)
            (Set.mem_insert_of_mem I (hd_mem j)))
      exact ae_restrict_of_ae_restrict_of_subset hsub_compl hg_compl
    have heLp0 : eLpNorm (H u : Ω' → ℂ) p (ν.restrict Wᶜ) = 0 := by
      refine le_antisymm ?_ zero_le
      have hnorm : Tendsto (fun j ↦ ‖H u - d j‖) atTop (nhds 0) := by
        have hrev := tendsto_iff_norm_sub_tendsto_zero.mp hd_tendsto
        simpa only [norm_sub_rev] using hrev
      have hcoe :
          Tendsto (fun j : ℕ ↦ ENNReal.ofReal ‖H u - d j‖) atTop (nhds 0) := by
        simpa using ENNReal.tendsto_ofReal hnorm
      refine ge_of_tendsto' hcoe fun j ↦ ?_
      calc eLpNorm (H u : Ω' → ℂ) p (ν.restrict Wᶜ)
          = eLpNorm (fun x ↦ (H u) x - (d j) x) p (ν.restrict Wᶜ) :=
            eLpNorm_congr_ae ((hd_vanish j).mono fun x hx ↦ by simp [hx])
        _ = eLpNorm (H u - d j) p (ν.restrict Wᶜ) :=
            eLpNorm_congr_ae (EventuallyEq.symm (ae_restrict_of_ae (Lp.coeFn_sub (H u) (d j))))
        _ ≤ eLpNorm (H u - d j) p ν := eLpNorm_restrict_le _ p ν Wᶜ
        _ = ENNReal.ofReal ‖H u - d j‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact (eLpNorm_eq_zero_iff hp_zero).mp heLp0
  have hF_vanish_Wc : ∀ᵐ x ∂(ν.restrict Wᶜ), ∫ u, F u x ∂μ = 0 := by
    have hlint0 : ∫⁻ x, ∫⁻ u, ‖Function.uncurry F (u, x)‖ₑ ∂μ ∂(ν.restrict Wᶜ) = 0 := by
      rw [← lintegral_prod_symm (μ := μ) (ν := ν.restrict Wᶜ)
        (fun z : T × Ω' ↦ ‖Function.uncurry F z‖ₑ) hF_meas.eNorm.aemeasurable,
        lintegral_prod _ hF_meas.eNorm.aemeasurable]
      refine (lintegral_eq_zero_iff' hF_meas.eNorm.lintegral_prod_right'.aemeasurable).mpr ?_
      filter_upwards [hFH, hH_vanish_W] with u hu1 hu2
      have hFu : (fun x ↦ F u x) =ᵐ[ν.restrict Wᶜ] 0 :=
        EventuallyEq.trans (ae_restrict_of_ae hu1) hu2
      exact (lintegral_eq_zero_iff' hF_meas.of_uncurry_left.eNorm.aemeasurable).mpr
        (hFu.mono fun x hx ↦ by simp [hx])
    have hae_lint0 : ∀ᵐ x ∂(ν.restrict Wᶜ), ∫⁻ u, ‖F u x‖ₑ ∂μ = 0 :=
      (lintegral_eq_zero_iff' hF_meas.eNorm.lintegral_prod_left'.aemeasurable).mp hlint0
    filter_upwards [hae_lint0] with x hx
    have hae_u : ∀ᵐ u ∂μ, ‖F u x‖ₑ = 0 :=
      (lintegral_eq_zero_iff' hF_meas.of_uncurry_right.eNorm.aemeasurable).mp hx
    have hae_u0 : ∀ᵐ u ∂μ, F u x = 0 := hae_u.mono fun u hu ↦ by simpa using hu
    rw [integral_congr_ae hae_u0, integral_zero]
  have hWc_ae : (I : Ω' → ℂ) =ᵐ[ν.restrict Wᶜ] fun x ↦ ∫ u, F u x ∂μ :=
    hI_compl.trans (EventuallyEq.symm hF_vanish_Wc)
  have hI_int : ∀ s : Set Ω', MeasurableSet s → ν s < ∞ → IntegrableOn (I : Ω' → ℂ) s ν := by
    intro s _ hs_fin
    have : IsFiniteMeasure (ν.restrict s) := ⟨by simpa using hs_fin⟩
    exact ((Lp.memLp I).restrict s).integrable (Fact.out : 1 ≤ p)
  have hF_int : ∀ s : Set Ω', MeasurableSet s → ν s < ∞ →
      IntegrableOn (fun x ↦ ∫ u, F u x ∂μ) s ν := fun s _ hs_fin ↦
    (prod_integrable_of_ae_lp s hs_fin hF_meas.aestronglyMeasurable hFH hH).integral_prod_right
  have hset_eq : ∀ s : Set Ω', MeasurableSet s → ν s < ∞ →
      ∫ x in s, (I : Ω' → ℂ) x ∂ν = ∫ x in s, (∫ u, F u x ∂μ) ∂ν := by
    intro s _ hs_fin
    have hfin_s : IsFiniteMeasure (ν.restrict s) := ⟨by simpa using hs_fin⟩
    have : SFinite (ν.restrict s) := inferInstance
    have hcomm : setIntegralLpCLM s hs_fin I = ∫ u, setIntegralLpCLM s hs_fin (H u) ∂μ :=
      ((setIntegralLpCLM s hs_fin).integral_comp_comm hH).symm
    have hinner_eq : (fun u ↦ setIntegralLpCLM s hs_fin (H u)) =ᵐ[μ]
        fun u ↦ ∫ x in s, F u x ∂ν := by
      filter_upwards [hFH] with u hu
      exact integral_congr_ae (ae_restrict_of_ae hu.symm)
    calc ∫ x in s, (I : Ω' → ℂ) x ∂ν
        = setIntegralLpCLM s hs_fin I := rfl
      _ = ∫ u, setIntegralLpCLM s hs_fin (H u) ∂μ := hcomm
      _ = ∫ u, (∫ x in s, F u x ∂ν) ∂μ := integral_congr_ae hinner_eq
      _ = ∫ x in s, (∫ u, F u x ∂μ) ∂ν :=
          integral_integral_swap
            (prod_integrable_of_ae_lp s hs_fin hF_meas.aestronglyMeasurable hFH hH)
  let E : ℕ → Set Ω' := fun k ↦ spanningSets (ν.restrict W) k ∩ W
  have hEk_ae : ∀ k : ℕ, (I : Ω' → ℂ) =ᵐ[ν.restrict (E k)] fun x ↦ ∫ u, F u x ∂μ := by
    intro k
    have hEk_meas : MeasurableSet (E k) :=
      (measurableSet_spanningSets (ν.restrict W) k).inter hW_meas
    have hEk_fin : ν (E k) < ∞ := by
      rw [← Measure.restrict_apply (measurableSet_spanningSets (ν.restrict W) k)]
      exact measure_spanningSets_lt_top (ν.restrict W) k
    exact ae_eq_restrict_of_forall_setIntegral_eq hI_int hF_int hset_eq hEk_meas hEk_fin.ne
  have hW_ae : (I : Ω' → ℂ) =ᵐ[ν.restrict W] fun x ↦ ∫ u, F u x ∂μ := by
    have hunion : (⋃ k : ℕ, E k) = W := by
      rw [← Set.iUnion_inter, iUnion_spanningSets (ν.restrict W), Set.univ_inter]
    rw [EventuallyEq, ae_restrict_iff' hW_meas]
    have hall : ∀ᵐ x ∂ν, ∀ k : ℕ, x ∈ E k → (I : Ω' → ℂ) x = ∫ u, F u x ∂μ := by
      rw [eventually_countable_forall]
      intro k
      have hEk_meas : MeasurableSet (E k) :=
        (measurableSet_spanningSets (ν.restrict W) k).inter hW_meas
      have hk := hEk_ae k
      rw [EventuallyEq, ae_restrict_iff' hEk_meas] at hk
      exact hk
    filter_upwards [hall] with x hx hxW
    rw [← hunion, Set.mem_iUnion] at hxW
    rcases hxW with ⟨k, hxk⟩
    exact hx k hxk
  exact ae_of_ae_restrict_of_ae_restrict_compl W hW_ae hWc_ae

/-- **Lemma 2**: Let `ℱ` be a Banach space continuously embedded via
`ι : ℱ →L[ℂ] Lᵖ(Ω', ν; ℂ)` (`1 ≤ p < ∞`), `G : T → ℱ` Bochner integrable, and `F : T → Ω' → ℂ`
jointly measurable with `F(u, ·) = ι(G(u))` `ν`-a.e. for `μ`-a.e. `u`. Then for `ν`-a.e. `x ∈ Ω'`,
`ι((B) ∫_T G(u) dμ(u))(x) = ∫_T F(u, x) dμ(u)`. -/
theorem bochner_integral_banach_function_space_ae [SFinite μ] [SFinite ν]
    {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℂ ℱ] [CompleteSpace ℱ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ι : ℱ →L[ℂ] Lp ℂ p ν) {F : T → Ω' → ℂ} {G : T → ℱ}
    (hF_meas : Measurable (Function.uncurry F))
    (hFG : ∀ᵐ u ∂μ, (fun x ↦ F u x) =ᵐ[ν] ι (G u)) (hG : Integrable G μ) :
    ∀ᵐ x ∂ν, (ι (∫ u, G u ∂μ) : Ω' → ℂ) x = ∫ u, F u x ∂μ := by
  have hcomm : ι (∫ u, G u ∂μ) = ∫ u, ι (G u) ∂μ := (ι.integral_comp_comm hG).symm
  filter_upwards [bochner_integral_Lp_apply_ae hp_top hF_meas hFG (ι.integrable_comp hG)] with x hx
  rw [hcomm, hx]

/-- **Lemma 2 (local `Lᵖ` embedding form)**: extends `bochner_integral_banach_function_space_ae`
to any Banach space `ℱ` continuously embedded into `L^{p_k}(E_k, ν)` along a countable measurable
cover `(E_k)_{k ∈ ℕ}` of `Ω'` (for instance `Lᵖ_{loc}`, `W^{1,p}_{loc}`, or weighted spaces). -/
theorem bochner_integral_banach_function_space_loc_ae [SFinite μ] [SFinite ν]
    {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℂ ℱ] [CompleteSpace ℱ]
    (E : ℕ → Set Ω') (hE_meas : ∀ k : ℕ, MeasurableSet (E k))
    (hE_cover : (⋃ k : ℕ, E k) = Set.univ)
    (p : ℕ → ℝ≥0∞) (hp : ∀ k : ℕ, Fact (1 ≤ p k)) (hp_top : ∀ k : ℕ, p k ≠ ∞)
    (ι : ∀ k : ℕ, ℱ →L[ℂ] Lp ℂ (p k) (ν.restrict (E k)))
    (toFun : ℱ → Ω' → ℂ)
    (htoFun : ∀ (k : ℕ) (f : ℱ), toFun f =ᵐ[ν.restrict (E k)] (ι k f : Ω' → ℂ))
    {F : T → Ω' → ℂ} {G : T → ℱ}
    (hF_meas : Measurable (Function.uncurry F))
    (hFG : ∀ k : ℕ, ∀ᵐ u ∂μ, (fun x ↦ F u x) =ᵐ[ν.restrict (E k)] ι k (G u))
    (hG : Integrable G μ) :
    ∀ᵐ x ∂ν, toFun (∫ u, G u ∂μ) x = ∫ u, F u x ∂μ := by
  have hall : ∀ᵐ x ∂ν, ∀ k : ℕ,
      x ∈ E k → toFun (∫ u, G u ∂μ) x = ∫ u, F u x ∂μ := by
    rw [eventually_countable_forall]
    intro k
    have hk := @bochner_integral_banach_function_space_ae T Ω' _ _ μ (ν.restrict (E k)) _ _
      ℱ _ _ _ (p k) (hp k) (hp_top k) (ι k) F G hF_meas (hFG k) hG
    have hk_eq : toFun (∫ u, G u ∂μ) =ᵐ[ν.restrict (E k)] fun x ↦ ∫ u, F u x ∂μ :=
      (htoFun k (∫ u, G u ∂μ)).trans hk
    rw [EventuallyEq, ae_restrict_iff' (hE_meas k)] at hk_eq
    exact hk_eq
  filter_upwards [hall] with x hx
  have hx_mem : x ∈ ⋃ k : ℕ, E k := by
    rw [hE_cover]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hx_mem with ⟨k, hxk⟩
  exact hx k hxk

/-- **Lemma 2 (continuous point-evaluation form)**: for any Banach space `ℱ` of functions on `Ω'`
whose point evaluations `f ↦ toFun f x` are continuous linear functionals for `ν`-a.e. `x`, Bochner
integration commutes with pointwise evaluation `ν`-a.e. -/
theorem bochner_integral_pointwise_banach_space_ae
    {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℂ ℱ] [CompleteSpace ℱ]
    (toFun : ℱ → Ω' → ℂ) (ev : Ω' → ℱ →L[ℂ] ℂ)
    (hev : ∀ᵐ x ∂ν, ∀ f : ℱ, toFun f x = ev x f)
    {G : T → ℱ} (hG : Integrable G μ) :
    ∀ᵐ x ∂ν, toFun (∫ u, G u ∂μ) x = ∫ u, toFun (G u) x ∂μ := by
  filter_upwards [hev] with x hx
  rw [hx (∫ u, G u ∂μ), ← (ev x).integral_comp_comm hG]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ (hx (G u)).symm)

end BochnerEval

/-! ### Strong Measurability of `u ↦ f ∘ A(u)` in `Lᵖ(Ω; ℂ)` and Corollary 4 -/

section LpBoundedness

private def compactTruncAux {n : ℕ} {Ω : Opens (Euclid n)}
    (g : Euclid n → ℂ) (K : Set Ω) (φ : C(Ω, Ω)) (x : Euclid n) : ℂ :=
  @dite _ (x ∈ (Ω : Set (Euclid n))) (Classical.propDecidable _)
    (fun hx ↦ @ite _ ((⟨x, hx⟩ : Ω) ∈ K) (Classical.propDecidable _) (g (φ ⟨x, hx⟩)) 0)
    (fun _ ↦ 0)

private theorem compactTruncAux_eq_indicator {n : ℕ} {Ω : Opens (Euclid n)}
    (g : Euclid n → ℂ) (K : Set Ω) (φ : C(Ω, Ω)) :
    compactTruncAux g K φ = (Subtype.val '' K).indicator (compactTruncAux g K φ) := by
  ext x
  by_cases hxK' : x ∈ (Subtype.val '' K : Set (Euclid n))
  · simp [hxK']
  · rw [Set.indicator_of_notMem hxK']
    dsimp only [compactTruncAux]
    split_ifs with hxΩ hxK
    · exact (hxK' ⟨⟨x, hxΩ⟩, hxK, rfl⟩).elim
    · rfl
    · rfl

private theorem aestronglyMeasurable_compactTruncAux_restrict {n : ℕ} {Ω : Opens (Euclid n)}
    {g : Euclid n → ℂ} (hg : Continuous g) {K : Set Ω} (hK : IsCompact K) (φ : C(Ω, Ω)) :
    AEStronglyMeasurable (compactTruncAux g K φ)
      ((volume.restrict (Ω : Set (Euclid n))).restrict (Subtype.val '' K)) := by
  let K' : Set (Euclid n) := Subtype.val '' K
  have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
  have hK'_meas : MeasurableSet K' := hK'_comp.measurableSet
  have hcont_K : Continuous (fun y : K ↦ g (φ y.1)) :=
    hg.comp (continuous_subtype_val.comp (φ.continuous.comp continuous_subtype_val))
  have hcontOn : ContinuousOn (compactTruncAux g K φ) K' := by
    rw [continuousOn_iff_continuous_domRestrict]
    let toK : K' → K := fun z ↦
      ⟨⟨z.1, by
        rcases z.2 with ⟨y, _, hyz⟩
        rw [← hyz]
        exact y.2⟩,
       by
        rcases z.2 with ⟨y, hyK, hyz⟩
        have heq : (⟨z.1, by rw [← hyz]; exact y.2⟩ : Ω) = y := Subtype.ext hyz.symm
        rwa [heq]⟩
    have htoK_cont : Continuous toK :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have heq : K'.domRestrict (compactTruncAux g K φ) = (fun y : K ↦ g (φ y.1)) ∘ toK := by
      ext z
      rcases z with ⟨x, y, hyK, rfl⟩
      simp [Set.domRestrict_apply, compactTruncAux, toK, hyK]
    rw [heq]
    exact hcont_K.comp htoK_cont
  exact hcontOn.aestronglyMeasurable hK'_meas

private theorem memLp_compactTruncAux {n : ℕ} {Ω : Opens (Euclid n)} (p : ℝ≥0∞)
    {g : Euclid n → ℂ} (hg : Continuous g) {K : Set Ω} (hK : IsCompact K) (φ : C(Ω, Ω)) :
    MemLp (compactTruncAux g K φ) p (volume.restrict (Ω : Set (Euclid n))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let K' : Set (Euclid n) := Subtype.val '' K
  have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
  have hK'_meas : MeasurableSet K' := hK'_comp.measurableSet
  have hK'_fin : volume K' < ∞ := hK'_comp.measure_lt_top
  have : IsFiniteMeasure ((volume.restrict (Ω : Set (Euclid n))).restrict K') :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt hK'_fin⟩
  have hcont_K : Continuous (fun y : K ↦ g (φ y.1)) :=
    hg.comp (continuous_subtype_val.comp (φ.continuous.comp continuous_subtype_val))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_K.continuousOn
  have hmem_K' : MemLp (compactTruncAux g K φ) p
      ((volume.restrict (Ω : Set (Euclid n))).restrict K') := by
    refine MemLp.of_bound (aestronglyMeasurable_compactTruncAux_restrict hg hK φ) M ?_
    rw [ae_restrict_iff' hK'_meas]
    refine Eventually.of_forall fun x hxK' ↦ ?_
    rcases hxK' with ⟨y, hyK, rfl⟩
    have hyΩ : (y : Euclid n) ∈ (Ω : Set (Euclid n)) := y.2
    simp only [compactTruncAux, hyΩ, hyK, ↓reduceDIte, ↓reduceIte]
    exact hM ⟨y, hyK⟩ (Set.mem_univ _)
  rw [MemLp, compactTruncAux_eq_indicator,
    eLpNorm_indicator_eq_eLpNorm_restrict hK'_meas.nullMeasurableSet]
  exact hmem_K'

private def truncLp {n : ℕ} {Ω : Opens (Euclid n)} (p : ℝ≥0∞)
    {g : Euclid n → ℂ} (hg : Continuous g) {K : Set Ω} (hK : IsCompact K) (φ : C(Ω, Ω)) :
    Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  (memLp_compactTruncAux p hg hK φ).toLp (compactTruncAux g K φ)

private theorem continuous_truncLp {n : ℕ} {Ω : Opens (Euclid n)} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Euclid n → ℂ} (hg : Continuous g) {K : Set Ω} (hK : IsCompact K) :
    Continuous (truncLp p hg hK : C(Ω, Ω) → Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let K' : Set (Euclid n) := Subtype.val '' K
  have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
  have hK'_meas : MeasurableSet K' := hK'_comp.measurableSet
  have hK'_fin : volume K' < ∞ := hK'_comp.measure_lt_top
  let gCM : C(Ω, ℂ) := ⟨fun y : Ω ↦ g y.1, hg.comp continuous_subtype_val⟩
  let inclK : C(K, Ω) := ⟨Subtype.val, continuous_subtype_val⟩
  let evalK : C(Ω, Ω) → C(K, ℂ) := fun φ ↦ (gCM.comp φ).comp inclK
  have hevalK_cont : Continuous evalK :=
    (ContinuousMap.continuous_precomp inclK).comp (ContinuousMap.continuous_postcomp gCM)
  let C_K : ℝ := (volume K').toReal ^ (1 / p.toReal)
  have hC_K : 0 ≤ C_K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [continuous_iff_continuousAt]
  intro φ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hev : ∀ᶠ φ in nhds φ₀, dist (evalK φ) (evalK φ₀) < ε / (C_K + 1) :=
    Metric.tendsto_nhds.mp hevalK_cont.continuousAt (ε / (C_K + 1)) (div_pos hε (by linarith))
  filter_upwards [hev] with φ hdist_eval
  rw [dist_eq_norm] at hdist_eval ⊢
  have hdiff_eq : ((truncLp p hg hK φ - truncLp p hg hK φ₀ :
      Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) : Euclid n → ℂ) =ᵐ[volume.restrict
        (Ω : Set (Euclid n))] K'.indicator
          (fun x ↦ compactTruncAux g K φ x - compactTruncAux g K φ₀ x) := by
    filter_upwards [Lp.coeFn_sub (truncLp p hg hK φ) (truncLp p hg hK φ₀),
      (memLp_compactTruncAux p hg hK φ).coeFn_toLp,
      (memLp_compactTruncAux p hg hK φ₀).coeFn_toLp] with x hsub h1 h2
    dsimp only [truncLp] at hsub ⊢
    rw [hsub, Pi.sub_apply, h1, h2]
    by_cases hxK' : x ∈ K'
    · simp [hxK']
    · rw [Set.indicator_of_notMem hxK']
      have h0a : compactTruncAux g K φ x = 0 := by
        rw [compactTruncAux_eq_indicator, Set.indicator_of_notMem hxK']
      have h0b : compactTruncAux g K φ₀ x = 0 := by
        rw [compactTruncAux_eq_indicator, Set.indicator_of_notMem hxK']
      rw [h0a, h0b, sub_zero]
  have heLp_le : eLpNorm (truncLp p hg hK φ - truncLp p hg hK φ₀) p
      (volume.restrict (Ω : Set (Euclid n))) ≤
      ENNReal.ofReal ‖evalK φ - evalK φ₀‖ *
        ((volume.restrict (Ω : Set (Euclid n))).restrict K' Set.univ) ^ (1 / p.toReal) := by
    calc eLpNorm (truncLp p hg hK φ - truncLp p hg hK φ₀) p
          (volume.restrict (Ω : Set (Euclid n)))
        = eLpNorm (K'.indicator (fun x ↦ compactTruncAux g K φ x - compactTruncAux g K φ₀ x)) p
            (volume.restrict (Ω : Set (Euclid n))) := eLpNorm_congr_ae hdiff_eq
      _ = eLpNorm (fun x ↦ compactTruncAux g K φ x - compactTruncAux g K φ₀ x) p
            ((volume.restrict (Ω : Set (Euclid n))).restrict K') :=
          eLpNorm_indicator_eq_eLpNorm_restrict hK'_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal ‖evalK φ - evalK φ₀‖ *
            ((volume.restrict (Ω : Set (Euclid n))).restrict K' Set.univ) ^ (1 / p.toReal) := by
          have hae : AEStronglyMeasurable
              (fun x ↦ compactTruncAux g K φ x - compactTruncAux g K φ₀ x)
              ((volume.restrict (Ω : Set (Euclid n))).restrict K') :=
            (aestronglyMeasurable_compactTruncAux_restrict hg hK φ).sub
              (aestronglyMeasurable_compactTruncAux_restrict hg hK φ₀)
          have hb : ∀ᵐ x ∂((volume.restrict (Ω : Set (Euclid n))).restrict K'),
              ‖compactTruncAux g K φ x - compactTruncAux g K φ₀ x‖ ≤ ‖evalK φ - evalK φ₀‖ := by
            rw [ae_restrict_iff' hK'_meas]
            refine Eventually.of_forall fun x hxK' ↦ ?_
            rcases hxK' with ⟨y, hyK, rfl⟩
            simp only [compactTruncAux, hyK, ↓reduceIte]
            have hy : ‖(evalK φ - evalK φ₀) ⟨y, hyK⟩‖ ≤ ‖evalK φ - evalK φ₀‖ :=
              ContinuousMap.norm_coe_le_norm (evalK φ - evalK φ₀) ⟨y, hyK⟩
            simpa [evalK, gCM, inclK] using hy
          refine (eLpNorm_le_of_ae_bound hae hb).trans_eq ?_
          rw [mul_comm, one_div]
  have huniv_le : (volume.restrict (Ω : Set (Euclid n))).restrict K' Set.univ ≤ volume K' := by
    rw [Measure.restrict_apply_univ]
    exact Measure.restrict_apply_le _ _
  have hnorm_le : ‖truncLp p hg hK φ - truncLp p hg hK φ₀‖ ≤ C_K * ‖evalK φ - evalK φ₀‖ := by
    rw [Lp.norm_def]
    have hmul : eLpNorm (truncLp p hg hK φ - truncLp p hg hK φ₀) p
        (volume.restrict (Ω : Set (Euclid n))) ≤
        ENNReal.ofReal ‖evalK φ - evalK φ₀‖ * (volume K') ^ (1 / p.toReal) :=
      heLp_le.trans (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow huniv_le (by positivity)) zero_le)
    have hne : (volume K') ^ (1 / p.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK'_fin.ne
    calc (eLpNorm (truncLp p hg hK φ - truncLp p hg hK φ₀) p
            (volume.restrict (Ω : Set (Euclid n)))).toReal
        ≤ (ENNReal.ofReal ‖evalK φ - evalK φ₀‖ * (volume K') ^ (1 / p.toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hmul
      _ = ‖evalK φ - evalK φ₀‖ * C_K := by
          dsimp only [C_K]
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_rpow]
      _ = C_K * ‖evalK φ - evalK φ₀‖ := mul_comm _ _
  calc ‖truncLp p hg hK φ - truncLp p hg hK φ₀‖
      ≤ C_K * ‖evalK φ - evalK φ₀‖ := hnorm_le
    _ ≤ C_K * (ε / (C_K + 1)) := mul_le_mul_of_nonneg_left hdist_eval.le hC_K
    _ < (C_K + 1) * (ε / (C_K + 1)) := by
        have hpos : 0 < ε / (C_K + 1) := div_pos hε (by linarith)
        nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem tendsto_truncLp_compIsoLp {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {g : Euclid n → ℂ} (hg : Continuous g)
    (hg_mem : MemLp g p (volume.restrict (Ω : Set (Euclid n))))
    (K : CompactExhaustion Ω) (e : Ω ≃ᵢ Ω) :
    Tendsto (fun m ↦ truncLp p hg (K.isCompact m) (toCompactOpenMap e))
      atTop (nhds (compIsoLp hΩ p e (hg_mem.toLp g))) := by
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  let ν := volume.restrict (Ω : Set (Euclid n))
  let gComp : Euclid n → ℂ := fun x ↦ g (extendAffineIsometry hΩ e x)
  have hgComp_mem : MemLp gComp p ν :=
    hg_mem.comp_measurePreserving (measurePreserving_extendAffineIsometry hΩ e)
  have htarget : compIsoLp hΩ p e (hg_mem.toLp g) = hgComp_mem.toLp gComp := by
    apply Lp.ext
    filter_upwards [compIsoLp_apply_ae hΩ p e (hg_mem.toLp g),
      (measurePreserving_extendAffineIsometry hΩ e).quasiMeasurePreserving.ae hg_mem.coeFn_toLp,
      hgComp_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [htarget]
  dsimp only [truncLp]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hint_dom : Integrable (fun x ↦ ‖gComp x‖ ^ p.toReal) ν :=
    hgComp_mem.integrable_norm_rpow hp_zero hp_top
  have hdom_tendsto : Tendsto (fun m ↦ ∫ x, ‖compactTruncAux g (K m) (toCompactOpenMap e) x -
      gComp x‖ ^ p.toReal ∂ν) atTop (nhds 0) := by
    have hzero_int : ∫ _ : Euclid n, (0 : ℝ) ∂ν = 0 := integral_zero _ _
    rw [← hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖gComp x‖ ^ p.toReal)
      (fun m ↦ (((memLp_compactTruncAux p hg (K.isCompact m)
        (toCompactOpenMap e)).sub hgComp_mem).aestronglyMeasurable.norm.aemeasurable.pow_const
          p.toReal).aestronglyMeasurable)
      hint_dom
      (fun m ↦ ?_)
      (?_)
    · change ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
        ‖‖compactTruncAux g (K m) (toCompactOpenMap e) x - gComp x‖ ^ p.toReal‖ ≤
          ‖gComp x‖ ^ p.toReal
      rw [ae_restrict_iff' (Opens.isOpen Ω).measurableSet]
      refine Eventually.of_forall fun x hxΩ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      simp only [compactTruncAux, hxΩ, ↓reduceDIte, toCompactOpenMap_apply, gComp]
      split_ifs with hxK
      · have heq : ((e ⟨x, hxΩ⟩ : Ω) : Euclid n) = extendAffineIsometry hΩ e x :=
          (extendAffineIsometry_apply hΩ e ⟨x, hxΩ⟩).symm
        rw [heq, sub_self, norm_zero, Real.zero_rpow hp_pos.ne']
        exact Real.rpow_nonneg (norm_nonneg _) _
      · rw [zero_sub, norm_neg]
    · change ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
        Tendsto (fun m ↦ ‖compactTruncAux g (K m) (toCompactOpenMap e) x - gComp x‖ ^ p.toReal)
          atTop (nhds 0)
      rw [ae_restrict_iff' (Opens.isOpen Ω).measurableSet]
      refine Eventually.of_forall fun x hxΩ ↦ ?_
      have hunion : (⟨x, hxΩ⟩ : Ω) ∈ ⋃ m : ℕ, (K m : Set Ω) := by
        rw [K.iUnion_eq]
        exact Set.mem_univ _
      rcases Set.mem_iUnion.mp hunion with ⟨m₀, hm₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
      have hxKm : (⟨x, hxΩ⟩ : Ω) ∈ K m := OrderHomClass.mono K hm hm₀
      have heq : ((e ⟨x, hxΩ⟩ : Ω) : Euclid n) = extendAffineIsometry hΩ e x :=
        (extendAffineIsometry_apply hΩ e ⟨x, hxΩ⟩).symm
      simp [compactTruncAux, hxΩ, hxKm, toCompactOpenMap_apply, gComp, heq, hp_pos.ne']
  have hpow_tendsto : Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal
        ((∫ x, ‖compactTruncAux g (K m) (toCompactOpenMap e) x - gComp x‖ ^ p.toReal ∂ν) ^
          (1 / p.toReal)))
      atTop (nhds 0) := by
    have hreal : Tendsto
        (fun m : ℕ ↦
          (∫ x, ‖compactTruncAux g (K m) (toCompactOpenMap e) x - gComp x‖ ^ p.toReal ∂ν) ^
            (1 / p.toReal))
        atTop (nhds ((0 : ℝ) ^ (1 / p.toReal))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hdom_tendsto
    rw [Real.zero_rpow (by positivity)] at hreal
    simpa using ENNReal.tendsto_ofReal hreal
  refine hpow_tendsto.congr fun m ↦ ?_
  have hmem_diff : MemLp (fun x ↦ compactTruncAux g (K m) (toCompactOpenMap e) x - gComp x) p ν :=
    (memLp_compactTruncAux p hg (K.isCompact m) (toCompactOpenMap e)).sub hgComp_mem
  rw [one_div]
  exact (hmem_diff.eLpNorm_eq_integral_rpow_norm hp_zero hp_top).symm

/-- **Strong measurability of `u ↦ f ∘ A(u)` in `Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`)**: for a measurable
family `(A(u))_{u ∈ T}` of surjective isometries of a Euclidean domain `Ω ⊆ ℝⁿ`, the map
`u ↦ compIsoLp hΩ p (A u) f` is `μ`-strongly measurable. -/
theorem aestronglyMeasurable_compIsoLp {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n))))
    (μ : Measure T) :
    AEStronglyMeasurable (fun u ↦ compIsoLp hΩ p (A u) f) μ := by
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  have : LocallyCompactSpace Ω := Ω.2.locallyCompactSpace
  let K : CompactExhaustion Ω := CompactExhaustion.choice Ω
  let ν := volume.restrict (Ω : Set (Euclid n))
  have : SigmaFinite ν := inferInstanceAs (SigmaFinite (volume.restrict (Ω : Set (Euclid n))))
  let _ : MeasurableSpace (Lp ℂ p ν) := borel (Lp ℂ p ν)
  have _ : BorelSpace (Lp ℂ p ν) := ⟨rfl⟩
  have hex_g : ∀ k : ℕ, ∃ g : Euclid n → ℂ, HasCompactSupport g ∧
      eLpNorm ((f : Euclid n → ℂ) - g) p ν ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ∧
      Continuous g ∧ MemLp g p ν := fun k ↦
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp_top
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose g _ hg_dist hg_cont hg_mem using hex_g
  let gLp : ℕ → Lp ℂ p ν := fun k ↦ (hg_mem k).toLp (g k)
  let _ : MeasurableSpace C(Ω, Ω) := borel C(Ω, Ω)
  have _ : BorelSpace C(Ω, Ω) := ⟨rfl⟩
  have hA_meas : Measurable (fun u ↦ toCompactOpenMap (A u)) :=
    isMeasurableIsoFamily_iff.mp hA
  have hgLp_meas : ∀ k : ℕ, Measurable (fun u ↦ compIsoLp hΩ p (A u) (gLp k)) := by
    intro k
    refine measurable_of_tendsto_metrizable
      (f := fun m u ↦ truncLp p (hg_cont k) (K.isCompact m) (toCompactOpenMap (A u)))
      (fun m ↦ (continuous_truncLp p (hg_cont k) (K.isCompact m)).measurable.comp hA_meas)
      (tendsto_pi_nhds.mpr fun u ↦
        tendsto_truncLp_compIsoLp hΩ p hp_top (hg_cont k) (hg_mem k) K (A u))
  have hf_meas : Measurable (fun u ↦ compIsoLp hΩ p (A u) f) := by
    refine measurable_of_tendsto_metrizable
      (f := fun k u ↦ compIsoLp hΩ p (A u) (gLp k))
      hgLp_meas
      (tendsto_pi_nhds.mpr fun u ↦ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [← map_sub, norm_compIsoLp, Lp.norm_def]
    have heLp : eLpNorm (gLp k - f) p ν ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have hcongr : eLpNorm (gLp k - f) p ν = eLpNorm ((f : Euclid n → ℂ) - g k) p ν := by
        rw [← eLpNorm_neg]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (gLp k) f, (hg_mem k).coeFn_toLp] with x h1 h2
        dsimp only [gLp] at h1 ⊢
        rw [Pi.neg_apply, h1, Pi.sub_apply, h2, Pi.sub_apply]
        ring
      rw [hcongr]
      exact hg_dist k
    calc (eLpNorm (gLp k - f) p ν).toReal
        ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      _ = (1 / 2 : ℝ) ^ k := ENNReal.toReal_ofReal (by positivity)
  exact hf_meas.aestronglyMeasurable

/-- Bochner integrability of `u ↦ Φ(u) • (f ∘ A(u))` in `Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`). -/
theorem integrable_smul_compIsoLp {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    Integrable (fun u ↦ Φ u • compIsoLp hΩ p (A u) f) μ := by
  refine ⟨hΦ.aestronglyMeasurable.smul (aestronglyMeasurable_compIsoLp hΩ p hp_top hA f μ), ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ u : T, ‖Φ u • compIsoLp hΩ p (A u) f‖ₑ = ‖Φ u‖ₑ * ENNReal.ofReal ‖f‖ := by
    intro u
    rw [eNorm_smul, ← ofReal_norm (compIsoLp hΩ p (A u) f), norm_compIsoLp, ofReal_norm]
  simp_rw [hnorm]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top hΦ.hasFiniteIntegral ENNReal.ofReal_lt_top

/-- **Corollary 4 (boundedness on `Lᵖ(Ω; ℂ)`)**: for `1 ≤ p < ∞`, a measurable family
`(A(u))_{u ∈ T}` of surjective isometries of a domain `Ω ⊆ ℝⁿ`, and `Φ ∈ L¹(μ)`, the Hausdorff-type
operator `ℋ_{μ, Φ, A}` acts boundedly on `Lᵖ(Ω; ℂ)` via the Bochner integral
`f ↦ ∫ u, Φ(u) • (f ∘ A(u)) ∂μ`. -/
def hausdorffLpOp {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) →L[ℂ]
      Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u, Φ u • compIsoLp hΩ p (A u) f ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have h1 := integrable_smul_compIsoLp hΩ p hp_top hΦ hA f₁
        have h2 := integrable_smul_compIsoLp hΩ p hp_top hΦ hA f₂
        simp_rw [map_add, smul_add]
        exact integral_add h1 h2
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm (Φ _) c]
        exact integral_smul c (fun u ↦ Φ u • compIsoLp hΩ p (A u) f) }
    (∫ u, ‖Φ u‖ ∂μ)
    (fun f ↦ by
      calc ‖∫ u, Φ u • compIsoLp hΩ p (A u) f ∂μ‖
          ≤ ∫ u, ‖Φ u • compIsoLp hΩ p (A u) f‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ u, ‖Φ u‖ * ‖f‖ ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
              dsimp only
              rw [norm_smul, norm_compIsoLp]
        _ = (∫ u, ‖Φ u‖ ∂μ) * ‖f‖ := integral_mul_const _ _)

/-- **Corollary 4 (evaluation formula)**: `(ℋ_{μ, Φ, A} f) = ∫ u, Φ(u) • (f ∘ A(u)) ∂μ`. -/
@[simp]
theorem hausdorffLpOp_apply {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    hausdorffLpOp hΩ p hp_top hΦ hA f = ∫ u, Φ u • compIsoLp hΩ p (A u) f ∂μ := by
  simp [hausdorffLpOp]

/-- **Corollary 4 (norm bound)**: `‖ℋ_{μ, Φ, A}‖_{Lᵖ → Lᵖ} ≤ ‖Φ‖_{L¹(μ)}`. -/
theorem norm_hausdorffLpOp_le {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    ‖hausdorffLpOp hΩ p hp_top hΦ hA‖ ≤ ∫ u, ‖Φ u‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

private theorem euclid_eq_sum_single' {n : ℕ} (v : Euclid n) :
    v = ∑ j : Fin n, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private theorem affineIsometryEquiv_apply_eq_affine_comb {n : ℕ}
    (g : Euclid n ≃ᵃⁱ[ℝ] Euclid n) (x₀ : Euclid n) {δ : ℝ} (hδ : δ ≠ 0) (x : Euclid n) :
    g x = g x₀ + ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
      (g (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) - g x₀) := by
  have hlin : ∀ j : Fin n,
      g (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) - g x₀ =
        g.linearIsometryEquiv (δ • EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hm : g (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) =
        g x₀ + g.linearIsometryEquiv (δ • EuclideanSpace.single j (1 : ℝ)) := by
      let w : Euclid n := δ • EuclideanSpace.single j (1 : ℝ)
      calc g (x₀ + w)
          = g (w +ᵥ x₀) := by rw [vadd_eq_add, add_comm]
        _ = g.linearIsometryEquiv w +ᵥ g x₀ := g.map_vadd x₀ w
        _ = g x₀ + g.linearIsometryEquiv w := by rw [vadd_eq_add, add_comm]
    rw [hm, add_sub_cancel_left]
  calc g x
      = g ((x - x₀) +ᵥ x₀) := by rw [vadd_eq_add, sub_add_cancel]
    _ = g.linearIsometryEquiv (x - x₀) +ᵥ g x₀ := g.map_vadd x₀ (x - x₀)
    _ = g x₀ + g.linearIsometryEquiv (x - x₀) := by rw [vadd_eq_add, add_comm]
    _ = g x₀ + g.linearIsometryEquiv
          (∑ j : Fin n, (((x - x₀) j) * δ⁻¹) • (δ • EuclideanSpace.single j (1 : ℝ))) := by
          congr 2
          conv_lhs => rw [euclid_eq_sum_single' (x - x₀)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
    _ = g x₀ + ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
          (g (x₀ + δ • EuclideanSpace.single j (1 : ℝ)) - g x₀) := by
          rw [map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, hlin j]

private theorem measurable_finset_sum_euclid {n : ℕ} {T : Type*} [MeasurableSpace T]
    (s : Finset (Fin n)) (f : Fin n → T → Euclid n) (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable (fun u ↦ ∑ j ∈ s, f j u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem measurable_uncurry_extendAffineIsometry {n : ℕ} {T : Type*} [MeasurableSpace T]
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A) :
    Measurable (fun q : T × Euclid n ↦ extendAffineIsometry hΩ (A q.1) q.2) := by
  have hswap :
      Measurable (Function.uncurry fun x u ↦ extendAffineIsometry hΩ (A u) x) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (fun u ↦ (extendAffineIsometry hΩ (A u)).continuous) (fun x ↦ ?_)
    let x₀ : Euclid n := hΩ.1.some
    have hx₀ : x₀ ∈ (Ω : Set (Euclid n)) := hΩ.1.some_mem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp Ω.2 x₀ hx₀
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have hp_mem : ∀ j : Fin n, x₀ + δ • EuclideanSpace.single j 1 ∈ (Ω : Set (Euclid n)) := by
      intro j
      refine hr_ball ?_
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hnorm1 : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid n)‖ = 1 := by
        have hsq : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid n)‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
          · simp
          · intro i _ hi
            simp [hi]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
        nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ) : Euclid n)]
      rw [hnorm1, mul_one]
      exact half_lt_self hr_pos
    have heq : (fun u ↦ extendAffineIsometry hΩ (A u) x) = fun u ↦
        ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n) +
          ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
            (((A u ⟨x₀ + δ • EuclideanSpace.single j 1, hp_mem j⟩ : Ω) : Euclid n) -
              ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n)) := by
      funext u
      rw [affineIsometryEquiv_apply_eq_affine_comb (extendAffineIsometry hΩ (A u)) x₀ hδ_pos.ne' x]
      rw [extendAffineIsometry_apply hΩ (A u) ⟨x₀, hx₀⟩]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [extendAffineIsometry_apply hΩ (A u) ⟨x₀ + δ • EuclideanSpace.single i 1, hp_mem i⟩]
    rw [heq]
    have hx₀_meas : Measurable (fun u ↦ ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n)) :=
      continuous_subtype_val.measurable.comp (hA.measurable_eval ⟨x₀, hx₀⟩)
    have hsum_meas : Measurable (fun u ↦ ∑ j : Fin n, (((x - x₀) j) * δ⁻¹) •
        (((A u ⟨x₀ + δ • EuclideanSpace.single j 1, hp_mem j⟩ : Ω) : Euclid n) -
          ((A u ⟨x₀, hx₀⟩ : Ω) : Euclid n))) := by
      refine measurable_finset_sum_euclid Finset.univ _ fun j _ ↦ ?_
      have hpj_meas :
          Measurable
            (fun u ↦ ((A u ⟨x₀ + δ • EuclideanSpace.single j 1, hp_mem j⟩ : Ω) : Euclid n)) :=
        continuous_subtype_val.measurable.comp
          (hA.measurable_eval ⟨x₀ + δ • EuclideanSpace.single j 1, hp_mem j⟩)
      exact (hpj_meas.sub hx₀_meas).const_smul (((x - x₀) j) * δ⁻¹)
    exact hx₀_meas.add hsum_meas
  exact hswap.comp measurable_swap

/-- **Corollary 4 (pointwise a.e. formula)**: for any measurable representative `f_rep` of
`f ∈ Lᵖ(Ω; ℂ)` (`1 ≤ p < ∞`), `(ℋ_{μ, Φ, A} f)(x) = ∫ u, Φ(u) * f_rep(A(u)(x)) ∂μ` for
Lebesgue-a.e. `x ∈ Ω`. -/
theorem hausdorffLpOp_apply_ae {n : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {Φ : T → ℂ} (hΦ : Integrable Φ μ)
    {A : T → (Ω ≃ᵢ Ω)} (hA : IsMeasurableIsoFamily A)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n))))
    {f_rep : Euclid n → ℂ} (hf_meas : Measurable f_rep)
    (hf_ae : f_rep =ᵐ[volume.restrict (Ω : Set (Euclid n))] f) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      hausdorffLpOp hΩ p hp_top hΦ hA f x =
        ∫ u, Φ u * f_rep (extendAffineIsometry hΩ (A u) x) ∂μ := by
  let ν := volume.restrict (Ω : Set (Euclid n))
  let Φ₀ : T → ℂ := AEStronglyMeasurable.mk Φ hΦ.1
  have hΦ_eq : Φ =ᵐ[μ] Φ₀ := AEStronglyMeasurable.ae_eq_mk hΦ.1
  have hΦ₀_sm : StronglyMeasurable Φ₀ := AEStronglyMeasurable.stronglyMeasurable_mk hΦ.1
  have hΦ₀_int : Integrable Φ₀ μ := hΦ.congr hΦ_eq
  rcases hΦ₀_int.aefinStronglyMeasurable.exists_set_sigmaFinite with ⟨S, hS_meas, hS_zero, hS_sigma⟩
  have : SigmaFinite (μ.restrict S) := hS_sigma
  let F : T → Euclid n → ℂ := fun u x ↦ Φ₀ u * f_rep (extendAffineIsometry hΩ (A u) x)
  let H : T → Lp ℂ p ν := fun u ↦ Φ₀ u • compIsoLp hΩ p (A u) f
  have hF_meas : Measurable (Function.uncurry F) :=
    (hΦ₀_sm.measurable.comp measurable_fst).mul
      (hf_meas.comp (measurable_uncurry_extendAffineIsometry hΩ hA))
  have hFH : ∀ᵐ u ∂(μ.restrict S), (fun x ↦ F u x) =ᵐ[ν] H u := by
    refine Eventually.of_forall fun u ↦ ?_
    filter_upwards [Lp.coeFn_smul (Φ₀ u) (compIsoLp hΩ p (A u) f),
      compIsoLp_apply_ae hΩ p (A u) f,
      (measurePreserving_extendAffineIsometry hΩ (A u)).quasiMeasurePreserving.ae hf_ae]
      with x hsm hlp hrep
    rw [hsm, Pi.smul_apply, smul_eq_mul, hlp, ← hrep]
  have hH_int : Integrable H (μ.restrict S) :=
    (integrable_smul_compIsoLp hΩ p hp_top hΦ₀_int hA f).restrict
  have heval := bochner_integral_Lp_apply_ae (μ := μ.restrict S) (ν := ν) hp_top hF_meas hFH hH_int
  have hInt_H_eq : hausdorffLpOp hΩ p hp_top hΦ hA f = ∫ u, H u ∂(μ.restrict S) := by
    change ∫ u, Φ u • compIsoLp hΩ p (A u) f ∂μ = ∫ u, H u ∂(μ.restrict S)
    have h1 : ∫ u, Φ u • compIsoLp hΩ p (A u) f ∂μ = ∫ u, H u ∂μ :=
      integral_congr_ae (hΦ_eq.mono fun u hu ↦ by simp [H, hu])
    rw [h1, ← integral_add_compl hS_meas (integrable_smul_compIsoLp hΩ p hp_top hΦ₀_int hA f)]
    have hcompl0 : ∫ u, H u ∂(μ.restrict Sᶜ) = 0 := by
      have hae0 : H =ᵐ[μ.restrict Sᶜ] 0 := by
        filter_upwards [hS_zero] with u hu
        simp [H, hu]
      rw [integral_congr_ae hae0]
      exact integral_zero _ _
    rw [hcompl0, add_zero]
  have hF_int_ae : ∀ᵐ x ∂ν, Integrable (fun u ↦ F u x) (μ.restrict S) := by
    have hall : ∀ᵐ x ∂ν, ∀ k : ℕ, x ∈ spanningSets ν k →
        Integrable (fun u ↦ F u x) (μ.restrict S) := by
      rw [eventually_countable_forall]
      intro k
      have hprod := prod_integrable_of_ae_lp (μ := μ.restrict S) (ν := ν) (spanningSets ν k)
        (measure_spanningSets_lt_top ν k) hF_meas.aestronglyMeasurable hFH hH_int
      have hk := hprod.prod_left_ae
      rw [ae_restrict_iff' (measurableSet_spanningSets ν k)] at hk
      exact hk
    filter_upwards [hall] with x hx
    have hx_mem : x ∈ ⋃ k : ℕ, spanningSets ν k := by
      rw [iUnion_spanningSets]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx_mem with ⟨k, hxk⟩
    exact hx k hxk
  filter_upwards [heval, hF_int_ae] with x hx hFx_int_S
  rw [hInt_H_eq, hx]
  have hFx_int : Integrable (fun u ↦ F u x) μ := by
    have hind : Integrable (S.indicator (fun u ↦ F u x)) μ :=
      (integrableOn_iff_integrable_of_support_subset
        (Set.support_indicator_subset)).mp (hFx_int_S.indicator hS_meas)
    refine hind.congr ?_
    have hS_zero_ae : ∀ᵐ u ∂μ, u ∈ Sᶜ → Φ₀ u = 0 := by
      rw [EventuallyEq, ae_restrict_iff' hS_meas.compl] at hS_zero
      exact hS_zero
    filter_upwards [hS_zero_ae] with u hu
    by_cases huS : u ∈ S
    · simp [huS]
    · have huSc : u ∈ Sᶜ := huS
      simp [huS, F, hu huSc]
  have h1 : ∫ u, F u x ∂(μ.restrict S) = ∫ u, F u x ∂μ := by
    rw [← integral_add_compl hS_meas hFx_int]
    have hcompl0 : ∫ u, F u x ∂(μ.restrict Sᶜ) = 0 := by
      have hae0 : (fun u ↦ F u x) =ᵐ[μ.restrict Sᶜ] 0 := by
        filter_upwards [hS_zero] with u hu
        simp [F, hu]
      rw [integral_congr_ae hae0]
      exact integral_zero _ _
    rw [hcompl0, add_zero]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hΦ_eq] with u hu
  simp [F, hu]

end LpBoundedness

end Papers.arxiv_2406_10668
