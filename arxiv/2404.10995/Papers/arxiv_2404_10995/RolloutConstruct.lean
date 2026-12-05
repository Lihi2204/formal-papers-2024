module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v1), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_10995.Rollout

import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Product-Space Rollout Constructors for Pushforward Performative Models

Constructs concrete filtered probability spaces `(Ω, mΩ, ℱ, P)` and adapted stochastic processes
realizing `IsPCSGDRun` and `IsDiceSGDRun` for any performative distribution map expressed as a
measurable pushforward `D θ = μ₀.map (S θ)` (covering shifted finite databases `eq:shift_data`,
location-scale Gaussian shifts, Bernoulli shifts, and multi-dimensional non-vacuity models).

## Main declarations

- `measurable_map_pushforward`
- `exists_isPCSGDRun_of_pushforward`
- `exists_isDiceSGDRun_of_pushforward`
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

universe u v

/-- Pushforward family `a ↦ μ₀.map (S a)` is measurable whenever `μ₀` is a probability measure
and `Function.uncurry S` is measurable. -/
theorem measurable_map_pushforward {α : Type*} {Ξ : Type u} {Z : Type v} [MeasurableSpace α]
    [MeasurableSpace Ξ] [MeasurableSpace Z] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {S : α → Ξ → Z} (hS : Measurable (Function.uncurry S)) :
    Measurable (fun a ↦ μ₀.map (S a)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hSA : ∀ a, Measurable (S a) := fun a ↦ hS.comp (measurable_const.prodMk measurable_id)
  have heq : (fun a ↦ (μ₀.map (S a)) A) =
      fun a ↦ ∫⁻ ξ, (A.indicator (1 : Z → ℝ≥0∞)) (S a ξ) ∂μ₀ := by
    ext a
    rw [Measure.map_apply (hSA a) hA, ← lintegral_indicator_one (hSA a hA)]
    rfl
  rw [heq]
  exact ((measurable_const.indicator hA).comp hS).lintegral_prod_right'

private noncomputable def rolloutPrefixFiltration (Ξ E : Type*) [MeasurableSpace Ξ]
    [MeasurableSpace E] : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Ξ × E)) where
  seq t := MeasurableSpace.comap
    ((Set.Iic t).domRestrict : (ℕ → Ξ × E) → (Set.Iic t → Ξ × E)) inferInstance
  mono' s t hst := by
    rintro A ⟨B, hB, rfl⟩
    let proj : (Set.Iic t → Ξ × E) → (Set.Iic s → Ξ × E) :=
      fun h i ↦ h ⟨i.1, i.2.trans hst⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact ⟨proj ⁻¹' B, hproj hB, rfl⟩
  le' t := by
    rintro A ⟨B, hB, rfl⟩
    exact Set.measurable_restrict (Set.Iic t) hB

@[simp]
private lemma rolloutPrefixFiltration_apply (Ξ E : Type*) [MeasurableSpace Ξ]
    [MeasurableSpace E] (t : ℕ) :
    rolloutPrefixFiltration Ξ E t =
      MeasurableSpace.comap ((Set.Iic t).domRestrict : (ℕ → Ξ × E) → (Set.Iic t → Ξ × E))
        inferInstance :=
  rfl

private noncomputable def rolloutSpaceMeasure {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ]
    (μ₀ : Measure Ξ) (σ_DP : ℝ) : Measure (ℕ → Ξ × EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ : ℕ ↦
    μ₀.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))

private instance instIsProbabilityMeasureRolloutSpace {d : ℕ} {Ξ : Type u} [MeasurableSpace Ξ]
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (σ_DP : ℝ) :
    IsProbabilityMeasure (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
  unfold rolloutSpaceMeasure
  infer_instance

private lemma rollout_step_condLaw_and_indep {d : ℕ} {Ξ : Type u} {Z : Type v}
    [MeasurableSpace Ξ] [MeasurableSpace Z] {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {S : EuclideanSpace ℝ (Fin d) → Ξ → Z} (hS : Measurable (Function.uncurry S)) {σ_DP : ℝ}
    {t : ℕ} {f_t : (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hf_t : Measurable f_t) :
    (∀ B, MeasurableSet[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] B →
      ∀ A, MeasurableSet A →
        rolloutSpaceMeasure (d := d) μ₀ σ_DP
            (B ∩ (fun ω ↦ S (f_t ((Set.Iic t).domRestrict ω)) (ω (t + 1)).1) ⁻¹' A) =
          ∫⁻ ω in B, (μ₀.map (S (f_t ((Set.Iic t).domRestrict ω)))) A
            ∂rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
    Indep (rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t ⊔
        MeasurableSpace.comap (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦
          S (f_t ((Set.Iic t).domRestrict ω)) (ω (t + 1)).1) inferInstance)
      (MeasurableSpace.comap (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦ (ω (t + 1)).2)
        inferInstance)
      (rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
    HasLaw (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦ (ω (t + 1)).2)
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
  let r_t : (ℕ → Ξ × EuclideanSpace ℝ (Fin d)) →
      (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) := (Set.Iic t).domRestrict
  have hr_t : Measurable r_t := Set.measurable_restrict (Set.Iic t)
  have heval_meas : Measurable (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦ ω (t + 1)) :=
    measurable_pi_apply (t + 1)
  have hζ_meas : Measurable (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦ (ω (t + 1)).2) :=
    measurable_snd.comp heval_meas
  have heval_law : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ ω (t + 1)) =
      μ₀.prod (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    unfold rolloutSpaceMeasure
    exact Measure.infinitePi_map_eval _ (t + 1)
  have hζ_law : HasLaw (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦ (ω (t + 1)).2)
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    refine ⟨hζ_meas.aemeasurable, ?_⟩
    have hcomp : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (ω (t + 1)).2) =
        ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ ω (t + 1))).map Prod.snd :=
      (Measure.map_map measurable_snd heval_meas).symm
    rw [hcomp, heval_law]
    exact Measure.snd_prod
  have hdisj : Disjoint (Set.Iic t) ({t + 1} : Set ℕ) := by simp
  have hind_step : IndepFun r_t (fun ω ↦ ω (t + 1)) (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    unfold rolloutSpaceMeasure
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi _ hdisj).comp measurable_id
      (measurable_pi_apply (⟨t + 1, rfl⟩ : ({t + 1} : Set ℕ)))
  have hpair_law : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (r_t ω, ω (t + 1))) =
      ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map r_t).prod
        (μ₀.prod (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
    rw [hind_step.map_prod_eq_prod_map_map hr_t.aemeasurable heval_meas.aemeasurable, heval_law]
  have _ : IsProbabilityMeasure ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map r_t) :=
    (Measure.isProbabilityMeasure_map_iff hr_t.aemeasurable).mpr inferInstance
  let W : (ℕ → Ξ × EuclideanSpace ℝ (Fin d)) →
      (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) × Ξ := fun ω ↦ (r_t ω, (ω (t + 1)).1)
  have hW_meas : Measurable W := hr_t.prodMk (measurable_fst.comp heval_meas)
  have hWZ_law : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (W ω, (ω (t + 1)).2)) =
      (((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map r_t).prod μ₀).prod
        (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hcomp : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (W ω, (ω (t + 1)).2)) =
        ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (r_t ω, ω (t + 1)))).map
          MeasurableEquiv.prodAssoc.symm :=
      (Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hr_t.prodMk heval_meas)).symm
    rw [hcomp, hpair_law, ← Measure.prodAssoc_prod,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp
  have hW_law : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map W =
      ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map r_t).prod μ₀ := by
    have hfst : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map W =
        ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω ↦ (W ω, (ω (t + 1)).2))).map
          Prod.fst :=
      (Measure.map_map measurable_fst (hW_meas.prodMk hζ_meas)).symm
    rw [hfst, hWZ_law]
    exact Measure.fst_prod
  refine ⟨?_, ?_, hζ_law⟩
  · intro B hB A hA
    rw [rolloutPrefixFiltration_apply] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    have hSA : ∀ a, Measurable (S a) := fun a ↦ hS.comp (measurable_const.prodMk measurable_id)
    let E_set : Set ((Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) × Ξ) :=
      {q | q.1 ∈ B₀ ∧ S (f_t q.1) q.2 ∈ A}
    have hE_meas : MeasurableSet E_set :=
      (hB₀.preimage measurable_fst).inter
        (hA.preimage (hS.comp ((hf_t.comp measurable_fst).prodMk measurable_snd)))
    have hpre : W ⁻¹' E_set =
        r_t ⁻¹' B₀ ∩ (fun ω ↦ S (f_t (r_t ω)) (ω (t + 1)).1) ⁻¹' A := rfl
    change (rolloutSpaceMeasure (d := d) μ₀ σ_DP) (W ⁻¹' E_set) = _
    rw [← Measure.map_apply hW_meas hE_meas, hW_law, Measure.prod_apply hE_meas]
    have hsec : ∀ h : Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d),
        μ₀ (Prod.mk h ⁻¹' E_set) = B₀.indicator (fun u ↦ (μ₀.map (S (f_t u))) A) h := by
      intro h
      by_cases hh : h ∈ B₀
      · have hp : Prod.mk h ⁻¹' E_set = S (f_t h) ⁻¹' A := by
          ext ξ
          simp [E_set, hh]
        rw [hp, indicator_of_mem hh, Measure.map_apply (hSA (f_t h)) hA]
      · have hp : Prod.mk h ⁻¹' E_set = ∅ := by
          ext ξ
          simp [E_set, hh]
        rw [hp, measure_empty, indicator_of_notMem hh]
    simp_rw [hsec]
    have hφ_meas : Measurable (B₀.indicator fun u ↦ (μ₀.map (S (f_t u))) A) :=
      ((Measure.measurable_coe hA).comp ((measurable_map_pushforward μ₀ hS).comp hf_t)).indicator
        hB₀
    rw [lintegral_map hφ_meas hr_t]
    have hind_eq : (fun x ↦ B₀.indicator (fun u ↦ (μ₀.map (S (f_t u))) A) (r_t x)) =
        (r_t ⁻¹' B₀).indicator (fun ω ↦ (μ₀.map (S (f_t (r_t ω)))) A) := rfl
    rw [hind_eq, lintegral_indicator (hr_t hB₀)]
  · have hind_WZ : IndepFun W (fun ω ↦ (ω (t + 1)).2) (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
      (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable hζ_meas.aemeasurable).mpr
        (by rw [hWZ_law, hW_law, hζ_law.map_eq])
    have hle : rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t ⊔
        MeasurableSpace.comap (fun ω : ℕ → Ξ × EuclideanSpace ℝ (Fin d) ↦
          S (f_t ((Set.Iic t).domRestrict ω)) (ω (t + 1)).1) inferInstance ≤
        MeasurableSpace.comap W inferInstance := by
      refine sup_le ?_ ?_
      · intro s hs
        rw [rolloutPrefixFiltration_apply] at hs
        rcases hs with ⟨B₀, hB₀, rfl⟩
        exact ⟨Prod.fst ⁻¹' B₀, measurable_fst hB₀, rfl⟩
      · rintro s ⟨A, hA, rfl⟩
        exact ⟨(fun q : (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) × Ξ ↦ S (f_t q.1) q.2) ⁻¹' A,
          (hS.comp ((hf_t.comp measurable_fst).prodMk measurable_snd)) hA, rfl⟩
    exact indep_of_indep_of_le_left hind_WZ hle

/-- **Canonical product-space existence of `IsPCSGDRun`**: for any constraint set
`X ⊆ EuclideanSpace ℝ (Fin d)`, initial iterate `θ₀ ∈ X`, measurable pushforward performative map
`D θ = μ₀.map (S θ)`, measurable gradient `g`, clipping threshold `c ≥ 0`, privacy noise scale
`σ_DP ≥ 0`, and step-size schedule `γ`, there exists a concrete filtered probability space and
rollout `(θ, z, ζ)` with `θ 0 = fun _ ↦ θ₀` satisfying `IsPCSGDRun`. -/
theorem exists_isPCSGDRun_of_pushforward {d : ℕ} {Ξ : Type u} {Z : Type v} [MeasurableSpace Ξ]
    [MeasurableSpace Z] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {X : Set (EuclideanSpace ℝ (Fin d))} {S : EuclideanSpace ℝ (Fin d) → Ξ → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hS : Measurable (Function.uncurry S)) (hg : Measurable (Function.uncurry g))
    {c σ_DP : ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σ_DP) (γ : ℕ → ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ X) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (z : ℕ → Ω → Z) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, θ 0 ω = θ₀) ∧
      IsPCSGDRun ℱ P X (fun θ_val ↦ μ₀.map (S θ_val)) g c σ_DP γ θ z ζ := by
  let Ω : Type u := ℕ → Ξ × EuclideanSpace ℝ (Fin d)
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ↦
    Nat.rec (fun _ ↦ θ₀)
      (fun k θ_k ω ↦ pcsgdStep X c (γ (k + 1)) (θ_k ω)
        (g (θ_k ω) (S (θ_k ω) (ω (k + 1)).1)) (ω (k + 1)).2) t
  let z : ℕ → Ω → Z := fun t ω ↦ S (θ (t - 1) ω) (ω t).1
  let ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (ω t).2
  have hproj_meas : Measurable (Optimization.metricProj X) :=
    (Optimization.lipschitzWith_one_metricProj X).continuous.measurable
  have hfactor : ∀ t : ℕ,
      ∃ f_t : (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
        Measurable f_t ∧ ∀ ω, θ t ω = f_t ((Set.Iic t).domRestrict ω) := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ ↦ θ₀, measurable_const, fun _ ↦ rfl⟩
    | succ t ih =>
      rcases ih with ⟨f_t, hf_t, hθ_eq⟩
      let res : (Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d)) →
          (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) :=
        fun h i ↦ h ⟨i.1, Nat.le_succ_of_le i.2⟩
      have hres : Measurable res := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      let θ_pre := f_t ∘ res
      have hθ_pre : Measurable θ_pre := hf_t.comp hres
      let topIdx : Set.Iic (t + 1) := ⟨t + 1, Set.mem_Iic.mpr le_rfl⟩
      have hξ : Measurable
          (fun h : Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d) ↦ (h topIdx).1) :=
        measurable_fst.comp (measurable_pi_apply topIdx)
      have hζ : Measurable
          (fun h : Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d) ↦ (h topIdx).2) :=
        measurable_snd.comp (measurable_pi_apply topIdx)
      let g_pre := fun h ↦ g (θ_pre h) (S (θ_pre h) (h topIdx).1)
      have hg_pre : Measurable g_pre :=
        hg.comp (hθ_pre.prodMk (hS.comp (hθ_pre.prodMk hξ)))
      let f_succ := fun h ↦ pcsgdStep X c (γ (t + 1)) (θ_pre h) (g_pre h) (h topIdx).2
      have hf_succ : Measurable f_succ :=
        hproj_meas.comp (hθ_pre.sub ((((measurable_clipVec hc).comp hg_pre).add hζ).const_smul
          (γ (t + 1))))
      refine ⟨f_succ, hf_succ, fun ω ↦ ?_⟩
      change pcsgdStep X c (γ (t + 1)) (θ t ω)
          (g (θ t ω) (S (θ t ω) (ω (t + 1)).1)) (ω (t + 1)).2 = f_succ _
      dsimp only [f_succ, θ_pre, g_pre, topIdx, Function.comp_def, res]
      rw [hθ_eq ω]
      rfl
  have hθ_sm_ℱ : ∀ t,
      StronglyMeasurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (θ t) := by
    intro t
    rcases hfactor t with ⟨f_t, hf_t, hθ_eq⟩
    have hm : Measurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (θ t) := by
      rw [rolloutPrefixFiltration_apply, funext hθ_eq]
      exact hf_t.comp (Measurable.of_comap_le le_rfl)
    exact hm.stronglyMeasurable
  have hθ_meas : ∀ t, Measurable (θ t) :=
    fun t ↦ (hθ_sm_ℱ t).measurable.mono
      ((rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d))).le t) le_rfl
  have hz_meas : ∀ t, Measurable (z (t + 1)) := fun t ↦
    hS.comp ((hθ_meas t).prodMk (measurable_fst.comp (measurable_pi_apply (t + 1))))
  have hζ_meas : ∀ t, Measurable (ζ (t + 1)) := fun t ↦
    measurable_snd.comp (measurable_pi_apply (t + 1))
  have hstep_all : ∀ t,
      (∀ B, MeasurableSet[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] B →
        ∀ A, MeasurableSet A →
          rolloutSpaceMeasure (d := d) μ₀ σ_DP (B ∩ z (t + 1) ⁻¹' A) =
            ∫⁻ ω in B, (μ₀.map (S (θ t ω))) A ∂rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
      Indep (rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t ⊔
          MeasurableSpace.comap (z (t + 1)) inferInstance)
        (MeasurableSpace.comap (ζ (t + 1)) inferInstance)
        (rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
      HasLaw (ζ (t + 1))
        (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    intro t
    rcases hfactor t with ⟨f_t, hf_t, hθ_eq⟩
    have haux := rollout_step_condLaw_and_indep (μ₀ := μ₀) (σ_DP := σ_DP) hS hf_t
    have hz_fun : (fun ω : Ω ↦ S (f_t ((Set.Iic t).domRestrict ω)) (ω (t + 1)).1) =
        z (t + 1) := by
      ext ω
      simp only [z, add_tsub_cancel_right]
      rw [hθ_eq ω]
    have hζ_fun : (fun ω : Ω ↦ (ω (t + 1)).2) = ζ (t + 1) := rfl
    have hθ_pt : ∀ ω : Ω, f_t ((Set.Iic t).domRestrict ω) = θ t ω := fun ω ↦ (hθ_eq ω).symm
    rw [hz_fun, hζ_fun] at haux
    simp_rw [hθ_pt] at haux
    exact haux
  have hθ_memLp : ∀ t, MemLp (θ t) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    intro t
    induction t with
    | zero => exact memLp_const θ₀
    | succ t ih =>
      have hζ_lp : MemLp (ζ (t + 1)) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
        memLp_two_multivariateGaussianNoise (hζ_meas t) (hstep_all t).2.2
      have hdom : MemLp (fun ω ↦ (2 * ‖θ₀‖ + |γ (t + 1)| * c) + ‖θ t ω‖ +
          |γ (t + 1)| * ‖ζ (t + 1) ω‖) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
        ((memLp_const _).add ih.norm).add (hζ_lp.norm.const_mul |γ (t + 1)|)
      refine hdom.mono' (hθ_meas (t + 1)).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hstep_norm : ‖θ (t + 1) ω - θ₀‖ ≤
          ‖(θ t ω - γ (t + 1) • (clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω)) - θ₀‖ :=
        norm_pcsgdStep_sub_le hθ₀
      have htri1 : ‖θ (t + 1) ω‖ ≤ ‖θ (t + 1) ω - θ₀‖ + ‖θ₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (θ (t + 1) ω - θ₀) θ₀
      have hrew : (θ t ω - γ (t + 1) • (clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω)) - θ₀ =
          (θ t ω - θ₀) - γ (t + 1) • (clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω) := by
        abel
      rw [hrew] at hstep_norm
      have hclip_sum : ‖clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω‖ ≤
          c + ‖ζ (t + 1) ω‖ := by
        linarith [norm_add_le (clipVec c (g (θ t ω) (z (t + 1) ω))) (ζ (t + 1) ω),
          norm_clipVec_le (v := g (θ t ω) (z (t + 1) ω)) hc]
      have htri2 : ‖(θ t ω - θ₀) -
          γ (t + 1) • (clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω)‖ ≤
          ‖θ t ω - θ₀‖ + |γ (t + 1)| * (c + ‖ζ (t + 1) ω‖) := by
        calc
          _ ≤ ‖θ t ω - θ₀‖ + ‖γ (t + 1) • (clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω)‖ :=
            norm_sub_le _ _
          _ = ‖θ t ω - θ₀‖ + |γ (t + 1)| *
              ‖clipVec c (g (θ t ω) (z (t + 1) ω)) + ζ (t + 1) ω‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖θ t ω - θ₀‖ + |γ (t + 1)| * (c + ‖ζ (t + 1) ω‖) := by
            gcongr
      have htri3 : ‖θ t ω - θ₀‖ ≤ ‖θ t ω‖ + ‖θ₀‖ := norm_sub_le _ _
      linarith
  have hSA : ∀ a, Measurable (S a) := fun a ↦ hS.comp (measurable_const.prodMk measurable_id)
  refine ⟨Ω, inferInstance, rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)),
    rolloutSpaceMeasure (d := d) μ₀ σ_DP, inferInstance, θ, z, ζ, fun _ ↦ rfl,
    ⟨hc, hσ⟩, measurable_map_pushforward μ₀ hS,
    fun a _ ↦ (Measure.isProbabilityMeasure_map_iff (hSA a).aemeasurable).mpr inferInstance,
    fun _ ↦ hθ₀, hθ_sm_ℱ, hθ_memLp, hz_meas, hζ_meas, fun _ _ ↦ rfl,
    fun t ↦ (hstep_all t).1, fun t ↦ (hstep_all t).2.1, fun t ↦ (hstep_all t).2.2⟩

/-- **Canonical product-space existence of `IsDiceSGDRun`**: for any initial pair `(θ₀, e₀)`,
measurable pushforward performative map `D θ = μ₀.map (S θ)`, measurable gradient `g` satisfying
linear growth `‖g θ (S θ ξ)‖ ≤ G₀ + B₀ * ‖θ‖ + |φ ξ|` with `MemLp φ 2 μ₀`, clipping thresholds
`0 ≤ C₁ ≤ C₂`, privacy noise scale `σ_DP ≥ 0`, and step-size schedule `γ`, there exists a concrete
filtered probability space and rollout `(θ, e, z, ζ)` with `(θ 0, e 0) = (const θ₀, const e₀)`
satisfying `IsDiceSGDRun`. -/
theorem exists_isDiceSGDRun_of_pushforward {d : ℕ} {Ξ : Type u} {Z : Type v} [MeasurableSpace Ξ]
    [MeasurableSpace Z] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {S : EuclideanSpace ℝ (Fin d) → Ξ → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hS : Measurable (Function.uncurry S)) (hg : Measurable (Function.uncurry g))
    {G₀ B₀ : ℝ} {φ : Ξ → ℝ}
    (hφ_lp : MemLp φ 2 μ₀) (hg_growth : ∀ θ ξ, ‖g θ (S θ ξ)‖ ≤ G₀ + B₀ * ‖θ‖ + |φ ξ|)
    {C₁ C₂ σ_DP : ℝ} (hC₁ : 0 ≤ C₁) (hC₁₂ : C₁ ≤ C₂) (hσ : 0 ≤ σ_DP) (γ : ℕ → ℝ)
    (θ₀ e₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (θ e : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (z : ℕ → Ω → Z) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, e 0 ω = e₀) ∧
      IsDiceSGDRun ℱ P (fun θ_val ↦ μ₀.map (S θ_val)) g C₁ C₂ σ_DP γ θ e z ζ := by
  let Ω : Type u := ℕ → Ξ × EuclideanSpace ℝ (Fin d)
  let state : ℕ → Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun t ↦
    Nat.rec (fun _ ↦ (θ₀, e₀))
      (fun k st ω ↦
        let θ_k := (st ω).1
        let e_k := (st ω).2
        let g_k := g θ_k (S θ_k (ω (k + 1)).1)
        (diceParamStep C₁ C₂ (γ (k + 1)) θ_k g_k e_k (ω (k + 1)).2,
         diceErrorStep C₁ C₂ g_k e_k)) t
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (state t ω).1
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (state t ω).2
  let z : ℕ → Ω → Z := fun t ω ↦ S (θ (t - 1) ω) (ω t).1
  let ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (ω t).2
  have hfactor : ∀ t : ℕ,
      ∃ f_t : (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Measurable f_t ∧ ∀ ω, state t ω = f_t ((Set.Iic t).domRestrict ω) := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ ↦ (θ₀, e₀), measurable_const, fun _ ↦ rfl⟩
    | succ t ih =>
      rcases ih with ⟨f_t, hf_t, hst_eq⟩
      let res : (Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d)) →
          (Set.Iic t → Ξ × EuclideanSpace ℝ (Fin d)) :=
        fun h i ↦ h ⟨i.1, Nat.le_succ_of_le i.2⟩
      have hres : Measurable res := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      let st_pre := f_t ∘ res
      let topIdx : Set.Iic (t + 1) := ⟨t + 1, Set.mem_Iic.mpr le_rfl⟩
      have hθ_pre : Measurable (fun h ↦ (st_pre h).1) := measurable_fst.comp (hf_t.comp hres)
      have he_pre : Measurable (fun h ↦ (st_pre h).2) := measurable_snd.comp (hf_t.comp hres)
      have hξ : Measurable
          (fun h : Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d) ↦ (h topIdx).1) :=
        measurable_fst.comp (measurable_pi_apply topIdx)
      have hζ : Measurable
          (fun h : Set.Iic (t + 1) → Ξ × EuclideanSpace ℝ (Fin d) ↦ (h topIdx).2) :=
        measurable_snd.comp (measurable_pi_apply topIdx)
      let g_pre := fun h ↦ g (st_pre h).1 (S (st_pre h).1 (h topIdx).1)
      have hg_pre : Measurable g_pre :=
        hg.comp (hθ_pre.prodMk (hS.comp (hθ_pre.prodMk hξ)))
      have hv_pre : Measurable (fun h ↦ diceGradEst C₁ C₂ (g_pre h) (st_pre h).2) :=
        ((measurable_clipVec hC₁).comp hg_pre).add
          ((measurable_clipVec (hC₁.trans hC₁₂)).comp he_pre)
      let f_succ := fun h ↦
        (diceParamStep C₁ C₂ (γ (t + 1)) (st_pre h).1 (g_pre h) (st_pre h).2 (h topIdx).2,
         diceErrorStep C₁ C₂ (g_pre h) (st_pre h).2)
      have hf_succ : Measurable f_succ :=
        (hθ_pre.sub ((hv_pre.add hζ).const_smul (γ (t + 1)))).prodMk
          ((he_pre.add hg_pre).sub hv_pre)
      refine ⟨f_succ, hf_succ, fun ω ↦ ?_⟩
      change (diceParamStep C₁ C₂ (γ (t + 1)) (state t ω).1
          (g (state t ω).1 (S (state t ω).1 (ω (t + 1)).1)) (state t ω).2 (ω (t + 1)).2,
        diceErrorStep C₁ C₂ (g (state t ω).1 (S (state t ω).1 (ω (t + 1)).1)) (state t ω).2) =
        f_succ _
      dsimp only [f_succ, st_pre, g_pre, topIdx, Function.comp_def, res]
      rw [hst_eq ω]
      rfl
  have hθ_sm_ℱ : ∀ t,
      StronglyMeasurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (θ t) := by
    intro t
    rcases hfactor t with ⟨f_t, hf_t, hst_eq⟩
    have hm : Measurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (θ t) := by
      have heq : θ t = (Prod.fst ∘ f_t) ∘ (Set.Iic t).domRestrict :=
        funext fun ω ↦ congrArg Prod.fst (hst_eq ω)
      rw [rolloutPrefixFiltration_apply, heq]
      exact (measurable_fst.comp hf_t).comp (Measurable.of_comap_le le_rfl)
    exact hm.stronglyMeasurable
  have he_sm_ℱ : ∀ t,
      StronglyMeasurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (e t) := by
    intro t
    rcases hfactor t with ⟨f_t, hf_t, hst_eq⟩
    have hm : Measurable[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] (e t) := by
      have heq : e t = (Prod.snd ∘ f_t) ∘ (Set.Iic t).domRestrict :=
        funext fun ω ↦ congrArg Prod.snd (hst_eq ω)
      rw [rolloutPrefixFiltration_apply, heq]
      exact (measurable_snd.comp hf_t).comp (Measurable.of_comap_le le_rfl)
    exact hm.stronglyMeasurable
  have hθ_meas : ∀ t, Measurable (θ t) :=
    fun t ↦ (hθ_sm_ℱ t).measurable.mono
      ((rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d))).le t) le_rfl
  have he_meas : ∀ t, Measurable (e t) :=
    fun t ↦ (he_sm_ℱ t).measurable.mono
      ((rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d))).le t) le_rfl
  have hz_meas : ∀ t, Measurable (z (t + 1)) := fun t ↦
    hS.comp ((hθ_meas t).prodMk (measurable_fst.comp (measurable_pi_apply (t + 1))))
  have hζ_meas : ∀ t, Measurable (ζ (t + 1)) := fun t ↦
    measurable_snd.comp (measurable_pi_apply (t + 1))
  have hstep_all : ∀ t,
      (∀ B, MeasurableSet[rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t] B →
        ∀ A, MeasurableSet A →
          rolloutSpaceMeasure (d := d) μ₀ σ_DP (B ∩ z (t + 1) ⁻¹' A) =
            ∫⁻ ω in B, (μ₀.map (S (θ t ω))) A ∂rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
      Indep (rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)) t ⊔
          MeasurableSpace.comap (z (t + 1)) inferInstance)
        (MeasurableSpace.comap (ζ (t + 1)) inferInstance)
        (rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
      HasLaw (ζ (t + 1))
        (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    intro t
    rcases hfactor t with ⟨f_t, hf_t, hst_eq⟩
    have haux := rollout_step_condLaw_and_indep (μ₀ := μ₀) (σ_DP := σ_DP) hS
      (measurable_fst.comp hf_t)
    have hθ_pt : ∀ ω : Ω, (Prod.fst ∘ f_t) ((Set.Iic t).domRestrict ω) = θ t ω :=
      fun ω ↦ (congrArg Prod.fst (hst_eq ω)).symm
    have hz_fun : (fun ω : Ω ↦ S ((Prod.fst ∘ f_t) ((Set.Iic t).domRestrict ω)) (ω (t + 1)).1) =
        z (t + 1) := by
      ext ω
      simp only [z, add_tsub_cancel_right]
      rw [hθ_pt ω]
    have hζ_fun : (fun ω : Ω ↦ (ω (t + 1)).2) = ζ (t + 1) := rfl
    rw [hz_fun, hζ_fun] at haux
    simp_rw [hθ_pt] at haux
    exact haux
  have hξ_lp : ∀ t, MemLp (fun ω : Ω ↦ |φ (ω (t + 1)).1|) 2
      (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    intro t
    have hmp : MeasurePreserving (fun ω : Ω ↦ (ω (t + 1)).1)
        (rolloutSpaceMeasure (d := d) μ₀ σ_DP) μ₀ := by
      refine ⟨measurable_fst.comp (measurable_pi_apply (t + 1)), ?_⟩
      have hcomp : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω : Ω ↦ (ω (t + 1)).1) =
          ((rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω : Ω ↦ ω (t + 1))).map Prod.fst :=
        (Measure.map_map measurable_fst (measurable_pi_apply (t + 1))).symm
      have hev : (rolloutSpaceMeasure (d := d) μ₀ σ_DP).map (fun ω : Ω ↦ ω (t + 1)) =
          μ₀.prod (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
        unfold rolloutSpaceMeasure
        exact Measure.infinitePi_map_eval _ (t + 1)
      rw [hcomp, hev]
      exact Measure.fst_prod
    simpa only [Function.comp_def, Real.norm_eq_abs] using hφ_lp.norm.comp_measurePreserving hmp
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC₁₂
  have hmemLp_both : ∀ t, MemLp (θ t) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) ∧
      MemLp (e t) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
    intro t
    induction t with
    | zero => exact ⟨memLp_const θ₀, memLp_const e₀⟩
    | succ t ih =>
      have hζ_lp : MemLp (ζ (t + 1)) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
        memLp_two_multivariateGaussianNoise (hζ_meas t) (hstep_all t).2.2
      have hθ_dom : MemLp (fun ω ↦ |γ (t + 1)| * (C₁ + C₂) + ‖θ t ω‖ +
          |γ (t + 1)| * ‖ζ (t + 1) ω‖) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
        ((memLp_const _).add ih.1.norm).add (hζ_lp.norm.const_mul |γ (t + 1)|)
      have hθ_succ : MemLp (θ (t + 1)) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
        refine hθ_dom.mono' (hθ_meas (t + 1)).stronglyMeasurable.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        have hv : ‖diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω)‖ ≤ C₁ + C₂ :=
          (norm_add_le _ _).trans (add_le_add (norm_clipVec_le hC₁) (norm_clipVec_le hC₂))
        have hvζ : ‖diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω) + ζ (t + 1) ω‖ ≤
            C₁ + C₂ + ‖ζ (t + 1) ω‖ := by
          linarith [norm_add_le (diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω))
            (ζ (t + 1) ω)]
        have hstep_eq : θ (t + 1) ω =
            θ t ω - γ (t + 1) •
              (diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω) + ζ (t + 1) ω) := rfl
        have h1 : ‖θ (t + 1) ω‖ ≤ ‖θ t ω‖ + |γ (t + 1)| * (C₁ + C₂ + ‖ζ (t + 1) ω‖) := by
          rw [hstep_eq]
          calc
            _ ≤ ‖θ t ω‖ +
                ‖γ (t + 1) •
                  (diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω) + ζ (t + 1) ω)‖ :=
              norm_sub_le _ _
            _ = ‖θ t ω‖ + |γ (t + 1)| *
                ‖diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω) + ζ (t + 1) ω‖ := by
              rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖θ t ω‖ + |γ (t + 1)| * (C₁ + C₂ + ‖ζ (t + 1) ω‖) := by
              gcongr
        linarith
      have he_dom : MemLp (fun ω ↦ (max G₀ 0 + C₁ + C₂) + ‖e t ω‖ +
          B₀ * ‖θ t ω‖ + |φ (ω (t + 1)).1|) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) :=
        (((memLp_const _).add ih.2.norm).add (ih.1.norm.const_mul B₀)).add (hξ_lp t)
      have he_succ : MemLp (e (t + 1)) 2 (rolloutSpaceMeasure (d := d) μ₀ σ_DP) := by
        refine he_dom.mono' (he_meas (t + 1)).stronglyMeasurable.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        have hv : ‖diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω)‖ ≤ C₁ + C₂ :=
          (norm_add_le _ _).trans (add_le_add (norm_clipVec_le hC₁) (norm_clipVec_le hC₂))
        have hg_le : ‖g (θ t ω) (z (t + 1) ω)‖ ≤ max G₀ 0 + B₀ * ‖θ t ω‖ + |φ (ω (t + 1)).1| :=
          (hg_growth (θ t ω) (ω (t + 1)).1).trans (by linarith [le_max_left G₀ 0])
        have he_eq : e (t + 1) ω = e t ω + g (θ t ω) (z (t + 1) ω) -
            diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω) := rfl
        have h1 : ‖e (t + 1) ω‖ ≤ ‖e t ω‖ + ‖g (θ t ω) (z (t + 1) ω)‖ + (C₁ + C₂) := by
          rw [he_eq]
          calc
            _ ≤ ‖e t ω + g (θ t ω) (z (t + 1) ω)‖ +
                ‖diceGradEst C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω)‖ := norm_sub_le _ _
            _ ≤ (‖e t ω‖ + ‖g (θ t ω) (z (t + 1) ω)‖) + (C₁ + C₂) :=
              add_le_add (norm_add_le _ _) hv
        linarith
      exact ⟨hθ_succ, he_succ⟩
  have hSA : ∀ a, Measurable (S a) := fun a ↦ hS.comp (measurable_const.prodMk measurable_id)
  refine ⟨Ω, inferInstance, rolloutPrefixFiltration Ξ (EuclideanSpace ℝ (Fin d)),
    rolloutSpaceMeasure (d := d) μ₀ σ_DP, inferInstance, θ, e, z, ζ, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨hC₁, hC₁₂, hσ⟩, measurable_map_pushforward μ₀ hS,
    fun a ↦ (Measure.isProbabilityMeasure_map_iff (hSA a).aemeasurable).mpr inferInstance,
    hθ_sm_ℱ, he_sm_ℱ, fun t ↦ (hmemLp_both t).1, fun t ↦ (hmemLp_both t).2,
    hz_meas, hζ_meas, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun t ↦ (hstep_all t).1, fun t ↦ (hstep_all t).2.1, fun t ↦ (hstep_all t).2.2⟩

end Papers.arxiv_2404_10995
