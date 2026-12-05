module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bárány, Michał Rams, "Smoothness of
   random self-similar measures on the line and the existence of interior points",
   arXiv:2412.06008, https://arxiv.org/abs/2412.06008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06008.HolderDensity

import PaperLib.Analysis.Bochner.PlancherelDensity

/-!
# Almost-Sure Hölder Smoothness and Interior Points (`arXiv:2412.06008`, §§1, 3)

Almost-sure global Hölder continuous compactly supported density of the randomly perturbed
self-similar measure $\nu_{\underline{\Theta}}$, almost-sure open intervals and nonempty interior
inside the random self-similar attractor $\Lambda_{\underline{\Theta}}$, deterministic subcritical
similarity-dimension and symbolic local-dimension sharpness, and a concrete joint 3-branch witness
for Balázs Bárány and Michał Rams, *Smoothness of random self-similar measures on the line and the
existence of interior points*
(`internalpoints_revision_M.tex`, §§1, 3).

## Main declarations

- **Almost-sure global Hölder continuous compactly supported density**:
  `Papers.arxiv_2412_06008.ae_boundedTreeMeasure_absolutelyContinuous_and_holderDensity_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_holderDensity_forall_lt`.
- **Almost-sure open intervals inside the random attractor**:
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_interior_randomAttractor_nonempty`.
- **Deterministic sharpness & joint three-branch witness**:
  `Papers.arxiv_2412_06008.volume_randomAttractor_eq_zero_of_similarityDim_lt_one`,
  `Papers.arxiv_2412_06008.not_exists_bdd_density_randomProjMeasure_of_frequently_gt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_threeBranch_holderDensity_and_interior`.

## Source correspondence

`internalpoints_revision_M.tex`, Sections 1 & 3:
- Theorem 1.1 (`\label{thm:main}`, ll. 232–234, 587–598):
  `Papers.arxiv_2412_06008.ae_boundedTreeMeasure_absolutelyContinuous_and_holderDensity_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_holderDensity_forall_lt`.
- Corollary 1.2 (`\label{cor}`, ll. 238–240, 600–602):
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor_of_one_lt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_interior_randomAttractor_nonempty`.
- Section 1 sharpness remarks (ll. 242–246) and joint B-spline witness:
  `Papers.arxiv_2412_06008.volume_randomAttractor_eq_zero_of_similarityDim_lt_one`,
  `Papers.arxiv_2412_06008.not_exists_bdd_density_randomProjMeasure_of_frequently_gt`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_threeBranch_holderDensity_and_interior`.

## Formalization notes

Both top-level results (`\label{thm:main}` and `\label{cor}`) hold under their exact published
hypotheses; see `TreeMoments` for the $-1 - 2\gamma$ exponent note in l. 539 and `DensityProcess`
for the product-completion measurability clarification on Lemma 2.4.
-/

public section

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2412_06008

/-! ### Section 1: Almost-Sure Global Hölder Continuous Density (`\label{thm:main}`) -/

section MainTheorem

private lemma nonneg_of_continuous_Icc_of_ae_nonneg {a b : ℝ} (hab : a < b)
    {h : Set.Icc a b → ℝ} (hcont : Continuous h)
    (hae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc a b)), ∀ hx : x ∈ Set.Icc a b, 0 ≤ h ⟨x, hx⟩) :
    ∀ x : Set.Icc a b, 0 ≤ h x := by
  intro x₀
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) (-h x₀) (by linarith)
  set u : ℝ := max a (x₀.1 - δ / 2)
  set v : ℝ := min b (x₀.1 + δ / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [x₀.2.1])) (lt_min (by linarith [x₀.2.2]) (by linarith))
  have hsub_I : Set.Ioo u v ⊆ Set.Icc a b := fun y hy ↦
    ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
  have hpos : 0 < (volume.restrict (Set.Icc a b)) (Set.Ioo u v) := by
    rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hsub_I,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hsub : Set.Ioo u v ⊆ {y : ℝ | ¬ ∀ hy : y ∈ Set.Icc a b, 0 ≤ h ⟨y, hy⟩} := by
    intro y hy hall
    have hyI : y ∈ Set.Icc a b := hsub_I hy
    have hdist : dist (⟨y, hyI⟩ : Set.Icc a b) x₀ < δ := by
      change |y - x₀.1| < δ
      rw [abs_sub_lt_iff]
      have hv : y < x₀.1 + δ / 2 := hy.2.trans_le (min_le_right b (x₀.1 + δ / 2))
      have hu : x₀.1 - δ / 2 < y := (le_max_right a (x₀.1 - δ / 2)).trans_lt hy.1
      exact ⟨by linarith, by linarith⟩
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hall hyI, hclose.2]
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma eq_zero_on_Icc_of_continuous_Icc_of_ae_zero {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) {h : Set.Icc a b → ℝ} (hcont : Continuous h)
    (hae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioo c d)), ∀ hx : x ∈ Set.Icc a b, h ⟨x, hx⟩ = 0)
    (x₀ : Set.Icc a b) (hx₀ : x₀.1 ∈ Set.Icc c d) : h x₀ = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) |h x₀| (abs_pos.mpr hne)
  set u : ℝ := max c (x₀.1 - δ / 2)
  set v : ℝ := min d (x₀.1 + δ / 2)
  have huv : u < v :=
    max_lt (lt_min hcd (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hsub_Ioo : Set.Ioo u v ⊆ Set.Ioo c d := fun y hy ↦
    ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hpos : 0 < (volume.restrict (Set.Ioo c d)) (Set.Ioo u v) := by
    rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hsub_Ioo,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hsub : Set.Ioo u v ⊆ {y : ℝ | ¬ ∀ hy : y ∈ Set.Icc a b, h ⟨y, hy⟩ = 0} := by
    intro y hy hall
    have hyI : y ∈ Set.Icc a b :=
      ⟨hac.trans ((le_max_left _ _).trans hy.1.le), (hy.2.le.trans (min_le_left _ _)).trans hdb⟩
    have hdist : dist (⟨y, hyI⟩ : Set.Icc a b) x₀ < δ := by
      change |y - x₀.1| < δ
      rw [abs_sub_lt_iff]
      have hv : y < x₀.1 + δ / 2 := hy.2.trans_le (min_le_right d (x₀.1 + δ / 2))
      have hu : x₀.1 - δ / 2 < y := (le_max_right c (x₀.1 - δ / 2)).trans_lt hy.1
      exact ⟨by linarith, by linarith⟩
    have hlt := hδ hdist
    rw [Real.dist_eq, hall hyI, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma holderWith_extend_zero_of_Icc {R : ℝ} (hR : 0 ≤ R) {L β : ℝ≥0}
    {g₀ : Set.Icc (-(R + 1)) (R + 1) → ℝ}
    (hleft : ∀ x : Set.Icc (-(R + 1)) (R + 1), x.1 ≤ -R → g₀ x = 0)
    (hright : ∀ x : Set.Icc (-(R + 1)) (R + 1), R ≤ x.1 → g₀ x = 0)
    (hHold : HolderWith L β g₀) :
    HolderWith L β (fun x : ℝ ↦ if hx : x ∈ Set.Icc (-(R + 1)) (R + 1) then g₀ ⟨x, hx⟩ else 0) := by
  let f : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (-(R + 1)) (R + 1) then g₀ ⟨x, hx⟩ else 0
  have haux {x y : ℝ} (hx : x ∈ Set.Icc (-(R + 1)) (R + 1))
      (hy : y ∉ Set.Icc (-(R + 1)) (R + 1)) :
      edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
    have hfy : f y = 0 := dite_eq_right hy
    have hfx : f x = g₀ ⟨x, hx⟩ := dite_eq_left hx
    rw [hfx, hfy]
    rcases lt_or_ge y (-(R + 1)) with hylt | hyge
    · let z : Set.Icc (-(R + 1)) (R + 1) := ⟨-(R + 1), le_rfl, by linarith⟩
      have hz0 : g₀ z = 0 := hleft z (by change -(R + 1) ≤ -R; linarith)
      rw [← hz0]
      have hed : edist (⟨x, hx⟩ : Set.Icc (-(R + 1)) (R + 1)) z ≤ edist x y := by
        change edist x (-(R + 1)) ≤ edist x y
        rw [edist_dist, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hx.1]),
          abs_of_nonneg (by linarith [hx.1])]
        linarith
      exact (hHold ⟨x, hx⟩ z).trans (by gcongr)
    · have hygt : R + 1 < y := lt_of_not_ge fun hyle ↦ hy ⟨hyge, hyle⟩
      let z : Set.Icc (-(R + 1)) (R + 1) := ⟨R + 1, by linarith, le_rfl⟩
      have hz0 : g₀ z = 0 := hright z (by change R ≤ R + 1; linarith)
      rw [← hz0]
      have hed : edist (⟨x, hx⟩ : Set.Icc (-(R + 1)) (R + 1)) z ≤ edist x y := by
        change edist x (R + 1) ≤ edist x y
        rw [edist_dist, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hx.2]),
          abs_of_nonpos (by linarith [hx.2])]
        linarith
      exact (hHold ⟨x, hx⟩ z).trans (by gcongr)
  intro x y
  change edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y ^ (β : ℝ)
  by_cases hx : x ∈ Set.Icc (-(R + 1)) (R + 1) <;> by_cases hy : y ∈ Set.Icc (-(R + 1)) (R + 1)
  · dsimp only [f]
    rw [dite_eq_left hx, dite_eq_left hy]
    exact hHold ⟨x, hx⟩ ⟨y, hy⟩
  · exact haux hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]
    exact haux hy hx
  · dsimp only [f]
    rw [dite_eq_right hx, dite_eq_right hy, edist_self]
    exact bot_le

private lemma eq_of_continuous_nonneg_withDensity_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_nn : ∀ x : ℝ, 0 ≤ f₁ x) (hf₂_nn : ∀ x : ℝ, 0 ≤ f₂ x)
    (hwd : volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f₁ x)) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f₂ x))) :
    f₁ = f₂ := by
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hf₁_cont.measurable.ennreal_ofReal.aemeasurable
    hf₂_cont.measurable.ennreal_ofReal.aemeasurable).mp hwd
  have hae_real : f₁ =ᵐ[volume] f₂ := by
    filter_upwards [hae] with x hx
    have h := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (hf₁_nn x), ENNReal.toReal_ofReal (hf₂_nn x)] at h
  exact (hf₁_cont.ae_eq_iff_eq volume hf₂_cont).mp hae_real

private lemma ae_boundedTreeMeasure_ae_restrict_eq_randomDensity
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M)
    {g_I : randomSupportInterval r t B → BoundedPerturbSpace ι B → ℝ}
    (hg_meas : ∀ x : randomSupportInterval r t B, Measurable (g_I x))
    (hg_mod : ∀ x : carlesonGoodPoints r t μ B θLaw,
      boundedTreeMeasure (B := B) ι θLaw
        {Θ | randomDensity r t μ Θ x =
          g_I ⟨x.1, carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw x.2⟩ Θ} = 1)
    (hg_cont : ∀ Θ : BoundedPerturbSpace ι B,
      Continuous (fun x : randomSupportInterval r t B ↦ g_I x Θ)) :
    ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      ∀ᵐ x : ℝ ∂(volume.restrict (randomSupportInterval r t B)),
        ∀ hx : x ∈ randomSupportInterval r t B,
          g_I ⟨x, hx⟩ Θ = randomDensity r t μ Θ x := by
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  let I : Set ℝ := randomSupportInterval r t B
  have hsI : MeasurableSet I := (isCompact_randomSupportInterval r t B).isClosed.measurableSet
  have hne_I : Nonempty I := (nonempty_randomSupportInterval t B hr1).to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq I
  let μ_sub : Measure I := (volume : Measure ℝ).comap Subtype.val
  have hμ_sub_fin : IsFiniteMeasure μ_sub := by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply hsI, Set.image_univ, Subtype.range_coe]
    exact (isCompact_randomSupportInterval r t B).measure_lt_top
  obtain ⟨G, hG_meas, hG_ae, -⟩ :=
    exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq μ_sub
      (f := fun q : I × BoundedPerturbSpace ι B ↦ g_I q.1 q.2) hd (.of_forall hg_cont)
      (fun i ↦ hg_meas (d i))
  let E : Set (I × BoundedPerturbSpace ι B) :=
    {q | randomDensity r t μ q.2 q.1.1 ≠ G q}
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun ((measurable_uncurry_randomDensity (t := t) (B := B) μ hr0 hr1).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) hG_meas).compl
  have hbad_I_zero : μ_sub {x : I | x.1 ∉ carlesonGoodPoints r t μ B θLaw} = 0 := by
    rw [comap_subtype_coe_apply hsI, show Subtype.val ''
        {x : I | x.1 ∉ carlesonGoodPoints r t μ B θLaw} =
        I \ carlesonGoodPoints r t μ B θLaw by
      ext y
      constructor
      · rintro ⟨⟨x, hxI⟩, hng, rfl⟩
        exact ⟨hxI, hng⟩
      · rintro ⟨hyI, hng⟩
        exact ⟨⟨y, hyI⟩, hng, rfl⟩]
    exact volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero_of_fourierPowerDecay
      hr0 hr1 hμ hsupp hθ hM
  have hE_prod_zero : (μ_sub.prod P) E = 0 := by
    rw [Measure.prod_apply hE_meas]
    have hae_slice : ∀ᵐ x : I ∂μ_sub, P ((fun Θ ↦ (x, Θ)) ⁻¹' E) = 0 := by
      filter_upwards [ae_iff.mpr (by simpa using hbad_I_zero)] with x hxG
      have hmod_x : ∀ᵐ Θ ∂P, randomDensity r t μ Θ x.1 = g_I x Θ := by
        have h1 := hg_mod ⟨x.1, hxG⟩
        have hmeas_eq : MeasurableSet {Θ : BoundedPerturbSpace ι B |
            randomDensity r t μ Θ x.1 = g_I x Θ} :=
          measurableSet_eq_fun (measurable_randomDensity_left (t := t) μ hr0 hr1 x.1) (hg_meas x)
        exact ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_eq).mpr (by simpa using h1))
      have hae_eq : ∀ᵐ Θ ∂P, randomDensity r t μ Θ x.1 = G (x, Θ) := by
        filter_upwards [hmod_x, hG_ae] with Θ h1 h2
        exact h1.trans (h2 x).symm
      exact ae_iff.mp hae_eq
    simpa using lintegral_congr_ae hae_slice
  rw [Measure.prod_apply_symm hE_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hE_meas)] at hE_prod_zero
  filter_upwards [hG_ae, hE_prod_zero] with Θ hGΘ hEΘ
  have hmap_sub : μ_sub.map Subtype.val = volume.restrict I :=
    map_comap_subtype_coe hsI volume
  rw [← hmap_sub, (MeasurableEmbedding.subtype_coe hsI).ae_map_iff]
  filter_upwards [ae_iff.mpr hEΘ] with x hx_eq hxI
  exact (hGΘ ⟨x.1, hxI⟩).symm.trans hx_eq.symm

private lemma ae_boundedTreeMeasure_holderDensity_of_lt
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M)
    {β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ : (β : ℝ) < min ((min (s' - 1) (M - 1)) / 2) 1) :
    ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        ∃ f : ℝ → ℝ,
          Continuous f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ (coeBoundedPerturb Θ) =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) ∧
          ∀ δ : ℝ≥0, (δ : ℝ) ≤ (β : ℝ) → ∃ L : ℝ≥0, HolderWith L δ f := by
  cases nonempty_fintype ι
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hL2 := ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two
    (t := t) hr0 hr1 hμ hsupp hθ hM
  obtain ⟨g_I, hg_meas, hg_mod, hg_cont, hg_hold⟩ :=
    exists_holderModification_randomSupportInterval (t := t) hr0 hr1 hμ hsupp hθ hβ0 hβ
  have hae_rd := ae_boundedTreeMeasure_ae_restrict_eq_randomDensity hr0 hr1 hμ hsupp hθ hM
    hg_meas hg_mod hg_cont
  filter_upwards [hL2, hae_rd] with Θ hL2Θ hae_g_rd
  obtain ⟨hac, -⟩ := hL2Θ
  refine ⟨hac, ?_⟩
  let νΘ : Measure ℝ := randomProjMeasure r t μ (coeBoundedPerturb Θ)
  let I : Set ℝ := randomSupportInterval r t B
  have hsI : MeasurableSet I := (isCompact_randomSupportInterval r t B).isClosed.measurableSet
  let R : ℝ := randomSupportRadius r t B
  have hR_nn : 0 ≤ R := randomSupportRadius_nonneg t B hr1
  have hI_eq : I = Set.Icc (-(R + 1)) (R + 1) := randomSupportInterval_def r t B
  have mem_I_iff {y : ℝ} : y ∈ I ↔ y ∈ Set.Icc (-(R + 1)) (R + 1) := by rw [hI_eq]
  have hae_g_rn : ∀ᵐ x : ℝ ∂(volume.restrict I), ∀ hx : x ∈ I,
      g_I ⟨x, hx⟩ Θ = (νΘ.rnDeriv volume x).toReal := by
    filter_upwards [hae_g_rd, ae_restrict_of_ae (ae_randomDensity_eq_rnDeriv r t μ Θ)]
      with x hxg hxrn hx
    exact (hxg hx).trans hxrn
  have hae_compl_rn : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-R) R)ᶜ),
      (νΘ.rnDeriv volume x).toReal = 0 := by
    have h0 : νΘ (Set.Icc (-R) R)ᶜ = 0 :=
      randomProjMeasure_compl_Icc_randomSupportRadius_eq_zero μ hr0 hr1 (abs_coeBoundedPerturb_le Θ)
    have hwd := eq_withDensity_ofReal_rnDeriv hac
    have hlint0 : ∫⁻ x in (Set.Icc (-R) R)ᶜ,
        ENNReal.ofReal ((νΘ.rnDeriv volume x).toReal) ∂volume = 0 := by
      rw [← withDensity_apply _ measurableSet_Icc.compl, ← hwd]
      exact h0
    have hm_rn : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal ((νΘ.rnDeriv volume x).toReal))
        (volume.restrict (Set.Icc (-R) R)ᶜ) :=
      (Measure.measurable_rnDeriv νΘ volume).ennreal_toReal.ennreal_ofReal.aemeasurable
    filter_upwards [(lintegral_eq_zero_iff' hm_rn).mp hlint0] with x hx0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx0) ENNReal.toReal_nonneg
  let g₀ : Set.Icc (-(R + 1)) (R + 1) → ℝ := fun x ↦ g_I ⟨x.1, mem_I_iff.mpr x.2⟩ Θ
  have hg₀_cont : Continuous g₀ :=
    (hg_cont Θ).comp (continuous_inclusion hI_eq.symm.subset)
  have hg₀_nn : ∀ x : Set.Icc (-(R + 1)) (R + 1), 0 ≤ g₀ x := by
    refine nonneg_of_continuous_Icc_of_ae_nonneg (by linarith) hg₀_cont ?_
    have hae_Icc : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-(R + 1)) (R + 1))),
        ∀ hx : x ∈ I, g_I ⟨x, hx⟩ Θ = randomDensity r t μ Θ x := by
      rwa [← hI_eq]
    filter_upwards [hae_Icc] with x hxg hx
    change 0 ≤ g_I ⟨x, mem_I_iff.mpr hx⟩ Θ
    rw [hxg (mem_I_iff.mpr hx)]
    exact randomDensity_nonneg r t μ Θ x
  have hg₀_left : ∀ x : Set.Icc (-(R + 1)) (R + 1), x.1 ≤ -R → g₀ x = 0 := by
    intro x hxle
    refine eq_zero_on_Icc_of_continuous_Icc_of_ae_zero le_rfl (by linarith) (by linarith) hg₀_cont
      ?_ x ⟨x.2.1, hxle⟩
    have hsub1 : Set.Ioo (-(R + 1)) (-R) ⊆ I :=
      fun y hy ↦ mem_I_iff.mpr ⟨hy.1.le, hy.2.le.trans (by linarith)⟩
    have hsub2 : Set.Ioo (-(R + 1)) (-R) ⊆ (Set.Icc (-R) R)ᶜ := fun y hy hyc ↦
      not_lt_of_ge hyc.1 hy.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hae_g_rn,
      ae_restrict_of_ae_restrict_of_subset hsub2 hae_compl_rn] with y hyg hy0 hy
    exact (hyg (mem_I_iff.mpr hy)).trans hy0
  have hg₀_right : ∀ x : Set.Icc (-(R + 1)) (R + 1), R ≤ x.1 → g₀ x = 0 := by
    intro x hxge
    refine eq_zero_on_Icc_of_continuous_Icc_of_ae_zero (by linarith) (by linarith) le_rfl hg₀_cont
      ?_ x ⟨hxge, x.2.2⟩
    have hsub1 : Set.Ioo R (R + 1) ⊆ I :=
      fun y hy ↦ mem_I_iff.mpr ⟨(by linarith : -(R + 1) ≤ R).trans hy.1.le, hy.2.le⟩
    have hsub2 : Set.Ioo R (R + 1) ⊆ (Set.Icc (-R) R)ᶜ := fun y hy hyc ↦
      not_lt_of_ge hyc.2 hy.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hae_g_rn,
      ae_restrict_of_ae_restrict_of_subset hsub2 hae_compl_rn] with y hyg hy0 hy
    exact (hyg (mem_I_iff.mpr hy)).trans hy0
  let f : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc (-(R + 1)) (R + 1) then g₀ ⟨x, hx⟩ else 0
  have hf_hold : ∀ δ : ℝ≥0, (δ : ℝ) ≤ (β : ℝ) → ∃ L : ℝ≥0, HolderWith L δ f := by
    intro δ hδβ
    obtain ⟨L, hL⟩ := hg_hold Θ δ hδβ
    have hL₀ : HolderWith L δ g₀ := fun u v ↦
      hL ⟨u.1, mem_I_iff.mpr u.2⟩ ⟨v.1, mem_I_iff.mpr v.2⟩
    exact ⟨L, holderWith_extend_zero_of_Icc hR_nn hg₀_left hg₀_right hL₀⟩
  obtain ⟨L_β, hL_β⟩ := hf_hold β le_rfl
  have hf_cont : Continuous f := hL_β.continuous (NNReal.coe_pos.mp hβ0)
  have hf_nn (x : ℝ) : 0 ≤ f x := by
    dsimp only [f]
    split_ifs with hx
    · exact hg₀_nn ⟨x, hx⟩
    · exact le_rfl
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun x hx_ne ↦ ?_
    rw [Function.mem_support] at hx_ne
    by_cases hxI : x ∈ Set.Icc (-(R + 1)) (R + 1)
    · dsimp only [f] at hx_ne
      rw [dite_eq_left hxI] at hx_ne
      refine ⟨?_, ?_⟩
      · by_contra hlt; exact hx_ne (hg₀_left ⟨x, hxI⟩ (not_le.mp hlt).le)
      · by_contra hgt; exact hx_ne (hg₀_right ⟨x, hxI⟩ (not_le.mp hgt).le)
    · dsimp only [f] at hx_ne
      rw [dite_eq_right hxI] at hx_ne
      exact (hx_ne rfl).elim
  have hf_wd : randomProjMeasure r t μ (coeBoundedPerturb Θ) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) := by
    rw [eq_withDensity_ofReal_rnDeriv hac]
    refine withDensity_congr_ae ?_
    have hae_in : ∀ᵐ x : ℝ ∂(volume.restrict I),
        ENNReal.ofReal (f x) = ENNReal.ofReal ((νΘ.rnDeriv volume x).toReal) := by
      filter_upwards [self_mem_ae_restrict hsI, hae_g_rn] with x hxI hxg
      have hxR : x ∈ Set.Icc (-(R + 1)) (R + 1) := mem_I_iff.mp hxI
      dsimp only [f]
      rw [dite_eq_left hxR]
      exact congrArg ENNReal.ofReal (hxg hxI)
    have hae_out : ∀ᵐ x : ℝ ∂(volume.restrict Iᶜ),
        ENNReal.ofReal (f x) = ENNReal.ofReal ((νΘ.rnDeriv volume x).toReal) := by
      have hsub_compl : Iᶜ ⊆ (Set.Icc (-R) R)ᶜ := Set.compl_subset_compl.mpr fun y hy ↦
        mem_I_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      filter_upwards [self_mem_ae_restrict hsI.compl,
        ae_restrict_of_ae_restrict_of_subset hsub_compl hae_compl_rn] with x hxnotI hx0
      have hxnotR : x ∉ Set.Icc (-(R + 1)) (R + 1) := fun hxR ↦ hxnotI (mem_I_iff.mpr hxR)
      dsimp only [f]
      rw [dite_eq_right hxnotR, hx0]
    rw [ae_restrict_iff' hsI] at hae_in
    rw [ae_restrict_iff' hsI.compl] at hae_out
    filter_upwards [hae_in, hae_out] with x h1 h2
    by_cases hxI : x ∈ I
    · exact (h1 hxI).symm
    · exact (h2 hxI).symm
  exact ⟨f, hf_cont, hf_cs, hf_nn, hf_wd, hf_hold⟩

/-- **Almost-sure global Hölder continuous compactly supported density on
`Dynamics.boundedTreeMeasure`** for $1 < M$: almost surely $\nu_{\underline{\Theta}} \ll
\mathrm{volume}$ with a nonnegative compactly supported globally Hölder continuous density on
$\mathbb{R}$. -/
theorem ae_boundedTreeMeasure_absolutelyContinuous_and_holderDensity_of_one_lt
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        ∃ (γ L : ℝ≥0) (f : ℝ → ℝ),
          0 < (γ : ℝ) ∧
          HolderWith L γ f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ (coeBoundedPerturb Θ) =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) := by
  set B_max : ℝ := min ((min (s' - 1) (M - 1)) / 2) 1
  have hB_pos : 0 < B_max := lt_min (div_pos (lt_min (sub_pos.mpr hμ.one_lt) (sub_pos.mpr hM))
    (by norm_num)) zero_lt_one
  let β₀ : ℝ≥0 := ⟨B_max / 2, by positivity⟩
  have hβ₀_pos : 0 < (β₀ : ℝ) := by change 0 < B_max / 2; positivity
  have hβ₀_lt : (β₀ : ℝ) < B_max := by change B_max / 2 < B_max; linarith
  filter_upwards [ae_boundedTreeMeasure_holderDensity_of_lt (t := t) hr0 hr1 hμ hsupp hθ hM
    hβ₀_pos hβ₀_lt] with Θ hΘ
  obtain ⟨hac, f, -, hf_cs, hf_nn, hf_wd, hf_hold⟩ := hΘ
  obtain ⟨L, hL⟩ := hf_hold β₀ le_rfl
  exact ⟨hac, β₀, L, f, hβ₀_pos, hL, hf_cs, hf_nn, hf_wd⟩

/-- **Almost-sure global Hölder continuous compactly supported density on
`Dynamics.treePerturbMeasure`** under $1 < M$. -/
theorem ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity_of_one_lt
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {C M : ℝ} {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw)
    (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      randomProjMeasure r t μ Θ ≪ volume ∧
        ∃ (γ L : ℝ≥0) (f : ℝ → ℝ),
          0 < (γ : ℝ) ∧
          HolderWith L γ f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ Θ =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) := by
  have hθ_prob : IsProbabilityMeasure θLaw := hcs.isProbabilityMeasure
  obtain ⟨B, -, hsupp⟩ := hcs.exists_Icc_compl_eq_zero
  exact ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp
    (ae_boundedTreeMeasure_absolutelyContinuous_and_holderDensity_of_one_lt hr0 hr1 hμ hsupp hθ hM)

/-- **Almost-sure global Hölder continuous compactly supported density of
`Dynamics.randomProjMeasure`**: if $\mu$ satisfies `Dynamics.HasSymbolicLocalDimGt r K s' μ` and
`θLaw` is a compactly supported probability law satisfying `Dynamics.HasFourierPowerDecay C M θLaw`
with $s' \le M$, then for `treePerturbMeasure`-almost every $\underline{\Theta}$,
$\nu_{\underline{\Theta}}$ is absolutely continuous with respect to Lebesgue measure and admits a
nonnegative compactly supported globally Hölder continuous density on $\mathbb{R}$. -/
theorem ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {C M : ℝ} {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw)
    (hθ : HasFourierPowerDecay C M θLaw) (hMs' : s' ≤ M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      randomProjMeasure r t μ Θ ≪ volume ∧
        ∃ (γ L : ℝ≥0) (f : ℝ → ℝ),
          0 < (γ : ℝ) ∧
          HolderWith L γ f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ Θ =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) :=
  ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity_of_one_lt hr0 hr1 hμ hcs hθ
    (hμ.one_lt.trans_le hMs')

/-- **Sharp quantitative Hölder exponent range and density uniqueness**: under
`Dynamics.HasSymbolicLocalDimGt r K s' μ` and `Dynamics.HasFourierPowerDecay C M θLaw` with
$1 < M$, almost surely there exists a unique continuous nonnegative density $f : \mathbb{R} \to
\mathbb{R}$ of $\nu_{\underline{\Theta}}$, and this $f$ is compactly supported and $\beta$-Hölder
on $\mathbb{R}$ for every $\beta \in [0, \min(\min(s' - 1, M - 1) / 2, 1))$. -/
theorem ae_treePerturbMeasure_holderDensity_forall_lt
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {C M : ℝ} {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw)
    (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      randomProjMeasure r t μ Θ ≪ volume ∧
        ∃ f : ℝ → ℝ,
          Continuous f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ Θ =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) ∧
          (∀ β : ℝ≥0, (β : ℝ) < min ((min (s' - 1) (M - 1)) / 2) 1 →
            ∃ L : ℝ≥0, HolderWith L β f) ∧
          ∀ g : ℝ → ℝ, Continuous g → (∀ x : ℝ, 0 ≤ g x) →
            randomProjMeasure r t μ Θ =
              volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (g x)) → g = f := by
  have hθ_prob : IsProbabilityMeasure θLaw := hcs.isProbabilityMeasure
  obtain ⟨B, -, hsupp⟩ := hcs.exists_Icc_compl_eq_zero
  refine ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp ?_
  set B_max : ℝ := min ((min (s' - 1) (M - 1)) / 2) 1
  have hB_pos : 0 < B_max := lt_min (div_pos (lt_min (sub_pos.mpr hμ.one_lt) (sub_pos.mpr hM))
    (by norm_num)) zero_lt_one
  let β_seq : ℕ → ℝ≥0 := fun k ↦ ⟨B_max * ((k : ℝ) + 1) / ((k : ℝ) + 2), by positivity⟩
  have hseq_pos (k : ℕ) : 0 < (β_seq k : ℝ) := by
    change 0 < B_max * ((k : ℝ) + 1) / ((k : ℝ) + 2); positivity
  have hseq_lt (k : ℕ) : (β_seq k : ℝ) < B_max := by
    change B_max * ((k : ℝ) + 1) / ((k : ℝ) + 2) < B_max
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hae_all : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      ∀ k : ℕ, randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        ∃ f : ℝ → ℝ,
          Continuous f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ (coeBoundedPerturb Θ) =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) ∧
          ∀ δ : ℝ≥0, (δ : ℝ) ≤ (β_seq k : ℝ) → ∃ L : ℝ≥0, HolderWith L δ f :=
    ae_all_iff.mpr fun k ↦
      ae_boundedTreeMeasure_holderDensity_of_lt hr0 hr1 hμ hsupp hθ hM (hseq_pos k) (hseq_lt k)
  filter_upwards [hae_all] with Θ hΘ
  obtain ⟨hac, f₀, hf₀_cont, hf₀_cs, hf₀_nn, hf₀_wd, -⟩ := hΘ 0
  refine ⟨hac, f₀, hf₀_cont, hf₀_cs, hf₀_nn, hf₀_wd, ?_, fun g hg_cont hg_nn hg_wd ↦
    eq_of_continuous_nonneg_withDensity_eq hg_cont hf₀_cont hg_nn hf₀_nn (hg_wd.symm.trans hf₀_wd)⟩
  intro β hβ_lt
  obtain ⟨k, hk⟩ := exists_nat_gt (B_max / (B_max - (β : ℝ)))
  have hβ_le_k : (β : ℝ) ≤ (β_seq k : ℝ) := by
    change (β : ℝ) ≤ B_max * ((k : ℝ) + 1) / ((k : ℝ) + 2)
    rw [le_div_iff₀ (by positivity)]
    have hmul : B_max < (B_max - (β : ℝ)) * ((k : ℝ) + 2) := by
      have hk2 : B_max / (B_max - (β : ℝ)) < (k : ℝ) + 2 := hk.trans (by linarith)
      have hdiv := (div_lt_iff₀ (sub_pos.mpr hβ_lt)).mp hk2
      linarith
    nlinarith
  obtain ⟨-, f_k, hfk_cont, -, hfk_nn, hfk_wd, hfk_hold⟩ := hΘ k
  have hfk_eq : f_k = f₀ :=
    eq_of_continuous_nonneg_withDensity_eq hfk_cont hf₀_cont hfk_nn hf₀_nn
      (hfk_wd.symm.trans hf₀_wd)
  exact hfk_eq ▸ hfk_hold β hβ_le_k

end MainTheorem

/-! ### Section 2: Almost-Sure Open Intervals in the Random Attractor (`\label{cor}`) -/

section InteriorCorollary

/-- If $1 < \mathrm{similarityDim}(r)$ and `θLaw` is compactly supported satisfying
`Dynamics.HasFourierPowerDecay C M θLaw` with $1 < M$, then almost surely the random attractor
$\Lambda_{\underline{\Theta}}$ contains a nonempty open interval $(a, b)$. -/
theorem ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor_of_one_lt
    {ι : Type*} [Fintype ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hs : 1 < similarityDim r) {C M : ℝ} {θLaw : Measure ℝ}
    (hcs : HasCompactSupportLaw θLaw) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ randomAttractor r t Θ := by
  let mι : MeasurableSpace ι := ⊤
  have hdι : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let μ := bernoulliSymMeasure (fun i : ι ↦ (r i) ^ similarityDim r)
  obtain ⟨hμ_prob, hμ_dim⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1 hs
  have hθ_prob : IsProbabilityMeasure θLaw := hcs.isProbabilityMeasure
  obtain ⟨B, -, hsupp⟩ := hcs.exists_Icc_compl_eq_zero
  refine ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp ?_
  filter_upwards [ae_boundedTreeMeasure_absolutelyContinuous_and_holderDensity_of_one_lt
    (t := t) hr0 hr1 hμ_dim hsupp hθ hM] with Θ hΘ
  obtain ⟨-, γ, L, f, hγ, hHold, -, hf_nn, hf_wd⟩ := hΘ
  let νΘ := randomProjMeasure r t μ (coeBoundedPerturb Θ)
  have hν_prob : IsProbabilityMeasure νΘ :=
    isProbabilityMeasure_randomProjMeasure_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ)
  have hf_cont : Continuous f := hHold.continuous (NNReal.coe_pos.mp hγ)
  have hex_pos : ∃ x₀ : ℝ, 0 < f x₀ := by
    by_contra hall
    push Not at hall
    have hf0 : (fun x : ℝ ↦ ENNReal.ofReal (f x)) = 0 := by
      ext x; simp [ENNReal.ofReal_of_nonpos (hall x)]
    have h1 : νΘ Set.univ = 1 := measure_univ
    dsimp only [νΘ, μ] at h1
    rw [hf_wd, hf0, withDensity_zero, FunLike.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, hx₀⟩ := hex_pos
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀)) (f x₀ / 2) (by positivity)
  refine ⟨x₀ - δ, x₀ + δ, by linarith, fun z hz ↦ ?_⟩
  by_contra hz_not
  let U : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ) ∩ (randomAttractor r t (coeBoundedPerturb Θ))ᶜ
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter (isCompact_randomAttractor_of_bdd hr0 hr1
      (abs_coeBoundedPerturb_le Θ)).isClosed.isOpen_compl
  have hU_ne : U.Nonempty := ⟨z, hz, hz_not⟩
  have hvol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hν_zero : νΘ U = 0 := measure_mono_null Set.inter_subset_right
    (randomProjMeasure_compl_randomAttractor_eq_zero μ hr0 hr1 (abs_coeBoundedPerturb_le Θ))
  have hν_pos : 0 < νΘ U := by
    dsimp only [νΘ, μ]
    rw [hf_wd, withDensity_apply _ hU_open.measurableSet]
    have hle : ∫⁻ _ in U, ENNReal.ofReal (f x₀ / 2) ∂volume ≤
        ∫⁻ y in U, ENNReal.ofReal (f y) ∂volume := by
      refine setLIntegral_mono hf_cont.measurable.ennreal_ofReal fun y hy ↦ ?_
      have hd : dist y x₀ < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩
      have hlt := hδ hd
      rw [Real.dist_eq, abs_lt] at hlt
      exact ENNReal.ofReal_le_ofReal (by linarith [hlt.1])
    rw [setLIntegral_const] at hle
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hvol_pos.ne').trans_le hle
  exact hν_pos.ne' hν_zero

/-- If $1 < \mathrm{similarityDim}(r)$ and `θLaw` is compactly supported satisfying
`Dynamics.HasFourierPowerDecay C M θLaw` with $\mathrm{similarityDim}(r) \le M$, then almost surely
$\Lambda_{\underline{\Theta}}$ contains a nonempty open interval. -/
theorem ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor
    {ι : Type*} [Fintype ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hs : 1 < similarityDim r) {C M : ℝ} {θLaw : Measure ℝ}
    (hcs : HasCompactSupportLaw θLaw) (hθ : HasFourierPowerDecay C M θLaw)
    (hMs : similarityDim r ≤ M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ randomAttractor r t Θ :=
  ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor_of_one_lt hr0 hr1 hs hcs hθ
    (hs.trans_le hMs)

/-- Under $1 < \mathrm{similarityDim}(r) \le M$, the interior of $\Lambda_{\underline{\Theta}}$ is
almost surely nonempty. -/
theorem ae_treePerturbMeasure_interior_randomAttractor_nonempty
    {ι : Type*} [Fintype ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hs : 1 < similarityDim r) {C M : ℝ} {θLaw : Measure ℝ}
    (hcs : HasCompactSupportLaw θLaw) (hθ : HasFourierPowerDecay C M θLaw)
    (hMs : similarityDim r ≤ M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw, (interior (randomAttractor r t Θ)).Nonempty := by
  filter_upwards [ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor (t := t) hr0 hr1 hs hcs
    hθ hMs] with Θ hΘ
  obtain ⟨a, b, hab, hsub⟩ := hΘ
  exact (Set.nonempty_Ioo.mpr hab).mono (isOpen_Ioo.subset_interior_iff.mpr hsub)

end InteriorCorollary

/-! ### Section 3: Deterministic Sharpness and Joint Witness (`§1, ll. 242–246`) -/

section SharpnessAndWitnesses

private lemma abs_randomCodingMap_seqAppendWord_sub_le {ι : Type*} [Fintype ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {B : ℝ} {Θ : Word ι → ℝ} (hΘ : ∀ w, |Θ w| ≤ B) (w : Word ι) (ω₁ ω₂ : ℕ → ι) :
    |randomCodingMap r t Θ (seqAppendWord w ω₁) - randomCodingMap r t Θ (seqAppendWord w ω₂)| ≤
      2 * randomSupportRadius r t B * wordProd r w := by
  induction w generalizing Θ with
  | nil =>
    rw [seqAppendWord_nil, seqAppendWord_nil, wordProd_nil, mul_one]
    have h1 := abs_randomCodingMap_le_randomSupportRadius (t := t) hr0 hr1 hΘ ω₁
    have h2 := abs_randomCodingMap_le_randomSupportRadius (t := t) hr0 hr1 hΘ ω₂
    exact (abs_sub _ _).trans (by linarith)
  | cons a u ih =>
    rw [seqAppendWord_cons, seqAppendWord_cons,
      randomCodingMap_seqPrepend hr0 hr1 hΘ a (seqAppendWord u ω₁),
      randomCodingMap_seqPrepend hr0 hr1 hΘ a (seqAppendWord u ω₂), wordProd_cons]
    have hsub : r a * randomCodingMap r t (fun v ↦ Θ (a :: v)) (seqAppendWord u ω₁) + t a + Θ [] -
        (r a * randomCodingMap r t (fun v ↦ Θ (a :: v)) (seqAppendWord u ω₂) + t a + Θ []) =
        r a * (randomCodingMap r t (fun v ↦ Θ (a :: v)) (seqAppendWord u ω₁) -
          randomCodingMap r t (fun v ↦ Θ (a :: v)) (seqAppendWord u ω₂)) := by ring
    rw [hsub, abs_mul, abs_of_pos (hr0 a)]
    have hle := ih (fun v ↦ hΘ (a :: v))
    nlinarith [hr0 a]

private lemma getElem_seqRestrict {ι : Type*} (n : ℕ) (ω : ℕ → ι) (k : ℕ)
    (hk : k < (seqRestrict ω n).length) : (seqRestrict ω n)[k] = ω k := by
  induction n generalizing ω k with
  | zero => simp at hk
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [seqRestrict_succ, List.getElem_cons_succ]
      exact ih (seqShift ω) m (Nat.lt_of_succ_lt_succ hk)

private lemma seqRestrict_eq_of_mem_wordCylinder {ι : Type*} {w : Word ι} {ω : ℕ → ι}
    (hω : ω ∈ PiNat.wordCylinder w) : seqRestrict ω w.length = w := by
  refine List.ext_getElem (length_seqRestrict ω w.length) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_seqRestrict w.length ω k hk₁]
  exact PiNat.mem_wordCylinder_iff.mp hω k hk₂

private lemma abs_randomCodingMap_sub_le_of_mem_wordCylinder {ι : Type*} [Fintype ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {B : ℝ} {Θ : Word ι → ℝ} (hΘ : ∀ w, |Θ w| ≤ B) {w : Word ι} {ω₁ ω₂ : ℕ → ι}
    (hω₁ : ω₁ ∈ PiNat.wordCylinder w) (hω₂ : ω₂ ∈ PiNat.wordCylinder w) :
    |randomCodingMap r t Θ ω₁ - randomCodingMap r t Θ ω₂| ≤
      2 * randomSupportRadius r t B * wordProd r w := by
  have heq₁ : ω₁ = seqAppendWord w (seqShift^[w.length] ω₁) := by
    have h := (seqAppendWord_seqRestrict_seqShift ω₁ w.length).symm
    rwa [seqRestrict_eq_of_mem_wordCylinder hω₁] at h
  have heq₂ : ω₂ = seqAppendWord w (seqShift^[w.length] ω₂) := by
    have h := (seqAppendWord_seqRestrict_seqShift ω₂ w.length).symm
    rwa [seqRestrict_eq_of_mem_wordCylinder hω₂] at h
  rw [heq₁, heq₂]
  exact abs_randomCodingMap_seqAppendWord_sub_le hr0 hr1 hΘ w _ _

private lemma mem_wordCylinder_seqRestrict_self {ι : Type*} (ω : ℕ → ι) (n : ℕ) :
    ω ∈ PiNat.wordCylinder (seqRestrict ω n) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      exact PiNat.mem_wordCylinder_iff.mp (ih (seqShift ω)) k (Nat.lt_of_succ_lt_succ hi)

/-- **Deterministic subcritical-dimension sharpness**: if $\mathrm{similarityDim}(r) < 1$, then for
*every* uniformly bounded perturbation tree $\underline{\Theta}$, the random attractor
$\Lambda_{\underline{\Theta}}$ has Lebesgue measure zero and empty interior. -/
theorem volume_randomAttractor_eq_zero_of_similarityDim_lt_one
    {ι : Type*} [Fintype ι] [Nonempty ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hs : similarityDim r < 1)
    {B : ℝ} {Θ : Word ι → ℝ} (hΘ : ∀ w, |Θ w| ≤ B) :
    volume (randomAttractor r t Θ) = 0 ∧ interior (randomAttractor r t Θ) = ∅ := by
  set R : ℝ := randomSupportRadius r t B
  have hR_nn : 0 ≤ R := randomSupportRadius_nonneg t B hr1
  set q : ℝ := ∑ i : ι, r i
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun i _ ↦ (hr0 i).le
  have hq_lt : q < 1 := by
    calc ∑ i : ι, r i
        < ∑ i : ι, (r i) ^ similarityDim r := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          simpa using Real.rpow_lt_rpow_of_exponent_gt (hr0 i) (hr1 i) hs
      _ = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  let ω₀ : ℕ → ι := fun _ ↦ Classical.arbitrary ι
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * R * q ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul (4 * R))
  have hvol_le (n : ℕ) : volume (randomAttractor r t Θ) ≤ ENNReal.ofReal (4 * R * q ^ n) := by
    have hcov : randomAttractor r t Θ ⊆
        ⋃ w ∈ wordsOfLengthFinset ι n,
          Metric.closedBall (randomCodingMap r t Θ (seqAppendWord w ω₀))
            (2 * R * wordProd r w) := by
      rintro _ ⟨ω, rfl⟩
      let w := seqRestrict ω n
      refine Set.mem_biUnion (mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω n)) ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      have heq_ω : randomCodingMap r t Θ ω =
          randomCodingMap r t Θ (seqAppendWord w (seqShift^[n] ω)) :=
        congrArg (randomCodingMap r t Θ) (seqAppendWord_seqRestrict_seqShift ω n).symm
      rw [heq_ω]
      exact abs_randomCodingMap_seqAppendWord_sub_le (t := t) hr0 hr1 hΘ w (seqShift^[n] ω) ω₀
    calc volume (randomAttractor r t Θ)
        ≤ ∑ w ∈ wordsOfLengthFinset ι n,
            volume (Metric.closedBall (randomCodingMap r t Θ (seqAppendWord w ω₀))
              (2 * R * wordProd r w)) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ = ∑ w ∈ wordsOfLengthFinset ι n, ENNReal.ofReal (4 * R * wordProd r w) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Real.volume_closedBall]
          congr 1; ring
      _ = ENNReal.ofReal (∑ w ∈ wordsOfLengthFinset ι n, 4 * R * wordProd r w) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦
            mul_nonneg (by positivity) (wordProd_pos hr0 w).le]
      _ = ENNReal.ofReal (4 * R * q ^ n) := by
          rw [← Finset.mul_sum, sum_wordsOfLengthFinset_wordProd]
  have hvol0 : volume (randomAttractor r t Θ) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hvol_le)
  refine ⟨hvol0, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hpos : 0 < volume (interior (randomAttractor r t Θ)) :=
    isOpen_interior.measure_pos volume ⟨x, hx⟩
  exact hpos.ne' (measure_mono_null interior_subset hvol0)

/-- **Deterministic symbolic local-dimension sharpness**: if there exist $\omega \in \Omega$ and
$s' < 1$ such that $r_{\omega^n}^{s'} < \mu([\omega^n])$ for infinitely many $n$, then for *every*
uniformly bounded perturbation tree $\underline{\Theta}$, $\nu_{\underline{\Theta}}$ admits no
bounded Lebesgue density on $\mathbb{R}$. -/
theorem not_exists_bdd_density_randomProjMeasure_of_frequently_gt
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s' : ℝ} (hs' : s' < 1)
    {B : ℝ} {Θ : Word ι → ℝ} (hΘ : ∀ w, |Θ w| ≤ B)
    {μ : Measure (ℕ → ι)} {ω : ℕ → ι}
    (hfreq : ∃ᶠ n in atTop,
      ENNReal.ofReal ((wordProd r (seqRestrict ω n)) ^ s') <
        μ (PiNat.wordCylinder (seqRestrict ω n))) :
    ¬ ∃ (M_f : ℝ) (f : ℝ → ℝ), (∀ x : ℝ, f x ≤ M_f) ∧
      randomProjMeasure r t μ Θ = volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x)) := by
  cases nonempty_fintype ι
  rintro ⟨M_f, f, hf_le, hν⟩
  have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨ω 0, Finset.mem_univ _⟩
  let ρ : ℝ := Finset.univ.sup' hne_univ r
  have hρ_pos : 0 < ρ := (hr0 (ω 0)).trans_le (Finset.le_sup' r (Finset.mem_univ (ω 0)))
  have hρ_lt : ρ < 1 := (Finset.sup'_lt_iff hne_univ).mpr fun i _ ↦ hr1 i
  set R : ℝ := randomSupportRadius r t B
  have hR_nn : 0 ≤ R := randomSupportRadius_nonneg t B hr1
  set C_rad : ℝ := 2 * R + 1
  set M_pos : ℝ := max M_f 0
  have hwp_le : ∀ (n : ℕ) (ω' : ℕ → ι), wordProd r (seqRestrict ω' n) ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro ω'
      rw [seqRestrict_succ, wordProd_cons, pow_succ']
      exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ (ω' 0))) (ih (seqShift ω'))
        (wordProd_pos hr0 _).le hρ_pos.le
  have hq_gt : 1 < (ρ ^ (1 - s'))⁻¹ :=
    (one_lt_inv₀ (Real.rpow_pos_of_pos hρ_pos _)).mpr
      (Real.rpow_lt_one hρ_pos.le hρ_lt (by linarith))
  have htend_top : Tendsto (fun n : ℕ ↦ ((ρ ^ (1 - s'))⁻¹) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq_gt
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * C_rad * M_pos * wordProd r (seqRestrict ω n) ≤
        (wordProd r (seqRestrict ω n)) ^ s' := by
    filter_upwards [htend_top.eventually_ge_atTop (2 * C_rad * M_pos)] with n hn
    let lam_n := wordProd r (seqRestrict ω n)
    have hlam_pos : 0 < lam_n := wordProd_pos hr0 _
    have hpow_le : lam_n ^ (1 - s') ≤ (ρ ^ (1 - s')) ^ n := by
      calc lam_n ^ (1 - s')
          ≤ (ρ ^ n) ^ (1 - s') := Real.rpow_le_rpow hlam_pos.le (hwp_le n ω) (by linarith)
        _ = (ρ ^ (1 - s')) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le,
              ← Real.rpow_mul hρ_pos.le, mul_comm]
    have hinv_ge : ((ρ ^ (1 - s'))⁻¹) ^ n ≤ (lam_n ^ (1 - s'))⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlam_pos _) hpow_le
    have hle_inv : 2 * C_rad * M_pos ≤ (lam_n ^ (1 - s'))⁻¹ := hn.trans hinv_ge
    calc 2 * C_rad * M_pos * lam_n
        ≤ (lam_n ^ (1 - s'))⁻¹ * lam_n := mul_le_mul_of_nonneg_right hle_inv hlam_pos.le
      _ = lam_n ^ (-(1 - s')) * lam_n ^ (1 : ℝ) := by
          rw [← Real.rpow_neg hlam_pos.le, Real.rpow_one]
      _ = lam_n ^ s' := by
          rw [← Real.rpow_add hlam_pos]
          congr 1; ring
  obtain ⟨n, hgt_n, hle_n⟩ := (hfreq.and_eventually hev).exists
  let w_n := seqRestrict ω n
  let lam_n := wordProd r w_n
  let J_n := Metric.closedBall (randomCodingMap r t Θ ω) (C_rad * lam_n)
  have hsub_cyl : PiNat.wordCylinder w_n ⊆ randomCodingMap r t Θ ⁻¹' J_n := by
    intro ω' hω'
    rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
    have hb := abs_randomCodingMap_sub_le_of_mem_wordCylinder (t := t) hr0 hr1 hΘ hω'
      (mem_wordCylinder_seqRestrict_self ω n)
    have hlam_pos : 0 < lam_n := wordProd_pos hr0 w_n
    dsimp only [C_rad]
    nlinarith
  have hmeas_rc := measurable_randomCodingMap_of_bdd (t := t) hr0 hr1 hΘ
  have hμ_le_ν : μ (PiNat.wordCylinder w_n) ≤ randomProjMeasure r t μ Θ J_n := by
    rw [randomProjMeasure_def, Measure.map_apply hmeas_rc Metric.isClosed_closedBall.measurableSet]
    exact measure_mono hsub_cyl
  have hν_le : randomProjMeasure r t μ Θ J_n ≤ ENNReal.ofReal (2 * C_rad * M_pos * lam_n) := by
    rw [hν, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
    have h1 : ∫⁻ x in J_n, ENNReal.ofReal (f x) ∂volume ≤
        ∫⁻ _ in J_n, ENNReal.ofReal M_pos ∂volume :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ((hf_le x).trans (le_max_left M_f 0))
    have hlam_nn : 0 ≤ lam_n := (wordProd_pos hr0 w_n).le
    have hC_nn : 0 ≤ C_rad := by dsimp [C_rad]; positivity
    have hM_nn : 0 ≤ M_pos := le_max_right M_f 0
    refine h1.trans_eq ?_
    rw [setLIntegral_const, Real.volume_closedBall, ← ENNReal.ofReal_mul hM_nn]
    congr 1; ring
  exact lt_irrefl _ (hgt_n.trans_le (hμ_le_ν.trans (hν_le.trans (ENNReal.ofReal_le_ofReal hle_n))))

/-- **Joint active non-vacuity witness on the 3-branch homogeneous IFS**: for `Fin 3` with
$r_i = 1 / 2$, arbitrary translations $t : \mathrm{Fin}\,3 \to \mathbb{R}$, natural Bernoulli
measure $\mu$, and 2-fold uniform B-spline perturbation `Dynamics.uniformSumLaw 2` ($M = 2 \ge
\log 3 / \log 2 = \mathrm{similarityDim}(r) > 1$), almost surely $\nu_{\underline{\Theta}}$ admits a
nonnegative compactly supported globally Hölder continuous density on $\mathbb{R}$ *and*
$\Lambda_{\underline{\Theta}}$ contains a nonempty open interval. -/
theorem ae_treePerturbMeasure_threeBranch_holderDensity_and_interior (t : Fin 3 → ℝ) :
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let μ := bernoulliSymMeasure (fun i : Fin 3 ↦ (r i) ^ similarityDim r)
    ∀ᵐ Θ ∂treePerturbMeasure (Fin 3) (uniformSumLaw 2),
      (randomProjMeasure r t μ Θ ≪ volume ∧
        ∃ (γ L : ℝ≥0) (f : ℝ → ℝ),
          0 < (γ : ℝ) ∧
          HolderWith L γ f ∧
          HasCompactSupport f ∧
          (∀ x : ℝ, 0 ≤ f x) ∧
          randomProjMeasure r t μ Θ =
            volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x))) ∧
      ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ randomAttractor r t Θ := by
  intro r μ
  have hr0 : ∀ i : Fin 3, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 3, r i < 1 := fun _ ↦ by norm_num [r]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsim_eq : similarityDim r = Real.log 3 / Real.log 2 := by
    rw [similarityDim_const (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      Fintype.card_fin, Nat.cast_ofNat, one_div, Real.log_inv, neg_neg]
  have hs_gt : 1 < similarityDim r := by
    rw [hsim_eq, one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hs_le : similarityDim r ≤ (2 : ℝ) := by
    rw [hsim_eq, div_le_iff₀ hlog2]
    have hlt : Real.log 3 < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at hlt
    exact hlt.le
  obtain ⟨-, hμ_dim⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1 hs_gt
  have hcs := hasCompactSupportLaw_uniformSumLaw 2
  have hθ : HasFourierPowerDecay ((2 : ℝ) ^ 2) (2 : ℝ) (uniformSumLaw 2) := by
    simpa using hasFourierPowerDecay_uniformSumLaw (by decide : 1 ≤ 2)
  filter_upwards [
    ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity hr0 hr1 hμ_dim hcs hθ hs_le,
    ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor hr0 hr1 hs_gt hcs hθ hs_le]
    with Θ h1 h2
  exact ⟨h1, h2⟩

end SharpnessAndWitnesses

end Papers.arxiv_2412_06008
