module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottmar Cronie, "New density/likelihood
   representations for Gibbs models based on generating functionals of point processes",
   arXiv:2406.07075, https://arxiv.org/abs/2406.07075. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure

import Mathlib.MeasureTheory.Function.Floor
import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Simplicity

/-!
# Polish Configuration-Space Measurability and Boundedly Finite Poisson Laws

Polish-space (`[MetricSpace S] [PolishSpace S] [BorelSpace S]`) and separable metric
(`[MetricSpace S] [SecondCountableTopology S] [BorelSpace S]`) extensions of the `PointConfig S`
measurability, `ofMeasure` Giry-retraction, and Slivnyak–Mecke identities for boundedly finite
measures (`∀ Λ, IsBounded Λ → ν Λ < ⊤`), matching the general Polish-space setting of
`arXiv:2406.07075v1` §2.

## Main declarations

- `Papers.arxiv_2406_07075.sigmaFinite_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.isBounded_lt_top_of_isLocallyFinite`,
  `Papers.arxiv_2406_07075.countablySeparated_pointConfig_of_secondCountable`.
- `Papers.arxiv_2406_07075.measurableSet_mem_pts_of_secondCountable`,
  `Papers.arxiv_2406_07075.measurable_erasePt_pair_of_secondCountable`,
  `Papers.arxiv_2406_07075.measurable_insertPt_pair_of_secondCountable`,
  `Papers.arxiv_2406_07075.measurable_eraseSet_range_of_secondCountable`.
- `Papers.arxiv_2406_07075.isLocallyFiniteSet_positiveSingletons_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.toMeasure_ofMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.measurableSet_isSimpleBoundedFiniteIntegerValued`,
  `Papers.arxiv_2406_07075.measurable_ofMeasure_of_polish`,
  `Papers.arxiv_2406_07075.ae_isSimpleBoundedFiniteIntegerValued_poissonLaw`.
- `isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.isProbabilityMeasure_windowPoissonConfigMeasure_of_isBounded_lt_top`,
  `windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.windowPoissonConfigMeasure_window_eq_self_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.ae_window_eq_self_windowPoissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.poissonConfigMeasure_inter_eq_empty_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.lintegral_tsum_distinctTuples_poissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.measurable_tprod_subset`.
-/

public section

noncomputable section

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07075

section Helpers

/-- Any boundedly finite measure on a metric space is `σ`-finite. -/
theorem sigmaFinite_of_isBounded_lt_top {S : Type*} [MetricSpace S] [MeasurableSpace S]
    {μ : Measure S} (hμ_bdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤) : SigmaFinite μ := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    refine ⟨⟨⟨fun k ↦ Metric.closedBall x₀ k, fun _ ↦ trivial,
      fun k ↦ hμ_bdd _ Metric.isBounded_closedBall, ?_⟩⟩⟩
    ext x; simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    exact exists_nat_ge (dist x x₀)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : μ = 0 := Subsingleton.elim μ 0
    subst this; infer_instance

/-- In a proper metric space, every locally finite measure is finite on bounded sets. -/
theorem isBounded_lt_top_of_isLocallyFinite {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] (μ : Measure S) [IsLocallyFiniteMeasure μ] :
    ∀ Λ, IsBounded Λ → μ Λ < ⊤ := fun Λ hΛb ↦ by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact (measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty Λ, measure_empty]
    exact ENNReal.zero_lt_top

private lemma isLocallyFiniteMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [MeasurableSpace S] {μ : Measure S} (hμ_bdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    hμ_bdd _ Metric.isBounded_ball⟩⟩

private lemma sigmaFinite_of_isLocallyFinite_secondCountable {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] {μ : Measure S} [IsLocallyFiniteMeasure μ] :
    SigmaFinite μ := by
  by_cases hne : Nonempty S
  · let B := countableBasis S
    have hB_basis : IsTopologicalBasis B := isBasis_countableBasis S
    let C : Set (Set S) := {U ∈ B | μ U < ⊤}
    have hC_cnt : C.Countable := (countable_countableBasis S).mono (fun _ h ↦ h.1)
    have hC_cov : ⋃ U ∈ C, U = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨V, hVx, hVopen, hVlt⟩ := μ.exists_isOpen_measure_lt_top x
      obtain ⟨U, hUB, hxU, hUV⟩ := hB_basis.mem_nhds_iff.mp (hVopen.mem_nhds hVx)
      exact ⟨U, ⟨hUB, (measure_mono hUV).trans_lt hVlt⟩, hxU⟩
    have hC_ne : C.Nonempty := by
      obtain ⟨x⟩ := hne
      have hx : x ∈ ⋃ U ∈ C, U := hC_cov ▸ mem_univ x
      rcases mem_iUnion₂.mp hx with ⟨U, hUC, _⟩
      exact ⟨U, hUC⟩
    have : Countable C := hC_cnt.to_subtype
    have : Nonempty C := ⟨⟨hC_ne.some, hC_ne.some_mem⟩⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat C
    refine ⟨⟨⟨fun k ↦ (f k).1, fun _ ↦ trivial, fun k ↦ (f k).2.2, ?_⟩⟩⟩
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃ U ∈ C, U := hC_cov ▸ mem_univ x
    rcases mem_iUnion₂.mp hx with ⟨U, hUC, hxU⟩
    obtain ⟨k, hk⟩ := hf ⟨U, hUC⟩
    exact ⟨k, hk ▸ hxU⟩
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : μ = 0 := Subsingleton.elim μ 0
    subst this; infer_instance

private lemma isClosed_pts_local {S : Type*} [MetricSpace S] (ω : PointConfig S) :
    IsClosed ω.pts := by
  rw [← isSeqClosed_iff_isClosed]; intro u y hu hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  have hsub : range u ⊆ (u '' ↑(Finset.range N)) ∪ Metric.ball y 1 := fun _ ⟨n, hn⟩ ↦
    hn ▸ if h : n < N then Or.inl ⟨n, Finset.mem_range.mpr h, rfl⟩ else Or.inr (hN n (not_lt.mp h))
  exact ((ω.finite_inter ((((Finset.finite_toSet _).image u).isBounded.union
    Metric.isBounded_ball).subset hsub)).isClosed.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ ⟨hu n, n, rfl⟩)).1

/-- On any separable metric Borel space, `PointConfig S` is countably separated. -/
theorem countablySeparated_pointConfig_of_secondCountable (S : Type*) [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] :
    MeasurableSpace.CountablySeparated (PointConfig S) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; let U := countableBasis S
    have : Countable U := (countable_countableBasis S).to_subtype
    let C : Set (Set S) := range fun p : U × ℕ ↦ p.1.1 ∩ Metric.closedBall x₀ p.2
    refine ⟨⟨(fun V : Set S ↦ {ω : PointConfig S | (ω.pts ∩ V).Nonempty}) '' C,
      (countable_range _).image _, ?_, fun ω₁ _ ω₂ _ hsep ↦ ?_⟩⟩
    · rintro _ ⟨_, ⟨⟨⟨O, hO⟩, k⟩, rfl⟩, rfl⟩; dsimp only
      have hVb : IsBounded (O ∩ Metric.closedBall x₀ k) :=
        Metric.isBounded_closedBall.subset inter_subset_right
      convert measurable_ncard_inter_of_isBounded hVb ((isOpen_of_mem_countableBasis
        hO).measurableSet.inter measurableSet_closedBall)
        (Set.to_countable (Ici 1)).measurableSet using 1
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, Nat.one_le_iff_ne_zero]
      exact ⟨fun h h0 ↦ h.ne_empty ((ncard_eq_zero (ω.finite_inter hVb)).mp h0),
        fun h0 ↦ nonempty_iff_ne_empty.mpr fun he ↦ h0 (by simp [he])⟩
    · have hsub (η₁ η₂ : PointConfig S) (hη : ∀ s ∈ (fun V ↦ {ω : PointConfig S |
          (ω.pts ∩ V).Nonempty}) '' C, η₁ ∈ s → η₂ ∈ s) : η₁.pts ⊆ η₂.pts := fun x hx₁ ↦ by
        by_contra hx₂; obtain ⟨k, hk⟩ := exists_nat_ge (dist x x₀)
        obtain ⟨O, hOU, hxO, hOsub⟩ :=
          (isBasis_countableBasis S).mem_nhds_iff.mp
            ((isClosed_pts_local η₂).isOpen_compl.mem_nhds hx₂)
        rcases hη _ ⟨O ∩ Metric.closedBall x₀ k, ⟨(⟨O, hOU⟩, k), rfl⟩, rfl⟩
            ⟨x, hx₁, hxO, Metric.mem_closedBall.mpr hk⟩ with ⟨z, hz₂, hzO, _⟩
        exact hOsub hzO hz₂
      exact PointConfig.ext (Subset.antisymm
        (hsub ω₁ ω₂ fun s hs ↦ (hsep s hs).mp) (hsub ω₂ ω₁ fun s hs ↦ (hsep s hs).mpr))
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : Subsingleton (PointConfig S) := ⟨fun _ _ ↦ by ext x; exact IsEmpty.elim ‹_› x⟩
    infer_instance

private lemma measurable_snoc_pair_local {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {m : ℕ} {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
  · convert hv using 1; ext a; simp

private lemma measurable_init_fst_local {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    (m : ℕ) : Measurable fun p : (Fin (m + 1) → S) × α ↦ Fin.init p.1 :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst

private lemma pi_zero_eq_dirac_local {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 := by
  simpa [MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm.measurable,
    Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm ()) Fin.elim0]
    using congrArg (fun M ↦ M.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ μ)).map_eq

private lemma lintegral_pi_fin_snoc_local {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y : X, ∫⁻ x : Fin m → X, h (Fin.snoc x y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma tsum_pts_eq_tsum_disjointed_local {S : Type*} [MetricSpace S] (x₀ : S)
    (f : S → ℝ≥0∞) (ω : PointConfig S) :
    (∑' y : ω.pts, f y.1) = ∑' k : ℕ,
      ∑' y : ↑(ω.pts ∩ disjointed (fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)) k), f y.1 := by
  let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ (k : ℝ)
  change _ = ∑' k : ℕ, ∑' y : ↑(ω.pts ∩ disjointed B k), f y.1
  rw [tsum_subtype ω.pts f]; simp_rw [tsum_subtype (ω.pts ∩ disjointed B _) f]; rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ disjointed B k := mem_iUnion.mp <| by
    rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
  rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem
    (fun (h : y ∈ ω.pts ∩ disjointed B n) ↦ (disjoint_disjointed B hn).le_bot ⟨h.2, hyk⟩) _]
  by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]

private lemma measurable_tsum_pts_prod_local (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    simp_rw [fun p : X × PointConfig S ↦
      tsum_pts_eq_tsum_disjointed_local x₀ (fun y ↦ g (p.1, y)) p.2]
    exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma tsum_distinctTuples_zero_local {S : Type*} (A : Set S)
    (f : distinctTuples 0 A → ℝ≥0∞) :
    (∑' u : distinctTuples 0 A, f u) = f ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ :=
  tsum_eq_single _ fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

private lemma antitone_countablePartitionSet_local {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (x : X) :
    Antitone fun m ↦ MeasurableSpace.countablePartitionSet m x := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  classical
  change memPartitionSet _ (m + 1) x ⊆ memPartitionSet _ m x
  rw [memPartitionSet_succ]
  split_ifs
  · exact inter_subset_left
  · exact sdiff_subset

private lemma iInter_countablePartitionSet_local {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X] (x : X) :
    (⋂ m, MeasurableSpace.countablePartitionSet m x) = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (subset_iInter fun m ↦ singleton_subset_iff.mpr (MeasurableSpace.mem_countablePartitionSet m x))
  rw [mem_singleton_iff]
  apply (MeasurableSpace.injective_mapNatBool X ?_).symm
  funext m
  have hym : y ∈ MeasurableSpace.countablePartitionSet (m + 1) x := mem_iInter.mp hy (m + 1)
  classical
  change y ∈ memPartitionSet (MeasurableSpace.natGeneratingSequence X) (m + 1) x at hym
  rw [memPartitionSet_succ] at hym
  by_cases hx : x ∈ MeasurableSpace.natGeneratingSequence X m <;>
    simp_all [MeasurableSpace.mapNatBool]

end Helpers

/-! ### Separable metric measurability of `PointConfig` operations -/

section SecondCountableMeasurability

/-- On a separable metric Borel space, the incidence set `{(x, ω) | x ∈ ω.pts}` is jointly
measurable. -/
theorem measurableSet_mem_pts_of_secondCountable {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] :
    MeasurableSet {p : S × PointConfig S | p.1 ∈ p.2.pts} := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have hg : Measurable fun p : S × S ↦
        ({q : S × S | q.1 = q.2}).indicator (1 : S × S → ℝ≥0∞) p :=
      measurable_one.indicator (measurableSet_eq_fun measurable_fst measurable_snd)
    convert MeasurableSet.iUnion fun k : ℕ ↦ measurableSet_eq_fun
      (measurable_tsum_window_prod (X := S) (D := Metric.closedBall x₀ k)
        Metric.isBounded_closedBall measurableSet_closedBall hg)
      (measurable_const (a := (1 : ℝ≥0∞))) using 1
    ext ⟨x, ω⟩; simp only [mem_ofPred_eq, mem_iUnion]; refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hxk⟩ := exists_nat_ge (dist x x₀); refine ⟨k, ?_⟩
      rw [tsum_eq_single ⟨x, hx, Metric.mem_closedBall.mpr hxk⟩
        (fun y hy ↦ indicator_of_notMem (fun h : x = y.1 ↦ hy (Subtype.ext h.symm)) _)]; simp
    · by_contra hx; exact one_ne_zero (hk.symm.trans (tsum_eq_zero_iff.mpr fun y ↦
        indicator_of_notMem (fun h : x = y.1 ↦ hx (h ▸ y.2.1)) _))
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty {p : S × PointConfig S | p.1 ∈ p.2.pts}]; exact MeasurableSet.empty

/-- Single-point deletion `(x, ω) ↦ ω.erasePt x` is jointly measurable on a separable metric Borel
space. -/
theorem measurable_erasePt_pair_of_secondCountable {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : S × PointConfig S ↦ p.2.erasePt p.1 := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  convert ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_snd).sub
    (((measurable_const (a := (1 : ℕ))).indicator measurableSet_mem_pts_of_secondCountable).mul
      (((measurable_const (a := (1 : ℕ))).indicator hΛm).comp measurable_fst)) using 1
  ext ⟨x, ω⟩; rw [show (ω.erasePt x).pts ∩ Λ = (ω.pts ∩ Λ) \ {x} by ext y; simp; tauto]
  by_cases hx : x ∈ ω.pts ∧ x ∈ Λ
  · have hmem : (x, ω) ∈ {q : S × PointConfig S | q.1 ∈ q.2.pts} := hx.1
    rw [Set.ncard_sdiff_singleton_of_mem hx]; simp [hmem, hx.2]
  · rw [sdiff_singleton_eq_self hx]; by_cases hxω : x ∈ ω.pts
    · simp [hxω, show x ∉ Λ from fun h ↦ hx ⟨hxω, h⟩]
    · simp [show (x, ω) ∉ {q : S × PointConfig S | q.1 ∈ q.2.pts} from hxω]

/-- Single-point insertion `(x, ω) ↦ ω.insertPt x` is jointly measurable on a separable metric
Borel space. -/
theorem measurable_insertPt_pair_of_secondCountable {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : S × PointConfig S ↦ p.2.insertPt p.1 := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  have heq : (fun p : S × PointConfig S ↦ ((p.2.insertPt p.1).pts ∩ Λ).ncard) =
      fun p ↦ ((p.2.erasePt p.1).pts ∩ Λ).ncard + Λ.indicator (1 : S → ℕ) p.1 := by
    ext ⟨x, ω⟩; classical
    by_cases hxΛ : x ∈ Λ
    · rw [show (ω.insertPt x).pts ∩ Λ = insert x ((ω.erasePt x).pts ∩ Λ) by
          ext y; simp; by_cases hyx : y = x <;> simp [hyx, hxΛ],
        ncard_insert_of_notMem (by simp) ((ω.erasePt x).finite_inter hΛb),
        indicator_of_mem hxΛ, Pi.one_apply]
    · rw [show (ω.insertPt x).pts ∩ Λ = (ω.erasePt x).pts ∩ Λ by
          ext y; simp; by_cases hyx : y = x <;> simp [hyx, hxΛ], indicator_of_notMem hxΛ, add_zero]
  rw [heq]; exact ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp
    measurable_erasePt_pair_of_secondCountable).add
    ((measurable_one.indicator hΛm).comp measurable_fst)

/-- Tuple deletion `(x, ω) ↦ ω.eraseSet (range x)` is jointly measurable on a separable metric
Borel space. -/
theorem measurable_eraseSet_range_of_secondCountable {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦ p.2.eraseSet (range p.1) := by
  induction m with
  | zero =>
    convert (measurable_snd : Measurable (Prod.snd : (Fin 0 → S) × PointConfig S → _)) using 1
    ext ⟨u, ω⟩ y; simp [range_eq_empty]
  | succ m ih =>
    convert measurable_erasePt_pair_of_secondCountable.comp
      (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk
        (ih.comp ((measurable_init_fst_local m).prodMk measurable_snd))) using 1
    ext ⟨u, ω⟩ y
    have hrange : range u = insert (u (Fin.last m)) (range (Fin.init u)) := by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact Fin.range_snoc _ _
    simp [hrange, sdiff_sdiff_left, union_comm]

private lemma measurable_tsum_distinctTuples_fin_of_secondCountable {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.1, p.2.eraseSet (range x.1)) := by
  induction m with
  | zero =>
    intro k F hF
    convert hF.comp (measurable_fst.prodMk
      ((measurable_const (a := Fin.elim0)).prodMk measurable_snd)) using 1
    ext ⟨a, ω⟩; rw [tsum_distinctTuples_zero_local ω.pts]; simp [range_eq_empty]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2.1 (q.1 (Fin.last k)), q.2.2)
    have hF' : Measurable F' := hF.comp
      ((Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        ((measurable_snoc_pair_local (measurable_fst.comp measurable_snd)
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair_local (u := fun q : ((Fin k → S) × PointConfig S) × S ↦ q.1.1)
        (v := Prod.snd) (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair_of_secondCountable.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.1 q.2,
            (q.1.2.erasePt q.2).eraseSet (range x.1))) =
        (fun r : (Fin (k + 1) → S) × PointConfig S ↦
          ∑' x : distinctTuples m r.2.pts, F' (r.1, x.1, r.2.eraseSet (range x.1))) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a := by ext i; simp [Fin.init]
      dsimp only [F', mapG, Function.comp_apply]; rw [h1, Fin.snoc_last]
    have hprod : Measurable fun p : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (p.1.2.erasePt p.2).pts,
          F (p.1.1, Fin.snoc (α := fun _ ↦ S) x.1 p.2,
            (p.1.2.erasePt p.2).eraseSet (range x.1)) :=
      hG_eq ▸ (ih hF').comp hmapG
    convert (measurable_tsum_pts_prod_local ((Fin k → S) × PointConfig S) hprod).comp
      (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z ζ ↦ F (a, z, ζ))

end SecondCountableMeasurability

/-! ### Polish `ofMeasure` retraction and boundedly finite Poisson laws -/

section PolishOfMeasureAndPoisson

/-- On any metric space, every boundedly finite integer-valued measure has locally finite
positive-singleton support. -/
theorem isLocallyFiniteSet_positiveSingletons_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure S}
    (hμ_bdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤) (hμ : μ.IsIntegerValued) :
    IsLocallyFiniteSet μ.positiveSingletons := by
  rw [isLocallyFiniteSet_iff]; intro Λ hΛb
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    let B := Metric.closedBall x₀ r
    have hB_lt : μ B < ∞ := hμ_bdd B Metric.isBounded_closedBall
    have hfin_B : (μ.positiveSingletons ∩ B).Finite := by
      by_contra hinf
      have hinf' : (μ.positiveSingletons ∩ B).Infinite := hinf
      obtain ⟨k, hk⟩ := exists_nat_gt (μ B).toReal
      obtain ⟨t, hts, hcard⟩ := hinf'.exists_subset_card_eq (k + 1)
      have hle : ((k + 1 : ℕ) : ℝ≥0∞) ≤ μ B := by
        calc ((k + 1 : ℕ) : ℝ≥0∞)
            = ∑ _ ∈ t, (1 : ℝ≥0∞) := by simp [hcard]
          _ ≤ ∑ x ∈ t, μ {x} := Finset.sum_le_sum fun x hx ↦
              hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ x).mp (hts hx).1)
          _ = μ (↑t : Set S) := by
              rw [← measure_biUnion_finset
                (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
                (fun x _ ↦ measurableSet_singleton x)]
              congr 1; ext y; simp
          _ ≤ μ B := measure_mono fun x hx ↦ (hts hx).2
      have htop : μ B ≠ ∞ := hB_lt.ne
      have hreal : (k + 1 : ℝ) ≤ (μ B).toReal := by
        have htr := ENNReal.toReal_mono htop hle
        rwa [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at htr
      linarith
    exact hfin_B.subset (inter_subset_inter_right _ hr)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    exact Set.toFinite _

/-- On a Polish metric Borel space, `(PointConfig.ofMeasure μ).toMeasure = μ` for every boundedly
finite, integer-valued, simple measure `μ`. -/
theorem toMeasure_ofMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} (hμ_bdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤)
    (hμ : μ.IsIntegerValued) (hsimple : ∀ x, μ {x} ≤ 1) :
    (PointConfig.ofMeasure μ).toMeasure = μ := by
  classical
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isBounded_lt_top hμ_bdd
  have hsf : SigmaFinite μ := sigmaFinite_of_isBounded_lt_top hμ_bdd
  have hlf_ps : IsLocallyFiniteSet μ.positiveSingletons :=
    isLocallyFiniteSet_positiveSingletons_of_isBounded_lt_top hμ_bdd hμ
  have hcond : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ (∀ x, μ {x} ≤ 1) ∧
      IsLocallyFiniteSet μ.positiveSingletons := ⟨hlf, hμ, hsimple, hlf_ps⟩
  have hpts : (PointConfig.ofMeasure μ).pts = μ.positiveSingletons := by
    rw [PointConfig.ofMeasure_def, dite_eq_left_of_eq_true (eq_true hcond)]
  rw [PointConfig.toMeasure_def]
  conv_rhs => rw [Measure.IsIntegerValued.eq_sum_smul_dirac hμ]
  have heq_sum : (Measure.sum fun x : (PointConfig.ofMeasure μ).pts ↦ Measure.dirac x.1) =
      Measure.sum fun x : μ.positiveSingletons ↦ Measure.dirac x.1 := by rw [hpts]
  rw [heq_sum]; congr 1; ext x : 1
  have h1 : 1 ≤ μ {x.1} := hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ x.1).mp x.2)
  have hmass : μ {x.1} = 1 := le_antisymm (hsimple x.1) h1
  rw [hmass, one_smul]

/-- On a Polish metric Borel space, the set of boundedly finite, integer-valued, simple measures is
measurable in the Giry `σ`-algebra on `Measure S`. -/
theorem measurableSet_isSimpleBoundedFiniteIntegerValued {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    MeasurableSet {μ : Measure S | (∀ Λ, IsBounded Λ → μ Λ < ⊤) ∧ μ.IsIntegerValued ∧
      ∀ x, μ {x} ≤ 1} := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    obtain ⟨C, hC_count, hC_pi, hC_univ, hC_gen⟩ :=
      MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := S)
    have hCm (A : Set S) (hA : A ∈ C) : MeasurableSet A :=
      hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
    let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ k
    have hBm (k : ℕ) : MeasurableSet (B k) := measurableSet_closedBall
    have hB_cov : ⋃ k, B k = univ := by
      ext x; simp only [mem_iUnion, B, Metric.mem_closedBall, mem_univ, iff_true]
      exact exists_nat_ge (dist x x₀)
    let E_bdd : Set (Measure S) := ⋂ k : ℕ, {μ | μ (B k) < ⊤}
    let E_int : Set (Measure S) :=
      ⋂ (k : ℕ) (A : C), {μ | μ (A.1 ∩ B k) ∈ range (Nat.cast : ℕ → ℝ≥0∞)}
    let E_simp : Set (Measure S) :=
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ D ∈ MeasurableSpace.countablePartition S m, {μ | μ (D ∩ B k) ≤ 1}
    have hE_bdd : MeasurableSet E_bdd := MeasurableSet.iInter fun k ↦
      measurableSet_lt (Measure.measurable_coe (hBm k)) measurable_const
    have hE_int : MeasurableSet E_int := by
      have : Countable C := hC_count.to_subtype
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun A ↦ ?_
      exact (Measure.measurable_coe ((hCm A.1 A.2).inter (hBm k)))
        (Set.countable_range (Nat.cast : ℕ → ℝ≥0∞)).measurableSet
    have hE_simp : MeasurableSet E_simp := by
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ ?_
      exact (MeasurableSpace.finite_countablePartition S m).measurableSet_biInter fun D hD ↦
        measurableSet_le (Measure.measurable_coe
          ((MeasurableSpace.measurableSet_countablePartition m hD).inter (hBm k))) measurable_const
    have heq : {μ : Measure S | (∀ Λ, IsBounded Λ → μ Λ < ⊤) ∧ μ.IsIntegerValued ∧
          ∀ x, μ {x} ≤ 1} = E_bdd ∩ (E_int ∩ E_simp) := by
      ext μ
      simp only [mem_ofPred_eq, mem_inter_iff, E_bdd, E_int, E_simp, mem_iInter, mem_iUnion,
        mem_range]
      constructor
      · rintro ⟨hbdd, hint, hsimp⟩
        have hsf : SigmaFinite μ := sigmaFinite_of_isBounded_lt_top hbdd
        refine ⟨fun k ↦ hbdd _ Metric.isBounded_closedBall, ⟨fun k ⟨A, hA⟩ ↦ ?_, fun k ↦ ?_⟩⟩
        · obtain ⟨n, hn⟩ := hint.exists_eq_natCast ((hCm A hA).inter (hBm k))
            ((measure_mono inter_subset_right).trans_lt (hbdd _ Metric.isBounded_closedBall))
          exact ⟨n, hn.symm⟩
        · have hF : (μ.positiveSingletons ∩ B k).Finite :=
            isLocallyFiniteSet_iff.mp
              (isLocallyFiniteSet_positiveSingletons_of_isBounded_lt_top hbdd hint)
              Metric.isBounded_closedBall
          have hsep : ∀ p : ↑(μ.positiveSingletons ∩ B k) × ↑(μ.positiveSingletons ∩ B k),
              ∃ m : ℕ, p.1.1 ≠ p.2.1 →
                p.2.1 ∉ MeasurableSpace.countablePartitionSet m p.1.1 := by
            intro ⟨u, v⟩
            by_cases huv : u.1 = v.1
            · exact ⟨0, fun hne' ↦ False.elim (hne' huv)⟩
            · have hnot : v.1 ∉ ⋂ m, MeasurableSpace.countablePartitionSet m u.1 := by
                rw [iInter_countablePartitionSet_local u.1, mem_singleton_iff]
                exact Ne.symm huv
              rw [mem_iInter, not_forall] at hnot
              obtain ⟨m, hm⟩ := hnot
              exact ⟨m, fun _ ↦ hm⟩
          choose m_fn hm_fn using hsep
          have : Fintype ↑(μ.positiveSingletons ∩ B k) := hF.fintype
          let M := Finset.univ.sup m_fn
          refine ⟨M, fun D hD ↦ ?_⟩
          have hμ_atom : μ (D ∩ B k) = μ ((D ∩ B k) ∩ μ.positiveSingletons) := by
            conv_lhs => rw [← Measure.IsIntegerValued.atomicPart_eq_self hint]
            rw [Measure.atomicPart_def, Measure.restrict_apply
              ((MeasurableSpace.measurableSet_countablePartition M hD).inter (hBm k))]
          rw [hμ_atom]
          by_cases hnon : ((D ∩ B k) ∩ μ.positiveSingletons).Nonempty
          · obtain ⟨z, ⟨hzD, hzB⟩, hz_pos⟩ := hnon
            have hsub : (D ∩ B k) ∩ μ.positiveSingletons ⊆ {z} := by
              rintro w ⟨⟨hwD, hwB⟩, hw_pos⟩
              rw [mem_singleton_iff]
              by_contra hwz
              let u : ↑(μ.positiveSingletons ∩ B k) := ⟨z, hz_pos, hzB⟩
              let v : ↑(μ.positiveSingletons ∩ B k) := ⟨w, hw_pos, hwB⟩
              have hle_M : m_fn (u, v) ≤ M := Finset.le_sup (Finset.mem_univ (u, v))
              have hnot_M : w ∉ MeasurableSpace.countablePartitionSet M z := fun hwM ↦
                hm_fn (u, v) (Ne.symm hwz) (antitone_countablePartitionSet_local z hle_M hwM)
              have hpart_eq : MeasurableSpace.countablePartitionSet M z = D :=
                MeasurableSpace.countablePartitionSet_of_mem hD hzD
              exact hnot_M (hpart_eq ▸ hwD)
            exact (measure_mono hsub).trans (hsimp z)
          · rw [not_nonempty_iff_eq_empty.mp hnon, measure_empty]
            exact zero_le_one
      · rintro ⟨hbdd_ball, hint_C, hsimp_P⟩
        have hbdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤ := fun Λ hΛb ↦ by
          obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
          obtain ⟨k, hk⟩ := exists_nat_ge r
          exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hk))).trans_lt
            (hbdd_ball k)
        have hint : μ.IsIntegerValued := by
          refine Measure.isIntegerValued_of_restrict hB_cov fun k ↦ ?_
          refine Measure.isIntegerValued_of_isPiSystem hC_gen hC_pi (fun A hA ↦ ?_) ?_
          · obtain ⟨n, hn⟩ := hint_C k ⟨A, hA⟩
            exact ⟨n, by rw [Measure.restrict_apply (hCm A hA), ← hn]⟩
          · obtain ⟨n, hn⟩ := hint_C k ⟨univ, hC_univ⟩
            refine ⟨n, ?_⟩
            rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
            simpa only [univ_inter] using hn.symm
        refine ⟨hbdd, hint, fun x ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_ge (dist x x₀)
        have hxB : x ∈ B k := Metric.mem_closedBall.mpr hk
        obtain ⟨m, hm⟩ := hsimp_P k
        have hD := hm (MeasurableSpace.countablePartitionSet m x)
          (MeasurableSpace.countablePartitionSet_mem m x)
        have hsub_x : ({x} : Set S) ⊆ MeasurableSpace.countablePartitionSet m x ∩ B k :=
          singleton_subset_iff.mpr ⟨MeasurableSpace.mem_countablePartitionSet m x, hxB⟩
        exact (measure_mono hsub_x).trans hD
    rw [heq]
    exact hE_bdd.inter (hE_int.inter hE_simp)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have heq : {μ : Measure S | (∀ Λ, IsBounded Λ → μ Λ < ⊤) ∧ μ.IsIntegerValued ∧
          ∀ x, μ {x} ≤ 1} = univ := by
      ext μ
      have hμ0 : μ = 0 := Subsingleton.elim μ 0
      subst hμ0
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun _ _ ↦ by simp, Measure.isIntegerValued_zero, fun _ ↦ zero_le_one⟩
    rw [heq]; exact MeasurableSet.univ

/-- On a Polish metric Borel space, `PointConfig.ofMeasure` is Giry-measurable. -/
theorem measurable_ofMeasure_of_polish {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable (PointConfig.ofMeasure : Measure S → PointConfig S) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  let G : Set (Measure S) :=
    {μ | (∀ Λ', IsBounded Λ' → μ Λ' < ⊤) ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1}
  have heq : (fun μ : Measure S ↦ ((PointConfig.ofMeasure μ).pts ∩ Λ).ncard) =
      G.indicator fun μ ↦ ⌊(μ Λ).toNNReal⌋₊ := by
    ext μ
    by_cases hG : μ ∈ G
    · rcases hG with ⟨hbdd, hint, hsimp⟩
      have hto := toMeasure_ofMeasure_of_isBounded_lt_top hbdd hint hsimp
      have happ := congrArg (fun ν : Measure S ↦ ν Λ) hto
      rw [PointConfig.toMeasure_apply _ hΛm] at happ
      have hfin := (PointConfig.ofMeasure μ).finite_inter hΛb
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe] at happ
      have hmem : μ ∈ G := ⟨hbdd, hint, hsimp⟩
      rw [indicator_of_mem hmem, ← happ, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    · have hnot : ¬ (IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ (∀ x, μ {x} ≤ 1) ∧
          IsLocallyFiniteSet μ.positiveSingletons) := by
        rintro ⟨hlf, hint, hsimp, hps⟩
        apply hG; refine ⟨fun Λ' hΛ'b ↦ ?_, hint, hsimp⟩
        by_cases hne : Nonempty S
        · obtain ⟨x₀⟩ := hne
          obtain ⟨r, hr⟩ := hΛ'b.subset_closedBall x₀
          let B := Metric.closedBall x₀ r
          have hsf : SigmaFinite μ := sigmaFinite_of_isLocallyFinite_secondCountable
          have hfinB : (μ.positiveSingletons ∩ B).Finite :=
            isLocallyFiniteSet_iff.mp hps Metric.isBounded_closedBall
          have hμeq : μ = Measure.sum fun x : μ.positiveSingletons ↦ μ {x.1} • Measure.dirac x.1 :=
            Measure.IsIntegerValued.eq_sum_smul_dirac hint
          have hμB : μ B < ⊤ := by
            conv_lhs => rw [hμeq]
            rw [Measure.sum_apply _ measurableSet_closedBall]
            have hsum_eq : (∑' x : μ.positiveSingletons,
                  (μ {x.1} • Measure.dirac x.1) B) =
                ∑' x : μ.positiveSingletons,
                  (μ.positiveSingletons ∩ B).indicator (fun y ↦ μ {y}) x.1 := by
              refine tsum_congr fun x ↦ ?_
              rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x.1 measurableSet_closedBall]
              by_cases hxB : x.1 ∈ B
              · rw [indicator_of_mem hxB, Pi.one_apply, mul_one,
                  indicator_of_mem (show x.1 ∈ μ.positiveSingletons ∩ B from ⟨x.2, hxB⟩)]
              · rw [indicator_of_notMem hxB, mul_zero,
                  indicator_of_notMem (show x.1 ∉ μ.positiveSingletons ∩ B from fun h ↦ hxB h.2)]
            rw [hsum_eq]
            have hle : (∑' x : μ.positiveSingletons,
                  (μ.positiveSingletons ∩ B).indicator (fun y ↦ μ {y}) x.1) ≤
                ∑' _ : ↑(μ.positiveSingletons ∩ B), (1 : ℝ≥0∞) := by
              rw [tsum_subtype μ.positiveSingletons
                  ((μ.positiveSingletons ∩ B).indicator (fun y ↦ μ {y})),
                tsum_subtype (μ.positiveSingletons ∩ B) (fun _ ↦ (1 : ℝ≥0∞))]
              refine tsum_le_tsum fun y ↦ ?_
              by_cases hy : y ∈ μ.positiveSingletons ∩ B
              · rw [indicator_of_mem (show y ∈ μ.positiveSingletons from hy.1),
                  indicator_of_mem hy, indicator_of_mem hy]
                exact hsimp y
              · simp [indicator_of_notMem hy]
            refine lt_of_le_of_lt hle ?_
            rw [ENNReal.tsum_set_one, ← hfinB.cast_ncard_eq, ENat.toENNReal_coe]
            exact ENNReal.natCast_lt_top _
          exact (measure_mono hr).trans_lt hμB
        · have : IsEmpty S := not_nonempty_iff.mp hne
          rw [eq_empty_of_isEmpty Λ', measure_empty]; exact ENNReal.zero_lt_top
      have hpts : (PointConfig.ofMeasure μ).pts = ∅ := by
        classical
        rw [PointConfig.ofMeasure_def, dite_eq_right_of_eq_false (eq_false hnot),
          PointConfig.pts_empty]
      rw [indicator_of_notMem hG, hpts, empty_inter, ncard_empty]
  rw [heq]
  have hfloor : Measurable fun r : ℝ≥0∞ ↦ ⌊r.toNNReal⌋₊ :=
    Nat.measurable_floor.comp ENNReal.measurable_toNNReal
  exact (hfloor.comp (Measure.measurable_coe hΛm)).indicator
    measurableSet_isSimpleBoundedFiniteIntegerValued

/-- On a Polish metric Borel space, the Poisson random-measure law `Λ.poissonLaw` of any
boundedly finite atomless (`[NullSingletonClass Λ]`) intensity `Λ` concentrates on boundedly
finite, integer-valued, simple measures. -/
theorem ae_isSimpleBoundedFiniteIntegerValued_poissonLaw {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (Λ : Measure S) [SigmaFinite Λ]
    (hΛ_bdd : ∀ B, IsBounded B → Λ B < ⊤) [NullSingletonClass Λ] :
    ∀ᵐ μ ∂Λ.poissonLaw, (∀ B, IsBounded B → μ B < ⊤) ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1 := by
  have hprm := isPoissonRandomMeasure_poissonLaw Λ
  have hint := hprm.ae_isIntegerValued
  have hsimp := hprm.ae_forall_singleton_le_one
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have hball (k : ℕ) : ∀ᵐ μ ∂Λ.poissonLaw, μ (Metric.closedBall x₀ k) < ⊤ :=
      hprm.ae_lt_top measurableSet_closedBall (hΛ_bdd _ Metric.isBounded_closedBall)
    filter_upwards [ae_all_iff.mpr hball, hint, hsimp] with μ hμb hμint hμs
    refine ⟨fun B hBb ↦ ?_, hμint, hμs⟩
    obtain ⟨r, hr⟩ := hBb.subset_closedBall x₀
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hk))).trans_lt (hμb k)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    filter_upwards [hint, hsimp] with μ hμint hμs
    exact ⟨fun B _ ↦ by rw [eq_empty_of_isEmpty B, measure_empty]; exact ENNReal.zero_lt_top,
      hμint, hμs⟩

/-- On a Polish metric Borel space with boundedly finite intensity `ν`, `PointConfig.toMeasure`
under `poissonConfigMeasure z ν` is a Poisson random measure with intensity `z • ν`. -/
theorem isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S)
    [SigmaFinite ν] (hν_bdd : ∀ B, IsBounded B → ν B < ⊤) [NullSingletonClass ν] :
    IsPoissonRandomMeasure (poissonConfigMeasure z ν) PointConfig.toMeasure (z • ν) := by
  have hbdd_z : ∀ B, IsBounded B → (z • ν) B < ⊤ := fun B hBb ↦ by
    change (z : ℝ≥0∞) * ν B < ⊤
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hν_bdd B hBb)
  have : NullSingletonClass (z • ν) := ⟨fun x ↦ by simp⟩
  have hmeas_of : Measurable (PointConfig.ofMeasure : Measure S → PointConfig S) :=
    measurable_ofMeasure_of_polish
  have hae : (id : Measure S → Measure S) =ᵐ[(z • ν).poissonLaw]
      PointConfig.toMeasure ∘ PointConfig.ofMeasure := by
    filter_upwards [ae_isSimpleBoundedFiniteIntegerValued_poissonLaw (z • ν) hbdd_z] with μ
      ⟨hbdd, hint, hsimp⟩
    exact (toMeasure_ofMeasure_of_isBounded_lt_top hbdd hint hsimp).symm
  exact ((isPoissonRandomMeasure_poissonLaw (z • ν)).congr
      (PointConfig.measurable_toMeasure.comp hmeas_of) hae).of_identDistrib
    PointConfig.measurable_toMeasure
    ⟨(PointConfig.measurable_toMeasure.comp hmeas_of).aemeasurable,
      PointConfig.measurable_toMeasure.aemeasurable, by
        rw [poissonConfigMeasure_def, Measure.map_map PointConfig.measurable_toMeasure hmeas_of]⟩

/-- On a Polish metric Borel space with boundedly finite `ν`, `poissonConfigMeasure z ν` is a
probability measure. -/
theorem isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] :
    IsProbabilityMeasure (poissonConfigMeasure z ν) := by
  rw [poissonConfigMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_ofMeasure_of_polish.aemeasurable).mpr
    inferInstance

/-- On a Polish metric Borel space with boundedly finite `ν`, `windowPoissonConfigMeasure z ν W` is
a probability measure. -/
theorem isProbabilityMeasure_windowPoissonConfigMeasure_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S)
    [SigmaFinite ν] (W : Set S) :
    IsProbabilityMeasure (windowPoissonConfigMeasure z ν W) := by
  have : IsProbabilityMeasure (poissonConfigMeasure z ν) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν
  by_cases hW : MeasurableSet W
  · rw [windowPoissonConfigMeasure_of_measurableSet z ν hW]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_window_of_measurableSet hW).aemeasurable).mpr inferInstance
  · rw [windowPoissonConfigMeasure_of_not_measurableSet z ν hW]; infer_instance

/-- On a Polish metric Borel space with boundedly finite `ν`, `windowPoissonConfigMeasure z ν W`
equals `poissonConfigMeasure z (ν.restrict W)` for every measurable `W`. -/
theorem windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict_of_isBounded_lt_top
    {S : Type*} [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0)
    (ν : Measure S) [SigmaFinite ν] (hν_bdd : ∀ B, IsBounded B → ν B < ⊤) [NullSingletonClass ν]
    {W : Set S} (hW : MeasurableSet W) :
    windowPoissonConfigMeasure z ν W = poissonConfigMeasure z (ν.restrict W) := by
  have hbdd_res : ∀ B, IsBounded B → (ν.restrict W) B < ⊤ := fun B hBb ↦
    (Measure.restrict_apply_le W B).trans_lt (hν_bdd B hBb)
  have : NullSingletonClass (ν.restrict W) :=
    ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν hν_bdd
  have h1 : IsPoissonRandomMeasure (windowPoissonConfigMeasure z ν W) PointConfig.toMeasure
      ((z • ν).restrict W) := by
    rw [windowPoissonConfigMeasure_of_measurableSet z ν hW]
    have hres := hprm.restrict hW
    rw [show (fun ω : PointConfig S ↦ ω.toMeasure.restrict W) =
        PointConfig.toMeasure ∘ PointConfig.window W from
      funext fun ω ↦ (ω.toMeasure_window hW).symm] at hres
    exact hres.of_identDistrib PointConfig.measurable_toMeasure
      ⟨(PointConfig.measurable_toMeasure.comp (measurable_window_of_measurableSet hW)).aemeasurable,
        PointConfig.measurable_toMeasure.aemeasurable,
        (Measure.map_map PointConfig.measurable_toMeasure
          (measurable_window_of_measurableSet hW)).symm⟩
  have h2 : IsPoissonRandomMeasure (poissonConfigMeasure z (ν.restrict W))
      PointConfig.toMeasure ((z • ν).restrict W) := by
    rw [Measure.restrict_smul]
    exact isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top z _ hbdd_res
  have hmeas_of : Measurable (PointConfig.ofMeasure : Measure S → PointConfig S) :=
    measurable_ofMeasure_of_polish
  simpa only [Measure.map_map hmeas_of PointConfig.measurable_toMeasure,
    show PointConfig.ofMeasure ∘ (PointConfig.toMeasure : PointConfig S → Measure S) = id from
      funext PointConfig.ofMeasure_toMeasure, Measure.map_id] using
    congrArg (fun M : Measure (Measure S) ↦ M.map PointConfig.ofMeasure) (h1.map_eq h2)

/-- Under `windowPoissonConfigMeasure z ν W` on a Polish metric Borel space with boundedly finite
`ν`, `ω.window W = ω` almost surely. -/
theorem windowPoissonConfigMeasure_window_eq_self_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    {W : Set S} (hW : MeasurableSet W) :
    windowPoissonConfigMeasure z ν W {ω : PointConfig S | ω.window W = ω} = 1 := by
  have : IsProbabilityMeasure (poissonConfigMeasure z ν) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν
  have heq : {ω : PointConfig S | ω.window W = ω} = {ω : PointConfig S | ω.pts ∩ Wᶜ = ∅} := by
    ext ω
    simp only [mem_ofPred_eq, PointConfig.ext_iff, PointConfig.pts_window,
      eq_empty_iff_forall_notMem, mem_inter_iff, mem_compl_iff]
    exact ⟨fun h x hx ↦ hx.2 (h ▸ hx.1).2, fun h ↦ by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by_contra fun hn ↦ h x ⟨hx, hn⟩⟩⟩⟩
  rw [heq, windowPoissonConfigMeasure_of_measurableSet z ν hW,
    Measure.map_apply (measurable_window_of_measurableSet hW)
      (measurableSet_pts_inter_eq_empty hW.compl)]
  convert measure_univ (μ := poissonConfigMeasure z ν) using 2
  ext ω; simp [PointConfig.pts_window, inter_assoc]

/-- Under `windowPoissonConfigMeasure z ν W` on a Polish metric Borel space, `ω.window W = ω`
almost surely. -/
theorem ae_window_eq_self_windowPoissonConfigMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    {W : Set S} (hW : MeasurableSet W) :
    ∀ᵐ ω ∂windowPoissonConfigMeasure z ν W, ω.window W = ω := by
  have : IsProbabilityMeasure (windowPoissonConfigMeasure z ν W) :=
    isProbabilityMeasure_windowPoissonConfigMeasure_of_isBounded_lt_top z ν W
  have heq : {ω : PointConfig S | ω.window W = ω} = {ω : PointConfig S | ω.pts ∩ Wᶜ = ∅} := by
    ext ω
    simp only [mem_ofPred_eq, PointConfig.ext_iff, PointConfig.pts_window,
      eq_empty_iff_forall_notMem, mem_inter_iff, mem_compl_iff]
    exact ⟨fun h x hx ↦ hx.2 (h ▸ hx.1).2, fun h ↦ by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by_contra fun hn ↦ h x ⟨hx, hn⟩⟩⟩⟩
  rw [ae_iff, ← compl_ofPred, heq]
  exact (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty hW.compl)).mpr
    (heq ▸ windowPoissonConfigMeasure_window_eq_self_of_isBounded_lt_top z ν hW)

/-- Void probability of a measurable window `W` under `poissonConfigMeasure z ν` on a Polish
metric Borel space with boundedly finite `ν`. -/
theorem poissonConfigMeasure_inter_eq_empty_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    (hν_bdd : ∀ B, IsBounded B → ν B < ⊤) [NullSingletonClass ν] {W : Set S}
    (hW : MeasurableSet W) :
    poissonConfigMeasure z ν {ω : PointConfig S | ω.pts ∩ W = ∅} =
      ENNReal.expNeg ((z : ℝ≥0∞) * ν W) := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν hν_bdd
  have hv := hprm.voidProb_eq hW
  rw [Measure.voidProb_def] at hv
  change (poissonConfigMeasure z ν) {ω : PointConfig S | ω.toMeasure W = 0} =
    ENNReal.expNeg ((z : ℝ≥0∞) * ν W) at hv
  simpa only [PointConfig.toMeasure_apply _ hW, ENat.toENNReal_eq_zero, encard_eq_zero] using hv

/-- Univariate reduced Slivnyak–Mecke identity on a Polish metric Borel space with boundedly finite
intensity `ν`. -/
theorem lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    (hν_bdd : ∀ B, IsBounded B → ν B < ⊤) [NullSingletonClass ν]
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.1, ω.erasePt x.1)) ∂poissonConfigMeasure z ν =
      (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) ∂poissonConfigMeasure z ν ∂ν := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν hν_bdd
  have hF_er : Measurable fun p : S × PointConfig S ↦ F (p.1, p.2.erasePt p.1) :=
    hF.comp (measurable_fst.prodMk measurable_erasePt_pair_of_secondCountable)
  have hmeas_of : Measurable (PointConfig.ofMeasure : Measure S → PointConfig S) :=
    measurable_ofMeasure_of_polish
  let g : S × Measure S → ℝ≥0∞ := fun p ↦
    F (p.1, (PointConfig.ofMeasure p.2).erasePt p.1)
  have hg : Measurable g :=
    hF_er.comp (measurable_fst.prodMk (hmeas_of.comp measurable_snd))
  have hlhs : ∫⁻ ω, (∑' x : ω.pts, F (x.1, ω.erasePt x.1)) ∂poissonConfigMeasure z ν =
      ∫⁻ ω, ∫⁻ x, g (x, ω.toMeasure) ∂ω.toMeasure ∂poissonConfigMeasure z ν :=
    lintegral_congr fun ω ↦ by
      have hgx : Measurable fun x : S ↦ g (x, ω.toMeasure) :=
        hg.comp (measurable_id.prodMk measurable_const)
      rw [ω.lintegral_toMeasure hgx]
      exact tsum_congr fun x ↦ by dsimp only [g]; rw [PointConfig.ofMeasure_toMeasure]
  rw [hlhs, hprm.lintegral_mecke hg, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hx_mem : poissonConfigMeasure z ν {ω : PointConfig S | x ∈ ω.pts} = 0 := by
    have hv := poissonConfigMeasure_inter_eq_empty_of_isBounded_lt_top z ν hν_bdd
      (measurableSet_singleton x)
    rw [measure_singleton, mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
    have : IsProbabilityMeasure (poissonConfigMeasure z ν) :=
      isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν
    have hc := (prob_compl_eq_zero_iff
      (measurableSet_pts_inter_eq_empty (measurableSet_singleton x))).mpr hv
    rwa [show ({ω : PointConfig S | ω.pts ∩ {x} = ∅})ᶜ = {ω : PointConfig S | x ∈ ω.pts} by
      ext ω; simp [inter_singleton_eq_empty]] at hc
  have hae : ∀ᵐ ω ∂poissonConfigMeasure z ν, x ∉ ω.pts := by rw [ae_iff]; simpa using hx_mem
  refine lintegral_congr_ae (hae.mono fun ω hxnot ↦ ?_)
  have hto_ins : (ω.insertPt x).toMeasure = ω.toMeasure + Measure.dirac x := by
    ext A hA; rw [PointConfig.toMeasure_apply _ hA, add_apply, PointConfig.toMeasure_apply _ hA,
      Measure.dirac_apply' x hA]; by_cases hxA : x ∈ A
    · rw [show (ω.insertPt x).pts ∩ A = insert x (ω.pts ∩ A) by
          ext y; simp; by_cases h : y = x <;> simp [h, hxA],
        encard_insert_of_notMem (fun h : x ∈ ω.pts ∩ A ↦ hxnot h.1), ENat.toENNReal_add,
        ENat.toENNReal_one, indicator_of_mem hxA, Pi.one_apply]
    · rw [show (ω.insertPt x).pts ∩ A = ω.pts ∩ A by
          ext y; simp; by_cases h : y = x <;> simp [h, hxA], indicator_of_notMem hxA, add_zero]
  dsimp only [g]; rw [← hto_ins, PointConfig.ofMeasure_toMeasure,
    PointConfig.erasePt_insertPt_of_notMem hxnot]

/-- Multivariate reduced Slivnyak–Mecke identity on a Polish metric Borel space with boundedly
finite intensity `ν`. -/
theorem lintegral_tsum_distinctTuples_poissonConfigMeasure_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S)
    [SigmaFinite ν] (hν_bdd : ∀ B, IsBounded B → ν B < ⊤) [NullSingletonClass ν] (m : ℕ) :
    ∀ {F : (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, (∑' x : distinctTuples m ω.pts, F (x.1, ω.eraseSet (range x.1)))
          ∂poissonConfigMeasure z ν =
        (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω, F (x, ω)
          ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) := by
  have : IsProbabilityMeasure (poissonConfigMeasure z ν) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν
  induction m with
  | zero =>
    intro F hF
    have hlhs : (fun ω : PointConfig S ↦
        ∑' x : distinctTuples 0 ω.pts, F (x.1, ω.eraseSet (range x.1))) =
        fun ω ↦ F (Fin.elim0, ω) := funext fun ω ↦ by
      rw [tsum_distinctTuples_zero_local ω.pts]; simp [range_eq_empty]
    rw [hlhs, pow_zero, one_mul, pi_zero_eq_dirac_local ν,
      lintegral_dirac' Fin.elim0 hF.lintegral_prod_right']
  | succ m ih =>
    intro F hF
    have hlhs : (fun ω : PointConfig S ↦
        ∑' w : distinctTuples (m + 1) ω.pts, F (w.1, ω.eraseSet (range w.1))) =
        fun ω ↦ ∑' y : ω.pts, ∑' x : distinctTuples m (ω.erasePt y.1).pts,
          F (Fin.snoc x.1 y.1, (ω.erasePt y.1).eraseSet (range x.1)) :=
      funext fun ω ↦ tsum_distinctTuples_succ_eq ω (fun w η ↦ F (w, η))
    let F_fin : (Fin 1 → S) × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.snoc q.2.1 (q.1 0), q.2.2)
    have hG : Measurable fun p : S × PointConfig S ↦ ∑' x : distinctTuples m p.2.pts,
        F_fin (fun _ ↦ p.1, x.1, p.2.eraseSet (range x.1)) :=
      (measurable_tsum_distinctTuples_fin_of_secondCountable m (hF.comp ((measurable_snoc_pair_local
        (measurable_fst.comp measurable_snd) ((measurable_pi_apply 0).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).comp
        ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd)
    rw [hlhs, show (fun ω : PointConfig S ↦ ∑' y : ω.pts, ∑' x : distinctTuples m
          (ω.erasePt y.1).pts, F (Fin.snoc x.1 y.1, (ω.erasePt y.1).eraseSet (range x.1))) =
        fun ω ↦ ∑' y : ω.pts, (fun p : S × PointConfig S ↦ ∑' x : distinctTuples m p.2.pts,
          F_fin (fun _ ↦ p.1, x.1, p.2.eraseSet (range x.1))) (y.1, ω.erasePt y.1) from rfl,
      lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top z ν hν_bdd hG]
    simp_rw [show ∀ y : S, ∫⁻ η, (∑' x : distinctTuples m η.pts,
        F_fin (fun _ ↦ y, x.1, η.eraseSet (range x.1))) ∂poissonConfigMeasure z ν =
        (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc x y, ω)
          ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) from fun y ↦
      ih (hF.comp ((measurable_snoc_pair_local measurable_fst measurable_const).prodMk
        measurable_snd))]
    have hinter_m : Measurable fun x : Fin (m + 1) → S ↦
        ∫⁻ ω, F (x, ω) ∂poissonConfigMeasure z ν := hF.lintegral_prod_right'
    have hy_m : Measurable fun y : S ↦ ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc x y, ω)
        ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) :=
      (hinter_m.comp
        (measurable_snoc_pair_local measurable_snd measurable_fst)).lintegral_prod_right'
    rw [lintegral_const_mul _ hy_m, ← mul_assoc, ← pow_succ',
      lintegral_pi_fin_snoc_local ν m hinter_m]

/-- Measurability of the finite-product indicator `{η | η.pts ⊆ B}.indicator (∏' x ∈ η, g x)` on
any bounded Borel set `B` in a metric Borel space. -/
theorem measurable_tprod_subset {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {B : Set S} (hBb : IsBounded B) (hBm : MeasurableSet B) {g : S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω : PointConfig S ↦
      {η : PointConfig S | η.pts ⊆ B}.indicator (fun η ↦ ∏' x : η.pts, g x.1) ω := by
  classical
  let S_sub : Set (PointConfig S) := {η : PointConfig S | η.pts ⊆ B}
  let mkSum (f : S → ℝ≥0∞) : PointConfig S → ℝ≥0∞ := fun η ↦ ∑' x : ↑(η.pts ∩ B), f x.1
  have hmk {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable (mkSum f) :=
    (measurable_tsum_window_prod hBb hBm (hf.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  let sum0 := mkSum ({u | g u = (0 : ℝ≥0∞)}.indicator 1)
  let sumTop := mkSum ({u | g u = (⊤ : ℝ≥0∞)}.indicator 1)
  let posFn : S → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (max (Real.log (g u).toReal) 0)
  let negFn : S → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (max (-Real.log (g u).toReal) 0)
  let sumPos := mkSum posFn; let sumNeg := mkSum negFn
  have hsum0 := hmk (measurable_one.indicator
    (measurableSet_eq_fun hg (measurable_const (a := (0 : ℝ≥0∞)))))
  have hsumTop := hmk (measurable_one.indicator
    (measurableSet_eq_fun hg (measurable_const (a := (⊤ : ℝ≥0∞)))))
  have hsumPos : Measurable sumPos := hmk (ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp hg.ennreal_toReal).max (measurable_const (a := (0 : ℝ)))))
  have hsumNeg : Measurable sumNeg := hmk (ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp hg.ennreal_toReal).neg.max (measurable_const (a := (0 : ℝ)))))
  let E0 : Set (PointConfig S) := {η | 1 ≤ sum0 η}
  let ETop : Set (PointConfig S) := {η | 1 ≤ sumTop η}
  let finExpr : PointConfig S → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (Real.exp ((sumPos η).toReal - (sumNeg η).toReal))
  let F : PointConfig S → ℝ≥0∞ := S_sub.indicator
    (E0ᶜ.indicator (ETopᶜ.indicator finExpr + ETop.indicator (fun _ ↦ ⊤)))
  have hF_meas : Measurable F := ((((ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (hsumPos.ennreal_toReal.sub
      hsumNeg.ennreal_toReal))).indicator (measurableSet_le measurable_const hsumTop).compl).add
    (measurable_const.indicator (measurableSet_le measurable_const hsumTop))).indicator
      (measurableSet_le measurable_const hsum0).compl).indicator
      (by
        dsimp only [S_sub]
        rw [show {η : PointConfig S | η.pts ⊆ B} = {η : PointConfig S | η.pts ∩ Bᶜ = ∅} by
          ext η; simp [subset_def, eq_empty_iff_forall_notMem]]
        exact measurableSet_pts_inter_eq_empty hBm.compl)
  convert hF_meas using 1; ext η; by_cases hη : η ∈ S_sub
  · have hsub : η.pts ⊆ B := hη
    have : Finite η.pts := (η.finite_inter hBb).subset (subset_inter Subset.rfl hsub)
    let : Fintype η.pts := Fintype.ofFinite η.pts
    have hE_iff (p : S → Prop) : η ∈ {η' | 1 ≤ mkSum ((Set.ofPred p).indicator 1) η'} ↔
        ∃ x : η.pts, p x.1 := by
      simp only [mem_ofPred_eq, mkSum]; constructor
      · intro h1; by_contra hnone; push Not at hnone
        exact absurd ((tsum_eq_zero_iff.mpr fun (x : ↑(η.pts ∩ B)) ↦
          indicator_of_notMem (hnone ⟨x.1, x.2.1⟩) (1 : S → ℝ≥0∞)) ▸ h1) (by norm_num)
      · rintro ⟨x, hx⟩
        exact (by rw [indicator_of_mem (show x.1 ∈ Set.ofPred p from hx)]; exact le_rfl :
            (1 : ℝ≥0∞) ≤ (Set.ofPred p).indicator 1 x.1).trans
          ((CompleteLattice.summable (f := fun y : ↑(η.pts ∩ B) ↦
            (Set.ofPred p).indicator 1 y.1)).le_tsum ⟨x.1, x.2, hsub x.2⟩ (fun _ _ ↦ bot_le))
    rw [indicator_of_mem hη, tprod_fintype]; dsimp only [F]; rw [indicator_of_mem hη]
    by_cases h0 : η ∈ E0
    · rw [indicator_of_notMem (notMem_compl_iff.mpr h0)]
      obtain ⟨x, hx0⟩ := (hE_iff (fun u ↦ g u = 0)).mp h0
      exact Finset.prod_eq_zero (Finset.mem_univ x) hx0
    · rw [indicator_of_mem (mem_compl h0), Pi.add_apply]
      have hne0 : ∀ x : η.pts, g x.1 ≠ 0 :=
        fun x hx ↦ h0 ((hE_iff (fun u ↦ g u = 0)).mpr ⟨x, hx⟩)
      by_cases hT : η ∈ ETop
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hT), zero_add, indicator_of_mem hT]
        obtain ⟨x, hxT⟩ := (hE_iff (fun u ↦ g u = ⊤)).mp hT
        exact top_unique <| by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hxT,
            ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun y _ ↦ hne0 y)]
      · rw [indicator_of_mem (mem_compl hT), indicator_of_notMem hT, add_zero]
        have hneT : ∀ x : η.pts, g x.1 ≠ ⊤ :=
          fun x hx ↦ hT ((hE_iff (fun u ↦ g u = ⊤)).mpr ⟨x, hx⟩)
        let e : ↑(η.pts ∩ B) ≃ η.pts :=
          ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1, x.2, hsub x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hsum_eq (fn : S → ℝ≥0∞) : mkSum fn η = ∑ x : η.pts, fn x.1 := by
          change (∑' c : ↑(η.pts ∩ B), fn (e c).1) = _
          rw [Equiv.tsum_eq e (fun x : η.pts ↦ fn x.1), tsum_fintype]
        have hdiff : (sumPos η).toReal - (sumNeg η).toReal =
            ∑ x : η.pts, Real.log (g x.1).toReal := by
          rw [show sumPos η = ENNReal.ofReal (∑ x : η.pts, max (Real.log (g x.1).toReal) 0) by
              dsimp only [sumPos]; rw [hsum_eq,
                ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)],
            show sumNeg η = ENNReal.ofReal (∑ x : η.pts, max (-Real.log (g x.1).toReal) 0) by
              dsimp only [sumNeg]; rw [hsum_eq,
                ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)],
            ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _),
            ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _),
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ max_zero_sub_max_neg_zero_eq_self _
        dsimp only [finExpr]; rw [hdiff, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
        exact Finset.prod_congr rfl fun x _ ↦ by
          rw [Real.exp_log (ENNReal.toReal_pos (hne0 x) (hneT x)), ENNReal.ofReal_toReal (hneT x)]
  · dsimp only [F]; rw [indicator_of_notMem (show η ∉ S_sub from hη), indicator_of_notMem hη]

end PolishOfMeasureAndPoisson

end Papers.arxiv_2406_07075
