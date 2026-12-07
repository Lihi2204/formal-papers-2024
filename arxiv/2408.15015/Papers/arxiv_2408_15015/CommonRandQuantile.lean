module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Canonical Common Randomness Space and Finite-Alphabet Quantile Transform

Constructs the canonical probability space `(PFROmega, pfrOmegaMeasure)` and Borel equivalence
`PFROmega ≃ᵐ ℝ` supporting the common-randomness law `commonRandMeasure` on `ℝ`, a unit-slice
Poisson point process `fullPFRPP` of intensity `pfrBaseIntensity`, and a measurable quantile map
`quantilePMF` pushing `volume.restrict (Set.Ioc 0 1)` forward to any finite probability mass
function `r`.

## Main declarations
* `commonRandMeasure`, `instIsProbabilityMeasure_commonRandMeasure`.
* `fullPFRPP`, `isPoissonRandomMeasure_fullPFRPP`.
* `quantilePMF`, `measurable_quantilePMF`, `map_volume_restrict_Ioc_quantilePMF`.

## Source correspondence (`main.tex`)
* `\label{subsec:literature_review}` (`line 107`) & Section II-A (`lines 141–197`):
  common-randomness and quantile ingredients for the finite-alphabet PFR lemma. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

theorem measurable_apply_countable {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ b, Measurable fun a ↦ f a b) {g : α → β} (hg : Measurable g) :
    Measurable fun a ↦ f a (g a) :=
  (measurable_from_prod_countable_left (f := Function.uncurry f) hf).comp
    (measurable_id.prodMk hg)

/-- Least natural number satisfying `P`, defaulting to `0` when no witness exists. -/
def natFind0 (P : ℕ → Prop) : ℕ :=
  @dite ℕ (∃ n, P n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find P (Classical.decPred _) h) (fun _ ↦ 0)

theorem natFind0_spec {P : ℕ → Prop} (h : ∃ n, P n) : P (natFind0 P) := by
  classical
  dsimp [natFind0]; rw [dite_eq_left_of_eq_true (eq_true h)]; exact Nat.find_spec h

theorem natFind0_le {P : ℕ → Prop} {n : ℕ} (hn : P n) : natFind0 P ≤ n := by
  classical
  dsimp [natFind0]; rw [dite_eq_left_of_eq_true (eq_true ⟨n, hn⟩)]; exact Nat.find_le hn

theorem measurable_natFind0 {α : Type*} [MeasurableSpace α] (P : α → ℕ → Prop)
    (hP : ∀ n, MeasurableSet {a | P a n}) : Measurable fun a ↦ natFind0 (P a) := by
  classical
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun k _ ↦ ?_
  rcases k with _ | k
  · rw [show (fun a ↦ natFind0 (P a)) ⁻¹' {0} = {a | P a 0} ∪ ⋂ n : ℕ, {a | P a n}ᶜ by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_ofPred_eq, Set.mem_compl_iff, natFind0]
      split_ifs with h
      · exact ⟨fun h0 ↦ Or.inl (h0 ▸ Nat.find_spec h), fun h0 ↦ h0.elim
          (fun hp0 ↦ le_antisymm (Nat.find_le hp0) (Nat.zero_le _))
          (fun hno ↦ False.elim (let ⟨n, hn⟩ := h; hno n hn))⟩
      · exact ⟨fun _ ↦ Or.inr fun n hn ↦ h ⟨n, hn⟩, fun _ ↦ rfl⟩]
    exact (hP 0).union (MeasurableSet.iInter fun n ↦ (hP n).compl)
  · rw [show (fun a ↦ natFind0 (P a)) ⁻¹' {k + 1} =
        {a | P a (k + 1)} ∩ ⋂ m ∈ Finset.range (k + 1), {a | P a m}ᶜ by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_range, natFind0]
      split_ifs with h
      · exact ⟨fun hk ↦ hk ▸ ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩, fun ⟨hk, hlt⟩ ↦
          le_antisymm (Nat.find_le hk) (le_of_not_gt fun hlt' ↦ hlt _ hlt' (Nat.find_spec h))⟩
      · exact ⟨fun h0 ↦ False.elim h0, fun ⟨hk, _⟩ ↦ False.elim (h ⟨_, hk⟩)⟩]
    exact (hP (k + 1)).inter
      (MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun m _ ↦ (hP m).compl)

theorem finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

theorem lintegral_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

/-! ### 1. Canonical Common Randomness Space and Unit-Slice Poisson Point Process -/

section CommonRandomness

/-- Single unit-slice sample of Poisson point count and sequence of points in `ℝ × ℝ`. -/
abbrev PFRSlice := ℕ × (ℕ → ℝ × ℝ)

/-- Countable product sample space of unit-slice Poisson point process realizations. -/
abbrev PFROmega := ℕ → PFRSlice

/-- Uniform Lebesgue probability measure on `(0, 1]`. -/
def pfrBoxMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem pfrBoxMeasure_def : pfrBoxMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by rfl

/-- Uniform Lebesgue probability measure on the unit square `(0, 1] × (0, 1]`. -/
def pfrUnitBoxMeasure : Measure (ℝ × ℝ) := pfrBoxMeasure.prod pfrBoxMeasure

theorem pfrUnitBoxMeasure_def : pfrUnitBoxMeasure = pfrBoxMeasure.prod pfrBoxMeasure := by rfl

/-- Single-slice law pairing a unit-rate Poisson count with i.i.d. unit-square points. -/
def pfrSliceLaw : Measure PFRSlice :=
  (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ pfrUnitBoxMeasure)

theorem pfrSliceLaw_def :
    pfrSliceLaw = (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ pfrUnitBoxMeasure) := by
  rfl

/-- Product probability measure across all unit slices on `PFROmega`. -/
def pfrOmegaMeasure : Measure PFROmega := Measure.infinitePi fun _ : ℕ ↦ pfrSliceLaw

theorem pfrOmegaMeasure_def :
    pfrOmegaMeasure = Measure.infinitePi fun _ : ℕ ↦ pfrSliceLaw := by rfl

instance instIsProbabilityMeasure_pfrBoxMeasure : IsProbabilityMeasure pfrBoxMeasure :=
  ⟨by rw [pfrBoxMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]⟩

instance instIsProbabilityMeasure_pfrUnitBoxMeasure : IsProbabilityMeasure pfrUnitBoxMeasure := by
  dsimp [pfrUnitBoxMeasure]; infer_instance

instance instIsProbabilityMeasure_pfrSliceLaw : IsProbabilityMeasure pfrSliceLaw := by
  dsimp [pfrSliceLaw]; infer_instance

instance instIsProbabilityMeasure_pfrOmegaMeasure : IsProbabilityMeasure pfrOmegaMeasure := by
  dsimp [pfrOmegaMeasure]; infer_instance

private lemma not_countable_real : ¬Countable ℝ := fun h ↦
  Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)

private lemma not_countable_pfrOmega : ¬Countable PFROmega := fun _h ↦
  not_countable_real (Function.Injective.countable (f := fun r : ℝ ↦
    (fun _ : ℕ ↦ (0, fun _ : ℕ ↦ (r, (0 : ℝ))))) fun _ _ heq ↦
    (Prod.ext_iff.mp (congrArg (fun f : PFROmega ↦ (f 0).2 0) heq)).1)

/-- Measurable isomorphism between the canonical slice sample space `PFROmega` and `ℝ`. -/
def pfrCommonRandEquiv : PFROmega ≃ᵐ ℝ :=
  have : StandardBorelSpace PFROmega := StandardBorelSpace.pi_countable
  PolishSpace.measurableEquivOfNotCountable not_countable_pfrOmega not_countable_real

theorem pfrCommonRandEquiv_def :
    pfrCommonRandEquiv =
      (have : StandardBorelSpace PFROmega := StandardBorelSpace.pi_countable
      PolishSpace.measurableEquivOfNotCountable
        (show ¬Countable PFROmega from by
          intro h
          have hr : Countable ℝ := Function.Injective.countable
            (f := fun r : ℝ ↦ (fun _ : ℕ ↦ (0, fun _ : ℕ ↦ (r, (0 : ℝ))))) fun _ _ heq ↦
            (Prod.ext_iff.mp (congrArg (fun f : PFROmega ↦ (f 0).2 0) heq)).1
          have h0 := (Set.countable_univ_iff.mpr hr).measure_zero (volume : Measure ℝ)
          have h1 : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = 0 :=
            measure_mono_null (Set.subset_univ _) h0
          simp at h1)
        (show ¬Countable ℝ from by
          intro h
          have h0 := (Set.countable_univ_iff.mpr h).measure_zero (volume : Measure ℝ)
          have h1 : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = 0 :=
            measure_mono_null (Set.subset_univ _) h0
          simp at h1)) := by
  rfl

/-- Canonical probability law on `ℝ` representing infinite shared randomness. -/
def commonRandMeasure : Measure ℝ := pfrOmegaMeasure.map pfrCommonRandEquiv

theorem commonRandMeasure_def :
    commonRandMeasure = pfrOmegaMeasure.map pfrCommonRandEquiv := by rfl

instance instIsProbabilityMeasure_commonRandMeasure : IsProbabilityMeasure commonRandMeasure :=
  ⟨by rw [commonRandMeasure, Measure.map_apply pfrCommonRandEquiv.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Maps a point in `(0, 1] × (0, 1]` into the `k`-th slice `(k, k + 1] × (0, 1]`. -/
def normalizePFRPt (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((k : ℝ) + (if p.1 ∈ Set.Ioc (0 : ℝ) 1 then p.1 else 1),
    if p.2 ∈ Set.Ioc (0 : ℝ) 1 then p.2 else 1)

theorem normalizePFRPt_def (k : ℕ) :
    normalizePFRPt k = fun p ↦
      ((k : ℝ) + (if p.1 ∈ Set.Ioc (0 : ℝ) 1 then p.1 else 1),
        if p.2 ∈ Set.Ioc (0 : ℝ) 1 then p.2 else 1) := by rfl

theorem measurable_normalizePFRPt (k : ℕ) : Measurable (normalizePFRPt k) :=
  (measurable_const.add (Measurable.ite ((measurableSet_Ioc (α := ℝ)).preimage measurable_fst)
    measurable_fst measurable_const)).prodMk
    (Measurable.ite ((measurableSet_Ioc (α := ℝ)).preimage measurable_snd)
      measurable_snd measurable_const)

theorem normalizePFRPt_mem_Ioc (k : ℕ) (p : ℝ × ℝ) :
    (normalizePFRPt k p).1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ∧
      (normalizePFRPt k p).2 ∈ Set.Ioc (0 : ℝ) 1 := by
  dsimp [normalizePFRPt]; constructor <;> split_ifs with h
  · exact ⟨lt_add_of_pos_right _ h.1, add_le_add_right h.2 _⟩
  · exact ⟨lt_add_of_pos_right _ zero_lt_one, le_rfl⟩
  · exact h
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma map_pfrUnitBoxMeasure_normalizePFRPt (k : ℕ) :
    pfrUnitBoxMeasure.map (normalizePFRPt k) =
      (volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))).prod pfrBoxMeasure := by
  have hae : normalizePFRPt k =ᵐ[pfrUnitBoxMeasure] fun p : ℝ × ℝ ↦ ((k : ℝ) + p.1, p.2) := by
    have hset : pfrUnitBoxMeasure (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
      rw [measure_compl (measurableSet_Ioc.prod measurableSet_Ioc) (measure_ne_top _ _),
        measure_univ, pfrUnitBoxMeasure, Measure.prod_prod, pfrBoxMeasure,
        Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, one_mul, tsub_self]
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hset)
    intro hmem; apply hp; dsimp [normalizePFRPt]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem.1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem.2 h)]
  rw [Measure.map_congr hae]
  let addK : ℝ → ℝ := ((k : ℝ) + ·)
  have hm_add : Measurable addK := measurable_const.add measurable_id
  have hshift : pfrBoxMeasure.map addK = volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    ext s hs
    rw [Measure.map_apply hm_add hs, pfrBoxMeasure, Measure.restrict_apply (hm_add hs),
      Measure.restrict_apply hs, show addK ⁻¹' s ∩ Set.Ioc (0 : ℝ) 1 =
        addK ⁻¹' (s ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) by
        ext t; simp only [addK, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
        exact ⟨fun ⟨ht, _⟩ ↦ ⟨ht, by linarith, by linarith⟩,
          fun ⟨ht, _⟩ ↦ ⟨ht, by linarith, by linarith⟩⟩,
      ← Measure.map_apply hm_add (hs.inter measurableSet_Ioc), MeasureTheory.map_add_left_eq_self]
  rw [show (fun p : ℝ × ℝ ↦ ((k : ℝ) + p.1, p.2)) = Prod.map addK id from rfl, pfrUnitBoxMeasure,
    ← Measure.map_prod_map pfrBoxMeasure pfrBoxMeasure hm_add measurable_id, hshift,
    Measure.map_id]

/-- Point measure extracted from the `k`-th slice sample. -/
def slicePFRPP (k : ℕ) (s : PFRSlice) : Measure (ℝ × ℝ) :=
  ∑ j ∈ Finset.range s.1, Measure.dirac (normalizePFRPt k (s.2 j))

theorem slicePFRPP_def (k : ℕ) :
    slicePFRPP k = fun s ↦ ∑ j ∈ Finset.range s.1, Measure.dirac (normalizePFRPt k (s.2 j)) := by
  rfl

private lemma measurable_slicePFRPP (k : ℕ) : Measurable (slicePFRPP k) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  rw [show (fun p : PFRSlice ↦ slicePFRPP k p s) = fun p : PFRSlice ↦
      ∑ j ∈ Finset.range p.1, Measure.dirac (normalizePFRPt k (p.2 j)) s from
    funext fun p ↦ finset_sum_measure_apply _ _ s]
  exact measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun j _ ↦ (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp ((measurable_normalizePFRPt k).comp (measurable_pi_apply j)))

/-- Full Poisson point process on `(0, ∞) × (0, 1]` obtained by summing all unit slices. -/
def fullPFRPP (ω : PFROmega) : Measure (ℝ × ℝ) :=
  Measure.sum fun k : ℕ ↦ slicePFRPP k (ω k)

theorem fullPFRPP_def :
    fullPFRPP = fun ω ↦ Measure.sum fun k : ℕ ↦ slicePFRPP k (ω k) := by rfl

theorem measurable_fullPFRPP : Measurable fullPFRPP :=
  Measure.measurable_sum.comp (Measurable.of_eval fun k ↦
    (measurable_slicePFRPP k).comp (measurable_pi_apply k))

/-- Intensity measure `Leb((0, ∞)) × Uniform((0, 1])` of `fullPFRPP`. -/
def pfrBaseIntensity : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod pfrBoxMeasure

theorem pfrBaseIntensity_def :
    pfrBaseIntensity = (volume.restrict (Set.Ioi (0 : ℝ))).prod pfrBoxMeasure := by rfl

instance instSigmaFinite_pfrBaseIntensity : SigmaFinite pfrBaseIntensity := by
  dsimp [pfrBaseIntensity, pfrBoxMeasure]; infer_instance

theorem iUnion_Ioc_nat_eq_Ioi :
    (⋃ k : ℕ, Set.Ioc (k : ℝ) ((k : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  refine ⟨fun ⟨k, hk, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg k) hk, fun ht ↦ ?_⟩
  have hceil_pos : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  have h1 : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  refine ⟨⌈t⌉₊ - 1, ?_, by rw [h1, sub_add_cancel]; exact Nat.le_ceil t⟩
  rw [h1]; by_contra! hle
  have := Nat.ceil_le.mpr (show t ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) by rwa [h1]); omega

theorem pairwise_disjoint_Ioc_nat :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
  intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [ht₁.2, ht₂.1]
  · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [ht₁.1, ht₂.2]

private lemma sum_pfrSliceIntensity :
    Measure.sum (fun k : ℕ ↦ pfrUnitBoxMeasure.map (normalizePFRPt k)) = pfrBaseIntensity := by
  ext s hs
  simp_rw [map_pfrUnitBoxMeasure_normalizePFRPt, Measure.sum_apply _ hs,
    show ∀ k : ℕ, ((volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))).prod pfrBoxMeasure) s =
      ∫⁻ x, pfrBoxMeasure (Prod.mk x ⁻¹' s) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1)))
      from fun k ↦ Measure.prod_apply hs]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion pairwise_disjoint_Ioc_nat
      (fun _ ↦ measurableSet_Ioc), iUnion_Ioc_nat_eq_Ioi, pfrBaseIntensity, Measure.prod_apply hs]

theorem isPoissonRandomMeasure_fullPFRPP :
    IsPoissonRandomMeasure pfrOmegaMeasure fullPFRPP pfrBaseIntensity := by
  refine isPoissonRandomMeasure_of_laplaceFunctional measurable_fullPFRPP fun f hf ↦ ?_
  have hind : iIndepFun (fun k (ω : PFROmega) ↦ slicePFRPP k (ω k)) pfrOmegaMeasure :=
    iIndepFun_infinitePi fun k ↦ measurable_slicePFRPP k
  have hL : ∀ k : ℕ, pfrOmegaMeasure.laplaceFunctional (fun ω ↦ slicePFRPP k (ω k)) f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂(pfrUnitBoxMeasure.map (normalizePFRPt k))) : ℝ≥0∞) := fun k ↦ by
    have hmap_k : pfrOmegaMeasure.map (fun ω ↦ slicePFRPP k (ω k)) =
        finitePoissonLaw 1 (pfrUnitBoxMeasure.map (normalizePFRPt k)) := by
      have hm1 : Measurable fun p : PFRSlice ↦ ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j) :=
        measurable_from_prod_countable_right fun n ↦
          Finset.measurable_sum (Finset.range n) fun j _ ↦
            Measure.measurable_dirac.comp (measurable_pi_apply j)
      have hm2 : Measurable fun ξ : Measure (ℝ × ℝ) ↦ ξ.map (normalizePFRPt k) :=
        Measure.measurable_map _ (measurable_normalizePFRPt k)
      have hcomp : (fun ω : PFROmega ↦ slicePFRPP k (ω k)) =
          (fun ξ : Measure (ℝ × ℝ) ↦ ξ.map (normalizePFRPt k)) ∘
            ((fun p : PFRSlice ↦ ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j)) ∘
              (fun ω : PFROmega ↦ ω k)) := by
        ext ω s hs
        simp only [Function.comp_apply, slicePFRPP,
          Measure.map_apply (measurable_normalizePFRPt k) hs, finset_sum_measure_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Measure.dirac_apply' _ hs,
            Measure.dirac_apply' _ ((measurable_normalizePFRPt k) hs)]
          rfl
      have heval : pfrOmegaMeasure.map (fun ω ↦ ω k) = pfrSliceLaw :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ pfrSliceLaw) k).map_eq
      rw [hcomp, ← Measure.map_map hm2 (hm1.comp (measurable_pi_apply k)),
        ← Measure.map_map hm1 (measurable_pi_apply k), heval, pfrSliceLaw,
        ← finitePoissonLaw_eq_map_prod_infinitePi 1 pfrUnitBoxMeasure,
        map_finitePoissonLaw 1 pfrUnitBoxMeasure (measurable_normalizePFRPt k)]
    have hm_k : Measurable (fun ω : PFROmega ↦ slicePFRPP k (ω k)) :=
      (measurable_slicePFRPP k).comp (measurable_pi_apply k)
    rw [show (fun ω : PFROmega ↦ slicePFRPP k (ω k)) =
        id ∘ (fun ω : PFROmega ↦ slicePFRPP k (ω k)) from rfl,
      ← Measure.laplaceFunctional_map pfrOmegaMeasure hm_k measurable_id hf,
      hmap_k, laplaceFunctional_finitePoissonLaw 1 _ hf]
    simp only [ENNReal.coe_one, one_smul]
  have hsup := hind.laplaceFunctional_sum_eq_expNeg
    (fun k ↦ (measurable_slicePFRPP k).comp (measurable_pi_apply k)) hf hL
  change pfrOmegaMeasure.laplaceFunctional (fun ω ↦ Measure.sum fun k ↦ slicePFRPP k (ω k)) f = _
  simpa [sum_pfrSliceIntensity] using hsup

end CommonRandomness

/-! ### 2. Quantile Transform for Arbitrary Finite Probability Mass Functions -/

section QuantileTransform
variable {A : Type*} [Fintype A]

private def qCum (r : PMF A) (n : ℕ) : ℝ :=
  ∑ j : Fin (Fintype.card A), if j.1 < n then (r ((Fintype.equivFin A).symm j)).toReal else 0

private lemma qCum_zero (r : PMF A) : qCum r 0 = 0 := by simp [qCum]

private lemma qCum_mono (r : PMF A) : Monotone (qCum r) := fun _ _ hmn ↦
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs <;> [exact le_rfl; omega; exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma qCum_sub (r : PMF A) {n : ℕ} (hn : n < Fintype.card A) :
    qCum r (n + 1) - qCum r n = (r ((Fintype.equivFin A).symm ⟨n, hn⟩)).toReal := by
  dsimp [qCum]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro k _ hkn; have hk : k.1 ≠ n := Fin.val_ne_of_ne hkn
    have hiff : k.1 < n + 1 ↔ k.1 < n := by omega
    split_ifs <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma qCum_card (r : PMF A) : qCum r (Fintype.card A) = 1 := by
  dsimp [qCum]
  have h1 : ∀ j : Fin (Fintype.card A),
      (if j.1 < Fintype.card A then (r ((Fintype.equivFin A).symm j)).toReal else 0) =
        (r ((Fintype.equivFin A).symm j)).toReal :=
    fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
  simp_rw [h1]
  rw [Equiv.sum_comp (Fintype.equivFin A).symm fun a ↦ (r a).toReal, PMF.sum_toReal_eq_one]

/-- Quantile cell index of `u : ℝ` with respect to the cumulative sum of `r`. -/
def qIdx (r : PMF A) (u : ℝ) : ℕ :=
  natFind0 fun n ↦ n < Fintype.card A ∧ u ≤ qCum r (n + 1)

/-- Measurable quantile map sending `volume.restrict (Set.Ioc 0 1)` onto `r.toMeasure`. -/
def quantilePMF [Nonempty A] (r : PMF A) (u : ℝ) : A :=
  if h : qIdx r u < Fintype.card A then (Fintype.equivFin A).symm ⟨qIdx r u, h⟩
  else Classical.arbitrary A

theorem quantilePMF_def [Nonempty A] (r : PMF A) :
    quantilePMF r = fun u ↦
      if h : qIdx r u < Fintype.card A then (Fintype.equivFin A).symm ⟨qIdx r u, h⟩
      else Classical.arbitrary A := by rfl

private lemma qIdx_eq_of_mem [Nonempty A] {r : PMF A} {u : ℝ} (hu : u ≤ 1) :
    qIdx r u < Fintype.card A ∧ u ≤ qCum r (qIdx r u + 1) ∧
      ∀ m < qIdx r u, qCum r (m + 1) < u := by
  have hsub : Fintype.card A - 1 + 1 = Fintype.card A := by
    have := Fintype.card_pos (α := A); omega
  have hex : ∃ n : ℕ, n < Fintype.card A ∧ u ≤ qCum r (n + 1) :=
    ⟨Fintype.card A - 1, Nat.sub_lt Fintype.card_pos one_pos, by rw [hsub, qCum_card]; exact hu⟩
  obtain ⟨hcard, hle⟩ := natFind0_spec hex
  refine ⟨hcard, hle, fun m hm ↦ by_contra fun hle' ↦
    absurd (natFind0_le (P := fun n ↦ n < Fintype.card A ∧ u ≤ qCum r (n + 1))
      ⟨lt_trans hm hcard, not_lt.mp hle'⟩) (not_le.mpr hm)⟩

private lemma quantilePMF_Ioc [Nonempty A] (r : PMF A) (a : A) :
    (quantilePMF r) ⁻¹' {a} ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (qCum r (Fintype.equivFin A a).1) (qCum r ((Fintype.equivFin A a).1 + 1)) := by
  set i := Fintype.equivFin A a; ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
  have hi_le1 : qCum r (i.1 + 1) ≤ 1 := by
    rw [← qCum_card r]; exact qCum_mono r (Nat.succ_le_of_lt i.isLt)
  have hlo_nn : 0 ≤ qCum r i.1 := by rw [← qCum_zero r]; exact qCum_mono r (Nat.zero_le _)
  constructor
  · rintro ⟨hq, _, hu1⟩
    obtain ⟨hcard, hle, hmin⟩ := qIdx_eq_of_mem (r := r) hu1
    dsimp [quantilePMF] at hq; rw [dite_eq_left_of_eq_true (eq_true hcard)] at hq
    have hidx : qIdx r u = i.1 := congrArg Fin.val ((Fintype.equivFin A).symm.injective
      (hq.trans ((Fintype.equivFin A).symm_apply_apply a).symm))
    refine ⟨?_, hidx ▸ hle⟩
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · rwa [hi0, qCum_zero]
    · have hprev := hmin (i.1 - 1) (by omega); rwa [Nat.sub_add_cancel hi_pos] at hprev
  · rintro ⟨hlo, hhi⟩
    obtain ⟨_, hle, _⟩ := qIdx_eq_of_mem (r := r) (le_trans hhi hi_le1)
    have hfind : qIdx r u = i.1 := le_antisymm
      (natFind0_le (P := fun n ↦ n < Fintype.card A ∧ u ≤ qCum r (n + 1)) ⟨i.isLt, hhi⟩)
      (le_of_not_gt fun hlt ↦ absurd (le_trans hle (qCum_mono r (Nat.succ_le_of_lt hlt)))
        (not_le.mpr hlo))
    refine ⟨?_, lt_of_le_of_lt hlo_nn hlo, le_trans hhi hi_le1⟩
    dsimp [quantilePMF]; rw [dite_eq_left_of_eq_true (eq_true (hfind ▸ i.isLt)),
      show (⟨qIdx r u, hfind ▸ i.isLt⟩ : Fin (Fintype.card A)) = i from Fin.ext hfind]
    exact (Fintype.equivFin A).symm_apply_apply a

/-- `quantilePMF r` is Borel measurable for every finite PMF `r`. -/
theorem measurable_quantilePMF [Nonempty A] [MeasurableSpace A] (r : PMF A) :
    Measurable (quantilePMF r) := by
  have hidx : Measurable (qIdx r) := measurable_natFind0 _ fun n ↦ by
    by_cases hn : n < Fintype.card A
    · rw [show {u : ℝ | n < Fintype.card A ∧ u ≤ qCum r (n + 1)} = Set.Iic (qCum r (n + 1)) by
        ext u; simp [hn]]; exact measurableSet_Iic
    · rw [show {u : ℝ | n < Fintype.card A ∧ u ≤ qCum r (n + 1)} = ∅ by ext u; simp [hn]]
      exact MeasurableSet.empty
  exact (measurable_of_countable fun n ↦ if h : n < Fintype.card A then
    (Fintype.equivFin A).symm ⟨n, h⟩ else Classical.arbitrary A).comp hidx

/-- Pushing forward `volume.restrict (Set.Ioc 0 1)` along `quantilePMF r` yields `r.toMeasure`. -/
theorem map_volume_restrict_Ioc_quantilePMF [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (r : PMF A) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (quantilePMF r) = r.toMeasure := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply (measurable_quantilePMF r) (measurableSet_singleton a),
    Measure.restrict_apply ((measurable_quantilePMF r) (measurableSet_singleton a)),
    r.toMeasure_apply_singleton a (measurableSet_singleton a), quantilePMF_Ioc, Real.volume_Ioc,
    qCum_sub r (Fintype.equivFin A a).isLt, Fin.eta, Equiv.symm_apply_apply,
    ENNReal.ofReal_toReal (r.apply_ne_top a)]

end QuantileTransform
end Papers.arxiv_2408_15015
end
