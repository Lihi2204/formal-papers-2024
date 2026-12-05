module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2405_07252.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Compactness.Compact
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Min-Max Regret and Universal Mixture Predictor for Misspecified Batch Learning

Formalization of Section III-A (`Min-Max Regret Derivation`, Theorem 1,
`main.tex:208-341`) of `arXiv:2405.07252v1`.

## Source correspondence

* Section III-A (`Min-Max Regret Derivation`, Theorem 1, `main.tex:208-223`,
  proof `main.tex:226-341`) in `arXiv:2405.07252v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2405_07252

section Helpers

variable {Y : Type*}

private lemma sum_prior_toReal_eq_one {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  classical
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
  have h1 : ∑ x ∈ hp.toFinset, p x = 1 :=
    (tsum_eq_sum (s := hp.toFinset) fun x hx ↦ by
      by_contra hne; exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))).symm.trans
      p.tsum_coe
  rw [h1, ENNReal.toReal_one]

private lemma priorExpectation_ne_top_of_forall {α : Type*} {p : PMF α} (hp : p.support.Finite)
    {g : α → ℝ≥0∞} (hg : ∀ a ∈ hp.toFinset, g a ≠ ∞) :
    priorExpectation p g ≠ ∞ :=
  (priorExpectation_eq_sum p hp g) ▸ ENNReal.sum_ne_top.mpr fun a ha ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (hg a ha)

private lemma mixturePredictor_ne_zero_of_support [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {p : PMF (PMF (Fin N → Y))} (hp : p.support.Finite) {P_φ : PMF (Fin N → Y)}
    (hP : p P_φ ≠ 0) {y : Fin N → Y} (hy : P_φ y ≠ 0) :
    mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 := by
  have hmix : mixtureJointPMF p y ≠ 0 := by
    rw [mixtureJointPMF_apply_eq_sum p hp y]; intro hsum
    exact mul_ne_zero hP hy
      (Finset.sum_eq_zero_iff.mp hsum P_φ (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hP)))
  have hpre := prefixPMF_ne_zero_of_ne_zero hN hmix
  rw [mixturePredictor_def, modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)),
    PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
  exact (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero hN hmix)).ne'

private lemma priorExpectation_mix_ne_top [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {p : PMF (PMF (Fin N → Y))} (hp : p.support.Finite) :
    priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) ≠ ∞ :=
  priorExpectation_ne_top_of_forall hp fun _ hP ↦
    condKLDiv_eq_ofReal_sum hN (fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hp
      ((PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp hP)) hy) ▸ ENNReal.ofReal_ne_top

private def priorTripleMeasure {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite)
    [MeasurableSpace hp.toFinset] [MeasurableSpace (Fin (N - 1) → Y)] [MeasurableSpace Y] :
    Measure ((Fin (N - 1) → Y) × (Y × hp.toFinset)) :=
  let _ : MeasurableSpace (Fin N → Y) := ⊤
  (priorSupportJointPMF p hp).toMeasure.map
    fun ω ↦ (batchPrefix hN ω.2, (testOutcome hN ω.2, ω.1))

private lemma priorTripleMeasure_sing {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) [Finite Y]
    [MeasurableSpace hp.toFinset] [DiscreteMeasurableSpace hp.toFinset]
    [MeasurableSpace (Fin (N - 1) → Y)] [DiscreteMeasurableSpace (Fin (N - 1) → Y)]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (u : Fin (N - 1) → Y) (z : Y) (s : hp.toFinset) :
    priorTripleMeasure hN p hp {(u, (z, s))} = p s.1 * s.1 (snocSeq hN u z) := by
  classical
  let _ : MeasurableSpace (Fin N → Y) := ⊤
  have hpre : (fun ω : hp.toFinset × (Fin N → Y) ↦
      (batchPrefix hN ω.2, (testOutcome hN ω.2, ω.1))) ⁻¹' {(u, (z, s))} =
      {(s, snocSeq hN u z)} := by
    ext ⟨s', y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, by rw [← snocSeq_batchPrefix_testOutcome hN y, h1, h2]⟩,
      by rintro ⟨rfl, rfl⟩; simp⟩
  rw [priorTripleMeasure,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    priorSupportJointPMF_apply]

private lemma priorTripleMeasure_fst {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) [Finite Y]
    [MeasurableSpace hp.toFinset] [DiscreteMeasurableSpace hp.toFinset]
    [MeasurableSpace (Fin (N - 1) → Y)] [DiscreteMeasurableSpace (Fin (N - 1) → Y)]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] (u : Fin (N - 1) → Y) :
    (priorTripleMeasure hN p hp).fst {u} = prefixPMF hN (mixtureJointPMF p) u := by
  classical
  have _ : Fintype Y := Fintype.ofFinite Y
  rw [Measure.fst_apply (measurableSet_singleton u)]
  have hpre : Prod.fst ⁻¹' ({u} : Set (Fin (N - 1) → Y)) = ⋃ q : Y × hp.toFinset, {(u, q)} := by
    ext ⟨u', q⟩; simp [eq_comm]
  have hdisj : Pairwise fun q₁ q₂ : Y × hp.toFinset ↦ Disjoint ({(u, q₁)} : Set _) {(u, q₂)} :=
    fun _ _ hq ↦ Set.disjoint_singleton.mpr fun h ↦ hq (congrArg Prod.snd h)
  rw [hpre, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype,
    Fintype.sum_prod_type]
  have hsing : ∀ (z : Y) (s : hp.toFinset),
      priorTripleMeasure hN p hp {(u, (z, s))} = p s.1 * s.1 (snocSeq hN u z) :=
    priorTripleMeasure_sing hN p hp u
  simp_rw [hsing]
  rw [prefixPMF_apply_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mixtureJointPMF_apply_eq_sum p hp, Finset.sum_coe_sort hp.toFinset (fun P ↦ p P * P _)]

private lemma continuousOn_sum {ι α : Type*} [TopologicalSpace α] {s : Set α}
    (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    refine ((hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ ?_
    exact show (∑ i ∈ insert a t, f i x : ℝ) = f a x + ∑ i ∈ t, f i x from Finset.sum_insert ha

private lemma convexOn_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | @insert a t ha ih =>
    refine ((hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ ?_
    rw [Finset.sum_insert ha]
    rfl

end Helpers

section MixtureOptimality

variable {Y : Type*}

/-- **Pythagorean / golden-formula identity for conditional mutual information**:
$I_\pi(Y_N; \Phi \mid Y^{N-1}) = E_\pi[D_{c,N}(P_\phi \Vert Q_\pi)]$ (`arXiv:2405.07252v1`,
eq. 23, `main.tex:331-340`). -/
theorem priorCondMutualInfo_eq_priorExpectation_condKLDiv [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) :
    priorCondMutualInfo hN p =
      priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) := by
  classical
  let _ : MeasurableSpace hp.toFinset := ⊤
  let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Fin N → Y) := ⊤
  have _ : DiscreteMeasurableSpace hp.toFinset := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin (N - 1) → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin N → Y) := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty hp.toFinset :=
    ⟨⟨p.support_nonempty.choose, hp.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
  let ρ : Measure ((Fin (N - 1) → Y) × (Y × hp.toFinset)) := priorTripleMeasure hN p hp
  have hsing : ∀ u z s, ρ {(u, (z, s))} = p s.1 * s.1 (snocSeq hN u z) :=
    priorTripleMeasure_sing hN p hp
  have hfst : ∀ u, ρ.fst {u} = prefixPMF hN (mixtureJointPMF p) u :=
    priorTripleMeasure_fst hN p hp
  have _ : IsProbabilityMeasure ρ := ⟨by
    change ((priorSupportJointPMF p hp).toMeasure.map _) Set.univ = 1
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ]
    simp⟩
  have hck_fst : ∀ {u}, ρ.fst {u} ≠ 0 →
      (ρ.condKernel u).fst = (mixturePredictor hN p u).toMeasure := fun {u} hu ↦ by
    ext E _
    rw [← Set.Finite.coe_toFinset (Set.toFinite E), ← sum_measure_singleton,
      ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Measure.fst_apply (measurableSet_singleton z)]
    have hpre : Prod.fst ⁻¹' ({z} : Set Y) = ⋃ s : hp.toFinset, {(z, s)} := by
      ext ⟨z', s'⟩; simp [eq_comm]
    have hdisj : Pairwise fun s₁ s₂ : hp.toFinset ↦ Disjoint ({(z, s₁)} : Set _) {(z, s₂)} :=
      fun _ _ hs ↦ Set.disjoint_singleton.mpr fun h ↦ hs (congrArg Prod.snd h)
    rw [hpre, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
    have hpre_ne : prefixPMF hN (mixtureJointPMF p) u ≠ 0 := by rwa [← hfst u]
    have hck : ∀ s : hp.toFinset, ρ.condKernel u {(z, s)} =
        (ρ.fst {u})⁻¹ * (p s.1 * s.1 (snocSeq hN u z)) := fun s ↦ by
      rw [Measure.condKernel_apply_of_ne_zero hu, Set.singleton_prod_singleton, hsing]
    simp_rw [hck, ← Finset.mul_sum,
      Finset.sum_coe_sort hp.toFinset (fun P ↦ p P * P (snocSeq hN u z)),
      ← mixtureJointPMF_apply_eq_sum p hp,
      PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), mixturePredictor_def,
      modelCondKernel_def]
    rw [hfst u, dite_eq_right (fun h ↦ False.elim (hpre_ne h)), PMF.ofFintype_apply,
      condProb_def, batchPrefix_snocSeq,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hpre_ne (PMF.apply_ne_top _ _)),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), div_eq_mul_inv, mul_comm]
  have hck_snd : ∀ {u} (s : hp.toFinset), ρ.fst {u} ≠ 0 →
      (ρ.condKernel u).snd {s} = (ρ.fst {u})⁻¹ * (p s.1 * prefixPMF hN s.1 u) := fun {u} s hu ↦ by
    rw [Measure.snd_apply (measurableSet_singleton s)]
    have hpre : Prod.snd ⁻¹' ({s} : Set hp.toFinset) = ⋃ z : Y, {(z, s)} := by
      ext ⟨z', s'⟩; simp [eq_comm]
    have hdisj : Pairwise fun z₁ z₂ : Y ↦ Disjoint ({(z₁, s)} : Set _) {(z₂, s)} :=
      fun _ _ hz ↦ Set.disjoint_singleton.mpr fun h ↦ hz (congrArg Prod.fst h)
    rw [hpre, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _), tsum_fintype]
    have hck : ∀ z : Y, ρ.condKernel u {(z, s)} =
        (ρ.fst {u})⁻¹ * (p s.1 * s.1 (snocSeq hN u z)) := fun z ↦ by
      rw [Measure.condKernel_apply_of_ne_zero hu, Set.singleton_prod_singleton, hsing]
    simp_rw [hck, ← Finset.mul_sum, prefixPMF_apply_eq_sum]
  have hdef : priorCondMutualInfo hN p =
      ∑ u : Fin (N - 1) → Y, klDiv (ρ.condKernel u) ((ρ.condKernel u).fst.prod
        (ρ.condKernel u).snd) * ρ.fst {u} := by
    rw [priorCondMutualInfo_of_finite hN p hp, condMutualInfoRV_def]
    change (∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst) = _
    rw [lintegral_fintype]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [mutualInfo_def]
  have hac : ∀ {u : Fin (N - 1) → Y}, ρ.fst {u} ≠ 0 →
      ρ.condKernel u ≪ (ρ.condKernel u).fst.prod (ρ.condKernel u).snd := fun {u} hfu ↦ by
    rw [hck_fst hfu]
    refine Measure.AbsolutelyContinuous.mk fun E _ hE0 ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite E), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨z, s⟩ hq ↦ ?_
    have hp0 := measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite E).mem_toFinset.mp hq)) hE0
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), hck_snd s hfu,
      mul_eq_zero] at hp0
    rw [Measure.condKernel_apply_of_ne_zero hfu, Set.singleton_prod_singleton, hsing]
    rcases hp0 with hQ0 | hmul0
    · by_contra hne
      have h1 := (mul_ne_zero_iff.mp hne).2
      have hQne := mixturePredictor_ne_zero_of_support hN hp
        (mul_ne_zero_iff.mp h1).1 (mul_ne_zero_iff.mp h1).2
      rw [batchPrefix_snocSeq, testOutcome_snocSeq] at hQne; exact hQne hQ0
    · rcases mul_eq_zero.mp hmul0 with hinv | hmul
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      · rcases mul_eq_zero.mp hmul with hp0' | hpre0
        · simp [hp0']
        · have hsy0 : s.1 (snocSeq hN u z) = 0 := by
            by_contra hne; exact prefixPMF_ne_zero_of_ne_zero hN hne (by simpa using hpre0)
          simp [hsy0]
  let F : (Fin (N - 1) → Y) → ℝ := fun u ↦ ∑ z : Y, ∑ s : hp.toFinset,
    (p s.1).toReal * ((s.1 (snocSeq hN u z)).toReal * Real.log (condProb hN s.1 (snocSeq hN u z) /
      (mixturePredictor hN p u z).toReal))
  have hF_eq : ∀ {u} (hfu : ρ.fst {u} ≠ 0), F u = (klDiv (ρ.condKernel u)
      ((ρ.condKernel u).fst.prod (ρ.condKernel u).snd)).toReal * (ρ.fst {u}).toReal :=
    fun {u} hfu ↦ by
    have _ : IsProbabilityMeasure (ρ.condKernel u) := IsMarkovKernel.isProbabilityMeasure u
    rw [toReal_klDiv_of_measure_eq (hac hfu) (by simp), integral_fintype Integrable.of_finite,
      Fintype.sum_prod_type, Finset.sum_mul, hck_fst hfu]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hck : ρ.condKernel u {(z, s)} = (ρ.fst {u})⁻¹ * (p s.1 * s.1 (snocSeq hN u z)) := by
      rw [Measure.condKernel_apply_of_ne_zero hfu, Set.singleton_prod_singleton, hsing]
    by_cases hps : p s.1 = 0; · simp [Measure.real, hck, hps]
    by_cases hsy : s.1 (snocSeq hN u z) = 0; · simp [Measure.real, hck, hsy]
    have hpre_ne : prefixPMF hN s.1 u ≠ 0 := by
      have h1 := prefixPMF_ne_zero_of_ne_zero hN hsy; rwa [batchPrefix_snocSeq] at h1
    have hQne : mixturePredictor hN p u z ≠ 0 := by
      have h1 := mixturePredictor_ne_zero_of_support hN hp hps hsy
      rwa [batchPrefix_snocSeq, testOutcome_snocSeq] at h1
    have hprod_s : ((mixturePredictor hN p u).toMeasure.prod (ρ.condKernel u).snd) {(z, s)} =
        (mixturePredictor hN p u) z * (ρ.condKernel u).snd {s} := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
    have hprod_ne : ((mixturePredictor hN p u).toMeasure.prod (ρ.condKernel u).snd) {(z, s)} ≠ 0 :=
      hprod_s ▸ (hck_snd s hfu).symm ▸ mul_ne_zero hQne
        (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (mul_ne_zero hps hpre_ne))
    simp only [smul_eq_mul, Measure.real, llr_def]
    rw [Measure.rnDeriv_eq_measure_singleton_div hprod_ne (measure_ne_top _ _), hprod_s, hck,
      hck_snd s hfu]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hfu_ne := (ENNReal.toReal_pos hfu (measure_ne_top _ _)).ne'
    have hps_ne := (ENNReal.toReal_pos hps (PMF.apply_ne_top _ _)).ne'
    have hpre_ne' := (ENNReal.toReal_pos hpre_ne (PMF.apply_ne_top _ _)).ne'
    have hQ_ne' := (ENNReal.toReal_pos hQne (PMF.apply_ne_top _ _)).ne'
    rw [condProb_def, batchPrefix_snocSeq,
      show (ρ.fst {u}).toReal⁻¹ * ((p s.1).toReal * (s.1 (snocSeq hN u z)).toReal) /
          ((mixturePredictor hN p u z).toReal * ((ρ.fst {u}).toReal⁻¹ *
            ((p s.1).toReal * (prefixPMF hN s.1 u).toReal))) =
          (s.1 (snocSeq hN u z)).toReal / (prefixPMF hN s.1 u).toReal /
            (mixturePredictor hN p u z).toReal from by
        field_simp [hfu_ne, hps_ne, hpre_ne', hQ_ne']]
    field_simp [hfu_ne]
  have hsnoc0 : ∀ {u}, ρ.fst {u} = 0 → ∀ z (s : hp.toFinset), p s.1 * s.1 (snocSeq hN u z) = 0 :=
    fun {u} hfu z s ↦ by
    by_contra hne
    have hpre : prefixPMF hN (mixtureJointPMF p) u = 0 := by rwa [← hfst u]
    have hmix0 : mixtureJointPMF p (snocSeq hN u z) = 0 := by
      by_contra h; exact prefixPMF_ne_zero_of_ne_zero hN h (by simpa using hpre)
    rw [mixtureJointPMF_apply_eq_sum p hp] at hmix0
    exact hne (Finset.sum_eq_zero_iff.mp hmix0 s.1 s.2)
  rw [hdef, priorExpectation_eq_sum p hp,
    ← Finset.sum_coe_sort hp.toFinset (fun P ↦ p P * condKLDiv hN P (mixturePredictor hN p))]
  have hlhs : ∀ s : hp.toFinset, p s.1 * condKLDiv hN s.1 (mixturePredictor hN p) =
      ENNReal.ofReal (∑ y : Fin N → Y, (p s.1).toReal * ((s.1 y).toReal * Real.log
        (condProb hN s.1 y /
          (mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal))) :=
    fun s ↦ by
    by_cases hps : p s.1 = 0; · simp [hps]
    rw [condKLDiv_eq_ofReal_sum hN (fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hp hps hy),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Finset.mul_sum]
  have hrhs : ∀ u, klDiv (ρ.condKernel u) ((ρ.condKernel u).fst.prod (ρ.condKernel u).snd) *
      ρ.fst {u} = ENNReal.ofReal (F u) := fun u ↦ by
    by_cases hfu : ρ.fst {u} = 0
    · simp only [hfu, mul_zero]; symm; rw [ENNReal.ofReal_eq_zero]
      exact le_of_eq (Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        rcases mul_eq_zero.mp (hsnoc0 hfu z s) with h | h <;> simp [h])
    · rw [hF_eq hfu, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (klDiv_ne_top (hac hfu) Integrable.of_finite),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hn1 : ∀ u ∈ (Finset.univ : Finset (Fin (N - 1) → Y)), 0 ≤ F u := fun u _ ↦ by
    by_cases hfu : ρ.fst {u} = 0
    · exact ge_of_eq (Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        rcases mul_eq_zero.mp (hsnoc0 hfu z s) with h | h <;> simp [h])
    · rw [hF_eq hfu]; exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hn2 : ∀ s ∈ (Finset.univ : Finset hp.toFinset), 0 ≤ ∑ y : Fin N → Y, (p s.1).toReal *
      ((s.1 y).toReal * Real.log (condProb hN s.1 y /
        (mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal)) := fun s _ ↦ by
    by_cases hps : p s.1 = 0; · simp [hps]
    rw [← Finset.mul_sum]; exact mul_nonneg ENNReal.toReal_nonneg
      (sum_condProb_log_nonneg hN s.1 fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hp hps hy)
  simp_rw [hrhs, hlhs]; rw [← ENNReal.ofReal_sum_of_nonneg hn1, ← ENNReal.ofReal_sum_of_nonneg hn2]
  congr 1; dsimp only [F]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type]
  simp_rw [seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq]

/-- **Variational optimality of the Bayesian mixture predictor**: for any finitely supported prior
`p` and any conditional predictor `Q`,
$I_\pi(Y_N; \Phi \mid Y^{N-1}) \le E_\pi[D_{c,N}(P_\phi \Vert Q)]$
(`arXiv:2405.07252v1`, eqs. 17-22, `main.tex:292-328`). -/
theorem priorExpectation_condKLDiv_ge [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite)
    (Q : (Fin (N - 1) → Y) → PMF Y) :
    priorCondMutualInfo hN p ≤ priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) := by
  rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv hN p hp]
  classical
  by_cases hQ : ∀ s : hp.toFinset, p s.1 ≠ 0 →
      ∀ y : Fin N → Y, s.1 y ≠ 0 → Q (batchPrefix hN y) (testOutcome hN y) ≠ 0
  · have hsupp : ∀ P ∈ hp.toFinset, p P ≠ 0 :=
      fun P hP ↦ (PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp hP)
    have hL_ne := priorExpectation_mix_ne_top hN hp
    have hR_ne : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) ≠ ∞ :=
      priorExpectation_ne_top_of_forall hp fun P hP ↦
        (condKLDiv_eq_ofReal_sum hN (hQ ⟨P, hP⟩ (hsupp P hP))).symm ▸ ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_le_toReal hL_ne hR_ne, ← sub_nonneg,
      priorExpectation_eq_sum p hp, priorExpectation_eq_sum p hp,
      ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p P)
        ((condKLDiv_eq_ofReal_sum hN (hQ ⟨P, hP⟩ (hsupp P hP))).symm ▸ ENNReal.ofReal_ne_top)),
      ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p P)
        ((condKLDiv_eq_ofReal_sum hN (fun _ hy ↦
          mixturePredictor_ne_zero_of_support hN hp (hsupp P hP) hy)).symm ▸
          ENNReal.ofReal_ne_top)),
      ← Finset.sum_sub_distrib]
    have h1 : ∀ P ∈ hp.toFinset, (p P * condKLDiv hN P Q).toReal -
          (p P * condKLDiv hN P (mixturePredictor hN p)).toReal =
        (p P).toReal * ∑ y : Fin N → Y, (P y).toReal * Real.log
          ((mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal /
            (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := fun P hP ↦ by
      have hP0 := hsupp P hP
      have hQs := hQ ⟨P, hP⟩ hP0
      have hms : ∀ y : Fin N → Y, P y ≠ 0 →
          mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 :=
        fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hp hP0 hy
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, condKLDiv_eq_ofReal_sum hN hQs,
        condKLDiv_eq_ofReal_sum hN hms, ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P hQs),
        ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P hms), ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hPy : P y = 0; · simp [hPy]
      have hcp := condProb_pos_of_ne_zero hN hPy
      have hQp := ENNReal.toReal_pos (hQs y hPy) (PMF.apply_ne_top _ _)
      have hmp := ENNReal.toReal_pos (hms y hPy) (PMF.apply_ne_top _ _)
      rw [← mul_sub, Real.log_div hcp.ne' hQp.ne', Real.log_div hcp.ne' hmp.ne',
        Real.log_div hmp.ne' hQp.ne']; ring
    rw [Finset.sum_congr rfl h1]
    simp_rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type,
      seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hpre : prefixPMF hN (mixtureJointPMF p) u = 0
    · have hPz : ∀ P ∈ hp.toFinset, ∀ z, (p P).toReal * (P (snocSeq hN u z)).toReal = 0 :=
        fun P hP z ↦ by
        by_contra hne
        have hmul : p P * P (snocSeq hN u z) ≠ 0 := fun h0 ↦
          hne (by rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero])
        have hmix : mixtureJointPMF p (snocSeq hN u z) ≠ 0 := by
          rw [mixtureJointPMF_apply_eq_sum p hp]
          exact fun hs ↦ hmul (Finset.sum_eq_zero_iff.mp hs P hP)
        exact prefixPMF_ne_zero_of_ne_zero hN hmix (by simpa using hpre)
      exact ge_of_eq (Finset.sum_eq_zero fun P hP ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [← mul_assoc, hPz P hP z, zero_mul])
    · have hpre_real := (ENNReal.toReal_pos hpre (PMF.apply_ne_top _ _)).ne'
      rw [Finset.sum_comm]
      have heq : ∑ z : Y, ∑ P ∈ hp.toFinset, (p P).toReal * ((P (snocSeq hN u z)).toReal *
            Real.log ((mixturePredictor hN p u z).toReal / (Q u z).toReal)) =
          (prefixPMF hN (mixtureJointPMF p) u).toReal * discreteKLDiv
            (fun z ↦ (mixturePredictor hN p u z).toReal) (fun z ↦ (Q u z).toReal) := by
        rw [discreteKLDiv_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        congr 1
        rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hN hpre,
          condProb_def, batchPrefix_snocSeq, mul_div_cancel₀ _ hpre_real,
          mixtureJointPMF_apply_eq_sum p hp, ENNReal.toReal_sum
            (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        exact Finset.sum_congr rfl fun P _ ↦ ENNReal.toReal_mul.symm
      rw [heq]
      refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
        (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one _) (PMF.sum_toReal_eq_one _)
        fun z hQz ↦ ?_)
      have hQz0 : Q u z = 0 := by
        by_contra hne; exact ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩ hQz
      have hmix0 : mixtureJointPMF p (snocSeq hN u z) = 0 := by
        rw [mixtureJointPMF_apply_eq_sum p hp]
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        have hPz : P (snocSeq hN u z) = 0 := by
          by_contra hne
          have hq := hQ ⟨P, hP⟩ (hsupp P hP) (snocSeq hN u z) hne
          simp only [batchPrefix_snocSeq, testOutcome_snocSeq] at hq; exact hq hQz0
        simp [hPz]
      rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hN hpre,
        condProb_def, batchPrefix_snocSeq, hmix0, ENNReal.toReal_zero, zero_div]
  · push Not at hQ
    obtain ⟨s₀, hp0, y₀, hy0, hQ0⟩ := hQ
    have htop : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) = ∞ := by
      rw [priorExpectation_eq_sum p hp, ← top_le_iff]
      exact (ENNReal.mul_eq_top.mpr
          (Or.inl ⟨hp0, condKLDiv_eq_top_of_not_ac hN hy0 hQ0⟩)).symm.le.trans
        (Finset.single_le_sum (f := fun P ↦ p P * condKLDiv hN P Q) (fun _ _ ↦ zero_le) s₀.2)
    rw [htop]; exact le_top

/-- **Universal mixture predictor optimality**: for any finitely supported prior `p`,
`mixturePredictor hN p` attains `regretObjective hN Θ p` and minimizes the expected worst-case
regret over all predictive kernels `Q` (`arXiv:2405.07252v1`, Theorem 1, `main.tex:220`). -/
theorem thmFirst_universal_predictor [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {Θ : Set (PMF (Fin N → Y))}
    {p : PMF (PMF (Fin N → Y))} (hp : p.support.Finite) :
    ((priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) : EReal) -
      (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) =
        regretObjective hN Θ p) ∧
    ∀ Q : (Fin (N - 1) → Y) → PMF Y,
      regretObjective hN Θ p ≤
        (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) : EReal) -
          (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) :=
  ⟨by rw [regretObjective_def, priorCondMutualInfo_eq_priorExpectation_condKLDiv hN p hp],
   fun Q ↦ by
    rw [regretObjective_def]
    exact EReal.sub_le_sub
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (priorExpectation_condKLDiv_ge hN p hp Q)) le_rfl⟩

end MixtureOptimality

section MinimaxTheorem

variable {Y : Type*}

private lemma batchRegret_eq_condKLDiv_sub_condSetDiv [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (P_φ : PMF (Fin N → Y)) (Θ : Set (PMF (Fin N → Y)))
    (hΘ : Θ.Nonempty) (Q : (Fin (N - 1) → Y) → PMF Y) :
    (⨆ P_θ ∈ Θ, batchRegret hN P_φ P_θ Q) =
      (condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal) := by
  refine le_antisymm (iSup₂_le fun P_θ hθ ↦ ?_) ?_
  · rw [batchRegret_def]
    exact EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (condSetDiv_le_of_mem hN P_φ hθ))
  · by_cases htopQ : condKLDiv hN P_φ Q = ∞
    · by_cases htopS : condSetDiv hN P_φ Θ = ∞
      · obtain ⟨P_θ, hθ⟩ := hΘ
        have htopθ := top_le_iff.mp (htopS.symm.le.trans (condSetDiv_le_of_mem hN P_φ hθ))
        rw [htopQ, htopS, EReal.coe_ennreal_top]
        exact le_iSup₂_of_le P_θ hθ (by rw [batchRegret_def, htopQ, htopθ, EReal.coe_ennreal_top])
      · rw [htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using htopS)]
        obtain ⟨P_θ, hθ, hfin⟩ : ∃ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ ≠ ∞ := by
          by_contra hnone; push Not at hnone
          exact htopS (top_le_iff.mp (le_iInf₂ fun P_θ hθ ↦ (hnone P_θ hθ).ge))
        exact le_iSup₂_of_le P_θ hθ (by
          rw [batchRegret_def, htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hfin)])
    · by_cases htopS : condSetDiv hN P_φ Θ = ∞
      · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
      · rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub]
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd hc (not_lt_of_ge le_top)
        | coe r =>
          set ε : ℝ := (condKLDiv hN P_φ Q).toReal - (condSetDiv hN P_φ Θ).toReal - r
          have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
          have hlt := ENNReal.lt_add_right htopS (ENNReal.ofReal_pos.mpr hε).ne'
          obtain ⟨P_θ, hθ, hPθ⟩ : ∃ P_θ ∈ Θ,
              condKLDivModel hN P_φ P_θ < condSetDiv hN P_φ Θ + ENNReal.ofReal ε := by
            by_contra hnone; push Not at hnone
            exact hlt.not_ge (le_iInf₂ fun P_θ hθ ↦ hnone P_θ hθ)
          refine le_trans ?_ (le_iSup₂_of_le P_θ hθ le_rfl)
          rw [batchRegret_def, ← EReal.coe_ennreal_toReal htopQ,
            ← EReal.coe_ennreal_toReal hPθ.ne_top, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          have h1 := ENNReal.toReal_strict_mono
            (ENNReal.add_ne_top.mpr ⟨htopS, ENNReal.ofReal_ne_top⟩) hPθ
          rw [ENNReal.toReal_add htopS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
          linarith

private lemma priorExpectation_sub_le_iSup_of_isFinPriorOn [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {Φ : Set (PMF (Fin N → Y))}
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p)
    (Q : (Fin (N - 1) → Y) → PMF Y) (Θ : Set (PMF (Fin N → Y))) :
    (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) : EReal) -
      (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) ≤
      ⨆ P_φ ∈ Φ, ((condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal)) := by
  by_cases htopS : priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) = ∞
  · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hS_fin : ∀ P ∈ hp.1.toFinset, p P ≠ 0 → condSetDiv hN P Θ ≠ ∞ := fun P hP hpne hinf ↦ by
    apply htopS; rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
    exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hpne, hinf⟩)).symm.le.trans
      (Finset.single_le_sum (f := fun P' ↦ p P' * condSetDiv hN P' Θ) (fun _ _ ↦ zero_le) hP)
  by_cases htopQ : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) = ∞
  · rw [priorExpectation_eq_sum p hp.1] at htopQ
    obtain ⟨P₀, hP₀, hP₀_top⟩ : ∃ P₀ ∈ hp.1.toFinset, p P₀ * condKLDiv hN P₀ Q = ∞ := by
      by_contra hnone; push Not at hnone
      exact (ENNReal.sum_lt_top.mpr fun P hP ↦ lt_top_iff_ne_top.mpr (hnone P hP)).ne htopQ
    have hp0 : p P₀ ≠ 0 := fun h0 ↦ by simp [h0] at hP₀_top
    have hQ0_top : condKLDiv hN P₀ Q = ∞ := by
      by_contra hfin; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hfin hP₀_top
    refine le_iSup₂_of_le P₀ (hp.2 (hp.1.mem_toFinset.mp hP₀)) ?_
    rw [hQ0_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hS_fin P₀ hP₀ hp0)]
    exact le_top
  have hQ_fin : ∀ P ∈ hp.1.toFinset, p P ≠ 0 → condKLDiv hN P Q ≠ ∞ := fun P hP hpne hinf ↦ by
    apply htopQ; rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
    exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hpne, hinf⟩)).symm.le.trans
      (Finset.single_le_sum (f := fun P' ↦ p P' * condKLDiv hN P' Q) (fun _ _ ↦ zero_le) hP)
  set M : EReal := ⨆ P_φ ∈ Φ, ((condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal))
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  obtain ⟨P₁, hP₁⟩ := p.support_nonempty
  have hp1_ne : p P₁ ≠ 0 := (PMF.mem_support_iff _ _).mp hP₁
  have hM_bot : M ≠ ⊥ := by
    have hle : ((condKLDiv hN P₁ Q : EReal) - (condSetDiv hN P₁ Θ : EReal)) ≤ M :=
      le_iSup₂_of_le P₁ (hp.2 hP₁) le_rfl
    rw [← EReal.coe_ennreal_toReal (hQ_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1_ne),
      ← EReal.coe_ennreal_toReal (hS_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1_ne),
      ← EReal.coe_sub] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub,
    ← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff,
    priorExpectation_eq_sum p hp.1, priorExpectation_eq_sum p hp.1,
    ENNReal.toReal_sum (fun P hP ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hQ_fin P hP ((PMF.mem_support_iff _ _).mp
        (hp.1.mem_toFinset.mp hP)))),
    ENNReal.toReal_sum (fun P hP ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hS_fin P hP ((PMF.mem_support_iff _ _).mp
        (hp.1.mem_toFinset.mp hP)))),
    ← Finset.sum_sub_distrib]
  simp_rw [ENNReal.toReal_mul, ← mul_sub]
  calc ∑ P ∈ hp.1.toFinset, (p P).toReal * ((condKLDiv hN P Q).toReal - (condSetDiv hN P Θ).toReal)
      ≤ ∑ P ∈ hp.1.toFinset, (p P).toReal * M.toReal := by
        refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hp0 := (PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP)
        have h1 : ((condKLDiv hN P Q : EReal) - (condSetDiv hN P Θ : EReal)) ≤ (M.toReal : EReal) :=
          (le_iSup₂_of_le P (hp.2 (hp.1.mem_toFinset.mp hP)) le_rfl).trans_eq
            (EReal.coe_toReal hM_top hM_bot).symm
        rwa [← EReal.coe_ennreal_toReal (hQ_fin P hP hp0),
          ← EReal.coe_ennreal_toReal (hS_fin P hP hp0), ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at h1
    _ = M.toReal := by rw [← Finset.sum_mul, sum_prior_toReal_eq_one hp.1, one_mul]

private lemma mix_uniform_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ}
    (Q : (Fin (N - 1) → Y) → PMF Y) {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ + (1 - δ) = 1)
    (u : Fin (N - 1) → Y) (z : Y) :
    ((PMF.uniformFintype Y).mix hδ1 (Q u)) z ≠ 0 := by
  simp only [PMF.mix_apply, PMF.uniformFintype_apply]
  exact (add_pos_of_pos_of_nonneg (ENNReal.mul_pos (ENNReal.coe_pos.mpr hδ0).ne'
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) zero_le).ne'

private lemma condKLDiv_mix_uniform_le [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF (Fin N → Y)) (Q : (Fin (N - 1) → Y) → PMF Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hQ : ∀ y : Fin N → Y, P y ≠ 0 → Q (batchPrefix hN y) (testOutcome hN y) ≠ 0) :
    let δ₀ : ℝ≥0 := ⟨δ, hδ0.le⟩
    have hδ_sum : δ₀ + (1 - δ₀) = 1 := by
      ext; exact (congrArg (δ + ·) (NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le))).trans
        (add_sub_cancel _ _)
    let Qδ : (Fin (N - 1) → Y) → PMF Y := fun u ↦ (PMF.uniformFintype Y).mix hδ_sum (Q u)
    (condKLDiv hN P Qδ).toReal ≤ (condKLDiv hN P Q).toReal - Real.log (1 - δ) := by
  intro δ₀ hδ_sum Qδ
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ₀_pos : 0 < δ₀ := Subtype.coe_lt_coe.mp hδ0
  have hQδ : ∀ y : Fin N → Y, P y ≠ 0 → Qδ (batchPrefix hN y) (testOutcome hN y) ≠ 0 :=
    fun y _ ↦ mix_uniform_ne_zero Q hδ₀_pos hδ_sum _ _
  rw [condKLDiv_eq_ofReal_sum hN hQδ, condKLDiv_eq_ofReal_sum hN hQ,
    ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P hQδ),
    ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P hQ)]
  have hterm : ∀ y : Fin N → Y, (P y).toReal *
      Real.log (condProb hN P y / (Qδ (batchPrefix hN y) (testOutcome hN y)).toReal) ≤
      (P y).toReal * Real.log (condProb hN P y / (Q (batchPrefix hN y) (testOutcome hN y)).toReal) -
        (P y).toReal * Real.log (1 - δ) := fun y ↦ by
    by_cases hPy : P y = 0; · simp [hPy]
    have hcp := condProb_pos_of_ne_zero hN hPy
    have hQp := ENNReal.toReal_pos (hQ y hPy) (PMF.apply_ne_top _ _)
    have hQδp := ENNReal.toReal_pos (hQδ y hPy) (PMF.apply_ne_top _ _)
    have hge : (Q (batchPrefix hN y) (testOutcome hN y)).toReal * (1 - δ) ≤
        (Qδ (batchPrefix hN y) (testOutcome hN y)).toReal := by
      simp only [Qδ, PMF.mix_apply]
      have hle : ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * Q (batchPrefix hN y) (testOutcome hN y) ≤
          (δ₀ : ℝ≥0∞) * PMF.uniformFintype Y (testOutcome hN y) +
            ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * Q (batchPrefix hN y) (testOutcome hN y) := le_add_self
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _),
         ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)⟩) hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le),
        mul_comm] at htoReal
    have hdiv : condProb hN P y / (Qδ (batchPrefix hN y) (testOutcome hN y)).toReal ≤
        (condProb hN P y / (Q (batchPrefix hN y) (testOutcome hN y)).toReal) / (1 - δ) := by
      rw [div_div, div_le_div_iff₀ hQδp (mul_pos hQp h1δ)]
      exact mul_le_mul_of_nonneg_left hge hcp.le
    have hlog_le := (Real.log_le_log (div_pos hcp hQδp) hdiv).trans_eq
      (Real.log_div (div_pos hcp hQp).ne' h1δ.ne')
    calc (P y).toReal * Real.log (condProb hN P y /
          (Qδ (batchPrefix hN y) (testOutcome hN y)).toReal)
        ≤ (P y).toReal * (Real.log (condProb hN P y /
            (Q (batchPrefix hN y) (testOutcome hN y)).toReal) - Real.log (1 - δ)) :=
          mul_le_mul_of_nonneg_left hlog_le ENNReal.toReal_nonneg
      _ = _ := by ring
  calc ∑ y : Fin N → Y, (P y).toReal *
          Real.log (condProb hN P y / (Qδ (batchPrefix hN y) (testOutcome hN y)).toReal)
      ≤ ∑ y : Fin N → Y, ((P y).toReal * Real.log (condProb hN P y /
            (Q (batchPrefix hN y) (testOutcome hN y)).toReal) - (P y).toReal * Real.log (1 - δ)) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma exists_minimax_upper_bound [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {Θ Φ : Set (PMF (Fin N → Y))}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxBatchRegret hN Θ Φ ≤
      ⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), regretObjective hN Θ p := by
  classical
  let E := (PMF (Fin N → Y)) →₀ ℝ
  let _ : TopologicalSpace E := moduleTopology ℝ E
  have _ : IsModuleTopology ℝ E := ⟨rfl⟩
  have _ : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let F := (Fin (N - 1) → Y) → (Y → ℝ)
  let Φfin : Set (PMF (Fin N → Y)) := {P_φ ∈ Φ | condSetDiv hN P_φ Θ ≠ ∞}
  let mass : E →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
  have hmass : ∀ x : E, mass x = x.sum fun _ r ↦ r := fun x ↦ by
    rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  let X : Set E :=
    {x : E | (∀ P, 0 ≤ x P) ∧ mass x = 1 ∧ (x.support : Set (PMF (Fin N → Y))) ⊆ Φfin}
  have hX_conv : Convex ℝ X := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
    ⟨fun P ↦ add_nonneg (mul_nonneg ha (hx₁.1 P)) (mul_nonneg hb (hx₂.1 P)),
     by rw [map_add, map_smul, map_smul, hx₁.2.1, hx₂.2.1, smul_eq_mul, smul_eq_mul,
       mul_one, mul_one, hab],
     fun P hP ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply] at hP
      change a * x₁ P + b * x₂ P ≠ 0 at hP
      by_cases h1 : x₁ P = 0
      · exact hx₂.2.2 (Finsupp.mem_support_iff.mpr fun h2 ↦ hP (by simp [h1, h2]))
      · exact hx₁.2.2 (Finsupp.mem_support_iff.mpr h1)⟩
  have hprior_of_X : ∀ x ∈ X, ∃ p : PMF (PMF (Fin N → Y)),
      IsFinPriorOn Φfin p ∧ (∀ P, (p P).toReal = x P) ∧ (∀ P, p P = 0 ↔ x P = 0) := by
    intro x hx
    have hsum1 : ∑' P : PMF (Fin N → Y), ENNReal.ofReal (x P) = 1 := by
      rw [tsum_eq_sum (s := x.support) fun P hP ↦ by simp [Finsupp.notMem_support_iff.mp hP],
        ← ENNReal.ofReal_sum_of_nonneg (fun P _ ↦ hx.1 P)]
      change ENNReal.ofReal (x.sum fun _ r ↦ r) = 1
      rw [← hmass, hx.2.1, ENNReal.ofReal_one]
    let p : PMF (PMF (Fin N → Y)) :=
      ⟨fun P ↦ ENNReal.ofReal (x P), CompleteLattice.summable.hasSum_iff.mpr hsum1⟩
    refine ⟨p, ⟨x.support.finite_toSet.subset fun P hP ↦ Finset.mem_coe.mpr
      (Finsupp.mem_support_iff.mpr fun h0 ↦ (PMF.mem_support_iff _ _).mp hP
        (show ENNReal.ofReal (x P) = 0 by simp [h0])),
      fun P hP ↦ hx.2.2 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h0 ↦
        (PMF.mem_support_iff _ _).mp hP (show ENNReal.ofReal (x P) = 0 by simp [h0])))⟩,
      fun P ↦ ENNReal.toReal_ofReal (hx.1 P),
      fun P ↦ (ENNReal.ofReal_eq_zero.trans ⟨fun h ↦ le_antisymm h (hx.1 P), fun h ↦ h.le⟩)⟩
  have hmain_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      minimaxBatchRegret hN Θ Φ ≤
        (⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), regretObjective hN Θ p) +
          ((-Real.log (1 - δ) : ℝ) : EReal) := by
    intro δ hδ0 hδ1
    let ε : ℝ := δ / (Fintype.card Y : ℝ)
    have hε : 0 < ε := div_pos hδ0 (Nat.cast_pos.mpr Fintype.card_pos)
    let simplexYε : Set (Y → ℝ) := {q : Y → ℝ | (∀ z, ε ≤ q z) ∧ ∑ z : Y, q z = 1}
    let Yε : Set F := Set.pi Set.univ fun _ : Fin (N - 1) → Y ↦ simplexYε
    let predOf : F → (Fin (N - 1) → Y) → PMF Y := fun q u ↦
      if hq : q ∈ Yε then PMF.ofFintype (fun z ↦ ENNReal.ofReal (q u z)) (by
        have hqu := hq u (Set.mem_univ u)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hε.le.trans (hqu.1 z)),
          hqu.2, ENNReal.ofReal_one])
      else PMF.uniformFintype Y
    have hpredOf_apply : ∀ {q : F}, q ∈ Yε → ∀ u z, (predOf q u z).toReal = q u z :=
      fun {q} hq u z ↦ by
      dsimp only [predOf]
      rw [dite_eq_left hq, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (hε.le.trans ((hq u (Set.mem_univ u)).1 z))]
    have hpredOf_pos : ∀ {q : F}, q ∈ Yε → ∀ u z, 0 < q u z :=
      fun hq u z ↦ hε.trans_le ((hq u (Set.mem_univ u)).1 z)
    have hpredOf_ne : ∀ {q : F}, q ∈ Yε → ∀ u z, predOf q u z ≠ 0 := fun hq u z h0 ↦ by
      have h := congrArg ENNReal.toReal h0
      rw [hpredOf_apply hq, ENNReal.toReal_zero] at h; exact (hpredOf_pos hq u z).ne' h
    let ofPred : ((Fin (N - 1) → Y) → PMF Y) → F := fun Q u z ↦ (Q u z).toReal
    have hunifF_mem : ofPred (fun _ ↦ PMF.uniformFintype Y) ∈ Yε := fun u _ ↦ ⟨fun z ↦ by
      have hle : ε ≤ (Fintype.card Y : ℝ)⁻¹ := by
        dsimp only [ε]; rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hδ1.le
      simpa [ofPred, PMF.uniformFintype_apply] using hle, PMF.sum_toReal_eq_one _⟩
    have hYε_conv : Convex ℝ Yε := convex_pi fun _ _ q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ⟨fun z ↦ by
      calc ε = (a + b) * ε := by rw [hab, one_mul]
        _ ≤ a * q₁ z + b * q₂ z :=
          by nlinarith [mul_le_mul_of_nonneg_left (hq₁.1 z) ha,
            mul_le_mul_of_nonneg_left (hq₂.1 z) hb],
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq₁.2, hq₂.2, mul_one, hab]⟩
    have hYε_comp : IsCompact Yε := isCompact_univ_pi fun _ ↦
      IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        ((by rw [Set.ofPred_forall]; exact isClosed_iInter fun z ↦
          isClosed_le continuous_const (continuous_apply z) :
          IsClosed {q : Y → ℝ | ∀ z : Y, ε ≤ q z}).inter
          (isClosed_eq (continuousOn_univ.mp (continuousOn_sum Finset.univ _ fun z _ ↦
            (continuous_apply z).continuousOn)) continuous_const))
        (fun q hq z _ ↦ ⟨hε.le.trans (hq.1 z), (Finset.single_le_sum (f := q)
          (fun z' _ ↦ hε.le.trans (hq.1 z')) (Finset.mem_univ z)).trans_eq hq.2⟩)
    let phi : PMF (Fin N → Y) → F → ℝ := fun P q ↦
      if P ∈ Φfin then ∑ y : Fin N → Y, (P y).toReal *
        Real.log (condProb hN P y / q (batchPrefix hN y) (testOutcome hN y)) -
        (condSetDiv hN P Θ).toReal
      else 0
    have hphi_eq : ∀ {P : PMF (Fin N → Y)} (hP : P ∈ Φfin) {q : F} (hq : q ∈ Yε),
        (phi P q : EReal) = (condKLDiv hN P (predOf q) : EReal) - (condSetDiv hN P Θ : EReal) :=
      fun {P} hP {q} hq ↦ by
      have hdiv_fin := condKLDiv_eq_ofReal_sum hN (fun y _ ↦ hpredOf_ne hq _ _ :
        ∀ y, P y ≠ 0 → predOf q (batchPrefix hN y) (testOutcome hN y) ≠ 0)
      have hnonneg := sum_condProb_log_nonneg hN P (fun y _ ↦ hpredOf_ne hq _ _ :
        ∀ y, P y ≠ 0 → predOf q (batchPrefix hN y) (testOutcome hN y) ≠ 0)
      simp_rw [hpredOf_apply hq] at hdiv_fin hnonneg
      rw [← EReal.coe_ennreal_toReal (hdiv_fin ▸ ENNReal.ofReal_ne_top),
        ← EReal.coe_ennreal_toReal hP.2, ← EReal.coe_sub, hdiv_fin,
        ENNReal.toReal_ofReal hnonneg]
      simp [phi, hP]
    let L : E → F → ℝ := fun x q ↦ -(x.sum fun P r ↦ r * phi P q)
    have hL_lin : ∀ q, ∃ ℓ : E →ₗ[ℝ] ℝ, (fun x ↦ L x q) = ℓ := fun q ↦
      ⟨-(Finsupp.linearCombination ℝ (fun P ↦ phi P q)), by
        ext x; simp only [L, LinearMap.neg_apply, Finsupp.sum, neg_inj]; rfl⟩
    have hL_cont_x : ∀ q ∈ Yε, ContinuousOn (fun x ↦ L x q) X := fun q _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hL_lin q; rw [hℓ]
      exact (IsModuleTopology.continuous_of_linearMap ℓ).continuousOn
    have hL_conv : ∀ q ∈ Yε, ConvexOn ℝ X (fun x ↦ L x q) := fun q _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hL_lin q; rw [hℓ]; exact ℓ.convexOn hX_conv
    have hphi_conv_cont : ∀ P : PMF (Fin N → Y),
        ConvexOn ℝ Yε (fun q ↦ phi P q) ∧ ContinuousOn (fun q ↦ phi P q) Yε := fun P ↦ by
      by_cases hP : P ∈ Φfin
      · have hterm_conv : ∀ y : Fin N → Y, ConvexOn ℝ Yε (fun q : F ↦ (P y).toReal *
            Real.log (condProb hN P y / q (batchPrefix hN y) (testOutcome hN y))) := fun y ↦ by
          by_cases hPy : P y = 0
          · simp only [hPy, ENNReal.toReal_zero, zero_mul]; exact convexOn_const 0 hYε_conv
          have hcp := condProb_pos_of_ne_zero hN hPy
          have hconc_log : ConcaveOn ℝ Yε
              (fun q : F ↦ Real.log (q (batchPrefix hN y) (testOutcome hN y))) :=
            ⟨hYε_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ strictConcaveOn_log_Ioi.concaveOn.2
              (hpredOf_pos hq₁ _ _) (hpredOf_pos hq₂ _ _) ha hb hab⟩
          have hconv_neg : ConvexOn ℝ Yε (fun q : F ↦
              -((P y).toReal * Real.log (q (batchPrefix hN y) (testOutcome hN y)))) :=
            (ConcaveOn.smul ENNReal.toReal_nonneg hconc_log).neg
          have hsum_conv :=
            (convexOn_const ((P y).toReal * Real.log (condProb hN P y)) hYε_conv).add hconv_neg
          refine hsum_conv.congr fun q hq ↦ ?_
          change (P y).toReal * Real.log (condProb hN P y) +
              -((P y).toReal * Real.log (q (batchPrefix hN y) (testOutcome hN y))) = _
          rw [Real.log_div hcp.ne' (hpredOf_pos hq _ _).ne']; ring
        have hterm_cont : ∀ y : Fin N → Y, ContinuousOn (fun q : F ↦ (P y).toReal *
            Real.log (condProb hN P y / q (batchPrefix hN y) (testOutcome hN y))) Yε := fun y ↦ by
          by_cases hPy : P y = 0
          · simp only [hPy, ENNReal.toReal_zero, zero_mul]; exact continuousOn_const
          exact ContinuousOn.mul continuousOn_const (ContinuousOn.log
            (ContinuousOn.div continuousOn_const ((continuous_apply (testOutcome hN y)).comp
              (continuous_apply (batchPrefix hN y))).continuousOn
              fun q hq ↦ (hpredOf_pos hq _ _).ne') fun q hq ↦
              (div_pos (condProb_pos_of_ne_zero hN hPy) (hpredOf_pos hq _ _)).ne')
        have heq : (fun q ↦ phi P q) = fun q ↦ (∑ y : Fin N → Y, (P y).toReal *
            Real.log (condProb hN P y / q (batchPrefix hN y) (testOutcome hN y))) -
            (condSetDiv hN P Θ).toReal := by ext q; simp [phi, hP]
        exact ⟨heq ▸ (convexOn_sum hYε_conv Finset.univ _ fun y _ ↦ hterm_conv y).sub
          (concaveOn_const ((condSetDiv hN P Θ).toReal) hYε_conv),
          heq ▸ (continuousOn_sum Finset.univ _ fun y _ ↦ hterm_cont y).sub continuousOn_const⟩
      · simp only [phi, ite_eq_right_iff.mpr fun h ↦ False.elim (hP h)]
        exact ⟨convexOn_const 0 hYε_conv, continuousOn_const⟩
    have hL_cont_y : ∀ x ∈ X, ContinuousOn (fun q ↦ L x q) Yε := fun x _ ↦ by
      have heq : (fun q ↦ L x q) = fun q ↦ -(∑ P ∈ x.support, x P * phi P q) := by
        ext q; simp [L, Finsupp.sum]
      rw [heq]; exact (continuousOn_sum x.support _ fun P _ ↦
        continuousOn_const.mul (hphi_conv_cont P).2).neg
    have hL_conc : ∀ x ∈ X, ConcaveOn ℝ Yε (fun q ↦ L x q) := fun x hx ↦ by
      have heq : (fun q ↦ L x q) = fun q ↦ -(∑ P ∈ x.support, x P * phi P q) := by
        ext q; simp [L, Finsupp.sum]
      rw [heq]; exact (convexOn_sum hYε_conv x.support _ fun P _ ↦
        (hphi_conv_cont P).1.smul (hx.1 P)).neg
    have hsion_swap :
        (⨅ q ∈ Yε, ⨆ x ∈ X, (-L x q : EReal)) = ⨆ x ∈ X, ⨅ q ∈ Yε, (-L x q : EReal) := by
      have hneg := congrArg Neg.neg (Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
        ⟨_, hunifF_mem⟩ hYε_conv hYε_comp hL_cont_x hL_conv hL_cont_y hL_conc)
      simpa only [EReal.neg_iSup, EReal.neg_iInf] using hneg
    have hminimax_le : minimaxBatchRegret hN Θ Φ ≤ ⨅ q ∈ Yε, ⨆ x ∈ X, (-L x q : EReal) := by
      rw [minimaxBatchRegret_def]
      refine le_iInf₂ fun q hq ↦ iInf_le_of_le (predOf q) (iSup₂_le fun P_φ hφ ↦ ?_)
      rw [batchRegret_eq_condKLDiv_sub_condSetDiv hN P_φ Θ hΘ (predOf q)]
      by_cases hfin : condSetDiv hN P_φ Θ = ∞
      · rw [hfin, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
      have hPfin : P_φ ∈ Φfin := ⟨hφ, hfin⟩
      have hx : Finsupp.single P_φ (1 : ℝ) ∈ X := by
        refine ⟨fun P ↦ ?_, by simp [hmass], ?_⟩
        · rw [Finsupp.single_apply]; split_ifs <;> norm_num
        · rw [Finsupp.support_single P_φ one_ne_zero, Finset.coe_singleton,
            Set.singleton_subset_iff]
          exact hPfin
      refine le_trans ?_ (le_iSup₂_of_le (Finsupp.single P_φ 1) hx le_rfl)
      have hval : (-L (Finsupp.single P_φ (1 : ℝ)) q : EReal) = (phi P_φ q : EReal) := by
        simp [L]
      rw [hval, hphi_eq hPfin hq]
    have hmaximin_le : (⨆ x ∈ X, ⨅ q ∈ Yε, (-L x q : EReal)) ≤
        (⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), regretObjective hN Θ p) +
          ((-Real.log (1 - δ) : ℝ) : EReal) := by
      refine iSup₂_le fun x hx ↦ ?_
      obtain ⟨p, hp_fin, hp_real, hp_zero⟩ := hprior_of_X x hx
      have hpΦ : IsFinPriorOn Φ p := ⟨hp_fin.1, hp_fin.2.trans fun _ h ↦ h.1⟩
      have hQ_supp : ∀ P ∈ hp_fin.1.toFinset, ∀ y : Fin N → Y, P y ≠ 0 →
          mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 := fun P hP y hy ↦
        mixturePredictor_ne_zero_of_support hN hp_fin.1
          ((PMF.mem_support_iff _ _).mp (hp_fin.1.mem_toFinset.mp hP)) hy
      let δ₀ : ℝ≥0 := ⟨δ, hδ0.le⟩
      have hδ₀_pos : 0 < δ₀ := Subtype.coe_lt_coe.mp hδ0
      have hδ_sum : δ₀ + (1 - δ₀) = 1 := by
        ext; exact (congrArg (δ + ·) (NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le))).trans
          (add_sub_cancel _ _)
      let Qδ : (Fin (N - 1) → Y) → PMF Y := fun u ↦
        (PMF.uniformFintype Y).mix hδ_sum (mixturePredictor hN p u)
      have hqδ_mem : ofPred Qδ ∈ Yε := fun u _ ↦ ⟨fun z ↦ by
        simp only [ofPred, Qδ, PMF.mix_apply, PMF.uniformFintype_apply]
        have hle : (δ₀ : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ ≤
            (δ₀ : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ +
              ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * (mixturePredictor hN p u) z := le_self_add
        have htoReal : ((δ₀ : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹).toReal ≤
            ((δ₀ : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ +
              ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * (mixturePredictor hN p u) z).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr
              (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
             ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)⟩) hle
        rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← div_eq_mul_inv] at htoReal, PMF.sum_toReal_eq_one _⟩
      have hpred_qδ : predOf (ofPred Qδ) = Qδ := by
        ext u z
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          hpredOf_apply hqδ_mem]
      have hQδ_top : ∀ P, condKLDiv hN P Qδ ≠ ∞ := fun P ↦ by
        rw [condKLDiv_eq_ofReal_sum hN fun y _ ↦ mix_uniform_ne_zero _ hδ₀_pos hδ_sum _ _]
        exact ENNReal.ofReal_ne_top
      have hS_ne := priorExpectation_ne_top_of_forall hp_fin.1
        fun P hP ↦ (hp_fin.2 (hp_fin.1.mem_toFinset.mp hP)).2
      have hQ_ne := priorExpectation_ne_top_of_forall hp_fin.1 fun P _ ↦ hQδ_top P
      have hobj_eq : (-L x (ofPred Qδ) : EReal) =
          (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Qδ) : EReal) -
            (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) := by
        rw [← EReal.coe_ennreal_toReal hQ_ne, ← EReal.coe_ennreal_toReal hS_ne, ← EReal.coe_sub,
          ← EReal.coe_neg, EReal.coe_eq_coe_iff]
        have hsupp_sub : hp_fin.1.toFinset ⊆ x.support := fun P hP ↦
          Finsupp.mem_support_iff.mpr fun hx0 ↦
            ((PMF.mem_support_iff _ _).mp (hp_fin.1.mem_toFinset.mp hP)) ((hp_zero P).mpr hx0)
        have hsum_cast : ∀ (g : PMF (Fin N → Y) → ℝ≥0∞),
            (∀ P ∈ hp_fin.1.toFinset, g P ≠ ∞) →
            (priorExpectation p g).toReal = ∑ P ∈ x.support, x P * (g P).toReal := fun g hg ↦ by
          rw [priorExpectation_eq_sum p hp_fin.1, ENNReal.toReal_sum fun P hP ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hg P hP), ← Finset.sum_subset hsupp_sub
            fun P _ hP' ↦ by
              have hp0 : p P = 0 := by
                by_contra hne
                exact hP' (hp_fin.1.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
              rw [← hp_real P, hp0, ENNReal.toReal_zero, zero_mul]]
          exact Finset.sum_congr rfl fun P _ ↦ by rw [ENNReal.toReal_mul, hp_real P]
        rw [hsum_cast _ (fun P _ ↦ hQδ_top P),
          hsum_cast _ (fun P hP ↦ (hp_fin.2 (hp_fin.1.mem_toFinset.mp hP)).2),
          ← Finset.sum_sub_distrib]
        simp only [L, neg_neg, Finsupp.sum]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        have hPfin : P ∈ Φfin := hx.2.2 (Finset.mem_coe.mpr hP)
        have h := hphi_eq hPfin hqδ_mem
        rw [hpred_qδ, ← EReal.coe_ennreal_toReal (hQδ_top P), ← EReal.coe_ennreal_toReal hPfin.2,
          ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
        rw [h]; ring
      refine le_trans (iInf₂_le_of_le (ofPred Qδ) hqδ_mem le_rfl) ?_
      rw [hobj_eq]
      have hE_mix_fin := priorExpectation_mix_ne_top hN hp_fin.1
      have hreal_bound : (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Qδ)).toReal ≤
          (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p))).toReal +
            (-Real.log (1 - δ)) := by
        rw [priorExpectation_eq_sum p hp_fin.1, priorExpectation_eq_sum p hp_fin.1,
          ENNReal.toReal_sum (fun P _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hQδ_top P)),
          ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            ((condKLDiv_eq_ofReal_sum hN (hQ_supp P hP)).symm ▸ ENNReal.ofReal_ne_top))]
        simp_rw [ENNReal.toReal_mul]
        calc ∑ P ∈ hp_fin.1.toFinset, (p P).toReal * (condKLDiv hN P Qδ).toReal
            ≤ ∑ P ∈ hp_fin.1.toFinset, (p P).toReal *
                ((condKLDiv hN P (mixturePredictor hN p)).toReal - Real.log (1 - δ)) :=
              Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left
                (condKLDiv_mix_uniform_le hN P (mixturePredictor hN p) hδ0 hδ1 (hQ_supp P hP))
                ENNReal.toReal_nonneg
          _ = (∑ P ∈ hp_fin.1.toFinset, (p P).toReal *
                (condKLDiv hN P (mixturePredictor hN p)).toReal) +
                (∑ P ∈ hp_fin.1.toFinset, (p P).toReal) * (-Real.log (1 - δ)) := by
              simp_rw [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = _ := by rw [sum_prior_toReal_eq_one hp_fin.1, one_mul]
      have hsub_le : (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Qδ) : EReal) -
          (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) ≤
          regretObjective hN Θ p + ((-Real.log (1 - δ) : ℝ) : EReal) := by
        rw [← (thmFirst_universal_predictor hN hp_fin.1).1, ← EReal.coe_ennreal_toReal hQ_ne,
          ← EReal.coe_ennreal_toReal hS_ne, ← EReal.coe_ennreal_toReal hE_mix_fin,
          ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      exact hsub_le.trans (add_le_add (le_iSup₂_of_le p hpΦ le_rfl) le_rfl)
    exact (hminimax_le.trans hsion_swap.le).trans hmaximin_le
  set M := ⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), regretObjective hN Θ p
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  have hM_bot : M ≠ ⊥ := by
    obtain ⟨P₀, hθ₀⟩ := hΘ
    have hreg0 : (0 : EReal) ≤ regretObjective hN Θ (PMF.pure P₀) := by
      rw [regretObjective_def, priorExpectation_pure, condSetDiv_eq_zero_of_mem hN hθ₀,
        EReal.coe_ennreal_zero, sub_zero]
      exact EReal.coe_ennreal_nonneg _
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (hreg0.trans (le_iSup₂_of_le (PMF.pure P₀) (isFinPriorOn_pure (hsub hθ₀)) le_rfl)))
  rw [← EReal.coe_toReal hM_top hM_bot]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    have hr : M.toReal < r := EReal.coe_lt_coe_iff.mp hc
    set gap : ℝ := r - M.toReal
    have hgap : 0 < gap := sub_pos.mpr hr
    let δ : ℝ := min (1 / 2) (1 - Real.exp (-gap))
    have hδ0 : 0 < δ :=
      lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgap)))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hlog_le : -Real.log (1 - δ) ≤ gap := by
      have h1δ_ge : Real.exp (-gap) ≤ 1 - δ := by
        have : δ ≤ 1 - Real.exp (-gap) := min_le_right _ _; linarith
      have h1 := Real.log_le_log (Real.exp_pos (-gap)) h1δ_ge
      rw [Real.log_exp] at h1; linarith
    refine (hmain_bound δ hδ0 hδ1).trans ?_
    rw [← EReal.coe_toReal hM_top hM_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Theorem 1 (Min-Max Regret Representation)** (`\label{ThmFirst}`, `main.tex:208-223`):
for nonempty $\Theta \subseteq \Phi$,
$R^*_N(\Theta, \Phi) = \sup_{\pi} \left( I_\pi(Y_N; \Phi \mid Y^{N-1}) -
E_\pi[D_{c,N}(P_\phi \Vert \Theta)] \right)$,
where the supremum runs over finitely supported priors $\pi$ on $\Phi$. -/
theorem thmFirst_minmax_regret [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {Θ Φ : Set (PMF (Fin N → Y))}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxBatchRegret hN Θ Φ =
      ⨆ (p : PMF (PMF (Fin N → Y))) (_ : IsFinPriorOn Φ p), regretObjective hN Θ p := by
  refine le_antisymm (exists_minimax_upper_bound hN hΘ hsub) (iSup₂_le fun p hp ↦ ?_)
  rw [minimaxBatchRegret_def]
  refine le_iInf fun Q ↦ ((thmFirst_universal_predictor hN hp.1).2 Q).trans ?_
  refine (priorExpectation_sub_le_iSup_of_isFinPriorOn hN hp Q Θ).trans ?_
  refine iSup₂_le fun P_φ hφ ↦ le_iSup₂_of_le P_φ hφ ?_
  rw [batchRegret_eq_condKLDiv_sub_condSetDiv hN P_φ Θ hΘ Q]

end MinimaxTheorem

section NonVacuity

private def bernPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - p) (by
    have hp1 : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
    simp [add_tsub_cancel_of_le hp1])

private def iidBernoulliSeq (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun y : Fin 2 → Bool ↦ bernPMF p hp (y 0) * bernPMF p hp (y 1)) (by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun y ↦ (y 0, y 1), fun q i ↦ if i = 0 then q.1 else q.2,
       fun y ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsum : (∑ x : Bool, ∑ y : Bool,
        bernPMF p hp (e.symm (x, y) 0) * bernPMF p hp (e.symm (x, y) 1)) =
        (∑ b₀ : Bool, bernPMF p hp b₀) * (∑ b₁ : Bool, bernPMF p hp b₁) := by simp [e]; ring
    rw [hsum, (tsum_fintype _).symm.trans (bernPMF p hp).tsum_coe, one_mul])

/-- **Non-vacuity witness for Theorem 1 under strict misspecification**: on `N = 2` binary
outcomes (`Fin 2 → Bool`), the singleton fair-coin hypothesis class `Θ = {bernoulli 1/2}` inside
the two-point class `Φ = {bernoulli 1/2, bernoulli 1/4}` satisfies `Θ.Nonempty` and `Θ ⊂ Φ`,
exhibits finite positive conditional divergence `condSetDiv` off `Θ`, and matches
`thmFirst_minmax_regret`. -/
theorem exists_nondegenerate_misspecified_batch :
    ∃ (Θ Φ : Set (PMF (Fin 2 → Bool))),
      Θ.Nonempty ∧ Θ ⊂ Φ ∧
        ∃ P ∈ Φ, 0 < condSetDiv (by decide : 1 ≤ 2) P Θ ∧
          condSetDiv (by decide : 1 ≤ 2) P Θ ≠ ∞ ∧
          minimaxBatchRegret (by decide : 1 ≤ 2) Θ Φ =
            ⨆ (p : PMF (PMF (Fin 2 → Bool))) (_ : IsFinPriorOn Φ p),
              regretObjective (by decide : 1 ≤ 2) Θ p := by
  have h12 : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  let P₁ := iidBernoulliSeq (1 / 2) h12
  let P₂ := iidBernoulliSeq (1 / 4) h14
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hval := congrArg (fun P : PMF (Fin 2 → Bool) ↦ P (fun _ ↦ true)) h
    simp only [P₁, P₂, iidBernoulliSeq, bernPMF, PMF.ofFintype_apply, ↓reduceIte] at hval
    have hreal := congrArg ENNReal.toReal hval; norm_num at hreal
  let Θ : Set (PMF (Fin 2 → Bool)) := {P₁}
  let Φ : Set (PMF (Fin 2 → Bool)) := {P₁, P₂}
  have hsub : Θ ⊆ Φ := by intro P hP; simp only [Θ, Set.mem_singleton_iff] at hP; simp [Φ, hP]
  have hssub : Θ ⊂ Φ := ⟨hsub, fun h ↦ hne (Set.mem_singleton_iff.mp (h (by simp [Φ]))).symm⟩
  have hdiv_eq : condSetDiv (by decide : 1 ≤ 2) P₂ Θ =
      condKLDivModel (by decide : 1 ≤ 2) P₂ P₁ := by simp [condSetDiv_def, Θ]
  have hP₁_full : ∀ y : Fin 2 → Bool,
      modelCondKernel (by decide : 1 ≤ 2) P₁ (batchPrefix (by decide : 1 ≤ 2) y)
        (testOutcome (by decide : 1 ≤ 2) y) ≠ 0 := fun y ↦ by
    have hy1 : P₁ y ≠ 0 := by
      have hb : ∀ b : Bool, bernPMF (1 / 2 : ℝ≥0) h12 b ≠ 0 := fun b ↦ by
        cases b <;> simp only [bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte] <;>
          intro h0 <;> have hr := congrArg ENNReal.toReal h0
        · rw [ENNReal.toReal_sub_of_le (by exact_mod_cast h12) ENNReal.one_ne_top] at hr
          norm_num at hr
        · norm_num at hr
      exact mul_ne_zero (hb (y 0)) (hb (y 1))
    have hpre := prefixPMF_ne_zero_of_ne_zero (by decide : 1 ≤ 2) hy1
    rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)), PMF.ofFintype_apply,
      snocSeq_batchPrefix_testOutcome]
    exact (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero (by decide : 1 ≤ 2) hy1)).ne'
  have hdiv_ne_top : condSetDiv (by decide : 1 ≤ 2) P₂ Θ ≠ ∞ := by
    rw [hdiv_eq, condKLDivModel_def,
      condKLDiv_eq_ofReal_sum (by decide : 1 ≤ 2) fun y _ ↦ hP₁_full y]
    exact ENNReal.ofReal_ne_top
  have hdiv_pos : 0 < condSetDiv (by decide : 1 ≤ 2) P₂ Θ := by
    rw [hdiv_eq, condKLDivModel_def, condKLDiv_def, pos_iff_ne_zero]
    intro h0
    have heq : @PMF.toMeasure (Fin 2 → Bool) ⊤ P₂ =
        @PMF.toMeasure (Fin 2 → Bool) ⊤ (prefixBindKernel (by decide : 1 ≤ 2) P₂
          (modelCondKernel (by decide : 1 ≤ 2) P₁)) :=
      (@klDiv_eq_zero_iff (Fin 2 → Bool) ⊤ _ _ _ _).mp h0
    have hsing := congrArg (fun μ : @Measure (Fin 2 → Bool) ⊤ ↦ (μ {(fun _ ↦ true)}).toReal) heq
    rw [@PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial,
      @PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial, prefixBindKernel_apply,
      ENNReal.toReal_mul] at hsing
    have hP₁_t : (P₁ (fun _ ↦ true)).toReal = 1 / 4 := by
      simp [P₁, iidBernoulliSeq, bernPMF, PMF.ofFintype_apply]; norm_num
    have hP₂_t : (P₂ (fun _ ↦ true)).toReal = 1 / 16 := by
      simp [P₂, iidBernoulliSeq, bernPMF, PMF.ofFintype_apply]; norm_num
    have hpre₂ : (prefixPMF (by decide : 1 ≤ 2) P₂
        (batchPrefix (by decide : 1 ≤ 2) (fun _ ↦ true))).toReal = 1 / 4 := by
      rw [prefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      simp only [Fintype.sum_bool, P₂, iidBernoulliSeq, bernPMF, PMF.ofFintype_apply, snocSeq_def,
        ENNReal.toReal_mul]; norm_num
    have hpre₁ : (prefixPMF (by decide : 1 ≤ 2) P₁
        (batchPrefix (by decide : 1 ≤ 2) (fun _ ↦ true))).toReal = 1 / 2 := by
      rw [prefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      simp only [Fintype.sum_bool, P₁, iidBernoulliSeq, bernPMF, PMF.ofFintype_apply, snocSeq_def,
        ENNReal.toReal_mul]; norm_num
    have hm : (modelCondKernel (by decide : 1 ≤ 2) P₁
        (batchPrefix (by decide : 1 ≤ 2) (fun _ ↦ true)) true).toReal = 1 / 2 := by
      have hpre1_ne : prefixPMF (by decide : 1 ≤ 2) P₁
          (batchPrefix (by decide : 1 ≤ 2) (fun _ ↦ true)) ≠ 0 := by
        intro h0'; rw [h0', ENNReal.toReal_zero] at hpre₁; norm_num at hpre₁
      rw [toReal_modelCondKernel_of_prefix_ne_zero (by decide : 1 ≤ 2) hpre1_ne, condProb_def,
        batchPrefix_snocSeq, show snocSeq (by decide : 1 ≤ 2)
          (batchPrefix (by decide : 1 ≤ 2) (fun _ ↦ true)) true = (fun _ ↦ true) from by
          ext i; fin_cases i <;> rfl, hP₁_t, hpre₁]
      norm_num
    change (P₂ (fun _ ↦ true)).toReal = _ at hsing
    rw [hP₂_t, hpre₂, show testOutcome (by decide : 1 ≤ 2) (fun _ ↦ true) = true from rfl, hm]
      at hsing
    norm_num at hsing
  exact ⟨Θ, Φ, ⟨P₁, rfl⟩, hssub, P₂, by simp [Φ], hdiv_pos, hdiv_ne_top,
    thmFirst_minmax_regret (by decide : 1 ≤ 2) ⟨P₁, rfl⟩ hsub⟩

end NonVacuity

end Papers.arxiv_2405_07252
