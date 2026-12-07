module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v2), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.Properties

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

/-!
# Rate-Distortion Allocation Across Label Classes (`arXiv:2405.11818v2`)

Markov-chain conditioning and mixture lemmas and the rate-distortion allocation formula across
label classes from Section III-B and Appendix A of Jiakun Liu, H. Vincent Poor, Iickho Song, and
Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent Fidelity
Criteria"* (`arXiv:2405.11818v2`). Lemmas 6–7 and Theorem 4 are formulated on general measurable
spaces $\mathcal{X}, \hat{\mathcal{X}}$ with finite state, criterion, and label alphabets
$\mathcal{S}, \Lambda, \mathcal{U}$; finite-alphabet conditional-PMF bridges are provided for
downstream coding theorems and worked examples.

## Main declarations

- Markov-chain conditioning and mixture lemmas (Lemmas 6–7):
  `subsigmaCondIndep_cond_event`, `subsigmaCondIndep_mixture_family`.
- General-alphabet label distributions, distortion allocations, and rate-distortion allocation
  formula (Theorem 4,
  `\eqref{e:results.properties.ratall}`, `\eqref{e:results.properties.disall}`):
  `labelProb`, `activeLabels`, `condLabelMeasure`, `jointSubsourceLabelProb`,
  `IsDistortionAllocation`, `labelRD_eq_sInf_allocation`.
- Finite-alphabet conditional PMF bridges: `condLabelPMF`,
  `condLabelPMF_toMeasure_eq_condLabelMeasure`, `labelProb_toMeasure`,
  `jointSubsourceLabelProb_toMeasure`.

## Source correspondence

- `\label{lem:allocation.condition}` (Lemma 6, Appendix A): `subsigmaCondIndep_cond_event`.
- `\label{lem:allocation.mixture}` (Lemma 7, Appendix A): `subsigmaCondIndep_mixture_family`.
- `\label{thm:results.properties.allocation}` (Theorem 4, Section III-B and Appendix A,
  `\eqref{e:results.properties.ratall}`, `\eqref{e:results.properties.disall}`):
  `labelProb`, `activeLabels`, `condLabelMeasure`, `jointSubsourceLabelProb`,
  `IsDistortionAllocation`, `labelRD_eq_sInf_allocation`, `condLabelPMF`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Helpers

private lemma measurable_fst_snd_fst' {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (fun t : S × X × Y ↦ (t.1, t.2.1)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) :
    μ = ν := by
  classical
  ext A _
  let sA : Finset α := A.toFinite.toFinset
  have hA : A = ⋃ a ∈ sA, ({a} : Set α) := by ext a; simp [sA]
  rw [hA, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private lemma integrable_finset_sum_measure' {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {m : ι → Measure α} {f : α → ℝ} (h : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {m : ι → Measure α} {f : α → ℝ} (h : ∀ i ∈ s, Integrable f (m i)) :
    (∫ x, f x ∂(∑ i ∈ s, m i)) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure' fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

private lemma map_finset_sum' {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (m : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  ext E hE
  rw [Measure.map_apply hf hE, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply hf hE).symm

private lemma restrict_finset_sum' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, m i).restrict E = ∑ i ∈ s, (m i).restrict E := by
  ext A hA
  rw [Measure.restrict_apply hA, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.restrict_apply hA).symm

private lemma restrict_eq_smul_cond' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Set α} (h0 : μ E ≠ 0) (htop : μ E ≠ ⊤) :
    μ.restrict E = μ E • μ[|E] := by
  change μ.restrict E = μ E • ((μ E)⁻¹ • μ.restrict E)
  rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

private lemma cond_cond_eq_cond_inter' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    (μ[|A])[|B] = μ[|A ∩ B] := by
  change ((μ[|A]) B)⁻¹ • (μ[|A]).restrict B = (μ (A ∩ B))⁻¹ • μ.restrict (A ∩ B)
  have h1 : (μ[|A]) B = (μ A)⁻¹ * μ (A ∩ B) := by rw [cond_apply hA]
  have h2 : (μ[|A]).restrict B = (μ A)⁻¹ • μ.restrict (A ∩ B) := by
    change ((μ A)⁻¹ • μ.restrict A).restrict B = _
    rw [Measure.restrict_smul, Measure.restrict_restrict hB, Set.inter_comm]
  rw [h1, h2, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hAtop))
    (Or.inl (ENNReal.inv_ne_top.mpr hA0)), inv_inv, smul_smul, mul_assoc,
    mul_comm (μ (A ∩ B))⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hA0 hAtop, one_mul]

end Helpers

section MarkovAndAllocation

variable {Ω Ω' Q S X Y Z Xhat U Λ : Type*}

/-- **Lemma 6**: conditioning $(V, Y, Z)$ on $Y \in B$
preserves the Markov chain $V \leftrightarrow Y \leftrightarrow Z$. -/
theorem subsigmaCondIndep_cond_event [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V_rv : Ω → S} {Y_rv : Ω → Y} {Z_rv : Ω → Z}
    (hV : Measurable V_rv) (hY : Measurable Y_rv) (hZ : Measurable Z_rv)
    {B : Set Y} (hB : MeasurableSet B)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap Y_rv ‹_›)
      (MeasurableSpace.comap V_rv ‹_›) (MeasurableSpace.comap Z_rv ‹_›) P)
    {V' : Ω' → S} {Y' : Ω' → Y} {Z' : Ω' → Z}
    (hV' : Measurable V') (hY' : Measurable Y') (hZ' : Measurable Z')
    (hlaw : P'.map (fun ω ↦ (V' ω, Y' ω, Z' ω)) =
      (P[|Y_rv ⁻¹' B]).map (fun ω ↦ (V_rv ω, Y_rv ω, Z_rv ω))) :
    SubsigmaCondIndep (MeasurableSpace.comap Y' ‹_›)
      (MeasurableSpace.comap V' ‹_›) (MeasurableSpace.comap Z' ‹_›) P' := by
  have hmY : MeasurableSpace.comap Y_rv ‹_› ≤ mΩ := hY.comap_le
  have hmV : MeasurableSpace.comap V_rv ‹_› ≤ mΩ := hV.comap_le
  have hmZ : MeasurableSpace.comap Z_rv ‹_› ≤ mΩ := hZ.comap_le
  have hcond : SubsigmaCondIndep (MeasurableSpace.comap Y_rv ‹_›)
      (MeasurableSpace.comap V_rv ‹_›) (MeasurableSpace.comap Z_rv ‹_›) (P[|Y_rv ⁻¹' B]) :=
    SubsigmaCondIndep.cond hmY hmV hmZ hCI ⟨B, hB, rfl⟩
  rw [subsigmaCondIndep_map_triple_iff hV' hY' hZ', hlaw,
    ← subsigmaCondIndep_map_triple_iff hV hY hZ]
  exact hcond

/-- **Lemma 7**: if $Q$ is independent of
$\{(V_q, Y_q, Z_q)\}_{q \in \mathcal{Q}}$, the supports $\{B_q\}_{q \in \mathcal{Q}}$ of $Y_q$ are
pairwise disjoint, and $V_q \leftrightarrow Y_q \leftrightarrow Z_q$ for every $q \in \mathcal{Q}$,
then $V_Q \leftrightarrow Y_Q \leftrightarrow Z_Q$. -/
theorem subsigmaCondIndep_mixture_family [MeasurableSpace Ω] [Finite Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q_rv : Ω → Q}
    {V_q : Q → Ω → S} {Y_q : Q → Ω → Y} {Z_q : Q → Ω → Z}
    (hQ : Measurable Q_rv)
    (hV : ∀ q, Measurable (V_q q)) (hY : ∀ q, Measurable (Y_q q)) (hZ : ∀ q, Measurable (Z_q q))
    {B : Q → Set Y} (hB_meas : ∀ q, MeasurableSet (B q))
    (hB_disj : Pairwise (Function.onFun Disjoint B))
    (hB_supp : ∀ q, P (Y_q q ⁻¹' (B q)ᶜ) = 0)
    (hind : ∀ q, IndepFun Q_rv (fun ω ↦ (V_q q ω, Y_q q ω, Z_q q ω)) P)
    (hCI : ∀ q, SubsigmaCondIndep (MeasurableSpace.comap (Y_q q) ‹_›)
      (MeasurableSpace.comap (V_q q) ‹_›) (MeasurableSpace.comap (Z_q q) ‹_›) P) :
    SubsigmaCondIndep (MeasurableSpace.comap (fun ω ↦ Y_q (Q_rv ω) ω) ‹_›)
      (MeasurableSpace.comap (fun ω ↦ V_q (Q_rv ω) ω) ‹_›)
      (MeasurableSpace.comap (fun ω ↦ Z_q (Q_rv ω) ω) ‹_›) P := by
  have hV_mix : Measurable (fun ω ↦ V_q (Q_rv ω) ω) := by
    intro A hA
    have heq : (fun ω ↦ V_q (Q_rv ω) ω) ⁻¹' A = ⋃ q : Q, (Q_rv ⁻¹' {q} ∩ V_q q ⁻¹' A) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦ (hQ (measurableSet_singleton q)).inter (hV q hA)
  have hY_mix : Measurable (fun ω ↦ Y_q (Q_rv ω) ω) := by
    intro A hA
    have heq : (fun ω ↦ Y_q (Q_rv ω) ω) ⁻¹' A = ⋃ q : Q, (Q_rv ⁻¹' {q} ∩ Y_q q ⁻¹' A) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦ (hQ (measurableSet_singleton q)).inter (hY q hA)
  have hZ_mix : Measurable (fun ω ↦ Z_q (Q_rv ω) ω) := by
    intro A hA
    have heq : (fun ω ↦ Z_q (Q_rv ω) ω) ⁻¹' A = ⋃ q : Q, (Q_rv ⁻¹' {q} ∩ Z_q q ⁻¹' A) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦ (hQ (measurableSet_singleton q)).inter (hZ q hA)
  refine SubsigmaCondIndep.sigma_mixture hQ hV_mix hY_mix hZ_mix hB_meas hB_disj ?_ ?_
  · intro q
    have hsub : Q_rv ⁻¹' {q} ∩ (fun ω ↦ Y_q (Q_rv ω) ω) ⁻¹' (B q)ᶜ ⊆ Y_q q ⁻¹' (B q)ᶜ := by
      rintro ω ⟨hq, hy⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
      simpa [hq] using hy
    exact measure_mono_null hsub (hB_supp q)
  · intro q hq_ne
    have : IsProbabilityMeasure (P[|Q_rv ⁻¹' {q}]) := cond_isProbabilityMeasure hq_ne
    have hlaw : (P[|Q_rv ⁻¹' {q}]).map (fun ω ↦ (V_q (Q_rv ω) ω, Y_q (Q_rv ω) ω, Z_q (Q_rv ω) ω)) =
        P.map (fun ω ↦ (V_q q ω, Y_q q ω, Z_q q ω)) := by
      have hφ_mix : Measurable (fun ω ↦ (V_q (Q_rv ω) ω, Y_q (Q_rv ω) ω, Z_q (Q_rv ω) ω)) :=
        hV_mix.prodMk (hY_mix.prodMk hZ_mix)
      have hφ_q : Measurable (fun ω ↦ (V_q q ω, Y_q q ω, Z_q q ω)) :=
        (hV q).prodMk ((hY q).prodMk (hZ q))
      ext A hA
      rw [Measure.map_apply hφ_mix hA, Measure.map_apply hφ_q hA,
        cond_apply (hQ (measurableSet_singleton q))]
      have hinter_eq :
          Q_rv ⁻¹' {q} ∩ (fun ω ↦ (V_q (Q_rv ω) ω, Y_q (Q_rv ω) ω, Z_q (Q_rv ω) ω)) ⁻¹' A =
            Q_rv ⁻¹' {q} ∩ (fun ω ↦ (V_q q ω, Y_q q ω, Z_q q ω)) ⁻¹' A := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        refine and_congr_right fun hq ↦ ?_
        simp [hq]
      rw [hinter_eq, (hind q).measure_inter_preimage_eq_mul {q} A (measurableSet_singleton q) hA,
        ← mul_assoc, ENNReal.inv_mul_cancel hq_ne (measure_ne_top P _), one_mul]
    rw [subsigmaCondIndep_map_triple_iff hV_mix hY_mix hZ_mix, hlaw,
      ← subsigmaCondIndep_map_triple_iff (hV q) (hY q) (hZ q)]
    exact hCI q

/-- Marginal label probability $\Pr[c(X) = u]$ under a composite-source law `μ : Measure (S × X)`
on a general measurable space `X`. -/
def labelProb [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) : ℝ :=
  μ.real ((cls ∘ Prod.snd) ⁻¹' {u})

/-- Definitional unfolding of `labelProb`. -/
lemma labelProb_def [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) :
    labelProb μ cls u = μ.real ((cls ∘ Prod.snd) ⁻¹' {u}) := rfl

/-- `labelProb μ cls u` is non-negative. -/
lemma labelProb_nonneg [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) :
    0 ≤ labelProb μ cls u :=
  measureReal_nonneg

/-- `labelProb μ cls u ≤ 1` for any probability measure `μ`. -/
lemma labelProb_le_one [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (cls : X → U) (u : U) :
    labelProb μ cls u ≤ 1 := by
  rw [labelProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Positivity characterization of `labelProb μ cls u`. -/
lemma labelProb_pos_iff [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (cls : X → U) (u : U) :
    0 < labelProb μ cls u ↔ μ ((cls ∘ Prod.snd) ⁻¹' {u}) ≠ 0 := by
  rw [labelProb_def, Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨fun ⟨hpos, _⟩ ↦ hpos.ne', fun hne ↦ ⟨pos_iff_ne_zero.mpr hne, measure_lt_top μ _⟩⟩

/-- Vanishing characterization of `labelProb μ cls u`. -/
lemma labelProb_eq_zero_iff [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (cls : X → U) (u : U) :
    labelProb μ cls u = 0 ↔ μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 := by
  rw [labelProb_def, Measure.real, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (measure_ne_top μ _), fun h ↦ Or.inl h⟩

/-- Active label set $\bar{\mathcal{U}} = \{u \in \mathcal{U} \mid \Pr[c(X) = u] > 0\}$. -/
def activeLabels [Fintype U] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) : Finset U :=
  Finset.univ.filter fun u ↦ 0 < labelProb μ cls u

/-- Membership characterization for `activeLabels`. -/
@[simp, grind =]
lemma mem_activeLabels_iff [Fintype U] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) :
    u ∈ activeLabels μ cls ↔ 0 < labelProb μ cls u := by
  simp [activeLabels]

/-- Sum of `labelProb` over `activeLabels` equals `1` for any probability measure `μ`. -/
lemma sum_labelProb_activeLabels [Fintype U]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] {cls : X → U} (hcls : Measurable cls) :
    ∑ u ∈ activeLabels μ cls, labelProb μ cls u = 1 := by
  have hmeas : ∀ u : U, MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) := fun u ↦
    (hcls.comp measurable_snd) (measurableSet_singleton u)
  have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦
      ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X))) := by
    intro u₁ u₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)
  have hunion : (⋃ u : U, ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X))) = Set.univ := by
    ext ⟨s, x⟩; simp
  have hsum_all : (∑ u : U, labelProb μ cls u) = 1 := by
    simp only [labelProb_def, Measure.real]
    have htsum : (∑ u : U, μ ((cls ∘ Prod.snd) ⁻¹' {u})) =
        ∑' u : U, μ ((cls ∘ Prod.snd) ⁻¹' {u}) := (tsum_fintype _).symm
    rw [← ENNReal.toReal_sum (fun u _ ↦ measure_ne_top μ _), htsum,
      ← measure_iUnion hdisj hmeas, hunion, measure_univ, ENNReal.toReal_one]
  rw [← hsum_all]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  exact le_antisymm (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _)

/-- Conditional composite-source law $P_u$ of $(S, X)$ given $c(X) = u$ on a general measurable
space `X`. -/
def condLabelMeasure [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) : Measure (S × X) :=
  μ[|(cls ∘ Prod.snd) ⁻¹' {u}]

/-- Definitional unfolding of `condLabelMeasure`. -/
lemma condLabelMeasure_def [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (cls : X → U) (u : U) :
    condLabelMeasure μ cls u = μ[|(cls ∘ Prod.snd) ⁻¹' {u}] := rfl

/-- `condLabelMeasure μ cls u` is a probability measure whenever `0 < labelProb μ cls u`. -/
lemma condLabelMeasure_isProbabilityMeasure [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (cls : X → U) {u : U}
    (hu : 0 < labelProb μ cls u) :
    IsProbabilityMeasure (condLabelMeasure μ cls u) :=
  cond_isProbabilityMeasure ((labelProb_pos_iff μ cls u).mp hu)

/-- Joint subsource-and-label probability $\Pr[S \in \mathcal{S}_\lambda, c(X) = u]$ on a general
measurable space `X`. -/
def jointSubsourceLabelProb [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (l : Λ) (u : U) : ℝ :=
  μ.real (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u})

/-- Definitional unfolding of `jointSubsourceLabelProb`. -/
lemma jointSubsourceLabelProb_def [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (l : Λ) (u : U) :
    jointSubsourceLabelProb μ S_sub cls l u =
      μ.real (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}) := rfl

/-- `jointSubsourceLabelProb` is non-negative. -/
lemma jointSubsourceLabelProb_nonneg [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (l : Λ) (u : U) :
    0 ≤ jointSubsourceLabelProb μ S_sub cls l u :=
  measureReal_nonneg

/-- Factorization $\Pr[S \in \mathcal{S}_\lambda, c(X) = u] =
\Pr[c(X) = u] \Pr[S \in \mathcal{S}_\lambda \mid c(X) = u]$ for active labels `u`. -/
lemma jointSubsourceLabelProb_eq_mul_subsourceProb [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (l : Λ) {u : U} (hu : 0 < labelProb μ cls u) :
    jointSubsourceLabelProb μ S_sub cls l u =
      labelProb μ cls u * subsourceProb (condLabelMeasure μ cls u) (S_sub l) := by
  have hEu : MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) :=
    (hcls.comp measurable_snd) (measurableSet_singleton u)
  have hne : μ ((cls ∘ Prod.snd) ⁻¹' {u}) ≠ 0 := (labelProb_pos_iff μ cls u).mp hu
  rw [jointSubsourceLabelProb_def, labelProb_def, subsourceProb_def, condLabelMeasure_def,
    Measure.real, Measure.real, Measure.real, cond_apply hEu, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_pos hne (measure_ne_top μ _)).ne', one_mul, Set.inter_comm]

/-- `jointSubsourceLabelProb` vanishes whenever `subsourceProb μ (S_sub l) = 0`. -/
lemma jointSubsourceLabelProb_eq_zero_of_subsourceProb_eq_zero
    [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (S_sub : Λ → Set S) (cls : X → U)
    {l : Λ} (hl : subsourceProb μ (S_sub l) = 0) (u : U) :
    jointSubsourceLabelProb μ S_sub cls l u = 0 := by
  have h0 : μ (Prod.fst ⁻¹' S_sub l) = 0 := (subsourceProb_eq_zero_iff μ (S_sub l)).mp hl
  rw [jointSubsourceLabelProb_def, Measure.real,
    measure_mono_null Set.inter_subset_left h0, ENNReal.toReal_zero]

/-- Admissible distortion allocation set $\Delta(D)$ in Theorem 4
(`\label{thm:results.properties.allocation}`, `\eqref{e:results.properties.disall}`). -/
def IsDistortionAllocation [Fintype U] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (δ : Λ → U → ℝ) : Prop :=
  (∀ l u, 0 ≤ δ l u) ∧
  ∀ l : Λ, ∑ u ∈ activeLabels μ cls,
    jointSubsourceLabelProb μ S_sub cls l u * δ l u ≤
      subsourceProb μ (S_sub l) * D l

/-- Definitional unfolding of `IsDistortionAllocation`. -/
lemma isDistortionAllocation_def [Fintype U] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ) (δ : Λ → U → ℝ) :
    IsDistortionAllocation μ S_sub cls D δ =
      ((∀ l u, 0 ≤ δ l u) ∧
        ∀ l : Λ, ∑ u ∈ activeLabels μ cls,
          jointSubsourceLabelProb μ S_sub cls l u * δ l u ≤
            subsourceProb μ (S_sub l) * D l) := rfl

/-- Characterization of `IsDistortionAllocation`. -/
@[simp, grind =]
lemma isDistortionAllocation_iff [Fintype U] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ) (δ : Λ → U → ℝ) :
    IsDistortionAllocation μ S_sub cls D δ ↔
      (∀ l u, 0 ≤ δ l u) ∧
      ∀ l : Λ, ∑ u ∈ activeLabels μ cls,
        jointSubsourceLabelProb μ S_sub cls l u * δ l u ≤
          subsourceProb μ (S_sub l) * D l := Iff.rfl

/-- **Theorem 4**: rate-distortion allocation
formula $R^{\mathrm{G}}(D) = \inf_{\delta \in \Delta(D)} \sum_{u \in \bar{\mathcal{U}}}
\Pr[c(X) = u] R_u^*(\delta(\cdot, u))$ on general measurable spaces `X`, `Xhat`. -/
theorem labelRD_eq_sInf_allocation [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ]
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ)
    (hd : ∀ l x xhat, 0 ≤ d l x xhat) :
    labelRD μ d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ δ : Λ → U → ℝ,
        IsDistortionAllocation μ S_sub cls D δ ∧
        r = ∑ u ∈ activeLabels μ cls,
          ENNReal.ofReal (labelProb μ cls u) *
            optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)} := by
  classical
  have hEu_SX : ∀ u : U, MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) := fun u ↦
    (hcls.comp measurable_snd) (measurableSet_singleton u)
  have hEu_T : ∀ u : U, MeasurableSet ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) := fun u ↦
    (hcls.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton u)
  have hlabel_ofReal : ∀ u : U,
      ENNReal.ofReal (labelProb μ cls u) = μ ((cls ∘ Prod.snd) ⁻¹' {u}) := fun u ↦ by
    rw [labelProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨δ, ⟨hδ_nn, hδ_sum⟩, rfl⟩
    by_cases htop : ∃ u ∈ activeLabels μ cls,
        optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u) = ⊤
    · obtain ⟨u₀, hu₀, htop₀⟩ := htop
      have hu₀_pos : 0 < labelProb μ cls u₀ := (mem_activeLabels_iff μ cls u₀).mp hu₀
      have hterm_top : ENNReal.ofReal (labelProb μ cls u₀) *
          optRD (condLabelMeasure μ cls u₀) d S_sub (fun l ↦ δ l u₀) = ⊤ := by
        rw [htop₀, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu₀_pos).ne']
      rw [ENNReal.sum_eq_top.mpr ⟨u₀, hu₀, hterm_top⟩]
      exact le_top
    · push Not at htop
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hex_ν : ∀ u ∈ activeLabels μ cls,
          ∃ (ν_u : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν_u),
            IsAdmissibleRV (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)
              (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν_u ∧
            bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν_u <
              optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u) + (ε : ℝ≥0∞) := by
        intro u hu
        have hlt := ENNReal.lt_add_right (htop u hu) (ENNReal.coe_ne_zero.mpr hε.ne')
        rw [optRD_def] at hlt
        obtain ⟨r, ⟨ν_u, hprob_u, hadm_u, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hlt
        exact ⟨ν_u, hprob_u, hadm_u, hr_lt⟩
      let ν_fam : U → Measure (S × X × Xhat) := fun u ↦
        if hu : u ∈ activeLabels μ cls then (hex_ν u hu).choose else 0
      have hν_spec : ∀ u (hu : u ∈ activeLabels μ cls),
          IsProbabilityMeasure (ν_fam u) ∧
          IsAdmissibleRV (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)
            (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) (ν_fam u) ∧
          bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (ν_fam u) <
            optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u) + (ε : ℝ≥0∞) := by
        intro u hu
        dsimp only [ν_fam]
        rw [dite_eq_left hu]
        obtain ⟨hprob_u, hadm_u, hlt_u⟩ := (hex_ν u hu).choose_spec
        exact ⟨hprob_u, hadm_u, hlt_u⟩
      have hν_supp : ∀ u (hu : u ∈ activeLabels μ cls) (v : U), v ≠ u →
          (ν_fam u) ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {v}) = 0 := by
        intro u hu v hne
        have hmarg := (hν_spec u hu).2.1.2.2.2.1
        have h1 : (ν_fam u) ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {v}) =
            (condLabelMeasure μ cls u) ((cls ∘ Prod.snd) ⁻¹' {v}) := by
          rw [← hmarg, Measure.map_apply measurable_fst_snd_fst' (hEu_SX v)]
          rfl
        rw [h1, condLabelMeasure_def, cond_apply (hEu_SX u)]
        have hemp : ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) ∩ (cls ∘ Prod.snd) ⁻¹' {v} = ∅ := by
          ext ⟨s, x⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact hne (h2.symm.trans h1)
        rw [hemp, measure_empty, mul_zero]
      have hν_full : ∀ u (hu : u ∈ activeLabels μ cls),
          (ν_fam u) ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) = 1 := by
        intro u hu
        have hmarg := (hν_spec u hu).2.1.2.2.2.1
        have h1 : (ν_fam u) ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
            (condLabelMeasure μ cls u) ((cls ∘ Prod.snd) ⁻¹' {u}) := by
          rw [← hmarg, Measure.map_apply measurable_fst_snd_fst' (hEu_SX u)]
          rfl
        rw [h1, condLabelMeasure_def, cond_apply (hEu_SX u), Set.inter_self,
          ENNReal.inv_mul_cancel
            ((labelProb_pos_iff μ cls u).mp ((mem_activeLabels_iff _ _ _).mp hu))
            (measure_ne_top μ _)]
      let ν : Measure (S × X × Xhat) :=
        ∑ u ∈ activeLabels μ cls, μ ((cls ∘ Prod.snd) ⁻¹' {u}) • ν_fam u
      have hν_res_u : ∀ u ∈ activeLabels μ cls,
          ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
            μ ((cls ∘ Prod.snd) ⁻¹' {u}) • ν_fam u := by
        intro u hu
        dsimp only [ν]
        rw [restrict_finset_sum', Finset.sum_eq_single u]
        · rw [Measure.restrict_smul]
          congr 1
          have hcompl0 : (ν_fam u) ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u})ᶜ = 0 := by
            have := (hν_spec u hu).1
            rw [prob_compl_eq_one_sub (hEu_T u), hν_full u hu, tsub_self]
          exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl0)
        · intro v hv hvu
          rw [Measure.restrict_smul, Measure.restrict_eq_zero.mpr (hν_supp v hv u hvu.symm),
            smul_zero]
        · intro hmem; exact False.elim (hmem hu)
      have hν_mass_u : ∀ u : U,
          ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) = μ ((cls ∘ Prod.snd) ⁻¹' {u}) := by
        intro u
        by_cases hu : u ∈ activeLabels μ cls
        · have h := congrArg (fun m : Measure (S × X × Xhat) ↦ m Set.univ) (hν_res_u u hu)
          have := (hν_spec u hu).1
          simpa [Measure.restrict_apply_univ] using h
        · have h0 : μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 :=
            (labelProb_eq_zero_iff μ cls u).mp (le_antisymm
              (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _))
          rw [h0]
          dsimp only [ν]
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hvu : u ≠ v := fun h ↦ hu (h ▸ hv)
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hν_supp v hv u hvu, mul_zero]
      have hν_cond_u : ∀ u ∈ activeLabels μ cls,
          ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}] = ν_fam u := by
        intro u hu
        change (ν ((fun t ↦ cls t.2.1) ⁻¹' {u}))⁻¹ •
          ν.restrict ((fun t ↦ cls t.2.1) ⁻¹' {u}) = ν_fam u
        rw [hν_mass_u u, hν_res_u u hu, smul_smul,
          ENNReal.inv_mul_cancel
            ((labelProb_pos_iff μ cls u).mp ((mem_activeLabels_iff _ _ _).mp hu))
            (measure_ne_top μ _), one_smul]
      have hν_prob : IsProbabilityMeasure ν := by
        constructor
        dsimp only [ν]
        rw [FunLike.coe_sum, Finset.sum_apply]
        have hterm : ∀ u ∈ activeLabels μ cls,
            (μ ((cls ∘ Prod.snd) ⁻¹' {u}) • ν_fam u) Set.univ = μ ((cls ∘ Prod.snd) ⁻¹' {u}) := by
          intro u hu
          have := (hν_spec u hu).1
          simp [measure_univ]
        rw [Finset.sum_congr rfl hterm]
        simp_rw [← hlabel_ofReal]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ labelProb_nonneg μ cls u),
          sum_labelProb_activeLabels μ hcls, ENNReal.ofReal_one]
      have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μ := by
        dsimp only [ν]
        rw [map_finset_sum' _ _ measurable_fst_snd_fst']
        have hterm : ∀ u ∈ activeLabels μ cls,
            (μ ((cls ∘ Prod.snd) ⁻¹' {u}) • ν_fam u).map (fun t ↦ (t.1, t.2.1)) =
              μ.restrict ((cls ∘ Prod.snd) ⁻¹' {u}) := by
          intro u hu
          rw [Measure.map_smul _ measurable_fst_snd_fst'.aemeasurable,
            (hν_spec u hu).2.1.2.2.2.1, condLabelMeasure_def]
          exact (restrict_eq_smul_cond'
            ((labelProb_pos_iff μ cls u).mp ((mem_activeLabels_iff _ _ _).mp hu))
            (measure_ne_top μ _)).symm
        rw [Finset.sum_congr rfl hterm]
        ext E hE
        rw [FunLike.coe_sum, Finset.sum_apply]
        have hfull : (∑ u ∈ activeLabels μ cls, (μ.restrict ((cls ∘ Prod.snd) ⁻¹' {u})) E) =
            ∑ u : U, (μ.restrict ((cls ∘ Prod.snd) ⁻¹' {u})) E := by
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
          have h0 : μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 :=
            (labelProb_eq_zero_iff μ cls u).mp (le_antisymm
              (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _))
          rw [Measure.restrict_eq_zero.mpr h0]; rfl
        rw [hfull]
        have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦
            E ∩ (cls ∘ Prod.snd) ⁻¹' {u}) := by
          intro u₁ u₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro p hp₁ hp₂
          exact hne (hp₁.2.symm.trans hp₂.2)
        have hunion : (⋃ u : U, E ∩ (cls ∘ Prod.snd) ⁻¹' {u}) = E := by ext ⟨s, x⟩; simp
        calc ∑ u : U, (μ.restrict ((cls ∘ Prod.snd) ⁻¹' {u})) E
            = ∑ u : U, μ (E ∩ (cls ∘ Prod.snd) ⁻¹' {u}) :=
              Finset.sum_congr rfl fun u _ ↦ Measure.restrict_apply hE
          _ = μ (⋃ u : U, E ∩ (cls ∘ Prod.snd) ⁻¹' {u}) := by
              rw [measure_iUnion hdisj fun u ↦ hE.inter (hEu_SX u), tsum_fintype]
          _ = μ E := by rw [hunion]
      have hν_CI : SubsigmaCondIndep
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) ν := by
        refine SubsigmaCondIndep.sigma_mixture (Q_rv := fun t : S × X × Xhat ↦ cls t.2.1)
          (B := fun u ↦ cls ⁻¹' {u})
          (hcls.comp (measurable_fst.comp measurable_snd)) measurable_fst
          (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
          (fun u ↦ hcls (measurableSet_singleton u)) ?_ ?_ ?_
        · intro u₁ u₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro x hx₁ hx₂
          exact hne (hx₁.symm.trans hx₂)
        · intro u
          have hemp : (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
              (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' (cls ⁻¹' {u})ᶜ = ∅ := by
            ext t; simp
          rw [hemp, measure_empty]
        · intro u hu_ne
          have hu_act : u ∈ activeLabels μ cls := by
            rw [mem_activeLabels_iff, labelProb_pos_iff, ← hν_mass_u u]; exact hu_ne
          rw [hν_cond_u u hu_act]
          exact (hν_spec u hu_act).2.1.2.2.2.2.1
      have hν_adm : IsAdmissibleRV μ d S_sub D
          (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
        refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
          measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun l hl ↦ ?_⟩
        have hl_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
        have hEl : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
        have hν_El : ν (Prod.fst ⁻¹' S_sub l) = μ (Prod.fst ⁻¹' S_sub l) := by
          rw [← hν_marg, Measure.map_apply measurable_fst_snd_fst' (measurable_fst hEl)]
          rfl
        have hres_sum : (ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd =
            ∑ u ∈ activeLabels μ cls,
              μ ((cls ∘ Prod.snd) ⁻¹' {u}) •
                (((ν_fam u).restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
          dsimp only [ν]
          rw [restrict_finset_sum', map_finset_sum' _ _ measurable_snd]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Measure.restrict_smul, Measure.map_smul _ measurable_snd.aemeasurable]
        have hterm_u : ∀ u ∈ activeLabels μ cls,
            Integrable (Function.uncurry (d l))
              (μ ((cls ∘ Prod.snd) ⁻¹' {u}) •
                (((ν_fam u).restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd)) ∧
            (∫ p, Function.uncurry (d l) p
              ∂(μ ((cls ∘ Prod.snd) ⁻¹' {u}) •
                (((ν_fam u).restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd))) ≤
              jointSubsourceLabelProb μ S_sub cls l u * δ l u := by
          intro u hu
          have hu_pos : 0 < labelProb μ cls u := (mem_activeLabels_iff _ _ _).mp hu
          have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls u) :=
            condLabelMeasure_isProbabilityMeasure μ cls hu_pos
          have hmass_lu : (ν_fam u) (Prod.fst ⁻¹' S_sub l) =
              (condLabelMeasure μ cls u) (Prod.fst ⁻¹' S_sub l) := by
            rw [← (hν_spec u hu).2.1.2.2.2.1,
              Measure.map_apply measurable_fst_snd_fst' (measurable_fst hEl)]
            rfl
          by_cases hlu : l ∈ activeCriteria (condLabelMeasure μ cls u) S_sub
          · obtain ⟨hint_lu, hle_lu⟩ := (hν_spec u hu).2.1.2.2.2.2.2 l hlu
            have hsub_pos : 0 < subsourceProb (condLabelMeasure μ cls u) (S_sub l) :=
              (mem_activeCriteria_iff _ _ _).mp hlu
            have hne_lu : (ν_fam u) (Prod.fst ⁻¹' S_sub l) ≠ 0 := by
              rw [hmass_lu]; exact (subsourceProb_pos_iff _ _).mp hsub_pos
            have := (hν_spec u hu).1
            have hres_u : ((ν_fam u).restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd =
                (condLabelMeasure μ cls u) (Prod.fst ⁻¹' S_sub l) •
                  (((ν_fam u)[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
              rw [restrict_eq_smul_cond' hne_lu (measure_ne_top _ _),
                Measure.map_smul _ measurable_snd.aemeasurable, hmass_lu]
            rw [hres_u, smul_smul]
            have hprod_ne_top : μ ((cls ∘ Prod.snd) ⁻¹' {u}) *
                (condLabelMeasure μ cls u) (Prod.fst ⁻¹' S_sub l) ≠ ⊤ :=
              ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _)
            refine ⟨hint_lu.smul_measure hprod_ne_top, ?_⟩
            rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ← Measure.real,
              ← labelProb_def, ← Measure.real, ← subsourceProb_def,
              ← jointSubsourceLabelProb_eq_mul_subsourceProb μ S_sub hcls l hu_pos,
              integral_map measurable_snd.aemeasurable hint_lu.aestronglyMeasurable]
            exact mul_le_mul_of_nonneg_left hle_lu (jointSubsourceLabelProb_nonneg _ _ _ _ _)
          · have hsub0 : subsourceProb (condLabelMeasure μ cls u) (S_sub l) = 0 :=
              le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hlu))
                (subsourceProb_nonneg _ _)
            have h0_lu : (ν_fam u) (Prod.fst ⁻¹' S_sub l) = 0 := by
              rw [hmass_lu]; exact (subsourceProb_eq_zero_iff _ _).mp hsub0
            have hj0 : jointSubsourceLabelProb μ S_sub cls l u = 0 := by
              rw [jointSubsourceLabelProb_eq_mul_subsourceProb μ S_sub hcls l hu_pos, hsub0,
                mul_zero]
            rw [Measure.restrict_eq_zero.mpr h0_lu, Measure.map_zero, smul_zero, hj0, zero_mul]
            exact ⟨integrable_zero_measure, by simp⟩
        have hint_res : Integrable (Function.uncurry (d l))
            ((ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
          rw [hres_sum]
          exact integrable_finset_sum_measure' fun u hu ↦ (hterm_u u hu).1
        have hcond_eq : (ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd =
            (μ (Prod.fst ⁻¹' S_sub l))⁻¹ • ((ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
          change ((ν (Prod.fst ⁻¹' S_sub l))⁻¹ • ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd = _
          rw [Measure.map_smul _ measurable_snd.aemeasurable, hν_El]
        have hint_cond : Integrable (Function.uncurry (d l))
            ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
          rw [hcond_eq]
          exact hint_res.smul_measure
            (ENNReal.inv_ne_top.mpr ((subsourceProb_pos_iff _ _).mp hl_pos))
        refine ⟨hint_cond, ?_⟩
        have h1 : (∫ t, d l t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l])) =
            (subsourceProb μ (S_sub l))⁻¹ *
              (∫ p, Function.uncurry (d l) p
                ∂((ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd)) := by
          change (∫ t, Function.uncurry (d l) t.2 ∂(ν[|Prod.fst ⁻¹' S_sub l])) = _
          rw [← integral_map measurable_snd.aemeasurable hint_cond.aestronglyMeasurable, hcond_eq,
            integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, ← subsourceProb_def,
            smul_eq_mul]
        rw [h1, inv_mul_le_iff₀ hl_pos, hres_sum,
          integral_finset_sum_measure' fun u hu ↦ (hterm_u u hu).1]
        exact (Finset.sum_le_sum fun u hu ↦ (hterm_u u hu).2).trans (hδ_sum l)
      refine (labelRD_le_of_isAdmissibleRV hcls hν_adm).trans ?_
      rw [bitCondMutualInfoRV_def]
      have hsum_act : (∑ u : U, ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) *
            bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
              (ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}])) =
          ∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
            bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (ν_fam u) := by
        symm
        refine (Finset.sum_congr rfl fun u hu ↦ by
          rw [hlabel_ofReal u, ← hν_mass_u u, ← hν_cond_u u hu]).trans ?_
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        have h0 : μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 :=
          (labelProb_eq_zero_iff μ cls u).mp (le_antisymm
            (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _))
        rw [hν_mass_u u, h0, zero_mul]
      rw [hsum_act]
      calc ∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
              bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (ν_fam u)
          ≤ ∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
              (optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u) + (ε : ℝ≥0∞)) :=
            Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hν_spec u hu).2.2.le bot_le
        _ = (∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
              optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)) +
            (∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u)) * (ε : ℝ≥0∞) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
              optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)) + (ε : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ labelProb_nonneg μ cls u),
              sum_labelProb_activeLabels μ hcls, ENNReal.ofReal_one, one_mul]
  · rw [labelRD_def]
    refine le_sInf ?_
    rintro _ ⟨ν, hprob_ν, hadm, rfl⟩
    have hν_mass_u : ∀ u : U,
        ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) = μ ((cls ∘ Prod.snd) ⁻¹' {u}) := fun u ↦ by
      rw [← hadm.2.2.2.1, Measure.map_apply measurable_fst_snd_fst' (hEu_SX u)]
      rfl
    let ν_u : U → Measure (S × X × Xhat) := fun u ↦
      ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]
    have hν_u_prob : ∀ u ∈ activeLabels μ cls, IsProbabilityMeasure (ν_u u) := fun u hu ↦
      cond_isProbabilityMeasure (by
        rw [hν_mass_u u]; exact (labelProb_pos_iff μ cls u).mp ((mem_activeLabels_iff _ _ _).mp hu))
    have hν_u_marg : ∀ u ∈ activeLabels μ cls,
        (ν_u u).map (fun t ↦ (t.1, t.2.1)) = condLabelMeasure μ cls u := by
      intro u _
      ext A hA
      rw [Measure.map_apply measurable_fst_snd_fst' hA, condLabelMeasure_def,
        cond_apply (hEu_T u), cond_apply (hEu_SX u), hν_mass_u u, ← hadm.2.2.2.1,
        Measure.map_apply measurable_fst_snd_fst' ((hEu_SX u).inter hA)]
      rfl
    have hν_u_CI : ∀ u ∈ activeLabels μ cls,
        SubsigmaCondIndep
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
          (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) (ν_u u) := by
      intro u _
      exact SubsigmaCondIndep.cond (measurable_fst.comp measurable_snd).comap_le
        measurable_fst.comap_le (measurable_snd.comp measurable_snd).comap_le
        hadm.2.2.2.2.1 ⟨cls ⁻¹' {u}, hcls (measurableSet_singleton u), rfl⟩
    let δ : Λ → U → ℝ := fun l u ↦
      if u ∈ activeLabels μ cls ∧ l ∈ activeCriteria (condLabelMeasure μ cls u) S_sub then
        ∫ t, d l t.2.1 t.2.2 ∂((ν_u u)[|Prod.fst ⁻¹' S_sub l])
      else 0
    have hδ_nn : ∀ l u, 0 ≤ δ l u := fun l u ↦ by
      dsimp only [δ]; split_ifs
      · exact integral_nonneg fun t ↦ hd l t.2.1 t.2.2
      · exact le_rfl
    have hν_u_adm : ∀ u ∈ activeLabels μ cls,
        IsAdmissibleRV (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)
          (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) (ν_u u) := by
      intro u hu
      have hu_pos : 0 < labelProb μ cls u := (mem_activeLabels_iff _ _ _).mp hu
      have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls u) :=
        condLabelMeasure_isProbabilityMeasure μ cls hu_pos
      refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
        measurable_snd.comp measurable_snd, hν_u_marg u hu, hν_u_CI u hu, fun l hlu ↦ ?_⟩
      have hEl : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
      have hsub_pos : 0 < subsourceProb (condLabelMeasure μ cls u) (S_sub l) :=
        (mem_activeCriteria_iff _ _ _).mp hlu
      have hj_pos : 0 < jointSubsourceLabelProb μ S_sub cls l u := by
        rw [jointSubsourceLabelProb_eq_mul_subsourceProb μ S_sub hcls l hu_pos]
        exact mul_pos hu_pos hsub_pos
      have hl_act : l ∈ activeCriteria μ S_sub := by
        rw [mem_activeCriteria_iff, subsourceProb_pos_iff]
        intro h0
        have hj0 := jointSubsourceLabelProb_eq_zero_of_subsourceProb_eq_zero μ S_sub cls
          ((subsourceProb_eq_zero_iff μ (S_sub l)).mpr h0) u
        linarith
      have hcond_inter : (ν_u u)[|Prod.fst ⁻¹' S_sub l] =
          ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l] :=
        cond_cond_eq_cond_inter' (hEu_T u) (measurable_fst hEl)
          (by rw [hν_mass_u u]; exact (labelProb_pos_iff μ cls u).mp hu_pos)
          (measure_ne_top ν _)
      have hmass_inter : ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l) =
          μ (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}) := by
        rw [← hadm.2.2.2.1,
          Measure.map_apply measurable_fst_snd_fst' ((measurable_fst hEl).inter (hEu_SX u)),
          Set.inter_comm]
        rfl
      have hne_inter :
          ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l) ≠ 0 := by
        rw [hmass_inter]
        intro h0
        rw [jointSubsourceLabelProb_def, Measure.real, h0, ENNReal.toReal_zero] at hj_pos
        exact lt_irrefl 0 hj_pos
      have hhint_l := (hadm.2.2.2.2.2 l hl_act).1
      have hν_El : ν (Prod.fst ⁻¹' S_sub l) = μ (Prod.fst ⁻¹' S_sub l) := by
        rw [← hadm.2.2.2.1, Measure.map_apply measurable_fst_snd_fst' (measurable_fst hEl)]
        rfl
      have hint_res_l : Integrable (Function.uncurry (d l))
          ((ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
        have hne_l : ν (Prod.fst ⁻¹' S_sub l) ≠ 0 := by
          rw [hν_El]
          exact (subsourceProb_pos_iff _ _).mp ((mem_activeCriteria_iff _ _ _).mp hl_act)
        rw [restrict_eq_smul_cond' hne_l (measure_ne_top ν _),
          Measure.map_smul _ measurable_snd.aemeasurable]
        exact hhint_l.smul_measure (measure_ne_top ν _)
      have hint_cond : Integrable (Function.uncurry (d l))
          (((ν_u u)[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
        rw [hcond_inter]
        change Integrable _ (((ν _)⁻¹ • ν.restrict _).map Prod.snd)
        rw [Measure.map_smul _ measurable_snd.aemeasurable]
        refine (hint_res_l.mono_measure (Measure.map_mono
          (Measure.restrict_mono Set.inter_subset_right le_rfl) measurable_snd)).smul_measure
          (ENNReal.inv_ne_top.mpr hne_inter)
      refine ⟨hint_cond, ?_⟩
      dsimp only [δ]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hu, hlu⟩)]
    have hδ_sum : ∀ l : Λ, ∑ u ∈ activeLabels μ cls,
        jointSubsourceLabelProb μ S_sub cls l u * δ l u ≤ subsourceProb μ (S_sub l) * D l := by
      intro l
      have hEl : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
      by_cases hl : l ∈ activeCriteria μ S_sub
      · have hl_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
        have hν_El : ν (Prod.fst ⁻¹' S_sub l) = μ (Prod.fst ⁻¹' S_sub l) := by
          rw [← hadm.2.2.2.1, Measure.map_apply measurable_fst_snd_fst' (measurable_fst hEl)]
          rfl
        have hne_l : ν (Prod.fst ⁻¹' S_sub l) ≠ 0 := by
          rw [hν_El]; exact (subsourceProb_pos_iff _ _).mp hl_pos
        have hhint_l := (hadm.2.2.2.2.2 l hl).1
        have hint_res_l : Integrable (Function.uncurry (d l))
            ((ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
          rw [restrict_eq_smul_cond' hne_l (measure_ne_top ν _),
            Measure.map_smul _ measurable_snd.aemeasurable]
          exact hhint_l.smul_measure (measure_ne_top ν _)
        have hres_piece : ∀ u : U,
            Integrable (Function.uncurry (d l))
              ((ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                Prod.fst ⁻¹' S_sub l)).map Prod.snd) := fun u ↦
          hint_res_l.mono_measure (Measure.map_mono
            (Measure.restrict_mono Set.inter_subset_right le_rfl) measurable_snd)
        have hterm : ∀ u ∈ activeLabels μ cls,
            jointSubsourceLabelProb μ S_sub cls l u * δ l u =
              ∫ p, Function.uncurry (d l) p
                ∂((ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)).map Prod.snd) := by
          intro u hu
          have hu_pos : 0 < labelProb μ cls u := (mem_activeLabels_iff _ _ _).mp hu
          have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls u) :=
            condLabelMeasure_isProbabilityMeasure μ cls hu_pos
          have hmass_inter :
              ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l) =
                μ (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}) := by
            rw [← hadm.2.2.2.1,
              Measure.map_apply measurable_fst_snd_fst' ((measurable_fst hEl).inter (hEu_SX u)),
              Set.inter_comm]
            rfl
          dsimp only [δ]
          by_cases hlu : l ∈ activeCriteria (condLabelMeasure μ cls u) S_sub
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hu, hlu⟩)]
            have hsub_pos : 0 < subsourceProb (condLabelMeasure μ cls u) (S_sub l) :=
              (mem_activeCriteria_iff _ _ _).mp hlu
            have hj_pos : 0 < jointSubsourceLabelProb μ S_sub cls l u := by
              rw [jointSubsourceLabelProb_eq_mul_subsourceProb μ S_sub hcls l hu_pos]
              exact mul_pos hu_pos hsub_pos
            have hne_inter :
                ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l) ≠ 0 := by
              rw [hmass_inter]
              intro h0
              rw [jointSubsourceLabelProb_def, Measure.real, h0, ENNReal.toReal_zero] at hj_pos
              exact lt_irrefl 0 hj_pos
            have hcond_inter : (ν_u u)[|Prod.fst ⁻¹' S_sub l] =
                ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l] :=
              cond_cond_eq_cond_inter' (hEu_T u) (measurable_fst hEl)
                (by rw [hν_mass_u u]; exact (labelProb_pos_iff μ cls u).mp hu_pos)
                (measure_ne_top ν _)
            have hint_cond := ((hν_u_adm u hu).2.2.2.2.2 l hlu).1
            have hres_eq : (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)).map Prod.snd =
                μ (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}) •
                  (((ν_u u)[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
              rw [hcond_inter, restrict_eq_smul_cond' hne_inter (measure_ne_top ν _),
                Measure.map_smul _ measurable_snd.aemeasurable, hmass_inter]
            rw [hres_eq, integral_smul_measure, smul_eq_mul, ← Measure.real,
              ← jointSubsourceLabelProb_def,
              integral_map measurable_snd.aemeasurable hint_cond.aestronglyMeasurable]
            rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlu h.2), mul_zero]
            have hsub0 : subsourceProb (condLabelMeasure μ cls u) (S_sub l) = 0 :=
              le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hlu))
                (subsourceProb_nonneg _ _)
            have hj0 : jointSubsourceLabelProb μ S_sub cls l u = 0 := by
              rw [jointSubsourceLabelProb_eq_mul_subsourceProb μ S_sub hcls l hu_pos, hsub0,
                mul_zero]
            have h0_inter :
                ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l) = 0 := by
              rw [hmass_inter]
              rw [jointSubsourceLabelProb_def, Measure.real, ENNReal.toReal_eq_zero_iff] at hj0
              exact hj0.resolve_right (measure_ne_top μ _)
            rw [Measure.restrict_eq_zero.mpr h0_inter, Measure.map_zero, integral_zero_measure]
        have hres_decomp : (ν.restrict (Prod.fst ⁻¹' S_sub l)).map Prod.snd =
            ∑ u ∈ activeLabels μ cls,
              (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                Prod.fst ⁻¹' S_sub l)).map Prod.snd := by
          rw [← map_finset_sum' _ _ measurable_snd]
          congr 1
          ext A hA
          rw [Measure.restrict_apply hA, FunLike.coe_sum, Finset.sum_apply]
          have hfull : (∑ u ∈ activeLabels μ cls,
                (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)) A) =
              ∑ u : U, (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                Prod.fst ⁻¹' S_sub l)) A := by
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
            have h0 : μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 :=
              (labelProb_eq_zero_iff μ cls u).mp (le_antisymm
                (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _))
            have h0' : ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                Prod.fst ⁻¹' S_sub l) = 0 :=
              measure_mono_null Set.inter_subset_left (hν_mass_u u ▸ h0)
            rw [Measure.restrict_eq_zero.mpr h0']; rfl
          rw [hfull]
          have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦
              A ∩ ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l)) := by
            intro u₁ u₂ hne
            rw [Function.onFun, Set.disjoint_left]
            intro t ht₁ ht₂
            exact hne (ht₁.2.1.symm.trans ht₂.2.1)
          have hunion : (⋃ u : U,
              A ∩ ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l)) =
              A ∩ Prod.fst ⁻¹' S_sub l := by
            ext t; simp
          symm
          calc ∑ u : U, (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)) A
              = ∑ u : U, ν (A ∩ ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)) :=
                Finset.sum_congr rfl fun u _ ↦ Measure.restrict_apply hA
            _ = ν (⋃ u : U, A ∩ ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} ∩
                  Prod.fst ⁻¹' S_sub l)) := by
                rw [measure_iUnion hdisj fun u ↦ hA.inter ((hEu_T u).inter (measurable_fst hEl)),
                  tsum_fintype]
            _ = ν (A ∩ Prod.fst ⁻¹' S_sub l) := by rw [hunion]
        rw [Finset.sum_congr rfl hterm, ← integral_finset_sum_measure' fun u _ ↦ hres_piece u,
          ← hres_decomp, restrict_eq_smul_cond' hne_l (measure_ne_top ν _),
          Measure.map_smul _ measurable_snd.aemeasurable, hν_El,
          integral_smul_measure, smul_eq_mul, ← Measure.real, ← subsourceProb_def,
          integral_map measurable_snd.aemeasurable hhint_l.aestronglyMeasurable]
        exact mul_le_mul_of_nonneg_left (hadm.2.2.2.2.2 l hl).2 hl_pos.le
      · have hp0 : subsourceProb μ (S_sub l) = 0 :=
          le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hl))
            (subsourceProb_nonneg _ _)
        have hsum0 : (∑ u ∈ activeLabels μ cls,
            jointSubsourceLabelProb μ S_sub cls l u * δ l u) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            rw [jointSubsourceLabelProb_eq_zero_of_subsourceProb_eq_zero μ S_sub cls hp0 u,
              zero_mul]
        rw [hsum0, hp0, zero_mul]
    have hmem_δ :
        (∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
          optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)) ∈
        {r : ℝ≥0∞ | ∃ δ : Λ → U → ℝ, IsDistortionAllocation μ S_sub cls D δ ∧
          r = ∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
            optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)} :=
      ⟨δ, ⟨hδ_nn, hδ_sum⟩, rfl⟩
    refine (sInf_le hmem_δ).trans ?_
    rw [bitCondMutualInfoRV_def]
    have hsum_act : (∑ u : U, ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) *
          bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (ν_u u)) =
        ∑ u ∈ activeLabels μ cls, ENNReal.ofReal (labelProb μ cls u) *
          bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (ν_u u) := by
      symm
      refine (Finset.sum_congr rfl fun u _ ↦ by rw [hlabel_ofReal u, ← hν_mass_u u]).trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      have h0 : μ ((cls ∘ Prod.snd) ⁻¹' {u}) = 0 :=
        (labelProb_eq_zero_iff μ cls u).mp (le_antisymm
          (not_lt.mp ((mem_activeLabels_iff _ _ _).not.mp hu)) (labelProb_nonneg _ _ _))
      rw [hν_mass_u u, h0, zero_mul]
    rw [hsum_act]
    refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ bot_le
    rw [optRD_def]
    exact sInf_le ⟨ν_u u, hν_u_prob u hu, hν_u_adm u hu, rfl⟩

end MarkovAndAllocation

section FiniteAlphabetBridges

variable {S X U Λ : Type*}

/-- Finite-alphabet evaluation of `labelProb` on `pSX.toMeasure`. -/
lemma labelProb_toMeasure [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) (u : U) :
    labelProb pSX.toMeasure cls u =
      @Finset.sum (S × X) ℝ _ Finset.univ (fun p ↦
        @ite ℝ (cls p.2 = u) (Classical.propDecidable _) (pSX p).toReal 0) := by
  classical
  rw [labelProb_def, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by
      by_cases hp : p ∈ (cls ∘ Prod.snd) ⁻¹' {u}
      · rw [Set.indicator_of_mem hp]; exact pSX.apply_ne_top p
      · rw [Set.indicator_of_notMem hp]; exact ENNReal.zero_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : cls p.2 = u <;> simp [hp]

/-- Finite-alphabet vanishing characterization of `labelProb pSX.toMeasure cls u`. -/
lemma labelProb_toMeasure_eq_zero_iff [Finite S] [Finite X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) (u : U) :
    labelProb pSX.toMeasure cls u = 0 ↔ ∀ s : S, ∀ x : X, cls x = u → pSX (s, x) = 0 := by
  have hmeas : MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) :=
    ((cls ∘ Prod.snd) ⁻¹' {u}).toFinite.measurableSet
  rw [labelProb_eq_zero_iff, PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
  simp only [PMF.mem_support_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
    Prod.forall]
  exact ⟨fun h s x hx ↦ by_contra fun hne ↦ h s x hne hx, fun h s x hne hx ↦ hne (h s x hx)⟩

/-- Finite-alphabet evaluation of `jointSubsourceLabelProb` on `pSX.toMeasure`. -/
lemma jointSubsourceLabelProb_toMeasure [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (S_sub : Λ → Set S) (cls : X → U) (l : Λ) (u : U) :
    jointSubsourceLabelProb pSX.toMeasure S_sub cls l u =
      @Finset.sum (S × X) ℝ _ Finset.univ (fun p ↦
        @ite ℝ (cls p.2 = u) (Classical.propDecidable _)
          ((S_sub l).indicator (fun _ ↦ (pSX p).toReal) p.1) 0) := by
  classical
  rw [jointSubsourceLabelProb_def, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by
      by_cases hp : p ∈ Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}
      · rw [Set.indicator_of_mem hp]; exact pSX.apply_ne_top p
      · rw [Set.indicator_of_notMem hp]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hs : p.1 ∈ S_sub l <;> by_cases hx : cls p.2 = u <;> simp [hs, hx]

/-- Finite-alphabet conditional joint PMF $P_u$ of $(S, X)$ given $c(X) = u$ (falling back to a
point mass on `pSX`'s support when $\Pr[c(X) = u] = 0$). -/
def condLabelPMF [Fintype S] [Fintype X]
    (pSX : PMF (S × X)) (cls : X → U) (u : U) : PMF (S × X) := by
  classical
  let q : ℝ := ∑ p : S × X, if cls p.2 = u then (pSX p).toReal else 0
  exact if hu : 0 < q then
    PMF.ofFintype (fun p : S × X ↦
      ENNReal.ofReal ((if cls p.2 = u then (pSX p).toReal else 0) / q))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg
            (fun p _ ↦ div_nonneg (by split_ifs <;> positivity) hu.le),
          ← Finset.sum_div]
        change ENNReal.ofReal (q / q) = 1
        rw [div_self hu.ne', ENNReal.ofReal_one])
  else PMF.pure pSX.support_nonempty.choose

/-- Pointwise ENNReal evaluation of `condLabelPMF` at `(s, x)` when `0 < labelProb pSX.toMeasure`
and `cls x = u`. -/
lemma condLabelPMF_apply_eq_div [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (s : S) {x : X} (hx : cls x = u) :
    condLabelPMF pSX cls u (s, x) =
      pSX (s, x) / ENNReal.ofReal (labelProb pSX.toMeasure cls u) := by
  classical
  have hq : (∑ p : S × X, if cls p.2 = u then (pSX p).toReal else 0) =
      labelProb pSX.toMeasure cls u := (labelProb_toMeasure pSX cls u).symm
  have hq_pos : 0 < ∑ p : S × X, if cls p.2 = u then (pSX p).toReal else 0 := by rwa [hq]
  dsimp only [condLabelPMF]
  rw [dite_eq_left hq_pos, PMF.ofFintype_apply, hq,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hx),
    ENNReal.ofReal_div_of_pos hu, ENNReal.ofReal_toReal (pSX.apply_ne_top _)]

/-- Pointwise real evaluation of `condLabelPMF` when `cls x = u`. -/
lemma condLabelPMF_apply_of_eq [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    (s : S) {x : X} (hx : cls x = u) :
    (condLabelPMF pSX cls u (s, x)).toReal =
      (pSX (s, x)).toReal / labelProb pSX.toMeasure cls u := by
  rw [condLabelPMF_apply_eq_div pSX cls hu s hx, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hu.le]

/-- `condLabelPMF pSX cls u (s, x) = 0` whenever `cls x ≠ u`. -/
lemma condLabelPMF_apply_of_ne [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    {s : S} {x : X} (hx : cls x ≠ u) :
    condLabelPMF pSX cls u (s, x) = 0 := by
  classical
  have hq : (∑ p : S × X, if cls p.2 = u then (pSX p).toReal else 0) =
      labelProb pSX.toMeasure cls u := (labelProb_toMeasure pSX cls u).symm
  have hq_pos : 0 < ∑ p : S × X, if cls p.2 = u then (pSX p).toReal else 0 := by rwa [hq]
  dsimp only [condLabelPMF]
  rw [dite_eq_left hq_pos, PMF.ofFintype_apply]
  simp [hx]

/-- `condLabelPMF pSX cls u (s, x) = 0` whenever `pSX (s, x) = 0`. -/
lemma condLabelPMF_apply_eq_zero [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u)
    {s : S} {x : X} (hp : pSX (s, x) = 0) :
    condLabelPMF pSX cls u (s, x) = 0 := by
  by_cases hx : cls x = u
  · rw [condLabelPMF_apply_eq_div pSX cls hu s hx, hp, ENNReal.zero_div]
  · exact condLabelPMF_apply_of_ne pSX cls hu hx

/-- Finite-alphabet bridge: `(condLabelPMF pSX cls u).toMeasure` equals
`condLabelMeasure pSX.toMeasure cls u` for every active label `u`. -/
lemma condLabelPMF_toMeasure_eq_condLabelMeasure [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (cls : X → U) {u : U} (hu : 0 < labelProb pSX.toMeasure cls u) :
    (condLabelPMF pSX cls u).toMeasure = condLabelMeasure pSX.toMeasure cls u := by
  have hEu : MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) :=
    ((cls ∘ Prod.snd) ⁻¹' {u}).toFinite.measurableSet
  refine measure_eq_of_singleton fun ⟨s, x⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    condLabelMeasure_def, cond_apply hEu, Set.inter_comm]
  by_cases hx : cls x = u
  · have hmem : (s, x) ∈ (cls ∘ Prod.snd) ⁻¹' {u} := hx
    rw [Set.singleton_inter_of_mem hmem,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      condLabelPMF_apply_eq_div pSX cls hu s hx,
      show pSX.toMeasure ((cls ∘ Prod.snd) ⁻¹' {u}) =
        ENNReal.ofReal (labelProb pSX.toMeasure cls u) by
        rw [labelProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)],
      div_eq_mul_inv, mul_comm]
  · have hnmem : (s, x) ∉ (cls ∘ Prod.snd) ⁻¹' {u} := hx
    rw [Set.singleton_inter_of_notMem hnmem, measure_empty, mul_zero,
      condLabelPMF_apply_of_ne pSX cls hu hx]

end FiniteAlphabetBridges

end Papers.arxiv_2405_11818

end
