module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v1), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.Defs

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

/-!
# Properties of Composite-Source Rate-Distortion Functions (`arXiv:2405.11818v1`)

Properties of $R^*(D)$, $R^{\mathrm{C}}(D)$, and $R^{\mathrm{G}}(D)$ from Section III-B of
Jiakun Liu, H. Vincent Poor, Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for
Composite Sources Under Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v1`). All
results in this file hold on general measurable spaces $\mathcal{X}, \hat{\mathcal{X}}$ with
finite state, criterion, and label alphabets $\mathcal{S}, \Lambda, \mathcal{U}$.

## Main declarations

- Information-gap identities (`\eqref{e:results.properties.igai}`–`(13)`) and ordering
  $R^{\mathrm{G}}(D) \le R^*(D) \le R^{\mathrm{C}}(D) = R^{\mathrm{G}}(D) + H(c(X))$
  (Corollary 1):
  `bitMutualInfoRV_eq_cond_cls_add`, `bitMutualInfoRV_pair_cls_eq_add_condEntropy`,
  `bitMutualInfoRV_pair_cls_eq_cond_add_entropy`, `labelRD_le_optRD`, `optRD_le_ctcRD`,
  `ctcRD_eq_labelRD_add_entropy`.
- Effective distortion $\hat{d}_\lambda$ (`\eqref{e:results.properties.classical}`) and classical-RD
  reformulation (Corollary 2):
  `condSubsourceProb`, `effectiveDistortion`, `IsEffectiveAdmissibleRV`,
  `integral_effectiveDistortion_eq_cond`, `optRD_eq_sInf_effectiveAdmissibleRV`.
- One-measure-for-one-subsource identity $R^{\mathrm{O}}(\delta) = \inf_{D \in A(\delta)} R^*(D)$
  (Corollary 3): `classicalRD_eq_sInf_optRD`.
- Augmented-alphabet characterization $R^{\mathrm{C}}(D) = \tilde{R}(\tilde{D})$
  (Corollary 4):
  `augDistortion`, `augSubsource`, `augLevel`, `ctcRD_eq_aug_optRD`.
- Monotonicity and convexity of $R^*$, $R^{\mathrm{C}}$, and $R^{\mathrm{G}}$
  (Corollary 5):
  `optRD_antitone`, `ctcRD_antitone`, `labelRD_antitone`,
  `optRD_convex`, `ctcRD_convex`, `labelRD_convex`.

## Source correspondence

- `\eqref{e:results.properties.igai}`, `\eqref{e:results.properties.igae}`, `(13)` (Section III-B):
  `bitMutualInfoRV_eq_cond_cls_add`, `bitMutualInfoRV_pair_cls_eq_add_condEntropy`,
  `bitMutualInfoRV_pair_cls_eq_cond_add_entropy`.
- `\label{cor:results.properties.order}` (Corollary 1):
  `labelRD_le_optRD`, `optRD_le_ctcRD`, `ctcRD_eq_labelRD_add_entropy`.
- `\label{cor:results.properties.classical}` (Corollary 2):
  `condSubsourceProb`, `effectiveDistortion`, `IsEffectiveAdmissibleRV`,
  `integral_effectiveDistortion_eq_cond`, `optRD_eq_sInf_effectiveAdmissibleRV`.
- `\label{cor:results.properties.omos}` (Corollary 3): `classicalRD_eq_sInf_optRD`.
- `\label{cor:results.properties.admeasure}` (Corollary 4):
  `augDistortion`, `augSubsource`, `augLevel`, `ctcRD_eq_aug_optRD`.
- `\label{cor:results.properties.convexity}` (Corollary 5):
  `optRD_antitone`, `ctcRD_antitone`, `labelRD_antitone`,
  `optRD_convex`, `ctcRD_convex`, `labelRD_convex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Helpers

private lemma sInf_image_add_const {α : Type*} (P : α → Prop) (g : α → ℝ≥0∞) (c : ℝ≥0∞) :
    sInf {r : ℝ≥0∞ | ∃ a, P a ∧ r = g a + c} =
      sInf {r : ℝ≥0∞ | ∃ a, P a ∧ r = g a} + c := by
  set S₀ : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ a, P a ∧ r = g a}
  set S₁ : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ a, P a ∧ r = g a + c}
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (sInf S₀) ⊤ with htop | hfin
    · rw [htop, top_add]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt : sInf S₀ < sInf S₀ + (ε : ℝ≥0∞) :=
        ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.mpr hε.ne')
      obtain ⟨r, ⟨a, ha, rfl⟩, hle⟩ := sInf_lt_iff.mp hlt
      have hs1 : sInf S₁ ≤ g a + c := sInf_le ⟨a, ha, rfl⟩
      calc sInf S₁ ≤ g a + c := hs1
        _ ≤ (sInf S₀ + (ε : ℝ≥0∞)) + c := add_le_add_left hle.le c
        _ = (sInf S₀ + c) + (ε : ℝ≥0∞) := by ac_rfl
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    have hmem : g a ∈ S₀ := ⟨a, ha, rfl⟩
    exact add_le_add_left (sInf_le hmem) c

private lemma measurable_fst_snd_fst {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (fun t : S × X × Y ↦ (t.1, t.2.1)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private lemma integrable_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {m : ι → Measure α} {f : α → ℝ} (h : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {m : ι → Measure α} {f : α → ℝ} (h : ∀ i ∈ s, Integrable f (m i)) :
    (∫ x, f x ∂(∑ i ∈ s, m i)) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

private lemma measure_eq_sum_restrict_fst {S Y : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y]
    (ν : Measure (S × Y)) :
    ν = ∑ s : S, ν.restrict (Prod.fst ⁻¹' {s}) := by
  ext E hE
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hdisj : Pairwise (Function.onFun Disjoint fun s : S ↦ E ∩ Prod.fst ⁻¹' {s}) := by
    intro s₁ s₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hunion : (⋃ s : S, E ∩ Prod.fst ⁻¹' {s}) = E := by ext ⟨s, y⟩; simp
  have hmeas : ∀ s : S, MeasurableSet (E ∩ Prod.fst ⁻¹' {s}) := fun s ↦
    hE.inter (measurable_fst (measurableSet_singleton s))
  calc ν E = ν (⋃ s : S, E ∩ Prod.fst ⁻¹' {s}) := by rw [hunion]
    _ = ∑ s : S, ν (E ∩ Prod.fst ⁻¹' {s}) := by rw [measure_iUnion hdisj hmeas, tsum_fintype]
    _ = ∑ s : S, (ν.restrict (Prod.fst ⁻¹' {s})) E :=
        Finset.sum_congr rfl fun s _ ↦ (Measure.restrict_apply hE).symm

private lemma map_finset_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (m : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  ext E hE
  rw [Measure.map_apply hf hE, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply hf hE).symm

private lemma restrict_eq_smul_cond {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Set α} (h0 : μ E ≠ 0) (htop : μ E ≠ ⊤) :
    μ.restrict E = μ E • μ[|E] := by
  change μ.restrict E = μ E • ((μ E)⁻¹ • μ.restrict E)
  rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

end Helpers

section OrderingAndGap

variable {Ω S X Xhat U Λ : Type*}

/-- **Equation (11)** (`\eqref{e:results.properties.igai}`):
$I(X; \hat{X}) = I(X; \hat{X} \mid c(X)) + I(c(X); \hat{X})$. -/
theorem bitMutualInfoRV_eq_cond_cls_add [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Xhat] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv) {cls : X → U} (hcls : Measurable cls) :
    bitMutualInfoRV X_rv Xhat_rv P =
      bitCondMutualInfoRV X_rv Xhat_rv (cls ∘ X_rv) P +
        bitMutualInfoRV (cls ∘ X_rv) Xhat_rv P :=
  bitMutualInfoRV_eq_bitCondMutualInfoRV_add hX hXhat hcls

/-- **Equation (12)** (`\eqref{e:results.properties.igae}`):
$I(X; \hat{X}, c(X)) = I(X; \hat{X}) + H(c(X) \mid \hat{X})$. -/
theorem bitMutualInfoRV_pair_cls_eq_add_condEntropy [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Xhat] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv) {cls : X → U} (hcls : Measurable cls) :
    bitMutualInfoRV X_rv (fun ω ↦ (Xhat_rv ω, cls (X_rv ω))) P =
      bitMutualInfoRV X_rv Xhat_rv P + bitCondEntropyRV (cls ∘ X_rv) Xhat_rv P :=
  (bitCondMutualInfoRV_add_bitEntropyRV_eq hX hXhat hcls).2

/-- **Equation (13)**: $I(X; \hat{X}, c(X)) = I(X; \hat{X} \mid c(X)) + H(c(X))$. -/
theorem bitMutualInfoRV_pair_cls_eq_cond_add_entropy [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Xhat] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv) {cls : X → U} (hcls : Measurable cls) :
    bitMutualInfoRV X_rv (fun ω ↦ (Xhat_rv ω, cls (X_rv ω))) P =
      bitCondMutualInfoRV X_rv Xhat_rv (cls ∘ X_rv) P + bitEntropyRV (cls ∘ X_rv) P :=
  (bitCondMutualInfoRV_add_bitEntropyRV_eq hX hXhat hcls).1

/-- **Corollary 1 (part 1)**:
$R^{\mathrm{G}}(D) \le R^*(D)$ for every family $D$ of distortion levels on general measurable
spaces `X`, `Xhat`. -/
theorem labelRD_le_optRD [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    labelRD μ d S_sub cls D ≤ optRD μ d S_sub D := by
  rw [optRD_def]
  refine le_sInf ?_
  rintro _ ⟨ν, hν, hadm, rfl⟩
  exact (labelRD_le_of_isAdmissibleRV hcls hadm).trans
    (bitCondMutualInfoRV_le_bitMutualInfoRV hadm.2.1 hadm.2.2.1 hcls)

/-- **Corollary 1 (part 2)**:
$R^*(D) \le R^{\mathrm{C}}(D)$ for every family $D$ of distortion levels on general measurable
spaces `X`, `Xhat`. -/
theorem optRD_le_ctcRD [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat] [MeasurableSpace U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    optRD μ d S_sub D ≤ ctcRD μ d S_sub cls D := by
  rw [ctcRD_def]
  refine le_sInf ?_
  rintro _ ⟨ν, hν, hadm, rfl⟩
  refine (optRD_le_of_isAdmissibleRV hadm).trans ?_
  exact bitMutualInfoRV_comp_le (P := ν) hadm.2.1.aemeasurable
    (hadm.2.2.1.prodMk (hcls.comp hadm.2.1)).aemeasurable
    measurable_id (measurable_fst : Measurable (Prod.fst : Xhat × U → Xhat))

/-- **Corollary 1 (part 3)**:
$R^{\mathrm{C}}(D) = R^{\mathrm{G}}(D) + H(c(X))$ for every family $D$ of distortion levels on
general measurable spaces `X`, `Xhat`. -/
theorem ctcRD_eq_labelRD_add_entropy [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    ctcRD μ d S_sub cls D =
      labelRD μ d S_sub cls D + bitEntropyRV (cls ∘ Prod.snd) μ := by
  have hent_eq : ∀ (ν : Measure (S × X × Xhat)),
      ν.map (fun t ↦ (t.1, t.2.1)) = μ →
      bitEntropyRV (fun t : S × X × Xhat ↦ cls t.2.1) ν = bitEntropyRV (cls ∘ Prod.snd) μ := by
    intro ν hmarg
    rw [bitEntropyRV_def, bitEntropyRV_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def]
    congr 3
    have h1 : (fun t : S × X × Xhat ↦ cls t.2.1) =
        (cls ∘ Prod.snd) ∘ (fun t : S × X × Xhat ↦ (t.1, t.2.1)) := rfl
    rw [h1, ← Measure.map_map (hcls.comp measurable_snd) measurable_fst_snd_fst, hmarg]
  have hset : {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ (t.2.2, cls t.2.1)) ν} =
      {r : ℝ≥0∞ | ∃ (p : {ν : Measure (S × X × Xhat) // IsProbabilityMeasure ν}),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) p.1 ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) p.1 + bitEntropyRV (cls ∘ Prod.snd) μ} := by
    ext r
    simp only [Set.mem_ofPred_eq, Subtype.exists]
    refine exists_congr fun ν ↦ exists_congr fun hν ↦ and_congr_right fun hadm ↦ ?_
    have hchain := bitMutualInfoRV_pair_cls_eq_cond_add_entropy (P := ν)
      (X_rv := fun t : S × X × Xhat ↦ t.2.1) (Xhat_rv := fun t ↦ t.2.2)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hcls
    have hcomp : (cls ∘ fun t : S × X × Xhat ↦ t.2.1) = fun t ↦ cls t.2.1 := rfl
    rw [hcomp] at hchain
    rw [hchain, hent_eq ν hadm.2.2.2.1]
  have hset₂ : {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) ν} =
      {r : ℝ≥0∞ | ∃ (p : {ν : Measure (S × X × Xhat) // IsProbabilityMeasure ν}),
        IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) p.1 ∧
        r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
          (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) p.1} := by
    ext r; simp only [Set.mem_ofPred_eq, Subtype.exists]
  rw [ctcRD_def, labelRD_def, hset, hset₂]
  exact sInf_image_add_const _ _ _

end OrderingAndGap

section EffectiveDistortionAndOMOS

variable {Ω S X Xhat Λ : Type*}

/-- Conditional subsource probability $\Pr[S \in A \mid X = x]$ defined via the Radon–Nikodym
derivative of the restricted $X$-marginal with respect to the $X$-marginal of `μ`. -/
def condSubsourceProb [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (A : Set S) (x : X) : ℝ :=
  (((μ.restrict (A ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x).toReal

/-- Effective distortion measure $\hat{d}_\lambda(x, \hat{x}) =
(\Pr[S \in \mathcal{S}_\lambda \mid X = x] / \Pr[S \in \mathcal{S}_\lambda]) d_\lambda(x, \hat{x})$
(`\eqref{e:results.properties.classical}`) on general measurable spaces `X`, `Xhat`. -/
def effectiveDistortion [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    (l : Λ) (x : X) (xhat : Xhat) : ℝ :=
  (condSubsourceProb μ (S_sub l) x / subsourceProb μ (S_sub l)) * d l x xhat

/-- Admissible set $\hat{\Xi}(D)$ in Corollary 2:
reproduction variables $\hat{X}$ making $\hat{d}_\lambda(X, \hat{X})$ integrable and satisfying
$E[\hat{d}_\lambda(X, \hat{X})] \le D(\lambda)$ for all $\lambda \in \bar{\Lambda}$. -/
def IsEffectiveAdmissibleRV {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (S_rv : Ω → S) (X_rv : Ω → X) (Xhat_rv : Ω → Xhat) (P : Measure Ω) : Prop :=
  Measurable S_rv ∧ Measurable X_rv ∧ Measurable Xhat_rv ∧
  P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ ∧
  ∀ l ∈ activeCriteria μ S_sub,
    Integrable (Function.uncurry (effectiveDistortion μ d S_sub l))
      (P.map (fun ω ↦ (X_rv ω, Xhat_rv ω))) ∧
    (∫ ω, effectiveDistortion μ d S_sub l (X_rv ω) (Xhat_rv ω) ∂P) ≤ D l

private lemma condSubsourceProb_eq_rnDeriv_of_map {Ω : Type*} [Finite S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace X]
    {μ : Measure (S × X)} {S_rv : Ω → S} {X_rv : Ω → X} {P : Measure Ω}
    (hS : Measurable S_rv) (hX : Measurable X_rv)
    (hmarg : P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ) (A : Set S) :
    P.map X_rv = μ.map Prod.snd ∧
    (P.restrict (S_rv ⁻¹' A)).map X_rv = (μ.restrict (A ×ˢ Set.univ)).map Prod.snd := by
  have hmapX : P.map X_rv = μ.map Prod.snd := by
    rw [← hmarg, Measure.map_map measurable_snd (hS.prodMk hX)]
    rfl
  refine ⟨hmapX, ?_⟩
  ext B hB
  rw [Measure.map_apply hX hB, Measure.restrict_apply (hX hB),
    Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB), ← hmarg,
    Measure.map_apply (hS.prodMk hX)
      ((measurable_snd hB).inter (A.toFinite.measurableSet.prod MeasurableSet.univ))]
  congr 1; ext ω; simp

private lemma effectiveDistortion_integrable_iff_and_eq {Ω : Type*} [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hmarg : P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {l : Λ} (hl : l ∈ activeCriteria μ S_sub)
    (hd_meas : Measurable (Function.uncurry (d l))) (hd_nn : ∀ x xhat, 0 ≤ d l x xhat) :
    (Integrable (Function.uncurry (effectiveDistortion μ d S_sub l))
        (P.map (fun ω ↦ (X_rv ω, Xhat_rv ω))) ↔
      Integrable (Function.uncurry (d l))
        ((P[|S_rv ⁻¹' S_sub l]).map (fun ω ↦ (X_rv ω, Xhat_rv ω)))) ∧
    (∫ ω, effectiveDistortion μ d S_sub l (X_rv ω) (Xhat_rv ω) ∂P) =
      ∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l]) := by
  have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff μ S_sub l).mp hl
  have hA : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
  have hE_comap : MeasurableSet[MeasurableSpace.comap S_rv ‹_›] (S_rv ⁻¹' S_sub l) :=
    ⟨S_sub l, hA, rfl⟩
  have hprob : P.real (S_rv ⁻¹' S_sub l) = subsourceProb μ (S_sub l) := by
    rw [subsourceProb_def, Measure.real, Measure.real, ← hmarg,
      Measure.map_apply (hS.prodMk hX) (measurable_fst hA)]
    rfl
  have hP_ne : P (S_rv ⁻¹' S_sub l) ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hprob; linarith
  obtain ⟨hmapX, hmapRes⟩ := condSubsourceProb_eq_rnDeriv_of_map hS hX hmarg (S_sub l)
  obtain ⟨hint_iff, hint_eq⟩ := integrableOn_iff_integrable_rnDeriv_mul_of_subsigmaCondIndep
    hS hX hXhat hCI hE_comap hd_meas hd_nn
  rw [hmapX, hmapRes] at hint_iff hint_eq
  have hmeas_eff : Measurable (Function.uncurry (effectiveDistortion μ d S_sub l)) :=
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_fst).div_const _).mul hd_meas
  have heff_eq : (fun ω ↦ effectiveDistortion μ d S_sub l (X_rv ω) (Xhat_rv ω)) =
      fun ω ↦ (subsourceProb μ (S_sub l))⁻¹ *
        (condSubsourceProb μ (S_sub l) (X_rv ω) * d l (X_rv ω) (Xhat_rv ω)) := by
    ext ω; dsimp only [effectiveDistortion, condSubsourceProb]; rw [div_eq_mul_inv]; ring
  constructor
  · rw [integrable_map_measure hmeas_eff.aestronglyMeasurable (hX.prodMk hXhat).aemeasurable,
      integrable_map_measure hd_meas.aestronglyMeasurable (hX.prodMk hXhat).aemeasurable]
    change Integrable (fun ω ↦ effectiveDistortion μ d S_sub l (X_rv ω) (Xhat_rv ω)) P ↔
      Integrable (fun ω ↦ d l (X_rv ω) (Xhat_rv ω)) (P[|S_rv ⁻¹' S_sub l])
    rw [heff_eq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hp_pos.ne'))]
    dsimp only [condSubsourceProb]
    rw [← hint_iff]
    have hinv_ne : (P (S_rv ⁻¹' S_sub l))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
    have hinv_top : (P (S_rv ⁻¹' S_sub l))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hP_ne
    exact (integrable_smul_measure hinv_ne hinv_top).symm
  · rw [heff_eq, integral_const_mul]
    dsimp only [condSubsourceProb]
    rw [← hint_eq]
    change _ = ∫ ω, d l (X_rv ω) (Xhat_rv ω)
      ∂((P (S_rv ⁻¹' S_sub l))⁻¹ • P.restrict (S_rv ⁻¹' S_sub l))
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hprob, smul_eq_mul]

/-- **Equation (16)**: for $\lambda \in \bar{\Lambda}$
and $S \leftrightarrow X \leftrightarrow \hat{X}$ on general measurable spaces `X`, `Xhat`,
$E[\hat{d}_\lambda(X, \hat{X})] = E[d_\lambda(X, \hat{X}) \mid S \in \mathcal{S}_\lambda]$. -/
theorem integral_effectiveDistortion_eq_cond [Finite S] [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hmarg : P.map (fun ω ↦ (S_rv ω, X_rv ω)) = μ)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {l : Λ} (hl : l ∈ activeCriteria μ S_sub)
    (hd_meas : Measurable (Function.uncurry (d l))) (hd_nn : ∀ x xhat, 0 ≤ d l x xhat) :
    (∫ ω, effectiveDistortion μ d S_sub l (X_rv ω) (Xhat_rv ω) ∂P) =
      ∫ ω, d l (X_rv ω) (Xhat_rv ω) ∂(P[|S_rv ⁻¹' S_sub l]) :=
  (effectiveDistortion_integrable_iff_and_eq μ d S_sub hS hX hXhat hmarg hCI hl hd_meas hd_nn).2

/-- **Corollary 2**: on general measurable spaces
`X`, `Xhat` with measurable non-negative distortions `d l`,
$R^*(D) = \inf_{\hat{X} \in \hat{\Xi}(D)} I(X; \hat{X})$, where $\hat{\Xi}(D)$ drops the Markov
condition $S \leftrightarrow X \leftrightarrow \hat{X}$ and uses the effective distortion
measures $\hat{d}_\lambda(x, \hat{x})$. -/
theorem optRD_eq_sInf_effectiveAdmissibleRV [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ)
    (hd_meas : ∀ l, Measurable (Function.uncurry (d l)))
    (hd_nn : ∀ l x xhat, 0 ≤ d l x xhat)
    (S_sub : Λ → Set S) (D : Λ → ℝ) :
    optRD μ d S_sub D =
      sInf {r : ℝ≥0∞ | ∃ (P : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure P)
        (Xhat_rv : S × X × Xhat → Xhat),
        IsEffectiveAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) Xhat_rv P ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) Xhat_rv P} := by
  let _ : Fintype S := Fintype.ofFinite S
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨P, hP, Xhat_rv, ⟨hS, hX, hXhat, hmarg, hdist⟩, rfl⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hmarg]; exact (Measure.isProbabilityMeasure_map_iff (hS.prodMk hX).aemeasurable).mpr hP
    let ψ : S × X × Xhat → X × Xhat := fun t ↦ (t.2.1, Xhat_rv t)
    have hψ : Measurable ψ := hX.prodMk hXhat
    let π : Measure (X × Xhat) := P.map ψ
    have hprob_π : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr hP
    have hπ_fst : π.fst = μ.snd := by
      rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hψ, ← hmarg,
        Measure.map_map measurable_snd (hS.prodMk hX)]
      rfl
    let ν : Measure (S × X × Xhat) := markovCoupling μ π
    have hprob_ν : IsProbabilityMeasure ν := markovCoupling_isProbabilityMeasure μ π hπ_fst
    have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μ := markovCoupling_map_fst_snd μ π hπ_fst
    have hν_snd : ν.map Prod.snd = π := markovCoupling_map_snd μ π hπ_fst
    have hν_CI : SubsigmaCondIndep
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›) ν :=
      markovCoupling_subsigmaCondIndep μ π hπ_fst
    have hν_adm : IsAdmissibleRV μ d S_sub D
        (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
      refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
        measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun l hl ↦ ?_⟩
      obtain ⟨hint_P, hle_P⟩ := hdist l hl
      obtain ⟨hiff, heq⟩ := effectiveDistortion_integrable_iff_and_eq μ d S_sub
        (S_rv := fun t : S × X × Xhat ↦ t.1) (X_rv := fun t ↦ t.2.1) (Xhat_rv := fun t ↦ t.2.2)
        measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
        hν_marg hν_CI hl (hd_meas l) (hd_nn l)
      have hint_ν : Integrable (Function.uncurry (effectiveDistortion μ d S_sub l))
          (ν.map (fun t : S × X × Xhat ↦ (t.2.1, t.2.2))) := by
        change Integrable _ (ν.map Prod.snd); rw [hν_snd]; exact hint_P
      refine ⟨hiff.mp hint_ν, ?_⟩
      rw [← heq]
      have h1 : (∫ t, effectiveDistortion μ d S_sub l t.2.1 t.2.2 ∂ν) =
          ∫ p, Function.uncurry (effectiveDistortion μ d S_sub l) p ∂(ν.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hint_ν.aestronglyMeasurable).symm
      have h2 : (∫ t, effectiveDistortion μ d S_sub l t.2.1 (Xhat_rv t) ∂P) =
          ∫ p, Function.uncurry (effectiveDistortion μ d S_sub l) p ∂(P.map ψ) :=
        (integral_map hψ.aemeasurable hint_P.aestronglyMeasurable).symm
      rw [h1, hν_snd, ← h2]
      exact hle_P
    rw [optRD_def]
    refine sInf_le ⟨ν, hprob_ν, hν_adm, ?_⟩
    rw [bitMutualInfoRV_def, bitMutualInfoRV_def,
      show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν_snd]
  · rw [optRD_def]
    refine le_sInf ?_
    rintro _ ⟨ν, hν, hadm, rfl⟩
    refine sInf_le ⟨ν, hν, fun t ↦ t.2.2,
      ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, fun l hl ↦ ?_⟩, rfl⟩
    obtain ⟨hiff, heq⟩ := effectiveDistortion_integrable_iff_and_eq μ d S_sub
      hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1 hl (hd_meas l) (hd_nn l)
    exact ⟨hiff.mpr (hadm.2.2.2.2.2 l hl).1, heq.le.trans (hadm.2.2.2.2.2 l hl).2⟩

/-- **Corollary 3**: one-measure-for-one-subsource
identity $R^{\mathrm{O}}(\delta) = \inf_{D \in A(\delta)} R^*(D)$ on general measurable spaces
`X`, `Xhat`, where $A(\delta)$ is the set of $D : \mathcal{S} \to [0, \infty)$ satisfying
$\sum_{s \in \mathcal{S}} \Pr[S = s] D(s) \le \delta$. -/
theorem classicalRD_eq_sInf_optRD [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : X → Xhat → ℝ) (hd : ∀ x xhat, 0 ≤ d x xhat) (δ : ℝ) :
    classicalRD Prod.snd μ d δ =
      sInf {r : ℝ≥0∞ | ∃ D : S → ℝ,
        (∀ s : S, 0 ≤ D s) ∧
        (∑ s : S, subsourceProb μ {s} * D s) ≤ δ ∧
        r = optRD μ (fun _ ↦ d) (fun s ↦ {s}) D} := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨D, _, hD_avg, rfl⟩
    rw [optRD_def]
    refine le_sInf ?_
    rintro _ ⟨ν, hν, hadm, rfl⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hadm.2.2.2.1]
      exact (Measure.isProbabilityMeasure_map_iff (hadm.1.prodMk hadm.2.1).aemeasurable).mpr hν
    let π : Measure (X × Xhat) := ν.map Prod.snd
    have hprob_π : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hν
    have hπ_fst : π.fst = μ.map Prod.snd := by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_snd, ← hadm.2.2.2.1,
        Measure.map_map measurable_snd (hadm.1.prodMk hadm.2.1)]
      rfl
    have hπ_sum : π = ∑ s : S, (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd := by
      conv_lhs => rw [show π = ν.map Prod.snd from rfl, measure_eq_sum_restrict_fst ν]
      exact map_finset_sum Finset.univ _ measurable_snd
    have hslice : ∀ s : S,
        Integrable (Function.uncurry d) ((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd) ∧
        (∫ p, Function.uncurry d p ∂((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd)) ≤
          subsourceProb μ {s} * D s := by
      intro s
      have hmass : ν (Prod.fst ⁻¹' {s}) = μ (Prod.fst ⁻¹' {s}) := by
        rw [← hadm.2.2.2.1,
          Measure.map_apply measurable_fst_snd_fst (measurable_fst (measurableSet_singleton s))]
        rfl
      by_cases hs : s ∈ activeCriteria μ (fun s ↦ {s})
      · obtain ⟨hint_s, hle_s⟩ := hadm.2.2.2.2.2 s hs
        have hpos : 0 < subsourceProb μ {s} := (mem_activeCriteria_iff _ _ _).mp hs
        have hne : ν (Prod.fst ⁻¹' {s}) ≠ 0 := by
          rw [hmass]; exact (subsourceProb_pos_iff μ {s}).mp hpos
        have hres : (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd =
            μ (Prod.fst ⁻¹' {s}) • ((ν[|Prod.fst ⁻¹' {s}]).map Prod.snd) := by
          rw [restrict_eq_smul_cond hne (measure_ne_top ν _),
            Measure.map_smul _ measurable_snd.aemeasurable, hmass]
        refine ⟨?_, ?_⟩
        · rw [hres]
          exact hint_s.smul_measure (measure_ne_top μ _)
        · rw [hres, integral_smul_measure, smul_eq_mul, ← Measure.real, ← subsourceProb_def]
          have hint_eq : (∫ p, Function.uncurry d p ∂((ν[|Prod.fst ⁻¹' {s}]).map Prod.snd)) =
              ∫ t, d t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' {s}]) :=
            integral_map measurable_snd.aemeasurable hint_s.aestronglyMeasurable
          rw [hint_eq]
          exact mul_le_mul_of_nonneg_left hle_s hpos.le
      · have hp0 : subsourceProb μ {s} = 0 :=
          le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hs))
            (subsourceProb_nonneg _ _)
        have h0 : ν (Prod.fst ⁻¹' {s}) = 0 := by
          rw [hmass]; exact (subsourceProb_eq_zero_iff μ {s}).mp hp0
        have hres0 : (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd = 0 := by
          rw [Measure.restrict_eq_zero.mpr h0, Measure.map_zero]
        rw [hres0, hp0, zero_mul]
        exact ⟨integrable_zero_measure, by simp⟩
    have hint_π : Integrable (fun p : X × Xhat ↦ d p.1 p.2) π := by
      rw [hπ_sum]; exact integrable_finset_sum_measure fun s _ ↦ (hslice s).1
    have hdist_π : (∫ p : X × Xhat, d p.1 p.2 ∂π) ≤ δ := by
      change (∫ p, Function.uncurry d p ∂π) ≤ δ
      rw [hπ_sum, integral_finset_sum_measure fun s _ ↦ (hslice s).1]
      exact (Finset.sum_le_sum fun s _ ↦ (hslice s).2).trans hD_avg
    rw [classicalRD_def]
    exact sInf_le ⟨π, hprob_π, hπ_fst, hint_π, hdist_π, by rw [bitMutualInfoRV_def]⟩
  · rw [classicalRD_def]
    refine le_sInf ?_
    rintro _ ⟨π, hprob_π, hπ_fst, hint_π, hdist_π, rfl⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      constructor
      have h1 := congrArg (fun m : Measure X ↦ m Set.univ) hπ_fst
      simpa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ,
        Measure.map_apply measurable_snd MeasurableSet.univ] using h1.symm
    let ν : Measure (S × X × Xhat) := markovCoupling μ π
    have hprob_ν : IsProbabilityMeasure ν := markovCoupling_isProbabilityMeasure μ π hπ_fst
    have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μ := markovCoupling_map_fst_snd μ π hπ_fst
    have hν_snd : ν.map Prod.snd = π := markovCoupling_map_snd μ π hπ_fst
    have hν_CI : SubsigmaCondIndep
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›) ν :=
      markovCoupling_subsigmaCondIndep μ π hπ_fst
    have hπ_sum : π = ∑ s : S, (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd := by
      rw [← hν_snd]
      conv_lhs => rw [measure_eq_sum_restrict_fst ν]
      exact map_finset_sum Finset.univ _ measurable_snd
    have hint_res : ∀ s : S,
        Integrable (Function.uncurry d) ((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd) := fun s ↦
      hint_π.mono_measure (hν_snd ▸ Measure.map_mono Measure.restrict_le_self measurable_snd)
    let D : S → ℝ := fun s ↦
      if s ∈ activeCriteria μ (fun s ↦ {s}) then
        ∫ t, d t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' {s}])
      else 0
    have hD_nn : ∀ s : S, 0 ≤ D s := fun s ↦ by
      dsimp only [D]
      split_ifs
      · exact integral_nonneg fun t ↦ hd t.2.1 t.2.2
      · exact le_rfl
    have hmass_s : ∀ s : S, ν (Prod.fst ⁻¹' {s}) = μ (Prod.fst ⁻¹' {s}) := fun s ↦ by
      rw [← hν_marg, Measure.map_apply measurable_fst_snd_fst
        (measurable_fst (measurableSet_singleton s))]
      rfl
    have hD_term : ∀ s : S,
        subsourceProb μ {s} * D s =
          ∫ p, Function.uncurry d p ∂((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd) := by
      intro s
      dsimp only [D]
      by_cases hs : s ∈ activeCriteria μ (fun s ↦ {s})
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
        have hpos : 0 < subsourceProb μ {s} := (mem_activeCriteria_iff _ _ _).mp hs
        have hne : ν (Prod.fst ⁻¹' {s}) ≠ 0 := by
          rw [hmass_s s]; exact (subsourceProb_pos_iff μ {s}).mp hpos
        have hcond_eq : (ν[|Prod.fst ⁻¹' {s}]).map Prod.snd =
            (μ (Prod.fst ⁻¹' {s}))⁻¹ • ((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd) := by
          change ((ν (Prod.fst ⁻¹' {s}))⁻¹ • ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd = _
          rw [Measure.map_smul _ measurable_snd.aemeasurable, hmass_s s]
        have hint_cond : Integrable (Function.uncurry d) ((ν[|Prod.fst ⁻¹' {s}]).map Prod.snd) := by
          rw [hcond_eq]
          exact (hint_res s).smul_measure
            (ENNReal.inv_ne_top.mpr ((subsourceProb_pos_iff μ {s}).mp hpos))
        have hres : (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd =
            μ (Prod.fst ⁻¹' {s}) • ((ν[|Prod.fst ⁻¹' {s}]).map Prod.snd) := by
          rw [restrict_eq_smul_cond hne (measure_ne_top ν _),
            Measure.map_smul _ measurable_snd.aemeasurable, hmass_s s]
        rw [hres, integral_smul_measure, smul_eq_mul, ← Measure.real, ← subsourceProb_def,
          integral_map measurable_snd.aemeasurable hint_cond.aestronglyMeasurable]
        rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
        have hp0 : subsourceProb μ {s} = 0 :=
          le_antisymm (not_lt.mp ((mem_activeCriteria_iff _ _ _).not.mp hs))
            (subsourceProb_nonneg _ _)
        have h0 : ν (Prod.fst ⁻¹' {s}) = 0 := by
          rw [hmass_s s]; exact (subsourceProb_eq_zero_iff μ {s}).mp hp0
        rw [Measure.restrict_eq_zero.mpr h0, Measure.map_zero, hp0, mul_zero, integral_zero_measure]
    have hD_avg : (∑ s : S, subsourceProb μ {s} * D s) ≤ δ := by
      simp_rw [hD_term]
      rw [← integral_finset_sum_measure fun s _ ↦ hint_res s, ← hπ_sum]
      exact hdist_π
    have hν_adm : IsAdmissibleRV μ (fun _ ↦ d) (fun s ↦ {s}) D
        (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
      refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
        measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun s hs ↦ ?_⟩
      have hpos : 0 < subsourceProb μ {s} := (mem_activeCriteria_iff _ _ _).mp hs
      have hint_cond : Integrable (Function.uncurry d) ((ν[|Prod.fst ⁻¹' {s}]).map Prod.snd) := by
        change Integrable _
          (((ν (Prod.fst ⁻¹' {s}))⁻¹ • ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd)
        rw [Measure.map_smul _ measurable_snd.aemeasurable, hmass_s s]
        exact (hint_res s).smul_measure
          (ENNReal.inv_ne_top.mpr ((subsourceProb_pos_iff μ {s}).mp hpos))
      refine ⟨hint_cond, ?_⟩
      dsimp only [D]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
    have hmem_D : optRD μ (fun _ ↦ d) (fun s ↦ {s}) D ∈
        {r : ℝ≥0∞ | ∃ D : S → ℝ, (∀ s : S, 0 ≤ D s) ∧
          (∑ s : S, subsourceProb μ {s} * D s) ≤ δ ∧
          r = optRD μ (fun _ ↦ d) (fun s ↦ {s}) D} :=
      ⟨D, hD_nn, hD_avg, rfl⟩
    refine (sInf_le hmem_D).trans ?_
    rw [optRD_def]
    refine sInf_le ⟨ν, hprob_ν, hν_adm, ?_⟩
    rw [bitMutualInfoRV_def,
      show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν_snd]

end EffectiveDistortionAndOMOS

section AugmentedAndConvexity

variable {S X Xhat U Λ : Type*}

/-- Augmented distortion measures
$\{\tilde{d}_\lambda\}_{\lambda \in \Lambda \cup \{\tilde{\lambda}\}}$ on
$\mathcal{X} \times (\hat{\mathcal{X}} \times \mathcal{U})$ in Corollary 4, with `none`
representing $\tilde{\lambda}$. -/
def augDistortion (d : Λ → X → Xhat → ℝ) (cls : X → U) :
    Option Λ → X → Xhat × U → ℝ
  | some l, x, p => d l x p.1
  | none, x, p => by classical exact if cls x = p.2 then 0 else 1

/-- Augmented subsource family $\{\tilde{\mathcal{S}}_\lambda\}$ in Corollary 4. -/
def augSubsource (S_sub : Λ → Set S) : Option Λ → Set S
  | some l => S_sub l
  | none => Set.univ

/-- Augmented distortion threshold vector $\tilde{D}$ in Corollary 4
($\tilde{D}(\tilde{\lambda}) = 0$). -/
def augLevel (D : Λ → ℝ) : Option Λ → ℝ
  | some l => D l
  | none => 0

private lemma measurableSet_cls_ne [Finite U] [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U] {cls : X → U} (hcls : Measurable cls) :
    MeasurableSet {p : X × Xhat × U | cls p.1 ≠ p.2.2} := by
  have heq : {p : X × Xhat × U | cls p.1 = p.2.2} =
      ⋃ u : U, (cls ⁻¹' {u}) ×ˢ (Set.univ ×ˢ ({u} : Set U)) := by
    ext ⟨x, xhat, u'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨u', h, rfl⟩, fun ⟨u, hx, hu⟩ ↦ hx.trans hu.symm⟩
  have hmeas_eq : MeasurableSet {p : X × Xhat × U | cls p.1 = p.2.2} := by
    rw [heq]
    exact MeasurableSet.iUnion fun u ↦
      (hcls (measurableSet_singleton u)).prod (MeasurableSet.univ.prod (measurableSet_singleton u))
  exact hmeas_eq.compl

/-- **Corollary 4**: on general measurable spaces
`X`, `Xhat`, $R^{\mathrm{C}}(D) = \tilde{R}(\tilde{D})$ where $\tilde{R}$ is the optimal
rate-distortion function of $(S, X)$ for the augmented reproduction alphabet
$\hat{\mathcal{X}} \times \mathcal{U}$ and fidelity criteria
$\{(\tilde{d}_\lambda, \tilde{\mathcal{S}}_\lambda, \tilde{D}(\lambda))\}
_{\lambda \in \tilde{\Lambda}}$. -/
theorem ctcRD_eq_aug_optRD [Finite S] [Finite U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) :
    ctcRD μ d S_sub cls D =
      optRD μ (augDistortion d cls) (augSubsource S_sub) (augLevel D) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let g₁ : X × Xhat → X × Xhat × U := fun p ↦ (p.1, (p.2, cls p.1))
  let g₂ : X × Xhat × U → X × Xhat := fun q ↦ (q.1, q.2.1)
  have hg₁ : Measurable g₁ :=
    measurable_fst.prodMk (measurable_snd.prodMk (hcls.comp measurable_fst))
  have hg₂ : Measurable g₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hφ₁ : Measurable (fun t : S × X × Xhat ↦ (t.1, g₁ t.2)) :=
    measurable_fst.prodMk (hg₁.comp measurable_snd)
  have hφ₂ : Measurable (fun t : S × X × Xhat × U ↦ (t.1, g₂ t.2)) :=
    measurable_fst.prodMk (hg₂.comp measurable_snd)
  rw [ctcRD_def, optRD_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨ν_aug, hprob_aug, hadm_aug, rfl⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hadm_aug.2.2.2.1]
      exact (Measure.isProbabilityMeasure_map_iff
        (hadm_aug.1.prodMk hadm_aug.2.1).aemeasurable).mpr hprob_aug
    have hnone_mem : (none : Option Λ) ∈ activeCriteria μ (augSubsource S_sub) := by
      rw [mem_activeCriteria_iff, augSubsource, subsourceProb_univ]; norm_num
    have hnone_le : (∫ t, augDistortion d cls none t.2.1 t.2.2 ∂ν_aug) ≤ 0 := by
      have h := (hadm_aug.2.2.2.2.2 none hnone_mem).2
      simpa [augSubsource, augLevel] using h
    have hbad_meas : MeasurableSet {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2} :=
      measurable_snd (measurableSet_cls_ne hcls)
    have hind : (fun t : S × X × Xhat × U ↦ augDistortion d cls none t.2.1 t.2.2) =
        {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2}.indicator
          (1 : (S × X × Xhat × U) → ℝ) := by
      ext ⟨s, x, xhat, u⟩
      by_cases h : cls x = u
      · simp [augDistortion, h]
      · simp [augDistortion, h]
    have hbad_zero : ν_aug {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2} = 0 := by
      rw [hind] at hnone_le
      have h1 : (∫ t, {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2}.indicator
            (1 : (S × X × Xhat × U) → ℝ) t ∂ν_aug) =
          ν_aug.real {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2} :=
        integral_indicator_one hbad_meas
      rw [h1, Measure.real] at hnone_le
      have h0 : (ν_aug {t : S × X × Xhat × U | cls t.2.1 ≠ t.2.2.2}).toReal = 0 :=
        le_antisymm hnone_le ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν_aug _)
    have hae_eq : ∀ᵐ t ∂ν_aug, cls t.2.1 = t.2.2.2 := by
      rw [ae_iff]; exact hbad_zero
    let π_aug : Measure (X × Xhat × U) := ν_aug.map Prod.snd
    have hprob_π_aug : IsProbabilityMeasure π_aug :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_aug
    have hν_aug_eq : ν_aug = markovCoupling μ π_aug :=
      (markovCoupling_eq_self μ ν_aug hadm_aug.2.2.2.1 hadm_aug.2.2.2.2.1).symm
    let ν : Measure (S × X × Xhat) := ν_aug.map (fun t ↦ (t.1, g₂ t.2))
    have hν_mc : ν = markovCoupling μ (π_aug.map g₂) := by
      dsimp only [ν]
      rw [hν_aug_eq, markovCoupling_map_prod_snd μ π_aug hg₂ (fun _ ↦ rfl)]
    have hπ₂_prob : IsProbabilityMeasure (π_aug.map g₂) :=
      (Measure.isProbabilityMeasure_map_iff hg₂.aemeasurable).mpr hprob_π_aug
    have hπ₂_fst : (π_aug.map g₂).fst = μ.snd := by
      rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hg₂,
        Measure.map_map (measurable_fst.comp hg₂) measurable_snd, ← hadm_aug.2.2.2.1,
        Measure.map_map measurable_snd (hadm_aug.1.prodMk hadm_aug.2.1)]
      rfl
    have hprob_ν : IsProbabilityMeasure ν := hν_mc ▸ markovCoupling_isProbabilityMeasure μ _ hπ₂_fst
    have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μ :=
      hν_mc ▸ markovCoupling_map_fst_snd μ _ hπ₂_fst
    have hν_CI : SubsigmaCondIndep
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
        (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) ν :=
      hν_mc ▸ markovCoupling_subsigmaCondIndep μ _ hπ₂_fst
    have hν_adm : IsAdmissibleRV μ d S_sub D
        (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
      refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
        measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun l hl ↦ ?_⟩
      have hsome_mem : (some l : Option Λ) ∈ activeCriteria μ (augSubsource S_sub) := by
        simpa [mem_activeCriteria_iff, augSubsource] using (mem_activeCriteria_iff _ _ _).mp hl
      obtain ⟨hint_aug, hle_aug⟩ := hadm_aug.2.2.2.2.2 (some l) hsome_mem
      change Integrable (Function.uncurry (augDistortion d cls (some l)))
        ((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) at hint_aug
      have hE : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
      have hcond_eq : (ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd =
          ((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd).map g₂ := by
        ext B hB
        rw [Measure.map_apply measurable_snd hB, Measure.map_apply hg₂ hB,
          Measure.map_apply measurable_snd (hg₂ hB),
          cond_apply (measurable_fst hE), cond_apply (measurable_fst hE),
          Measure.map_apply hφ₂ (measurable_fst hE),
          Measure.map_apply hφ₂ ((measurable_fst hE).inter (measurable_snd hB))]
        rfl
      have hmap_back : ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd).map g₁ =
          (ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd := by
        rw [hcond_eq, Measure.map_map hg₁ hg₂]
        have hae_cond : ∀ᵐ t ∂(ν_aug[|Prod.fst ⁻¹' S_sub l]), cls t.2.1 = t.2.2.2 :=
          cond_absolutelyContinuous hae_eq
        have hae_cls : ∀ᵐ q ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd), cls q.1 = q.2.2 := by
          have hset_eq : {q : X × Xhat × U | cls q.1 = q.2.2} =
              {q : X × Xhat × U | cls q.1 ≠ q.2.2}ᶜ := by ext q; simp
          have hmeas_eq : MeasurableSet {q : X × Xhat × U | cls q.1 = q.2.2} :=
            hset_eq ▸ (measurableSet_cls_ne hcls).compl
          rw [ae_map_iff measurable_snd.aemeasurable hmeas_eq]
          exact hae_cond
        have hae_q : ∀ᵐ q ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd), g₁ (g₂ q) = q :=
          hae_cls.mono fun q hq ↦ Prod.ext rfl (Prod.ext rfl hq)
        exact (Measure.map_congr hae_q).trans Measure.map_id
      have hint_ν : Integrable (Function.uncurry (d l))
          ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
        have hcomp : Function.uncurry (d l) =
            Function.uncurry (augDistortion d cls (some l)) ∘ g₁ := rfl
        rw [hcomp]
        rw [← hmap_back] at hint_aug
        exact (integrable_map_measure hint_aug.aestronglyMeasurable hg₁.aemeasurable).mp hint_aug
      refine ⟨hint_ν, ?_⟩
      have h1 : (∫ t, d l t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l])) =
          ∫ p, Function.uncurry (d l) p ∂((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hint_ν.aestronglyMeasurable).symm
      have h2 : (∫ p, Function.uncurry (d l) p ∂((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd)) =
          ∫ q, Function.uncurry (augDistortion d cls (some l)) q
            ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
        rw [← hmap_back]
        exact (integral_map hg₁.aemeasurable (hmap_back ▸ hint_aug).aestronglyMeasurable).symm
      have h3 : (∫ q, Function.uncurry (augDistortion d cls (some l)) q
            ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd)) =
          ∫ t, augDistortion d cls (some l) t.2.1 t.2.2 ∂(ν_aug[|Prod.fst ⁻¹' S_sub l]) :=
        integral_map measurable_snd.aemeasurable hint_aug.aestronglyMeasurable
      rw [h1, h2, h3]
      exact hle_aug
    refine sInf_le ⟨ν, hprob_ν, hν_adm, ?_⟩
    rw [bitMutualInfoRV_def, bitMutualInfoRV_def]
    congr 1
    have hmap_mi : ν.map (fun t : S × X × Xhat ↦ (t.2.1, (t.2.2, cls t.2.1))) =
        ν_aug.map (fun t : S × X × Xhat × U ↦ (t.2.1, t.2.2)) := by
      dsimp only [ν]
      have hctc_meas : Measurable (fun t : S × X × Xhat ↦ (t.2.1, (t.2.2, cls t.2.1))) :=
        (measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk
            (hcls.comp (measurable_fst.comp measurable_snd)))
      rw [Measure.map_map hctc_meas hφ₂]
      refine Measure.map_congr (hae_eq.mono fun t ht ↦ ?_)
      exact Prod.ext rfl (Prod.ext rfl ht)
    exact hmap_mi.symm
  · refine le_sInf ?_
    rintro _ ⟨ν, hprob_ν, hadm, rfl⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hadm.2.2.2.1]
      exact (Measure.isProbabilityMeasure_map_iff
        (hadm.1.prodMk hadm.2.1).aemeasurable).mpr hprob_ν
    let π : Measure (X × Xhat) := ν.map Prod.snd
    have hprob_π : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_ν
    have hν_eq : ν = markovCoupling μ π :=
      (markovCoupling_eq_self μ ν hadm.2.2.2.1 hadm.2.2.2.2.1).symm
    let ν_aug : Measure (S × X × Xhat × U) := ν.map (fun t ↦ (t.1, g₁ t.2))
    have hν_aug_mc : ν_aug = markovCoupling μ (π.map g₁) := by
      dsimp only [ν_aug]
      rw [hν_eq, markovCoupling_map_prod_snd μ π hg₁ (fun _ ↦ rfl)]
    have hπ₁_prob : IsProbabilityMeasure (π.map g₁) :=
      (Measure.isProbabilityMeasure_map_iff hg₁.aemeasurable).mpr hprob_π
    have hπ₁_fst : (π.map g₁).fst = μ.snd := by
      rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hg₁,
        Measure.map_map (measurable_fst.comp hg₁) measurable_snd, ← hadm.2.2.2.1,
        Measure.map_map measurable_snd (hadm.1.prodMk hadm.2.1)]
      rfl
    have hprob_aug : IsProbabilityMeasure ν_aug :=
      hν_aug_mc ▸ markovCoupling_isProbabilityMeasure μ _ hπ₁_fst
    have haug_marg : ν_aug.map (fun t ↦ (t.1, t.2.1)) = μ :=
      hν_aug_mc ▸ markovCoupling_map_fst_snd μ _ hπ₁_fst
    have haug_CI : SubsigmaCondIndep
        (MeasurableSpace.comap (fun t : S × X × Xhat × U ↦ t.2.1) inferInstance)
        (MeasurableSpace.comap (fun t : S × X × Xhat × U ↦ t.1) inferInstance)
        (MeasurableSpace.comap (fun t : S × X × Xhat × U ↦ t.2.2) inferInstance) ν_aug :=
      hν_aug_mc ▸ markovCoupling_subsigmaCondIndep μ _ hπ₁_fst
    have haug_adm : IsAdmissibleRV μ (augDistortion d cls) (augSubsource S_sub) (augLevel D)
        (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν_aug := by
      refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
        measurable_snd.comp measurable_snd, haug_marg, haug_CI, ?_⟩
      rintro (_ | l) hl
      · have hcond_univ : ν_aug[|Prod.fst ⁻¹' augSubsource S_sub none] = ν_aug := by
          simp [augSubsource]
        rw [hcond_univ]
        have hmap_snd : ν_aug.map Prod.snd = π.map g₁ :=
          hν_aug_mc ▸ markovCoupling_map_snd μ _ hπ₁_fst
        have hae0 : Function.uncurry (augDistortion d cls none) =ᵐ[ν_aug.map Prod.snd]
            (fun _ ↦ (0 : ℝ)) := by
          have hset0 : {q : X × Xhat × U |
              Function.uncurry (augDistortion d cls none) q = 0} =
              {q : X × Xhat × U | cls q.1 ≠ q.2.2}ᶜ := by
            ext ⟨x, xhat, u⟩
            by_cases h : cls x = u <;> simp [augDistortion, h]
          have hmeas0 : MeasurableSet
              {q : X × Xhat × U | Function.uncurry (augDistortion d cls none) q = 0} :=
            hset0 ▸ (measurableSet_cls_ne hcls).compl
          rw [hmap_snd, Filter.EventuallyEq, ae_map_iff hg₁.aemeasurable hmeas0]
          exact Filter.Eventually.of_forall fun ⟨x, xhat⟩ ↦ by simp [g₁, augDistortion]
        have hint0 : Integrable (Function.uncurry (augDistortion d cls none))
            (ν_aug.map Prod.snd) :=
          (integrable_const (0 : ℝ)).congr hae0.symm
        refine ⟨hint0, ?_⟩
        have h1 : (∫ t, augDistortion d cls none t.2.1 t.2.2 ∂ν_aug) =
            ∫ q, Function.uncurry (augDistortion d cls none) q ∂(ν_aug.map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hint0.aestronglyMeasurable).symm
        rw [h1, integral_congr_ae hae0, integral_zero]
        rfl
      · have hl' : l ∈ activeCriteria μ S_sub := by
          simpa [mem_activeCriteria_iff, augSubsource] using (mem_activeCriteria_iff _ _ _).mp hl
        obtain ⟨hint_l, hle_l⟩ := hadm.2.2.2.2.2 l hl'
        change Integrable (Function.uncurry (d l))
          ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) at hint_l
        have hE : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
        have hcond_eq : (ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd =
            ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd).map g₁ := by
          ext B hB
          rw [Measure.map_apply measurable_snd hB, Measure.map_apply hg₁ hB,
            Measure.map_apply measurable_snd (hg₁ hB),
            cond_apply (measurable_fst hE), cond_apply (measurable_fst hE),
            Measure.map_apply hφ₁ (measurable_fst hE),
            Measure.map_apply hφ₁ ((measurable_fst hE).inter (measurable_snd hB))]
          rfl
        have hmap_back : ((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd).map g₂ =
            (ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd := by
          rw [hcond_eq, Measure.map_map hg₂ hg₁]
          exact Measure.map_id
        have hint_aug : Integrable (Function.uncurry (augDistortion d cls (some l)))
            ((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
          have hcomp : Function.uncurry (augDistortion d cls (some l)) =
              Function.uncurry (d l) ∘ g₂ := rfl
          rw [hcomp]
          rw [← hmap_back] at hint_l
          exact (integrable_map_measure hint_l.aestronglyMeasurable hg₂.aemeasurable).mp hint_l
        refine ⟨hint_aug, ?_⟩
        have h1 : (∫ t, augDistortion d cls (some l) t.2.1 t.2.2 ∂(ν_aug[|Prod.fst ⁻¹' S_sub l])) =
            ∫ q, Function.uncurry (augDistortion d cls (some l)) q
              ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hint_aug.aestronglyMeasurable).symm
        have h2 : (∫ q, Function.uncurry (augDistortion d cls (some l)) q
              ∂((ν_aug[|Prod.fst ⁻¹' S_sub l]).map Prod.snd)) =
            ∫ p, Function.uncurry (d l) p ∂((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
          rw [← hmap_back]
          exact (integral_map hg₂.aemeasurable (hmap_back ▸ hint_l).aestronglyMeasurable).symm
        have h3 : (∫ p, Function.uncurry (d l) p ∂((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd)) =
            ∫ t, d l t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l]) :=
          integral_map measurable_snd.aemeasurable hint_l.aestronglyMeasurable
        rw [augSubsource, augLevel, h1, h2, h3]
        exact hle_l
    refine sInf_le ⟨ν_aug, hprob_aug, haug_adm, ?_⟩
    rw [bitMutualInfoRV_def, bitMutualInfoRV_def,
      show (fun t : S × X × Xhat × U ↦ (t.2.1, t.2.2)) = Prod.snd from rfl,
      hν_aug_mc, markovCoupling_map_snd μ _ hπ₁_fst,
      Measure.map_map hg₁ measurable_snd]
    rfl

private lemma isAdmissibleRV_mono {Ω : Type*} [Fintype Λ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {d : Λ → X → Xhat → ℝ} {S_sub : Λ → Set S}
    {D₁ D₂ : Λ → ℝ} (hD : D₁ ≤ D₂)
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat} {P : Measure Ω}
    (hadm : IsAdmissibleRV μ d S_sub D₁ S_rv X_rv Xhat_rv P) :
    IsAdmissibleRV μ d S_sub D₂ S_rv X_rv Xhat_rv P :=
  ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1,
    fun l hl ↦ ⟨(hadm.2.2.2.2.2 l hl).1, (hadm.2.2.2.2.2 l hl).2.trans (hD l)⟩⟩

/-- **Corollary 5 (monotonicity of $R^*$)**:
$R^*(D)$ is non-increasing in $D$ on general measurable spaces `X`, `Xhat`. -/
theorem optRD_antitone [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) :
    Antitone (optRD μ d S_sub) := fun _ _ hD ↦ by
  rw [optRD_def, optRD_def]
  exact sInf_le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ ⟨ν, hν, isAdmissibleRV_mono hD hadm, hr⟩

/-- **Corollary 5 (monotonicity of $R^{\mathrm{C}}$)**:
$R^{\mathrm{C}}(D)$ is non-increasing in $D$ on general measurable spaces `X`, `Xhat`. -/
theorem ctcRD_antitone [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat] [MeasurableSpace U]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) :
    Antitone (ctcRD μ d S_sub cls) := fun _ _ hD ↦ by
  rw [ctcRD_def, ctcRD_def]
  exact sInf_le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ ⟨ν, hν, isAdmissibleRV_mono hD hadm, hr⟩

/-- **Corollary 5 (monotonicity of $R^{\mathrm{G}}$)**:
$R^{\mathrm{G}}(D)$ is non-increasing in $D$ on general measurable spaces `X`, `Xhat`. -/
theorem labelRD_antitone [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) :
    Antitone (labelRD μ d S_sub cls) := fun _ _ hD ↦ by
  rw [labelRD_def, labelRD_def]
  exact sInf_le_sInf fun _ ⟨ν, hν, hadm, hr⟩ ↦ ⟨ν, hν, isAdmissibleRV_mono hD hadm, hr⟩

private lemma sInf_le_add_of_forall_mem {S S₁ S₂ : Set ℝ≥0∞} {a b : ℝ≥0} (hab : a + b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hpair : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, sInf S ≤ (a : ℝ≥0∞) * r₁ + (b : ℝ≥0∞) * r₂) :
    sInf S ≤ (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ := by
  rcases eq_or_ne (sInf S₁) ⊤ with htop₁ | hfin₁
  · rw [htop₁, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha), top_add]
    exact le_top
  rcases eq_or_ne (sInf S₂) ⊤ with htop₂ | hfin₂
  · rw [htop₂, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb), add_top]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt₁ : sInf S₁ < sInf S₁ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hfin₁ (ENNReal.coe_ne_zero.mpr hε.ne')
  have hlt₂ : sInf S₂ < sInf S₂ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hfin₂ (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨r₁, hr₁, hle₁⟩ := sInf_lt_iff.mp hlt₁
  obtain ⟨r₂, hr₂, hle₂⟩ := sInf_lt_iff.mp hlt₂
  calc sInf S ≤ (a : ℝ≥0∞) * r₁ + (b : ℝ≥0∞) * r₂ := hpair r₁ hr₁ r₂ hr₂
    _ ≤ (a : ℝ≥0∞) * (sInf S₁ + ε) + (b : ℝ≥0∞) * (sInf S₂ + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hle₁.le bot_le)
        (mul_le_mul_of_nonneg_left hle₂.le bot_le)
    _ = (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ + ((a : ℝ≥0∞) + b) * ε := by ring
    _ = (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ + ε := by
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- **Corollary 5 (convexity of $R^*$)**:
$R^*(a D_1 + b D_2) \le a R^*(D_1) + b R^*(D_2)$ for $a, b \ge 0$ with $a + b = 1$ on general
measurable spaces `X`, `Xhat`. -/
theorem optRD_convex [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    {a b : ℝ≥0} (hab : a + b = 1) (μ : Measure (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D₁ D₂ : Λ → ℝ) :
    optRD μ d S_sub (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) ≤
      (a : ℝ≥0∞) * optRD μ d S_sub D₁ + (b : ℝ≥0∞) * optRD μ d S_sub D₂ := by
  let _ : Fintype S := Fintype.ofFinite S
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb
    have hfun : (fun l ↦ ((0 : ℝ≥0) : ℝ) * D₁ l + ((1 : ℝ≥0) : ℝ) * D₂ l) = D₂ := by ext l; simp
    rw [hfun]; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    have hfun : (fun l ↦ ((1 : ℝ≥0) : ℝ) * D₁ l + ((0 : ℝ≥0) : ℝ) * D₂ l) = D₁ := by ext l; simp
    rw [hfun]; simp
  rw [optRD_def, optRD_def, optRD_def]
  refine sInf_le_add_of_forall_mem hab ha hb ?_
  rintro _ ⟨ν₁, hprob₁, hadm₁, rfl⟩ _ ⟨ν₂, hprob₂, hadm₂, rfl⟩
  have hprob_μ : IsProbabilityMeasure μ := by
    rw [← hadm₁.2.2.2.1]
    exact (Measure.isProbabilityMeasure_map_iff
      (hadm₁.1.prodMk hadm₁.2.1).aemeasurable).mpr hprob₁
  let π₁ : Measure (X × Xhat) := ν₁.map Prod.snd
  let π₂ : Measure (X × Xhat) := ν₂.map Prod.snd
  have hprob_π₁ : IsProbabilityMeasure π₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob₁
  have hprob_π₂ : IsProbabilityMeasure π₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob₂
  have hπ₁_fst : π₁.fst = μ.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd, ← hadm₁.2.2.2.1,
      Measure.map_map measurable_snd (hadm₁.1.prodMk hadm₁.2.1)]
    rfl
  have hπ₂_fst : π₂.fst = μ.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd, ← hadm₂.2.2.2.1,
      Measure.map_map measurable_snd (hadm₂.1.prodMk hadm₂.2.1)]
    rfl
  let π : Measure (X × Xhat) := (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂
  have hprob_π : IsProbabilityMeasure π := by
    constructor
    simp only [π, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]
  have hπ_fst : π.fst = μ.snd := by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable]
    change (a : ℝ≥0∞) • π₁.fst + (b : ℝ≥0∞) • π₂.fst = μ.snd
    rw [hπ₁_fst, hπ₂_fst, ← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
  let ν : Measure (S × X × Xhat) := (a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂
  have hν_mc : ν = markovCoupling μ π := by
    dsimp only [ν, π]
    rw [markovCoupling_smul_add_smul,
      markovCoupling_eq_self μ ν₁ hadm₁.2.2.2.1 hadm₁.2.2.2.2.1,
      markovCoupling_eq_self μ ν₂ hadm₂.2.2.2.1 hadm₂.2.2.2.2.1]
  have hprob_ν : IsProbabilityMeasure ν := hν_mc ▸ markovCoupling_isProbabilityMeasure μ π hπ_fst
  have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μ :=
    hν_mc ▸ markovCoupling_map_fst_snd μ π hπ_fst
  have hν_snd : ν.map Prod.snd = π := hν_mc ▸ markovCoupling_map_snd μ π hπ_fst
  have hν_CI : SubsigmaCondIndep
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›) ν :=
    hν_mc ▸ markovCoupling_subsigmaCondIndep μ π hπ_fst
  have hν_adm : IsAdmissibleRV μ d S_sub (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l)
      (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
    refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
      measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun l hl ↦ ?_⟩
    obtain ⟨hint₁, hle₁⟩ := hadm₁.2.2.2.2.2 l hl
    obtain ⟨hint₂, hle₂⟩ := hadm₂.2.2.2.2.2 l hl
    have hE : MeasurableSet (S_sub l) := (S_sub l).toFinite.measurableSet
    have hm : ∀ (m : Measure (S × X × Xhat)), m.map (fun t ↦ (t.1, t.2.1)) = μ →
        m (Prod.fst ⁻¹' S_sub l) = μ (Prod.fst ⁻¹' S_sub l) := fun m hm' ↦ by
      rw [← hm', Measure.map_apply measurable_fst_snd_fst (measurable_fst hE)]
      rfl
    have hcond_eq : ν[|Prod.fst ⁻¹' S_sub l] =
        (a : ℝ≥0∞) • (ν₁[|Prod.fst ⁻¹' S_sub l]) + (b : ℝ≥0∞) • (ν₂[|Prod.fst ⁻¹' S_sub l]) := by
      change (ν (Prod.fst ⁻¹' S_sub l))⁻¹ • ν.restrict (Prod.fst ⁻¹' S_sub l) =
        (a : ℝ≥0∞) • ((ν₁ (Prod.fst ⁻¹' S_sub l))⁻¹ • ν₁.restrict (Prod.fst ⁻¹' S_sub l)) +
        (b : ℝ≥0∞) • ((ν₂ (Prod.fst ⁻¹' S_sub l))⁻¹ • ν₂.restrict (Prod.fst ⁻¹' S_sub l))
      rw [hm ν hν_marg, hm ν₁ hadm₁.2.2.2.1, hm ν₂ hadm₂.2.2.2.1]
      dsimp only [ν]
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, smul_add,
        smul_comm (μ (Prod.fst ⁻¹' S_sub l))⁻¹ (a : ℝ≥0∞),
        smul_comm (μ (Prod.fst ⁻¹' S_sub l))⁻¹ (b : ℝ≥0∞)]
    have hcond_map : (ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd =
        (a : ℝ≥0∞) • ((ν₁[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) +
        (b : ℝ≥0∞) • ((ν₂[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
      rw [hcond_eq, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable]
    have hint : Integrable (Function.uncurry (d l)) ((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) := by
      rw [hcond_map]
      exact (hint₁.smul_measure ENNReal.coe_ne_top).add_measure
        (hint₂.smul_measure ENNReal.coe_ne_top)
    refine ⟨hint, ?_⟩
    have h_int : (∫ t, d l t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l])) =
        (a : ℝ) * (∫ t, d l t.2.1 t.2.2 ∂(ν₁[|Prod.fst ⁻¹' S_sub l])) +
        (b : ℝ) * (∫ t, d l t.2.1 t.2.2 ∂(ν₂[|Prod.fst ⁻¹' S_sub l])) := by
      have hm_ν : (∫ t, d l t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l])) =
          ∫ p, Function.uncurry (d l) p ∂((ν[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hint.aestronglyMeasurable).symm
      have hm_1 : (∫ t, d l t.2.1 t.2.2 ∂(ν₁[|Prod.fst ⁻¹' S_sub l])) =
          ∫ p, Function.uncurry (d l) p ∂((ν₁[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hint₁.aestronglyMeasurable).symm
      have hm_2 : (∫ t, d l t.2.1 t.2.2 ∂(ν₂[|Prod.fst ⁻¹' S_sub l])) =
          ∫ p, Function.uncurry (d l) p ∂((ν₂[|Prod.fst ⁻¹' S_sub l]).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hint₂.aestronglyMeasurable).symm
      rw [hm_ν, hm_1, hm_2, hcond_map,
        integral_add_measure (hint₁.smul_measure ENNReal.coe_ne_top)
          (hint₂.smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal,
        smul_eq_mul, smul_eq_mul]
    rw [h_int]
    exact add_le_add (mul_le_mul_of_nonneg_left hle₁ a.2) (mul_le_mul_of_nonneg_left hle₂ b.2)
  have hmem_ν : bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν ∈
      {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
        IsAdmissibleRV μ d S_sub (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l)
          (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
        r = bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν} :=
    ⟨ν, hprob_ν, hν_adm, rfl⟩
  refine (sInf_le hmem_ν).trans ?_
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def, bitMutualInfoRV_def,
    show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν_snd]
  exact bitMutualInfo_smul_add_smul_le hab (hπ₁_fst.trans hπ₂_fst.symm)

/-- **Corollary 5 (convexity of $R^{\mathrm{C}}$)**:
$R^{\mathrm{C}}(a D_1 + b D_2) \le a R^{\mathrm{C}}(D_1) + b R^{\mathrm{C}}(D_2)$ for $a, b \ge 0$
with $a + b = 1$ on general measurable spaces `X`, `Xhat`. -/
theorem ctcRD_convex [Finite S] [Finite U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {a b : ℝ≥0} (hab : a + b = 1) (μ : Measure (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D₁ D₂ : Λ → ℝ) :
    ctcRD μ d S_sub cls (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) ≤
      (a : ℝ≥0∞) * ctcRD μ d S_sub cls D₁ + (b : ℝ≥0∞) * ctcRD μ d S_sub cls D₂ := by
  rw [ctcRD_eq_aug_optRD μ d S_sub hcls, ctcRD_eq_aug_optRD μ d S_sub hcls,
    ctcRD_eq_aug_optRD μ d S_sub hcls]
  have haug : augLevel (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) =
      fun l_opt ↦ (a : ℝ) * augLevel D₁ l_opt + (b : ℝ) * augLevel D₂ l_opt := by
    ext (_ | l) <;> simp [augLevel]
  rw [haug]
  exact optRD_convex hab μ (augDistortion d cls) (augSubsource S_sub) (augLevel D₁) (augLevel D₂)

/-- **Corollary 5 (convexity of $R^{\mathrm{G}}$)**:
$R^{\mathrm{G}}(a D_1 + b D_2) \le a R^{\mathrm{G}}(D_1) + b R^{\mathrm{G}}(D_2)$ for $a, b \ge 0$
with $a + b = 1$ on general measurable spaces `X`, `Xhat`. -/
theorem labelRD_convex [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {a b : ℝ≥0} (hab : a + b = 1) (μ : Measure (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D₁ D₂ : Λ → ℝ) :
    labelRD μ d S_sub cls (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) ≤
      (a : ℝ≥0∞) * labelRD μ d S_sub cls D₁ + (b : ℝ≥0∞) * labelRD μ d S_sub cls D₂ := by
  let H : ℝ≥0∞ := bitEntropyRV (cls ∘ Prod.snd) μ
  have hH_fin : H ≠ ⊤ := bitEntropyRV_ne_top _ _
  have hctc := ctcRD_convex hab μ d S_sub hcls D₁ D₂
  rw [ctcRD_eq_labelRD_add_entropy μ d S_sub hcls, ctcRD_eq_labelRD_add_entropy μ d S_sub hcls,
    ctcRD_eq_labelRD_add_entropy μ d S_sub hcls] at hctc
  have hrhs : (a : ℝ≥0∞) * (labelRD μ d S_sub cls D₁ + H) +
        (b : ℝ≥0∞) * (labelRD μ d S_sub cls D₂ + H) =
      ((a : ℝ≥0∞) * labelRD μ d S_sub cls D₁ +
        (b : ℝ≥0∞) * labelRD μ d S_sub cls D₂) + H := by
    calc (a : ℝ≥0∞) * (labelRD μ d S_sub cls D₁ + H) +
          (b : ℝ≥0∞) * (labelRD μ d S_sub cls D₂ + H)
        = (a : ℝ≥0∞) * labelRD μ d S_sub cls D₁ +
            (b : ℝ≥0∞) * labelRD μ d S_sub cls D₂ + ((a : ℝ≥0∞) + b) * H := by ring
      _ = ((a : ℝ≥0∞) * labelRD μ d S_sub cls D₁ +
            (b : ℝ≥0∞) * labelRD μ d S_sub cls D₂) + H := by
          rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  rw [hrhs] at hctc
  exact (ENNReal.add_le_add_iff_right hH_fin).mp hctc

end AugmentedAndConvexity

end Papers.arxiv_2405_11818

end
