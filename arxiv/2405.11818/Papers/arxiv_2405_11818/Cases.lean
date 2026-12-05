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

public import Papers.arxiv_2405_11818.Allocation

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import PaperLib.InformationTheory.RateDistortion.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

/-!
# Perfect Classification and Asymptotic CTC Performance Limit (`arXiv:2405.11818v1`)

Perfect-classification decomposition and equality $R^{\mathrm{G}}(D) = R^*(D)$ when
$|\bar{\Lambda}| = 1$, together with the asymptotic vanishing of $R^{\mathrm{C}}(D_\delta) -
R^*(D_\delta)$, from Sections III-D–E and Appendix B of Jiakun Liu, H. Vincent Poor, Iickho
Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources Under
Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v1`).

## Main declarations

- Perfect-classification decomposition and equality $R^{\mathrm{G}}(D) = R^*(D)$ when
  $|\bar{\Lambda}| = 1$ (Theorem 5,
  `\eqref{e:results.case.conrate}`):
  `labelRD_eq_sum_of_perfect_classification_inj`, `labelRD_eq_sum_of_perfect_classification`,
  `labelRD_eq_optRD_of_perfect_classification_unique_inj`,
  `labelRD_eq_optRD_of_perfect_classification_unique`, `condSubsourceXPMF`.
- Asymptotic vanishing of $R^{\mathrm{C}}(D_\delta) - R^*(D_\delta)$ as $\delta \to 0^+$
  (Corollary 6):
  `updateLevel`, `updateLevel_self`, `updateLevel_of_ne`, `tendsto_ctcRD_sub_optRD_zero`.

## Source correspondence

- `\label{thm:results.case.case}` (Theorem 5, `\eqref{e:results.case.conrate}`):
  `labelRD_eq_sum_of_perfect_classification_inj`, `labelRD_eq_sum_of_perfect_classification`,
  `labelRD_eq_optRD_of_perfect_classification_unique_inj`,
  `labelRD_eq_optRD_of_perfect_classification_unique`, `condSubsourceXPMF`.
- `\label{cor:results.comparison.limit}` (Corollary 6):
  `updateLevel`, `updateLevel_self`, `updateLevel_of_ne`, `tendsto_ctcRD_sub_optRD_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Helpers

private lemma measurable_fst_snd_fst'' {S X Xhat : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat] :
    Measurable (fun t : S × X × Xhat ↦ (t.1, t.2.1)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private lemma ae_iff_measure_symmDiff {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) {A : Set S} {B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hae : ∀ᵐ p ∂μ, p.1 ∈ A ↔ p.2 ∈ B) :
    ∀ {E : Set (S × X)}, MeasurableSet E →
      μ (E ∩ Prod.fst ⁻¹' A) = μ (E ∩ Prod.snd ⁻¹' B) := by
  intro E hE
  have hL : MeasurableSet (E ∩ Prod.fst ⁻¹' A) := hE.inter (measurable_fst hA)
  have hR : MeasurableSet (E ∩ Prod.snd ⁻¹' B) := hE.inter (measurable_snd hB)
  have h_ae_ind :
      (E ∩ Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[μ]
      (E ∩ Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [hae] with p hp
    by_cases hpE : p ∈ E
    · by_cases hpA : p.1 ∈ A
      · have hpB : p.2 ∈ B := hp.mp hpA
        have h1 : p ∈ E ∩ Prod.fst ⁻¹' A := ⟨hpE, hpA⟩
        have h2 : p ∈ E ∩ Prod.snd ⁻¹' B := ⟨hpE, hpB⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have hpB : p.2 ∉ B := fun h ↦ hpA (hp.mpr h)
        have h1 : p ∉ E ∩ Prod.fst ⁻¹' A := fun h ↦ hpA h.2
        have h2 : p ∉ E ∩ Prod.snd ⁻¹' B := fun h ↦ hpB h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : p ∉ E ∩ Prod.fst ⁻¹' A := fun h ↦ hpE h.1
      have h2 : p ∉ E ∩ Prod.snd ⁻¹' B := fun h ↦ hpE h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [← lintegral_indicator_one hL, ← lintegral_indicator_one hR]
  exact lintegral_congr_ae h_ae_ind

private lemma restrict_eq_of_ae_iff {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) {A : Set S} {B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hae : ∀ᵐ p ∂μ, p.1 ∈ A ↔ p.2 ∈ B) :
    μ.restrict (Prod.fst ⁻¹' A) = μ.restrict (Prod.snd ⁻¹' B) := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
  exact ae_iff_measure_symmDiff μ hA hB hae hE

private lemma map_eq_of_restrict_ae_iff {S X Xhat : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Xhat]
    {μ : Measure (S × X)} {ν : Measure (S × X × Xhat)}
    (hmarg : ν.map (fun t ↦ (t.1, t.2.1)) = μ)
    {A : Set S} {B : Set X} (hae : ∀ᵐ p ∂μ, p.1 ∈ A ↔ p.2 ∈ B) :
    ∀ᵐ t ∂ν, t.1 ∈ A ↔ t.2.1 ∈ B := by
  have h1 : ∀ᵐ p ∂(ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1))), p.1 ∈ A ↔ p.2 ∈ B := by
    rwa [hmarg]
  exact ae_of_ae_map measurable_fst_snd_fst''.aemeasurable h1

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (fun p : α × β ↦ p.1) ⟂ᵢ[μ.prod ν] (fun p ↦ p.2) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr ?_
  have hfst : (μ.prod ν).map Prod.fst = μ := Measure.fst_prod
  have hsnd : (μ.prod ν).map Prod.snd = ν := Measure.snd_prod
  have hid : (μ.prod ν).map (fun p : α × β ↦ (p.1, p.2)) = μ.prod ν := Measure.map_id
  rw [hid, hfst, hsnd]

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : (∑ a : α, p a) = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), h1, ENNReal.toReal_one]

private lemma restrict_eq_smul_cond'' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Set α} (h0 : μ E ≠ 0) (htop : μ E ≠ ⊤) :
    μ.restrict E = μ E • μ[|E] := by
  change μ.restrict E = μ E • ((μ E)⁻¹ • μ.restrict E)
  rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

end Helpers

section PerfectClassificationAndLimit

variable {S X Xhat U Λ : Type*}

/-- Conditional distribution $Q_\lambda$ of $X$ given $S \in \mathcal{S}_\lambda$ on finite
alphabets (falling back to `pSX.support_nonempty.choose.2` when
$\Pr[S \in \mathcal{S}_\lambda] = 0$). -/
def condSubsourceXPMF [Fintype S] [Fintype X] (pSX : PMF (S × X)) (A : Set S) : PMF X := by
  classical
  let m : ℝ := ∑ p : S × X, A.indicator (fun _ ↦ (pSX p).toReal) p.1
  exact if hA : 0 < m then
    PMF.ofFintype (fun x : X ↦
      ENNReal.ofReal ((∑ s : S, A.indicator (fun _ ↦ (pSX (s, x)).toReal) s) / m))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg
            (Finset.sum_nonneg fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) s)
            hA.le),
          ← Finset.sum_div]
        have hsub : (∑ x : X, ∑ s : S, A.indicator (fun _ ↦ (pSX (s, x)).toReal) s) = m := by
          dsimp only [m]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [hsub, div_self hA.ne', ENNReal.ofReal_one])
  else PMF.pure pSX.support_nonempty.choose.2

/-- Finite-alphabet bridge: `(condSubsourceXPMF pSX A).toMeasure` equals the $X$-marginal of
`pSX.toMeasure[|Prod.fst ⁻¹' A]` whenever `0 < subsourceProb pSX.toMeasure A`. -/
lemma condSubsourceXPMF_toMeasure_eq [Fintype S] [Fintype X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (A : Set S) (hA : 0 < subsourceProb pSX.toMeasure A) :
    (condSubsourceXPMF pSX A).toMeasure =
      (pSX.toMeasure[|Prod.fst ⁻¹' A]).map Prod.snd := by
  classical
  have hm : (∑ p : S × X, A.indicator (fun _ ↦ (pSX p).toReal) p.1) =
      subsourceProb pSX.toMeasure A := (subsourceProb_toMeasure pSX A).symm
  have hm_pos : 0 < ∑ p : S × X, A.indicator (fun _ ↦ (pSX p).toReal) p.1 := by rwa [hm]
  have hA_meas : MeasurableSet (Prod.fst ⁻¹' A : Set (S × X)) :=
    measurable_fst (A.toFinite.measurableSet)
  ext E hE
  have hE_fin : E = (E.toFinite.toFinset : Set X) := by ext x; simp
  rw [PMF.toMeasure_apply_fintype, Measure.map_apply measurable_snd hE, cond_apply hA_meas]
  have hden_eq : pSX.toMeasure (Prod.fst ⁻¹' A) =
      ENNReal.ofReal (subsourceProb pSX.toMeasure A) := by
    rw [subsourceProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hden_pos : 0 < ENNReal.ofReal (subsourceProb pSX.toMeasure A) := ENNReal.ofReal_pos.mpr hA
  rw [hden_eq, PMF.toMeasure_apply_fintype]
  have hE_sum : (∑ x : X, E.indicator (fun x' ↦ condSubsourceXPMF pSX A x') x) =
      ∑ x : X, E.indicator (fun x' ↦
        (∑ s : S, A.indicator (fun _ ↦ pSX (s, x')) s) /
          ENNReal.ofReal (subsourceProb pSX.toMeasure A)) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, condSubsourceXPMF]
      rw [dite_eq_left hm_pos, PMF.ofFintype_apply, hm, ENNReal.ofReal_div_of_pos hA,
        ENNReal.ofReal_sum_of_nonneg
          (fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) s)]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ A <;> simp [hs, ENNReal.ofReal_toReal (pSX.apply_ne_top _)]
    · simp [hx]
  rw [hE_sum]
  have hnum : (∑ p : S × X, (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' E).indicator (fun p ↦ pSX p) p) =
      ∑ x : X, E.indicator (fun x' ↦ ∑ s : S, A.indicator (fun _ ↦ pSX (s, x')) s) x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ A <;> simp [hs, hx]
    · rw [Set.indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hx]
  rw [hnum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ E
  · simp [Set.indicator_of_mem hx, div_eq_mul_inv, mul_comm]
  · simp [Set.indicator_of_notMem hx]

/-- **Theorem 5 (part 1, general label alphabet)** (`\label{thm:results.case.case}`,
`\eqref{e:results.case.conrate}`): on general measurable spaces `X`, `Xhat`, when
$S \in \mathcal{S}_\lambda$ is equivalent to $c(X) = \iota(\lambda)$ almost surely under `μ`
for an injective embedding $\iota : \Lambda \hookrightarrow \mathcal{U}$,
$R^{\mathrm{G}}(D) = \sum_{\lambda \in \bar{\Lambda}} \Pr[S \in \mathcal{S}_\lambda]
R^{(\lambda)}(D(\lambda))$, where $R^{(\lambda)}$ is the classical rate-distortion function of
$Q_\lambda$ (`(μ[|Prod.fst ⁻¹' S_sub l]).map Prod.snd`). -/
theorem labelRD_eq_sum_of_perfect_classification_inj [Finite S] [Fintype U] [Fintype Λ]
    [Nonempty Xhat] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (ι : Λ → U) (hι : Function.Injective ι)
    (hperf : ∀ l : Λ, ∀ᵐ p ∂μ, p.1 ∈ S_sub l ↔ cls p.2 = ι l)
    (D : Λ → ℝ) (hd : ∀ l x xhat, 0 ≤ d l x xhat) :
    labelRD μ d S_sub cls D =
      ∑ l ∈ activeCriteria μ S_sub,
        ENNReal.ofReal (subsourceProb μ (S_sub l)) *
          classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hEl : ∀ l : Λ, MeasurableSet (S_sub l) := fun l ↦ (S_sub l).toFinite.measurableSet
  have hEu_SX : ∀ u : U, MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u} : Set (S × X)) := fun u ↦
    (hcls.comp measurable_snd) (measurableSet_singleton u)
  have hprob_eq : ∀ l : Λ, subsourceProb μ (S_sub l) = labelProb μ cls (ι l) := by
    intro l
    rw [subsourceProb_def, labelProb_def, Measure.real, Measure.real]
    congr 1
    have h1 := ae_iff_measure_symmDiff μ (hEl l) (hcls (measurableSet_singleton (ι l)))
      (hperf l) MeasurableSet.univ
    rw [Set.univ_inter, Set.univ_inter] at h1
    exact h1
  have hjoint_eq : ∀ (l : Λ) (u : U),
      jointSubsourceLabelProb μ S_sub cls l u =
        if u = ι l then subsourceProb μ (S_sub l) else 0 := by
    intro l u
    rw [jointSubsourceLabelProb_def, subsourceProb_def, Measure.real, Measure.real]
    have hres := ae_iff_measure_symmDiff μ (hEl l) (hcls (measurableSet_singleton (ι l)))
      (hperf l) (hEu_SX u)
    by_cases hu : u = ι l
    · subst hu
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      have heq1 : ((cls ∘ Prod.snd : S × X → U) ⁻¹' {ι l}) ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l}) =
          (Prod.snd ⁻¹' (cls ⁻¹' {ι l}) : Set (S × X)) := by ext ⟨s, x⟩; simp
      have heq2 : Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {ι l} =
          (cls ∘ Prod.snd) ⁻¹' {ι l} ∩ Prod.fst ⁻¹' S_sub l := Set.inter_comm _ _
      have huniv := ae_iff_measure_symmDiff μ (hEl l)
        (hcls (measurableSet_singleton (ι l))) (hperf l) MeasurableSet.univ
      rw [Set.univ_inter, Set.univ_inter] at huniv
      rw [heq2, hres, heq1, ← huniv]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
      have heq2 : Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u} =
          (cls ∘ Prod.snd) ⁻¹' {u} ∩ Prod.fst ⁻¹' S_sub l := Set.inter_comm _ _
      have hemp : ((cls ∘ Prod.snd : S × X → U) ⁻¹' {u}) ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l}) = ∅ := by
        ext ⟨s, x⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hu (h1.symm.trans h2)
      rw [heq2, hres, hemp, measure_empty, ENNReal.toReal_zero]
  by_cases hD_neg : ∃ l₀ ∈ activeCriteria μ S_sub, D l₀ < 0
  · obtain ⟨l₀, hl₀, hDl₀⟩ := hD_neg
    have hp₀_pos : 0 < subsourceProb μ (S_sub l₀) := (mem_activeCriteria_iff _ _ _).mp hl₀
    have hRD_top : classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l₀]) (d l₀) (D l₀) = ⊤ := by
      rw [classicalRD_def]
      have hemp : {r : ℝ≥0∞ | ∃ π : Measure (X × Xhat), IsProbabilityMeasure π ∧
          π.fst = (μ[|Prod.fst ⁻¹' S_sub l₀]).map Prod.snd ∧
          Integrable (Function.uncurry (d l₀)) π ∧
          (∫ p, d l₀ p.1 p.2 ∂π) ≤ D l₀ ∧ r = bitMutualInfo π} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro π _ _ _ hd_le _
        have hnn : 0 ≤ ∫ p, d l₀ p.1 p.2 ∂π := integral_nonneg fun p ↦ hd l₀ p.1 p.2
        linarith
      rw [hemp, sInf_empty]
    have hrhs_top : (∑ l ∈ activeCriteria μ S_sub,
        ENNReal.ofReal (subsourceProb μ (S_sub l)) *
          classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l)) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨l₀, hl₀, by
        rw [hRD_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp₀_pos).ne']⟩
    have hlhs_top : labelRD μ d S_sub cls D = ⊤ := by
      rw [labelRD_def]
      have hemp : {r : ℝ≥0∞ | ∃ (ν : Measure (S × X × Xhat)) (_ : IsProbabilityMeasure ν),
          IsAdmissibleRV μ d S_sub D (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν ∧
          r = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1)
            (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) ν} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro ν _ hadm _
        have hle := (hadm.2.2.2.2.2 l₀ hl₀).2
        have hnn : 0 ≤ ∫ t, d l₀ t.2.1 t.2.2 ∂(ν[|Prod.fst ⁻¹' S_sub l₀]) :=
          integral_nonneg fun t ↦ hd l₀ t.2.1 t.2.2
        linarith
      rw [hemp, sInf_empty]
    rw [hlhs_top, hrhs_top]
  · push Not at hD_neg
    have hact_cond : ∀ l ∈ activeCriteria μ S_sub,
        activeCriteria (condLabelMeasure μ cls (ι l)) S_sub = {l} := by
      intro l hl
      have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
      have hu_pos : 0 < labelProb μ cls (ι l) := by rwa [← hprob_eq l]
      have hne_u : μ ((cls ∘ Prod.snd) ⁻¹' {ι l}) ≠ 0 := (labelProb_pos_iff μ cls (ι l)).mp hu_pos
      ext l'
      rw [mem_activeCriteria_iff, Finset.mem_singleton]
      constructor
      · intro hl'
        by_contra hne
        have hsub0 : subsourceProb (condLabelMeasure μ cls (ι l)) (S_sub l') = 0 := by
          rw [subsourceProb_def, condLabelMeasure_def, Measure.real,
            cond_apply (hEu_SX (ι l)), Set.inter_comm]
          have h1 := ae_iff_measure_symmDiff μ (hEl l') (hcls (measurableSet_singleton (ι l')))
            (hperf l') (hEu_SX (ι l))
          have h2 : (cls ∘ Prod.snd) ⁻¹' {ι l} ∩ Prod.fst ⁻¹' S_sub l' =
              Prod.fst ⁻¹' S_sub l' ∩ (cls ∘ Prod.snd) ⁻¹' {ι l} := Set.inter_comm _ _
          have hemp : ((cls ∘ Prod.snd) ⁻¹' {ι l} ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l'}) : Set (S × X)) =
              ∅ := by
            ext ⟨s, x⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro h1' h2'
            exact hne (hι (h2'.symm.trans h1'))
          rw [← h2, h1, hemp, measure_empty, mul_zero, ENNReal.toReal_zero]
        linarith
      · intro hll'
        rw [hll']
        have hsub1 : subsourceProb (condLabelMeasure μ cls (ι l)) (S_sub l) = 1 := by
          rw [subsourceProb_def, condLabelMeasure_def, Measure.real,
            cond_apply (hEu_SX (ι l)), Set.inter_comm]
          have h1 := ae_iff_measure_symmDiff μ (hEl l) (hcls (measurableSet_singleton (ι l)))
            (hperf l) (hEu_SX (ι l))
          have h2 : (cls ∘ Prod.snd) ⁻¹' {ι l} ∩ Prod.fst ⁻¹' S_sub l =
              Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {ι l} := Set.inter_comm _ _
          have hself : ((cls ∘ Prod.snd) ⁻¹' {ι l} ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l}) : Set (S × X)) =
              (cls ∘ Prod.snd) ⁻¹' {ι l} := by ext ⟨s, x⟩; simp
          rw [← h2, h1, hself, ENNReal.inv_mul_cancel hne_u (measure_ne_top μ _),
            ENNReal.toReal_one]
        linarith
    have hopt_vec_eq : ∀ l ∈ activeCriteria μ S_sub, ∀ δ_vec : Λ → ℝ,
        optRD (condLabelMeasure μ cls (ι l)) d S_sub δ_vec =
          classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (δ_vec l) := by
      intro l hl δ_vec
      have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
      have hu_pos : 0 < labelProb μ cls (ι l) := by rwa [← hprob_eq l]
      have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls (ι l)) :=
        condLabelMeasure_isProbabilityMeasure μ cls hu_pos
      have hne_u : μ ((cls ∘ Prod.snd) ⁻¹' {ι l}) ≠ 0 := (labelProb_pos_iff μ cls (ι l)).mp hu_pos
      have hne_l : μ (Prod.fst ⁻¹' S_sub l) ≠ 0 := (subsourceProb_pos_iff μ (S_sub l)).mp hp_pos
      have hprob_l : IsProbabilityMeasure (μ[|Prod.fst ⁻¹' S_sub l]) :=
        cond_isProbabilityMeasure hne_l
      have hcond_eq : condLabelMeasure μ cls (ι l) = μ[|Prod.fst ⁻¹' S_sub l] := by
        rw [condLabelMeasure_def]
        have hres : μ.restrict (Prod.fst ⁻¹' S_sub l) =
            μ.restrict ((cls ∘ Prod.snd) ⁻¹' {ι l}) :=
          restrict_eq_of_ae_iff μ (hEl l) (hcls (measurableSet_singleton (ι l))) (hperf l)
        have hmass : μ (Prod.fst ⁻¹' S_sub l) = μ ((cls ∘ Prod.snd) ⁻¹' {ι l}) := by
          have h := ae_iff_measure_symmDiff μ (hEl l) (hcls (measurableSet_singleton (ι l)))
            (hperf l) MeasurableSet.univ
          rw [Set.univ_inter, Set.univ_inter] at h
          exact h
        change (μ ((cls ∘ Prod.snd) ⁻¹' {ι l}))⁻¹ •
            μ.restrict ((cls ∘ Prod.snd) ⁻¹' {ι l}) =
          (μ (Prod.fst ⁻¹' S_sub l))⁻¹ • μ.restrict (Prod.fst ⁻¹' S_sub l)
        rw [hres, hmass]
      have hmarg_cu : (condLabelMeasure μ cls (ι l)).map Prod.snd =
          (μ[|Prod.fst ⁻¹' S_sub l]).map Prod.snd := by rw [hcond_eq]
      rw [optRD_def, classicalRD_def]
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨π, hprob_π, hfst_π, hint_π, hdist_π, rfl⟩
        rw [← hmarg_cu] at hfst_π
        let μu := condLabelMeasure μ cls (ι l)
        let ν := markovCoupling μu π
        have hfst_π' : π.fst = μu.snd := hfst_π
        have hprob_ν : IsProbabilityMeasure ν := markovCoupling_isProbabilityMeasure μu π hfst_π'
        have hν_marg : ν.map (fun t ↦ (t.1, t.2.1)) = μu :=
          markovCoupling_map_fst_snd μu π hfst_π'
        have hν_CI : SubsigmaCondIndep
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) ν :=
          markovCoupling_subsigmaCondIndep μu π hfst_π'
        have hν_snd : ν.map Prod.snd = π := markovCoupling_map_snd μu π hfst_π'
        have hν_full : ν (Prod.fst ⁻¹' S_sub l) = 1 := by
          have hmap_apply := Measure.map_apply measurable_fst_snd_fst'' (measurable_fst (hEl l))
            (μ := ν)
          change (ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1))) (Prod.fst ⁻¹' S_sub l) =
            ν (Prod.fst ⁻¹' S_sub l) at hmap_apply
          rw [← hmap_apply, hν_marg]
          change μu (Prod.fst ⁻¹' S_sub l) = 1
          dsimp only [μu]
          rw [hcond_eq, cond_apply (measurable_fst (hEl l)), Set.inter_self,
            ENNReal.inv_mul_cancel hne_l (measure_ne_top μ _)]
        have hν_cond : ν[|Prod.fst ⁻¹' S_sub l] = ν := by
          change (ν (Prod.fst ⁻¹' S_sub l))⁻¹ • ν.restrict (Prod.fst ⁻¹' S_sub l) = ν
          have hcompl0 : ν (Prod.fst ⁻¹' S_sub l)ᶜ = 0 := by
            rw [prob_compl_eq_one_sub (measurable_fst (hEl l)), hν_full, tsub_self]
          rw [hν_full, inv_one, one_smul,
            Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl0)]
        have hν_adm : IsAdmissibleRV μu d S_sub δ_vec
            (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν := by
          refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
            measurable_snd.comp measurable_snd, hν_marg, hν_CI, fun l' hl' ↦ ?_⟩
          rw [hact_cond l hl, Finset.mem_singleton] at hl'
          subst hl'
          rw [hν_cond]
          refine ⟨by rwa [hν_snd], ?_⟩
          change (∫ t, Function.uncurry (d l') t.2 ∂ν) ≤ δ_vec l'
          have hint_ν : Integrable (Function.uncurry (d l')) (ν.map Prod.snd) := by
            rwa [hν_snd]
          rw [← integral_map measurable_snd.aemeasurable hint_ν.aestronglyMeasurable, hν_snd]
          exact hdist_π
        refine sInf_le ⟨ν, hprob_ν, hν_adm, ?_⟩
        rw [bitMutualInfoRV_def,
          show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν_snd]
      · refine le_sInf ?_
        rintro _ ⟨ν, hprob_ν, hadm_ν, rfl⟩
        have hl_act : l ∈ activeCriteria (condLabelMeasure μ cls (ι l)) S_sub := by
          rw [hact_cond l hl]; exact Finset.mem_singleton_self l
        obtain ⟨hint_l, hdist_l⟩ := hadm_ν.2.2.2.2.2 l hl_act
        have hν_full : ν (Prod.fst ⁻¹' S_sub l) = 1 := by
          have hmap_apply := Measure.map_apply measurable_fst_snd_fst'' (measurable_fst (hEl l))
            (μ := ν)
          change (ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1))) (Prod.fst ⁻¹' S_sub l) =
            ν (Prod.fst ⁻¹' S_sub l) at hmap_apply
          rw [← hmap_apply, hadm_ν.2.2.2.1, hcond_eq, cond_apply (measurable_fst (hEl l)),
            Set.inter_self, ENNReal.inv_mul_cancel hne_l (measure_ne_top μ _)]
        have hν_cond : ν[|Prod.fst ⁻¹' S_sub l] = ν := by
          change (ν (Prod.fst ⁻¹' S_sub l))⁻¹ • ν.restrict (Prod.fst ⁻¹' S_sub l) = ν
          have hcompl0 : ν (Prod.fst ⁻¹' S_sub l)ᶜ = 0 := by
            rw [prob_compl_eq_one_sub (measurable_fst (hEl l)), hν_full, tsub_self]
          rw [hν_full, inv_one, one_smul,
            Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl0)]
        rw [hν_cond] at hint_l hdist_l
        let π := ν.map Prod.snd
        have hprob_π : IsProbabilityMeasure π :=
          (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_ν
        have hfst_π : π.fst = (μ[|Prod.fst ⁻¹' S_sub l]).map Prod.snd := by
          dsimp only [π]
          rw [Measure.fst, Measure.map_map measurable_fst measurable_snd, ← hmarg_cu,
            ← hadm_ν.2.2.2.1, Measure.map_map measurable_snd measurable_fst_snd_fst'']
          rfl
        refine sInf_le ⟨π, hprob_π, hfst_π, hint_l, ?_, ?_⟩
        · change (∫ p, Function.uncurry (d l) p ∂π) ≤ δ_vec l
          rw [integral_map measurable_snd.aemeasurable hint_l.aestronglyMeasurable]
          exact hdist_l
        · rw [bitMutualInfoRV_def]
    have hsub_u : (activeCriteria μ S_sub).image ι ⊆ activeLabels μ cls := by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
      rw [mem_activeLabels_iff, ← hprob_eq l]
      exact (mem_activeCriteria_iff _ _ _).mp hl
    rw [labelRD_eq_sInf_allocation μ d S_sub hcls D hd]
    refine le_antisymm ?_ ?_
    · let δ : Λ → U → ℝ := fun l _ ↦ max 0 (D l)
      have hδ_nn : ∀ l u, 0 ≤ δ l u := fun l _ ↦ le_max_left 0 (D l)
      have hδ_sum : ∀ l : Λ, ∑ u ∈ activeLabels μ cls,
          jointSubsourceLabelProb μ S_sub cls l u * δ l u ≤ subsourceProb μ (S_sub l) * D l := by
        intro l
        simp_rw [hjoint_eq l]
        by_cases hl : l ∈ activeCriteria μ S_sub
        · have hu_mem : ι l ∈ activeLabels μ cls := by
            rw [mem_activeLabels_iff, ← hprob_eq l]
            exact (mem_activeCriteria_iff _ _ _).mp hl
          rw [Finset.sum_eq_single (ι l)]
          · simp only [↓reduceIte, δ, max_eq_right (hD_neg l hl)]
            exact le_rfl
          · intro u _ hu; simp [hu]
          · intro hmem; exact False.elim (hmem hu_mem)
        · have hp0 : subsourceProb μ (S_sub l) = 0 := by
            rw [mem_activeCriteria_iff, not_lt] at hl
            exact le_antisymm hl (subsourceProb_nonneg μ (S_sub l))
          rw [hp0, zero_mul]
          refine Finset.sum_nonpos fun u _ ↦ ?_
          simp
      have hmem_δ : (∑ u ∈ activeLabels μ cls,
            ENNReal.ofReal (labelProb μ cls u) *
              optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)) ∈
          {r : ℝ≥0∞ | ∃ δ' : Λ → U → ℝ,
            IsDistortionAllocation μ S_sub cls D δ' ∧
            r = ∑ u ∈ activeLabels μ cls,
              ENNReal.ofReal (labelProb μ cls u) *
                optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ' l u)} :=
        ⟨δ, ⟨hδ_nn, hδ_sum⟩, rfl⟩
      refine (sInf_le hmem_δ).trans_eq ?_
      have hsum_img :
          (∑ u ∈ (activeCriteria μ S_sub).image ι,
            ENNReal.ofReal (labelProb μ cls u) *
              optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)) =
          ∑ l ∈ activeCriteria μ S_sub,
            ENNReal.ofReal (subsourceProb μ (S_sub l)) *
              classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [← hprob_eq l, hopt_vec_eq l hl (fun l' ↦ δ l' (ι l))]
        simp [δ, max_eq_right (hD_neg l hl)]
      rw [← hsum_img]
      symm
      refine Finset.sum_subset hsub_u fun u hu hnot_img ↦ ?_
      have hact_empty : activeCriteria (condLabelMeasure μ cls u) S_sub = ∅ := by
        ext l
        simp only [Finset.notMem_empty, iff_false]
        intro hl_u
        have hpos_u : 0 < subsourceProb (condLabelMeasure μ cls u) (S_sub l) :=
          (mem_activeCriteria_iff _ _ _).mp hl_u
        have hne_u : μ ((cls ∘ Prod.snd) ⁻¹' {u}) ≠ 0 :=
          (labelProb_pos_iff μ cls u).mp ((mem_activeLabels_iff _ _ _).mp hu)
        have hpos_ul : μ (Prod.fst ⁻¹' S_sub l ∩ (cls ∘ Prod.snd) ⁻¹' {u}) ≠ 0 := by
          have hu_pos : 0 < labelProb μ cls u := (mem_activeLabels_iff _ _ _).mp hu
          have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls u) :=
            condLabelMeasure_isProbabilityMeasure μ cls hu_pos
          have hsub_ne := (subsourceProb_pos_iff (condLabelMeasure μ cls u) (S_sub l)).mp hpos_u
          rw [condLabelMeasure_def, cond_apply (hEu_SX u)] at hsub_ne
          intro h0
          apply hsub_ne
          rw [Set.inter_comm, h0, mul_zero]
        have hpos_both : μ ((cls ∘ Prod.snd) ⁻¹' {u} ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l})) ≠ 0 := by
          have h1 := ae_iff_measure_symmDiff μ (hEl l) (hcls (measurableSet_singleton (ι l)))
            (hperf l) (hEu_SX u)
          rwa [← h1, Set.inter_comm]
        have hu_eq : ι l = u := by
          by_contra hne_iu
          have hemp : ((cls ∘ Prod.snd) ⁻¹' {u} ∩ Prod.snd ⁻¹' (cls ⁻¹' {ι l}) : Set (S × X)) =
              ∅ := by
            ext ⟨s, x⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
              Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro h1 h2
            exact hne_iu (h2.symm.trans h1)
          exact hpos_both (by rw [hemp, measure_empty])
        have hsub_l_pos : 0 < subsourceProb μ (S_sub l) := by
          rw [subsourceProb_pos_iff]
          intro h0
          exact hpos_ul (measure_mono_null Set.inter_subset_left h0)
        have hl_act : l ∈ activeCriteria μ S_sub := (mem_activeCriteria_iff _ _ _).mpr hsub_l_pos
        exact hnot_img (Finset.mem_image.mpr ⟨l, hl_act, hu_eq⟩)
      have hopt0 : optRD (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u) = 0 := by
        refine le_antisymm ?_ bot_le
        let xhat₀ : Xhat := Classical.arbitrary Xhat
        have hu_pos : 0 < labelProb μ cls u := (mem_activeLabels_iff _ _ _).mp hu
        have hprob_cu : IsProbabilityMeasure (condLabelMeasure μ cls u) :=
          condLabelMeasure_isProbabilityMeasure μ cls hu_pos
        let ν₀ : Measure (S × X × Xhat) :=
          (condLabelMeasure μ cls u).map (fun p ↦ (p.1, p.2, xhat₀))
        have hφ₀ : Measurable (fun p : S × X ↦ (p.1, p.2, xhat₀)) :=
          measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
        have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
          (Measure.isProbabilityMeasure_map_iff hφ₀.aemeasurable).mpr hprob_cu
        have hν₀_marg : ν₀.map (fun t ↦ (t.1, t.2.1)) = condLabelMeasure μ cls u := by
          dsimp only [ν₀]
          rw [Measure.map_map measurable_fst_snd_fst'' hφ₀]
          exact Measure.map_id
        have hν₀_CI : SubsigmaCondIndep
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
            (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) ν₀ := by
          intro t₁ _ t₂ ⟨A, hA, ht₂⟩
          subst ht₂
          have hmeas_pre : MeasurableSet ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A) :=
            (measurable_snd.comp measurable_snd) hA
          have hmX : MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance ≤
              (inferInstance : MeasurableSpace (S × X × Xhat)) :=
            (measurable_fst.comp measurable_snd).comap_le
          by_cases hmem : xhat₀ ∈ A
          · have hae : ∀ᵐ t ∂ν₀, t.2.2 ∈ A := by
              rw [ae_iff]
              have hcomp : {t : S × X × Xhat | ¬ t.2.2 ∈ A} =
                  ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A)ᶜ := rfl
              dsimp only [ν₀]
              rw [hcomp, Measure.map_apply hφ₀ hmeas_pre.compl]
              have hemp : (fun p : S × X ↦ (p.1, p.2, xhat₀)) ⁻¹'
                  ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A)ᶜ = ∅ := by
                ext p; simp [hmem]
              rw [hemp, measure_empty]
            have h1 : ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν₀]
                fun _ ↦ (1 : ℝ) := by
              filter_upwards [hae] with t ht
              simp [ht]
            have h2 : (t₁ ∩ (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator
                  (fun _ ↦ (1 : ℝ)) =ᵐ[ν₀] t₁.indicator (fun _ ↦ (1 : ℝ)) := by
              filter_upwards [hae] with t ht
              by_cases ht1 : t ∈ t₁ <;> simp [ht, ht1]
            have hce1 : ν₀[((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance] =ᵐ[ν₀]
                fun _ ↦ (1 : ℝ) :=
              (condExp_congr_ae h1).trans (EventuallyEq.of_eq (condExp_const hmX (1 : ℝ)))
            have hce2 : ν₀[(t₁ ∩ (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator
                  (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance] =ᵐ[ν₀]
                ν₀[t₁.indicator (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance] :=
              condExp_congr_ae h2
            filter_upwards [hce1, hce2] with t e1 e2
            rw [e2, Pi.mul_apply, e1, mul_one]
          · have hae : ∀ᵐ t ∂ν₀, t.2.2 ∉ A := by
              rw [ae_iff]
              have hcomp : {t : S × X × Xhat | ¬ t.2.2 ∉ A} =
                  (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A := by
                ext t; simp
              dsimp only [ν₀]
              rw [hcomp, Measure.map_apply hφ₀ hmeas_pre]
              have hemp : (fun p : S × X ↦ (p.1, p.2, xhat₀)) ⁻¹'
                  ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A) = ∅ := by
                ext p; simp [hmem]
              rw [hemp, measure_empty]
            have h1 : ((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν₀]
                fun _ ↦ (0 : ℝ) := by
              filter_upwards [hae] with t ht
              simp [ht]
            have h2 : (t₁ ∩ (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator
                  (fun _ ↦ (1 : ℝ)) =ᵐ[ν₀] fun _ ↦ (0 : ℝ) := by
              filter_upwards [hae] with t ht
              simp [ht]
            have hce1 : ν₀[((fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance] =ᵐ[ν₀]
                fun _ ↦ (0 : ℝ) :=
              (condExp_congr_ae h1).trans (EventuallyEq.of_eq (condExp_const hmX (0 : ℝ)))
            have hce2 : ν₀[(t₁ ∩ (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' A).indicator
                  (fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance] =ᵐ[ν₀]
                fun _ ↦ (0 : ℝ) :=
              (condExp_congr_ae h2).trans (EventuallyEq.of_eq (condExp_const hmX (0 : ℝ)))
            filter_upwards [hce1, hce2] with t e1 e2
            rw [e2, Pi.mul_apply, e1, mul_zero]
        have hν₀_adm : IsAdmissibleRV (condLabelMeasure μ cls u) d S_sub (fun l ↦ δ l u)
            (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν₀ := by
          refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
            measurable_snd.comp measurable_snd, hν₀_marg, hν₀_CI, fun l hl_u ↦ ?_⟩
          rw [hact_empty] at hl_u
          exact False.elim (Finset.notMem_empty l hl_u)
        have hind_ν₀ : (fun t : S × X × Xhat ↦ t.2.1) ⟂ᵢ[ν₀] (fun t ↦ t.2.2) := by
          refine (indepFun_iff_map_prod_eq_prod_map_map
            (measurable_fst.comp measurable_snd).aemeasurable
            (measurable_snd.comp measurable_snd).aemeasurable).mpr ?_
          have hpair : ν₀.map (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) =
              ((condLabelMeasure μ cls u).map Prod.snd).prod (Measure.dirac xhat₀) := by
            dsimp only [ν₀]
            rw [Measure.map_map measurable_snd hφ₀]
            ext E hE
            have hφ_snd : (Prod.snd ∘ fun p : S × X ↦ (p.1, p.2, xhat₀)) =
                fun p : S × X ↦ (p.2, xhat₀) := rfl
            rw [hφ_snd, Measure.map_apply (measurable_snd.prodMk measurable_const) hE,
              Measure.prod_apply hE, lintegral_map (measurable_measure_prodMk_left hE)
                measurable_snd,
              ← lintegral_indicator_one ((measurable_snd.prodMk measurable_const) hE)]
            refine lintegral_congr fun p ↦ ?_
            rw [Measure.dirac_apply' _ (measurable_prodMk_left hE)]
            by_cases hp : (p.2, xhat₀) ∈ E <;> simp [hp]
          have hmarg_X : ν₀.map (fun t : S × X × Xhat ↦ t.2.1) =
              (condLabelMeasure μ cls u).map Prod.snd := by
            dsimp only [ν₀]
            rw [show (fun t : S × X × Xhat ↦ t.2.1) = Prod.fst ∘ Prod.snd from rfl,
              Measure.map_map (measurable_fst.comp measurable_snd) hφ₀]
            rfl
          have hmarg_Xhat : ν₀.map (fun t : S × X × Xhat ↦ t.2.2) = Measure.dirac xhat₀ := by
            dsimp only [ν₀]
            rw [show (fun t : S × X × Xhat ↦ t.2.2) = Prod.snd ∘ Prod.snd from rfl,
              Measure.map_map (measurable_snd.comp measurable_snd) hφ₀,
              show (Prod.snd ∘ Prod.snd) ∘ (fun p : S × X ↦ (p.1, p.2, xhat₀)) =
                fun _ : S × X ↦ xhat₀ from rfl]
            ext E hE
            rw [Measure.map_apply measurable_const hE, Measure.dirac_apply' _ hE]
            by_cases hx : xhat₀ ∈ E <;> simp [hx, measure_univ]
          change ν₀.map (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) =
            (ν₀.map (fun t : S × X × Xhat ↦ t.2.1)).prod
              (ν₀.map (fun t : S × X × Xhat ↦ t.2.2))
          rw [hpair, hmarg_X, hmarg_Xhat]
        have hmi0 : bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν₀ = 0 :=
          (bitMutualInfoRV_eq_zero_iff_indepFun
            (measurable_fst.comp measurable_snd).aemeasurable
            (measurable_snd.comp measurable_snd).aemeasurable).mpr hind_ν₀
        exact (optRD_le_of_isAdmissibleRV hν₀_adm).trans_eq hmi0
      rw [hopt0, mul_zero]
    · refine le_sInf ?_
      rintro _ ⟨δ, ⟨_, hδ_sum⟩, rfl⟩
      have hterm_le : ∀ l ∈ activeCriteria μ S_sub,
          ENNReal.ofReal (subsourceProb μ (S_sub l)) *
            classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l) ≤
          ENNReal.ofReal (labelProb μ cls (ι l)) *
            optRD (condLabelMeasure μ cls (ι l)) d S_sub (fun l' ↦ δ l' (ι l)) := by
        intro l hl
        have hp_pos : 0 < subsourceProb μ (S_sub l) := (mem_activeCriteria_iff _ _ _).mp hl
        have hu_mem : ι l ∈ activeLabels μ cls := by
          rw [mem_activeLabels_iff, ← hprob_eq l]
          exact hp_pos
        have hδ_le : δ l (ι l) ≤ D l := by
          have hsum_l := hδ_sum l
          simp_rw [hjoint_eq l] at hsum_l
          rw [Finset.sum_eq_single (ι l)] at hsum_l
          · simp only [↓reduceIte] at hsum_l
            exact le_of_mul_le_mul_left hsum_l hp_pos
          · intro u _ hu; simp [hu]
          · intro hmem; exact False.elim (hmem hu_mem)
        rw [hprob_eq l, hopt_vec_eq l hl (fun l' ↦ δ l' (ι l))]
        exact mul_le_mul_of_nonneg_left (classicalRD_anti _ _ _ hδ_le) bot_le
      calc ∑ l ∈ activeCriteria μ S_sub,
            ENNReal.ofReal (subsourceProb μ (S_sub l)) *
              classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l)
          ≤ ∑ l ∈ activeCriteria μ S_sub,
              ENNReal.ofReal (labelProb μ cls (ι l)) *
                optRD (condLabelMeasure μ cls (ι l)) d S_sub (fun l' ↦ δ l' (ι l)) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ u ∈ (activeCriteria μ S_sub).image ι,
              ENNReal.ofReal (labelProb μ cls u) *
                optRD (condLabelMeasure μ cls u) d S_sub (fun l' ↦ δ l' u) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
        _ ≤ ∑ u ∈ activeLabels μ cls,
              ENNReal.ofReal (labelProb μ cls u) *
                optRD (condLabelMeasure μ cls u) d S_sub (fun l' ↦ δ l' u) :=
            Finset.sum_le_sum_of_subset hsub_u

/-- **Theorem 5 (part 1, $\mathcal{U} = \Lambda$)** (`\label{thm:results.case.case}`,
`\eqref{e:results.case.conrate}`): on general measurable spaces `X`, `Xhat`, when $c : \mathcal{X}
\to \Lambda$ satisfies $S \in \mathcal{S}_\lambda \iff c(X) = \lambda$ almost surely under `μ`,
$R^{\mathrm{G}}(D) = \sum_{\lambda \in \bar{\Lambda}} \Pr[S \in \mathcal{S}_\lambda]
R^{(\lambda)}(D(\lambda))$. -/
theorem labelRD_eq_sum_of_perfect_classification [Finite S] [Fintype Λ] [Nonempty Xhat]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → Λ} (hcls : Measurable cls)
    (hperf : ∀ l : Λ, ∀ᵐ p ∂μ, p.1 ∈ S_sub l ↔ cls p.2 = l)
    (D : Λ → ℝ) (hd : ∀ l x xhat, 0 ≤ d l x xhat) :
    labelRD μ d S_sub cls D =
      ∑ l ∈ activeCriteria μ S_sub,
        ENNReal.ofReal (subsourceProb μ (S_sub l)) *
          classicalRD Prod.snd (μ[|Prod.fst ⁻¹' S_sub l]) (d l) (D l) :=
  labelRD_eq_sum_of_perfect_classification_inj μ d S_sub hcls id Function.injective_id
    hperf D hd

/-- **Theorem 5 (part 2, general label alphabet)**: on general
measurable spaces `X`, `Xhat`, when $S \in \mathcal{S}_\lambda$ is equivalent to
$c(X) = \iota(\lambda)$ almost surely under `μ` and $|\bar{\Lambda}| = 1$,
$R^{\mathrm{G}}(D) = R^*(D)$. -/
theorem labelRD_eq_optRD_of_perfect_classification_unique_inj [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (ι : Λ → U)
    (hperf : ∀ l : Λ, ∀ᵐ p ∂μ, p.1 ∈ S_sub l ↔ cls p.2 = ι l)
    (hcard : (activeCriteria μ S_sub).card = 1) (D : Λ → ℝ) :
    labelRD μ d S_sub cls D = optRD μ d S_sub D := by
  classical
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨l₀, hl₀_eq⟩ := Finset.card_eq_one.mp hcard
  have hl₀ : l₀ ∈ activeCriteria μ S_sub := by
    rw [hl₀_eq]; exact Finset.mem_singleton_self l₀
  have hp₀_pos : 0 < subsourceProb μ (S_sub l₀) := (mem_activeCriteria_iff _ _ _).mp hl₀
  let u₀ : U := ι l₀
  have hEl₀ : MeasurableSet (S_sub l₀) := (S_sub l₀).toFinite.measurableSet
  have hEu₀ : MeasurableSet (cls ⁻¹' {u₀}) := hcls (measurableSet_singleton u₀)
  have hEu₀_SX : MeasurableSet ((cls ∘ Prod.snd) ⁻¹' {u₀} : Set (S × X)) :=
    (hcls.comp measurable_snd) (measurableSet_singleton u₀)
  have hEu₀_T : MeasurableSet ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) :=
    (hcls.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton u₀)
  have hprob_eq : subsourceProb μ (S_sub l₀) = labelProb μ cls u₀ := by
    rw [subsourceProb_def, labelProb_def, Measure.real, Measure.real]
    congr 1
    have h1 := ae_iff_measure_symmDiff μ hEl₀ hEu₀ (hperf l₀) MeasurableSet.univ
    rw [Set.univ_inter, Set.univ_inter] at h1
    exact h1
  have hu₀_pos : 0 < labelProb μ cls u₀ := by rwa [← hprob_eq]
  have hne_u₀ : μ ((cls ∘ Prod.snd) ⁻¹' {u₀}) ≠ 0 := (labelProb_pos_iff μ cls u₀).mp hu₀_pos
  have hne_l₀ : μ (Prod.fst ⁻¹' S_sub l₀) ≠ 0 := (subsourceProb_pos_iff μ (S_sub l₀)).mp hp₀_pos
  refine le_antisymm (labelRD_le_optRD μ d S_sub hcls D) ?_
  rw [labelRD_def]
  refine le_sInf ?_
  rintro _ ⟨ν, hprob_ν, hadm_ν, rfl⟩
  let E₀ : Set X := cls ⁻¹' {u₀}
  let ν₀ : Measure (S × X × Xhat) := ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}]
  have hν_u₀ : ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) =
      μ ((cls ∘ Prod.snd) ⁻¹' {u₀}) := by
    rw [← hadm_ν.2.2.2.1, Measure.map_apply measurable_fst_snd_fst'' hEu₀_SX]
    rfl
  have hν_u₀_ne : ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) ≠ 0 := by
    rwa [hν_u₀]
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := cond_isProbabilityMeasure hν_u₀_ne
  let π₀ : Measure (X × Xhat) := ν₀.map Prod.snd
  have hprob_π₀ : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_ν₀
  let q₀ : Measure Xhat := π₀.snd
  have hprob_q₀ : IsProbabilityMeasure q₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_π₀
  let π' : Measure (X × Xhat) :=
    (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map Prod.snd +
      (μ.snd.restrict E₀ᶜ).prod q₀
  have hπ'_fst : π'.fst = μ.snd := by
    dsimp only [π']
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst measurable_snd,
      show Measure.map Prod.fst ((μ.snd.restrict E₀ᶜ).prod q₀) =
        ((μ.snd.restrict E₀ᶜ).prod q₀).fst from rfl, Measure.fst_prod]
    have h1 : ((ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map
        (Prod.fst ∘ Prod.snd)) = μ.snd.restrict E₀ := by
      ext A hA
      rw [Measure.map_apply (measurable_fst.comp measurable_snd) hA,
        Measure.restrict_apply ((measurable_fst.comp measurable_snd) hA),
        Measure.snd, Measure.restrict_apply hA,
        Measure.map_apply measurable_snd (hA.inter hEu₀),
        ← hadm_ν.2.2.2.1,
        Measure.map_apply measurable_fst_snd_fst'' (measurable_snd (hA.inter hEu₀))]
      rfl
    rw [h1]
    ext A hA
    rw [FunLike.coe_add, Pi.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    calc μ.snd (A ∩ E₀) + μ.snd (A ∩ E₀ᶜ)
        = μ.snd ((A ∩ E₀) ∪ (A ∩ E₀ᶜ)) :=
          (measure_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
            (hA.inter hEu₀.compl)).symm
      _ = μ.snd A := by rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  have hprob_π' : IsProbabilityMeasure π' := by
    constructor
    have h := congrArg (fun m : Measure X ↦ m Set.univ) hπ'_fst
    simpa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, measure_univ] using h
  let ν' : Measure (S × X × Xhat) := markovCoupling μ π'
  have hprob_ν' : IsProbabilityMeasure ν' := markovCoupling_isProbabilityMeasure μ π' hπ'_fst
  have hν'_marg : ν'.map (fun t ↦ (t.1, t.2.1)) = μ := markovCoupling_map_fst_snd μ π' hπ'_fst
  have hν'_CI : SubsigmaCondIndep
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) inferInstance)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) inferInstance)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) inferInstance) ν' :=
    markovCoupling_subsigmaCondIndep μ π' hπ'_fst
  have hν'_snd : ν'.map Prod.snd = π' := markovCoupling_map_snd μ π' hπ'_fst
  have hπ'_res_E₀ : π'.restrict (Prod.fst ⁻¹' E₀) =
      (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map Prod.snd := by
    dsimp only [π']
    rw [Measure.restrict_add]
    have hzero : ((μ.snd.restrict E₀ᶜ).prod q₀).restrict (Prod.fst ⁻¹' E₀) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.prod_apply (measurable_fst hEu₀)]
      have hsub : ∀ x ∈ E₀, Prod.mk x ⁻¹' (Prod.fst ⁻¹' E₀ : Set (X × Xhat)) = Set.univ :=
        fun _ hx ↦ by ext _; simp [hx]
      have hzero_ae : ∀ᵐ x ∂(μ.snd.restrict E₀ᶜ),
          q₀ (Prod.mk x ⁻¹' (Prod.fst ⁻¹' E₀ : Set (X × Xhat))) = 0 := by
        refine ae_restrict_of_forall_mem hEu₀.compl fun x hx ↦ ?_
        have hemp : Prod.mk x ⁻¹' (Prod.fst ⁻¹' E₀ : Set (X × Xhat)) = ∅ := by
          ext _; simpa [E₀] using hx
        rw [hemp, measure_empty]
      exact lintegral_eq_zero_of_ae_eq_zero hzero_ae
    rw [hzero, add_zero]
    have hae_E₀ : ∀ᵐ p ∂((ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map Prod.snd),
        p ∈ (Prod.fst ⁻¹' E₀ : Set (X × Xhat)) := by
      have hpre_eq : Prod.snd ⁻¹' (Prod.fst ⁻¹' E₀ : Set (X × Xhat))ᶜ =
          (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E₀ᶜ := rfl
      have hmeas_E₀c : MeasurableSet ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E₀ᶜ) :=
        (measurable_fst.comp measurable_snd) hEu₀.compl
      rw [ae_iff,
        show {p : X × Xhat | p ∉ Prod.fst ⁻¹' E₀} = (Prod.fst ⁻¹' E₀)ᶜ from rfl,
        Measure.map_apply measurable_snd (measurable_fst hEu₀).compl, hpre_eq,
        Measure.restrict_apply hmeas_E₀c]
      have hemp : (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E₀ᶜ ∩
          (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀} = ∅ := by
        ext ⟨s, x, xhat⟩; simp [E₀]
      rw [hemp, measure_empty]
    exact Measure.restrict_eq_self_of_ae_mem hae_E₀
  have hπ_res_E₀ : (ν.map Prod.snd).restrict (Prod.fst ⁻¹' E₀) =
      (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map Prod.snd := by
    ext A hA
    rw [Measure.restrict_apply hA,
      Measure.map_apply measurable_snd (hA.inter (measurable_fst hEu₀)),
      Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
    rfl
  have hν'_res_E₀ : ν'.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) =
      ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) := by
    have hpre : (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀} =
        (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E₀ := rfl
    rw [hpre]
    dsimp only [ν']
    rw [markovCoupling_restrict_snd_fst μ π' hEu₀, hπ'_res_E₀, ← hπ_res_E₀,
      ← markovCoupling_restrict_snd_fst μ (ν.map Prod.snd) hEu₀,
      markovCoupling_eq_self μ ν hadm_ν.2.2.2.1 hadm_ν.2.2.2.2.1]
  have hν'_cond_l₀ : ν'[|Prod.fst ⁻¹' S_sub l₀] = ν[|Prod.fst ⁻¹' S_sub l₀] := by
    have hperf_ν : ∀ᵐ t ∂ν, t.1 ∈ S_sub l₀ ↔ cls t.2.1 = u₀ :=
      map_eq_of_restrict_ae_iff (A := S_sub l₀) (B := cls ⁻¹' {u₀}) hadm_ν.2.2.2.1 (hperf l₀)
    have hperf_ν' : ∀ᵐ t ∂ν', t.1 ∈ S_sub l₀ ↔ cls t.2.1 = u₀ :=
      map_eq_of_restrict_ae_iff (A := S_sub l₀) (B := cls ⁻¹' {u₀}) hν'_marg (hperf l₀)
    have hres_ν : ν.restrict (Prod.fst ⁻¹' S_sub l₀) =
        ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have h1 : (A ∩ Prod.fst ⁻¹' S_sub l₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[ν]
          (A ∩ (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        filter_upwards [hperf_ν] with t ht
        by_cases hA_t : t ∈ A <;> by_cases h1 : t.1 ∈ S_sub l₀
        · simp [hA_t, h1, ht.mp h1]
        · have h2 : cls t.2.1 ≠ u₀ := fun h ↦ h1 (ht.mpr h)
          simp [hA_t, h1, h2]
        · simp [hA_t]
        · simp [hA_t]
      rw [← lintegral_indicator_one (hA.inter (measurable_fst hEl₀)),
        ← lintegral_indicator_one (hA.inter hEu₀_T)]
      exact lintegral_congr_ae h1
    have hres_ν' : ν'.restrict (Prod.fst ⁻¹' S_sub l₀) =
        ν'.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have h1 : (A ∩ Prod.fst ⁻¹' S_sub l₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[ν']
          (A ∩ (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        filter_upwards [hperf_ν'] with t ht
        by_cases hA_t : t ∈ A <;> by_cases h1 : t.1 ∈ S_sub l₀
        · simp [hA_t, h1, ht.mp h1]
        · have h2 : cls t.2.1 ≠ u₀ := fun h ↦ h1 (ht.mpr h)
          simp [hA_t, h1, h2]
        · simp [hA_t]
        · simp [hA_t]
      rw [← lintegral_indicator_one (hA.inter (measurable_fst hEl₀)),
        ← lintegral_indicator_one (hA.inter hEu₀_T)]
      exact lintegral_congr_ae h1
    have hmass_eq : ν' (Prod.fst ⁻¹' S_sub l₀) = ν (Prod.fst ⁻¹' S_sub l₀) := by
      have h1 := Measure.map_apply measurable_fst_snd_fst'' (measurable_fst hEl₀) (μ := ν')
      have h2 := Measure.map_apply measurable_fst_snd_fst'' (measurable_fst hEl₀) (μ := ν)
      change (ν'.map (fun t : S × X × Xhat ↦ (t.1, t.2.1))) (Prod.fst ⁻¹' S_sub l₀) =
        ν' (Prod.fst ⁻¹' S_sub l₀) at h1
      change (ν.map (fun t : S × X × Xhat ↦ (t.1, t.2.1))) (Prod.fst ⁻¹' S_sub l₀) =
        ν (Prod.fst ⁻¹' S_sub l₀) at h2
      rw [← h1, ← h2, hν'_marg, hadm_ν.2.2.2.1]
    change (ν' (Prod.fst ⁻¹' S_sub l₀))⁻¹ • ν'.restrict (Prod.fst ⁻¹' S_sub l₀) =
      (ν (Prod.fst ⁻¹' S_sub l₀))⁻¹ • ν.restrict (Prod.fst ⁻¹' S_sub l₀)
    rw [hmass_eq, hres_ν', hres_ν, hν'_res_E₀]
  have hadm_ν' : IsAdmissibleRV μ d S_sub D
      (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) ν' := by
    refine ⟨measurable_fst, measurable_fst.comp measurable_snd,
      measurable_snd.comp measurable_snd, hν'_marg, hν'_CI, fun l hl ↦ ?_⟩
    rw [hl₀_eq, Finset.mem_singleton] at hl
    subst hl
    rw [hν'_cond_l₀]
    exact hadm_ν.2.2.2.2.2 l hl₀
  have hπ'_indep : ((cls ∘ Prod.fst) : X × Xhat → U) ⟂ᵢ[π'] Prod.snd := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (hcls.comp measurable_fst).aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    have hsnd_π' : π'.snd = q₀ := by
      dsimp only [π']
      have hsnd_add :
          (Measure.map Prod.snd (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})) +
          (μ.snd.restrict E₀ᶜ).prod q₀).snd =
          (Measure.map Prod.snd (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}))).snd +
            ((μ.snd.restrict E₀ᶜ).prod q₀).snd :=
        Measure.map_add _ _ measurable_snd
      have hsnd_prod_res : ((μ.snd.restrict E₀ᶜ).prod q₀).snd = μ.snd E₀ᶜ • q₀ := by
        ext B hB
        rw [Measure.snd, Measure.map_apply measurable_snd hB,
          Measure.prod_apply (measurable_snd hB), smul_apply, smul_eq_mul]
        simp_rw [show ∀ x : X, Prod.mk x ⁻¹' (Prod.snd ⁻¹' B) = B from fun _ ↦ rfl]
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
      rw [hsnd_add, hsnd_prod_res]
      have hres_snd : (Measure.map Prod.snd
          (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}))).snd =
          ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) • q₀ := by
        dsimp only [q₀, π₀, ν₀, Measure.snd]
        rw [restrict_eq_smul_cond'' hν_u₀_ne (measure_ne_top ν _),
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_smul _ measurable_snd.aemeasurable]
      have hcompl_mass : μ.snd E₀ᶜ = 1 - ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}) := by
        rw [hν_u₀, Measure.snd, Measure.map_apply measurable_snd hEu₀.compl]
        have hcomp : Prod.snd ⁻¹' E₀ᶜ = ((cls ∘ Prod.snd) ⁻¹' {u₀} : Set (S × X))ᶜ := rfl
        rw [hcomp, prob_compl_eq_one_sub hEu₀_SX]
      rw [hres_snd, hcompl_mass, ← add_smul,
        add_tsub_cancel_of_le (prob_le_one (μ := ν)), one_smul]
    have hmap_pair : π'.map (fun p : X × Xhat ↦ (cls p.1, p.2)) =
        (π'.map (cls ∘ Prod.fst)).prod q₀ := by
      ext A hA
      have hm : Measurable (fun p : X × Xhat ↦ (cls p.1, p.2)) :=
        (hcls.comp measurable_fst).prodMk measurable_snd
      rw [Measure.map_apply hm hA, Measure.prod_apply hA]
      dsimp only [π']
      have hmeas_pre : MeasurableSet ((fun p : X × Xhat ↦ (cls p.1, p.2)) ⁻¹' A) :=
        ((hcls.comp measurable_fst).prodMk measurable_snd) hA
      rw [add_apply, Measure.map_apply measurable_snd hmeas_pre,
        Measure.prod_apply hmeas_pre]
      have hterm1 : (ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}))
          (Prod.snd ⁻¹' ((fun p : X × Xhat ↦ (cls p.1, p.2)) ⁻¹' A)) =
          μ ((cls ∘ Prod.snd) ⁻¹' {u₀}) * q₀ (Prod.mk u₀ ⁻¹' A) := by
        have hpre1 : Prod.snd ⁻¹' ((fun p : X × Xhat ↦ (cls p.1, p.2)) ⁻¹' A) ∩
            (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀} =
            (fun t : S × X × Xhat ↦ t.2.2) ⁻¹' (Prod.mk u₀ ⁻¹' A) ∩
            (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀} := by
          ext ⟨s, x, xhat⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by simpa [h2] using h1, h2⟩
        rw [Measure.restrict_apply (measurable_snd hmeas_pre), hpre1, ← hν_u₀]
        dsimp only [q₀, π₀, ν₀, Measure.snd]
        rw [Measure.map_map measurable_snd measurable_snd,
          Measure.map_apply (measurable_snd.comp measurable_snd) (measurable_prodMk_left hA),
          cond_apply hEu₀_T, Set.inter_comm]
        have hmul := ENNReal.mul_inv_cancel hν_u₀_ne (measure_ne_top ν _)
        rw [← mul_assoc, hmul, one_mul]
        rfl
      have hterm2 : (∫⁻ x, q₀ (Prod.mk x ⁻¹' ((fun p : X × Xhat ↦ (cls p.1, p.2)) ⁻¹' A))
          ∂(μ.snd.restrict E₀ᶜ)) =
          ∫⁻ x, q₀ (Prod.mk (cls x) ⁻¹' A) ∂(μ.snd.restrict E₀ᶜ) := rfl
      rw [hterm1, hterm2]
      have hmap_lhs : (π'.map (cls ∘ Prod.fst)) {u₀} = μ ((cls ∘ Prod.snd) ⁻¹' {u₀}) := by
        rw [Measure.map_apply (hcls.comp measurable_fst) (measurableSet_singleton u₀)]
        change π' (Prod.fst ⁻¹' E₀) = _
        have h1 : π' (Prod.fst ⁻¹' E₀) = (π'.restrict (Prod.fst ⁻¹' E₀)) Set.univ := by
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        rw [h1, hπ'_res_E₀, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hν_u₀]
      have hrhs_split : (∫⁻ u, q₀ (Prod.mk u ⁻¹' A) ∂(π'.map (cls ∘ Prod.fst))) =
          (π'.map (cls ∘ Prod.fst)) {u₀} * q₀ (Prod.mk u₀ ⁻¹' A) +
            ∑ u ∈ Finset.univ.erase u₀, (π'.map (cls ∘ Prod.fst)) {u} * q₀ (Prod.mk u ⁻¹' A) := by
        rw [lintegral_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
        congr 1
        · rw [mul_comm]
        · refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
      have hterm2_split : (∫⁻ x, q₀ (Prod.mk (cls x) ⁻¹' A) ∂(μ.snd.restrict E₀ᶜ)) =
          ∑ u ∈ Finset.univ.erase u₀, (π'.map (cls ∘ Prod.fst)) {u} * q₀ (Prod.mk u ⁻¹' A) := by
        have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦ cls ⁻¹' {u}) := by
          intro u₁ u₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro x hx₁ hx₂
          exact hne (hx₁.symm.trans hx₂)
        have hpart : E₀ᶜ = ⋃ u ∈ (Finset.univ.erase u₀ : Finset U), cls ⁻¹' {u} := by
          ext x
          simp only [E₀, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_iUnion,
            exists_prop, exists_eq_right']
        have hdisj_fin : ((Finset.univ.erase u₀ : Finset U) : Set U).PairwiseDisjoint
            fun u ↦ cls ⁻¹' {u} := fun u₁ _ u₂ _ hne ↦ hdisj hne
        rw [hpart, lintegral_biUnion_finset hdisj_fin (fun u _ ↦ hcls (measurableSet_singleton u))
            (fun x ↦ q₀ (Prod.mk (cls x) ⁻¹' A))]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [setLIntegral_congr_fun (hcls (measurableSet_singleton u)) (fun x hx ↦ by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
            rw [hx]),
          setLIntegral_const]
        have hmass_u : μ.snd (cls ⁻¹' {u}) = (π'.map (cls ∘ Prod.fst)) {u} := by
          rw [Measure.map_apply (hcls.comp measurable_fst) (measurableSet_singleton u)]
          have hpre_u : ((cls ∘ Prod.fst : X × Xhat → U) ⁻¹' {u}) =
              Prod.fst ⁻¹' (cls ⁻¹' {u}) := rfl
          rw [hpre_u, ← Measure.fst_apply (hcls (measurableSet_singleton u)), hπ'_fst]
        rw [hmass_u, mul_comm]
      rw [hrhs_split, hmap_lhs, hterm2_split]
    change π'.map (fun p : X × Xhat ↦ (cls p.1, p.2)) =
      (π'.map (cls ∘ Prod.fst)).prod π'.snd
    rw [hmap_pair, hsnd_π']
  have hmi_eq_cond : bitMutualInfo π' =
      bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
        (fun t ↦ cls t.2.1) ν' := by
    have h_ind_ν' : (fun t : S × X × Xhat ↦ cls t.2.1) ⟂ᵢ[ν'] (fun t ↦ t.2.2) := by
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (hcls.comp (measurable_fst.comp measurable_snd)).aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable).mpr ?_
      dsimp only [Function.comp_def]
      have hm_pair : Measurable (fun p : X × Xhat ↦ (cls p.1, p.2)) :=
        (hcls.comp measurable_fst).prodMk measurable_snd
      have h1 : (fun ω : S × X × Xhat ↦ (cls ω.2.1, ω.2.2)) =
          (fun p : X × Xhat ↦ (cls p.1, p.2)) ∘ Prod.snd := rfl
      have h2 : (fun ω : S × X × Xhat ↦ cls ω.2.1) = (cls ∘ Prod.fst) ∘ Prod.snd := rfl
      have h3 : (fun ω : S × X × Xhat ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [h1, h2, h3,
        ← Measure.map_map hm_pair measurable_snd,
        ← Measure.map_map (hcls.comp measurable_fst) measurable_snd,
        ← Measure.map_map measurable_snd measurable_snd, hν'_snd]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hcls.comp measurable_fst).aemeasurable
        measurable_snd.aemeasurable).mp hπ'_indep
    have hchain := bitMutualInfoRV_eq_bitCondMutualInfoRV_of_indepFun
      (P := ν') (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hcls
      h_ind_ν'
    change bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν' =
      bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
        (fun t ↦ cls t.2.1) ν' at hchain
    rw [← hchain, bitMutualInfoRV_def,
      show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν'_snd]
  have hcond_le :
      bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) (fun t ↦ cls t.2.1) ν' ≤
        bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
          (fun t ↦ cls t.2.1) ν := by
    rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hν'_u : ν' ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
        μ ((cls ∘ Prod.snd) ⁻¹' {u}) := by
      rw [← hν'_marg,
        Measure.map_apply measurable_fst_snd_fst''
          ((hcls.comp measurable_snd) (measurableSet_singleton u))]
      rfl
    have hν_u : ν ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) =
        μ ((cls ∘ Prod.snd) ⁻¹' {u}) := by
      rw [← hadm_ν.2.2.2.1,
        Measure.map_apply measurable_fst_snd_fst''
          ((hcls.comp measurable_snd) (measurableSet_singleton u))]
      rfl
    rw [hν'_u, hν_u]
    by_cases hu : u = u₀
    · subst hu
      have hcond_eq : ν'[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}] =
          ν[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀}] := by
        change (ν' ((fun t ↦ cls t.2.1) ⁻¹' {u₀}))⁻¹ •
            ν'.restrict ((fun t ↦ cls t.2.1) ⁻¹' {u₀}) =
          (ν ((fun t ↦ cls t.2.1) ⁻¹' {u₀}))⁻¹ •
            ν.restrict ((fun t ↦ cls t.2.1) ⁻¹' {u₀})
        rw [hν'_u, hν_u, hν'_res_E₀]
      rw [hcond_eq]
    · rcases eq_or_ne (μ ((cls ∘ Prod.snd) ⁻¹' {u})) 0 with h0 | hne_u
      · rw [h0, zero_mul, zero_mul]
      · have hν'_u_ne : ν' ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) ≠ 0 := by
          rwa [hν'_u]
        have : IsProbabilityMeasure (ν'[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]) :=
          cond_isProbabilityMeasure hν'_u_ne
        have hmi0 : bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
            (ν'[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]) = 0 := by
          have hpair_prod :
              (ν'[|(fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}]).map
                  (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) =
                ((μ.snd[|cls ⁻¹' {u}])).prod q₀ := by
            have hEu_T : MeasurableSet ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u}) :=
              (hcls.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton u)
            have hEu : MeasurableSet (cls ⁻¹' {u}) := hcls (measurableSet_singleton u)
            ext A hA
            rw [Measure.map_apply measurable_snd hA, cond_apply hEu_T, Set.inter_comm]
            change (ν' ((fun t ↦ cls t.2.1) ⁻¹' {u}))⁻¹ *
                ν' (Prod.snd ⁻¹' A ∩ (fun t ↦ cls t.2.1) ⁻¹' {u}) = _
            have hinter_snd : Prod.snd ⁻¹' A ∩ (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u} =
                Prod.snd ⁻¹' (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})) := rfl
            rw [hinter_snd, ← Measure.map_apply measurable_snd (hA.inter (measurable_fst hEu)),
              hν'_snd]
            dsimp only [π']
            rw [add_apply]
            have hleft0 : ((ν.restrict ((fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀})).map
                Prod.snd) (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})) = 0 := by
              rw [Measure.map_apply measurable_snd (hA.inter (measurable_fst hEu)),
                Measure.restrict_apply (measurable_snd (hA.inter (measurable_fst hEu)))]
              have hemp : Prod.snd ⁻¹' (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})) ∩
                  (fun t : S × X × Xhat ↦ cls t.2.1) ⁻¹' {u₀} = ∅ := by
                ext ⟨s, x, xhat⟩
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.mem_empty_iff_false, iff_false, not_and]
                intro h1 h2
                exact hu (h1.2.symm.trans h2)
              rw [hemp, measure_empty]
            rw [hleft0, zero_add]
            have hsub_compl : cls ⁻¹' {u} ⊆ E₀ᶜ := fun x hx hmem ↦ hu (hx.symm.trans hmem)
            have hprod_eq : ((μ.snd.restrict E₀ᶜ).prod q₀) (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})) =
                ((μ.snd.restrict (cls ⁻¹' {u})).prod q₀) A := by
              rw [Measure.prod_apply (hA.inter (measurable_fst hEu)), Measure.prod_apply hA,
                ← lintegral_indicator hEu₀.compl
                  (fun x ↦ q₀ (Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})))),
                ← lintegral_indicator hEu (fun x ↦ q₀ (Prod.mk x ⁻¹' A))]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ cls ⁻¹' {u}
              · have hx_compl : x ∈ E₀ᶜ := hsub_compl hx
                rw [Set.indicator_of_mem hx_compl, Set.indicator_of_mem hx]
                congr 1; ext xhat; simp [hx]
              · rw [Set.indicator_of_notMem hx]
                by_cases hx_c : x ∈ E₀ᶜ
                · rw [Set.indicator_of_mem hx_c]
                  have hemp : Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' (cls ⁻¹' {u})) = ∅ := by
                    ext _; simp [hx]
                  rw [hemp, measure_empty]
                · rw [Set.indicator_of_notMem hx_c]
            have hmass_u_eq : μ.snd (cls ⁻¹' {u}) =
                μ ((cls ∘ Prod.snd) ⁻¹' {u}) := by
              rw [Measure.snd, Measure.map_apply measurable_snd hEu]
              rfl
            have hcond_prod : (μ.snd[|cls ⁻¹' {u}]).prod q₀ =
                (μ.snd (cls ⁻¹' {u}))⁻¹ • ((μ.snd.restrict (cls ⁻¹' {u})).prod q₀) := by
              change ((μ.snd (cls ⁻¹' {u}))⁻¹ • μ.snd.restrict (cls ⁻¹' {u})).prod q₀ = _
              rw [Measure.prod_smul_left]
            rw [hprod_eq, hν'_u, hcond_prod, smul_apply, smul_eq_mul, hmass_u_eq]
          have : IsProbabilityMeasure (μ.snd[|cls ⁻¹' {u}]) := by
            refine cond_isProbabilityMeasure ?_
            rw [Measure.snd, Measure.map_apply measurable_snd (hcls (measurableSet_singleton u))]
            exact hne_u
          rw [bitMutualInfoRV_def, hpair_prod, bitMutualInfo_prod]
        rw [hmi0, mul_zero]
        exact bot_le
  refine (optRD_le_of_isAdmissibleRV hadm_ν').trans ?_
  calc bitMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2) ν'
      = bitMutualInfo π' := by
        rw [bitMutualInfoRV_def,
          show (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hν'_snd]
    _ = bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
          (fun t ↦ cls t.2.1) ν' := hmi_eq_cond
    _ ≤ bitCondMutualInfoRV (fun t : S × X × Xhat ↦ t.2.1) (fun t ↦ t.2.2)
          (fun t ↦ cls t.2.1) ν := hcond_le

/-- **Theorem 5 (part 2, $\mathcal{U} = \Lambda$)**: on general
measurable spaces `X`, `Xhat`, when $c : \mathcal{X} \to \Lambda$ satisfies
$S \in \mathcal{S}_\lambda \iff c(X) = \lambda$ almost surely under `μ` and
$|\bar{\Lambda}| = 1$, $R^{\mathrm{G}}(D) = R^*(D)$. -/
theorem labelRD_eq_optRD_of_perfect_classification_unique [Finite S] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → Λ} (hcls : Measurable cls)
    (hperf : ∀ l : Λ, ∀ᵐ p ∂μ, p.1 ∈ S_sub l ↔ cls p.2 = l)
    (hcard : (activeCriteria μ S_sub).card = 1) (D : Λ → ℝ) :
    labelRD μ d S_sub cls D = optRD μ d S_sub D :=
  labelRD_eq_optRD_of_perfect_classification_unique_inj μ d S_sub hcls id hperf hcard D

/-- Updated distortion threshold vector $D_\delta$ in Corollary 6: $D_\delta(\mu) = \delta$ and
$D_\delta(\lambda) = D(\lambda)$ for $\lambda \ne \mu$. -/
def updateLevel (D : Λ → ℝ) (μ : Λ) (δ : ℝ) (l : Λ) : ℝ := by
  classical
  exact if l = μ then δ else D l

/-- Evaluation of `updateLevel` at $\mu$. -/
@[simp]
lemma updateLevel_self (D : Λ → ℝ) (μ : Λ) (δ : ℝ) :
    updateLevel D μ δ μ = δ := by
  classical
  simp [updateLevel]

/-- Evaluation of `updateLevel` at $\lambda \ne \mu$. -/
@[simp]
lemma updateLevel_of_ne (D : Λ → ℝ) (μ : Λ) (δ : ℝ) {l : Λ} (hl : l ≠ μ) :
    updateLevel D μ δ l = D l := by
  classical
  simp [updateLevel, hl]

/-- **Corollary 6**: on general measurable spaces `X`,
`Xhat`, if there exists a family of admissible reproduction random variables
$\{\hat{X}_\delta\}_{\delta \in (0, D(\mu))}$ with $I(X; \hat{X}_\delta) - R^*(D_\delta) \to 0$
and $H(c(X) \mid \hat{X}_\delta) \to 0$ as $\delta \to 0^+$, then
$R^{\mathrm{C}}(D_\delta) - R^*(D_\delta) \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_ctcRD_sub_optRD_zero [Finite S] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ_SX : Measure (S × X))
    (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S)
    {cls : X → U} (hcls : Measurable cls) (D : Λ → ℝ) (μ : Λ)
    {Ω : ℝ → Type*} [∀ δ, MeasurableSpace (Ω δ)]
    (P : ∀ δ, Measure (Ω δ)) [∀ δ, IsProbabilityMeasure (P δ)]
    (S_rv : ∀ δ, Ω δ → S) (X_rv : ∀ δ, Ω δ → X) (Xhat_rv : ∀ δ, Ω δ → Xhat)
    (hadm : ∀ δ ∈ Set.Ioo 0 (D μ),
      IsAdmissibleRV μ_SX d S_sub (updateLevel D μ δ) (S_rv δ) (X_rv δ) (Xhat_rv δ) (P δ))
    (htend_mi : Tendsto (fun δ ↦
      bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) -
        optRD μ_SX d S_sub (updateLevel D μ δ)) (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0))
    (htend_ent : Tendsto (fun δ ↦
      bitCondEntropyRV (cls ∘ X_rv δ) (Xhat_rv δ) (P δ))
        (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0)) :
    Tendsto (fun δ ↦
      ctcRD μ_SX d S_sub cls (updateLevel D μ δ) -
        optRD μ_SX d S_sub (updateLevel D μ δ))
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
  have hupper : ∀ᶠ δ in 𝓝[Set.Ioo 0 (D μ)] 0,
      ctcRD μ_SX d S_sub cls (updateLevel D μ δ) - optRD μ_SX d S_sub (updateLevel D μ δ) ≤
        (bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) - optRD μ_SX d S_sub (updateLevel D μ δ)) +
          bitCondEntropyRV (cls ∘ X_rv δ) (Xhat_rv δ) (P δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have had := hadm δ hδ
    have hopt_le_mi : optRD μ_SX d S_sub (updateLevel D μ δ) ≤
        bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) :=
      optRD_le_of_isAdmissibleRV had
    have hctc_le : ctcRD μ_SX d S_sub cls (updateLevel D μ δ) ≤
        bitMutualInfoRV (X_rv δ) (fun ω ↦ (Xhat_rv δ ω, cls (X_rv δ ω))) (P δ) :=
      ctcRD_le_of_isAdmissibleRV hcls had
    rw [bitMutualInfoRV_pair_cls_eq_add_condEntropy had.2.1 had.2.2.1 hcls] at hctc_le
    calc ctcRD μ_SX d S_sub cls (updateLevel D μ δ) - optRD μ_SX d S_sub (updateLevel D μ δ)
        ≤ (bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) +
            bitCondEntropyRV (cls ∘ X_rv δ) (Xhat_rv δ) (P δ)) -
            optRD μ_SX d S_sub (updateLevel D μ δ) := tsub_le_tsub_right hctc_le _
      _ ≤ (bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) -
            optRD μ_SX d S_sub (updateLevel D μ δ)) +
            bitCondEntropyRV (cls ∘ X_rv δ) (Xhat_rv δ) (P δ) := by
          rw [tsub_le_iff_left, ← add_assoc,
            add_comm (optRD μ_SX d S_sub (updateLevel D μ δ)),
            tsub_add_cancel_of_le hopt_le_mi]
  have hsum : Tendsto (fun δ ↦
        (bitMutualInfoRV (X_rv δ) (Xhat_rv δ) (P δ) - optRD μ_SX d S_sub (updateLevel D μ δ)) +
          bitCondEntropyRV (cls ∘ X_rv δ) (Xhat_rv δ) (P δ))
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
    simpa only [add_zero] using htend_mi.add htend_ent
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) hupper

end PerfectClassificationAndLimit

end Papers.arxiv_2405_11818

end
