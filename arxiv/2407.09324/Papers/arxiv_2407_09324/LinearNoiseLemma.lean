module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.UniformOn
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Linear Noise Lemma and Mutual Information Equivalence Helpers

This module formalizes mutual-information and conditional-mutual-information equivalence helpers,
the upper-triangular linear bijection and Markov-chain independence of consecutive differences,
the linear noise mutual-information identity (`lm.linear` and `app.lemma`), and a finite
non-vacuity witness on `Fin 2` and `ZMod 3`.

## Main declarations

* `Papers.arxiv_2407_09324.mutualInfoRV_comp_right_eq`,
  `Papers.arxiv_2407_09324.mutualInfoRV_eq_of_ae_factors`,
  `Papers.arxiv_2407_09324.mutualInfoRV_prod_eq_left_of_indepFun`: invariance of mutual
  information under mutually computable transformations and independent exogenous coordinates.
* `Papers.arxiv_2407_09324.condMutualInfoRV_comp_cond_eq_of_left_inv`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_eq_of_cond_factors`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_cond_prod_comp`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_drop_det_right`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_drop_det_left`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_eq_zero_of_cond_left`: invariance of conditional
  mutual information under conditioning-variable bijections and deterministic drops.
* `Papers.arxiv_2407_09324.upperTriSumEquiv`,
  `Papers.arxiv_2407_09324.linearNoiseRow`,
  `Papers.arxiv_2407_09324.linearNoisePrefix`,
  `Papers.arxiv_2407_09324.indepFun_diff_pair_linearNoisePrefix`,
  `Papers.arxiv_2407_09324.condMutualInfoRV_linearNoiseRow_succ_eq_zero`: upper-triangular
  measurable equivalence and Markov-chain independence of consecutive differences.
* `Papers.arxiv_2407_09324.lm_linear_fin`,
  `Papers.arxiv_2407_09324.lm_linear`,
  `Papers.arxiv_2407_09324.lm_linear_of_iIndepFun`,
  `Papers.arxiv_2407_09324.lm_linear_common`,
  `Papers.arxiv_2407_09324.lm_linear_common_of_iIndepFun`: the linear noise mutual-information
  identity.
* `Papers.arxiv_2407_09324.exists_lm_linear_nonvacuous`: finite non-vacuity witness on
  `Fin 2` and `ZMod 3`.

## Source correspondence

* `main.tex`:
  `upperTriSumEquiv`, `linearNoiseRow`, `indepFun_diff_pair_linearNoisePrefix`, `lm_linear_fin`,
  `lm_linear`, `lm_linear_common`, and `lm_linear_common_of_iIndepFun`.
* `main.tex`:
  mutual-information and conditional-mutual-information invariance and drop helpers.

## Formalization Notes

None (the minor typo writing `X_n` for `g(X_n)` in row `n` of the intermediate display in
`app.lemma` is already corrected in the subsequent display and treated uniformly as `g(X_n)`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2407_09324

section MutualInfoHelpers

variable {Ω α α₁ α₂ β β₁ β₂ γ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace α₁] [MeasurableSpace α₂]
  [MeasurableSpace β] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ]

/-- Mutual information is invariant under almost-everywhere equality of random variables. -/
theorem mutualInfoRV_congr_ae {P : Measure Ω}
    {X X' : Ω → α} {Y Y' : Ω → β} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    mutualInfoRV X Y P = mutualInfoRV X' Y' P := by
  rw [mutualInfoRV_def, mutualInfoRV_def]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [hX, hY] with ω hωX hωY
  exact Prod.ext hωX hωY

/-- If two second-slot random variables are almost-everywhere measurable functions of each other,
their mutual informations with `X` coincide. -/
theorem mutualInfoRV_eq_of_ae_factors {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β₁} {Y' : Ω → β₂}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    {g₁ : β₁ → β₂} {g₂ : β₂ → β₁} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h1 : Y' =ᵐ[P] g₁ ∘ Y) (h2 : Y =ᵐ[P] g₂ ∘ Y') :
    mutualInfoRV X Y' P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · rw [mutualInfoRV_congr_ae Filter.EventuallyEq.rfl h1]
    exact mutualInfoRV_comp_le (f := id) (g := g₁) hX hY measurable_id hg₁
  · rw [mutualInfoRV_congr_ae Filter.EventuallyEq.rfl h2]
    exact mutualInfoRV_comp_le (f := id) (g := g₂) hX hY' measurable_id hg₂

/-- Mutual information is invariant under post-composing the right variable with a measurable map
that admits a measurable left inverse. -/
theorem mutualInfoRV_comp_right_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β₁} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {g₁ : β₁ → β₂} {g₂ : β₂ → β₁} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hinv : Function.LeftInverse g₂ g₁) :
    mutualInfoRV X (g₁ ∘ Y) P = mutualInfoRV X Y P :=
  mutualInfoRV_eq_of_ae_factors hX hY (hg₁.comp_aemeasurable hY) hg₁ hg₂
    Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ (hinv (Y ω)).symm)

/-- Mutual information is invariant under post-composing the left variable with a measurable map
that admits a measurable left inverse. -/
theorem mutualInfoRV_comp_left_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α₁} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f₁ : α₁ → α₂} {f₂ : α₂ → α₁} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hinv : Function.LeftInverse f₂ f₁) :
    mutualInfoRV (f₁ ∘ X) Y P = mutualInfoRV X Y P := by
  rw [mutualInfoRV_comm (hf₁.comp_aemeasurable hX) hY, mutualInfoRV_comm hX hY]
  exact mutualInfoRV_comp_right_eq hY hX hf₁ hf₂ hinv

/-- Mutual information is invariant under composing the right variable with a measurable
equivalence. -/
theorem mutualInfoRV_comp_equiv_right {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β₁} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (e : β₁ ≃ᵐ β₂) :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P :=
  mutualInfoRV_comp_right_eq hX hY e.measurable e.symm.measurable e.left_inv

/-- Mutual information is invariant under composing the left variable with a measurable
equivalence. -/
theorem mutualInfoRV_comp_equiv_left {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α₁} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (e : α₁ ≃ᵐ α₂) :
    mutualInfoRV (e ∘ X) Y P = mutualInfoRV X Y P :=
  mutualInfoRV_comp_left_eq hX hY e.measurable e.symm.measurable e.left_inv

private lemma klDiv_map_measurableEquiv_local {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Appending an exogenous random variable `N` that is independent of `(X, Y)` does not change
the mutual information with `X`. -/
theorem mutualInfoRV_prod_eq_left_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {N : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    mutualInfoRV X (fun ω ↦ (Y ω, N ω)) P = mutualInfoRV X Y P := by
  have hind' : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[P] N := hind.symm
  have hindYN : Y ⟂ᵢ[P] N := by
    simpa [Function.comp_def] using hind'.comp measurable_snd measurable_id
  have hjoint : P.map (fun ω ↦ ((X ω, Y ω), N ω)) =
      (P.map (fun ω ↦ (X ω, Y ω))).prod (P.map N) :=
    hind'.map_prod_eq_prod_map_map (hX.prodMk hY) hN
  have hYN : P.map (fun ω ↦ (Y ω, N ω)) = (P.map Y).prod (P.map N) :=
    hindYN.map_prod_eq_prod_map_map hY hN
  have hmap1 : P.map (fun ω ↦ (X ω, (Y ω, N ω))) =
      (P.map (fun ω ↦ ((X ω, Y ω), N ω))).map MeasurableEquiv.prodAssoc := by
    rw [AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hX.prodMk hY).prodMk hN)]
    rfl
  have hmap2 : (P.map X).prod (P.map (fun ω ↦ (Y ω, N ω))) =
      (((P.map X).prod (P.map Y)).prod (P.map N)).map MeasurableEquiv.prodAssoc := by
    rw [hYN, Measure.prodAssoc_prod]
  rw [mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hX (hY.prodMk hN), Measure.snd_map_prodMk₀ hX (hY.prodMk hN),
    hmap1, hjoint, hmap2, klDiv_map_measurableEquiv_local _ _ MeasurableEquiv.prodAssoc,
    Measure.klDiv_prod_left, measure_univ, one_mul,
    ← Measure.fst_map_prodMk₀ hX hY, ← Measure.snd_map_prodMk₀ hX hY,
    ← mutualInfo_def, ← mutualInfoRV_def]

/-- Prepending an exogenous random variable `N` that is independent of `(X, Y)` does not change
the mutual information with `X`. -/
theorem mutualInfoRV_prod_eq_right_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {N : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    mutualInfoRV X (fun ω ↦ (N ω, Y ω)) P = mutualInfoRV X Y P := by
  have hswap : (fun ω ↦ (N ω, Y ω)) = Prod.swap ∘ (fun ω ↦ (Y ω, N ω)) := rfl
  rw [hswap, mutualInfoRV_comp_right_eq hX (hY.prodMk hN) measurable_swap measurable_swap
    Prod.swap_leftInverse]
  exact mutualInfoRV_prod_eq_left_of_indepFun hX hY hN hind

/-- In `ℝ≥0∞`, subtracting `I_P(X; Z)` from `I_P(X; (Y, Z))` yields `I_P(X; Y | Z)` when
`I_P(X; Z)` is finite. -/
theorem mutualInfoRV_sub_eq_condMutualInfoRV
    {α' β' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α'} {Y : Ω → β'} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hfin : mutualInfoRV X Z P ≠ ∞) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P - mutualInfoRV X Z P =
      condMutualInfoRV X Y Z P := by
  rw [mutualInfoRV_prod_right_eq_add hX hY hZ, ENNReal.add_sub_cancel_left hfin]

/-- Real-valued mutual-information difference identity: when `I_P(X; (Y, Z))` is finite,
`(I_P(X; (Y, Z))).toReal - (I_P(X; Z)).toReal = (I_P(X; Y | Z)).toReal`. -/
theorem toReal_mutualInfoRV_sub_eq_condMutualInfoRV
    {α' β' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α'} {Y : Ω → β'} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hfin : mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P ≠ ∞) :
    (mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P).toReal - (mutualInfoRV X Z P).toReal =
      (condMutualInfoRV X Y Z P).toReal := by
  have hadd := mutualInfoRV_prod_right_eq_add hX hY hZ
  have hne : mutualInfoRV X Z P + condMutualInfoRV X Y Z P ≠ ∞ := hadd ▸ hfin
  rw [hadd, ENNReal.toReal_add (ENNReal.add_ne_top.1 hne).1 (ENNReal.add_ne_top.1 hne).2,
    add_sub_cancel_left]

/-- If `A` and `B` are independent and `(A, B)` is independent of `C`, then `B` is independent of
`(A, C)`. -/
theorem indepFun_snd_prod_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hAB : A ⟂ᵢ[P] B) (hABC : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    B ⟂ᵢ[P] fun ω ↦ (A ω, C ω) := by
  have hAC : A ⟂ᵢ[P] C := by
    simpa [Function.comp_def] using hABC.comp measurable_fst measurable_id
  let e : (α × β) × γ ≃ᵐ β × (α × γ) :=
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl γ)).trans MeasurableEquiv.prodAssoc
  have h1 : P.map (fun ω ↦ (B ω, (A ω, C ω))) =
      (P.map (fun ω ↦ ((A ω, B ω), C ω))).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      ((hA.prodMk hB).prodMk hC)]
    rfl
  refine (indepFun_iff_map_prod_eq_prod_map_map hB (hA.prodMk hC)).2 ?_
  rw [h1, hABC.map_prod_eq_prod_map_map (hA.prodMk hB) hC, hAB.map_prod_eq_prod_map_map hA hB,
    hAC.map_prod_eq_prod_map_map hA hC]
  have he : (⇑e : (α × β) × γ → β × α × γ) =
      ⇑MeasurableEquiv.prodAssoc ∘ Prod.map (⇑MeasurableEquiv.prodComm) id := rfl
  have hswap : (⇑(MeasurableEquiv.prodComm : α × β ≃ᵐ β × α)) = Prod.swap := rfl
  rw [he, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (MeasurableEquiv.prodComm.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ MeasurableEquiv.prodComm.measurable measurable_id,
    hswap, Measure.measurePreserving_swap.map_eq, Measure.map_id, Measure.prodAssoc_prod]

/-- Mutual independence of `Sum.elim X R` on a common measurable codomain `G` implies mutual
independence of the pairs `ω ↦ (X j ω, R j ω)` and pairwise independence `X j ⟂ᵢ[P] R j`. -/
theorem iIndepFun_pair_of_sumElim {I G : Type*} [MeasurableSpace G]
    {P : Measure Ω} {X R : I → Ω → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j))
    (hind : iIndepFun (Sum.elim X R) P) :
    iIndepFun (fun j ω ↦ (X j ω, R j ω)) P ∧ ∀ j : I, X j ⟂ᵢ[P] R j := by
  have hind_XR : ∀ j : I, X j ⟂ᵢ[P] R j := fun j ↦ by
    simpa [Sum.elim] using hind.indepFun (i := Sum.inl j) (j := Sum.inr j) (by simp)
  refine ⟨?_, hind_XR⟩
  let m : I → MeasurableSpace Ω := fun j ↦
    (inferInstance : MeasurableSpace (G × G)).comap fun ω ↦ (X j ω, R j ω)
  let π : I → Set (Set Ω) := fun j ↦
    {U : Set Ω | ∃ A B : Set G,
      MeasurableSet A ∧ MeasurableSet B ∧ U = X j ⁻¹' A ∩ R j ⁻¹' B}
  have hpi : ∀ j, IsPiSystem (π j) := by
    intro j U₁ hU₁ U₂ hU₂ _
    rcases hU₁ with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
    rcases hU₂ with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext ω; simp; tauto⟩
  have hgen : ∀ j, m j = MeasurableSpace.generateFrom (π j) := by
    intro j
    refine le_antisymm ?_ ?_
    · rw [show m j = MeasurableSpace.comap (X j) inferInstance ⊔
          MeasurableSpace.comap (R j) inferInstance from
        MeasurableSpace.comap_prodMk (X j) (R j)]
      refine sup_le ?_ ?_
      · rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ω; simp⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ω; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, hA, hB, rfl⟩
      exact ⟨A ×ˢ B, hA.prod hB, by ext ω; simp⟩
  have hsets : iIndepSets π P := by
    classical
    rw [iIndepSets_iff]
    intro S f hf
    choose A B hA hB hf_eq using fun j (hj : j ∈ S) ↦ hf j hj
    let S' : Finset (I ⊕ I) := S.image Sum.inl ∪ S.image Sum.inr
    let sets' : I ⊕ I → Set G :=
      Sum.rec (fun j ↦ if hj : j ∈ S then A j hj else Set.univ)
        (fun j ↦ if hj : j ∈ S then B j hj else Set.univ)
    have hsets' : ∀ s ∈ S', MeasurableSet (sets' s) := by
      intro s hs
      rcases s with j | j <;> have hj : j ∈ S := by simpa [S'] using hs
      · simpa [sets', hj] using hA j hj
      · simpa [sets', hj] using hB j hj
    have hinter_eq : (⋂ j ∈ S, f j) = ⋂ s ∈ S', Sum.elim X R s ⁻¹' sets' s := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h s hs ↦ ?_, fun h j hj ↦ ?_⟩
      · rcases s with j | j <;> have hj : j ∈ S := by simpa [S'] using hs
        · have := h j hj; rw [hf_eq j hj] at this
          simpa [sets', hj] using this.1
        · have := h j hj; rw [hf_eq j hj] at this
          simpa [sets', hj] using this.2
      · rw [hf_eq j hj]
        have hl := h (Sum.inl j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
        have hr := h (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
        simp only [sets', hj, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] at hl hr
        exact ⟨hl, hr⟩
    rw [hinter_eq, hind.measure_inter_preimage_eq_mul S' hsets']
    have hdisj : Disjoint (S.image Sum.inl) (S.image Sum.inr) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨b, _, hb⟩
      cases hb
    rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun a _ b _ h ↦ Sum.inr.inj h), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [sets', hj, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
    rw [← (hind_XR j).measure_inter_preimage_eq_mul _ _ (hA j hj) (hB j hj), ← hf_eq j hj]
  exact hsets.iIndep (fun j ↦ ((hX j).prodMk (hR j)).comap_le) π hpi hgen

end MutualInfoHelpers

section CondMutualInfoHelpers

variable {Ω α α' β β' γ γ' δ : Type*}
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  [MeasurableSpace γ] [MeasurableSpace γ'] [MeasurableSpace δ]

omit [Nonempty α] [Nonempty β] in
private lemma measurable_mutualInfo_kernel_local {κ : Kernel γ (α × β)} [IsFiniteKernel κ] :
    Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) =
      fun z ↦ klDiv (κ z) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) z) := by
    ext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [heq]
  exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))

/-- Conditional mutual information is invariant under almost-everywhere equality of the three
random variables. -/
theorem condMutualInfoRV_congr_ae {P : Measure Ω} [IsFiniteMeasure P]
    {X X' : Ω → α} {Y Y' : Ω → β} {Z Z' : Ω → γ}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (hZ : Z =ᵐ[P] Z') :
    condMutualInfoRV X Y Z P = condMutualInfoRV X' Y' Z' P := by
  have hmap : P.map (fun ω ↦ (Z ω, (X ω, Y ω))) = P.map (fun ω ↦ (Z' ω, (X' ω, Y' ω))) := by
    refine Measure.map_congr ?_
    filter_upwards [hZ, hX, hY] with ω hωZ hωX hωY
    exact Prod.ext hωZ (Prod.ext hωX hωY)
  simp only [condMutualInfoRV_def, hmap]

/-- Conditioning on `φ ∘ Z` gives the same conditional mutual information as conditioning on `Z`
whenever `φ` admits a measurable left inverse `ψ` almost surely on the range of `Z`, with no
finiteness hypothesis required. -/
theorem condMutualInfoRV_comp_cond_eq_of_ae_left_inv
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {φ : γ → γ'} {ψ : γ' → γ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hinv : ∀ᵐ ω ∂P, ψ (φ (Z ω)) = Z ω) :
    condMutualInfoRV X Y (φ ∘ Z) P = condMutualInfoRV X Y Z P := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ' := P.map fun ω ↦ (φ (Z ω), (X ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) P := hZ.prodMk (hX.prodMk hY)
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ' := Measure.isFiniteMeasure_map _ _
  have hρ' : ρ' = ρ.map (Prod.map φ id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hφ.prodMap measurable_id).aemeasurable hm_ρ]
    rfl
  have hfst : ρ'.fst = ρ.fst.map φ := by
    rw [hρ', Measure.fst, Measure.map_map measurable_fst (hφ.prodMap measurable_id),
      show Prod.fst ∘ Prod.map φ id = φ ∘ Prod.fst from rfl, ← Measure.map_map hφ measurable_fst,
      ← Measure.fst]
  have hρfst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ (hX.prodMk hY)
  have hρ'fst : ρ'.fst = P.map (φ ∘ Z) :=
    Measure.fst_map_prodMk₀ (hφ.comp_aemeasurable hZ) (hX.prodMk hY)
  let κ' : Kernel γ' (α × β) := Kernel.comap ρ.condKernel ψ hψ
  have hcomp : ρ' = ρ'.fst ⊗ₘ κ' := by
    rw [hfst, hρ']
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (hφ.prodMap measurable_id) hs,
      Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ, hρfst]
    have hm1 : Measurable fun z : γ ↦
        ρ.condKernel z (Prod.mk z ⁻¹' (Prod.map φ id ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left ((hφ.prodMap measurable_id) hs)
    have hm2 : Measurable fun z : γ ↦ κ' (φ z) (Prod.mk (φ z) ⁻¹' s) :=
      (Kernel.measurable_kernel_prodMk_left hs).comp hφ
    rw [lintegral_map' hm1.aemeasurable hZ, lintegral_map' hm2.aemeasurable hZ]
    refine lintegral_congr_ae ?_
    filter_upwards [hinv] with ω hω
    dsimp [κ']
    rw [hω]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ' hcomp
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  change ∫⁻ z', mutualInfo (ρ'.condKernel z') ∂ρ'.fst =
    ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
  rw [← lintegral_congr_ae (hae.mono fun z' hz' ↦ congrArg mutualInfo hz'),
    hρ'fst, hρfst,
    lintegral_map' (measurable_mutualInfo_kernel_local (κ := κ')).aemeasurable
      (hφ.comp_aemeasurable hZ),
    lintegral_map' (measurable_mutualInfo_kernel_local (κ := ρ.condKernel)).aemeasurable hZ]
  refine lintegral_congr_ae ?_
  filter_upwards [hinv] with ω hω
  dsimp [κ']
  rw [hω]

/-- Conditional mutual information is invariant under almost-everywhere mutually computable
transformations of the conditioning variable. -/
theorem condMutualInfoRV_eq_of_cond_factors
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {Z' : Ω → γ'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {φ : γ → γ'} {ψ : γ' → γ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h1 : Z' =ᵐ[P] φ ∘ Z) (h2 : Z =ᵐ[P] ψ ∘ Z') :
    condMutualInfoRV X Y Z' P = condMutualInfoRV X Y Z P := by
  rw [condMutualInfoRV_congr_ae Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl h1]
  refine condMutualInfoRV_comp_cond_eq_of_ae_left_inv hX hY hZ hφ hψ ?_
  filter_upwards [h1, h2] with ω hω1 hω2
  dsimp only [Function.comp_apply] at hω1 hω2
  rw [← hω1, hω2]

/-- Conditioning on `φ ∘ Z` gives the same conditional mutual information as conditioning on `Z`
when `ψ ∘ φ = id` pointwise. -/
theorem condMutualInfoRV_comp_cond_eq_of_left_inv
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {φ : γ → γ'} {ψ : γ' → γ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hinv : Function.LeftInverse ψ φ) :
    condMutualInfoRV X Y (φ ∘ Z) P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_cond_eq_of_ae_left_inv hX hY hZ hφ hψ
    (Filter.Eventually.of_forall fun ω ↦ hinv (Z ω))

/-- Conditional mutual information is invariant under composing the conditioning variable with a
measurable equivalence. -/
theorem condMutualInfoRV_comp_cond_equiv
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (e : γ ≃ᵐ γ') :
    condMutualInfoRV X Y (e ∘ Z) P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_cond_eq_of_left_inv hX hY hZ e.measurable e.symm.measurable e.left_inv

/-- Appending a deterministic measurable function `h (Z ω)` to the conditioning variable `Z`
leaves `I_P(X; Y | Z)` unchanged. -/
theorem condMutualInfoRV_cond_prod_comp
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {h : γ → δ} (hh : Measurable h) :
    condMutualInfoRV X Y (fun ω ↦ (Z ω, h (Z ω))) P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_cond_eq_of_left_inv hX hY hZ (measurable_id.prodMk hh) measurable_fst
    fun _ ↦ rfl

/-- Swapping the two components of a pair in the conditioning variable leaves conditional mutual
information unchanged. -/
theorem condMutualInfoRV_cond_prod_swap
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z₁ : Ω → γ} {Z₂ : Ω → δ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P) :
    condMutualInfoRV X Y (fun ω ↦ (Z₂ ω, Z₁ ω)) P =
      condMutualInfoRV X Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P :=
  condMutualInfoRV_comp_cond_equiv hX hY (hZ₁.prodMk hZ₂) MeasurableEquiv.prodComm

/-- Conditional mutual information is invariant when two right-hand random variables are
almost-everywhere measurable functions of each other and the conditioning variable `Z`. -/
theorem condMutualInfoRV_comp_right_eq_of_ae_factors
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Y' : Ω → β'} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hY' : AEMeasurable Y' P) (hZ : AEMeasurable Z P)
    {g₁ : β × γ → β'} {g₂ : β' × γ → β} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h1 : Y' =ᵐ[P] fun ω ↦ g₁ (Y ω, Z ω)) (h2 : Y =ᵐ[P] fun ω ↦ g₂ (Y' ω, Z ω)) :
    condMutualInfoRV X Y' Z P = condMutualInfoRV X Y Z P := by
  refine le_antisymm ?_ ?_
  · rw [condMutualInfoRV_congr_ae Filter.EventuallyEq.rfl h1 Filter.EventuallyEq.rfl]
    exact condMutualInfoRV_comp_right_le hX hY hZ hg₁
  · rw [condMutualInfoRV_congr_ae Filter.EventuallyEq.rfl h2 Filter.EventuallyEq.rfl]
    exact condMutualInfoRV_comp_right_le hX hY' hZ hg₂

/-- Conditional mutual information is invariant under post-composing the right variable with a
measurable map admitting a measurable left inverse. -/
theorem condMutualInfoRV_comp_right_eq_of_left_inv
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {g₁ : β → β'} {g₂ : β' → β} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hinv : Function.LeftInverse g₂ g₁) :
    condMutualInfoRV X (g₁ ∘ Y) Z P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_right_eq_of_ae_factors hX hY (hg₁.comp_aemeasurable hY) hZ
    (hg₁.comp measurable_fst) (hg₂.comp measurable_fst)
    Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ (hinv (Y ω)).symm)

/-- Conditional mutual information is invariant under post-composing the left variable with a
measurable map admitting a measurable left inverse. -/
theorem condMutualInfoRV_comp_left_eq_of_left_inv
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {f₁ : α → α'} {f₂ : α' → α} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hinv : Function.LeftInverse f₂ f₁) :
    condMutualInfoRV (f₁ ∘ X) Y Z P = condMutualInfoRV X Y Z P := by
  rw [condMutualInfoRV_comm (hf₁.comp_aemeasurable hX) hY hZ, condMutualInfoRV_comm hX hY hZ]
  exact condMutualInfoRV_comp_right_eq_of_left_inv hY hX hZ hf₁ hf₂ hinv

/-- Dropping a deterministic function of the conditioning variable `Z` from the right argument
leaves conditional mutual information unchanged. -/
theorem condMutualInfoRV_drop_det_right
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {h : γ → δ} (hh : Measurable h)
    [StandardBorelSpace δ] [Nonempty δ] :
    condMutualInfoRV X (fun ω ↦ (Y ω, h (Z ω))) Z P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_right_eq_of_ae_factors hX hY
    (hY.prodMk (hh.comp_aemeasurable hZ)) hZ
    (measurable_fst.prodMk (hh.comp measurable_snd)) (measurable_fst.comp measurable_fst)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl

/-- Dropping a deterministic function of the conditioning variable `Z` from the left argument
leaves conditional mutual information unchanged. -/
theorem condMutualInfoRV_drop_det_left
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {h : γ → δ} (hh : Measurable h)
    [StandardBorelSpace δ] [Nonempty δ] :
    condMutualInfoRV (fun ω ↦ (X ω, h (Z ω))) Y Z P = condMutualInfoRV X Y Z P := by
  refine (condMutualInfoRV_comm (hX.prodMk (hh.comp_aemeasurable hZ)) hY hZ).trans ?_
  refine (condMutualInfoRV_drop_det_right hY hX hZ hh).trans ?_
  exact condMutualInfoRV_comm hY hX hZ

/-- If `Y` appears as the first component of the conditioning pair `(Y, Z)`, then
`I_P(X; Y | (Y, Z)) = 0`. -/
theorem condMutualInfoRV_eq_zero_of_cond_left
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y (fun ω ↦ (Y ω, Z ω)) P = 0 := by
  have hind : (fun _ : Ω ↦ ()) ⟂ᵢ[P] (fun ω ↦ (X ω, (Y ω, Z ω))) :=
    indepFun_const_left () _
  simpa using condMutualInfoRV_eq_zero_of_indepFun_of_comp hX (hY.prodMk hZ)
    aemeasurable_const (g := fun p : (β × γ) × Unit ↦ p.1.1)
    (measurable_fst.comp measurable_fst) hind

/-- If `Y` appears as the second component of the conditioning pair `(Z, Y)`, then
`I_P(X; Y | (Z, Y)) = 0`. -/
theorem condMutualInfoRV_eq_zero_of_cond_right
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y (fun ω ↦ (Z ω, Y ω)) P = 0 := by
  rw [condMutualInfoRV_cond_prod_swap hX hY hY hZ]
  exact condMutualInfoRV_eq_zero_of_cond_left hX hY hZ

end CondMutualInfoHelpers

section UpperTriangularAndMarkov

private lemma fin_Ici_succ {n : ℕ} (k : Fin (n + 1)) (hk : (k : ℕ) < n) :
    Finset.Ici k = insert k (Finset.Ici ⟨(k : ℕ) + 1, by omega⟩) := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
  omega

private lemma fin_notMem_Ici_succ {n : ℕ} (k : Fin (n + 1)) (hk : (k : ℕ) < n) :
    k ∉ Finset.Ici (⟨(k : ℕ) + 1, by omega⟩ : Fin (n + 1)) := by
  simp only [Finset.mem_Ici, Fin.le_def]
  omega

private lemma fin_Ici_of_not_lt {n : ℕ} (k : Fin (n + 1)) (hk : ¬ (k : ℕ) < n) :
    Finset.Ici k = {k} := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  omega

/-- Upper-triangular summation equivalence on `Fin (n + 1) → G`, mapping `y` to
`k ↦ ∑ j ∈ Finset.Ici k, y j`. -/
def upperTriSumEquiv (n : ℕ) (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] :
    (Fin (n + 1) → G) ≃ᵐ (Fin (n + 1) → G) where
  toEquiv :=
    { toFun := fun y k ↦ ∑ j ∈ Finset.Ici k, y j
      invFun := fun z k ↦
        if h : (k : ℕ) < n then z k - z ⟨(k : ℕ) + 1, by omega⟩ else z k
      left_inv := fun y ↦ by
        ext k
        by_cases hk : (k : ℕ) < n
        · simp only [hk, ↓reduceDIte]
          rw [fin_Ici_succ k hk, Finset.sum_insert (fin_notMem_Ici_succ k hk),
            add_sub_cancel_right]
        · simp only [hk, ↓reduceDIte, fin_Ici_of_not_lt k hk, Finset.sum_singleton]
      right_inv := fun z ↦ by
        have hstep : ∀ (d : ℕ) (k : Fin (n + 1)), n - (k : ℕ) = d →
            (∑ j ∈ Finset.Ici k,
              (if h : (j : ℕ) < n then z j - z ⟨(j : ℕ) + 1, by omega⟩ else z j)) = z k := by
          intro d
          induction d with
          | zero =>
            intro k hk0
            have hkn : ¬ (k : ℕ) < n := by omega
            rw [fin_Ici_of_not_lt k hkn, Finset.sum_singleton]
            simp [hkn]
          | succ d ih =>
            intro k hkd
            have hk : (k : ℕ) < n := by omega
            let k' : Fin (n + 1) := ⟨(k : ℕ) + 1, by omega⟩
            rw [fin_Ici_succ k hk, Finset.sum_insert (fin_notMem_Ici_succ k hk),
              ih k' (by dsimp [k']; omega)]
            simp only [hk, ↓reduceDIte]
            exact sub_add_cancel _ _
        ext k
        exact hstep (n - (k : ℕ)) k rfl }
  measurable_toFun := measurable_pi_iff.mpr fun k ↦
    Finset.measurable_sum (Finset.Ici k) fun j _ ↦ measurable_pi_apply j
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    simp only [Equiv.coe_fn_symm_mk]
    by_cases hk : (k : ℕ) < n
    · simp only [hk, ↓reduceDIte]
      have h : (fun z : Fin (n + 1) → G ↦ z k - z ⟨(k : ℕ) + 1, by omega⟩) =
          fun z ↦ z k + -z ⟨(k : ℕ) + 1, by omega⟩ := funext fun z ↦ sub_eq_add_neg _ _
      rw [h]
      exact (measurable_pi_apply k).add
        (measurable_pi_apply (⟨(k : ℕ) + 1, by omega⟩ : Fin (n + 1))).neg
    · simp only [hk, ↓reduceDIte]
      exact measurable_pi_apply k

/-- Definitional unfolding of `upperTriSumEquiv`. -/
theorem upperTriSumEquiv_def (n : ℕ) (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] :
    (upperTriSumEquiv n G : (Fin (n + 1) → G) → (Fin (n + 1) → G)) =
      fun y k ↦ ∑ j ∈ Finset.Ici k, y j := by
  rfl

/-- Evaluation of `upperTriSumEquiv` at coordinate `k`. -/
@[simp, grind =]
theorem upperTriSumEquiv_apply {n : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (y : Fin (n + 1) → G) (k : Fin (n + 1)) :
    upperTriSumEquiv n G y k = ∑ j ∈ Finset.Ici k, y j := by
  rfl

/-- Evaluation of `(upperTriSumEquiv n G).symm` at coordinate `k`. -/
@[simp]
theorem upperTriSumEquiv_symm_apply {n : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (z : Fin (n + 1) → G) (k : Fin (n + 1)) :
    (upperTriSumEquiv n G).symm z k =
      if h : (k : ℕ) < n then z k - z ⟨(k : ℕ) + 1, by omega⟩ else z k := by
  rfl

/-- Measurable equivalence appending `-s` as the final coordinate of a vector in `Fin n → G`. -/
def snocNegSumEquiv (n : ℕ) (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [MeasurableNeg G] :
    ((Fin n → G) × G) ≃ᵐ (Fin (n + 1) → G) where
  toEquiv :=
    { toFun := fun p ↦ Fin.snoc p.1 (-p.2)
      invFun := fun v ↦ (Fin.init v, -v (Fin.last n))
      left_inv := fun ⟨x, s⟩ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun v ↦ by dsimp only; rw [neg_neg, Fin.snoc_init_self] }
  measurable_toFun := measurable_pi_iff.mpr fun r ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Equiv.coe_fn_mk, Fin.snoc_last]; exact measurable_snd.neg
    · simp only [Equiv.coe_fn_mk, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last n)).neg

/-- Evaluation of `snocNegSumEquiv`. -/
@[simp, grind =]
theorem snocNegSumEquiv_apply {n : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableNeg G] (p : (Fin n → G) × G) :
    snocNegSumEquiv n G p = Fin.snoc p.1 (-p.2) := by
  rfl

/-- The `k`-th row on the right-hand side of the upper-triangular transformation:
`∑_{j ≥ k} g_j(X_j) - ∑_{j < k} R_j`. -/
def linearNoiseRow {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    (k : Fin (n + 1)) (ω : Ω) : G :=
  (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ), g j (X j ω)) -
    ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ), R j ω

/-- Definitional unfolding of `linearNoiseRow`. -/
theorem linearNoiseRow_def {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    (k : Fin (n + 1)) :
    linearNoiseRow X R g k = fun ω ↦
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ), g j (X j ω)) -
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ), R j ω := by
  rfl

/-- Evaluation of `linearNoiseRow`. -/
@[simp, grind =]
theorem linearNoiseRow_apply {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    (k : Fin (n + 1)) (ω : Ω) :
    linearNoiseRow X R g k ω =
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ), g j (X j ω)) -
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ), R j ω := by
  rfl

/-- Measurability of `linearNoiseRow`. -/
@[fun_prop]
theorem measurable_linearNoiseRow {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {X : ∀ j : Fin n, Ω → α j} {R : Fin n → Ω → G} {g : ∀ j : Fin n, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (k : Fin (n + 1)) :
    Measurable (linearNoiseRow X R g k) := by
  have heq : linearNoiseRow X R g k = fun ω ↦
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ), g j (X j ω)) +
        -(∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ), R j ω) := by
    ext ω
    rw [linearNoiseRow_apply, sub_eq_add_neg]
  rw [heq]
  exact (Finset.measurable_sum _ fun j _ ↦ (hg j).comp (hX j)).add
    (Finset.measurable_sum _ fun j _ ↦ hR j).neg

/-- Row `0` of `linearNoiseRow` equals the total signal sum `∑ j, g j (X j ω)`. -/
theorem linearNoiseRow_zero {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G) (ω : Ω) :
    linearNoiseRow X R g 0 ω = ∑ j : Fin n, g j (X j ω) := by
  have h1 : (Finset.univ.filter fun j : Fin n ↦ ((0 : Fin (n + 1)) : ℕ) ≤ (j : ℕ)) =
      Finset.univ := by ext j; simp
  have h2 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < ((0 : Fin (n + 1)) : ℕ)) = ∅ := by
    ext j; simp
  rw [linearNoiseRow_apply, h1, h2, Finset.sum_empty, sub_zero]

/-- Row `n` of `linearNoiseRow` equals `- ∑ j, R j ω`. -/
theorem linearNoiseRow_last {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G) (ω : Ω) :
    linearNoiseRow X R g (Fin.last n) ω = - ∑ j : Fin n, R j ω := by
  have h1 : (Finset.univ.filter fun j : Fin n ↦ ((Fin.last n : Fin (n + 1)) : ℕ) ≤ (j : ℕ)) =
      ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.notMem_empty,
      iff_false, not_le]
    exact j.isLt
  have h2 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < ((Fin.last n : Fin (n + 1)) : ℕ)) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]
    exact j.isLt
  rw [linearNoiseRow_apply, h1, h2, Finset.sum_empty, zero_sub]

/-- Successive rows of `linearNoiseRow` differ by `g k (X k ω) + R k ω`. -/
theorem linearNoiseRow_castSucc_sub_succ {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [AddCommGroup G] (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    (k : Fin n) (ω : Ω) :
    linearNoiseRow X R g k.castSucc ω - linearNoiseRow X R g k.succ ω =
      g k (X k ω) + R k ω := by
  let S₁ := Finset.univ.filter fun j : Fin n ↦ (k.succ : ℕ) ≤ (j : ℕ)
  let S₀ := Finset.univ.filter fun j : Fin n ↦ (k.castSucc : ℕ) ≤ (j : ℕ)
  have hS₀ : S₀ = insert k S₁ := by
    ext j
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, Fin.val_succ,
      true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hkS₁ : k ∉ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, Fin.val_succ, true_and, not_le]
    omega
  let T₀ := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ)
  let T₁ := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k.succ : ℕ)
  have hT₁ : T₁ = insert k T₀ := by
    ext j
    simp only [T₀, T₁, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, Fin.val_succ,
      true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hkT₀ : k ∉ T₀ := by
    simp only [T₀, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and, not_lt]
    exact le_rfl
  rw [linearNoiseRow_apply, linearNoiseRow_apply]
  change (∑ j ∈ S₀, g j (X j ω) - ∑ j ∈ T₀, R j ω) -
      (∑ j ∈ S₁, g j (X j ω) - ∑ j ∈ T₁, R j ω) = g k (X k ω) + R k ω
  rw [hS₀, Finset.sum_insert hkS₁, hT₁, Finset.sum_insert hkT₀]
  abel

/-- Explicit matrix-vector identity for the upper-triangular transformation on the noisy local
terms and negative noise sum. -/
theorem upperTriSumEquiv_snoc_linearNoise {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G) (ω : Ω) :
    upperTriSumEquiv n G
        (snocNegSumEquiv n G (fun j : Fin n ↦ g j (X j ω) + R j ω, ∑ j : Fin n, R j ω)) =
      fun k ↦ linearNoiseRow X R g k ω := by
  ext k
  have hstep : ∀ (d : ℕ) (k : Fin (n + 1)), n - (k : ℕ) = d →
      upperTriSumEquiv n G
        (snocNegSumEquiv n G (fun j : Fin n ↦ g j (X j ω) + R j ω, ∑ j : Fin n, R j ω)) k =
      linearNoiseRow X R g k ω := by
    intro d
    induction d with
    | zero =>
      intro k hk0
      have hkeq : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst hkeq
      rw [upperTriSumEquiv_apply, snocNegSumEquiv_apply,
        fin_Ici_of_not_lt (Fin.last n) (by simp), Finset.sum_singleton, Fin.snoc_last,
        linearNoiseRow_last]
    | succ d ih =>
      intro k hkd
      have hk : (k : ℕ) < n := by omega
      let k₀ : Fin n := ⟨(k : ℕ), hk⟩
      have hkc : k = k₀.castSucc := Fin.ext rfl
      have hks : k₀.succ = ⟨(k : ℕ) + 1, by omega⟩ := Fin.ext rfl
      rw [upperTriSumEquiv_apply, fin_Ici_succ k hk,
        Finset.sum_insert (fin_notMem_Ici_succ k hk), ← hks, ← upperTriSumEquiv_apply,
        ih k₀.succ (by simp [k₀]; omega), snocNegSumEquiv_apply, hkc, Fin.snoc_castSucc]
      have hdiff := linearNoiseRow_castSucc_sub_succ X R g k₀ ω
      dsimp only
      rw [← hdiff]
      abel
  exact hstep (n - (k : ℕ)) k rfl

/-- Prefix `(Y_0, ..., Y_m)` of the upper-triangular rows `linearNoiseRow`, indexed by
`Fin (m + 1)` for `m ≤ n`. -/
def linearNoisePrefix {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    {m : ℕ} (hm : m ≤ n) (ω : Ω) : Fin (m + 1) → G :=
  fun r ↦ linearNoiseRow X R g ⟨r.1, by omega⟩ ω

/-- Evaluation of `linearNoisePrefix`. -/
@[simp, grind =]
theorem linearNoisePrefix_apply {Ω G : Type*} {n : ℕ} {α : Fin n → Type*} [AddCommGroup G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    {m : ℕ} (hm : m ≤ n) (ω : Ω) (r : Fin (m + 1)) :
    linearNoisePrefix X R g hm ω r = linearNoiseRow X R g ⟨r.1, by omega⟩ ω := by
  rfl

/-- Measurability of `linearNoisePrefix`. -/
@[fun_prop]
theorem measurable_linearNoisePrefix {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {X : ∀ j : Fin n, Ω → α j} {R : Fin n → Ω → G} {g : ∀ j : Fin n, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    {m : ℕ} (hm : m ≤ n) :
    Measurable (linearNoisePrefix X R g hm) :=
  measurable_pi_iff.mpr fun r ↦ measurable_linearNoiseRow hX hR hg ⟨r.1, by omega⟩

private def prefixStepEquiv (m : ℕ) (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] :
    ((Fin (m + 1) → G) × G) ≃ᵐ (Fin (m + 2) → G) where
  toEquiv :=
    { toFun := fun p ↦ Fin.snoc p.1 (p.1 (Fin.last m) - p.2)
      invFun := fun w ↦ (Fin.init w, w (Fin.last m).castSucc - w (Fin.last (m + 1)))
      left_inv := fun ⟨x, d⟩ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_castSucc]
      right_inv := fun w ↦ by
        ext r
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simp [Fin.init, Fin.snoc_last]
        · simp [Fin.init, Fin.snoc_castSucc] }
  measurable_toFun := measurable_pi_iff.mpr fun r ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Equiv.coe_fn_mk, Fin.snoc_last]
      have h : (fun p : (Fin (m + 1) → G) × G ↦ p.1 (Fin.last m) - p.2) =
          fun p ↦ p.1 (Fin.last m) + -p.2 := funext fun _ ↦ sub_eq_add_neg _ _
      rw [h]
      exact ((measurable_pi_apply (Fin.last m)).comp measurable_fst).add measurable_snd.neg
    · simp only [Equiv.coe_fn_mk, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    refine (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk ?_
    have h : (fun w : Fin (m + 2) → G ↦ w (Fin.last m).castSucc - w (Fin.last (m + 1))) =
        fun w ↦ w (Fin.last m).castSucc + -w (Fin.last (m + 1)) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    rw [h]
    exact (measurable_pi_apply (Fin.last m).castSucc).add
      (measurable_pi_apply (Fin.last (m + 1))).neg

private lemma prefixStepEquiv_apply_linearNoisePrefix
    {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (X : ∀ j : Fin n, Ω → α j) (R : Fin n → Ω → G) (g : ∀ j : Fin n, α j → G)
    {m : ℕ} (hm : m + 1 ≤ n) (ω : Ω) :
    prefixStepEquiv m G
        (linearNoisePrefix X R g (Nat.le_of_succ_le hm) ω,
          g ⟨m, hm⟩ (X ⟨m, hm⟩ ω) + R ⟨m, hm⟩ ω) =
      linearNoisePrefix X R g hm ω := by
  ext r
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simp only [prefixStepEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.snoc_last,
      linearNoisePrefix_apply, Fin.val_last]
    let k₀ : Fin n := ⟨m, hm⟩
    have hdiff := linearNoiseRow_castSucc_sub_succ X R g k₀ ω
    have h1 : (⟨m, by omega⟩ : Fin (n + 1)) = k₀.castSucc := Fin.ext rfl
    have h2 : (⟨m + 1, by omega⟩ : Fin (n + 1)) = k₀.succ := Fin.ext rfl
    rw [h1, h2]
    exact sub_eq_iff_eq_add.mpr (by rw [← hdiff]; abel)
  · simp [prefixStepEquiv, Fin.snoc_castSucc]

/-- **Consecutive difference independence**: for every `m ≤ k`, the consecutive difference
`g k (X k) + R k` is independent of `(X i, Y_0, ..., Y_m)`. -/
theorem indepFun_diff_pair_linearNoisePrefix
    {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : Fin n, Ω → α j} {R : Fin n → Ω → G} {g : ∀ j : Fin n, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i k : Fin n) {m : ℕ} (hm : m ≤ n) (hmk : m ≤ (k : ℕ)) :
    (fun ω ↦ g k (X k ω) + R k ω) ⟂ᵢ[P]
      (fun ω ↦ (X i ω, linearNoisePrefix X R g hm ω)) := by
  let N : Ω → G := fun ω ↦ g k (X k ω) + R k ω
  have hN_meas : Measurable N := (hg k).comp (hX k) |>.add (hR k)
  have hXkN : X k ⟂ᵢ[P] N :=
    (mutualInfoRV_eq_zero_iff_indepFun (hX k).aemeasurable hN_meas.aemeasurable).1 (hzero k)
  let rest : Ω → (j : {j : Fin n // j ≠ k}) → α j.1 × G := fun ω j ↦ (X j.1 ω, R j.1 ω)
  have hrest_meas : Measurable rest := measurable_pi_iff.mpr fun j ↦ (hX j.1).prodMk (hR j.1)
  have hdisj : Disjoint ({k} : Finset (Fin n)) (Finset.univ.erase k) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k _)
  have hind_split := hind_pair.indepFun_finset {k} (Finset.univ.erase k) hdisj
    (fun j ↦ (hX j).prodMk (hR j))
  let mapL : (∀ j : ({k} : Finset (Fin n)), α j.1 × G) → α k × G := fun p ↦
    let xr := p ⟨k, Finset.mem_singleton_self k⟩
    (xr.1, g k xr.1 + xr.2)
  have hmapL : Measurable mapL :=
    have hbase : Measurable fun p : (∀ j : ({k} : Finset (Fin n)), α j.1 × G) ↦
        p ⟨k, Finset.mem_singleton_self k⟩ := measurable_pi_apply _
    (measurable_fst.comp hbase).prodMk
      (((hg k).comp (measurable_fst.comp hbase)).add (measurable_snd.comp hbase))
  let mapR : (∀ j : (Finset.univ.erase k : Finset (Fin n)), α j.1 × G) →
      (j : {j : Fin n // j ≠ k}) → α j.1 × G := fun q j ↦
    q ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
  have hmapR : Measurable mapR :=
    measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩ :
        (Finset.univ.erase k : Finset (Fin n)))
  have hN_pair : N ⟂ᵢ[P] (fun ω ↦ (X k ω, rest ω)) :=
    indepFun_snd_prod_of_indepFun (hX k).aemeasurable hN_meas.aemeasurable hrest_meas.aemeasurable
      hXkN (hind_split.comp hmapL hmapR)
  let xOf : α k × ((j : {j : Fin n // j ≠ k}) → α j.1 × G) → ∀ j : Fin n, α j :=
    fun p j ↦ if h : j = k then h ▸ p.1 else (p.2 ⟨j, h⟩).1
  have hxOf : ∀ j : Fin n, Measurable fun p ↦ xOf p j := fun j ↦ by
    by_cases h : j = k
    · subst h; simp only [xOf, ↓reduceDIte]; exact measurable_fst
    · simp only [xOf, h, ↓reduceDIte]
      exact measurable_fst.comp
        ((measurable_pi_apply (⟨j, h⟩ : {j : Fin n // j ≠ k})).comp measurable_snd)
  let rOf : α k × ((j : {j : Fin n // j ≠ k}) → α j.1 × G) → Fin n → G :=
    fun p j ↦ if h : j = k then 0 else (p.2 ⟨j, h⟩).2
  have hrOf : ∀ j : Fin n, Measurable fun p ↦ rOf p j := fun j ↦ by
    by_cases h : j = k
    · simp [rOf, h]
    · simp only [rOf, h, ↓reduceDIte]
      exact measurable_snd.comp
        ((measurable_pi_apply (⟨j, h⟩ : {j : Fin n // j ≠ k})).comp measurable_snd)
  let Φ : α k × ((j : {j : Fin n // j ≠ k}) → α j.1 × G) → α i × (Fin (m + 1) → G) :=
    fun p ↦ (xOf p i, fun r ↦
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ), g j (xOf p j)) -
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (r : ℕ), rOf p j)
  have hΦ : Measurable Φ := (hxOf i).prodMk <| measurable_pi_iff.mpr fun r ↦ by
    have heq : (fun p : α k × ((j : {j : Fin n // j ≠ k}) → α j.1 × G) ↦
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ), g j (xOf p j)) -
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (r : ℕ), rOf p j) =
        fun p ↦
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ), g j (xOf p j)) +
            -(∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (r : ℕ), rOf p j) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq]
    exact (Finset.measurable_sum _ fun j _ ↦ (hg j).comp (hxOf j)).add
      (Finset.measurable_sum _ fun j _ ↦ hrOf j).neg
  have hcomp_eq : Φ ∘ (fun ω ↦ (X k ω, rest ω)) =
      fun ω ↦ (X i ω, linearNoisePrefix X R g hm ω) := by
    funext ω
    refine Prod.ext ?_ (funext fun r ↦ ?_)
    · dsimp only [Function.comp_apply, Φ, xOf]
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi, rest]
    · simp only [Function.comp_apply, Φ, linearNoisePrefix_apply, linearNoiseRow_apply]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xOf]
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, rest]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hjk : j ≠ k := by
          intro hjeq
          have : (r : ℕ) ≤ m := Nat.le_of_lt_succ r.isLt
          have hjk' : (j : ℕ) = (k : ℕ) := congrArg Fin.val hjeq
          omega
        simp [rOf, hjk, rest]
  rw [← hcomp_eq]
  exact hN_pair.comp measurable_id hΦ

/-- **Markov-chain conditional independence**: in the upper-triangular representation, the
conditional mutual information between `X i` and row `k + 1` given the preceding rows
`(Y_0, ..., Y_k)` vanishes. -/
theorem condMutualInfoRV_linearNoiseRow_succ_eq_zero
    {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : Fin n, Ω → α j} {R : Fin n → Ω → G} {g : ∀ j : Fin n, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i k : Fin n) [StandardBorelSpace (α i)] [Nonempty (α i)] :
    condMutualInfoRV (X i) (linearNoiseRow X R g k.succ)
      (linearNoisePrefix X R g (Nat.le_of_lt k.isLt)) P = 0 := by
  have hk_le : (k : ℕ) ≤ n := Nat.le_of_lt k.isLt
  have hind := indepFun_diff_pair_linearNoisePrefix hX hR hg hind_pair hzero i k hk_le le_rfl
  let N : Ω → G := fun ω ↦ g k (X k ω) + R k ω
  have hN : Measurable N := (hg k).comp (hX k) |>.add (hR k)
  let hfn : (Fin ((k : ℕ) + 1) → G) × G → G := fun p ↦ p.1 (Fin.last k) - p.2
  have hhfn : Measurable hfn := by
    have heq : hfn = fun p ↦ p.1 (Fin.last k) + -p.2 := funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq]
    exact ((measurable_pi_apply (Fin.last k)).comp measurable_fst).add measurable_snd.neg
  have hrow : (fun ω ↦ hfn (linearNoisePrefix X R g hk_le ω, N ω)) =
      linearNoiseRow X R g k.succ := by
    ext ω
    dsimp [hfn, N]
    rw [linearNoisePrefix_apply]
    have hdiff := linearNoiseRow_castSucc_sub_succ X R g k ω
    have h1 : (⟨((Fin.last (k : ℕ) : Fin ((k : ℕ) + 1)) : ℕ), by omega⟩ : Fin (n + 1)) =
        k.castSucc := Fin.ext rfl
    rw [h1]
    exact sub_eq_iff_eq_add.mpr (by rw [← hdiff]; abel)
  rw [← hrow]
  exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (hX i).aemeasurable
    (measurable_linearNoisePrefix hX hR hg hk_le).aemeasurable hN.aemeasurable hhfn hind

end UpperTriangularAndMarkov

section LinearNoiseLemma

/-- **Linear noise lemma on `Fin n`**: if `(X_j, R_j)` are mutually independent and each `X_j` is
independent of `g_j(X_j) + R_j`, then for every `i : Fin n`,
`I_P(X_i; (g(X) + R, ∑ j, R_j)) = I_P(X_i; ∑ j, g_j(X_j))`. -/
theorem lm_linear_fin {Ω G : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : Fin n, Ω → α j} {R : Fin n → Ω → G} {g : ∀ j : Fin n, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i : Fin n) :
    mutualInfoRV (X i) (fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ ∑ j, g j (X j ω)) P := by
  have hprefix_eq : ∀ (m : ℕ) (hm : m ≤ n),
      mutualInfoRV (X i) (linearNoisePrefix X R g hm) P =
        mutualInfoRV (X i) (fun ω ↦ ∑ j, g j (X j ω)) P := by
    intro m
    induction m with
    | zero =>
      intro h0
      let e0 : (Fin 1 → G) ≃ᵐ G := MeasurableEquiv.funUnique (Fin 1) G
      have h0eq : e0 ∘ linearNoisePrefix X R g h0 = fun ω ↦ ∑ j, g j (X j ω) := by
        ext ω
        exact linearNoiseRow_zero X R g ω
      rw [← h0eq]
      exact (mutualInfoRV_comp_equiv_right (hX i).aemeasurable
        (measurable_linearNoisePrefix hX hR hg h0).aemeasurable e0).symm
    | succ m ih =>
      intro hm
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let k : Fin n := ⟨m, hm⟩
      let N : Ω → G := fun ω ↦ g k (X k ω) + R k ω
      have hN : Measurable N := (hg k).comp (hX k) |>.add (hR k)
      have hind := indepFun_diff_pair_linearNoisePrefix hX hR hg hind_pair hzero i k hm_le le_rfl
      have hdrop : mutualInfoRV (X i) (fun ω ↦ (linearNoisePrefix X R g hm_le ω, N ω)) P =
          mutualInfoRV (X i) (linearNoisePrefix X R g hm_le) P :=
        mutualInfoRV_prod_eq_left_of_indepFun (hX i).aemeasurable
          (measurable_linearNoisePrefix hX hR hg hm_le).aemeasurable hN.aemeasurable hind
      have heq_step :
          (prefixStepEquiv m G ∘ fun ω ↦ (linearNoisePrefix X R g hm_le ω, N ω)) =
            linearNoisePrefix X R g hm :=
        funext fun ω ↦ prefixStepEquiv_apply_linearNoisePrefix X R g hm ω
      rw [← heq_step,
        mutualInfoRV_comp_equiv_right (hX i).aemeasurable
          ((measurable_linearNoisePrefix hX hR hg hm_le).prodMk hN).aemeasurable
          (prefixStepEquiv m G),
        hdrop, ih hm_le]
  let e : ((Fin n → G) × G) ≃ᵐ (Fin (n + 1) → G) :=
    (snocNegSumEquiv n G).trans (upperTriSumEquiv n G)
  have hcomp :
      (e ∘ fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω)) =
        linearNoisePrefix X R g le_rfl := by
    ext ω k
    simp only [e, Function.comp_apply, MeasurableEquiv.trans_apply,
      upperTriSumEquiv_snoc_linearNoise, linearNoisePrefix_apply]
  have hmeas_obs : Measurable fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω) :=
    (measurable_pi_iff.mpr fun j ↦ ((hg j).comp (hX j)).add (hR j)).prodMk
      (Finset.measurable_sum Finset.univ fun j _ ↦ hR j)
  rw [← hprefix_eq n le_rfl, ← hcomp]
  exact (mutualInfoRV_comp_equiv_right (hX i).aemeasurable hmeas_obs.aemeasurable e).symm

private lemma cast_eval_eq {Ω I : Type*} {α : I → Type*} (f : ∀ j : I, Ω → α j)
    {x y : I} (h : x = y) (ω : Ω) :
    cast (congrArg α h) (f x ω) = f y ω := by
  subst h
  rfl

/-- **Linear noise lemma** on a general finite index type `I`: if `(X_j, R_j)_{j ∈ I}` are
mutually independent and each `I_P(X_j; g_j(X_j) + R_j) = 0`, then for every `i : I`,
`I_P(X_i; (g(X) + R, ∑ j, R_j)) = I_P(X_i; ∑ j, g_j(X_j))`. -/
theorem lm_linear {Ω I G : Type*} [Fintype I] [MeasurableSpace Ω]
    {α : I → Type*} [∀ j, MeasurableSpace (α j)]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : I, Ω → α j} {R : I → Ω → G} {g : ∀ j : I, α j → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ ∑ j, g j (X j ω)) P := by
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let α' : Fin n → Type _ := fun k ↦ α (e k)
  let X' : ∀ k : Fin n, Ω → α' k := fun k ω ↦ X (e k) ω
  let R' : Fin n → Ω → G := fun k ω ↦ R (e k) ω
  let g' : ∀ k : Fin n, α' k → G := fun k x ↦ g (e k) x
  have hfin := lm_linear_fin (fun k ↦ hX (e k)) (fun k ↦ hR (e k)) (fun k ↦ hg (e k))
    (hind_pair.precomp e.injective) (fun k ↦ hzero (e k)) (e.symm i)
  let eqvX : α (e (e.symm i)) ≃ᵐ α i :=
    MeasurableEquiv.cast (congrArg α (e.apply_symm_apply i)) (by rw [e.apply_symm_apply i])
  have hXeq : eqvX ∘ X' (e.symm i) = X i :=
    funext fun ω ↦ cast_eval_eq X (e.apply_symm_apply i) ω
  let eFun : (Fin n → G) ≃ᵐ (I → G) :=
    { toEquiv :=
        { toFun := fun v j ↦ v (e.symm j)
          invFun := fun w k ↦ w (e k)
          left_inv := fun v ↦ by ext k; simp
          right_inv := fun w ↦ by ext j; simp }
      measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)
      measurable_invFun := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k) }
  let eqvPi : (Fin n → G) × G ≃ᵐ (I → G) × G := eFun.prodCongr (MeasurableEquiv.refl G)
  have hPieq :
      (eqvPi ∘ fun ω ↦ (fun k ↦ g' k (X' k ω) + R' k ω, ∑ k, R' k ω)) =
        fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω) := by
    refine funext fun ω ↦ Prod.ext ?_ ?_
    · funext j
      change (eFun fun k ↦ g' k (X' k ω) + R' k ω) j = g j (X j ω) + R j ω
      have hcongr : ∀ {a b : I} (_ : a = b), g a (X a ω) = g b (X b ω) := by
        rintro a b rfl; rfl
      simp only [eFun, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, g', X', R']
      rw [hcongr (e.apply_symm_apply j), e.apply_symm_apply j]
    · change ∑ k : Fin n, R' k ω = ∑ j : I, R j ω
      exact e.sum_comp fun j ↦ R j ω
  have hSumG : (fun ω ↦ ∑ k : Fin n, g' k (X' k ω)) = fun ω ↦ ∑ j : I, g j (X j ω) :=
    funext fun ω ↦ e.sum_comp fun j ↦ g j (X j ω)
  have hmeas_obs' : Measurable fun ω ↦ (fun k ↦ g' k (X' k ω) + R' k ω, ∑ k, R' k ω) :=
    (measurable_pi_iff.mpr fun k ↦ ((hg (e k)).comp (hX (e k))).add (hR (e k))).prodMk
      (Finset.measurable_sum Finset.univ fun k _ ↦ hR (e k))
  have hmeas_sum' : Measurable fun ω ↦ ∑ k : Fin n, g' k (X' k ω) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (hg (e k)).comp (hX (e k))
  rw [← hXeq, ← hPieq,
    mutualInfoRV_comp_equiv_left (hX (e (e.symm i))).aemeasurable
      (eqvPi.measurable.comp hmeas_obs').aemeasurable eqvX,
    mutualInfoRV_comp_equiv_right (hX (e (e.symm i))).aemeasurable
      hmeas_obs'.aemeasurable eqvPi,
    hfin, ← hSumG]
  exact (mutualInfoRV_comp_equiv_left (hX (e (e.symm i))).aemeasurable
    hmeas_sum'.aemeasurable eqvX).symm

/-- **Linear noise lemma** deduced from joint mutual independence `iIndepFun (Sum.elim X R) P`
on a common group `G`. -/
theorem lm_linear_of_iIndepFun {Ω I G : Type*} [Fintype I] [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : I → Ω → G} {g : I → G → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hind : iIndepFun (Sum.elim X R) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ ∑ j, g j (X j ω)) P :=
  lm_linear hX hR hg (iIndepFun_pair_of_sumElim hX hR hind).1 hzero i

/-- **Linear noise lemma** specialized to a common signal space `α` and map `g : α → G`. -/
theorem lm_linear_common {Ω I α G : Type*} [Fintype I] [MeasurableSpace Ω]
    [MeasurableSpace α] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : I → Ω → α} {R : I → Ω → G} {g : α → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : Measurable g)
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (fun j ↦ g (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ ∑ j, g (X j ω)) P :=
  lm_linear hX hR (fun _ ↦ hg) hind_pair hzero i

/-- **Linear noise lemma** with common codomain `G`, single map `g : G → G`, and joint
independence `iIndepFun (Sum.elim X R) P`. -/
theorem lm_linear_common_of_iIndepFun {Ω I G : Type*} [Fintype I]
    [MeasurableSpace Ω] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : I → Ω → G} {g : G → G}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : Measurable g)
    (hind : iIndepFun (Sum.elim X R) P)
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (fun j ↦ g (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ ∑ j, g (X j ω)) P :=
  lm_linear_of_iIndepFun hX hR (fun _ ↦ hg) hind hzero i

end LinearNoiseLemma

section NonVacuityWitness

/-- Non-vacuity witness on `I = Fin 2` and `G = ZMod 3`: with `X_0, X_1` i.i.d. uniform on
`{0, 1} ⊆ ZMod 3` and `R_0, R_1` i.i.d. uniform on `ZMod 3`, all hypotheses of the linear noise
lemma hold while the revealed mutual information `I_P(X_0; X_0 + X_1)` is strictly positive and
finite. -/
theorem exists_lm_linear_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : Type) (_ : AddCommGroup G) (_ : MeasurableSpace G) (_ : MeasurableAdd₂ G)
      (_ : MeasurableNeg G) (X R : Fin 2 → Ω → G) (g : G → G),
      (∀ j, Measurable (X j)) ∧ (∀ j, Measurable (R j)) ∧ Measurable g ∧
      iIndepFun (fun j ω ↦ (X j ω, R j ω)) P ∧
      (∀ j, X j ⟂ᵢ[P] R j) ∧
      (∀ j, mutualInfoRV (X j) (fun ω ↦ g (X j ω) + R j ω) P = 0) ∧
      mutualInfoRV (X 0) (fun ω ↦ (fun j ↦ g (X j ω) + R j ω, ∑ j, R j ω)) P =
        mutualInfoRV (X 0) (fun ω ↦ ∑ j, g (X j ω)) P ∧
      0 < mutualInfoRV (X 0) (fun ω ↦ g (X 0 ω) + g (X 1 ω)) P ∧
      mutualInfoRV (X 0) (fun ω ↦ g (X 0 ω) + g (X 1 ω)) P ≠ ∞ := by
  let Ω := (Fin 2 ⊕ Fin 2) → ZMod 3
  let S01 : Set (ZMod 3) := {0, 1}
  have hS01_fin : S01.Finite := Set.toFinite S01
  have hS01_ne : S01.Nonempty := ⟨0, by simp [S01]⟩
  let μ : (Fin 2 ⊕ Fin 2) → Measure (ZMod 3) :=
    Sum.elim (fun _ ↦ uniformOn S01) (fun _ ↦ uniformOn Set.univ)
  have hμ_prob : ∀ s, IsProbabilityMeasure (μ s) := fun s ↦ by
    rcases s with _ | _
    · exact isProbabilityMeasure_uniformOn hS01_fin hS01_ne
    · exact instIsProbabilityMeasure_uniformOn_univ
  let P : Measure Ω := Measure.pi μ
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 2 → Ω → ZMod 3 := fun j ω ↦ ω (Sum.inl j)
  let R : Fin 2 → Ω → ZMod 3 := fun j ω ↦ ω (Sum.inr j)
  let g : ZMod 3 → ZMod 3 := id
  have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply (Sum.inl j)
  have hR : ∀ j, Measurable (R j) := fun j ↦ measurable_pi_apply (Sum.inr j)
  have hg : Measurable g := measurable_id
  have hind_sum : iIndepFun (Sum.elim X R) P := by
    have hpi : iIndepFun (fun s (ω : Ω) ↦ ω s) P :=
      iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
    have heq : Sum.elim X R = fun s (ω : Ω) ↦ ω s := by
      funext s ω
      cases s <;> rfl
    rwa [heq]
  obtain ⟨hind_pair, hind_XR⟩ := iIndepFun_pair_of_sumElim hX hR hind_sum
  have hmapX : ∀ j, P.map (X j) = uniformOn S01 := fun j ↦
    (measurePreserving_eval μ (Sum.inl j)).map_eq
  have hmapR : ∀ j, P.map (R j) = uniformOn Set.univ := fun j ↦
    (measurePreserving_eval μ (Sum.inr j)).map_eq
  have huniv_sing : ∀ y : ZMod 3, uniformOn (Set.univ : Set (ZMod 3)) {y} = (3 : ℝ≥0∞)⁻¹ := by
    intro y
    rw [uniformOn_univ, Measure.count_singleton, ZMod.card, Nat.cast_ofNat, one_div]
  have hzero : ∀ j : Fin 2, mutualInfoRV (X j) (fun ω ↦ g (X j ω) + R j ω) P = 0 := by
    intro j
    let Z : Ω → ZMod 3 := fun ω ↦ X j ω + R j ω
    have hZ : Measurable Z := (hX j).add (hR j)
    have hind_XZ : X j ⟂ᵢ[P] Z := by
      refine (indepFun_iff_map_prod_eq_prod_map_map (hX j).aemeasurable hZ.aemeasurable).2 ?_
      have hcell : ∀ x z : ZMod 3,
          P.map (fun ω ↦ (X j ω, Z ω)) {(x, z)} = (P.map (X j)) {x} * (3 : ℝ≥0∞)⁻¹ := by
        intro x z
        rw [Measure.map_apply ((hX j).prodMk hZ) (measurableSet_singleton (x, z))]
        have hpre : (fun ω ↦ (X j ω, Z ω)) ⁻¹' {(x, z)} = X j ⁻¹' {x} ∩ R j ⁻¹' {z - x} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Prod.mk.injEq,
            Z]
          exact ⟨fun ⟨hx, hxz⟩ ↦ ⟨hx, hx ▸ eq_sub_of_add_eq' hxz⟩,
            fun ⟨hx, hr⟩ ↦ ⟨hx, by rw [hx, hr, add_sub_cancel]⟩⟩
        rw [hpre, (hind_XR j).measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton x) (measurableSet_singleton (z - x)),
          ← Measure.map_apply (hX j) (measurableSet_singleton x),
          ← Measure.map_apply (hR j) (measurableSet_singleton (z - x)), hmapR j, huniv_sing]
      have hmargZ : ∀ z : ZMod 3, (P.map Z) {z} = (3 : ℝ≥0∞)⁻¹ := by
        intro z
        have hZpre : Z ⁻¹' {z} = ⋃ x : ZMod 3, (fun ω ↦ (X j ω, Z ω)) ⁻¹' {(x, z)} := by
          ext ω; simp [Set.mem_iUnion]
        have hdisj : Pairwise fun x₁ x₂ : ZMod 3 ↦
            Disjoint ((fun ω ↦ (X j ω, Z ω)) ⁻¹' {(x₁, z)})
              ((fun ω ↦ (X j ω, Z ω)) ⁻¹' {(x₂, z)}) := fun x₁ x₂ hne ↦ by
          dsimp only
          rw [Set.disjoint_left]
          intro ω h1 h2
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
          exact hne (h1.1.symm.trans h2.1)
        rw [Measure.map_apply hZ (measurableSet_singleton z), hZpre,
          measure_iUnion hdisj fun x ↦ ((hX j).prodMk hZ) (measurableSet_singleton (x, z)),
          tsum_fintype]
        have hterm : ∀ x : ZMod 3,
            P ((fun ω ↦ (X j ω, Z ω)) ⁻¹' {(x, z)}) = (P.map (X j)) {x} * (3 : ℝ≥0∞)⁻¹ :=
          fun x ↦ by
            rw [← Measure.map_apply ((hX j).prodMk hZ) (measurableSet_singleton (x, z))]
            exact hcell x z
        simp_rw [hterm, ← Finset.sum_mul]
        rw [sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]
      refine Measure.ext_of_singleton fun ⟨x, z⟩ ↦ ?_
      rw [hcell x z, ← Set.singleton_prod_singleton, Measure.prod_prod, hmargZ z]
    exact (mutualInfoRV_eq_zero_iff_indepFun (hX j).aemeasurable hZ.aemeasurable).2 hind_XZ
  have hsum_meas : Measurable fun ω ↦ g (X 0 ω) + g (X 1 ω) := (hX 0).add (hX 1)
  have hpos : 0 < mutualInfoRV (X 0) (fun ω ↦ g (X 0 ω) + g (X 1 ω)) P := by
    rw [pos_iff_ne_zero]
    intro h0
    have hind01 : (X 0) ⟂ᵢ[P] (X 1) := by
      simpa [Sum.elim] using hind_sum.indepFun (i := Sum.inl 0) (j := Sum.inl 1) (by simp)
    have hbad : (X 0) ⟂ᵢ[P] fun ω ↦ g (X 0 ω) + g (X 1 ω) :=
      (mutualInfoRV_eq_zero_iff_indepFun (hX 0).aemeasurable hsum_meas.aemeasurable).1 h0
    have hinter_mul := hbad.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton (0 : ZMod 3)) (measurableSet_singleton (2 : ZMod 3))
    have hlhs0 : P (X 0 ⁻¹' {(0 : ZMod 3)} ∩ (fun ω ↦ g (X 0 ω) + g (X 1 ω)) ⁻¹' {2}) = 0 := by
      refine measure_mono_null (t := X 1 ⁻¹' {(2 : ZMod 3)}) (fun ω hω ↦ ?_) ?_
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, g, id_eq] at hω ⊢
        rw [hω.1, zero_add] at hω
        exact hω.2
      · rw [← Measure.map_apply (hX 1) (measurableSet_singleton (2 : ZMod 3)), hmapX 1,
          uniformOn_eq_zero_iff hS01_fin]
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, S01, Set.mem_insert_iff]
        rintro (rfl | rfl) <;> decide
    have hmem_pos : ∀ j (a : ZMod 3), a ∈ S01 → P (X j ⁻¹' {a}) ≠ 0 := fun j a ha ↦ by
      rw [← Measure.map_apply (hX j) (measurableSet_singleton a), hmapX j, ne_eq,
        uniformOn_eq_zero_iff hS01_fin]
      intro hbot
      have hmem : a ∈ S01 ∩ {a} := ⟨ha, rfl⟩
      rw [hbot] at hmem
      exact hmem
    have hp2 : P ((fun ω ↦ g (X 0 ω) + g (X 1 ω)) ⁻¹' {2}) ≠ 0 := by
      have hsub : (X 0 ⁻¹' {(1 : ZMod 3)} ∩ X 1 ⁻¹' {1}) ⊆
          (fun ω ↦ g (X 0 ω) + g (X 1 ω)) ⁻¹' {2} := fun ω hω ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, g, id_eq] at hω ⊢
        rw [hω.1, hω.2]; decide
      have hsub_ne : P (X 0 ⁻¹' {(1 : ZMod 3)} ∩ X 1 ⁻¹' {1}) ≠ 0 := by
        rw [hind01.measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton (1 : ZMod 3)) (measurableSet_singleton (1 : ZMod 3))]
        exact mul_ne_zero (hmem_pos 0 1 (by simp [S01])) (hmem_pos 1 1 (by simp [S01]))
      exact fun hzero2 ↦ hsub_ne (measure_mono_null hsub hzero2)
    exact mul_ne_zero (hmem_pos 0 0 (by simp [S01])) hp2 (hinter_mul.symm.trans hlhs0)
  have hfin : mutualInfoRV (X 0) (fun ω ↦ g (X 0 ω) + g (X 1 ω)) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype _ _ P
  exact ⟨Ω, inferInstance, P, hP, ZMod 3, inferInstance, inferInstance, inferInstance,
    inferInstance, X, R, g, hX, hR, hg, hind_pair, hind_XR, hzero,
    lm_linear_common hX hR hg hind_pair hzero 0, hpos, hfin⟩

end NonVacuityWitness

end Papers.arxiv_2407_09324
